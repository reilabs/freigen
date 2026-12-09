# Roadmap: lowering Freigen programs in mavros, for a blake2s preimage circuit

This brief is self-contained. It is written for someone who knows mavros but
not Freigen.

## Goal

Compile a circuit written in Lean with mavros, and prove and verify it with
ProveKit:

```
main(input : [u8; 32] private) -> pub [u8; 32]     -- returns blake2s(input)
```

The digest is the return value. Mavros pins return columns as public, so the
verifier fixes the digest.

**Freigen has no notion of visibility.** Nothing in the DSL, the AST or the
format says what is public or private; that will be designed later. Until then
mavros applies a fixed convention for Freigen programs: main's single input is
**one private parameter named `input`**, and the return is public. This matters:
a seeded driver makes every parameter public by default, which would publish the
preimage.

**Freigen** is a Lean 4 circuit DSL. A circuit is written and certified in Lean,
then lifted to a small first-order AST and printed as an S-expression. Freigen
also ships the Rust crates that read that file:
- `freigen-ast`: the generic reader, printer and syntax tree;
- `freiwire`: the circuit language.

Mavros depends on `freiwire` and gets a `Program`, well typed because Lean
printed it. Mavros'
job is to lower that `Program` to HLSSA, as its whole input in place of a Noir
package, and then:
- build the R1CS;
- generate the witness on the VM and on WASM;
- write the `.mavros` artifact (and the verifier artifact);
- prove and verify with ProveKit.

What counts as success:
- A correct preimage gives a witness that satisfies the constraints, with the
  digest in the 32 return columns.
- ProveKit proves it, and the proof verifies against that digest.
- A wrong expected `return` in `Prover.toml` fails the host check.
- A proof does not verify against a different digest.

Blake2s is the first program, and the lowering should be general. Blake2s only
fixes which constructs v1 must support.

This is **not** a replacement for the `#[foreign(blake2s)]` builtin. There is no
interop with Noir code.

## Fixed design decisions

1. **Freigen owns the format.** Parsing and printing live in
   Freigen's `freigen-ast` and `freiwire` crates (Freigen repo, `rust/`).
   - Mavros adds a git dependency on `freiwire` at a pinned revision, and
     never sees text.
   - A grammar change means a new version in Freigen, regenerated fixtures, and a
     bump of mavros' pin.
2. **Witness integers are first-class.** Freigen programs carry `WitnessOf(Int n)`
   values of any width and integer ops on them.
   - Mavros does all of the lowering: `WideWitnessInts` for limbs,
     `witness_integer_ops`, and lookup and degree spilling.
   - On the Lean side a witness integer is an abstract value whose valuation is a
     `BitVec n`.
3. **Integer ops, each lowered as itself** (done, Freigen M0).
   - Freigen's checked ops (`Freigen/IntSemantics.lean`: `uAdd` … `sShr`)
     reject overflow, a zero divisor, `INT_MIN / -1` and shift amounts at or
     past the width, as mavros' `int-semantics` does. Comparisons, casts and
     the bitwise ops never reject.
   - Freigen also has ops mavros may not support: Lean's total `BitVec` ops
     (`bv…`, which wrap and divide by zero to `0`) and the field inverse
     `fInv`. The lowering reports an error naming any op it does not support.
     There are no special lowerings on either side.
   - The exception is `bvAdd`: counted loops increment their counter with it
     (it never wraps there), so v1 lowers it as a wrapping add. Programs
     otherwise use only the checked, comparison, cast and bitwise ops on pure
     values.
4. **Separate import pipeline,** with no `WitnessTypeInference` and no
   `UntaintControlFlow`.
   - Types already say what is a witness (`WInt`, `Wire`) and what is pure (`Int`,
     `Field`, `Bool`, …).
   - Branch conditions are `Bool` and indices are `Int(32)`, so they are always
     pure. There is no witness control flow and there are no `Guard`s.
   - The pipeline joins the normal one at `spill_witness`.
5. **Field-agnostic.** The same program must compile on bn254 and on Goldilocks.

## What `freiwire` gives you

The crates are in the Freigen repo under `rust/` (`rust/freigen-ast`,
`rust/freiwire`); the authoritative API is theirs. In short:

```rust
// freigen-ast: generic over the language L (freiwire::Freiwire).
pub enum Tp<L> { Base(L::BaseTp), Int(u32), Bool, Unit, Array(Box<Tp<L>>),
                 Vec(u32, Box<Tp<L>>), Prod(Box<Tp<L>>, Box<Tp<L>>), Fn(..) }
pub enum Val { Int(BigUint), Bool(bool), Unit, Array(Vec<Val>), Vec(Vec<Val>),
               Pair(Box<Val>, Box<Val>) }
pub enum IntOp { UAdd, SAdd, USub, SSub, UMul, SMul, UDiv, SDiv, URem, SRem,
                 And, Or, Xor, Shl, UShr, SShr }              // int-semantics' IntOp
pub enum CmpOp { Eq, ULt, SLt }                               // int-semantics' CmpOp
pub enum BvOp { Add, Sub, Mul, UDiv, UMod, SDiv, SRem, SMod, Shl, UShr, SShr } // Lean's, total
pub enum Builtin {                         // no widths: they are in the variable table
    Arith(IntOp), Cmp(CmpOp), Cast, SExt, Not,
    Bv(BvOp), BvNeg, BvULe, BvSLe,         // Lean's total ops; only `Bv(Add)` is needed (below)
    BoolNot, BoolAnd, BoolOr, BoolEq, Pair, Fst, Snd,
    ArrEmpty, ArrPush, ArrGet, ArrSet, ArrLen,                // not in v1
    VecLit, VecGet, VecSet,                                   // Int(32) index
}
pub struct Program<L> { pub header: Header,      // the text's leading comment lines
                        pub vars: VarTable<L>,   // VarId -> VarInfo { name: "v12", tp }
                        pub defines: Vec<Define<L>>,   // FnId = index, in order
                        pub main: Main<L> }
pub struct Define<L> { pub var: VarId, pub ctx: L::Ctx, pub param: VarId, pub out: Tp<L>,
                       pub body: Stmts<L>, pub span: Span }
pub struct Main<L>   { pub ctx: L::Ctx, pub param: VarId, pub out: Tp<L>,
                       pub body: Stmts<L>, pub span: Span }
pub struct Stmts<L>  { pub lets: Vec<Let<L>>, pub ret: VarId }
pub struct Let<L>    { pub var: VarId, pub rhs: Rhs<L>, pub span: Span }
pub enum Rhs<L> {
    Lit(Val),                            // of the bound variable's type
    Builtin(Builtin, Vec<VarId>),
    Lam { param: VarId, body: Stmts<L> },          // never in freiwire fixtures
    App(VarId, VarId),                   // a call of a function-typed variable
    If(VarId, Stmts<L>, Stmts<L>),
    Loop { init: VarId, param: VarId, body: Stmts<L> },
    Op { op: L::Op, args: Vec<VarId>, blocks: Vec<BlockBody<L>> },
}
pub struct BlockBody<L> { pub name: String, pub ctx: L::Ctx, pub param: VarId, pub body: Stmts<L> }

// freiwire: the circuit language.
pub enum BaseTp { Field, Wire, WInt(u32) }
pub enum Ctx  { Constraint, Hint }
pub enum Op {                            // field and wire primitives are ops too
    FAdd, FSub, FMul, FDiv, FNeg, FInv, FEq, FLit(BigUint),
    WAdd, WSub, WNeg, WScale, WOne,
    AssertR1C, RangeCheck(u32), AssertSpread(u32), Hint { ins: u32, outs: u32 },
    IntOp(IntOp, u32), IntOpC(IntOp, u32), IntCast(u32, u32), IntSExt(u32, u32),
    IntConst(u32), AssertIntEq(u32),
}
pub type Program = freigen_ast::Program<Freiwire>;
pub fn parse(src: &str) -> Result<Program, freigen_ast::Error>;
```

### What the lowering may assume

`parse` checks only the shape of the text (and that every name used is
bound somewhere). Everything else holds because Lean prints only well-typed
programs, and holds for every fixture printed through freiwire's `Lift.emit`:

- Every variable is bound once, before its uses, and has a type in `vars`.
  Widths and element types come from there: `Builtin::Cast` produces the
  bound variable's type, `Arith` works at its operands' width.
- Builtins and ops agree with their signatures. `If` conditions are `Bool`. A
  loop body returns `Prod(state, Bool)`. Op blocks match their signatures.
- There are no `Lam`s, and every `App` calls a `define`'s variable (`f12`).
  No value other than a define has a `Fn` type.
- Every function and block takes **one** parameter. Several arguments arrive as
  nested `Prod`s, taken apart with `fst` and `snd`. A define with no argument
  takes `Unit` and is called on `(lit ())`.

### Core meaning

All integer semantics are `int-semantics`' (`eval`, `CmpOp`); a rejection on a
pure value is a witness-generation failure, as in mavros.

| Construct | Printed | Meaning | HLSSA |
|---|---|---|---|
| `Int(n)` | `(int n)` | a pure `n`-bit pattern, no sign | `Int(n)` |
| `Bool`, `Unit` | `bool`, `unit` | as usual (`Unit` is the empty tuple) | `Type::bool()`, empty tuple |
| `Prod`, `Vec(n, t)` | `(prod a b)`, `(vec n t)` | pair, fixed-length array | `Tuple`, `Array` |
| `Arith(op)` | `(uAdd a b)` … `(sShr a b)`, `(uShl a b)` for `Shl`, `(bvAnd a b)`, `(bvOr a b)`, `(bvXor a b)` | the checked binary op | `BinaryArithOp` (`Shl` is `UShl`) |
| `Cmp(op)` | `(bvEq a b)`, `(bvULt a b)`, `(bvSLt a b)` | comparison, never rejects | `Cmp` |
| `Cast` | `(bvCast a)` | low bits, zero-extended, to the bound type | `Cast` |
| `SExt` | `(bvSExt a)` | low bits, sign-extended, to the bound type | `SExt` |
| `Not` | `(bvNot a)` | bitwise complement | `Not` |
| `Bv(Add)` | `(bvAdd a b)` | wrapping add | wrapping add (see below) |
| other `Bv`, `BvNeg`, `BvULe`, `BvSLe` | `(bvSub a b)` … `(bvSShr a b)`, `(bvNeg a)`, `(bvULe a b)`, `(bvSLe a b)` | Lean's `BitVec` operations (total: wrapping, `x / 0 = 0`, `x % 0 = x`, `0` past the width) | not needed: may reject |
| `BoolNot` … `BoolEq` | `not and or bEq` | `Bool` ops | ops on `Int(1)` |
| `Pair`, `Fst`, `Snd` | `pair fst snd` | build or project a pair | `MkTuple`, `TupleProj` |
| `VecLit`, `VecGet`, `VecSet` | `(vecLit …)`, `(vecGet v i)`, `(vecSet v i x)` | array literal; read or update at an `Int(32)` index, rejecting one out of bounds | `MkSeq`, `ArrayGet`, `ArraySet` |
| `Lit(v)` | `(lit v)`: integers as unsigned decimal, `true`, `()`, `(pair a b)`, `(vec …)` | a constant of the bound type | constant |
| `App(f, x)` | `(app f x)` | a call of the define `f` | `Call` |
| `If(c, t, e)` | `(if c t e)`, each branch `(do … (ret x))` or `(ret x)` | the branch result is the `Let`'s value | `JmpIf` + join |
| `Loop { init, param, body }` | `(loop v (fun (s tp) …))` | a do-while loop (see below) | header block + back-edge |

Every `let` prints its type: `(let v5 (int 32) (bvXor v3 v4))`.

A fixed index (`v[0]`, `v.set 0 x` in the source) is an `Int(32)` literal
followed by `vecGet` or `vecSet`.

`Loop { init, param, body }`:
- the body runs at least once, starting from `init`;
- it returns `(next, keep_going)`;
- the loop's value is the last `next`.

A counted loop `for i in lo...<hi` over an `(int n)` counter arrives as
`If(lo bvULt hi, Loop …, init)`. The counter increment is a `bvAdd` that never
wraps (it is below `hi`). This is the one Lean `bv…` op v1 must lower.

### Circuit-language meaning

The authoritative version is in each variant's documentation in
`freiwire`; the Lean source is `freiwire/Freiwire/Circuit/Defs.lean` and
`freiwire/Freiwire/Circuit/Lift.lean`. Every op prints as `(op <name> args…
blocks…)`. Constraint ops take one argument, a tuple; field and wire
primitives take their arguments in order.

| Construct | Printed | Input → output | Meaning | HLSSA |
|---|---|---|---|---|
| `WInt(n)` | `(wint n)` | | witness integer | `WitnessOf(Int(n))` |
| `Wire` | `wire` | | witness field element | `WitnessOf(Field)` |
| `Field` | `field` | | pure field element | `Field` |
| `IntOp(op, n)` | `(op (uAdd n) p)`, `(op (uShl n) p)`, `(op (bvXor n) p)` … | `Prod(WInt n, WInt n)` → `WInt n` | `eval op`; a rejection leaves the constraints unsatisfiable | `BinaryArithOp` on witnesses |
| `IntOpC(op, n)` | `(op (uShr n pure) p)` … | `Prod(WInt n, Int n)` → `WInt n` | the same, right operand known | `BinaryArithOp` with a pure right operand (or cast it to a witness) |
| `IntCast(n, m)` | `(op (bvCast n m) a)` | `WInt n` → `WInt m` | low `m` bits, zero-extended | `Cast` to `Int(m)` on a witness |
| `IntSExt(n, m)` | `(op (bvSExt n m) a)` | `WInt n` → `WInt m` | low `m` bits, sign-extended | `SExt` on a witness |
| `IntConst(n)` | `(op (toWitness n) c)` | `Int n` → `WInt n` | a known value as a witness | `Cast` to `WitnessOf` |
| `AssertIntEq(n)` | `(op (assertEq n) p)` | `Prod(WInt n, WInt n)` → `Unit` | equal | `AssertCmp Eq` |
| `FAdd FSub FMul` | `(op fAdd a b)` … | `Field, Field → Field` | field arithmetic | `BinaryArithOp` on `Field` |
| `FDiv` | `(op fDiv a b)` | `Field, Field → Field` | `a / b`; rejects `b = 0` | division on `Field` (guarded as in `LowerPureGuards`) |
| `FNeg` | `(op fNeg a)` | `Field → Field` | `-a` | `0 - a` |
| `FInv` | `(op fInv a)` | `Field → Field` | `a⁻¹`, `0⁻¹ = 0` (Freigen's own) | not needed: may reject |
| `FEq` | `(op fEq a b)` | `Field, Field → Bool` | equality | `Cmp Eq` on `Field` |
| `FLit(c)` | `(op (fLit c))` | `→ Field` | the element `c mod p` | field constant |
| `WAdd WSub WNeg` | `(op wAdd a b)` … | `Wire` | linear combinations | ops on `WitnessOf(Field)` |
| `WScale` | `(op wScale c w)` | `Field, Wire → Wire` | `c · w` | `Mul(c, w)` |
| `WOne` | `(op wOne)` | `→ Wire` | the constant wire `1` | field constant `1` as a witness |
| `AssertR1C` | `(op assertR1C p)` | `Prod(Wire, Prod(Wire, Wire))` → `Unit` | `a·b = c` | `AssertR1C` |
| `RangeCheck(n)` | `(op (rangeCheck n) w)` | `Wire` → `Unit` | `< 2^n` | `Rangecheck` |
| `AssertSpread(n)` | `(op (assertSpread n) p)` | `Prod(Wire, Wire)` → `Unit` | spread of `n` bits | `Lookup Spread` |
| `Hint { ins, outs }` | `(op (hint n m) ws (block body hint (x (vec n field)) …))` | `Vec(n, Wire)` → `Vec(m, Wire)` | runs its `body` block in ctx `hint` on the field values | `ValueOf` on the inputs, pure body, `WriteWitness` per result |

A witness integer's range is the compiler's business: Lean assumes every
`WInt n` holds an `n`-bit value, so main's `WInt` parameters must be
range-checked by the entry point (they are, by `PrepareEntryPoint`), and every
op's result is in range by mavros' lowering.

v1 needs the `WInt`, `Int`, `Bool`, `Unit`, `Prod`, `Vec` parts. The wire,
field and hint parts are supported by Freigen but can wait on the mavros side.

**Main:**
- Main has a single input. Mavros lowers it as one private parameter named
  `input` (it may be a `Prod`/`Vec`, which becomes a tuple/array parameter).
- The return is public, and `PrepareEntryPoint` pins it.

### What the printed form looks like

Only for reading fixtures and debug dumps. The lowering never parses. These are
the first two defines of `rust/fixtures/freiwire/blake2s_32.sexp`: the
wrapping add, and `(x ^ y)` rotated right by `r`, given `l = 32 - r`. The
`; freigen-sexp v1 <commit>` header line is not emitted yet.

```
(program
  (define f0 constraint (v1 (prod (wint 32) (wint 32))) (wint 32)
    (let v2 (wint 32) (fst v1))
    (let v3 (wint 33) (op (bvCast 32 33) v2))
    (let v4 (wint 32) (snd v1))
    (let v5 (wint 33) (op (bvCast 32 33) v4))
    (let v6 (prod (wint 33) (wint 33)) (pair v3 v5))
    (let v7 (wint 33) (op (uAdd 33) v6))
    (let v8 (wint 32) (op (bvCast 33 32) v7))
    (ret v8))
  (define f9 constraint (v10 (prod (prod (wint 32) (wint 32)) (prod (int 32) (int 32)))) (wint 32)
    (let v11 (prod (wint 32) (wint 32)) (fst v10))
    (let v12 (wint 32) (fst v11))
    (let v13 (prod (wint 32) (wint 32)) (fst v10))
    (let v14 (wint 32) (snd v13))
    (let v15 (prod (wint 32) (wint 32)) (pair v12 v14))
    (let v16 (wint 32) (op (bvXor 32) v15))
    (let v17 (prod (int 32) (int 32)) (snd v10))
    (let v18 (int 32) (fst v17))
    (let v19 (prod (wint 32) (int 32)) (pair v16 v18))
    (let v20 (wint 32) (op (uShr 32 pure) v19))
    (let v21 (prod (int 32) (int 32)) (snd v10))
    (let v22 (int 32) (snd v21))
    (let v23 (prod (wint 32) (int 32)) (pair v16 v22))
    (let v24 (wint 32) (op (uShl 32 pure) v23))
    (let v25 (prod (wint 32) (wint 32)) (pair v20 v24))
    (let v26 (wint 32) (op (bvOr 32) v25))
    (ret v26))
  …
```

### The blake2s program

`rust/fixtures/freiwire/blake2s_32.sexp`, printed from
`freiwire/Freiwire/Circuit/Examples/Blake2s.lean` (`srcBlake2s32`), is the
goal's program: unkeyed BLAKE2s-256 of a 32-byte input.

- `main` takes `(vec 32 (wint 8))` and returns the digest, `(vec 32 (wint 8))`.
- It packs the input into 8 little-endian words (a `pack4` define:
  `bvCast 8 32`, `uShl 32 pure`, `bvOr`); words 8–15 of the block are a zero
  `toWitness` constant.
- `h` is the IV with the parameter block `0x01010020` in word 0, all
  `toWitness` constants.
- It calls the compression function (a define) once, with `t = 32` (an
  `int 64`) and `f = true`, and unpacks the 8 result words into bytes (an `unpack4`
  define: `uShr 32 pure`, `bvCast 32 8`).

The compression function `F` (RFC 7693, 3.2) is a define of its own:

- It takes `((vec 8 (wint 32)) × (vec 16 (wint 32))) × ((int 64) × bool)`:
  the chaining value `h`, the message block `m`, the byte offset `t` and the
  last-block flag `f`. It returns the new `(vec 8 (wint 32))`.
- The defines it calls:
  - the wrapping add (`bvCast 32 33`, `uAdd 33`, `bvCast 33 32`);
  - the xor-rotate: `bvXor`, then `uShr 32 pure r` and `uShl 32 pure l`
    combined by `bvOr`, with `G` passing `l = 32 - r` as a literal;
  - `G`, on four words and two message words;
  - a three-way xor;
  - `sigma`: a define taking `unit` and returning the
    `(vec 10 (vec 16 (int 32)))` permutation table. It is called on a `unit`
    literal: `(let v1 unit (lit ()))`, then `(app f99 v1)`.
- The IV words are `toWitness` constants. `t` is mixed into words 12 and 13 on
  pure values (`bvCast`, `uShr` on `int 64`, `bvXor`). Word 14 comes from an
  `if` on the `bool` flag.
- The 10 rounds are a counted `Int(32)` loop. Each picks `sigma[r]` with
  `vecGet` at the counter, reads the message words through it, and updates
  `v` with literal-index `vecGet`/`vecSet` around 8 calls to `G`.
- Pure ops used: `bvCast`, `bvXor`, `uShr`, `bvULt`, and the counter's `bvAdd`.

`blake2s_32.sexp` was checked against Python's `hashlib.blake2s` on 50
inputs (all zeros, `00 01 … 1f`, and random ones) with a throwaway evaluator
outside the repo. Freigen has no evaluator of its own yet (M5). Known answers
for `Prover.toml`:

| `input` (hex) | `return` (hex) |
|---|---|
| `00` × 32 | `320b5ea99e653bc2b593db4130d10a4efd3a0b4cc2e1a6672b678d71dfbd33ad` |
| `000102…1f` | `05825607d7fdf2d82ef4c3c8c2aea961ad98d60edff7d018983e21204c0d93d1` |

## Where to hook into mavros (main at 5d395df)

Line numbers below are approximate.

- **Seeded driver.** `Driver::from_ssa(ssa, debug_dir, draw_cfg)`
  (`compiler/src/driver.rs:277`) and `.with_param_visibility(Vec<bool>)` (`:317`)
  already compile a program that has no Noir package.
- **Prior art for the test harness.**
  - `compiler/tests/bigints/harness.rs` runs hand-built SSA with arbitrary-width
    integers through `make_struct_access_static` → `monomorphize` →
    `spill_witness` → `generate_r1cs` → bytecode, the VM, WASM and the AD check.
  - `compiler/tests/common/mod.rs::compile_hand_built` is a smaller version.
- **What a seeded driver lacks.** It has no Noir ABI, so there is no `Prover.toml`,
  no `witness_manifest`, no `artifact`, and no WASM metadata.
- **`PrepareEntryPoint`** (inside `make_struct_access_static`, `driver.rs:~505`)
  wraps `main` with a `Blob<Field;N>` input. It:
  - writes the parameters to the witness and pins the public ones;
  - range-checks integer parameters (needed for soundness: Lean assumes a
    `WInt 8` parameter is in range);
  - constrains each return column.
- **`spill_witness`** (`driver.rs:~725`) holds `witness_array_access` (~767),
  `WideWitnessInts` (~772), narrowing casts (~775), `witness_integer_ops` (~804),
  the Specializer, `LookupSpilling` and degree spilling.

## Milestones (mavros side)

### L0. Agree the contract

- Review the vocabulary and type mapping above with the Freigen side.
- **Answer:** does `BinaryArithOp` on a witness accept a pure right operand
  (`IntOpC`), or should the lowering cast it to a witness?

Done when: the vocabulary is agreed.

### L1. Lowering: `lean_import::lower(&freiwire::Program, FieldConfig) -> HLSSA`

One match over `Rhs` and `Op`:

| Construct | HLSSA |
|---|---|
| each `define` and `main` | a function |
| `Prod` | `Tuple` |
| `Vec` | `Array` |
| `Unit` | the empty tuple |
| `If` | `JmpIf` + join block with a parameter |
| `Loop` | header block with the state as parameter, body, `JmpIf` back-edge |
| `App` | `Call` |
| ops and types | per the tables above |

- Lowering-specific rejections only: `Hint`, `Array`, `Lam`, the `bv…` ops
  other than `bvAdd`, and wire/field constructs if they are left for later.
  Report them with the Freigen variable name in `vars`.
- Depend on `freiwire` by git at a pinned revision of the Freigen repo
  (`rust/freiwire`).

### L2. Import pipeline

Replaces `make_struct_access_static` and `monomorphize` for Freigen input:

1. `InstructionLowering::operand_shapes`
2. `PrepareEntryPoint` with visibility `vec![false]` (the convention above)
3. `ElideTuples`
4. `NormalizeAsserts`, SCS, `Simplifier`, DCE (normal configs; `preserve_blocks()`
   exists only for untaint)
5. `LowerDegenerateArray`, `ArraySroa`, `ArrayBoundaryExpansion`, `ArraySroa`
6. `Mem2Reg` if anything leaves references

Then the unchanged `spill_witness` → `generate_r1cs` → witgen/AD split → bytecode
and WASM.

### L3. ABI, CLI, artifact

- **Synthesize a `noirc_abi::Abi` from `Main`:**
  - `Vec` → `AbiType::Array`;
  - `WInt(k)`/`Int(k)` → `Integer{Unsigned, k}` (check how widths beyond what Noir
    writes are handled);
  - `Prod` → `Tuple`;
  - one private parameter `input`, plus the return type.

  With it, `Prover.toml` (`input = [...]`, `return = [...]`),
  `witness_manifest`, `artifact` and the WASM metadata work unchanged.
- **CLI:**
  - `mavros --lean <file.sexp> [--field …]` runs like `--root`;
  - `mavros compile --lean <file.sexp> -o program.mavros` writes the artifact;
  - inputs come from `Prover.toml` next to the file, or from `--prover`.

### L4. Tests on hand-written fixtures

Fixtures go in `lean_tests/<name>/{program.sexp,Prover.toml}`. Each runs on bn254
and Goldilocks, on the VM and WASM, with the AD check, and is added to
`test-runner` if that is cheap.

| Fixture | What it does | Cases |
|---|---|---|
| `add_xor` | `a ^ ((a + b) mod 2^32)` | a correct `return`, and a wrong one that must fail |
| `rot` | a rotation by known amounts checked against a constant | the input `0x6A09E667` rotated left by 7 passes; any other input fails |
| `wide_mul` | `(op (uMul 300) …)` on one `WInt 300`, to exercise limbs | an overflowing square must fail witness generation |
| `counted_loop` | an `Int(32)` counted loop doubling a `WInt 32` via `bvCast`/`uAdd`, to exercise `If`/`Loop` | — |

Sources:
- `add_xor`, `rot` and `wide_mul` are the `#guard_msgs` outputs in
  `freiwire/Freiwire/Circuit/Examples/Int.lean`, not exported to
  `rust/fixtures`. Copy them from there.
- `counted_loop` is hand-written until Freigen prints one over witness
  integers.
- The other freiwire fixtures (`cube`, `select`, `is_zero`, `byte_sum`,
  `pow8`) use wires, field ops and hints, and can wait with those parts.

**To confirm while doing L1–L4:**
- Whether `PrepareEntryPoint` accepts main parameters already typed
  `WitnessOf(Int n)`. It normally runs before witness inference. If it doesn't,
  lower main's signature with plain types.
- Whether the `spill_witness` passes need analyses or state that `monomorphize`
  normally sets up.
- Whether a constant cast to a wide `WitnessOf(Int n)` gets range-checked limbs or
  constant limbs.
- Whether 33-bit wrapping-add intermediates on Goldilocks (16-bit limbs) are cheap.
- **Fallback, if the import pipeline stalls:** lower everything with plain types
  and run the stock `make_struct_access_static` → `monomorphize` path, as
  `tests/bigints` does. This is a stopgap, not the target design.

Done when: all four fixtures pass on both fields, on both lanes.

### L5. Blake2s

- Pin the `freiwire` revision that carries `blake2s_32.sexp`.
- Run it with the known answers above, plus a wrong `return` that must fail,
  on bn254 and Goldilocks. `hashlib.blake2s(input).digest()` gives more.

Done when: the known-answer tests pass and **D2** is reported. D2 is:
- the row counts on both fields, against the Noir `noir_tests/blake2s` baseline
  (297,516 rows on bn254 for 9 compressions; Goldilocks in `STATUS.md`);
- the answers to the confirm-list.

### L6. Prove and verify with ProveKit

The mavros repository has no ProveKit integration of its own. It writes
`program.mavros` (R1CS, witness generation, manifest) and a separate verifier
artifact, and stops at R1CS, witness generation and `--verify`. This milestone
connects the Freigen-sourced artifacts to ProveKit.

- **Find the consuming side.** Find the ProveKit revision that consumes
  `.mavros` artifacts, and how it takes inputs: `Prover.toml` plus the manifest,
  or a Noir project. The synthesized ABI from L3 is what should make a
  Freigen-sourced artifact look like any other. If ProveKit needs something only
  a Noir package provides, fill that gap on the mavros side, not in Freigen.
- **Positive test.** Prove `blake2s_32` with a known-answer preimage, then verify
  the proof with the digest as the public return.
- **Negative test.** Verification must fail against a different digest.
- **Fields.** bn254 is required. Goldilocks is required only if ProveKit proves
  over it; otherwise, say so in D2.
- **Scripting.** Script the whole flow (compile → witness → prove → verify) as one
  command, CI-runnable if ProveKit is available there.

Do `add_xor` first as a smoke test, then `blake2s_32`.

Done when: `blake2s_32` proves and verifies through ProveKit on bn254, and the
negative case fails. Report proving time and proof size in D2.

### L7. Reference comparison (after Freigen's interpreter milestone)

Once `freigen-ast` has its `eval` feature, the fixture tests also compare the
returns from witness generation with the Rust interpreter's result on the same
`Program` and inputs.

This is not blocking. L1–L6 rely on `Prover.toml` expected returns.

## Deliverables back to Freigen

- **D1:** amendments to the op list or type mapping, if mavros wants something
  different (L0).
- **D2:** blake2s row counts and the confirm-list answers (L5), plus ProveKit
  proving time, proof size and supported fields (L6).

## Settled scope

- The preimage is 32 bytes.
- The digest is the return value (public). There is no digest parameter and no
  equality op.
- Freigen carries no visibility. Mavros uses the fixed convention (input private,
  return public) until visibility is designed.
- End to end includes proving and verifying with ProveKit (L6).
