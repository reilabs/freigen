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
- `freigen-ast`: the generic reader, syntax tree and type checker;
- `freigen-circuit`: the circuit language.

Mavros depends on `freigen-circuit` and gets a fully checked `Program`. Mavros'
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

1. **Freigen owns the format.** Parsing, scoping, typing and printing live in
   Freigen's `freigen-ast` and `freigen-circuit` crates (Freigen repo, `rust/`).
   - Mavros adds a git dependency on `freigen-circuit` at a pinned revision, and
     never sees text.
   - A grammar change means a new version in Freigen, regenerated fixtures, and a
     bump of mavros' pin.
2. **Witness integers are first-class.** Freigen programs carry `WitnessOf(Int n)`
   values of any width and mavros' integer ops on them, under mavros' names.
   - Mavros does all of the lowering: `WideWitnessInts` for limbs,
     `witness_integer_ops`, and lookup and degree spilling.
   - On the Lean side a witness integer is an abstract value whose valuation is a
     `BitVec n`.
3. **Freigen has mavros' integer operations, with mavros' semantics** (done,
   Freigen M0).
   - `Freigen/IntSemantics.lean` transcribes the `int-semantics` crate: `eval`
     (all 16 `IntOp`s, with the same four rejections), the comparisons, the integer
     casts and the field casts.
   - Every mavros op in a Freigen program means exactly what it means in mavros.
   - Freigen keeps its own operations too (Lean's semantics: `bv…` on `(int n)`,
     which wrap; the field inverse `fInv`). Lean's `UInt32` is `(int 32)`, its
     operations Lean's `BitVec 32` ones. Programs written for
     mavros do not use them: they ask for mavros' operations by name, and
     Lean's total operators (`+` wraps, `x / 0 = 0`, …) by forms that Freigen
     lowers into mavros ops that cannot reject (see "Lean's operations as
     mavros ops" below). So any rejection mavros sees is a real one. The
     lowering may reject a program that uses Freigen's own operations, with an
     error naming the builtin.
4. **Separate import pipeline,** with no `WitnessTypeInference` and no
   `UntaintControlFlow`.
   - Types already say what is a witness (`WInt`, `Wire`) and what is pure (`Int`,
     `Field`, `Bool`, …).
   - Branch conditions are `Bool` and indices are `Int(32)`, so they are always
     pure. There is no witness control flow and there are no `Guard`s.
   - The pipeline joins the normal one at `spill_witness`.
5. **Field-agnostic.** The same program must compile on bn254 and on Goldilocks.

## What `freigen-circuit` gives you

Freigen milestone M1 delivers the crates; the sketch is what to expect. The
vocabulary below is final as of Freigen M0 and is what Freigen's Lean printer
emits today.

```rust
// freigen-ast: generic over the language L.
pub enum Tp<L> { Base(L::Base), Int(u32), Bool, Unit, Array(Box<Tp<L>>),
                 Vec(u32, Box<Tp<L>>), Prod(Box<Tp<L>>, Box<Tp<L>>), Fn(..) }
pub enum IntOp { UAdd, SAdd, USub, SSub, UMul, SMul, UDiv, SDiv, URem, SRem,
                 And, Or, Xor, Shl, UShr, SShr }              // int-semantics' IntOp
pub enum CmpOp { Eq, ULt, SLt }                               // int-semantics' CmpOp
pub enum BvOp { Add, Sub, Mul, UDiv, UMod, Shl, UShr }       // Lean's, wrapping
pub enum Builtin<L> {
    Arith(IntOp, u32), Cmp(CmpOp, u32), Cast(u32, u32), SExt(u32, u32), Not(u32),
    Bv(BvOp, u32), BvULe(u32), BvSLe(u32),   // Freigen's own: need not be lowered
    BoolNot, BoolAnd, BoolOr, BoolEq, Pair, Fst, Snd,
    VecLit(u32), VecGet(u32),                                 // static index
    ArrEmpty, ArrPush, ArrGet, ArrSet, ArrLen,                // not in v1
    Prim(L::Prim),
}
pub struct Program<L> { pub vars: VarTable<L>,   // VarId -> { name: "v12", tp }
                        pub defines: Vec<Define<L>>,   // FnId = index, in order
                        pub main: Main<L>, pub header: Header }
pub struct Define<L> { pub var: VarId, pub ctx: L::Ctx, pub param: VarId, pub out: Tp<L>, pub body: Stmts<L> }
pub struct Main<L>   { pub ctx: L::Ctx, pub param: VarId, pub out: Tp<L>, pub body: Stmts<L> }
pub struct Stmts<L>  { pub lets: Vec<Let<L>>, pub ret: VarId }
pub struct Let<L>    { pub var: VarId, pub rhs: Rhs<L>, pub span: Span }
pub enum Rhs<L> {
    Lit(Val<L>),
    Builtin(Builtin<L>, Vec<VarId>),
    App(FnId, VarId),                    // always a call to a define
    If(VarId, Stmts<L>, Stmts<L>),
    Loop { init: VarId, param: VarId, body: Stmts<L> },
    Op { op: L::Op, input: VarId, blocks: Vec<BlockBody<L>> },
}

// freigen-circuit: the circuit language.
pub enum Base { Field, Wire, WInt(u32) }
pub enum Prim { FAdd, FSub, FMul, FDiv, FNeg, FInv, FEq, FLit(BigUint),
                WAdd, WSub, WNeg, WScale }
pub enum Ctx  { Constraint, Hint }
pub enum Op {
    AssertR1C, RangeCheck(u32), AssertSpread(u32), Hint { ins: u32, outs: u32 },
    IntOp(IntOp, u32), IntOpC(IntOp, u32), IntCast(u32, u32), IntSExt(u32, u32),
    IntConst(u32), AssertIntEq(u32),
}
pub fn parse(src: &str) -> Result<freigen_ast::Program<Circuit>, freigen_ast::Error>;
```

### Guaranteed by `parse`, so the lowering need not check

- Every variable is bound once, in scope, and has a type in `vars`.
- Builtins, primitives and ops agree with their signatures. `If` conditions are
  `Bool`. A loop body returns `Prod(state, Bool)`. Op blocks match their
  signatures.
- `App` targets a `define`, and no value has a `Fn` type.
- Every function and block takes **one** parameter. Several arguments arrive as
  nested `Prod`s, taken apart with `fst` and `snd`.

### Core meaning

All integer semantics are `int-semantics`' (`eval`, `CmpOp`); a rejection on a
pure value is a witness-generation failure, as in mavros.

| Construct | Printed | Meaning | HLSSA |
|---|---|---|---|
| `Int(n)` | `(int n)` | a pure `n`-bit pattern, no sign | `Int(n)` |
| `Bool`, `Unit` | `bool`, `unit` | as usual (`Unit` is the empty tuple) | `Type::bool()`, empty tuple |
| `Prod`, `Vec(n, t)` | `(prod a b)`, `(vec n t)` | pair, fixed-length array | `Tuple`, `Array` |
| `Arith(op, n)` | `(UAdd a b)` … `(SShr a b)`, `(UShl a b)` for `Shl` | the binary op; width from the operands | `BinaryArithOp` (`Shl` is `UShl`) |
| `Cmp(op, n)` | `(Eq a b)`, `(ULt a b)`, `(SLt a b)` | comparison, never rejects | `Cmp` |
| `Cast(n, m)` | `(Cast m a)` | low `m` bits, zero-extended | `Cast` to `Int(m)` |
| `SExt(n, m)` | `(SExt m a)` | low `m` bits, sign-extended | `SExt { from_bits: n, to_bits: m }` |
| `Not(n)` | `(Not a)` | bitwise complement | `Not` |
| `Bv(op, n)`, `BvULe`, `BvSLe` | `(bvAdd a b)` … `(bvUShr a b)`, `(bvULe a b)`, `(bvSLe a b)` | Lean's `BitVec` operations (wrapping, `x / 0 = 0`, `x % 0 = x`, `0` past the width) | not needed: may reject |
| `BoolNot` … `BoolEq` | `not and or bEq` | `Bool` ops | ops on `Int(1)` |
| `Pair`, `Fst`, `Snd` | `pair fst snd` | build or project a pair | `MkTuple`, `TupleProj` |
| `VecLit`, `VecGet(i)` | `(vecLit …)`, `(vecGet i v)` | array literal, static index | `MkSeq`, `ArrayGet` with const index |
| `Lit(v)` | `(lit tp v)`, integers as unsigned decimal | a constant | constant |
| `App(f, x)` | `(app f x)` | a call | `Call` |
| `If(c, t, e)` | `(if c t e)` | the branch result is the `Let`'s value | `JmpIf` + join |
| `Loop { init, param, body }` | `(loop v (fun (s tp) …))` | a do-while loop (see below) | header block + back-edge |

Not yet emitted (Freigen M2): `vecSet` (static update) and `vecGetAt`/`vecSetAt`
(an `Int(32)` index, in bounds by construction), which blake2s needs.

`Loop { init, param, body }`:
- the body runs at least once, starting from `init`;
- it returns `(next, keep_going)`;
- the loop's value is the last `next`.

A counted loop `for i in lo..<hi` over an `(int n)` counter arrives as
`If(lo ULt hi, Loop …, init)`. The counter increment is a plain `UAdd` that
never overflows.

### Lean's operations as mavros ops

Lean's integer operators are total, mavros' reject. A Freigen program written
for mavros spells Lean's operations on `BitVec n` by their names in
`Freigen.Mavros` (`Mavros.add a b`, whose value is `a + b`), and Freigen lowers
each to mavros ops that cannot reject. Mavros sees these shapes (each proved
equal to Lean's operation in `Freigen/Ast/Int.lean`):

| Lean | Emitted |
|---|---|
| `a + b` (wraps) | `Cast n+1` both, `UAdd`, `Cast n` |
| `a - b` (wraps) | `Cast n+1` both, `UAdd` `2^n` to `a`, `USub`, `Cast n` |
| `a * b` (wraps) | `Cast 2n` both, `UMul`, `Cast n` |
| `a / b`, `a % b` (`x / 0 = 0`, `x % 0 = x`) | `Eq b 0` then `if`: the default, or `UDiv`/`URem` |
| `a <<< b`, `a >>> b` (`0` past the width) | `ULt b n` then `if`: `UShl`/`UShr`, or `0` |
| `a ≤ b`, `a.sle b` | `not (ULt b a)`, `not (SLt b a)` |
| `a⁻¹` on `Field` (`0⁻¹ = 0`) | `fEq a 0` then `if`: `0`, or `fDiv 1 a` |

A program may also use a mavros op alone, with a proof that mavros accepts it
(`IntSemantics.checked`): it prints as the bare op (`(UAdd a b)`).

Witness integers have no such sugar: a Freigen program uses mavros' witness ops
directly and writes wrapping out itself (the `add_xor` fixture below).

### Circuit-language meaning

The authoritative version is in each variant's documentation in
`freigen-circuit`; the Lean source is `Freigen/Circuit/Defs.lean` and
`Freigen/Circuit/Lift.lean`.

| Construct | Printed | Input → output | Meaning | HLSSA |
|---|---|---|---|---|
| `WInt(n)` | `(wint n)` | | witness integer | `WitnessOf(Int(n))` |
| `Wire` | `wire` | | witness field element | `WitnessOf(Field)` |
| `Field` | `field` | | pure field element | `Field` |
| `IntOp(op, n)` | `(op (UAdd n) p)`, `(op (UShl n) p)` … | `Prod(WInt n, WInt n)` → `WInt n` | `eval op`; a rejection leaves the constraints unsatisfiable | `BinaryArithOp` on witnesses |
| `IntOpC(op, n)` | `(op (UAdd n pure) p)` … | `Prod(WInt n, Int n)` → `WInt n` | the same, right operand known | `BinaryArithOp` with a pure right operand (or cast it to a witness) |
| `IntCast(n, m)` | `(op (Cast n m) a)` | `WInt n` → `WInt m` | low `m` bits, zero-extended | `Cast` to `Int(m)` on a witness |
| `IntSExt(n, m)` | `(op (SExt n m) a)` | `WInt n` → `WInt m` | low `m` bits, sign-extended | `SExt` on a witness |
| `IntConst(n)` | `(op (ToWitness n) c)` | `Int n` → `WInt n` | a known value as a witness | `Cast` to `WitnessOf` |
| `AssertIntEq(n)` | `(op (AssertEq n) p)` | `Prod(WInt n, WInt n)` → `Unit` | equal | `AssertCmp Eq` |
| `FAdd FSub FMul` | `(fAdd a b)` … | `Field` | field arithmetic | `BinaryArithOp` on `Field` |
| `FDiv` | `(fDiv a b)` | `Field` | `a / b`; rejects `b = 0` | division on `Field` (guarded as in `LowerPureGuards`) |
| `FNeg` | `(fNeg a)` | `Field` | `-a` | `0 - a` |
| `FInv` | `(fInv a)` | `Field` | `a⁻¹`, `0⁻¹ = 0` (Freigen's own) | not needed: may reject |
| `FEq` | `(fEq a b)` | `Field, Field → Bool` | equality | `Cmp Eq` on `Field` |
| `FLit(c)` | `(fLit c)` | `→ Field` | the element `c mod p` | field constant |
| `WAdd WSub WNeg` | `(wAdd a b)` … | `Wire` | linear combinations | ops on `WitnessOf(Field)` |
| `WScale` | `(wScale c w)` | `Field, Wire → Wire` | `c · w` | `Mul(c, w)` |
| `AssertR1C` | `(op assertR1C p)` | `Prod(Wire, Prod(Wire, Wire))` → `Unit` | `a·b = c` | `AssertR1C` |
| `RangeCheck(n)` | `(op (rangeCheck n) w)` | `Wire` → `Unit` | `< 2^n` | `Rangecheck` |
| `AssertSpread(n)` | `(op (assertSpread n) p)` | `Prod(Wire, Wire)` → `Unit` | spread of `n` bits | `Lookup Spread` |
| `Hint { ins, outs }` | `(op (hint n m) ws (block body (x) …))` | `Vec(n, Wire)` → `Vec(m, Wire)` | runs its `body` block in ctx `hint` on the field values | `ValueOf` on the inputs, pure body, `WriteWitness` per result |

A witness integer's range is the compiler's business: Lean assumes every
`WInt n` holds an `n`-bit value, so main's `WInt` parameters must be
range-checked by the entry point (they are, by `PrepareEntryPoint`), and every
op's result is in range by mavros' lowering.

v1 needs the `WInt`, `Int`, `Bool`, `Prod`, `Vec` parts. The wire, field and
hint parts are supported by Freigen but can wait on the mavros side.

**Main:**
- Main has a single input. Mavros lowers it as one private parameter named
  `input` (it may be a `Prod`/`Vec`, which becomes a tuple/array parameter).
- The return is public, and `PrepareEntryPoint` pins it.

### What the printed form looks like

Only for reading fixtures and debug dumps. The lowering never parses. These are
real outputs of Freigen's printer (`Freigen/Circuit/Examples/Int.lean`); the
`; freigen-sexp v1 <commit>` header line is not emitted yet (Freigen M1).

```
(program
  (main constraint (v0 (prod (wint 32) (wint 32))) (wint 32)
    (let v1 (fst v0))
    (let v2 (op (Cast 32 33) v1))
    (let v3 (snd v0))
    (let v4 (op (Cast 32 33) v3))
    (let v5 (pair v2 v4))
    (let v6 (op (UAdd 33) v5))
    (let v7 (op (Cast 33 32) v6))
    (let v8 (fst v0))
    (let v9 (pair v8 v7))
    (let v10 (op (Xor 32) v9))
    (ret v10)))
```

```
(program
  (main constraint (v0 (wint 32)) (wint 32)
    (let v1 (lit (int 32) 7))
    (let v2 (pair v0 v1))
    (let v3 (op (UShr 32 pure) v2))
    (let v4 (lit (int 32) 25))
    (let v5 (pair v0 v4))
    (let v6 (op (UShl 32 pure) v5))
    (let v7 (pair v3 v6))
    (let v8 (op (Or 32) v7))
    (let v9 (lit (int 32) 1779033703))
    (let v10 (op (ToWitness 32) v9))
    (let v11 (pair v8 v10))
    (let v12 (op (AssertEq 32) v11))
    (let v13 (op (SExt 32 32) v8))
    (ret v13)))
```

### The blake2s program

- `main` takes one `Vec(32, WInt 8)` (private by the convention above) and returns
  `Vec(32, WInt 8)`.
- Bytes are packed into little-endian `WInt 32` words with `IntCast`, `IntOpC Shl`
  and `IntOp Or`; padding and `t` are constants.
- It starts from `h = IV ^ param`, with constants via `IntConst` (`ToWitness`).
- The wrapping add is `Cast 32 33`, `UAdd 33`, `Cast 33 32`; `rotr k` is
  `UShr 32 pure k` combined by `Or` with `UShl 32 pure (32-k)` (`UShl` wraps,
  rejecting only amounts ≥ 32).
- It runs `ceil(N/64)` compressions, each with 10 rounds (an `Int(32)` loop) of 8
  calls to a `G` define.
  - `v[16]` is indexed with literals.
  - Message words are chosen by `SIGMA[r][j]` through `vecGetAt`.
- It unpacks the words into bytes (`IntOpC UShr`, `IntCast 32 8`).
- The fixture is N = 32: one compression, generated generically in N on the
  Freigen side, so other lengths are just another file.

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
- **Check the transcription.** Freigen's `Freigen/IntSemantics.lean` is a Lean
  copy of `int-semantics`' `eval`, `CmpOp`, casts and field casts, already checked
  against every case the crate pins in `int-semantics/src/tests.rs`. Review it for
  anything the tests do not pin.
- **Generate D1 test vectors** from the crate, in the format Freigen's checker
  reads (`Freigen/Examples/IntSemantics/Vectors.lean`), one JSON object per line:

  ```
  {"op": "UAdd", "width": 8, "args": ["200", "100"], "result": {"reject": "Overflow"}}
  {"op": "UAdd", "width": 8, "args": ["200", "55"],  "result": {"value": "255"}}
  {"op": "ULt",  "width": 8, "args": ["251", "2"],   "result": {"bool": false}}
  ```

  `op` is the crate's `IntOp` or `CmpOp` name (`Shl` is accepted as `UShl` too),
  operands and values are unsigned patterns in decimal, and a rejection names the
  crate's `Reject` (`Overflow`, `DivByZero`, `DivOverflow`, `ShiftAmount`).
  Sweep every op at widths 1, 3, 8, 32, 33, 64 and one wide width such as 300,
  over the crate's `corners` (and every shift amount at width 32). The file
  replaces `Freigen/Examples/IntSemantics/vectors.jsonl`; Freigen's build checks
  every line. The same vectors can later drive mavros-side fixture tests.
- **Answer:** does `BinaryArithOp` on a witness accept a pure right operand
  (`IntOpC`), or should the lowering cast it to a witness?

Done when: the vectors pass in Freigen and the vocabulary is agreed.

### L1. Lowering: `lean_import::lower(&freigen_circuit::Program, FieldConfig) -> HLSSA`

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

- Lowering-specific rejections only: `Hint`, `Array`, and wire/field constructs if
  they are left for later. Report them with the
  Freigen variable name in `vars`.
- Until `freigen-circuit` is published, build against a local checkout or a stub
  with the same types. The sketch above is the shape to expect.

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
| `add_xor` | the first printed program above: `a ^ ((a + b) mod 2^32)` | a correct `return`, and a wrong one that must fail |
| `rot` | the second printed program above: a rotation by known amounts checked against a constant | the input `0x6A09E667` rotated left by 7 passes; any other input fails |
| `wide_mul` | `(op (UMul 300) (pair v0 v0))` on one `WInt 300`, to exercise limbs | an overflowing square must fail witness generation |
| `counted_loop` | an `Int(32)` counted loop doubling a `WInt 32` via `Cast`/`UAdd`, to exercise `If`/`Loop` | — |

`add_xor`, `rot` and `wide_mul` are printed by Freigen today
(`Freigen/Circuit/Examples/Int.lean`); `counted_loop` is hand-written until
Freigen prints one over witness integers.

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

Done when: all three fixtures pass on both fields, on both lanes.

### L5. Blake2s

- Pin the `freigen-circuit` revision that carries Freigen's `blake2s_32.sexp`.
- Run it with known-answer vectors (RFC 7693 plus fixed 32-byte preimages) on
  bn254 and Goldilocks.

Done when: the known-answer tests pass and **D3** is reported. D3 is:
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
  over it; otherwise, say so in D3.
- **Scripting.** Script the whole flow (compile → witness → prove → verify) as one
  command, CI-runnable if ProveKit is available there.

Do `add_xor` first as a smoke test, then `blake2s_32`.

Done when: `blake2s_32` proves and verifies through ProveKit on bn254, and the
negative case fails. Report proving time and proof size in D3.

### L7. Reference comparison (after Freigen's interpreter milestone)

Once `freigen-ast` has its `eval` feature, the fixture tests also compare the
returns from witness generation with the Rust interpreter's result on the same
`Program` and inputs.

This is not blocking. L1–L6 rely on `Prover.toml` expected returns.

## Deliverables back to Freigen

- **D1:** the generated test vectors (L0), and any disagreement with
  `Freigen/IntSemantics.lean`. Freigen changes its own semantics to pass them.
- **D2:** amendments to the op list or type mapping, if mavros wants something
  different (L0).
- **D3:** blake2s row counts and the confirm-list answers (L5), plus ProveKit
  proving time, proof size and supported fields (L6).

## Settled scope

- The preimage is 32 bytes.
- The digest is the return value (public). There is no digest parameter and no
  equality op.
- Freigen carries no visibility. Mavros uses the fixed convention (input private,
  return public) until visibility is designed.
- End to end includes proving and verifying with ProveKit (L6).
