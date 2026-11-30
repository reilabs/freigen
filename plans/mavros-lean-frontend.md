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
   values of any width (2 to 16384) and ops on them, named after the mavros ops.
   - Mavros does all of the lowering: `WideWitnessInts` for limbs,
     `witness_integer_ops`, and lookup and degree spilling.
   - On the Lean side a witness integer is just a `BitVec n`.
3. **Freigen adopts mavros' integer semantics** (`int-semantics` crate), including
   rejections. Whatever `int-semantics` says is the definition the Lean side
   formalises, so it must be written down (D1).
4. **Separate import pipeline,** with no `WitnessTypeInference` and no
   `UntaintControlFlow`.
   - Types already say what is a witness (`WInt`, `Wire`) and what is pure (`U32`,
     `Int`, `Bool`, …).
   - Conditions and indices are `Bool` and `U32`, so they are always pure. There is
     no witness control flow and there are no `Guard`s.
   - The pipeline joins the normal one at `spill_witness`.
5. **Field-agnostic.** The same program must compile on bn254 and on Goldilocks.

## What `freigen-circuit` gives you

Freigen milestone M1 delivers this; the sketch is what to expect.

```rust
// freigen-ast: generic over the language L.
pub enum Tp<L> { Base(L::Base), U32, Bool, Unit, Array(Box<Tp<L>>),
                 Vec(u32, Box<Tp<L>>), Prod(Box<Tp<L>>, Box<Tp<L>>), Fn(..) }
pub struct Program<L> { pub vars: VarTable<L>,   // VarId -> { name: "v12", tp }
                        pub defines: Vec<Define<L>>,   // FnId = index, in order
                        pub main: Main<L>, pub header: Header }
pub struct Define<L> { pub var: VarId, pub ctx: L::Ctx, pub param: VarId, pub out: Tp<L>, pub body: Stmts<L> }
pub struct Main<L>   { pub ctx: L::Ctx, pub param: VarId, pub out: Tp<L>, pub body: Stmts<L> }
pub struct Stmts<L>  { pub lets: Vec<Let<L>>, pub ret: VarId }
pub struct Let<L>    { pub var: VarId, pub rhs: Rhs<L>, pub span: Span }
pub enum Rhs<L> {
    Lit(Val<L>),
    Builtin(Builtin<L>, Vec<VarId>),     // core builtins, and Builtin::Prim(L::Prim)
    App(FnId, VarId),                    // always a call to a define
    If(VarId, Stmts<L>, Stmts<L>),
    Loop { init: VarId, param: VarId, body: Stmts<L> },
    Op { op: L::Op, input: VarId, blocks: Vec<BlockBody<L>> },
}

// freigen-circuit: the circuit language.
pub enum Base { Field, Wire, WInt(u32), Int(u32) }
pub enum Prim { FAdd, FSub, FMul, FNeg, FInv, WAdd, WSub, WNeg, WScale }
pub enum Ctx  { Constraint, Hint }
pub enum Op {
    AssertR1C, RangeCheck(u32), AssertSpread(u32), Hint { ins: u32, outs: u32 },   // v0
    UAdd(u32), USub(u32), Xor(u32), And(u32), Or(u32),                            // v1
    UShr(u32, u32), UShl(u32, u32), Cast(u32, u32), ToWitness(u32),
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

| Construct | Meaning |
|---|---|
| `U32` | a pure unsigned 32-bit integer |
| `Bool`, `Unit` | as usual (`Unit` is the empty tuple) |
| `Prod` | a pair |
| `Vec(n, t)` | a fixed-length array |
| `Array` | dynamic (not in v1) |
| `pair`, `fst`, `snd` | build or project a pair |
| `vecLit` | an array literal |
| `vecGet i` | static index `i` |
| `vecSet i` | static update |
| `vecGetAt`, `vecSetAt` | `U32` index, in bounds by construction |
| `uAdd uSub uMul uDiv uMod` | pure `Int(32)` ops with mavros semantics (D1) |
| `uEq uLt uLe` | comparisons returning `Bool` |
| `not and or bEq` | `Bool` ops |
| `Lit(v)` | a constant |
| `App(f, x)` | a call |
| `If(c, t, e)` | the branch result is the `Let`'s value |
| `Loop { init, param, body }` | a do-while loop (see below) |

`Loop { init, param, body }`:
- the body runs at least once, starting from `init`;
- it returns `(next, keep_going)`;
- the loop's value is the last `next`.

A counted loop `for i in lo..<hi` arrives as `If(lo < hi, Loop …, init)`.

### Circuit-language meaning

The authoritative version is in each variant's documentation in
`freigen-circuit`. The width is `n`.

| Op | Input → output | Meaning (pending D1) | HLSSA |
|---|---|---|---|
| `UAdd(n)`, `USub(n)` | `Prod(WInt n, WInt n)` → `WInt n` | add/sub; reject on overflow/underflow | `BinaryArithOp` |
| `Xor`, `And`, `Or(n)` | same | bitwise | `BinaryArithOp` |
| `UShr(n, k)`, `UShl(n, k)` | `WInt n` → `WInt n`, constant `k` | shift | op with const `k` |
| `Cast(n, m)` | `WInt n` → `WInt m` | widen: zero-extend; narrow: keep the low bits | `Cast` |
| `ToWitness(n)` | `Int n` → `WInt n` | make a constant a witness | `Cast` to `WitnessOf` |

Type mapping:

| Freigen | HLSSA |
|---|---|
| `WInt(n)` | `WitnessOf(Int(n))` |
| `Int(n)` | `Int(n)` |
| `U32` | `Int(32)` |
| `Bool` | `Type::bool()` |
| `Wire` | `WitnessOf(Field)` |
| `Field` | `Field` |

The wrapping add in blake2s is written `Cast(32,33)` → `UAdd(33)` → `Cast(33,32)`.
`rotr k` is `UShr(32,k)` combined by `Or` with `UShl(32,32-k)`; this assumes `UShl`
truncates, which D1 settles. If mavros has a wrapping add or a cheaper rotate,
say so and Freigen will mirror it.

**v0 ops (not needed for blake2s; later):**

| Op | Meaning | HLSSA |
|---|---|---|
| `AssertR1C` on `Prod(Wire, Prod(Wire, Wire))` | `a·b = c` | `AssertR1C` |
| `RangeCheck(n)` on `Wire` | `< 2^n` | `Rangecheck` |
| `AssertSpread(n)` on `Prod(Wire, Wire)` | spread of n bits | `Lookup Spread` |
| `Hint { ins, outs }` | runs its `Body` block (ctx `Hint`, fields in, fields out); returns fresh wires | `ValueOf` on the inputs, pure body, `WriteWitness` per result |
| prims `FAdd FSub FMul FNeg FInv` (`FInv 0 = 0`) on `Field` | field arithmetic | ordinary field ops |
| prims `WAdd WSub WNeg WScale` | linear combinations of wires | ordinary field ops on witnesses |

**Main:**
- Main has a single input. Mavros lowers it as one private parameter named
  `input` (it may be a `Prod`/`Vec`, which becomes a tuple/array parameter).
- The return is public, and `PrepareEntryPoint` pins it.

### What the printed form looks like

Only for reading fixtures and debug dumps. The lowering never parses.

```
; freigen-sexp v1 handwritten
(program
  (main constraint (v0 (prod (wint 32) (wint 32))) (wint 32)
    (let v1 (fst v0))
    (let v2 (snd v0))
    (let v3 (op (Cast 32 33) v1))
    (let v4 (op (Cast 32 33) v2))
    (let v5 (pair v3 v4))
    (let v6 (op (UAdd 33) v5))
    (let v7 (op (Cast 33 32) v6))
    (let v8 (pair v1 v7))
    (let v9 (op (Xor 32) v8))
    (ret v9)))
```

A loop prints as `(loop vInit (fun (vState tp) …stmts))`.

### The blake2s program

- `main` takes one `Vec(32, WInt 8)` (private by the convention above) and returns
  `Vec(32, WInt 8)`.
- Bytes are packed into little-endian `WInt 32` words with `Cast`, `UShl` and `Or`;
  padding and `t` are constants.
- It starts from `h = IV ^ param`, with constants via `ToWitness`.
- It runs `ceil(N/64)` compressions, each with 10 rounds (a `U32` loop) of 8 calls
  to a `G` define.
  - `v[16]` is indexed with literals.
  - Message words are chosen by `SIGMA[r][j]` through `vecGetAt`.
- It unpacks the words into bytes.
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

- Review the v1 op list and type mapping above with the Freigen side.
- Write **D1**: for each op used (`UAdd USub Xor And Or UShr UShl Cast`, the cast to
  `WitnessOf`, and the pure `Int(32)` ops behind `u32`), give the exact
  `int-semantics` meaning at width n:
  - the result, or a rejection, and when;
  - whether `UShl` truncates or rejects;
  - whether there is a wrapping add;
  - narrowing casts.
- Generate **D1 test vectors** from the `int-semantics` crate: for each op, at the
  widths used (8, 32, 33, and one wide width such as 300), operands including
  the edge cases (0, max, overflow boundaries, every shift amount for width 32),
  and the result or rejection. Use a simple format, for example JSON lines
  `{op, width, args, result | "reject"}`. Freigen turns these into Lean tests and
  changes its own semantics until they all pass; the same vectors can later
  drive mavros-side fixture tests.

Done when: the D1 table and vectors are written, and the op list is agreed.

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

- Lowering-specific rejections only: v0 ops, `Hint`, `Array`. Report them with the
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
| `add_xor` | the example above: `a ^ ((a + b) mod 2^32)` | a correct `return`, and a wrong one that must fail |
| `wide_add` | `WInt 300` × 2 → `UAdd(300)`, to exercise limbs | an overflowing input must fail witness generation |
| `counted_loop` | a `U32` counted loop doubling a `WInt 32` via `Cast`/`UAdd`, to exercise `If`/`Loop` | — |

These fixtures are hand-written until Freigen emits them. Freigen will then check
that its printer gives the same files.

**To confirm while doing L1–L4:**
- Whether `PrepareEntryPoint` accepts main parameters already typed
  `WitnessOf(Int n)`. It normally runs before witness inference. If it doesn't,
  lower main's signature with plain types.
- Whether the `spill_witness` passes need analyses or state that `monomorphize`
  normally sets up.
- Whether a constant cast to a wide `WitnessOf(Int n)` gets range-checked limbs or
  constant limbs.
- How a witness integer combined with a pure operand behaves (it would allow
  skipping `ToWitness`).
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

- **D1:** the semantics table and the test vectors (L0). Freigen changes its
  own semantics to pass them.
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
