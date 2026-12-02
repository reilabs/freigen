# Roadmap: blake2s preimage circuit in Freigen, compiled by mavros (Freigen side)

## Goal

Write this circuit in the circuit DSL, lift it to the AST, compile it with
mavros, and prove and verify it with ProveKit:

```
main(preimage : Vector (WI 8) 32) -> Vector (WI 8) 32   -- = blake2s preimage
```

The digest is the return value. Freigen has no notion of public or private:
which data is public is left to mavros for now and will be designed later. The source is generic
in the preimage length; the fixture is 32 bytes.

Freigen owns everything up to a typed, checked AST in Rust. Mavros only lowers
that AST to its own IR (HLSSA) and compiles it. The mavros half is described in
`plans/mavros-lean-frontend.md`, which is the brief handed to the mavros agents.
Keep the two files in sync.

## Decisions

- **The split.** Freigen ships two Rust crates under `rust/`:
  - `freigen-ast`: the S-expression reader, the generic syntax tree, type
    checking, printing, and later an interpreter. It knows nothing about circuits.
  - `freigen-circuit`: the circuit language plugged into `freigen-ast`.

  Mavros depends on `freigen-circuit` at a pinned git revision. Mavros never parses
  text.
- **Mavros' input.** The printed program is mavros' whole input. There is no
  builtin replacement, no interop with Noir code, and no enable flags or guards.
- **Witness integers in Lean.** They are an abstract sort `ctx.WI n` whose
  valuation gives `BitVec n`. Splitting into limbs and spilling are mavros' job.
- **Integer semantics.** Mavros' operations are available in Freigen with
  mavros' `int-semantics` exactly, including rejections. The mavros side writes
  down the table and test vectors (D1), and M0 makes Freigen's definitions
  match them. They are added alongside Freigen's own operations, not in place
  of them: Lean's operators keep Lean's semantics in every language, and a
  program written for mavros asks for mavros' operations by name.
- **New DSL ops.** They are named after the mavros ops, and only those blake2s
  needs are added.
- **No hints in the blake2s program.** It uses only witness-integer ops, so it is
  field-agnostic: bn254 and Goldilocks alike.
- **Closures.** The local Freigen passes, on another branch, remove local
  closures before printing. Printed programs call only `define`d functions.
- **`op_sig` is a hand-written copy** in `freigen-circuit` of the Lean language
  definition. The fixture tests catch drift. Generating it from Lean can come
  later.
- **The interpreter.** The `freigen-ast` interpreter is in scope, but as its own
  milestone (M5). Nothing else waits for it.

## Milestones

### M0. Mavros-compliant DSL (done, except the generated D1 vectors)

Programs for mavros can be written with mavros' language, primitives and
semantics, without changing what existing programs mean. What landed:

- **Semantics.** `Freigen/IntSemantics.lean` transcribes `int-semantics`: `eval`
  for all 16 `IntOp`s with the four rejections, `CmpOp`s, integer casts and
  field casts. `Freigen/Examples/IntSemantics.lean` pins the cases the crate pins
  in its own tests; `Freigen/Examples/IntSemantics/Vectors.lean` checks every
  line of `vectors.jsonl` (seeded with the same cases) and will take the
  generated D1 sweep from the mavros side.
- **Core integers.** The core's integers are `int n` at any width
  (`BitVec n`); `u32` is gone. A source's `UInt32` is `int 32`: values are
  represented by their bits, through pairs (not in arrays or vectors), and
  `UInt32`'s operations are `BitVec 32`'s, definitionally. A program taking
  `UInt32`s is certified on its input's bits (`UInt32.ofBitVec`), and one
  returning them by their bits (`OutRep`). There are two families of
  builtins:
  - mavros' operations, with mavros' semantics: `arith op n` (`UAdd` … `SShr`,
    which may reject), `cmp op n` (`Eq`, `ULt`, `SLt`), `cast`, `sext`, `bnot`;
  - Lean's, where they differ from mavros': `bv op n` (`bvAdd`, `bvSub`,
    `bvMul`, `bvUDiv`, `bvUMod`, `bvShl`, `bvUShr`: wrapping, division by zero
    giving `0`), `ule`, `sle`.
- **Lean's operators** on `BitVec n` keep Lean's semantics: `+`, `-`, `*`, `/`,
  `%`, shifts and `≤` lift to `bv…`; those that mavros' agree with (`&&&`,
  `|||`, `^^^`, `~~~`, `==`, `<`, `slt`, `setWidth`, `signExtend`) lift to
  mavros'. Counted loops run over `BitVec n` (the counter advanced by a
  `UAdd` that provably never overflows), and over `UInt32` as the same loop
  over the counter's bits.
- **Mavros' operations from source** (`Freigen/Ast/Int.lean`):
  - `IntSemantics.checked op a b h` is mavros' operation alone, `h` its proof
    that mavros accepts it (like an array access's bounds proof);
  - `IntSemantics.cmp`, `cast`, `sext` are mavros' comparisons and casts;
  - `Mavros.add`, `sub`, `mul`, `div`, `rem`, `shl`, `ushr`, `ule`, `sle` are
    Lean's operations by another name, lifted to mavros ops that cannot reject,
    proved equal: `+`, `-`, `*` through wider checked ops, `/` and `%` behind
    a zero test, shifts behind an amount test, `≤`/`sle` as negated `<`.
- **Field primitives.** `fInv` is unchanged (`a⁻¹`, `0⁻¹ = 0`). The circuit
  language adds mavros' `fDiv` (rejects a zero divisor), `fEq` and `fLit n`;
  numerals lift to `fLit`, and `Mavros.inv a` (`a⁻¹` by another name) to a
  zero test and `fDiv`.
- **Witness integers.** The context has `WI n` with `ρ.int : WI n → BitVec n`.
  DSL ops (`Circuit.intOp`, `intOpC`, `intCast`, `intSExt`, `intConst`,
  `assertIntEq`) return fresh witness integers certified by assertions stated
  through `IntSemantics` (`IntOpAssertion` etc.); a rejection makes the assertion
  unsatisfiable. The circuit language has the base type `wint n`, the matching
  constraint ops, lift rules (bind and tail position) and printing;
  `Freigen/Circuit/Examples/Int.lean` lifts and prints four programs.
- **Printing.** `(int n)`, `(wint n)`, `bv…`, mavros' op names, `(Cast m v)`,
  `(SExt m v)`, `(op (UAdd n) p)`, `(op (UAdd n pure) p)`, `(op (Cast n m) a)`,
  `(op (ToWitness n) c)`, `(op (AssertEq n) p)`, `(fLit n)`. The mavros brief
  documents the whole vocabulary.

Still open from M0:
- the generated D1 vectors (mavros L0), and any fix they call for;
- the print header `; freigen-sexp v1 <commit>`, moved to M1 with the crates.

### M1. Rust crates: `freigen-ast` and `freigen-circuit`

`rust/` is a Cargo workspace.

**`freigen-ast`** (generic):
- **The `Language` trait.** It has associated types `Base`, `BaseLit`, `Prim`,
  `Ctx`, `Op`, `Block`.
  - Parsing hooks: `parse_base`, `parse_base_lit`, `parse_prim` (the head of
    `(prim v…)`), `parse_ctx`, `parse_op`.
  - Typing hooks: `prim_sig`, and `op_sig` returning `OpSig { input, output,
    blocks: Vec<BlockSig { tag, name, ctx, input, output }> }` in printing order.
  - Printing hooks for the same things.
  - The core builtins (`bv…`, `ule`, `sle`, `arith`, `cmp`, `cast`, `sext`,
    `bnot`, … `vecGetAt`) are fixed in the core, as in Lean's `Ast.Builtin`. Primitives, ops and base types are injected by the language.
- **The syntax tree.** It is flat and has the same shape as the printed form.
  - `Program { vars: VarTable, defines, main, header }`, where the var table maps
    each `VarId` to its name and type.
  - `Stmts { lets, ret }` and `Let { var, rhs, span }`.
  - `Rhs` is `Lit | Builtin(b, args) | App(FnId, arg) | If | Loop { init, param,
    body } | Op { op, input, blocks }`.
- **What a parsed `Program` guarantees**, all checked once in the library:
  - every use is bound and in scope;
  - every variable is typed;
  - builtins, primitives and ops agree with their signatures;
  - `if` conditions are `bool`;
  - loop bodies return `(prod c bool)`;
  - op blocks match `op_sig`;
  - contexts are respected;
  - `App` always targets a `define`, and no other value has a function type.

  Errors carry the line, column and Freigen variable name.
- **`print`,** byte-identical to the Lean printer.
- **Small footprint:** `thiserror` only, and `#![forbid(unsafe_code)]`.
- **Prior art:** the pre-rewrite `rust/` crate, deleted in `91256cb`, for the
  parsing and error code. It used an older format.

**`freigen-circuit`:**
- `Base { Field, Wire, WInt(u32) }` (pure integers are the core's `Int(n)`).
- `Prim { FAdd, FSub, FMul, FDiv, FNeg, FEq, FLit, WAdd, WSub, WNeg, WScale }`.
- `Ctx { Constraint, Hint }` and `Block { Body }`.
- `Op { AssertR1C, RangeCheck, AssertSpread, Hint{ins,outs}, IntOp(op, n),
  IntOpC(op, n), IntCast(n, m), IntSExt(n, m), IntConst(n), AssertIntEq(n) }`.
- `parse(&str) -> Result<Program, Error>`.
- Each variant's documentation states its meaning, copied from the Lean
  certificate and D1, for example "`UAdd n`: rejected if `a + b ≥ 2^n`".

**Fixtures:**
- `lake exe freigen-fixtures` writes every printed example to `rust/fixtures/*.sexp`.
- CI checks that the committed copies match regenerated output.
- `cargo test`: every fixture parses, type-checks and prints back to identical
  bytes.

Done when: the v0 examples (Div, Loop) round-trip, and the crates are published
on a branch that mavros can pin.

### M2. Lean DSL and AST extensions for blake2s

Witness integers, their ops, `int n` and base-type literals landed in M0. Left:

1. **Integer literals in DSL sources.** `(k : BitVec n)` lifts already; check
   that constants reach witness ops cleanly (`intOpC`, `intConst`), and add
   helpers `wrappingAdd`, `rotr` returning certified results.
2. **Vectors:** `vecSet` (static index), and `vecGetAt`/`vecSetAt` with an
   `int 32` index and a bound proof.
3. **`freigen-circuit` updated** with each new construct, and the fixtures
   (`add_xor`, `rot`, `wide_mul`, a `wint` counted loop) round-tripping in Rust.

Done when: the build is green and the fixtures print and round-trip.

### M3. Blake2s in the DSL

**Program shape.** Write it generic in `N`; the first fixture is `N = 32`.
1. Pack the bytes into 16 little-endian `wint 32` words per block (`Cast 8 32`,
   `UShl`, `Or`). Zero padding is static.
2. `h = IV ^ (0x01010000 ^ 32)`.
3. Run `ceil(N/64)` compressions. Each one:
   - sets `v = h ++ IV`;
   - XORs `v[12]` with `t`, and `v[14]` with `0xFFFFFFFF` on the last block;
   - runs a 10-round `BitVec 32` loop of 8 `G` calls (one `define` taking and returning
     four words);
   - sets `h[i] ^= v[i] ^ v[i+8]`.
4. Unpack into 32 bytes (`UShr`, then `Cast 32 8`).

**Mavros' operations only.** Pure integer arithmetic is written with
`Mavros.*` and `IntSemantics.checked`, never with Lean's operators on `BitVec`
or `UInt32` (which lift to Lean's own builtins): the printed program then uses
no `bv…` builtin. A test checks this on the printed program.

**Gaps in the lifting macro**, found by earlier probes: helpers with `Nat`
parameters, `for` over vectors, `++`/`replicate`, structures. Work around them:
- `G` takes nested pairs;
- `v` is indexed with `BitVec 32` literals;
- the loops are counted `BitVec 32` loops.

**Lean evaluation:**
- a concrete context with `WI n := BitVec n`;
- a reference spec `blake2s : ByteArray → ByteArray`;
- known-answer tests (RFC 7693, plus fixed 32-byte preimages) comparing the
  source, the lifted AST and the spec.

Done when:
- the program lifts and the Lean known-answer tests pass;
- the `blake2s_32.sexp` fixture round-trips in Rust;
- mavros runs it on bn254 and Goldilocks (mavros L5), with the row count compared
  with Noir's `noir_tests/blake2s` (297,516 rows on bn254 for 9 compressions);
- ProveKit proves it and the proof verifies against the digest on bn254, while
  verification against a different digest fails (mavros L6).

### M4 (later). Proof

An accepted witness implies the return equals `blake2s preimage`.

### M5. Reference interpreter in `freigen-ast`

This milestone is separate from M1–M3, and nothing else waits for it.

- **An `eval` feature.** It is an `Eval` extension of `Language`: values for base
  types, primitive results (`Option`, for rejection), and operation handlers.
  This mirrors `Ast/Eval`.
- **`freigen-circuit` implements it.**
  - Witness integers are bigints, and fields come from a modulus.
  - Assertions are checked.
  - Hints run their block.
- **Tests:** each fixture's Rust result equals the result the Lean program states.
- **Use in mavros tests:** the mavros tests can use it as the reference that
  witness generation is compared against.

Done when: every fixture evaluates in Rust and agrees with Lean.

## Settled scope

- The preimage is 32 bytes. The source stays generic in the length.
- The digest is the return value. No `AssertEq` op is needed.
- No visibility in Freigen: no public/private markers in the DSL, the AST or the
  grammar. Mavros decides for now; this gets designed later.
- End to end includes proving and verifying with ProveKit. That work is on the
  mavros side (their L6); Freigen's part ends at a correct fixture.
