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
  - `freiwire`: the circuit language plugged into `freigen-ast`.

  Mavros depends on `freiwire` at a pinned git revision. Mavros never parses
  text.
- **Mavros' input.** The printed program is mavros' whole input. There is no
  builtin replacement, no interop with Noir code, and no enable flags or guards.
- **Witness integers in Lean.** They are an abstract sort `ctx.WI n` whose
  valuation gives `BitVec n`. Splitting into limbs and spilling are mavros' job.
- **Integer ops.** Freigen has a rich set of integer ops, each lowered as
  itself: Lean's total `BitVec` ops, and checked ops (which reject overflow,
  a zero divisor, an oversized shift) written explicitly in the source. A
  program mavros can compile uses only ops mavros supports; mavros reports an
  error on the others. No special lowerings on either side.
- **No hints in the blake2s program.** It uses only witness-integer ops, so it is
  field-agnostic: bn254 and Goldilocks alike.
- **Closures.** freiwire's `Lift.emit`, the printer for mavros, runs the
  join-point pass (`Program.joinPoints`) first, so printed programs have no
  local closures and call only `define`d functions.
- **Types are printed, not inferred.** Lean prints the type of every variable
  at its binder and the context of every block, so the Rust side needs only
  the language's syntax, not a copy of its signatures. The Rust parser assumes
  well-formed input and checks only the shape of the text.
- **The interpreter.** The `freigen-ast` interpreter is in scope, but as its own
  milestone (M5). Nothing else waits for it.

## Milestones

### M0. Integer ops in the DSL (done)

What landed:

- **Integers.** The core's integers are `int n` at any width (`BitVec n`);
  `u32` is gone, and `UInt32` sources are rejected for now (use `BitVec 32`;
  see `Freigen/Ast/ROADMAP.md`, item 6b). Every op lowers to one builtin:
  - Lean's total ops: `+ - * / %`, `sdiv`, `srem`, `smod`, `<<< >>>`,
    `sshiftRight'`, negation, `≤`, `sle` (`bvAdd` … `bvSShr`, `bvNeg`, `bvULe`,
    `bvSLe`);
  - shared ops, on which Lean and the checked semantics agree: `&&& ||| ^^^
    ~~~`, `==`, `<`, `slt`, `setWidth`, `signExtend` (`bvAnd`, `bvOr`, `bvXor`,
    `bvNot`, `bvEq`, `bvULt`, `bvSLt`, `bvCast`, `bvSExt`);
  - checked ops (`Freigen/IntSemantics.lean`: `uAdd` … `sShr`, which reject),
    written `IntSemantics.checked op a b h` with a proof `h` that the op
    answers, like an array access with its bounds proof.
- **Counted loops** over `BitVec n` counters.
- **Field primitives.** `fInv` (`a⁻¹`, `0⁻¹ = 0`), plus `fDiv` (written
  `Circuit.fdiv a b h`, `h : b ≠ 0`), `fEq` and `fLit n` (numerals). A
  branch `if h : x = 0` is decided by `fEq`.
- **Witness integers.** The context has `WI n` with `ρ.int : WI n → BitVec n`.
  DSL ops (`Circuit.intOp`, `intOpC`, `intCast`, `intSExt`, `intConst`,
  `assertIntEq`) return fresh witness integers certified by assertions stated
  through `IntSemantics` (`IntOpAssertion` etc.); a rejection makes the assertion
  unsatisfiable. The circuit language has the base type `wint n`, the matching
  constraint ops, lift rules (bind and tail position) and printing;
  `freiwire/Freiwire/Circuit/Examples/Int.lean` lifts and prints four programs.
- **Printing.** `(int n)`, `(wint n)`, the op names above, `(Cast m v)`,
  `(bvSExt m v)`, `(op (uAdd n) p)`, `(op (uAdd n pure) p)`,
  `(op (bvCast n m) a)`, `(op (toWitness n) c)`, `(op (assertEq n) p)`, `(fLit n)`. The mavros brief
  documents the whole vocabulary.

Moved to M1: the print header `; freigen-sexp v1 <commit>`.

### M1. Rust crates: `freigen-ast` and `freiwire`

`rust/` is a Cargo workspace.

**`freigen-ast`** (generic):
- **The `Language` trait.** A tag type with associated types `Ctx`, `BaseTp`,
  `Op`; each is read and printed through a trait on itself, so types can be
  shared between languages. Lean's primitives and operations are both `Op`
  here, printed `(op form args… blocks…)`. Blocks are identified by position
  (Lean prints an operation's blocks in a fixed order) and keep their printed
  name.
  - Contexts, base types and operations are forms, `name` or `(name params…)`, read
    with a core `Reader` (a cursor over the children: `atom`, `number`, `eat`,
    `unknown`, `fail`, with errors at the child) and printed with a `Writer`
    (`atom`, `param`).
  - `Syntax` (`Ctx`, `BaseTp`): `parse`, `print`.
  - `OpSyntax<L>` (`Op`): `parse` and `print`, given the context.
  - `Infallible` stands for no base types.
  - The core builtins (`bv…`, `ule`, `sle`, `arith`, `cmp`, `cast`, `sext`,
    `bnot`, … `vecGet`) are fixed in the core, as in Lean's `Ast.Builtin`. Ops and base types are injected by the language.
- **The syntax tree.** It is flat and has the same shape as the printed form.
  - `Program { vars: VarTable, defines, main, header }`, where the var table maps
    each `VarId` to its name and type.
  - `Stmts { lets, ret }` and `Let { var, rhs, span }`.
  - `Rhs` is `Lit | Builtin(b, args) | Lam | App(f, arg) | If | Loop { init,
    param, body } | Op { op, args, blocks }`, with each block's name and
    context. Builtins carry no types: widths and element types are in the
    variable table.
- **Parsing** reads the text's shape and resolves names; it does not check
  scoping or types, since Lean only prints well-typed programs. Errors carry
  the line, column and Freigen variable name.
- **`print`,** byte-identical to the Lean printer.
- **Small footprint:** `thiserror` and `num-bigint` only, and `#![forbid(unsafe_code)]`.
- **Prior art:** the pre-rewrite `rust/` crate, deleted in `91256cb`, for the
  parsing and error code. It used an older format.

**`freiwire`:**
- `BaseTp { Field, Wire, WInt(u32) }` (pure integers are the core's `Int(n)`).
- `Ctx { Constraint, Hint }`.
- `Op { FAdd, FSub, FMul, FDiv, FNeg, FInv, FEq, FLit, WAdd, WSub, WNeg, WScale,
  WOne, AssertR1C, RangeCheck, AssertSpread, Hint{ins,outs}, IntOp(op, n),
  IntOpC(op, n), IntCast(n, m), IntSExt(n, m), IntConst(n), AssertIntEq(n) }`:
  Lean's primitives and operations.
- `parse(&str) -> Result<Program, Error>`.
- Each variant's documentation states its meaning, copied from the Lean
  definitions, for example "`UAdd n`: rejected if `a + b ≥ 2^n`".

**Fixtures:**
- `rust/fixtures/example`: the printed programs of `Freigen/Ast/Examples`;
  `rust/fixtures/freiwire`: circuits for backends, printed by
  `Freiwire/Circuit/Examples/Gadgets.lean` (`x³ + 5x`, a select, a byte sum,
  `x⁸` in a loop) and `Freiwire/Circuit/Examples/Blake2s.lean` (`blake2s_32`,
  with `G` and the compression function as defines). Both are copied from `#guard_msgs` outputs.
- `cargo test`: every fixture parses and prints back to identical bytes.

Done when: the v0 examples (Div, Loop) round-trip, and the crates are published
on a branch that mavros can pin.

### M2. Lean DSL and AST extensions for blake2s

Witness integers, their ops, `int n` and base-type literals landed in M0. Left:

1. **Integer literals in DSL sources.** `(k : BitVec n)` lifts already; check
   that constants reach witness ops cleanly (`intOpC`, `intConst`), and add
   helpers `wrappingAdd`, `rotr` returning certified results.
2. **Vectors** (done): `vecGet` and `vecSet` take an `int 32` index; a fixed
   index lifts to a literal, then the builtin.
3. **`freiwire` updated** with each new construct, and the fixtures in
   `rust/fixtures/freiwire` round-tripping in Rust.

Done when: the build is green and the fixtures print and round-trip.

### M3. Blake2s in the DSL

**Status.** `blake2s_32` is done for `N = 32` (`srcBlake2s32` in
`Freiwire/Circuit/Examples/Blake2s.lean`, fixture
`rust/fixtures/freiwire/blake2s_32.sexp`): one block, not generic in `N`. It
matches Python's `hashlib.blake2s` on 50 inputs, checked by a throwaway
evaluator of the fixture outside the repo. The Lean evaluation below is not
done.

**Program shape.** Write it generic in `N`; the first fixture is `N = 32`.
1. Pack the bytes into 16 little-endian `wint 32` words per block (`bvCast 8 32`,
   `uShl`, `bvOr`). Zero padding is static.
2. `h = IV ^ (0x01010000 ^ 32)`.
3. Run `ceil(N/64)` compressions. Each one:
   - sets `v = h ++ IV`;
   - XORs `v[12]` with `t`, and `v[14]` with `0xFFFFFFFF` on the last block;
   - runs a 10-round `BitVec 32` loop of 8 `G` calls (one `define` taking and returning
     four words);
   - sets `h[i] ^= v[i] ^ v[i+8]`.
4. Unpack into 32 bytes (`uShr`, then `bvCast 32 8`).

**Ops.** The program uses witness-integer ops, and on pure values only ops
mavros supports (checked, comparison, cast and bitwise ones; of Lean's `bv…`,
only the loop counter's `bvAdd`); mavros reports an error on anything else.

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
- **`freiwire` implements it.**
  - Witness integers are bigints, and fields come from a modulus.
  - Assertions are checked.
  - Hints run their block.
- **Tests:** each fixture's Rust result equals the result the Lean program states.
- **Use in mavros tests:** the mavros tests can use it as the reference that
  witness generation is compared against.

Done when: every fixture evaluates in Rust and agrees with Lean.

## Settled scope

- The preimage is 32 bytes. The source stays generic in the length.
- The digest is the return value. No `assertEq` op is needed.
- No visibility in Freigen: no public/private markers in the DSL, the AST or the
  grammar. Mavros decides for now; this gets designed later.
- End to end includes proving and verifying with ProveKit. That work is on the
  mavros side (their L6); Freigen's part ends at a correct fixture.
