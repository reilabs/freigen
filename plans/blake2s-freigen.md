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
- **Integer semantics.** They follow mavros' `int-semantics` exactly, including
  rejections. The mavros side writes down the table and test vectors (D1), and
  M0 makes Freigen's definitions match them.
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

### M0. Grammar v1, and semantics fixed in Lean

**Grammar v1 additions over today's printer:**

| Addition | Form |
|---|---|
| Base types | `(wint n)`, `(int n)` |
| Literals of base types | `(lit (int n) <decimal>)` |
| Witness-integer ops (constraint scope) | `(op (UAdd n) p)`, `USub`, `Xor`, `And`, `Or` on `(prod (wint n) (wint n))`; `(op (UShr n k) x)`, `(op (UShl n k) x)` with a constant shift; `(op (Cast n m) x)`; `(op (ToWitness n) x)` from `(int n)` to `(wint n)` |
| Vectors | `(vecSet i v x)` with a static index; `(vecGetAt v i)`, `(vecSetAt v i x)` with a `u32` index |
| Header | first line `; freigen-sexp v1 <commit>` |

**Receive D1 from the mavros side:** the `int-semantics` meaning of each op above,
and of the pure `Int(32)` ops behind `u32`, plus test vectors generated from the
`int-semantics` crate (operands, width, result or rejection). The meaning covers:
- results and rejections;
- whether `UShl` truncates;
- whether a wrapping add exists;
- what narrowing casts do.

**Fix the semantics in Lean:**
1. **One definition per op.** A module (for example `Freigen/Circuit/IntSemantics.lean`)
   defines each op as a function on `BitVec`, returning `Option` (`none` for
   rejection), for example `uAdd (n) : BitVec n → BitVec n → Option (BitVec n)`.
   This is the only definition: the certificates in M2, `Ast/Eval` and the
   `freigen-circuit` documentation all refer to it.
2. **Change the pure `u32` builtins to match.** `Builtin.denote` (`Ast/Defs.lean`)
   currently wraps and has `x / 0 = 0`.
   - Make `uAdd … uMod` (and the comparisons, if D1 differs) return exactly what
     mavros' pure `Int(32)` ops return, with `none` where mavros rejects.
   - Add explicit wrapping variants if anything needs them.
   - Update the docstring, the lift rules and certificates that depend on the
     old behaviour, the `Ast/Eval` tests, and any printed outputs that change.
     The counted-loop lowering's `uAdd` on the counter must stay provably
     non-overflowing.
3. **Check against mavros.** The D1 vectors become Lean tests (`#guard`) for both
   the new op definitions and the changed `u32` builtins.

Done when:
- grammar v1 is written down, in the crate documentation and in `Ast/Print.lean`;
- the Lean op definitions exist and the `u32` builtins are changed;
- the build is green;
- all D1 vectors pass in Lean.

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
  - The core builtins (`uAdd` … `vecGetAt`) are fixed in the core, as in Lean's
    `Ast.Builtin`. Primitives, ops and base types are injected by the language.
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
- `Base { Field, Wire, WInt(u32), Int(u32) }`.
- `Prim { FAdd, FSub, FMul, FNeg, FInv, WAdd, WSub, WNeg, WScale }`.
- `Ctx { Constraint, Hint }` and `Block { Body }`.
- `Op { AssertR1C, RangeCheck, AssertSpread, Hint{ins,outs}, UAdd, USub, Xor, And,
  Or, UShr, UShl, Cast, ToWitness }`.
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

### M2. Lean DSL and AST extensions

1. **`ctx.WI n`** in `Circuit/Context.lean`, with `ρ.int : ctx.WI n → BitVec n`.
   Assertions can mention integer values. Main's `WI n` parameters are assumed in
   range; mavros' entry wrapper range-checks them.
2. **Witness-integer ops at constraint scope.** Each gets an AST `ConstraintOp`, a
   lift rule, a certificate stating the M0 definition (rejection meaning
   unsatisfiable), and a printer case.
   - Helpers: `wrappingAdd32 = Cast 32 33 ; UAdd 33 ; Cast 33 32`, and
     `rotr k = UShr k ∨ UShl (32-k)` (subject to D1).
3. **Base types `wint n` and `int n`** in `Circuit/Lift.lean`, printed as
   `(wint n)` and `(int n)`.
4. **Literals of base types.** Today `Tp.Lit (.base _)` is empty, which blocks the
   IV, the parameter word, `t`, the final-block mask and `SIGMA`. Add a
   language-level literal hook. The ROADMAP's "field literals" item is the same
   problem.
5. **Vectors:** `vecSet` (static index), and `vecGetAt`/`vecSetAt` with a `u32`
   index and a bound proof.
6. **Print header.**
7. **`freigen-circuit` updated** with each new op and type, and **new fixtures**
   (`add_xor`, `wide_add`, a `wint` counted loop) round-tripping in Rust.

Done when: the build is green, the printed outputs are updated, and the `add_xor`
fixture printed from Lean matches the hand-written copy in the mavros brief
exactly.

### M3. Blake2s in the DSL

**Program shape.** Write it generic in `N`; the first fixture is `N = 32`.
1. Pack the bytes into 16 little-endian `wint 32` words per block (`Cast 8 32`,
   `UShl`, `Or`). Zero padding is static.
2. `h = IV ^ (0x01010000 ^ 32)`.
3. Run `ceil(N/64)` compressions. Each one:
   - sets `v = h ++ IV`;
   - XORs `v[12]` with `t`, and `v[14]` with `0xFFFFFFFF` on the last block;
   - runs a 10-round `u32` loop of 8 `G` calls (one `define` taking and returning
     four words);
   - sets `h[i] ^= v[i] ^ v[i+8]`.
4. Unpack into 32 bytes (`UShr`, then `Cast 32 8`).

**Gaps in the lifting macro**, found by earlier probes: helpers with `Nat`
parameters, `for` over vectors, `++`/`replicate`, structures. Work around them:
- `G` takes nested pairs;
- `v` is indexed with `u32` literals;
- the loops are counted `u32` loops.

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
