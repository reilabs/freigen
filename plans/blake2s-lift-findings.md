# Findings: lifting the BLAKE2s compression function

The BLAKE2s compression function `F` (RFC 7693, 3.2) is in
`freiwire/Freiwire/Circuit/Examples/Blake2s.lean`:
- 10 rounds in a counted loop, each choosing its message words through
  `sigma` at the round counter;
- 8 `G` calls per round, updating the state with `v.set`.

It lifts with the default limits, in about 17s. `srcBlake2s32` wraps it into
BLAKE2s-256 of 32 bytes, printed as the `blake2s_32` fixture (1102 lines),
which matches `hashlib.blake2s`, checked outside the repo (see "No way to run
circuits").

A first attempt was aborted: it only went through with raised heartbeat and
recursion limits and with the source bent around the slowness. This file
records the root causes found since, and what is still missing.

## Performance: root causes

### Fixed in the lift macro (`Freigen/Ast/Macro.lean`)

1. **Failing pattern matches unfolded everything in datatypes' namespaces.**
   - Static entries are matched with `matchDefEq`, whose unfolding predicate
     walked a constant's name prefixes. It accepted the constant if any prefix
     was a type.
   - So everything in `Array`, `Nat`, `List`, `BitVec`, `Fin` and `Vector`
     was unfoldable. The rule "type synonyms (`Circuit P`) are seen through"
     was only meant for `Circuit`.
   - Effect: when the array pattern `?xs[?i.toNat]` was tried on a numeral
     vector read `v[11]`, unification did not fail fast. It unfolded the read
     to `List.get`, then tried `BitVec.toNat ?i =?= 11` through `Fin.cast`.
     That ended in `2 ^ 32 =?= v.toArray.toList.length`, unfolding `Nat.pow`
     one multiplication at a time.
   - Each failure grew with the reads before it: lifting `round` with 2, 3
     and 4 `G` steps took 1.9s, 6.2s and 73s.
   - Fix: the namespace walk is kept only for:
     - the listed constants;
     - instances (their `_aux` methods, such as the monads' `bind`);
     - type-synonym *definitions* (`Circuit`, whose namespace holds the DSL's
       operations).

     Instances, projections and reducible constants are still unfolded
     themselves.
   - Lifting `round` now takes 1.4s, 1.8s and 2.1s for 2, 3 and 4 steps.
   - The "vector entry before array entry" ordering was a symptom of this
     bug and is gone.
2. **Every `let` re-checked the whole rest of the certificate.**
   - `bindLet` assigned the premise `hk` with `RuleInst.set`, which unifies
     its type with the type of the certificate built for the rest of the body.
   - Both types are `ExprCert … (remaining AST) …`, equal except for how types
     are spelled (`(model P).V (Tp.base (wint 32))` in rules, `Context.WI P 32`
     from the source).
   - So unification could not take its "syntactically equal" shortcut, and
     descended through every nested continuation lambda. That means recursion
     depth linear in the rest of the body ("maximum recursion depth" at about
     40–60 levels per `G` step) and quadratic time.
   - Fix: the premise is assigned directly. Its type matches by construction,
     and the kernel checks the certificate.

### Lean core, avoided in the source

3. **`get_elem_tactic` is slow inside `do` blocks.** Lean's range extension
   (`Init/Data/Range/Polymorphic/GetElemTactic.lean`) runs first for every
   bounds proof. It does nine `rw [Std.R*.mem_iff] at *` over every
   hypothesis in scope, and a `do` block has many.
   - With `hm : r ∈ 0...<10` in scope, one rewrite succeeds and `omega` does
     more work on top.
   - Measured: 4.1s for the loop with 8 `G` steps, 2.1s without `hm`.
   - `Blake2s.lean` adds a `local macro_rules` that tries `decide` first,
     which proves a numeral index into a fixed-size vector at once. With it,
     the loop takes 0.2s.
   - Worth reporting upstream.
4. **Index proofs by tactic inside dependent binds make the `do` elaborator
   exponential.**
   - `Circuit.intConst c` has a type that mentions `c`.
   - When `c` is `iv[k]`, its bounds proof is a tactic block, elaborated
     late. So each bind's type holds a pending metavariable, and Lean's new
     `do` elaborator ("do element elaborator" in `profiler`) roughly doubles
     its work per such bind.
   - Each pass also costs in proportion to what is in scope, such as the
     160-entry `sigma` table.
   - Measured: 0.17s, 0.45s and 1.52s for 2, 4 and 6 binds, and running out
     of memory with all 8 and a `decide` after them.
   - With term-mode proofs: 0.115s. The source now writes the IV words as
     literals.
   - The out-of-memory with `decide +revert` after the binds (first attempt)
     was this too. Not reproduced in plain `Id` with a simple dependent type,
     so the exact trigger inside Lean is not pinned down. Worth a minimal
     repro for upstream.

### Remaining

5. **`bindLet` is quadratic in the body length.**
   - Each `let` wraps the certificate of the whole rest of the body
     (`mkLetFVars #[y] p`), traversing a term the size of the rest. A plain
     `p.abstract #[y]` costs the same.
   - This is 6.3s of the compression function's 17s, over 511 `let`s.
   - `builtinSucceeds` is another 1.3s.
   - Fixing this needs a different way to bind atoms in the certificate.
   - **Limit raised until then.** `liftedBlake2s32` in `Blake2s.lean` needs
     between 200k and 250k heartbeats, over the default 200k, so it runs under
     `set_option maxHeartbeats 300000`. Removing that option is part of this
     fix.
   - The cost depends on what was lifted before in the same file, though the
     result doesn't: after `liftedCompress`, the same lift fit under 200k and
     printed the identical program. It isn't the earlier lift's lemmas being
     reused (only `liftedCompress.ast` and `.cert` were added); some cache
     carries over, not pinned down. So the limit was only hidden while the
     helpers were lifted and printed too.

## Missing lift features

- **Global constants.** Fixed: `using [...]` accepts pure definitions, of one
  argument or a constant, lifted as `define`s like the monadic helpers
  (`ExprCert.appPure`, `ExprCert.appConst`). `sigma` and its bounds lemma are
  global. Limits: a pure helper may not take implicit parameters (they can't
  be inferred from effects), must return an object type, and is defined in
  the entry point's context.
- **Destructuring.** `let (a, b, c, d) ← G …` fails with "pattern matching
  (including destructuring) is not supported". Workaround: `.1`, `.2.1`, …
  projections.
- **Non-monadic `if` as a value.** `x ^^^ if f then 0xFFFFFFFF else 0` fails
  with "unsupported value". The `Bool` last-block flag is therefore a monadic
  `if` choosing between two witness constants.
- **A monadic `if` followed by more code becomes a join point closure** in
  the lifted AST. Fixed for output: freiwire's `Lift.emit`, the path to mavros and
  the one the Rust fixtures are printed with, runs `Program.joinPoints` before
  printing. The default printer (`Program.pretty`) still prints the raw AST.
  The lifted `ast`/`cert` are still the unjoined program; the joined one is
  correct by `ProgramCert.joinPoints`, given `Program.Wf`, which nothing
  proves for the lifted programs yet. `Blake2s.lean` states this for the
  printed program (`blake2s32_emit_correct`) with `Program.Wf` as a
  hypothesis: `ast_wf` reaches the maximum recursion depth on it, both
  through its `simp only` unfolding and with `delta` instead. Proving `Wf`
  at this size needs a different tactic, or `Wf` established by the lift.
- **Bounds checks on `toNat`.** `if h : i.toNat < n` doesn't lift ("no builtin
  decides the condition"). Only `if h : i < n` on `BitVec`s does.
- **Numerals in hints are elaborated as `Nat` casts.** `1 - ins[0] * inv`
  elaborates `1` as `↑(1 : Nat)`. `fNatCast` now handles it. Recorded in case
  other places hit the same pattern.

## No way to run circuits

Nothing executes a `Circuit` or a lifted freiwire AST:

- `Freiwire/Circuit/Semantics.lean` has the start of a concrete context
  (`WI := BitVec`), but its interpreter is commented out.
- The `freigen-ast` interpreter is milestone M5 and doesn't exist yet.

Until one of them exists, fixtures are checked only by hand: `blake2s_32` was
run by a throwaway Python evaluator of the printed program against `hashlib`.
Nothing in the repo tests it.

## Suggested order

1. Decide which missing features to implement rather than avoid. Candidates:
   - destructuring;
   - non-monadic `if`.
2. Add an interpreter (a concrete Lean context, or the Rust M5 one), and test
   `srcCompress` against RFC 7693's known answers.
3. If lift time matters: the quadratic `bindLet` (5).
4. Upstream: the `get_elem_tactic` range extension (3), and a minimal repro of
   the `do` elaborator blow-up (4).
