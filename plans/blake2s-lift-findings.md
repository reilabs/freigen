# Findings: lifting the BLAKE2s compression function (aborted attempt)

On 2026-12-08 I tried to write the BLAKE2s compression function `F` (RFC 7693,
3.2) in the circuit DSL and lift it. I aborted the attempt and removed it from
the tree. This file records what it ran into. The workarounds I used are listed
here, but none of them is in the tree.

## What stays in the tree

- **Loops without a closure.** `Expr.forRange` splices the loop body in with
  `Expr.bind` instead of calling it as a local function. It is proved with
  the new `ExprCert.bind`, plus `Eutt.symm` and `Eutt.bind_left`.
- **Vector access at runtime indices.**
  - `vecGet n : [vec n a, int 32] → a` and `vecSet n : [vec n a, int 32, a] →
    vec n a` reject an index out of bounds.
  - Source written `v[i.toNat]'h` or `v.set i.toNat x h`, with `i : BitVec 32`,
    lifts to them directly.
  - A numeral index (`v[0]`, `v.set 0 x`) lifts to an `int 32` literal, then
    the builtin, through `ExprCert.vecGetNat` and `ExprCert.vecSetNat`.
  - Rust has `Builtin::VecGet` and `Builtin::VecSet`.
- **Constants as wires.** `wOne` (the constant wire), `fNatCast` (numerals
  cast from `Nat`) and `wNSMul` (`n • w`) all lift.
- **Fixtures.** `rust/fixtures/freiwire` has `cube`, `select`, `is_zero`,
  `byte_sum`, `pow8` and `blake2s_mix` (a single `G`).

## The attempt

**Structure.**
- `round` was a `define` taking `(v, m')`, where `v` is the 16-word state and
  `m'` the message already permuted. It ran 8 `G` calls, updating `v` with
  `v.set` at numeral indices.
- `srcCompress (h, m, t, f)` set up the initial state as witness constants
  (`intConst`).
- It then ran `for r in 0...<10`. Each iteration picked `m[sigma[r][k]]` with
  `vecGet` at runtime indices and called `round`.
- Finally it computed `h[i] ^ v[i] ^ v[i+8]`.

**Result.** The lift went through and printed 825 lines (5 `define`s, one
loop), but only with the workarounds below. Nothing checked that the output
is BLAKE2s: there is no interpreter (see the last section).

## Performance problems (not diagnosed)

These are open. The workarounds made the build pass but explain nothing.

1. **`decide` after monadic binds runs out of memory.** In the source, this
   proof placed after the `intConst` binds made Lean exceed about 7 GB (exit
   137):

   ```lean
   have hσ : ∀ r (hr : r < 10) k (hk : k < 16), ((sigma[r]'hr)[k]'hk).toNat < 16 := by
     decide +revert
   ```

   - The same `have` placed directly after `let sigma`, or in a tiny
     definition, takes about 8s.
   - Workaround: move it up. Cause unknown.

2. **Reassigning a mutable variable repeatedly times out in elaboration.**
   With `let mut v` reassigned 8 times inside a `for` body (8 `G` steps, each
   followed by `v := (((v.set …).set …).set …).set …`), elaboration hit the
   200k-heartbeat limit. With one step it was fine.
   - Workaround: move the 8 steps into a `define` using shadowed `let`s.
   - Suspect: the do elaborator's handling of the loop state. Not profiled.

3. **`srcCompress` needs `maxHeartbeats 2000000` to elaborate.** It takes
   about 38s. Not profiled.

4. **Lift time grows steeply with the number of `G` steps.**
   - Measurements for `round` with 1, 2 and 3 steps: about 1s, 3s and 26s on
     top of a 7s baseline.
   - Profile: almost all the time goes to failed matches of the `int 32`-index
     patterns (`?v[?i.toNat]`, the array entry and the vector entry) against
     numeral accesses like `v[2]`.
   - Each failure unfolds the `Vector` `GetElem` instance to `Array`, then to
     `List.get`, through the chain of earlier `v.set`s. So each failure costs
     more than the previous one.
   - Root cause: static entries are matched at default transparency
     (`matchDefEq`), so a failing match can unfold a lot.
   - A fix I tried and reverted: when the index is a numeral, try the numeral
     entries first. This brought 3 steps down to about 11s.
   - **The entry order that stays in the tree is the same kind of fix**: the
     vector entry comes before the array entry, because matching the array
     pattern unfolds a vector access into an array access. The proper fix is
     probably matching entries at reducible transparency.

5. **The full `round` still needed more after fix 4.** It needed
   `maxHeartbeats 0` and `maxRecDepth 20000` (it failed with "maximum
   recursion depth"). The depth suggests recursion over the shadowed `let`
   chain, or over a term growing with it. Not diagnosed.

6. **Lifting `srcCompress` took about 95s** with `maxHeartbeats 4000000`.

## Missing lift features (routed around in the attempt)

- **Global constants.** A reference to a global value (`SIGMA`) fails with
  "unsupported value". Listing it under `ops [...]` doesn't help.
  - Workaround: write the 10×16 table inline in the source, and prove its
    bounds with `decide +revert` on the local copy.
  - A global `sigma_lt` lemma proved about an identical global `SIGMA` needed
    defeq between the two tables, and that timed out.
- **Destructuring.** `let (a, b, c, d) ← G …` fails with "pattern matching
  (including destructuring) is not supported". Workaround: `.1`, `.2.1`, …
  projections.
- **Non-monadic `if` as a value.** `x ^^^ if f then 0xFFFFFFFF else 0` fails
  with "unsupported value".
- **A monadic `if` followed by more code becomes a join point closure** (a
  local `fn`/`fun`/`app`) in the printed program. The join point pass exists
  (`Program.joinPoints`) but is not run before printing. A last-block flag
  passed as a `Bool` triggers this.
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

Until one of them exists, a BLAKE2s fixture can't be checked against test
vectors.

## Suggested order

1. Make entry matching cheap on failure, probably by matching at reducible
   transparency. Then drop the "vector entry before array entry" ordering.
2. Profile problems 1–3 and 5 above, with `trace.profiler` and `diagnostics`.
3. Decide which missing features to implement rather than avoid. Candidates:
   global constants, running the join point pass before printing,
   destructuring.
4. Add an interpreter (a concrete Lean context, or the Rust M5 one), then
   retry BLAKE2s with known-answer tests.
