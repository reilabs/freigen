# Follow-ups to the Lean v4.37.0-rc2 bump

## Context

Branch `bump-lean` moves both packages (`.` and `freiwire/`) from
`v4.31.0-rc1` to `v4.37.0-rc2`, with Mathlib on master. The port needed some
stopgaps, and the changelogs from 4.32 to 4.37 add features this project
could use. This file lists both, highest priority first. We work through the
items one at a time, and each item is its own PR.

We decided to stay on 4.37 rather than drop back to 4.36.0. The only bug
unique to rc2, the match-equation bug in item 10, has small documented
workarounds, and 4.37's changes line up with items 2 and 3.

## Stopgaps currently in the tree

Each of these has an item below that removes it.

| Where | What | Removed by |
|---|---|---|
| `freiwire/.../Sha256/{Impl,Proofs,Model}.lean`: `permCircuit`, `structured`, `perm` | `set_option backward.do.legacy true in` | 1 |
| `freiwire/.../EcdsaP256/Lemmas.lean`: `materializeMultiples_sound` | `set_option backward.isDefEq.respectTransparency.types false in` | 1 |
| `freiwire/lakefile.lean` | `allowNonModules := true` | 4 |
| `Freigen/Ast/Defs.lean` (`Expr.denoteCo`), `Freigen/Eff.lean` (`Step.Tag`) | rc2 match-equation workarounds | 10 |
| about 20 type-level defs | `@[implicit_reducible]` | 5 (maybe) |

---

## 1. Remove the port stopgaps

**SHA256 `do` legacy flag.** The proofs `structured_eq` and `hroundRaw` relied
on `rfl` between two `do` blocks. That holds only under the old elaborator, so
`permCircuit`, `structured` and `perm` are pinned to it. The benchmarked
`permCircuit` therefore still uses the old `MProd`/`forIn` encoding.
- Restate the proofs so they do not need the two `do` blocks to elaborate to
  the same term. Prove a `forIn'` or step lemma, or go through `vcgen` (item 2).
- An attempt that changed `for hi : i in [16:64]` to `for i in` broke the
  `mvcgen` invariants. The range form matters; see item 7.
- Done when: the three `set_option` lines are gone and `lake build` passes.

**ECDSA transparency flag.** After `fin_cases i`, the `Decidable` instance of
each `ite` still holds the unreduced `#v[…][⟨k, _⟩]` while `simp` rewrites the
condition. Since 4.33 the two no longer agree at `implicit` transparency, so
`simp_all` fails with "max steps" or leaves goals open.
- Options: rewrite the table lookup (for example with `Vector.getElem_mk` or
  `List.getElem_cons_succ`) before `fin_cases`, state the per-index facts via
  `Fin.forall_fin_succ`, or use `decide := true` / `split_ifs` before
  `simp_all`.
- Open question: this proof passed before the merge with main (#24), and #24
  only renamed things in this file. Find out what upstream change exposed it.
- Done when: the `set_option` is gone.

## 2. Port `mvcgen` to `vcgen`

`mvcgen` is deprecated since 4.35, and `vcgen` replaces it. Upstream measured
0.32s against 66s on one benchmark. There are about 160 uses: Modular 47,
EcdsaP256/Lemmas 43, P256/Lemmas 30, Sha256/Proofs 19, Gadgets 9, P256 7,
Correctness/U 4. These are also the slowest files in the build.

- The invariant syntax changed. This is not a search-and-replace.
- 4.37 adds `vcgen +jp` for join points. Check whether it helps the Freigen
  AST lifter's join-point programs.
- Start with the smallest file, `Correctness/U.lean`, to learn the
  differences, then Gadgets, then the large files.
- Record build time per file before and after.
- Done when: no `mvcgen` deprecation warnings remain.

## 3. Update `Freigen/Ast/ROADMAP.md` for the 4.37 semantics

- **Item 1 (recursion).** 4.37 redefined `WellFounded.fix` (#14892) and keeps
  `have`/`let` in `f.eq_<i>` (#16208). The plan to recognize
  `WellFounded.fix` without unfolding it must target the new shape. 4.35's
  strong (co)induction and `monotonicity_by` may replace hand-rolled
  `partial_fixpoint` monotonicity proofs.
- **Item 2 (multi-variable loops).** The new `do` elaborator packs `let mut`
  state as nested `Prod`, not `MProd`. That removes the blocker "needs a
  representation of `MProd` as nested `prod`", so multi-variable loops may
  reflect straight to `pair`/`fst`/`snd`.
- **`while`/`repeat`.** These now go through `whileM` (4.31), which has an
  unfolding lemma, so general loops are provable. Consider supporting them in
  the lifter.
- **Fragility.** The lifter depends on the elaborator's output shape: the join
  points' `(__r, a)` argument order and the inlining of `break` into the
  branches. Add `#guard_msgs` goldens that pin these shapes so the next
  elaborator change fails loudly.
- Done when: ROADMAP items 1 and 2 are rewritten against the new semantics.

## 4. Adopt the module system in `freiwire`

Mathlib is built for the module system. Today every `freiwire` file imports
it as a plain file, and only `allowNonModules := true` keeps Lake from
emitting gigabytes of warnings, which OOM-killed the build on a 7 GB machine.

- Add `module` / `public import` file by file, starting from the leaves.
- This should give smaller rebuilds through clearer import boundaries.
- Decide whether the core `Freigen` package should follow. It has no Mathlib,
  so it gains less.
- Done when: `allowNonModules` is removed from `freiwire/lakefile.lean`.

## 5. Revisit the `@[implicit_reducible]` markings

Type-level defs needed `@[implicit_reducible]` so that simp, rw and instance
search see through them (4.33 `respectTransparency.types`, 4.35 instance
search). The marked defs:
- core: `Eff.{Sum,NoEff,Tau,Fail,Step}`, `RawFree`, `Free`, `ITree`,
  `CompM`, `IxPoly.Obj`, `FnRef`, plus `language`/`model` in the examples
- freiwire: `Eff` (twice), `InterpM`, `NoMonad`, `NondetM`, `NoOp`, P256 `base`

For each def, decide whether it should be an `abbrev` (meant to be
transparent) or a structure (meant to be opaque, with explicit instances).
Done when: each marking is replaced or kept with a one-line justification.

## 6. Use newer `grind`, `bv_decide` and kernel `decide`

- Since 4.35 `grind` reduces BitVec/UInt/Fin problems to Nat/Int arithmetic
  and handles shifts, rotates and masks. The 4.37 kernel checks are faster.
  Candidates: the SHA/U32 lemmas and the 409 `omega` calls on BitVec goals.
- `bv_decide` is up to 6× faster (4.34) and can be used inside `grind =>`.
- There are 68 `native_decide` uses, mostly in P256/ECDSA, and each one adds
  `Lean.ofReduceBool` to the trust base. Since 4.35, `Array`/`Vector`
  `map`/`ofFn`/`zipWith` reduce in the kernel across modules, so some may now
  go through `decide`.
- Done when: the `native_decide` count is lower and none of the remaining
  uses can obviously be removed.

## 7. Move off legacy ranges

There are 48 `Std.Legacy.Range` uses and 20 `[a:b]` loops, against 37 new
`a...<b` ranges. The two forms differ in `forIn` vs `forIn'` and in their
membership proofs. That difference is part of why the SHA proofs (item 1)
were fragile. Use `a...<b` throughout, with the `Rco` lemmas already in
`Freigen/Ast/Loop.lean`. Do this together with item 1.

## 8. Lake and CI

- Pin Mathlib in `freiwire/lakefile.lean` to the `v4.37.0-rc2` tag instead of
  `master` for reproducible builds. Check first that the tag exists.
- Make warnings fail CI with `lake build --wfail`, or add `lake lint` (4.31).
  This needs item 9 first.
- Use `lake build --fail-fast` in CI.
- Use `lake samply` (4.36) to profile `sha256_fast_witgen_bench`.
- Re-run the benchmark against the rc1 numbers. This was not done during the
  bump.

## 9. Clean up the remaining warnings

- Unused simp arguments and unused tactics: P256/Lemmas (about 40),
  Sha256 Interpreter and FastCompression, Modular, Modular/Lemmas, Gadgets,
  TreeMap ("Try this").
- 21 "instance assumption `[Context P]` does not contain free variables" in
  `Circuit/Examples/Sha256.lean`.
- aesop "failed to prove the goal after exhaustive search" at
  `EcdsaP256/Lemmas.lean:1307`, inside a `first` combinator.
- `exponent 262 exceeds the threshold 256` in P256/Lemmas.
- Deprecated `List.sum_le_card_nsmul` in Gadgets.

## 10. Report the rc2 bugs upstream, then drop the workarounds

**Match equations on pair indices.** This is a regression in rc1/rc2; 4.36.0
is fine. A match on an indexed family whose index is a pair, with the index
left un-destructured, fails to generate equations with "subst failed:
`x ≍ ctor`". The repro below is reconstructed from notes; re-run it before
filing:

```lean
inductive St : Nat × Type → Type 1
  | done {n R} : R → St (n, R)
  | cont {n R} : St (n + 1, R) → St (n, R)

def step (i) : St i → Nat
  | .done _ => 0
  | .cont _ => 1

example (x : St (0, Nat)) : step _ x = step _ x := by simp only [step]
```

Workarounds in the tree: match the index as `(_, _)` (`Expr.denoteCo`), or
write `fun i => … i.1 i.2` instead of `fun (γ, α) => …` (`Step.Tag`). Once a
fixed release is out, revert both and remove the comment in
`Freigen/Ast/Defs.lean`.

**Pretty-printer panic.** `trace_state` hit `PANIC at Lean.Expr.appFn!` in
`delabStructureInstance` during the port. Get a repro and report it.

**Move to 4.37.0 stable** when it is released. This should be only a
`lean-toolchain` change plus re-pinning Mathlib (item 8).
