# Follow-ups to the Lean v4.37.0-rc2 bump

## Context

Branch `bump-lean` moves both packages (`.` and `freiwire/`) from
`v4.31.0-rc1` to `v4.37.0-rc2`, with Mathlib on master. The port needed some
stopgaps, and the changelogs from 4.32 to 4.37 add features this project
could use. This file lists both, easy and localized items first. We work through the
items one at a time, and each item is its own PR.

We decided to stay on 4.37 rather than drop back to 4.36.0. The only bug
unique to rc2, the match-equation bug in item 10, has small documented
workarounds, and 4.37's changes line up with items 2 and 3.

## Stopgaps currently in the tree

Each of these has an item below that removes it.

| Where | What | Removed by |
|---|---|---|
| `Freigen/Ast/Defs.lean` (`Expr.denoteCo`), `Freigen/Eff.lean` (`Step.Tag`) | rc2 match-equation workarounds | 10 |

---

## 1. Remove the port stopgaps — DONE

- **SHA256 `do` legacy flag.** `RoundState` was a nest of `MProd` that copied
  the old elaborator's loop-state encoding. Making it nested `Prod`, the new
  encoding, makes `structured_eq` hold by `rfl` again. All three
  `backward.do.legacy` flags are gone.
- **ECDSA transparency flag.** In `materializeMultiples_sound`, a
  `dsimp only [Fin.getElem_fin, Vector.getElem_mk, List.getElem_toArray,
  List.getElem_cons_succ, …]` after `fin_cases` reduces the vector lookup,
  including inside the `Decidable` instances. `simp_all` then closes the goals
  without the `respectTransparency.types` flag.

## 2. Port `mvcgen` to `vcgen` — DONE

`vcgen` works only on `Std.WP` triples, so this was a port of the program
logic, not of the tactic. `Nondet` is now a `PredTrans Prop EStack⟨⟩` with a
`Std.WP.WPMonad` instance. The `Sound`/`Complete` interp specs and
`Spec.vector_ofFnM` are restated in `Std.WP`, and every triple uses plain
`Prop` pre/postconditions (`⦃True⦄ x ⦃fun r => p⦄`). Writing `⌜p⌝` at `Prop`
means `if p then ⊤ else ⊥`, which is not `p`. No `Std.Do` or `mvcgen` use
remains.

Per-file `lake env lean` time with dependencies prebuilt (wall / CPU in seconds):

| File | Before | After |
|---|---|---|
| `Correctness/U` | 7.2 / 3.7 | 3.7 / 3.8 |
| `Correctness/Completeness` | 3.2 / 2.2 | 3.1 / 2.6 |
| `Gadgets` | 4.0 / 3.3 | 3.6 / 3.2 |
| `Examples/P256` | 5.2 / 1.8 | 3.8 / 1.3 |
| `Examples/Modular` | 13.4 / 39.5 | 13.0 / 39.1 |
| `Examples/Sha256/Proofs` | 5.8 / 12.1 | 4.5 / 10.7 |
| `Examples/P256/Lemmas` | 81.7 / 82.6 | 5.0 / 6.5 |
| `Examples/EcdsaP256/Lemmas` | 71.3 / 87.2 | 44.4 / 58.2 |

The old cost was not VC generation. `mvcgen` spent about 0.6s in P256/Lemmas,
but its automatic discharge (`mvcgen_trivial`, which tries `assumption` and
`trivial` on every VC) took about 52s on failing matches that unfold the large
P256 constants. `vcgen` has no such search. The replacement, `vcgen_trivial`
(`Freiwire/F2Z/Nondet.lean`), only tries reducible matches against hypotheses
and up to four conjunction projections. The ~30s still spent on tactics in
EcdsaP256/Lemmas comes from hand-written `first | exact … | assumption` chains
and `simpa`; `vcgen` itself takes 0.56s there.

Porting notes for future proofs:
- `vcgen [f]` does not unfold `f` under `Sound.interp`. Write `unfold f` first.
  A `have`/`let` in the program blocks spec lookup: use `dsimp only`, or
  `lift_lets; extract_lets` when zeta-reduction would duplicate a large term
  (`materializeMultiples`).
- VCs arrive with their hypotheses already introduced, and a conjunctive
  postcondition becomes one VC per conjunct. Bound variables come from the specs'
  binder names (`a`, `value`), and only the last one is accessible. Prefer
  `rename <type> => x` over positional `rename_i`. Renaming the accessible one
  makes the previous shadowed hypothesis accessible again.
- Spec arguments fixed only by the postcondition (`k`, `q` in
  `addComplete_multiple_*`) become separate goals. Other goals mention them as
  metavariables until one of those goals assigns them.
- A hint call leaves `∃ values, … ∧ wp …`. Finish it with
  `apply wp_of_triple; vcgen`.
- Postconditions are elaborated before the program, so a binder's type may still
  be unknown when `<` elaborates. Write `(base.modulus : Int)`.
- `vcgen`'s internal simp turns `Nat.cast` into the raw `NatCast.natCast`, which
  `omega` does not recognize; fold it back first (`natCast_eq_cast` in
  EcdsaP256/Lemmas).
- `vcgen` is still experimental: each file sets `experimental.vcgen true`.

## 3. Update `Freigen/Ast/ROADMAP.md` for the 4.37 semantics — DONE

The ROADMAP is rewritten against what the 4.37 elaborator and lifter actually
do, checked by lifting test programs:

- **Recursion (ROADMAP item 1).** Structural recursion compiles to
  `Nat.brecOn`. Well-founded recursion compiles to an `@[irreducible]` `f`
  defined through `f._unary` and `WellFounded.fix` over packed arguments. In
  both cases `f.eq_def` states the body as written, with recursive calls and
  `have` bindings, so the planned macro support works from the equation lemma
  instead of recognizing the compiled form. The function certificate is proved
  by `f.induct`, which gives one induction hypothesis per recursive call and
  is generated for both kinds. Recursors written directly (`Nat.rec`, folds)
  get shape lemmas instead.
- **Loops with several mutable variables (ROADMAP item 2)** already lift. The
  state is a nested `Prod`, which goes through `pair`/`fst`/`snd`. This is
  pinned by `liftedTwoVars` in `Freigen/Ast/Examples/Loop.lean`.
- **Join points with several arguments** are still unsupported. Their shape is
  curried (`fun __r a b => …`, called as `jp () a b`), not a tuple as this plan
  assumed. ROADMAP item 3 now describes the actual shape.
- **`while`/`repeat`** do not use `whileM`. They elaborate to `forIn` over
  `Lean.Loop`, which is `repeatM`. Its unfolding lemma needs a `MonadTail`
  instance for `Src`, and ROADMAP item 2 now lists this.
- **Fragility.** `Freigen/Ast/Examples/ElabShapes.lean` pins, with
  `#guard_msgs`, the elaborated forms the lifter relies on: nested-`Prod`
  loop state, curried join points, `break` without `else`, and `Lean.Loop`
  for `while`.
- The strong (co)induction note did not apply. The only
  `@[partial_fixpoint_monotone]` lemmas (`IxPoly/Defs.lean`,
  `CompM/Examples/Nondet/SamePrints.lean`) support `coinductive` predicates and
  have nothing to do with the lifter.

## 4. Lake and CI — DONE

- DONE: Mathlib is pinned to the `v4.37.0-rc2` tag (`0c200c9`, 35 commits
  behind the previous `master` pin). The manifest was already committed, so
  this only stops `lake update` from drifting onto `master`.
- DONE: both CI build steps pass `--fail-fast` (lean-action `build-args`).
- DONE: both CI build steps also pass `--wfail` (after item 5). `lake lint`
  is not set up: neither package has a lint driver.

## 5. Clean up the remaining warnings — DONE

Both packages build with `--wfail` (the core had none; `freiwire` had 135).
Unused simp arguments and variables were removed by a script that reads
`lake env lean --json` spans. The rest were fixed by hand:
- No-op tactics removed. Linter-message traps: "`all_goals` can be removed"
  means one goal is left (drop the combinator, keep the tactic); "`simp`
  already closes the goal" on `simpa … using h` means `simp … at h`; a
  needed `| skip` fallback is flagged, so write `try first | …`.
- `exponentiation.threshold 262` in P256/Lemmas lets `norm_num` decide the
  `2 ^ 262` bounds; two `native_decide`s became unnecessary and were removed.
- `linter.concreteInstances` is off in `Circuit/Examples/Sha256.lean`: its
  `Context P` is abstract on purpose.
- The aesop warning at `EcdsaP256/Lemmas.lean:1307` was already gone.

## 6. Move off legacy ranges — DONE

Every `[a:b]` loop and term, and every `Std.Legacy.Range` in the F2Z loop rules, is now a
`Nat` `a...<b` (`Std.Rco Nat`). Most of it was mechanical: `forIn'_eq_forIn'_range'` becomes
`Std.Rco.forIn'_eq_forIn'_toList`, and `mem_of_mem_range'` becomes
`Std.Rco.mem_toList_iff_mem.mp`. Membership is a pair (`lo ≤ i ∧ i < hi`), not the legacy triple,
so `h.2.1` becomes `h.2` and `⟨le, lt, rfl⟩` drops its `rfl`. Three things in
`Freiwire/F2Z/Nondet.lean` make the rest go through unchanged:
- `Std.Rco.toList_nat` and `ForIn.toList_rco_nat` (`@[simp, grind =]`) rewrite a `Nat` range's
  list to `List.range' m (n - m)`. Core simp-normalizes legacy ranges this way but not `Rco`, so
  without them `vcgen`'s loop VCs (`hsplit : ForIn.toList (0...n) = pref ++ cur :: suff`) and
  `simpa using hi` bound proofs get stuck.
- A `get_elem_tactic_extensible` rule proves `xs[i]` bounds from `h : i ∈ lo...<n` directly. Core's
  `Rco` rule goes through `omega`, whose proof captures every hypothesis, including the loop
  accumulator. `wfgen` then cannot abstract the loop body over the index (`?inputL a h`), and its
  `apply` times out.
- `Std.Rco.mem_upper` (`@[grind →]`) replaces `Membership.mem.upper`.

`Rco.toList` does not reduce by `rfl` the way `List.range'` does. Proofs that unrolled a concrete
loop by `rfl` (the FastWitgen trace lemmas, `structuredWitgen_eq`) now use a small induction over
the list, or a congruence through `List.forIn'_congr`. Four `native_decide`s on range lists became
`Std.Rco.toList_nat`, and one on a range membership became a direct proof.

## 7. Revisit the `@[implicit_reducible]` markings — DONE

Merged as #36. The markings became opaque defs with proper APIs, rather than
unfolding. Only `language` in `Freigen/Ast/Examples` keeps the marking: it is
a `Language` value whose projections must compute, and as an `abbrev`,
instance search indexes through the literal and loses
`Eff.Spec (L.denote M)`.
- Carrier values (`TauCarrier.mk : Tau γ`, raw `Sum.inl e`, `HintEff.fail`)
  block generic lemmas (`map_hasOp`, `hasOp_bind`, `Free.interp_op`) at
  implicit transparency. Fixes: dedicated lemmas proved once by an explicitly
  instantiated `rw` (`map_tau`, `map_fail`, `tau_bind`, `fail_bind`);
  `@[match_pattern, reducible]` smart constructors in the type's namespace
  (`Eff.Sum.inl/inr`; F2Z `Eff.assertR1C/f2z/hint/fail`); `@[elab_as_elim]`
  eliminators (`Eff.casesConstraint/casesHint`).
- `Tau` must not get a γ-indexed constructor. `M.childAt` compares tags by
  K-reduction, so a γ inside a tag makes `rfl` evaluation exponential in tree
  depth (`approxWith … 20`: from under 8k heartbeats to about 1M).
- `CompM` got a `run`/`mk`/`ext`/`run_exact`/`run_bind`/`run_pure` API.
  `RawFree` and `IxPoly.Obj` are `abbrev`s (representations), `FnRef` is
  `@[reducible]`, and the `Context` projections are `instance_reducible`.
- P256 `base` is opaque. `base.modulus = baseModulus` must not be a simp
  lemma: it rewrites `ZMod` types but not the instances inside them.

## 8. Use newer `grind`, `bv_decide` and kernel `decide` — DONE

No `native_decide` or `bv_decide` is left (59 and 5 before). Every
Freigen/Freiwire declaration now depends only on `propext`, `Quot.sound`
and `Classical.choice`, apart from the three declared primality axioms
(`baseModulus_prime`, `scalarModulus_prime`, `p_prime`), which are out of
scope here.
- 51 `native_decide`s were plain `decide` all along (`Nat` bounds on big
  literals; the kernel's `Nat` is GMP-backed), at no cost.
- `decide +kernel` checks the three curve facts (`curve_discriminant_ne_zero`,
  the generator-on-curve check, `generator_order`): about +5s for
  `P256/Reference`, +15s for `EcdsaP256/Lemmas`.
- `decide_cbv` (it evaluates by rewriting with equation lemmas and
  `@[cbv_eval]` rules, using only the standard axioms) handles code the
  kernel cannot run. `Rco` loops use `WellFounded.extrinsicFix`, which is
  stuck on `Classical.choice` in the kernel. The SHA test vectors need
  `maxRecDepth 2000`; SerializationTest needed `appendVarNat` to go from
  `partial` to `termination_by n`, since `partial` is opaque even to `cbv`.
  `decide_cbv` runs out of simp steps on Mathlib `ZMod`/Weierstrass code, so
  the kernel is better there. Cost: about +4s and +10s.
- The four SHA sigma `bv_decide`s never reached the SAT solver
  (`bv_normalize` closed them) and are `rfl`. The 32 `reverseBits32` bit
  cases use `simp`.
- `grind` replaces 8 hand-written UInt/BitVec proofs of 3–12 lines (the
  `uint64Sum*_toNat` family, the `uint64_shift*` lemmas, `WF.ArgsEq.three`).
  Swapping every proof for `grind` in the SHA fast-witgen files, `Sha256/Proofs`,
  `Gadgets` and `U` found no other multi-line proof it closes. The
  BitVec-heavy files take 3–6s each, so there is no build time to win there.

## 9. Adopt the module system (core, then `freiwire`) — DONE

All 111 files (48 core, 60 `freiwire`, the umbrella, `Main` and the bench) are `module`s, and
`allowNonModules` is gone. Every import is `public import`. A proof-only change in
`Freigen/Iso` (the root) now rebuilds one module instead of the whole tree.
- **Exposure.** Definitions files whose bodies other files unfold, evaluate or compile against
  use `@[expose] public section` (45 files): the IxPoly/Eff/ITree/Free/CompM foundations, the
  AST definitions and certificate/relation specs, the circuit DSL and `Lift`, the F2Z
  semantics, gadgets and WF/U specs, every circuit `Impl`/`Reference`, and the SHA
  fast-witgen trace chain. Other files use `public section` plus 23 per-definition
  `@[expose]`s. Theorem proofs are never exported, so editing one never rebuilds dependents.
- **Forced exposure.** The compiler needs the bodies of type-level definitions (`NoEff`,
  `Sum`, `Step`, polynomial constructions, a `ZMod` modulus `P`), and `match`/instances need
  them too, even in the same file. Instance bodies and public theorem *statements* elaborate
  in public scope: they cannot mention `private` names, and a term-mode `:= rfl` on a public
  theorem needs everything it unfolds exposed (`by rfl` does not). Private helpers used by
  exposed definitions became public; leaf examples keep theirs.
- **Public-scope elaboration.** A few `by` blocks inside exposed bodies or theorem
  statements now run before their metavariables are solved ("goal contains metavariables");
  fixed by stating the missing argument (`fun i : Fin n =>`, `{left right : Vector _ 768}`,
  the coordinates in `pointOfCircuit`).
- **`#eval`/`#guard`** in a module needs the evaluated code's modules as `meta import`s.
  Metaprograms are `meta section`s with `meta import Lean` (`Ast/Macro`, `WFGen`,
  `WFTactic`); unexpanders are `meta def`.
- **`lift_program`** adds `foo.ast` with `forceExpose` (other modules unfold and evaluate
  it), and its sources, helpers and wrappers must be `@[expose]` when they come from
  another module; its error says so.
- **Upstream opacity.** Std does not expose `PredTrans.apply`/`mk`, and Init does not expose
  `StateT.failure` or the `Unit`/`Prop` lattice instances. `Nondet` is now defined with the
  `Assertion`-derived orders that `WP` uses, and has `apply_pure`/`apply_bind`/
  `apply_chooseWhere`/`apply_choose`/`apply_assert`/`apply_abort` computation lemmas;
  `Semantics.run_failure` covers `StateT.failure` (via `import all Init.Control.State`).
  `F2Z/TreeMap` uses `import all Std.Data.Internal.List.Associative` for the Std internals
  it proves lemmas about, and imports `Std.Data.ExtTreeMap.Lemmas` explicitly (it used to
  arrive transitively through `import Lean`).
- `SerializationTest` uses `import all Freiwire.F2Z.Serialization`, so the serializer's
  helpers stay private.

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
`lean-toolchain` change plus re-pinning Mathlib (item 4).
