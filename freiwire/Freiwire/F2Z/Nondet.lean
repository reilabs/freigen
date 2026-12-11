module

public import Std.WP

public section

namespace Freiwire.F2Z

open Std.WP Lean.Order Std.Internal.Order

/-- Turn a leftover weakest-precondition goal back into a triple that `vcgen` can work on. -/
theorem wp_of_triple {Prog Value EPosts : Type _} [Assertion EPosts] [WP Prog Value Prop EPosts]
    {x : Prog} {post : Value → Prop} {eposts : EPosts}
    (h : Triple x True post eposts) : wp x post eposts :=
  h.le_wp trivial

/-- A `Nat` range as a list, in the `List.range'` form that `simp`, `grind` and `omega` handle.
Core simp-normalizes `Std.Legacy.Range` this way, but not `Std.Rco`. -/
@[simp, grind =] theorem Std.Rco.toList_nat (m n : Nat) :
    (m...<n).toList = List.range' m (n - m) := by
  simp [List.ext_getElem_iff, Std.Rco.getElem_toList_eq, Nat.size_rco]

/-- The list a `for i in m...<n` loop runs over. Core leaves `ForIn.toList_rco` out of the simp
set, so the verification conditions `vcgen` produces for a `Nat` range loop need this. -/
@[simp, grind =] theorem ForIn.toList_rco_nat (m n : Nat) :
    ForIn.toList (m...<n) = List.range' m (n - m) := by
  rw [Std.Internal.ForIn.toList_rco, Std.Rco.toList_nat]

@[grind →] theorem Std.Rco.mem_upper {i lo hi : Nat} (h : i ∈ (lo...<hi : Std.Rco Nat)) : i < hi :=
  h.2

/-- Bounds checks such as `xs[i]` under `for h : i in lo...<n` follow directly from `h`. Core's
extension for polymorphic ranges goes through `omega`, whose proof captures every hypothesis in
scope, including the loop accumulator. `wfgen` then cannot abstract the loop body over the index
alone, and unification times out. -/
macro_rules
  | `(tactic| get_elem_tactic_extensible) =>
    `(tactic| apply Std.Rco.mem_upper; assumption)

/-- Close the verification conditions that `mvcgen` used to discharge on its own: goals that are a
hypothesis or one of the first four components of a conjunction hypothesis, or hold by `rfl`.
Matching is at reducible transparency, so a failed attempt stays cheap instead of unfolding large
constants. Conjunctions are projected rather than split with `cases`, which on goals with many
large hypotheses exhausts memory. -/
macro "vcgen_trivial" : tactic => `(tactic| all_goals try first
  | with_reducible assumption
  | with_reducible rfl
  | exact True.intro
  | with_reducible exact And.left ‹_›
  | with_reducible exact And.right ‹_›
  | with_reducible exact And.left (And.right ‹_›)
  | with_reducible exact And.right (And.right ‹_›)
  | with_reducible exact And.left (And.right (And.right ‹_›))
  | with_reducible exact And.right (And.right (And.right ‹_›)))

/-- Universal nondeterminism as a weakest-precondition transformer. The orders are the ones
`WP` derives from the `Assertion` lattices, so `wp` on `Nondet` is `PredTrans.apply` without
unfolding the lattice instances (which `Init` does not expose). -/
@[expose] def Nondet :=
  @PredTrans Prop EStack⟨⟩ CompleteLattice.toPartialOrder CompleteLattice.toPartialOrder

namespace Nondet

instance : Monad Nondet := inferInstanceAs (Monad (PredTrans Prop EStack⟨⟩))
instance : LawfulMonad Nondet := inferInstanceAs (LawfulMonad (PredTrans Prop EStack⟨⟩))

instance : WPMonad Nondet Prop EStack⟨⟩ where
  toWP _ := { trans x := x }
  pure_le_wp_pure x post eposts := by
    show post x ⊑ PredTrans.apply (pure x) post eposts
    exact (PredTrans.apply_Pure_pure x post eposts).symm ▸ PartialOrder.rel_refl
  bind_le_wp_bind x f post eposts := by
    show PredTrans.apply x (fun a => PredTrans.apply (f a) post eposts) eposts ⊑
      PredTrans.apply (x >>= f) post eposts
    exact (PredTrans.apply_Bind_bind x f post eposts).symm ▸ PartialOrder.rel_refl

theorem wp_eq (x : Nondet α) (post : α → Prop) (eposts : EStack⟨⟩) :
    wp x post eposts = PredTrans.apply x post eposts := by
  rfl

/-- Universally choose a value satisfying `P`. -/
def chooseWhere (P : α → Prop) : Nondet α :=
  PredTrans.mk (fun post _ => ∀ a, P a → post a)
    fun hpost _ h a ha => hpost a (h a ha)

@[expose] def choose (α : Type u) : Nondet α :=
  chooseWhere fun _ => True

/-- Require `P` on the current verification path. -/
def assert (P : Prop) : Nondet Unit :=
  PredTrans.mk (fun post _ => P ∧ post ())
    fun hpost _ h => ⟨h.1, hpost () h.2⟩

def abort : Nondet α :=
  PredTrans.mk (fun _ _ => True) fun _ _ _ => True.intro

/-! `PredTrans.apply` on `Nondet` computations; Std does not expose it, so these are the
computation rules. -/

@[simp] theorem apply_pure (a : α) (post : α → Prop) (eposts : EStack⟨⟩) :
    PredTrans.apply (pure a : Nondet α) post eposts = post a :=
  PredTrans.apply_Pure_pure a post eposts

@[simp] theorem apply_bind (x : Nondet α) (f : α → Nondet β) (post : β → Prop)
    (eposts : EStack⟨⟩) :
    PredTrans.apply (x >>= f : Nondet β) post eposts =
      PredTrans.apply x (fun a => PredTrans.apply (f a) post eposts) eposts :=
  PredTrans.apply_Bind_bind x f post eposts

@[simp] theorem apply_chooseWhere (P : α → Prop) (post : α → Prop) (eposts : EStack⟨⟩) :
    PredTrans.apply (chooseWhere P) post eposts = ∀ a, P a → post a := by
  simp [chooseWhere, PredTrans.apply_mk]

@[simp] theorem apply_choose (post : α → Prop) (eposts : EStack⟨⟩) :
    PredTrans.apply (choose α) post eposts = ∀ a, post a := by
  simp [choose]

@[simp] theorem apply_assert (P : Prop) (post : Unit → Prop) (eposts : EStack⟨⟩) :
    PredTrans.apply (assert P) post eposts = (P ∧ post ()) := by
  simp [assert, PredTrans.apply_mk]

@[simp] theorem apply_abort (post : α → Prop) (eposts : EStack⟨⟩) :
    PredTrans.apply (abort : Nondet α) post eposts = True := by
  simp [abort, PredTrans.apply_mk]

@[spec]
theorem chooseWhere_spec (P : α → Prop) (post : α → Prop) (eposts : EStack⟨⟩) :
    Triple (chooseWhere P) (∀ a, P a → post a) post eposts :=
  ⟨fun h => by rw [wp_eq]; simpa [chooseWhere, PredTrans.apply_mk] using h⟩

@[spec]
theorem assert_spec (P : Prop) (post : Unit → Prop) (eposts : EStack⟨⟩) :
    Triple (assert P) (P ∧ post ()) post eposts :=
  ⟨fun h => by rw [wp_eq]; simpa [assert, PredTrans.apply_mk] using h⟩

end Nondet

end Freiwire.F2Z
