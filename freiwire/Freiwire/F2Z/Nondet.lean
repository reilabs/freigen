import Std.WP

namespace Freiwire.F2Z

open Std.WP Lean.Order Std.Internal.Order

/-- Turn a leftover weakest-precondition goal back into a triple that `vcgen` can work on. -/
theorem wp_of_triple {Prog Value EPosts : Type _} [Assertion EPosts] [WP Prog Value Prop EPosts]
    {x : Prog} {post : Value → Prop} {eposts : EPosts}
    (h : Triple x True post eposts) : wp x post eposts :=
  h.le_wp trivial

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

/-- Universal nondeterminism as a weakest-precondition transformer. -/
@[implicit_reducible]
def Nondet := PredTrans Prop EStack⟨⟩

namespace Nondet

instance : Monad Nondet := inferInstanceAs (Monad (PredTrans Prop EStack⟨⟩))
instance : LawfulMonad Nondet := inferInstanceAs (LawfulMonad (PredTrans Prop EStack⟨⟩))

instance : WPMonad Nondet Prop EStack⟨⟩ where
  toWP _ := { trans x := x }
  pure_le_wp_pure _ _ _ := PartialOrder.rel_refl
  bind_le_wp_bind _ _ _ _ := PartialOrder.rel_refl

theorem wp_eq (x : Nondet α) (post : α → Prop) (eposts : EStack⟨⟩) :
    wp x post eposts = PredTrans.apply x post eposts := rfl

/-- Universally choose a value satisfying `P`. -/
def chooseWhere (P : α → Prop) : Nondet α :=
  PredTrans.mk (fun post _ => ∀ a, P a → post a)
    fun hpost _ h a ha => hpost a (h a ha)

def choose (α : Type u) : Nondet α :=
  chooseWhere fun _ => True

/-- Require `P` on the current verification path. -/
def assert (P : Prop) : Nondet Unit :=
  PredTrans.mk (fun post _ => P ∧ post ())
    fun hpost _ h => ⟨h.1, hpost () h.2⟩

def abort : Nondet α :=
  PredTrans.mk (fun _ _ => True) fun _ _ _ => True.intro

@[spec]
theorem chooseWhere_spec (P : α → Prop) (post : α → Prop) (eposts : EStack⟨⟩) :
    Triple (chooseWhere P) (∀ a, P a → post a) post eposts :=
  ⟨fun h => by simpa [wp_eq, chooseWhere, PredTrans.apply_mk] using h⟩

@[spec]
theorem assert_spec (P : Prop) (post : Unit → Prop) (eposts : EStack⟨⟩) :
    Triple (assert P) (P ∧ post ()) post eposts :=
  ⟨fun h => by simpa [wp_eq, assert, PredTrans.apply_mk] using h⟩

end Nondet

end Freiwire.F2Z
