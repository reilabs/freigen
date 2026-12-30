module

public import Std.WP
public import Freiwire.Circuit.Semantics

/-! Hoare triples over concrete circuits. Open exactly one of
`Sound.VCGen` and `Complete.VCGen` at the theorem being proved. Both use
the standard loop rules from Std.WP.

* `open scoped Sound.VCGen in` reads a triple as `P → Sound.wp c post`.
* `open scoped Complete.VCGen in` requires `Complete.run c = some a` for a
  result satisfying `post` whenever `P` holds. The same rule applies to
  `Hint.run`, so vcgen follows the body of a hint.

Use `open Concrete Std.WP` and `set_option experimental.vcgen true`.
Scalar hints have separate rules for native field and bit-vector results.
See `Freiwire.Circuit.Examples.VCGenTest` for a loop with both proofs. -/

@[expose] public section

namespace Freiwire.Circuit

open Concrete Std.WP Lean.Order Std.Internal.Order
set_option linter.concreteInstances false

variable [cfg : Config]

namespace Sound.VCGen

-- Use the circuit's existing soundness semantics for Hoare triples.
def soundTrans {α : Type} (c : Circuit α) : PredTrans Prop EStack⟨⟩ α :=
  PredTrans.mk (fun post _ => Sound.wp c post) (fun hpost _ h =>
    Sound.wp_mono h fun a => hpost a)

theorem apply_trans {α : Type} (c : Circuit α) (post : α → Prop) (ep : EStack⟨⟩) :
    (soundTrans c).apply post ep = Sound.wp c post := by
  simp [soundTrans, PredTrans.apply_mk]

scoped instance : WPMonad Circuit Prop EStack⟨⟩ where
  toWP _ := { trans := soundTrans }
  pure_le_wp_pure x post ep := by
    change post x ⊑ (soundTrans (pure x)).apply post ep
    rw [apply_trans, Sound.wp_pure]
  bind_le_wp_bind c f post ep := by
    change (soundTrans c).apply (fun a => (soundTrans (f a)).apply post ep) ep ⊑
      (soundTrans (c >>= f)).apply post ep
    simp only [apply_trans, Sound.wp_bind]
    exact PartialOrder.rel_refl

theorem triple {α : Type} (c : Circuit α) (P : Prop) (post : α → Prop) (ep : EStack⟨⟩) :
    Triple c P post ep ↔ (P → Sound.wp c post) := by
  rw [Triple.iff]
  change (P → (soundTrans c).apply post ep) ↔ _
  rw [apply_trans]

-- Scalar rules keep the result shape visible to vcgen during matching.
@[scoped spec] theorem field_hint_spec [Prime] (body : Hint (ZMod context.P))
    (post : (Shape.ty .nf).W → Prop) (ep : EStack⟨⟩) :
    Triple (hint body : Circuit (Shape.ty .nf).W) (∀ w, post w) post ep := by
  rw [triple, Sound.wp_hint]
  exact id

@[scoped spec] theorem assertEqF_spec [Prime] (x y : NF) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (assertEqF x y) (∀ h : x = y, post ⟨h⟩) post ep := by
  rw [triple, Sound.wp_assertEqF]
  exact id

@[scoped spec] theorem bits_spec (post : Bool → Prop) (ep : EStack⟨⟩) :
    Triple hasBitCommitments (post cfg.bits) post ep := by
  rw [triple, Sound.wp_hasBitCommitments]
  exact id

@[scoped spec] theorem checked_spec {as : List Ty} {s : Ty} (o : PartialOp as s)
    (xs : HList (Ty.Val cfg.P) as) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (checked o xs) (∀ r, post r) post ep := by
  rw [triple, Sound.wp_checked]
  exact id

@[scoped spec] theorem int_hint_spec {n : Nat} (body : Hint (BitVec n))
    (post : (Shape.ty (.wi n)).W → Prop) (ep : EStack⟨⟩) :
    Triple (hint body) (∀ w, post w) post ep := by
  rw [triple, Sound.wp_hint]
  exact id

@[scoped spec] theorem assertEq_spec {n : Nat} (x y : WI n) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (assertEq x y) (∀ h : x = y, post ⟨h⟩) post ep := by
  rw [triple, Sound.wp_assertEq]
  exact id

@[scoped spec] theorem hasPrime_spec (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple hasPrime (post (if h : cfg.native = true then some ⟨h⟩ else none)) post ep := by
  rw [triple, Sound.wp_hasPrime]
  exact id

@[scoped spec] theorem primeEq_spec {k : Nat} (x : BitVec k) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (primeEq x)
      (post (if h : cfg.native = true ∧ cfg.P = x.toNat then some ⟨h⟩ else none)) post ep := by
  rw [triple, Sound.wp_primeEq]
  exact id

@[scoped spec] theorem primeGt_spec {k : Nat} (x : BitVec k) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (primeGt x)
      (post (if h : cfg.native = true ∧ x.toNat < cfg.P then some ⟨h⟩ else none)) post ep := by
  rw [triple, Sound.wp_primeGt]
  exact id

end Sound.VCGen

namespace Complete.VCGen

/-- Require successful execution, including the hint bodies. -/
def success {α : Type} (x : Option α) (post : α → Prop) : Prop :=
  ∃ a, x = some a ∧ post a

omit cfg in
theorem success_bind {α β : Type} (x : Option α) (f : α → Option β) (post : β → Prop) :
    success (x >>= f) post = success x (fun a => success (f a) post) := by
  cases x <;> simp [success]

def successTrans {α : Type} (x : Option α) : PredTrans Prop EStack⟨⟩ α :=
  PredTrans.mk (fun post _ => success x post) (fun hpost _ ⟨a, ha, h⟩ => ⟨a, ha, hpost a h⟩)

omit cfg in
theorem apply_success {α : Type} (x : Option α) (post : α → Prop) (ep : EStack⟨⟩) :
    (successTrans x).apply post ep = success x post := by
  simp [successTrans, PredTrans.apply_mk]

@[instance_reducible] def viaOption {m : Type → Type 1} [Monad m] [LawfulMonad m]
    (run : {α : Type} → m α → Option α)
    (hp : ∀ {α : Type} (a : α), run (pure a) = some a)
    (hb : ∀ {α β : Type} (x : m α) (f : α → m β),
      run (x >>= f) = run x >>= fun a => run (f a)) :
    WPMonad m Prop EStack⟨⟩ where
  toWP _ := { trans c := successTrans (run c) }
  pure_le_wp_pure x post ep := by
    change post x ⊑ (successTrans (run (pure x))).apply post ep
    rw [apply_success]
    exact fun h => ⟨x, hp x, h⟩
  bind_le_wp_bind c f post ep := by
    change (successTrans (run c)).apply (fun a => (successTrans (run (f a))).apply post ep) ep ⊑
      (successTrans (run (c >>= f))).apply post ep
    simp only [apply_success, hb, success_bind]
    exact PartialOrder.rel_refl

scoped instance : WPMonad Circuit Prop EStack⟨⟩ :=
  viaOption Complete.run run_pure run_bind

scoped instance : WPMonad Hint Prop EStack⟨⟩ :=
  viaOption Hint.run Hint.run_pure Hint.run_bind

theorem triple {α : Type} (c : Circuit α) (P : Prop) (post : α → Prop) (ep : EStack⟨⟩) :
    Triple c P post ep ↔ (P → success (Complete.run c) post) := by
  rw [Triple.iff]
  change (P → (successTrans (Complete.run c)).apply post ep) ↔ _
  rw [apply_success]

theorem hint_wp {α : Type} (b : Hint α) (post : α → Prop) (ep : EStack⟨⟩) :
    Std.WP.wp b post ep = success (Hint.run b) post :=
  apply_success _ _ _

/-- Keep the hint value type explicit when vcgen substitutes a read into its continuation. -/
def fieldValue (x : NF) : ZMod context.P := x
def fieldWitness (x : ZMod context.P) : (Shape.ty .nf).W := x

@[scoped spec] theorem readF_spec (x : NF) (post : ZMod context.P → Prop) (ep : EStack⟨⟩) :
    Triple (readF x) (post (fieldValue x)) post ep := by
  rw [Triple.iff, hint_wp, Hint.run_readF]
  exact fun h => ⟨_, rfl, h⟩

@[scoped spec] theorem read_spec {n : Nat} (x : WI n) (post : BitVec n → Prop) (ep : EStack⟨⟩) :
    Triple (read x) (post x) post ep := by
  rw [Triple.iff, hint_wp, Hint.run_read]
  exact fun h => ⟨_, rfl, h⟩

@[scoped spec] theorem fail_spec {α : Type} (msg : String) (post : α → Prop) (ep : EStack⟨⟩) :
    Triple (fail msg) False post ep :=
  ⟨fun h => False.elim h⟩

@[scoped spec] theorem field_hint_spec [Prime] (body : Hint (ZMod context.P))
    (post : (Shape.ty .nf).W → Prop) (ep : EStack⟨⟩) :
    Triple (hint body : Circuit (Shape.ty .nf).W)
      (Std.WP.wp body (fun v => post (fieldWitness v)) ep) post ep := by
  rw [triple, hint_wp, Complete.run_hint]
  rintro ⟨a, ha, h⟩
  rw [ha]
  exact ⟨_, rfl, h⟩

@[scoped spec] theorem assertEqF_spec [Prime] (x y : NF) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (assertEqF x y) (x = y ∧ ∀ h : x = y, post ⟨h⟩) post ep := by
  rw [triple, Complete.run_assertEqF]
  rintro ⟨h, hp⟩
  erw [dite_eq_left h]
  exact ⟨_, rfl, hp h⟩

@[scoped spec] theorem bits_spec (post : Bool → Prop) (ep : EStack⟨⟩) :
    Triple hasBitCommitments (post cfg.bits) post ep := by
  rw [triple, Complete.run_hasBitCommitments]
  exact fun h => ⟨_, rfl, h⟩

def intWitness {n : Nat} (v : BitVec n) : (Shape.ty (.wi n)).W := v

@[scoped spec] theorem int_hint_spec {n : Nat} (body : Hint (BitVec n))
    (post : (Shape.ty (.wi n)).W → Prop) (ep : EStack⟨⟩) :
    Triple (hint body) (Std.WP.wp body (fun v => post (intWitness v)) ep) post ep := by
  rw [triple, hint_wp, Complete.run_hint]
  rintro ⟨a, ha, h⟩
  rw [ha]
  exact ⟨_, rfl, h⟩

@[scoped spec] theorem assertEq_spec {n : Nat} (x y : WI n) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (assertEq x y) (x = y ∧ ∀ h : x = y, post ⟨h⟩) post ep := by
  rw [triple, Complete.run_assertEq]
  rintro ⟨h, hp⟩
  erw [dite_eq_left h]
  exact ⟨_, rfl, hp h⟩

/-- Prove the precondition, then use the certified result in the continuation. -/
@[scoped spec] theorem checked_spec {as : List Ty} {s : Ty} (o : PartialOp as s)
    (xs : HList (Ty.Val cfg.P) as) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (checked o xs) (o.pre cfg.P xs ∧ ∀ r, post r) post ep := by
  rw [triple, Complete.run_checked]
  rintro ⟨h, hp⟩
  unfold Concrete.check
  rw [dite_eq_left h]
  exact ⟨_, rfl, hp _⟩

@[scoped spec] theorem hasPrime_spec (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple hasPrime (post (if h : cfg.native = true then some ⟨h⟩ else none)) post ep := by
  rw [triple, Complete.run_hasPrime]
  exact fun h => ⟨_, rfl, h⟩

@[scoped spec] theorem primeEq_spec {k : Nat} (x : BitVec k) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (primeEq x)
      (post (if h : cfg.native = true ∧ cfg.P = x.toNat then some ⟨h⟩ else none)) post ep := by
  rw [triple, Complete.run_primeEq]
  exact fun h => ⟨_, rfl, h⟩

@[scoped spec] theorem primeGt_spec {k : Nat} (x : BitVec k) (post : _ → Prop) (ep : EStack⟨⟩) :
    Triple (primeGt x)
      (post (if h : cfg.native = true ∧ x.toNat < cfg.P then some ⟨h⟩ else none)) post ep := by
  rw [triple, Complete.run_primeGt]
  exact fun h => ⟨_, rfl, h⟩

-- Also support triples stated directly over the optional result of Complete.run.
omit cfg in
@[scoped spec] theorem some_spec {α : Type} (x : α) (post : α → Prop) (ep : Unit → Prop) :
    Triple (some x) (post x) post ep := by
  rw [Triple.iff]
  intro h
  simpa [Option.wp_apply_eq] using h

omit cfg in
@[scoped spec] theorem none_spec {α : Type} (post : α → Prop) (ep : Unit → Prop) :
    Triple (none : Option α) (ep ()) post ep := by
  rw [Triple.iff]
  intro h
  simpa [Option.wp_apply_eq] using h

attribute [scoped spec] Complete.run_bind Complete.run_pure Complete.run_assertEq
  Complete.run_assertEqF Complete.run_hasBitCommitments Complete.run_hasPrime
  Complete.run_primeEq Complete.run_primeGt

end Complete.VCGen

end Freiwire.Circuit
