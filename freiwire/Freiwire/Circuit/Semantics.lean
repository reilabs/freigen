module

public import Freiwire.Circuit.Defs
public import Freigen.Ast.Loop

@[expose] public section

set_option linter.concreteInstances false

open Freigen

namespace Freiwire.Circuit

/-! Open `Concrete` to interpret a circuit on values. The scoped instance
leaves the DSL and the lift polymorphic. Only assertions need a valuation,
and on values the identity suffices. -/

namespace Concrete

/-- Capabilities of one reference run. Native arithmetic uses `ZMod P`.
The flag enables the operations. Primality is a separate hypothesis. -/
class Config where
  P : Nat
  native : Bool := true
  bits : Bool := false

variable [cfg : Config]

abbrev wires : Wires where
  P := cfg.P
  HasPrime := cfg.native = true
  W := Ty.Val cfg.P
  apply := PureOp.denote cfg.P
  applyU := PartialOp.denote cfg.P

theorem vals_id {as : List Ty} (xs : HList (Ty.Val cfg.P) as) :
    Wires.vals (w := wires) (fun x => x) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (HList.cons x) ih

section
attribute [local instance] wires
abbrev identityValuation : @Valuation wires where
  val x := x
  lawful _ xs := by rw [vals_id]; rfl
  lawfulU _ xs _ := by rw [vals_id]; rfl

end

scoped instance context : Context where
  toWires := wires
  Cert A := PLift (A identityValuation)
  certLogic := ⟨fun rule prem => ⟨rule identityValuation fun i => (prem i).down⟩⟩
  certSubsingleton _ := inferInstance

/-- Shapes use different AST types for wires and values. -/
def witness : (sh : Shape) → sh.Val → sh.W
  | .ty (.wi _), x => x
  | .ty .nf, x => x
  | .prod a b, x => (witness a x.1, witness b x.2)
  | .vec _ a, x => x.map (witness a)

/-- Only the precondition needs a runtime test. Computing the denotation
supplies the value equation by construction. -/
def check {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList (Ty.Val cfg.P) as) :
    Option (CertW s (CheckedAssertion o xs)) :=
  letI : Decidable (o.pre cfg.P xs) := by
    cases o <;> cases xs <;> rename_i xs <;> cases xs
    all_goals try rename_i xs; cases xs
    all_goals simp only [PartialOp.pre]; infer_instance
  if h : o.pre cfg.P xs then
    some ⟨o.denote cfg.P xs, ⟨by
      change o.pre cfg.P (Wires.vals (w := wires) (fun x => x) xs) ∧
        o.denote cfg.P xs = o.denote cfg.P (Wires.vals (w := wires) (fun x => x) xs)
      rw [vals_id]
      exact ⟨h, rfl⟩⟩⟩
  else none

end Concrete

open Concrete
variable [cfg : Config]

/-- Deterministic reference evaluation. Queries use the configured capabilities. -/
def completeHandler : Eff.Handler (Eff context) (fun _ => Option) := @fun γ e blocks =>
  match γ, e, blocks with
  | .constraint, .assertEqWI n a b, _ => if h : @Eq (BitVec n) a b then some ⟨h⟩ else none
  | .constraint, .assertEqNF a b, _ => if h : @Eq (ZMod cfg.P) a b then some ⟨h⟩ else none
  | .constraint, .checked o xs, _ => check o xs
  | .constraint, .hint sh, blocks => (blocks ⟨⟩ ⟨⟩).map (witness sh)
  | .constraint, .hasPrime, _ => some (if h : cfg.native = true then some ⟨h⟩ else none)
  | .constraint, .primeEq _ x, _ =>
    some (if h : cfg.native = true ∧ cfg.P = x.toNat then some ⟨h⟩ else none)
  | .constraint, .primeGt _ x, _ =>
    some (if h : cfg.native = true ∧ x.toNat < cfg.P then some ⟨h⟩ else none)
  | .constraint, .hasBitCommitments, _ => some cfg.bits
  | .hint, .readWI _ a, _ => some a
  | .hint, .readNF a, _ => some a
  | .hint, .fail .., _ => none

def Complete.run {α : Type} (c : Circuit α) : Option α :=
  Free.interp (M := fun _ => Option) completeHandler c

def Hint.run {α : Type} (c : Hint α) : Option α :=
  Free.interp (M := fun _ => Option) completeHandler c

/-- A computation's weakest precondition: the condition under which its result
satisfies a postcondition. -/
def PT (α : Type) : Type := (α → Prop) → Prop

instance : Monad PT where
  pure a := fun Q => Q a
  bind x f := fun Q => x fun a => f a Q

instance : LawfulMonad PT := LawfulMonad.mk' PT
  (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- Assertions and checked results carry proofs. A hint can return any
witness of its shape, independently of its body. Queries are fixed by the
configuration. The hint-scope cases are unreachable from `Sound.wp` because
the constraint-scope hint case ignores its block. -/
def soundHandler : Eff.Handler (Eff context) (fun _ => PT) := @fun γ e blocks =>
  match γ, e, blocks with
  | .constraint, .assertEqWI _ _ _, _ => fun Q => ∀ cert, Q cert
  | .constraint, .assertEqNF _ _, _ => fun Q => ∀ cert, Q cert
  | .constraint, .checked _ _, _ => fun Q => ∀ result, Q result
  | .constraint, .hint _, _ => fun Q => ∀ w, Q w
  | .constraint, .hasPrime, _ =>
    fun Q => Q (if h : cfg.native = true then some ⟨h⟩ else none)
  | .constraint, .primeEq _ x, _ =>
    fun Q => Q (if h : cfg.native = true ∧ cfg.P = x.toNat then some ⟨h⟩ else none)
  | .constraint, .primeGt _ x, _ =>
    fun Q => Q (if h : cfg.native = true ∧ x.toNat < cfg.P then some ⟨h⟩ else none)
  | .constraint, .hasBitCommitments, _ => fun Q => Q cfg.bits
  | .hint, .readWI _ _, _ => fun Q => ∀ v, Q v
  | .hint, .readNF _, _ => fun Q => ∀ v, Q v
  | .hint, .fail .., _ => fun Q => ∀ v, Q v

def Sound.wp {α : Type} (c : Circuit α) (Q : α → Prop) : Prop :=
  (Free.interp (M := fun _ => PT) soundHandler c : PT α) Q

variable {α β : Type}

@[simp] theorem Hint.run_pure (a : α) : Hint.run (pure a : Hint α) = some a := rfl
@[simp] theorem Hint.run_bind (x : Hint α) (f : α → Hint β) :
    Hint.run (x >>= f) = Hint.run x >>= fun a => Hint.run (f a) :=
  Free.interp_bind (M := fun _ => Option) _ x f
@[simp] theorem Hint.run_map (f : α → β) (x : Hint α) :
    Hint.run (f <$> x) = f <$> Hint.run x := by
  rw [map_eq_pure_bind, Hint.run_bind, map_eq_pure_bind]; rfl
@[simp] theorem Hint.run_read {n : Nat} (a : WI n) : Hint.run (read a) = some a :=
  Free.interp_op (M := fun _ => Option) completeHandler _ _
@[simp] theorem Hint.run_readF (a : NF) : Hint.run (readF a) = some a :=
  Free.interp_op (M := fun _ => Option) completeHandler _ _
@[simp] theorem Hint.run_fail (msg : String) : Hint.run (fail msg : Hint α) = none :=
  Free.interp_op (M := fun _ => Option) completeHandler _ _

namespace Complete

@[simp] theorem run_pure (a : α) : run (pure a : Circuit α) = some a := rfl
@[simp] theorem run_bind (x : Circuit α) (f : α → Circuit β) :
    run (x >>= f) = run x >>= fun a => run (f a) :=
  Free.interp_bind (M := fun _ => Option) completeHandler x f
@[simp] theorem run_map (f : α → β) (x : Circuit α) :
    run (f <$> x) = f <$> run x := by
  rw [map_eq_pure_bind, run_bind, map_eq_pure_bind]; rfl

theorem run_op (e : Eff context .constraint) blocks :
    run (Free.op e blocks : Free (Eff context) .constraint _) =
      completeHandler e (fun t i => Free.interp (M := fun _ => Option) completeHandler (blocks t i)) :=
  Free.interp_op (M := fun _ => Option) completeHandler _ _

@[simp] theorem run_hint {sh : Shape} {V : Type} [w : WitnessOf V sh] (body : Hint V) :
    @run _ (no_index _) (hint body) = (Hint.run body).map (fun v => witness sh (cast w.val_eq v)) := by
  unfold hint
  erw [run_op]
  change (Hint.run (cast (congrArg Hint w.val_eq) body)).map (witness sh) = _
  generalize w.val_eq = h
  subst h
  rfl

@[simp] theorem run_assertEq {n : Nat} (a b : BitVec n) :
    run (assertEq a b) = if h : a = b then some ⟨h⟩ else none := by
  unfold assertEq; exact run_op _ _

@[simp] theorem run_assertEqF [Prime] (a b : ZMod cfg.P) :
    run (assertEqF a b) = if h : a = b then some ⟨h⟩ else none := by
  unfold assertEqF; exact run_op _ _

@[simp] theorem run_checked {as : List Ty} {s : Ty} (o : PartialOp as s)
    (xs : HList (Ty.Val cfg.P) as) : run (checked o xs) = check o xs := by
  unfold checked; exact run_op _ _

@[simp] theorem run_hasPrime :
    run hasPrime = some (if h : cfg.native = true then some ⟨h⟩ else none) := by
  unfold hasPrime; exact run_op _ _

@[simp] theorem run_primeEq {k : Nat} (x : BitVec k) :
    run (primeEq x) = some (if h : cfg.native = true ∧ cfg.P = x.toNat then some ⟨h⟩ else none) := by
  unfold primeEq; exact run_op _ _

@[simp] theorem run_primeGt {k : Nat} (x : BitVec k) :
    run (primeGt x) = some (if h : cfg.native = true ∧ x.toNat < cfg.P then some ⟨h⟩ else none) := by
  unfold primeGt; exact run_op _ _

@[simp] theorem run_hasBitCommitments : run hasBitCommitments = some cfg.bits := by
  unfold hasBitCommitments; exact run_op _ _

end Complete

namespace Sound

@[simp] theorem wp_pure (a : α) (Q : α → Prop) : Sound.wp (pure a) Q = Q a := rfl
@[simp] theorem wp_bind (x : Circuit α) (f : α → Circuit β) (Q : β → Prop) :
    Sound.wp (x >>= f) Q = Sound.wp x fun a => Sound.wp (f a) Q :=
  congrFun (Free.interp_bind (M := fun _ => PT) soundHandler x f) Q
@[simp] theorem wp_map (f : α → β) (x : Circuit α) (Q : β → Prop) :
    Sound.wp (f <$> x) Q = Sound.wp x fun a => Q (f a) := by
  rw [map_eq_pure_bind, wp_bind]; rfl

theorem wp_op (e : Eff context .constraint) blocks (Q : _ → Prop) :
    Sound.wp (Free.op e blocks : Free (Eff context) .constraint _) Q =
      soundHandler e (fun t i => Free.interp (M := fun _ => PT) soundHandler (blocks t i)) Q := by
  unfold Sound.wp; rw [Free.interp_op]

@[simp] theorem wp_assertEq {n : Nat} (a b : WI n) (Q : _ → Prop) :
    Sound.wp (assertEq a b) Q = (∀ h : a = b, Q ⟨h⟩) := by
  unfold assertEq; erw [wp_op]; exact propext ⟨fun f h => f ⟨h⟩, fun f c => f c.down⟩
@[simp] theorem wp_assertEqF [Prime] (a b : NF) (Q : _ → Prop) :
    Sound.wp (assertEqF a b) Q = (∀ h : a = b, Q ⟨h⟩) := by
  unfold assertEqF; erw [wp_op]; exact propext ⟨fun f h => f ⟨h⟩, fun f c => f c.down⟩
@[simp] theorem wp_checked {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList (Ty.Val cfg.P) as)
    (Q : _ → Prop) :
    Sound.wp (checked o xs) Q = ∀ r : CertW s (CheckedAssertion o xs), Q r := by
  unfold checked; exact wp_op _ _ _
@[simp] theorem wp_hint {sh : Shape} {V : Type} [WitnessOf V sh] (body : Hint V) (Q : _ → Prop) :
    @Sound.wp _ (no_index _) (hint body) Q = ∀ w, Q w := by
  unfold hint; exact wp_op _ _ _
@[simp] theorem wp_hasPrime (Q : _ → Prop) : Sound.wp hasPrime Q =
    Q (if h : cfg.native = true then some ⟨h⟩ else none) := by
  unfold hasPrime; exact wp_op _ _ _
@[simp] theorem wp_primeEq {k : Nat} (x : BitVec k) (Q : _ → Prop) :
    Sound.wp (primeEq x) Q =
      Q (if h : cfg.native = true ∧ cfg.P = x.toNat then some ⟨h⟩ else none) := by
  unfold primeEq; exact wp_op _ _ _
@[simp] theorem wp_primeGt {k : Nat} (x : BitVec k) (Q : _ → Prop) :
    Sound.wp (primeGt x) Q =
      Q (if h : cfg.native = true ∧ x.toNat < cfg.P then some ⟨h⟩ else none) := by
  unfold primeGt; exact wp_op _ _ _
@[simp] theorem wp_hasBitCommitments (Q : _ → Prop) :
    Sound.wp hasBitCommitments Q = Q cfg.bits := by
  unfold hasBitCommitments; exact wp_op _ _ _

/-- Weaken a postcondition without unfolding the circuit. -/
theorem wp_mono {c : Circuit α} {Q R : α → Prop} (h : wp c Q) (f : ∀ a, Q a → R a) :
    wp c R := by
  let motive := fun (γ : Scope) (α : Type) (c : Free (Eff context) γ α) =>
    ∀ Q R : α → Prop, Free.interp (M := fun _ => PT) soundHandler c Q →
      (∀ a, Q a → R a) → Free.interp (M := fun _ => PT) soundHandler c R
  refine Free.recOn (motive := motive) c ?_ ?_ Q R h f
  · exact fun a _ _ h f => f a h
  · intro γ α e blocks k _ ih Q R h f
    rw [Free.interp_bind, Free.interp_op] at h ⊢
    cases γ <;> cases e <;> first
      | exact fun a => ih a Q R (h a) f
      | exact ih _ Q R h f

/-- Any property of the result type is a sound postcondition. -/
theorem of_forall (c : Circuit α) {Q : α → Prop} (h : ∀ a, Q a) : wp c Q := by
  let motive := fun (γ : Scope) (α : Type) (c : Free (Eff context) γ α) =>
    ∀ Q : α → Prop, (∀ a, Q a) → Free.interp (M := fun _ => PT) soundHandler c Q
  refine Free.recOn (motive := motive) c ?_ ?_ Q h
  · exact fun a _ h => h a
  · intro γ α e blocks k _ ih Q h
    rw [Free.interp_bind, Free.interp_op]
    cases γ <;> cases e <;> first
      | exact fun a => ih a Q h
      | exact ih _ Q h

/-- A successful reference run satisfies every sound postcondition. -/
theorem of_run {c : Circuit α} {Q : α → Prop} {a : α}
    (hs : wp c Q) (hr : Complete.run c = some a) : Q a := by
  let motive := fun (γ : Scope) (α : Type) (c : Free (Eff context) γ α) =>
    ∀ (Q : α → Prop) (a : α), Free.interp (M := fun _ => PT) soundHandler c Q →
      Free.interp (M := fun _ => Option) completeHandler c = some a → Q a
  refine Free.recOn (motive := motive) c ?_ ?_ Q a hs hr
  · intro γ α x Q a h he
    change some x = some a at he
    exact Option.some.inj he ▸ (show Q x from h)
  · intro γ α e blocks k _ ih Q a hs hr
    rw [Free.interp_bind, Free.interp_op] at hs hr
    obtain ⟨r, he, hk⟩ := Option.bind_eq_some_iff.mp hr
    apply ih r Q a _ hk
    cases γ <;> cases e <;> first
      | exact hs r
      | (cases Option.some.inj he; exact hs)

/-- Extract an assertion directly from a returned proof. -/
theorem cert {A : Assertion} (c : Circuit (Cert A)) :
    wp c (fun _ => A identityValuation) :=
  of_forall c fun r => r.down

/-- Turn the certificate attached to the returned witness into a postcondition. -/
theorem certW {s : Ty} {Q : Ty.Val cfg.P s → Assertion} (c : Circuit (CertW s Q)) :
    wp c (fun r => Q r.val identityValuation) :=
  of_forall c fun r => r.cert.down

end Sound

/-! ## Loops -/

section
open Std

omit cfg in
theorem forIn_bv_step {m : Type → Type w} [Monad m] [LawfulMonad m] {σ : Type} {n : Nat}
    {lo hi : BitVec n} (h : lo < hi) {init : σ} {f : BitVec n → σ → m (ForInStep σ)} :
    forIn (lo...<hi) init f = f lo init >>= fun
      | .yield b => forIn ((lo + 1)...<hi) b f
      | .done b => pure b := by
  rw [forIn_eq_forIn', Ast.Rco.forIn'_bv_step h]
  congr 1

omit cfg in
theorem forIn_bv_empty {m : Type → Type w} [Monad m] [LawfulMonad m] {σ : Type} {n : Nat}
    {lo hi : BitVec n} (h : ¬ lo < hi) {init : σ} {f : BitVec n → σ → m (ForInStep σ)} :
    forIn (lo...<hi) init f = pure init := by
  rw [forIn_eq_forIn', Ast.Rco.forIn'_bv_empty h]

end

end Freiwire.Circuit
