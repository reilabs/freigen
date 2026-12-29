module

public import Freigen.CompM.Basic
public import Freigen.Free.Basic

public section

/-!
Correctness of a computation over `Fail ⊕ Tau ⊕ E` against a source program
over `F` with related results. `Corr`, the counterpart of `Free.Sim` for
computations, with the computation's silent steps skipped. Operations are
paired by a spec (`Free.SimSpec`), and the computation is examined only where
the source can take it: at the erasures of the source's block inputs and
operation outputs. There it terminates and never fails, since `Corr` is
inductive and has no rule for `fail`; elsewhere (an output that erases no
source output, a certificate for a false assertion) it is unconstrained.

`Corr` is defined by one rule per node shape.
-/

namespace Freigen

open Eff (Fail Tau)

variable {Γ : Type c} {E : Γ → Type u} {Γ' : Type c'} {F : Γ' → Type u'}
  [sE : Eff.Spec.{_, u, 0} E] [sF : Eff.Spec.{_, u', 0} F]
  {γ : Γ} {γ' : Γ'} {α β : Type}

namespace CompM

variable (spec : Free.SimSpec E F)

/-- `x` is correct against the source program `s`: `Free.Sim` by `spec`, with
`x`'s silent steps skipped, and results related by `R`. -/
inductive Corr :
    {γ : Γ} → {γ' : Γ'} → {α β : Type} → (α → β → Prop) →
    CompM (Fail ⊕ₑ Tau ⊕ₑ E) γ α → Free F γ' β → Prop
| pure {γ : Γ} {γ' : Γ'} {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Corr R (pure a : CompM _ γ α) (pure b : Free F γ' β)
| tick {γ : Γ} {γ' : Γ'} {α β : Type} {R : α → β → Prop}
    {k : Unit → CompM (Fail ⊕ₑ Tau ⊕ₑ E) γ α} {s : Free F γ' β} :
    Corr R (k ()) s → Corr R (tick >>= k) s
| op {γ : Γ} {γ' : Γ'} {α β : Type} {R : α → β → Prop} (o : spec.Op γ γ')
    {blocks :
      (t : sE.blockTag γ (spec.src o)) →
      sE.blockInputs γ (spec.src o) t →
      CompM (Fail ⊕ₑ Tau ⊕ₑ E) (sE.blockCtx γ (spec.src o) t) (sE.blockOutputs γ (spec.src o) t)}
    {blocks' :
      (t : sF.blockTag γ' (spec.tgt o)) →
      sF.blockInputs γ' (spec.tgt o) t →
      Free F (sF.blockCtx γ' (spec.tgt o) t) (sF.blockOutputs γ' (spec.tgt o) t)}
    {k : sE.output γ (spec.src o) → CompM (Fail ⊕ₑ Tau ⊕ₑ E) γ α}
    {k' : sF.output γ' (spec.tgt o) → Free F γ' β} :
    (∀ t i', Corr (fun v a => v = spec.out o t a) (blocks (spec.tag o t) (spec.inp o t i')) (blocks' t i')) →
    (∀ o', Corr R (k (spec.res o o')) (k' o')) →
    Corr R (op (E := Fail ⊕ₑ Tau ⊕ₑ E) (.inr (.inr (spec.src o))) blocks >>= k)
      (Free.op (spec.tgt o) blocks' >>= k')

variable {spec}

/-- Move a map on the source result into the result relation. -/
theorem Corr.map {β' : Type} {R : α → β → Prop} {g : β' → β}
    {x : CompM (Fail ⊕ₑ Tau ⊕ₑ E) γ α} {y : Free F γ' β'}
    (h : Corr spec (fun a b => R a (g b)) x y) : Corr spec R x (g <$> y) := by
  suffices ∀ {γ γ' α β'} {S : α → β' → Prop} {x : CompM (Fail ⊕ₑ Tau ⊕ₑ E) γ α} {y : Free F γ' β'},
      Corr spec S x y → ∀ {β : Type} (R : α → β → Prop) (g : β' → β), S = (fun a b => R a (g b)) →
        Corr spec R x (g <$> y) from this h R g rfl
  intro γ γ' α β' S x y h
  induction h with
  | pure hab =>
    intro β R g hR
    subst hR
    rw [map_pure]
    exact .pure hab
  | tick _ ih => exact fun R g hR => .tick (ih R g hR)
  | op o hb _ _ ih =>
    intro β R g hR
    rw [map_bind]
    exact .op o hb fun o' => ih o' R g hR

end CompM

end Freigen
