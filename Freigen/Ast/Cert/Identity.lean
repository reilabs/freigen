module

public import Freigen.Ast.Cert.Basic
import Freigen.Ast.Macro.Rules.Registration

public section

/-!
Certify a source operation as the same AST operation under `Lift.id`.
-/

namespace Freigen.Ast.ExprCert

variable {L : Language} {M : L.Model} {o : L.Tp} {h : Heap L M} {α : Type}

/-- An operation over the identity spec: its source is the same operation. -/
@[lift_rule Lift.id] theorem op_eq {γ : L.Ctx} {e : L.Op γ} {inp : M.V (L.input γ e).val}
    {blocks :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Expr L M.V (L.blockCtx γ e b) (L.blockOutputs γ e b).val}
    {sb :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Free (L.denote M) (L.blockCtx γ e b) (M.V (L.blockOutputs γ e b).val)}
    (hb : ∀ b x, ExprCert (Lift.id L M).simSpec h (blocks b x) Eq (sb b x))
    {k : M.V (L.output γ e).val → Expr L M.V γ o} {R : M.V o → α → Prop}
    {tk : M.V (L.output γ e).val → Free (L.denote M) γ α}
    (hk : ∀ v, ExprCert (Lift.id L M).simSpec h (k v) R (tk v)) :
    ExprCert (Lift.id L M).simSpec h (.op e inp blocks k) R
      (Free.op (E := L.denote M) (γ := γ) (Sigma.mk e inp : L.denote M γ) sb >>= tk) :=
  op (spec := (Lift.id L M).simSpec) (.mk ⟨e, inp⟩ (.mk e inp)) hb hk

@[lift_rule Lift.id] theorem op_eq_tail {γ : L.Ctx} {e : L.Op γ} {inp : M.V (L.input γ e).val}
    {blocks :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Expr L M.V (L.blockCtx γ e b) (L.blockOutputs γ e b).val}
    {sb :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Free (L.denote M) (L.blockCtx γ e b) (M.V (L.blockOutputs γ e b).val)}
    (hb : ∀ b x, ExprCert (Lift.id L M).simSpec h (blocks b x) Eq (sb b x)) :
    ExprCert (Lift.id L M).simSpec h (.op e inp blocks fun v => .ret v) Eq
      (Free.op (E := L.denote M) (γ := γ) (Sigma.mk e inp : L.denote M γ) sb) := by
  have := op_eq (inp := inp) (tk := Pure.pure) (R := Eq) hb fun _ => ret rfl
  rwa [bind_pure] at this

end Freigen.Ast.ExprCert
