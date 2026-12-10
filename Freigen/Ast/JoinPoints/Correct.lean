module

public import Freigen.Ast.JoinPoints.Alg
public import Freigen.Ast.JoinPoints.Eutt
public import Freigen.Ast.Cert

public section

/-!
Join-point elimination preserves the meaning of well-formed programs, in
every model: on every
input, the translation is equivalent to the program up to silent steps. So
every certificate of the program is one of its translation.
-/

namespace Freigen.Ast

open JoinPoints

variable {L : Language} {γ : L.Ctx} {iT oT : L.DataTp}

/-- Join-point elimination does not change what a program does. -/
theorem Program.joinPoints_eutt {M : L.Model}
    {p : ∀ {V : L.Tp → Type}, Program L γ iT oT V} (hp : Program.Wf p) (x : M.V iT.val) :
    CompM.Eutt (p.denote x) ((Program.joinPoints p).denote x) :=
  (Program.joinPoints_jp hp M.V).eutt x

/-- Certificates survive join-point elimination. -/
theorem ProgramCert.joinPoints {M : L.Model} {ℓ : Lift.{u, w} L M}
    {α : M.V iT.val → Type} {r : (i : M.V iT.val) → ℓ.Rep oT (α i)}
    {p : ∀ {V : L.Tp → Type}, Program L γ iT oT V} {t : (i : M.V iT.val) → Free ℓ.SrcOp γ (α i)}
    (hp : Program.Wf p) (h : ProgramCert ℓ r p t) :
    ProgramCert ℓ r (Program.joinPoints p) t :=
  fun i => (h i).of_eutt (Program.joinPoints_eutt hp i)

theorem ProgramCert'.joinPoints {M : L.Model} {ℓ : Lift.{u, w} L M}
    {τ : Type} {α : τ → Type} {ei : τ → M.V iT.val} {eo : (a : τ) → α a → M.V oT.val}
    {p : ∀ {V : L.Tp → Type}, Program L γ iT oT V} {t : (a : τ) → Free ℓ.SrcOp γ (α a)}
    (hp : Program.Wf p) (h : ProgramCert' ℓ ei eo p t) :
    ProgramCert' ℓ ei eo (Program.joinPoints p) t :=
  fun a => (h a).of_eutt (Program.joinPoints_eutt hp (ei a))

end Freigen.Ast
