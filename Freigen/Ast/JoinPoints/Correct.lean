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
    {σ : Type} {α : σ → Type} {Ri : M.V iT.val → σ → Prop}
    {Ro : (y : σ) → M.V oT.val → α y → Prop}
    {p : ∀ {V : L.Tp → Type}, Program L γ iT oT V} {t : (y : σ) → Free ℓ.SrcOp γ (α y)}
    (hp : Program.Wf p) (h : ProgramCert ℓ Ri Ro p t) :
    ProgramCert ℓ Ri Ro (Program.joinPoints p) t :=
  fun i y hiy => (h i y hiy).of_eutt (Program.joinPoints_eutt hp i)

end Freigen.Ast
