module

public import Freigen.Ast.Defs
public meta import Lean
public meta import Qq.MetaM

public meta section

/-!
Build types and terms for a language and its lift. Read source computations as `Free` applications.
-/

namespace Freigen.Ast.Macro

open Lean Meta
open Qq

/-- The target language, its model and the source lift. -/
structure LiftEnv where
  L : Q(Language)
  model : Q(Language.Model $L)
  /-- Universe levels of source operations and their representations. -/
  u : Level := .zero
  w : Level := .zero
  /-- The fully applied lift. -/
  lift : Q(Lift.{u,w} $L $model)
  /-- Base type constructors registered for this lift. -/
  bases : Array Name := #[]

/-- Read the language, model and universes from the applied lift's type. -/
def LiftEnv.ofExpr (lift : Lean.Expr) (bases : Array Name) : MetaM LiftEnv := do
  let type ← whnfR (← inferType lift)
  let (.const ``Lift [u, w], #[L, model]) := (type.getAppFn, type.getAppArgs) |
    throwError "lift: expected `Lift L M`, got{indentExpr type}"
  return { L, model, u, w, lift, bases }

def LiftEnv.effectsType (l : LiftEnv) :=
  let u := l.u
  q(Language.Ctx $(l.L) → Type u)

abbrev LiftEnv.Effects (l : LiftEnv) := Q($(l.effectsType))

/-- Reduce the projection but keep the effect family folded for instance search. -/
def LiftEnv.effects (l : LiftEnv) : MetaM l.Effects := do
  let field := q(Lift.SrcOp $(l.lift))
  let some proj ← unfoldDefinition? field | return field
  whnfCore proj

/-- Definitions that matching may unfold in the lift and its fields. -/
def LiftEnv.unfoldable (l : LiftEnv) : MetaM (Array Name) := do
  let fields := (← whnf l.lift).getAppArgs
  let terms : Array Lean.Expr := #[l.L, l.model, l.lift]
  return #[``Lift.simSpec] ++ (terms ++ fields).filterMap (·.getAppFn.constName?)

def LiftEnv.tp (l : LiftEnv) : Q(Type) := q(Language.Tp $(l.L))
def LiftEnv.ctx (l : LiftEnv) : Q(Type) := q(Language.Ctx $(l.L))
def LiftEnv.dataTp (l : LiftEnv) : Q(Type) := q(Language.DataTp $(l.L))
def LiftEnv.varType (l : LiftEnv) := q(Language.Tp $(l.L) → Type)

/- `l.tp` is a quoted type. A term of `l.Tp` is a quoted value of that type. -/
abbrev LiftEnv.Tp (l : LiftEnv) := Q(Language.Tp $(l.L))
abbrev LiftEnv.Ctx (l : LiftEnv) := Q(Language.Ctx $(l.L))
abbrev LiftEnv.DataTp (l : LiftEnv) := Q(Language.DataTp $(l.L))
abbrev LiftEnv.Base (l : LiftEnv) := Q(Language.Base $(l.L))
abbrev LiftEnv.VarFamily (l : LiftEnv) := Q(Language.Tp $(l.L) → Type)
abbrev LiftEnv.Heap (l : LiftEnv) := Q(Ast.Heap _ $(l.model))
abbrev LiftEnv.Computation (l : LiftEnv) (γ : l.Ctx) (σ : Q(Type)) :=
  Q(Free (Lift.SrcOp $(l.lift)) $γ $σ)

/-- Relate an AST value to a source value. -/
abbrev LiftEnv.Rel (l : LiftEnv) (t : l.Tp) (σ : Q(Type)) :=
  Q(Language.Model.V $(l.model) $t → $σ → Prop)

/-- The result relation can depend on the source argument. -/
abbrev LiftEnv.ResultRel (l : LiftEnv) (t : l.Tp) (input : Q(Type)) (result : Q($input → Type)) :=
  Q((x : $input) → Language.Model.V $(l.model) $t → $result x → Prop)

abbrev LiftEnv.FnFree (l : LiftEnv) (t : l.Tp) := Q(Tp.FnFree $t)

def LiftEnv.val (l : LiftEnv) (tp : l.Tp) : Q(Type) :=
  q(Language.Model.V $(l.model) $tp)

def LiftEnv.fnTp (l : LiftEnv) (inp out : l.Tp) : l.Tp :=
  q(Ast.Tp.fn $inp $out)

/-- Source type after adding a unit binder or wrapping a pure result. -/
def LiftEnv.fnType (l : LiftEnv) (γ : l.Ctx) (input : Q(Type))
    (result : Q($input → Type)) :=
  q((x : $input) → Free (Lift.SrcOp $(l.lift)) $γ ($result x))

abbrev LiftEnv.Fn (l : LiftEnv) (γ : l.Ctx) (input : Q(Type)) (result : Q($input → Type)) :=
  Q($(l.fnType γ input result))

def LiftEnv.sim (l : LiftEnv) := q(Lift.simSpec $(l.lift))

def LiftEnv.emptyHeap (l : LiftEnv) := q(Ast.Heap.empty _ $(l.model))

/-- Infer the AST and source types from the representation. -/
def LiftEnv.erase (l : LiftEnv) (rep value : Lean.Expr) : MetaM Lean.Expr :=
  mkAppOptM ``Lift.erase #[none, none, l.lift, none, none, rep, value]

def LiftEnv.rep (l : LiftEnv) (t : l.DataTp) (σ : Q(Type)) : Q(Type) :=
  q(Lift.Rep $(l.lift) $t $σ)

/-! ## Source computations -/

/-- Split `Free E γ α`, unfolding abbreviations. -/
partial def asFree (ty : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ty ← whnfCore ty
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``Free, #[_, effects, _, context, result] => return (effects, context, result)
  | _, _ => pure ()
  match ← unfoldDefinition? ty with
  | some ty => asFree ty
  | none => throwError "lift: expected a `Free` computation, got{indentExpr ty}"

def isFree (ty : Lean.Expr) : MetaM Bool := do
  try discard <| asFree ty; return true catch _ => return false

end Freigen.Ast.Macro
