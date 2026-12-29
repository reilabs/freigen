module

public import Freigen.Ast.Macro.LiftEnv

public meta section

/-!
Reflect source types into AST types. Use the lift to represent values that need erasure.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

/-- Whether `ty` is the type of values of some object type: a variable of it
stands for an AST variable. -/
def isValType (ty : Lean.Expr) : Bool :=
  ty.isAppOf ``Language.Model.V || ty.isAppOf ``Tp.denote

/-! ## Types and shapes -/

/-- Reflect `ty` into a base type of the language, by unifying it with the
values of each registered base type. -/
def reflectBase (l : LiftEnv) (ty : Q(Type)) : MetaM (Option l.Base) := do
  for b in l.bases do
    let c ← mkConstWithFreshMVarLevels b
    let (args, _, _) ← forallMetaTelescopeReducing (← inferType c)
    let bv : l.Base := mkAppN c args
    if ← isDefEq (l.val q(Tp.base $bv)) ty then
      let bv ← instantiateMVars bv
      unless bv.hasExprMVar do return some bv
  return none

partial def reflectTp (l : LiftEnv) (ty : Q(Type)) : MetaM l.Tp := do
  if let some b ← reflectBase l ty then return q(Tp.base $b)
  let ty ← whnf ty
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``UInt32, #[] => throwError "lift: `UInt32` is not supported yet; use `BitVec 32`"
  | some ``BitVec, #[n] =>
    let n : Q(Nat) := n
    return q(Tp.int $n)
  | some ``Bool, #[] => return q(Tp.bool)
  | some ``PUnit, #[] => return q(Tp.unit)
  | some ``Prod, #[a, b] =>
    let a ← reflectTp l a
    let b ← reflectTp l b
    return q(Tp.prod $a $b)
  | some ``Array, #[a] => return q(Tp.array $(← reflectTp l a))
  | some ``Vector, #[a, n] =>
    let n : Q(Nat) := n
    return q(Tp.vec $n $(← reflectTp l a))
  | _, _ => throwError "lift: unsupported type{indentExpr ty}"

partial def reflectData (l : LiftEnv) (ty : Q(Type)) : MetaM l.DataTp := do
  if let some b ← reflectBase l ty then
    return q(DataTp.base $b)
  let ty ← whnf ty
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``UInt32, #[] => throwError "lift: `UInt32` is not supported yet; use `BitVec 32`"
  | some ``BitVec, #[n] =>
    let n : Q(Nat) := n
    return q(DataTp.int $n)
  | some ``Bool, #[] => return q(DataTp.bool)
  | some ``PUnit, #[] => return q(DataTp.unit)
  | some ``Prod, #[a, b] =>
    let a ← reflectData l a
    let b ← reflectData l b
    return q(DataTp.prod $a $b)
  | some ``Array, #[a] => return q(DataTp.array $(← reflectData l a))
  | some ``Vector, #[a, n] =>
    let n : Q(Nat) := n
    return q(DataTp.vec $n $(← reflectData l a))
  | _, _ => throwError "lift: not a data type{indentExpr ty}"

def isObjType (l : LiftEnv) (ty : Lean.Expr) : MetaM Bool := do
  try discard <| reflectTp l ty; return true catch _ => return false

/-- The data type of an object type, if it is one. -/
partial def dataOfTp (l : LiftEnv) (t : l.Tp) : MetaM l.DataTp := do
  let t ← whnfR t
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``Tp.base, #[_, b] =>
    let b : l.Base := b
    return q(DataTp.base $b)
  | some ``Tp.int, #[_, n] =>
    let n : Q(Nat) := n
    return q(DataTp.int $n)
  | some ``Tp.bool, #[_] => return q(DataTp.bool)
  | some ``Tp.unit, #[_] => return q(DataTp.unit)
  | some ``Tp.prod, #[_, a, b] =>
    let a ← dataOfTp l a
    let b ← dataOfTp l b
    return q(DataTp.prod $a $b)
  | some ``Tp.array, #[_, a] => return q(DataTp.array $(← dataOfTp l a))
  | some ``Tp.vec, #[_, n, a] =>
    let n : Q(Nat) := n
    return q(DataTp.vec $n $(← dataOfTp l a))
  | _, _ => throwError "lift: not a data type{indentExpr t}"

/-- Keep only the proof that the original type contains no functions. -/
def fnFree (l : LiftEnv) (t : l.Tp) : MetaM (l.FnFree t) := do
  whnfR (← mkAppM ``Subtype.property #[← dataOfTp l t])

/-- A projection applied to a variable, as the projection function's
application, as the source writes it. -/
partial def projToApp (e : Lean.Expr) : MetaM Lean.Expr := do
  match e with
  | .proj S i s => mkProjection (← projToApp s) (getStructureFields (← getEnv) S)[i]!
  | _ => return e

/-- The representative a relation `x = rhs` names. For an erasure
`erase s a`, the erasure is unfolded until it is `a`, a projection of `a` (as
the source writes it), or a value no longer mentioning `a` (`()`, a field of
a constructor application); nothing beyond it is unfolded. -/
partial def repOf (rhs : Lean.Expr) : MetaM Lean.Expr := do
  let isProjApp ← match rhs.getAppFn.constName? with
    | some f => pure (← getProjectionFnInfo? f).isSome
    | none => pure false
  unless rhs.isAppOf ``Lift.erase || isProjApp do return rhs
  let a := rhs.appArg!
  -- Bound variables stay: they are the AST's atoms.
  let whnfCore (e : Lean.Expr) := withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)
  let rec go (e : Lean.Expr) (fuel : Nat) : MetaM Lean.Expr := do
    let e := e.headBeta
    if e == a || !(e.find? (· == a)).isSome then return e
    if let .proj _ _ s := e then
      if s == a then return ← projToApp e
    if let some f := e.getAppFn.constName? then
      if let some info ← getProjectionFnInfo? f then
        if e.getAppNumArgs == info.numParams + 1 && e.appArg! == a then
          -- A projection of a constructor application reduces; of a variable,
          -- it is the representative.
          let S := (← getConstInfoCtor info.ctorName).induct
          let e' ← whnfCore (.proj S info.i a)
          unless e'.isProj do return ← go e' (fuel - 1)
          return e
    if fuel == 0 then return e
    let e' ← whnfCore e
    if e' != e then return ← go e' (fuel - 1)
    -- A field of the erasure, which is a definition.
    if let .proj .. := e.getAppFn then
      if let some f ← reduceProj? e.getAppFn then return ← go (mkAppN f e.getAppArgs) (fuel - 1)
    match ← unfoldDefinition? e with
    | some e' => go e' (fuel - 1)
    | none => return e
  go rhs 64

/-- The representation of the source type `σ` in the lift: the one
constructor of the lift's representation type that represents `σ`. For an
object type, its AST type is the type's own, found first: unification
cannot solve `M.V ?t = σ` for `?t`. -/
def reflectRep (l : LiftEnv) (σ : Lean.Expr) : MetaM Lean.Expr := do
  let obj ← isObjType l σ
  let t ← if obj then reflectData l σ
    else mkFreshExprMVarQ l.dataTp
  let repTy ← whnf (l.rep t σ)
  let candidates ← match repTy.getAppFn.constName? with
    | some name => do
      let .inductInfo info ← getConstInfo name | pure []
      pure info.ctors
    | none => pure []
  let found ← candidates.filterMapM fun ctor => withoutModifyingState do
    let c ← mkConstWithFreshMVarLevels ctor
    let (args, _, cty) ← forallMetaTelescopeReducing (← inferType c)
    -- Avoid unfolding `Tp.denote` at an unknown type.
    if !obj && isValType cty.appArg! then return none
    unless ← isDefEq cty repTy do return none
    let s ← instantiateMVars (mkAppN c args)
    return if s.hasExprMVar then none else some s
  match found with
  | [s] => return s
  | [] =>
    if (σ.find? (·.isConstOf ``UInt32)).isSome then
      throwError "lift: `UInt32` is not supported yet; use `BitVec 32`{indentExpr σ}"
    throwError "lift: no representation of the source type{indentExpr σ}"
  | _ => throwError "lift: several representations of the source type{indentExpr σ}\n\
      {found.map indentExpr}"

/-- The AST type a representation is indexed by. -/
def repData (l : LiftEnv) (s : Lean.Expr) : MetaM l.DataTp := do
  let t ← mkFreshExprMVarQ l.dataTp
  let σ ← mkFreshExprMVarQ q(Type)
  unless ← isDefEq (← inferType s) (l.rep t σ) do
    throwError "lift: internal error, not a representation{indentExpr s}"
  instantiateMVars t

def isEmptyType (ty : Lean.Expr) : MetaM Bool := do
  let ty ← whnf ty
  return ty.isConstOf ``Empty || ty.isConstOf ``PEmpty

/-- `fun b => nomatch b` over an empty type `bt`, into `C b`. -/
def absurdLam (n : Name) (bt : Lean.Expr) (C : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr :=
  withLocalDeclD n bt fun b => do
    let elim := if (← whnf bt).isConstOf ``Empty then ``Empty.elim else ``PEmpty.elim
    mkLambdaFVars #[b] (← mkAppOptM elim #[← C b, b])

end Freigen.Ast.Macro
