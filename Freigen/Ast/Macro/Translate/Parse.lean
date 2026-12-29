module

public import Freigen.Ast.Macro.LiftEnv

public meta section

/-!
Read one layer of an elaborated computation. Leave binders closed until
the certificate rule supplies the local context for the body.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open scoped Qq

/-- One computation to certify. -/
structure Goal (l : LiftEnv) where
  context : l.Ctx
  output : l.Tp
  result : Q(Type)
  source : l.Computation context result
  relation : l.Rel output result

inductive Exit
  | ret | yield | done
  deriving BEq

inductive View
  | letValue (name : Name) (ty rhs body : Lean.Expr) (nondep : Bool)
  | localLambda (name : Name) (ty rhs body : Lean.Expr)
  | exit (kind : Exit) (value : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
  | bind (action cont : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
  | tail (action : Lean.Expr)

/-- Drop unused `let`s and `have`s at the head of a continuation's body: what
the elaborator leaves of `let _ ← x` when `x` returns a structure. -/
partial def dropDeadLets (k : Lean.Expr) : Lean.Expr :=
  match k with
  | .lam n t b bi => .lam n t (go b) bi
  | _ => k
where
  go (b : Lean.Expr) : Lean.Expr :=
    match b with
    | .letE _ _ _ body _ => if body.hasLooseBVar 0 then b else go (body.lowerLooseBVars 1 1)
    | .mdata _ e => go e
    | _ => b

def parseSource (s : Lean.Expr) : MetaM View := do
  let s := s.consumeMData.headBeta
  if let .letE n ty v b nd := s then
    if v.isLambda && (← isFree (← inferType (← etaExpand v)).getForallBody) then
      return .localLambda n ty v b
    return .letValue n ty v b nd
  match s.getAppFn.constName?, s.getAppArgs with
  | some ``Pure.pure, #[_, _, _, v] =>
    let put := mkApp s.appFn!
    let step (kind : Exit) (value : Lean.Expr) :=
      View.exit kind value (fun y => put (mkApp v.appFn! y))
    match v.getAppFn.constName?, v.getAppArgs with
    | some ``ForInStep.yield, #[_, value] => return step .yield value
    | some ``ForInStep.done, #[_, value] => return step .done value
    | _, _ => return .exit .ret v put
  | some ``Bind.bind, #[_, _, _, _, action, cont] =>
    let cont := dropDeadLets cont
    let rebuild (x : Lean.Expr) := mkApp2 s.appFn!.appFn! x cont
    return .bind action.consumeMData.headBeta cont rebuild
  | _, _ => return .tail s

end Freigen.Ast.Macro
