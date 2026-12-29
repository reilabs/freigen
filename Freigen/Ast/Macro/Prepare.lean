module

public import Freigen.Ast.Loop
public import Freigen.Ast.Macro.Discover
public import Freigen.Ast.Macro.Representation.Structures
public import Freigen.Ast.Macro.Rules.Builtins

public meta section

/-!
Prepare the rule index and the interfaces of all definitions before proving any body.
A pure helper becomes a computation whose result is equal to the original call.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

/-- A source function with its AST types and the relations required by `FnCert`. -/
structure PreparedFunction (l : LiftEnv) where
  source : Source
  /-- AST context. -/
  δ : l.Ctx
  /-- Keep the source spelling for instance synthesis. -/
  sourceCtx : l.Ctx
  inp : l.Tp
  out : l.Tp
  Ri : l.Rel inp source.inputType
  Ro : l.ResultRel out source.inputType source.resultFamily
  /-- Unary monadic function used by `FnCert`. -/
  src : l.Fn sourceCtx source.inputType source.resultFamily

/-- Translation settings shared by all bodies. -/
structure Context (l : LiftEnv) where
  /-- All listed helper keys, including later definitions. -/
  helpers : Array DefKey
  /-- The domain of `F` as written in the source. -/
  Γ' : Q(Type)
  F : l.Effects
  /-- Type heads represented by the lift instead of structure packing. -/
  repHeads : Array Name := #[]
  /-- Candidate rules grouped by source head, in search order. -/
  table : Std.HashMap Name (Array Entry)
  /-- Operation wrappers to unfold. -/
  wrappers : Array Name
  /-- Extra definitions allowed during matching. -/
  unfoldable : Array Name

/-- The context of a source: the same as the AST's. -/
def astCtx (l : LiftEnv) (γs : Lean.Expr) : MetaM l.Ctx := do
  let some γ ← checkTypeQ γs l.ctx |
    throwError "lift: the source's context{indentExpr γs}\nis not a context of the language"
  return γ

/-- Only data can cross the program boundary. -/
structure Boundary (l : LiftEnv) where
  fn : PreparedFunction l
  inputData : l.FnFree fn.inp
  outputData : l.FnFree fn.out

private def asData {l : LiftEnv} (t : l.Tp) (h : l.FnFree t) : l.DataTp := q(⟨$t, $h⟩)

def Boundary.iT {l : LiftEnv} (p : Boundary l) : l.DataTp :=
  asData p.fn.inp p.inputData

def Boundary.oT {l : LiftEnv} (p : Boundary l) : l.DataTp :=
  asData p.fn.out p.outputData

/-- Inputs to program certification. -/
structure ProgramPlan (l : LiftEnv) where
  /-- Shared translation settings. -/
  context : Context l
  /-- Entry point interface. -/
  boundary : Boundary l
  /-- Helpers in certification order. -/
  definitions : Array (PreparedFunction l)

/-- A completed proof and its public interface. -/
structure CertifiedProgram (l : LiftEnv) where
  /-- Entry point interface for the generated theorem. -/
  boundary : Boundary l
  /-- Proof of `ProgCert` containing the AST. -/
  proof : Lean.Expr

/-- Replace a source definition applied to an argument by its body. -/
def unfoldSrc (src val : Lean.Expr) (t : Lean.Expr) : Lean.Expr :=
  if t.isApp && t.appFn! == src then val.beta #[t.appArg!] else t

/-- The AST takes one argument. Give nullary helpers a unit binder. -/
def Source.unary (f : Source) (e : Lean.Expr) : Lean.Expr :=
  if f.input.isSome then e else .lam `u (mkConst ``Unit) e .default

/-- Match calls inside the added `pure` as well as direct calls. -/
def Source.expand (f : Source) (t : Lean.Expr) : Lean.Expr :=
  t.replace fun e =>
    if f.input.isNone then if e == f.app then some f.body else none
    else if e.isApp && e.appFn! == f.app then some (f.body.beta #[e.appArg!]) else none

/-- Prepare a helper or local lambda. Pure definitions use the enclosing context. -/
def prepareFunction (l : LiftEnv) (F : l.Effects) (ambient : l.Ctx) (f : Source) :
    MetaM (PreparedFunction l) := do
  let τ := f.inputType
  let src := f.unary f.app
  let (inp, Ri) ← relFor l τ
  let (out, Ro) ← relForDep l τ f.resultFamily
  trace[Freigen.lift] "{← f.name} : {inp} → {out}"
  let sourceCtx := f.context.getD ambient
  let δ ← astCtx l sourceCtx
  let (src, Ro) ← if f.context.isSome then pure (src, Ro) else do
    -- A pure call also proves that the result equals the original expression.
    let m ← mkAppOptM ``Free #[none, F, none, ambient]
    withLocalDeclDQ `y τ fun y => do
      let σ : Q(Type) := f.resultFamily.beta #[y]
      let value := src.beta #[y]
      let src ← mkLambdaFVars #[y] (← mkAppOptM ``Pure.pure #[m, none, σ, value])
      let rel ← withLocalDeclDQ `v (l.val out) fun v => withLocalDeclDQ `a σ fun a => do
        mkLambdaFVars #[y, v, a] (mkAnd (← mkEq a value) (Ro.beta #[y, v, a]))
      return (src, rel)
  return { source := f, δ, sourceCtx, inp, out, Ri, Ro, src }

def prepareBoundary (l : LiftEnv) (F : l.Effects) (main : Source) : MetaM (Boundary l) := do
  let some context := main.context |
    throwError "lift: entry point `{← main.name}` must return a `Free` computation"
  unless main.input.isSome do
    throwError "lift: `{privateToUserName (← main.name)}` must take exactly one argument"
  let fn ← prepareFunction l F context main
  return { fn, inputData := ← fnFree l fn.inp, outputData := ← fnFree l fn.out }

def prepare (session : Session) : Term.TermElabM (ProgramPlan session.liftEnv) := do
  let l := session.liftEnv
  let F := session.effects
  let keyed ← session.rules.mapM fun r => (ruleEntry r : MetaM _)
  -- The language's contexts, as the source's effects state them, so their
  -- instances are found.
  let Γ' := (← whnf (← inferType F)).bindingDomain!
  let entries := (← staticEntries l) ++ #[← iteEntry l Γ' F]
  let mut table : Std.HashMap Name (Array Entry) := {}
  for e in entries do
    let n ← e.head
    table := table.insert n ((table.getD n #[]).push (.pattern e))
  -- Counted loops, for every language.
  let loops ← [``ExprCert.forIn', ``ExprCert.forIn'_tail, ``ExprCert.forIn,
    ``ExprCert.forIn_tail].toArray.mapM fun r => (ruleEntry r : MetaM _)
  for (n, e) in keyed ++ loops do
    table := table.insert n ((table.getD n #[]).push e)
  -- The source types the lift represents itself: the heads its representations index.
  let repHeads ← do
    let data ← mkFreshExprMVarQ l.dataTp
    let source ← mkFreshExprMVarQ q(Type)
    let repTy ← whnf (l.rep data source)
    let some I := repTy.getAppFn.constName? | pure #[]
    let .inductInfo ii ← getConstInfo I | pure #[]
    ii.ctors.toArray.filterMapM fun ctor => do
      let (_, _, cty) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels ctor))
      let σ ← whnfR cty.appArg!
      if isValType σ then return none
      return σ.getAppFn.constName?
  let boundary ← prepareBoundary l F session.main
  let definitions ← session.definitions.mapM fun h => (prepareFunction l F boundary.fn.δ h : MetaM _)
  let helpers := session.definitions.map Source.key
  let context : Context l :=
    { Γ', F, helpers, repHeads, table, wrappers := session.wrappers
      unfoldable := session.unfoldable }
  return { context, boundary, definitions }

end Freigen.Ast.Macro
