module

public import Freigen.Ast.Macro.Translate.Scope

public meta section

/-!
Find the AST atom for a source value in the current scope.
When no atom is available, identify the term that must be bound first.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

variable {l : LiftEnv}

/-- Whether source values of type `ty` are AST values themselves. -/
def isObj (ty : Lean.Expr) : M l Bool := do
  return isValType ty || (← isObjType l ty)

/-- The type of `v`, if it is a structure represented by its packing. -/
def structTpOf? (v : Lean.Expr) : M l (Option Lean.Expr) := do
  let σ ← instantiateMVars (← inferType v)
  -- Cheap tests first: this runs on every `let`, operand and rule argument.
  if isValType σ then return none
  let σ ← whnfR σ
  let .const S _ := σ.getAppFn | return none
  let repHeads := (← read).repHeads
  if repHeads.contains S then return none
  unless (← isUserStruct S) || S == ``Array || S == ``Vector do return none
  -- Pairs, arrays and vectors only hold structures if one occurs in their type.
  if S == ``Prod || S == ``Array || S == ``Vector then
    let env ← getEnv
    let user := σ.foldConsts false fun c acc => acc || (c != ``Prod && !repHeads.contains c &&
      isStructure env c && !isClass env c &&
      match env.getModuleIdxFor? c with
      | some idx => ![`Init, `Std, `Lean].contains env.header.moduleNames[idx.toNat]!.getRoot
      | none => true)
    unless user do return none
  if ← isObj σ then return none
  structTp? l σ

/-- The structure and field a projection `s.f` reads. -/
def projOf? (t : Lean.Expr) : MetaM (Option (Lean.Expr × Name)) := do
  if let .proj S i s := t then return some (s, (getStructureFields (← getEnv) S)[i]!)
  let some f := t.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? f | return none
  unless t.getAppNumArgs == info.numParams + 1 do return none
  let S := (← getConstInfoCtor info.ctorName).induct
  return some (t.appArg!, (getStructureFields (← getEnv) S)[info.i]!)

/-- Find the atom bound to the packing of `t`, exactly or up to how its
types are spelled (`BitVec 32` or `M.V (.int 32)`). -/
def findRep? (t : Lean.Expr) : M l (Option Lean.Expr) := do
  let c ← read
  if let some y := c.findPacking? (· == t) then return some y
  -- All unit values are `()`, by eta, however they are written.
  let isUnit (e : Lean.Expr) := e.isConstOf ``Unit.unit || e.isConstOf ``PUnit.unit
  if isUnit t then
    if let some y := c.findPacking? isUnit then return some y
  -- Pairs and projections by their components: their types follow, however spelled
  -- (`ctx.W` or `(model P).V (.base .wire)`).
  let comps (e : Lean.Expr) : Option (Array Lean.Expr) :=
    if let some (a, b) := pair? e then some #[a, b]
    else if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then some #[e.appArg!]
    else none
  for rep in c.reps.reverse do
    let ⟨k, y, none⟩ := rep | continue
    unless k.getAppFn.constName? == t.getAppFn.constName? && k.getAppNumArgs == t.getAppNumArgs do
      continue
    if let (some ck, some ct) := (comps k, comps t) then
      if ck == ct then return some y
      continue
    if ← withNewMCtxDepth (withReducible (isDefEq k t)) then return some y
  return none

/-- The AST term `P` with every pair and projection in it that has an atom
replaced by the atom, bottom-up. -/
partial def lookupRep (P : Lean.Expr) : M l Lean.Expr := do
  let P := collapse P
  let P ← if let some (a, b) := pair? P then
      pure <| collapse (mkApp2 P.appFn!.appFn! (← lookupRep a) (← lookupRep b))
    else if P.isAppOfArity ``Prod.fst 3 || P.isAppOfArity ``Prod.snd 3 then
      pure <| mkApp P.appFn! (← lookupRep P.appArg!)
    else pure P
  return (← findRep? P).getD P

/-- The lift's representation of the value `s`, if it has one and something
packed (a structure's field) may be it. -/
def liftRepOf? (s : Lean.Expr) : M l (Option Lean.Expr) := do
  unless (← read).hasPackings do return none
  let σ ← instantiateMVars (← inferType s)
  if (← isProp σ) || (← isObj σ) then return none
  try some <$> reflectRep l σ catch _ => pure none

mutual
/-- `t` is the erasure (`s.val`) of the value `s` the lift represents: `s`'s AST term. -/
partial def erasureOf? (t s : Lean.Expr) : M l (Option Lean.Expr) := do
  let some r ← liftRepOf? s | return none
  let e ← repOf (← l.erase r s)
  unless e == t do return none
  astOf s

/-- The AST term (an atom, or a tuple or projections of atoms) whose value is,
definitionally, the packing of the source term `t`: for a structure known
through `reps`, a field of one, or a constructor application of such terms. -/
partial def astOf (t : Lean.Expr) : M l (Option Lean.Expr) := do
  let t := (← instantiateMVars t).consumeMData
  if ← isAtom t then return t
  if let some y ← findRep? t then return y
  let t' ← whnfStruct t
  if t' != t then return ← astOf t'
  if let some (s, f) ← projOf? t then
    let some _ ← structTpOf? s | return ← erasureOf? t s
    let some v ← structView? (← inferType s) | return none
    let some j := v.dataFields.idxOf? f | return none
    let some P ← astOf s | return none
    return some (← lookupRep (← components P v.dataFields.size)[j]!)
  let σ ← instantiateMVars (← inferType t)
  let some _ ← structTpOf? t | return none
  let some v ← structView? σ | return none
  unless t.isAppOfArity v.ctor.getAppFn.constName! (v.numParams + v.fields.size) do return none
  let mut cs := #[]
  for c in t.getAppArgs[v.numParams:].toArray, isProof in v.proof do
    if isProof then continue
    let some P ← astOf c | return none
    cs := cs.push P
  lookupRep (← mkTuple cs.toList)
end

/-- Whether `e` is built from atoms by pairs and projections: an AST value
to bind, not a source term. -/
partial def isAstTerm (e : Lean.Expr) : M l Bool := do
  if ← isAtom e then return true
  if let some (x, y) := pair? e then
    return (← isAstTerm x) && (← isAstTerm y)
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then return ← isAstTerm e.appArg!
  return e.isConstOf ``Unit.unit || e.isAppOfArity ``PUnit.unit 0

/-- Replace packed terms by their AST atoms. Return a proof of equality
when the replacement does not hold by definition. -/
partial def normPackP (e : Lean.Expr) : M l (Lean.Expr × Option Lean.Expr) := do
  let e ← whnfStruct e
  if let some (x, y) := pair? e then
    let (a, pa) ← normPackP x
    let (b, pb) ← normPackP y
    let pair := e.appFn!.appFn!
    let pf ← if pa.isNone && pb.isNone then pure none else
      let pa ← match pa with | some p => pure p | none => mkEqRefl a
      let pb ← match pb with | some p => pure p | none => mkEqRefl b
      pure (some (← mkAppM ``congr #[← mkAppM ``congrArg #[pair, pa], pb]))
    return (← lookupRep (mkApp2 pair a b), pf)
  if let some P ← astOf e then return (P, none)
  -- The packing of an array or vector (`xs.map f`) is the atom packing `xs`.
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Array.map, #[_, _, _, xs] =>
    if let some P ← astOf xs then return (P, none)
  | some ``Vector.map, #[_, _, _, f, xs] =>
    if let some P ← astOf xs then
      -- A literal's atom is the literal of the packings: `vector_map_lit` relates them.
      let literal ← whnfStruct xs
      if let some (_, _, arr, proof) := literal.app4? ``Vector.mk then
        if (vecLitElems? literal).isSome then
          let pf ← mkAppOptM ``vector_map_lit #[none, none, none, f, arr.appArg!, proof]
          return (P, some (← mkEqSymm pf))
      return (P, none)
  | _, _ => pure ()
  if let some (s, _) ← projOf? e then
    let rep := (← read).reps.find? fun r => r.proof.isSome && r.source == s
    if let some ⟨_, target, some proof⟩ := rep then
      let fty ← whnf (← inferType proof)
      if let some (_, _, rhs) := fty.eq? then
        if (← repOf rhs) == e then return (target, some proof)
  return (e, none)

/-- `normPackP` without the proof. -/
def normPack (e : Lean.Expr) : M l Lean.Expr := return (← normPackP e).1

/-- The structure value, read by the projections of `t`, that no atom packs: the
innermost one. -/
partial def structRoot? (t : Lean.Expr) : M l (Option Lean.Expr) := do
  let some (s, _) ← projOf? (← whnfStruct t) | return none
  let some _ ← structTpOf? s | return none
  if (← astOf s).isSome then return none
  return (← structRoot? s).getD s

/-- Find an atom representing `y` using a recorded proof, a hypothesis or
the erasure of `y`. Return a term to bind first if the erasure needs an atom. -/
def represent (goal : Lean.Expr) : M l (Except Lean.Expr Lean.Expr) := do
  let c ← read
  let goal := (← instantiateMVars goal).headBeta
  let rhs := goal.appArg!
  let isProjApp ← match rhs.getAppFn.constName? with
    | some f => pure (← getProjectionFnInfo? f).isSome
    | none => pure false
  let y := if rhs.isAppOf ``Lift.erase || isProjApp then rhs.appArg! else rhs
  for rep in c.reps do
    let some proof := rep.proof | continue
    if rep.source == y then
      if ← isDefEq goal (← inferType proof) then return .ok proof
  -- A projection such as `o.isSome` may still occur in a dependent term such as `o.get h`.
  for rep in c.reps do
    let some proof := rep.proof | continue
    if (y.find? (· == rep.source)).isSome then
      if ← commitWhen (m := MetaM) (isDefEq goal (← inferType proof)) then return .ok proof
  if y.isFVar then
    for h in c.hyps do
      let hty ← inferType h
      if hty.containsFVar y.fvarId! then
        if ← isDefEq hty goal then return .ok h
  let goal ← whnfR goal
  if let some (_, xm, rhs) := goal.eq? then
    -- A packing, or a term known through `reps`, is its atom.
    let (r, pf?) ← normPackP (← repOf rhs)
    if ← isAtom r then
      if ← isDefEq xm r then return .ok (← match pf? with | some p => pure p | none => mkEqRefl r)
    else if !r.hasFVar then
      -- A closed value (`()`): any atom equal to it represents it.
      for a in c.atoms.reverse do
        let matchesAtom ← commitWhen (m := MetaM) do return (← isDefEq a r) && (← isDefEq xm a)
        if matchesAtom then return .ok (← mkEqRefl a)
    else if !c.reps.any (fun rep => rep.proof.isSome && (r.find? (· == rep.source)).isSome) then
      return .error r
  throwError "lift: cannot represent the source term as required by{indentExpr goal}"

end Freigen.Ast.Macro
