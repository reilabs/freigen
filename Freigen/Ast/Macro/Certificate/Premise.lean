module

public import Freigen.Ast.Macro.Translate.Parse
public import Freigen.Ast.Macro.Representation.Representatives

public meta section

/-!
Prove rule premises under their binders. Substitute equalities and record
representatives before passing a child computation to the body driver.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

variable {l : LiftEnv}

/-- The binder name the source gives a continuation's argument, if any. -/
def sourceBinder (body : Lean.Expr) : Option Name :=
  match body with
  | .app _ (.app (.lam n ..) (.bvar 0)) => some n
  | _ => none

/-- A premise `v = y` between an atom `v` and another variable `y`, up to
reduction. -/
def substEq (d : Lean.Expr) (fresh : Array Lean.Expr) : M l (Option (Lean.Expr × Lean.Expr)) := do
  let some (_, lhs, rhs) := (← whnfR d).eq? | return none
  let v := lhs.consumeMData
  let y ← whnf rhs
  -- An outer variable can be the reduced value of a call. Keep the call as its representative.
  unless v.isFVar && y.isFVar && fresh.contains y && v != y && (← isAtom v) do return none
  return some (v, y)

/-- A premise `v = pack y` between an atom `v` and a structure variable `y`
not yet represented: `v`, `y` and the packing. -/
def substPack (d : Lean.Expr) (pending : Array Lean.Expr) :
    M l (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let some (_, lhs, rhs) := (← whnfR d).eq? | return none
  let v := lhs.consumeMData
  unless v.isFVar && (← isAtom v) do return none
  for y in pending do
    let some _ ← structTpOf? y | continue
    let σ ← inferType y
    let packed ← packTerm l σ y
    unless ← isDefEq rhs packed do continue
    return some (v, y, packed)
  return none

/-- A premise `a = t` of the current rule, between a source variable `a` it binds and a
source term `t`. -/
def substSrc (d : Lean.Expr) (fresh : Array Lean.Expr) : M l (Option (Lean.Expr × Lean.Expr)) := do
  let some (_, lhs, rhs) := (← whnfR d).eq? | return none
  let a := lhs.consumeMData
  let t := rhs.consumeMData
  unless a.isFVar && fresh.contains a && !t.isFVar && !t.containsFVar a.fvarId! do return none
  if isValType (← inferType a) then return none
  return some (a, t)

/-- A premise `v = t` of the current rule, between an AST variable `v` it binds and a
source term `t` of an object type that is no other binder's (a call's value): `v`, `t`
and `t` as its own packing. -/
def substVal (d : Lean.Expr) (pending fresh : Array Lean.Expr) :
    M l (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let some (_, lhs, rhs) := (← whnfR d).eq? | return none
  let v := lhs.consumeMData
  let t := rhs.consumeMData
  unless v.isFVar && fresh.contains v && (← isAtom v) && !t.isFVar do return none
  unless isValType (← inferType v) do return none
  if t.containsFVar v.fvarId! || pending.any (fun g => g.isFVar && t.containsFVar g.fvarId!) then
    return none
  unless ← isObj (← inferType t) do return none
  return some (v, t, t)

/-- `Eq.ndrec p h : motive y`, for `p : motive v` and `h : v = y`, assigning
the AST holes of `motive v` from `p` (which `mkAppM` would not). -/
def mkNdrec (v y motive p h : Lean.Expr) : MetaM Lean.Expr := do
  unless ← isDefEq (← inferType p) (motive.beta #[v]) do
    throwError "lift: internal error, cannot transport{indentExpr p}"
  let α ← inferType v
  let u ← getLevel α
  let w ← getLevel (motive.beta #[v])
  return mkApp6 (mkConst ``Eq.ndrec [w, u]) α v motive p y h

/-! ## Builtins -/

private def builtinArgs? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (some ``Builtin.denote, #[_, model, _, _, builtin, args]) :=
    (e.getAppFn.constName?, e.getAppArgs) | none
  return (model, builtin, args)

/-- Try each operand separately. A failed match must leave no assignments. -/
private partial def unifyOperands (xs ys : Lean.Expr) : MetaM Unit := do
  unless xs.isAppOf ``HList.cons && ys.isAppOf ``HList.cons do return
  let .app (.app _ x) xs := xs | return
  let .app (.app _ y) ys := ys | return
  discard <| commitWhen (isDefEq x y)
  unifyOperands xs ys

/-- Prove that a builtin succeeds: by computation, unfolding the values of
bound variables, or from the source's proof (an array access's bounds, or that
a checked operation answers). -/
def builtinSucceeds (ty lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  if ← withConfig (fun c => { c with zetaDelta := true }) (isDefEq lhs rhs) then
    return ← mkEqRefl rhs
  for n in [``Builtin.denote_arrGet, ``Builtin.denote_vecGet, ``Builtin.denote_arrSet,
      ``Builtin.denote_vecSet, ``Builtin.denote_arith, ``Builtin.denote_arrGet_map,
      ``Builtin.denote_arrSet_map, ``Builtin.denote_arrPush_map, ``Builtin.denote_arrLen_map,
      ``Builtin.denote_arrEmpty_map, ``Builtin.denote_vecGet_map, ``Builtin.denote_vecSet_map] do
    let proof? ← commitWhenSome? do
      let c ← mkConstWithFreshMVarLevels n
      let (args, _, concl) ← forallMetaTelescopeReducing (← inferType c)
      -- The arguments first (they determine a packing's `f`), or else the result first (it
      -- determines what a packed operand hides: `x` in `f x`).
      let unify : MetaM Bool := withConfig (fun c => { c with zetaDelta := true }) do
        if ← commitWhen (isDefEq concl ty) then return true
        -- The builtin (and so the AST types) before the result, whose packing function's
        -- type `β → M.V a` only unifies once `a` is known.
        let some (_, lhs', rhs') := concl.eq? | return false
        if let (some (model, op, xs), some (model', op', ys)) :=
            (builtinArgs? lhs', builtinArgs? lhs) then
          unless (← isDefEq model model') && (← isDefEq op op') do return false
          unifyOperands xs ys
        pure ((← isDefEq rhs' rhs) && (← isDefEq concl ty))
      if ← unify then
        let p ← instantiateMVars (mkAppN c args)
        unless p.hasExprMVar do return some p
      return none
    if let some proof := proof? then return proof
  throwError "lift: cannot show that this builtin succeeds{indentExpr ty}"

/-- AST holes over empty types: blocks of operations that have none. -/
def fillEmptyHoles (r : RuleInst) : MetaM Unit := do
  for (_, m, bi) in r.args do
    if bi.isInstImplicit || (← m.mvarId!.isAssigned) then continue
    let ty ← instantiateMVars (← inferType m)
    if let .forallE n d body _ := ty then
      if ← isEmptyType d then
        unless ← isDefEq m (← absurdLam n d fun b => return body.instantiate1 b) do
          throwError "lift: cannot fill an empty hole of `{r.name}`"

abbrev Visit (l : LiftEnv) := Goal l → M l Lean.Expr

mutual

/-- Open a rule premise and substitute equalities as they appear. Once all
hypotheses are in scope, resolve the remaining source variables and prove
the goal. `unfold` exposes the source body at the leaf. -/
partial def premise (visit : Visit l) (ty : Lean.Expr) (unfold : Lean.Expr → Lean.Expr := id)
    (pending : Array Lean.Expr := #[]) (rename : Name → Option Name := fun _ => none)
    (fresh : Array Lean.Expr := #[]) : M l Lean.Expr := do
  match ty with
  | .forallE n d b _ =>
    if ← isEmptyType d then
      return ← absurdLam n d fun x => return b.instantiate1 x
    let n := (rename n).getD ((sourceBinder b).getD n)
    withLocalDeclD n d fun x => do
      let rest := b.instantiate1 x
      let fresh := fresh.push x
      if ← isProp d then
        -- A conjunction is its conjuncts, in order.
        let dw ← whnfR d
        if let some (p, q) := dw.and?.filter (fun _ => !rest.containsFVar x.fvarId!) then
          let split := Lean.mkForall `h .default p (Lean.mkForall `h .default q rest)
          let P ← premise visit split unfold pending rename fresh
          return ← mkLambdaFVars #[x]
            (mkApp2 P (mkApp3 (mkConst ``And.left) p q x) (mkApp3 (mkConst ``And.right) p q x))
        if let some (v, y) ← substEq d fresh then
          let p ← premise visit (rest.replaceFVar y v) unfold (pending.erase y) rename fresh
          let motive ← mkLambdaFVars #[y] rest
          return ← mkLambdaFVars #[x] (← mkNdrec v y motive p x)
        -- A source variable equal to a source term (a call's result, `a = g e`) is that
        -- term: substituting a variable keeps the rest well-typed.
        if let some (a, t) ← substSrc d fresh then
          let p ← premise visit (rest.replaceFVar a t) unfold
            (pending.map fun e => e.replaceFVar a t) rename fresh
          let α ← inferType a
          let hsym := mkApp4 (mkConst ``Eq.symm [← getLevel α]) α a t x
          return ← mkLambdaFVars #[x] (← mkNdrec t a (← mkLambdaFVars #[a] rest) p hsym)
        -- An AST variable equal to the packing of a source term (a structure, or a call's
        -- value) is bound to it.
        let rep? ← match ← substPack d pending with
          | some r => pure (some r)
          | none => substVal d pending fresh
        if let some (v, a, packed) := rep? then
          return ← mkLambdaFVars #[x] (← bindRepAt visit v a packed x rest unfold pending rename fresh)
        let p ← withReader (fun c => { c with hyps := c.hyps.push x })
          (premise visit rest unfold pending rename fresh)
        return ← mkLambdaFVars #[x] p
      if ← isObj d then
        return ← mkLambdaFVars #[x] (← withAtom x (premise visit rest unfold pending rename fresh))
      mkLambdaFVars #[x] (← premise visit rest unfold (pending.push x) rename fresh)
  | _ =>
    -- Unfold the source to expose projections of the pending variables.
    let ty ← instantiateMVars ty
    let ty := if let some a := exprConclusion? ty then mkApp ty.appFn! (unfold a.source) else ty
    let unfold := id
    let some y := pending[0]? | leaf visit ty unfold
    let (t, Rel) ← relFor l (← inferType y)
    let x ← mkFreshExprMVarQ (l.val t)
    let .ok p ← represent (mkApp2 Rel x y).headBeta |
      throwError "lift: cannot represent{indentExpr y}"
    withRep { source := y, target := ← instantiateMVars x, proof := some p } do
      -- Replace a projection such as `w.val` by its atom in the source and its types.
      let fty ← whnf (← inferType p)
      if let some (_, lhs, value) := fty.eq? then
        let rhs ← repOf value
        if ← isAtom lhs then
          let ty ← instantiateMVars ty
          let body ← kabstract ty rhs
          if body.hasLooseBVars then
            let motive ← withLocalDeclD `z (← inferType rhs) fun z => do
              mkLambdaFVars #[z] (body.instantiate1 z)
            -- Not where the term occurs in a type that needs it as it is (`o.get h`, for
            -- `h : o.isSome = true`): keep the projection and use the recorded proof.
            if ← isTypeCorrect motive then
              let q ← premise visit (body.instantiate1 lhs) unfold pending[1:] rename
              return ← mkNdrec lhs rhs motive q p
      premise visit ty unfold pending[1:] rename

/-- Certify `rest` (under the hypothesis `hv : v = packed`, `packed` the packing of the
source term `a`) with the AST variable `v` bound to `packed`: `a`'s fields are then the
atom's projections definitionally, so the source's proofs about them hold as they are. -/
partial def bindRepAt (visit : Visit l) (v a packed hv rest : Lean.Expr) (unfold : Lean.Expr → Lean.Expr)
    (pending : Array Lean.Expr) (rename : Name → Option Name) (fresh : Array Lean.Expr) :
    M l Lean.Expr := do
  let p ← withLetDecl `y (← inferType v) packed fun y => do
    let rest' := rest.replaceFVar v y
    let p ← withAtom y <| withRep { source := a, target := y }
      (premise visit rest' unfold (pending.erase a) rename fresh)
    -- Fix the AST holes at the variable `v`, before it is replaced by its value: a
    -- `let` variable is no pattern for unification.
    let pty ← instantiateMVars (← inferType p)
    let restI ← instantiateMVars rest
    let actual := (← exprConclusion pty).ast
    let expected := (← exprConclusion restI).ast
    unless ← isDefEq expected (actual.replaceFVar y v) do
      throwError "lift: internal error, cannot certify at the packing of{indentExpr a}"
    mkLetFVars #[y] p
  let α ← inferType v
  let hsym := mkApp4 (mkConst ``Eq.symm [← getLevel α]) α v packed hv
  mkNdrec packed v (← mkLambdaFVars #[v] rest) p hsym

/-- The conclusion of a premise, once its binders are introduced. -/
partial def leaf (visit : Visit l) (ty : Lean.Expr) (unfold : Lean.Expr → Lean.Expr) : M l Lean.Expr := do
  if let some a := exprConclusion? ty then
    return ← visit ⟨a.context, a.output, a.result, unfold a.source, a.relation⟩
  if ty.isAppOfArity ``FnCert 17 then
    let src := ty.appArg!
    -- A pure definition's source is stated by the rule (`fun y => pure (g y)`), up to how
    -- its types are spelled.
    let some i ← (← read).fns.findM? fun i =>
        return i.src == src || (i.source.context.isNone && (← isDefEq i.src src)) |
      throwError "lift: no function certificate for{indentExpr src}"
    return i.cert
  let tyB := (← instantiateMVars ty).headBeta
  if let some (left, right) := tyB.and? then
    let p ← leaf visit left unfold
    let q ← leaf visit (← instantiateMVars right) unfold
    return mkApp4 (mkConst ``And.intro) (← instantiateMVars left) (← instantiateMVars right) p q
  if let some (_, lhs, rhs) := ty.eq? then
    -- A metavariable on the left asks for the erasure's representative.
    unless (← instantiateMVars lhs).isMVar do return ← builtinSucceeds ty lhs rhs
  match ← represent ty with
  | .ok p => return p
  | .error t => throwError "lift: cannot bind{indentExpr t}\nto relate it by{indentExpr ty}"

end

/-- Discharge the explicit premises of a rule instance. -/
def discharge (visit : Visit l) (r : RuleInst) (skip : Array Name := #[]) : M l Unit := do
  for (n, m, bi) in r.args do
    if !bi.isExplicit || skip.contains n || (← m.mvarId!.isAssigned) then continue
    let ty ← instantiateMVars (← inferType m)
    let p ← withTraceNode `Freigen.lift (fun _ => return m!"premise {n}") (premise visit ty)
    unless ← isDefEq m p do
      throwError "lift: premise `{n}` of `{r.name}` has type{indentExpr ty}\n\
        but its proof has type{indentExpr (← inferType p)}"
  fillEmptyHoles r

end Freigen.Ast.Macro
