module

public import Freigen.Ast.Macro.Representation.Structures
public import Freigen.Ast.Macro.Rules.Registration

public meta section

/-!
Resolve the entry point and the helpers listed in `using`, in order.
Keep lift parameters and assumptions in scope until the certificate is published.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open scoped Qq

initialize registerTraceClass `Freigen.lift

/-- Resolved arguments of one `lift_program` command. -/
structure Request where
  /-- Name prefix for `.ast` and `.cert`. -/
  output : Name
  /-- Source entry point. -/
  entry : Name
  /-- Lift named by `via`, if supplied. -/
  lift : Option Name
  /-- Helpers in `using` order. -/
  helpers : Array Name
  /-- Definitions to unfold from `ops`. -/
  wrappers : Array Name

/-- Resolve globals by declaration and local bindings by free variable. -/
inductive DefKey where
  | global (name : Name)
  | localFn (id : FVarId)
  deriving BEq

def defKey? (app : Lean.Expr) : Option DefKey :=
  match app.getAppFn with
  | .const name _ => some (.global name)
  | .fvar id => some (.localFn id)
  | _ => none

/-- A global definition or a local lambda in its defining scope. -/
structure Source where
  /-- Number of explicit arguments before packing. -/
  arity : Nat
  /-- Unary input of the AST and certificate. Constants take a dummy unit. -/
  inputType : Q(Type)
  /-- A term of type `L.Ctx`, absent for pure definitions. -/
  context : Option Lean.Expr
  /-- The result may depend on projections of the packed input. -/
  resultFamily : Q($inputType → Type)
  /-- Declaration type after applying implicit parameters. -/
  type : Lean.Expr
  /-- Applied declaration or local variable used at call sites. -/
  app : Qq.Quoted type
  /-- Definition of `app`. -/
  body : Qq.Quoted type
  /-- Only global and local function heads can be called. -/
  named : (defKey? app).isSome

def Source.key (s : Source) : DefKey := (defKey? s.app).get s.named

private def DefKey.name : DefKey → MetaM Name
  | .global n => pure n
  | .localFn id => id.getUserName

/-- Declaration or binder name for diagnostics. -/
def Source.name (s : Source) : MetaM Name := s.key.name

/-- Definitions and lift parameters in scope for one command. -/
structure Session where
  liftEnv : LiftEnv
  /-- Effect family shared by all computations. -/
  effects : liftEnv.Effects
  /-- Entry point at the inferred parameters. -/
  main : Source
  /-- Helpers in declaration order from `using`. -/
  definitions : Array Source
  /-- Operation wrappers to unfold. -/
  wrappers : Array Name
  /-- Extra definitions allowed during matching. -/
  unfoldable : Array Name
  /-- Certificate rules registered for this lift. -/
  rules : Array Name
  /-- Local variables for the lift parameters. -/
  params : Array Lean.Expr
  /-- Extra hypotheses required by the entry point. -/
  assumptions : Array Lean.Expr

/-- Source declaration with its implicit parameters opened. -/
private structure Header where
  decl : ConstantInfo
  /-- Type after applying any opened parameters. -/
  type : Lean.Expr
  /-- Metavariable, name and binder kind for each opened parameter. -/
  params : Array (Lean.Expr × Name × BinderInfo)

private def readHeader (name : Name) : MetaM Header := do
  let decl ← getConstInfo name
  unless decl.levelParams.isEmpty do throwError "lift: `{name}` is universe polymorphic"
  let mut ty ← whnfR decl.type
  let mut params := #[]
  while let .forallE n d b bi := ty do
    if bi.isExplicit then break
    let m ← mkFreshExprMVar d (userName := n)
    params := params.push (m, n, bi)
    ty ← whnfR (b.instantiate1 m)
  return { decl, type := ty, params }

private def checkIndependent (name : Name) (xs : Array Lean.Expr)
    (effects context : Lean.Expr) : MetaM Unit := do
  for x in xs do
    if effects.containsFVar x.fvarId! || context.containsFVar x.fvarId! then
      throwError "lift: the effects or context of `{privateToUserName name}` depend on its argument"

private def Header.effects? (h : Header) : MetaM (Option Lean.Expr) :=
  forallTelescopeReducing h.type fun xs ty => do
    let some (effects, context, _) ← observing? (asFree ty) | return none
    checkIndependent h.decl.name xs effects context
    return some effects

/-- Supply both arguments of the default lift from the entry's effects. -/
private def Header.defaultLift (h : Header) : MetaM Lean.Expr := do
  unless h.params.isEmpty do
    throwError "lift: `{h.decl.name}` takes parameters, which require an explicit lift"
  unless h.type.isForall do
    throwError "lift: `{privateToUserName h.decl.name}` must take at least one argument"
  let some effects ← h.effects? |
    throwError "lift: entry point `{h.decl.name}` must return a `Free` computation"
  let some (lang, m) := effects.app2? ``Language.denote |
    throwError "lift: the source must be over a language's operations, got{indentExpr effects}"
  let applyId (L : Q(Language)) (model : Q(Language.Model $L)) := q(Lift.id $L $model)
  return applyId lang m

/-- An implicit argument inferred from the effects or supplied by a proof. -/
private inductive Argument where
  | inferred (value : Lean.Expr)
  | assumption (name : Name) (type : Lean.Expr) (info : BinderInfo)

/-- Unify the source effects with the lift to infer implicit arguments. -/
private def Header.matchEffects (h : Header) (F : Lean.Expr) : MetaM Unit := do
  let some effects ← h.effects? | do
    unless h.params.isEmpty do
      throwError "lift: cannot determine the parameters of the pure definition `{h.decl.name}`"
    return
  unless ← isDefEq effects F do
    throwError "lift: `{privateToUserName h.decl.name}` is not over the language's effects{indentExpr effects}"

/-- Only propositions may remain open on the entry point. -/
private def Header.entryArgs (h : Header) : MetaM (Array Argument) :=
  h.params.mapM fun (m, n, bi) => do
    let v ← instantiateMVars m
    unless v.hasExprMVar do return .inferred v
    let t ← instantiateMVars (← inferType v)
    if v.isMVar && !t.hasExprMVar && (← isProp t) then return .assumption n t bi
    throwError "lift: cannot determine the parameters of `{h.decl.name}` from the language"

/-- Introduce entry hypotheses in binder order and use each at its own position. -/
private def withEntryArgs (args : List Argument)
    (k : Array Lean.Expr → Array Lean.Expr → Term.TermElabM Unit) : Term.TermElabM Unit :=
  go args #[] #[]
where
  go : List Argument → Array Lean.Expr → Array Lean.Expr → Term.TermElabM Unit
    | [], values, hyps => k values hyps
    | .inferred v :: rest, values, hyps => go rest (values.push v) hyps
    | .assumption n t bi :: rest, values, hyps =>
      withLocalDecl n bi t fun a => go rest (values.push a) (hyps.push a)

/-- Look up a proof by type. Matching may also infer earlier helper arguments. -/
private def resolveAssumption (type : Lean.Expr) (assumptions : Array Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  for a in assumptions do
    if ← isDefEq type (← inferType a) then return some a
  return none

private def Header.helperArgs (h : Header) (assumptions : Array Lean.Expr) :
    MetaM (Array Lean.Expr) := do
  let mut args := #[]
  let mut type := h.decl.type
  for (m, _, _) in h.params do
    let .forallE _ domain body _ ← whnfR type |
      throwError "lift: expected a parameter of `{h.decl.name}`"
    let v ← instantiateMVars m
    let proof ← if v.isMVar then resolveAssumption domain assumptions else pure none
    let arg := proof.getD v
    args := args.push arg
    -- Later hypotheses can depend on this proof.
    type := body.instantiate1 arg
  args ← args.mapM instantiateMVars
  if args.any (·.hasExprMVar) then
    throwError "lift: cannot determine the parameters of `{h.decl.name}` from the language"
  return args

/-- Use the same right nesting as structure fields, without flattening
an argument that is itself a product. -/
private def inputProduct : List Lean.Expr → Lean.Expr
  | [] => mkConst ``Unit
  | [t] => t
  | t :: ts => mkApp2 (mkConst ``Prod [.zero, .zero]) t (inputProduct ts)

/-- Apply a curried term to the fields of its single certificate input. -/
def Source.unary (f : Source) (e : Lean.Expr) : MetaM Lean.Expr := do
  if f.arity == 1 then return e
  withLocalDeclD (if f.arity == 0 then `u else `args) f.inputType fun y => do
    mkLambdaFVars #[y] (e.beta (← components y f.arity).toArray)

/-- Read the argument and result from a callable term in the current scope. -/
def Source.ofExpr (app body : Lean.Expr) : MetaM Source := do
  match h : defKey? app with
  | none => throwError "lift: expected a named function, got{indentExpr app}"
  | some key =>
    let type ← whnfR (← inferType app)
    forallTelescopeReducing type fun xs ty => do
      let types ← xs.mapM fun x => do
        let d ← x.fvarId!.getDecl
        unless d.binderInfo.isExplicit do
          throwError "lift: implicit parameter `{d.userName}` must precede explicit arguments"
        if xs.any (fun y => d.type.containsFVar y.fvarId!) then
          throwError "lift: type of argument `{d.userName}` depends on an earlier argument"
        unless ← isDefEq (← inferType d.type) q(Type) do
          throwError "lift: argument `{d.userName}` must be data in `Type`"
        return d.type
      let (context, result) ← match ← observing? (asFree ty) with
        | none => pure (none, ty)
        | some (effects, context, σ) => do
          checkIndependent (← key.name) xs effects context
          pure (some context, σ)
      let τ := inputProduct types.toList
      let n ← match xs with
        | #[x] => x.fvarId!.getUserName
        | _ => pure `args
      withLocalDeclD n τ fun y => do
        let result := result.replaceFVars xs (← components y xs.size).toArray
        return { type, app, arity := xs.size, inputType := τ, body, context, named := by simp [h]
                 resultFamily := ← mkLambdaFVars #[y] result }

private def sourceFn (decl : ConstantInfo) (args : Array Lean.Expr) : MetaM Source := do
  let some value := decl.value? |
    throwError "lift: `{decl.name}` has no definition (a definition from another module must be `@[expose]`)"
  Source.ofExpr (mkAppN (mkConst decl.name) args) (value.beta args)

def discoverHelpers (helpers : Array Name) (effects : Lean.Expr)
    (assumptions : Array Lean.Expr) : MetaM (Array Source) :=
  helpers.mapM fun name => do
    trace[Freigen.lift] "helper {name}"
    let h ← readHeader name
    h.matchEffects effects
    sourceFn h.decl (← h.helperArgs assumptions)

/-- Delay opening entry metavariables until the lift parameters are in scope.
The default lift has no remaining parameters, so its header can be reused. -/
private def resolveLift (req : Request) : MetaM (Lean.Expr × MetaM Header) := do
  match req.lift with
  | none =>
    let header ← readHeader req.entry
    return (← header.defaultLift, pure header)
  | some name =>
    unless (← getConstInfo name).levelParams.isEmpty do
      throwError "lift: the lift `{name}` is universe polymorphic"
    return (mkConst name, readHeader req.entry)

def withSession (req : Request) (k : Session → Term.TermElabM Unit) : Term.TermElabM Unit := do
  let (term, readEntry) ← resolveLift req
  let lift := term.getAppFn.constName!
  forallTelescopeReducing (← inferType term) fun ps _ => do
    let applied := mkAppN term ps
    let header ← readEntry
    let l ← LiftEnv.ofExpr applied (← registered lift .base)
    let F ← l.effects
    let unfoldable ← l.unfoldable
    header.matchEffects F
    let args ← header.entryArgs
    withEntryArgs args.toList fun values assumptions => do
      let (main, definitions) ← withTraceNode `Freigen.lift (fun _ => return m!"discover {req.entry}") do
        let main ← sourceFn header.decl values
        let definitions ← discoverHelpers req.helpers F assumptions
        pure (main, definitions)
      k { liftEnv := l, effects := F, main, definitions, wrappers := req.wrappers, unfoldable
          params := ps, assumptions, rules := ← registered lift .rule }

end Freigen.Ast.Macro
