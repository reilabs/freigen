module

public import Freigen.Ast.Macro.Certificate.RuleInst

public meta section

/-!
Record the base types and certificate rules for each lift.
Check the continuation of a value rule when the attribute is added.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

/-- What a declaration registered for a language is. -/
inductive RegKind
/-- A certificate rule. -/
| rule
/-- A base type, possibly with parameters. -/
| base
deriving BEq, Inhabited

/-- A declaration registered for a lift. -/
structure Registered where
  /-- Lift named by the attribute. -/
  lift : Name
  /-- Registered declaration. -/
  decl : Name
  /-- Certificate rule or base type. -/
  kind : RegKind
  deriving Inhabited

initialize registeredExt : SimplePersistentEnvExtension Registered (Array Registered) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- The declarations of a kind registered for `lift`. -/
def registered (lift : Name) (kind : RegKind) : CoreM (Array Name) := do
  return (registeredExt.getState (← getEnv)).filterMap fun r =>
    if r.lift == lift && r.kind == kind then some r.decl else none

/-- `@[lift_rule ℓ]`: a certificate rule the macro applies when lifting by
`ℓ`. -/
syntax (name := lift_rule) "lift_rule " ident : attr
/-- `@[lift_base ℓ]`: a base type of the language `ℓ` lifts into, possibly with
parameters; source types are reflected into it by unification. -/
syntax (name := lift_base) "lift_base " ident : attr

/-- A value rule (whose source is `tk v`) certifies its continuation `hk` at
the value, not for every value: the source's facts about the value must stay
available. -/
def checkValueRule (c : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo c).type fun xs concl => do
    let some cert := exprConclusion? concl | return
    unless cert.source.getAppFn.isFVar do return
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.userName == `hk && (← whnfR d.type).isForall then
        throwError "lift: the value rule `{c}` must certify its continuation at its value: \
          `hk : ExprCert … (k v) R (tk v)`, not for every value"

private def registerAttr (attr : Name) (kind : RegKind) (descr : String) : IO Unit :=
  registerBuiltinAttribute {
    name := attr
    descr
    add := fun decl stx _ => do
      let lift ← realizeGlobalConstNoOverload stx[1]
      if kind == .rule then (checkValueRule decl).run'
      modifyEnv (registeredExt.addEntry · { lift, decl, kind }) }

initialize registerAttr `lift_rule .rule "a certificate rule of a lift"
initialize registerAttr `lift_base .base "a base type of a lift's language, for reflecting source types"

end Freigen.Ast.Macro
