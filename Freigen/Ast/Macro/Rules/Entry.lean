module

public import Freigen.Ast.Macro.Certificate.RuleInst
public import Freigen.Ast.Macro.LiftEnv

public meta section

/-!
Describe how to recognize a rule and supply its arguments.
Registered rules take their source pattern from the theorem conclusion.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

/-- The shape of a registered rule's source: a value bound for the rest
(`tk v`), an operation followed by code (`src >>= tk`), or one in tail
position. -/
inductive RuleKind
| value
| bind
| tail
deriving BEq, Inhabited

abbrev RuleArgs := List (Name × Lean.Expr)

inductive Form
  | value
  | pureCall
  | action (tailRule : Name) (tailArgs : Option RuleArgs)

/-- A source pattern and the rule it selects. -/
structure Pattern where
  /-- Source expression abstracted over pattern variables. -/
  pattern : Lean.Expr
  /-- How the rule handles the continuation. -/
  form : Form
  /-- Theorem for a value or a bound computation. -/
  rule : Name
  /-- Named rule arguments computed from pattern variables. -/
  args : RuleArgs
  /-- Diagnostic when only the head symbol matches. -/
  hint : Option String := none

inductive Entry
  | pattern (p : Pattern)
  | registered (rule : Name) (position : RuleKind)

def Entry.isValue : Entry → Bool
  | .registered _ k => k == .value
  | .pattern { form := .action .., .. } => false
  | _ => true

def Entry.hint : Entry → Option String
  | .pattern p => p.hint
  | _ => none

def Pattern.head (e : Pattern) : MetaM Name := do
  lambdaTelescope e.pattern fun _ body => do
    let some n := body.getAppFn.constName? | throwError "lift: entry pattern without a head"
    return n

/-- The variables of an entry's argument functions: those ranging over `Type`
become object types, and types mentioning them become denotations. -/
def withArgVars (l : LiftEnv) (xs : Array Lean.Expr)
    (k : Array Lean.Expr → Array Lean.Expr → MetaM α) : MetaM α := do
  let rec go (i : Nat) (ys subst : Array Lean.Expr) : MetaM α := do
    if h : i < xs.size then
      let x := xs[i]
      let ty ← inferType x
      let n ← x.fvarId!.getUserName
      if ty.isType then
        withLocalDeclDQ n l.tp fun s =>
          go (i + 1) (ys.push s) (subst.push (l.val s))
      else
        withLocalDeclD n (ty.replaceFVars (xs.extract 0 i) subst) fun y =>
          go (i + 1) (ys.push y) (subst.push y)
    else k ys subst
  go 0 #[] #[]

/-- An argument function over the pattern variables `xs`, given its body in
terms of the new variables and the substitution for the old ones. -/
def argFn (l : LiftEnv) (xs : Array Lean.Expr)
    (f : Array Lean.Expr → Array Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
  withArgVars l xs fun ys subst => do mkLambdaFVars ys (← f ys subst)

/-- The action in a source bind, before its continuation. -/
def boundAction? (src : Lean.Expr) : Option Lean.Expr := do
  let (some ``Bind.bind, #[_, _, _, _, action, _]) := (src.getAppFn.constName?, src.getAppArgs) | none
  return action

/-- A registered rule, keyed by the head symbol of its source. -/
def ruleEntry (c : Name) : MetaM (Name × Entry) := do
  let r ← RuleInst.new c
  let some cert := exprConclusion? r.concl |
    throwError "lift: `{c}` is not an expression certificate rule"
  let src ← instantiateMVars cert.source
  let (kind, v) :=
    if src.isApp && src.getAppFn.isMVar then (RuleKind.value, src.appArg!)
    else if let some action := boundAction? src then (.bind, action)
    else (.tail, src)
  let some head := v.getAppFn.constName? |
    throwError "lift: the source of rule `{c}` has no head symbol{indentExpr v}"
  return (head, .registered c kind)

end Freigen.Ast.Macro
