module

public import Freigen.Ast.Macro.Prepare

public meta section

/-!
`M` reads a `Ctx` and runs in Lean's `MetaM`. A binder uses `withReader` to
extend the scope only while translating its body. Leaving the scope keeps
any metavariable assignments made by unification in `MetaM`.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

/-- A callable function with its current proof. -/
structure FnInfo (l : LiftEnv) extends PreparedFunction l where
  /-- Proof of `FnCert` at the current heap. -/
  cert : Lean.Expr

/-- How a source term is represented in the AST. -/
structure Representation where
  /-- Source term, always a local variable when a proof is supplied. -/
  source : Lean.Expr
  /-- AST atom representing the source term. -/
  target : Lean.Expr
  /-- Proof of the representation relation. Omit when the atom is defined as the packing. -/
  proof : Option Lean.Expr := none

/-- Local facts available while certifying a body. -/
structure Scope (l : LiftEnv) where
  /-- Terms already bound as AST variables. -/
  atoms : Array Lean.Expr := #[]
  /-- Hypotheses introduced by rule premises. -/
  hyps : Array Lean.Expr := #[]
  /-- Representations available under the current binders. -/
  reps : Array Representation := #[]
  /-- Functions callable at the current heap. -/
  fns : Array (FnInfo l) := #[]

/-- Shared translation settings and the current local scope. -/
structure Ctx (l : LiftEnv) extends Context l, Scope l where
  /-- Heap expression used in the current goal and all in-scope function certificates. -/
  heap : l.Heap

abbrev M (l : LiftEnv) := ReaderT (Ctx l) MetaM

variable {l : LiftEnv}

def Context.initial (c : Context l) : Ctx l :=
  { toContext := c, heap := l.emptyHeap }

/-- Look up a packing that can be used by definitional equality alone. -/
def Scope.findPacking? (s : Scope l) (matchesSource : Lean.Expr → Bool) : Option Lean.Expr :=
  s.reps.findSome? fun r =>
    if r.proof.isNone && matchesSource r.source then some r.target else none

def Scope.hasPackings (s : Scope l) : Bool := s.reps.any (·.proof.isNone)

def withRep (rep : Representation) (k : M l α) : M l α :=
  withReader (fun c => { c with reps := c.reps.push rep }) k

def isAtom (x : Lean.Expr) : M l Bool := return (← read).atoms.contains x.consumeMData

def withAtom (x : Lean.Expr) (k : M l α) : M l α :=
  withReader (fun c => { c with atoms := c.atoms.push x }) k

end Freigen.Ast.Macro
