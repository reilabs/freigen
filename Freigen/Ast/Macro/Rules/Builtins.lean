module

public import Freigen.Ast.Macro.Rules.Entry

public meta section

/-!
Build patterns for literals, builtins, operations and conditionals.
Build vector patterns on demand because the length determines the number of operands.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

/-- The elements of a list of known length (`List.replicate 2 a`), by
reducing it a cell at a time. -/
partial def listElems? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some []
  let some (_, head, tail) := e.app3? ``List.cons | return none
  return (← listElems? tail).map (head :: ·)

/-- A builtin: a source pattern, and the builtin as a function of the
pattern's static variables: its type variables (as object types), natural
numbers (lengths, indices, widths), operation names, and proofs about
these alone. Its operands are the pattern's other variables that are not
proofs, in order. -/
def builtinEntry (l : LiftEnv) (pat b : Lean.Expr) : MetaM Pattern := do
  lambdaTelescope pat fun xs body => do
    let mut isStatic : Array Bool := #[]
    -- Proofs (bounds) are not operands.
    let isProof ← xs.mapM fun x => do isProp (← inferType x)
    for x in xs, p in isProof do
      let ty ← inferType x
      let static ← if ty.isType || ty.isConstOf ``Nat || ty.isConstOf ``IntSemantics.IntOp ||
          ty.isConstOf ``IntSemantics.CmpOp then pure true
        else if p then
          -- A proof about static variables only (`i < n`).
          pure <| (xs.zip isStatic).all fun (y, st) => st || !ty.containsFVar y.fvarId!
        else pure false
      isStatic := isStatic.push static
    let static := isStatic
    let builtin (ys : Array Lean.Expr) : Lean.Expr :=
      (mkAppN b ((ys.zip static).filterMap fun (y, t) => if t then some y else none)).headBeta
    let bArg ← argFn l xs fun ys _ => return builtin ys
    let argsArg ← argFn l xs fun ys _ => do
      let bb := builtin ys
      let .app (.app _ inp) _ ← whnf (← inferType bb) |
        throwError "lift: not a builtin{indentExpr bb}"
      let some tps ← listElems? inp | throwError "lift: builtin inputs{indentExpr inp}"
      let vs := ((ys.zip static).zip isProof).filterMap fun ((y, t), p) =>
        if t || p then none else some y
      let tpT := l.tp
      let V := mkApp2 (mkConst ``Language.Model.V) l.L l.model
      let mut h ← mkAppOptM ``HList.nil #[tpT, V]
      let mut rest ← mkAppOptM ``List.nil #[tpT]
      for (tp, v) in (tps.zip vs.toList).reverse do
        h ← mkAppOptM ``HList.cons #[tpT, V, tp, rest, v, h]
        rest ← mkAppOptM ``List.cons #[tpT, tp, rest]
      return h
    let rArg ← argFn l xs fun _ subst => return body.replaceFVars xs subst
    return { pattern := pat, form := .value, rule := ``ExprCert.builtin
             args := [(`b, bArg), (`args, argsArg), (`r, rArg)] }

/-- A literal of a data type, given as a function of the pattern variables
(a width). -/
def literalEntry (pat tp : Lean.Expr) : MetaM Pattern := do
  lambdaTelescope pat fun xs body => do
    return { pattern := pat, form := .value, rule := ``ExprCert.lit
             args := [(`tp, ← mkLambdaFVars xs (tp.beta xs)), (`v, ← mkLambdaFVars xs body)] }

/-- A table entry's term, elaborated. -/
def elabEntryTerm (stx : Term) : Term.TermElabM Lean.Expr := do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "lift: ill-formed table entry{indentExpr e}"
  return e

/-- A literal entry: a pattern, and its type as a function of the language. -/
def litEntry (l : LiftEnv) (p a : Term) : Term.TermElabM Pattern := do
  literalEntry (← elabEntryTerm p) ((← elabEntryTerm a).beta #[l.L])

/-- A builtin entry: a pattern, and its builtin as a function of the language. -/
def biEntry (l : LiftEnv) (p b : Term) : Term.TermElabM Pattern := do
  builtinEntry l (← elabEntryTerm p) ((← elabEntryTerm b).beta #[l.L])

/-- Literals. -/
def litsEntries (l : LiftEnv) : Term.TermElabM (Array Pattern) := do
  return #[
    ← litEntry l (← `(fun (n k : Nat) => (OfNat.ofNat k : BitVec n)))
      (← `(fun (L : Language) (n _k : Nat) => (DataTp.int n : L.DataTp))),
    ← litEntry l (← `(true)) (← `(fun (L : Language) => (DataTp.bool : L.DataTp))),
    ← litEntry l (← `(false)) (← `(fun (L : Language) => (DataTp.bool : L.DataTp))),
    ← litEntry l (← `(())) (← `(fun (L : Language) => (DataTp.unit : L.DataTp))),
    ← litEntry l (← `(PUnit.unit.{1})) (← `(fun (L : Language) => (DataTp.unit : L.DataTp)))]

/-- Lean's `BitVec` operations. -/
def bvsEntries (l : LiftEnv) : Term.TermElabM (Array Pattern) := do
  return #[
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a + b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .add n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a - b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .sub n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a * b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .mul n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a / b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .udiv n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a % b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .umod n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.sdiv b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .sdiv n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.srem b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .srem n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.smod b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .smod n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.sshiftRight' b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .sshr n)),
    ← biEntry l (← `(fun (n : Nat) (a : BitVec n) => -a))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bneg L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a <<< b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .shl n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a >>> b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .ushr n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => decide (a ≤ b)))
      (← `(fun (L : Language) (n : Nat) => @Builtin.ule L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.sle b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.sle L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a &&& b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.arith L .and n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a ||| b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.arith L .or n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a ^^^ b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.arith L .xor n)),
    ← biEntry l (← `(fun (n : Nat) (a : BitVec n) => ~~~a))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bnot L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a == b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .eq n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => decide (a = b)))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .eq n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => decide (a < b)))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .uLt n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.slt b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .sLt n)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => a.setWidth m))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.cast L n m)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => a.signExtend m))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.sext L n m))]

/-- Checked operations, as the source writes them (`Freigen.IntSemantics`). -/
def checkedEntries (l : LiftEnv) : Term.TermElabM (Array Pattern) := do
  return #[
    ← biEntry l (← `(fun (n : Nat) (op : IntSemantics.IntOp) (a b : BitVec n)
          (h : (IntSemantics.eval op a b).isOk) => IntSemantics.checked op a b h))
      (← `(fun (L : Language) (n : Nat) (op : IntSemantics.IntOp) => @Builtin.arith L op n)),
    ← biEntry l (← `(fun (n : Nat) (op : IntSemantics.CmpOp) (a b : BitVec n) => IntSemantics.cmp op a b))
      (← `(fun (L : Language) (n : Nat) (op : IntSemantics.CmpOp) => @Builtin.cmp L op n)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => IntSemantics.cast m a))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.cast L n m)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => IntSemantics.sext m a))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.sext L n m))]

/-- Booleans, pairs, arrays and vectors. -/
def dataEntries (l : LiftEnv) : Term.TermElabM (Array Pattern) := do
  return #[
    ← biEntry l (← `(fun (a : Bool) => !a)) (← `(fun (L : Language) => @Builtin.not L)),
    ← biEntry l (← `(fun (a b : Bool) => a && b)) (← `(fun (L : Language) => @Builtin.and L)),
    ← biEntry l (← `(fun (a b : Bool) => a || b)) (← `(fun (L : Language) => @Builtin.or L)),
    ← biEntry l (← `(fun (a b : Bool) => a == b)) (← `(fun (L : Language) => @Builtin.bEq L)),
    ← biEntry l (← `(fun {α β : Type} (a : α) (b : β) => (a, b)))
      (← `(fun (L : Language) (a b : L.Tp) => @Builtin.pair L a b)),
    ← biEntry l (← `(fun {α β : Type} (p : α × β) => p.1)) (← `(fun (L : Language) (a b : L.Tp) => @Builtin.fst L a b)),
    ← biEntry l (← `(fun {α β : Type} (p : α × β) => p.2)) (← `(fun (L : Language) (a b : L.Tp) => @Builtin.snd L a b)),
    ← biEntry l (← `(fun {α : Type} => (#[] : Array α))) (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrEmpty L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) (x : α) => xs.push x))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrPush L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) => BitVec.ofNat 32 xs.size))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrLen L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) (i : BitVec 32) (h : i.toNat < xs.size) => xs[i.toNat]'h))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrGet L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) (i : BitVec 32) (x : α) (h : i.toNat < xs.size) =>
        xs.set i.toNat x h))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrSet L a)),
    ← biEntry l (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : BitVec 32) (h : i.toNat < n) =>
        v[i.toNat]'h))
      (← `(fun (L : Language) (a : L.Tp) (n : Nat) => @Builtin.vecGet L a n)),
    ← biEntry l (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : BitVec 32) (x : α)
        (h : i.toNat < n) => v.set i.toNat x h))
      (← `(fun (L : Language) (a : L.Tp) (n : Nat) => @Builtin.vecSet L a n))]

/-- Vector accesses and updates at a natural number (`v[0]`, `v.set 0 x`): the
index as an `int 32` literal, then `vecGet` or `vecSet` (`ExprCert.vecGetNat`,
`ExprCert.vecSetNat`). -/
def vecNatEntries (l : LiftEnv) : Term.TermElabM (Array Pattern) := do
  let get ← elabEntryTerm (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (h : i < n) =>
    v[i]'h))
  let set ← elabEntryTerm (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (x : α)
    (h : i < n) => v.set i x h))
  let getE ← lambdaTelescope get fun xs _ => do
    let arg (j : Nat) := argFn l xs fun ys _ => return ys[j]!
    let res ← lambdaTelescope get fun ys body => argFn l xs fun _ subst =>
      return body.replaceFVars ys subst
    return { pattern := get, form := .value, rule := ``ExprCert.vecGetNat
             args := [(`a, ← arg 0), (`n, ← arg 1), (`v, ← arg 2), (`i, ← arg 3),
               (`r, res)] : Pattern }
  let setE ← lambdaTelescope set fun xs _ => do
    let arg (j : Nat) := argFn l xs fun ys _ => return ys[j]!
    let res ← lambdaTelescope set fun ys body => argFn l xs fun _ subst =>
      return body.replaceFVars ys subst
    return { pattern := set, form := .value, rule := ``ExprCert.vecSetNat
             args := [(`a, ← arg 0), (`n, ← arg 1), (`v, ← arg 2), (`i, ← arg 3),
               (`x, ← arg 4), (`r, res)] : Pattern }
  return #[getE, setE]

/-- The built-in entries for literals and builtins. Builtins and literal types
are written as functions of the language. -/
def staticEntries (l : LiftEnv) : Term.TermElabM (Array Pattern) :=
  return (← litsEntries l) ++ (← bvsEntries l) ++ (← checkedEntries l) ++ (← dataEntries l) ++
    (← vecNatEntries l)

private def vecLitBuiltin (len : Q(Nat)) :=
  q(fun (L : Language) (a : L.Tp) => @Builtin.vecLit L a $len)

/-- Vector literals of length `k`: `fun {α} (x₁ … xₖ : α) => #v[x₁, …, xₖ]`, by
`vecLit k`. -/
def vecLitEntry (l : LiftEnv) (k : Nat) : MetaM Pattern := do
  let pat ← withLocalDeclQ `α .implicit q(Type) fun α => do
    let rec go (i : Nat) (xs : Array Lean.Expr) : MetaM Lean.Expr := do
      if i < k then
        withLocalDeclDQ (.mkSimple s!"x{i}") α fun x => go (i + 1) (xs.push x)
      else
        let arr ← mkAppM ``List.toArray #[← mkListLit α xs.toList]
        let size ← mkEqRefl (← mkAppM ``Array.size #[arr])
        let v := mkApp4 (mkConst ``Vector.mk [Level.zero]) α (mkNatLit k) arr size
        mkLambdaFVars ((#[α] : Array Lean.Expr) ++ xs) v
    go 0 #[]
  let b := vecLitBuiltin (mkNatLit k)
  builtinEntry l pat (b.beta #[l.L])

/-- Branches on a boolean, with sources over `F`. -/
def iteEntry (l : LiftEnv) (Γ' : Q(Type)) (F : Lean.Expr) : MetaM Pattern := do
  withLocalDeclQ `γ' .implicit Γ' fun γ => do
  withLocalDeclQ `σ .implicit q(Type) fun σ => do
  withLocalDeclDQ `c q(Bool) fun c => do
  let fr ← mkAppOptM ``Free #[none, F, none, γ, σ]
  withLocalDeclD `t fr fun t => do
  withLocalDeclD `e fr fun e => do
  let xs : Array Lean.Expr := #[γ, σ, c, t, e]
  let body ← mkAppOptM ``ite #[fr, ← mkEq c (mkConst ``Bool.true), none, t, e]
  let arg (i : Nat) := argFn l xs fun ys _ => return ys[i]!
  let common := [(`c, ← arg 2), (`st, ← arg 3), (`se, ← arg 4)]
  return { pattern := ← mkLambdaFVars xs body
           rule := ``ExprCert.ite, form := .action ``ExprCert.ite_tail (some common)
           args := (`out, ← arg 1) :: common
           hint := "conditions must be booleans: write `decide (x < y)` rather than `x < y`" }

end Freigen.Ast.Macro
