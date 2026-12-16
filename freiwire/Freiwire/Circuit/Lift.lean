module

public import Freiwire.Circuit.Defs
public import Freigen.Ast.Macro
public import Freigen.Ast.Print
public import Freigen.Ast.JoinPoints

@[expose] public section

-- The context is abstract: definitions assume an instance with no parameters.
set_option linter.concreteInstances false

open Freigen

/-!
The portable circuit DSL as an AST language. It shares the DSL's contexts
(`Circuit.Scope`); witnesses of every sort are base types, and so are the field
elements hints compute on. Pure witness operations are primitives (`Prim.op`,
one per `PureOp`), and so are unchecked partial operations, their certificate
erased. The model interprets everything in an abstract context, so one AST
serves every system.

The lift represents source values (`Rep`): object types by themselves,
certificates by `()`, certified witnesses by the witness, and query evidence
by whether there is any.
-/

namespace Freiwire.Circuit.Lift

open Ast

/-! ## Syntax -/

abbrev Tp := Ast.Tp Base
abbrev DataTp := Ast.DataTp Base

/-- The AST type of a sort's witnesses. -/
abbrev _root_.Freiwire.Circuit.Ty.tp (s : Ty) : DataTp := .base (.wit s)

/-- The AST input of an operation on a list of witnesses: their tuple. -/
abbrev argsTp : List Ty → DataTp
| [] => .unit
| [s] => s.tp
| s :: t :: as => .prod s.tp (argsTp (t :: as))

/-- Primitives: pure witness operations, unchecked partial operations (their
certificate erased), witness integer and field element constants from
values, and field arithmetic for hints. -/
inductive Prim : List DataTp → DataTp → Type
| op {as : List Ty} {s : Ty} (o : PureOp as s) : Prim (as.map Ty.tp) s.tp
| unchecked {as : List Ty} {s : Ty} (o : PartialOp as s) : Prim (as.map Ty.tp) s.tp
/-- A known integer as a witness integer. -/
| embed (n : Nat) : Prim [.int n] (Ty.tp (.wi n))
/-- A known field element as a native field element. -/
| embedF : Prim [.base .field] (Ty.tp .nf)
| fAdd : Prim [.base .field, .base .field] (.base .field)
| fSub : Prim [.base .field, .base .field] (.base .field)
| fMul : Prim [.base .field, .base .field] (.base .field)
| fNeg : Prim [.base .field] (.base .field)
| fInv : Prim [.base .field] (.base .field)
| fEq : Prim [.base .field, .base .field] .bool
| fLit (n : Nat) : Prim [] (.base .field)

inductive ConstraintOp
| assertEq (n : Nat)
| assertEqF
| checked {as : List Ty} {s : Ty} (o : PartialOp as s)
| hint (sh : Shape)
| hasPrime
| primeEq (k : Nat)
| primeGt (k : Nat)
| hasBitCommitments

inductive HintOp
| read (n : Nat)
| readF
| fail (t : DataTp)

abbrev Tag : Scope → Type
| .constraint => ConstraintOp
| .hint => HintOp

def language : Language where
  Ctx := Scope
  Base := Base
  Prim := Prim
  Op := Tag
  input := fun
    | .constraint, .assertEq n => .prod (Ty.tp (.wi n)) (Ty.tp (.wi n))
    | .constraint, .assertEqF => .prod (Ty.tp .nf) (Ty.tp .nf)
    | .constraint, .checked (as := as) _ => argsTp as
    | .constraint, .hint _ => .unit
    | .constraint, .hasPrime => .unit
    | .constraint, .primeEq k => .int k
    | .constraint, .primeGt k => .int k
    | .constraint, .hasBitCommitments => .unit
    | .hint, .read n => Ty.tp (.wi n)
    | .hint, .readF => Ty.tp .nf
    | .hint, .fail _ => .unit
  output := fun
    | .constraint, .assertEq _ => .unit
    | .constraint, .assertEqF => .unit
    | .constraint, .checked (s := s) _ => s.tp
    | .constraint, .hint sh => sh.tp
    | .constraint, .hasPrime => .bool
    | .constraint, .primeEq _ => .bool
    | .constraint, .primeGt _ => .bool
    | .constraint, .hasBitCommitments => .bool
    | .hint, .read n => .int n
    | .hint, .readF => .base .field
    | .hint, .fail t => t
  Block := fun
    | .constraint, .hint _ => Unit
    | .constraint, _ => Empty
    | .hint, _ => Empty
  blockCtx := fun
    | .constraint, .hint _, _ => .hint
    | .constraint, .assertEq _, b => nomatch b
    | .constraint, .assertEqF, b => nomatch b
    | .constraint, .checked _, b => nomatch b
    | .constraint, .hasPrime, b => nomatch b
    | .constraint, .primeEq _, b => nomatch b
    | .constraint, .primeGt _, b => nomatch b
    | .constraint, .hasBitCommitments, b => nomatch b
    | .hint, .read _, b => nomatch b
    | .hint, .readF, b => nomatch b
    | .hint, .fail _, b => nomatch b
  blockInputs := fun
    | .constraint, .hint _, _ => .unit
    | .constraint, .assertEq _, b => nomatch b
    | .constraint, .assertEqF, b => nomatch b
    | .constraint, .checked _, b => nomatch b
    | .constraint, .hasPrime, b => nomatch b
    | .constraint, .primeEq _, b => nomatch b
    | .constraint, .primeGt _, b => nomatch b
    | .constraint, .hasBitCommitments, b => nomatch b
    | .hint, .read _, b => nomatch b
    | .hint, .readF, b => nomatch b
    | .hint, .fail _, b => nomatch b
  blockOutputs := fun
    | .constraint, .hint sh, _ => sh.valTp
    | .constraint, .assertEq _, b => nomatch b
    | .constraint, .assertEqF, b => nomatch b
    | .constraint, .checked _, b => nomatch b
    | .constraint, .hasPrime, b => nomatch b
    | .constraint, .primeEq _, b => nomatch b
    | .constraint, .primeGt _, b => nomatch b
    | .constraint, .hasBitCommitments, b => nomatch b
    | .hint, .read _, b => nomatch b
    | .hint, .readF, b => nomatch b
    | .hint, .fail _, b => nomatch b
  enumBlock := fun
    | .constraint, .hint _ => inferInstanceAs (Enum Unit)
    | .constraint, .assertEq _ => inferInstanceAs (Enum Empty)
    | .constraint, .assertEqF => inferInstanceAs (Enum Empty)
    | .constraint, .checked _ => inferInstanceAs (Enum Empty)
    | .constraint, .hasPrime => inferInstanceAs (Enum Empty)
    | .constraint, .primeEq _ => inferInstanceAs (Enum Empty)
    | .constraint, .primeGt _ => inferInstanceAs (Enum Empty)
    | .constraint, .hasBitCommitments => inferInstanceAs (Enum Empty)
    | .hint, .read _ => inferInstanceAs (Enum Empty)
    | .hint, .readF => inferInstanceAs (Enum Empty)
    | .hint, .fail _ => inferInstanceAs (Enum Empty)

/-! ## Printing -/

def Ty.sexp : Ty → Sexp
| .wi n => .list [.atom "wint", .atom (toString n)]
| .nf => .atom "fwire"

def Shape.sexp : Shape → Sexp
| .ty s => Ty.sexp s
| .prod a b => .list [.atom "prod", Shape.sexp a, Shape.sexp b]
| .vec n a => .list [.atom "vec", .atom (toString n), Shape.sexp a]

/-- An operation's name and parameters. -/
def opList (name : String) (ns : List Nat) : Sexp :=
  .list (.atom name :: ns.map fun n => .atom (toString n))

def PureOp.sexp {as : List Ty} {s : Ty} : PureOp as s → Sexp
| .add n => opList "add" [n]
| .sub n => opList "sub" [n]
| .mul n => opList "mul" [n]
| .neg n => opList "neg" [n]
| .udiv n => opList "udiv" [n]
| .umod n => opList "umod" [n]
| .and n => opList "and" [n]
| .or n => opList "or" [n]
| .xor n => opList "xor" [n]
| .not n => opList "not" [n]
| .shl n k => opList "shl" [n, k]
| .lshr n k => opList "lshr" [n, k]
| .rotr n k => opList "rotr" [n, k]
| .extract n i k => opList "extract" [n, i, k]
| .append n m => opList "append" [n, m]
| .setWidth n m => opList "setWidth" [n, m]
| .signExtend n m => opList "signExtend" [n, m]
| .eq n => opList "eq" [n]
| .ult n => opList "ult" [n]
| .ule n => opList "ule" [n]
| .select n => opList "select" [n]
| .spread n => opList "spread" [n]
| .evenBits n => opList "evenBits" [n]
| .oddBits n => opList "oddBits" [n]
| .nfAdd => .atom "nfAdd"
| .nfSub => .atom "nfSub"
| .nfMul => .atom "nfMul"
| .nfNeg => .atom "nfNeg"
| .nfInv => .atom "nfInv"
| .toNF n => opList "toNF" [n]
| .const n v => .list [.atom "const", .atom (toString n), .atom (toString v.toNat)]
| .constNF k => opList "constNF" [k]

def PartialOp.sexp {as : List Ty} {s : Ty} : PartialOp as s → Sexp
| .addNoOvf n => opList "addNoOvf" [n]
| .subNoOvf n => opList "subNoOvf" [n]
| .mulNoOvf n => opList "mulNoOvf" [n]
| .narrow n k => opList "narrow" [n, k]
| .toWI n => opList "toWI" [n]

instance : Language.Print language where
  baseSexp
    | .wit s => Ty.sexp s
    | .field => .atom "field"
  primSexp
    | .op o => PureOp.sexp o
    | .unchecked o => .list [.atom "unchecked", PartialOp.sexp o]
    | .embed n => opList "embed" [n]
    | .embedF => .atom "embedF"
    | .fAdd => .atom "fAdd"
    | .fSub => .atom "fSub"
    | .fMul => .atom "fMul"
    | .fNeg => .atom "fNeg"
    | .fInv => .atom "fInv"
    | .fEq => .atom "fEq"
    | .fLit n => opList "fLit" [n]
  ctxName
    | .constraint => "constraint"
    | .hint => "hint"
  opSexp := fun
    | .constraint, .assertEq n => opList "assertEq" [n]
    | .constraint, .assertEqF => .atom "assertEqF"
    | .constraint, .checked o => .list [.atom "checked", PartialOp.sexp o]
    | .constraint, .hint sh => .list [.atom "hint", Shape.sexp sh]
    | .constraint, .hasPrime => .atom "hasPrime"
    | .constraint, .primeEq k => opList "primeEq" [k]
    | .constraint, .primeGt k => opList "primeGt" [k]
    | .constraint, .hasBitCommitments => .atom "hasBitCommitments"
    | .hint, .read n => opList "read" [n]
    | .hint, .readF => .atom "readF"
    | .hint, .fail _ => .atom "fail"
  blockName := fun
    | .constraint, .hint _, _ => "body"
    | .constraint, .assertEq _, b => nomatch b
    | .constraint, .assertEqF, b => nomatch b
    | .constraint, .checked _, b => nomatch b
    | .constraint, .hasPrime, b => nomatch b
    | .constraint, .primeEq _, b => nomatch b
    | .constraint, .primeGt _, b => nomatch b
    | .constraint, .hasBitCommitments, b => nomatch b
    | .hint, .read _, b => nomatch b
    | .hint, .readF, b => nomatch b
    | .hint, .fail _, b => nomatch b

/-! ## Model -/

section Model

variable [ctx : Context]

/-- The witnesses of a primitive's arguments. -/
def ofArgs : {as : List Ty} →
    HList (Ast.Tp.denote Base.denote) ((as.map Ty.tp).map Subtype.val) → HList ctx.W as
| [], .nil => .nil
| _ :: _, .cons x xs => .cons x (ofArgs xs)

/-- The model in a context. -/
def model : language.Model where
  denote := Base.denote
  prim := fun p args => match p, args with
    | .op o, xs => some (ctx.apply o (ofArgs xs))
    | .unchecked o, xs => some (ctx.applyU o (ofArgs xs))
    | .embed n, h![v] => some (ctx.apply (.const n v) h![])
    | .embedF, h![x] => some (ctx.apply (.constNF x.val) h![])
    | .fAdd, h![a, b] => some (a + b)
    | .fSub, h![a, b] => some (a - b)
    | .fMul, h![a, b] => some (a * b)
    | .fNeg, h![a] => some (-a)
    | .fInv, h![a] => some a⁻¹
    | .fEq, h![a, b] => some (decide (a = b))
    | .fLit n, h![] => some (n : ZMod ctx.P)

/-- The AST input of an operation on witnesses. -/
def argsVal : {as : List Ty} → HList ctx.W as → model.V (argsTp as).val
| [], .nil => ()
| [_], .cons x .nil => x
| _ :: _ :: _, .cons x xs => (x, argsVal xs)

/-- How source types are represented, indexed by their AST type and the
source type. -/
inductive Rep : DataTp → Type → Type
/-- An object type, by itself. -/
| self (t : DataTp) : Rep t (model.V t.val)
/-- A certificate, by `()`. -/
| cert (A : Assertion) : Rep .unit (Cert A)
/-- A witness with a certificate about it, by the witness. -/
| certW (s : Ty) (Q : ctx.W s → Assertion) : Rep s.tp (CertW s Q)
/-- Evidence of a query, by whether there is any. -/
| evidence (p : Prop) : Rep .bool (Option (PLift p))

/-- The erasure of represented values. By `casesOn`, which reduces on a
constructor whatever its indices. -/
def Rep.erase {t : DataTp} {α : Type} (r : Rep t α) : α → model.V t.val :=
  Rep.casesOn (motive := fun t α _ => α → model.V t.val) r
    (fun _ v => v) (fun _ _ => ()) (fun _ _ w => w.val) (fun _ o => o.isSome)

theorem Rep.erase_injective :
    ∀ {t : DataTp} {α : Type} (r : Rep t α), Function.Injective (Rep.erase r)
| _, _, .self _ => fun _ _ h => h
| _, _, .cert A => fun c₁ c₂ _ => Subsingleton.elim (α := Cert A) c₁ c₂
| _, _, .certW _ _ => fun ⟨_, c₁⟩ ⟨_, c₂⟩ h => by
    cases h
    cases Subsingleton.elim c₁ c₂
    rfl
| _, _, .evidence _ => fun o₁ o₂ h => by
    cases o₁ <;> cases o₂ <;> first | rfl | exact congrArg some (Subsingleton.elim _ _) | cases h

/-- How DSL operations are represented: each by its AST operation. -/
inductive OpRep : (γ : Scope) → Eff ctx γ → Type
| assertEq (n : Nat) (a b : WI n) : OpRep .constraint (ConstraintEff.assertEqWI n a b : Eff ctx .constraint)
| assertEqF (a b : NF) : OpRep .constraint (ConstraintEff.assertEqNF a b : Eff ctx .constraint)
| checked {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList ctx.W as) :
    OpRep .constraint (ConstraintEff.checked o xs : Eff ctx .constraint)
| hint (sh : Shape) : OpRep .constraint (ConstraintEff.hint sh : Eff ctx .constraint)
| hasPrime : OpRep .constraint (ConstraintEff.hasPrime : Eff ctx .constraint)
| primeEq (k : Nat) (x : BitVec k) : OpRep .constraint (ConstraintEff.primeEq k x : Eff ctx .constraint)
| primeGt (k : Nat) (x : BitVec k) : OpRep .constraint (ConstraintEff.primeGt k x : Eff ctx .constraint)
| hasBitCommitments : OpRep .constraint (ConstraintEff.hasBitCommitments : Eff ctx .constraint)
| read (n : Nat) (a : WI n) : OpRep .hint (HintEff.readWI n a : Eff ctx .hint)
| readF (a : NF) : OpRep .hint (HintEff.readNF a : Eff ctx .hint)
/-- A failure at an object type. -/
| fail (t : DataTp) (msg : String) : OpRep .hint (HintEff.fail (model.V t.val) msg : Eff ctx .hint)

/-- The lift, in every context. -/
def lift : Lift language model where
  SrcOp := Eff ctx
  -- Found at `Scope`, which `language.Ctx` is by unfolding.
  srcSpec := (inferInstance : Eff.Spec (Γ := Scope) (Eff ctx))
  Rep := Rep
  erase := Rep.erase
  erase_injective := Rep.erase_injective
  OpRep := OpRep
  op
  | .assertEq n .. => .assertEq n
  | .assertEqF .. => .assertEqF
  | .checked o _ => .checked o
  | .hint sh => .hint sh
  | .hasPrime => .hasPrime
  | .primeEq k _ => .primeEq k
  | .primeGt k _ => .primeGt k
  | .hasBitCommitments => .hasBitCommitments
  | .read n _ => .read n
  | .readF _ => .readF
  | .fail t _ => .fail t
  input
  | .assertEq _ a b => (a, b)
  | .assertEqF a b => (a, b)
  | .checked _ xs => argsVal xs
  | .hint _ => ()
  | .hasPrime => ()
  | .primeEq _ x => x
  | .primeGt _ x => x
  | .hasBitCommitments => ()
  | .read _ a => a
  | .readF a => a
  | .fail _ _ => ()
  block | .hint _, _ => ()
  blockInput | .hint _, _ => .self _
  blockOutput | .hint _, _ => .self _
  output
  | .assertEq _ _ _ => .cert _
  | .assertEqF _ _ => .cert _
  | .checked (s := s) _ _ => .certW s _
  | .hint sh => .self sh.tp
  | .hasPrime => .evidence _
  | .primeEq _ _ => .evidence _
  | .primeGt _ _ => .evidence _
  | .hasBitCommitments => .self .bool
  | .read n _ => .self (.int n)
  | .readF _ => .self (.base .field)
  | .fail t _ => .self t

/-- The simulation spec AST programs are compared to DSL programs by. -/
abbrev simSpec : Free.SimSpec (language.denote model) (Eff ctx) :=
  lift.simSpec

end Model

attribute [lift_base lift] Base.wit Base.field

/-! ## Templates -/

section
variable {V : language.Tp → Type} {o : language.Tp}

/-- Pair two witness integers, then assert them equal. -/
def assertEqAst (n : Nat) (a b : V (.base (.wit (.wi n))))
    (k : V .unit → Expr language V .constraint o) : Expr language V .constraint o :=
  .builtin .pair h![a, b] fun ab =>
  .op (L := language) (γ := Scope.constraint) (ConstraintOp.assertEq n) ab (fun b => Empty.elim b) k

/-- Pair two field elements, then assert them equal. -/
def assertEqFAst (a b : V (.base (.wit .nf)))
    (k : V .unit → Expr language V .constraint o) : Expr language V .constraint o :=
  .builtin .pair h![a, b] fun ab =>
  .op (L := language) (γ := Scope.constraint) ConstraintOp.assertEqF ab (fun b => Empty.elim b) k

/-- Pair the operands of a binary partial operation, then apply it, checked. -/
def checked2Ast {n : Nat} (po : PartialOp [.wi n, .wi n] (.wi n)) (a b : V (.base (.wit (.wi n))))
    (k : V (.base (.wit (.wi n))) → Expr language V .constraint o) : Expr language V .constraint o :=
  .builtin .pair h![a, b] fun ab =>
  .op (L := language) (γ := Scope.constraint) (ConstraintOp.checked po) ab (fun b => Empty.elim b) k

/-- A unary partial operation, checked. -/
def checked1Ast {s t : Ty} (po : PartialOp [s] t) (a : V (.base (.wit s)))
    (k : V (.base (.wit t)) → Expr language V .constraint o) : Expr language V .constraint o :=
  .op (L := language) (γ := Scope.constraint) (ConstraintOp.checked po) a (fun b => Empty.elim b) k

end

/-! ## Rules -/

namespace Rules

variable [ctx : Context] {h : Heap language model} {o : language.Tp}

/-! ### Assertions -/

@[lift_rule lift] theorem assertEq {n : Nat} {a b : WI n} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V .unit → Expr language model.V .constraint o}
    {tk : Cert (fun ρ => ρ.val a = ρ.val b) → Free (Eff ctx) .constraint α}
    (hk : ∀ u (r : Cert (fun ρ => ρ.val a = ρ.val b)), ExprCert simSpec h (k u) R (tk r)) :
    ExprCert simSpec h (assertEqAst n a b k) R (Circuit.assertEq a b >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base (.wit (.wi n))) (.base (.wit (.wi n)))) (r := (a, b)) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.assertEq n a b)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r

@[lift_rule lift] theorem assertEq_tail {n : Nat} {a b : WI n} :
    ExprCert simSpec h (assertEqAst n a b fun u => .ret u)
      (fun v r => v = lift.erase (Rep.cert (fun ρ => ρ.val a = ρ.val b)) r)
      (Circuit.assertEq a b) := by
  have := assertEq (h := h) (a := a) (b := b) (o := .unit)
    (R := fun v r => v = lift.erase (Rep.cert (fun ρ => ρ.val a = ρ.val b)) r) (tk := pure)
    (k := fun u => .ret u) fun _ _ => .ret rfl
  exact bind_pure (Circuit.assertEq a b) ▸ this

@[lift_rule lift] theorem assertEqF {_hP : Prime} {a b : NF} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V .unit → Expr language model.V .constraint o}
    {tk : Cert (fun ρ => ρ.val a = ρ.val b) → Free (Eff ctx) .constraint α}
    (hk : ∀ u (r : Cert (fun ρ => ρ.val a = ρ.val b)), ExprCert simSpec h (k u) R (tk r)) :
    ExprCert simSpec h (assertEqFAst a b k) R (Circuit.assertEqF a b >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base (.wit .nf)) (.base (.wit .nf))) (r := (a, b)) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.assertEqF a b)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r

@[lift_rule lift] theorem assertEqF_tail {_hP : Prime} {a b : NF} :
    ExprCert simSpec h (assertEqFAst a b fun u => .ret u)
      (fun v r => v = lift.erase (Rep.cert (fun ρ => ρ.val a = ρ.val b)) r)
      (Circuit.assertEqF a b) := by
  have := assertEqF (_hP := _hP) (h := h) (a := a) (b := b) (o := .unit)
    (R := fun v r => v = lift.erase (Rep.cert (fun ρ => ρ.val a = ρ.val b)) r) (tk := pure)
    (k := fun u => .ret u) fun _ _ => .ret rfl
  exact bind_pure (Circuit.assertEqF a b) ▸ this

/-! ### Checked operations

The continuation receives the fresh witness, its certificate erased. -/

theorem checked2 {n : Nat} {po : PartialOp [.wi n, .wi n] (.wi n)} {a b : WI n} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V .constraint o}
    {tk : CertW (.wi n) (CheckedAssertion po h![a, b]) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V (.base (.wit (.wi n)))) (r : CertW (.wi n) (CheckedAssertion po h![a, b])),
      v = r.val → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h (checked2Ast po a b k) R (Circuit.checked po h![a, b] >>= tk) :=
  ExprCert.builtin (spec := simSpec) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base (.wit (.wi n))) (.base (.wit (.wi n)))) (r := (a, b)) rfl <|
  ExprCert.op (spec := simSpec) (.mk _ (.checked po h![a, b])) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

theorem checked2_tail {n : Nat} {po : PartialOp [.wi n, .wi n] (.wi n)} {a b : WI n} :
    ExprCert simSpec h (checked2Ast po a b fun v => .ret v)
      (fun v r => v = lift.erase (Rep.certW (.wi n) (CheckedAssertion po h![a, b])) r)
      (Circuit.checked po h![a, b]) := by
  have := checked2 (h := h) (po := po) (a := a) (b := b) (o := .base (.wit (.wi n)))
    (R := fun v r => v = lift.erase (Rep.certW (.wi n) (CheckedAssertion po h![a, b])) r)
    (tk := pure) (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.checked po h![a, b]) ▸ this

theorem checked1 {s t : Ty} {po : PartialOp [s] t} {a : ctx.W s} {α : Type}
    {R : model.V o → α → Prop}
    {k : model.V (.base (.wit t)) → Expr language model.V .constraint o}
    {tk : CertW t (CheckedAssertion po h![a]) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V (.base (.wit t))) (r : CertW t (CheckedAssertion po h![a])),
      v = r.val → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h (checked1Ast po a k) R (Circuit.checked po h![a] >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.checked po h![a])) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

theorem checked1_tail {s t : Ty} {po : PartialOp [s] t} {a : ctx.W s} :
    ExprCert simSpec h (checked1Ast po a fun v => .ret v)
      (fun v r => v = lift.erase (Rep.certW t (CheckedAssertion po h![a])) r)
      (Circuit.checked po h![a]) := by
  have := checked1 (h := h) (po := po) (a := a) (o := .base (.wit t))
    (R := fun v r => v = lift.erase (Rep.certW t (CheckedAssertion po h![a])) r)
    (tk := pure) (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.checked po h![a]) ▸ this

section Checked
variable {n : Nat} {a b : WI n} {α : Type} {R : model.V o → α → Prop}
  {k : model.V (.base (.wit (.wi n))) → Expr language model.V .constraint o}

@[lift_rule lift] theorem addChecked
    {tk : CertW (.wi n) (CheckedAssertion (.addNoOvf n) h![a, b]) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V (.base (.wit (.wi n)))) (r : CertW (.wi n) (CheckedAssertion (.addNoOvf n) h![a, b])),
      v = r.val → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h (checked2Ast (.addNoOvf n) a b k) R (WI.addChecked a b >>= tk) :=
  checked2 hk

@[lift_rule lift] theorem addChecked_tail :
    ExprCert simSpec h (checked2Ast (.addNoOvf n) a b fun v => .ret v)
      (fun v r => v = lift.erase (Rep.certW (.wi n) (CheckedAssertion (.addNoOvf n) h![a, b])) r)
      (WI.addChecked a b) :=
  checked2_tail

@[lift_rule lift] theorem subChecked
    {tk : CertW (.wi n) (CheckedAssertion (.subNoOvf n) h![a, b]) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V (.base (.wit (.wi n)))) (r : CertW (.wi n) (CheckedAssertion (.subNoOvf n) h![a, b])),
      v = r.val → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h (checked2Ast (.subNoOvf n) a b k) R (WI.subChecked a b >>= tk) :=
  checked2 hk

@[lift_rule lift] theorem subChecked_tail :
    ExprCert simSpec h (checked2Ast (.subNoOvf n) a b fun v => .ret v)
      (fun v r => v = lift.erase (Rep.certW (.wi n) (CheckedAssertion (.subNoOvf n) h![a, b])) r)
      (WI.subChecked a b) :=
  checked2_tail

@[lift_rule lift] theorem mulChecked
    {tk : CertW (.wi n) (CheckedAssertion (.mulNoOvf n) h![a, b]) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V (.base (.wit (.wi n)))) (r : CertW (.wi n) (CheckedAssertion (.mulNoOvf n) h![a, b])),
      v = r.val → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h (checked2Ast (.mulNoOvf n) a b k) R (WI.mulChecked a b >>= tk) :=
  checked2 hk

@[lift_rule lift] theorem mulChecked_tail :
    ExprCert simSpec h (checked2Ast (.mulNoOvf n) a b fun v => .ret v)
      (fun v r => v = lift.erase (Rep.certW (.wi n) (CheckedAssertion (.mulNoOvf n) h![a, b])) r)
      (WI.mulChecked a b) :=
  checked2_tail

end Checked

@[lift_rule lift] theorem narrow {n m : Nat} {a : WI n} {α : Type} {R : model.V o → α → Prop}
    {k : model.V (.base (.wit (.wi m))) → Expr language model.V .constraint o}
    {tk : CertW (.wi m) (CheckedAssertion (.narrow n m) h![a]) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V (.base (.wit (.wi m)))) (r : CertW (.wi m) (CheckedAssertion (.narrow n m) h![a])),
      v = r.val → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h (checked1Ast (.narrow n m) a k) R (WI.narrow m a >>= tk) :=
  checked1 hk

@[lift_rule lift] theorem narrow_tail {n m : Nat} {a : WI n} :
    ExprCert simSpec h (checked1Ast (.narrow n m) a fun v => .ret v)
      (fun v r => v = lift.erase (Rep.certW (.wi m) (CheckedAssertion (.narrow n m) h![a])) r)
      (WI.narrow m a) :=
  checked1_tail

@[lift_rule lift] theorem toWI {_hP : Prime} {n : Nat} {a : NF} {α : Type} {R : model.V o → α → Prop}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V .constraint o}
    {tk : CertW (.wi n) (CheckedAssertion (.toWI n) h![a]) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V (.base (.wit (.wi n)))) (r : CertW (.wi n) (CheckedAssertion (.toWI n) h![a])),
      v = r.val → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h (checked1Ast (.toWI n) a k) R (NF.toWI n a >>= tk) :=
  checked1 hk

@[lift_rule lift] theorem toWI_tail {_hP : Prime} {n : Nat} {a : NF} :
    ExprCert simSpec h (checked1Ast (.toWI n) a fun v => .ret v)
      (fun v r => v = lift.erase (Rep.certW (.wi n) (CheckedAssertion (.toWI n) h![a])) r)
      (NF.toWI n a) :=
  checked1_tail

/-! ### Hints -/

/-- A hint: its block is certified against the source's, the continuation at
every result. The source is stated at the values of the shape, which its value
type is by unfolding. -/
@[lift_rule lift] theorem hint {sh : Shape} [WitnessOf sh.Val sh] {β : Type}
    {R : model.V o → β → Prop}
    {body : model.V .unit → Expr language model.V .hint sh.valTp.val}
    {src : Hint sh.Val}
    (hb : ∀ u, ExprCert simSpec h (body u) Eq src)
    {k : model.V sh.tp.val → Expr language model.V .constraint o}
    {tk : sh.W → Free (Eff ctx) .constraint β}
    (hk : ∀ ws, ExprCert simSpec h (k ws) R (tk ws)) :
    ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.constraint) (ConstraintOp.hint sh) u (fun _ => body) k) R
      (Circuit.hint src >>= tk) :=
  ExprCert.lit <| ExprCert.op (spec := simSpec) (.mk _ (.hint sh)) (blocks := fun _ => body)
    (fun _ y => hb y) hk

@[lift_rule lift] theorem hint_tail {sh : Shape} [WitnessOf sh.Val sh]
    {body : model.V .unit → Expr language model.V .hint sh.valTp.val}
    {src : Hint sh.Val}
    (hb : ∀ u, ExprCert simSpec h (body u) Eq src) :
    ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.constraint) (ConstraintOp.hint sh) u (fun _ => body)
        fun ws => .ret ws) Eq
      (Circuit.hint src) := by
  have := hint (h := h) (sh := sh) (o := sh.tp.val) (R := Eq) (tk := pure)
    (k := fun ws => .ret ws) hb fun _ => .ret rfl
  exact bind_pure (Circuit.hint src) ▸ this

@[lift_rule lift] theorem read {n : Nat} {a : WI n} {α : Type} {R : model.V o → α → Prop}
    {k : model.V (.int n) → Expr language model.V .hint o}
    {tk : BitVec n → Free (Eff ctx) .hint α}
    (hk : ∀ v, ExprCert simSpec h (k v) R (tk v)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.hint) (HintOp.read n) a (fun b => Empty.elim b) k) R
      (Circuit.read a >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.read n a)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem read_tail {n : Nat} {a : WI n} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.hint) (HintOp.read n) a (fun b => Empty.elim b)
        fun v => .ret v) Eq
      (Circuit.read a) := by
  have := read (h := h) (a := a) (o := .int n) (R := Eq) (tk := pure) (k := fun v => .ret v)
    fun _ => .ret rfl
  exact bind_pure (Circuit.read a) ▸ this

@[lift_rule lift] theorem readF {a : NF} {α : Type} {R : model.V o → α → Prop}
    {k : model.V (.base .field) → Expr language model.V .hint o}
    {tk : ZMod ctx.P → Free (Eff ctx) .hint α}
    (hk : ∀ v, ExprCert simSpec h (k v) R (tk v)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.hint) HintOp.readF a (fun b => Empty.elim b) k) R
      (Circuit.readF a >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.readF a)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem readF_tail {a : NF} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.hint) HintOp.readF a (fun b => Empty.elim b)
        fun v => .ret v) Eq
      (Circuit.readF a) := by
  have := readF (h := h) (a := a) (o := .base .field) (R := Eq) (tk := pure)
    (k := fun v => .ret v) fun _ => .ret rfl
  exact bind_pure (Circuit.readF a) ▸ this

/-- A failing hint, in tail position, at an object type. -/
@[lift_rule lift] theorem fail_tail {t : DataTp} {msg : String} :
    ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.hint) (HintOp.fail t) u (fun b => Empty.elim b)
        fun v => .ret v) Eq
      (Circuit.fail (α := model.V t.val) msg) := by
  have : ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.hint) (HintOp.fail t) u (fun b => Empty.elim b)
        fun v => .ret v) Eq
      (Circuit.fail (α := model.V t.val) msg >>= pure) :=
    ExprCert.lit <| ExprCert.op (spec := simSpec) (.mk _ (.fail t msg)) (blocks := fun b => Empty.elim b)
      (fun t => nomatch t) fun _ => .ret rfl
  exact bind_pure (Circuit.fail (α := model.V t.val) msg) ▸ this

/-! ### Queries

The continuation receives the answer; evidence is erased to whether there is
any. -/

@[lift_rule lift] theorem hasPrime {α : Type} {R : model.V o → α → Prop}
    {k : model.V .bool → Expr language model.V .constraint o}
    {tk : Option (PLift ctx.HasPrime) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V .bool) (r : Option (PLift ctx.HasPrime)), v = r.isSome → ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.constraint) ConstraintOp.hasPrime u (fun b => Empty.elim b) k) R
      (Circuit.hasPrime >>= tk) :=
  ExprCert.lit <| ExprCert.op (spec := simSpec) (.mk _ .hasPrime) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem hasPrime_tail :
    ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.constraint) ConstraintOp.hasPrime u (fun b => Empty.elim b)
        fun v => .ret v)
      (fun v r => v = lift.erase (Rep.evidence ctx.HasPrime) r)
      Circuit.hasPrime := by
  have := hasPrime (h := h) (o := .bool) (R := fun v r => v = lift.erase (Rep.evidence ctx.HasPrime) r)
    (tk := pure) (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure Circuit.hasPrime ▸ this

@[lift_rule lift] theorem primeEq {k' : Nat} {x : BitVec k'} {α : Type} {R : model.V o → α → Prop}
    {k : model.V .bool → Expr language model.V .constraint o}
    {tk : Option (PLift (ctx.HasPrime ∧ ctx.P = x.toNat)) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V .bool) (r : Option (PLift (ctx.HasPrime ∧ ctx.P = x.toNat))), v = r.isSome →
      ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.constraint) (ConstraintOp.primeEq k') x
        (fun b => Empty.elim b) k) R
      (Circuit.primeEq x >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.primeEq k' x)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem primeEq_tail {k' : Nat} {x : BitVec k'} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.constraint) (ConstraintOp.primeEq k') x
        (fun b => Empty.elim b) fun v => .ret v)
      (fun v r => v = lift.erase (Rep.evidence (ctx.HasPrime ∧ ctx.P = x.toNat)) r)
      (Circuit.primeEq x) := by
  have := primeEq (h := h) (x := x) (o := .bool)
    (R := fun v r => v = lift.erase (Rep.evidence (ctx.HasPrime ∧ ctx.P = x.toNat)) r)
    (tk := pure) (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.primeEq x) ▸ this

@[lift_rule lift] theorem primeGt {k' : Nat} {x : BitVec k'} {α : Type} {R : model.V o → α → Prop}
    {k : model.V .bool → Expr language model.V .constraint o}
    {tk : Option (PLift (ctx.HasPrime ∧ x.toNat < ctx.P)) → Free (Eff ctx) .constraint α}
    (hk : ∀ (v : model.V .bool) (r : Option (PLift (ctx.HasPrime ∧ x.toNat < ctx.P))), v = r.isSome →
      ExprCert simSpec h (k v) R (tk r)) :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.constraint) (ConstraintOp.primeGt k') x
        (fun b => Empty.elim b) k) R
      (Circuit.primeGt x >>= tk) :=
  ExprCert.op (spec := simSpec) (.mk _ (.primeGt k' x)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem primeGt_tail {k' : Nat} {x : BitVec k'} :
    ExprCert simSpec h
      (.op (L := language) (γ := Scope.constraint) (ConstraintOp.primeGt k') x
        (fun b => Empty.elim b) fun v => .ret v)
      (fun v r => v = lift.erase (Rep.evidence (ctx.HasPrime ∧ x.toNat < ctx.P)) r)
      (Circuit.primeGt x) := by
  have := primeGt (h := h) (x := x) (o := .bool)
    (R := fun v r => v = lift.erase (Rep.evidence (ctx.HasPrime ∧ x.toNat < ctx.P)) r)
    (tk := pure) (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.primeGt x) ▸ this

@[lift_rule lift] theorem hasBitCommitments {α : Type} {R : model.V o → α → Prop}
    {k : model.V .bool → Expr language model.V .constraint o}
    {tk : Bool → Free (Eff ctx) .constraint α}
    (hk : ∀ v, ExprCert simSpec h (k v) R (tk v)) :
    ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.constraint) ConstraintOp.hasBitCommitments u
        (fun b => Empty.elim b) k) R
      (Circuit.hasBitCommitments >>= tk) :=
  ExprCert.lit <| ExprCert.op (spec := simSpec) (.mk _ .hasBitCommitments) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) hk

@[lift_rule lift] theorem hasBitCommitments_tail :
    ExprCert simSpec h
      (.lit .unit () fun u => .op (L := language) (γ := Scope.constraint) ConstraintOp.hasBitCommitments u
        (fun b => Empty.elim b) fun v => .ret v) Eq
      Circuit.hasBitCommitments := by
  have := hasBitCommitments (h := h) (o := .bool) (R := Eq) (tk := pure) (k := fun v => .ret v)
    fun _ => .ret rfl
  exact bind_pure Circuit.hasBitCommitments ▸ this

/-! ### Primitives

The continuation is certified at the result, so the source's facts about it
carry over. As in every rule, the AST's binders (here the continuation's) are
typed as values of object types, `model.V t`: the AST is read off the
conclusion, and must not mention the context. -/

section Prims

variable {γ : Scope} {α : Type} {R : model.V o → α → Prop} {n m : Nat}

@[lift_rule lift] theorem add {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a + b)) R (tk (a + b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.add n))) h![a, b] k) R (tk (a + b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem sub {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a - b)) R (tk (a - b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.sub n))) h![a, b] k) R (tk (a - b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem mul {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a * b)) R (tk (a * b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.mul n))) h![a, b] k) R (tk (a * b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem udiv {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a / b)) R (tk (a / b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.udiv n))) h![a, b] k) R (tk (a / b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem umod {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a % b)) R (tk (a % b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.umod n))) h![a, b] k) R (tk (a % b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem and {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a &&& b)) R (tk (a &&& b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.and n))) h![a, b] k) R (tk (a &&& b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem or {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a ||| b)) R (tk (a ||| b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.or n))) h![a, b] k) R (tk (a ||| b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem xor {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a ^^^ b)) R (tk (a ^^^ b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.xor n))) h![a, b] k) R (tk (a ^^^ b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem neg {a : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (-a)) R (tk (-a))) :
    ExprCert simSpec h (.builtin (.prim (.op (.neg n))) h![a] k) R (tk (-a)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem not {a : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (~~~a : WI n)) R (tk (~~~a : WI n))) :
    ExprCert simSpec h (.builtin (.prim (.op (.not n))) h![a] k) R (tk (~~~a : WI n)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem shl {a : WI n} {j : Nat}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a <<< j)) R (tk (a <<< j))) :
    ExprCert simSpec h (.builtin (.prim (.op (.shl n j))) h![a] k) R (tk (a <<< j)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem lshr {a : WI n} {j : Nat}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a >>> j)) R (tk (a >>> j))) :
    ExprCert simSpec h (.builtin (.prim (.op (.lshr n j))) h![a] k) R (tk (a >>> j)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem rotateRight {a : WI n} {j : Nat}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.rotateRight j)) R (tk (a.rotateRight j))) :
    ExprCert simSpec h (.builtin (.prim (.op (.rotr n j))) h![a] k) R (tk (a.rotateRight j)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem extractLsb' {a : WI n} {i j : Nat}
    {k : model.V (.base (.wit (.wi j))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi j))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.extractLsb' i j)) R (tk (a.extractLsb' i j))) :
    ExprCert simSpec h (.builtin (.prim (.op (.extract n i j))) h![a] k) R (tk (a.extractLsb' i j)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem append {a : WI n} {b : WI m}
    {k : model.V (.base (.wit (.wi (n + m)))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi (n + m)))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a ++ b)) R (tk (a ++ b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.append n m))) h![a, b] k) R (tk (a ++ b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem setWidth {a : WI n}
    {k : model.V (.base (.wit (.wi m))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi m))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.setWidth m)) R (tk (a.setWidth m))) :
    ExprCert simSpec h (.builtin (.prim (.op (.setWidth n m))) h![a] k) R (tk (a.setWidth m)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem signExtend {a : WI n}
    {k : model.V (.base (.wit (.wi m))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi m))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.signExtend m)) R (tk (a.signExtend m))) :
    ExprCert simSpec h (.builtin (.prim (.op (.signExtend n m))) h![a] k) R (tk (a.signExtend m)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem eqv {a b : WI n}
    {k : model.V (.base (.wit (.wi 1))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi 1))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.eqv b)) R (tk (a.eqv b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.eq n))) h![a, b] k) R (tk (a.eqv b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem ult {a b : WI n}
    {k : model.V (.base (.wit (.wi 1))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi 1))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.ult b)) R (tk (a.ult b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.ult n))) h![a, b] k) R (tk (a.ult b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem ule {a b : WI n}
    {k : model.V (.base (.wit (.wi 1))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi 1))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.ule b)) R (tk (a.ule b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.ule n))) h![a, b] k) R (tk (a.ule b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem select {c : WI 1} {a b : WI n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.select c a b)) R (tk (WI.select c a b))) :
    ExprCert simSpec h (.builtin (.prim (.op (.select n))) h![c, a, b] k) R (tk (WI.select c a b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem spread {a : WI n}
    {k : model.V (.base (.wit (.wi (2 * n)))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi (2 * n)))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.spread)) R (tk (a.spread))) :
    ExprCert simSpec h (.builtin (.prim (.op (.spread n))) h![a] k) R (tk (a.spread)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem evenBits {a : WI (2 * n)}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.evenBits a)) R (tk (WI.evenBits a))) :
    ExprCert simSpec h (.builtin (.prim (.op (.evenBits n))) h![a] k) R (tk (WI.evenBits a)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem oddBits {a : WI (2 * n)}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.oddBits a)) R (tk (WI.oddBits a))) :
    ExprCert simSpec h (.builtin (.prim (.op (.oddBits n))) h![a] k) R (tk (WI.oddBits a)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem toNF {a : WI n}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a.toNF)) R (tk (a.toNF))) :
    ExprCert simSpec h (.builtin (.prim (.op (.toNF n))) h![a] k) R (tk (a.toNF)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem ofBV {v : BitVec n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.ofBV v)) R (tk (WI.ofBV v))) :
    ExprCert simSpec h (.builtin (.prim (.embed n)) h![v] k) R (tk (WI.ofBV v)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem ofNat {j : Nat}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k ((OfNat.ofNat j : WI n))) R (tk ((OfNat.ofNat j : WI n)))) :
    ExprCert simSpec h (.builtin (.prim (.op (.const n (BitVec.ofNat n j)))) h![] k) R (tk ((OfNat.ofNat j : WI n))) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem addNoOvf {a b : WI n} {hc : Cert fun ρ => (PartialOp.addNoOvf n).pre ctx.P (ρ.vals' h![a, b])}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.addNoOvf a b hc)) R (tk (WI.addNoOvf a b hc))) :
    ExprCert simSpec h (.builtin (.prim (.unchecked (.addNoOvf n))) h![a, b] k) R (tk (WI.addNoOvf a b hc)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem addFits {a b : WI n}
    {hf : ∀ ρ : Valuation, (ρ.val a).toNat + (ρ.val b).toNat < 2 ^ n}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.addFits a b hf)) R (tk (WI.addFits a b hf))) :
    ExprCert simSpec h (.builtin (.prim (.unchecked (.addNoOvf n))) h![a, b] k) R (tk (WI.addFits a b hf)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem subNoOvf {a b : WI n} {hc : Cert fun ρ => (PartialOp.subNoOvf n).pre ctx.P (ρ.vals' h![a, b])}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.subNoOvf a b hc)) R (tk (WI.subNoOvf a b hc))) :
    ExprCert simSpec h (.builtin (.prim (.unchecked (.subNoOvf n))) h![a, b] k) R (tk (WI.subNoOvf a b hc)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem mulNoOvf {a b : WI n} {hc : Cert fun ρ => (PartialOp.mulNoOvf n).pre ctx.P (ρ.vals' h![a, b])}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.mulNoOvf a b hc)) R (tk (WI.mulNoOvf a b hc))) :
    ExprCert simSpec h (.builtin (.prim (.unchecked (.mulNoOvf n))) h![a, b] k) R (tk (WI.mulNoOvf a b hc)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem narrowU {a : WI n} {j : Nat} {hc : Cert fun ρ => (PartialOp.narrow n j).pre ctx.P (ρ.vals' h![a])}
    {k : model.V (.base (.wit (.wi j))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi j))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (WI.narrowU j a hc)) R (tk (WI.narrowU j a hc))) :
    ExprCert simSpec h (.builtin (.prim (.unchecked (.narrow n j))) h![a] k) R (tk (WI.narrowU j a hc)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem toWIU {_hP : Prime} {a : NF} {hc : Cert fun ρ => (PartialOp.toWI n).pre ctx.P (ρ.vals' h![a])}
    {k : model.V (.base (.wit (.wi n))) → Expr language model.V γ o}
    {tk : model.V (.base (.wit (.wi n))) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (NF.toWIU n a hc)) R (tk (NF.toWIU n a hc))) :
    ExprCert simSpec h (.builtin (.prim (.unchecked (.toWI n))) h![a] k) R (tk (NF.toWIU n a hc)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem nfAdd {a b : NF}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a + b)) R (tk (a + b))) :
    ExprCert simSpec h (.builtin (.prim (.op .nfAdd)) h![a, b] k) R (tk (a + b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem nfSub {a b : NF}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a - b)) R (tk (a - b))) :
    ExprCert simSpec h (.builtin (.prim (.op .nfSub)) h![a, b] k) R (tk (a - b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem nfMul {a b : NF}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a * b)) R (tk (a * b))) :
    ExprCert simSpec h (.builtin (.prim (.op .nfMul)) h![a, b] k) R (tk (a * b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem nfNeg {a : NF}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (-a)) R (tk (-a))) :
    ExprCert simSpec h (.builtin (.prim (.op .nfNeg)) h![a] k) R (tk (-a)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem nfInv {a : NF}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a⁻¹ : NF)) R (tk (a⁻¹ : NF))) :
    ExprCert simSpec h (.builtin (.prim (.op .nfInv)) h![a] k) R (tk (a⁻¹ : NF)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem nfOfNat {j : Nat}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k ((OfNat.ofNat j : NF))) R (tk ((OfNat.ofNat j : NF)))) :
    ExprCert simSpec h (.builtin (.prim (.op (.constNF j))) h![] k) R (tk ((OfNat.ofNat j : NF))) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem ofVal {x : ZMod ctx.P}
    {k : model.V (.base (.wit .nf)) → Expr language model.V γ o}
    {tk : model.V (.base (.wit .nf)) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (NF.ofVal x)) R (tk (NF.ofVal x))) :
    ExprCert simSpec h (.builtin (.prim .embedF) h![x] k) R (tk (NF.ofVal x)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fAdd {a b : ZMod ctx.P}
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a + b)) R (tk (a + b))) :
    ExprCert simSpec h (.builtin (.prim .fAdd) h![a, b] k) R (tk (a + b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fSub {a b : ZMod ctx.P}
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a - b)) R (tk (a - b))) :
    ExprCert simSpec h (.builtin (.prim .fSub) h![a, b] k) R (tk (a - b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fMul {a b : ZMod ctx.P}
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (a * b)) R (tk (a * b))) :
    ExprCert simSpec h (.builtin (.prim .fMul) h![a, b] k) R (tk (a * b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fNeg {a : ZMod ctx.P}
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (-a)) R (tk (-a))) :
    ExprCert simSpec h (.builtin (.prim .fNeg) h![a] k) R (tk (-a)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fInv {a : ZMod ctx.P}
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k ((a⁻¹ : ZMod ctx.P))) R (tk ((a⁻¹ : ZMod ctx.P)))) :
    ExprCert simSpec h (.builtin (.prim .fInv) h![a] k) R (tk ((a⁻¹ : ZMod ctx.P))) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fEq {a b : ZMod ctx.P}
    {k : model.V .bool → Expr language model.V γ o}
    {tk : model.V .bool → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (decide (a = b))) R (tk (decide (a = b)))) :
    ExprCert simSpec h (.builtin (.prim .fEq) h![a, b] k) R (tk (decide (a = b))) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fLit {j : Nat} [j.AtLeastTwo]
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k ((OfNat.ofNat j : ZMod ctx.P))) R (tk ((OfNat.ofNat j : ZMod ctx.P)))) :
    ExprCert simSpec h (.builtin (.prim (.fLit j)) h![] k) R (tk ((OfNat.ofNat j : ZMod ctx.P))) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fNatCast {j : Nat}
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k ((j : ZMod ctx.P))) R (tk ((j : ZMod ctx.P)))) :
    ExprCert simSpec h (.builtin (.prim (.fLit j)) h![] k) R (tk ((j : ZMod ctx.P))) :=
  ExprCert.builtin rfl hk

/-- Field numerals `0` and `1`: not casts of naturals when `P` is a variable. -/
@[lift_rule lift] theorem fZero
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (0 : ZMod ctx.P)) R (tk (0 : ZMod ctx.P))) :
    ExprCert simSpec h (.builtin (.prim (.fLit 0)) h![] k) R (tk (0 : ZMod ctx.P)) :=
  ExprCert.builtin (by simp only [Builtin.denote, model, Nat.cast_zero]) hk

@[lift_rule lift] theorem fOne
    {k : model.V (.base .field) → Expr language model.V γ o}
    {tk : model.V (.base .field) → Free (Eff ctx) γ α}
    (hk : ExprCert simSpec h (k (1 : ZMod ctx.P)) R (tk (1 : ZMod ctx.P))) :
    ExprCert simSpec h (.builtin (.prim (.fLit 1)) h![] k) R (tk (1 : ZMod ctx.P)) :=
  ExprCert.builtin (by simp only [Builtin.denote, model, Nat.cast_one]) hk

end Prims

end Rules

/-- A lifted program as handed to the backend: join points eliminated
(`Program.joinPoints`), then printed. -/
def emit {γ i o} (p : ∀ {V : language.Tp → Type}, Program language γ i o V) : String :=
  (Program.joinPoints p).pretty

end Freiwire.Circuit.Lift
