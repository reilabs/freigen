module

public import Freiwire.Circuit.Defs
public import Freigen.Ast.Macro
public import Freigen.Ast.Print
public import Freigen.Ast.JoinPoints

@[expose] public section

open Freigen

/-!
The `Circuit` DSL as an AST language. Its effects are lifted like its types:
the language shares the DSL's contexts (`Circuit.Scope`), and every type an
operation mentions is a `Tp`.

Wires and field elements are base types. A hint takes a vector of wires and
passes their values to its block, which returns a vector of field elements,
and the hint as many fresh wires. The model interprets them over
`ZMod P` and a circuit context, so one AST serves every prime and context.

The lift (`lift`) fixes how source values are represented (`Rep`, indexed by
the AST type and the source type, and erased injectively): object types by
themselves, `Cert`s by `()` (they are subsingletons, like proofs), and
`CertW`s by their wire. It
represents each DSL operation by an AST operation (`OpRep`), every value
crossing between them at a `Rep`: operations that return a `Cert` in the DSL
return `unit` in the AST.
-/

namespace Freiwire.Circuit

/-- Division by a nonzero field element, with its proof: how a source program
writes `fDiv` (like an array access, which carries its bounds proof). -/
def fdiv {p : Nat} (a b : ZMod p) (_ : b ≠ 0) : ZMod p := a * b⁻¹

end Freiwire.Circuit

namespace Freiwire.Circuit.Lift

open Ast

/-! ## Syntax -/

inductive Base
| field
| wire
/-- A witness integer of `n` bits. -/
| wint (n : Nat)
deriving DecidableEq

abbrev Tp := Ast.Tp Base
abbrev DataTp := Ast.DataTp Base

abbrev Tp.field : Tp := .base .field
abbrev Tp.wire : Tp := .base .wire
abbrev Tp.wint (n : Nat) : Tp := .base (.wint n)
abbrev DataTp.field : DataTp := .base .field
abbrev DataTp.wire : DataTp := .base .wire
abbrev DataTp.wint (n : Nat) : DataTp := .base (.wint n)

/-- Circuit primitives: field arithmetic, and linear combinations of wires.
`fInv` is the inverse in `ZMod P`, with `0⁻¹ = 0`. `fDiv` is division, which
fails on a zero divisor. `fLit n` is the field element `n`. `wOne` is the
constant wire `1`. -/
inductive Prim : List DataTp → DataTp → Type
| fAdd : Prim [.field, .field] .field
| fSub : Prim [.field, .field] .field
| fMul : Prim [.field, .field] .field
| fDiv : Prim [.field, .field] .field
| fNeg : Prim [.field] .field
| fInv : Prim [.field] .field
| fEq : Prim [.field, .field] .bool
| fLit (n : Nat) : Prim [] .field
| wAdd : Prim [.wire, .wire] .wire
| wSub : Prim [.wire, .wire] .wire
| wNeg : Prim [.wire] .wire
| wScale : Prim [.field, .wire] .wire
| wOne : Prim [] .wire

open IntSemantics in
/-- Constraint operations. The integer ones are the checked operations on
witness integers (`Circuit.ConstraintEff`). -/
inductive ConstraintOp
| assertR1C
| rangeCheck (n : Nat)
| assertSpread (n : Nat)
/-- A hint over `n` wires, returning `m` fresh ones. -/
| hint (n m : Nat)
| intOp (op : IntOp) (n : Nat)
| intOpC (op : IntOp) (n : Nat)
| intCast (n m : Nat)
| intSExt (n m : Nat)
| intConst (n : Nat)
| assertIntEq (n : Nat)

/-- Hint blocks have no operations (yet). -/
inductive HintOp

abbrev Tag : Scope → Type
| .constraint => ConstraintOp
| .hint => HintOp

def language : Language where
  Ctx := Scope
  Base := Base
  Prim := Prim
  Op := Tag
  input := fun
    | .constraint, .assertR1C => .prod (.base .wire) (.prod (.base .wire) (.base .wire))
    | .constraint, .rangeCheck _ => .base .wire
    | .constraint, .assertSpread _ => .prod (.base .wire) (.base .wire)
    | .constraint, .hint n _ => .vec n (.base .wire)
    | .constraint, .intOp _ n => .prod (.base (.wint n)) (.base (.wint n))
    | .constraint, .intOpC _ n => .prod (.base (.wint n)) (.int n)
    | .constraint, .intCast n _ => .base (.wint n)
    | .constraint, .intSExt n _ => .base (.wint n)
    | .constraint, .intConst n => .int n
    | .constraint, .assertIntEq n => .prod (.base (.wint n)) (.base (.wint n))
  output := fun
    | .constraint, .assertR1C => .unit
    | .constraint, .rangeCheck _ => .unit
    | .constraint, .assertSpread _ => .unit
    | .constraint, .hint _ m => .vec m (.base .wire)
    | .constraint, .intOp _ n => .base (.wint n)
    | .constraint, .intOpC _ n => .base (.wint n)
    | .constraint, .intCast _ m => .base (.wint m)
    | .constraint, .intSExt _ m => .base (.wint m)
    | .constraint, .intConst n => .base (.wint n)
    | .constraint, .assertIntEq _ => .unit
  Block := fun
    | .constraint, .hint _ _ => Unit
    | .constraint, .intOp .. => Empty
    | .constraint, .intOpC .. => Empty
    | .constraint, .intCast .. => Empty
    | .constraint, .intSExt .. => Empty
    | .constraint, .intConst .. => Empty
    | .constraint, .assertIntEq .. => Empty
    | .constraint, .assertR1C => Empty
    | .constraint, .rangeCheck _ => Empty
    | .constraint, .assertSpread _ => Empty
  blockCtx := fun
    | .constraint, .hint _ _, _ => .hint
    | .constraint, .assertR1C, b => nomatch b
    | .constraint, .rangeCheck _, b => nomatch b
    | .constraint, .assertSpread _, b => nomatch b
    | .constraint, .intOp .., b => nomatch b
    | .constraint, .intOpC .., b => nomatch b
    | .constraint, .intCast .., b => nomatch b
    | .constraint, .intSExt .., b => nomatch b
    | .constraint, .intConst .., b => nomatch b
    | .constraint, .assertIntEq .., b => nomatch b
  blockInputs := fun
    | .constraint, .hint n _, _ => .vec n (.base .field)
    | .constraint, .assertR1C, b => nomatch b
    | .constraint, .rangeCheck _, b => nomatch b
    | .constraint, .assertSpread _, b => nomatch b
    | .constraint, .intOp .., b => nomatch b
    | .constraint, .intOpC .., b => nomatch b
    | .constraint, .intCast .., b => nomatch b
    | .constraint, .intSExt .., b => nomatch b
    | .constraint, .intConst .., b => nomatch b
    | .constraint, .assertIntEq .., b => nomatch b
  blockOutputs := fun
    | .constraint, .hint _ m, _ => .vec m (.base .field)
    | .constraint, .assertR1C, b => nomatch b
    | .constraint, .rangeCheck _, b => nomatch b
    | .constraint, .assertSpread _, b => nomatch b
    | .constraint, .intOp .., b => nomatch b
    | .constraint, .intOpC .., b => nomatch b
    | .constraint, .intCast .., b => nomatch b
    | .constraint, .intSExt .., b => nomatch b
    | .constraint, .intConst .., b => nomatch b
    | .constraint, .assertIntEq .., b => nomatch b
  enumBlock := fun
    | .constraint, .hint _ _ => inferInstanceAs (Enum Unit)
    | .constraint, .assertR1C => inferInstanceAs (Enum Empty)
    | .constraint, .rangeCheck _ => inferInstanceAs (Enum Empty)
    | .constraint, .assertSpread _ => inferInstanceAs (Enum Empty)
    | .constraint, .intOp .. => inferInstanceAs (Enum Empty)
    | .constraint, .intOpC .. => inferInstanceAs (Enum Empty)
    | .constraint, .intCast .. => inferInstanceAs (Enum Empty)
    | .constraint, .intSExt .. => inferInstanceAs (Enum Empty)
    | .constraint, .intConst .. => inferInstanceAs (Enum Empty)
    | .constraint, .assertIntEq .. => inferInstanceAs (Enum Empty)

/-! ## Printing -/

def Base.sexp : Base → Sexp
| .field => .atom "field"
| .wire => .atom "wire"
| .wint n => .list [.atom "wint", .atom (toString n)]

/-- An operation's name and widths. -/
def opList (name : String) (ns : List Nat) : Sexp :=
  .list (.atom name :: ns.map fun n => .atom (toString n))

instance : Language.Print language where
  baseSexp := Base.sexp
  primSexp
    | .fAdd => .atom "fAdd"
    | .fSub => .atom "fSub"
    | .fMul => .atom "fMul"
    | .fDiv => .atom "fDiv"
    | .fNeg => .atom "fNeg"
    | .fInv => .atom "fInv"
    | .fEq => .atom "fEq"
    | .fLit n => .list [.atom "fLit", .atom (toString n)]
    | .wAdd => .atom "wAdd"
    | .wSub => .atom "wSub"
    | .wNeg => .atom "wNeg"
    | .wScale => .atom "wScale"
    | .wOne => .atom "wOne"
  ctxName
    | .constraint => "constraint"
    | .hint => "hint"
  opSexp := fun
    | .constraint, .assertR1C => .atom "assertR1C"
    | .constraint, .rangeCheck n => .list [.atom "rangeCheck", .atom (toString n)]
    | .constraint, .assertSpread n => .list [.atom "assertSpread", .atom (toString n)]
    | .constraint, .hint n m => .list [.atom "hint", .atom (toString n), .atom (toString m)]
    | .constraint, .intOp op n => opList op.name [n]
    | .constraint, .intOpC op n => .list [.atom op.name, .atom (toString n), .atom "pure"]
    | .constraint, .intCast n m => opList "bvCast" [n, m]
    | .constraint, .intSExt n m => opList "bvSExt" [n, m]
    | .constraint, .intConst n => opList "toWitness" [n]
    | .constraint, .assertIntEq n => opList "assertEq" [n]
  blockName := fun
    | .constraint, .hint _ _, _ => "body"
    | .constraint, .assertR1C, b => nomatch b
    | .constraint, .rangeCheck _, b => nomatch b
    | .constraint, .assertSpread _, b => nomatch b
    | .constraint, .intOp .., b => nomatch b
    | .constraint, .intOpC .., b => nomatch b
    | .constraint, .intCast .., b => nomatch b
    | .constraint, .intSExt .., b => nomatch b
    | .constraint, .intConst .., b => nomatch b
    | .constraint, .assertIntEq .., b => nomatch b

/-! ## Model -/

section Model

variable (P : Nat) [ctx : Context P]

abbrev Base.denote : Base → Type
| .field => ZMod P
| .wire => ctx.W
| .wint n => ctx.WI n

/-- The model over `ZMod P` and a circuit context. -/
def model : language.Model where
  denote := Base.denote P
  prim := fun p args => match p, args with
    | .fAdd, h![a, b] => some (a + b)
    | .fSub, h![a, b] => some (a - b)
    | .fMul, h![a, b] => some (a * b)
    | .fDiv, h![a, b] => if b = 0 then none else some (a * b⁻¹)
    | .fNeg, h![a] => some (-a)
    | .fInv, h![a] => some a⁻¹
    | .fEq, h![a, b] => some (decide (a = b))
    | .fLit n, h![] => some (n : ZMod P)
    | .wAdd, h![a, b] => some (a + b)
    | .wSub, h![a, b] => some (a - b)
    | .wNeg, h![a] => some (-a)
    | .wScale, h![c, w] => some (c • w)
    | .wOne, h![] => some (1 : ctx.W)

/-- How source types are represented, indexed by their AST type and the
source type. -/
inductive Rep : DataTp → Type → Type
/-- An object type, by itself. -/
| self (t : DataTp) : Rep t ((model P).V t.val)
/-- A certificate, by `()`. -/
| cert (A : Assertion (ZMod P) ctx.W ctx.WI) : Rep .unit (Cert A)
/-- A wire with a certificate about it, by the wire. -/
| certW (Q : ctx.W → Assertion (ZMod P) ctx.W ctx.WI) : Rep (.base .wire) (CertW Q)
/-- A witness integer with a certificate about it, by the integer. -/
| certWI (n : Nat) (Q : ctx.WI n → Assertion (ZMod P) ctx.W ctx.WI) :
    Rep (.base (.wint n)) (CertWI n Q)

/-- The erasure of represented values. By `casesOn`, which reduces on a
constructor whatever its indices. -/
def Rep.erase {t : DataTp} {α : Type} (r : Rep P t α) : α → (model P).V t.val :=
  Rep.casesOn (motive := fun t α _ => α → (model P).V t.val) r
    (fun _ v => v) (fun _ _ => ()) (fun _ w => w.val) (fun _ _ w => w.val)

theorem Rep.erase_injective :
    ∀ {t : DataTp} {α : Type} (r : Rep P t α), Function.Injective (Rep.erase P r)
| _, _, .self _ => fun _ _ h => h
| _, _, .cert A => fun c₁ c₂ _ => Subsingleton.elim (α := Cert A) c₁ c₂
| _, _, .certW _ => fun ⟨_, c₁⟩ ⟨_, c₂⟩ h => by
    cases h
    cases Subsingleton.elim c₁ c₂
    rfl
| _, _, .certWI _ _ => fun ⟨_, c₁⟩ ⟨_, c₂⟩ h => by
    cases h
    cases Subsingleton.elim c₁ c₂
    rfl

/-- How DSL operations are represented: each by its AST operation. -/
inductive OpRep : (γ : Scope) → Circuit.Eff P ctx γ → Type 1
| assertR1C (a b c : ctx.W) :
    OpRep .constraint (Circuit.ConstraintEff.assertR1C a b c : Circuit.Eff P ctx .constraint)
| rangeCheck (n : Nat) (a : ctx.W) :
    OpRep .constraint (Circuit.ConstraintEff.rangeCheck n a : Circuit.Eff P ctx .constraint)
| assertSpread (n : Nat) (a b : ctx.W) :
    OpRep .constraint (Circuit.ConstraintEff.assertSpread n a b : Circuit.Eff P ctx .constraint)
| hint (n m : Nat) (args : Vector ctx.W n) :
    OpRep .constraint (Circuit.ConstraintEff.hint n m args : Circuit.Eff P ctx .constraint)
| intOp (op : IntSemantics.IntOp) (n : Nat) (a b : ctx.WI n) :
    OpRep .constraint (Circuit.ConstraintEff.intOp op n a b : Circuit.Eff P ctx .constraint)
| intOpC (op : IntSemantics.IntOp) (n : Nat) (a : ctx.WI n) (b : BitVec n) :
    OpRep .constraint (Circuit.ConstraintEff.intOpC op n a b : Circuit.Eff P ctx .constraint)
| intCast (n m : Nat) (a : ctx.WI n) :
    OpRep .constraint (Circuit.ConstraintEff.intCast n m a : Circuit.Eff P ctx .constraint)
| intSExt (n m : Nat) (a : ctx.WI n) :
    OpRep .constraint (Circuit.ConstraintEff.intSExt n m a : Circuit.Eff P ctx .constraint)
| intConst (n : Nat) (c : BitVec n) :
    OpRep .constraint (Circuit.ConstraintEff.intConst n c : Circuit.Eff P ctx .constraint)
| assertIntEq (n : Nat) (a b : ctx.WI n) :
    OpRep .constraint (Circuit.ConstraintEff.assertIntEq n a b : Circuit.Eff P ctx .constraint)

/-- The `Circuit` lift, for every prime and circuit context. Arguments are
objects, and so are a hint's inputs and results; certificates are represented
by `()`. -/
def lift : Lift language (model P) where
  SrcOp := Circuit.Eff P ctx
  -- Found at `Scope`, which `language.Ctx` is by unfolding.
  srcSpec := (inferInstance : Eff.Spec (Γ := Scope) (Circuit.Eff P ctx))
  Rep := Rep P
  erase := Rep.erase P
  erase_injective := Rep.erase_injective P
  OpRep := OpRep P
  op
  | .assertR1C .. => .assertR1C
  | .rangeCheck n _ => .rangeCheck n
  | .assertSpread n .. => .assertSpread n
  | .hint n m _ => .hint n m
  | .intOp op n .. => .intOp op n
  | .intOpC op n .. => .intOpC op n
  | .intCast n m _ => .intCast n m
  | .intSExt n m _ => .intSExt n m
  | .intConst n _ => .intConst n
  | .assertIntEq n .. => .assertIntEq n
  input
  | .assertR1C a b c => (a, (b, c))
  | .rangeCheck _ a => a
  | .assertSpread _ a b => (a, b)
  | .hint _ _ args => args
  | .intOp _ _ a b => (a, b)
  | .intOpC _ _ a b => (a, b)
  | .intCast _ _ a => a
  | .intSExt _ _ a => a
  | .intConst _ c => c
  | .assertIntEq _ a b => (a, b)
  block | .hint .., _ => ()
  blockInput | .hint .., _ => .self _
  blockOutput | .hint .., _ => .self _
  output
  | .assertR1C a b c => .cert (R1CSAssertion a b c)
  | .rangeCheck n a => .cert (RangeAssertion n a)
  | .assertSpread n a b => .cert (SpreadAssertion n a b)
  | .hint .. => .self _
  | .intOp op n a b => .certWI n (IntOpAssertion op a b)
  | .intOpC op n a b => .certWI n (IntOpCAssertion op a b)
  | .intCast _ m a => .certWI m (IntCastAssertion a)
  | .intSExt _ m a => .certWI m (IntSExtAssertion a)
  | .intConst n c => .certWI n (IntValueAssertion c)
  | .assertIntEq _ a b => .cert (IntEqAssertion a b)

/-- The simulation spec AST programs are compared to DSL programs by. -/
abbrev simSpec : Free.SimSpec (language.denote (model P)) (Circuit.Eff P ctx) :=
  (lift P).simSpec

end Model

attribute [lift_base lift] Base.field Base.wire Base.wint

/-! ## Templates -/

section
variable {V : language.Tp → Type} {o : language.Tp} {γ : Scope}

/-- Pair the wires, then assert `a * b = c`. -/
def assertR1CAst (a b c : V (.base .wire)) (k : V .unit → Expr language V .constraint o) :
    Expr language V .constraint o :=
  .builtin .pair h![b, c] fun bc =>
  .builtin .pair h![a, bc] fun abc =>
  .op (L := language) (γ := Scope.constraint) ConstraintOp.assertR1C abc (fun b => Empty.elim b) k

/-- Pair the operands of a binary integer operation, then apply it. -/
def intOpAst (op : IntSemantics.IntOp) (n : Nat) (a b : V (.base (.wint n)))
    (k : V (.base (.wint n)) → Expr language V .constraint o) : Expr language V .constraint o :=
  .builtin .pair h![a, b] fun ab =>
  .op (L := language) (γ := Scope.constraint) (ConstraintOp.intOp op n) ab (fun b => Empty.elim b) k

/-- `intOpAst` with a known right operand. -/
def intOpCAst (op : IntSemantics.IntOp) (n : Nat) (a : V (.base (.wint n))) (b : V (.int n))
    (k : V (.base (.wint n)) → Expr language V .constraint o) : Expr language V .constraint o :=
  .builtin .pair h![a, b] fun ab =>
  .op (L := language) (γ := Scope.constraint) (ConstraintOp.intOpC op n) ab (fun b => Empty.elim b) k

/-- Pair two witness integers, then assert them equal. -/
def assertIntEqAst (n : Nat) (a b : V (.base (.wint n)))
    (k : V .unit → Expr language V .constraint o) : Expr language V .constraint o :=
  .builtin .pair h![a, b] fun ab =>
  .op (L := language) (γ := Scope.constraint) (ConstraintOp.assertIntEq n) ab (fun b => Empty.elim b) k

/-- Pair the wires, then assert that `b` is the spread of `a`. -/
def assertSpreadAst (n : Nat) (a b : V (.base .wire)) (k : V .unit → Expr language V .constraint o) :
    Expr language V .constraint o :=
  .builtin .pair h![a, b] fun ab =>
  .op (L := language) (γ := Scope.constraint) (ConstraintOp.assertSpread n) ab (fun b => Empty.elim b) k

end

/-! ## Rules -/

namespace Rules

variable {P : Nat} [ctx : Context P] {h : Heap language (model P)} {o : language.Tp}

/-- `assertR1C`: the continuation receives the `Cert`, erased. -/
@[lift_rule lift] theorem assertR1C {a b c : ctx.W} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V .unit → Expr language (model P).V .constraint o}
    {tk : Cert (R1CSAssertion a b c) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ u (r : Cert (R1CSAssertion a b c)), ExprCert (simSpec P) h (k u) R (tk r)) :
    ExprCert (simSpec P) h (assertR1CAst a b c k) R (Circuit.assertR1C a b c >>= tk) :=
  ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base .wire) (.base .wire)) (r := (b, c)) rfl <|
  ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base .wire) (.prod (.base .wire) (.base .wire))) (r := (a, (b, c)))
    rfl <|
  ExprCert.op (spec := simSpec P) (.mk _ (.assertR1C a b c)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r

/-- A hint: the block is certified for every input, against a source block
returning the same field elements; the continuation at every result. -/
@[lift_rule lift] theorem hint {n m : Nat}
    {args : Vector ctx.W n} {β : Type} {R : (model P).V o → β → Prop}
    {body : (model P).V (.vec n (.base .field)) → Expr language (model P).V .hint (.vec m (.base .field))}
    {src : (model P).V (.vec n (.base .field)) → Hint P (Vector (ZMod P) m)}
    (hb : ∀ xs, ExprCert (simSpec P) h (body xs) Eq (src xs))
    {k : (model P).V (.vec m (.base .wire)) → Expr language (model P).V .constraint o}
    {tk : Vector ctx.W m → Free (Circuit.Eff P ctx) .constraint β}
    (hk : ∀ ws, ExprCert (simSpec P) h (k ws) R (tk ws)) :
    ExprCert (simSpec P) h
      (.op (L := language) (γ := Scope.constraint) (ConstraintOp.hint n m) args
        (fun _ => body) k) R
      (Circuit.hint args src >>= tk) :=
  ExprCert.op (spec := simSpec P) (.mk _ (.hint n m args)) (blocks := fun _ => body)
    (fun _ y => hb y) hk

/-- `rangeCheck`: the continuation receives the checked wire, its `Cert`
erased. -/
@[lift_rule lift] theorem rangeCheck {n : Nat} {a : ctx.W} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V .unit → Expr language (model P).V .constraint o}
    {tk : WUInt P n → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ u (w : WUInt P n), a = w.val → ExprCert (simSpec P) h (k u) R (tk w)) :
    ExprCert (simSpec P) h
      (.op (L := language) (γ := Scope.constraint) (ConstraintOp.rangeCheck n) a
        (fun b => Empty.elim b) k) R
      (Circuit.rangeCheck n a >>= tk) := by
  simp only [Circuit.rangeCheck]
  exact ExprCert.op (spec := simSpec P) (.mk _ (.rangeCheck n a)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t)
    fun c => hk _ ⟨a, c⟩ rfl

/-- `assertSpread`: the continuation receives the `Cert`, erased. -/
@[lift_rule lift] theorem assertSpread {n : Nat} {a b : ctx.W} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V .unit → Expr language (model P).V .constraint o}
    {tk : Cert (SpreadAssertion n a b) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ u (r : Cert (SpreadAssertion n a b)), ExprCert (simSpec P) h (k u) R (tk r)) :
    ExprCert (simSpec P) h (assertSpreadAst n a b k) R (Circuit.assertSpread n a b >>= tk) :=
  ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base .wire) (.base .wire)) (r := (a, b)) rfl <|
  ExprCert.op (spec := simSpec P) (.mk _ (.assertSpread n a b)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r

/-- `assertR1C` in tail position: the certificate is the result. -/
@[lift_rule lift] theorem assertR1C_tail {a b c : ctx.W} :
    ExprCert (simSpec P) h (assertR1CAst a b c fun u => .ret u)
      (fun v r => v = (lift P).erase (Rep.cert (P := P) (R1CSAssertion a b c)) r)
      (Circuit.assertR1C a b c) := by
  have := assertR1C (h := h) (a := a) (b := b) (c := c) (o := .unit)
    (R := fun v r => v = (lift P).erase (Rep.cert (P := P) (R1CSAssertion a b c)) r) (tk := pure)
    (k := fun u => .ret u) fun _ _ => .ret rfl
  exact bind_pure (Circuit.assertR1C a b c) ▸ this

/-- `rangeCheck` in tail position: the result is the checked wire. -/
@[lift_rule lift] theorem rangeCheck_tail {n : Nat} {a : ctx.W} :
    ExprCert (simSpec P) h
      (.op (L := language) (γ := Scope.constraint) (ConstraintOp.rangeCheck n) a
        (fun b => Empty.elim b) fun _ => .ret a)
      (fun v w => v = (lift P).erase (Rep.certW (P := P) (RangeAssertion n)) w)
      (Circuit.rangeCheck n a) := by
  have := rangeCheck (h := h) (n := n) (a := a)
    (R := fun v w => v = (lift P).erase (Rep.certW (P := P) (RangeAssertion n)) w) (tk := pure)
    (k := fun _ => .ret a) fun _ _ hw => .ret hw
  exact bind_pure (Circuit.rangeCheck n a) ▸ this

/-- `assertSpread` in tail position: the certificate is the result. -/
@[lift_rule lift] theorem assertSpread_tail {n : Nat} {a b : ctx.W} :
    ExprCert (simSpec P) h (assertSpreadAst n a b fun u => .ret u)
      (fun v r => v = (lift P).erase (Rep.cert (P := P) (SpreadAssertion n a b)) r)
      (Circuit.assertSpread n a b) := by
  have := assertSpread (h := h) (n := n) (a := a) (b := b) (o := .unit)
    (R := fun v r => v = (lift P).erase (Rep.cert (P := P) (SpreadAssertion n a b)) r) (tk := pure)
    (k := fun u => .ret u) fun _ _ => .ret rfl
  exact bind_pure (Circuit.assertSpread n a b) ▸ this


/-! ### Witness integers

Each operation's continuation receives the fresh witness integer, its
certificate erased. -/

@[lift_rule lift] theorem intOp {op : IntSemantics.IntOp} {n : Nat} {a b : ctx.WI n} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V (.base (.wint n)) → Expr language (model P).V .constraint o}
    {tk : CertWI n (IntOpAssertion op a b) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ (v : (model P).V (.base (.wint n))) (r : CertWI n (IntOpAssertion op a b)), v = r.val → ExprCert (simSpec P) h (k v) R (tk r)) :
    ExprCert (simSpec P) h (intOpAst op n a b k) R (Circuit.intOp op a b >>= tk) :=
  ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base (.wint n)) (.base (.wint n))) (r := (a, b)) rfl <|
  ExprCert.op (spec := simSpec P) (.mk _ (.intOp op n a b)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem intOp_tail {op : IntSemantics.IntOp} {n : Nat} {a b : ctx.WI n} :
    ExprCert (simSpec P) h (intOpAst op n a b fun v => .ret v)
      (fun v r => v = (lift P).erase (Rep.certWI (P := P) n (IntOpAssertion op a b)) r)
      (Circuit.intOp op a b) := by
  have := intOp (h := h) (o := .base (.wint n))
    (R := fun v r => v = (lift P).erase (Rep.certWI (P := P) n (IntOpAssertion op a b)) r) (tk := pure)
    (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.intOp op a b) ▸ this

@[lift_rule lift] theorem intOpC {op : IntSemantics.IntOp} {n : Nat} {a : ctx.WI n} {b : BitVec n} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V (.base (.wint n)) → Expr language (model P).V .constraint o}
    {tk : CertWI n (IntOpCAssertion op a b) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ (v : (model P).V (.base (.wint n))) (r : CertWI n (IntOpCAssertion op a b)), v = r.val → ExprCert (simSpec P) h (k v) R (tk r)) :
    ExprCert (simSpec P) h (intOpCAst op n a b k) R (Circuit.intOpC op a b >>= tk) :=
  ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base (.wint n)) (.int n)) (r := (a, b)) rfl <|
  ExprCert.op (spec := simSpec P) (.mk _ (.intOpC op n a b)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem intOpC_tail {op : IntSemantics.IntOp} {n : Nat} {a : ctx.WI n} {b : BitVec n} :
    ExprCert (simSpec P) h (intOpCAst op n a b fun v => .ret v)
      (fun v r => v = (lift P).erase (Rep.certWI (P := P) n (IntOpCAssertion op a b)) r)
      (Circuit.intOpC op a b) := by
  have := intOpC (h := h) (o := .base (.wint n))
    (R := fun v r => v = (lift P).erase (Rep.certWI (P := P) n (IntOpCAssertion op a b)) r) (tk := pure)
    (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.intOpC op a b) ▸ this

@[lift_rule lift] theorem intCast {n m : Nat} {a : ctx.WI n} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V (.base (.wint m)) → Expr language (model P).V .constraint o}
    {tk : CertWI m (IntCastAssertion a) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ (v : (model P).V (.base (.wint m))) (r : CertWI m (IntCastAssertion a)), v = r.val → ExprCert (simSpec P) h (k v) R (tk r)) :
    ExprCert (simSpec P) h (.op (L := language) (γ := Scope.constraint) (ConstraintOp.intCast n m) a (fun b => Empty.elim b) k) R (Circuit.intCast m a >>= tk) :=
  ExprCert.op (spec := simSpec P) (.mk _ (.intCast n m a)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem intCast_tail {n m : Nat} {a : ctx.WI n} :
    ExprCert (simSpec P) h (.op (L := language) (γ := Scope.constraint) (ConstraintOp.intCast n m) a (fun b => Empty.elim b) fun v => .ret v)
      (fun v r => v = (lift P).erase (Rep.certWI (P := P) m (IntCastAssertion a)) r)
      (Circuit.intCast m a) := by
  have := intCast (h := h) (o := .base (.wint m))
    (R := fun v r => v = (lift P).erase (Rep.certWI (P := P) m (IntCastAssertion a)) r) (tk := pure)
    (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.intCast m a) ▸ this

@[lift_rule lift] theorem intSExt {n m : Nat} {a : ctx.WI n} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V (.base (.wint m)) → Expr language (model P).V .constraint o}
    {tk : CertWI m (IntSExtAssertion a) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ (v : (model P).V (.base (.wint m))) (r : CertWI m (IntSExtAssertion a)), v = r.val → ExprCert (simSpec P) h (k v) R (tk r)) :
    ExprCert (simSpec P) h (.op (L := language) (γ := Scope.constraint) (ConstraintOp.intSExt n m) a (fun b => Empty.elim b) k) R (Circuit.intSExt m a >>= tk) :=
  ExprCert.op (spec := simSpec P) (.mk _ (.intSExt n m a)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem intSExt_tail {n m : Nat} {a : ctx.WI n} :
    ExprCert (simSpec P) h (.op (L := language) (γ := Scope.constraint) (ConstraintOp.intSExt n m) a (fun b => Empty.elim b) fun v => .ret v)
      (fun v r => v = (lift P).erase (Rep.certWI (P := P) m (IntSExtAssertion a)) r)
      (Circuit.intSExt m a) := by
  have := intSExt (h := h) (o := .base (.wint m))
    (R := fun v r => v = (lift P).erase (Rep.certWI (P := P) m (IntSExtAssertion a)) r) (tk := pure)
    (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.intSExt m a) ▸ this

@[lift_rule lift] theorem intConst {n : Nat} {c : BitVec n} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V (.base (.wint n)) → Expr language (model P).V .constraint o}
    {tk : CertWI n (IntValueAssertion (P := P) c) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ (v : (model P).V (.base (.wint n))) (r : CertWI n (IntValueAssertion (P := P) c)), v = r.val → ExprCert (simSpec P) h (k v) R (tk r)) :
    ExprCert (simSpec P) h (.op (L := language) (γ := Scope.constraint) (ConstraintOp.intConst n) c (fun b => Empty.elim b) k) R (Circuit.intConst c >>= tk) :=
  ExprCert.op (spec := simSpec P) (.mk _ (.intConst n c)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r rfl

@[lift_rule lift] theorem intConst_tail {n : Nat} {c : BitVec n} :
    ExprCert (simSpec P) h (.op (L := language) (γ := Scope.constraint) (ConstraintOp.intConst n) c (fun b => Empty.elim b) fun v => .ret v)
      (fun v r => v = (lift P).erase (Rep.certWI (P := P) n (IntValueAssertion (P := P) c)) r)
      (Circuit.intConst c) := by
  have := intConst (h := h) (o := .base (.wint n))
    (R := fun v r => v = (lift P).erase (Rep.certWI (P := P) n (IntValueAssertion (P := P) c)) r) (tk := pure)
    (k := fun v => .ret v) fun _ _ hv => .ret hv
  exact bind_pure (Circuit.intConst (P := P) c) ▸ this

@[lift_rule lift] theorem assertIntEq {n : Nat} {a b : ctx.WI n} {α : Type}
    {R : (model P).V o → α → Prop}
    {k : (model P).V .unit → Expr language (model P).V .constraint o}
    {tk : Cert (IntEqAssertion a b) → Free (Circuit.Eff P ctx) .constraint α}
    (hk : ∀ u (r : Cert (IntEqAssertion a b)), ExprCert (simSpec P) h (k u) R (tk r)) :
    ExprCert (simSpec P) h (assertIntEqAst n a b k) R (Circuit.assertIntEq a b >>= tk) :=
  ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint)
    (b := @Builtin.pair language (.base (.wint n)) (.base (.wint n))) (r := (a, b)) rfl <|
  ExprCert.op (spec := simSpec P) (.mk _ (.assertIntEq n a b)) (blocks := fun b => Empty.elim b)
    (fun t => nomatch t) fun r => hk _ r

@[lift_rule lift] theorem assertIntEq_tail {n : Nat} {a b : ctx.WI n} :
    ExprCert (simSpec P) h (assertIntEqAst n a b fun u => .ret u)
      (fun v r => v = (lift P).erase (Rep.cert (P := P) (IntEqAssertion a b)) r)
      (Circuit.assertIntEq a b) := by
  have := assertIntEq (h := h) (a := a) (b := b) (o := .unit)
    (R := fun v r => v = (lift P).erase (Rep.cert (P := P) (IntEqAssertion a b)) r) (tk := pure)
    (k := fun u => .ret u) fun _ _ => .ret rfl
  exact bind_pure (Circuit.assertIntEq a b) ▸ this

/-! ### Primitives -/

section Prims

variable {γ : Scope} {α : Type} {R : (model P).V o → α → Prop}

/-- Primitives: the continuation is certified at the result, so the source's
facts about it carry over.

As in every rule, the AST's binders (here the continuation's) are typed as
values of object types, `(model P).V t`: the AST is read off the conclusion,
and must not mention the model's parameters. -/
@[lift_rule lift] theorem fAdd {a b : ZMod P}
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (a + b)) R (tk (a + b))) :
    ExprCert (simSpec P) h (.builtin (.prim .fAdd) h![a, b] k) R (tk (a + b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fSub {a b : ZMod P}
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (a - b)) R (tk (a - b))) :
    ExprCert (simSpec P) h (.builtin (.prim .fSub) h![a, b] k) R (tk (a - b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fMul {a b : ZMod P}
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (a * b)) R (tk (a * b))) :
    ExprCert (simSpec P) h (.builtin (.prim .fMul) h![a, b] k) R (tk (a * b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fNeg {a : ZMod P}
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (-a)) R (tk (-a))) :
    ExprCert (simSpec P) h (.builtin (.prim .fNeg) h![a] k) R (tk (-a)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fInv {a : ZMod P}
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (a⁻¹ : ZMod P)) R (tk (a⁻¹ : ZMod P))) :
    ExprCert (simSpec P) h (.builtin (.prim .fInv) h![a] k) R (tk (a⁻¹ : ZMod P)) :=
  ExprCert.builtin rfl hk

/-- Division by a nonzero element, as the source writes it (`Circuit.fdiv`). -/
@[lift_rule lift] theorem fDiv {a b : ZMod P} {hb : b ≠ 0}
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (Circuit.fdiv a b hb)) R (tk (Circuit.fdiv a b hb))) :
    ExprCert (simSpec P) h (.builtin (.prim .fDiv) h![a, b] k) R (tk (Circuit.fdiv a b hb)) :=
  ExprCert.builtin (by
    show (if b = 0 then none else some (a * b⁻¹)) = some (a * b⁻¹)
    simp [hb]) hk

/-- Field numerals. `0` and `1` are not casts of naturals when `P` is a
variable, so they have rules of their own. -/
@[lift_rule lift] theorem fLit {n : Nat} [n.AtLeastTwo]
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (OfNat.ofNat n : ZMod P)) R (tk (OfNat.ofNat n : ZMod P))) :
    ExprCert (simSpec P) h (.builtin (.prim (.fLit n)) h![] k) R (tk (OfNat.ofNat n : ZMod P)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem fZero
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (0 : ZMod P)) R (tk (0 : ZMod P))) :
    ExprCert (simSpec P) h (.builtin (.prim (.fLit 0)) h![] k) R (tk (0 : ZMod P)) :=
  ExprCert.builtin (by simp only [Builtin.denote, model, Nat.cast_zero]) hk

@[lift_rule lift] theorem fOne
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (1 : ZMod P)) R (tk (1 : ZMod P))) :
    ExprCert (simSpec P) h (.builtin (.prim (.fLit 1)) h![] k) R (tk (1 : ZMod P)) :=
  ExprCert.builtin (by simp only [Builtin.denote, model, Nat.cast_one]) hk

/-- Casts of natural numbers, as `1` elaborates in `1 - x`. -/
@[lift_rule lift] theorem fNatCast {n : Nat}
    {k : (model P).V (.base .field) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .field) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (n : ZMod P)) R (tk (n : ZMod P))) :
    ExprCert (simSpec P) h (.builtin (.prim (.fLit n)) h![] k) R (tk (n : ZMod P)) :=
  ExprCert.builtin rfl hk

/-- Equality of field elements. -/
@[lift_rule lift] theorem fEq {a b : ZMod P}
    {k : (model P).V .bool → Expr language (model P).V γ o}
    {tk : Bool → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (decide (a = b))) R (tk (decide (a = b)))) :
    ExprCert (simSpec P) h (.builtin (.prim .fEq) h![a, b] k) R (tk (decide (a = b))) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem wAdd {a b : ctx.W}
    {k : (model P).V (.base .wire) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .wire) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (a + b)) R (tk (a + b))) :
    ExprCert (simSpec P) h (.builtin (.prim .wAdd) h![a, b] k) R (tk (a + b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem wSub {a b : ctx.W}
    {k : (model P).V (.base .wire) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .wire) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (a - b)) R (tk (a - b))) :
    ExprCert (simSpec P) h (.builtin (.prim .wSub) h![a, b] k) R (tk (a - b)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem wNeg {a : ctx.W}
    {k : (model P).V (.base .wire) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .wire) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (-a)) R (tk (-a))) :
    ExprCert (simSpec P) h (.builtin (.prim .wNeg) h![a] k) R (tk (-a)) :=
  ExprCert.builtin rfl hk

/-- The constant wire. -/
@[lift_rule lift] theorem wOne
    {k : (model P).V (.base .wire) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .wire) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (1 : ctx.W)) R (tk (1 : ctx.W))) :
    ExprCert (simSpec P) h (.builtin (.prim .wOne) h![] k) R (tk (1 : ctx.W)) :=
  ExprCert.builtin rfl hk

@[lift_rule lift] theorem wScale {c : ZMod P} {w : ctx.W}
    {k : (model P).V (.base .wire) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .wire) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (c • w)) R (tk (c • w))) :
    ExprCert (simSpec P) h (.builtin (.prim .wScale) h![c, w] k) R (tk (c • w)) :=
  ExprCert.builtin rfl hk

/-- Scaling by a natural number: `n • w` is `(n : ZMod P) • w`, with the
field element as a literal. -/
@[lift_rule lift] theorem wNSMul {n : Nat} {w : ctx.W}
    {k : (model P).V (.base .wire) → Expr language (model P).V γ o}
    {tk : (model P).V (.base .wire) → Free (Circuit.Eff P ctx) γ α}
    (hk : ExprCert (simSpec P) h (k (n • w)) R (tk (n • w))) :
    ExprCert (simSpec P) h
      (.builtin (.prim (.fLit n)) h![] fun c => .builtin (.prim .wScale) h![c, w] k)
      R (tk (n • w)) :=
  ExprCert.builtin rfl (ExprCert.builtin (by
    show some ((n : ZMod P) • w) = some (n • w)
    rw [Nat.cast_smul_eq_nsmul]) hk)

end Prims

end Rules

/-- A lifted program as handed to mavros: join points eliminated (`Program.joinPoints`), then
printed. A branch followed by more code prints as the branch and then the code, not as a local
function called at the end of each arm. -/
def emit {γ i o} (p : ∀ {V : language.Tp → Type}, Program language γ i o V) : String :=
  (Program.joinPoints p).pretty

end Freiwire.Circuit.Lift
