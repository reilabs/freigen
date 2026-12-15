module

public import Freigen.Eff
public import Freigen.Free.Basic
public import Freigen.CompM.Basic
public import Freigen.CompM.Implements
public import Freigen.Wheels
public import Freigen.IntSemantics
public import Freigen.Enum
public import Std.Data.ExtHashMap.Lemmas

@[expose] public section

namespace Freigen.Ast

/-- Object-language types, over a language's base types `B`. Integers are
`n`-bit patterns with no sign (`BitVec n`), which the operations read as they
say. -/
inductive Tp (B : Type)
| base (b : B)
| int (n : Nat)
| bool
| array (tp : Tp B)
/-- Vectors of a fixed length. -/
| vec (n : Nat) (tp : Tp B)
| unit
| prod (fst : Tp B) (snd : Tp B)
/-- Tagged unions: a value of one of the types, with its index. -/
| sum (ts : List (Tp B))
| fn (inp : Tp B) (out : Tp B)

mutual
def Tp.beq {B : Type} [DecidableEq B] : Tp B → Tp B → Bool
| .base a, .base b => a = b
| .int n, .int m => n = m
| .bool, .bool | .unit, .unit => true
| .array a, .array b => a.beq b
| .vec n a, .vec m b => n = m && a.beq b
| .prod a₁ a₂, .prod b₁ b₂ | .fn a₁ a₂, .fn b₁ b₂ => a₁.beq b₁ && a₂.beq b₂
| .sum as, .sum bs => Tp.beqList as bs
| _, _ => false

def Tp.beqList {B : Type} [DecidableEq B] : List (Tp B) → List (Tp B) → Bool
| [], [] => true
| a :: as, b :: bs => a.beq b && Tp.beqList as bs
| _, _ => false
end

theorem Tp.beq_iff {B : Type} [DecidableEq B] (x y : Tp B) : x.beq y = true ↔ x = y := by
  induction x using Tp.rec (motive_2 := fun xs => ∀ ys, Tp.beqList (B := B) xs ys = true ↔ xs = ys)
    generalizing y with
  | nil | cons => rename_i ys; cases ys <;> simp_all [Tp.beqList]
  | _ => cases y <;> simp_all [Tp.beq]

instance {B : Type} [DecidableEq B] : DecidableEq (Tp B) :=
  fun a b => decidable_of_iff _ (Tp.beq_iff a b)

@[reducible] def FnRef : Type := Nat

mutual
/-- Denotation of types, given a denotation `D` of the base types. -/
abbrev Tp.denote {B : Type} (D : B → Type) : Tp B → Type
| .base b => D b
| .int n => BitVec n
| .bool => Bool
| .array tp => Array (Tp.denote D tp)
| .vec n tp => Vector (Tp.denote D tp) n
| .unit => Unit
| .prod l r => Tp.denote D l × Tp.denote D r
| .sum ts => Σ i : Fin ts.length, Tp.denoteAt D ts i
| .fn _ _ => FnRef

/-- Denotation of a sum's `i`-th component. It is `Tp.denote D ts[i]`, but
recursing on the list keeps `Tp.denote` structural, so that it computes. -/
abbrev Tp.denoteAt {B : Type} (D : B → Type) : (ts : List (Tp B)) → Fin ts.length → Type
| t :: _, ⟨0, _⟩ => Tp.denote D t
| _ :: ts, ⟨i + 1, h⟩ => Tp.denoteAt D ts ⟨i, Nat.lt_of_succ_lt_succ h⟩
end

theorem Tp.denoteAt_eq {B : Type} {D : B → Type} :
    {ts : List (Tp B)} → {i : Fin ts.length} → Tp.denoteAt D ts i = Tp.denote D ts[i]
| _ :: _, ⟨0, _⟩ => rfl
| _ :: ts, ⟨i + 1, h⟩ => @Tp.denoteAt_eq _ _ ts ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The `i`-th injection into a sum. -/
def Tp.inj {B : Type} {D : B → Type} (ts : List (Tp B)) (i : Fin ts.length)
    (v : Tp.denote D ts[i]) : Tp.denote D (.sum ts) :=
  ⟨i, Tp.denoteAt_eq ▸ v⟩

/-- Literal values: core values only, since base types have no syntactic
values (their literals are primitives). -/
abbrev Tp.Lit {B : Type} (tp : Tp B) : Type := Tp.denote (fun _ => Empty) tp

mutual
/-- A literal, as a value of any denotation. -/
@[reducible] def Tp.embed {B : Type} {D : B → Type} : (tp : Tp B) → tp.Lit → Tp.denote D tp
| .base _, v => nomatch v
| .int _, v => v
| .bool, v => v
| .array tp, v => v.map (Tp.embed tp)
| .vec _ tp, v => v.map (Tp.embed tp)
| .unit, v => v
| .prod a b, v => (Tp.embed a v.1, Tp.embed b v.2)
| .sum ts, ⟨i, v⟩ => ⟨i, Tp.embedAt ts i v⟩
| .fn _ _, v => v

@[reducible] def Tp.embedAt {B : Type} {D : B → Type} :
    (ts : List (Tp B)) → (i : Fin ts.length) → Tp.denoteAt (fun _ => Empty) ts i →
      Tp.denoteAt D ts i
| t :: _, ⟨0, _⟩, v => Tp.embed t v
| _ :: ts, ⟨i + 1, h⟩, v => Tp.embedAt ts ⟨i, Nat.lt_of_succ_lt_succ h⟩ v
end

/-- Types without functions anywhere in them. -/
inductive Tp.FnFree {B : Type} : Tp B → Prop
| base {b} : FnFree (.base b)
| int {n} : FnFree (.int n)
| bool : FnFree .bool
| unit : FnFree .unit
| array {tp} : FnFree tp → FnFree (.array tp)
| vec {n tp} : FnFree tp → FnFree (.vec n tp)
| prod {fst snd} : FnFree fst → FnFree snd → FnFree (.prod fst snd)
| sum {tps} : (∀ tp ∈ tps, FnFree tp) → FnFree (.sum tps)

/-- Data types: types without functions. Functions are closures, referred to
by heap references, which are the evaluator's own: only data crosses effect
boundaries, primitives and program entry points. -/
abbrev DataTp (B : Type) := {tp : Tp B // tp.FnFree}

section
variable {B : Type}
abbrev DataTp.base (b : B) : DataTp B := ⟨.base b, .base⟩
abbrev DataTp.int (n : Nat) : DataTp B := ⟨.int n, .int⟩
abbrev DataTp.bool : DataTp B := ⟨.bool, .bool⟩
abbrev DataTp.unit : DataTp B := ⟨.unit, .unit⟩
abbrev DataTp.array (tp : DataTp B) : DataTp B :=
  ⟨.array tp.val, .array tp.property⟩
abbrev DataTp.vec (n : Nat) (tp : DataTp B) : DataTp B :=
  ⟨.vec n tp.val, .vec tp.property⟩
abbrev DataTp.prod (fst snd : DataTp B) : DataTp B :=
  ⟨.prod fst.val snd.val, .prod fst.property snd.property⟩
abbrev DataTp.sum (ts : List (DataTp B)) : DataTp B :=
  ⟨.sum (ts.map Subtype.val), .sum fun _ h => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact t.property⟩
end

/-- A language: the vocabulary of ASTs. Its contexts, base types, primitives,
and operations with the type at each of their positions, all syntactic. Their
meaning is given by a `Model`. Contexts and operations are small (`Type`): the
evaluator's heap stores contexts and syntax, and its results must be values.
A source DSL is related to it by a `Lift`. -/
structure Language where
  Ctx : Type
  [decidableEqCtx : DecidableEq Ctx]
  Base : Type
  [decidableEqBase : DecidableEq Base]
  /-- Primitives, over data. -/
  Prim : List (DataTp Base) → DataTp Base → Type
  Op : Ctx → Type
  input : (γ : Ctx) → Op γ → DataTp Base
  output : (γ : Ctx) → Op γ → DataTp Base
  Block : (γ : Ctx) → Op γ → Type
  blockCtx : (γ : Ctx) → (e : Op γ) → Block γ e → Ctx
  blockInputs : (γ : Ctx) → (e : Op γ) → Block γ e → DataTp Base
  blockOutputs : (γ : Ctx) → (e : Op γ) → Block γ e → DataTp Base
  /-- Each operation has finitely many blocks, since compiling it compiles
  each of them, in this order. -/
  [enumBlock : ∀ γ e, Enum (Block γ e)]

attribute [instance] Language.decidableEqCtx Language.decidableEqBase Language.enumBlock

abbrev Language.Tp (L : Language) : Type := Ast.Tp L.Base
abbrev Language.DataTp (L : Language) : Type := Ast.DataTp L.Base

/-- The meaning of a language's base types, primitives and operation results.
Models may depend on parameters (a field, a circuit context); the syntax does
not. -/
structure Language.Model (L : Language) where
  denote : L.Base → Type
  prim : {inp : List L.DataTp} → {out : L.DataTp} → L.Prim inp out →
    HList (Tp.denote denote) (inp.map Subtype.val) → Option (Tp.denote denote out.val)

/-- Values of a type in a model: the evaluator's variables. -/
abbrev Language.Model.V {L : Language} (M : L.Model) : L.Tp → Type :=
  Tp.denote M.denote

/-- The language's operations as effects under a model, with their inputs. -/
def Language.denote (L : Language) (M : L.Model) : L.Ctx → Type :=
  fun γ => Σ e : L.Op γ, M.V (L.input γ e).val

instance Language.denoteSpec (L : Language) (M : L.Model) : Eff.Spec (L.denote M) where
  output := fun γ ⟨e, _⟩ => M.V (L.output γ e).val
  blockTag := fun γ ⟨e, _⟩ => L.Block γ e
  blockCtx := fun γ ⟨e, _⟩ => L.blockCtx γ e
  blockInputs := fun γ ⟨e, _⟩ b => M.V (L.blockInputs γ e b).val
  blockOutputs := fun γ ⟨e, _⟩ b => M.V (L.blockOutputs γ e b).val

/-- The evaluator's effects: failure, silent steps, then the language's operations. -/
abbrev EvalEff (L : Language) (M : L.Model) : L.Ctx → Type :=
  Eff.Fail ⊕ₑ Eff.Tau ⊕ₑ L.denote M

abbrev EvalM (L : Language) (M : L.Model) (γ : L.Ctx) (α : Type) :=
  CompM (EvalEff L M) γ α

/-- Lean's binary `BitVec` operations, which are total: arithmetic wraps,
division by zero gives `0` and remainder by zero the dividend, and shifts by
any amount give `0` (or the sign) past the width. -/
inductive BvOp
| add | sub | mul | udiv | umod | sdiv | srem | smod | shl | ushr | sshr
deriving DecidableEq

@[reducible] def BvOp.denote {n : Nat} : BvOp → BitVec n → BitVec n → BitVec n
| .add, x, y => x + y
| .sub, x, y => x - y
| .mul, x, y => x * y
| .udiv, x, y => x / y
| .umod, x, y => x % y
| .sdiv, x, y => x.sdiv y
| .srem, x, y => x.srem y
| .smod, x, y => x.smod y
| .shl, x, y => x <<< y
| .ushr, x, y => x >>> y
| .sshr, x, y => x.sshiftRight' y

open IntSemantics in
/-- Primitive operations. Data construction and projection are builtins too,
so the AST has a single node (and a single certificate rule) for all of them.
`prim` embeds the language's own primitives.

Integers have Lean's total operations (`bv`, `bneg`, `ule`, `sle`) and the
checked ones of `Freigen.IntSemantics` (`arith`), which fail where they
reject. Comparisons, casts and the complement are shared: Lean's and the
checked ones agree. -/
inductive Builtin (L : Language) : List L.Tp → L.Tp → Type
/-- Lean's operation `op` at width `n`. -/
| bv (op : BvOp) (n : Nat) : Builtin L [.int n, .int n] (.int n)
/-- Lean's negation at width `n`. -/
| bneg (n : Nat) : Builtin L [.int n] (.int n)
/-- Lean's `≤` at width `n`, unsigned and signed. -/
| ule (n : Nat) : Builtin L [.int n, .int n] .bool
| sle (n : Nat) : Builtin L [.int n, .int n] .bool

/-- A checked binary operation, at width `n`. -/
| arith (op : IntOp) (n : Nat) : Builtin L [.int n, .int n] (.int n)
/-- A comparison, at width `n`. -/
| cmp (op : CmpOp) (n : Nat) : Builtin L [.int n, .int n] .bool
/-- The low `m` bits, zero-extended if `m` is wider. -/
| cast (n m : Nat) : Builtin L [.int n] (.int m)
/-- The low `m` bits, sign-extended if `m` is wider. -/
| sext (n m : Nat) : Builtin L [.int n] (.int m)
/-- Bitwise complement. -/
| bnot (n : Nat) : Builtin L [.int n] (.int n)

| not : Builtin L [.bool] .bool
| and : Builtin L [.bool, .bool] .bool
| or : Builtin L [.bool, .bool] .bool
| bEq : Builtin L [.bool, .bool] .bool

| pair {a b} : Builtin L [a, b] (.prod a b)
| fst {a b} : Builtin L [.prod a b] a
| snd {a b} : Builtin L [.prod a b] b

/-- The `i`-th injection into a sum. -/
| inj {ts} (i : Fin ts.length) : Builtin L [ts[i]] (.sum ts)

| arrEmpty {a} : Builtin L [] (.array a)
| arrPush {a} : Builtin L [.array a, a] (.array a)
| arrGet {a} : Builtin L [.array a, .int 32] a
| arrSet {a} : Builtin L [.array a, .int 32, a] (.array a)
| arrLen {a} : Builtin L [.array a] (.int 32)

/-- A vector of its `n` arguments. -/
| vecLit {a} (n : Nat) : Builtin L (List.replicate n a) (.vec n a)
| vecGet {a} (n : Nat) : Builtin L [.vec n a, .int 32] a
| vecSet {a} (n : Nat) : Builtin L [.vec n a, .int 32, a] (.vec n a)

| prim {inp out} : L.Prim inp out → Builtin L (inp.map Subtype.val) out.val

/-- Semantics of builtins in a model. `none` means the evaluator fails
(out-of-bounds array or vector access, a checked operation that rejects
(`IntSemantics.eval`), or a failing primitive). Lean's division and remainder
by zero give `0` and the dividend respectively; array lengths wrap modulo
`2^32`. -/
def Builtin.denote {L : Language} (M : L.Model) {inp : List L.Tp} {out : L.Tp} :
    Builtin L inp out → HList M.V inp → Option (M.V out)
| .bv op _, h![x, y] => some (op.denote x y)
| .bneg _, h![x] => some (-x)
| .ule _, h![x, y] => some (decide (x ≤ y))
| .sle _, h![x, y] => some (x.sle y)
| .arith op _, h![x, y] => (IntSemantics.eval op x y).toOption
| .cmp op _, h![x, y] => some (IntSemantics.cmp op x y)
| .cast _ m, h![x] => some (IntSemantics.cast m x)
| .sext _ m, h![x] => some (IntSemantics.sext m x)
| .bnot _, h![x] => some (~~~x)
| .not, h![x] => some (!x)
| .and, h![x, y] => some (x && y)
| .or, h![x, y] => some (x || y)
| .bEq, h![x, y] => some (decide (x = y))
| .pair, h![x, y] => some (x, y)
| .fst, h![p] => some p.1
| .snd, h![p] => some p.2
| .inj i, h![x] => some (Tp.inj _ i x)
| .arrEmpty, h![] => some #[]
| .arrPush, h![xs, x] => some (xs.push x)
| .arrGet, h![xs, i] => xs[i.toNat]?
| .arrSet, h![xs, i, x] =>
    if h : i.toNat < xs.size then some (xs.set i.toNat x h) else none
| .arrLen, h![xs] => some (BitVec.ofNat 32 xs.size)
| .vecLit n, xs => some ⟨(HList.elems n xs).toArray, by simp [HList.length_elems]⟩
| .vecGet _, h![v, i] => v[i.toNat]?
| .vecSet n, h![v, i, x] => if h : i.toNat < n then some (v.set i.toNat x h) else none
| .prim p, args => M.prim p args

mutual
inductive Expr
    (L : Language) (Var : L.Tp → Type) :
    (γ : L.Ctx) → L.Tp → Type where
| ret {γ tp} : Var tp → Expr L Var γ tp
| lit {γ outK} : (tp : L.DataTp) → (v : tp.val.Lit) →
    (Var tp → Expr L Var γ outK) → Expr L Var γ outK
| builtin {γ inp out outK} :
    (b : Builtin L inp out) → HList Var inp →
    (Var out → Expr L Var γ outK) → Expr L Var γ outK
| lam {γ inp out outK} : (Var inp → Expr L Var γ out) →
    (Var (.fn inp out) → Expr L Var γ outK) → Expr L Var γ outK
| app {γ inp out outK} : (f : Var (.fn inp out)) → (x : Var inp) →
    (Var out → Expr L Var γ outK) → Expr L Var γ outK
| ite {γ out outK} : (c : Var .bool) → (t e : Expr L Var γ out) →
    (Var out → Expr L Var γ outK) → Expr L Var γ outK
/-- Runs the branch of the sum's component on it. -/
| match {γ ts out outK} : (s : Var (.sum ts)) → Branches L Var γ out ts →
    (Var out → Expr L Var γ outK) → Expr L Var γ outK
| loop {γ c outK} :
    (body : Var c → Expr L Var γ (Tp.prod c .bool)) →
    (init : Var c) →
    (Var c → Expr L Var γ outK) → Expr L Var γ outK
| op {γ outK} : (e : L.Op γ) → (inp : Var (L.input γ e)) →
    (blocks :
      (b : L.Block γ e) →
      Var (L.blockInputs γ e b) →
      Expr L Var (L.blockCtx γ e b) (L.blockOutputs γ e b)) →
    (Var (L.output γ e) → Expr L Var γ outK) →
    Expr L Var γ outK

/-- The branches of a match, one per component of the sum, in order. An
`HList` of them, which Lean does not allow as a nested occurrence, since its
element type mentions the constructor's `γ` and `out`. -/
inductive Branches
    (L : Language) (Var : L.Tp → Type) :
    (γ : L.Ctx) → L.Tp → List L.Tp → Type where
| nil {γ out} : Branches L Var γ out []
| cons {γ out t ts} : (Var t → Expr L Var γ out) → Branches L Var γ out ts →
    Branches L Var γ out (t :: ts)
end

/-- The `i`-th branch. -/
def Branches.get {L : Language} {Var : L.Tp → Type} {γ : L.Ctx} {out : L.Tp} :
    {ts : List L.Tp} → Branches L Var γ out ts → (i : Fin ts.length) → Var ts[i] →
      Expr L Var γ out
| _ :: _, .cons b _, ⟨0, _⟩ => b
| _ :: _, .cons _ bs, ⟨i + 1, h⟩ => bs.get ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The branch of a value's component, applied to it. -/
def Branches.select {L : Language} {M : L.Model} {γ : L.Ctx} {out : L.Tp} :
    {ts : List L.Tp} → Branches L M.V γ out ts → M.V (.sum ts) → Expr L M.V γ out
| _ :: _, .cons b _, ⟨⟨0, _⟩, x⟩ => b x
| _ :: _, .cons _ bs, ⟨⟨i + 1, h⟩, x⟩ => bs.select ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, x⟩

inductive Program
    (L : Language)
    (mainCtx : L.Ctx)
    (mainInput mainOutput : L.DataTp)
    (Var : L.Tp → Type) : Type where
| define {γ inp out} :
    (Var (.fn inp out) → Var inp → Expr L Var γ out) →
    (Var (.fn inp out) →
      Program L mainCtx mainInput mainOutput Var) →
    Program L mainCtx mainInput mainOutput Var
| main :
    (Var mainInput.val → Expr L Var mainCtx mainOutput.val) →
    Program L mainCtx mainInput mainOutput Var

structure Heap (L : Language) (M : L.Model) where
  next : Nat
  env :
    Std.ExtHashMap Nat
      (Σ γ : L.Ctx,
        Σ i : L.Tp,
        Σ o : L.Tp,
          M.V i → Expr L M.V γ o)
  env_supp : ∀ id, id < next ↔ env.contains id

instance {L : Language} {M : L.Model} : LE (Heap L M) where
  le s₁ s₂ := s₁.next ≤ s₂.next ∧ ∀ id, id < s₁.next → s₁.env.get? id = s₂.env.get? id

instance {L : Language} {M : L.Model} : Std.IsPartialOrder (Heap L M) where
  le_refl _ := ⟨Nat.le_refl _, fun _ _ => rfl⟩
  le_trans _ _ _ h₁ h₂ := by
    simp only [LE.le] at *
    grind
  le_antisymm := by
    rintro a b ⟨_, _⟩ ⟨_, _⟩
    rcases a with ⟨na, sa, _⟩
    rcases b with ⟨nb, sb, _⟩
    simp only at *
    have : na = nb := by grind
    cases this
    have : sa = sb := by grind
    cases this
    rfl

def Heap.empty (L : Language) (M : L.Model) : Heap L M where
  next := 0
  env := default
  env_supp := by simp [default]

def Heap.alloc
    {L : Language} {M : L.Model} {γ : L.Ctx} {i o : L.Tp}
    (s : Heap L M)
    (f :
      M.V (.fn i o) →
      M.V i →
      Expr L M.V γ o) :
    Heap L M × FnRef :=
  let id := s.next
  let s' : Heap L M := {
    next := id + 1
    env := s.env.insert id ⟨γ, i, o, f id⟩
    env_supp := by
      intro i
      cases s
      grind
  }
  (s', id)

def Heap.lookup
    {L : Language} {M : L.Model} {γ : L.Ctx} {i o : L.Tp}
    (s : Heap L M) :
    M.V (.fn i o) →
    Option (M.V i → Expr L M.V γ o) := fun x => do
  let x ← s.env.get? x
  match x with
  | ⟨γ', i', o', body⟩ =>
    if h : γ = γ' ∧ i = i' ∧ o = o' then
      pure $ h.1 ▸ h.2.1 ▸ h.2.2 ▸ body
    else
      none

inductive EvalState (L : Language) (M : L.Model) : L.Ctx × Type → Type 1 where
| done {γ} {R}: R → EvalState L M (γ, R)
| cont {γ} {R} {i : L.Tp}: Heap L M → Expr L M.V γ i →
    (Heap L M → M.V i → EvalState L M (γ, R)) → EvalState L M (γ, R)

-- The index is matched as `(_, _)`: Lean v4.37.0-rc2 fails to generate the
-- match equations when the `(γ, R)` index is left as a variable.
def Expr.denoteCo {L : Language} {M : L.Model} :
    (i : L.Ctx × Type) → EvalState L M i → Eff.Step L.Ctx (EvalEff L M) (EvalState L M) i
| (_, _), .done v => Eff.Step.ret v
| (_, _), .cont s e k => match e with
  | .ret v => Eff.Step.tau (k s v)
  | .lit tp v k' => Eff.Step.tau (EvalState.cont s (k' (tp.val.embed v)) k)
  | .builtin b args k' => match b.denote M args with
    | some r => Eff.Step.tau (EvalState.cont s (k' r) k)
    | none => Eff.Step.fail
  | .lam b k' =>
    let (s', l) := s.alloc (fun _ x => b x)
    Eff.Step.tau (EvalState.cont s' (k' l) k)
  | .app f x k' => match s.lookup f with
    | none => Eff.Step.fail
    | some f => Eff.Step.tau (EvalState.cont s (f x) fun s' r => EvalState.cont s' (k' r) k)
  | .ite c t e k' => Eff.Step.tau (EvalState.cont s (if c then t else e) fun s' r => EvalState.cont s' (k' r) k)
  | .match v bs k' =>
    Eff.Step.tau (EvalState.cont s (bs.select v) fun s' r => EvalState.cont s' (k' r) k)
  | .loop body init k' =>
    -- `true` means "keep going"
    Eff.Step.tau (EvalState.cont s (body init) fun s' r => match r with
      | (next, true) => EvalState.cont s' (Expr.loop body next k') k
      | (next, false) => EvalState.cont s' (k' next) k
    )
  | .op e inp blocks k' =>
    Eff.Step.op (.inr $ .inr ⟨e, inp⟩) (fun tag inp =>
      EvalState.cont s (blocks tag inp) fun _ r => EvalState.done r
    ) fun o => EvalState.cont s (k' o) k

def Expr.denote {L : Language} {M : L.Model} {γ : L.Ctx} {o : L.Tp} (state : Heap L M)
    (expr : Expr L M.V γ o) : EvalM L M γ (Heap L M × M.V o) :=
  CompM.corec denoteCo (EvalState.cont state expr fun s r => EvalState.done (s, r))

def Program.denote' {L : Language} {M : L.Model} {γ} {iT oT}
    (p: Program L γ iT oT M.V) (i: M.V iT.val) :
    EvalM L M γ (Heap L M × M.V oT.val) :=
  go (Heap.empty _ _) p where
  go : Heap L M → Program L γ iT oT M.V →
    EvalM L M γ (Heap L M × M.V oT.val) := fun s => fun
  | .define body k =>
    let (s', f) := s.alloc (fun f x => body f x)
    go s' (k f)
  | .main body => Expr.denote s (body i)

def Program.denote {L : Language} {M : L.Model} {γ} {iT oT}
    (p: Program L γ iT oT M.V) (i: M.V iT.val) : EvalM L M γ (M.V oT.val) :=
  (·.2) <$> Program.denote' p i

/-! ## Lifts -/

/-- How a source DSL is lifted into a language under a model. The source has
its own operations `SrcOp` over the language's contexts: a source program and
its AST run in the same context.

Values: `r : Rep t α` says source values of type `α` are represented by AST
values of type `t`, by `erase r`, which is injective. Operations:
`c : OpRep γ e` says the source operation `e` is represented in its context
`γ` by the AST operation `op c` on `input c`; each block `t` of `e` by block
`block c t` of `op c`. Every value crossing between
them is represented at both its types, so the lift fixes how each is erased.
A lift may take parameters (a prime, a circuit context); lifted programs are
certified for all of them. -/
structure Lift (L : Language) (M : L.Model) where
  SrcOp : L.Ctx → Type u
  [srcSpec : Eff.Spec.{0, u, 0} SrcOp]
  Rep : L.DataTp → Type → Type
  erase : {t : L.DataTp} → {α : Type} → Rep t α → α → M.V t.val
  erase_injective : ∀ {t : L.DataTp} {α : Type} (r : Rep t α), Function.Injective (erase r)
  OpRep : (γ : L.Ctx) → SrcOp γ → Type w
  op : {γ : L.Ctx} → {e : SrcOp γ} → OpRep γ e → L.Op γ
  input : {γ : L.Ctx} → {e : SrcOp γ} → (c : OpRep γ e) → M.V (L.input γ (op c)).val
  block : {γ : L.Ctx} → {e : SrcOp γ} → (c : OpRep γ e) →
    srcSpec.blockTag γ e → L.Block γ (op c)
  blockInput : {γ : L.Ctx} → {e : SrcOp γ} → (c : OpRep γ e) → (t : srcSpec.blockTag γ e) →
    Rep (L.blockInputs γ (op c) (block c t)) (srcSpec.blockInputs γ e t)
  blockOutput : {γ : L.Ctx} → {e : SrcOp γ} → (c : OpRep γ e) → (t : srcSpec.blockTag γ e) →
    Rep (L.blockOutputs γ (op c) (block c t)) (srcSpec.blockOutputs γ e t)
  output : {γ : L.Ctx} → {e : SrcOp γ} → (c : OpRep γ e) →
    Rep (L.output γ (op c)) (srcSpec.output γ e)

attribute [instance] Lift.srcSpec

namespace Lift

variable {L : Language} {M : L.Model}

/-- The pairs of a lift's simulation spec: a source operation with its
representation, in one context. -/
inductive Pair (ℓ : Lift.{u, w} L M) : L.Ctx → L.Ctx → Type (max u w)
| mk {γ : L.Ctx} (e : ℓ.SrcOp γ) (c : ℓ.OpRep γ e) : Pair ℓ γ γ

/-- The simulation spec of a lift: every eraser is the erasure at its
position's representation. -/
def simSpec (ℓ : Lift L M) : Free.SimSpec (L.denote M) ℓ.SrcOp where
  Op := ℓ.Pair
  src | .mk _ c => ⟨ℓ.op c, ℓ.input c⟩
  tgt | .mk e _ => e
  tag | .mk _ c => ℓ.block c
  inp | .mk _ c => fun t => ℓ.erase (ℓ.blockInput c t)
  out | .mk _ c => fun t => ℓ.erase (ℓ.blockOutput c t)
  res | .mk _ c => ℓ.erase (ℓ.output c)
  inp_injective | .mk _ _ => fun _ => ℓ.erase_injective _
  out_injective | .mk _ _ => fun _ => ℓ.erase_injective _
  res_injective | .mk _ _ => ℓ.erase_injective _

/-- The identity lift's representations: AST values only, by themselves. -/
inductive IdRep (L : Language) (M : L.Model) : L.DataTp → Type → Type
| self (t : L.DataTp) : IdRep L M t (M.V t.val)

/-- The identity lift's operation representations: each operation by itself. -/
inductive IdOpRep (L : Language) (M : L.Model) : (γ : L.Ctx) → L.denote M γ → Type
| mk {γ : L.Ctx} (e : L.Op γ) (x : M.V (L.input γ e).val) : IdOpRep L M γ ⟨e, x⟩

/-- The identity lift of a language: the source is over the language's own
operations, each represented by itself, and values by themselves. -/
abbrev id (L : Language) (M : L.Model) : Lift L M where
  SrcOp := L.denote M
  Rep := IdRep L M
  erase | .self _ => fun v => v
  erase_injective | .self _ => fun _ _ h => h
  OpRep := IdOpRep L M
  op | .mk e _ => e
  input | .mk _ x => x
  block | .mk _ _ => fun t => t
  blockInput | .mk _ _ => fun _ => .self _
  blockOutput | .mk _ _ => fun _ => .self _
  output | .mk _ _ => .self _

end Lift

/-- The program is correct against `t` on every input (`CompM.Corr` by the
lift's spec): wherever the source can take it, it terminates, never fails,
and performs the source's operations on the erasures of their arguments, and
its result is the erasure at `r i` of the source's. Where an operation
returns a value that erases no source output (a certificate for a false
assertion), it is unconstrained. The source's result type `α i`, and so its
representation `r i`, may depend on the input. -/
def ProgramCert {L : Language} {M : L.Model} (ℓ : Lift.{u, w} L M)
    {iTp oTp : L.DataTp} {γ : L.Ctx} {α : M.V iTp.val → Type}
    (r : (i : M.V iTp.val) → ℓ.Rep oTp (α i))
    (p : ∀{V}, Program L γ iTp oTp V)
    (t : (i : M.V iTp.val) → Free ℓ.SrcOp γ (α i)) : Prop :=
  ∀ i, CompM.Corr ℓ.simSpec (ℓ.erase (r i)) (p.denote i) (t i)

/-- `ProgramCert` for a source whose argument is not an AST value (a structure):
the program is correct against `t y` on every input `i` related to `y` by
`Ri` (its packing). Inputs that represent no source argument (a packing that
breaks the structure's invariants) are unconstrained. -/
def ProgramCertRel {L : Language} {M : L.Model} (ℓ : Lift.{u, w} L M)
    {iTp oTp : L.DataTp} {γ : L.Ctx} {σ : Type} {α : σ → Type}
    (Ri : M.V iTp.val → σ → Prop) (r : (y : σ) → ℓ.Rep oTp (α y))
    (p : ∀{V}, Program L γ iTp oTp V)
    (t : (y : σ) → Free ℓ.SrcOp γ (α y)) : Prop :=
  ∀ i y, Ri i y → CompM.Corr ℓ.simSpec (ℓ.erase (r y)) (p.denote i) (t y)

end Freigen.Ast
