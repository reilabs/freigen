module

public import Freiwire.Circuit.Context
public import Freigen.Ast.Defs
public import Freigen.Eff
public import Freigen.Free.Basic

@[expose] public section

-- The context is abstract: definitions assume an instance with no parameters.
set_option linter.concreteInstances false

open Freigen

/-!
The portable circuit DSL: effects, pure operations as ordinary notation, and
hints.

The only assertion is `assertEq`. Partial operations are `checked` (an
effect) or `unchecked` (pure, given a certificate). Queries tell the circuit
what the system offers; those whose branches need a fact in their proofs
return its evidence. Hints read witnesses and return values, which become
fresh witnesses.
-/

namespace Freiwire.Circuit

/-! ## Types of the AST language

Defined here because hint outputs are typed by them. -/

/-- AST base types: witnesses of each sort, and field elements (the values
hints compute on). -/
inductive Base
| wit (s : Ty)
| field
deriving DecidableEq

abbrev Base.denote [ctx : Context] : Base → Type
| .wit s => ctx.W s
| .field => ZMod ctx.P

/-- The shapes of hint outputs: witnesses, in products and vectors. -/
inductive Shape
| ty (s : Ty)
| prod (a b : Shape)
| vec (n : Nat) (a : Shape)

/-- The AST type of a shape's witnesses. -/
abbrev Shape.tp : Shape → Ast.DataTp Base
| .ty s => .base (.wit s)
| .prod a b => .prod a.tp b.tp
| .vec n a => .vec n a.tp

/-- The AST type of a shape's values. -/
abbrev Shape.valTp : Shape → Ast.DataTp Base
| .ty (.wi n) => .int n
| .ty .nf => .base .field
| .prod a b => .prod a.valTp b.valTp
| .vec n a => .vec n a.valTp

/-- The certificate a checked operation returns: its precondition held, and
the result is its value. -/
abbrev CheckedAssertion [w : Wires] {as : List Ty} {s : Ty} (o : PartialOp as s)
    (xs : HList w.W as) (r : w.W s) : Assertion :=
  fun ρ => o.pre w.P (ρ.vals' xs) ∧ ρ.val r = o.denote w.P (ρ.vals' xs)

variable [ctx : Context]

abbrev Shape.W (sh : Shape) : Type := Ast.Tp.denote Base.denote sh.tp.val
abbrev Shape.Val (sh : Shape) : Type := Ast.Tp.denote Base.denote sh.valTp.val

/-! ## Evidence -/

/-- The system has a native prime. -/
class Prime : Prop where
  has : ctx.HasPrime

/-- The system's prime is `p`. -/
class PrimeIs (p : Nat) : Prop where
  has : ctx.HasPrime
  eq : ctx.P = p

theorem PrimeIs.prime {p : Nat} (h : PrimeIs p) : Prime := ⟨h.has⟩

/-! ## Effects -/

inductive Scope
| constraint
| hint
deriving DecidableEq

inductive ConstraintEff (ctx : Context) : Type 1 where
| assertEqWI (n : Nat) (a b : ctx.W (.wi n))
| assertEqNF (a b : ctx.W .nf)
| checked {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList ctx.W as)
/-- Fresh witnesses of shape `sh`, computed by the hint's block. -/
| hint (sh : Shape)
| hasPrime
| primeEq (k : Nat) (x : BitVec k)
| primeGt (k : Nat) (x : BitVec k)
| hasBitCommitments

inductive HintEff (ctx : Context) : Type 1 where
| readWI (n : Nat) (a : ctx.W (.wi n))
| readNF (a : ctx.W .nf)
| fail (α : Type) (msg : String)

def Eff (ctx : Context) : Scope → Type 1
| .constraint => ConstraintEff ctx
| .hint => HintEff ctx

instance : Eff.Spec (Γ := Scope) (Eff ctx) where
  output := fun
  | .constraint, .assertEqWI _ a b => Cert fun ρ => ρ.val a = ρ.val b
  | .constraint, .assertEqNF a b => Cert fun ρ => ρ.val a = ρ.val b
  | .constraint, .checked (s := s) o xs => CertW s (CheckedAssertion o xs)
  | .constraint, .hint sh => sh.W
  | .constraint, .hasPrime => Option (PLift ctx.HasPrime)
  | .constraint, .primeEq _ x => Option (PLift (ctx.HasPrime ∧ ctx.P = x.toNat))
  | .constraint, .primeGt _ x => Option (PLift (ctx.HasPrime ∧ x.toNat < ctx.P))
  | .constraint, .hasBitCommitments => Bool
  | .hint, .readWI n _ => BitVec n
  | .hint, .readNF _ => ZMod ctx.P
  | .hint, .fail α _ => α
  blockTag := fun
  | .constraint, .hint _ => PUnit
  | .constraint, .assertEqWI .. => PEmpty
  | .constraint, .assertEqNF .. => PEmpty
  | .constraint, .checked .. => PEmpty
  | .constraint, .hasPrime => PEmpty
  | .constraint, .primeEq .. => PEmpty
  | .constraint, .primeGt .. => PEmpty
  | .constraint, .hasBitCommitments => PEmpty
  | .hint, _ => PEmpty
  blockCtx := fun
  | .constraint, .hint _ => fun _ => .hint
  | .constraint, .assertEqWI .. => nofun
  | .constraint, .assertEqNF .. => nofun
  | .constraint, .checked .. => nofun
  | .constraint, .hasPrime => nofun
  | .constraint, .primeEq .. => nofun
  | .constraint, .primeGt .. => nofun
  | .constraint, .hasBitCommitments => nofun
  | .hint, .readWI .. => nofun
  | .hint, .readNF .. => nofun
  | .hint, .fail .. => nofun
  blockInputs := fun
  | .constraint, .hint _ => fun _ => PUnit
  | .constraint, .assertEqWI .. => nofun
  | .constraint, .assertEqNF .. => nofun
  | .constraint, .checked .. => nofun
  | .constraint, .hasPrime => nofun
  | .constraint, .primeEq .. => nofun
  | .constraint, .primeGt .. => nofun
  | .constraint, .hasBitCommitments => nofun
  | .hint, .readWI .. => nofun
  | .hint, .readNF .. => nofun
  | .hint, .fail .. => nofun
  blockOutputs := fun
  | .constraint, .hint sh => fun _ => sh.Val
  | .constraint, .assertEqWI .. => nofun
  | .constraint, .assertEqNF .. => nofun
  | .constraint, .checked .. => nofun
  | .constraint, .hasPrime => nofun
  | .constraint, .primeEq .. => nofun
  | .constraint, .primeGt .. => nofun
  | .constraint, .hasBitCommitments => nofun
  | .hint, .readWI .. => nofun
  | .hint, .readNF .. => nofun
  | .hint, .fail .. => nofun

end Circuit

def Circuit [ctx : Circuit.Context] : Type → Type 1 :=
  Free (Circuit.Eff ctx) .constraint

def Circuit.Hint [ctx : Circuit.Context] : Type → Type 1 :=
  Free (Circuit.Eff ctx) .hint

namespace Circuit

section
variable [ctx : Context]

instance : Monad Circuit := inferInstanceAs (Monad (Free (Eff ctx) .constraint))
instance : LawfulMonad Circuit := inferInstanceAs (LawfulMonad (Free (Eff ctx) .constraint))
instance : Monad Hint := inferInstanceAs (Monad (Free (Eff ctx) .hint))
instance : LawfulMonad Hint := inferInstanceAs (LawfulMonad (Free (Eff ctx) .hint))

/-! ## Operations -/

/-- Two witness integers are equal. -/
def assertEq {n : Nat} (a b : WI n) : Circuit (Cert fun ρ => ρ.val a = ρ.val b) :=
  Free.op (E := Eff ctx) (γ := .constraint) (.assertEqWI n a b) nofun

/-- Two field elements are equal. -/
def assertEqF [Prime] (a b : NF) : Circuit (Cert fun ρ => ρ.val a = ρ.val b) :=
  Free.op (E := Eff ctx) (γ := .constraint) (.assertEqNF a b) nofun

/-- A partial operation, checked: a fresh witness holding its value, and the
circuit is unsatisfiable where its precondition fails. -/
def checked {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList ctx.W as) :
    Circuit (CertW s (CheckedAssertion o xs)) :=
  Free.op (E := Eff ctx) (γ := .constraint) (.checked o xs) nofun

/-- Values whose fresh witnesses have shape `sh`: bit vectors become witness
integers, field elements native field elements (on a system with a prime),
componentwise in products and vectors. -/
class WitnessOf (V : Type) (sh : outParam Shape) : Prop where
  val_eq : V = sh.Val

instance {n : Nat} : WitnessOf (BitVec n) (.ty (.wi n)) := ⟨rfl⟩
instance [Prime] : WitnessOf (ZMod ctx.P) (.ty .nf) := ⟨rfl⟩
instance {A B : Type} {a b : Shape} [ha : WitnessOf A a] [hb : WitnessOf B b] :
    WitnessOf (A × B) (.prod a b) := ⟨by rw [ha.val_eq, hb.val_eq]⟩
instance {A : Type} {a : Shape} {n : Nat} [ha : WitnessOf A a] :
    WitnessOf (Vector A n) (.vec n a) := ⟨by rw [ha.val_eq]⟩

/-- A hint: fresh witnesses holding the values `body` computes. Nothing
constrains them, except that witness integers are in range: whatever else is
assumed of them must be asserted. -/
def hint {sh : Shape} {V : Type} [w : WitnessOf V sh] (body : Hint V) : Circuit sh.W :=
  Free.op (E := Eff ctx) (γ := .constraint) (.hint sh) fun _ _ => show Hint sh.Val from cast (congrArg Hint w.val_eq) body

/-- The value of a witness integer, in a hint. -/
def read {n : Nat} (a : WI n) : Hint (BitVec n) :=
  Free.op (E := Eff ctx) (γ := .hint) (.readWI n a) nofun

/-- The value of a field element, in a hint. -/
def readF (a : NF) : Hint (ZMod ctx.P) :=
  Free.op (E := Eff ctx) (γ := .hint) (.readNF a) nofun

/-- A hint fails: witness generation stops. -/
def fail {α : Type} (msg : String) : Hint α :=
  Free.op (E := Eff ctx) (γ := .hint) (.fail α msg) nofun

/-! ### Queries -/

/-- Whether the system has a native prime. -/
def hasPrime : Circuit (Option (PLift ctx.HasPrime)) :=
  Free.op (E := Eff ctx) (γ := .constraint) .hasPrime nofun

/-- Whether the system's prime is `x`. -/
def primeEq {k : Nat} (x : BitVec k) : Circuit (Option (PLift (ctx.HasPrime ∧ ctx.P = x.toNat))) :=
  Free.op (E := Eff ctx) (γ := .constraint) (.primeEq k x) nofun

/-- Whether the system's prime is greater than `x`. -/
def primeGt {k : Nat} (x : BitVec k) : Circuit (Option (PLift (ctx.HasPrime ∧ x.toNat < ctx.P))) :=
  Free.op (E := Eff ctx) (γ := .constraint) (.primeGt k x) nofun

/-- Whether the system has cheap bit commitments. -/
def hasBitCommitments : Circuit Bool :=
  Free.op (E := Eff ctx) (γ := .constraint) .hasBitCommitments nofun

end

/-! ## Pure operations as notation -/

section
variable [w : Wires] {n m : Nat}

instance : Add (WI n) := ⟨fun a b => w.apply (.add n) h![a, b]⟩
instance : Sub (WI n) := ⟨fun a b => w.apply (.sub n) h![a, b]⟩
instance : Mul (WI n) := ⟨fun a b => w.apply (.mul n) h![a, b]⟩
instance : Neg (WI n) := ⟨fun a => w.apply (.neg n) h![a]⟩
instance : Div (WI n) := ⟨fun a b => w.apply (.udiv n) h![a, b]⟩
instance : Mod (WI n) := ⟨fun a b => w.apply (.umod n) h![a, b]⟩
instance : AndOp (WI n) := ⟨fun a b => w.apply (.and n) h![a, b]⟩
instance : OrOp (WI n) := ⟨fun a b => w.apply (.or n) h![a, b]⟩
instance : XorOp (WI n) := ⟨fun a b => w.apply (.xor n) h![a, b]⟩
instance : Complement (WI n) := ⟨fun a => w.apply (.not n) h![a]⟩
instance : HShiftLeft (WI n) Nat (WI n) := ⟨fun a k => w.apply (.shl n k) h![a]⟩
instance : HShiftRight (WI n) Nat (WI n) := ⟨fun a k => w.apply (.lshr n k) h![a]⟩
instance : HAppend (WI n) (WI m) (WI (n + m)) := ⟨fun a b => w.apply (.append n m) h![a, b]⟩
/-- A known integer as a witness integer. -/
@[coe] def WI.ofBV (v : BitVec n) : WI n := w.apply (.const n v) h![]
instance : Coe (BitVec n) (WI n) := ⟨WI.ofBV⟩
instance {k : Nat} : OfNat (WI n) k := ⟨w.apply (.const n (BitVec.ofNat n k)) h![]⟩

namespace WI

def rotateRight (a : WI n) (k : Nat) : WI n := w.apply (.rotr n k) h![a]
def extractLsb' (i k : Nat) (a : WI n) : WI k := w.apply (.extract n i k) h![a]
def setWidth (m : Nat) (a : WI n) : WI m := w.apply (.setWidth n m) h![a]
def signExtend (m : Nat) (a : WI n) : WI m := w.apply (.signExtend n m) h![a]
/-- `1` where `a = b`, `0` otherwise. -/
def eqv (a b : WI n) : WI 1 := w.apply (.eq n) h![a, b]
def ult (a b : WI n) : WI 1 := w.apply (.ult n) h![a, b]
def ule (a b : WI n) : WI 1 := w.apply (.ule n) h![a, b]
/-- `a` where `c` is `1`, `b` otherwise. -/
def select (c : WI 1) (a b : WI n) : WI n := w.apply (.select n) h![c, a, b]
def spread (a : WI n) : WI (2 * n) := w.apply (.spread n) h![a]
def evenBits (a : WI (2 * n)) : WI n := w.apply (.evenBits n) h![a]
def oddBits (a : WI (2 * n)) : WI n := w.apply (.oddBits n) h![a]
/-- The value as a field element. -/
def toNF (a : WI n) : NF := w.apply (.toNF n) h![a]

end WI

instance : Add NF := ⟨fun a b => w.apply .nfAdd h![a, b]⟩
instance : Sub NF := ⟨fun a b => w.apply .nfSub h![a, b]⟩
instance : Mul NF := ⟨fun a b => w.apply .nfMul h![a, b]⟩
instance : Neg NF := ⟨fun a => w.apply .nfNeg h![a]⟩
instance : Inv NF := ⟨fun a => w.apply .nfInv h![a]⟩
instance {k : Nat} : OfNat NF k := ⟨w.apply (.constNF k) h![]⟩
instance : NatCast NF := ⟨fun k => w.apply (.constNF k) h![]⟩
/-- A known field element as a native field element. -/
@[coe] def NF.ofVal (x : ZMod w.P) : NF := w.apply (.constNF x.val) h![]
instance : Coe (ZMod w.P) NF := ⟨NF.ofVal⟩

end

section
variable [ctx : Context] {n m : Nat}

namespace WI

/-- `a + b`, given that it does not overflow. -/
def addNoOvf (a b : WI n)
    (h : Cert fun ρ => (PartialOp.addNoOvf n).pre ctx.P (ρ.vals' h![a, b])) : WI n :=
  unchecked (.addNoOvf n) h![a, b] h

/-- `a + b`, given that it fits for every valuation: typically by the operands' widths.
The unchecked addition, with its certificate built from the proof. -/
def addFits (a b : WI n) (h : ∀ ρ : Valuation, (ρ.val a).toNat + (ρ.val b).toNat < 2 ^ n) :
    WI n :=
  addNoOvf a b (Cert.triv h)

/-- `a - b`, given that it does not underflow. -/
def subNoOvf (a b : WI n)
    (h : Cert fun ρ => (PartialOp.subNoOvf n).pre ctx.P (ρ.vals' h![a, b])) : WI n :=
  unchecked (.subNoOvf n) h![a, b] h

/-- `a * b`, given that it does not overflow. -/
def mulNoOvf (a b : WI n)
    (h : Cert fun ρ => (PartialOp.mulNoOvf n).pre ctx.P (ρ.vals' h![a, b])) : WI n :=
  unchecked (.mulNoOvf n) h![a, b] h

/-- The same value in `k` bits, given that it fits. -/
def narrowU (k : Nat) (a : WI n)
    (h : Cert fun ρ => (PartialOp.narrow n k).pre ctx.P (ρ.vals' h![a])) : WI k :=
  unchecked (.narrow n k) h![a] h

/-- `a + b`, checked not to overflow. -/
def addChecked (a b : WI n) := checked (.addNoOvf n) h![a, b]
/-- `a - b`, checked not to underflow. -/
def subChecked (a b : WI n) := checked (.subNoOvf n) h![a, b]
/-- `a * b`, checked not to overflow. -/
def mulChecked (a b : WI n) := checked (.mulNoOvf n) h![a, b]
/-- The same value in `k` bits, checked to fit: a range check. -/
def narrow (k : Nat) (a : WI n) := checked (.narrow n k) h![a]

end WI

-- `p` is known from the source type when the coercion is used.
set_option synthInstance.checkSynthOrder false in
/-- Constants of the field `ZMod p`, on a system whose prime is `p`. -/
instance {p : Nat} [PrimeIs p] : CoeTail (ZMod p) NF := ⟨fun x => ctx.apply (.constNF x.val) h![]⟩

namespace NF

/-- An `n`-bit integer, given that the value fits. -/
def toWIU [Prime] (n : Nat) (a : NF)
    (h : Cert fun ρ => (PartialOp.toWI n).pre ctx.P (ρ.vals' h![a])) : WI n :=
  unchecked (.toWI n) h![a] h

/-- An `n`-bit integer, checked to fit. -/
def toWI [Prime] (n : Nat) (a : NF) := checked (.toWI n) h![a]

end NF

end

/-! ## Valuations of the notation -/

namespace Valuation

variable [w : Wires] (ρ : Valuation) {n m : Nat}

@[simp] theorem val_add (a b : WI n) : ρ.val (a + b) = ρ.val a + ρ.val b := ρ.lawful (.add n) h![a, b]
@[simp] theorem val_sub (a b : WI n) : ρ.val (a - b) = ρ.val a - ρ.val b := ρ.lawful (.sub n) h![a, b]
@[simp] theorem val_mul (a b : WI n) : ρ.val (a * b) = ρ.val a * ρ.val b := ρ.lawful (.mul n) h![a, b]
@[simp] theorem val_neg (a : WI n) : ρ.val (-a) = -ρ.val a := ρ.lawful (.neg n) h![a]
@[simp] theorem val_div (a b : WI n) : ρ.val (a / b) = ρ.val a / ρ.val b := ρ.lawful (.udiv n) h![a, b]
@[simp] theorem val_mod (a b : WI n) : ρ.val (a % b) = ρ.val a % ρ.val b := ρ.lawful (.umod n) h![a, b]
@[simp] theorem val_and (a b : WI n) : ρ.val (a &&& b) = ρ.val a &&& ρ.val b :=
  ρ.lawful (.and n) h![a, b]
@[simp] theorem val_or (a b : WI n) : ρ.val (a ||| b) = ρ.val a ||| ρ.val b :=
  ρ.lawful (.or n) h![a, b]
@[simp] theorem val_xor (a b : WI n) : ρ.val (a ^^^ b) = ρ.val a ^^^ ρ.val b :=
  ρ.lawful (.xor n) h![a, b]
@[simp] theorem val_not (a : WI n) : ρ.val (~~~a) = ~~~ρ.val a := ρ.lawful (.not n) h![a]
@[simp] theorem val_shl (a : WI n) (k : Nat) : ρ.val (a <<< k) = ρ.val a <<< k :=
  ρ.lawful (.shl n k) h![a]
@[simp] theorem val_lshr (a : WI n) (k : Nat) : ρ.val (a >>> k) = ρ.val a >>> k :=
  ρ.lawful (.lshr n k) h![a]
@[simp] theorem val_append (a : WI n) (b : WI m) : ρ.val (a ++ b) = ρ.val a ++ ρ.val b :=
  ρ.lawful (.append n m) h![a, b]
@[simp] theorem val_ofBV (v : BitVec n) : ρ.val (WI.ofBV v) = v := ρ.lawful (.const n v) h![]
@[simp] theorem val_ofNat (k : Nat) : ρ.val (no_index (OfNat.ofNat k : WI n)) = BitVec.ofNat n k :=
  ρ.lawful (.const n _) h![]
@[simp] theorem val_rotateRight (a : WI n) (k : Nat) :
    ρ.val (a.rotateRight k) = (ρ.val a).rotateRight k := ρ.lawful (.rotr n k) h![a]
@[simp] theorem val_extractLsb' (i k : Nat) (a : WI n) :
    ρ.val (a.extractLsb' i k) = (ρ.val a).extractLsb' i k := ρ.lawful (.extract n i k) h![a]
@[simp] theorem val_setWidth (a : WI n) : ρ.val (a.setWidth m) = (ρ.val a).setWidth m :=
  ρ.lawful (.setWidth n m) h![a]
@[simp] theorem val_signExtend (a : WI n) : ρ.val (a.signExtend m) = (ρ.val a).signExtend m :=
  ρ.lawful (.signExtend n m) h![a]
@[simp] theorem val_eqv (a b : WI n) : ρ.val (a.eqv b) = BitVec.ofBool (ρ.val a == ρ.val b) :=
  ρ.lawful (.eq n) h![a, b]
@[simp] theorem val_ult (a b : WI n) : ρ.val (a.ult b) = BitVec.ofBool ((ρ.val a).ult (ρ.val b)) :=
  ρ.lawful (.ult n) h![a, b]
@[simp] theorem val_ule (a b : WI n) : ρ.val (a.ule b) = BitVec.ofBool ((ρ.val a).ule (ρ.val b)) :=
  ρ.lawful (.ule n) h![a, b]
@[simp] theorem val_select (c : WI 1) (a b : WI n) :
    ρ.val (WI.select c a b) = if ρ.val c = 1 then ρ.val a else ρ.val b :=
  ρ.lawful (.select n) h![c, a, b]
@[simp] theorem val_spread (a : WI n) : ρ.val a.spread = spreadBits (ρ.val a) :=
  ρ.lawful (.spread n) h![a]
@[simp] theorem val_evenBits (a : WI (2 * n)) : ρ.val (WI.evenBits a) = Circuit.evenBits (ρ.val a) :=
  ρ.lawful (.evenBits n) h![a]
@[simp] theorem val_oddBits (a : WI (2 * n)) : ρ.val (WI.oddBits a) = Circuit.oddBits (ρ.val a) :=
  ρ.lawful (.oddBits n) h![a]
@[simp] theorem val_toNF (a : WI n) : ρ.val a.toNF = ((ρ.val a).toNat : ZMod w.P) :=
  ρ.lawful (.toNF n) h![a]

@[simp] theorem val_nfAdd (a b : NF) : ρ.val (a + b) = ρ.val a + ρ.val b := ρ.lawful .nfAdd h![a, b]
@[simp] theorem val_nfSub (a b : NF) : ρ.val (a - b) = ρ.val a - ρ.val b := ρ.lawful .nfSub h![a, b]
@[simp] theorem val_nfMul (a b : NF) : ρ.val (a * b) = ρ.val a * ρ.val b := ρ.lawful .nfMul h![a, b]
@[simp] theorem val_nfNeg (a : NF) : ρ.val (-a) = -ρ.val a := ρ.lawful .nfNeg h![a]
@[simp] theorem val_nfInv (a : NF) : ρ.val a⁻¹ = (ρ.val a)⁻¹ := ρ.lawful .nfInv h![a]
@[simp] theorem val_nfOfNat (k : Nat) : ρ.val (no_index (OfNat.ofNat k : NF)) = (k : ZMod w.P) :=
  ρ.lawful (.constNF k) h![]
@[simp] theorem val_nfNatCast (k : Nat) : ρ.val (k : NF) = (k : ZMod w.P) :=
  ρ.lawful (.constNF k) h![]
@[simp] theorem val_ofVal (x : ZMod w.P) : ρ.val (NF.ofVal x) = ((x.val : Nat) : ZMod w.P) :=
  ρ.lawful (.constNF x.val) h![]

end Valuation

namespace Valuation

variable [ctx : Context] (ρ : Valuation) {n : Nat}

@[simp] theorem val_addFits (a b : WI n) (h) : ρ.val (WI.addFits a b h) = ρ.val a + ρ.val b :=
  ρ.lawfulU (.addNoOvf n) h![a, b] (h ρ)

@[simp] theorem toNat_val_addFits (a b : WI n) (h) :
    (ρ.val (WI.addFits a b h)).toNat = (ρ.val a).toNat + (ρ.val b).toNat := by
  rw [val_addFits, BitVec.toNat_add, Nat.mod_eq_of_lt (h ρ)]

end Valuation

/-- Proves the bound of `WI.addFits` from the widths of its operands: a sum of
widened values, of sums that fit, and of other witness integers. -/
macro "wi_fits" : tactic => `(tactic| (
  intro ρ
  simp only [Valuation.toNat_val_addFits, Valuation.val_setWidth, BitVec.toNat_setWidth,
    Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
  bv_omega))

end Freiwire.Circuit
