module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Freigen.IntSemantics

@[expose] public section

open Freigen

namespace Freiwire.Circuit

open scoped BigOperators

/-- An assignment of the witness: wires to field elements, linearly, and
witness integers to their bit patterns. -/
structure Valuation
    (F W : Type) (WI : Nat → Type) [Semiring F] [AddCommMonoid W] [One W] [Module F W] where
  toFun : W →ₗ[F] F
  one_map : toFun 1 = 1
  /-- The value of a witness integer. -/
  int : {n : Nat} → WI n → BitVec n

instance {F W WI} [Semiring F] [AddCommMonoid W] [One W] [Module F W] :
    CoeFun (Valuation F W WI) fun _ => W → F where
  coe v := v.toFun

abbrev Assertion
    (F W : Type) (WI : Nat → Type) [Semiring F] [AddCommMonoid W] [One W] [Module F W] :=
  Valuation F W WI → Prop

class CertLogic {World : Type} (Cert : (World → Prop) → Sort u) where
  derive
      {ι : Type}
      {P : ι → World → Prop}
      {Q : World → Prop} :
    (∀ world, (∀ i, P i world) → Q world) →
    ((i : ι) → Cert (P i)) →
    Cert Q

/-- A circuit context over the prime field `ZMod P`: wires form a module over
the field, witness integers of every width are an abstract sort (their
representation, one field element or several limbs, is the compiler's), and
certificates witness assertions about every valuation. -/
class Context (P : Nat) where
  W : Type
  /-- Witness integers of `n` bits. -/
  WI : Nat → Type
  [addGroupW : AddCommGroup W]
  [oneW: One W]
  [moduleW : Module (ZMod P) W]
  /-- Certificates are data (`Type`), so that operations can return them, but
  carry no more information than a proof. -/
  Cert : Assertion (ZMod P) W WI → Type
  [certLogic : CertLogic Cert]
  [certSubsingleton : ∀ A, Subsingleton (Cert A)]

attribute [instance_reducible]
  Context.addGroupW
  Context.moduleW
  Context.certLogic
  Context.oneW

attribute [instance]
  Context.addGroupW
  Context.moduleW
  Context.certLogic
  Context.oneW
  Context.certSubsingleton

abbrev Cert {P : Nat} [ctx : Context P]
    (A : Assertion (ZMod P) ctx.W ctx.WI) :=
  ctx.Cert A

def Cert.map {P : Nat} [ctx : Context P]
    {A B : Assertion (ZMod P) ctx.W ctx.WI}
    (f : ∀ ρ, A ρ → B ρ)
    (cert : Cert A) :
    Cert B :=
  ctx.certLogic.derive (ι := Unit) (fun _ f' => f _ (f' ()) ) (fun _ => cert)

structure CertW {P : Nat} [ctx : Context P]
    (Pred : ctx.W → Assertion (ZMod P) ctx.W ctx.WI) where
  val : ctx.W
  cert : Cert (Pred val)

instance {P : Nat} [ctx : Context P] {Q : ctx.W → Assertion (ZMod P) ctx.W ctx.WI} : CoeOut (CertW (P:=P) Q) ctx.W where
  coe c := c.val

namespace Cert

def derive {P : Nat} [ctx : Context P]
    {ι : Type}
    {A : ι → Assertion (ZMod P) ctx.W ctx.WI}
    {B : Assertion (ZMod P) ctx.W ctx.WI}
    (rule : ∀ ρ, (∀ i, A i ρ) → B ρ)
    (premises : (i : ι) → Cert (A i)) :
    Cert B :=
  CertLogic.derive rule premises

end Cert

def IsInRange {P : Nat} (n : Nat) (x : ZMod P) : Prop :=
  ∃ k : Nat, k < 2 ^ n ∧ x = (k : ZMod P)

def RangeAssertion {P : Nat} [ctx : Context P]
    (n : Nat) (x : ctx.W) : Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => IsInRange n (ρ x)

def R1CSAssertion {P : Nat} [ctx : Context P]
    (a b c : ctx.W) : Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => ρ a * ρ b = ρ c

def SpreadAssertion {P : Nat} [ctx : Context P]
    (n : Nat) (a b : ctx.W) : Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ =>
    ∃ bits : Fin n → Bool,
      ρ a = (∑ i, if bits i then (2 : ZMod P) ^ i.val else 0) ∧
      ρ b = (∑ i, if bits i then (2 : ZMod P) ^ (2 * i.val) else 0)

def ValueAssertion {P : Nat} [ctx : Context P]
    (a : ZMod P) (x : ctx.W) : Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => ρ x = a

/-- A witness integer with a certificate about it. -/
structure CertWI {P : Nat} [ctx : Context P] (n : Nat)
    (Pred : ctx.WI n → Assertion (ZMod P) ctx.W ctx.WI) where
  val : ctx.WI n
  cert : Cert (Pred val)

instance {P : Nat} [ctx : Context P] {n : Nat} {Q : ctx.WI n → Assertion (ZMod P) ctx.W ctx.WI} :
    CoeOut (CertWI (P := P) n Q) (ctx.WI n) where
  coe c := c.val

open IntSemantics in
/-- The result of a checked integer operation (`IntSemantics.eval`). An
operation that rejects has no result, so the assertion is unsatisfiable. -/
def IntOpAssertion {P : Nat} [ctx : Context P] {n : Nat} (op : IntOp) (a b : ctx.WI n)
    (r : ctx.WI n) : Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => eval op (ρ.int a) (ρ.int b) = .ok (ρ.int r)

open IntSemantics in
/-- `IntOpAssertion` with a known right operand. -/
def IntOpCAssertion {P : Nat} [ctx : Context P] {n : Nat} (op : IntOp) (a : ctx.WI n)
    (b : BitVec n) (r : ctx.WI n) : Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => eval op (ρ.int a) b = .ok (ρ.int r)

/-- The low `m` bits of `a`, zero-extended. -/
def IntCastAssertion {P : Nat} [ctx : Context P] {n m : Nat} (a : ctx.WI n) (r : ctx.WI m) :
    Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => ρ.int r = IntSemantics.cast m (ρ.int a)

/-- The low `m` bits of `a`, sign-extended. -/
def IntSExtAssertion {P : Nat} [ctx : Context P] {n m : Nat} (a : ctx.WI n) (r : ctx.WI m) :
    Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => ρ.int r = IntSemantics.sext m (ρ.int a)

def IntValueAssertion {P : Nat} [ctx : Context P] {n : Nat} (c : BitVec n) (r : ctx.WI n) :
    Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => ρ.int r = c

def IntEqAssertion {P : Nat} [ctx : Context P] {n : Nat} (a b : ctx.WI n) :
    Assertion (ZMod P) ctx.W ctx.WI :=
  fun ρ => ρ.int a = ρ.int b

abbrev WUInt (P : Nat) [ctx : Context P] (n : Nat) :=
  CertW $ RangeAssertion (P:=P) n

abbrev WU32 (P : Nat) [Context P] := WUInt P 32

end Freiwire.Circuit
