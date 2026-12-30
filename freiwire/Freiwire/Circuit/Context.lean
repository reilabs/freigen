module

public import Mathlib.Data.ZMod.Basic
public import Freigen.Wheels

@[expose] public section

-- The context is abstract: definitions assume an instance with no parameters.
set_option linter.concreteInstances false

/-!
The witness sorts of the portable circuit DSL, their pure operations, and
valuations.

Witnesses are of two sorts: witness integers (`WI n`, valued in `BitVec n`)
and native field elements (`NF`, valued in `ZMod P`, meaningful only on a
system with a native prime `P`). Pure operations on witnesses are data
(`PureOp`, `PartialOp`), each with its meaning on values. A context
implements them on abstract witnesses; a valuation assigns values to
witnesses, and must agree with every operation's meaning (`Valuation.lawful`).
-/

namespace Freiwire.Circuit

/-- The witness sorts. -/
inductive Ty
/-- Witness integers of `n` bits. -/
| wi (n : Nat)
/-- Native field elements. -/
| nf
deriving DecidableEq

/-- The values of a sort, over the prime `P`. -/
abbrev Ty.Val (P : Nat) : Ty → Type
| .wi n => BitVec n
| .nf => ZMod P

/-- The spread of `x`: its bits at the even positions, zeros in between. -/
def spreadBits {n : Nat} (x : BitVec n) : BitVec (2 * n) :=
  BitVec.ofNat (2 * n) (Nat.ofBits fun (i : Fin (2 * n)) => i.val % 2 = 0 && x.getLsbD (i.val / 2))

/-- The bits of `x` at the even positions. -/
def evenBits {n : Nat} (x : BitVec (2 * n)) : BitVec n :=
  BitVec.ofNat n (Nat.ofBits fun (i : Fin n) => x.getLsbD (2 * i.val))

/-- The bits of `x` at the odd positions. -/
def oddBits {n : Nat} (x : BitVec (2 * n)) : BitVec n :=
  BitVec.ofNat n (Nat.ofBits fun (i : Fin n) => x.getLsbD (2 * i.val + 1))

/-- Total pure operations on witnesses. Integer operations wrap, as on
`BitVec`; comparisons return a witness bit. -/
inductive PureOp : List Ty → Ty → Type
| add (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
| sub (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
| mul (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
| neg (n : Nat) : PureOp [.wi n] (.wi n)
/-- Unsigned division; `x / 0 = 0`. -/
| udiv (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
/-- Unsigned remainder; `x % 0 = x`. -/
| umod (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
| and (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
| or (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
| xor (n : Nat) : PureOp [.wi n, .wi n] (.wi n)
| not (n : Nat) : PureOp [.wi n] (.wi n)
/-- Shifts and rotations by a known amount. -/
| shl (n k : Nat) : PureOp [.wi n] (.wi n)
| lshr (n k : Nat) : PureOp [.wi n] (.wi n)
| rotr (n k : Nat) : PureOp [.wi n] (.wi n)
/-- `k` bits from bit `i` (`BitVec.extractLsb'`). -/
| extract (n i k : Nat) : PureOp [.wi n] (.wi k)
/-- `a ++ b`: `a` in the high bits. -/
| append (n m : Nat) : PureOp [.wi n, .wi m] (.wi (n + m))
| setWidth (n m : Nat) : PureOp [.wi n] (.wi m)
| signExtend (n m : Nat) : PureOp [.wi n] (.wi m)
| eq (n : Nat) : PureOp [.wi n, .wi n] (.wi 1)
| ult (n : Nat) : PureOp [.wi n, .wi n] (.wi 1)
| ule (n : Nat) : PureOp [.wi n, .wi n] (.wi 1)
/-- `select c a b` is `a` where `c` is `1`, and `b` otherwise. -/
| select (n : Nat) : PureOp [.wi 1, .wi n, .wi n] (.wi n)
| spread (n : Nat) : PureOp [.wi n] (.wi (2 * n))
| evenBits (n : Nat) : PureOp [.wi (2 * n)] (.wi n)
| oddBits (n : Nat) : PureOp [.wi (2 * n)] (.wi n)
| nfAdd : PureOp [.nf, .nf] .nf
| nfSub : PureOp [.nf, .nf] .nf
| nfMul : PureOp [.nf, .nf] .nf
| nfNeg : PureOp [.nf] .nf
/-- The inverse; `0⁻¹ = 0`. -/
| nfInv : PureOp [.nf] .nf
/-- A witness integer as a field element: its value, cast. -/
| toNF (n : Nat) : PureOp [.wi n] .nf
| const (n : Nat) (v : BitVec n) : PureOp [] (.wi n)
| constNF (k : Nat) : PureOp [] .nf

/-- The meaning of a pure operation on values. -/
def PureOp.denote (P : Nat) : {as : List Ty} → {s : Ty} → PureOp as s → HList (Ty.Val P) as → s.Val P
| _, _, .add _, h![a, b] => a + b
| _, _, .sub _, h![a, b] => a - b
| _, _, .mul _, h![a, b] => a * b
| _, _, .neg _, h![a] => -a
| _, _, .udiv _, h![a, b] => a / b
| _, _, .umod _, h![a, b] => a % b
| _, _, .and _, h![a, b] => a &&& b
| _, _, .or _, h![a, b] => a ||| b
| _, _, .xor _, h![a, b] => a ^^^ b
| _, _, .not _, h![a] => ~~~a
| _, _, .shl _ k, h![a] => a <<< k
| _, _, .lshr _ k, h![a] => a >>> k
| _, _, .rotr _ k, h![a] => a.rotateRight k
| _, _, .extract _ i k, h![a] => a.extractLsb' i k
| _, _, .append _ _, h![a, b] => a ++ b
| _, _, .setWidth _ m, h![a] => a.setWidth m
| _, _, .signExtend _ m, h![a] => a.signExtend m
| _, _, .eq _, h![a, b] => BitVec.ofBool (a == b)
| _, _, .ult _, h![a, b] => BitVec.ofBool (a.ult b)
| _, _, .ule _, h![a, b] => BitVec.ofBool (a.ule b)
| _, _, .select _, h![c, a, b] => if c = 1 then a else b
| _, _, .spread _, h![a] => spreadBits a
| _, _, .evenBits _, h![a] => Circuit.evenBits a
| _, _, .oddBits _, h![a] => Circuit.oddBits a
| _, _, .nfAdd, h![a, b] => a + b
| _, _, .nfSub, h![a, b] => a - b
| _, _, .nfMul, h![a, b] => a * b
| _, _, .nfNeg, h![a] => -a
| _, _, .nfInv, h![a] => a⁻¹
| _, _, .toNF _, h![a] => (a.toNat : ZMod P)
| _, _, .const _ v, h![] => v
| _, _, .constNF k, h![] => (k : ZMod P)

/-- Partial operations: a precondition, and a meaning where it holds. Each is
used checked (an effect, unsatisfiable where the precondition fails) or
unchecked (pure, given a certificate of the precondition). -/
inductive PartialOp : List Ty → Ty → Type
| addNoOvf (n : Nat) : PartialOp [.wi n, .wi n] (.wi n)
| subNoOvf (n : Nat) : PartialOp [.wi n, .wi n] (.wi n)
| mulNoOvf (n : Nat) : PartialOp [.wi n, .wi n] (.wi n)
/-- The same value in `k` bits. -/
| narrow (n k : Nat) : PartialOp [.wi n] (.wi k)
/-- A field element as an `n`-bit integer. -/
| toWI (n : Nat) : PartialOp [.nf] (.wi n)

def PartialOp.pre (P : Nat) : {as : List Ty} → {s : Ty} → PartialOp as s → HList (Ty.Val P) as → Prop
| _, _, .addNoOvf n, h![a, b] => a.toNat + b.toNat < 2 ^ n
| _, _, .subNoOvf _, h![a, b] => b.toNat ≤ a.toNat
| _, _, .mulNoOvf n, h![a, b] => a.toNat * b.toNat < 2 ^ n
| _, _, .narrow _ k, h![a] => a.toNat < 2 ^ k
| _, _, .toWI n, h![a] => a.val < 2 ^ n

def PartialOp.denote (P : Nat) : {as : List Ty} → {s : Ty} → PartialOp as s → HList (Ty.Val P) as → s.Val P
| _, _, .addNoOvf _, h![a, b] => a + b
| _, _, .subNoOvf _, h![a, b] => a - b
| _, _, .mulNoOvf _, h![a, b] => a * b
| _, _, .narrow _ k, h![a] => a.setWidth k
| _, _, .toWI n, h![a] => BitVec.ofNat n a.val

/-- Witnesses, and the pure operations on them. -/
class Wires where
  /-- The system's prime; meaningful only where `HasPrime` holds. -/
  P : Nat
  HasPrime : Prop
  W : Ty → Type
  apply : {as : List Ty} → {s : Ty} → PureOp as s → HList W as → W s
  /-- The raw unchecked operations: use `unchecked`, which takes the
  certificate of the precondition. -/
  applyU : {as : List Ty} → {s : Ty} → PartialOp as s → HList W as → W s

/-- The values of a list of witnesses. -/
def Wires.vals [w : Wires] (val : {s : Ty} → w.W s → s.Val w.P) :
    {as : List Ty} → HList w.W as → HList (Ty.Val w.P) as
| [], .nil => .nil
| _ :: _, .cons x xs => .cons (val x) (vals val xs)

/-- An assignment of values to witnesses, agreeing with the meaning of every
operation, and of every partial operation where its precondition holds. -/
structure Valuation [w : Wires] where
  val : {s : Ty} → w.W s → s.Val w.P
  lawful : ∀ {as : List Ty} {s : Ty} (o : PureOp as s) (xs : HList w.W as),
    val (w.apply o xs) = o.denote w.P (Wires.vals val xs)
  lawfulU : ∀ {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList w.W as),
    o.pre w.P (Wires.vals val xs) → val (w.applyU o xs) = o.denote w.P (Wires.vals val xs)

abbrev Assertion [w : Wires] := Valuation (w := w) → Prop

class CertLogic {World : Type} (Cert : (World → Prop) → Sort u) where
  derive {ι : Type} {P : ι → World → Prop} {Q : World → Prop} :
    (∀ world, (∀ i, P i world) → Q world) → ((i : ι) → Cert (P i)) → Cert Q

/-- A circuit context: witnesses, and certificates, which witness assertions
about every valuation that satisfies the circuit. They are data (`Type`), so
that operations can return them, but carry no more information than a proof. -/
class Context extends Wires where
  Cert : Assertion (w := toWires) → Type
  [certLogic : CertLogic Cert]
  [certSubsingleton : ∀ A, Subsingleton (Cert A)]

attribute [instance_reducible] Context.certLogic
attribute [instance] Context.certLogic Context.certSubsingleton

section
variable [w : Wires]

/-! Witnesses need only the wires: so that circuits over contexts that differ
only in their certificates (`Context.withCerts`) share them. -/

abbrev WI (n : Nat) : Type := w.W (.wi n)
abbrev NF : Type := w.W .nf

/-- The values of a list of witnesses. -/
abbrev Valuation.vals' (ρ : Valuation) {as : List Ty} (xs : HList w.W as) : HList (Ty.Val w.P) as :=
  Wires.vals ρ.val xs

end

variable [ctx : Context]

abbrev Cert (A : Assertion) : Type := ctx.Cert A

namespace Cert

def derive {ι : Type} {A : ι → Assertion} {B : Assertion}
    (rule : ∀ ρ, (∀ i, A i ρ) → B ρ) (premises : (i : ι) → Cert (A i)) : Cert B :=
  CertLogic.derive rule premises

def map {A B : Assertion} (f : ∀ ρ, A ρ → B ρ) (c : Cert A) : Cert B :=
  derive (ι := Unit) (fun ρ h => f ρ (h ())) fun _ => c

/-- A certificate of a valid assertion. -/
def triv {A : Assertion} (h : ∀ ρ, A ρ) : Cert A :=
  derive (ι := Empty) (A := fun e => nomatch e) (fun ρ _ => h ρ) nofun

end Cert

/-- A witness with a certificate about it. -/
structure CertW (s : Ty) (Q : ctx.W s → Assertion) where
  val : ctx.W s
  cert : Cert (Q val)

instance {s : Ty} {Q : ctx.W s → Assertion} : CoeOut (CertW s Q) (ctx.W s) where
  coe c := c.val

/-! ## Unchecked operations -/

/-- A partial operation, given a certificate of its precondition. Where the
precondition fails the backend's result is undefined; the certificate rules
that out. -/
def unchecked {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList ctx.W as)
    (_ : Cert fun ρ => o.pre ctx.P (ρ.vals' xs)) : ctx.W s :=
  ctx.applyU o xs

/-- The value of an unchecked operation, certified. -/
def unchecked_cert {as : List Ty} {s : Ty} (o : PartialOp as s) (xs : HList ctx.W as)
    (h : Cert fun ρ => o.pre ctx.P (ρ.vals' xs)) :
    Cert fun ρ => ρ.val (unchecked o xs h) = o.denote ctx.P (ρ.vals' xs) :=
  Cert.map (fun ρ hp => ρ.lawfulU o xs hp) h

end Freiwire.Circuit
