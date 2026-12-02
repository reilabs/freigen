import Mathlib.Data.ZMod.Basic

/-!
Mavros' integer semantics, transcribed from its `mavros-int-semantics` crate
(`int-semantics/src/lib.rs` in the mavros repository). The crate is the
specification every mavros evaluator conforms to; this file is that
specification in Lean, and the definition the circuit DSL and the AST use for
integers.

An integer is a raw bit pattern, `BitVec n`, with no sign. Signedness belongs to
the operation: `uAdd` and `sAdd` read the same patterns as unsigned and two's
complement respectively. An operation either answers or rejects; a rejection
means the program has no proof (an unsatisfiable constraint on a witness, a
witness-generation failure on a known value).

- `+`, `-`, `*` reject a result that does not fit, under the operation's reading.
- `/` and `%` reject a zero divisor, and signed `INT_MIN / -1` and
  `INT_MIN % -1`. Signed division truncates toward zero; the remainder takes the
  dividend's sign.
- Shifts reject an amount at or past the width; the amount is read unsigned and
  has the shifted value's width. Otherwise `<<` wraps, and `>>` is logical
  (`uShr`) or arithmetic (`sShr`).
- `&`, `|`, `^` never reject.
- Casts between integers keep the low bits when narrowing, and zero-extend
  (`cast`) or sign-extend (`sext`) when widening. Casts to and from the field
  never reject: an integer's unsigned reading is reduced modulo `p`, and a field
  element's canonical value is truncated or zero-extended.

The crate requires widths in `1..=16384`. The definitions here are total in the
width; only those widths are meaningful.
-/

namespace Freigen.IntSemantics

/-- A binary integer operation, with the reading it names. -/
inductive IntOp
| uAdd | sAdd
| uSub | sSub
| uMul | sMul
| uDiv | sDiv
| uRem | sRem
| and | or | xor
| shl | uShr | sShr
deriving DecidableEq, Repr

/-- Mavros' name of the operation (`BinaryArithOpKind`). -/
def IntOp.name : IntOp → String
| .uAdd => "UAdd" | .sAdd => "SAdd" | .uSub => "USub" | .sSub => "SSub"
| .uMul => "UMul" | .sMul => "SMul" | .uDiv => "UDiv" | .sDiv => "SDiv"
| .uRem => "URem" | .sRem => "SRem" | .and => "And" | .or => "Or" | .xor => "Xor"
| .shl => "UShl" | .uShr => "UShr" | .sShr => "SShr"

/-- A comparison. Equality needs no reading. -/
inductive CmpOp
| eq | uLt | sLt
deriving DecidableEq, Repr

/-- Mavros' name of the comparison (`CmpKind`). -/
def CmpOp.name : CmpOp → String
| .eq => "Eq" | .uLt => "ULt" | .sLt => "SLt"

/-- Why an evaluation is rejected. -/
inductive Reject
/-- The result does not fit the width, under the operation's reading. -/
| overflow
/-- A zero divisor, for division or remainder. -/
| divByZero
/-- Signed `INT_MIN / -1` (or `% -1`). -/
| divOverflow
/-- A shift amount at or past the width. -/
| shiftAmount
deriving DecidableEq, Repr

/-- What an evaluation does: a value, or a rejection. -/
abbrev Outcome (n : Nat) := Except Reject (BitVec n)

/-- A natural number as an `n`-bit result, rejected if it does not fit. -/
def fitU (n : Nat) (r : Nat) : Outcome n :=
  if r < 2 ^ n then .ok (BitVec.ofNat n r) else .error .overflow

/-- An integer as an `n`-bit two's-complement result, rejected if it does not
fit. -/
def fitS (n : Nat) (r : Int) : Outcome n :=
  if -2 ^ (n - 1) ≤ r ∧ r < 2 ^ (n - 1) then .ok (BitVec.ofInt n r) else .error .overflow

/-- `INT_MIN` at width `n`, as a mathematical integer. -/
def sMin (n : Nat) : Int := -2 ^ (n - 1)

/-- Mavros' (and Noir's) meaning of a binary integer operation: the crate's
`eval`. -/
def eval {n : Nat} : IntOp → BitVec n → BitVec n → Outcome n
| .uAdd, a, b => fitU n (a.toNat + b.toNat)
| .uSub, a, b => if a.toNat < b.toNat then .error .overflow else fitU n (a.toNat - b.toNat)
| .uMul, a, b => fitU n (a.toNat * b.toNat)
| .uDiv, a, b => if b.toNat = 0 then .error .divByZero else fitU n (a.toNat / b.toNat)
| .uRem, a, b => if b.toNat = 0 then .error .divByZero else fitU n (a.toNat % b.toNat)
| .sAdd, a, b => fitS n (a.toInt + b.toInt)
| .sSub, a, b => fitS n (a.toInt - b.toInt)
| .sMul, a, b => fitS n (a.toInt * b.toInt)
| .sDiv, a, b =>
    if b.toInt = 0 then .error .divByZero
    else if a.toInt = sMin n ∧ b.toInt = -1 then .error .divOverflow
    else fitS n (a.toInt.tdiv b.toInt)
| .sRem, a, b =>
    if b.toInt = 0 then .error .divByZero
    else if a.toInt = sMin n ∧ b.toInt = -1 then .error .divOverflow
    else fitS n (a.toInt.tmod b.toInt)
| .and, a, b => .ok (a &&& b)
| .or, a, b => .ok (a ||| b)
| .xor, a, b => .ok (a ^^^ b)
| .shl, a, b => if n ≤ b.toNat then .error .shiftAmount else .ok (a <<< b.toNat)
| .uShr, a, b => if n ≤ b.toNat then .error .shiftAmount else .ok (a >>> b.toNat)
| .sShr, a, b => if n ≤ b.toNat then .error .shiftAmount else .ok (a.sshiftRight b.toNat)

/-- A comparison. Comparisons never reject. -/
def cmp {n : Nat} : CmpOp → BitVec n → BitVec n → Bool
| .eq, a, b => a == b
| .uLt, a, b => a.ult b
| .sLt, a, b => a.slt b

/-- An integer cast: the low `m` bits, zero-extended if `m` is wider. -/
def cast {n : Nat} (m : Nat) (a : BitVec n) : BitVec m := a.setWidth m

/-- A sign extension (or truncation) to `m` bits. -/
def sext {n : Nat} (m : Nat) (a : BitVec n) : BitVec m := a.signExtend m

/-- An operation on operands mavros accepts. This is how a source program asks
for mavros' operation (it is lifted to `Ast.Builtin.arith`): like an array
access, it carries its proof that the operation is accepted. -/
def checked {n : Nat} (op : IntOp) (a b : BitVec n) (h : (eval op a b).isOk) : BitVec n :=
  match eval op a b, h with
  | .ok v, _ => v

/-- An integer's unsigned reading, reduced into the field. -/
def intToField {n : Nat} (p : Nat) (a : BitVec n) : ZMod p := (a.toNat : ZMod p)

/-- A field element's canonical value, truncated or zero-extended to `m` bits. -/
def fieldToInt {p : Nat} (m : Nat) (x : ZMod p) : BitVec m := BitVec.ofNat m x.val

/-! ## Facts -/

theorem eval_eq_checked {n : Nat} {op : IntOp} {a b : BitVec n} (h : (eval op a b).isOk) :
    eval op a b = .ok (checked op a b h) := by
  unfold checked
  revert h
  cases eval op a b <;> simp [Except.isOk, Except.toBool]

/-- A sum that fits is accepted, as the wrapping sum. -/
theorem eval_uAdd_of_lt {n : Nat} {a b : BitVec n} (h : a.toNat + b.toNat < 2 ^ n) :
    eval .uAdd a b = .ok (a + b) := by
  simp only [eval, fitU, if_pos h, Except.ok.injEq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem isOk_uAdd_of_lt {n : Nat} {a b : BitVec n} (h : a.toNat + b.toNat < 2 ^ n) :
    (eval .uAdd a b).isOk := by
  simp [eval_uAdd_of_lt h, Except.isOk, Except.toBool]

/-- A product that fits is accepted, as the wrapping product. -/
theorem eval_uMul_of_lt {n : Nat} {a b : BitVec n} (h : a.toNat * b.toNat < 2 ^ n) :
    eval .uMul a b = .ok (a * b) := by
  simp only [eval, fitU, if_pos h, Except.ok.injEq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

end Freigen.IntSemantics
