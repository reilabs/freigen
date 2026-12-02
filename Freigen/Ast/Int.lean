import Freigen.Ast.Loop

/-!
Lean's integer operations on `BitVec n` in terms of mavros'. Lean's are total:
`+`, `-`, `*` and `<<<` wrap, and `x / 0 = 0`, `x % 0 = x`. Mavros' reject
instead (`IntSemantics.eval`). Lean's operations are lifted to Lean's builtins
(`Builtin.bv`); a program for mavros writes them by the names in
`Freigen.Mavros` instead (`Mavros.add a b`, with the value `a + b`), which are
lifted to a short AST sequence of mavros operations that never rejects and
computes the same value:

- `a + b`: widen both to `n + 1` bits, add, keep the low `n` bits.
- `a - b`: widen both, add `2^n` to `a`, subtract `b`, keep the low `n` bits.
- `a * b`: widen both to `2n` bits, multiply, keep the low `n` bits.
- `a / b`, `a % b`: `0` (respectively `a`) if `b = 0`, else the operation.
- `a <<< b`, `a >>> b`: `0` if `b ≥ n`, else the shift.
- `a ≤ b` is `¬ b < a`, and `a.sle b` is `¬ b.slt a`.

Their certificate rules are value rules, applied by the lifting macro for every
language.
-/

namespace Freigen.Mavros

variable {n : Nat}

/-- Lean's `a + b`, lifted to mavros' operations. -/
def add (a b : BitVec n) : BitVec n := a + b
/-- Lean's `a - b`, lifted to mavros' operations. -/
def sub (a b : BitVec n) : BitVec n := a - b
/-- Lean's `a * b`, lifted to mavros' operations. -/
def mul (a b : BitVec n) : BitVec n := a * b
/-- Lean's `a / b`, lifted to mavros' operations. -/
def div (a b : BitVec n) : BitVec n := a / b
/-- Lean's `a % b`, lifted to mavros' operations. -/
def rem (a b : BitVec n) : BitVec n := a % b
/-- Lean's `a <<< b`, lifted to mavros' operations. -/
def shl (a b : BitVec n) : BitVec n := a <<< b
/-- Lean's `a >>> b`, lifted to mavros' operations. -/
def ushr (a b : BitVec n) : BitVec n := a >>> b
/-- Lean's `a ≤ b`, lifted to mavros' operations. -/
def ule (a b : BitVec n) : Bool := decide (a ≤ b)
/-- Lean's `a.sle b`, lifted to mavros' operations. -/
def sle (a b : BitVec n) : Bool := a.sle b

end Freigen.Mavros

namespace Freigen.Ast

open IntSemantics

variable {L : Language} {Var : L.Tp → Type} {γ : L.Ctx} {o : L.Tp} {n : Nat}

/-! ## The AST sequences -/

def Expr.wrappingAdd (a b : Var (.int n)) (k : Var (.int n) → Expr L Var γ o) : Expr L Var γ o :=
  .builtin (.cast n (n + 1)) h![a] fun a' =>
  .builtin (.cast n (n + 1)) h![b] fun b' =>
  .builtin (.arith .uAdd (n + 1)) h![a', b'] fun s =>
  .builtin (.cast (n + 1) n) h![s] k

def Expr.wrappingSub (a b : Var (.int n)) (k : Var (.int n) → Expr L Var γ o) : Expr L Var γ o :=
  .builtin (.cast n (n + 1)) h![a] fun a' =>
  .builtin (.cast n (n + 1)) h![b] fun b' =>
  .lit (.int (n + 1)) (BitVec.ofNat (n + 1) (2 ^ n)) fun t =>
  .builtin (.arith .uAdd (n + 1)) h![a', t] fun u =>
  .builtin (.arith .uSub (n + 1)) h![u, b'] fun d =>
  .builtin (.cast (n + 1) n) h![d] k

def Expr.wrappingMul (a b : Var (.int n)) (k : Var (.int n) → Expr L Var γ o) : Expr L Var γ o :=
  .builtin (.cast n (2 * n)) h![a] fun a' =>
  .builtin (.cast n (2 * n)) h![b] fun b' =>
  .builtin (.arith .uMul (2 * n)) h![a', b'] fun p =>
  .builtin (.cast (2 * n) n) h![p] k

/-- `a / b`, or `0` if `b = 0`. -/
def Expr.divOrZero (a b : Var (.int n)) (k : Var (.int n) → Expr L Var γ o) : Expr L Var γ o :=
  .lit (.int n) 0 fun z =>
  .builtin (.cmp .eq n) h![b, z] fun c =>
  .ite c (.ret z) (.builtin (.arith .uDiv n) h![a, b] .ret) k

/-- `a % b`, or `a` if `b = 0`. -/
def Expr.remOrSelf (a b : Var (.int n)) (k : Var (.int n) → Expr L Var γ o) : Expr L Var γ o :=
  .lit (.int n) 0 fun z =>
  .builtin (.cmp .eq n) h![b, z] fun c =>
  .ite c (.ret a) (.builtin (.arith .uRem n) h![a, b] .ret) k

/-- `a` shifted by `op` by `b`, or `0` if `b ≥ n`. -/
def Expr.shiftOrZero (op : IntOp) (a b : Var (.int n)) (k : Var (.int n) → Expr L Var γ o) :
    Expr L Var γ o :=
  .lit (.int n) (BitVec.ofNat n n) fun w =>
  .builtin (.cmp .uLt n) h![b, w] fun c =>
  .lit (.int n) 0 fun z =>
  .ite c (.builtin (.arith op n) h![a, b] .ret) (.ret z) k

/-- `¬ b < a` by the comparison `op`. -/
def Expr.notLt (op : CmpOp) (a b : Var (.int n)) (k : Var .bool → Expr L Var γ o) :
    Expr L Var γ o :=
  .builtin (.cmp op n) h![b, a] fun c =>
  .builtin .not h![c] k

/-! ## Arithmetic facts -/

namespace IntLemmas

theorem setWidth_succ_toNat (a : BitVec n) : (a.setWidth (n + 1)).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have := a.isLt
  rw [Nat.pow_succ]; omega

theorem setWidth_double_toNat (a : BitVec n) : (a.setWidth (2 * n)).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have := a.isLt
  calc a.toNat < 2 ^ n := this
    _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)

theorem eval_ok_of_fitU {op : IntOp} {a b : BitVec n} {r : Nat} (h : r < 2 ^ n)
    (he : eval op a b = fitU n r) : (eval op a b).toOption = some (BitVec.ofNat n r) := by
  rw [he, fitU, if_pos h]; rfl

theorem toNat_ofNat_lt {r : Nat} (h : r < 2 ^ n) : (BitVec.ofNat n r).toNat = r := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end IntLemmas

open IntLemmas

/-! ## Certificate rules -/

variable {M : L.Model} {Γ' : Type c} {F : Γ' → Type u}
  [Eff.Spec.{_, u, 0} F] {spec : Free.SimSpec (L.denote M) F}
  {γ' : Γ'} {h : Heap L M} {α : Type} {R : M.V o → α → Prop}

namespace ExprCert

/-- A branch on a known condition whose taken side returns `v`: the
continuation is certified at `v`. -/
theorem ite_value {out : L.Tp} (c : Bool) {t e : Expr L M.V γ out} {v : M.V out}
    (hs : ExprCert spec h (if c then t else e) (fun v' (_ : Unit) => v' = v)
      (pure () : Free F γ' Unit))
    {k : M.V out → Expr L M.V γ o} {t' : Free F γ' α} (hk : ExprCert spec h (k v) R t') :
    ExprCert spec h (.ite c t e k) R t' := by
  have := ite_const (tk := fun _ => t') (k := k) (R := R) c hs fun v' _ hv => by
    subst hv; exact hk
  simpa using this

theorem wrappingAdd {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o}
    {tk : BitVec n → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.add a b)) R (tk (Mavros.add a b))) :
    ExprCert spec h (Expr.wrappingAdd a b k) R (tk (Mavros.add a b)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hsum : a.toNat + b.toNat < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
  refine builtin rfl (builtin rfl (builtin (r := BitVec.ofNat (n + 1) (a.toNat + b.toNat)) ?_
    (builtin (r := a + b) ?_ hk)))
  · simp only [Builtin.denote, IntSemantics.cast]
    refine eval_ok_of_fitU (by simpa [setWidth_succ_toNat] using hsum) ?_
    simp [eval]
  · simp only [Builtin.denote, IntSemantics.cast, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_ofNat_lt hsum, BitVec.toNat_add]

theorem wrappingSub {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o}
    {tk : BitVec n → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.sub a b)) R (tk (Mavros.sub a b))) :
    ExprCert spec h (Expr.wrappingSub a b k) R (tk (Mavros.sub a b)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hpow : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  have ht : (BitVec.ofNat (n + 1) (2 ^ n)).toNat = 2 ^ n := toNat_ofNat_lt (by omega)
  have hu : a.toNat + 2 ^ n < 2 ^ (n + 1) := by omega
  refine builtin rfl (builtin rfl (lit (builtin (r := BitVec.ofNat (n + 1) (a.toNat + 2 ^ n)) ?_
    (builtin (r := BitVec.ofNat (n + 1) (a.toNat + 2 ^ n - b.toNat)) ?_
    (builtin (r := a - b) ?_ hk)))))
  · simp only [Builtin.denote, IntSemantics.cast, Tp.embed]
    refine eval_ok_of_fitU (by omega) ?_
    simp [eval, ht]
  · simp only [Builtin.denote, IntSemantics.cast]
    refine eval_ok_of_fitU (by omega) ?_
    simp only [eval, setWidth_succ_toNat, toNat_ofNat_lt hu]
    rw [if_neg (by omega)]
  · simp only [Builtin.denote, IntSemantics.cast, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), BitVec.toNat_sub]
    congr 1
    omega

theorem wrappingMul {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o}
    {tk : BitVec n → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.mul a b)) R (tk (Mavros.mul a b))) :
    ExprCert spec h (Expr.wrappingMul a b k) R (tk (Mavros.mul a b)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ (2 * n) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul'' ha hb
  refine builtin rfl (builtin rfl (builtin (r := BitVec.ofNat (2 * n) (a.toNat * b.toNat)) ?_
    (builtin (r := a * b) ?_ hk)))
  · simp only [Builtin.denote, IntSemantics.cast]
    refine eval_ok_of_fitU (by simpa [setWidth_double_toNat] using hprod) ?_
    simp only [eval, setWidth_double_toNat]
  · simp only [Builtin.denote, IntSemantics.cast, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_ofNat_lt hprod, BitVec.toNat_mul]

theorem divOrZero {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o}
    {tk : BitVec n → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.div a b)) R (tk (Mavros.div a b))) :
    ExprCert spec h (Expr.divOrZero a b k) R (tk (Mavros.div a b)) := by
  refine lit (builtin rfl (ite_value _ ?_ hk))
  dsimp only [Tp.embed]
  by_cases hb : b = 0
  · subst hb
    have hc : IntSemantics.cmp .eq (0 : BitVec n) 0 = true := by simp [IntSemantics.cmp]
    rw [hc, if_pos rfl]
    exact ret (BitVec.udiv_zero).symm
  · have hc : IntSemantics.cmp .eq b 0 = false := by simpa [IntSemantics.cmp] using hb
    have hb' : b.toNat ≠ 0 := fun h0 => hb (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hd : a.toNat / b.toNat < 2 ^ n := lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    rw [hc, if_neg (by simp)]
    refine builtin (r := a / b) ?_ (ret rfl)
    simp only [Builtin.denote, eval, if_neg hb', fitU, if_pos hd, Except.toOption,
      Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_lt hd, BitVec.toNat_udiv]

theorem remOrSelf {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o}
    {tk : BitVec n → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.rem a b)) R (tk (Mavros.rem a b))) :
    ExprCert spec h (Expr.remOrSelf a b k) R (tk (Mavros.rem a b)) := by
  refine lit (builtin rfl (ite_value _ ?_ hk))
  dsimp only [Tp.embed]
  by_cases hb : b = 0
  · subst hb
    have hc : IntSemantics.cmp .eq (0 : BitVec n) 0 = true := by simp [IntSemantics.cmp]
    rw [hc, if_pos rfl]
    exact ret (BitVec.umod_zero).symm
  · have hc : IntSemantics.cmp .eq b 0 = false := by simpa [IntSemantics.cmp] using hb
    have hb' : b.toNat ≠ 0 := fun h0 => hb (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hd : a.toNat % b.toNat < 2 ^ n := lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
    rw [hc, if_neg (by simp)]
    refine builtin (r := a % b) ?_ (ret rfl)
    simp only [Builtin.denote, eval, if_neg hb', fitU, if_pos hd, Except.toOption,
      Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_lt hd, BitVec.toNat_umod]

/-- Whether a shift amount is below the width, by comparing it against the
width as an `n`-bit literal. -/
private theorem cmp_width {b : BitVec n} :
    IntSemantics.cmp .uLt b (BitVec.ofNat n n) = decide (b.toNat < n) := by
  simp only [IntSemantics.cmp, BitVec.ult_eq_decide]
  rcases n with _ | n
  · simp
  · rw [toNat_ofNat_lt Nat.lt_two_pow_self]

private theorem shiftOrZero {op : IntOp} {f : BitVec n → Nat → BitVec n}
    (hop : ∀ a b : BitVec n, b.toNat < n → eval op a b = .ok (f a b.toNat))
    (hzero : ∀ (a : BitVec n) s, n ≤ s → f a s = 0)
    {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o} {t : Free F γ' α}
    (hk : ExprCert spec h (k (f a b.toNat)) R t) :
    ExprCert spec h (Expr.shiftOrZero op a b k) R t := by
  refine lit (builtin rfl (lit (ite_value _ ?_ hk)))
  dsimp only [Tp.embed]
  rw [cmp_width]
  by_cases hs : b.toNat < n
  · rw [if_pos (by simpa using hs)]
    refine builtin (r := f a b.toNat) ?_ (ret rfl)
    simp [Builtin.denote, hop a b hs, Except.toOption]
  · rw [if_neg (by simpa using hs)]
    exact ret (hzero a _ (by omega)).symm

theorem shiftLeftOrZero {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o}
    {tk : BitVec n → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.shl a b)) R (tk (Mavros.shl a b))) :
    ExprCert spec h (Expr.shiftOrZero .shl a b k) R (tk (Mavros.shl a b)) :=
  shiftOrZero (f := fun a s => a <<< s)
    (fun a b hb => by simp [eval, Nat.not_le.mpr hb])
    (fun _ _ hs => BitVec.shiftLeft_eq_zero hs) hk

theorem shiftRightOrZero {a b : BitVec n} {k : M.V (.int n) → Expr L M.V γ o}
    {tk : BitVec n → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.ushr a b)) R (tk (Mavros.ushr a b))) :
    ExprCert spec h (Expr.shiftOrZero .uShr a b k) R (tk (Mavros.ushr a b)) :=
  shiftOrZero (f := fun a s => a >>> s)
    (fun a b hb => by simp [eval, Nat.not_le.mpr hb])
    (fun _ _ hs => BitVec.ushiftRight_eq_zero hs) hk

theorem ule {a b : BitVec n} {k : M.V .bool → Expr L M.V γ o}
    {tk : Bool → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.ule a b)) R (tk (Mavros.ule a b))) :
    ExprCert spec h (Expr.notLt .uLt a b k) R (tk (Mavros.ule a b)) := by
  refine builtin rfl (builtin (r := decide (a ≤ b)) ?_ hk)
  simp only [Builtin.denote, IntSemantics.cmp, BitVec.ult_eq_decide_lt, Option.some.injEq]
  rw [← decide_not, decide_eq_decide, BitVec.not_lt]

theorem sle {a b : BitVec n} {k : M.V .bool → Expr L M.V γ o}
    {tk : Bool → Free F γ' α}
    (hk : ExprCert spec h (k (Mavros.sle a b)) R (tk (Mavros.sle a b))) :
    ExprCert spec h (Expr.notLt .sLt a b k) R (tk (Mavros.sle a b)) := by
  refine builtin rfl (builtin (r := a.sle b) ?_ hk)
  simp [Builtin.denote, IntSemantics.cmp, BitVec.sle_eq_not_slt]

end ExprCert

end Freigen.Ast
