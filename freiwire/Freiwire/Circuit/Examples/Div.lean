module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

open Freigen

/-!
A division, computed in a hint and checked in constraints: certified by hand
from the certificate rules only, and lifted by the macro, which produces the
same AST. The AST does not depend on the prime or the circuit context; the
certificate holds for all of them.

Then programs that compute with `Cert`s, which the AST erases.
-/

namespace Freiwire.Circuit.Examples.Div

open Ast Lift

variable {P : Nat} [ctx : Context P]

/-- `x / y`, as a witness `q` with `q * y = x`. -/
def srcDiv (xy : ctx.W × ctx.W) : Circuit P ctx.W := do
  let q ← Circuit.hint #v[xy.1, xy.2] fun ins => pure #v[ins[0] * ins[1]⁻¹]
  let _ ← Circuit.assertR1C q[0] xy.2 xy.1
  pure q[0]

abbrev wireTp : Lift.DataTp := .base .wire

abbrev pairTp : Lift.DataTp := .prod wireTp wireTp

/-- The element of `v` at the natural number `i`, as the lift emits it: an
`int 32` literal, then `vecGet`. -/
abbrev vecGetAst {V : language.Tp → Type} {γ : Scope} {o a : language.Tp} (n i : Nat)
    (v : V (.vec n a)) (k : V a → Expr language V γ o) : Expr language V γ o :=
  .lit (.int 32) (BitVec.ofNat 32 i) fun j => .builtin (.vecGet n) h![v, j] k

def divAst {V : language.Tp → Type} : Program language Scope.constraint pairTp wireTp V :=
  .main fun xy =>
    .builtin .fst h![xy] fun x =>
    .builtin .snd h![xy] fun y =>
    .builtin (.vecLit 2) h![x, y] fun xs =>
    .op (L := language) (γ := Scope.constraint) (ConstraintOp.hint 2 1) xs
      (fun _ ins =>
        vecGetAst 2 0 ins fun a =>
        vecGetAst 2 1 ins fun b =>
        .builtin (.prim .fInv) h![b] fun b' =>
        .builtin (.prim .fMul) h![a, b'] fun c =>
        .builtin (.vecLit 1) h![c] fun v => .ret v)
      fun qs =>
    vecGetAst 1 0 qs fun q =>
    .builtin .snd h![xy] fun y =>
    .builtin .fst h![xy] fun x =>
    assertR1CAst q y x fun _ =>
    vecGetAst 1 0 qs fun q' => .ret q'

theorem divCert : ProgramCert (lift P) (fun _ => Rep.self (P := P) wireTp) divAst (srcDiv (P := P)) := by
  refine .of_progCert <| .main (fun xy _ hxy => ?_)
  subst hxy
  refine ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint) (o := .base .wire)
    (R := Eq) (b := .fst (a := Tp.wire) (b := Tp.wire)) (args := h![xy]) (r := xy.1) rfl ?_
  refine ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint) (o := .base .wire)
    (R := Eq) (b := .snd (a := Tp.wire) (b := Tp.wire)) (args := h![xy]) (r := xy.2) rfl ?_
  refine ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint) (o := .base .wire)
    (R := Eq) (b := .vecLit 2) (args := h![xy.1, xy.2]) (r := #v[xy.1, xy.2]) rfl ?_
  refine Rules.hint (n := 2) (m := 1) (args := #v[xy.1, xy.2])
    (body := fun ins =>
      vecGetAst 2 0 ins fun a =>
      vecGetAst 2 1 ins fun b =>
      .builtin (.prim .fInv) h![b] fun b' =>
      .builtin (.prim .fMul) h![a, b'] fun c =>
      .builtin (.vecLit 1) h![c] fun v => .ret v)
    (src := fun (ins : Vector (ZMod P) 2) => pure #v[ins[0] * ins[1]⁻¹])
    (k := fun qs =>
      vecGetAst 1 0 qs fun q =>
      .builtin .snd h![xy] fun y =>
      .builtin .fst h![xy] fun x =>
      assertR1CAst q y x fun _ =>
      vecGetAst 1 0 qs fun q' => .ret q')
    (tk := fun qs => Circuit.assertR1C qs[0] xy.2 xy.1 >>= fun _ => pure qs[0])
    (fun (ins : Vector (ZMod P) 2) => ?_) fun (qs : Vector ctx.W 1) => ?_
  · refine ExprCert.vecGetNat (spec := simSpec P) (γ := Scope.hint) (o := .vec 1 (.base .field))
      (R := Eq) (a := Tp.field) (n := 2) (i := 0) (Builtin.denote_vecGet (by decide)) ?_
    refine ExprCert.vecGetNat (spec := simSpec P) (γ := Scope.hint) (o := .vec 1 (.base .field))
      (R := Eq) (a := Tp.field) (n := 2) (i := 1) (Builtin.denote_vecGet (by decide)) ?_
    refine ExprCert.builtin (spec := simSpec P) (γ := Scope.hint) (o := .vec 1 (.base .field))
      (R := Eq) (b := .prim .fInv) (r := (ins[1]⁻¹ : ZMod P)) rfl ?_
    refine ExprCert.builtin (spec := simSpec P) (γ := Scope.hint) (o := .vec 1 (.base .field))
      (R := Eq) (b := .prim .fMul) (r := ins[0] * ins[1]⁻¹) rfl ?_
    exact ExprCert.builtin (spec := simSpec P) (γ := Scope.hint) (o := .vec 1 (.base .field))
      (R := Eq) (b := .vecLit 1) (r := #v[ins[0] * ins[1]⁻¹]) rfl (.ret rfl)
  · refine ExprCert.vecGetNat (spec := simSpec P) (γ := Scope.constraint) (o := .base .wire)
      (R := Eq) (a := Tp.wire) (n := 1) (i := 0) (Builtin.denote_vecGet (by decide)) ?_
    refine ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint) (o := .base .wire)
      (R := Eq) (b := .snd (a := Tp.wire) (b := Tp.wire)) (args := h![xy]) (r := xy.2) rfl ?_
    refine ExprCert.builtin (spec := simSpec P) (γ := Scope.constraint) (o := .base .wire)
      (R := Eq) (b := .fst (a := Tp.wire) (b := Tp.wire)) (args := h![xy]) (r := xy.1) rfl ?_
    refine Rules.assertR1C fun _ _ => ?_
    exact ExprCert.vecGetNat (spec := simSpec P) (γ := Scope.constraint) (o := .base .wire)
      (R := Eq) (a := Tp.wire) (n := 1) (i := 0) (Builtin.denote_vecGet (by decide)) (.ret rfl)

/--
info: 'Freiwire.Circuit.Examples.Div.divCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms divCert

/--
info: (program
  (main constraint (v0 (prod wire wire)) wire
    (let v1 wire (fst v0))
    (let v2 wire (snd v0))
    (let v3 (vec 2 wire) (vecLit v1 v2))
    (let v4 (vec 1 wire)
      (op (hint 2 1) v3
        (block body hint (v5 (vec 2 field))
          (let v6 (int 32) (lit 0))
          (let v7 field (vecGet v5 v6))
          (let v8 (int 32) (lit 1))
          (let v9 field (vecGet v5 v8))
          (let v10 field (op fInv v9))
          (let v11 field (op fMul v7 v10))
          (let v12 (vec 1 field) (vecLit v11))
          (ret v12))))
    (let v13 (int 32) (lit 0))
    (let v14 wire (vecGet v4 v13))
    (let v15 wire (snd v0))
    (let v16 wire (fst v0))
    (let v17 (prod wire wire) (pair v15 v16))
    (let v18 (prod wire (prod wire wire)) (pair v14 v17))
    (let v19 unit (op assertR1C v18))
    (let v20 (int 32) (lit 0))
    (let v21 wire (vecGet v4 v20))
    (ret v21)))
-/
#guard_msgs in #eval IO.println (divAst (V := fun _ => String)).pretty

/-! ## Lifted by the macro -/

lift_program liftedDiv := srcDiv via lift

/--
info: Freiwire.Circuit.Examples.Div.liftedDiv.cert (P : ℕ) [ctx : Context P] :
  ProgramCert (lift P) (fun xy => Rep.self (DataTp.base Base.wire)) (fun {V} => liftedDiv.ast) srcDiv
-/
#guard_msgs in #check liftedDiv.cert

/-- info: 'Freiwire.Circuit.Examples.Div.liftedDiv.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedDiv.cert

/-- The macro's AST is the hand-written one. -/
example : @liftedDiv.ast = @divAst := rfl

/-! ## More programs -/

/-- A hint returning two witnesses, field and wire arithmetic, a `let` used twice, and
a range check whose result is ignored. -/
def srcMore (x : ctx.W) : Circuit P ctx.W := do
  let ys ← Circuit.hint #v[x] fun ins => do
    let a := ins[0] * ins[0] + ins[0]
    let b := -ins[0]
    pure #v[a, b]
  let s := ys[0] - ys[1] + x
  let _ ← Circuit.rangeCheck 8 s
  pure (-s)

lift_program liftedMore := srcMore via lift

/--
info: Freiwire.Circuit.Examples.Div.liftedMore.cert (P : ℕ) [ctx : Context P] :
  ProgramCert (lift P) (fun x => Rep.self (DataTp.base Base.wire)) (fun {V} => liftedMore.ast) srcMore
-/
#guard_msgs in #check liftedMore.cert

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (vec 1 wire) (vecLit v0))
    (let v2 (vec 2 wire)
      (op (hint 1 2) v1
        (block body hint (v3 (vec 1 field))
          (let v4 (int 32) (lit 0))
          (let v5 field (vecGet v3 v4))
          (let v6 field (op fMul v5 v5))
          (let v7 (int 32) (lit 0))
          (let v8 field (vecGet v3 v7))
          (let v9 field (op fAdd v6 v8))
          (let v10 (int 32) (lit 0))
          (let v11 field (vecGet v3 v10))
          (let v12 field (op fNeg v11))
          (let v13 (vec 2 field) (vecLit v9 v12))
          (ret v13))))
    (let v14 (int 32) (lit 0))
    (let v15 wire (vecGet v2 v14))
    (let v16 (int 32) (lit 1))
    (let v17 wire (vecGet v2 v16))
    (let v18 wire (op wSub v15 v17))
    (let v19 wire (op wAdd v18 v0))
    (let v20 unit (op (rangeCheck 8) v19))
    (let v21 wire (op wNeg v19))
    (ret v21)))
-/
#guard_msgs in #eval IO.println (liftedMore.ast (V := fun _ => String)).pretty

/-- A hint returning six witnesses: vector literals have no length limit. -/
def srcSix (x : ctx.W) : Circuit P ctx.W := do
  let ys ← Circuit.hint #v[x, x + x] fun ins =>
    pure #v[ins[0], ins[1], ins[0] * ins[1], -ins[0], ins[1] - ins[0], ins[0] + ins[1]]
  pure (ys[0] + ys[5])

lift_program liftedSix := srcSix via lift

/-- info: 'Freiwire.Circuit.Examples.Div.liftedSix.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSix.cert

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 wire (op wAdd v0 v0))
    (let v2 (vec 2 wire) (vecLit v0 v1))
    (let v3 (vec 6 wire)
      (op (hint 2 6) v2
        (block body hint (v4 (vec 2 field))
          (let v5 (int 32) (lit 0))
          (let v6 field (vecGet v4 v5))
          (let v7 (int 32) (lit 1))
          (let v8 field (vecGet v4 v7))
          (let v9 (int 32) (lit 0))
          (let v10 field (vecGet v4 v9))
          (let v11 (int 32) (lit 1))
          (let v12 field (vecGet v4 v11))
          (let v13 field (op fMul v10 v12))
          (let v14 (int 32) (lit 0))
          (let v15 field (vecGet v4 v14))
          (let v16 field (op fNeg v15))
          (let v17 (int 32) (lit 1))
          (let v18 field (vecGet v4 v17))
          (let v19 (int 32) (lit 0))
          (let v20 field (vecGet v4 v19))
          (let v21 field (op fSub v18 v20))
          (let v22 (int 32) (lit 0))
          (let v23 field (vecGet v4 v22))
          (let v24 (int 32) (lit 1))
          (let v25 field (vecGet v4 v24))
          (let v26 field (op fAdd v23 v25))
          (let v27 (vec 6 field) (vecLit v6 v8 v13 v16 v21 v26))
          (ret v27))))
    (let v28 (int 32) (lit 0))
    (let v29 wire (vecGet v3 v28))
    (let v30 (int 32) (lit 5))
    (let v31 wire (vecGet v3 v30))
    (let v32 wire (op wAdd v29 v31))
    (ret v32)))
-/
#guard_msgs in #eval IO.println (liftedSix.ast (V := fun _ => String)).pretty

/-! ## Computing with certificates

Certificates are erased: a source may keep them, transform them and return
them, and the AST computes with their representatives. -/

/-- A boolean wire, returned with its certificate rephrased by `Cert.map`. -/
def srcBool (x : ctx.W) : Circuit P (CertW (P := P) fun b ρ => ρ b = ρ b * ρ b) := do
  let bs ← Circuit.hint #v[x] fun ins => pure #v[ins[0] * ins[0]]
  let b := bs[0]
  let c ← Circuit.assertR1C b b b
  let c' : Cert (fun ρ => ρ b = ρ b * ρ b) := Cert.map (fun _ h => h.symm) c
  pure ⟨b, c'⟩

lift_program liftedBool := srcBool via lift

/-- The result is a `CertW`, represented by its wire: the AST returns the
wire of the source's `CertW`. -/
example (P : Nat) [Context P] :
    ProgramCert (lift P) (fun _ => Rep.certW (P := P) fun b ρ => ρ b = ρ b * ρ b) liftedBool.ast
      (srcBool (P := P)) :=
  liftedBool.cert P

/-- info: 'Freiwire.Circuit.Examples.Div.liftedBool.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedBool.cert

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (vec 1 wire) (vecLit v0))
    (let v2 (vec 1 wire)
      (op (hint 1 1) v1
        (block body hint (v3 (vec 1 field))
          (let v4 (int 32) (lit 0))
          (let v5 field (vecGet v3 v4))
          (let v6 field (op fMul v5 v5))
          (let v7 (vec 1 field) (vecLit v6))
          (ret v7))))
    (let v8 (int 32) (lit 0))
    (let v9 wire (vecGet v2 v8))
    (let v10 (prod wire wire) (pair v9 v9))
    (let v11 (prod wire (prod wire wire)) (pair v9 v10))
    (let v12 unit (op assertR1C v11))
    (ret v9)))
-/
#guard_msgs in #eval IO.println (liftedBool.ast (V := fun _ => String)).pretty

/-- A certificate about a computed wire, returned with it. -/
def srcSumCert (x : ctx.W) : Circuit P (CertW (P := P) fun r => R1CSAssertion r r r) := do
  let w := x + x
  let c ← Circuit.assertR1C w w w
  pure ⟨w, c⟩

lift_program liftedSumCert := srcSumCert via lift

/-- info: 'Freiwire.Circuit.Examples.Div.liftedSumCert.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSumCert.cert

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 wire (op wAdd v0 v0))
    (let v2 (prod wire wire) (pair v1 v1))
    (let v3 (prod wire (prod wire wire)) (pair v1 v2))
    (let v4 unit (op assertR1C v3))
    (ret v1)))
-/
#guard_msgs in #eval IO.println (liftedSumCert.ast (V := fun _ => String)).pretty


/-- A range-checked wire, used through its value and returned. -/
def srcRange (x : ctx.W) : Circuit P (WUInt P 8) := do
  let w ← Circuit.rangeCheck 8 x
  let y := w.val + w.val
  let _ ← Circuit.assertR1C y y w.val
  pure w

lift_program liftedRange := srcRange via lift

/--
info: Freiwire.Circuit.Examples.Div.liftedRange.cert (P : ℕ) [ctx : Context P] :
  ProgramCert (lift P) (fun x => Rep.certW (RangeAssertion 8)) (fun {V} => liftedRange.ast) srcRange
-/
#guard_msgs in #check liftedRange.cert

/-- info: 'Freiwire.Circuit.Examples.Div.liftedRange.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedRange.cert

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 unit (op (rangeCheck 8) v0))
    (let v2 wire (op wAdd v0 v0))
    (let v3 (prod wire wire) (pair v2 v0))
    (let v4 (prod wire (prod wire wire)) (pair v2 v3))
    (let v5 unit (op assertR1C v4))
    (ret v0)))
-/
#guard_msgs in #eval IO.println (liftedRange.ast (V := fun _ => String)).pretty

/-- Helpers taking and returning `WUInt`s: their function certificates erase
them to their wires, and the AST passes the wires. -/
def checkByte (x : ctx.W) : Circuit P (WUInt P 8) := Circuit.rangeCheck 8 x

def double (w : WUInt P 8) : Circuit P ctx.W := pure (w.val + w.val)

def srcHelpers (x : ctx.W) : Circuit P ctx.W := do
  let w ← checkByte x
  double w

lift_program liftedHelpers := srcHelpers via lift using [checkByte, double]

/-- info: 'Freiwire.Circuit.Examples.Div.liftedHelpers.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedHelpers.cert

/--
info: (program
  (define f0 constraint (v1 wire) wire
    (let v2 unit (op (rangeCheck 8) v1))
    (ret v1))
  (define f3 constraint (v4 wire) wire (let v5 wire (op wAdd v4 v4)) (ret v5))
  (main constraint (v6 wire) wire
    (let v7 wire (app f0 v6))
    (let v8 wire (app f3 v7))
    (ret v8)))
-/
#guard_msgs in #eval IO.println (liftedHelpers.ast (V := fun _ => String)).pretty

/-! ## Results that depend on the argument -/

/-- A gadget whose certificate is about its argument. -/
def srcDependent (x : ctx.W) : Circuit P (CertW (P := P) fun r => R1CSAssertion x x r) := do
  let c ← Circuit.assertR1C x x x
  pure ⟨x, c⟩

lift_program liftedDependent := srcDependent via lift

/-! The source's result type, and so its representation, depends on the input; it is
erased to the wire. -/

/--
info: Freiwire.Circuit.Examples.Div.liftedDependent.cert (P : ℕ) [ctx : Context P] :
  ProgramCert (lift P) (fun x => Rep.certW fun r => R1CSAssertion x x r) (fun {V} => liftedDependent.ast) srcDependent
-/
#guard_msgs in #check liftedDependent.cert

/-- As a helper, called on its own result. -/
def srcUseDependent (x : ctx.W) : Circuit P ctx.W := do
  let w ← srcDependent x
  let w' ← srcDependent w.val
  pure (w.val + w'.val)

lift_program liftedUseDependent := srcUseDependent via lift using [srcDependent]

/--
info: Freiwire.Circuit.Examples.Div.liftedUseDependent.cert (P : ℕ) [ctx : Context P] :
  ProgramCert (lift P) (fun x => Rep.self (DataTp.base Base.wire)) (fun {V} => liftedUseDependent.ast) srcUseDependent
-/
#guard_msgs in #check liftedUseDependent.cert

/-- info: 'Freiwire.Circuit.Examples.Div.liftedUseDependent.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedUseDependent.cert

/--
info: (program
  (define f0 constraint (v1 wire) wire
    (let v2 (prod wire wire) (pair v1 v1))
    (let v3 (prod wire (prod wire wire)) (pair v1 v2))
    (let v4 unit (op assertR1C v3))
    (ret v1))
  (main constraint (v5 wire) wire
    (let v6 wire (app f0 v5))
    (let v7 wire (app f0 v6))
    (let v8 wire (op wAdd v6 v7))
    (ret v8)))
-/
#guard_msgs in #eval IO.println (liftedUseDependent.ast (V := fun _ => String)).pretty

/-! ## Branches -/

/-- A branch on a boolean input, joined before an assertion. -/
def srcSelect (p : ctx.W × Bool) : Circuit P ctx.W := do
  let w ← if p.2 then pure (p.1 + p.1) else pure p.1
  let _ ← Circuit.assertR1C w w w
  pure w

lift_program liftedSelect := srcSelect via lift

/-- info: 'Freiwire.Circuit.Examples.Div.liftedSelect.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSelect.cert

/--
info: (program
  (main constraint (v0 (prod wire bool)) wire
    (let f1 (fn wire wire)
      (fun (v2 wire)
        (let v3 (prod wire wire) (pair v2 v2))
        (let v4 (prod wire (prod wire wire)) (pair v2 v3))
        (let v5 unit (op assertR1C v4))
        (ret v2)))
    (let v6 bool (snd v0))
    (let v7 wire
      (if v6
        (do
          (let v8 wire (fst v0))
          (let v9 wire (op wAdd v8 v8))
          (let v10 wire (app f1 v9))
          (ret v10))
        (do (let v11 wire (fst v0)) (let v12 wire (app f1 v11)) (ret v12))))
    (ret v7)))
-/
#guard_msgs in #eval IO.println (liftedSelect.ast (V := fun _ => String)).pretty

/-! ## Arrays after assertions

The second access is in the continuation of an assertion, whose certificate
may not exist; its bounds proof is the bounds check. -/

def srcCertGet (p : Array ctx.W × BitVec 32) : Circuit P Unit :=
  if h : p.2 < BitVec.ofNat 32 p.1.size then do
    let w := p.1[p.2.toNat]'(Ast.toNat_lt_size h)
    let _ ← Circuit.assertR1C w w w
    let v := p.1[p.2.toNat]'(Ast.toNat_lt_size h)
    let _ ← Circuit.assertR1C v v w
    pure ()
  else pure ()

lift_program liftedCertGet := srcCertGet via lift

/-- info: 'Freiwire.Circuit.Examples.Div.liftedCertGet.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedCertGet.cert

/--
info: (program
  (main constraint (v0 (prod (array wire) (int 32))) unit
    (let v1 (int 32) (snd v0))
    (let v2 (array wire) (fst v0))
    (let v3 (int 32) (arrLen v2))
    (let v4 bool (bvULt v1 v3))
    (let v5 unit
      (if v4
        (do
          (let v6 (array wire) (fst v0))
          (let v7 wire (arrGet v6 v1))
          (let v8 (prod wire wire) (pair v7 v7))
          (let v9 (prod wire (prod wire wire)) (pair v7 v8))
          (let v10 unit (op assertR1C v9))
          (let v11 (array wire) (fst v0))
          (let v12 wire (arrGet v11 v1))
          (let v13 (prod wire wire) (pair v12 v7))
          (let v14 (prod wire (prod wire wire)) (pair v12 v13))
          (let v15 unit (op assertR1C v14))
          (let v16 unit (lit ()))
          (ret v16))
        (do (let v17 unit (lit ())) (ret v17))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (liftedCertGet.ast (V := fun _ => String)).pretty

/-! ## Proofs through certificates -/

/-- A bounds proof that mentions a certificate it does not need. -/
theorem boundWith {A : Assertion (ZMod P) ctx.W ctx.WI} (_ : Cert A) {i : BitVec 32} {xs : Array ctx.W}
    (h : i < BitVec.ofNat 32 xs.size) : i.toNat < xs.size :=
  Ast.toNat_lt_size h

/-- The second access is proved in bounds through the certificate `c`. The
continuation is only certified where `c` exists, so it may use it. -/
def srcCertBound (p : Array ctx.W × BitVec 32) : Circuit P Unit :=
  if h : p.2 < BitVec.ofNat 32 p.1.size then do
    let w := p.1[p.2.toNat]'(Ast.toNat_lt_size h)
    let c ← Circuit.assertR1C w w w
    let v := p.1[p.2.toNat]'(boundWith c h)
    let _ ← Circuit.assertR1C v v v
    pure ()
  else pure ()

lift_program liftedCertBound := srcCertBound via lift

/-- info: 'Freiwire.Circuit.Examples.Div.liftedCertBound.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedCertBound.cert

/-! ## Rejected sources -/

-- A hint can only return field elements: anything else is a type error.
/--
error: Application type mismatch: The argument
  3
has type
  ℕ
but is expected to have type
  Vector (ZMod P) 1
in the application
  pure 3
-/
#guard_msgs in
example (x : ctx.W) : Circuit P (Vector ctx.W 1) :=
  Circuit.hint #v[x] fun _ => pure (3 : Nat)

/-! ## Field numerals -/

/-- Numerals are `fLit`s, `0` and `1` included. -/
def srcLits (x : ctx.W) : Circuit P ctx.W := do
  let q ← Circuit.hint #v[x] fun ins => pure #v[ins[0] * 2 + 1 - 0]
  pure q[0]

lift_program liftedLits := srcLits via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (vec 1 wire) (vecLit v0))
    (let v2 (vec 1 wire)
      (op (hint 1 1) v1
        (block body hint (v3 (vec 1 field))
          (let v4 (int 32) (lit 0))
          (let v5 field (vecGet v3 v4))
          (let v6 field (op (fLit 2)))
          (let v7 field (op fMul v5 v6))
          (let v8 field (op (fLit 1)))
          (let v9 field (op fAdd v7 v8))
          (let v10 field (op (fLit 0)))
          (let v11 field (op fSub v9 v10))
          (let v12 (vec 1 field) (vecLit v11))
          (ret v12))))
    (let v13 (int 32) (lit 0))
    (let v14 wire (vecGet v2 v13))
    (ret v14)))
-/
#guard_msgs in #eval IO.println (liftedLits.ast (V := fun _ => String)).pretty

/-! ## Division

`x⁻¹` is `fInv` (with `0⁻¹ = 0`); `Circuit.fdiv a b h`, division by `b ≠ 0`
with its proof, is `fDiv`. -/

def srcFDiv (x : ctx.W) : Circuit P ctx.W := do
  let q ← Circuit.hint #v[x] fun ins =>
    if h : ins[0] = 0 then pure #v[ins[0]⁻¹] else pure #v[Circuit.fdiv 1 ins[0] h]
  pure q[0]

lift_program liftedFDiv := srcFDiv via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (vec 1 wire) (vecLit v0))
    (let v2 (vec 1 wire)
      (op (hint 1 1) v1
        (block body hint (v3 (vec 1 field))
          (let v4 (int 32) (lit 0))
          (let v5 field (vecGet v3 v4))
          (let v6 field (op (fLit 0)))
          (let v7 bool (op fEq v5 v6))
          (let v8 (vec 1 field)
            (if v7
              (do
                (let v9 field (op fInv v5))
                (let v10 (vec 1 field) (vecLit v9))
                (ret v10))
              (do
                (let v11 field (op (fLit 1)))
                (let v12 field (op fDiv v11 v5))
                (let v13 (vec 1 field) (vecLit v12))
                (ret v13))))
          (ret v8))))
    (let v14 (int 32) (lit 0))
    (let v15 wire (vecGet v2 v14))
    (ret v15)))
-/
#guard_msgs in #eval IO.println (liftedFDiv.ast (V := fun _ => String)).pretty

end Freiwire.Circuit.Examples.Div
