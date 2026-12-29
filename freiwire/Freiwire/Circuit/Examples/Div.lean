module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

set_option linter.concreteInstances false

open Freigen

/-!
A division, computed in a hint and checked by an assertion, lifted by the
macro. Then programs that compute with certificates, which the AST erases,
and other shapes the macro handles. Field circuits assume a native prime.
-/

namespace Freiwire.Circuit.Examples.Div

open Ast Lift

variable [ctx : Context]

section Field

variable [Prime]

/-- `x / y`, as a witness `q` with `q * y = x`. -/
def srcDiv (xy : NF × NF) : Circuit NF := do
  let q ← hint do
    let a ← readF xy.1
    let b ← readF xy.2
    pure (a * b⁻¹)
  let _ ← assertEqF (q * xy.2) xy.1
  pure q

lift_program liftedDiv := srcDiv via lift

/--
info: Freiwire.Circuit.Examples.Div.liftedDiv.cert [ctx : Context] [Prime] :
  ProgramCert lift Eq (fun xy => Eq) (fun {V} => liftedDiv.ast) srcDiv
-/
#guard_msgs in #check liftedDiv.cert

/--
info: 'Freiwire.Circuit.Examples.Div.liftedDiv.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedDiv.cert

/--
info: (program
  (main constraint (v0 (prod fwire fwire)) fwire
    (let v1 unit (lit ()))
    (let v2 fwire
      (op (hint fwire) v1
        (block body hint (v3 unit)
          (let v4 fwire (fst v0))
          (let v5 field (op readF v4))
          (let v6 fwire (snd v0))
          (let v7 field (op readF v6))
          (let v8 field (op fInv v7))
          (let v9 field (op fMul v5 v8))
          (ret v9))))
    (let v10 fwire (snd v0))
    (let v11 fwire (op nfMul v2 v10))
    (let v12 fwire (fst v0))
    (let v13 (prod fwire fwire) (pair v11 v12))
    (let v14 unit (op assertEqF v13))
    (ret v2)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedDiv.ast)

/-! ### By hand

The same AST, written out, and its certificate from the rules alone. -/

abbrev nfTp : Lift.DataTp := .base (.wit .nf)

def divAst {V : language.Tp → Type} : Program language Scope.constraint (.prod nfTp nfTp) nfTp V :=
  .main fun xy =>
    .lit .unit () fun u =>
    .op (L := language) (γ := Scope.constraint) (ConstraintOp.hint (.ty .nf)) u
      (fun _ _ =>
        .builtin .fst h![xy] fun x =>
        .op (L := language) (γ := Scope.hint) HintOp.readF x (fun b => Empty.elim b) fun a =>
        .builtin .snd h![xy] fun y =>
        .op (L := language) (γ := Scope.hint) HintOp.readF y (fun b => Empty.elim b) fun b =>
        .builtin (.prim .fInv) h![b] fun b' =>
        .builtin (.prim .fMul) h![a, b'] fun c => .ret c)
      fun q =>
    .builtin .snd h![xy] fun y =>
    .builtin (.prim (.op .nfMul)) h![q, y] fun qy =>
    .builtin .fst h![xy] fun x =>
    assertEqFAst qy x fun _ => .ret q

/-- The macro's AST is the hand-written one. -/
example : @liftedDiv.ast = @divAst := rfl

theorem divCert : ProgramCert lift Eq (fun _ => Eq) divAst srcDiv := by
  refine .of_progCert <| .main (fun xy _ hxy => ?_)
  subst hxy
  refine Rules.hint (sh := .ty .nf)
    (body := fun _ =>
      .builtin .fst h![xy] fun x =>
      .op (L := language) (γ := Scope.hint) HintOp.readF x (fun b => Empty.elim b) fun a =>
      .builtin .snd h![xy] fun y =>
      .op (L := language) (γ := Scope.hint) HintOp.readF y (fun b => Empty.elim b) fun b =>
      .builtin (.prim .fInv) h![b] fun b' =>
      .builtin (.prim .fMul) h![a, b'] fun c => .ret c)
    (k := fun q =>
      .builtin .snd h![xy] fun y =>
      .builtin (.prim (.op .nfMul)) h![q, y] fun qy =>
      .builtin .fst h![xy] fun x =>
      assertEqFAst qy x fun _ => .ret q)
    (fun _ => ?_) (fun (q : NF) => ?_)
  · refine ExprCert.builtin (spec := simSpec) (γ := Scope.hint) (o := .base .field) (R := Eq)
      (b := .fst (a := nfTp.val) (b := nfTp.val)) (args := h![xy]) (r := xy.1) rfl ?_
    refine Rules.readF fun (a : ZMod ctx.P) => ?_
    refine ExprCert.builtin (spec := simSpec) (γ := Scope.hint) (o := .base .field) (R := Eq)
      (b := .snd (a := nfTp.val) (b := nfTp.val)) (args := h![xy]) (r := xy.2) rfl ?_
    refine Rules.readF fun (b : ZMod ctx.P) => ?_
    refine ExprCert.builtin (spec := simSpec) (γ := Scope.hint) (o := .base .field) (R := Eq)
      (b := .prim Prim.fInv) (args := h![b]) (r := (b⁻¹ : ZMod ctx.P)) rfl ?_
    exact ExprCert.builtin (spec := simSpec) (γ := Scope.hint) (o := .base .field) (R := Eq)
      (b := .prim Prim.fMul) (args := h![a, (b⁻¹ : ZMod ctx.P)]) (r := a * b⁻¹) rfl (.ret rfl)
  · refine ExprCert.builtin (spec := simSpec) (γ := Scope.constraint) (o := nfTp.val)
      (b := .snd (a := nfTp.val) (b := nfTp.val)) (args := h![xy]) (r := xy.2) rfl ?_
    refine ExprCert.builtin (spec := simSpec) (γ := Scope.constraint) (o := nfTp.val)
      (b := .prim (Prim.op .nfMul)) (args := h![q, xy.2]) (r := q * (show NF from xy.2)) rfl ?_
    refine ExprCert.builtin (spec := simSpec) (γ := Scope.constraint) (o := nfTp.val)
      (b := .fst (a := nfTp.val) (b := nfTp.val)) (args := h![xy]) (r := xy.1) rfl ?_
    exact Rules.assertEqF fun _ _ => .ret rfl

/--
info: 'Freiwire.Circuit.Examples.Div.divCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms divCert

/-! ## More programs -/

/-- A hint returning two witnesses, field and witness arithmetic, a `let` used twice,
and a range check whose result is ignored. -/
def srcMore (x : NF) : Circuit NF := do
  let ys ← hint do
    let v ← readF x
    let a := v * v + v
    pure (a, -v)
  let s := ys.1 - ys.2 + x
  let _ ← NF.toWI 8 s
  pure (-s)

lift_program liftedMore := srcMore via lift

/--
info: 'Freiwire.Circuit.Examples.Div.liftedMore.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedMore.cert

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 unit (lit ()))
    (let v2 (prod fwire fwire)
      (op (hint (prod fwire fwire)) v1
        (block body hint (v3 unit)
          (let v4 field (op readF v0))
          (let v5 field (op fMul v4 v4))
          (let v6 field (op fAdd v5 v4))
          (let v7 field (op fNeg v4))
          (let v8 (prod field field) (pair v6 v7))
          (ret v8))))
    (let v9 fwire (fst v2))
    (let v10 fwire (snd v2))
    (let v11 fwire (op nfSub v9 v10))
    (let v12 fwire (op nfAdd v11 v0))
    (let v13 (wint 8) (op (checked (toWI 8)) v12))
    (let v14 fwire (op nfNeg v12))
    (ret v14)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedMore.ast)

/-- A hint returning six witnesses, as a vector. -/
def srcSix (x : NF) : Circuit NF := do
  let ys ← hint do
    let a ← readF x
    let b ← readF (x + x)
    pure #v[a, b, a * b, -a, b - a, a + b]
  pure (ys[0] + ys[5])

lift_program liftedSix := srcSix via lift

/--
info: 'Freiwire.Circuit.Examples.Div.liftedSix.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSix.cert

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 unit (lit ()))
    (let v2 (vec 6 fwire)
      (op (hint (vec 6 fwire)) v1
        (block body hint (v3 unit)
          (let v4 field (op readF v0))
          (let v5 fwire (op nfAdd v0 v0))
          (let v6 field (op readF v5))
          (let v7 field (op fMul v4 v6))
          (let v8 field (op fNeg v4))
          (let v9 field (op fSub v6 v4))
          (let v10 field (op fAdd v4 v6))
          (let v11 (vec 6 field) (vecLit v4 v6 v7 v8 v9 v10))
          (ret v11))))
    (let v12 (int 32) (lit 0))
    (let v13 fwire (vecGet v2 v12))
    (let v14 (int 32) (lit 5))
    (let v15 fwire (vecGet v2 v14))
    (let v16 fwire (op nfAdd v13 v15))
    (ret v16)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedSix.ast)

/-! ## Computing with certificates

Certificates are erased: a source may keep them, transform them and return
them, and the AST computes with their representatives. -/

/-- A boolean witness, returned with its certificate rephrased by `Cert.map`. -/
def srcBool (x : NF) : Circuit (CertW .nf fun b ρ => ρ.val b = ρ.val b * ρ.val b) := do
  let b ← hint do
    let v ← readF x
    pure (v * v)
  let c ← assertEqF (b * b) b
  let c' : Cert (fun ρ => ρ.val b = ρ.val b * ρ.val b) :=
    Cert.map (fun ρ h => by rw [Valuation.val_nfMul] at h; exact h.symm) c
  pure ⟨b, c'⟩

lift_program liftedBool := srcBool via lift

/--
info: Freiwire.Circuit.Examples.Div.liftedBool.cert [ctx : Context] [Prime] :
  ProgramCert lift Eq (fun x v a => v = lift.erase (Rep.certW Ty.nf fun b ρ => ρ.val b = ρ.val b * ρ.val b) a)
    (fun {V} => liftedBool.ast) srcBool
-/
#guard_msgs in #check liftedBool.cert

/--
info: 'Freiwire.Circuit.Examples.Div.liftedBool.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedBool.cert

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 unit (lit ()))
    (let v2 fwire
      (op (hint fwire) v1
        (block body hint (v3 unit)
          (let v4 field (op readF v0))
          (let v5 field (op fMul v4 v4))
          (ret v5))))
    (let v6 fwire (op nfMul v2 v2))
    (let v7 (prod fwire fwire) (pair v6 v2))
    (let v8 unit (op assertEqF v7))
    (ret v2)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedBool.ast)

/-- A certificate about a computed witness, returned with it. -/
def srcSumCert (x : NF) : Circuit (CertW .nf fun r ρ => ρ.val (r * r) = ρ.val r) := do
  let w := x + x
  let c ← assertEqF (w * w) w
  pure ⟨w, c⟩

lift_program liftedSumCert := srcSumCert via lift

/--
info: 'Freiwire.Circuit.Examples.Div.liftedSumCert.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSumCert.cert

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 fwire (op nfAdd v0 v0))
    (let v2 fwire (op nfMul v1 v1))
    (let v3 (prod fwire fwire) (pair v2 v1))
    (let v4 unit (op assertEqF v3))
    (ret v1)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedSumCert.ast)

/-- A range-checked witness, used through its value and returned. -/
def srcRange (x : NF) : Circuit (CertW (.wi 8) (CheckedAssertion (.toWI 8) h![x])) := do
  let w ← NF.toWI 8 x
  let y := WI.toNF w.val + WI.toNF w.val
  let _ ← assertEqF (y * y) (WI.toNF w.val)
  pure w

lift_program liftedRange := srcRange via lift

/--
info: Freiwire.Circuit.Examples.Div.liftedRange.cert [ctx : Context] [Prime] :
  ProgramCert lift Eq (fun x v a => v = lift.erase (Rep.certW (Ty.wi 8) (CheckedAssertion (PartialOp.toWI 8) h![x])) a)
    (fun {V} => liftedRange.ast) srcRange
-/
#guard_msgs in #check liftedRange.cert

/--
info: 'Freiwire.Circuit.Examples.Div.liftedRange.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedRange.cert

/--
info: (program
  (main constraint (v0 fwire) (wint 8)
    (let v1 (wint 8) (op (checked (toWI 8)) v0))
    (let v2 fwire (op (toNF 8) v1))
    (let v3 fwire (op nfAdd v2 v2))
    (let v4 fwire (op nfMul v3 v3))
    (let v5 fwire (op (toNF 8) v1))
    (let v6 (prod fwire fwire) (pair v4 v5))
    (let v7 unit (op assertEqF v6))
    (ret v1)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedRange.ast)

/-- Helpers taking and returning certified witnesses: their function certificates
erase them to the witnesses, and the AST passes the witnesses. -/
def checkByte (x : NF) : Circuit (CertW (.wi 8) (CheckedAssertion (.toWI 8) h![x])) :=
  NF.toWI 8 x

def double (w : WI 8) : Circuit NF := pure (w.toNF + w.toNF)

def srcHelpers (x : NF) : Circuit NF := do
  let w ← checkByte x
  double w.val

lift_program liftedHelpers := srcHelpers via lift using [checkByte, double]

/--
info: 'Freiwire.Circuit.Examples.Div.liftedHelpers.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedHelpers.cert

/--
info: (program
  (define f0 constraint (v1 fwire) (wint 8)
    (let v2 (wint 8) (op (checked (toWI 8)) v1))
    (ret v2))
  (define f3 constraint (v4 (wint 8)) fwire
    (let v5 fwire (op (toNF 8) v4))
    (let v6 fwire (op nfAdd v5 v5))
    (ret v6))
  (main constraint (v7 fwire) fwire
    (let v8 (wint 8) (app f0 v7))
    (let v9 fwire (app f3 v8))
    (ret v9)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedHelpers.ast)

/-! ## Results that depend on the argument -/

/-- A gadget whose certificate is about its argument. -/
def srcDependent (x : NF) : Circuit (CertW .nf fun r ρ => ρ.val (x * x) = ρ.val r) := do
  let c ← assertEqF (x * x) x
  pure ⟨x, c⟩

lift_program liftedDependent := srcDependent via lift

/--
info: Freiwire.Circuit.Examples.Div.liftedDependent.cert [ctx : Context] [Prime] :
  ProgramCert lift Eq (fun x v a => v = lift.erase (Rep.certW Ty.nf fun r ρ => ρ.val (x * x) = ρ.val r) a)
    (fun {V} => liftedDependent.ast) srcDependent
-/
#guard_msgs in #check liftedDependent.cert

/-- As a helper, called on its own result. -/
def srcUseDependent (x : NF) : Circuit NF := do
  let w ← srcDependent x
  let w' ← srcDependent w.val
  pure (w.val + w'.val)

lift_program liftedUseDependent := srcUseDependent via lift using [srcDependent]

/--
info: 'Freiwire.Circuit.Examples.Div.liftedUseDependent.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedUseDependent.cert

/--
info: (program
  (define f0 constraint (v1 fwire) fwire
    (let v2 fwire (op nfMul v1 v1))
    (let v3 (prod fwire fwire) (pair v2 v1))
    (let v4 unit (op assertEqF v3))
    (ret v1))
  (main constraint (v5 fwire) fwire
    (let v6 fwire (app f0 v5))
    (let v7 fwire (app f0 v6))
    (let v8 fwire (op nfAdd v6 v7))
    (ret v8)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedUseDependent.ast)

/-! ## Branches -/

/-- A branch on a boolean input, joined before an assertion. -/
def srcSelect (p : NF × Bool) : Circuit NF := do
  let w ← if p.2 then pure (p.1 + p.1) else pure p.1
  let _ ← assertEqF (w * w) w
  pure w

lift_program liftedSelect := srcSelect via lift

/--
info: 'Freiwire.Circuit.Examples.Div.liftedSelect.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSelect.cert

/--
info: (program
  (main constraint (v0 (prod fwire bool)) fwire
    (let v1 bool (snd v0))
    (let v2 fwire
      (if v1
        (do (let v3 fwire (fst v0)) (let v4 fwire (op nfAdd v3 v3)) (ret v4))
        (do (let v5 fwire (fst v0)) (ret v5))))
    (let v6 fwire (op nfMul v2 v2))
    (let v7 (prod fwire fwire) (pair v6 v2))
    (let v8 unit (op assertEqF v7))
    (ret v2)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedSelect.ast)

/-! ## Arrays after assertions

The second access is in the continuation of an assertion, whose certificate
may not exist; its bounds proof is the bounds check. -/

def srcCertGet (p : Array NF × BitVec 32) : Circuit Unit :=
  if h : p.2 < BitVec.ofNat 32 p.1.size then do
    let w := p.1[p.2.toNat]'(Ast.toNat_lt_size h)
    let _ ← assertEqF (w * w) w
    let v := p.1[p.2.toNat]'(Ast.toNat_lt_size h)
    let _ ← assertEqF (v * v) w
    pure ()
  else pure ()

lift_program liftedCertGet := srcCertGet via lift

/--
info: 'Freiwire.Circuit.Examples.Div.liftedCertGet.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedCertGet.cert

/--
info: (program
  (main constraint (v0 (prod (array fwire) (int 32))) unit
    (let v1 (int 32) (snd v0))
    (let v2 (array fwire) (fst v0))
    (let v3 (int 32) (arrLen v2))
    (let v4 bool (bvULt v1 v3))
    (let v5 unit
      (if v4
        (do
          (let v6 (array fwire) (fst v0))
          (let v7 fwire (arrGet v6 v1))
          (let v8 fwire (op nfMul v7 v7))
          (let v9 (prod fwire fwire) (pair v8 v7))
          (let v10 unit (op assertEqF v9))
          (let v11 (array fwire) (fst v0))
          (let v12 fwire (arrGet v11 v1))
          (let v13 fwire (op nfMul v12 v12))
          (let v14 (prod fwire fwire) (pair v13 v7))
          (let v15 unit (op assertEqF v14))
          (let v16 unit (lit ()))
          (ret v16))
        (do (let v17 unit (lit ())) (ret v17))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedCertGet.ast)

/-! ## Proofs through certificates -/

omit [Prime] in
/-- A bounds proof that mentions a certificate it does not need. -/
theorem boundWith {A : Assertion} (_ : Cert A) {i : BitVec 32} {xs : Array NF}
    (h : i < BitVec.ofNat 32 xs.size) : i.toNat < xs.size :=
  Ast.toNat_lt_size h

/-- The second access is proved in bounds through the certificate `c`. The
continuation is only certified where `c` exists, so it may use it. -/
def srcCertBound (p : Array NF × BitVec 32) : Circuit Unit :=
  if h : p.2 < BitVec.ofNat 32 p.1.size then do
    let w := p.1[p.2.toNat]'(Ast.toNat_lt_size h)
    let c ← assertEqF (w * w) w
    let v := p.1[p.2.toNat]'(boundWith c h)
    let _ ← assertEqF (v * v) v
    pure ()
  else pure ()

lift_program liftedCertBound := srcCertBound via lift

/--
info: 'Freiwire.Circuit.Examples.Div.liftedCertBound.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedCertBound.cert

/-! ## Rejected sources -/

-- A hint returns values of witness sorts only: anything else has no shape.
#guard_msgs (drop error) in
example (x : NF) : Circuit NF := do
  let q ← hint (do let _ ← readF x; pure (3 : Nat))
  pure q

/-! ## Field numerals and branches in hints -/

/-- Numerals are `fLit`s, `0` and `1` included. -/
def srcLits (x : NF) : Circuit NF := do
  let q ← hint do
    let v ← readF x
    pure (v * 2 + 1 - 0)
  pure q

lift_program liftedLits := srcLits via lift

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 unit (lit ()))
    (let v2 fwire
      (op (hint fwire) v1
        (block body hint (v3 unit)
          (let v4 field (op readF v0))
          (let v5 field (op (fLit 2)))
          (let v6 field (op fMul v4 v5))
          (let v7 field (op (fLit 1)))
          (let v8 field (op fAdd v6 v7))
          (let v9 field (op (fLit 0)))
          (let v10 field (op fSub v8 v9))
          (ret v10))))
    (ret v2)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedLits.ast)

/-- A branch on a field equality, with its proof. -/
def srcInvOrZero (x : NF) : Circuit NF := do
  let q ← hint do
    let v ← readF x
    if _h : v = 0 then pure 0 else pure v⁻¹
  pure q

lift_program liftedInvOrZero := srcInvOrZero via lift

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 unit (lit ()))
    (let v2 fwire
      (op (hint fwire) v1
        (block body hint (v3 unit)
          (let v4 field (op readF v0))
          (let v5 field (op (fLit 0)))
          (let v6 bool (op fEq v4 v5))
          (let v7 field
            (if v6 (ret v4) (do (let v8 field (op fInv v4)) (ret v8))))
          (ret v7))))
    (ret v2)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedInvOrZero.ast)

end Field

end Freiwire.Circuit.Examples.Div
