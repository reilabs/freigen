import Freigen.Ast.Macro
import Freigen.Ast.Examples.Cert

/-!
Programs lifted by the macro. The four programs of `Examples/Cert.lean` are regenerated and
compared with their hand-written ASTs. Every generated AST is pinned in its
printed form, as are the axioms of the certificates and the errors for
rejected sources.
-/

namespace Freigen.Ast.Examples

/-! ## The hand-certified programs -/

lift_program liftedPoly := srcPoly
lift_program liftedBranch := srcBranch ops [srcPrint]
lift_program liftedHintSquare := srcHintSquare ops [srcHint]
lift_program liftedDoubleTwice := srcDoubleTwice using [srcDouble]

example : ProgramCert (Lift.id language model) (fun _ => .rep (.self _)) liftedPoly.ast srcPoly := liftedPoly.cert

example : @liftedPoly.ast = @poly := rfl
example : @liftedBranch.ast = @branch := rfl
example : @liftedHintSquare.ast = @hintSquare := rfl
example : @liftedDoubleTwice.ast = @doubleTwice := rfl

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (bvMul v0 v0))
    (let v2 (bvAdd v0 v1))
    (ret v2)))
-/
#guard_msgs in #eval IO.println liftedPoly.ast.pretty

/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fun (v2 unit) (let v3 (lit (int 32) 3)) (ret v3)))
    (let v4
      (if v0
        (do
          (let v5 (lit (int 32) 1))
          (let v6 (op print v5))
          (let v7 (app f1 v6))
          (ret v7))
        (do
          (let v8 (lit (int 32) 2))
          (let v9 (op print v8))
          (let v10 (app f1 v9))
          (ret v10))))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedBranch.ast.pretty

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (op hint v0 (block body (v2) (let v3 (bvMul v2 v2)) (ret v3))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedHintSquare.ast.pretty

/--
info: (program
  (define f0 main (v1 (int 32)) (int 32) (let v2 (bvAdd v1 v1)) (ret v2))
  (main main (v3 (int 32)) (int 32)
    (let v4 (app f0 v3))
    (let v5 (app f0 v4))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedDoubleTwice.ast.pretty

/-! ## More programs -/

def srcInput : Src .main (BitVec 32) :=
  Free.op (E := language.denote model) (γ := Scope.main) ⟨MainOp.input, ()⟩ nofun

/-- Maximum of a pair: projections, a comparison, and a branch. -/
def srcMax (p : UInt32 × UInt32) : Src .main UInt32 :=
  if decide (p.1 < p.2) then pure p.2 else pure p.1

lift_program liftedMax := srcMax

/--
info: (program
  (main main (v0 (prod (int 32) (int 32))) (int 32)
    (let v1 (fst v0))
    (let v2 (snd v0))
    (let v3 (ULt v1 v2))
    (let v4
      (if v3 (do (let v5 (snd v0)) (ret v5)) (do (let v6 (fst v0)) (ret v6))))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedMax.ast.pretty

def srcInc (x : UInt32) : Src .main UInt32 := pure (x + 1)

def srcIncTwice (x : UInt32) : Src .main UInt32 := do
  let y ← srcInc x
  srcInc y

/-- A chain of helpers, one calling another. -/
def srcChain (x : UInt32) : Src .main UInt32 := do
  let y ← srcIncTwice x
  let z ← srcInc y
  pure (y * z)

lift_program liftedChain := srcChain using [srcInc, srcIncTwice]

/--
info: (program
  (define f0 main (v1 (int 32)) (int 32)
    (let v2 (lit (int 32) 1))
    (let v3 (bvAdd v1 v2))
    (ret v3))
  (define f4 main (v5 (int 32)) (int 32)
    (let v6 (app f0 v5))
    (let v7 (app f0 v6))
    (ret v7))
  (main main (v8 (int 32)) (int 32)
    (let v9 (app f4 v8))
    (let v10 (app f0 v9))
    (let v11 (bvMul v9 v10))
    (ret v11)))
-/
#guard_msgs in #eval IO.println liftedChain.ast.pretty

/-- Effects inside branches, a block, and sequential branches. -/
def srcLog (x : UInt32) : Src .main UInt32 := do
  if x == 0 then srcPrint 0 else srcPrint x.toBitVec
  let y ← srcHint x.toBitVec fun v => pure (v * v)
  if decide (y < 100) then srcPrint y else pure ()
  pure (UInt32.ofBitVec y)

lift_program liftedLog := srcLog ops [srcPrint, srcHint]

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let f1
      (fun (v2 unit)
        (let v3 (op hint v0 (block body (v4) (let v5 (bvMul v4 v4)) (ret v5))))
        (let f6 (fun (v7 unit) (ret v3)))
        (let v8 (lit (int 32) 100))
        (let v9 (ULt v3 v8))
        (let v10
          (if v9
            (do (let v11 (op print v3)) (let v12 (app f6 v11)) (ret v12))
            (do (let v13 (lit unit ())) (let v14 (app f6 v13)) (ret v14))))
        (ret v10)))
    (let v15 (lit (int 32) 0))
    (let v16 (Eq v0 v15))
    (let v17
      (if v16
        (do
          (let v18 (lit (int 32) 0))
          (let v19 (op print v18))
          (let v20 (app f1 v19))
          (ret v20))
        (do (let v21 (op print v0)) (let v22 (app f1 v21)) (ret v22))))
    (ret v17)))
-/
#guard_msgs in #eval IO.println liftedLog.ast.pretty

/-- Reading input, with a raw operation and a pair result. -/
def srcReadPair (_ : Unit) : Src .main (UInt32 × Bool) := do
  let a ← srcInput
  let b ← srcInput
  let a := UInt32.ofBitVec a
  let b := UInt32.ofBitVec b
  pure (a + b, a == b && !(b == 0))

lift_program liftedReadPair := srcReadPair ops [srcInput]

/--
info: (program
  (main main (v0 unit) (prod (int 32) bool)
    (let v1 (lit unit ()))
    (let v2 (op input v1))
    (let v3 (lit unit ()))
    (let v4 (op input v3))
    (let v5 (bvAdd v2 v4))
    (let v6 (Eq v2 v4))
    (let v7 (lit (int 32) 0))
    (let v8 (Eq v4 v7))
    (let v9 (not v8))
    (let v10 (and v6 v9))
    (let v11 (pair v5 v10))
    (ret v11)))
-/
#guard_msgs in #eval IO.println liftedReadPair.ast.pretty

/-- A subterm the source repeats is translated each time. -/
def srcSquares (x : UInt32) : Src .main UInt32 := pure (x * x + x * x)

lift_program liftedSquares := srcSquares

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (bvMul v0 v0))
    (let v2 (bvMul v0 v0))
    (let v3 (bvAdd v1 v2))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedSquares.ast.pretty

/-- A branch followed by a bind, written without `do`. -/
def srcIteBind (c : Bool) : Src .main UInt32 :=
  (if c then pure 1 else pure 2) >>= fun x => pure (x + x)

lift_program liftedIteBind := srcIteBind

/--
info: (program
  (main main (v0 bool) (int 32)
    (let v1
      (if v0
        (do (let v2 (lit (int 32) 1)) (ret v2))
        (do (let v3 (lit (int 32) 2)) (ret v3))))
    (let v4 (bvAdd v1 v1))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedIteBind.ast.pretty

/-- A continuation that is a function, not a lambda. -/
def srcEta (x : UInt32) : Src .main UInt32 := srcInc x >>= srcInc

lift_program liftedEta := srcEta using [srcInc]

/--
info: (program
  (define f0 main (v1 (int 32)) (int 32)
    (let v2 (lit (int 32) 1))
    (let v3 (bvAdd v1 v2))
    (ret v3))
  (main main (v4 (int 32)) (int 32)
    (let v5 (app f0 v4))
    (let v6 (app f0 v5))
    (ret v6)))
-/
#guard_msgs in #eval IO.println liftedEta.ast.pretty

/-- Boolean and unit literals, and a pair. -/
def srcFlags (b : Bool) : Src .main (Bool × Unit) := pure (b && true, ())

lift_program liftedFlags := srcFlags

/--
info: (program
  (main main (v0 bool) (prod bool unit)
    (let v1 (lit bool true))
    (let v2 (and v0 v1))
    (let v3 (lit unit ()))
    (let v4 (pair v2 v3))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedFlags.ast.pretty

/-- Arrays: the empty array, push, and length. -/
def srcArr (x : UInt32) : Src .main UInt32 :=
  pure ((#[] : Array (BitVec 32)).push x.toBitVec).size.toUInt32

lift_program liftedArr := srcArr

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (arrEmpty (int 32)))
    (let v2 (arrPush v1 v0))
    (let v3 (arrLen v2))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedArr.ast.pretty

/-- Indexing behind a bounds check: the check's outcome proves the access in
bounds. -/
def srcGet (p : Array (BitVec 32) × UInt32) : Src .main (BitVec 32) :=
  if h : p.2 < p.1.size.toUInt32 then pure (p.1[p.2.toNat]'(toNat_lt_size h)) else pure 0

lift_program liftedGet := srcGet

/--
info: (program
  (main main (v0 (prod (array (int 32)) (int 32))) (int 32)
    (let v1 (snd v0))
    (let v2 (fst v0))
    (let v3 (arrLen v2))
    (let v4 (ULt v1 v3))
    (let v5
      (if v4
        (do (let v6 (fst v0)) (let v7 (arrGet v6 v1)) (ret v7))
        (do (let v8 (lit (int 32) 0)) (ret v8))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedGet.ast.pretty

/-- Vectors: a fixed-length input, read at static indices, and literals of any
length, the empty one included. -/
def srcVec (v : Vector (BitVec 32) 3) : Src .main (Vector (BitVec 32) 5 × Vector (BitVec 32) 0) :=
  pure (#v[v[2], v[1], v[0], v[0] + v[1], 7], #v[])

lift_program liftedVec := srcVec

/--
info: (program
  (main main (v0 (vec 3 (int 32))) (prod (vec 5 (int 32)) (vec 0 (int 32)))
    (let v1 (vecGet 2 v0))
    (let v2 (vecGet 1 v0))
    (let v3 (vecGet 0 v0))
    (let v4 (vecGet 0 v0))
    (let v5 (vecGet 1 v0))
    (let v6 (bvAdd v4 v5))
    (let v7 (lit (int 32) 7))
    (let v8 (vecLit v1 v2 v3 v6 v7))
    (let v9 (vecLit (int 32)))
    (let v10 (pair v8 v9))
    (ret v10)))
-/
#guard_msgs in #eval IO.println liftedVec.ast.pretty

/-- Updating behind a bounds check. -/
def srcSet (p : Array (BitVec 32) × UInt32) : Src .main (Array (BitVec 32)) :=
  if h : p.2 < p.1.size.toUInt32 then pure (p.1.set p.2.toNat 7 (toNat_lt_size h)) else pure p.1

lift_program liftedSet := srcSet

/--
info: (program
  (main main (v0 (prod (array (int 32)) (int 32))) (array (int 32))
    (let v1 (snd v0))
    (let v2 (fst v0))
    (let v3 (arrLen v2))
    (let v4 (ULt v1 v3))
    (let v5
      (if v4
        (do
          (let v6 (fst v0))
          (let v7 (lit (int 32) 7))
          (let v8 (arrSet v6 v1 v7))
          (ret v8))
        (do (let v9 (fst v0)) (ret v9))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedSet.ast.pretty

/-- Bounds known from how the array was built: the proof is about the computed
array, which the certificates see through its `let`. -/
def srcLast (x : UInt32) : Src .main (BitVec 32) :=
  let xs := ((#[] : Array (BitVec 32)).push x.toBitVec).push (x + 1).toBitVec
  pure (xs[(1 : UInt32).toNat]'(by simp [xs]))

lift_program liftedLast := srcLast

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (arrEmpty (int 32)))
    (let v2 (arrPush v1 v0))
    (let v3 (lit (int 32) 1))
    (let v4 (bvAdd v0 v3))
    (let v5 (arrPush v2 v4))
    (let v6 (lit (int 32) 1))
    (let v7 (arrGet v5 v6))
    (ret v7)))
-/
#guard_msgs in #eval IO.println liftedLast.ast.pretty

/-! ## Axioms -/

/-- info: 'Freigen.Ast.Examples.liftedPoly.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedPoly.cert

/-- info: 'Freigen.Ast.Examples.liftedLog.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedLog.cert

/-- info: 'Freigen.Ast.Examples.liftedChain.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedChain.cert

/-- info: 'Freigen.Ast.Examples.liftedGet.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedGet.cert

/-- info: 'Freigen.Ast.Examples.liftedSet.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSet.cert

/-- info: 'Freigen.Ast.Examples.liftedLast.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedLast.cert

/-! ## Rejected sources -/

def srcBadProp (x : UInt32) : Src .main UInt32 :=
  if x < 3 then pure 1 else pure 2

/--
error: lift: no rule matches this form; conditions must be booleans: write `decide (x < y)` rather than `x < y`
  if UInt32.ofBitVec x < UInt32.ofBitVec 3 then pure (UInt32.ofBitVec 1) else pure (UInt32.ofBitVec 2)
-/
#guard_msgs in lift_program badProp := srcBadProp

def srcBadMatch (p : UInt32 × UInt32) : Src .main UInt32 :=
  let (a, b) := p
  pure (a + b)

/--
error: lift: pattern matching (including destructuring) is not supported
  match (UInt32.ofBitVec p.1, UInt32.ofBitVec p.2) with
  | (a, b) => pure (UInt32.ofBitVec (a.toBitVec + b.toBitVec))
-/
#guard_msgs in lift_program badMatch := srcBadMatch

/--
error: lift: call to `Freigen.Ast.Examples.srcInc`, which is neither a listed helper nor an operation
  srcInc (UInt32.ofBitVec x)
-/
#guard_msgs in lift_program badCall := srcIncTwice

def myDouble (a : UInt32) : UInt32 := a + a

def srcBadUserDef (x : UInt32) : Src .main UInt32 := pure (myDouble x)

-- Matching never sees through user definitions, even ones that unfold to a
-- builtin.
/--
error: lift: unsupported value
  (myDouble (UInt32.ofBitVec x)).toBitVec
-/
#guard_msgs in lift_program badUserDef := srcBadUserDef

def srcBadMut (c : Bool) : Src .main UInt32 := do
  let mut a : UInt32 := 0
  if c then a := 1 else a := 3
  pure (a + a)

/--
error: lift: join points with several arguments are not supported; they come from mutable variables
  fun a y => pure (UInt32.ofBitVec (a.toBitVec + a.toBitVec))
-/
#guard_msgs in lift_program badMut := srcBadMut

/-! ## Integers at any width

`BitVec n`'s operators keep Lean's semantics: those that mavros' agree with
are mavros', the others Lean's own (`bv…`). -/

def srcBits (p : BitVec 8 × BitVec 8) : Src .main (BitVec 8) :=
  pure ((p.1 <<< p.2) ^^^ (p.1 - p.2) ||| (p.1.setWidth 4).signExtend 8)

lift_program liftedBits := srcBits

/--
info: (program
  (main main (v0 (prod (int 8) (int 8))) (int 8)
    (let v1 (fst v0))
    (let v2 (snd v0))
    (let v3 (bvShl v1 v2))
    (let v4 (fst v0))
    (let v5 (snd v0))
    (let v6 (bvSub v4 v5))
    (let v7 (Xor v3 v6))
    (let v8 (fst v0))
    (let v9 (Cast 4 v8))
    (let v10 (SExt 8 v9))
    (let v11 (Or v7 v10))
    (ret v11)))
-/
#guard_msgs in #eval IO.println (liftedBits.ast (V := fun _ => String)).pretty

def srcCompare (p : BitVec 300 × BitVec 300) : Src .main (Bool × BitVec 300) :=
  pure (decide (p.1 ≤ p.2) && p.1.slt p.2, p.1 / p.2 + p.1 % p.2 * p.1)

lift_program liftedCompare := srcCompare

/--
info: (program
  (main main (v0 (prod (int 300) (int 300))) (prod bool (int 300))
    (let v1 (fst v0))
    (let v2 (snd v0))
    (let v3 (bvULe v1 v2))
    (let v4 (fst v0))
    (let v5 (snd v0))
    (let v6 (SLt v4 v5))
    (let v7 (and v3 v6))
    (let v8 (fst v0))
    (let v9 (snd v0))
    (let v10 (bvUDiv v8 v9))
    (let v11 (fst v0))
    (let v12 (snd v0))
    (let v13 (bvUMod v11 v12))
    (let v14 (fst v0))
    (let v15 (bvMul v13 v14))
    (let v16 (bvAdd v10 v15))
    (let v17 (pair v7 v16))
    (ret v17)))
-/
#guard_msgs in #eval IO.println (liftedCompare.ast (V := fun _ => String)).pretty

/-! ## Mavros' operations

A program for mavros asks for them: `IntSemantics.checked` with its proof
that mavros accepts the operation, or Lean's operation by its name in
`Freigen.Mavros`, which is lifted to a sequence of mavros' operations that
never rejects. -/

/-- `a ≤ ~~~b` says that `a + b` does not overflow. -/
theorem add_fits {a b : BitVec 8} (h : a ≤ ~~~b) : (IntSemantics.eval .uAdd a b).isOk :=
  IntSemantics.isOk_uAdd_of_lt (by
    have := BitVec.le_def.mp h
    rw [BitVec.toNat_not] at this
    have := b.isLt
    omega)

def srcMavros (p : BitVec 8 × BitVec 8) : Src .main (BitVec 8) :=
  let s := Mavros.add (Mavros.shl p.1 p.2) (Mavros.rem p.1 p.2)
  if h : p.1 ≤ ~~~p.2 then pure (IntSemantics.checked .uAdd p.1 p.2 (add_fits h) ^^^ s)
  else pure s

lift_program liftedMavros := srcMavros

/--
info: (program
  (main main (v0 (prod (int 8) (int 8))) (int 8)
    (let v1 (fst v0))
    (let v2 (snd v0))
    (let v3 (lit (int 8) 8))
    (let v4 (ULt v2 v3))
    (let v5 (lit (int 8) 0))
    (let v6 (if v4 (do (let v7 (UShl v1 v2)) (ret v7)) (ret v5)))
    (let v8 (fst v0))
    (let v9 (snd v0))
    (let v10 (lit (int 8) 0))
    (let v11 (Eq v9 v10))
    (let v12 (if v11 (ret v8) (do (let v13 (URem v8 v9)) (ret v13))))
    (let v14 (Cast 9 v6))
    (let v15 (Cast 9 v12))
    (let v16 (UAdd v14 v15))
    (let v17 (Cast 8 v16))
    (let v18 (fst v0))
    (let v19 (snd v0))
    (let v20 (Not v19))
    (let v21 (bvULe v18 v20))
    (let v22
      (if v21
        (do
          (let v23 (snd v0))
          (let v24 (UAdd v18 v23))
          (let v25 (Xor v24 v17))
          (ret v25))
        (ret v17)))
    (ret v22)))
-/
#guard_msgs in #eval IO.println (liftedMavros.ast (V := fun _ => String)).pretty

/-- info: 'Freigen.Ast.Examples.liftedMavros.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMavros.cert

/-- A counted loop over a `BitVec` counter. -/
def srcSumBv (n : BitVec 16) : Src .main (BitVec 16) := do
  let mut acc := 0
  for i in (0 : BitVec 16)...<n do
    acc := Mavros.add acc i
  pure acc

lift_program liftedSumBv := srcSumBv

/--
info: (program
  (main main (v0 (int 16)) (int 16)
    (let v1 (lit (int 16) 0))
    (let v2 (lit (int 16) 0))
    (let f3
      (fun (v4 (prod (int 16) (int 16)))
        (let v5 (fst v4))
        (let v6 (snd v4))
        (let v7 (Cast 17 v6))
        (let v8 (Cast 17 v5))
        (let v9 (UAdd v7 v8))
        (let v10 (Cast 16 v9))
        (let v11 (lit bool true))
        (let v12 (pair v10 v11))
        (ret v12)))
    (let v13 (ULt v2 v0))
    (let v14
      (if v13
        (do
          (let v15 (pair v2 v1))
          (let v16
            (loop v15
              (fun (v17 (prod (int 16) (int 16)))
                (let v18 (fst v17))
                (let v19 (app f3 v17))
                (let v20 (fst v19))
                (let v21 (snd v19))
                (let v22 (lit (int 16) 1))
                (let v23 (UAdd v18 v22))
                (let v24 (ULt v23 v0))
                (let v25 (and v21 v24))
                (let v26 (pair v23 v20))
                (let v27 (pair v26 v25))
                (ret v27))))
          (let v28 (snd v16))
          (ret v28))
        (ret v1)))
    (ret v14)))
-/
#guard_msgs in #eval IO.println (liftedSumBv.ast (V := fun _ => String)).pretty

end Freigen.Ast.Examples
