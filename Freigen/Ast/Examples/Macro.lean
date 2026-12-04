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

example : ProgramCert (Lift.id language model) (fun _ => .self _) liftedPoly.ast srcPoly := liftedPoly.cert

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
def srcMax (p : BitVec 32 × BitVec 32) : Src .main (BitVec 32) :=
  if decide (p.1 < p.2) then pure p.2 else pure p.1

lift_program liftedMax := srcMax

/--
info: (program
  (main main (v0 (prod (int 32) (int 32))) (int 32)
    (let v1 (fst v0))
    (let v2 (snd v0))
    (let v3 (bvULt v1 v2))
    (let v4
      (if v3 (do (let v5 (snd v0)) (ret v5)) (do (let v6 (fst v0)) (ret v6))))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedMax.ast.pretty

def srcInc (x : BitVec 32) : Src .main (BitVec 32) := pure (x + 1)

def srcIncTwice (x : BitVec 32) : Src .main (BitVec 32) := do
  let y ← srcInc x
  srcInc y

/-- A chain of helpers, one calling another. -/
def srcChain (x : BitVec 32) : Src .main (BitVec 32) := do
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
def srcLog (x : BitVec 32) : Src .main (BitVec 32) := do
  if x == 0 then srcPrint 0 else srcPrint x
  let y ← srcHint x fun v => pure (v * v)
  if decide (y < 100) then srcPrint y else pure ()
  pure y

lift_program liftedLog := srcLog ops [srcPrint, srcHint]

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let f1
      (fun (v2 unit)
        (let v3 (op hint v0 (block body (v4) (let v5 (bvMul v4 v4)) (ret v5))))
        (let f6 (fun (v7 unit) (ret v3)))
        (let v8 (lit (int 32) 100))
        (let v9 (bvULt v3 v8))
        (let v10
          (if v9
            (do (let v11 (op print v3)) (let v12 (app f6 v11)) (ret v12))
            (do (let v13 (lit unit ())) (let v14 (app f6 v13)) (ret v14))))
        (ret v10)))
    (let v15 (lit (int 32) 0))
    (let v16 (bvEq v0 v15))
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
def srcReadPair (_ : Unit) : Src .main (BitVec 32 × Bool) := do
  let a ← srcInput
  let b ← srcInput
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
    (let v6 (bvEq v2 v4))
    (let v7 (lit (int 32) 0))
    (let v8 (bvEq v4 v7))
    (let v9 (not v8))
    (let v10 (and v6 v9))
    (let v11 (pair v5 v10))
    (ret v11)))
-/
#guard_msgs in #eval IO.println liftedReadPair.ast.pretty

/-- A subterm the source repeats is translated each time. -/
def srcSquares (x : BitVec 32) : Src .main (BitVec 32) := pure (x * x + x * x)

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
def srcIteBind (c : Bool) : Src .main (BitVec 32) :=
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
def srcEta (x : BitVec 32) : Src .main (BitVec 32) := srcInc x >>= srcInc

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
def srcArr (x : BitVec 32) : Src .main (BitVec 32) :=
  pure (BitVec.ofNat 32 ((#[] : Array (BitVec 32)).push x).size)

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
def srcGet (p : Array (BitVec 32) × BitVec 32) : Src .main (BitVec 32) :=
  if h : p.2 < BitVec.ofNat 32 p.1.size then pure (p.1[p.2.toNat]'(toNat_lt_size h)) else pure 0

lift_program liftedGet := srcGet

/--
info: (program
  (main main (v0 (prod (array (int 32)) (int 32))) (int 32)
    (let v1 (snd v0))
    (let v2 (fst v0))
    (let v3 (arrLen v2))
    (let v4 (bvULt v1 v3))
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
def srcSet (p : Array (BitVec 32) × BitVec 32) : Src .main (Array (BitVec 32)) :=
  if h : p.2 < BitVec.ofNat 32 p.1.size then pure (p.1.set p.2.toNat 7 (toNat_lt_size h)) else pure p.1

lift_program liftedSet := srcSet

/--
info: (program
  (main main (v0 (prod (array (int 32)) (int 32))) (array (int 32))
    (let v1 (snd v0))
    (let v2 (fst v0))
    (let v3 (arrLen v2))
    (let v4 (bvULt v1 v3))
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
def srcLast (x : BitVec 32) : Src .main (BitVec 32) :=
  let xs := ((#[] : Array (BitVec 32)).push x).push (x + 1)
  pure (xs[(1 : BitVec 32).toNat]'(by simp [xs]))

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

def srcBadProp (x : BitVec 32) : Src .main (BitVec 32) :=
  if x < 3 then pure 1 else pure 2

/--
error: lift: no rule matches this form; conditions must be booleans: write `decide (x < y)` rather than `x < y`
  if x < 3 then pure 1 else pure 2
-/
#guard_msgs in lift_program badProp := srcBadProp

def srcBadMatch (p : BitVec 32 × BitVec 32) : Src .main (BitVec 32) :=
  let (a, b) := p
  pure (a + b)

/--
error: lift: pattern matching (including destructuring) is not supported
  match p with
  | (a, b) => pure (a + b)
-/
#guard_msgs in lift_program badMatch := srcBadMatch

/--
error: lift: call to `Freigen.Ast.Examples.srcInc`, which is neither a listed helper nor an operation
  srcInc x
-/
#guard_msgs in lift_program badCall := srcIncTwice

def myDouble (a : BitVec 32) : BitVec 32 := a + a

def srcBadUserDef (x : BitVec 32) : Src .main (BitVec 32) := pure (myDouble x)

-- Matching never sees through user definitions, even ones that unfold to a
-- builtin.
/--
error: lift: unsupported value
  myDouble x
-/
#guard_msgs in lift_program badUserDef := srcBadUserDef

def srcBadMut (c : Bool) : Src .main (BitVec 32) := do
  let mut a : BitVec 32 := 0
  if c then a := 1 else a := 3
  pure (a + a)

/--
error: lift: join points with several arguments are not supported; they come from mutable variables
  fun __r a => pure (a + a)
-/
#guard_msgs in lift_program badMut := srcBadMut

/-- `UInt32` is not supported yet. -/
def srcU32 (x : UInt32) : Src .main UInt32 := pure (x + 1)

/--
error: lift: `UInt32` is not supported yet; use `BitVec 32`
  UInt32
-/
#guard_msgs in lift_program badU32 := srcU32

/-! ## Integers at any width

Each of `BitVec n`'s operations is one builtin, with Lean's semantics. -/

def srcBits (p : BitVec 8 × BitVec 8) : Src .main (BitVec 8) :=
  pure ((p.1 <<< p.2) ^^^ (p.1 - p.2) ||| (p.1.setWidth 4).signExtend 8)

def srcSigned (p : BitVec 8 × BitVec 8) : Src .main (BitVec 8) :=
  pure (-(p.1.sdiv p.2) + p.1.srem p.2 * p.1.smod p.2 + p.1.sshiftRight' p.2)

lift_program liftedSigned := srcSigned

/--
info: (program
  (main main (v0 (prod (int 8) (int 8))) (int 8)
    (let v1 (fst v0))
    (let v2 (snd v0))
    (let v3 (bvSDiv v1 v2))
    (let v4 (bvNeg v3))
    (let v5 (fst v0))
    (let v6 (snd v0))
    (let v7 (bvSRem v5 v6))
    (let v8 (fst v0))
    (let v9 (snd v0))
    (let v10 (bvSMod v8 v9))
    (let v11 (bvMul v7 v10))
    (let v12 (bvAdd v4 v11))
    (let v13 (fst v0))
    (let v14 (snd v0))
    (let v15 (bvSShr v13 v14))
    (let v16 (bvAdd v12 v15))
    (ret v16)))
-/
#guard_msgs in #eval IO.println (liftedSigned.ast (V := fun _ => String)).pretty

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
    (let v7 (bvXor v3 v6))
    (let v8 (fst v0))
    (let v9 (bvCast 4 v8))
    (let v10 (bvSExt 8 v9))
    (let v11 (bvOr v7 v10))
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
    (let v6 (bvSLt v4 v5))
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

/-! ## Checked operations

A program asks for a checked operation (`Freigen.IntSemantics`) by writing it,
with its proof that the operation answers, like an array access with its
bounds proof. Comparisons and casts never reject. -/

/-- `a ≤ ~~~b` says that `a + b` does not overflow. -/
theorem add_fits {a b : BitVec 8} (h : a ≤ ~~~b) : (IntSemantics.eval .uAdd a b).isOk :=
  IntSemantics.isOk_uAdd_of_lt (by
    have := BitVec.le_def.mp h
    rw [BitVec.toNat_not] at this
    have := b.isLt
    omega)

def srcChecked (p : BitVec 8 × BitVec 8) : Src .main (BitVec 16) :=
  let s := IntSemantics.cast 16 p.1
  if h : p.1 ≤ ~~~p.2 then
    pure (IntSemantics.sext 16 (IntSemantics.checked .uAdd p.1 p.2 (add_fits h)) ^^^ s)
  else if IntSemantics.cmp .sLt p.1 p.2 then pure s else pure 0

lift_program liftedChecked := srcChecked

/--
info: (program
  (main main (v0 (prod (int 8) (int 8))) (int 16)
    (let v1 (fst v0))
    (let v2 (bvCast 16 v1))
    (let v3 (fst v0))
    (let v4 (snd v0))
    (let v5 (bvNot v4))
    (let v6 (bvULe v3 v5))
    (let v7
      (if v6
        (do
          (let v8 (snd v0))
          (let v9 (uAdd v3 v8))
          (let v10 (bvSExt 16 v9))
          (let v11 (bvXor v10 v2))
          (ret v11))
        (do
          (let v12 (snd v0))
          (let v13 (bvSLt v3 v12))
          (let v14 (if v13 (ret v2) (do (let v15 (lit (int 16) 0)) (ret v15))))
          (ret v14))))
    (ret v7)))
-/
#guard_msgs in #eval IO.println (liftedChecked.ast (V := fun _ => String)).pretty

/-- info: 'Freigen.Ast.Examples.liftedChecked.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedChecked.cert

/-- A counted loop over a `BitVec` counter. -/
def srcSumBv (n : BitVec 16) : Src .main (BitVec 16) := do
  let mut acc := 0
  for i in (0 : BitVec 16)...<n do
    acc := acc + i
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
        (let v7 (bvAdd v6 v5))
        (let v8 (lit bool true))
        (let v9 (pair v7 v8))
        (ret v9)))
    (let v10 (bvULt v2 v0))
    (let v11
      (if v10
        (do
          (let v12 (pair v2 v1))
          (let v13
            (loop v12
              (fun (v14 (prod (int 16) (int 16)))
                (let v15 (fst v14))
                (let v16 (app f3 v14))
                (let v17 (fst v16))
                (let v18 (snd v16))
                (let v19 (lit (int 16) 1))
                (let v20 (bvAdd v15 v19))
                (let v21 (bvULt v20 v0))
                (let v22 (and v18 v21))
                (let v23 (pair v20 v17))
                (let v24 (pair v23 v22))
                (ret v24))))
          (let v25 (snd v13))
          (ret v25))
        (ret v1)))
    (ret v11)))
-/
#guard_msgs in #eval IO.println (liftedSumBv.ast (V := fun _ => String)).pretty

end Freigen.Ast.Examples
