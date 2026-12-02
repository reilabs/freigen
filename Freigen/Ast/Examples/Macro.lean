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
example : @liftedHintSquare.ast = @hintSquareW := rfl
example : @liftedDoubleTwice.ast = @doubleTwiceW := rfl

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (Cast 64 v0))
    (let v2 (Cast 64 v0))
    (let v3 (UMul v1 v2))
    (let v4 (Cast 32 v3))
    (let v5 (Cast 33 v0))
    (let v6 (Cast 33 v4))
    (let v7 (UAdd v5 v6))
    (let v8 (Cast 32 v7))
    (ret v8)))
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
    (let v1
      (op hint v0
        (block body (v2)
          (let v3 (Cast 64 v2))
          (let v4 (Cast 64 v2))
          (let v5 (UMul v3 v4))
          (let v6 (Cast 32 v5))
          (ret v6))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedHintSquare.ast.pretty

/--
info: (program
  (define f0 main (v1 (int 32)) (int 32)
    (let v2 (Cast 33 v1))
    (let v3 (Cast 33 v1))
    (let v4 (UAdd v2 v3))
    (let v5 (Cast 32 v4))
    (ret v5))
  (main main (v6 (int 32)) (int 32)
    (let v7 (app f0 v6))
    (let v8 (app f0 v7))
    (ret v8)))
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
    (let v3 (ULt v1 v2))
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
    (let v3 (Cast 33 v1))
    (let v4 (Cast 33 v2))
    (let v5 (UAdd v3 v4))
    (let v6 (Cast 32 v5))
    (ret v6))
  (define f7 main (v8 (int 32)) (int 32)
    (let v9 (app f0 v8))
    (let v10 (app f0 v9))
    (ret v10))
  (main main (v11 (int 32)) (int 32)
    (let v12 (app f7 v11))
    (let v13 (app f0 v12))
    (let v14 (Cast 64 v12))
    (let v15 (Cast 64 v13))
    (let v16 (UMul v14 v15))
    (let v17 (Cast 32 v16))
    (ret v17)))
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
        (let v3
          (op hint v0
            (block body (v4)
              (let v5 (Cast 64 v4))
              (let v6 (Cast 64 v4))
              (let v7 (UMul v5 v6))
              (let v8 (Cast 32 v7))
              (ret v8))))
        (let f9 (fun (v10 unit) (ret v3)))
        (let v11 (lit (int 32) 100))
        (let v12 (ULt v3 v11))
        (let v13
          (if v12
            (do (let v14 (op print v3)) (let v15 (app f9 v14)) (ret v15))
            (do (let v16 (lit unit ())) (let v17 (app f9 v16)) (ret v17))))
        (ret v13)))
    (let v18 (lit (int 32) 0))
    (let v19 (Eq v0 v18))
    (let v20
      (if v19
        (do
          (let v21 (lit (int 32) 0))
          (let v22 (op print v21))
          (let v23 (app f1 v22))
          (ret v23))
        (do (let v24 (op print v0)) (let v25 (app f1 v24)) (ret v25))))
    (ret v20)))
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
    (let v5 (Cast 33 v2))
    (let v6 (Cast 33 v4))
    (let v7 (UAdd v5 v6))
    (let v8 (Cast 32 v7))
    (let v9 (Eq v2 v4))
    (let v10 (lit (int 32) 0))
    (let v11 (Eq v4 v10))
    (let v12 (not v11))
    (let v13 (and v9 v12))
    (let v14 (pair v8 v13))
    (ret v14)))
-/
#guard_msgs in #eval IO.println liftedReadPair.ast.pretty

/-- A subterm the source repeats is translated each time. -/
def srcSquares (x : BitVec 32) : Src .main (BitVec 32) := pure (x * x + x * x)

lift_program liftedSquares := srcSquares

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (Cast 64 v0))
    (let v2 (Cast 64 v0))
    (let v3 (UMul v1 v2))
    (let v4 (Cast 32 v3))
    (let v5 (Cast 33 v4))
    (let v6 (Cast 33 v4))
    (let v7 (UAdd v5 v6))
    (let v8 (Cast 32 v7))
    (ret v8)))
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
    (let v4 (Cast 33 v1))
    (let v5 (Cast 33 v1))
    (let v6 (UAdd v4 v5))
    (let v7 (Cast 32 v6))
    (ret v7)))
-/
#guard_msgs in #eval IO.println liftedIteBind.ast.pretty

/-- A continuation that is a function, not a lambda. -/
def srcEta (x : BitVec 32) : Src .main (BitVec 32) := srcInc x >>= srcInc

lift_program liftedEta := srcEta using [srcInc]

/--
info: (program
  (define f0 main (v1 (int 32)) (int 32)
    (let v2 (lit (int 32) 1))
    (let v3 (Cast 33 v1))
    (let v4 (Cast 33 v2))
    (let v5 (UAdd v3 v4))
    (let v6 (Cast 32 v5))
    (ret v6))
  (main main (v7 (int 32)) (int 32)
    (let v8 (app f0 v7))
    (let v9 (app f0 v8))
    (ret v9)))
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
    (let v6 (Cast 33 v4))
    (let v7 (Cast 33 v5))
    (let v8 (UAdd v6 v7))
    (let v9 (Cast 32 v8))
    (let v10 (lit (int 32) 7))
    (let v11 (vecLit v1 v2 v3 v9 v10))
    (let v12 (vecLit (int 32)))
    (let v13 (pair v11 v12))
    (ret v13)))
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
    (let v4 (Cast 33 v0))
    (let v5 (Cast 33 v3))
    (let v6 (UAdd v4 v5))
    (let v7 (Cast 32 v6))
    (let v8 (arrPush v2 v7))
    (let v9 (lit (int 32) 1))
    (let v10 (arrGet v8 v9))
    (ret v10)))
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
  fun a y => pure (a + a)
-/
#guard_msgs in lift_program badMut := srcBadMut

/-! ## Integers at any width

Lean's operators on `BitVec n` are total; mavros' reject. Shifts and
subtraction become mavros operations that never reject, `^^^` and `|||` are
mavros' own, and casts map to `Cast` and `SExt`. -/

def srcBits (p : BitVec 8 × BitVec 8) : Src .main (BitVec 8) :=
  pure ((p.1 <<< p.2) ^^^ (p.1 - p.2) ||| (p.1.setWidth 4).signExtend 8)

lift_program liftedBits := srcBits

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
    (let v10 (Cast 9 v8))
    (let v11 (Cast 9 v9))
    (let v12 (lit (int 9) 256))
    (let v13 (UAdd v10 v12))
    (let v14 (USub v13 v11))
    (let v15 (Cast 8 v14))
    (let v16 (Xor v6 v15))
    (let v17 (fst v0))
    (let v18 (Cast 4 v17))
    (let v19 (SExt 8 v18))
    (let v20 (Or v16 v19))
    (ret v20)))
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
    (let v3 (ULt v2 v1))
    (let v4 (not v3))
    (let v5 (fst v0))
    (let v6 (snd v0))
    (let v7 (SLt v5 v6))
    (let v8 (and v4 v7))
    (let v9 (fst v0))
    (let v10 (snd v0))
    (let v11 (lit (int 300) 0))
    (let v12 (Eq v10 v11))
    (let v13 (if v12 (ret v11) (do (let v14 (UDiv v9 v10)) (ret v14))))
    (let v15 (fst v0))
    (let v16 (snd v0))
    (let v17 (lit (int 300) 0))
    (let v18 (Eq v16 v17))
    (let v19 (if v18 (ret v15) (do (let v20 (URem v15 v16)) (ret v20))))
    (let v21 (fst v0))
    (let v22 (Cast 600 v19))
    (let v23 (Cast 600 v21))
    (let v24 (UMul v22 v23))
    (let v25 (Cast 300 v24))
    (let v26 (Cast 301 v13))
    (let v27 (Cast 301 v25))
    (let v28 (UAdd v26 v27))
    (let v29 (Cast 300 v28))
    (let v30 (pair v8 v29))
    (ret v30)))
-/
#guard_msgs in #eval IO.println (liftedCompare.ast (V := fun _ => String)).pretty

end Freigen.Ast.Examples
