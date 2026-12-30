module

public import Freigen.Ast.Macro
public import Freigen.Ast.Examples.Cert
meta import Freigen.Ast.Macro
meta import Freigen.Ast.Examples.Cert

public section

/-!
Structures, lifted as the right-nested products of their fields. Their values
are related to the AST's by the packing (`v = (a.x, a.y)`), which the
certificates state.
-/

namespace Freigen.Ast.Examples

structure Point where
  x : BitVec 32
  y : BitVec 32

structure Segment where
  a : Point
  b : Point
  tag : Bool

def srcAddPoints (p : Point × Point) : Src .main Point :=
  pure { x := p.1.x + p.2.x, y := p.1.y + p.2.y }

def srcScale (p : Point) : Src .main Point :=
  pure { p with x := p.x + p.x }

/-- Helpers taking and returning structures, called from an entry point over
object types. -/
def srcPoints (c : BitVec 32) : Src .main (BitVec 32) := do
  let p : Point := { x := c, y := c * c }
  let q ← srcScale p
  let r ← srcAddPoints (p, q)
  pure (r.x + r.y)

lift_program liftedPoints := srcPoints using [srcScale, srcAddPoints]

def addPoints (p q : Point) : Src .main Point :=
  pure { x := p.x + q.x, y := p.y + q.y }

def pointsCurried (c : BitVec 32) : Src .main (BitVec 32) := do
  let p : Point := { x := c, y := c * c }
  let q ← srcScale p
  let r ← addPoints p q
  pure (r.x + r.y)

lift_program liftedCurried := pointsCurried using [srcScale, addPoints]
example : @liftedCurried.ast = @liftedPoints.ast := rfl

/-- The helpers' function certificates relate their arguments and results by the packing. -/
example : ProgramCert (Lift.id language model) Eq (fun _ => Eq) liftedPoints.ast srcPoints :=
  liftedPoints.cert

/--
info: (program
  (define f0 main (v1 (prod (int 32) (int 32))) (prod (int 32) (int 32))
    (let v2 (int 32) (fst v1))
    (let v3 (int 32) (fst v1))
    (let v4 (int 32) (bvAdd v2 v3))
    (let v5 (int 32) (snd v1))
    (let v6 (prod (int 32) (int 32)) (pair v4 v5))
    (ret v6))
  (define f7 main (v8 (prod (prod (int 32) (int 32)) (prod (int 32) (int 32)))) (prod (int 32) (int 32))
    (let v9 (prod (int 32) (int 32)) (fst v8))
    (let v10 (int 32) (fst v9))
    (let v11 (prod (int 32) (int 32)) (snd v8))
    (let v12 (int 32) (fst v11))
    (let v13 (int 32) (bvAdd v10 v12))
    (let v14 (prod (int 32) (int 32)) (fst v8))
    (let v15 (int 32) (snd v14))
    (let v16 (prod (int 32) (int 32)) (snd v8))
    (let v17 (int 32) (snd v16))
    (let v18 (int 32) (bvAdd v15 v17))
    (let v19 (prod (int 32) (int 32)) (pair v13 v18))
    (ret v19))
  (main main (v20 (int 32)) (int 32)
    (let v21 (int 32) (bvMul v20 v20))
    (let v22 (prod (int 32) (int 32)) (pair v20 v21))
    (let v23 (prod (int 32) (int 32)) (app f0 v22))
    (let v24 (prod (prod (int 32) (int 32)) (prod (int 32) (int 32)))
      (pair v22 v23))
    (let v25 (prod (int 32) (int 32)) (app f7 v24))
    (let v26 (int 32) (fst v25))
    (let v27 (int 32) (snd v25))
    (let v28 (int 32) (bvAdd v26 v27))
    (ret v28)))
-/
#guard_msgs in #eval IO.println liftedPoints.ast.pretty

/-- A structure in and out of the entry point, nested structures, and a branch on a field. -/
def srcFlip (s : Segment) : Src .main Segment :=
  if s.tag then pure { a := s.b, b := s.a, tag := false } else pure s

lift_program liftedFlip := srcFlip

/-- The program is correct on every input that packs a source argument, and returns the
packing of the source's result. -/
example : ProgramCert (Lift.id language model)
    (fun i (s : Segment) => i = ((s.a.x, s.a.y), ((s.b.x, s.b.y), s.tag)))
    (fun _ v (s : Segment) => v = ((s.a.x, s.a.y), ((s.b.x, s.b.y), s.tag))) liftedFlip.ast srcFlip :=
  liftedFlip.cert

/--
info: (program
  (main main (v0 (prod (prod (int 32) (int 32)) (prod (prod (int 32) (int 32)) bool))) (prod (prod (int 32) (int 32)) (prod (prod (int 32) (int 32)) bool))
    (let v1 (prod (prod (int 32) (int 32)) bool) (snd v0))
    (let v2 bool (snd v1))
    (let v3 (prod (prod (int 32) (int 32)) (prod (prod (int 32) (int 32)) bool))
      (if v2
        (do
          (let v4 bool (lit false))
          (let v5 (prod (prod (int 32) (int 32)) bool) (snd v0))
          (let v6 (prod (int 32) (int 32)) (fst v5))
          (let v7 (prod (int 32) (int 32)) (fst v0))
          (let v8 (prod (prod (int 32) (int 32)) bool) (pair v7 v4))
          (let v9 (prod (prod (int 32) (int 32)) (prod (prod (int 32) (int 32)) bool))
            (pair v6 v8))
          (ret v9))
        (ret v0)))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedFlip.ast.pretty

/-- A structure as loop state, updated field by field. -/
def srcFib (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut s : Point := { x := 0, y := 1 }
  for _ in (0 : BitVec 32)...<n do
    s := { x := s.y, y := s.x + s.y }
  pure s.x

lift_program liftedFib := srcFib

example : ProgramCert (Lift.id language model) Eq (fun _ => Eq) liftedFib.ast srcFib :=
  liftedFib.cert

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 1))
    (let v3 (int 32) (lit 0))
    (let v4 (prod (int 32) (int 32)) (pair v1 v2))
    (let v5 bool (bvULt v3 v0))
    (let v6 (prod (int 32) (int 32))
      (if v5
        (do
          (let v7 (prod (int 32) (prod (int 32) (int 32))) (pair v3 v4))
          (let v8 (prod (int 32) (prod (int 32) (int 32)))
            (loop v7
              (fun (v9 (prod (int 32) (prod (int 32) (int 32))))
                (let v10 (int 32) (fst v9))
                (let v11 (prod (int 32) (int 32)) (snd v9))
                (let v12 (int 32) (fst v11))
                (let v13 (int 32) (snd v11))
                (let v14 (int 32) (bvAdd v12 v13))
                (let v15 (int 32) (snd v11))
                (let v16 (prod (int 32) (int 32)) (pair v15 v14))
                (let v17 bool (lit true))
                (let v18 (prod (prod (int 32) (int 32)) bool) (pair v16 v17))
                (let v19 (prod (int 32) (int 32)) (fst v18))
                (let v20 bool (snd v18))
                (let v21 (int 32) (lit 1))
                (let v22 (int 32) (bvAdd v10 v21))
                (let v23 bool (bvULt v22 v0))
                (let v24 bool (and v20 v23))
                (let v25 (prod (int 32) (prod (int 32) (int 32)))
                  (pair v22 v19))
                (let v26 (prod (prod (int 32) (prod (int 32) (int 32))) bool)
                  (pair v25 v24))
                (ret v26))))
          (let v27 (prod (int 32) (int 32)) (snd v8))
          (ret v27))
        (ret v4)))
    (let v28 (int 32) (fst v6))
    (ret v28)))
-/
#guard_msgs in #eval IO.println liftedFib.ast.pretty

/-- A structure next to another mutable variable: the loop state is a pair of them. -/
def srcSumPoints (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut s : Point := { x := 0, y := 0 }
  let mut k : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    s := { s with x := s.x + i }
    k := k + 1
  pure (s.x + s.y + k)

lift_program liftedSumPoints := srcSumPoints

example : ProgramCert (Lift.id language model) Eq (fun _ => Eq) liftedSumPoints.ast
    srcSumPoints :=
  liftedSumPoints.cert

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 0))
    (let v3 (int 32) (lit 0))
    (let v4 (prod (int 32) (int 32)) (pair v1 v1))
    (let v5 (prod (prod (int 32) (int 32)) (int 32)) (pair v4 v2))
    (let v6 bool (bvULt v3 v0))
    (let v7 (prod (prod (int 32) (int 32)) (int 32))
      (if v6
        (do
          (let v8 (prod (int 32) (prod (prod (int 32) (int 32)) (int 32)))
            (pair v3 v5))
          (let v9 (prod (int 32) (prod (prod (int 32) (int 32)) (int 32)))
            (loop v8
              (fun (v10 (prod (int 32) (prod (prod (int 32) (int 32)) (int 32))))
                (let v11 (int 32) (fst v10))
                (let v12 (prod (prod (int 32) (int 32)) (int 32)) (snd v10))
                (let v13 (int 32) (snd v12))
                (let v14 (prod (int 32) (int 32)) (fst v12))
                (let v15 (int 32) (fst v14))
                (let v16 (int 32) (bvAdd v15 v11))
                (let v17 (int 32) (lit 1))
                (let v18 (int 32) (bvAdd v13 v17))
                (let v19 (prod (int 32) (int 32)) (fst v12))
                (let v20 (int 32) (snd v19))
                (let v21 (prod (int 32) (int 32)) (pair v16 v20))
                (let v22 (prod (prod (int 32) (int 32)) (int 32))
                  (pair v21 v18))
                (let v23 bool (lit true))
                (let v24 (prod (prod (prod (int 32) (int 32)) (int 32)) bool)
                  (pair v22 v23))
                (let v25 (prod (prod (int 32) (int 32)) (int 32)) (fst v24))
                (let v26 bool (snd v24))
                (let v27 (int 32) (lit 1))
                (let v28 (int 32) (bvAdd v11 v27))
                (let v29 bool (bvULt v28 v0))
                (let v30 bool (and v26 v29))
                (let v31 (prod (int 32) (prod (prod (int 32) (int 32)) (int 32)))
                  (pair v28 v25))
                (let v32 (prod (prod (int 32) (prod (prod (int 32) (int 32)) (int 32))) bool)
                  (pair v31 v30))
                (ret v32))))
          (let v33 (prod (prod (int 32) (int 32)) (int 32)) (snd v9))
          (ret v33))
        (ret v5)))
    (let v34 (int 32) (snd v7))
    (let v35 (prod (int 32) (int 32)) (fst v7))
    (let v36 (int 32) (fst v35))
    (let v37 (prod (int 32) (int 32)) (fst v7))
    (let v38 (int 32) (snd v37))
    (let v39 (int 32) (bvAdd v36 v38))
    (let v40 (int 32) (bvAdd v39 v34))
    (ret v40)))
-/
#guard_msgs in #eval IO.println liftedSumPoints.ast.pretty

/--
info: 'Freigen.Ast.Examples.liftedPoints.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedPoints.cert

/--
info: 'Freigen.Ast.Examples.liftedFlip.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedFlip.cert

/-! ## Invariants

Proof fields are dropped from the packing. The program is certified on the inputs that
pack a structure, so the invariant holds of them, and its proofs are available to the
lifted code, transported to the AST's values. -/

structure Ordered where
  lo : BitVec 32
  hi : BitVec 32
  h : lo ≤ hi

def srcWidth (o : Ordered) : Src .main (BitVec 32) := pure (o.hi - o.lo)

lift_program liftedWidth := srcWidth

example : ProgramCert (Lift.id language model) (fun i (o : Ordered) => i = (o.lo, o.hi))
    (fun _ => Eq) liftedWidth.ast srcWidth :=
  liftedWidth.cert

/-- An index with its bounds proof, as a structure. -/
structure Slot where
  xs : Array (BitVec 32)
  i : BitVec 32
  h : i.toNat < xs.size

/-- The access is in bounds by the structure's invariant only. -/
def srcRead (s : Slot) : Src .main (BitVec 32) := pure (s.xs[s.i.toNat]'s.h)

def srcFirst (xs : Array (BitVec 32)) : Src .main (BitVec 32) :=
  if h : (0 : BitVec 32) < BitVec.ofNat 32 xs.size then
    srcRead { xs, i := 0, h := toNat_lt_size h }
  else pure 0

lift_program liftedFirst := srcFirst using [srcRead]

example : ProgramCert (Lift.id language model) Eq (fun _ => Eq) liftedFirst.ast srcFirst :=
  liftedFirst.cert

/--
info: (program
  (define f0 main (v1 (prod (array (int 32)) (int 32))) (int 32)
    (let v2 (array (int 32)) (fst v1))
    (let v3 (int 32) (snd v1))
    (let v4 (int 32) (arrGet v2 v3))
    (ret v4))
  (main main (v5 (array (int 32))) (int 32)
    (let v6 (int 32) (lit 0))
    (let v7 (int 32) (arrLen v5))
    (let v8 bool (bvULt v6 v7))
    (let v9 (int 32)
      (if v8
        (do
          (let v10 (prod (array (int 32)) (int 32)) (pair v5 v6))
          (let v11 (int 32) (app f0 v10))
          (ret v11))
        (ret v6)))
    (ret v9)))
-/
#guard_msgs in #eval IO.println liftedFirst.ast.pretty

/-- A structure with an invariant, built and returned. -/
def srcOrder (p : BitVec 32 × BitVec 32) : Src .main Ordered :=
  if h : p.1 ≤ p.2 then pure { lo := p.1, hi := p.2, h } else
    pure { lo := p.2, hi := p.1, h := by bv_omega }

lift_program liftedOrder := srcOrder

example : ProgramCert (Lift.id language model) Eq
    (fun _ v (o : Ordered) => v = (o.lo, o.hi)) liftedOrder.ast srcOrder :=
  liftedOrder.cert

/--
info: 'Freigen.Ast.Examples.liftedFirst.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedFirst.cert

/-! ## Pure helpers

A pure definition `g` is lifted as `fun y => pure (g y)`, stating that its result is
`g y`; its uses `g e` are calls, whose result the rest of the source uses as `g e`. -/

def mk (x : BitVec 32) : Array (BitVec 32) := ((#[] : Array (BitVec 32)).push x).push x

theorem mk_size (x : BitVec 32) : (mk x).size = 2 := by simp [mk]

/-- The bounds proof is about `mk x`, from a lemma about `mk`. -/
def srcMk (x : BitVec 32) : Src .main (BitVec 32) :=
  pure ((mk x)[(1 : BitVec 32).toNat]'(by simp [mk_size]))

lift_program liftedMk := srcMk using [mk]

example : ProgramCert (Lift.id language model) Eq (fun _ => Eq) liftedMk.ast srcMk :=
  liftedMk.cert

/--
info: (program
  (define f0 main (v1 (int 32)) (array (int 32))
    (let v2 (array (int 32)) (arrEmpty))
    (let v3 (array (int 32)) (arrPush v2 v1))
    (let v4 (array (int 32)) (arrPush v3 v1))
    (ret v4))
  (main main (v5 (int 32)) (int 32)
    (let v6 (array (int 32)) (app f0 v5))
    (let v7 (int 32) (lit 1))
    (let v8 (int 32) (arrGet v6 v7))
    (ret v8)))
-/
#guard_msgs in #eval IO.println liftedMk.ast.pretty

/-- A pure helper returning a structure. -/
def swapP (p : Point) : Point := { x := p.y, y := p.x }

def origin : Point := { x := 0, y := 1 }

/-- Its results' fields, and its results as a whole. -/
def srcSwap (c : BitVec 32) : Src .main (BitVec 32) := do
  let q ← srcScale (swapP { x := c, y := c + 1 })
  pure ((swapP origin).x + q.x + origin.y)

lift_program liftedSwap := srcSwap using [swapP, origin, srcScale]

example : ProgramCert (Lift.id language model) Eq (fun _ => Eq) liftedSwap.ast srcSwap :=
  liftedSwap.cert

/--
info: (program
  (define f0 main (v1 (prod (int 32) (int 32))) (prod (int 32) (int 32))
    (let v2 (int 32) (snd v1))
    (let v3 (int 32) (fst v1))
    (let v4 (prod (int 32) (int 32)) (pair v2 v3))
    (ret v4))
  (define f5 main (v6 unit) (prod (int 32) (int 32))
    (let v7 (int 32) (lit 0))
    (let v8 (int 32) (lit 1))
    (let v9 (prod (int 32) (int 32)) (pair v7 v8))
    (ret v9))
  (define f10 main (v11 (prod (int 32) (int 32))) (prod (int 32) (int 32))
    (let v12 (int 32) (fst v11))
    (let v13 (int 32) (fst v11))
    (let v14 (int 32) (bvAdd v12 v13))
    (let v15 (int 32) (snd v11))
    (let v16 (prod (int 32) (int 32)) (pair v14 v15))
    (ret v16))
  (main main (v17 (int 32)) (int 32)
    (let v18 (int 32) (lit 1))
    (let v19 (int 32) (bvAdd v17 v18))
    (let v20 (prod (int 32) (int 32)) (pair v17 v19))
    (let v21 (prod (int 32) (int 32)) (app f0 v20))
    (let v22 (prod (int 32) (int 32)) (app f10 v21))
    (let v23 unit (lit ()))
    (let v24 (prod (int 32) (int 32)) (app f5 v23))
    (let v25 (prod (int 32) (int 32)) (app f0 v24))
    (let v26 (int 32) (fst v25))
    (let v27 (int 32) (fst v22))
    (let v28 (int 32) (bvAdd v26 v27))
    (let v29 (int 32) (snd v24))
    (let v30 (int 32) (bvAdd v28 v29))
    (ret v30)))
-/
#guard_msgs in #eval IO.println liftedSwap.ast.pretty

/--
info: 'Freigen.Ast.Examples.liftedSwap.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSwap.cert

/-! ## Structures without data

They are packed as `unit`. -/

structure Tick where

structure Ok : Type where
  ok : 1 < 2

def srcTick (t : Tick) : Src .main Tick := pure t

def mkOk (_ : BitVec 32) : Src .main Ok := pure ⟨by decide⟩

def srcTicks (x : BitVec 32) : Src .main (BitVec 32) := do
  let _o ← mkOk x
  let t : Tick := {}
  let _u ← srcTick t
  pure x

lift_program liftedTicks := srcTicks using [mkOk, srcTick]

/--
info: (program
  (define f0 main (v1 (int 32)) unit (let v2 unit (lit ())) (ret v2))
  (define f3 main (v4 unit) unit (ret v4))
  (main main (v5 (int 32)) (int 32)
    (let v6 unit (app f0 v5))
    (let v7 unit (lit ()))
    (let v8 unit (app f3 v7))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedTicks.ast.pretty

/-! ## Arrays and vectors of structures

Packed elementwise (`xs.map pack`); their builtins compute on packings. -/

/-- Reads, under a bounds check. -/
def srcSumArr (xs : Array Point) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  for i in (0 : BitVec 32)...<8 do
    if h : i < BitVec.ofNat 32 xs.size then
      acc := acc + (xs[i.toNat]'(toNat_lt_size h)).x
    else pure ()
  pure acc

lift_program liftedSumArr := srcSumArr

example : ProgramCert (Lift.id language model)
    (fun v (a : Array Point) => v = a.map fun s => (s.x, s.y)) (fun _ => Eq)
    liftedSumArr.ast srcSumArr :=
  liftedSumArr.cert

/-- Building an array. -/
def srcBuild (c : BitVec 32) : Src .main (Array Point) :=
  pure ((#[] : Array Point).push { x := c, y := c } |>.push { x := 0, y := c })

lift_program liftedBuild := srcBuild

/--
info: (program
  (main main (v0 (int 32)) (array (prod (int 32) (int 32)))
    (let v1 (array (prod (int 32) (int 32))) (arrEmpty))
    (let v2 (prod (int 32) (int 32)) (pair v0 v0))
    (let v3 (array (prod (int 32) (int 32))) (arrPush v1 v2))
    (let v4 (int 32) (lit 0))
    (let v5 (prod (int 32) (int 32)) (pair v4 v0))
    (let v6 (array (prod (int 32) (int 32))) (arrPush v3 v5))
    (ret v6)))
-/
#guard_msgs in #eval IO.println liftedBuild.ast.pretty

/-- Vector reads and an update. -/
def srcVec (v : Vector Point 3) : Src .main (Vector Point 3) :=
  pure (v.set 0 { x := v[2].x, y := v[1].y })

lift_program liftedVec := srcVec

/--
info: (program
  (main main (v0 (vec 3 (prod (int 32) (int 32)))) (vec 3 (prod (int 32) (int 32)))
    (let v1 (int 32) (lit 2))
    (let v2 (prod (int 32) (int 32)) (vecGet v0 v1))
    (let v3 (int 32) (lit 1))
    (let v4 (prod (int 32) (int 32)) (vecGet v0 v3))
    (let v5 (int 32) (fst v2))
    (let v6 (int 32) (snd v4))
    (let v7 (prod (int 32) (int 32)) (pair v5 v6))
    (let v8 (int 32) (lit 0))
    (let v9 (vec 3 (prod (int 32) (int 32))) (vecSet v0 v8 v7))
    (ret v9)))
-/
#guard_msgs in #eval IO.println liftedVec.ast.pretty

def srcSumVec (v : Vector Point 2) : Src .main (BitVec 32) := pure (v[0].x + v[1].y)

/-- A vector literal, passed to a helper (whose relation is the packing `v.map pack`). -/
def srcLit (c : BitVec 32) : Src .main (BitVec 32) := do
  let v : Vector Point 2 := #v[{ x := c, y := 0 }, { x := 1, y := c }]
  let s ← srcSumVec v
  pure (s + v[1].x)

lift_program liftedLit := srcLit using [srcSumVec]

/--
info: (program
  (define f0 main (v1 (vec 2 (prod (int 32) (int 32)))) (int 32)
    (let v2 (int 32) (lit 0))
    (let v3 (prod (int 32) (int 32)) (vecGet v1 v2))
    (let v4 (int 32) (fst v3))
    (let v5 (int 32) (lit 1))
    (let v6 (prod (int 32) (int 32)) (vecGet v1 v5))
    (let v7 (int 32) (snd v6))
    (let v8 (int 32) (bvAdd v4 v7))
    (ret v8))
  (main main (v9 (int 32)) (int 32)
    (let v10 (int 32) (lit 0))
    (let v11 (prod (int 32) (int 32)) (pair v9 v10))
    (let v12 (int 32) (lit 1))
    (let v13 (prod (int 32) (int 32)) (pair v12 v9))
    (let v14 (vec 2 (prod (int 32) (int 32))) (vecLit v11 v13))
    (let v15 (int 32) (app f0 v14))
    (let v16 (int 32) (lit 1))
    (let v17 (prod (int 32) (int 32)) (vecGet v14 v16))
    (let v18 (int 32) (fst v17))
    (let v19 (int 32) (bvAdd v15 v18))
    (ret v19)))
-/
#guard_msgs in #eval IO.println liftedLit.ast.pretty

/--
info: 'Freigen.Ast.Examples.liftedSumArr.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSumArr.cert
/--
info: 'Freigen.Ast.Examples.liftedBuild.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedBuild.cert
/--
info: 'Freigen.Ast.Examples.liftedVec.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedVec.cert
/--
info: 'Freigen.Ast.Examples.liftedLit.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedLit.cert
/--
info: 'Freigen.Ast.Examples.liftedTicks.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedTicks.cert

/-! ## Rejected structures -/

/-- A data field depending on another. -/
structure Sized where
  n : Nat
  v : Vector (BitVec 32) n

def srcSized (_s : Sized) : Src .main (BitVec 32) := pure 0

/--
error: lift: the structure `Freigen.Ast.Examples.Sized` cannot be represented as a product: its fields must be proofs, or data (object types, such structures, or types the lift represents) whose AST types depend on no other field
  Sized
-/
#guard_msgs in lift_program badSized := srcSized

end Freigen.Ast.Examples
