import Freigen.Ast.Macro
import Freigen.Ast.Examples.Cert

/-!
Counted loops, `for i in lo...<hi` with a `BitVec 32` counter, lifted by the
macro to `Expr.forRange`. Every generated AST is pinned in its printed form.
-/

namespace Freigen.Ast.Examples

/-- A sum over the range, using its membership proof's binder. -/
def srcSum (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  for _h : i in (0 : BitVec 32)...<n do
    acc := acc + i
  pure acc

lift_program liftedSum := srcSum

example : ProgramCert (Lift.id language model) (fun _ => .self _) liftedSum.ast srcSum :=
  liftedSum.cert

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (lit (int 32) 0))
    (let v2 (lit (int 32) 0))
    (let f3
      (fun (v4 (prod (int 32) (int 32)))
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
              (fun (v14 (prod (int 32) (int 32)))
                (let v15 (fst v14))
                (let v16 (app f3 v14))
                (let v17 (fst v16))
                (let v18 (snd v16))
                (let v19 (lit (int 32) 1))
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
#guard_msgs in #eval IO.println liftedSum.ast.pretty

/-- info: 'Freigen.Ast.Examples.liftedSum.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSum.cert

/-- `break` in a branch: the body stops with `(state, false)`. -/
def srcBreak (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    if decide (acc < 100) then acc := acc + i else break
  pure acc

lift_program liftedBreak := srcBreak

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (lit (int 32) 0))
    (let v2 (lit (int 32) 0))
    (let f3
      (fun (v4 (prod (int 32) (int 32)))
        (let v5 (fst v4))
        (let v6 (snd v4))
        (let v7 (lit (int 32) 100))
        (let v8 (bvULt v6 v7))
        (let v9
          (if v8
            (do
              (let v10 (bvAdd v6 v5))
              (let v11 (lit bool true))
              (let v12 (pair v10 v11))
              (ret v12))
            (do (let v13 (lit bool false)) (let v14 (pair v6 v13)) (ret v14))))
        (ret v9)))
    (let v15 (bvULt v2 v0))
    (let v16
      (if v15
        (do
          (let v17 (pair v2 v1))
          (let v18
            (loop v17
              (fun (v19 (prod (int 32) (int 32)))
                (let v20 (fst v19))
                (let v21 (app f3 v19))
                (let v22 (fst v21))
                (let v23 (snd v21))
                (let v24 (lit (int 32) 1))
                (let v25 (bvAdd v20 v24))
                (let v26 (bvULt v25 v0))
                (let v27 (and v23 v26))
                (let v28 (pair v25 v22))
                (let v29 (pair v28 v27))
                (ret v29))))
          (let v30 (snd v18))
          (ret v30))
        (ret v1)))
    (ret v16)))
-/
#guard_msgs in #eval IO.println liftedBreak.ast.pretty

/-- Effects in the body, and no mutable state: the state is `()`. -/
def srcPrintAll (n : BitVec 32) : Src .main Unit := do
  for i in (1 : BitVec 32)...<n do
    srcPrint i

lift_program liftedPrintAll := srcPrintAll ops [srcPrint]

/--
info: (program
  (main main (v0 (int 32)) unit
    (let v1 (lit (int 32) 1))
    (let v2 (lit unit ()))
    (let f3
      (fun (v4 (prod (int 32) unit))
        (let v5 (fst v4))
        (let v6 (snd v4))
        (let v7 (op print v5))
        (let v8 (lit bool true))
        (let v9 (pair v2 v8))
        (ret v9)))
    (let v10 (bvULt v1 v0))
    (let v11
      (if v10
        (do
          (let v12 (pair v1 v2))
          (let v13
            (loop v12
              (fun (v14 (prod (int 32) unit))
                (let v15 (fst v14))
                (let v16 (app f3 v14))
                (let v17 (fst v16))
                (let v18 (snd v16))
                (let v19 (lit (int 32) 1))
                (let v20 (bvAdd v15 v19))
                (let v21 (bvULt v20 v0))
                (let v22 (and v18 v21))
                (let v23 (pair v20 v17))
                (let v24 (pair v23 v22))
                (ret v24))))
          (let v25 (snd v13))
          (ret v25))
        (ret v2)))
    (let v26 (lit unit ()))
    (ret v26)))
-/
#guard_msgs in #eval IO.println liftedPrintAll.ast.pretty

/-- A nested loop, whose range starts at the outer counter. -/
def srcNested (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    for j in i...<n do
      acc := acc + i * j
  pure acc

lift_program liftedNested := srcNested

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (lit (int 32) 0))
    (let v2 (lit (int 32) 0))
    (let f3
      (fun (v4 (prod (int 32) (int 32)))
        (let v5 (fst v4))
        (let v6 (snd v4))
        (let f7
          (fun (v8 (prod (int 32) (int 32)))
            (let v9 (fst v8))
            (let v10 (snd v8))
            (let v11 (bvMul v5 v9))
            (let v12 (bvAdd v10 v11))
            (let v13 (lit bool true))
            (let v14 (pair v12 v13))
            (ret v14)))
        (let v15 (bvULt v5 v0))
        (let v16
          (if v15
            (do
              (let v17 (pair v5 v6))
              (let v18
                (loop v17
                  (fun (v19 (prod (int 32) (int 32)))
                    (let v20 (fst v19))
                    (let v21 (app f7 v19))
                    (let v22 (fst v21))
                    (let v23 (snd v21))
                    (let v24 (lit (int 32) 1))
                    (let v25 (bvAdd v20 v24))
                    (let v26 (bvULt v25 v0))
                    (let v27 (and v23 v26))
                    (let v28 (pair v25 v22))
                    (let v29 (pair v28 v27))
                    (ret v29))))
              (let v30 (snd v18))
              (ret v30))
            (ret v6)))
        (let v31 (lit bool true))
        (let v32 (pair v16 v31))
        (ret v32)))
    (let v33 (bvULt v2 v0))
    (let v34
      (if v33
        (do
          (let v35 (pair v2 v1))
          (let v36
            (loop v35
              (fun (v37 (prod (int 32) (int 32)))
                (let v38 (fst v37))
                (let v39 (app f3 v37))
                (let v40 (fst v39))
                (let v41 (snd v39))
                (let v42 (lit (int 32) 1))
                (let v43 (bvAdd v38 v42))
                (let v44 (bvULt v43 v0))
                (let v45 (and v41 v44))
                (let v46 (pair v43 v40))
                (let v47 (pair v46 v45))
                (ret v47))))
          (let v48 (snd v36))
          (ret v48))
        (ret v1)))
    (ret v34)))
-/
#guard_msgs in #eval IO.println liftedNested.ast.pretty

/-! ## Early exit -/

/-- `break` without an `else`. Since Lean's new `do` elaborator (v4.32) the
rest of the body is inlined into the `if` branches, so no join point over the
state remains and the loop lifts. -/
def srcEarly (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    if i == 3 then break
    acc := acc + i
  pure acc

lift_program liftedEarly := srcEarly

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (lit (int 32) 0))
    (let v2 (lit (int 32) 0))
    (let f3
      (fun (v4 (prod (int 32) (int 32)))
        (let v5 (fst v4))
        (let v6 (snd v4))
        (let v7 (lit (int 32) 3))
        (let v8 (bvEq v5 v7))
        (let v9
          (if v8
            (do (let v10 (lit bool false)) (let v11 (pair v6 v10)) (ret v11))
            (do
              (let v12 (bvAdd v6 v5))
              (let v13 (lit bool true))
              (let v14 (pair v12 v13))
              (ret v14))))
        (ret v9)))
    (let v15 (bvULt v2 v0))
    (let v16
      (if v15
        (do
          (let v17 (pair v2 v1))
          (let v18
            (loop v17
              (fun (v19 (prod (int 32) (int 32)))
                (let v20 (fst v19))
                (let v21 (app f3 v19))
                (let v22 (fst v21))
                (let v23 (snd v21))
                (let v24 (lit (int 32) 1))
                (let v25 (bvAdd v20 v24))
                (let v26 (bvULt v25 v0))
                (let v27 (and v23 v26))
                (let v28 (pair v25 v22))
                (let v29 (pair v28 v27))
                (ret v29))))
          (let v30 (snd v18))
          (ret v30))
        (ret v1)))
    (ret v16)))
-/
#guard_msgs in #eval IO.println liftedEarly.ast.pretty

/-- Several mutable variables: the loop state is a nested pair. -/
def srcTwoVars (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  let mut cnt : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    acc := acc + i
    cnt := cnt + 1
  pure (acc + cnt)

lift_program liftedTwoVars := srcTwoVars

example : ProgramCert (Lift.id language model) (fun _ => .self _) liftedTwoVars.ast srcTwoVars :=
  liftedTwoVars.cert

/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (lit (int 32) 0))
    (let v2 (lit (int 32) 0))
    (let v3 (lit (int 32) 0))
    (let v4 (pair v1 v2))
    (let f5
      (fun (v6 (prod (int 32) (prod (int 32) (int 32))))
        (let v7 (fst v6))
        (let v8 (snd v6))
        (let v9 (fst v8))
        (let v10 (snd v8))
        (let v11 (bvAdd v9 v7))
        (let v12 (lit (int 32) 1))
        (let v13 (bvAdd v10 v12))
        (let v14 (pair v11 v13))
        (let v15 (lit bool true))
        (let v16 (pair v14 v15))
        (ret v16)))
    (let v17 (bvULt v3 v0))
    (let v18
      (if v17
        (do
          (let v19 (pair v3 v4))
          (let v20
            (loop v19
              (fun (v21 (prod (int 32) (prod (int 32) (int 32))))
                (let v22 (fst v21))
                (let v23 (app f5 v21))
                (let v24 (fst v23))
                (let v25 (snd v23))
                (let v26 (lit (int 32) 1))
                (let v27 (bvAdd v22 v26))
                (let v28 (bvULt v27 v0))
                (let v29 (and v25 v28))
                (let v30 (pair v27 v24))
                (let v31 (pair v30 v29))
                (ret v31))))
          (let v32 (snd v20))
          (ret v32))
        (ret v4)))
    (let v33 (fst v18))
    (let v34 (snd v18))
    (let v35 (bvAdd v33 v34))
    (ret v35)))
-/
#guard_msgs in #eval IO.println liftedTwoVars.ast.pretty

end Freigen.Ast.Examples
