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
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 0))
    (let f3 (fn (prod (int 32) (int 32)) (prod (int 32) bool))
      (fun (v4 (prod (int 32) (int 32)))
        (let v5 (int 32) (fst v4))
        (let v6 (int 32) (snd v4))
        (let v7 (int 32) (bvAdd v6 v5))
        (let v8 bool (lit true))
        (let v9 (prod (int 32) bool) (pair v7 v8))
        (ret v9)))
    (let v10 bool (bvULt v2 v0))
    (let v11 (int 32)
      (if v10
        (do
          (let v12 (prod (int 32) (int 32)) (pair v2 v1))
          (let v13 (prod (int 32) (int 32))
            (loop v12
              (fun (v14 (prod (int 32) (int 32)))
                (let v15 (int 32) (fst v14))
                (let v16 (prod (int 32) bool) (app f3 v14))
                (let v17 (int 32) (fst v16))
                (let v18 bool (snd v16))
                (let v19 (int 32) (lit 1))
                (let v20 (int 32) (bvAdd v15 v19))
                (let v21 bool (bvULt v20 v0))
                (let v22 bool (and v18 v21))
                (let v23 (prod (int 32) (int 32)) (pair v20 v17))
                (let v24 (prod (prod (int 32) (int 32)) bool) (pair v23 v22))
                (ret v24))))
          (let v25 (int 32) (snd v13))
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
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 0))
    (let f3 (fn (prod (int 32) (int 32)) (prod (int 32) bool))
      (fun (v4 (prod (int 32) (int 32)))
        (let v5 (int 32) (fst v4))
        (let v6 (int 32) (snd v4))
        (let v7 (int 32) (lit 100))
        (let v8 bool (bvULt v6 v7))
        (let v9 (prod (int 32) bool)
          (if v8
            (do
              (let v10 (int 32) (bvAdd v6 v5))
              (let v11 bool (lit true))
              (let v12 (prod (int 32) bool) (pair v10 v11))
              (ret v12))
            (do
              (let v13 bool (lit false))
              (let v14 (prod (int 32) bool) (pair v6 v13))
              (ret v14))))
        (ret v9)))
    (let v15 bool (bvULt v2 v0))
    (let v16 (int 32)
      (if v15
        (do
          (let v17 (prod (int 32) (int 32)) (pair v2 v1))
          (let v18 (prod (int 32) (int 32))
            (loop v17
              (fun (v19 (prod (int 32) (int 32)))
                (let v20 (int 32) (fst v19))
                (let v21 (prod (int 32) bool) (app f3 v19))
                (let v22 (int 32) (fst v21))
                (let v23 bool (snd v21))
                (let v24 (int 32) (lit 1))
                (let v25 (int 32) (bvAdd v20 v24))
                (let v26 bool (bvULt v25 v0))
                (let v27 bool (and v23 v26))
                (let v28 (prod (int 32) (int 32)) (pair v25 v22))
                (let v29 (prod (prod (int 32) (int 32)) bool) (pair v28 v27))
                (ret v29))))
          (let v30 (int 32) (snd v18))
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
    (let v1 (int 32) (lit 1))
    (let v2 unit (lit ()))
    (let f3 (fn (prod (int 32) unit) (prod unit bool))
      (fun (v4 (prod (int 32) unit))
        (let v5 (int 32) (fst v4))
        (let v6 unit (snd v4))
        (let v7 unit (op print v5))
        (let v8 bool (lit true))
        (let v9 (prod unit bool) (pair v2 v8))
        (ret v9)))
    (let v10 bool (bvULt v1 v0))
    (let v11 unit
      (if v10
        (do
          (let v12 (prod (int 32) unit) (pair v1 v2))
          (let v13 (prod (int 32) unit)
            (loop v12
              (fun (v14 (prod (int 32) unit))
                (let v15 (int 32) (fst v14))
                (let v16 (prod unit bool) (app f3 v14))
                (let v17 unit (fst v16))
                (let v18 bool (snd v16))
                (let v19 (int 32) (lit 1))
                (let v20 (int 32) (bvAdd v15 v19))
                (let v21 bool (bvULt v20 v0))
                (let v22 bool (and v18 v21))
                (let v23 (prod (int 32) unit) (pair v20 v17))
                (let v24 (prod (prod (int 32) unit) bool) (pair v23 v22))
                (ret v24))))
          (let v25 unit (snd v13))
          (ret v25))
        (ret v2)))
    (let v26 unit (lit ()))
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
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 0))
    (let f3 (fn (prod (int 32) (int 32)) (prod (int 32) bool))
      (fun (v4 (prod (int 32) (int 32)))
        (let v5 (int 32) (fst v4))
        (let v6 (int 32) (snd v4))
        (let f7 (fn (prod (int 32) (int 32)) (prod (int 32) bool))
          (fun (v8 (prod (int 32) (int 32)))
            (let v9 (int 32) (fst v8))
            (let v10 (int 32) (snd v8))
            (let v11 (int 32) (bvMul v5 v9))
            (let v12 (int 32) (bvAdd v10 v11))
            (let v13 bool (lit true))
            (let v14 (prod (int 32) bool) (pair v12 v13))
            (ret v14)))
        (let v15 bool (bvULt v5 v0))
        (let v16 (int 32)
          (if v15
            (do
              (let v17 (prod (int 32) (int 32)) (pair v5 v6))
              (let v18 (prod (int 32) (int 32))
                (loop v17
                  (fun (v19 (prod (int 32) (int 32)))
                    (let v20 (int 32) (fst v19))
                    (let v21 (prod (int 32) bool) (app f7 v19))
                    (let v22 (int 32) (fst v21))
                    (let v23 bool (snd v21))
                    (let v24 (int 32) (lit 1))
                    (let v25 (int 32) (bvAdd v20 v24))
                    (let v26 bool (bvULt v25 v0))
                    (let v27 bool (and v23 v26))
                    (let v28 (prod (int 32) (int 32)) (pair v25 v22))
                    (let v29 (prod (prod (int 32) (int 32)) bool)
                      (pair v28 v27))
                    (ret v29))))
              (let v30 (int 32) (snd v18))
              (ret v30))
            (ret v6)))
        (let v31 bool (lit true))
        (let v32 (prod (int 32) bool) (pair v16 v31))
        (ret v32)))
    (let v33 bool (bvULt v2 v0))
    (let v34 (int 32)
      (if v33
        (do
          (let v35 (prod (int 32) (int 32)) (pair v2 v1))
          (let v36 (prod (int 32) (int 32))
            (loop v35
              (fun (v37 (prod (int 32) (int 32)))
                (let v38 (int 32) (fst v37))
                (let v39 (prod (int 32) bool) (app f3 v37))
                (let v40 (int 32) (fst v39))
                (let v41 bool (snd v39))
                (let v42 (int 32) (lit 1))
                (let v43 (int 32) (bvAdd v38 v42))
                (let v44 bool (bvULt v43 v0))
                (let v45 bool (and v41 v44))
                (let v46 (prod (int 32) (int 32)) (pair v43 v40))
                (let v47 (prod (prod (int 32) (int 32)) bool) (pair v46 v45))
                (ret v47))))
          (let v48 (int 32) (snd v36))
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
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 0))
    (let f3 (fn (prod (int 32) (int 32)) (prod (int 32) bool))
      (fun (v4 (prod (int 32) (int 32)))
        (let v5 (int 32) (fst v4))
        (let v6 (int 32) (snd v4))
        (let v7 (int 32) (lit 3))
        (let v8 bool (bvEq v5 v7))
        (let v9 (prod (int 32) bool)
          (if v8
            (do
              (let v10 bool (lit false))
              (let v11 (prod (int 32) bool) (pair v6 v10))
              (ret v11))
            (do
              (let v12 (int 32) (bvAdd v6 v5))
              (let v13 bool (lit true))
              (let v14 (prod (int 32) bool) (pair v12 v13))
              (ret v14))))
        (ret v9)))
    (let v15 bool (bvULt v2 v0))
    (let v16 (int 32)
      (if v15
        (do
          (let v17 (prod (int 32) (int 32)) (pair v2 v1))
          (let v18 (prod (int 32) (int 32))
            (loop v17
              (fun (v19 (prod (int 32) (int 32)))
                (let v20 (int 32) (fst v19))
                (let v21 (prod (int 32) bool) (app f3 v19))
                (let v22 (int 32) (fst v21))
                (let v23 bool (snd v21))
                (let v24 (int 32) (lit 1))
                (let v25 (int 32) (bvAdd v20 v24))
                (let v26 bool (bvULt v25 v0))
                (let v27 bool (and v23 v26))
                (let v28 (prod (int 32) (int 32)) (pair v25 v22))
                (let v29 (prod (prod (int 32) (int 32)) bool) (pair v28 v27))
                (ret v29))))
          (let v30 (int 32) (snd v18))
          (ret v30))
        (ret v1)))
    (ret v16)))
-/
#guard_msgs in #eval IO.println liftedEarly.ast.pretty

end Freigen.Ast.Examples
