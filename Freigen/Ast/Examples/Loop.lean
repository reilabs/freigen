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
        (let v7 (Cast 33 v6))
        (let v8 (Cast 33 v5))
        (let v9 (UAdd v7 v8))
        (let v10 (Cast 32 v9))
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
              (fun (v17 (prod (int 32) (int 32)))
                (let v18 (fst v17))
                (let v19 (app f3 v17))
                (let v20 (fst v19))
                (let v21 (snd v19))
                (let v22 (lit (int 32) 1))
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
        (let v8 (ULt v6 v7))
        (let v9
          (if v8
            (do
              (let v10 (Cast 33 v6))
              (let v11 (Cast 33 v5))
              (let v12 (UAdd v10 v11))
              (let v13 (Cast 32 v12))
              (let v14 (lit bool true))
              (let v15 (pair v13 v14))
              (ret v15))
            (do (let v16 (lit bool false)) (let v17 (pair v6 v16)) (ret v17))))
        (ret v9)))
    (let v18 (ULt v2 v0))
    (let v19
      (if v18
        (do
          (let v20 (pair v2 v1))
          (let v21
            (loop v20
              (fun (v22 (prod (int 32) (int 32)))
                (let v23 (fst v22))
                (let v24 (app f3 v22))
                (let v25 (fst v24))
                (let v26 (snd v24))
                (let v27 (lit (int 32) 1))
                (let v28 (UAdd v23 v27))
                (let v29 (ULt v28 v0))
                (let v30 (and v26 v29))
                (let v31 (pair v28 v25))
                (let v32 (pair v31 v30))
                (ret v32))))
          (let v33 (snd v21))
          (ret v33))
        (ret v1)))
    (ret v19)))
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
    (let v10 (ULt v1 v0))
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
                (let v20 (UAdd v15 v19))
                (let v21 (ULt v20 v0))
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
            (let v11 (Cast 64 v5))
            (let v12 (Cast 64 v9))
            (let v13 (UMul v11 v12))
            (let v14 (Cast 32 v13))
            (let v15 (Cast 33 v10))
            (let v16 (Cast 33 v14))
            (let v17 (UAdd v15 v16))
            (let v18 (Cast 32 v17))
            (let v19 (lit bool true))
            (let v20 (pair v18 v19))
            (ret v20)))
        (let v21 (ULt v5 v0))
        (let v22
          (if v21
            (do
              (let v23 (pair v5 v6))
              (let v24
                (loop v23
                  (fun (v25 (prod (int 32) (int 32)))
                    (let v26 (fst v25))
                    (let v27 (app f7 v25))
                    (let v28 (fst v27))
                    (let v29 (snd v27))
                    (let v30 (lit (int 32) 1))
                    (let v31 (UAdd v26 v30))
                    (let v32 (ULt v31 v0))
                    (let v33 (and v29 v32))
                    (let v34 (pair v31 v28))
                    (let v35 (pair v34 v33))
                    (ret v35))))
              (let v36 (snd v24))
              (ret v36))
            (ret v6)))
        (let v37 (lit bool true))
        (let v38 (pair v22 v37))
        (ret v38)))
    (let v39 (ULt v2 v0))
    (let v40
      (if v39
        (do
          (let v41 (pair v2 v1))
          (let v42
            (loop v41
              (fun (v43 (prod (int 32) (int 32)))
                (let v44 (fst v43))
                (let v45 (app f3 v43))
                (let v46 (fst v45))
                (let v47 (snd v45))
                (let v48 (lit (int 32) 1))
                (let v49 (UAdd v44 v48))
                (let v50 (ULt v49 v0))
                (let v51 (and v47 v50))
                (let v52 (pair v49 v46))
                (let v53 (pair v52 v51))
                (ret v53))))
          (let v54 (snd v42))
          (ret v54))
        (ret v1)))
    (ret v40)))
-/
#guard_msgs in #eval IO.println liftedNested.ast.pretty

/-! ## Rejected loops -/

/-- `break` without an `else`: the rest of the body is a join point over the
state and the branch's result. -/
def srcEarly (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    if i == 3 then break
    acc := acc + i
  pure acc

/--
error: lift: join points with several arguments are not supported; they come from mutable variables
  fun acc y =>
    have acc := acc + i;
    do
    pure PUnit.unit
    pure (ForInStep.yield acc)
-/
#guard_msgs in lift_program badEarly := srcEarly

end Freigen.Ast.Examples
