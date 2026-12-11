module

public import Freigen.Ast.Macro
public import Freigen.Ast.Examples.Cert
meta import Freigen.Ast.Macro
meta import Freigen.Ast.Examples.Cert

public section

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
    (let v3 bool (bvULt v2 v0))
    (let v4 (int 32)
      (if v3
        (do
          (let v5 (prod (int 32) (int 32)) (pair v2 v1))
          (let v6 (prod (int 32) (int 32))
            (loop v5
              (fun (v7 (prod (int 32) (int 32)))
                (let v8 (int 32) (fst v7))
                (let v9 (int 32) (snd v7))
                (let v10 (int 32) (bvAdd v9 v8))
                (let v11 bool (lit true))
                (let v12 (prod (int 32) bool) (pair v10 v11))
                (let v13 (int 32) (fst v12))
                (let v14 bool (snd v12))
                (let v15 (int 32) (lit 1))
                (let v16 (int 32) (bvAdd v8 v15))
                (let v17 bool (bvULt v16 v0))
                (let v18 bool (and v14 v17))
                (let v19 (prod (int 32) (int 32)) (pair v16 v13))
                (let v20 (prod (prod (int 32) (int 32)) bool) (pair v19 v18))
                (ret v20))))
          (let v21 (int 32) (snd v6))
          (ret v21))
        (ret v1)))
    (ret v4)))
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
    (let v3 bool (bvULt v2 v0))
    (let v4 (int 32)
      (if v3
        (do
          (let v5 (prod (int 32) (int 32)) (pair v2 v1))
          (let v6 (prod (int 32) (int 32))
            (loop v5
              (fun (v7 (prod (int 32) (int 32)))
                (let v8 (int 32) (fst v7))
                (let v9 (int 32) (snd v7))
                (let v10 (int 32) (lit 100))
                (let v11 bool (bvULt v9 v10))
                (let v12 (prod (int 32) bool)
                  (if v11
                    (do
                      (let v13 (int 32) (bvAdd v9 v8))
                      (let v14 bool (lit true))
                      (let v15 (prod (int 32) bool) (pair v13 v14))
                      (ret v15))
                    (do
                      (let v16 bool (lit false))
                      (let v17 (prod (int 32) bool) (pair v9 v16))
                      (ret v17))))
                (let v18 (int 32) (fst v12))
                (let v19 bool (snd v12))
                (let v20 (int 32) (lit 1))
                (let v21 (int 32) (bvAdd v8 v20))
                (let v22 bool (bvULt v21 v0))
                (let v23 bool (and v19 v22))
                (let v24 (prod (int 32) (int 32)) (pair v21 v18))
                (let v25 (prod (prod (int 32) (int 32)) bool) (pair v24 v23))
                (ret v25))))
          (let v26 (int 32) (snd v6))
          (ret v26))
        (ret v1)))
    (ret v4)))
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
    (let v3 bool (bvULt v1 v0))
    (let v4 unit
      (if v3
        (do
          (let v5 (prod (int 32) unit) (pair v1 v2))
          (let v6 (prod (int 32) unit)
            (loop v5
              (fun (v7 (prod (int 32) unit))
                (let v8 (int 32) (fst v7))
                (let v9 unit (snd v7))
                (let v10 unit (op print v8))
                (let v11 bool (lit true))
                (let v12 (prod unit bool) (pair v2 v11))
                (let v13 unit (fst v12))
                (let v14 bool (snd v12))
                (let v15 (int 32) (lit 1))
                (let v16 (int 32) (bvAdd v8 v15))
                (let v17 bool (bvULt v16 v0))
                (let v18 bool (and v14 v17))
                (let v19 (prod (int 32) unit) (pair v16 v13))
                (let v20 (prod (prod (int 32) unit) bool) (pair v19 v18))
                (ret v20))))
          (let v21 unit (snd v6))
          (ret v21))
        (ret v2)))
    (let v22 unit (lit ()))
    (ret v22)))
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
    (let v3 bool (bvULt v2 v0))
    (let v4 (int 32)
      (if v3
        (do
          (let v5 (prod (int 32) (int 32)) (pair v2 v1))
          (let v6 (prod (int 32) (int 32))
            (loop v5
              (fun (v7 (prod (int 32) (int 32)))
                (let v8 (int 32) (fst v7))
                (let v9 (int 32) (snd v7))
                (let v10 bool (bvULt v8 v0))
                (let v11 (int 32)
                  (if v10
                    (do
                      (let v12 (prod (int 32) (int 32)) (pair v8 v9))
                      (let v13 (prod (int 32) (int 32))
                        (loop v12
                          (fun (v14 (prod (int 32) (int 32)))
                            (let v15 (int 32) (fst v14))
                            (let v16 (int 32) (snd v14))
                            (let v17 (int 32) (bvMul v8 v15))
                            (let v18 (int 32) (bvAdd v16 v17))
                            (let v19 bool (lit true))
                            (let v20 (prod (int 32) bool) (pair v18 v19))
                            (let v21 (int 32) (fst v20))
                            (let v22 bool (snd v20))
                            (let v23 (int 32) (lit 1))
                            (let v24 (int 32) (bvAdd v15 v23))
                            (let v25 bool (bvULt v24 v0))
                            (let v26 bool (and v22 v25))
                            (let v27 (prod (int 32) (int 32)) (pair v24 v21))
                            (let v28 (prod (prod (int 32) (int 32)) bool)
                              (pair v27 v26))
                            (ret v28))))
                      (let v29 (int 32) (snd v13))
                      (ret v29))
                    (ret v9)))
                (let v30 bool (lit true))
                (let v31 (prod (int 32) bool) (pair v11 v30))
                (let v32 (int 32) (fst v31))
                (let v33 bool (snd v31))
                (let v34 (int 32) (lit 1))
                (let v35 (int 32) (bvAdd v8 v34))
                (let v36 bool (bvULt v35 v0))
                (let v37 bool (and v33 v36))
                (let v38 (prod (int 32) (int 32)) (pair v35 v32))
                (let v39 (prod (prod (int 32) (int 32)) bool) (pair v38 v37))
                (ret v39))))
          (let v40 (int 32) (snd v6))
          (ret v40))
        (ret v1)))
    (ret v4)))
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
    (let v3 bool (bvULt v2 v0))
    (let v4 (int 32)
      (if v3
        (do
          (let v5 (prod (int 32) (int 32)) (pair v2 v1))
          (let v6 (prod (int 32) (int 32))
            (loop v5
              (fun (v7 (prod (int 32) (int 32)))
                (let v8 (int 32) (fst v7))
                (let v9 (int 32) (snd v7))
                (let v10 (int 32) (lit 3))
                (let v11 bool (bvEq v8 v10))
                (let v12 (prod (int 32) bool)
                  (if v11
                    (do
                      (let v13 bool (lit false))
                      (let v14 (prod (int 32) bool) (pair v9 v13))
                      (ret v14))
                    (do
                      (let v15 (int 32) (bvAdd v9 v8))
                      (let v16 bool (lit true))
                      (let v17 (prod (int 32) bool) (pair v15 v16))
                      (ret v17))))
                (let v18 (int 32) (fst v12))
                (let v19 bool (snd v12))
                (let v20 (int 32) (lit 1))
                (let v21 (int 32) (bvAdd v8 v20))
                (let v22 bool (bvULt v21 v0))
                (let v23 bool (and v19 v22))
                (let v24 (prod (int 32) (int 32)) (pair v21 v18))
                (let v25 (prod (prod (int 32) (int 32)) bool) (pair v24 v23))
                (ret v25))))
          (let v26 (int 32) (snd v6))
          (ret v26))
        (ret v1)))
    (ret v4)))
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
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 0))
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
                (let v14 (int 32) (bvAdd v12 v10))
                (let v15 (int 32) (lit 1))
                (let v16 (int 32) (bvAdd v13 v15))
                (let v17 (prod (int 32) (int 32)) (pair v14 v16))
                (let v18 bool (lit true))
                (let v19 (prod (prod (int 32) (int 32)) bool) (pair v17 v18))
                (let v20 (prod (int 32) (int 32)) (fst v19))
                (let v21 bool (snd v19))
                (let v22 (int 32) (lit 1))
                (let v23 (int 32) (bvAdd v10 v22))
                (let v24 bool (bvULt v23 v0))
                (let v25 bool (and v21 v24))
                (let v26 (prod (int 32) (prod (int 32) (int 32)))
                  (pair v23 v20))
                (let v27 (prod (prod (int 32) (prod (int 32) (int 32))) bool)
                  (pair v26 v25))
                (ret v27))))
          (let v28 (prod (int 32) (int 32)) (snd v8))
          (ret v28))
        (ret v4)))
    (let v29 (int 32) (fst v6))
    (let v30 (int 32) (snd v6))
    (let v31 (int 32) (bvAdd v29 v30))
    (ret v31)))
-/
#guard_msgs in #eval IO.println liftedTwoVars.ast.pretty

end Freigen.Ast.Examples
