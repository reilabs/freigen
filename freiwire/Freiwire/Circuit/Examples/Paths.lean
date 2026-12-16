module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

set_option linter.concreteInstances false

open Freigen

/-!
One function, `maj` of three bytes followed by an addition `mod 2^8`, written
in the different ways the DSL allows, picked by asking the backend:

- **Bits** (`hasBitCommitments`): bitwise operations, which are free there.
- **Spread** (a prime above `2^18`): the sum of the three spreads holds the
  majority in the high bit of each 2-bit slot. A hint splits it into its even
  and odd halves, one equation checks them; the sums are unchecked additions,
  which fit by their operands' widths (`+!`).
- **Portable** (any other backend): pure wrapping arithmetic and `oddBits`,
  left to the backend.

Each is correct on every backend; the choice is about cost. The printed
program is the Rust crate's `paths` fixture.
-/

namespace Freiwire.Circuit.Examples.Paths

open Ast Lift

variable [ctx : Context]

/-- `a + b`, unchecked: it fits by the operands' widths. The proof is elaborated at once:
postponed to the end of the definition, it would leave the types of the binds after it
pending, which the `do` elaborator handles badly. -/
local elab:65 a:term:65 " +! " b:term:66 : term <= ty => do
  let e ← Lean.Elab.Term.elabTerm (← `(WI.addFits $a $b (by wi_fits))) ty
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  Lean.instantiateMVars e

/-- The bits of `x` at even positions. -/
def compact (x : BitVec 16) : Hint (BitVec 8) := do
  let x := x &&& 0x5555
  let x := (x ||| (x >>> (1 : BitVec 16))) &&& 0x3333
  let x := (x ||| (x >>> (2 : BitVec 16))) &&& 0x0F0F
  let x := (x ||| (x >>> (4 : BitVec 16))) &&& 0x00FF
  pure (x.setWidth 8)

/-- `maj`, bitwise. -/
def majBits (x : WI 8 × WI 8 × WI 8) : Circuit (WI 8) :=
  pure ((x.1 &&& x.2.1) ^^^ (x.1 &&& x.2.2) ^^^ (x.2.1 &&& x.2.2))

/-- `maj`, the odd half of the sum of the spreads: its halves from a hint, one equation. -/
def majSpread (x : WI 8 × WI 8 × WI 8) : Circuit (WI 8) := do
  let s := WI.setWidth 18 (WI.spread x.1) +! WI.setWidth 18 (WI.spread x.2.1) +!
    WI.setWidth 18 (WI.spread x.2.2)
  let eo ← hint do
    let v := (← read s).setWidth 16
    pure (← compact v, ← compact (v >>> (1 : BitVec 16)))
  let _ ← assertEq s (WI.setWidth 18 (WI.spread eo.1) +! WI.setWidth 18 ((WI.spread eo.2) ++ (0 : WI 1)))
  pure eo.2

/-- `maj`, portable: the odd bits of the sum of the spreads. -/
def majPortable (x : WI 8 × WI 8 × WI 8) : Circuit (WI 8) :=
  pure (WI.oddBits ((WI.spread x.1) + (WI.spread x.2.1) + (WI.spread x.2.2)))

/-- `x + y mod 2^8`: the sum and its carry from a hint, one equation. -/
def addCarry (x : WI 8 × WI 8) : Circuit (WI 8) := do
  let rc ← hint do
    let s := (← read x.1).setWidth 9 + (← read x.2).setWidth 9
    pure (s.setWidth 8, (s >>> (8 : BitVec 9)).setWidth 1)
  let _ ← assertEq (WI.setWidth 9 x.1 +! WI.setWidth 9 x.2) (rc.2 ++ rc.1)
  pure rc.1

/-- `maj(a, b, c) + a mod 2^8`, by the cheapest implementation the backend supports. -/
def srcPaths (x : WI 8 × WI 8 × WI 8) : Circuit (WI 8) := do
  if ← hasBitCommitments then
    let m ← majBits x
    pure (m + x.1)
  else if (← primeGt (262144 : BitVec 19)).isSome then
    let m ← majSpread x
    addCarry (m, x.1)
  else
    let m ← majPortable x
    pure (m + x.1)

lift_program liftedPaths := srcPaths via lift using [compact, majBits, majSpread, majPortable,
  addCarry]

/--
info: (program
  (define f0 hint (v1 (int 16)) (int 8)
    (let v2 (int 16) (lit 21845))
    (let v3 (int 16) (bvAnd v1 v2))
    (let v4 (int 16) (lit 1))
    (let v5 (int 16) (bvUShr v3 v4))
    (let v6 (int 16) (bvOr v3 v5))
    (let v7 (int 16) (lit 13107))
    (let v8 (int 16) (bvAnd v6 v7))
    (let v9 (int 16) (lit 2))
    (let v10 (int 16) (bvUShr v8 v9))
    (let v11 (int 16) (bvOr v8 v10))
    (let v12 (int 16) (lit 3855))
    (let v13 (int 16) (bvAnd v11 v12))
    (let v14 (int 16) (lit 4))
    (let v15 (int 16) (bvUShr v13 v14))
    (let v16 (int 16) (bvOr v13 v15))
    (let v17 (int 16) (lit 255))
    (let v18 (int 16) (bvAnd v16 v17))
    (let v19 (int 8) (bvCast v18))
    (ret v19))
  (define f20 constraint (v21 (prod (wint 8) (prod (wint 8) (wint 8)))) (wint 8)
    (let v22 (wint 8) (fst v21))
    (let v23 (prod (wint 8) (wint 8)) (snd v21))
    (let v24 (wint 8) (fst v23))
    (let v25 (wint 8) (op (and 8) v22 v24))
    (let v26 (wint 8) (fst v21))
    (let v27 (prod (wint 8) (wint 8)) (snd v21))
    (let v28 (wint 8) (snd v27))
    (let v29 (wint 8) (op (and 8) v26 v28))
    (let v30 (wint 8) (op (xor 8) v25 v29))
    (let v31 (prod (wint 8) (wint 8)) (snd v21))
    (let v32 (wint 8) (fst v31))
    (let v33 (prod (wint 8) (wint 8)) (snd v21))
    (let v34 (wint 8) (snd v33))
    (let v35 (wint 8) (op (and 8) v32 v34))
    (let v36 (wint 8) (op (xor 8) v30 v35))
    (ret v36))
  (define f37 constraint (v38 (prod (wint 8) (prod (wint 8) (wint 8)))) (wint 8)
    (let v39 (wint 8) (fst v38))
    (let v40 (wint 16) (op (spread 8) v39))
    (let v41 (wint 18) (op (setWidth 16 18) v40))
    (let v42 (prod (wint 8) (wint 8)) (snd v38))
    (let v43 (wint 8) (fst v42))
    (let v44 (wint 16) (op (spread 8) v43))
    (let v45 (wint 18) (op (setWidth 16 18) v44))
    (let v46 (wint 18) (op (unchecked (addNoOvf 18)) v41 v45))
    (let v47 (prod (wint 8) (wint 8)) (snd v38))
    (let v48 (wint 8) (snd v47))
    (let v49 (wint 16) (op (spread 8) v48))
    (let v50 (wint 18) (op (setWidth 16 18) v49))
    (let v51 (wint 18) (op (unchecked (addNoOvf 18)) v46 v50))
    (let v52 unit (lit ()))
    (let v53 (prod (wint 8) (wint 8))
      (op (hint (prod (wint 8) (wint 8))) v52
        (block body hint (v54 unit)
          (let v55 (int 18) (op (read 18) v51))
          (let v56 (int 16) (bvCast v55))
          (let v57 (int 8) (app f0 v56))
          (let v58 (int 16) (lit 1))
          (let v59 (int 16) (bvUShr v56 v58))
          (let v60 (int 8) (app f0 v59))
          (let v61 (prod (int 8) (int 8)) (pair v57 v60))
          (ret v61))))
    (let v62 (wint 8) (fst v53))
    (let v63 (wint 16) (op (spread 8) v62))
    (let v64 (wint 18) (op (setWidth 16 18) v63))
    (let v65 (wint 8) (snd v53))
    (let v66 (wint 16) (op (spread 8) v65))
    (let v67 (wint 1) (op (const 1 0)))
    (let v68 (wint 17) (op (append 16 1) v66 v67))
    (let v69 (wint 18) (op (setWidth 17 18) v68))
    (let v70 (wint 18) (op (unchecked (addNoOvf 18)) v64 v69))
    (let v71 (prod (wint 18) (wint 18)) (pair v51 v70))
    (let v72 unit (op (assertEq 18) v71))
    (let v73 (wint 8) (snd v53))
    (ret v73))
  (define f74 constraint (v75 (prod (wint 8) (prod (wint 8) (wint 8)))) (wint 8)
    (let v76 (wint 8) (fst v75))
    (let v77 (wint 16) (op (spread 8) v76))
    (let v78 (prod (wint 8) (wint 8)) (snd v75))
    (let v79 (wint 8) (fst v78))
    (let v80 (wint 16) (op (spread 8) v79))
    (let v81 (wint 16) (op (add 16) v77 v80))
    (let v82 (prod (wint 8) (wint 8)) (snd v75))
    (let v83 (wint 8) (snd v82))
    (let v84 (wint 16) (op (spread 8) v83))
    (let v85 (wint 16) (op (add 16) v81 v84))
    (let v86 (wint 8) (op (oddBits 8) v85))
    (ret v86))
  (define f87 constraint (v88 (prod (wint 8) (wint 8))) (wint 8)
    (let v89 unit (lit ()))
    (let v90 (prod (wint 8) (wint 1))
      (op (hint (prod (wint 8) (wint 1))) v89
        (block body hint (v91 unit)
          (let v92 (wint 8) (fst v88))
          (let v93 (int 8) (op (read 8) v92))
          (let v94 (wint 8) (snd v88))
          (let v95 (int 8) (op (read 8) v94))
          (let v96 (int 9) (bvCast v93))
          (let v97 (int 9) (bvCast v95))
          (let v98 (int 9) (bvAdd v96 v97))
          (let v99 (int 8) (bvCast v98))
          (let v100 (int 9) (lit 8))
          (let v101 (int 9) (bvUShr v98 v100))
          (let v102 (int 1) (bvCast v101))
          (let v103 (prod (int 8) (int 1)) (pair v99 v102))
          (ret v103))))
    (let v104 (wint 8) (fst v88))
    (let v105 (wint 9) (op (setWidth 8 9) v104))
    (let v106 (wint 8) (snd v88))
    (let v107 (wint 9) (op (setWidth 8 9) v106))
    (let v108 (wint 9) (op (unchecked (addNoOvf 9)) v105 v107))
    (let v109 (wint 1) (snd v90))
    (let v110 (wint 8) (fst v90))
    (let v111 (wint 9) (op (append 1 8) v109 v110))
    (let v112 (prod (wint 9) (wint 9)) (pair v108 v111))
    (let v113 unit (op (assertEq 9) v112))
    (let v114 (wint 8) (fst v90))
    (ret v114))
  (main constraint (v115 (prod (wint 8) (prod (wint 8) (wint 8)))) (wint 8)
    (let v116 unit (lit ()))
    (let v117 bool (op hasBitCommitments v116))
    (let v118 (wint 8)
      (if v117
        (do
          (let v119 (wint 8) (app f20 v115))
          (let v120 (wint 8) (fst v115))
          (let v121 (wint 8) (op (add 8) v119 v120))
          (ret v121))
        (do
          (let v122 (int 19) (lit 262144))
          (let v123 bool (op (primeGt 19) v122))
          (let v124 (wint 8)
            (if v123
              (do
                (let v125 (wint 8) (app f37 v115))
                (let v126 (wint 8) (fst v115))
                (let v127 (prod (wint 8) (wint 8)) (pair v125 v126))
                (let v128 (wint 8) (app f87 v127))
                (ret v128))
              (do
                (let v129 (wint 8) (app f74 v115))
                (let v130 (wint 8) (fst v115))
                (let v131 (wint 8) (op (add 8) v129 v130))
                (ret v131))))
          (ret v124))))
    (ret v118)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedPaths.ast)

/--
info: 'Freiwire.Circuit.Examples.Paths.liftedPaths.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedPaths.cert

end Freiwire.Circuit.Examples.Paths
