module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

set_option linter.concreteInstances false

open Freigen

/-!
Structures with fields the lift represents: certified witnesses by their
witnesses, and certificates by `()`. A field's source type may depend on
another field (a certificate about a witness), as long as its AST type does
not.
-/

namespace Freiwire.Circuit.Examples.Struct

open Ast Lift

variable [ctx : Context]

/-- Two bytes. -/
structure Bytes2 [Context] where
  lo : WI 8
  hi : WI 8

def checkPair (xy : WI 16 × WI 16) : Circuit Bytes2 := do
  let lo ← WI.narrow 8 xy.1
  let hi ← WI.narrow 8 xy.2
  pure { lo := lo.val, hi := hi.val }

def sumPair (b : Bytes2) : Circuit (WI 9) := pure (WI.setWidth 9 b.lo + WI.setWidth 9 b.hi)

def srcBytes (xy : WI 16 × WI 16) : Circuit (WI 9) := do
  let b ← checkPair xy
  sumPair b

lift_program liftedBytes := srcBytes via lift using [checkPair, sumPair]

/--
info: (program
  (define f0 constraint (v1 (prod (wint 16) (wint 16))) (prod (wint 8) (wint 8))
    (let v2 (wint 16) (fst v1))
    (let v3 (wint 8) (op (checked (narrow 16 8)) v2))
    (let v4 (wint 16) (snd v1))
    (let v5 (wint 8) (op (checked (narrow 16 8)) v4))
    (let v6 (prod (wint 8) (wint 8)) (pair v3 v5))
    (ret v6))
  (define f7 constraint (v8 (prod (wint 8) (wint 8))) (wint 9)
    (let v9 (wint 8) (fst v8))
    (let v10 (wint 9) (op (setWidth 8 9) v9))
    (let v11 (wint 8) (snd v8))
    (let v12 (wint 9) (op (setWidth 8 9) v11))
    (let v13 (wint 9) (op (add 9) v10 v12))
    (ret v13))
  (main constraint (v14 (prod (wint 16) (wint 16))) (wint 9)
    (let v15 (prod (wint 8) (wint 8)) (app f0 v14))
    (let v16 (wint 9) (app f7 v15))
    (ret v16)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedBytes.ast)

/--
info: 'Freiwire.Circuit.Examples.Struct.liftedBytes.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedBytes.cert

-- The first argument is packed as a structure, the second by the lift.
def addByte (b : Bytes2) (x : WI 8) : Circuit (WI 8) := pure (b.lo + x)

def srcAddByte (x y : WI 16) : Circuit (WI 8) := do
  let b ← checkPair (x, y)
  addByte b b.hi

lift_program liftedAddByte := srcAddByte via lift using [checkPair, addByte]

/-- A witness with a certificate about it, as two fields. -/
structure Square [ctx : Context] where
  w : WI 8
  c : Cert (fun ρ => ρ.val (w * w) = ρ.val w)

def checkSquare (x : WI 8) : Circuit Square := do
  let c ← assertEq (x * x) x
  pure { w := x, c }

/-- Its certificate passed on. -/
def srcSquare (x : WI 8) : Circuit (WI 8) := do
  let s ← checkSquare x
  let _ ← assertEq (s.w * s.w) x
  pure (s.w + s.w)

lift_program liftedSquare := srcSquare via lift using [checkSquare]

/--
info: (program
  (define f0 constraint (v1 (wint 8)) (prod (wint 8) unit)
    (let v2 (wint 8) (op (mul 8) v1 v1))
    (let v3 (prod (wint 8) (wint 8)) (pair v2 v1))
    (let v4 unit (op (assertEq 8) v3))
    (let v5 unit (lit ()))
    (let v6 (prod (wint 8) unit) (pair v1 v5))
    (ret v6))
  (main constraint (v7 (wint 8)) (wint 8)
    (let v8 (prod (wint 8) unit) (app f0 v7))
    (let v9 (wint 8) (fst v8))
    (let v10 (wint 8) (op (mul 8) v9 v9))
    (let v11 (prod (wint 8) (wint 8)) (pair v10 v7))
    (let v12 unit (op (assertEq 8) v11))
    (let v13 (wint 8) (fst v8))
    (let v14 (wint 8) (op (add 8) v13 v13))
    (ret v14)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedSquare.ast)

/--
info: 'Freiwire.Circuit.Examples.Struct.liftedSquare.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSquare.cert

end Freiwire.Circuit.Examples.Struct
