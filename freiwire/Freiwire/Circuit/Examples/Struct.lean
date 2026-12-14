module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

open Freigen

/-!
Structures with fields the lift represents: `WUInt`s by their wires, and
certificates by `()`. A field's source type may depend on another field (a
certificate about a wire), as long as its AST type does not.
-/

namespace Freiwire.Circuit.Examples.Struct

open Ast Lift

variable {P : Nat} [ctx : Context P]

/-- Two range-checked bytes. -/
structure Bytes2 (P : Nat) [Context P] where
  lo : WUInt P 8
  hi : WUInt P 8

def checkPair (xy : ctx.W × ctx.W) : Circuit P (Bytes2 P) := do
  let lo ← Circuit.rangeCheck 8 xy.1
  let hi ← Circuit.rangeCheck 8 xy.2
  pure { lo, hi }

def sumPair (b : Bytes2 P) : Circuit P ctx.W := pure (b.lo.val + b.hi.val)

def srcBytes (xy : ctx.W × ctx.W) : Circuit P ctx.W := do
  let b ← checkPair xy
  sumPair b

lift_program liftedBytes := srcBytes via lift using [checkPair, sumPair]

/--
info: (program
  (define f0 constraint (v1 (prod wire wire)) (prod wire wire)
    (let v2 wire (fst v1))
    (let v3 unit (op (rangeCheck 8) v2))
    (let v4 wire (snd v1))
    (let v5 unit (op (rangeCheck 8) v4))
    (let v6 (prod wire wire) (pair v2 v4))
    (ret v6))
  (define f7 constraint (v8 (prod wire wire)) wire
    (let v9 wire (fst v8))
    (let v10 wire (snd v8))
    (let v11 wire (op wAdd v9 v10))
    (ret v11))
  (main constraint (v12 (prod wire wire)) wire
    (let v13 (prod wire wire) (app f0 v12))
    (let v14 wire (app f7 v13))
    (ret v14)))
-/
#guard_msgs in #eval IO.println (liftedBytes.ast (V := fun _ => String)).pretty

/--
info: 'Freiwire.Circuit.Examples.Struct.liftedBytes.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedBytes.cert

/-- A wire with a certificate about it, as two fields. -/
structure Square (P : Nat) [ctx : Context P] where
  w : ctx.W
  c : Cert (R1CSAssertion w w w)

def checkSquare (x : ctx.W) : Circuit P (Square P) := do
  let c ← Circuit.assertR1C x x x
  pure { w := x, c }

/-- Its certificate passed on, as a `WUInt` would be. -/
def srcSquare (x : ctx.W) : Circuit P ctx.W := do
  let s ← checkSquare x
  let _ ← Circuit.assertR1C s.w s.w x
  pure (s.w + s.w)

lift_program liftedSquare := srcSquare via lift using [checkSquare]

/--
info: (program
  (define f0 constraint (v1 wire) (prod wire unit)
    (let v2 (prod wire wire) (pair v1 v1))
    (let v3 (prod wire (prod wire wire)) (pair v1 v2))
    (let v4 unit (op assertR1C v3))
    (let v5 unit (lit ()))
    (let v6 (prod wire unit) (pair v1 v5))
    (ret v6))
  (main constraint (v7 wire) wire
    (let v8 (prod wire unit) (app f0 v7))
    (let v9 wire (fst v8))
    (let v10 (prod wire wire) (pair v9 v7))
    (let v11 (prod wire (prod wire wire)) (pair v9 v10))
    (let v12 unit (op assertR1C v11))
    (let v13 wire (fst v8))
    (let v14 wire (op wAdd v13 v13))
    (ret v14)))
-/
#guard_msgs in #eval IO.println (liftedSquare.ast (V := fun _ => String)).pretty

/--
info: 'Freiwire.Circuit.Examples.Struct.liftedSquare.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSquare.cert

end Freiwire.Circuit.Examples.Struct
