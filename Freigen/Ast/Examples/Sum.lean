module

public import Freigen.Ast.Macro
public import Freigen.Ast.Examples.Cert
meta import Freigen.Ast.Macro
meta import Freigen.Ast.Examples.Cert

@[expose] public section

namespace Freigen.Ast.Examples.SumTests

open Freigen Freigen.Ast Freigen.Ast.Examples

inductive Color
  | red
  | green
  | blue

inductive Msg
  | ping
  | val (x : BitVec 32)
  | pair (a : BitVec 32) (b : Bool)
  | triple (a : BitVec 32) (b : Bool) (c : BitVec 8)

inductive CheckedVal
  | ok (x : BitVec 32) (h : x < 10)
  | empty (h : True)
  | boundedPair (a b : BitVec 8) (h : a ≤ ~~~b)

theorem add_fits {a b : BitVec 8} (h : a ≤ ~~~b) : (IntSemantics.eval .uAdd a b).isOk :=
  IntSemantics.isOk_uAdd_of_lt (by
    have := BitVec.le_def.mp h
    rw [BitVec.toNat_not] at this
    have := b.isLt
    omega)

def srcEmptyNomatch (e : Empty) : Src .main (BitVec 32) := nomatch e
def srcEmptyElim (e : Empty) : Src .main (BitVec 32) := Empty.elim e
def srcEmptyId (e : Empty) : Src .main Empty := pure e

def srcExceptEmpty (x : Except Empty (BitVec 32)) : Src .main (BitVec 32) :=
  match x with
  | .error e => nomatch e
  | .ok a => pure (a + 1)

lift_program liftedEmptyNomatch := srcEmptyNomatch
lift_program liftedEmptyElim := srcEmptyElim
lift_program liftedEmptyId := srcEmptyId
lift_program liftedExceptEmpty := srcExceptEmpty

/--
info: (program (main main (v0 (sum)) (int 32) (let v1 (int 32) (match v0)) (ret v1)))
-/
#guard_msgs in #eval IO.println liftedEmptyNomatch.ast.pretty

/--
info: (program (main main (v0 (sum)) (int 32) (let v1 (int 32) (match v0)) (ret v1)))
-/
#guard_msgs in #eval IO.println liftedEmptyElim.ast.pretty

/--
info: (program (main main (v0 (sum)) (sum) (ret v0)))
-/
#guard_msgs in #eval IO.println liftedEmptyId.ast.pretty

/--
info: (program
  (main main (v0 (sum (sum) (int 32))) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 (sum)) (let v3 (int 32) (match v2)) (ret v3))
        (fun (v4 (int 32))
          (let v5 (int 32) (lit 1))
          (let v6 (int 32) (bvAdd v4 v5))
          (ret v6))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedExceptEmpty.ast.pretty

def srcMakeOpt (x : BitVec 32) : Src .main (Option (BitVec 32)) :=
  if x == 0 then pure none else pure (some (x + 1))

def srcMatchOptTail (o : Option (BitVec 32)) : Src .main (BitVec 32) :=
  match o with
  | none => pure 0
  | some v => pure (v + 1)

def srcMatchOptBind (o : Option (BitVec 32)) : Src .main (BitVec 32) :=
  (match o with
   | none => pure 0
   | some v => srcPrint v >>= fun _ => pure v) >>= fun r =>
  pure (r + 1)

def srcSafeGet (p : Array (BitVec 32) × BitVec 32) : Src .main (Option (BitVec 32)) :=
  if h : p.2 < BitVec.ofNat 32 p.1.size then
    pure (some (p.1[p.2.toNat]'(toNat_lt_size h)))
  else
    pure none

def srcSafeDiv (p : BitVec 32 × BitVec 32) : Src .main (Option (BitVec 32)) :=
  if p.2 == 0 then pure none else pure (some (p.1 / p.2))

def srcUseHelper (p : BitVec 32 × BitVec 32) : Src .main (BitVec 32) := do
  let res ← srcSafeDiv p
  match res with
  | none => pure 0
  | some v => pure (v + 1)

def srcCallWithCtor (x : BitVec 32) : Src .main (BitVec 32) :=
  srcMatchOptTail (some (x + 1))

lift_program liftedMakeOpt := srcMakeOpt
lift_program liftedMatchOptTail := srcMatchOptTail
lift_program liftedMatchOptBind := srcMatchOptBind ops [srcPrint]
lift_program liftedSafeGet := srcSafeGet
lift_program liftedUseHelper := srcUseHelper using [srcSafeDiv]
lift_program liftedCallWithCtor := srcCallWithCtor using [srcMatchOptTail]

/--
info: (program
  (main main (v0 (int 32)) (sum unit (int 32))
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 (sum unit (int 32))
      (if v2
        (do
          (let v4 unit (lit ()))
          (let v5 (sum unit (int 32)) (inj 0 v4))
          (ret v5))
        (do
          (let v6 (int 32) (lit 1))
          (let v7 (int 32) (bvAdd v0 v6))
          (let v8 (sum unit (int 32)) (inj 1 v7))
          (ret v8))))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedMakeOpt.ast.pretty

/--
info: (program
  (main main (v0 (sum unit (int 32))) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 unit) (let v3 (int 32) (lit 0)) (ret v3))
        (fun (v4 (int 32))
          (let v5 (int 32) (lit 1))
          (let v6 (int 32) (bvAdd v4 v5))
          (ret v6))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedMatchOptTail.ast.pretty

/--
info: (program
  (main main (v0 (sum unit (int 32))) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 unit) (let v3 (int 32) (lit 0)) (ret v3))
        (fun (v4 (int 32)) (let v5 unit (op print v4)) (ret v4))))
    (let v6 (int 32) (lit 1))
    (let v7 (int 32) (bvAdd v1 v6))
    (ret v7)))
-/
#guard_msgs in #eval IO.println liftedMatchOptBind.ast.pretty

/--
info: (program
  (main main (v0 (prod (array (int 32)) (int 32))) (sum unit (int 32))
    (let v1 (int 32) (snd v0))
    (let v2 (array (int 32)) (fst v0))
    (let v3 (int 32) (arrLen v2))
    (let v4 bool (bvULt v1 v3))
    (let v5 (sum unit (int 32))
      (if v4
        (do
          (let v6 (array (int 32)) (fst v0))
          (let v7 (int 32) (arrGet v6 v1))
          (let v8 (sum unit (int 32)) (inj 1 v7))
          (ret v8))
        (do
          (let v9 unit (lit ()))
          (let v10 (sum unit (int 32)) (inj 0 v9))
          (ret v10))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedSafeGet.ast.pretty

/--
info: (program
  (define f0 main (v1 (prod (int 32) (int 32))) (sum unit (int 32))
    (let v2 (int 32) (snd v1))
    (let v3 (int 32) (lit 0))
    (let v4 bool (bvEq v2 v3))
    (let v5 (sum unit (int 32))
      (if v4
        (do
          (let v6 unit (lit ()))
          (let v7 (sum unit (int 32)) (inj 0 v6))
          (ret v7))
        (do
          (let v8 (int 32) (fst v1))
          (let v9 (int 32) (snd v1))
          (let v10 (int 32) (bvUDiv v8 v9))
          (let v11 (sum unit (int 32)) (inj 1 v10))
          (ret v11))))
    (ret v5))
  (main main (v12 (prod (int 32) (int 32))) (int 32)
    (let v13 (sum unit (int 32)) (app f0 v12))
    (let v14 (int 32)
      (match v13
        (fun (v15 unit) (let v16 (int 32) (lit 0)) (ret v16))
        (fun (v17 (int 32))
          (let v18 (int 32) (lit 1))
          (let v19 (int 32) (bvAdd v17 v18))
          (ret v19))))
    (ret v14)))
-/
#guard_msgs in #eval IO.println liftedUseHelper.ast.pretty

/--
info: (program
  (define f0 main (v1 (sum unit (int 32))) (int 32)
    (let v2 (int 32)
      (match v1
        (fun (v3 unit) (let v4 (int 32) (lit 0)) (ret v4))
        (fun (v5 (int 32))
          (let v6 (int 32) (lit 1))
          (let v7 (int 32) (bvAdd v5 v6))
          (ret v7))))
    (ret v2))
  (main main (v8 (int 32)) (int 32)
    (let v9 (int 32) (lit 1))
    (let v10 (int 32) (bvAdd v8 v9))
    (let v11 (sum unit (int 32)) (inj 1 v10))
    (let v12 (int 32) (app f0 v11))
    (ret v12)))
-/
#guard_msgs in #eval IO.println liftedCallWithCtor.ast.pretty

def srcMakeExcept (x : BitVec 32) : Src .main (Except (BitVec 32) (BitVec 64)) :=
  if x == 0 then pure (.error 42) else pure (.ok (x.setWidth 64))

def srcChainExcept (o : Option (BitVec 32)) : Src .main (BitVec 64) := do
  let res ← match o with
    | none => pure (Except.error (1 : BitVec 32))
    | some v => pure (Except.ok (v.setWidth 64))
  match res with
  | .error e => pure (e.setWidth 64)
  | .ok a => pure (a + 1)

lift_program liftedMakeExcept := srcMakeExcept
lift_program liftedChainExcept := srcChainExcept

/--
info: (program
  (main main (v0 (int 32)) (sum (int 32) (int 64))
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 (sum (int 32) (int 64))
      (if v2
        (do
          (let v4 (int 32) (lit 42))
          (let v5 (sum (int 32) (int 64)) (inj 0 v4))
          (ret v5))
        (do
          (let v6 (int 64) (bvCast v0))
          (let v7 (sum (int 32) (int 64)) (inj 1 v6))
          (ret v7))))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedMakeExcept.ast.pretty

/--
info: (program
  (main main (v0 (sum unit (int 32))) (int 64)
    (let f1 (fn (sum (int 32) (int 64)) (int 64))
      (fun (v2 (sum (int 32) (int 64)))
        (let v3 (int 64)
          (match v2
            (fun (v4 (int 32)) (let v5 (int 64) (bvCast v4)) (ret v5))
            (fun (v6 (int 64))
              (let v7 (int 64) (lit 1))
              (let v8 (int 64) (bvAdd v6 v7))
              (ret v8))))
        (ret v3)))
    (let v9 (int 64)
      (match v0
        (fun (v10 unit)
          (let v11 (int 32) (lit 1))
          (let v12 (sum (int 32) (int 64)) (inj 0 v11))
          (let v13 (int 64) (app f1 v12))
          (ret v13))
        (fun (v14 (int 32))
          (let v15 (int 64) (bvCast v14))
          (let v16 (sum (int 32) (int 64)) (inj 1 v15))
          (let v17 (int 64) (app f1 v16))
          (ret v17))))
    (ret v9)))
-/
#guard_msgs in #eval IO.println liftedChainExcept.ast.pretty

def srcSumSwap (s : Sum (BitVec 32) Bool) : Src .main (Sum Bool (BitVec 32)) :=
  match s with
  | .inl x => pure (.inr (x + 1))
  | .inr b => pure (.inl (!b))

lift_program liftedSumSwap := srcSumSwap

/--
info: (program
  (main main (v0 (sum (int 32) bool)) (sum bool (int 32))
    (let v1 (sum bool (int 32))
      (match v0
        (fun (v2 (int 32))
          (let v3 (int 32) (lit 1))
          (let v4 (int 32) (bvAdd v2 v3))
          (let v5 (sum bool (int 32)) (inj 1 v4))
          (ret v5))
        (fun (v6 bool)
          (let v7 bool (not v6))
          (let v8 (sum bool (int 32)) (inj 0 v7))
          (ret v8))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedSumSwap.ast.pretty

def srcColorCode (c : Color) : Src .main (BitVec 32) :=
  match c with
  | .red => pure 1
  | .green => pure 2
  | .blue => pure 3

def srcColorWildcard (c : Color) : Src .main (BitVec 32) :=
  match c with
  | .green => pure 1
  | _ => pure 0

def srcMakeColor (b : Bool) : Src .main Color :=
  if b then pure .red else pure .blue

lift_program liftedColorCode := srcColorCode
lift_program liftedColorWildcard := srcColorWildcard
lift_program liftedMakeColor := srcMakeColor

/--
info: (program
  (main main (v0 (sum unit unit unit)) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 unit) (let v3 (int 32) (lit 1)) (ret v3))
        (fun (v4 unit) (let v5 (int 32) (lit 2)) (ret v5))
        (fun (v6 unit) (let v7 (int 32) (lit 3)) (ret v7))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedColorCode.ast.pretty

/--
info: (program
  (main main (v0 (sum unit unit unit)) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 unit) (let v3 (int 32) (lit 0)) (ret v3))
        (fun (v4 unit) (let v5 (int 32) (lit 1)) (ret v5))
        (fun (v6 unit) (let v7 (int 32) (lit 0)) (ret v7))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedColorWildcard.ast.pretty

/--
info: (program
  (main main (v0 bool) (sum unit unit unit)
    (let v1 (sum unit unit unit)
      (if v0
        (do
          (let v2 unit (lit ()))
          (let v3 (sum unit unit unit) (inj 0 v2))
          (ret v3))
        (do
          (let v4 unit (lit ()))
          (let v5 (sum unit unit unit) (inj 2 v4))
          (ret v5))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedMakeColor.ast.pretty

def srcMsgHandle (m : Msg) : Src .main (BitVec 32) :=
  match m with
  | .ping => pure 0
  | .val x => pure (x + 1)
  | .pair a b => if b then pure a else pure (a + 1)
  | .triple a b c => if b then pure (a + c.setWidth 32) else pure a

def srcMakeMsg (x : BitVec 32) : Src .main Msg :=
  if x == 0 then pure .ping
  else if x == 1 then pure (.val x)
  else if x == 2 then pure (.pair x true)
  else pure (.triple x false (x.setWidth 8))

lift_program liftedMsgHandle := srcMsgHandle
lift_program liftedMakeMsg := srcMakeMsg

/--
info: (program
  (main main (v0 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 unit) (let v3 (int 32) (lit 0)) (ret v3))
        (fun (v4 (int 32))
          (let v5 (int 32) (lit 1))
          (let v6 (int 32) (bvAdd v4 v5))
          (ret v6))
        (fun (v7 (prod (int 32) bool))
          (let v8 (int 32) (fst v7))
          (let v9 bool (snd v7))
          (let v10 (int 32)
            (if v9
              (ret v8)
              (do
                (let v11 (int 32) (lit 1))
                (let v12 (int 32) (bvAdd v8 v11))
                (ret v12))))
          (ret v10))
        (fun (v13 (prod (int 32) (prod bool (int 8))))
          (let v14 (int 32) (fst v13))
          (let v15 (prod bool (int 8)) (snd v13))
          (let v16 bool (fst v15))
          (let v17 (int 8) (snd v15))
          (let v18 (int 32)
            (if v16
              (do
                (let v19 (int 32) (bvCast v17))
                (let v20 (int 32) (bvAdd v14 v19))
                (ret v20))
              (ret v14)))
          (ret v18))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedMsgHandle.ast.pretty

/--
info: (program
  (main main (v0 (int 32)) (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
      (if v2
        (do
          (let v4 unit (lit ()))
          (let v5 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
            (inj 0 v4))
          (ret v5))
        (do
          (let v6 (int 32) (lit 1))
          (let v7 bool (bvEq v0 v6))
          (let v8 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
            (if v7
              (do
                (let v9 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
                  (inj 1 v0))
                (ret v9))
              (do
                (let v10 (int 32) (lit 2))
                (let v11 bool (bvEq v0 v10))
                (let v12 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
                  (if v11
                    (do
                      (let v13 bool (lit true))
                      (let v14 (prod (int 32) bool) (pair v0 v13))
                      (let v15 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
                        (inj 2 v14))
                      (ret v15))
                    (do
                      (let v16 bool (lit false))
                      (let v17 (int 8) (bvCast v0))
                      (let v18 (prod bool (int 8)) (pair v16 v17))
                      (let v19 (prod (int 32) (prod bool (int 8)))
                        (pair v0 v18))
                      (let v20 (sum unit (int 32) (prod (int 32) bool) (prod (int 32) (prod bool (int 8))))
                        (inj 3 v19))
                      (ret v20))))
                (ret v12))))
          (ret v8))))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedMakeMsg.ast.pretty

def srcMakeChecked (p : BitVec 8 × BitVec 8) : Src .main CheckedVal :=
  if h : p.1 ≤ ~~~p.2 then
    pure (.boundedPair p.1 p.2 h)
  else if h2 : p.1.setWidth 32 < 10 then
    pure (.ok (p.1.setWidth 32) h2)
  else
    pure (.empty trivial)

def srcUseChecked (c : CheckedVal) : Src .main (BitVec 32) :=
  match c with
  | .ok x h =>
    let v : Vector (BitVec 32) 10 := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    pure (v[x.toNat]'(by have := BitVec.lt_def.mp h; simpa using this))
  | .empty _ => pure 0
  | .boundedPair a b h =>
    pure ((IntSemantics.checked .uAdd a b (add_fits h)).setWidth 32)

lift_program liftedMakeChecked := srcMakeChecked
lift_program liftedUseChecked := srcUseChecked

/--
info: (program
  (main main (v0 (prod (int 8) (int 8))) (sum (int 32) unit (prod (int 8) (int 8)))
    (let v1 (int 8) (fst v0))
    (let v2 (int 8) (snd v0))
    (let v3 (int 8) (bvNot v2))
    (let v4 bool (bvULe v1 v3))
    (let v5 (sum (int 32) unit (prod (int 8) (int 8)))
      (if v4
        (do
          (let v6 (int 8) (snd v0))
          (let v7 (prod (int 8) (int 8)) (pair v1 v6))
          (let v8 (sum (int 32) unit (prod (int 8) (int 8))) (inj 2 v7))
          (ret v8))
        (do
          (let v9 (int 32) (bvCast v1))
          (let v10 (int 32) (lit 10))
          (let v11 bool (bvULt v9 v10))
          (let v12 (sum (int 32) unit (prod (int 8) (int 8)))
            (if v11
              (do
                (let v13 (sum (int 32) unit (prod (int 8) (int 8))) (inj 0 v9))
                (ret v13))
              (do
                (let v14 unit (lit ()))
                (let v15 (sum (int 32) unit (prod (int 8) (int 8))) (inj 1 v14))
                (ret v15))))
          (ret v12))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedMakeChecked.ast.pretty

/--
info: (program
  (main main (v0 (sum (int 32) unit (prod (int 8) (int 8)))) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 (int 32))
          (let v3 (int 32) (lit 0))
          (let v4 (int 32) (lit 1))
          (let v5 (int 32) (lit 2))
          (let v6 (int 32) (lit 3))
          (let v7 (int 32) (lit 4))
          (let v8 (int 32) (lit 5))
          (let v9 (int 32) (lit 6))
          (let v10 (int 32) (lit 7))
          (let v11 (int 32) (lit 8))
          (let v12 (int 32) (lit 9))
          (let v13 (vec 10 (int 32)) (vecLit v3 v4 v5 v6 v7 v8 v9 v10 v11 v12))
          (let v14 (int 32) (vecGet v13 v2))
          (ret v14))
        (fun (v15 unit) (let v16 (int 32) (lit 0)) (ret v16))
        (fun (v17 (prod (int 8) (int 8)))
          (let v18 (int 8) (fst v17))
          (let v19 (int 8) (snd v17))
          (let v20 (int 8) (uAdd v18 v19))
          (let v21 (int 32) (bvCast v20))
          (ret v21))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedUseChecked.ast.pretty

def srcNestedMake (x : BitVec 32) : Src .main (Except Color (Option (BitVec 32))) :=
  if x == 0 then pure (.error .red)
  else if x == 1 then pure (.ok none)
  else pure (.ok (some (x + 1)))

def srcNestedMatch (e : Except Color (Option (BitVec 32))) : Src .main (BitVec 32) :=
  match e with
  | .error .red => pure 10
  | .error _ => pure 20
  | .ok (some v) => pure (v + 1)
  | .ok none => pure 0

lift_program liftedNestedMake := srcNestedMake
lift_program liftedNestedMatch := srcNestedMatch

/--
info: (program
  (main main (v0 (int 32)) (sum (sum unit unit unit) (sum unit (int 32)))
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 (sum (sum unit unit unit) (sum unit (int 32)))
      (if v2
        (do
          (let v4 unit (lit ()))
          (let v5 (sum unit unit unit) (inj 0 v4))
          (let v6 (sum (sum unit unit unit) (sum unit (int 32))) (inj 0 v5))
          (ret v6))
        (do
          (let v7 (int 32) (lit 1))
          (let v8 bool (bvEq v0 v7))
          (let v9 (sum (sum unit unit unit) (sum unit (int 32)))
            (if v8
              (do
                (let v10 unit (lit ()))
                (let v11 (sum unit (int 32)) (inj 0 v10))
                (let v12 (sum (sum unit unit unit) (sum unit (int 32)))
                  (inj 1 v11))
                (ret v12))
              (do
                (let v13 (int 32) (lit 1))
                (let v14 (int 32) (bvAdd v0 v13))
                (let v15 (sum unit (int 32)) (inj 1 v14))
                (let v16 (sum (sum unit unit unit) (sum unit (int 32)))
                  (inj 1 v15))
                (ret v16))))
          (ret v9))))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedNestedMake.ast.pretty

/--
info: (program
  (main main (v0 (sum (sum unit unit unit) (sum unit (int 32)))) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 (sum unit unit unit))
          (let v3 (int 32)
            (match v2
              (fun (v4 unit) (let v5 (int 32) (lit 10)) (ret v5))
              (fun (v6 unit) (let v7 (int 32) (lit 20)) (ret v7))
              (fun (v8 unit) (let v9 (int 32) (lit 20)) (ret v9))))
          (ret v3))
        (fun (v10 (sum unit (int 32)))
          (let v11 (int 32)
            (match v10
              (fun (v12 unit) (let v13 (int 32) (lit 0)) (ret v13))
              (fun (v14 (int 32))
                (let v15 (int 32) (lit 1))
                (let v16 (int 32) (bvAdd v14 v15))
                (ret v16))))
          (ret v11))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedNestedMatch.ast.pretty

def srcPureMatchLet (o : Option (BitVec 32)) : Src .main (BitVec 32) :=
  let y := match o with
    | none => (0 : BitVec 32)
    | some v => v + 1
  pure (y * y)

def srcPureMatchReturn (c : Color) : Src .main (BitVec 32) :=
  pure (match c with | .red => 1 | .green => 2 | .blue => 3)

def srcPureMatchSum (o : Option (BitVec 32)) : Src .main (Option (BitVec 32)) :=
  let o' : Option (BitVec 32) := match o with
    | none => none
    | some v => some (v + 1)
  pure o'

lift_program liftedPureMatchLet := srcPureMatchLet
lift_program liftedPureMatchReturn := srcPureMatchReturn
lift_program liftedPureMatchSum := srcPureMatchSum

/--
info: (program
  (main main (v0 (sum unit (int 32))) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 unit) (let v3 (int 32) (lit 0)) (ret v3))
        (fun (v4 (int 32))
          (let v5 (int 32) (lit 1))
          (let v6 (int 32) (bvAdd v4 v5))
          (ret v6))))
    (let v7 (int 32) (bvMul v1 v1))
    (ret v7)))
-/
#guard_msgs in #eval IO.println liftedPureMatchLet.ast.pretty

/--
info: (program
  (main main (v0 (sum unit unit unit)) (int 32)
    (let v1 (int 32)
      (match v0
        (fun (v2 unit) (let v3 (int 32) (lit 1)) (ret v3))
        (fun (v4 unit) (let v5 (int 32) (lit 2)) (ret v5))
        (fun (v6 unit) (let v7 (int 32) (lit 3)) (ret v7))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedPureMatchReturn.ast.pretty

/--
info: (program
  (main main (v0 (sum unit (int 32))) (sum unit (int 32))
    (let v1 (sum unit (int 32))
      (match v0
        (fun (v2 unit)
          (let v3 unit (lit ()))
          (let v4 (sum unit (int 32)) (inj 0 v3))
          (ret v4))
        (fun (v5 (int 32))
          (let v6 (int 32) (lit 1))
          (let v7 (int 32) (bvAdd v5 v6))
          (let v8 (sum unit (int 32)) (inj 1 v7))
          (ret v8))))
    (ret v1)))
-/
#guard_msgs in #eval IO.println liftedPureMatchSum.ast.pretty

def srcLoopOpt (n : BitVec 32) : Src .main (Option (BitVec 32)) := do
  let mut acc : Option (BitVec 32) := none
  for i in (0 : BitVec 32)...<n do
    acc := some i
  pure acc

lift_program liftedLoopOpt := srcLoopOpt

/--
info: (program
  (main main (v0 (int 32)) (sum unit (int 32))
    (let v1 unit (lit ()))
    (let v2 (sum unit (int 32)) (inj 0 v1))
    (let v3 (int 32) (lit 0))
    (let v4 bool (bvULt v3 v0))
    (let v5 (sum unit (int 32))
      (if v4
        (do
          (let v6 (prod (int 32) (sum unit (int 32))) (pair v3 v2))
          (let v7 (prod (int 32) (sum unit (int 32)))
            (loop v6
              (fun (v8 (prod (int 32) (sum unit (int 32))))
                (let v9 (int 32) (fst v8))
                (let v10 (sum unit (int 32)) (snd v8))
                (let v11 (sum unit (int 32)) (inj 1 v9))
                (let v12 bool (lit true))
                (let v13 (prod (sum unit (int 32)) bool) (pair v11 v12))
                (let v14 (sum unit (int 32)) (fst v13))
                (let v15 bool (snd v13))
                (let v16 (int 32) (lit 1))
                (let v17 (int 32) (bvAdd v9 v16))
                (let v18 bool (bvULt v17 v0))
                (let v19 bool (and v15 v18))
                (let v20 (prod (int 32) (sum unit (int 32))) (pair v17 v14))
                (let v21 (prod (prod (int 32) (sum unit (int 32))) bool)
                  (pair v20 v19))
                (ret v21))))
          (let v22 (sum unit (int 32)) (snd v7))
          (ret v22))
        (ret v2)))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedLoopOpt.ast.pretty

def customLift : Lift language model where
  SrcOp := language.denote model
  Rep := Lift.IdRep language model
  erase | .self _ => fun v => v
  erase_injective | .self _ => fun _ _ h => h
  OpRep := Lift.IdOpRep language model
  op | .mk e _ => e
  input | .mk _ x => x
  block | .mk _ _ => fun t => t
  blockInput | .mk _ _ => fun _ => .self _
  blockOutput | .mk _ _ => fun _ => .self _
  output | .mk _ _ => .self _

def srcViaOpt (x : BitVec 32) : Free customLift.SrcOp .main (Option (BitVec 32)) :=
  if x == 0 then pure none else pure (some (x + 1))

lift_program liftedViaOpt := srcViaOpt via customLift

/--
info: (program
  (main main (v0 (int 32)) (sum unit (int 32))
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 (sum unit (int 32))
      (if v2
        (do
          (let v4 unit (lit ()))
          (let v5 (sum unit (int 32)) (inj 0 v4))
          (ret v5))
        (do
          (let v6 (int 32) (lit 1))
          (let v7 (int 32) (bvAdd v0 v6))
          (let v8 (sum unit (int 32)) (inj 1 v7))
          (ret v8))))
    (ret v3)))
-/
#guard_msgs in #eval IO.println liftedViaOpt.ast.pretty

/-- info: 'Freigen.Ast.Examples.SumTests.liftedEmptyNomatch.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedEmptyNomatch.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedEmptyId.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedEmptyId.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedExceptEmpty.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedExceptEmpty.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedMakeOpt.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMakeOpt.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedMatchOptBind.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMatchOptBind.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedUseHelper.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedUseHelper.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedCallWithCtor.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedCallWithCtor.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedChainExcept.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedChainExcept.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedSumSwap.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedSumSwap.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedColorWildcard.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedColorWildcard.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedMsgHandle.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMsgHandle.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedMakeMsg.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMakeMsg.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedMakeChecked.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedMakeChecked.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedUseChecked.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedUseChecked.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedNestedMake.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedNestedMake.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedNestedMatch.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedNestedMatch.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedPureMatchLet.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedPureMatchLet.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedPureMatchSum.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedPureMatchSum.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedLoopOpt.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedLoopOpt.cert

/-- info: 'Freigen.Ast.Examples.SumTests.liftedViaOpt.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedViaOpt.cert

end Freigen.Ast.Examples.SumTests
