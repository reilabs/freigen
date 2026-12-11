module

public import Freigen.Ast.Examples.Cert
meta import Freigen.Ast.Examples.Cert

public section

/-!
Pins the shapes of Lean's `do` elaboration that the lifter depends on. When a toolchain bump
changes one of these, the golden here fails first, instead of a lift failing somewhere else with
an unsupported-form error.
-/

namespace Freigen.Ast.Examples.ElabShapes

/-- Mutable variables cross a loop as one nested-`Prod` state. -/
def loopState (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut a : BitVec 32 := 0
  let mut b : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    a := a + i
    b := b + 1
  pure (a + b)

/--
info: def Freigen.Ast.Examples.ElabShapes.loopState : BitVec 32 → Src Scope.main (BitVec 32) :=
fun n =>
  have a := 0;
  have b := 0;
  do
  let __s ←
    forIn (0...n) (a, b) fun i __s =>
        have a := __s.fst;
        have b := __s.snd;
        have a := a + i;
        have b := b + 1;
        pure (ForInStep.yield (a, b))
  have a : BitVec 32 := __s.fst
  have b : BitVec 32 := __s.snd
  pure (a + b)
-/
#guard_msgs in #print loopState

/-- After a branch, mutable variables reach the join point as separate curried arguments, after
the unit `__r`. -/
def joinPoint (x : BitVec 32) : Src .main (BitVec 32) := do
  let mut a : BitVec 32 := 0
  let mut b : BitVec 32 := 1
  if decide (x < 5) then
    a := x
    b := x + 1
  else
    a := x + 2
  pure (a + b)

/--
info: def Freigen.Ast.Examples.ElabShapes.joinPoint : BitVec 32 → Src Scope.main (BitVec 32) :=
fun x =>
  have a := 0;
  have b := 1;
  have __do_jp := fun __r a b => pure (a + b);
  if decide (x < 5) = true then
    have a := x;
    have b := x + 1;
    __do_jp () a b
  else
    have a := x + 2;
    __do_jp () a b
-/
#guard_msgs in #print joinPoint

/-- `break` without `else`: the rest of the body is inlined into both branches. -/
def breakNoElse (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut acc : BitVec 32 := 0
  for i in (0 : BitVec 32)...<n do
    if decide (100 < acc) then break
    acc := acc + i
  pure acc

/--
info: def Freigen.Ast.Examples.ElabShapes.breakNoElse : BitVec 32 → Src Scope.main (BitVec 32) :=
fun n =>
  have acc := 0;
  do
  let __s ←
    forIn (0...n) acc fun i __s =>
        have acc := __s;
        if decide (100 < acc) = true then pure (ForInStep.done acc)
        else
          have acc := acc + i;
          pure (ForInStep.yield acc)
  have acc : BitVec 32 := __s
  pure acc
-/
#guard_msgs in #print breakNoElse

/-- `while` iterates over `Lean.Loop`. -/
def whileLoop (n : BitVec 32) : Src .main (BitVec 32) := do
  let mut i : BitVec 32 := 0
  while decide (i < n) do
    i := i + 1
  pure i

/--
info: def Freigen.Ast.Examples.ElabShapes.whileLoop : BitVec 32 → Src Scope.main (BitVec 32) :=
fun n =>
  have i := 0;
  do
  let __s ←
    forIn { } i fun x __s =>
        have i := __s;
        if decide (i < n) = true then
          have i := i + 1;
          pure (ForInStep.yield i)
        else pure (ForInStep.done i)
  have i : BitVec 32 := __s
  pure i
-/
#guard_msgs in #print whileLoop

end Freigen.Ast.Examples.ElabShapes
