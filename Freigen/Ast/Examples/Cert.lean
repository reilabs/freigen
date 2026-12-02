import Freigen.Ast.Macro
import Freigen.Ast.Examples.Basic

/-!
Hand-written program certificates over the test language, built from the
certificate rules only. Sources are taken as elaborated, so these are the
reference output for the macro.
-/

namespace Freigen.Ast.Examples

/-! ## Source programs -/

abbrev Src (γ : Scope) (α : Type) := Free (language.denote model) γ α

def srcPrint (x : BitVec 32) : Src .main Unit :=
  Free.op (E := language.denote model) (γ := Scope.main) ⟨MainOp.print, x⟩ nofun

def srcHint (x : BitVec 32) (body : BitVec 32 → Src .hint (BitVec 32)) : Src .main (BitVec 32) :=
  Free.op (E := language.denote model) (γ := Scope.main) ⟨MainOp.hint, x⟩ fun _ => body

def srcPoly (x : BitVec 32) : Src .main (BitVec 32) :=
  let y := x * x
  pure (x + y)

/-- Elaborates to a join point for the code after the branch. -/
def srcBranch (c : Bool) : Src .main (BitVec 32) := do
  if c then srcPrint 1 else srcPrint 2
  pure 3

def srcHintSquare (x : BitVec 32) : Src .main (BitVec 32) :=
  srcHint x fun y => pure (y * y)

def srcDouble (x : BitVec 32) : Src .main (BitVec 32) :=
  pure (x + x)

def srcDoubleTwice (x : BitVec 32) : Src .main (BitVec 32) := do
  let y ← srcDouble x
  srcDouble y

/-! ## AST programs -/

section
variable {V : language.Tp → Type}

/-- Lean's `*` and `+` wrap, so they become mavros' checked operations on
wider integers (`Freigen.Ast.Int`). -/
def poly : Program language Scope.main (.int 32) (.int 32) V :=
  .main fun x =>
    Expr.wrappingMul x x fun y =>
    Expr.wrappingAdd x y .ret

/-- The join point becomes a local closure, called from both branches. -/
def branch : Program language Scope.main .bool (.int 32) V :=
  .main fun c =>
    .lam (inp := .unit) (fun _ => .lit (.int 32) 3 .ret) fun jp =>
    .ite c
      (.lit (.int 32) 1 fun one => print one fun y => .app jp y .ret)
      (.lit (.int 32) 2 fun two => print two fun y => .app jp y .ret)
      .ret

/-- `hintSquare` and `doubleTwice`, over Lean's wrapping arithmetic. -/
def hintSquareW : Program language Scope.main (.int 32) (.int 32) V :=
  .main fun x =>
    hint x (fun y => Expr.wrappingMul y y .ret) .ret

def doubleTwiceW : Program language Scope.main (.int 32) (.int 32) V :=
  .define (γ := (Scope.main : Scope)) (inp := .int 32) (out := .int 32)
    (fun _self x => Expr.wrappingAdd x x .ret) fun double =>
  .main fun x =>
    .app double x fun y =>
    .app double y .ret

end

/-! ## Certificates -/

example : ProgramCert (Lift.id language model) (fun _ => .self _) poly srcPoly :=
  .of_progCert <| .main (fun x =>
    .wrappingMul (tk := fun y => pure (x + y)) <|
    .wrappingAdd (tk := pure) <|
    .ret rfl)

example : ProgramCert (Lift.id language model) (fun _ => .self _) branch srcBranch := by
  refine .of_progCert <| .main (fun _ =>
    .lam (Ri := Eq) (Ro := fun _ => Eq) (src := fun _ => pure 3)
      (fun _ _ _ => .lit (.ret rfl))
      fun _ _ _ hjp => ?_)
  refine .ite_tail ?_ ?_ <;>
  · refine .lit (tp := (.int 32)) ?_
    refine .op_eq ?_ fun _ => ?_
    · exact fun b => nomatch b
    · exact .app_tail hjp rfl

example : ProgramCert (Lift.id language model) (fun _ => .self _) hintSquareW srcHintSquare :=
  .of_progCert <| .main (fun _ =>
    .op_eq_tail fun _ _ =>
      .wrappingMul (tk := pure) <|
      .ret rfl)

example : ProgramCert (Lift.id language model) (fun _ => .self _) doubleTwiceW srcDoubleTwice :=
  .of_progCert <|
    .define (Ri := Eq) (Ro := fun _ => Eq) (src := srcDouble)
      (fun _ _ _ h => h ▸ .wrappingAdd (tk := pure) (.ret rfl))
      fun _ _ _ hd =>
    .main (fun _ =>
      .app hd rfl fun _ _ h => h ▸
      .app_tail hd rfl)

end Freigen.Ast.Examples
