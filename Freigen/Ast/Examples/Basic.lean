module

public import Freigen.Ast.Print
meta import Freigen.Ast.Print

@[expose] public section

/-!
A small language used by AST tests, and sample programs exercising
every construct. The programs are only type-checked: evaluating through
`CompM` is far too slow to serve as a test harness, so their behaviour is
checked by proofs in later stages.
-/

namespace Freigen.Ast.Examples

/-! ## Test language -/

inductive Scope
| main
| hint
deriving DecidableEq

/-- Operations available in `main`. `hint` runs its block in the `hint`
context and returns the block's result. -/
inductive MainOp
| print
| input
| hint

abbrev Tag : Scope → Type
| .main => MainOp
| .hint => Empty

@[implicit_reducible] def language : Language where
  Ctx := Scope
  Base := Empty
  Prim := fun _ _ => Empty
  Op := Tag
  input := fun
    | .main, .print => (.int 32)
    | .main, .input => .unit
    | .main, .hint => (.int 32)
    | .hint, e => nomatch e
  output := fun
    | .main, .print => .unit
    | .main, .input => (.int 32)
    | .main, .hint => (.int 32)
    | .hint, e => nomatch e
  Block := fun
    | .main, .hint => Unit
    | .main, .print => Empty
    | .main, .input => Empty
    | .hint, e => nomatch e
  blockCtx := fun
    | .main, .hint, _ => .hint
    | .main, .print, b => nomatch b
    | .main, .input, b => nomatch b
    | .hint, e, _ => nomatch e
  blockInputs := fun
    | .main, .hint, _ => (.int 32)
    | .main, .print, b => nomatch b
    | .main, .input, b => nomatch b
    | .hint, e, _ => nomatch e
  blockOutputs := fun
    | .main, .hint, _ => (.int 32)
    | .main, .print, b => nomatch b
    | .main, .input, b => nomatch b
    | .hint, e, _ => nomatch e
  enumBlock := fun
    | .main, .hint => inferInstanceAs (Enum Unit)
    | .main, .print => inferInstanceAs (Enum Empty)
    | .main, .input => inferInstanceAs (Enum Empty)
    | .hint, e => nomatch e

/-- The test language has no base types or primitives, so its model is
trivial. -/
def model : language.Model where
  denote := nofun
  prim := nofun

instance : Language.Print language where
  baseSexp := nofun
  primSexp := nofun
  ctxName
    | .main => "main"
    | .hint => "hint"
  opSexp := fun
    | .main, .print => .atom "print"
    | .main, .input => .atom "input"
    | .main, .hint => .atom "hint"
    | .hint, e => nomatch e
  blockName := fun
    | .main, .hint, _ => "body"
    | .main, .print, b => nomatch b
    | .main, .input, b => nomatch b
    | .hint, e, _ => nomatch e

/-! ## Programs -/

section
variable {V : language.Tp → Type} {out : language.Tp}

def print (x : V (.int 32)) (k : V .unit → Expr language V Scope.main out) :
    Expr language V Scope.main out :=
  Expr.op (L := language) (γ := Scope.main) MainOp.print x (fun b => Empty.elim b) k

def input (u : V .unit) (k : V (.int 32) → Expr language V Scope.main out) :
    Expr language V Scope.main out :=
  Expr.op (L := language) (γ := Scope.main) MainOp.input u (fun b => Empty.elim b) k

def hint (x : V (.int 32)) (body : V (.int 32) → Expr language V Scope.hint (.int 32))
    (k : V (.int 32) → Expr language V Scope.main out) :
    Expr language V Scope.main out :=
  Expr.op (L := language) (γ := Scope.main) MainOp.hint x (fun () => body) k

/-- Read two numbers, print and return their sum. -/
def addInputs : Program language Scope.main .unit (.int 32) V :=
  .main fun u =>
    input u fun x =>
    input u fun y =>
    .builtin (.bv .add 32) h![x, y] fun s =>
    print s fun _ =>
    .ret s

/-- A helper definition called twice. -/
def doubleTwice : Program language Scope.main (.int 32) (.int 32) V :=
  .define (γ := (Scope.main : Scope)) (inp := (.int 32)) (out := (.int 32))
    (fun _self x => .builtin (.bv .add 32) h![x, x] .ret) fun double =>
  .main fun x =>
    .app double x fun y =>
    .app double y .ret

/-- Square the input inside a hint block. -/
def hintSquare : Program language Scope.main (.int 32) (.int 32) V :=
  .main fun x =>
    hint x (fun y => .builtin (.bv .mul 32) h![y, y] .ret) .ret

/-- `max` of a pair, via branching and projections. -/
def maxPair : Program language Scope.main (.prod (.int 32) (.int 32)) (.int 32) V :=
  .main fun p =>
    .builtin .fst h![p] fun a =>
    .builtin .snd h![p] fun b =>
    .builtin (.cmp .uLt 32) h![a, b] fun c =>
    .ite c (.ret b) (.ret a) .ret

/-- Sum `1 + … + n` with a loop over `(i, acc)`. -/
def sumTo : Program language Scope.main (.int 32) (.int 32) V :=
  .main fun n =>
    .lit (.int 32) 0 fun zero =>
    .builtin .pair h![zero, zero] fun init =>
    .loop (c := .prod (.int 32) (.int 32))
      (fun st =>
        .builtin .fst h![st] fun i =>
        .builtin .snd h![st] fun acc =>
        .lit (.int 32) 1 fun one =>
        .builtin (.bv .add 32) h![i, one] fun i' =>
        .builtin (.bv .add 32) h![acc, i'] fun acc' =>
        .builtin .pair h![i', acc'] fun st' =>
        .builtin (.cmp .uLt 32) h![i', n] fun more =>
        .builtin .pair h![st', more] .ret)
      init fun st =>
    .builtin .snd h![st] .ret

/-- Build `#[x, x + 1]` and read the element at index `i`. -/
def arrayGet : Program language Scope.main (.prod (.int 32) (.int 32)) (.int 32) V :=
  .main fun p =>
    .builtin .fst h![p] fun x =>
    .builtin .snd h![p] fun i =>
    .lit (.int 32) 1 fun one =>
    .builtin (.bv .add 32) h![x, one] fun y =>
    .builtin (.arrEmpty (a := (.int 32))) h![] fun e =>
    .builtin .arrPush h![e, x] fun a =>
    .builtin .arrPush h![a, y] fun a =>
    .builtin .arrGet h![a, i] .ret

/-- Locally created closures. -/
def lamApply : Program language Scope.main (.int 32) (.int 32) V :=
  .main fun x =>
    .lam (inp := (.int 32)) (out := (.int 32))
      (fun y => .builtin (.bv .mul 32) h![y, x] .ret) fun f =>
    .app f x .ret

end

/-! ## Builtin semantics -/

#guard ((Builtin.pair (L := language) (a := (.int 32)) (b := .bool))).denote model h![3, true] == some (3, true)
#guard ((Builtin.arrGet (L := language) (a := (.int 32)))).denote model h![#[7, 8], 1] == some 8
#guard ((Builtin.arrGet (L := language) (a := (.int 32)))).denote model h![#[7, 8], 2] == none
#guard ((Builtin.arrSet (L := language) (a := (.int 32)))).denote model h![#[7, 8], 0, 5] == some #[5, 8]
#guard ((Builtin.arrSet (L := language) (a := (.int 32)))).denote model h![#[7, 8], 2, 5] == none
#guard ((Builtin.arrLen (L := language) (a := .bool))).denote model h![#[true, false]] == some 2
-- `BitVec n`: Lean's operations are total; checked ones reject.
#guard (Builtin.bv (L := language) .add 32).denote model h![0xFFFFFFFF#32, 1] == some 0
#guard (Builtin.bv (L := language) .udiv 32).denote model h![7#32, 0] == some 0
#guard (Builtin.bv (L := language) .umod 32).denote model h![7#32, 0] == some 7
#guard (Builtin.bv (L := language) .shl 8).denote model h![200#8, 9] == some 0
#guard (Builtin.ule (L := language) 8).denote model h![3#8, 3] == some true
#guard (Builtin.sle (L := language) 8).denote model h![0xFB#8, 2] == some true
#guard (Builtin.arith (L := language) .uAdd 32).denote model h![0xFFFFFFFE#32, 1] == some 0xFFFFFFFF
#guard (Builtin.arith (L := language) .uAdd 32).denote model h![0xFFFFFFFF#32, 1] == none
#guard (Builtin.arith (L := language) .uDiv 32).denote model h![7#32, 0] == none
#guard (Builtin.arith (L := language) .uRem 32).denote model h![7#32, 0] == none
#guard (Builtin.arith (L := language) .shl 8).denote model h![200#8, 1] == some 144
#guard (Builtin.arith (L := language) .shl 8).denote model h![200#8, 9] == none
#guard (Builtin.cmp (L := language) .uLt 32).denote model h![3#32, 9] == some true
#guard (Builtin.cmp (L := language) .sLt 8).denote model h![0xFB#8, 2] == some true
#guard (Builtin.cast (L := language) 8 4).denote model h![0xAB#8] == some 0xB
#guard (Builtin.sext (L := language) 4 8).denote model h![0xB#4] == some 0xFB

end Freigen.Ast.Examples
