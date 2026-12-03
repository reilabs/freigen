import Freigen.Ast.Defs

/-!
Printing AST programs as S-expressions. Programs are instantiated with
strings for variables, so binders are named while printing. A continuation
chain prints as a sequence of statements, `(let x e)`, rather than as nested
terms, so long programs stay flat.

The printed form is meant to be parsed back, so it carries every type that
cannot be inferred bottom-up from variables already in scope: literal types,
the element type of `arrEmpty` and of an empty `vecLit`, parameter types, and the context and output
type of definitions and the entry point. The rest follows from these and the
language: builtin results from their arguments, branch and loop results from
their bodies and initial values, and operation and block types from the
operation. How base types, primitives and operations print is up to the
language (`Language.Print`); a primitive's printed form must determine its
result type, like a builtin's. Blocks are named, so they need no fixed order.

The grammar, in EBNF over tokens: parentheses and atoms, separated by
whitespace, which is otherwise insignificant.

```
program  = "(" "program" { define } main ")" ;
define   = "(" "define" var ctx param tp stmts ")" ;
main     = "(" "main" ctx param tp stmts ")" ;
param    = "(" var tp ")" ;
stmts    = { let } ret ;
let      = "(" "let" var rhs ")" ;
ret      = "(" "ret" var ")" ;
body     = ret | "(" "do" let { let } ret ")" ;
rhs      = "(" "lit" tp val ")"
         | "(" "arrEmpty" tp ")"
         | "(" "vecLit" tp ")"   (* an empty vector *)
         | "(" "vecGet" digit { digit } var ")"
         | "(" ( "bvCast" | "bvSExt" ) digit { digit } var ")"
         | "(" builtin { var } ")"
         | prim
         | "(" "fun" param stmts ")"
         | "(" "app" var var ")"
         | "(" "if" var body body ")"
         | "(" "loop" var "(" "fun" param stmts ")" ")"
         | "(" "op" op var { block } ")" ;
block    = "(" "block" name "(" var ")" stmts ")" ;
builtin  = "bvAdd" | "bvSub" | "bvMul" | "bvUDiv" | "bvUMod" | "bvSDiv" | "bvSRem"
         | "bvSMod" | "bvShl" | "bvUShr" | "bvSShr" | "bvNeg" | "bvNot"
         | "bvAnd" | "bvOr" | "bvXor" | "bvEq" | "bvULt" | "bvULe" | "bvSLt" | "bvSLe"
         | "uAdd" | "sAdd" | "uSub" | "sSub" | "uMul" | "sMul" | "uDiv" | "sDiv"
         | "uRem" | "sRem" | "uShl" | "uShr" | "sShr"
         | "not" | "and" | "or" | "bEq" | "pair" | "fst" | "snd"
         | "arrPush" | "arrGet" | "arrSet" | "arrLen" | "vecLit" ;
prim     = sexp ;  (* a primitive of the language, applied to its arguments *)
tp       = base | "(" "int" digit { digit } ")" | "bool" | "unit" | "(" "array" tp ")"
         | "(" "vec" digit { digit } tp ")"
         | "(" "prod" tp tp ")" | "(" "fn" tp tp ")" ;
val      = digit { digit } | "true" | "false" | "(" ")"
         | "(" "array" { val } ")" | "(" "vec" { val } ")"
         | "(" "pair" val val ")" ;
var      = ( "v" | "f" ) digit { digit } ;
ctx      = atom ;  (* a context name of the language *)
base     = sexp ;  (* a base type of the language *)
op       = sexp ;  (* an operation of the language, with any syntactic data *)
name     = atom ;  (* a block name of the operation *)
```

Variables are `f` for function types and `v` otherwise, numbered in reading
order, so each is bound once. A definition's name is in scope in its own body
and in everything after it, a parameter in its body, and a `let`-bound
variable in the statements after it, including nested ones. A `val` has the
shape of its literal's type, with integers as their unsigned value in decimal.

`(int n)` is `BitVec n`. Its `bv` builtins are Lean's operations, which are
total (arithmetic wraps, division by zero gives `0`, remainder by zero the
dividend, a shift past the width `0` or the sign), as are `bvAnd`, `bvOr`,
`bvXor`, `bvNot` and the comparisons `bvEq`, `bvULt`, `bvULe`, `bvSLt`,
`bvSLe`. `uAdd` … `sShr` are the checked operations of
`Freigen.IntSemantics`, which may reject. Widths are the operands'; `bvCast`
and `bvSExt` carry the width they produce.
-/

namespace Freigen.Ast

inductive Sexp
| atom (s : String)
| list (xs : List Sexp)

namespace Sexp

partial def flat : Sexp → String
| atom s => s
| list xs => "(" ++ " ".intercalate (xs.map flat) ++ ")"

/-- Print within `width` columns where possible. A list that does not fit
keeps its head and its first `hang head` children on the first line, and puts
each remaining child on its own line, indented by two. -/
partial def pretty (s : Sexp) (hang : String → Option Nat := fun _ => none)
    (width : Nat := 80) : String :=
  go 0 s
where
  go (ind : Nat) (s : Sexp) : String :=
    let f := s.flat
    if ind + f.length ≤ width then f else
    match s with
    | atom a => a
    | list [] => "()"
    | list (x :: xs) =>
      let h := match x with | atom a => (hang a).getD xs.length | list _ => 0
      let lead := xs.take h
      let rest := xs.drop h
      let first := "(" ++ " ".intercalate ((x :: lead).map flat)
      let pad := "".pushn ' ' (ind + 2)
      first ++ String.join (rest.map fun c => "\n" ++ pad ++ go (ind + 2) c) ++ ")"

end Sexp

/-! ## Signatures -/

/-- How a language prints: its base types and primitives, the names of its
contexts, operations and blocks, and each operation's blocks in printing
order. Operations may carry syntactic data, such as a type. -/
class Language.Print (L : Language) where
  baseSexp : L.Base → Sexp
  /-- A primitive applied to its arguments. -/
  primSexp : {inp : List L.DataTp} → {out : L.DataTp} → L.Prim inp out → List Sexp → Sexp
  ctxName : L.Ctx → String
  opSexp : (γ : L.Ctx) → L.Op γ → Sexp
  blockName : (γ : L.Ctx) → (e : L.Op γ) → L.Block γ e → String

/-! ## Types, values and builtins -/

variable {L : Language} [Language.Print L]

def Tp.sexp : L.Tp → Sexp
| .base b => Language.Print.baseSexp b
| .int n => .list [.atom "int", .atom (toString n)]
| .bool => .atom "bool"
| .unit => .atom "unit"
| .array tp => .list [.atom "array", tp.sexp]
| .vec n tp => .list [.atom "vec", .atom (toString n), tp.sexp]
| .prod a b => .list [.atom "prod", a.sexp, b.sexp]
| .fn a b => .list [.atom "fn", a.sexp, b.sexp]

/-- Literal values. -/
def Tp.valSexp : (tp : L.Tp) → tp.Lit → Sexp
| .base _, v => nomatch v
| .int _, v => .atom (toString v.toNat)
| .bool, v => .atom (toString v)
| .unit, _ => .list []
| .array tp, xs => .list (.atom "array" :: xs.toList.map (Tp.valSexp tp))
| .vec _ tp, xs => .list (.atom "vec" :: xs.toList.map (Tp.valSexp tp))
| .prod a b, (x, y) => .list [.atom "pair", a.valSexp x, b.valSexp y]
| .fn _ _, r => .atom ("fn#" ++ toString (show Nat from r))

def Builtin.name : Builtin L inp out → String
| .bv op _ => match op with
  | .add => "bvAdd" | .sub => "bvSub" | .mul => "bvMul" | .udiv => "bvUDiv"
  | .umod => "bvUMod" | .sdiv => "bvSDiv" | .srem => "bvSRem" | .smod => "bvSMod"
  | .shl => "bvShl" | .ushr => "bvUShr" | .sshr => "bvSShr"
| .bneg _ => "bvNeg" | .ule _ => "bvULe" | .sle _ => "bvSLe"
| .arith op _ => op.name | .cmp op _ => op.name
| .cast _ _ => "bvCast" | .sext _ _ => "bvSExt" | .bnot _ => "bvNot"
| .not => "not" | .and => "and" | .or => "or" | .bEq => "bEq"
| .pair => "pair" | .fst => "fst" | .snd => "snd"
| .arrEmpty => "arrEmpty" | .arrPush => "arrPush" | .arrGet => "arrGet"
| .arrSet => "arrSet" | .arrLen => "arrLen"
| .vecLit _ => "vecLit" | .vecGet _ _ _ => "vecGet"
| .prim _ => "prim"

/-- A builtin applied to its arguments. `arrEmpty` and an empty `vecLit` have
none to infer their element type from, so they carry it; `vecGet` carries its
index, and `bvCast` and `bvSExt` the width they produce. Primitives print as the
language says. -/
def Builtin.sexp (b : Builtin L inp out) (args : List Sexp) : Sexp :=
  match b with
  | .arrEmpty (a := a) => .list [.atom b.name, Tp.sexp a]
  | .vecLit (a := a) n => if n = 0 then .list [.atom b.name, Tp.sexp a] else .list (.atom b.name :: args)
  | .vecGet _ i _ => .list (.atom b.name :: .atom (toString i) :: args)
  | .cast _ m => .list (.atom b.name :: .atom (toString m) :: args)
  | .sext _ m => .list (.atom b.name :: .atom (toString m) :: args)
  | .prim p => Language.Print.primSexp p args
  | _ => .list (.atom b.name :: args)

def HList.atoms : HList (fun _ : L.Tp => String) ts → List Sexp
| .nil => []
| .cons x xs => .atom x :: HList.atoms xs

/-! ## Expressions and programs -/

/-- Variables are numbered in binding order, so every name is distinct.
Functions are `f`, other values `v`. -/
def varName (tp : L.Tp) (n : Nat) : String :=
  (match tp with | .fn _ _ => "f" | _ => "v") ++ toString n

/-- A body: one statement as itself, several as `(do …)`. -/
def Sexp.body : List Sexp → Sexp
| [s] => s
| ss => .list (.atom "do" :: ss)

def Sexp.letS (x : String) (rhs : Sexp) : Sexp := .list [.atom "let", .atom x, rhs]

def Sexp.param (x : String) (tp : L.Tp) : Sexp := .list [.atom x, tp.sexp]

def Sexp.funS (x : String) (tp : L.Tp) (body : List Sexp) : Sexp :=
  .list (.atom "fun" :: .param x tp :: body)

/-- The statements of an expression, numbering binders from `n` in reading
order; also returns the next free number. -/
def Expr.sexps {γ tp} (n : Nat) : Expr L (fun _ => String) γ tp → List Sexp × Nat
| .ret v => ([.list [.atom "ret", .atom v]], n)
| .lit t v k =>
    let x := varName t.val n
    let (ss, n) := (k x).sexps (n + 1)
    (.letS x (.list [.atom "lit", t.val.sexp, t.val.valSexp v]) :: ss, n)
| .builtin (out := o) b args k =>
    let x := varName o n
    let (ss, n) := (k x).sexps (n + 1)
    (.letS x (b.sexp (HList.atoms args)) :: ss, n)
| .lam (inp := i) (out := o) f k =>
    let x := varName (.fn i o) n
    let y := varName i (n + 1)
    let (fs, n) := (f y).sexps (n + 2)
    let (ss, n) := (k x).sexps n
    (.letS x (.funS y i fs) :: ss, n)
| .app (out := o) f y k =>
    let x := varName o n
    let (ss, n) := (k x).sexps (n + 1)
    (.letS x (.list [.atom "app", .atom f, .atom y]) :: ss, n)
| .ite (out := o) c t e k =>
    let x := varName o n
    let (ts, n) := t.sexps (n + 1)
    let (es, n) := e.sexps n
    let (ss, n) := (k x).sexps n
    (.letS x (.list [.atom "if", .atom c, .body ts, .body es]) :: ss, n)
| .loop (c := c) body init k =>
    let x := varName c n
    let y := varName c (n + 1)
    let (bs, n) := (body y).sexps (n + 2)
    let (ss, n) := (k x).sexps n
    (.letS x (.list [.atom "loop", .atom init, .funS y c bs]) :: ss, n)
| .op (γ := γ) e inp blocks k =>
    let x := varName (L.output γ e).val n
    let (bs, n) := (FinEnum.toList (L.Block γ e)).attach.foldl (init := ([], n + 1))
      fun (bs, n) ⟨b, _⟩ =>
        let y := varName (L.blockInputs γ e b).val n
        let (ss, n) := (blocks b y).sexps (n + 1)
        let name := Language.Print.blockName γ e b
        (bs ++ [.list (.atom "block" :: .atom name :: .list [.atom y] :: ss)], n)
    let (ss, n) := (k x).sexps n
    (.letS x (.list (.atom "op" :: Language.Print.opSexp γ e :: .atom inp :: bs)) :: ss,
      n)

def Program.sexps {γ i o} (n : Nat) : Program L γ i o (fun _ => String) → List Sexp
| .define (γ := γ') (inp := i') (out := o') body k =>
    let f := varName (.fn i' o') n
    let x := varName i' (n + 1)
    let (bs, n) := (body f x).sexps (n + 2)
    let ctx := Sexp.atom (Language.Print.ctxName γ')
    .list ([.atom "define", .atom f, ctx, .param x i', o'.sexp] ++ bs) :: (k f).sexps n
| .main body =>
    let x := varName i.val n
    let ctx := Sexp.atom (Language.Print.ctxName γ)
    [.list ([.atom "main", ctx, .param x i.val, o.val.sexp] ++ ((body x).sexps (n + 1)).1)]

def Program.toSexp {γ i o} (p : Program L γ i o (fun _ => String)) : Sexp :=
  .list (.atom "program" :: p.sexps 0)

/-- How many children of each form stay on its first line: the header before
the statements or sub-bodies. -/
def astHang : String → Option Nat
| "program" | "do" => some 0
| "let" | "if" | "loop" | "fun" => some 1
| "op" | "block" => some 2
| "main" => some 3
| "define" => some 4
| _ => none

def Program.pretty {γ i o} (p : Program L γ i o (fun _ => String)) (width : Nat := 80) :
    String :=
  p.toSexp.pretty astHang width

end Freigen.Ast
