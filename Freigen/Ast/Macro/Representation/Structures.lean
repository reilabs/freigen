module

public import Freigen.Ast.Macro.Representation.Types

public meta section

/-!
Pack the data fields of a structure into a nested product. Skip proof fields.
Use the packing relation to connect the product to the original source value.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

/-- The elements of a vector literal `#v[x₁, …, xₖ]`, if `v` is one. -/
def vecLitElems? (v : Lean.Expr) : Option (Array Lean.Expr) := do
  let (_, _, arr, _) ← v.app4? ``Vector.mk
  let (_, list) ← arr.app2? ``List.toArray
  let (_, xs) ← list.listLit?
  return xs.toArray

/-- A structure constructor and its fields at fixed parameters. -/
structure StructView where
  /-- Structure type name. -/
  name : Name
  /-- Constructor applied to the structure parameters. -/
  ctor : Lean.Expr
  /-- Number of arguments preceding the fields. -/
  numParams : Nat
  /-- Field names in constructor order. -/
  fields : Array Name
  /-- True for each field omitted as a proof. -/
  proof : Array Bool

def StructView.dataFields (v : StructView) : Array Name :=
  (v.fields.zip v.proof).filterMap fun (f, p) => if p then none else some f

/-- Whether `S` is a user structure (not a class, not declared in Lean's own
libraries, whose structures such as `UInt32` are not data) or `Prod`. -/
def isUserStruct (S : Name) : CoreM Bool := do
  let env ← getEnv
  unless isStructure env S && !isClass env S do return false
  let some idx := env.getModuleIdxFor? S | return true
  return S == ``Prod || ![`Init, `Std, `Lean].contains env.header.moduleNames[idx.toNat]!.getRoot

/-- The view of `σ` if it is a user structure or a pair, not recursive. -/
def structView? (σ : Lean.Expr) : MetaM (Option StructView) := do
  let σ ← whnfR σ
  let .const S us := σ.getAppFn | return none
  unless ← isUserStruct S do return none
  let env ← getEnv
  let ctorVal ← getConstInfoCtor (getStructureCtor env S).name
  let params := σ.getAppArgs
  unless params.size == ctorVal.numParams do return none
  let ctor := mkAppN (mkConst ctorVal.name us) params
  let fields := getStructureFields env S
  forallTelescope (← inferType ctor) fun xs _ => do
    unless xs.size == fields.size do return none
    let mut proof := #[]
    for x in xs do
      let t ← inferType x
      if (t.find? (·.isConstOf S)).isSome then return none
      proof := proof.push (← isProp t)
    return some { name := S, ctor, numParams := ctorVal.numParams, fields, proof }

/-- Reduce projections of constructor applications at the head, and in the
values projected. -/
partial def whnfStruct (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData.headBeta
  -- The `i`-th field of `s`, reduced, if it is a constructor application.
  let field (S : Name) (s : Lean.Expr) (i : Nat) : MetaM (Lean.Expr × Option Lean.Expr) := do
    let s ← whnfStruct s
    let env ← getEnv
    unless isStructure env S do return (s, none)
    let ctor := (getStructureCtor env S).name
    unless s.getAppFn.isConstOf ctor do return (s, none)
    let n := (← getConstInfoCtor ctor).numParams
    return (s, s.getAppArgs[n + i]?)
  if let .proj S i s := e then
    match ← field S s i with
    | (_, some a) => return ← whnfStruct a
    | (s, none) => return .proj S i s
  let some f := e.getAppFn.constName? | return e
  let some info ← getProjectionFnInfo? f | return e
  let as := e.getAppArgs
  unless as.size > info.numParams do return e
  let S := (← getConstInfoCtor info.ctorName).induct
  match ← field S as[info.numParams]! info.i with
  | (_, some a) => whnfStruct (mkAppN a as[info.numParams + 1:])
  | (s, none) => return mkAppN e.getAppFn (as.set! info.numParams s)

/-- The right-nested tuple of `xs`. -/
def mkTuple : List Lean.Expr → MetaM Lean.Expr
  | [] => return mkConst ``Unit.unit
  | [x] => return x
  | x :: xs => do mkAppM ``Prod.mk #[x, ← mkTuple xs]

/-- Components of a pair literal, without reducing projections. -/
def pair? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) := do
  let (_, _, a, b) ← e.app4? ``Prod.mk
  return (a, b)

/-- `(w.1, w.2) ↦ w`, bottom-up. -/
partial def collapse (e : Lean.Expr) : Lean.Expr :=
  if let some (x, y) := pair? e then
    let a := collapse x
    let b := collapse y
    let pr (n : Name) (i : Nat) (x : Lean.Expr) : Option Lean.Expr :=
      if x.isAppOfArity n 3 then some x.appArg!
      else if let .proj ``Prod j s := x then (if i == j then some s else none) else none
    match pr ``Prod.fst 0 a, pr ``Prod.snd 1 b with
    | some x, some y => if x == y then x else mkApp2 e.appFn!.appFn! a b
    | _, _ => mkApp2 e.appFn!.appFn! a b
  else e

/-- The first and the second component of a pair, reduced on a pair literal. -/
def fstOf (w : Lean.Expr) : MetaM Lean.Expr :=
  if let some (a, _) := pair? w then return a else mkAppM ``Prod.fst #[w]
def sndOf (w : Lean.Expr) : MetaM Lean.Expr :=
  if let some (_, b) := pair? w then return b else mkAppM ``Prod.snd #[w]

/-- The components of a right-nested tuple `w` of `n` values. -/
def components (w : Lean.Expr) : Nat → MetaM (List Lean.Expr)
  | 0 => return []
  | 1 => return [w]
  | n + 1 => return (← fstOf w) :: (← components (← sndOf w) n)

/-- The AST type of a structure: the product of its data fields' types, if each
is an object type, such a structure, or a type the lift represents, and none
depends on other fields (the AST has no dependent types; a field's source
type may: `Cert (Q w)` is `unit` whatever `w`). `none` for object types and
other types. -/
partial def packTp? (l : LiftEnv) (σ : Lean.Expr) : MetaM (Option l.Tp) := do
  if ← isObjType l σ then return none
  -- Arrays and vectors of structures, packed elementwise.
  let σw ← whnfR σ
  if let some α := σw.app1? ``Array then
    return (← packTp? l α).map fun t => q(Tp.array $t)
  if let some (α, n) := σw.app2? ``Vector then
    let n : Q(Nat) := n
    return (← packTp? l α).map fun t => q(Tp.vec $n $t)
  let some v ← structView? σ | return none
  let ts? ← forallTelescope (← inferType v.ctor) fun xs _ => do
    let mut ts := #[]
    for x in xs, isProof in v.proof do
      if isProof then continue
      let t ← inferType x
      -- The lift's own representation first, as for any value (`CertW` is a structure).
      let tp? ← if ← isObjType l t then pure (some (← reflectTp l t))
        else match ← (try some <$> reflectRep l t catch _ => pure none) with
          | some r => pure (some (← whnf (← mkAppM ``Subtype.val #[← repData l r])))
          | none => packTp? l t
      let some tp := tp? | return none
      if xs.any (tp.containsFVar ·.fvarId!) then return none
      ts := ts.push tp
    return some ts
  let some ts := ts? | return none
  let rec tuple : List l.Tp → l.Tp
    | [] => q(Tp.unit)
    | [t] => t
    | t :: ts => q(Tp.prod $t $(tuple ts))
  return some (tuple ts.toList)

/-- An object type, or the product representing a structure. -/
def reflectOrPack (l : LiftEnv) (ty : Lean.Expr) : MetaM Lean.Expr := do
  if let some t ← packTp? l ty then return t
  reflectTp l ty

/-- The packing of the source value `a` of a structure type `σ`: the tuple of
its data fields, packed, read off a constructor application or projected
(`a.f`); fields of object types are themselves, and proofs are dropped. -/
partial def packTerm (l : LiftEnv) (σ a : Lean.Expr) : MetaM Lean.Expr := do
  if ← isObjType l σ then return ← whnfStruct a
  let σw ← whnfR σ
  let mapElements (map : Name) (α : Lean.Expr) : MetaM Lean.Expr := do
    let f ← withLocalDeclD `s α fun s => do mkLambdaFVars #[s] (← packTerm l α s)
    mkAppM map #[f, a]
  if let some α := σw.app1? ``Array then return ← mapElements ``Array.map α
  if let some (α, n) := σw.app2? ``Vector then
    -- The vector literal builtin expects a literal of packed elements.
    let some xs := vecLitElems? (← whnfStruct a) | return ← mapElements ``Vector.map α
    let ps ← xs.mapM (packTerm l α)
    let β ← inferType ps[0]!
    let arr ← mkAppM ``List.toArray #[← mkListLit β ps.toList]
    return mkApp4 (mkConst ``Vector.mk [Level.zero]) β n arr (← mkEqRefl n)
  let some v ← structView? σ | throwError "lift: internal error, not a structure{indentExpr σ}"
  let a' ← whnfStruct a
  let comps ← if a'.isAppOfArity v.ctor.getAppFn.constName! (v.numParams + v.fields.size) then
      pure <| (a'.getAppArgs[v.numParams:].toArray.zip v.proof).filterMap fun (c, p) =>
        if p then none else some c
    else v.dataFields.mapM (mkProjection a)
  mkTuple (← comps.toList.mapM fun c => do
    let t ← inferType c
    if ← isObjType l t then return ← packTerm l t c
    -- A value the lift represents, by its erasure (a `CertW` by its wire).
    match ← (try some <$> reflectRep l t catch _ => pure none) with
    | some r => repOf (← l.erase r c)
    | none => packTerm l t c)

/-- The leaves of a packing: its components of object types. -/
partial def tupleLeaves (e : Lean.Expr) : Array Lean.Expr :=
  if let some (a, b) := pair? e then tupleLeaves a ++ tupleLeaves b
  else #[e]

/-- Explain why a structure type that is not packed cannot be. -/
def checkStruct (l : LiftEnv) (σ : Lean.Expr) : MetaM Unit := do
  if ← isObjType l σ then return
  let σ ← whnfR σ
  let .const S _ := σ.getAppFn | return
  unless (← isUserStruct S) && (← packTp? l σ).isNone do return
  throwError "lift: the structure `{S}` cannot be represented as a product: its fields must \
    be proofs, or data (object types, such structures, or types the lift represents) whose \
    AST types depend on no other field{indentExpr σ}"

/-- The AST type of a structure type `σ` (see `packTp?`) that the lift does
not represent itself. -/
def structTp? (l : LiftEnv) (σ : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some t ← packTp? l σ | return none
  try discard <| reflectRep l σ; return none catch _ => return some t

/-- How source values of type `σ` are represented: an object type `t` and a
relation `M.V t → σ → Prop`. Equality for object types; the graph of the
erasure for the lift's representations; the packing for structures. -/
def relFor (l : LiftEnv) (σ : Q(Type)) : MetaM (l.Tp × Lean.Expr) := do
  if ← isObjType l σ then
    let t ← reflectTp l σ
    return (t, ← mkAppOptM ``Eq #[l.val t])
  if let some t ← structTp? l σ then
    let R ← withLocalDeclDQ `v (l.val t) fun v => withLocalDeclDQ `a σ fun a => do
      mkLambdaFVars #[v, a] (← mkEq v (← packTerm l σ a))
    return (t, R)
  let s ← try reflectRep l σ catch ex => do checkStruct l σ; throw ex
  let t ← whnf (← mkAppM ``Subtype.val #[← repData l s])
  let R ← withLocalDeclDQ `v (l.val t) fun v => withLocalDeclDQ `a σ fun a => do
    mkLambdaFVars #[v, a] (← mkEq v (← l.erase s a))
  return (t, R)

/-- `relFor` for a result type `σ y` that may depend on a source argument
`y : τ`: the object type, which may not, and the relation as a function of
`y`. -/
def relForDep (l : LiftEnv) (τ : Q(Type)) (σ : Q($τ → Type)) : MetaM (Lean.Expr × Lean.Expr) := do
  let n := if let .lam n .. := σ then n else `y
  withLocalDeclDQ n τ fun y => do
    let (t, R) ← relFor l (σ.beta #[y])
    let t ← instantiateMVars t
    if t.containsFVar y.fvarId! then
      throwError "lift: the AST type of{indentExpr (σ.beta #[y])}
depends on the argument"
    return (t, ← mkLambdaFVars #[y] (← instantiateMVars R))

end Freigen.Ast.Macro
