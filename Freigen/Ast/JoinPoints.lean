module

public import Freigen.Ast.Bind

@[expose] public section

/-!
Join-point elimination.

When a `do` block branches and then continues, Lean puts the code after the
branch into a local function, the join point, and calls it at the end of each
branch:

```
lam (fun y => rest) fun jp =>
  ite c (… app jp a ret) (… app jp b ret) ret
```

This pass removes the function and makes `rest` the continuation of the
branch instead:

```
ite c (… ret a) (… ret b) (fun y => rest)
```

A local function is a join point when every path through its scope ends by
calling it, and it is used nowhere else. Other functions are left alone,
including one that some path skips, for example through an early `return`.

To find join points, the pass instantiates its input with variables that can
also be numeric labels (`PVar`). It gives each candidate function a label, and
`ok` checks how that label is used. `tr` then does the rewrite. On a
well-formed input, `tr` only meets labels where `ok` allowed them. Anywhere
else it emits `stuck`, an expression that fails, because there is no real
variable to put there.
-/

namespace Freigen.Ast

namespace JoinPoints

variable {L : Language} {V : L.Tp → Type}

/-- Variables of the pass's input: a variable of the output, or a label. -/
abbrev PVar (V : L.Tp → Type) (t : L.Tp) : Type := V t ⊕ Nat

/-! ## Deciding join points -/

/-- The variable is not one of the join points `J`. -/
def free (J : List Nat) {t : L.Tp} : PVar V t → Bool
  | .inl _ => true
  | .inr l => !J.contains l

def freeArgs (J : List Nat) : {ts : List L.Tp} → HList (PVar V) ts → Bool
  | [], .nil => true
  | _ :: _, .cons x xs => free J x && freeArgs J xs

/-- The variable is the label `ℓ`. -/
def isLabel (ℓ : Nat) {t : L.Tp} : PVar V t → Bool
  | .inl _ => false
  | .inr l => l == ℓ

/-- The continuation just returns its argument. Checked by applying it to the
fresh label `n`. -/
def isRet {γ : L.Ctx} {t o : L.Tp} (n : Nat)
    (k : PVar V t → Expr L (PVar V) γ o) : Bool :=
  match k (.inr n) with
  | .ret x => isLabel n x
  | _ => false

mutual
/-- Whether `tr` can translate an expression.

With `act = some ℓ`, the expression is the scope of join point `ℓ`, and every
path must end by calling `ℓ`. With `act = none`, paths end by returning as
usual. Join points in `J` may be used only in such final calls, and only the
current one. Binders get fresh labels from `n` up. -/
def ok : {γ : L.Ctx} → {o : L.Tp} → (n : Nat) → (J : List Nat) → (act : Option Nat) →
    Expr L (PVar V) γ o → Bool
  | _, _, _, J, none, .ret x => free J x
  | _, _, _, _, some _, .ret _ => false
  | _, _, n, J, a, .lit _ _ k => ok (n + 1) J a (k (.inr n))
  | _, _, n, J, a, .builtin _ args k => freeArgs J args && ok (n + 1) J a (k (.inr n))
  | _, o, n, J, a, .lam (out := out) b k =>
    (decide (out = o) && ok (n + 1) J a (b (.inr n)) &&
        ok (n + 1) (n :: J) (some n) (k (.inr n))) ||
      (ok (n + 1) J none (b (.inr n)) && ok (n + 1) J a (k (.inr n)))
  | _, _, n, J, none, .app f x k => free J f && free J x && ok (n + 1) J none (k (.inr n))
  | _, _, n, J, some ℓ, .app f x k =>
    (isLabel ℓ f && isRet n k && free J x) ||
      (free J f && free J x && ok (n + 1) J (some ℓ) (k (.inr n)))
  | _, _, n, J, none, .ite c t e k =>
    free J c && ok n J none t && ok n J none e && ok (n + 1) J none (k (.inr n))
  | _, _, n, J, some ℓ, .ite c t e k =>
    if isRet n k then free J c && ok n J (some ℓ) t && ok n J (some ℓ) e
    else free J c && ok n J none t && ok n J none e && ok (n + 1) J (some ℓ) (k (.inr n))
  | _, _, n, J, none, .match v bs k =>
    free J v && okBranches n J none bs && ok (n + 1) J none (k (.inr n))
  | _, _, n, J, some ℓ, .match v bs k =>
    if isRet n k then free J v && okBranches n J (some ℓ) bs
    else free J v && okBranches n J none bs && ok (n + 1) J (some ℓ) (k (.inr n))
  | _, _, n, J, a, .loop body init k =>
    free J init && ok (n + 1) J none (body (.inr n)) && ok (n + 1) J a (k (.inr n))
  | γ, _, n, J, a, .op e inp blocks k =>
    free J inp && (Enum.toList (L.Block γ e)).all (fun b => ok (n + 1) J none (blocks b (.inr n))) &&
      ok (n + 1) J a (k (.inr n))

/-- `ok` for every branch, with the label `n` for its binder. -/
def okBranches {γ : L.Ctx} {o : L.Tp} (n : Nat) (J : List Nat) (act : Option Nat) :
    {ts : List L.Tp} → Branches L (PVar V) γ o ts → Bool
  | _, .nil => true
  | _, .cons b bs => ok (n + 1) J act (b (.inr n)) && okBranches n J act bs
end

theorem okBranches_eq_true {γ : L.Ctx} {o : L.Tp} {n : Nat} {J : List Nat} {act : Option Nat} :
    ∀ {ts : List L.Tp} (bs : Branches L (PVar V) γ o ts),
      okBranches n J act bs = true ↔ ∀ i, ok (n + 1) J act (bs.get i (.inr n)) = true
  | [], .nil => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | _ :: _, .cons b bs => by
    rw [okBranches, Bool.and_eq_true, okBranches_eq_true bs]
    refine ⟨fun ⟨h₀, h⟩ i => ?_, fun h => ⟨h ⟨0, Nat.zero_lt_succ _⟩, fun i => h i.succ⟩⟩
    rcases i with ⟨_ | i, hi⟩
    · exact h₀
    · exact h ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Whether `lam b k` is a join point that can be removed. -/
def elimOk {γ : L.Ctx} {o inp out : L.Tp} (n : Nat) (J : List Nat) (act : Option Nat)
    (b : PVar V inp → Expr L (PVar V) γ out)
    (k : PVar V (.fn inp out) → Expr L (PVar V) γ o) : Bool :=
  decide (out = o) && ok (n + 1) J act (b (.inr n)) && ok (n + 1) (n :: J) (some n) (k (.inr n))

/-! ## Translation -/

/-- An expression of any type that fails, by reading an empty array. Used in
cases that well-formed inputs never reach. -/
def stuck {γ : L.Ctx} {o : L.Tp} (t : L.Tp) (k : V t → Expr L V γ o) : Expr L V γ o :=
  .builtin .arrEmpty .nil fun xs =>
    .lit (DataTp.int 32) (0 : BitVec 32) fun i =>
      .builtin .arrGet h![xs, i] k

/-- Uses a variable of the output, or gets `stuck` on a label. -/
def var {γ : L.Ctx} {o t : L.Tp} (x : PVar V t) (k : V t → Expr L V γ o) : Expr L V γ o :=
  match x with
  | .inl v => k v
  | .inr _ => stuck t k

def vars {γ : L.Ctx} {o : L.Tp} : {ts : List L.Tp} → HList (PVar V) ts →
    (HList V ts → Expr L V γ o) → Expr L V γ o
  | [], .nil, k => k .nil
  | _ :: _, .cons x xs, k => var x fun v => vars xs fun vs => k (.cons v vs)

/-- Where `tr` is translating: normal code, or the scope of join point `ℓ`,
where calls to `ℓ` are replaced by `κ`. -/
inductive Mode (V : L.Tp → Type) (γ : L.Ctx) : L.Tp → L.Tp → Type
| normal {o : L.Tp} : Mode V γ o o
| jump {o o' τ : L.Tp} (ℓ : Nat) (κ : V τ → Expr L V γ o') : Mode V γ o o'

def Mode.act {γ : L.Ctx} {o o' : L.Tp} : Mode V γ o o' → Option Nat
  | .normal => none
  | .jump ℓ _ => some ℓ

/-- The scope `e` of join point `ℓ`, with each call to `ℓ` replaced by a
return. `none` if `ℓ` turns out not to be a join point. `trS` is the
translation of `e`, passed in by `tr` so that its recursion stays structural. -/
def Jr {γ : L.Ctx} {o τ : L.Tp} (n : Nat) (J : List Nat) (ℓ : Nat) (e : Expr L (PVar V) γ o)
    (trS : Mode V γ o τ → Expr L V γ τ) : Option (Expr L V γ τ) :=
  if ok n J (some ℓ) e then some (trS (.jump ℓ fun v => .ret v)) else none

mutual
/-- Translates an expression, removing its join points. `J` lists the join
points in scope, and labels from `n` up are fresh. Like `ok`, it uses one
label per binder, so calling `ok` with its own `n` checks the same thing. -/
def tr : {γ : L.Ctx} → {o o' : L.Tp} → (n : Nat) → (J : List Nat) → Mode V γ o o' →
    Expr L (PVar V) γ o → Expr L V γ o'
  | _, _, _, _, _, .normal, .ret x => var x .ret
  | _, _, _, _, _, .jump _ κ, .ret _ => stuck _ κ
  | _, _, _, n, J, m, .lit tp v k => .lit tp v fun x => tr (n + 1) J m (k (.inl x))
  | _, _, _, n, J, m, .builtin b args k =>
    vars args fun a => .builtin b a fun x => tr (n + 1) J m (k (.inl x))
  | _, o, o', n, J, m, .lam (out := out) b k =>
    if h : out = o then
      match (if ok (n + 1) J m.act (b (.inr n)) then
          Jr (n + 1) (n :: J) n (k (.inr n)) fun m' => tr (n + 1) (n :: J) m' (k (.inr n))
        else none) with
      | some s => s.bind fun y => tr (n + 1) J (Eq.mpr (congrArg (Mode V _ · o') h) m) (b (.inl y))
      | none => .lam (fun x => tr (n + 1) J .normal (b (.inl x))) fun f => tr (n + 1) J m (k (.inl f))
    else .lam (fun x => tr (n + 1) J .normal (b (.inl x))) fun f => tr (n + 1) J m (k (.inl f))
  | _, _, _, n, J, .normal, .app f x k =>
    var f fun f => var x fun x => .app f x fun r => tr (n + 1) J .normal (k (.inl r))
  | _, _, _, n, J, .jump ℓ (τ := τ) κ, .app (inp := inp) f x k =>
    if isLabel ℓ f && isRet n k then
      if h : inp = τ then var x fun y => κ (h ▸ y) else stuck _ κ
    else var f fun f => var x fun x => .app f x fun r => tr (n + 1) J (.jump ℓ κ) (k (.inl r))
  | _, _, _, n, J, .normal, .ite c t e k =>
    var c fun c => .ite c (tr n J .normal t) (tr n J .normal e) fun r =>
      tr (n + 1) J .normal (k (.inl r))
  | _, _, _, n, J, .jump ℓ κ, .ite c t e k =>
    if isRet n k then
      var c fun c => .ite c (tr n J (.jump ℓ fun v => .ret v) t) (tr n J (.jump ℓ fun v => .ret v) e) κ
    else
      var c fun c => .ite c (tr n J .normal t) (tr n J .normal e) fun r =>
        tr (n + 1) J (.jump ℓ κ) (k (.inl r))
  | _, _, _, n, J, .normal, .match v bs k =>
    var v fun v => .match v (trBranches n J .normal bs) fun r =>
      tr (n + 1) J .normal (k (.inl r))
  | _, _, _, n, J, .jump ℓ κ, .match v bs k =>
    if isRet n k then
      var v fun v => .match v (trBranches n J (.jump ℓ fun v => .ret v) bs) κ
    else
      var v fun v => .match v (trBranches n J .normal bs) fun r =>
        tr (n + 1) J (.jump ℓ κ) (k (.inl r))
  | _, _, _, n, J, m, .loop body init k =>
    var init fun i => .loop (fun x => tr (n + 1) J .normal (body (.inl x))) i fun r =>
      tr (n + 1) J m (k (.inl r))
  | _, _, _, n, J, m, .op e inp blocks k =>
    var inp fun i => .op e i (fun b x => tr (n + 1) J .normal (blocks b (.inl x))) fun r =>
      tr (n + 1) J m (k (.inl r))

/-- `tr` on every branch. -/
def trBranches {γ : L.Ctx} {o o' : L.Tp} (n : Nat) (J : List Nat) (m : Mode V γ o o') :
    {ts : List L.Tp} → Branches L (PVar V) γ o ts → Branches L V γ o' ts
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun x => tr (n + 1) J m (b (.inl x))) (trBranches n J m bs)
end

theorem trBranches_get {γ : L.Ctx} {o o' : L.Tp} {n : Nat} {J : List Nat} {m : Mode V γ o o'} :
    ∀ {ts : List L.Tp} (bs : Branches L (PVar V) γ o ts) (i : Fin ts.length) (x : V ts[i]),
      (trBranches n J m bs).get i x = tr (n + 1) J m (bs.get i (.inl x))
  | _ :: _, .cons _ _, ⟨0, _⟩, _ => rfl
  | _ :: _, .cons _ bs, ⟨i + 1, h⟩, x => trBranches_get bs ⟨i, Nat.lt_of_succ_lt_succ h⟩ x

/-- A removed join point `lam b k` becomes its scope, with calls to it replaced
by returns, followed by its body. -/
theorem tr_lam_elim {γ : L.Ctx} {o o' inp : L.Tp} (n : Nat) (J : List Nat) (m : Mode V γ o o')
    (b : PVar V inp → Expr L (PVar V) γ o) (k : PVar V (.fn inp o) → Expr L (PVar V) γ o)
    (hb : ok (n + 1) J m.act (b (.inr n)) = true)
    (hk : ok (n + 1) (n :: J) (some n) (k (.inr n)) = true) :
    tr n J m (.lam b k) =
      (tr (n + 1) (n :: J) (.jump n fun v => .ret v) (k (.inr n))).bind fun y =>
        tr (n + 1) J m (b (.inl y)) := by
  simp only [tr, ↓reduceDIte, hb, ↓reduceIte, Jr, hk]
  rfl

/-- A closure that is not a join point is kept. -/
theorem tr_lam_keep {γ : L.Ctx} {o o' inp out : L.Tp} (n : Nat) (J : List Nat)
    (m : Mode V γ o o') (b : PVar V inp → Expr L (PVar V) γ out)
    (k : PVar V (.fn inp out) → Expr L (PVar V) γ o)
    (h : ¬(out = o ∧ ok (n + 1) J m.act (b (.inr n)) = true ∧
      ok (n + 1) (n :: J) (some n) (k (.inr n)) = true)) :
    tr n J m (.lam b k) =
      .lam (fun x => tr (n + 1) J .normal (b (.inl x))) fun f => tr (n + 1) J m (k (.inl f)) := by
  simp only [tr]
  split
  · rename_i he
    subst he
    by_cases hb : ok (n + 1) J m.act (b (.inr n)) = true
    · have hk : ¬ok (n + 1) (n :: J) (some n) (k (.inr n)) = true := fun hk => h ⟨rfl, hb, hk⟩
      simp only [hb, ↓reduceIte, Jr, hk]
      rfl
    · simp only [hb]
      rfl
  · rfl

/-- Translates every definition and the entry point of a program. -/
def trProg {γ : L.Ctx} {iT oT : L.DataTp} : Program L γ iT oT (PVar V) → Program L γ iT oT V
  | .define body k =>
    .define (fun f x => tr 0 [] .normal (body (.inl f) (.inl x))) fun f => trProg (k (.inl f))
  | .main body => .main fun x => tr 0 [] .normal (body (.inl x))

end JoinPoints

/-- Join-point elimination (see `Freigen.Ast.JoinPoints`). -/
def Program.joinPoints {L : Language} {γ : L.Ctx} {iT oT : L.DataTp}
    (p : ∀ {V : L.Tp → Type}, Program L γ iT oT V) {V : L.Tp → Type} :
    Program L γ iT oT V :=
  JoinPoints.trProg (p (V := JoinPoints.PVar V))

end Freigen.Ast
