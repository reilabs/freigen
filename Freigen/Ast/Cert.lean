module

public import Freigen.Ast.Eval
public import Freigen.CompM.Implements

@[expose] public section

/-!
Certificates and their rules. A program is certified by correctness
(`ExprCert`), proved compositionally: where evaluation goes, it is correct
against the source (`CompM.Corr`), with results related by a relation. A
source value may be represented by an AST value of another type (a proof of a
`Prop` by `()`), and continuations are only certified on related pairs. This
holds at every operation: each is paired with a source operation by a spec
(`Free.SimSpec`), which erases the source operation's output, and what its
blocks take and return, to the AST's; for a lift, every one of these by the
erasure at its representation (`Lift.simSpec`). An output that erases no source output
(a proof of a false `Prop`) constrains nothing.

Certificates are stated from every heap extending a given one, in
continuation style: evaluating the expression and then handing its final heap
and value to any certified continuation is correct against the source
followed by the continuation's source. The final heap is only ever passed to
the continuation, so certificates never mention it. Function certificates
(`FnCert`) say that a heap reference resolves to a correct body. Program
certificates are assembled from them.

Every rule is proved from the evaluator's unfolding equations and the heap
lemmas; none unfolds the evaluator. Rules share one shape: an AST template
under a continuation, premises for its holes, and a certificate for the
continuation on every result. Rules whose source ends in a bind come with a
tail-position variant, where the continuation is a return.
-/

namespace Freigen.Ast

open CompM (Corr)

variable {L : Language} {M : L.Model} {Γ' : Type c} {F : Γ' → Type u}
  [Eff.Spec.{_, u, 0} F] (spec : Free.SimSpec (L.denote M) F)

/-! ## Builtins that may fail

Their success is a premise of `ExprCert.builtin`; for
array accesses it follows from the source's bounds proof, and for checked
integer operations from the source's proof that they answer
(`IntSemantics.checked`). -/

theorem Builtin.denote_arrGet {a : L.Tp} {xs : Array (M.V a)} {i : BitVec 32}
    (h : i.toNat < xs.size) :
    Builtin.denote M (.arrGet (a := a)) (h![xs, i] : HList M.V [.array a, .int 32]) =
      some (xs[i.toNat]'h) := by
  simp [Builtin.denote, h]

theorem Builtin.denote_vecGet {a : L.Tp} {n : Nat} {v : Vector (M.V a) n} {i : BitVec 32}
    (h : i.toNat < n) :
    Builtin.denote M (.vecGet (a := a) n) (h![v, i] : HList M.V [.vec n a, .int 32]) =
      some (v[i.toNat]'h) := by
  simp [Builtin.denote, h]

theorem Builtin.denote_vecSet {a : L.Tp} {n : Nat} {v : Vector (M.V a) n} {i : BitVec 32}
    {x : M.V a} (h : i.toNat < n) :
    Builtin.denote M (.vecSet (a := a) n)
      (h![v, i, x] : HList M.V [.vec n a, .int 32, a]) = some (v.set i.toNat x h) := by
  simp [Builtin.denote, h]

theorem Builtin.denote_arrSet {a : L.Tp} {xs : Array (M.V a)} {i : BitVec 32} {x : M.V a}
    (h : i.toNat < xs.size) :
    Builtin.denote M (.arrSet (a := a)) (h![xs, i, x] : HList M.V [.array a, .int 32, a]) =
      some (xs.set i.toNat x h) := by
  simp [Builtin.denote, h]

theorem Builtin.denote_arith {n : Nat} {op : IntSemantics.IntOp} {x y : BitVec n}
    (h : (IntSemantics.eval op x y).isOk) :
    Builtin.denote M (.arith op n) (h![x, y] : HList M.V [.int n, .int n]) =
      some (IntSemantics.checked op x y h) := by
  simp [Builtin.denote, IntSemantics.eval_eq_checked h, Except.toOption]

/-! Builtins on arrays and vectors of structures, which the AST holds packed (`xs.map f`):
their results are the packings of the source's. -/

section
variable {a : L.Tp} {β : Type} {f : β → M.V a}

theorem Builtin.denote_arrGet_map {xs : Array β} {i : BitVec 32} (h : i.toNat < xs.size) :
    Builtin.denote M (.arrGet (a := a)) (h![xs.map f, i] : HList M.V [.array a, .int 32]) =
      some (f (xs[i.toNat]'h)) := by
  simp [Builtin.denote, h]

theorem Builtin.denote_arrSet_map {xs : Array β} {i : BitVec 32} {x : β}
    (h : i.toNat < xs.size) :
    Builtin.denote M (.arrSet (a := a))
      (h![xs.map f, i, f x] : HList M.V [.array a, .int 32, a]) =
      some ((xs.set i.toNat x h).map f) := by
  simp [Builtin.denote, h, Array.map_set]

theorem Builtin.denote_arrPush_map {xs : Array β} {x : β} :
    Builtin.denote M (.arrPush (a := a)) (h![xs.map f, f x] : HList M.V [.array a, a]) =
      some ((xs.push x).map f) := by
  simp [Builtin.denote]

theorem Builtin.denote_arrLen_map {xs : Array β} :
    Builtin.denote M (.arrLen (a := a)) (h![xs.map f] : HList M.V [.array a]) =
      some (BitVec.ofNat 32 xs.size) := by
  simp [Builtin.denote]

theorem Builtin.denote_arrEmpty_map :
    Builtin.denote M (.arrEmpty (a := a)) (h![] : HList M.V []) = some ((#[] : Array β).map f) := by
  simp [Builtin.denote]

theorem Builtin.denote_vecGet_map {n : Nat} {v : Vector β n} {i : BitVec 32} (h : i.toNat < n) :
    Builtin.denote M (.vecGet (a := a) n) (h![v.map f, i] : HList M.V [.vec n a, .int 32]) =
      some (f (v[i.toNat]'h)) := by
  simp [Builtin.denote, h]

theorem Builtin.denote_vecSet_map {n : Nat} {v : Vector β n} {i : BitVec 32} {x : β}
    (h : i.toNat < n) :
    Builtin.denote M (.vecSet (a := a) n)
      (h![v.map f, i, f x] : HList M.V [.vec n a, .int 32, a]) =
      some ((v.set i.toNat x h).map f) := by
  simp [Builtin.denote, h, Vector.map_set]

end

/-- A vector literal's packing is the literal of its elements' packings. -/
theorem vector_map_lit {α β : Type} {n : Nat} (f : α → β) (l : List α)
    (h : l.toArray.size = n) :
    (Vector.mk l.toArray h).map f = Vector.mk (l.map f).toArray (by simpa using h) := by
  apply Vector.ext
  intro i hi
  simp

/-- A 32-bit bounds check against an array's length bounds the index: lengths
wrap modulo `2^32`, so they only shrink. -/
theorem toNat_lt_size {α : Type} {i : BitVec 32} {xs : Array α}
    (h : i < BitVec.ofNat 32 xs.size) : i.toNat < xs.size := by
  have := BitVec.lt_def.mp h
  simp only [BitVec.toNat_ofNat] at this
  exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)

/-! ## Correctness -/

/-- On related values, `K` is correct against `tk` (up to `g`), from every
heap extending `h`. -/
def ContCert {γ : L.Ctx} {γ' : Γ'} {o : L.Tp} {α β β' : Type} (h : Heap L M)
    (R : M.V o → α → Prop) (g : β' → β)
    (K : Heap L M × M.V o → EvalM L M γ β) (tk : α → Free F γ' β') : Prop :=
  ∀ h', h ≤ h' → ∀ v a, R v a → Corr spec g (K (h', v)) (tk a)

/-- From every heap extending `h`, evaluating `e` followed by any certified
continuation is correct against `t` followed by the continuation's source.
The value of `e` and the result of `t` are related by `R`. -/
def ExprCert {γ : L.Ctx} {γ' : Γ'} {o : L.Tp} {α : Type} (h : Heap L M) (e : Expr L M.V γ o)
    (R : M.V o → α → Prop) (t : Free F γ' α) : Prop :=
  ∀ h', h ≤ h' → ∀ {β β' : Type} (g : β' → β)
    (K : Heap L M × M.V o → EvalM L M γ β) tk,
    ContCert spec h' R g K tk → Corr spec g (e.denote h' >>= K) (t >>= tk)

/-- `f` resolves in `h` to a body that is correct against `src` on related arguments,
with results related by `Ro`. The source's result type, and so the relation,
may depend on its argument. It holds in every extension of `h`; see
`FnCert.mono`. -/
def FnCert {γ : L.Ctx} {γ' : Γ'} {inp out : L.Tp} {α : Type} {β : α → Type} (h : Heap L M)
    (f : M.V (.fn inp out)) (Ri : M.V inp → α → Prop) (Ro : (y : α) → M.V out → β y → Prop)
    (src : (y : α) → Free F γ' (β y)) : Prop :=
  ∃ g : M.V inp → Expr L M.V γ out, h.lookup f = some g ∧
    ∀ x y, Ri x y → ExprCert spec h (g x) (Ro y) (src y)

/-- The rest of a program, run from heap `h`, is correct against `t` on every
input related by `Ri` to a source input, once the final heap is dropped, with
results erased by `eo` (at the end, the erasure at the result's
representation). The result type, and so its erasure, may depend on the
input. -/
def ProgCert {γ : L.Ctx} {γ' : Γ'} {iT oT : L.DataTp} {σ : Type} {β : σ → Type} (h : Heap L M)
    (p : Program L γ iT oT M.V) (Rp : M.V iT.val → σ → Prop) (eo : (y : σ) → β y → M.V oT.val)
    (t : (y : σ) → Free F γ' (β y)) : Prop :=
  ∀ i y, Rp i y → Corr spec (eo y) (Prod.snd <$> Program.denote'.go i h p) (t y)

variable {spec} {γ : L.Ctx} {γ' : Γ'} {o : L.Tp} {h : Heap L M} {α : Type}

theorem ContCert.mono {β β' : Type} {R : M.V o → α → Prop} {S : β' → β}
    {K : Heap L M × M.V o → EvalM L M γ β}
    {tk : α → Free F γ' β'} (hK : ContCert spec h R S K tk) {h' : Heap L M}
    (hle : h ≤ h') : ContCert spec h' R S K tk :=
  fun h'' hle' => hK h'' (Std.le_trans hle hle')

theorem ExprCert.mono {e : Expr L M.V γ o} {R : M.V o → α → Prop} {t : Free F γ' α}
    (he : ExprCert spec h e R t) {h' : Heap L M} (hle : h ≤ h') :
    ExprCert spec h' e R t :=
  fun h'' hle' => he h'' (Std.le_trans hle hle')

theorem FnCert.mono {inp out : L.Tp} {β : α → Type} {f : M.V (.fn inp out)}
    {Ri : M.V inp → α → Prop} {Ro : (y : α) → M.V out → β y → Prop}
    {src : (y : α) → Free F γ' (β y)}
    (hf : FnCert (γ := γ) spec h f Ri Ro src) {h' : Heap L M} (hle : h ≤ h') :
    FnCert (γ := γ) spec h' f Ri Ro src := by
  obtain ⟨g, hg, hc⟩ := hf
  exact ⟨g, Heap.lookup_mono hle hg, fun x y hxy => (hc x y hxy).mono hle⟩

/-! ## Correctness rules

Continuation premises quantify over what is unknown: related pairs of an AST
value and a source value where an operation or a call returns. Where the
value is known (builtins, literals), the continuation is certified at it. -/

namespace ExprCert

variable {R : M.V o → α → Prop}

/-- The top level, with results erased by `f`: the trivial continuation
drops the final heap. -/
theorem corr {e : Expr L M.V γ o} {t : Free F γ' α} {f : α → M.V o}
    (he : ExprCert spec h e (fun v a => v = f a) t) : Corr spec f (Prod.snd <$> e.denote h) t := by
  have := he h (Std.le_refl _) f (fun p => pure p.2) pure fun _ _ v a hR => .pure_of_eq hR
  simp only [bind_pure_comp, bind_pure] at this
  exact this

/-- Running `k` and then a certified continuation is itself a certified
continuation. -/
private theorem cont {i : L.Tp} {α' : Type} {Ri : M.V i → α' → Prop}
    {k : M.V i → Expr L M.V γ o} {tk : α' → Free F γ' α}
    (hk : ∀ v a, Ri v a → ExprCert spec h (k v) R (tk a))
    {h' : Heap L M} (hle : h ≤ h') {β β' : Type} {S : β' → β}
    {K : Heap L M × M.V o → EvalM L M γ β}
    {tK : α → Free F γ' β'} (hK : ContCert spec h' R S K tK) :
    ContCert spec h' Ri S (fun p => (k p.2).denote p.1 >>= K) (fun a => tk a >>= tK) :=
  fun h'' hle' v a hR => hk v a hR h'' (Std.le_trans hle hle') S K tK (hK.mono hle')

theorem ret {v : M.V o} {a : α} (hR : R v a) :
    ExprCert spec h (.ret v : Expr L M.V γ o) R (pure a : Free F γ' α) := by
  intro h' _ β β' S K tK hK
  rw [Expr.denote_ret, bind_assoc, pure_bind]
  simpa using Corr.tick (hK h' (Std.le_refl _) v a hR)

/-- A literal: the continuation is certified at its value. -/
theorem lit {tp : L.DataTp} {v : tp.val.Lit} {k : M.V tp.val → Expr L M.V γ o}
    {t : Free F γ' α} (hk : ExprCert spec h (k (tp.val.embed v)) R t) :
    ExprCert spec h (.lit tp v k) R t := by
  intro h' hle β β' S K tK hK
  rw [Expr.denote_lit, bind_assoc]
  exact .tick (hk h' hle S K tK hK)

/-- A builtin, with a proof that it succeeds on these arguments: the
continuation is certified at its result, so the source's facts about the
result (a proof about it, a type depending on it) are available. -/
theorem builtin {inp : List L.Tp} {out : L.Tp} {b : Builtin L inp out}
    {args : HList M.V inp} {r : M.V out} (hb : b.denote M args = some r)
    {k : M.V out → Expr L M.V γ o} {t : Free F γ' α}
    (hk : ExprCert spec h (k r) R t) :
    ExprCert spec h (.builtin b args k) R t := by
  intro h' hle β β' S K tK hK
  rw [Expr.denote_builtin _ hb, bind_assoc]
  exact .tick (hk h' hle S K tK hK)

theorem ite {out : L.Tp} {α' : Type} {Ri : M.V out → α' → Prop} {c : Bool}
    {t e : Expr L M.V γ out} {st se : Free F γ' α'}
    (ht : ExprCert spec h t Ri st) (he : ExprCert spec h e Ri se)
    {k : M.V out → Expr L M.V γ o} {tk : α' → Free F γ' α}
    (hk : ∀ v a, Ri v a → ExprCert spec h (k v) R (tk a)) :
    ExprCert spec h (.ite c t e k) R ((if c then st else se) >>= tk) := by
  intro h' hle β β' S K tK hK
  rw [Expr.denote_ite]
  simp only [bind_assoc]
  refine .tick ?_
  cases c
  · exact he h' hle _ _ _ (cont hk hle hK)
  · exact ht h' hle _ _ _ (cont hk hle hK)

theorem ite_tail {c : Bool} {t e : Expr L M.V γ o} {st se : Free F γ' α}
    (ht : ExprCert spec h t R st) (he : ExprCert spec h e R se) :
    ExprCert spec h (.ite c t e fun v => .ret v) R (if c then st else se) := by
  simpa using ite ht he fun _ _ hR => ret hR

/-- A match, by the branch its scrutinee selects. -/
theorem «match» {ts : List L.Tp} {out : L.Tp} {α' : Type} {Ri : M.V out → α' → Prop}
    {v : M.V (.sum ts)} {bs : Branches L M.V γ out ts} {s : Free F γ' α'}
    (hb : ExprCert spec h (bs.select v) Ri s)
    {k : M.V out → Expr L M.V γ o} {tk : α' → Free F γ' α}
    (hk : ∀ r a, Ri r a → ExprCert spec h (k r) R (tk a)) :
    ExprCert spec h (.match v bs k) R (s >>= tk) := by
  intro h' hle β β' S K tK hK
  rw [Expr.denote_match]
  simp only [bind_assoc]
  exact .tick (hb h' hle _ _ _ (cont hk hle hK))

theorem match_tail {ts : List L.Tp} {v : M.V (.sum ts)} {bs : Branches L M.V γ o ts}
    {s : Free F γ' α} (hb : ExprCert spec h (bs.select v) R s) :
    ExprCert spec h (.match v bs fun r => .ret r) R s := by
  simpa using «match» hb fun _ _ hR => ret hR

/-- A branch on a decidable proposition, computed by a builtin. Each branch is
certified under its side of the condition, so the source's proofs about it
are available in both certificates. -/
theorem dite {inp : List L.Tp} {b : Builtin L inp .bool} {args : HList M.V inp}
    {p : Prop} [Decidable p] (hb : b.denote M args = some (decide p)) {out : L.Tp}
    {α' : Type} {Ri : M.V out → α' → Prop} {t e : Expr L M.V γ out}
    {st : p → Free F γ' α'} {se : ¬p → Free F γ' α'}
    (ht : ∀ hp : p, ExprCert spec h t Ri (st hp))
    (he : ∀ hp : ¬p, ExprCert spec h e Ri (se hp))
    {k : M.V out → Expr L M.V γ o} {tk : α' → Free F γ' α}
    (hk : ∀ v a, Ri v a → ExprCert spec h (k v) R (tk a)) :
    ExprCert spec h (.builtin b args fun c => .ite c t e k) R (dite p st se >>= tk) := by
  refine builtin hb ?_
  intro h' hle β β' S K tK hK
  simp only [Expr.denote_ite, bind_assoc]
  refine .tick ?_
  by_cases hp : p
  · simp only [dite_eq_left hp, decide_eq_true hp, ↓reduceIte]
    exact ht hp h' hle _ _ _ (cont hk hle hK)
  · simp only [dite_eq_right hp, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact he hp h' hle _ _ _ (cont hk hle hK)

theorem dite_tail {inp : List L.Tp} {b : Builtin L inp .bool} {args : HList M.V inp}
    {p : Prop} [Decidable p] (hb : b.denote M args = some (decide p))
    {t e : Expr L M.V γ o} {st : p → Free F γ' α} {se : ¬p → Free F γ' α}
    (ht : ∀ hp : p, ExprCert spec h t R (st hp))
    (he : ∀ hp : ¬p, ExprCert spec h e R (se hp)) :
    ExprCert spec h (.builtin b args fun c => .ite c t e fun v => .ret v) R
      (_root_.dite p st se) := by
  simpa using dite hb ht he fun _ _ hR => ret hR

/-- A branch on a boolean, with each branch certified under its side of it:
the source's `if h : b then … else …` on a `Bool`, whose condition no builtin
computes. The AST branches on a value `c` equal to it (`b` itself, or the
representative of a source term such as `o.isSome`). -/
theorem dite_bool {c b : Bool} (hc : c = b) [Decidable (b = true)] {out : L.Tp} {α' : Type}
    {Ri : M.V out → α' → Prop} {t e : Expr L M.V γ out}
    {st : b = true → Free F γ' α'} {se : ¬b = true → Free F γ' α'}
    (ht : ∀ hp : b = true, ExprCert spec h t Ri (st hp))
    (he : ∀ hp : ¬b = true, ExprCert spec h e Ri (se hp))
    {k : M.V out → Expr L M.V γ o} {tk : α' → Free F γ' α}
    (hk : ∀ v a, Ri v a → ExprCert spec h (k v) R (tk a)) :
    ExprCert spec h (.ite c t e k) R (_root_.dite (b = true) st se >>= tk) := by
  subst hc
  intro h' hle β β' S K tK hK
  rw [Expr.denote_ite]
  simp only [bind_assoc]
  refine .tick ?_
  cases c
  · rw [dite_eq_right Bool.false_ne_true]
    exact he Bool.false_ne_true h' hle _ _ _ (cont hk hle hK)
  · rw [dite_eq_left rfl]
    exact ht rfl h' hle _ _ _ (cont hk hle hK)

theorem dite_bool_tail {c b : Bool} (hc : c = b) [Decidable (b = true)] {t e : Expr L M.V γ o}
    {st : b = true → Free F γ' α} {se : ¬b = true → Free F γ' α}
    (ht : ∀ hp : b = true, ExprCert spec h t R (st hp))
    (he : ∀ hp : ¬b = true, ExprCert spec h e R (se hp)) :
    ExprCert spec h (.ite c t e fun v => .ret v) R (_root_.dite (b = true) st se) := by
  simpa using dite_bool hc ht he fun _ _ hR => ret hR

/-- Effects: a pair `q` of the spec, the AST's operation its source. Each
block of the source operation is matched by the AST's on the erasure of its
input, with results erased as the spec says (`hb`), and the continuation is
certified at the erasure of every output of the source operation (`hk`).
Outputs that erase no source output (a certificate for a false assertion)
leave nothing to certify. -/
theorem op (q : spec.Op γ γ')
    {blocks :
      (b : L.Block γ (spec.src q).1) →
      M.V (L.blockInputs γ (spec.src q).1 b).val →
      Expr L M.V (L.blockCtx γ (spec.src q).1 b) (L.blockOutputs γ (spec.src q).1 b).val}
    {sb :
      (t : Eff.Spec.blockTag γ' (spec.tgt q)) →
      Eff.Spec.blockInputs γ' (spec.tgt q) t →
      Free F (Eff.Spec.blockCtx γ' (spec.tgt q) t) (Eff.Spec.blockOutputs γ' (spec.tgt q) t)}
    (hb : ∀ t y, ExprCert spec h (blocks (spec.tag q t) (spec.inp q t y))
      (fun v a => v = spec.out q t a) (sb t y))
    {k : M.V (L.output γ (spec.src q).1).val → Expr L M.V γ o}
    {tk : Eff.Spec.output γ' (spec.tgt q) → Free F γ' α}
    (hk : ∀ a, ExprCert spec h (k (spec.res q a)) R (tk a)) :
    ExprCert spec h (.op (spec.src q).1 (spec.src q).2 blocks k) R
      (Free.op (spec.tgt q) sb >>= tk) := by
  intro h' hle β β' g K tK hK
  rw [Expr.denote_op, bind_assoc, bind_assoc]
  exact .op (E := L.denote M) q (fun t y => ((hb t y).mono hle).corr)
    fun a => hk a h' hle g K tK hK

/-- An operation over the identity spec: its source is the same operation. -/
theorem op_eq {γ : L.Ctx} {e : L.Op γ} {inp : M.V (L.input γ e).val}
    {blocks :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Expr L M.V (L.blockCtx γ e b) (L.blockOutputs γ e b).val}
    {sb :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Free (L.denote M) (L.blockCtx γ e b) (M.V (L.blockOutputs γ e b).val)}
    (hb : ∀ b x, ExprCert (Lift.id L M).simSpec h (blocks b x) Eq (sb b x))
    {k : M.V (L.output γ e).val → Expr L M.V γ o} {R : M.V o → α → Prop}
    {tk : M.V (L.output γ e).val → Free (L.denote M) γ α}
    (hk : ∀ v, ExprCert (Lift.id L M).simSpec h (k v) R (tk v)) :
    ExprCert (Lift.id L M).simSpec h (.op e inp blocks k) R
      (Free.op (E := L.denote M) (γ := γ) (Sigma.mk e inp : L.denote M γ) sb >>= tk) :=
  op (spec := (Lift.id L M).simSpec) (.mk ⟨e, inp⟩ (.mk e inp)) hb hk

theorem op_eq_tail {γ : L.Ctx} {e : L.Op γ} {inp : M.V (L.input γ e).val}
    {blocks :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Expr L M.V (L.blockCtx γ e b) (L.blockOutputs γ e b).val}
    {sb :
      (b : L.Block γ e) →
      M.V (L.blockInputs γ e b).val →
      Free (L.denote M) (L.blockCtx γ e b) (M.V (L.blockOutputs γ e b).val)}
    (hb : ∀ b x, ExprCert (Lift.id L M).simSpec h (blocks b x) Eq (sb b x)) :
    ExprCert (Lift.id L M).simSpec h (.op e inp blocks fun v => .ret v) Eq
      (Free.op (E := L.denote M) (γ := γ) (Sigma.mk e inp : L.denote M γ) sb) := by
  have := op_eq (inp := inp) (tk := Pure.pure) (R := Eq) hb fun _ => ret rfl
  rwa [bind_pure] at this

/-- Local closures: the continuation is certified against every reference
that carries a function certificate for the body. -/
theorem lam {inp out : L.Tp} {αi : Type} {αo : αi → Type} {Ri : M.V inp → αi → Prop}
    {Ro : (y : αi) → M.V out → αo y → Prop} {b : M.V inp → Expr L M.V γ out}
    {src : (y : αi) → Free F γ' (αo y)}
    (hb : ∀ x y, Ri x y → ExprCert spec h (b x) (Ro y) (src y))
    {k : M.V (.fn inp out) → Expr L M.V γ o} {t : Free F γ' α}
    (hk : ∀ h' r, h ≤ h' → FnCert (γ := γ) spec h' r Ri Ro src → ExprCert spec h' (k r) R t) :
    ExprCert spec h (.lam b k) R t := by
  intro h' hle β β' S K tK hK
  rw [Expr.denote_lam, bind_assoc]
  have hal := Heap.le_alloc h' fun _ x => b x
  have hle' := Std.le_trans hle hal
  exact .tick (hk _ _ hle' ⟨_, Heap.lookup_alloc .., fun x y hxy => (hb x y hxy).mono hle'⟩ _
    (Std.le_refl _) S K tK (hK.mono hal))

/-- Calls: the callee's function certificate rules out the failing cases. -/
theorem app {inp out : L.Tp} {αi : Type} {αo : αi → Type} {Ri : M.V inp → αi → Prop}
    {Ro : (y : αi) → M.V out → αo y → Prop} {f : M.V (.fn inp out)}
    {src : (y : αi) → Free F γ' (αo y)} (hf : FnCert (γ := γ) spec h f Ri Ro src)
    {x : M.V inp} {y : αi} (hxy : Ri x y) {k : M.V out → Expr L M.V γ o}
    {tk : αo y → Free F γ' α} (hk : ∀ v a, Ro y v a → ExprCert spec h (k v) R (tk a)) :
    ExprCert spec h (.app f x k) R (src y >>= tk) := by
  intro h' hle β β' S K tK hK
  obtain ⟨g, hg, hc⟩ := hf
  rw [Expr.denote_app _ (Heap.lookup_mono hle hg)]
  simp only [bind_assoc]
  exact .tick (hc x y hxy h' hle _ _ _ (cont hk hle hK))

theorem app_tail {inp : L.Tp} {αi : Type} {αo : αi → Type} {Ri : M.V inp → αi → Prop}
    {Ro : (y : αi) → M.V o → αo y → Prop} {f : M.V (.fn inp o)}
    {src : (y : αi) → Free F γ' (αo y)} (hf : FnCert (γ := γ) spec h f Ri Ro src)
    {x : M.V inp} {y : αi} (hxy : Ri x y) :
    ExprCert spec h (.app f x fun v => .ret v : Expr L M.V γ o) (Ro y) (src y) := by
  simpa using app hf hxy fun _ _ hR => ret hR

/-- A call on a literal argument (`()` for a constant): the literal, then the call. -/
theorem appLit {tp : L.DataTp} {c : tp.val.Lit} {out : L.Tp} {αi : Type} {αo : αi → Type}
    {Ri : M.V tp.val → αi → Prop} {Ro : (y : αi) → M.V out → αo y → Prop}
    {f : M.V (.fn tp.val out)} {src : (y : αi) → Free F γ' (αo y)}
    (hf : FnCert (γ := γ) spec h f Ri Ro src) {y : αi} (hxy : Ri (tp.val.embed c) y)
    {k : M.V out → Expr L M.V γ o} {tk : αo y → Free F γ' α}
    (hk : ∀ v a, Ro y v a → ExprCert spec h (k v) R (tk a)) :
    ExprCert spec h (.lit tp c fun u => .app f u k) R (src y >>= tk) :=
  lit (app hf hxy hk)

/-- A vector access at a natural number (`v[0]`): the index as an `int 32`
literal, then `vecGet`. -/
theorem vecGetNat {a : L.Tp} {n i : Nat} {v : Vector (M.V a) n} {r : M.V a}
    (hb : Builtin.denote M (.vecGet (a := a) n)
      (h![v, BitVec.ofNat 32 i] : HList M.V [.vec n a, .int 32]) = some r)
    {k : M.V a → Expr L M.V γ o} {t : Free F γ' α}
    (hk : ExprCert spec h (k r) R t) :
    ExprCert spec h (.lit (.int 32) (BitVec.ofNat 32 i) fun j =>
      .builtin (.vecGet n) h![v, j] k) R t :=
  lit (builtin hb hk)

/-- A vector update at a natural number (`v.set 0 x`): the index as an `int 32`
literal, then `vecSet`. -/
theorem vecSetNat {a : L.Tp} {n i : Nat} {v : Vector (M.V a) n} {x : M.V a}
    {r : M.V (.vec n a)}
    (hb : Builtin.denote M (.vecSet (a := a) n)
      (h![v, BitVec.ofNat 32 i, x] : HList M.V [.vec n a, .int 32, a]) = some r)
    {k : M.V (.vec n a) → Expr L M.V γ o} {t : Free F γ' α}
    (hk : ExprCert spec h (k r) R t) :
    ExprCert spec h (.lit (.int 32) (BitVec.ofNat 32 i) fun j =>
      .builtin (.vecSet n) h![v, j, x] k) R t :=
  lit (builtin hb hk)

end ExprCert

/-! ## Programs -/

namespace ProgCert

variable {iT oT : L.DataTp} {σ : Type} {Rp : M.V iT.val → σ → Prop} {β : σ → Type}
  {eo : (y : σ) → β y → M.V oT.val} {t : (y : σ) → Free F γ' (β y)}

theorem main {body : M.V iT.val → Expr L M.V γ oT.val}
    (hb : ∀ i y, Rp i y → ExprCert spec h (body i) (fun v a => v = eo y a) (t y)) :
    ProgCert spec h (.main body) Rp eo t := by
  intro i y hiy
  rw [Program.denote'_go_main]
  exact (hb i y hiy).corr

/-- A non-recursive definition. Its body is certified at the current heap, for
any self-reference; the rest of the program is certified against every
reference that carries the resulting function certificate. -/
theorem define {δ : L.Ctx} {δ' : Γ'} {inp out : L.Tp} {αi : Type} {αo : αi → Type}
    {Ri : M.V inp → αi → Prop} {Ro : (y : αi) → M.V out → αo y → Prop}
    {body : M.V (.fn inp out) → M.V inp → Expr L M.V δ out}
    {src : (y : αi) → Free F δ' (αo y)}
    (hb : ∀ r x y, Ri x y → ExprCert spec h (body r x) (Ro y) (src y))
    {k : M.V (.fn inp out) → Program L γ iT oT M.V}
    (hk : ∀ h' r, h ≤ h' → FnCert (γ := δ) spec h' r Ri Ro src →
      ProgCert spec h' (k r) Rp eo t) :
    ProgCert spec h (.define body k) Rp eo t := by
  intro i y hiy
  rw [Program.denote'_go_define]
  have hle := Heap.le_alloc h fun f x => body f x
  exact hk _ _ hle ⟨_, Program.lookup_define .., fun x y hxy => (hb _ x y hxy).mono hle⟩ i y hiy

end ProgCert

/-- The public program certificate, from the empty heap, with the result
erased at its representation. -/
theorem ProgramCert.of_progCert {ℓ : Lift.{u, w} L M} {iT oT : L.DataTp}
    {α : M.V iT.val → Type} {r : (i : M.V iT.val) → ℓ.Rep oT (α i)}
    {p : ∀ {V}, Program L γ iT oT V} {t : (i : M.V iT.val) → Free ℓ.SrcOp γ (α i)}
    (hp : ProgCert ℓ.simSpec (Heap.empty L M) p Eq (fun i => ℓ.erase (r i)) t) :
    ProgramCert ℓ r p t := fun i => by
  rw [Program.denote_eq]
  exact hp i i rfl

/-- The public program certificate of an entry point whose result is a source
structure: the program computes `g` (its packing into a product) of the
source's result, which the AST type represents by itself. -/
theorem ProgramCert.of_progCert_map {ℓ : Lift.{u, w} L M} {iT oT : L.DataTp} {α : Type}
    {r : (i : M.V iT.val) → ℓ.Rep oT (M.V oT.val)} (hr : ∀ i v, ℓ.erase (r i) v = v)
    {g : α → M.V oT.val} {p : ∀ {V}, Program L γ iT oT V}
    {t : (i : M.V iT.val) → Free ℓ.SrcOp γ α}
    (hp : ProgCert ℓ.simSpec (Heap.empty L M) p Eq (fun _ => g) t) :
    ProgramCert ℓ r p (fun i => g <$> t i) := fun i => by
  rw [Program.denote_eq, show ℓ.erase (r i) = id from funext (hr i)]
  exact CompM.Corr.map (hp i i rfl)

/-- The public program certificate of an entry point whose argument is a source
structure: on every input that is the packing `Ri` of one. -/
theorem ProgramCertRel.of_progCert {ℓ : Lift.{u, w} L M} {iT oT : L.DataTp} {σ : Type}
    {Ri : M.V iT.val → σ → Prop} {α : σ → Type} {r : (y : σ) → ℓ.Rep oT (α y)}
    {p : ∀ {V}, Program L γ iT oT V} {t : (y : σ) → Free ℓ.SrcOp γ (α y)}
    (hp : ProgCert ℓ.simSpec (Heap.empty L M) p Ri (fun y => ℓ.erase (r y)) t) :
    ProgramCertRel ℓ Ri r p t := fun i y hiy => by
  rw [Program.denote_eq]
  exact hp i y hiy

/-- `ProgramCertRel.of_progCert` for an entry point that also returns a source structure. -/
theorem ProgramCertRel.of_progCert_map {ℓ : Lift.{u, w} L M} {iT oT : L.DataTp} {σ α : Type}
    {Ri : M.V iT.val → σ → Prop} {r : σ → ℓ.Rep oT (M.V oT.val)}
    (hr : ∀ y v, ℓ.erase (r y) v = v) {g : α → M.V oT.val} {p : ∀ {V}, Program L γ iT oT V}
    {t : σ → Free ℓ.SrcOp γ α}
    (hp : ProgCert ℓ.simSpec (Heap.empty L M) p Ri (fun _ => g) t) :
    ProgramCertRel ℓ Ri r p (fun y => g <$> t y) := fun i y hiy => by
  rw [Program.denote_eq, show ℓ.erase (r y) = id from funext (hr y)]
  exact CompM.Corr.map (hp i y hiy)

end Freigen.Ast
