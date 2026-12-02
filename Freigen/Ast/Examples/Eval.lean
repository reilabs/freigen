import Freigen.Ast.Eval
import Freigen.Ast.Examples.Basic

/-!
Unfolding sample programs into silent steps, operations and binds, using the
evaluator equations only.
-/

namespace Freigen.Ast.Examples

open CompM (tick)

/-- A helper defined once and called twice, on inputs where its additions do
not overflow (which mavros' `UAdd` would reject). -/
example (x : BitVec 32) (h1 : x.toNat + x.toNat < 2 ^ 32)
    (h2 : (x + x).toNat + (x + x).toNat < 2 ^ 32) :
    (doubleTwice (V := model.V)).denote x =
      tick >>= fun _ => tick >>= fun _ => tick >>= fun _ =>
      tick >>= fun _ => tick >>= fun _ => tick >>= fun _ =>
      tick >>= fun _ => pure (x + x + (x + x)) := by
  simp only [Program.denote_eq, doubleTwice, Program.denote'_go_define,
    Program.denote'_go_main, Expr.denote_app_eq, Program.lookup_define,
    Expr.denote_builtin_eq, Builtin.denote, IntSemantics.eval_uAdd_of_lt h1,
    IntSemantics.eval_uAdd_of_lt h2, Except.toOption, Expr.denote_ret, bind_assoc,
    pure_bind, map_bind, map_pure]

/-- An effect with a block: the block is an independent evaluation, which
fails where the square overflows. -/
example (x : BitVec 32) :
    (hintSquare (V := model.V)).denote x =
      CompM.op (E := EvalEff language model) (γ := Scope.main)
          (.inr (.inr (Sigma.mk (MainOp.hint : language.Op Scope.main) x)))
          (fun _ (y : BitVec 32) =>
            match (IntSemantics.eval .uMul y y).toOption with
            | some r => tick >>= fun _ => tick >>= fun _ => pure r
            | none => CompM.fail) >>=
        fun r => tick >>= fun _ => pure r := by
  simp only [Program.denote_eq, hintSquare, Program.denote'_go_main, hint,
    Expr.denote_op, Expr.denote_ret, map_bind, map_pure]
  congr 2
  funext t y
  cases t
  dsimp only
  -- The block lives in a context only reducible through `language`, which `rw`
  -- does not see through.
  erw [Expr.denote_builtin_eq]
  simp only [Builtin.denote]
  cases (IntSemantics.eval .uMul y y).toOption with
  | some r =>
    dsimp only
    erw [Expr.denote_ret]
    simp only [map_bind, map_pure]
  | none =>
    dsimp only
    simp only [← bind_pure_comp, CompM.fail_bind]

end Freigen.Ast.Examples
