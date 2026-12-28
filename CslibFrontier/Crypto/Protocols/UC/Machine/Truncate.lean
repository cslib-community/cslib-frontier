/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Machine
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.ENNRealTsum

/-!
# Depth-Truncation Reductions for Closed UC Machines

Library infrastructure (no cited result): reduces distinguishing-advantage bounds and exact output
equality for two closed interactive machines against an arbitrary (possibly unbounded-depth)
Boolean-valued program to the same statement against every finite-depth query-bounded program. Each
program is truncated at depth `n` by returning `false` when the depth budget runs out; acceptance
probabilities increase monotonically to the untruncated acceptance probability by monotone
convergence of extended nonnegative real series.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.advantage_run_le_of_queryBounded`: lifts a uniform
  `Cslib.Crypto.Game.advantage` bound over all `Cslib.OracleComp.IsQueryBounded` Boolean programs
  to any Boolean program.
* `Cslib.Crypto.Protocols.UC.Machine.eval_run_eq_of_queryBounded`: lifts exact output-distribution
  equality over all `Cslib.OracleComp.IsQueryBounded` Boolean programs to any Boolean program.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

open Cslib.Crypto
open scoped ENNReal NNReal

private def truncFalse {ι : Type} {spec : OracleSpec ι} (n : ℕ) :
    OracleComp spec Bool → OracleComp spec Bool
  | .pure b => .pure b
  | .liftBind q k => match n with
    | 0 => .pure false
    | m + 1 => .liftBind q fun r => truncFalse m (k r)

private theorem isQueryBounded_truncFalse {ι : Type} {spec : OracleSpec ι} :
    ∀ (n : ℕ) (p : OracleComp spec Bool), OracleComp.IsQueryBounded (truncFalse n p) n
  | n, .pure b => by
    rw [truncFalse]
    exact .pure b n
  | 0, .liftBind _ _ => by
    rw [truncFalse]
    exact .pure false 0
  | n + 1, .liftBind q k =>
    .liftBind q (fun r => truncFalse n (k r)) n fun r => isQueryBounded_truncFalse n (k r)

private theorem truncFalse_runFrom_mono_iSup {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool) :
    ∀ s : M.State,
      (Monotone fun n => (closeEval (M.runFrom (truncFalse n p) s)).map Prod.fst true) ∧
        (⨆ n, (closeEval (M.runFrom (truncFalse n p) s)).map Prod.fst true) =
          (closeEval (M.runFrom p s)).map Prod.fst true := by
  induction p using OracleComp.induction with
  | pure b =>
    intro s
    have hp (n : ℕ) : truncFalse (spec := probOracleSpec E) n (pure b) = pure b := by
      unfold truncFalse
      rfl
    simp_rw [hp]
    exact ⟨fun _ _ _ => le_rfl, ciSup_const⟩
  | query_bind q k ih =>
    intro s
    have hstep (n : ℕ) :
        (closeEval (M.runFrom (truncFalse (n + 1)
          (PFunctor.FreeM.bind (OracleComp.query q) k)) s)).map Prod.fst true =
        ∑' x, closeEval (M.runFrom (OracleComp.query q) s) x *
          (closeEval (M.runFrom (truncFalse n (k x.1)) x.2)).map Prod.fst true := by
      change (closeEval (M.runFrom (OracleComp.query q >>=
        fun r => truncFalse n (k r)) s)).map Prod.fst true = _
      rw [runFrom_bind, closeEval_bind, PMF.map_bind, PMF.bind_apply]
    have hmono : Monotone fun n => (closeEval (M.runFrom (truncFalse n
        (PFunctor.FreeM.bind (OracleComp.query q) k)) s)).map Prod.fst true :=
      monotone_nat_of_le_succ fun
        | 0 => by
          change (closeEval (M.runFrom (pure false) s)).map Prod.fst true ≤ _
          simp
        | n + 1 => by
          rw [hstep n, hstep (n + 1)]
          exact tsum_le_tsum fun x =>
            mul_le_mul_of_nonneg_left ((ih x.1 x.2).1 (Nat.le_succ n)) zero_le
    refine ⟨hmono, ?_⟩
    rw [← hmono.iSup_nat_add 1]
    simp_rw [hstep]
    rw [← ENNReal.tsum_iSup_of_monotone (f := fun n (x : probOracleSpec E q × M.State) =>
        closeEval (M.runFrom (OracleComp.query q) s) x *
          (closeEval (M.runFrom (truncFalse n (k x.1)) x.2)).map Prod.fst true)
      fun x _ _ hmn => mul_le_mul_of_nonneg_left ((ih x.1 x.2).1 hmn) zero_le]
    change _ = (closeEval (M.runFrom (OracleComp.query q >>= k) s)).map Prod.fst true
    rw [runFrom_bind, closeEval_bind, PMF.map_bind, PMF.bind_apply]
    exact tsum_congr fun x => (ENNReal.mul_iSup _ _).symm.trans (congrArg _ (ih x.1 x.2).2)

private theorem truncFalse_eval_run_iSup {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool) :
    (⨆ n, (M.run (truncFalse n p)).eval true) = (M.run p).eval true := by
  simp_rw [eval_run_eq_bind_closeEval, PMF.bind_apply]
  rw [← ENNReal.tsum_iSup_of_monotone (f := fun n (s : M.State) =>
      M.init.eval s * (closeEval (M.runFrom (truncFalse n p) s)).map Prod.fst true)
    fun s _ _ hmn =>
      mul_le_mul_of_nonneg_left ((truncFalse_runFrom_mono_iSup M p s).1 hmn) zero_le]
  exact tsum_congr fun s =>
    (ENNReal.mul_iSup _ _).symm.trans (congrArg _ (truncFalse_runFrom_mono_iSup M p s).2)

/-- If two closed machines have distinguishing advantage at most `ε` on every query-bounded Boolean
program, then they have distinguishing advantage at most `ε` on every Boolean program `p`. -/
theorem advantage_run_le_of_queryBounded {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool) {ε : ℝ≥0}
    (h : ∀ (n : ℕ) (q : ProbOracleComp E Bool), OracleComp.IsQueryBounded q n →
      Game.advantage (M₁.run q).eval (M₂.run q).eval ≤ ε) :
    Game.advantage (M₁.run p).eval (M₂.run p).eval ≤ ε := by
  have hside (u v : Game) (fu fv : ℕ → Game)
      (hu : (⨆ n, fu n true) = u true) (hv : (⨆ n, fv n true) = v true)
      (huv : ∀ n, (fu n).succProbability - (fv n).succProbability ≤ ε) :
      u.succProbability - v.succProbability ≤ ε := by
    refine tsub_le_iff_left.mpr (ENNReal.coe_le_coe.mp ?_)
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (u.apply_ne_top true),
      ENNReal.coe_toNNReal (v.apply_ne_top true), ← hu]
    refine iSup_le fun n => ?_
    have hne : fu n true ≤ fv n true + (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal ((fu n).apply_ne_top true),
        ← ENNReal.coe_toNNReal ((fv n).apply_ne_top true), ← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.mpr (tsub_le_iff_left.mp (huv n))
    exact hne.trans (add_le_add_left (hv ▸ le_iSup (fun k => fv k true) n) _)
  have h₁ := truncFalse_eval_run_iSup M₁ p
  have h₂ := truncFalse_eval_run_iSup M₂ p
  have hn (n : ℕ) := h n (truncFalse n p) (isQueryBounded_truncFalse n p)
  rw [Game.advantage, NNReal.nnDist_eq]
  refine max_le (hside _ _ _ _ h₁ h₂ fun n => ?_) (hside _ _ _ _ h₂ h₁ fun n => ?_)
  · exact (le_max_left _ _).trans (by simpa only [Game.advantage, NNReal.nnDist_eq] using hn n)
  · exact (le_max_right _ _).trans (by simpa only [Game.advantage, NNReal.nnDist_eq] using hn n)

/-- If two closed machines produce the same output distribution on every query-bounded Boolean
program, then they produce the same output distribution on every Boolean program `p`. -/
theorem eval_run_eq_of_queryBounded {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (p : ProbOracleComp E Bool)
    (h : ∀ (n : ℕ) (q : ProbOracleComp E Bool), OracleComp.IsQueryBounded q n →
      (M₁.run q).eval = (M₂.run q).eval) :
    (M₁.run p).eval = (M₂.run p).eval :=
  Game.advantage_eq_zero_iff.mp <| nonpos_iff_eq_zero.mp <|
    advantage_run_le_of_queryBounded M₁ M₂ p fun n q hq => by
      rw [h n q hq, Game.advantage_self]

end Cslib.Crypto.Protocols.UC.Machine

end
