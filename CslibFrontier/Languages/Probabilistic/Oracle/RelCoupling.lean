/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Ring

/-!
# Relational good-until-bad coupling with per-query additive loss for `ProbOracleComp.runWith`

Provides `Cslib.ProbOracleComp.runWith_tsum_le_of_rel`, a combined relational good-until-bad and
per-query additive-loss expectation inequality relating two stateful oracle handlers `h₁` and `h₂`
executed on a cost-bounded `ProbOracleComp`.

## Main results

* `Cslib.ProbOracleComp.runWith_tsum_le_of_rel`: bounds the expected `[0, 1]`-valued score under
  `runWith h₁` by the expected score under `runWith h₂`, plus the probability of a monotone bad
  event `bad₂` in `h₂`, plus `k * δ` for any `k`-cost-bounded program.
-/

public section

namespace Cslib.ProbOracleComp

open Cslib.OracleComp
open scoped ENNReal

/-- Combined relational good-until-bad and per-query additive-loss expectation inequality for
`ProbOracleComp.runWith`. -/
theorem runWith_tsum_le_of_rel {Q α S₁ S₂ : Type} {R : Q → Type}
    (h₁ : (q : Q) → S₁ → PMF (R q × S₁)) (h₂ : (q : Q) → S₂ → PMF (R q × S₂))
    (Good : S₁ → S₂ → Prop) (bad₂ : S₂ → Prop) (cost : Q → ℕ) (δ : ℝ≥0∞)
    (hmono : ∀ q s₂ r s₂', bad₂ s₂ → (r, s₂') ∈ (h₂ q s₂).support → bad₂ s₂')
    (hstep : ∀ q s₁ s₂, Good s₁ s₂ → ¬ bad₂ s₂ →
      (∀ r s₂', (r, s₂') ∈ (h₂ q s₂).support → bad₂ s₂') ∨
      ∀ (G₁ : R q × S₁ → ℝ≥0∞) (G₂ : R q × S₂ → ℝ≥0∞), (∀ x, G₁ x ≤ 1) →
        (∀ r s₁' s₂', Good s₁' s₂' → G₁ (r, s₁') ≤ G₂ (r, s₂')) →
        (∑' x, h₁ q s₁ x * G₁ x) ≤ (∑' y, h₂ q s₂ y * G₂ y) + cost q * δ)
    {prog : ProbOracleComp R α} {k : ℕ}
    (hk : IsCostBounded (Sum.elim (fun _ => 0) cost) prog k)
    {s₁ : S₁} {s₂ : S₂} (hG : Good s₁ s₂)
    (F₁ : α × S₁ → ℝ≥0∞) (F₂ : α × S₂ → ℝ≥0∞)
    (hF₁ : ∀ x, F₁ x ≤ 1) (hFG : ∀ a s₁' s₂', Good s₁' s₂' → F₁ (a, s₁') ≤ F₂ (a, s₂')) :
    (∑' x, ProbOracleComp.runWith h₁ prog s₁ x * F₁ x) ≤
      (∑' y, ProbOracleComp.runWith h₂ prog s₂ y * F₂ y) +
      (ProbOracleComp.runWith h₂ prog s₂).toOuterMeasure {y | bad₂ y.2} + k * δ := by
  have hle1 : ∀ μ : PMF (α × S₁), (∑' x, μ x * F₁ x) ≤ 1 :=
    fun μ => Cslib.Probability.PMF.tsum_mul_le_of_forall_le μ hF₁
  have hbad_one : ∀ (p : ProbOracleComp R α) s, bad₂ s →
      (ProbOracleComp.runWith h₂ p s).toOuterMeasure {y | bad₂ y.2} = 1 := fun p s hs => by
    have hinv := ProbOracleComp.runWith_invariant h₂ bad₂
      (fun q st hst a st' => hmono q st a st' hst) p s hs
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    exact Cslib.Probability.PMF.tsum_mul_eq_const_of_support _ fun y hy =>
      Set.indicator_of_mem (show y ∈ {y | bad₂ y.2} from hinv y.1 y.2 hy) _
  induction hk generalizing s₁ s₂ with
  | pure a k =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    exact ((hFG a s₁ s₂ hG).trans le_self_add).trans le_self_add
  | liftBind op cont a _ ih =>
    rcases op with m | q
    · simp only [Sum.elim_inl, Nat.add_zero]
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.toOuterMeasure_bind_apply,
        Cslib.Probability.PMF.tsum_bind_mul, Cslib.Probability.PMF.tsum_bind_mul]
      refine (tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i hG) zero_le).trans_eq ?_
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · by_cases hb : bad₂ s₂
      · exact (hle1 _).trans_eq (hbad_one _ s₂ hb).symm |>.trans (le_add_self.trans le_self_add)
      · simp only [Sum.elim_inr]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
          show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, PMF.toOuterMeasure_bind_apply]
        rcases hstep q s₁ s₂ hG hb with hall | hrel
        · have h1 := Cslib.Probability.PMF.tsum_mul_eq_const_of_support (h₂ q s₂)
            (f := fun y => (ProbOracleComp.runWith h₂ (cont y.1) y.2).toOuterMeasure {z | bad₂ z.2})
            fun y hy => hbad_one (cont y.1) y.2 (hall y.1 y.2 hy)
          exact (hle1 _).trans_eq h1.symm |>.trans (le_add_self.trans le_self_add)
        · rw [Cslib.Probability.PMF.tsum_bind_mul]
          refine (hrel (fun x => ∑' z, ProbOracleComp.runWith h₁ (cont x.1) x.2 z * F₁ z)
            (fun y => (∑' z, ProbOracleComp.runWith h₂ (cont y.1) y.2 z * F₂ z) +
              (ProbOracleComp.runWith h₂ (cont y.1) y.2).toOuterMeasure {z | bad₂ z.2} + a * δ)
            (fun _ => hle1 _) fun r _ _ hG' => ih r hG').trans_eq ?_
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            ← Cslib.Probability.PMF.tsum_bind_mul, Nat.cast_add]
          ring

end Cslib.ProbOracleComp
