-- upstream: local-only (tests)

module

import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
import CslibFrontier.Privacy.DifferentialPrivacy.Laplace
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Probability.AnytimeValid.EProcess
import CslibFrontier.Probability.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Cross-area stress test: Concentration & AnytimeValid e-processes → Differential Privacy. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Integration.ConcentrationToPrivacy

open Cslib MeasureTheory Cslib.Privacy Cslib.Probability Cslib.Probability.AnytimeValid
open scoped ENNReal unitInterval

theorem pairwiseClose_eProcess_reject_le {S Ω : Type*} {m : MeasurableSpace Ω}
    {P : S → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞} (hP : PairwiseClose P ε δ)
    {ℱ : Filtration ℕ m} {E : ℕ → Ω → ℝ≥0∞} {y : S} (hE : IsEProcess ℱ {P y} E)
    {α : ℝ} (hα : 0 < α) (x : S) :
    P x {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤
      ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal α + δ := by
  have hmeas : MeasurableSet {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion fun t =>
      measurableSet_le measurable_const (hE.adapted.measurable (i := t))
  exact (hP x y _ hmeas).trans
    (add_le_add (mul_le_mul_right (hE.measure_exists_ge_inv_le rfl hα) _) le_rfl)

theorem rr_advancedComposition_eProcess_reject_le {m : MeasurableSpace (List Bool)}
    [DiscreteMeasurableSpace (List Bool)] (k : ℕ) {δ' α : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hα : 0 < α) {ℱ : Filtration ℕ m} {E : ℕ → List Bool → ℝ≥0∞} (y : Bool)
    (hE : IsEProcess ℱ
      {(adaptiveComposition (fun _ b => ProbComp.eval (randomizedResponse b)) k y).toMeasure} E)
    (x : Bool) :
    (adaptiveComposition (fun _ b => ProbComp.eval (randomizedResponse b)) k x).toMeasure
        {ω | ∃ t : ℕ, (ENNReal.ofReal α)⁻¹ ≤ E t ω} ≤
      ENNReal.ofReal (Real.exp (Real.sqrt (2 * k * Real.log (1 / δ')) * Real.log 3 +
          k * Real.log 3 * Real.tanh (Real.log 3 / 2))) * ENNReal.ofReal α + ENNReal.ofReal δ' := by
  have hdp := DifferentiallyPrivate.advancedComposition_sqrt (Adj := fun _ _ : Bool => True)
    (fun _ _ _ => trivial) (Real.log_nonneg (by norm_num))
    (fun _ => differentiallyPrivate_randomizedResponse) k hδ' hδ'1
  simpa only [mul_zero, zero_add] using
    pairwiseClose_eProcess_reject_le (pairwiseClose_toMeasure_iff.mpr hdp) hE hα x

example :
    let p : I := ⟨3 / 4, by norm_num, by norm_num⟩
    let y : Fin 100 → Bool := fun _ => true
    let x : Fin 100 → Bool := Function.update y 0 false
    let S : Set (Fin 100 → Bool) :=
      {ω | 10 ≤ |((Finset.univ.filter fun t => ω t = true).card : ℝ) -
        100 * (randomizedResponseLaw p true true).toReal|}
    ((randomizedResponseSurveyLaw p x).toOuterMeasure S).toReal ≤ 6 * Real.exp (-2) ∧
      laplaceMeasure (1 : ℝ) (1 / (1 / 2)) {z | 1 / (1 / 2) * Real.log (1 / (1 / 10)) < |z - 1|} ≤
        ENNReal.ofReal (1 / 10) := by
  intro p y x S
  have hdp := differentiallyPrivate_randomizedResponseSurveyLaw (p := p) (by norm_num [p])
    (by norm_num [p]) 100 (hammingAdjacent_update y 0 false).symm S
  have hhoeff := PMF.iid_bool_count_far_le (N := 100) (by norm_num) (randomizedResponseLaw p true)
    (ε := 10) (by norm_num)
  have hy : randomizedResponseSurveyLaw p y =
      PMF.pi fun _ : Fin 100 => randomizedResponseLaw p true :=
    PMF.ext fun a => (randomizedResponseSurveyLaw_apply p y a).trans (PMF.pi_apply _ a).symm
  have hlog3 : Real.exp |Real.log ((p : ℝ) / (1 - p))| = 3 := by
    rw [show (p : ℝ) / (1 - p) = 3 by norm_num [p],
      abs_of_nonneg (Real.log_nonneg (by norm_num)), Real.exp_log (by norm_num)]
  refine ⟨?_, laplaceMeasure_accuracy 1 zero_le_one (by norm_num) (by norm_num)⟩
  rw [add_zero, hlog3, hy] at hdp
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.toOuterMeasure_ne_top _ _)) hdp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
  have hhoeff' : ((PMF.pi fun _ : Fin 100 => randomizedResponseLaw p true).toOuterMeasure S).toReal
      ≤ 2 * Real.exp (-2) := by
    simpa only [S, Nat.cast_ofNat, show (-2 * (10 : ℝ) ^ 2 / 100 : ℝ) = -2 by norm_num] using hhoeff
  linarith [hto, hhoeff']

example {ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ)} {E : ℕ → ℝ → ℝ≥0∞}
    (hE : IsEProcess ℱ {laplaceMeasure (0 : ℝ) (1 / (1 / 2))} E) :
    laplaceMeasure (1 : ℝ) (1 / (1 / 2)) {ω | ∃ t : ℕ, (ENNReal.ofReal (1 / 10))⁻¹ ≤ E t ω} ≤
      ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (1 / 10) := by
  have hsens : Sensitivity (fun _ _ : Bool => True) (fun b => if b then (1 : ℝ) else 0) 1 := by
    intro a b _
    cases a <;> cases b <;> norm_num
  simpa only [add_zero, ↓reduceIte] using pairwiseClose_eProcess_reject_le
    (pairwiseClose_laplaceMeasure hsens (by norm_num : (0 : ℝ) < 1 / 2)) (y := false) hE
    (by norm_num) true

end CslibFrontierTests.Integration.ConcentrationToPrivacy
