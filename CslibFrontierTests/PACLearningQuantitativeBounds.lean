/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import Cslib.MachineLearning.PACLearning.Defs
import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound

/-! Checks for the quantitative PAC and agnostic lower bounds and the two-sided quantitative
Fundamental Theorem (`CslibFrontier/MachineLearning/PACLearning/AgnosticLowerBound.lean`):

* Concrete instantiations of `realizable_lower_bound_of_isRPACLearnerFor`,
  `agnostic_lower_bound_of_isRPACLearnerFor`, `uniformConvergence_lower_bound`,
  `fundamental_theorem_quantitative_uniformConvergence`,
  `fundamental_theorem_quantitative_realizable`, `fundamental_theorem_quantitative_agnostic`, and
  `fundamental_theorem_quantitative` on `Fin 2` and `Fin 6`, with explicit failing sample sizes
  (`m = 0` and `m = 1`).
* Boundary and sharpness witnesses:
  * A `vcDim = 1` agree/disagree class `{fun _ => false, fun x => decide (x = true)}` on `Bool`
    satisfies `realizable_log_lower_bound_of_agree_disagree`.
  * A 1-point domain `Unit` (`vcDim = 1`, no agree/disagree pair) is realizably learnable with
    `m = 1` sample for every `(ε, δ)` — showing `2 ≤ vcDim` is necessary for the realizable
    `Ω(log (1 / δ) / ε)` lower bound — whereas `agnostic_log_lower_bound_of_isRPACLearnerFor`
    still applies and forbids `m = 0` at `ε = 1 / 8`, `δ = 1 / 16`. -/

namespace CslibFrontierTests.PACLearningQuantitativeBounds

open Cslib.MachineLearning.PACLearning MeasureTheory
open scoped NNReal ENNReal

public section

/-- Accuracy parameter `1 / 8` in `Set.Ioo (0 : ℝ≥0) 1`. -/
noncomputable def eighth : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩

/-- Confidence parameter `1 / 16` in `Set.Ioo (0 : ℝ≥0) 1`. -/
noncomputable def sixteenth : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩

private theorem eighth_le : ((eighth : ℝ≥0) : ℝ) ≤ 1 / 8 := by norm_num [eighth]

private theorem sixteenth_le : ((sixteenth : ℝ≥0) : ℝ) ≤ 1 / 8 := by norm_num [sixteenth]

private theorem sixteenth_le_sixteenth : ((sixteenth : ℝ≥0) : ℝ) ≤ 1 / 16 := by
  norm_num [sixteenth]

private theorem sixteenth_lt_fourteenth : ((sixteenth : ℝ≥0) : ℝ) < 1 / 14 := by
  norm_num [sixteenth]

private theorem sixteenth_lt_sixth : ((sixteenth : ℝ≥0) : ℝ) < 1 / 6 := by
  norm_num [sixteenth]

private theorem hasFiniteVCDim_univ_fin (n : ℕ) :
    HasFiniteVCDim (Set.univ : ConceptClass (Fin n) Bool) :=
  hasFiniteVCDim_iff.2 ⟨n, fun W _ => W.card_le_univ.trans_eq (Fintype.card_fin n)⟩

private theorem setShatters_univ_finset {α : Type*} (W : Finset α) :
    SetShatters (Set.univ : ConceptClass α Bool) ↑W := by
  classical
  intro t ht
  refine ⟨fun x => decide (x ∈ t), Set.mem_univ _, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
    and_iff_left_iff_imp]
  exact fun hx => ht hx

private theorem ge_vcDim_univ_fin (n : ℕ) :
    n ≤ vcDim (Set.univ : ConceptClass (Fin n) Bool) := by
  have hsh := setShatters_univ_finset (Finset.univ : Finset (Fin n))
  simpa [Fintype.card_fin] using hsh.card_le_vcDim (hasFiniteVCDim_univ_fin n)

/-! ### Concrete theorem instantiations on `Fin 2` and `Fin 6` -/

example :
    ((vcDim (Set.univ : ConceptClass (Fin 2) Bool) : ℝ) +
      16 * Real.log (1 / (2 * (sixteenth : ℝ)))) / (128 * (eighth : ℝ)) ≤
      (rsampleComplexity (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth
        (realizableDistributions Set.univ) : ℝ) ∧
    rsampleComplexity (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth
        (realizableDistributions Set.univ) ≤
      sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth
        (realizableDistributions Set.univ) ∧
    sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth
        (realizableDistributions Set.univ) ≤
      min ⌈vcSampleSize (vcDim (Set.univ : ConceptClass (Fin 2) Bool)) eighth.val sixteenth.val⌉₊
        ⌈(vcDim (Set.univ : ConceptClass (Fin 2) Bool) : ℝ≥0) /
          (eighth.val * sixteenth.val)⌉₊ :=
  fundamental_theorem_quantitative_realizable (hasFiniteVCDim_univ_fin 2)
    (ge_vcDim_univ_fin 2) eighth_le sixteenth_lt_fourteenth

example :
    ((vcDim (Set.univ : ConceptClass (Fin 2) Bool) : ℝ) +
      8 * Real.log (1 / (4 * (sixteenth : ℝ)))) / (1408 * (eighth : ℝ) ^ 2) ≤
      (rsampleComplexity (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth Set.univ : ℝ) ∧
    rsampleComplexity (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth Set.univ ≤
      sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth
        Set.univ ∧
    sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) eighth sixteenth
        Set.univ ≤
      ⌈chainingSampleSize (vcDim (Set.univ : ConceptClass (Fin 2) Bool))
        ((eighth.val : ℝ) / 2) sixteenth.val⌉₊ :=
  fundamental_theorem_quantitative_agnostic (hasFiniteVCDim_univ_fin 2)
    (le_trans (by decide) (ge_vcDim_univ_fin 2)) eighth_le sixteenth_lt_sixth

example :
    ((vcDim (Set.univ : ConceptClass (Fin 2) Bool) : ℝ) +
      8 * Real.log (1 / (4 * (sixteenth : ℝ)))) / (5632 * (sixteenth : ℝ) ^ 2) ≤
      ((sInf ({m : ℕ | ∀ (D : Measure (Fin 2 × Bool)) [IsProbabilityMeasure D],
        Measure.pi (fun _ : Fin m => D)
          {S | ¬ IsRepresentative D (Set.univ : ConceptClass (Fin 2) Bool)
            (sixteenth : ℝ) S} ≤ (sixteenth : ℝ≥0∞)} : Set ℕ) : ℕ) : ℝ) ∧
    sInf ({m : ℕ | ∀ (D : Measure (Fin 2 × Bool)) [IsProbabilityMeasure D],
        Measure.pi (fun _ : Fin m => D)
          {S | ¬ IsRepresentative D (Set.univ : ConceptClass (Fin 2) Bool)
            (sixteenth : ℝ) S} ≤ (sixteenth : ℝ≥0∞)} : Set ℕ) ≤
      ⌈chainingSampleSize (vcDim (Set.univ : ConceptClass (Fin 2) Bool))
        sixteenth.val sixteenth.val⌉₊ :=
  fundamental_theorem_quantitative_uniformConvergence (hasFiniteVCDim_univ_fin 2)
    (le_trans (by decide) (ge_vcDim_univ_fin 2)) sixteenth_le_sixteenth sixteenth_lt_sixth

example :
    ((vcDim (Set.univ : ConceptClass (Fin 2) Bool) : ℝ) +
      16 * Real.log (1 / (2 * (sixteenth : ℝ)))) / (128 * (sixteenth : ℝ)) ≤
      (sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) sixteenth sixteenth
        (realizableDistributions Set.univ) : ℝ) := by
  have h := fundamental_theorem_quantitative (hasFiniteVCDim_univ_fin 2)
    (ge_vcDim_univ_fin 2) sixteenth_le_sixteenth sixteenth_lt_fourteenth
  exact h.2.2.1.trans (Nat.cast_le.2 h.2.2.2.1)

/-- Zero examples cannot achieve `(1/16, 1/16)`-uniform convergence for all Boolean functions on
`Fin 2`. -/
example : ¬ ∀ (D : Measure (Fin 2 × Bool)) [IsProbabilityMeasure D],
    Measure.pi (fun _ : Fin 0 => D)
      {S | ¬ IsRepresentative D (Set.univ : ConceptClass (Fin 2) Bool)
        (sixteenth : ℝ) S} ≤ (sixteenth : ℝ≥0∞) := by
  intro h
  have hlb := uniformConvergence_lower_bound (hasFiniteVCDim_univ_fin 2)
    (le_trans (by decide) (ge_vcDim_univ_fin 2)) sixteenth_le_sixteenth sixteenth_lt_sixth h
  have hvc : (2 : ℝ) ≤ vcDim (Set.univ : ConceptClass (Fin 2) Bool) :=
    Nat.cast_le.2 (ge_vcDim_univ_fin 2)
  norm_num [sixteenth] at hlb
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

/-- Zero examples cannot realizably `(1/8, 1/16)`-PAC learn all Boolean functions on `Fin 2`. -/
example : ¬ IsRPACLearnerFor.{_, _, 0} 0 eighth sixteenth (Set.univ : ConceptClass (Fin 2) Bool)
    (realizableDistributions Set.univ) := by
  intro h
  have hlb := realizable_lower_bound_of_isRPACLearnerFor (hasFiniteVCDim_univ_fin 2)
    (ge_vcDim_univ_fin 2) eighth_le sixteenth_lt_fourteenth subset_rfl h
  have hvc : (2 : ℝ) ≤ vcDim (Set.univ : ConceptClass (Fin 2) Bool) :=
    Nat.cast_le.2 (ge_vcDim_univ_fin 2)
  have hlog : 0 < Real.log (1 / (2 * (sixteenth : ℝ))) := by
    apply Real.log_pos
    norm_num [sixteenth]
  have he : (0 : ℝ) < (eighth : ℝ) := by norm_num [eighth]
  have hpos : (0 : ℝ) < ((vcDim (Set.univ : ConceptClass (Fin 2) Bool) : ℝ) +
      16 * Real.log (1 / (2 * (sixteenth : ℝ)))) / (128 * (eighth : ℝ)) := by
    positivity
  rw [Nat.cast_zero] at hlb
  linarith

/-- One example cannot agnostically `(1/16, 1/16)`-PAC learn all Boolean functions on `Fin 6`,
since `6 / (1408 * (1/16)^2) = 12 / 11 > 1`. -/
example : ¬ IsRPACLearnerFor.{_, _, 0} 1 sixteenth sixteenth (Set.univ : ConceptClass (Fin 6) Bool)
    Set.univ := by
  intro h
  have hlb := agnostic_lower_bound_of_isRPACLearnerFor (hasFiniteVCDim_univ_fin 6)
    (le_trans (by decide) (ge_vcDim_univ_fin 6)) sixteenth_le sixteenth_lt_sixth h
  have hvc : (6 : ℝ) ≤ vcDim (Set.univ : ConceptClass (Fin 6) Bool) :=
    Nat.cast_le.2 (ge_vcDim_univ_fin 6)
  norm_num [sixteenth] at hlb
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

/-! ### Boundary check: `vcDim = 1` with vs. without an agree/disagree pair -/

/-- A class of VC dimension 1 on `Bool` whose two concepts agree on `false` and disagree on
`true`. -/
private def agreeDisagreePair : ConceptClass Bool Bool :=
  {fun _ => false, fun x => decide (x = true)}

example : ¬ IsRPACLearnerFor.{_, _, 0} 0 eighth sixteenth agreeDisagreePair
    (realizableDistributions agreeDisagreePair) := by
  intro h
  have hlb := realizable_log_lower_bound_of_agree_disagree
    (c₀ := fun _ => false) (c₁ := fun x => decide (x = true))
    (x₀ := false) (x₁ := true)
    (by simp [agreeDisagreePair]) (by simp [agreeDisagreePair])
    rfl (by decide) (eighth_le.trans (by norm_num)) subset_rfl h
  norm_num [sixteenth, eighth] at hlb
  have hlog : 0 < Real.log 8 := Real.log_pos (by norm_num)
  linarith

/-- On a 1-point domain `Unit`, `Set.univ` has VC dimension 1 yet has no agree/disagree pair;
every `(ε, δ)` is realizably learnable from `m = 1` sample by copying the observed label. -/
example (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    IsPACLearnerFor 1 ε δ (Set.univ : ConceptClass Unit Bool)
      (realizableDistributions Set.univ) := by
  refine ⟨fun S _ => (S 0).2, fun D _ hD => ?_⟩
  rcases hD with ⟨c, -, hc⟩
  have hsub : {S : LabeledSample Unit Bool 1 |
      optimalError D Set.univ + (ε.val : ℝ≥0∞) < error D (fun _ => (S 0).2)} ⊆
      {S : LabeledSample Unit Bool 1 | (S 0).2 ≠ c ()} := by
    intro S hS hEq
    change optimalError D Set.univ + (ε.val : ℝ≥0∞) < error D (fun _ => (S 0).2) at hS
    have herror : error D (fun _ => (S 0).2) = 0 := by
      rw [show (fun _ : Unit => (S 0).2) = c by funext x; rw [Subsingleton.elim x (), hEq], hc]
    rw [herror] at hS
    exact not_lt_zero hS
  have hsing : {p : Unit × Bool | c p.1 ≠ p.2} = {((), !(c ()))} := by
    ext ⟨x, b⟩
    cases x
    cases b <;> cases h : c () <;> simp [h]
  have hpre : {S : LabeledSample Unit Bool 1 | (S 0).2 ≠ c ()} =
      (fun S : LabeledSample Unit Bool 1 => S 0) ⁻¹' {((), !(c ()))} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rcases S 0 with ⟨⟨⟩, b⟩
    simp only [Prod.mk.injEq, true_and]
    cases b <;> cases c () <;> decide
  have hpi : (Measure.pi fun _ : Fin 1 => D)
      {S : LabeledSample Unit Bool 1 | (S 0).2 ≠ c ()} = 0 := by
    rw [hpre, (measurePreserving_eval (fun _ : Fin 1 => D) 0).measure_preimage
      (MeasurableSet.singleton _).nullMeasurableSet, ← hsing]
    simpa [error] using hc
  have hzero : (Measure.pi fun _ : Fin 1 => D)
      {S : LabeledSample Unit Bool 1 |
        optimalError D Set.univ + (ε.val : ℝ≥0∞) < error D (fun _ => (S 0).2)} = 0 :=
    measure_mono_null hsub hpi
  change (Measure.pi fun _ : Fin 1 => D)
      {S : LabeledSample Unit Bool 1 |
        optimalError D Set.univ + (ε.val : ℝ≥0∞) < error D (fun _ => (S 0).2)} ≤ ↑δ
  rw [hzero]
  positivity

/-- By contrast, the agnostic `Ω(log (1 / δ) / ε²)` lower bound holds already for `evcDim ≥ 1`,
forbidding `m = 0` on `Unit`. -/
example : ¬ IsRPACLearnerFor.{_, _, 0} 0 eighth sixteenth (Set.univ : ConceptClass Unit Bool)
    Set.univ := by
  intro h
  have hevc : (1 : ℕ∞) ≤ evcDim (Set.univ : ConceptClass Unit Bool) := by
    have hsh := setShatters_univ_finset (Finset.univ : Finset Unit)
    simpa using hsh.card_le_evcDim
  have hlb := agnostic_log_lower_bound_of_isRPACLearnerFor hevc eighth_le h
  norm_num [sixteenth, eighth] at hlb
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  linarith

end

end CslibFrontierTests.PACLearningQuantitativeBounds
