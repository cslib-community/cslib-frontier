/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.NatarajanAgnostic
import CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound
import CslibFrontier.MachineLearning.PACLearning.NatarajanUpperBound
import CslibFrontierTests.NatarajanDimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Checks for binary agnostic/realizable PAC lower bounds and the multiclass fundamental theorem

Exercises `CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound` and
`CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound` as ordinary `module` clients:

* **Concrete binary and multiclass numerical bounds:** explicit positive integer sample lower bounds
  for realizable confidence (`5 ≤ m`), binary agnostic VC dimension on `Fin 32 → Bool` (`4 ≤ m`),
  3-class Natarajan-shattered agnostic dimension on `Fin 32 → Fin 3` (`4 ≤ m`), and two-sided
  realizable/agnostic bounds on `Fin 2 → Bool`.
* **Concrete 3-class two-sided Theorem 29.3 sandwiches (`orderedThresholds3` on `ℤ`):** matching
  numerical lower bounds (`3 ≤ m_real`, `6 ≤ m_agn`) and upper bounds (`natarajanSampleSize`,
  `natarajanAgnosticSampleSize`) with non-vacuous learnability witnesses.
* **6-way multiclass fundamental theorem (`tfae_hasFiniteNatarajanDim`):** positive witness
  (`orderedThresholds3`) and negative witness (`Set.univ : ConceptClass ℕ (Fin 3)`, shown not
  randomized PAC learnable).
-/

namespace CslibFrontierTests.MachineLearning.PACLearning.NatarajanLowerBound

open MeasureTheory
open scoped NNReal
open Cslib.MachineLearning.PACLearning
open CslibFrontierTests.NatarajanDimension

/-! ### Concrete binary numerical lower bounds -/

/-- Concrete binary realizable confidence lower bound: any `(1/8, 1/16)`-PAC learner for all
Boolean functions on `Fin 2` requires at least `5` samples (`log 8 / (1/2) = 6 log 2 > 4.15`). -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 2) Bool)
      (realizableDistributions Set.univ)) :
    5 ≤ m := by
  have h := realizable_log_lower_bound (x₀ := (0 : Fin 2)) (x₁ := (1 : Fin 2)) (by decide)
    (c₀ := fun _ => false) (c₁ := fun x => decide (x = 0))
    (Set.mem_univ _) (Set.mem_univ _) (by decide) (by decide)
    (by norm_num) subset_rfl hlearn
  have hlog8 : Real.log (1 / (2 * (1 / 16 : ℝ))) = 3 * Real.log 2 := by
    rw [show (1 / (2 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h1 : ((⟨1 / 8, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1) : ℝ) = 1 / 8 := by norm_num
  have h2 : ((⟨1 / 16, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ≥0) 1) : ℝ) = 1 / 16 := by norm_num
  rw [h1, h2, hlog8] at h
  have hsimp : 3 * Real.log 2 / (4 * (1 / 8 : ℝ)) = 6 * Real.log 2 := by ring
  have hcoe : (4 : ℝ) < m := by nlinarith [Real.log_two_gt_d9]
  exact_mod_cast hcoe

/-- Concrete 3-class (`|Y| = 3`) agnostic Natarajan-dimension lower bound: `Set.univ` on
`Fin 32 → Fin 3` Natarajan-shatters `Finset.univ` (witnessed by distinct labels `0` and `2`), so
every randomized agnostic `(1/8, 1/8)`-PAC learner requires at least `4` samples
(`(1/2)² · 32 / (128 · (1/8)²) = 4`). -/
example {m : ℕ}
    (hlearn : IsRPACLearnerFor.{0, 0, 0} m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 8, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 32) (Fin 3)) Set.univ) :
    4 ≤ m := by
  have hshat :
      NatarajanShatters (Set.univ : ConceptClass (Fin 32) (Fin 3))
        ↑(Finset.univ : Finset (Fin 32)) := by
    refine ⟨fun _ => 0, fun _ => 2, fun _ _ => (by decide : (0 : Fin 3) ≠ 2), fun B _ => ?_⟩
    classical
    refine ⟨fun x => if x ∈ B then 0 else 2, Set.mem_univ _,
      fun x hx => by simp [hx], fun x hx => by simp [hx.2]⟩
  have h := natarajan_agnostic_dim_lower_bound_randomized hshat (by norm_num) (by norm_num) hlearn
  have hcoe : (4 : ℝ) ≤ m := by
    simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, Nat.cast_ofNat] at h
    linarith
  exact_mod_cast hcoe

/-- Concrete binary agnostic VC-dimension lower bound: any agnostic `(1/8, 1/8)`-PAC learner for
all Boolean functions on `Fin 32` requires at least `4` samples (`(1/2)² · 32 / 2 = 4`). -/
example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 8, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 32) Bool) Set.univ) :
    4 ≤ m := by
  have hshat :
      SetShatters (Set.univ : ConceptClass (Fin 32) Bool) ↑(Finset.univ : Finset (Fin 32)) := by
    intro T _
    classical
    exact ⟨fun x => decide (x ∈ T), Set.mem_univ _, by ext x; simp⟩
  have h := agnostic_vc_lower_bound hshat (by norm_num) (by norm_num) hlearn
  have hcoe : (4 : ℝ) ≤ m := by
    simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, Nat.cast_ofNat] at h
    linarith
  exact_mod_cast hcoe

/-- Non-vacuous binary realizable and agnostic `sampleComplexity` lower bounds on
`Fin 2 → Bool` (`vcDim = 2`). -/
example :
    let e8 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
    let d16 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
    ((2 - 1 : ℝ) + 8 * Real.log (1 / (2 * (d16 : ℝ)))) / (64 * (e8 : ℝ)) ≤
      sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) e8 d16
        (realizableDistributions Set.univ) ∧
    ((2 : ℝ) + 64 * Real.log (1 / (4 * (d16 : ℝ)))) / (1024 * (e8 : ℝ) ^ 2) ≤
      sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass (Fin 2) Bool) e8 d16
        Set.univ := by
  intro e8 d16
  have hshat :
      SetShatters (Set.univ : ConceptClass (Fin 2) Bool) ↑(Finset.univ : Finset (Fin 2)) := by
    intro T _
    classical
    exact ⟨fun x => decide (x ∈ T), Set.mem_univ _, by ext x; simp⟩
  have hfin : HasFiniteVCDim (Set.univ : ConceptClass (Fin 2) Bool) :=
    ⟨2, by rintro _ ⟨W, rfl, _⟩; exact (Finset.card_le_univ W).trans (by simp)⟩
  have hvc : vcDim (Set.univ : ConceptClass (Fin 2) Bool) = 2 := by
    apply le_antisymm
    · refine csSup_le ⟨2, ⟨Finset.univ, by simp, hshat⟩⟩ ?_
      rintro _ ⟨W, rfl, _⟩
      exact (Finset.card_le_univ W).trans (by simp)
    · exact le_csSup hfin ⟨Finset.univ, by simp, hshat⟩
  refine ⟨?_, ?_⟩
  · have hlearn := (isPACLearnable_realizableDistributions_iff_hasFiniteVCDim.mpr hfin) e8 d16
    have hlb := sampleComplexity_realizable_ge_of_vcDim hfin (by rw [hvc])
      (by norm_num [e8]) (by norm_num [d16]) subset_rfl hlearn
    simpa [hvc] using hlb
  · have hlearn := (isPACLearnable_univ_iff_hasFiniteVCDim.mpr hfin) e8 d16
    have hlb := sampleComplexity_univ_ge_of_vcDim hfin (by rw [hvc]; norm_num)
      (by norm_num [e8]) (by norm_num [d16]) hlearn
    simpa [hvc] using hlb

/-! ### Concrete 3-class two-sided Theorem 29.3 sandwiches on `orderedThresholds3` (`ℤ → Fin 3`) -/

/-- Two-sided realizable and agnostic Theorem 29.3 sandwiches for `orderedThresholds3`
(`Ndim = 2`, `k = 3`) at `ε = 1/8, δ = 1/16`:
* realizable: `3 ≤ sampleComplexity ≤ ⌈natarajanSampleSize 2 3 (1/8) (1/16)⌉₊`,
* agnostic: `6 ≤ sampleComplexity ≤ ⌈natarajanAgnosticSampleSize 2 3 (1/16) (1/16)⌉₊`. -/
example :
    let e8 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
    let d16 : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
    (3 ≤ sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16
        (realizableDistributions orderedThresholds3) ∧
      sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16
          (realizableDistributions orderedThresholds3) ≤
        ⌈natarajanSampleSize 2 3 (1 / 8) (1 / 16)⌉₊) ∧
    (6 ≤ sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16 Set.univ ∧
      sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16 Set.univ ≤
        ⌈natarajanAgnosticSampleSize 2 3 (1 / 16) (1 / 16)⌉₊) := by
  intro e8 d16
  have hfin : HasFiniteNatarajanDim orderedThresholds3 := by
    rw [HasFiniteNatarajanDim, natarajanDim_orderedThresholds3]
    exact ENat.natCast_ne_top 2
  have hdim := untop_natarajanDim_eq hfin natarajanDim_orderedThresholds3
  have h1 : (e8 : ℝ) = 1 / 8 := by norm_num [e8]
  have h2 : (d16 : ℝ) = 1 / 16 := by norm_num [d16]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hlearn := (isPACLearnable_realizableDistributions_of_hasFiniteNatarajanDim hfin) e8 d16
    have hlb := sampleComplexity_realizable_ge_of_natarajanDim natarajanDim_orderedThresholds3
      (by norm_num) (by norm_num [e8]) (by norm_num [d16]) subset_rfl hlearn
    have hlog8 : Real.log (1 / (2 * (1 / 16 : ℝ))) = 3 * Real.log 2 := by
      rw [show (1 / (2 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [h1, h2, hlog8] at hlb
    have hsimp : (((2 : ℕ) : ℝ) - 1 + 8 * (3 * Real.log 2)) / (64 * (1 / 8 : ℝ)) =
        1 / 8 + 3 * Real.log 2 := by norm_num; ring
    have hcoe : (2 : ℝ) < sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16
        (realizableDistributions orderedThresholds3) := by
      nlinarith [Real.log_two_gt_d9]
    exact_mod_cast hcoe
  · simpa [hdim, Fintype.card_fin, e8, d16] using
      sampleComplexity_realizableDistributions_le_of_hasFiniteNatarajanDim hfin e8 d16
  · have hlearn := (isPACLearnable_univ_of_hasFiniteNatarajanDim hfin) e8 d16
    have hlb := sampleComplexity_univ_ge_of_natarajanDim natarajanDim_orderedThresholds3
      (by norm_num) (by norm_num [e8]) (by norm_num [d16]) hlearn
    have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
      rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h1, h2, hlog4] at hlb
    have hsimp : (((2 : ℕ) : ℝ) + 64 * (2 * Real.log 2)) / (1024 * (1 / 8 : ℝ) ^ 2) =
        1 / 8 + 8 * Real.log 2 := by norm_num; ring
    have hcoe : (5 : ℝ) < sampleComplexity IsPACLearnerFor orderedThresholds3 e8 d16 Set.univ := by
      nlinarith [Real.log_two_gt_d9]
    exact_mod_cast hcoe
  · have hq : ((e8.val : ℝ) / 2) = 1 / 16 := by norm_num [e8]
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    have h := sampleComplexity_univ_le_of_hasFiniteNatarajanDim hfin e8 d16
    rw [hdim, hcard, hq] at h
    simpa [d16] using h

/-! ### 6-way multiclass fundamental theorem (`tfae_hasFiniteNatarajanDim`): positive & negative -/

/-- Positive 6-way equivalence witness on `orderedThresholds3` (`ℤ → Fin 3`). -/
example : HasUniformConvergence orderedThresholds3 Set.univ ∧
    IsERMLearnable orderedThresholds3 Set.univ ∧
    IsPACLearnable orderedThresholds3 Set.univ ∧
    IsPACLearnable orderedThresholds3 (realizableDistributions orderedThresholds3) ∧
    IsERMLearnable orderedThresholds3 (realizableDistributions orderedThresholds3) := by
  have hfin : HasFiniteNatarajanDim orderedThresholds3 := by
    rw [HasFiniteNatarajanDim, natarajanDim_orderedThresholds3]
    exact ENat.natCast_ne_top 2
  have htfae := tfae_hasFiniteNatarajanDim (C := orderedThresholds3)
  exact ⟨(htfae.out 6 1).mp hfin, (htfae.out 6 2).mp hfin, (htfae.out 6 3).mp hfin,
    (htfae.out 6 4).mp hfin, (htfae.out 6 5).mp hfin⟩

/-- Negative 3-class witness: all functions `ℕ → Fin 3` have infinite Natarajan dimension and are
therefore not even randomized realizable PAC learnable. -/
example : ¬ IsRPACLearnable (Set.univ : ConceptClass ℕ (Fin 3))
    (realizableDistributions (Set.univ : ConceptClass ℕ (Fin 3))) := by
  rw [isRPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim, HasFiniteNatarajanDim]
  intro hfin
  obtain ⟨d, hd_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hshat : NatarajanShatters (Set.univ : ConceptClass ℕ (Fin 3)) ↑(Finset.range (d + 1)) := by
    refine ⟨fun _ => 0, fun _ => 1, fun _ _ => (by decide : (0 : Fin 3) ≠ 1), fun B _ => ?_⟩
    classical
    refine ⟨fun x => if x ∈ B then 0 else 1, Set.mem_univ _,
      fun x hx => by simp [hx], fun x hx => by simp [hx.2]⟩
  have hle := natarajanDim_le_iff.mp hd_eq.ge (Finset.range (d + 1)) hshat
  rw [Finset.card_range] at hle
  exact Nat.not_succ_le_self d (WithTop.coe_le_coe.mp hle)

end CslibFrontierTests.MachineLearning.PACLearning.NatarajanLowerBound
