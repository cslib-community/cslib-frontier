/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.ConfidenceCircuit
public import CslibFrontier.MachineLearning.UniformLearning.Basic
import CslibFrontier.MachineLearning.UniformLearning.BestOf
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Independent hypotheses on equal slices of the cube

A different independent draw of the same learner supplies each prefix.
Slice errors need not be identically distributed, but their mean expectations
average to the expected uniform error. For fewer inputs than prefixes,
a consistent table suffices by a union bound over all Boolean functions.

## Main results

* `amplifier_failure_le` gives both bounds for the concrete circuit.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Circuits BitString Finset PACLearning Cslib.Probability QueryLearner MeasureTheory
open scoped BigOperators

variable {n d u : ℕ} {ε δ : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

private def splitCube (hd : d ≤ n) :
    BitString n ≃ Fin (2 ^ d) × BitString (n - d) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hd).symm) (Equiv.refl Bool)).trans
    ((Fin.appendEquiv d (n - d)).symm.trans (Equiv.prodCongr (equivFin d) (Equiv.refl _)))

private noncomputable def slice (hd : d ≤ n) (f h : BooleanFunction n) (j : Fin (2 ^ d)) :=
  uniformError (fun x => f ((splitCube hd).symm (j, x)))
    (fun x => h ((splitCube hd).symm (j, x)))

private theorem sum_slice (hd : d ≤ n) (f h : BooleanFunction n) :
    ∑ j, slice hd f h j = (2 : ℝ) ^ d * uniformError f h := by
  have he : uniformError f h = 𝔼 j, slice hd f h j := by
    simp only [slice, uniformError_eq_expect]
    rw [← Fintype.expect_prod_type (fun z : Fin (2 ^ d) × BitString (n - d) =>
      if f ((splitCube hd).symm z) ≠ h ((splitCube hd).symm z) then (1 : ℝ) else 0)]
    exact Fintype.expect_equiv (splitCube hd) _ _ fun x => by simp
  rw [he, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity)]

private theorem slice_mux (hd : d ≤ n) (f : BooleanFunction n)
    (C : Fin (2 ^ d) → Circuit Boolean.signature n 1) (j : Fin (2 ^ d)) :
    slice hd f (fun y => (mux hd C).eval Boolean.interpretation y 0) j =
      slice hd f (fun y => (C j).eval Boolean.interpretation y 0) j := by
  unfold slice
  congr 1
  funext x
  dsimp only
  rw [eval_mux]
  have hj : equivFin d (((splitCube hd).symm (j, x)) ∘ Fin.castLE hd) = j :=
    congrArg Prod.fst ((splitCube hd).apply_symm_apply (j, x))
  rw [hj]

omit [Nonempty Ω] in
private theorem mux_failure (hd : d ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hlog : Real.log (2 / δ) ≤ 2 * 2 ^ d * (ε / 8) ^ 2)
    (f : BooleanFunction n) (C : Ω → Circuit Boolean.signature n 1)
    (μ : PMF Ω) (hmean : ∑ s, (μ s).toReal * uniformError f
      (fun y => (C s).eval Boolean.interpretation y 0) ≤ 7 * ε / 8) :
    ((PMF.pi fun _ : Fin (2 ^ d) => μ).toOuterMeasure
      {s | ε < uniformError f fun y =>
        (mux hd (C ∘ s)).eval Boolean.interpretation y 0}).toReal ≤ δ := by
  let score := fun (j : Fin (2 ^ d)) s =>
    slice hd f (fun y => (C s).eval Boolean.interpretation y 0) j
  have hm : ∑ j, ∑ s, (μ s).toReal * score j s ≤ 2 ^ d * (7 * ε / 8) := by
    rw [sum_comm]
    simp only [score, ← mul_sum, sum_slice]
    simp_rw [mul_left_comm (μ _).toReal ((2 : ℝ) ^ d)]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hmean (by positivity)
  have hp := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin (2 ^ d) => μ) score
    (fun _ _ _ => ⟨uniformError_nonneg _ _, uniformError_le_one _ _⟩)
    (by positivity : 0 ≤ ε / 8)
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hp
  refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (measure_mono ?_)).trans
    (hp.trans ?_)
  · intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have hh := mul_le_mul_of_nonneg_left hs.le (by positivity : (0 : ℝ) ≤ 2 ^ d)
    rw [← sum_slice hd] at hh
    simp only [slice_mux, Function.comp_apply] at hh
    unfold score at *
    linarith
  · rw [neg_mul, neg_mul]
    exact (Real.exp_neg_le_div_of_log two_pos hδ hlog).trans (by linarith)

private theorem table_failure (hε : 0 < ε) (hδ : 0 < δ)
    (hlog : Real.log (2 / δ) + 2 ^ n ≤ 2 * u * ε ^ 2) (f : BooleanFunction n) :
    ((PMF.uniformOfFintype (Fin u → BitString n)).toOuterMeasure
      {x | ε < uniformError f fun y =>
        (table fun i => (x i, f (x i))).eval Boolean.interpretation y 0}).toReal ≤ δ := by
  let E (h : BooleanFunction n) : Set (Fin u → BitString n) :=
    {x | (u : ℝ) * ε ≤ |(agreeCount f h x : ℝ) - u * (1 - uniformError f h)|}
  have hsub : {x : Fin u → BitString n | ε < uniformError f fun y =>
      (table fun i => (x i, f (x i))).eval Boolean.interpretation y 0} ⊆ ⋃ h, E h := by
    intro x hx
    let h := fun y => (table fun i => (x i, f (x i))).eval Boolean.interpretation y 0
    have hh : agreeCount f h x = u := by simp [agreeCount_eq_card, h, eval_table]
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    simp only [E, Set.mem_ofPred_eq, hh]
    apply le_trans _ (le_abs_self _)
    change ε < uniformError f h at hx
    nlinarith
  have hp := (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    (sum_le_sum fun h _ => toOuterMeasure_agreeCount_dev_le f h hε.le (t := u)))
  ennreal_to_real at hp
  have hc : Fintype.card (BooleanFunction n) = 2 ^ (2 ^ n) := by
    simp [BooleanFunction]
  simp only [sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hp
  refine hp.trans ?_
  rw [← mul_assoc, show -2 * (u : ℝ) * ε ^ 2 = -(2 * ε ^ 2 * u) by ring]
  apply Real.mul_exp_neg_le_of_log le_rfl (by positivity) (by positivity) hδ
  rw [div_le_iff₀ (by positivity), mul_div_assoc, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
    (by positivity : (0 : ℝ) ≤ 2 ^ n)]

/-- With independent draws per prefix and an independent table, the concrete
circuit fails with probability at most δ in either dimension regime. -/
theorem amplifier_failure_le (hε : 0 < ε) (hδ : 0 < δ)
    (hlog : Real.log (2 / δ) ≤ 2 * 2 ^ d * (ε / 8) ^ 2)
    (hu : Real.log (2 / δ) + 2 ^ d ≤ 2 * u * ε ^ 2)
    (f : BooleanFunction n) (C : Ω → Circuit Boolean.signature n 1)
    (hmean : ∑ s, ((PMF.uniformOfFintype Ω) s).toReal * uniformError f
      (fun y => (C s).eval Boolean.interpretation y 0) ≤ 7 * ε / 8) :
    ((PMF.uniformOfFintype ((Fin (2 ^ d) → Ω) × (Fin u → BitString n))).toOuterMeasure
      {s | ε < uniformError f fun y =>
        (amplifier (C ∘ s.1) fun i => (s.2 i, f (s.2 i))).eval Boolean.interpretation y 0}).toReal
      ≤ δ := by
  by_cases hd : d ≤ n
  · have h := mux_failure hd hε hδ hlog f C _ hmean
    rw [PMF.pi_uniformOfFintype, ← PMF.uniformOfFintype_prod_map_fst
      (β := Fin u → BitString n), PMF.toOuterMeasure_map_apply] at h
    simp only [amplifier, dite_eq_left hd]
    exact h
  · have hn : (2 : ℝ) ^ n ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (le_of_not_ge hd)
    have h := table_failure hε hδ ((add_le_add_right hn _).trans hu) f
    rw [← PMF.uniformOfFintype_prod_map_snd (α := Fin (2 ^ d) → Ω),
      PMF.toOuterMeasure_map_apply] at h
    simp only [amplifier, dite_eq_right hd]
    exact h

end Cslib.MachineLearning.UniformLearning.Validation
