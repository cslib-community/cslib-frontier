/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Singularity and invertibility probabilities of uniform matrices over finite fields

Exact cardinality and uniform probability bounds for invertible and singular `m × m` matrices over
a finite field `𝔽`, shared by UOV vinegar-retry analysis and prime-modulus normal-form LWE
reductions.

## Main definitions

* `Cslib.Probability.PMF.singularMatrixProb`: real-valued probability that a uniformly sampled
  `m × m` matrix over `𝔽` is singular.

## Main results

* `Cslib.Probability.PMF.card_nonsingularMatrices`: exact number of invertible `m × m` matrices
  over `𝔽`, `∏ i : Fin m, (|𝔽| ^ m - |𝔽| ^ i)`.
* `Cslib.Probability.PMF.toReal_nonsingularMatrixProb`: exact invertibility probability
  `∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`.
* `Cslib.Probability.PMF.singularMatrixProb_eq`: exact singularity probability
  `1 - ∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`.
* `Cslib.Probability.PMF.singularMatrixProb_le`,
  `Cslib.Probability.PMF.toOuterMeasure_singularMatrices_le`: uniform singularity upper bound
  `(|𝔽| - 1)⁻¹` in `ℝ` and `ℝ≥0∞`.
* `Cslib.Probability.PMF.quarter_le_one_sub_singularMatrixProb`: universal invertibility lower
  bound `1 / 4 ≤ 1 - singularMatrixProb 𝔽 m` for every finite field `𝔽` and dimension `m`.
-/

public section

namespace Cslib.Probability.PMF

open Matrix
open scoped ENNReal BigOperators

variable (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]

private noncomputable def nonsingularMatrixEquivGL (m : ℕ) :
    {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} ≃ GL (Fin m) 𝔽 where
  toFun A := ((Matrix.isUnit_iff_isUnit_det A.val).mpr A.property).unit
  invFun g := ⟨g.val, (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl

/-- Exact number of invertible `m × m` matrices over a finite field `𝔽`. -/
theorem card_nonsingularMatrices [DecidableEq 𝔽] (m : ℕ) :
    Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} =
      ∏ i : Fin m, (Fintype.card 𝔽 ^ m - Fintype.card 𝔽 ^ (i : ℕ)) := by
  classical
  rw [Fintype.card_congr (nonsingularMatrixEquivGL 𝔽 m), ← Nat.card_eq_fintype_card,
    Matrix.card_GL_field]

/-- Probability that a uniformly sampled `m × m` matrix over a finite field `𝔽` is singular. -/
@[expose]
noncomputable def singularMatrixProb (m : ℕ) : ℝ :=
  ((PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det}).toReal

/-- Exact invertibility probability of a uniformly sampled `m × m` matrix over `𝔽`:
`∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`. -/
theorem toReal_nonsingularMatrixProb (m : ℕ) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure
        {A | IsUnit A.det}).toReal =
      ∏ k ∈ Finset.range m, (1 - ((Fintype.card 𝔽 : ℝ)⁻¹) ^ (k + 1)) := by
  classical
  set q : ℕ := Fintype.card 𝔽
  have hq_pos : 0 < q := Fintype.card_pos
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hqR_ne : (q : ℝ) ≠ 0 := hqR_pos.ne'
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hfilt :
      ({A : Matrix (Fin m) (Fin m) 𝔽 | A ∈ ({A | IsUnit A.det} : Set _)} : Finset _).card =
        Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} := by
    rw [Fintype.card_subtype]
    rfl
  rw [hfilt]
  have hnum :
      (Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} : ℝ) =
        ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
    rw [card_nonsingularMatrices 𝔽 m, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpow : q ^ (i : ℕ) ≤ q ^ m := Nat.pow_le_pow_right hq_pos i.isLt.le
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow]
  have hden : (Fintype.card (Matrix (Fin m) (Fin m) 𝔽) : ℝ) =
      ∏ _i : Fin m, (q : ℝ) ^ m := by
    have hc : Fintype.card (Matrix (Fin m) (Fin m) 𝔽) = q ^ (m * m) := by
      rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hc, Nat.cast_pow, pow_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hnum, hden, ← Finset.prod_div_distrib]
  have hterm :
      (∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) / (q : ℝ) ^ m) =
        ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (m - (i : ℕ))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hqm : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hqR_ne
    have hsplit : m - (i : ℕ) + (i : ℕ) = m := Nat.sub_add_cancel i.isLt.le
    rw [sub_div, div_self hqm, inv_pow, div_eq_mul_inv]
    congr 1
    calc
      (q : ℝ) ^ (i : ℕ) * ((q : ℝ) ^ m)⁻¹
        = (q : ℝ) ^ (i : ℕ) * ((q : ℝ) ^ (m - (i : ℕ) + (i : ℕ)))⁻¹ := by rw [hsplit]
      _ = (q : ℝ) ^ (i : ℕ) * ((q : ℝ) ^ (m - (i : ℕ)) * (q : ℝ) ^ (i : ℕ))⁻¹ := by
          rw [pow_add]
      _ = ((q : ℝ) ^ (m - (i : ℕ)))⁻¹ := by
          rw [mul_inv, mul_comm ((q : ℝ) ^ (m - (i : ℕ)))⁻¹, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hqR_ne), one_mul]
  rw [hterm]
  have hrev :
      (∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (m - (i : ℕ)))) =
        ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ ((i : ℕ) + 1)) := by
    calc
      (∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (m - (i : ℕ))))
        = ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (((Fin.revPerm i : Fin m) : ℕ) + 1)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 2
          simp only [Fin.revPerm_apply, Fin.val_rev]
          omega
      _ = ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ ((i : ℕ) + 1)) :=
          Equiv.prod_comp (Fin.revPerm (n := m)) fun i : Fin m => 1 - ((q : ℝ)⁻¹) ^ ((i : ℕ) + 1)
  rw [hrev, ← Fin.prod_univ_eq_prod_range]

/-- Exact formula for the singularity probability of a uniform `m × m` matrix over `𝔽`:
`1 - ∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`. -/
theorem singularMatrixProb_eq (m : ℕ) :
    singularMatrixProb 𝔽 m =
      1 - ∏ k ∈ Finset.range m, (1 - ((Fintype.card 𝔽 : ℝ)⁻¹) ^ (k + 1)) := by
  rw [singularMatrixProb,
    show {A : Matrix (Fin m) (Fin m) 𝔽 | ¬ IsUnit A.det} = {A | IsUnit A.det}ᶜ from rfl,
    toOuterMeasure_toReal_compl, toReal_nonsingularMatrixProb]

private theorem sum_geom_succ_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, p ^ (k + 1) ≤ p / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hgeom : (1 - p) * ∑ k ∈ Finset.range m, p ^ k = 1 - p ^ m := by
    rw [mul_comm, geom_sum_mul_neg]
  have hsum_le : ∑ k ∈ Finset.range m, p ^ k ≤ (1 - p)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h1p, mul_comm]
    nlinarith [pow_nonneg hp0 m]
  calc
    ∑ k ∈ Finset.range m, p ^ (k + 1)
      = p * ∑ k ∈ Finset.range m, p ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
    _ ≤ p * (1 - p)⁻¹ := mul_le_mul_of_nonneg_left hsum_le hp0
    _ = p / (1 - p) := by rw [div_eq_mul_inv]

/-- Uniform upper bound `singularMatrixProb 𝔽 m ≤ (|𝔽| - 1)⁻¹` for every finite field `𝔽` and
matrix dimension `m`. -/
theorem singularMatrixProb_le (m : ℕ) :
    singularMatrixProb 𝔽 m ≤ ((Fintype.card 𝔽 : ℝ) - 1)⁻¹ := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast (by omega : 1 < Fintype.card 𝔽)
  have hq0 : (0 : ℝ) < Fintype.card 𝔽 := by linarith
  set p : ℝ := (Fintype.card 𝔽 : ℝ)⁻¹
  have hp0 : 0 ≤ p := inv_nonneg.mpr hq0.le
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ hq1
  have ha0 : ∀ k, 0 ≤ p ^ (k + 1) := fun k => pow_nonneg hp0 (k + 1)
  have ha1 : ∀ k, p ^ (k + 1) ≤ 1 := fun k => pow_le_one₀ hp0 hp1.le
  rw [singularMatrixProb_eq 𝔽 m]
  have hu := (Finset.range m).one_sub_prod_le_sum_one_sub (b := fun k => 1 - p ^ (k + 1))
    (fun k _ => sub_nonneg.2 (ha1 k)) fun k _ => sub_le_self _ (ha0 k)
  simp only [sub_sub_cancel] at hu
  refine hu.trans ?_
  refine (sum_geom_succ_le hp0 hp1 m).trans_eq ?_
  have hne0 : (Fintype.card 𝔽 : ℝ) ≠ 0 := hq0.ne'
  have hne1 : (Fintype.card 𝔽 : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
  dsimp only [p]
  field_simp [hne0, hne1]

/-- Extended-nonnegative singularity bound: the `PMF.uniformOfFintype` probability that an
`m × m` matrix over `𝔽` is singular is at most `(|𝔽| - 1)⁻¹`. -/
theorem toOuterMeasure_singularMatrices_le (m : ℕ) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det} ≤
      ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hne_top :
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det} ≠ ⊤ :=
    toOuterMeasure_ne_top _ _
  have hq2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  have hreal : singularMatrixProb 𝔽 m ≤ ((Fintype.card 𝔽 - 1 : ℕ) : ℝ)⁻¹ := by
    have hsub : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) = (Fintype.card 𝔽 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    exact singularMatrixProb_le 𝔽 m
  have hof :
      ENNReal.ofReal (singularMatrixProb 𝔽 m) ≤
        ENNReal.ofReal ((Fintype.card 𝔽 - 1 : ℕ) : ℝ)⁻¹ :=
    ENNReal.ofReal_le_ofReal hreal
  rw [singularMatrixProb, ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_inv_of_pos
    (by exact_mod_cast (by omega : 0 < Fintype.card 𝔽 - 1)), ENNReal.ofReal_natCast] at hof
  exact hof

/-- For every finite field `𝔽` and dimension `m`, a uniformly sampled `m × m` matrix over `𝔽` is
invertible with probability at least `1 / 4`. -/
theorem quarter_le_one_sub_singularMatrixProb (m : ℕ) :
    (1 / 4 : ℝ) ≤ 1 - singularMatrixProb 𝔽 m := by
  rw [singularMatrixProb_eq, sub_sub_cancel]
  rcases m with _ | r
  · norm_num
  · rw [Finset.prod_range_succ']
    set p : ℝ := (Fintype.card 𝔽 : ℝ)⁻¹
    have hq2 : (2 : ℝ) ≤ Fintype.card 𝔽 := by exact_mod_cast Fintype.one_lt_card (α := 𝔽)
    have hp0 : 0 ≤ p := inv_nonneg.mpr (by linarith)
    have hp_half : p ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hq2
    have h1p : 1 / 2 ≤ 1 - p := by linarith
    have hu := (Finset.range r).one_sub_prod_le_sum_one_sub (b := fun k => 1 - p ^ (k + 2))
      (fun k _ => sub_nonneg.2 (pow_le_one₀ hp0 (by linarith)))
      (fun k _ => sub_le_self _ (pow_nonneg hp0 _))
    simp only [sub_sub_cancel] at hu
    have hsum : ∑ k ∈ Finset.range r, p ^ (k + 2) = p * ∑ k ∈ Finset.range r, p ^ (k + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hgeom : ∑ k ∈ Finset.range r, p ^ (k + 1) ≤ p / (1 - p) :=
      sum_geom_succ_le hp0 (by linarith) r
    have hratio : p / (1 - p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have htail_sub : 1 - ∏ k ∈ Finset.range r, (1 - p ^ (k + 2)) ≤ 1 / 2 := by nlinarith
    nlinarith

end Cslib.Probability.PMF
