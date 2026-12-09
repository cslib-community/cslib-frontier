/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-biased multilinear and `2`-to-`2m` global hypercontractivity

This module proves the multilinear `2`-to-`2m` `p`-biased inequality and deduces `r`-global
`2`-to-`2m` `p`-biased hypercontractivity at a general multiplicative criterion as well as
explicit logarithmic and power noise rates, building on
`CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity` [ODonnell2014].

## Main definitions

* `Cslib.BitString.multilinearWeight`: the multilinear `2`-to-`2m` multiplicity weights
  `w_0 = 1`, `w_s = ((8 / 3) m) ^ s / s! · M_p ^ (2 s - 2)`.

## Main results

* `Cslib.BitString.multilinear_two_to_2m`: multilinear `2`-to-`2m` `p`-biased inequality.
* `Cslib.BitString.global_two_to_2m_of_criterion`,
  `Cslib.BitString.biasedLpNorm_two_mul_le_of_criterion`: `r`-global `2`-to-`2m`
  hypercontractivity under the general criterion.
* `Cslib.BitString.global_two_to_2m_log_rate`: explicit logarithmic rate
  `ρ = √(3 log(m r²) / 8) / (m r)` for `r ≥ 1`.
* `Cslib.BitString.global_two_to_2m_power_rate`: explicit power rate
  `ρ = √(3 / (8 m)) · r ^ (-(1 - 1 / m))` for `r ≥ 2 ^ (m / 2)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section MultilinearTwoToTwoM

/-- Multiplicity weights for multilinear `2`-to-`2m` `p`-biased hypercontractivity:
`w_0 = 1` and `w_s = ((8 / 3) m)^s / s! · M_p^(2 s - 2)` for `s ≥ 1`. -/
@[expose] noncomputable def multilinearWeight (m : ℕ) (p : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 1 else ((8 / 3 : ℝ) * m) ^ s / (s.factorial : ℝ) * biasedMaxAbs p ^ (2 * s - 2)

/-- Positivity of `multilinearWeight m p s` for `m ≥ 1` and `0 < p < 1`. -/
theorem multilinearWeight_pos {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (s : ℕ) :
    0 < multilinearWeight m p s := by
  unfold multilinearWeight
  split_ifs
  · exact one_pos
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hM : 0 < biasedMaxAbs p := lt_of_lt_of_le one_pos (one_le_biasedMaxAbs hp hp1)
    have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    positivity

/-- The `r`-th elementary symmetric sum `e_r(z) = ∑_{|I| = r} ∏_{j ∈ I} z_j` on `Fin m`. -/
private def elemSym {m : ℕ} (z : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin m)).powersetCard r, ∏ j ∈ I, z j

private theorem elemSym_zero {m : ℕ} (z : Fin m → ℝ) : elemSym z 0 = 1 := by
  simp [elemSym]

private theorem elemSym_nonneg {m : ℕ} {y : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j) (r : ℕ) :
    0 ≤ elemSym y r :=
  sum_nonneg fun _ _ => prod_nonneg fun j _ => hy j

/-- Expansion `∏_{j : Fin m} (1 + z_j t) = ∑_{r = 0}^m e_r(z) t^r`. -/
private theorem prod_one_add_mul_eq_sum_elemSym {m : ℕ} (z : Fin m → ℝ) (t : ℝ) :
    (∏ j : Fin m, (1 + z j * t)) = ∑ r ∈ range (m + 1), elemSym z r * t ^ r := by
  rw [Finset.prod_one_add, Finset.powerset_univ]
  have hterm (I : Finset (Fin m)) : ∏ j ∈ I, (z j * t) = (∏ j ∈ I, z j) * t ^ I.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin m))))
    (t := range (m + 1)) (g := Finset.card) (fun I _ => mem_range.2 (Nat.lt_succ_of_le (by
      simpa using I.card_le_univ)))]
  refine sum_congr rfl fun r _ => ?_
  rw [elemSym, sum_mul]
  refine sum_congr (by ext I; simp [Finset.mem_powersetCard]) fun I hI => ?_
  rw [(Finset.mem_powersetCard.1 hI).2]

/-- Cauchy–Schwarz bound `e_r(z)² ≤ C(m, r) e_r(z²)`. -/
private theorem elemSym_sq_le_choose_mul {m : ℕ} (z : Fin m → ℝ) (r : ℕ) :
    elemSym z r ^ 2 ≤ (m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r := by
  unfold elemSym
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (univ : Finset (Fin m)).powersetCard r)
    (f := fun _ => (1 : ℝ)) (g := fun I => ∏ j ∈ I, z j)
  have hcard : ((univ : Finset (Fin m)).powersetCard r).card = m.choose r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
  simpa only [Finset.prod_pow] using hcs

/-- Disjoint-pair inequality `C(a + b, a) e_{a+b}(y) ≤ e_a(y) e_b(y)` for nonnegative `y`. -/
private theorem choose_mul_elemSym_le_mul {m : ℕ} {y : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j) (a b : ℕ) :
    ((a + b).choose a : ℝ) * elemSym y (a + b) ≤ elemSym y a * elemSym y b := by
  unfold elemSym
  rw [sum_mul]
  simp_rw [mul_sum]
  have hkeep : ∑ A ∈ (univ : Finset (Fin m)).powersetCard a,
        ∑ B ∈ (univ : Finset (Fin m)).powersetCard b,
          (if Disjoint A B then (∏ j ∈ A, y j) * (∏ j ∈ B, y j) else 0) ≤
      ∑ A ∈ (univ : Finset (Fin m)).powersetCard a,
        ∑ B ∈ (univ : Finset (Fin m)).powersetCard b,
          (∏ j ∈ A, y j) * (∏ j ∈ B, y j) := by
    refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (prod_nonneg fun j _ => hy j) (prod_nonneg fun j _ => hy j)
  refine le_trans (le_of_eq ?_) hkeep
  have hinner (C : Finset (Fin m)) (hC : C ∈ (univ : Finset (Fin m)).powersetCard (a + b)) :
      ((a + b).choose a : ℝ) * (∏ j ∈ C, y j) =
        ∑ A ∈ C.powersetCard a, (∏ j ∈ A, y j) * (∏ j ∈ C \ A, y j) := by
    have hcardC : C.card = a + b := (Finset.mem_powersetCard.1 hC).2
    have hcardP : (C.powersetCard a).card = (a + b).choose a := by
      rw [Finset.card_powersetCard, hcardC]
    rw [← hcardP, ← nsmul_eq_mul, ← Finset.sum_const]
    refine sum_congr rfl fun A hA => ?_
    have hAC : A ⊆ C := (Finset.mem_powersetCard.1 hA).1
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hAC]
  rw [sum_congr rfl hinner, Finset.sum_sigma', Finset.sum_sigma']
  simp_rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨hC, hA⟩
    have hCcard : p.1.card = a + b := (Finset.mem_powersetCard.1 hC).2
    have hAsub : p.2 ⊆ p.1 := (Finset.mem_powersetCard.1 hA).1
    have hAcard : p.2.card = a := (Finset.mem_powersetCard.1 hA).2
    refine Finset.mem_filter.2 ⟨Finset.mem_sigma.2
      ⟨Finset.mem_powersetCard.2 ⟨subset_univ _, hAcard⟩,
      Finset.mem_powersetCard.2 ⟨subset_univ _, by
        rw [Finset.card_sdiff_of_subset hAsub, hCcard, hAcard]; omega⟩⟩,
      disjoint_sdiff_self_right⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨C₁, A₁⟩; rcases p₂ with ⟨C₂, A₂⟩
    rcases Finset.mem_sigma.1 hp₁ with ⟨_, hA₁⟩
    rcases Finset.mem_sigma.1 hp₂ with ⟨_, hA₂⟩
    dsimp only at hA₁ hA₂ heq
    have h1 : A₁ = A₂ := congrArg Sigma.fst heq
    subst h1
    have h2 : C₁ \ A₁ = C₂ \ A₁ := eq_of_heq (Sigma.mk.inj heq).2
    have hC : C₁ = C₂ := by
      rw [← Finset.union_sdiff_of_subset (Finset.mem_powersetCard.1 hA₁).1, h2,
        Finset.union_sdiff_of_subset (Finset.mem_powersetCard.1 hA₂).1]
    subst hC; rfl
  · intro q hq
    rcases Finset.mem_filter.1 hq with ⟨hqmem, hdisj⟩
    rcases Finset.mem_sigma.1 hqmem with ⟨hA, hB⟩
    have hAcard : q.1.card = a := (Finset.mem_powersetCard.1 hA).2
    have hBcard : q.2.card = b := (Finset.mem_powersetCard.1 hB).2
    refine ⟨⟨q.1 ∪ q.2, q.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2 ⟨subset_univ _,
      by rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]⟩,
      Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hAcard⟩⟩, ?_⟩
    ext
    · rfl
    · simp [Finset.union_sdiff_cancel_left hdisj]
  · intro _ _; rfl

private theorem choose_mul_factorial_le_pow (m r : ℕ) :
    (m.choose r : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by
  have hnat : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  exact_mod_cast hnat

/-- Weights `α_1 = 3 / 2`, `α_r = 3 · 2^(r - 1)` for `r ≥ 2`. -/
private noncomputable def alphaSeq (r : ℕ) : ℝ :=
  if r ≤ 1 then 3 / 2 else 3 * (2 : ℝ) ^ (r - 1)

private theorem alphaSeq_pos (r : ℕ) : 0 < alphaSeq r := by
  unfold alphaSeq; split_ifs <;> positivity

private theorem sum_inv_alphaSeq (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ Icc 1 m, (alphaSeq r)⁻¹ = 1 - 1 / (3 * (2 : ℝ) ^ (m - 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton, alphaSeq, le_refl, ↓reduceIte, Nat.sub_self, pow_zero]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hk2 : ¬ (k + 1 ≤ 1) := by omega
    simp only [alphaSeq, hk2, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j => simp [pow_succ']
    rw [hpow]
    have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    field_simp [hne]; ring

/-- First step of the quadratic-term bound: dominates the double sum by `(∑ U_r)²`. -/
private theorem one_dim_quad_step1 {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (z : Fin m → ℝ) :
    ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
      ((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
        elemSym z r * elemSym z l ≤
      (∑ r ∈ Icc 1 m,
        biasedMaxAbs p ^ (r - 1) * √((m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r)) ^ 2 := by
  have hM : 0 < biasedMaxAbs p := lt_of_lt_of_le one_pos (one_le_biasedMaxAbs hp hp1)
  rw [sq, sum_mul]
  simp_rw [mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun l hl => ?_
  have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
  have hl1 : 1 ≤ l := (mem_Icc.1 hl).1
  have hμ := abs_biasedBasis_pow_mean_le hp hp1 (k := r + l) (by omega)
  have hpowM : biasedMaxAbs p ^ (r + l - 2) =
      biasedMaxAbs p ^ (r - 1) * biasedMaxAbs p ^ (l - 1) := by
    rw [← pow_add, show r + l - 2 = (r - 1) + (l - 1) by omega]
  have habs (k : ℕ) : |elemSym z k| ≤ √((m.choose k : ℝ) * elemSym (fun j => z j ^ 2) k) :=
    (Real.le_sqrt (abs_nonneg _) (by
      have := elemSym_nonneg (fun j => sq_nonneg (z j)) k; positivity)).2
      (by rw [sq_abs]; exact elemSym_sq_le_choose_mul z k)
  calc ((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
        elemSym z r * elemSym z l
      ≤ |((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
          elemSym z r * elemSym z l| := le_abs_self _
    _ = |(1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)| *
          |elemSym z r| * |elemSym z l| := by rw [abs_mul, abs_mul]
    _ ≤ biasedMaxAbs p ^ (r + l - 2) *
          √((m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r) *
          √((m.choose l : ℝ) * elemSym (fun j => z j ^ 2) l) :=
        mul_le_mul (mul_le_mul hμ (habs r) (abs_nonneg _) (by positivity))
          (habs l) (abs_nonneg _) (by positivity)
    _ = _ := by rw [hpowM]; ring

/-- Quadratic-term bound in the 1D multilinear `2m`-norm inequality. -/
private theorem one_dim_quad_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) :
    ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
      ((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
        elemSym z r * elemSym z l ≤
      ∑ s ∈ Icc 1 m, alphaSeq s * ((m : ℝ) ^ s / (s.factorial : ℝ) *
        biasedMaxAbs p ^ (2 * s - 2) * elemSym (fun j => z j ^ 2) s) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < biasedMaxAbs p := lt_of_lt_of_le one_pos (one_le_biasedMaxAbs hp hp1)
  let U : ℕ → ℝ := fun r =>
    biasedMaxAbs p ^ (r - 1) * √((m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r)
  refine (one_dim_quad_step1 hp hp1 z).trans ?_
  let A : ℕ → ℝ := fun r => √((m.choose r : ℝ) * (r.factorial : ℝ) / (alphaSeq r * (m : ℝ) ^ r))
  let B : ℕ → ℝ := fun r => √(alphaSeq r * ((m : ℝ) ^ r / (r.factorial : ℝ) *
    biasedMaxAbs p ^ (2 * r - 2) * elemSym (fun j => z j ^ 2) r))
  have hU_eq (r : ℕ) (hr : r ∈ Icc 1 m) : U r = A r * B r := by
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have hα : 0 < alphaSeq r := alphaSeq_pos r
    have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have henn : 0 ≤ elemSym (fun j => z j ^ 2) r := elemSym_nonneg (fun j => sq_nonneg (z j)) r
    have hmpow : 0 < (m : ℝ) ^ r := pow_pos hm0 r
    have hMpow : biasedMaxAbs p ^ (2 * r - 2) = (biasedMaxAbs p ^ (r - 1)) ^ 2 := by
      rw [← pow_mul, show (r - 1) * 2 = 2 * r - 2 by omega]
    unfold U A B
    rw [← Real.sqrt_mul (by positivity), hMpow]
    have hrad : (m.choose r : ℝ) * (r.factorial : ℝ) / (alphaSeq r * (m : ℝ) ^ r) *
        (alphaSeq r * ((m : ℝ) ^ r / (r.factorial : ℝ) * (biasedMaxAbs p ^ (r - 1)) ^ 2 *
          elemSym (fun j => z j ^ 2) r)) =
        (biasedMaxAbs p ^ (r - 1)) ^ 2 * ((m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r) := by
      field_simp [hα.ne', hfac.ne', hmpow.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hM.le _)]
  have hsumU : (∑ r ∈ Icc 1 m, U r) ^ 2 ≤ (∑ r ∈ Icc 1 m, A r ^ 2) * (∑ r ∈ Icc 1 m, B r ^ 2) := by
    rw [sum_congr rfl hU_eq]; exact Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 m) A B
  have hA_le : ∑ r ∈ Icc 1 m, A r ^ 2 ≤ 1 := by
    calc ∑ r ∈ Icc 1 m, A r ^ 2
        = ∑ r ∈ Icc 1 m, (m.choose r : ℝ) * (r.factorial : ℝ) / (alphaSeq r * (m : ℝ) ^ r) := by
          refine sum_congr rfl fun r _ => Real.sq_sqrt ?_
          have := alphaSeq_pos r; positivity
      _ ≤ ∑ r ∈ Icc 1 m, (alphaSeq r)⁻¹ := by
          refine sum_le_sum fun r _ => ?_
          have hα := alphaSeq_pos r
          have hmp : 0 < (m : ℝ) ^ r := pow_pos hm0 r
          rw [div_le_iff₀ (mul_pos hα hmp)]
          have hmul : (alphaSeq r)⁻¹ * (alphaSeq r * (m : ℝ) ^ r) = (m : ℝ) ^ r := by
            field_simp [hα.ne']
          rw [hmul]; exact choose_mul_factorial_le_pow m r
      _ = 1 - 1 / (3 * (2 : ℝ) ^ (m - 1)) := sum_inv_alphaSeq m (by omega)
      _ ≤ 1 := by
          have : 0 < 1 / (3 * (2 : ℝ) ^ (m - 1)) := by positivity
          linarith
  have hB_eq : ∑ r ∈ Icc 1 m, B r ^ 2 =
      ∑ s ∈ Icc 1 m, alphaSeq s * ((m : ℝ) ^ s / (s.factorial : ℝ) *
        biasedMaxAbs p ^ (2 * s - 2) * elemSym (fun j => z j ^ 2) s) := by
    refine sum_congr rfl fun s _ => Real.sq_sqrt ?_
    have hα : 0 ≤ alphaSeq s := (alphaSeq_pos s).le
    have he : 0 ≤ elemSym (fun j => z j ^ 2) s := elemSym_nonneg (fun j => sq_nonneg (z j)) s
    positivity
  have hB_nn : 0 ≤ ∑ r ∈ Icc 1 m, B r ^ 2 := sum_nonneg fun r _ => sq_nonneg _
  calc (∑ r ∈ Icc 1 m, U r) ^ 2
      ≤ (∑ r ∈ Icc 1 m, A r ^ 2) * (∑ r ∈ Icc 1 m, B r ^ 2) := hsumU
    _ ≤ 1 * (∑ r ∈ Icc 1 m, B r ^ 2) := mul_le_mul_of_nonneg_right hA_le hB_nn
    _ = _ := by rw [one_mul, hB_eq]

/-- Auxiliary `W_s = m^s / s! · M_p^(2s - 2) · e_s(z²)`. -/
private noncomputable def multilinearBasisTerm {m : ℕ} (p : ℝ) (z : Fin m → ℝ) (s : ℕ) : ℝ :=
  (m : ℝ) ^ s / (s.factorial : ℝ) * biasedMaxAbs p ^ (2 * s - 2) * elemSym (fun j => z j ^ 2) s

private theorem multilinearBasisTerm_nonneg {m : ℕ} {p : ℝ}
    (z : Fin m → ℝ) (s : ℕ) : 0 ≤ multilinearBasisTerm p z s := by
  unfold multilinearBasisTerm
  have hM : 0 ≤ biasedMaxAbs p := Real.sqrt_nonneg _
  have he : 0 ≤ elemSym (fun j => z j ^ 2) s := elemSym_nonneg (fun j => sq_nonneg (z j)) s
  positivity

/-- Elementary-symmetric square bound
`e_{a + b}(z)² ≤ (m^a/a!)(m^b/b!)/C(a+b,a)² e_a(z²) e_b(z²)`. -/
private theorem elemSym_sq_le_factorial_mul {m : ℕ} (z : Fin m → ℝ) (a b : ℕ) :
    elemSym z (a + b) ^ 2 ≤
      ((m : ℝ) ^ a / a.factorial * ((m : ℝ) ^ b / b.factorial) / ((a + b).choose a : ℝ) ^ 2) *
        (elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b) := by
  set r := a + b
  have hch_pos : (0 : ℝ) < r.choose a := by exact_mod_cast Nat.choose_pos (by omega : a ≤ r)
  have hfa : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hfb : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hfr : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hbin : (r.choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) = (r.factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show a ≤ r by omega)
    rw [show r - a = b by omega] at this
    exact_mod_cast this
  have h1 := elemSym_sq_le_choose_mul z r
  have h2 := choose_mul_elemSym_le_mul (y := fun j => z j ^ 2) (fun j => sq_nonneg (z j)) a b
  have h3 : (m.choose r : ℝ) / (r.choose a : ℝ) ≤
      (m : ℝ) ^ a / a.factorial * ((m : ℝ) ^ b / b.factorial) / (r.choose a : ℝ) ^ 2 := by
    have hcf := choose_mul_factorial_le_pow m r
    rw [div_le_div_iff₀ hch_pos (sq_pos_of_pos hch_pos)]
    have hlhs : (m.choose r : ℝ) * (r.choose a : ℝ) ^ 2 =
        ((m.choose r : ℝ) * (r.factorial : ℝ)) * (r.choose a : ℝ) ^ 2 / (r.factorial : ℝ) := by
      field_simp [hfr.ne']
    have hrhs : (m : ℝ) ^ a / a.factorial * ((m : ℝ) ^ b / b.factorial) * (r.choose a : ℝ) =
        (m : ℝ) ^ r * (r.choose a : ℝ) ^ 2 / (r.factorial : ℝ) := by
      rw [show r = a + b by rfl, pow_add, ← hbin]
      field_simp [hfa.ne', hfb.ne', hch_pos.ne']
      ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcf (sq_nonneg _)) hfr.le
  have h2' : elemSym (fun j => z j ^ 2) r ≤
      elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b / (r.choose a : ℝ) :=
    (le_div_iff₀ hch_pos).2 (by linarith)
  calc elemSym z r ^ 2
      ≤ (m.choose r : ℝ) * (elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b /
          (r.choose a : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg _))
    _ = ((m.choose r : ℝ) / (r.choose a : ℝ)) *
          (elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3
        (mul_nonneg (elemSym_nonneg (fun j => sq_nonneg (z j)) a)
          (elemSym_nonneg (fun j => sq_nonneg (z j)) b))

/-- Single-term product bound `2 |μ_r| |e_r(z)| ≤ 2 / C(r, a) · √(W_a W_b)` for `a + b = r`. -/
private theorem single_linear_term_le {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * |(1 - p) * biasedBasis p false ^ (a + b) + p * biasedBasis p true ^ (a + b)| *
      |elemSym z (a + b)| ≤
      2 / ((a + b).choose a : ℝ) *
        √(multilinearBasisTerm p z a * multilinearBasisTerm p z b) := by
  set r := a + b
  have hμ := abs_biasedBasis_pow_mean_le hp hp1 (k := r) (by omega)
  have hM : 0 < biasedMaxAbs p := lt_of_lt_of_le one_pos (one_le_biasedMaxAbs hp hp1)
  have hMpow : (biasedMaxAbs p ^ (r - 2)) ^ 2 =
      biasedMaxAbs p ^ (2 * a - 2) * biasedMaxAbs p ^ (2 * b - 2) := by
    rw [← pow_mul, ← pow_add, show (r - 2) * 2 = (2 * a - 2) + (2 * b - 2) by omega]
  have habs_le : biasedMaxAbs p ^ (r - 2) * |elemSym z r| ≤
      (r.choose a : ℝ)⁻¹ * √(multilinearBasisTerm p z a * multilinearBasisTerm p z b) := by
    have hsq_le : (biasedMaxAbs p ^ (r - 2) * |elemSym z r|) ^ 2 ≤
        ((r.choose a : ℝ)⁻¹ * √(multilinearBasisTerm p z a * multilinearBasisTerm p z b)) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (mul_nonneg (multilinearBasisTerm_nonneg z a)
          (multilinearBasisTerm_nonneg z b))]
      refine (mul_le_mul_of_nonneg_left (elemSym_sq_le_factorial_mul z a b) (sq_nonneg _)).trans
        (le_of_eq ?_)
      rw [hMpow]; unfold multilinearBasisTerm; ring
    have hrhs_nn : 0 ≤ (r.choose a : ℝ)⁻¹ *
        √(multilinearBasisTerm p z a * multilinearBasisTerm p z b) := by positivity
    nlinarith [mul_nonneg (pow_nonneg hM.le (r - 2)) (abs_nonneg (elemSym z r))]
  calc 2 * |(1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r| * |elemSym z r|
      ≤ 2 * (biasedMaxAbs p ^ (r - 2) * |elemSym z r|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)) (by norm_num)
    _ ≤ 2 * ((r.choose a : ℝ)⁻¹ * √(multilinearBasisTerm p z a * multilinearBasisTerm p z b)) :=
        mul_le_mul_of_nonneg_left habs_le (by norm_num)
    _ = _ := by ring

private theorem choose_le_succ_succ (n k : ℕ) : n.choose k ≤ (n + 1).choose (k + 1) := by
  rw [Nat.choose_succ_succ]; omega

private theorem choose_two_mul_sub_one_ge {s : ℕ} (hs : 3 ≤ s) :
    10 ≤ (2 * s - 1).choose (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 := choose_le_succ_succ (2 * k - 1) (k - 1)
    have h2 := Nat.choose_le_choose k (show 2 * k ≤ 2 * k + 1 by omega)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h1
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel]; omega

private theorem choose_two_mul_ge {s : ℕ} (hs : 3 ≤ s) : 20 ≤ (2 * s).choose s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 := Nat.choose_le_choose k (show 2 * k ≤ 2 * k + 1 by omega)
    have h2 := choose_le_succ_succ (2 * k + 1) k
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h2
    omega

private theorem choose_two_mul_add_one_ge {s : ℕ} (hs : 3 ≤ s) : 35 ≤ (2 * s + 1).choose s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 := choose_le_succ_succ (2 * k + 1) k
    have h2 := Nat.choose_le_choose (k + 1) (show 2 * k + 2 ≤ 2 * (k + 1) + 1 by omega)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h1
    omega

/-- Coefficient contribution from the linear sum to each `s ≥ 1`. -/
private noncomputable def linCoeff (s : ℕ) : ℝ :=
  if s = 1 then 7 / 6 else if s = 2 then 11 / 10 else 1

/-- Weight of `W_s` coming from linear term `r` in the 1D multilinear bound. -/
private noncomputable def linSplitCoeff (r s : ℕ) : ℝ :=
  if r = 2 then if s = 1 then 1 else 0
  else if r = 3 then (if s = 1 then 1 / 6 else 0) + (if s = 2 then 2 / 3 else 0)
  else ((r.choose (r / 2) : ℝ))⁻¹ *
    ((if s = r / 2 then 1 else 0) + (if s = r - r / 2 then 1 else 0))

private theorem sum_Icc_ite_le (m a : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ r ∈ Icc 2 m, if r = a then c else 0) ≤ c := by
  rw [sum_ite_eq']; split_ifs <;> linarith

/-- Pointwise bound on `linSplitCoeff r s` for `s ≥ 3`. -/
private theorem linSplitCoeff_le_case_ge_three {r s : ℕ} (hs3 : 3 ≤ s) :
    linSplitCoeff r s ≤
      (if r = 2 * s - 1 then 1 / 10 else 0) + (if r = 2 * s then 1 / 10 else 0) +
        (if r = 2 * s + 1 then 1 / 35 else 0) := by
  unfold linSplitCoeff
  have hs1 : s ≠ 1 := by omega
  have hs2 : s ≠ 2 := by omega
  by_cases h2 : r = 2
  · subst h2; simp only [↓reduceIte, hs1]; positivity
  · by_cases h3 : r = 3
    · subst h3; simp only [h2, ↓reduceIte, hs1, hs2, add_zero]; positivity
    · simp only [h2, h3, ↓reduceIte]
      by_cases hm1 : r = 2 * s - 1
      · subst hm1
        have hch : (10 : ℝ) ≤ ((2 * s - 1).choose (s - 1) : ℝ) := by
          exact_mod_cast choose_two_mul_sub_one_ge hs3
        have hinv : (((2 * s - 1).choose (s - 1) : ℝ))⁻¹ ≤ 1 / 10 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) hch
        have hn1 : s ≠ s - 1 := by omega
        have hn2 : 2 * s - 1 ≠ 2 * s := by omega
        have hn3 : 2 * s - 1 ≠ 2 * s + 1 := by omega
        rw [show (2 * s - 1) / 2 = s - 1 by omega, show 2 * s - 1 - (s - 1) = s by omega]
        simp only [hn1, ↓reduceIte, zero_add, mul_one, hn2, hn3, add_zero]; exact hinv
      · by_cases hm0 : r = 2 * s
        · subst hm0
          have hch : (20 : ℝ) ≤ ((2 * s).choose s : ℝ) := by
            exact_mod_cast choose_two_mul_ge hs3
          have hinv : (((2 * s).choose s : ℝ))⁻¹ ≤ 1 / 20 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) hch
          have hn3 : 2 * s ≠ 2 * s + 1 := by omega
          rw [show (2 * s) / 2 = s by omega, show 2 * s - s = s by omega]
          simp only [↓reduceIte, hm1, hn3, zero_add, add_zero]; linarith
        · by_cases hp1' : r = 2 * s + 1
          · subst hp1'
            have hch : (35 : ℝ) ≤ ((2 * s + 1).choose s : ℝ) := by
              exact_mod_cast choose_two_mul_add_one_ge hs3
            have hinv : (((2 * s + 1).choose s : ℝ))⁻¹ ≤ 1 / 35 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) hch
            have hn1 : s ≠ s + 1 := by omega
            rw [show (2 * s + 1) / 2 = s by omega, show 2 * s + 1 - s = s + 1 by omega]
            simp only [hn1, ↓reduceIte, add_zero, mul_one, hm1, hm0, zero_add]; exact hinv
          · have hn1 : s ≠ r / 2 := by omega
            have hn2 : s ≠ r - r / 2 := by omega
            simp only [hn1, hn2, ↓reduceIte, add_zero, mul_zero, hm1, hm0, hp1']; exact le_rfl

/-- Column-sum bound on `linSplitCoeff`: for every `s ≥ 1`, `∑_{r = 2}^m c(r, s) ≤ linCoeff s`. -/
private theorem sum_linSplitCoeff_le (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ r ∈ Icc 2 m, linSplitCoeff r s ≤ linCoeff s := by
  unfold linCoeff
  by_cases hs1 : s = 1
  · subst hs1; simp only [↓reduceIte]
    have hpt (r : ℕ) (hr : 2 ≤ r) : linSplitCoeff r 1 ≤
        (if r = 2 then (1 : ℝ) else 0) + (if r = 3 then 1 / 6 else 0) := by
      unfold linSplitCoeff
      by_cases h2 : r = 2
      · subst h2; norm_num
      · by_cases h3 : r = 3
        · subst h3; norm_num
        · simp [h2, h3, show (1 : ℕ) ≠ r / 2 by omega, show (1 : ℕ) ≠ r - r / 2 by omega]
    calc ∑ r ∈ Icc 2 m, linSplitCoeff r 1
        ≤ ∑ r ∈ Icc 2 m, ((if r = 2 then (1 : ℝ) else 0) + (if r = 3 then 1 / 6 else 0)) :=
          sum_le_sum fun r hr => hpt r (mem_Icc.1 hr).1
      _ = (∑ r ∈ Icc 2 m, if r = 2 then (1 : ℝ) else 0) +
            ∑ r ∈ Icc 2 m, if r = 3 then (1 / 6 : ℝ) else 0 := sum_add_distrib
      _ ≤ 7 / 6 := by
          linarith [sum_Icc_ite_le m 2 (c := 1) (by norm_num),
            sum_Icc_ite_le m 3 (c := 1 / 6) (by norm_num)]
  · simp only [hs1, ↓reduceIte]
    by_cases hs2 : s = 2
    · subst hs2; simp only [↓reduceIte]
      have hpt (r : ℕ) (hr : 2 ≤ r) : linSplitCoeff r 2 ≤
          (if r = 3 then (2 / 3 : ℝ) else 0) + (if r = 4 then 1 / 3 else 0) +
            (if r = 5 then 1 / 10 else 0) := by
        unfold linSplitCoeff
        by_cases h2 : r = 2
        · subst h2; norm_num
        · by_cases h3 : r = 3
          · subst h3; norm_num
          · by_cases h4 : r = 4
            · subst h4; norm_num [Nat.choose]
            · by_cases h5 : r = 5
              · subst h5; norm_num [Nat.choose]
              · simp [h2, h3, h4, h5, show (2 : ℕ) ≠ r / 2 by omega,
                  show (2 : ℕ) ≠ r - r / 2 by omega]
      calc ∑ r ∈ Icc 2 m, linSplitCoeff r 2
          ≤ ∑ r ∈ Icc 2 m, ((if r = 3 then (2 / 3 : ℝ) else 0) + (if r = 4 then 1 / 3 else 0) +
              (if r = 5 then 1 / 10 else 0)) := sum_le_sum fun r hr => hpt r (mem_Icc.1 hr).1
        _ = (∑ r ∈ Icc 2 m, if r = 3 then (2 / 3 : ℝ) else 0) +
              (∑ r ∈ Icc 2 m, if r = 4 then (1 / 3 : ℝ) else 0) +
              ∑ r ∈ Icc 2 m, if r = 5 then (1 / 10 : ℝ) else 0 := by simp only [sum_add_distrib]
        _ ≤ 11 / 10 := by
            linarith [sum_Icc_ite_le m 3 (c := 2 / 3) (by norm_num),
              sum_Icc_ite_le m 4 (c := 1 / 3) (by norm_num),
              sum_Icc_ite_le m 5 (c := 1 / 10) (by norm_num)]
    · simp only [hs2, ↓reduceIte]
      have hs3 : 3 ≤ s := by omega
      calc ∑ r ∈ Icc 2 m, linSplitCoeff r s
          ≤ ∑ r ∈ Icc 2 m, ((if r = 2 * s - 1 then (1 / 10 : ℝ) else 0) +
              (if r = 2 * s then 1 / 10 else 0) + (if r = 2 * s + 1 then 1 / 35 else 0)) :=
            sum_le_sum fun r _ => linSplitCoeff_le_case_ge_three hs3
        _ = (∑ r ∈ Icc 2 m, if r = 2 * s - 1 then (1 / 10 : ℝ) else 0) +
              (∑ r ∈ Icc 2 m, if r = 2 * s then (1 / 10 : ℝ) else 0) +
              ∑ r ∈ Icc 2 m, if r = 2 * s + 1 then (1 / 35 : ℝ) else 0 := by
            simp only [sum_add_distrib]
        _ ≤ 1 := by
            linarith [sum_Icc_ite_le m (2 * s - 1) (c := 1 / 10) (by norm_num),
              sum_Icc_ite_le m (2 * s) (c := 1 / 10) (by norm_num),
              sum_Icc_ite_le m (2 * s + 1) (c := 1 / 35) (by norm_num)]

/-- Per-degree linear-term bound `2 μ_r e_r(z) ≤ ∑_s c(r, s) W_s`. -/
private theorem one_dim_linear_term_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    2 * (((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r) ≤
      ∑ s ∈ Icc 1 m, linSplitCoeff r s * multilinearBasisTerm p z s := by
  let W := multilinearBasisTerm p z
  have hW_nn (s : ℕ) : 0 ≤ W s := multilinearBasisTerm_nonneg z s
  have hstep0 :
      2 * (((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r) ≤
      2 * |(1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r| * |elemSym z r| := by
    have h1 := le_abs_self
      (((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r)
    rw [abs_mul] at h1; linarith
  refine hstep0.trans ?_
  unfold linSplitCoeff
  by_cases h2 : r = 2
  · subst h2; simp only [↓reduceIte, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' (Icc 1 m) 1 W, ite_eq_left (mem_Icc.2 ⟨le_rfl, by omega⟩)]
    have hs := single_linear_term_le hp hp1 z (a := 1) (b := 1) le_rfl le_rfl
    have hc : ((1 + 1).choose 1 : ℝ) = 2 := by norm_num
    rw [hc, div_self two_ne_zero, one_mul, Real.sqrt_mul_self (hW_nn 1)] at hs
    exact hs
  · by_cases h3 : r = 3
    · subst h3; simp only [h2, ↓reduceIte, add_mul, sum_add_distrib, ite_mul, zero_mul]
      rw [sum_ite_eq' (Icc 1 m) 1 (fun s => (1 / 6 : ℝ) * W s),
        sum_ite_eq' (Icc 1 m) 2 (fun s => (2 / 3 : ℝ) * W s),
        ite_eq_left (mem_Icc.2 ⟨le_rfl, by omega⟩),
        ite_eq_left (mem_Icc.2 ⟨by omega, by omega⟩)]
      have hs := single_linear_term_le hp hp1 z (a := 1) (b := 2) le_rfl (by omega)
      have hc : ((1 + 2).choose 1 : ℝ) = 3 := by norm_num
      rw [hc] at hs
      have ham : 2 * √(W 1 * W 2) ≤ (1 / 2 : ℝ) * W 1 + 2 * W 2 := by
        have hsq : 0 ≤ (√(W 1) / √2 - √2 * √(W 2)) ^ 2 := sq_nonneg _
        have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hW1 : √(W 1) ^ 2 = W 1 := Real.sq_sqrt (hW_nn 1)
        have hW2 : √(W 2) ^ 2 = W 2 := Real.sq_sqrt (hW_nn 2)
        rw [Real.sqrt_mul (hW_nn 1)]
        have hne : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        have hexp : (√(W 1) / √2 - √2 * √(W 2)) ^ 2 =
            W 1 / 2 - 2 * (√(W 1) * √(W 2)) + 2 * W 2 := by
          rw [sub_sq, div_pow, h2sq, mul_pow, h2sq, hW1, hW2]; field_simp [hne]
        linarith
      have hstep1 : 2 / 3 * √(W 1 * W 2) ≤ (1 / 6 : ℝ) * W 1 + (2 / 3 : ℝ) * W 2 := by linarith
      exact hs.trans hstep1
    · simp only [h2, h3, ↓reduceIte, mul_add, add_mul, sum_add_distrib, ite_mul, mul_ite, mul_one,
        mul_zero, zero_mul]
      rw [sum_ite_eq' (Icc 1 m) (r / 2) (fun s => ((r.choose (r / 2) : ℝ))⁻¹ * W s),
        sum_ite_eq' (Icc 1 m) (r - r / 2) (fun s => ((r.choose (r / 2) : ℝ))⁻¹ * W s),
        ite_eq_left (mem_Icc.2 ⟨by omega, by omega⟩),
        ite_eq_left (mem_Icc.2 ⟨by omega, by omega⟩), ← mul_add]
      have hs := single_linear_term_le hp hp1 z (a := r / 2) (b := r - r / 2) (by omega) (by omega)
      rw [show r / 2 + (r - r / 2) = r by omega] at hs
      have ham : 2 * √(W (r / 2) * W (r - r / 2)) ≤ W (r / 2) + W (r - r / 2) := by
        have hsq : 0 ≤ (√(W (r / 2)) - √(W (r - r / 2))) ^ 2 := sq_nonneg _
        rw [Real.sqrt_mul (hW_nn (r / 2))]
        nlinarith [Real.sq_sqrt (hW_nn (r / 2)), Real.sq_sqrt (hW_nn (r - r / 2))]
      have hcpos : (0 : ℝ) ≤ (r.choose (r / 2) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      have hmul : 2 / (r.choose (r / 2) : ℝ) * √(W (r / 2) * W (r - r / 2)) =
          (r.choose (r / 2) : ℝ)⁻¹ * (2 * √(W (r / 2) * W (r - r / 2))) := by ring
      exact hs.trans (by rw [hmul]; exact mul_le_mul_of_nonneg_left ham hcpos)

/-- Linear-term bound in the 1D multilinear `2m`-norm inequality. -/
private theorem one_dim_linear_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) :
    2 * ∑ r ∈ Icc 2 m,
      ((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r ≤
      ∑ s ∈ Icc 1 m, linCoeff s * multilinearBasisTerm p z s := by
  rw [mul_sum]
  refine (sum_le_sum fun r hr =>
    one_dim_linear_term_bound hm hp hp1 z (mem_Icc.1 hr).1 (mem_Icc.1 hr).2).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun s hs => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_linSplitCoeff_le m (mem_Icc.1 hs).1)
    (multilinearBasisTerm_nonneg z s)

/-- Total coefficient bound `alphaSeq s + linCoeff s ≤ (8 / 3)^s` for all `s ≥ 1`. -/
private theorem alphaSeq_add_linCoeff_le {s : ℕ} (hs : 1 ≤ s) :
    alphaSeq s + linCoeff s ≤ (8 / 3 : ℝ) ^ s := by
  by_cases h1 : s = 1
  · subst h1; unfold alphaSeq linCoeff; norm_num
  · by_cases h2 : s = 2
    · subst h2; unfold alphaSeq linCoeff; norm_num
    · have hs3 : 3 ≤ s := by omega
      induction s, hs3 using Nat.le_induction with
      | base => unfold alphaSeq linCoeff; norm_num
      | succ k hk ih =>
        have hk1 : ¬ k ≤ 1 := by omega
        have hkn1 : k ≠ 1 := by omega
        have hkn2 : k ≠ 2 := by omega
        have hsk1 : ¬ k + 1 ≤ 1 := by omega
        have hskn1 : k + 1 ≠ 1 := by omega
        have hskn2 : k + 1 ≠ 2 := by omega
        have ih' := ih (by omega) hkn1 hkn2
        simp only [alphaSeq, linCoeff, hk1, hkn1, hkn2, hsk1, hskn1, hskn2, ↓reduceIte,
          Nat.add_sub_cancel] at ih' ⊢
        have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          cases k with | zero => omega | succ j => simp [pow_succ']
        rw [hpow, pow_succ]
        have hnn : (0 : ℝ) ≤ (8 / 3 : ℝ) ^ k := by positivity
        nlinarith

/-- Splits a sum over `range (m + 1)` into the `0`-th term plus `Icc 1 m`. -/
private theorem sum_range_succ_eq_zero_add_Icc (m : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (m + 1), f r = f 0 + ∑ r ∈ Icc 1 m, f r := by
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; exact mem_Icc.2 ⟨by omega, by have := mem_range.1 hk; omega⟩
  · intro k₁ _ k₂ _ h; dsimp only at h; omega
  · intro r hr
    refine ⟨r - 1, mem_range.2 (by have := mem_Icc.1 hr; omega), ?_⟩
    dsimp only; have := mem_Icc.1 hr; omega
  · intro _ _; rfl

/-- Polynomial expansion of `∏_j (1 + z_j t)²` into degree `0`, `1`, linear `≥ 2`, and quadratic
terms. -/
private theorem prod_one_add_sq_expand {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℝ) (t : ℝ) :
    (∏ j : Fin m, (1 + z j * t) ^ 2) =
      1 + 2 * t * elemSym z 1 + 2 * ∑ r ∈ Icc 2 m, t ^ r * elemSym z r +
        ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m, t ^ (r + l) * elemSym z r * elemSym z l := by
  rw [Finset.prod_pow, prod_one_add_mul_eq_sum_elemSym, sum_range_succ_eq_zero_add_Icc,
    elemSym_zero, pow_zero, mul_one]
  have hsplit2 : ∑ r ∈ Icc 1 m, elemSym z r * t ^ r =
      t * elemSym z 1 + ∑ r ∈ Icc 2 m, t ^ r * elemSym z r := by
    have h1 : Icc 1 m = insert 1 (Icc 2 m) := by ext r; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp)]
    congr 1
    · rw [pow_one, mul_comm]
    · exact sum_congr rfl fun r _ => mul_comm _ _
  have hsq : (1 + ∑ r ∈ Icc 1 m, elemSym z r * t ^ r) ^ 2 =
      1 + 2 * (∑ r ∈ Icc 1 m, elemSym z r * t ^ r) +
        (∑ r ∈ Icc 1 m, elemSym z r * t ^ r) * (∑ l ∈ Icc 1 m, elemSym z l * t ^ l) := by ring
  have hquad : (∑ r ∈ Icc 1 m, elemSym z r * t ^ r) * (∑ l ∈ Icc 1 m, elemSym z l * t ^ l) =
      ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m, t ^ (r + l) * elemSym z r * elemSym z l := by
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [pow_add]; ring
  rw [hsq, hquad, hsplit2]; ring

/-- 1D multilinear `2m`-norm inequality in unit form (`a_j = 1`). -/
private theorem one_dim_multilinear_unit {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) :
    (1 - p) * (∏ j : Fin m, (1 + z j * biasedBasis p false) ^ 2) +
      p * (∏ j : Fin m, (1 + z j * biasedBasis p true) ^ 2) ≤
      ∑ s ∈ range (m + 1), multilinearWeight m p s * elemSym (fun j => z j ^ 2) s := by
  rw [prod_one_add_sq_expand hm z (biasedBasis p false),
    prod_one_add_sq_expand hm z (biasedBasis p true)]
  have h1m := biasedBasis_mean p
  have hlhs_eq :
      (1 - p) * (1 + 2 * biasedBasis p false * elemSym z 1 +
          2 * ∑ r ∈ Icc 2 m, biasedBasis p false ^ r * elemSym z r +
          ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
            biasedBasis p false ^ (r + l) * elemSym z r * elemSym z l) +
      p * (1 + 2 * biasedBasis p true * elemSym z 1 +
          2 * ∑ r ∈ Icc 2 m, biasedBasis p true ^ r * elemSym z r +
          ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
            biasedBasis p true ^ (r + l) * elemSym z r * elemSym z l) =
      1 + 2 * ∑ r ∈ Icc 2 m,
          ((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r +
        ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
          ((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
            elemSym z r * elemSym z l := by
    have hlin : (1 - p) * (2 * ∑ r ∈ Icc 2 m, biasedBasis p false ^ r * elemSym z r) +
        p * (2 * ∑ r ∈ Icc 2 m, biasedBasis p true ^ r * elemSym z r) =
        2 * ∑ r ∈ Icc 2 m,
          ((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r := by
      rw [← mul_assoc, ← mul_assoc, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    have hq : (1 - p) * (∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
          biasedBasis p false ^ (r + l) * elemSym z r * elemSym z l) +
        p * (∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
          biasedBasis p true ^ (r + l) * elemSym z r * elemSym z l) =
        ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
          ((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
            elemSym z r * elemSym z l := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    have h0 : (1 - p) * (1 + 2 * biasedBasis p false * elemSym z 1) +
        p * (1 + 2 * biasedBasis p true * elemSym z 1) = 1 := by
      calc _ = 1 + 2 * elemSym z 1 *
            ((1 - p) * biasedBasis p false + p * biasedBasis p true) := by ring
        _ = 1 := by rw [h1m]; ring
    linarith
  rw [hlhs_eq]
  have hbound := add_le_add (add_le_add (le_refl (1 : ℝ)) (one_dim_linear_bound hm hp hp1 z))
    (one_dim_quad_bound hm hp hp1 z)
  refine hbound.trans ?_
  rw [sum_range_succ_eq_zero_add_Icc, elemSym_zero, multilinearWeight, ite_eq_left rfl, mul_one,
    add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun s hs => ?_)
  have hcoef := alphaSeq_add_linCoeff_le (mem_Icc.1 hs).1
  have hWnn := multilinearBasisTerm_nonneg (p := p) z s
  calc linCoeff s * multilinearBasisTerm p z s + alphaSeq s * multilinearBasisTerm p z s
      = (alphaSeq s + linCoeff s) * multilinearBasisTerm p z s := by ring
    _ ≤ (8 / 3 : ℝ) ^ s * multilinearBasisTerm p z s := mul_le_mul_of_nonneg_right hcoef hWnn
    _ = multilinearWeight m p s * elemSym (fun j => z j ^ 2) s := by
        unfold multilinearWeight multilinearBasisTerm
        rw [ite_eq_right (show s ≠ 0 by have := (mem_Icc.1 hs).1; omega), mul_pow]; ring

/-- 1D multilinear `2m`-norm inequality when every `a j ≠ 0`. -/
private theorem one_dim_multilinear_bound_nonzero {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (a b : Fin m → ℝ) (ha : ∀ j, a j ≠ 0) :
    (1 - p) * (∏ j : Fin m, (a j + b j * biasedBasis p false) ^ 2) +
      p * (∏ j : Fin m, (a j + b j * biasedBasis p true) ^ 2) ≤
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, a j ^ 2) * (∏ j ∈ I, b j ^ 2) := by
  let z : Fin m → ℝ := fun j => b j / a j
  have hprod_a : 0 ≤ ∏ j : Fin m, a j ^ 2 := prod_nonneg fun j _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (one_dim_multilinear_unit hm hp hp1 z) hprod_a
  have hlhs (c : ℝ) : (∏ j : Fin m, a j ^ 2) * (∏ j : Fin m, (1 + z j * c) ^ 2) =
      ∏ j : Fin m, (a j + b j * c) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← mul_pow]; congr 1; unfold z; field_simp [ha j]
  have hrhs : (∏ j : Fin m, a j ^ 2) *
      (∑ s ∈ range (m + 1), multilinearWeight m p s * elemSym (fun j => z j ^ 2) s) =
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, a j ^ 2) * (∏ j ∈ I, b j ^ 2) := by
    rw [mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin m))))
      (t := range (m + 1)) (g := Finset.card) (fun I _ => mem_range.2 (Nat.lt_succ_of_le (by
        simpa using I.card_le_univ)))]
    refine sum_congr rfl fun s _ => ?_
    unfold elemSym
    rw [mul_sum, mul_sum]
    refine sum_congr (by ext I; simp [Finset.mem_powersetCard]) fun I hI => ?_
    have hcard : I.card = s := (mem_filter.1 hI).2
    rw [hcard]
    have hsplit : ∏ j : Fin m, a j ^ 2 = (∏ j ∈ Iᶜ, a j ^ 2) * (∏ j ∈ I, a j ^ 2) := by
      rw [Finset.prod_compl_mul_prod]
    have hcancel : (∏ j ∈ I, a j ^ 2) * (∏ j ∈ I, z j ^ 2) = ∏ j ∈ I, b j ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      exact prod_congr rfl fun j _ => by unfold z; rw [div_pow]; field_simp [ha j]
    calc (∏ j : Fin m, a j ^ 2) * (multilinearWeight m p s * ∏ j ∈ I, z j ^ 2)
        = multilinearWeight m p s * (∏ j ∈ Iᶜ, a j ^ 2) *
            ((∏ j ∈ I, a j ^ 2) * (∏ j ∈ I, z j ^ 2)) := by rw [hsplit]; ring
      _ = _ := by rw [hcancel]
  rw [mul_add, ← mul_assoc, mul_comm (∏ j : Fin m, a j ^ 2) (1 - p), mul_assoc, hlhs,
    ← mul_assoc, mul_comm (∏ j : Fin m, a j ^ 2) p, mul_assoc, hlhs, hrhs] at h1
  exact h1

/-- 1D multilinear `2m`-norm inequality for arbitrary `a, b : Fin m → ℝ`. -/
private theorem one_dim_multilinear_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (a b : Fin m → ℝ) :
    (1 - p) * (∏ j : Fin m, (a j + b j * biasedBasis p false) ^ 2) +
      p * (∏ j : Fin m, (a j + b j * biasedBasis p true) ^ 2) ≤
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, a j ^ 2) * (∏ j ∈ I, b j ^ 2) := by
  let aε : ℝ → Fin m → ℝ := fun ε j => if a j = 0 then ε else a j
  have hcont (j : Fin m) : Continuous (fun ε => aε ε j) := by
    unfold aε
    by_cases hj : a j = 0
    · simp only [hj, ↓reduceIte]; exact continuous_id
    · simp only [hj, ↓reduceIte]; exact continuous_const
  have ha0 (j : Fin m) : aε 0 j = a j := by
    unfold aε; split_ifs with hj <;> [exact hj.symm; rfl]
  have hlhs_c : Continuous (fun ε =>
      (1 - p) * (∏ j : Fin m, (aε ε j + b j * biasedBasis p false) ^ 2) +
        p * (∏ j : Fin m, (aε ε j + b j * biasedBasis p true) ^ 2)) :=
    (continuous_const.mul (continuous_finsetProd _ fun j _ =>
        ((hcont j).add continuous_const).pow 2)).add
      (continuous_const.mul (continuous_finsetProd _ fun j _ =>
        ((hcont j).add continuous_const).pow 2))
  have hrhs_c : Continuous (fun ε =>
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, aε ε j ^ 2) * (∏ j ∈ I, b j ^ 2)) :=
    continuous_finsetSum _ fun I _ =>
      (continuous_const.mul (continuous_finsetProd _ fun j _ => (hcont j).pow 2)).mul
        continuous_const
  have hlhs_t := (hlhs_c.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hrhs_t := (hrhs_c.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 - p) * (∏ j : Fin m, (aε ε j + b j * biasedBasis p false) ^ 2) +
        p * (∏ j : Fin m, (aε ε j + b j * biasedBasis p true) ^ 2) ≤
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, aε ε j ^ 2) * (∏ j ∈ I, b j ^ 2) :=
    eventually_nhdsWithin_of_forall fun ε hε =>
      one_dim_multilinear_bound_nonzero hm hp hp1 (aε ε) b fun j => by
        unfold aε; split_ifs with hj
        · exact ne_of_gt hε
        · exact hj
  have hlim := le_of_tendsto_of_tendsto hlhs_t hrhs_t hev
  simpa only [ha0] using hlim

/-- Relabels the split multilinear sum on `Fin (n + 1)` into the unified `Fin (n + 1)` index. -/
private theorem multilinear_fin_succ_relabel {m n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : Fin m → (Fin (n + 1) → Bool) → ℝ) :
    let fSub : Finset (Fin m) → Fin m → (Fin n → Bool) → ℝ :=
      fun I j => if j ∈ I then biasedSplitOne p (f j) else biasedSplitZero p (f j)
    ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        ∑ S' : Fin m → Finset (Fin n),
          (∏ i : Fin n, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S' j).card) *
            ∏ j : Fin m, biasedFourierCoeff p (fSub I j) (S' j) ^ 2 =
      ∑ S : Fin m → Finset (Fin (n + 1)),
        (∏ i : Fin (n + 1), multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, biasedFourierCoeff p (f j) (S j) ^ 2 := by
  intro fSub
  let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun A => A.map (Fin.succEmb n)
  let cons : Finset (Fin n) → Finset (Fin (n + 1)) := fun A => insert 0 (lift A)
  have hmem_lift (A : Finset (Fin n)) (k : Fin n) : k.succ ∈ lift A ↔ k ∈ A := by
    simp [lift]
  have hmem_cons (A : Finset (Fin n)) (k : Fin n) : k.succ ∈ cons A ↔ k ∈ A := by
    simp [cons, lift]
  simp_rw [mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun p' : Finset (Fin m) × (Fin m → Finset (Fin n)) =>
    fun j => if j ∈ p'.1 then cons (p'.2 j) else lift (p'.2 j))
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro p₁ _ p₂ _ heq
    have hI : p₁.1 = p₂.1 := by
      ext j
      have hj : (if j ∈ p₁.1 then cons (p₁.2 j) else lift (p₁.2 j)) =
          (if j ∈ p₂.1 then cons (p₂.2 j) else lift (p₂.2 j)) := congrFun heq j
      have h0 (q : Finset (Fin m) × (Fin m → Finset (Fin n))) :
          (0 : Fin (n + 1)) ∈ (if j ∈ q.1 then cons (q.2 j) else lift (q.2 j)) ↔ j ∈ q.1 := by
        by_cases h : j ∈ q.1 <;> simp [h, cons, lift]
      rw [← h0 p₁, ← h0 p₂, hj]
    have hS : p₁.2 = p₂.2 := by
      funext j; ext i
      have hj := Finset.ext_iff.1 (congrFun heq j) i.succ
      by_cases h : j ∈ p₁.1
      · simpa [h, hI ▸ h, cons, lift] using hj
      · simpa [h, hI ▸ h, lift] using hj
    exact Prod.ext hI hS
  · intro S _
    refine ⟨(univ.filter fun j : Fin m => (0 : Fin (n + 1)) ∈ S j,
      fun j => (S j).preimage Fin.succ (Fin.succ_injective n).injOn), mem_univ _, ?_⟩
    funext j; ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · by_cases h0 : (0 : Fin (n + 1)) ∈ S j <;> simp [h0, cons, lift]
    · by_cases h0 : (0 : Fin (n + 1)) ∈ S j
      · simp only [h0, mem_filter, mem_univ, true_and, ↓reduceIte, hmem_cons, Finset.mem_preimage]
      · simp only [h0, mem_filter, mem_univ, true_and, ↓reduceIte, hmem_lift, Finset.mem_preimage]
  · intro ⟨I, S'⟩ _
    have h0card : (univ.filter fun j : Fin m =>
        (0 : Fin (n + 1)) ∈ (if j ∈ I then cons (S' j) else lift (S' j))) = I := by
      ext j; by_cases h : j ∈ I <;> simp [h, cons, lift]
    have hsucc (i : Fin n) : (univ.filter fun j : Fin m =>
        i.succ ∈ (if j ∈ I then cons (S' j) else lift (S' j))) =
        univ.filter fun j : Fin m => i ∈ S' j := by
      ext j; by_cases h : j ∈ I <;> simp [h, hmem_cons, hmem_lift]
    have hfc (j : Fin m) : biasedFourierCoeff p (fSub I j) (S' j) =
        biasedFourierCoeff p (f j) (if j ∈ I then cons (S' j) else lift (S' j)) := by
      by_cases h : j ∈ I
      · simp only [fSub, h, ↓reduceIte]
        exact biasedFourierCoeff_biasedSplitOne hp hp1 (f j) (S' j)
      · simp only [fSub, h, ↓reduceIte]
        exact biasedFourierCoeff_biasedSplitZero hp hp1 (f j) (S' j)
    rw [Fin.prod_univ_succ, h0card]
    simp_rw [hsucc, hfc]
    ring

/-- Induction on `Fin n` for the multilinear `2`-to-`2m` `p`-biased inequality. -/
private theorem multilinear_two_to_2m_fin {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ (n : ℕ) (f : Fin m → (Fin n → Bool) → ℝ),
      bernoulliAverage p (fun x => ∏ j : Fin m, f j x ^ 2) ≤
        ∑ S : Fin m → Finset (Fin n),
          (∏ i : Fin n, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
            ∏ j : Fin m, biasedFourierCoeff p (f j) (S j) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro f
    have hfun : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    have hS : (univ : Finset (Fin m → Finset (Fin 0))) = {fun _ => ∅} := by
      ext S; simp [funext_iff, Finset.eq_empty_of_isEmpty]
    rw [hS, sum_singleton]
    simp only [Finset.univ_eq_empty, prod_empty, one_mul, biasedFourierCoeff_empty,
      bernoulliAverage, hfun, sum_singleton, bernoulliWeight]
    exact le_rfl
  | succ n ih =>
    intro f
    let fSub : Finset (Fin m) → Fin m → (Fin n → Bool) → ℝ :=
      fun I j => if j ∈ I then biasedSplitOne p (f j) else biasedSplitZero p (f j)
    have hstep : bernoulliAverage p (fun x => ∏ j : Fin m, f j x ^ 2) ≤
        ∑ I : Finset (Fin m), multilinearWeight m p I.card *
          bernoulliAverage p (fun x => ∏ j : Fin m, fSub I j x ^ 2) := by
      rw [bernoulliAverage_cons]
      simp_rw [biasedSplit_decomp hp hp1]
      rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
      simp_rw [← bernoulliAverage_const_mul]
      rw [← bernoulliAverage_sum]
      refine bernoulliAverage_mono hp.le hp1.le fun x => ?_
      have h1d := one_dim_multilinear_bound hm hp hp1
        (fun j => biasedSplitZero p (f j) x) (fun j => biasedSplitOne p (f j) x)
      have hlhs :
          (1 - p) * (∏ j : Fin m,
              (biasedSplitZero p (f j) x + biasedBasis p false * biasedSplitOne p (f j) x) ^ 2) +
            p * (∏ j : Fin m,
              (biasedSplitZero p (f j) x + biasedBasis p true * biasedSplitOne p (f j) x) ^ 2) =
          (1 - p) * (∏ j : Fin m,
              (biasedSplitZero p (f j) x + biasedSplitOne p (f j) x * biasedBasis p false) ^ 2) +
            p * (∏ j : Fin m,
              (biasedSplitZero p (f j) x + biasedSplitOne p (f j) x * biasedBasis p true) ^ 2) := by
        congr 1 <;> (congr 1; exact prod_congr rfl fun j _ => by ring)
      rw [hlhs]
      refine h1d.trans (le_of_eq (sum_congr rfl fun I _ => ?_))
      rw [mul_assoc]; congr 1
      rw [← Finset.prod_compl_mul_prod I (fun j => fSub I j x ^ 2)]
      congr 1
      · exact prod_congr rfl fun j hj => by simp [fSub, Finset.mem_compl.1 hj]
      · exact prod_congr rfl fun j hj => by simp [fSub, hj]
    have hih := hstep.trans (sum_le_sum fun I _ =>
      mul_le_mul_of_nonneg_left (ih (fSub I)) (multilinearWeight_pos (by omega) hp hp1 _).le)
    exact hih.trans (le_of_eq (multilinear_fin_succ_relabel hp hp1 f))

/-- **Multilinear `2`-to-`2m` `p`-biased inequality**: for `m ≥ 2`, `0 < p < 1`, and any
`f : Fin m → (ι → Bool) → ℝ`,
`𝔼_p[∏_j f_j²] ≤ ∑_{S_1, …, S_m} (∏_i w_{mult_i(S)}) ∏_j (f̂_j)_p(S_j)²`. -/
theorem multilinear_two_to_2m {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : Fin m → (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => ∏ j : Fin m, f j x ^ 2) ≤
      ∑ S : Fin m → Finset ι,
        (∏ i : ι, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, biasedFourierCoeff p (f j) (S j) ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f' : Fin m → (Fin (Fintype.card ι) → Bool) → ℝ :=
    fun j x => f j (fun i => x (e.symm i))
  have hlhs : bernoulliAverage p (fun x => ∏ j : Fin m, f j x ^ 2) =
      bernoulliAverage p (fun x => ∏ j : Fin m, f' j x ^ 2) :=
    (bernoulliAverage_reindex e p (fun x => ∏ j : Fin m, f j x ^ 2)).symm
  rw [hlhs]
  refine (multilinear_two_to_2m_fin hm hp hp1 (Fintype.card ι) f').trans (le_of_eq ?_)
  refine Finset.sum_nbij (fun S : Fin m → Finset (Fin (Fintype.card ι)) =>
      fun j => (S j).map e.toEmbedding) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro S₁ _ S₂ _ heq
    funext j; ext i
    simpa using Finset.ext_iff.1 (congrFun heq j) (e i)
  · intro T _
    refine ⟨fun j => (T j).map e.symm.toEmbedding, mem_univ _, ?_⟩
    funext j; ext i; simp
  · intro S _
    congr 1
    · rw [← e.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      congr 2; ext j; simp
    · refine prod_congr rfl fun j _ => ?_
      have hU : ((S j).map e.toEmbedding).map e.symm.toEmbedding = S j := by ext i; simp
      have hfc := biasedFourierCoeff_reindex e p (f j) ((S j).map e.toEmbedding)
      rw [hU] at hfc; rw [hfc]

/-- Peel weight `w_j(s)` in the `r`-global `2`-to-`2m` bootstrap. -/
private noncomputable def peelWeight (m : ℕ) (p ρ r : ℝ) (j s : ℕ) : ℝ :=
  let η := (8 / 3 : ℝ) * m * ρ ^ 2
  let θ := max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)
  if s = 0 then 1 else (1 + θ) ^ (m - j) * (ρ ^ (2 * s) * multilinearWeight m p s)

/-- Positivity and consecutive-ratio bounds on `peelWeight`. -/
private theorem peelWeight_bounds {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m)
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1) :
    peelWeight m p ρ r (k + 1) 1 ≤ 1 ∧
    (∀ s, 1 ≤ s → peelWeight m p ρ r (k + 1) (s + 1) / peelWeight m p ρ r (k + 1) s ≤
      1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1)) ∧
    (∀ j s, 0 < peelWeight m p ρ r j s) := by
  set η := (8 / 3 : ℝ) * m * ρ ^ 2
  set δ := max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1)
  set θ := δ * (p * (1 - p) * r ^ 2)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hη : 0 < η := by positivity
  have hδ : 0 ≤ δ := le_max_left _ _
  have hθ : 0 ≤ θ := mul_nonneg hδ (mul_nonneg (mul_pos hp (by linarith)).le (sq_nonneg r))
  refine ⟨?_, ?_, ?_⟩
  · have hw1 : peelWeight m p ρ r (k + 1) 1 = η * (1 + θ) ^ (m - (k + 1)) := by
      unfold peelWeight multilinearWeight
      simp only [one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        show 2 * 1 - 2 = 0 by norm_num, pow_zero, mul_one]; ring
    rw [hw1]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hη.le).trans hcrit
  · intro s hs
    have hs0 : s ≠ 0 := by omega
    have h1θ : (0 : ℝ) < (1 + θ) ^ (m - (k + 1)) := by positivity
    have hM : 0 < biasedMaxAbs p := lt_of_lt_of_le one_pos (one_le_biasedMaxAbs hp hp1)
    have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have hspos : (0 : ℝ) < (s + 1 : ℕ) := by positivity
    have hMstep : biasedMaxAbs p ^ (2 * (s + 1) - 2) =
        biasedMaxAbs p ^ (2 * s - 2) * biasedMaxAbs p ^ 2 := by
      rw [← pow_add, show (2 * s - 2) + 2 = 2 * (s + 1) - 2 by omega]
    have hρstep : ρ ^ (2 * (s + 1)) = ρ ^ (2 * s) * ρ ^ 2 := by
      rw [← pow_add, show 2 * s + 2 = 2 * (s + 1) by omega]
    have hrew : peelWeight m p ρ r (k + 1) (s + 1) / peelWeight m p ρ r (k + 1) s =
        η * biasedMaxAbs p ^ 2 / (s + 1 : ℕ) := by
      unfold peelWeight multilinearWeight η
      simp only [Nat.succ_ne_zero, hs0, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul,
        hMstep, hρstep, pow_succ]
      have hne1 : ρ ^ (2 * s) ≠ 0 := (pow_pos hρ _).ne'
      have hne2 : ((8 / 3 : ℝ) * m) ^ s ≠ 0 := by positivity
      have hne3 : biasedMaxAbs p ^ (2 * s - 2) ≠ 0 := (pow_pos hM _).ne'
      field_simp [h1θ.ne', hfac.ne', hspos.ne', hne1, hne2, hne3]
    rw [hrew]
    have hdiv : η * biasedMaxAbs p ^ 2 / (s + 1 : ℕ) ≤ η * biasedMaxAbs p ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ s + 1))
    exact hdiv.trans (by unfold δ; linarith [le_max_right (0 : ℝ) (η * biasedMaxAbs p ^ 2 / 2 - 1)])
  · intro j s
    unfold peelWeight; split_ifs
    · exact one_pos
    · have := multilinearWeight_pos (by omega : 1 ≤ m) hp hp1 s; positivity

/-- Inner peeling sum bound for a fixed multiplicity profile `mult : ι → ℕ`. -/
private theorem peel_inner_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hδ : 0 ≤ δ) {w : ℕ → ℝ}
    (hw_pos : ∀ s, 0 < w s) (hw0 : w 0 = 1) (hw1 : w 1 ≤ 1)
    (hratio : ∀ s, 1 ≤ s → w (s + 1) / w s ≤ 1 + δ)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) (mult : ι → ℕ) :
    let U : Finset ι := univ.filter fun i : ι => 1 ≤ mult i
    ∑ T : Finset ι, (∏ i ∈ T, (w (mult i + 1) / w (mult i))) * biasedFourierCoeff p g T ^ 2 ≤
      bernoulliAverage p (fun x => g x ^ 2) * (1 + δ * (p * (1 - p) * r ^ 2)) ^ U.card := by
  intro U
  set θ := δ * (p * (1 - p) * r ^ 2)
  have hterm_le (T : Finset ι) :
      ∏ i ∈ T, (w (mult i + 1) / w (mult i)) ≤ (1 + δ) ^ (T ∩ U).card := by
    rw [← Finset.prod_inter_mul_prod_sdiff T U]
    have h1 : ∏ i ∈ T ∩ U, (w (mult i + 1) / w (mult i)) ≤ (1 + δ) ^ (T ∩ U).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => div_nonneg (hw_pos _).le (hw_pos _).le)
        (fun i hi => hratio (mult i) (mem_filter.1 (mem_inter.1 hi).2).2)
    have h2 : ∏ i ∈ T \ U, (w (mult i + 1) / w (mult i)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ => div_nonneg (hw_pos _).le (hw_pos _).le) fun i hi => ?_
      have hm0' : mult i = 0 := by
        have := (mem_sdiff.1 hi).2; simp only [U, mem_filter, mem_univ, true_and] at this; omega
      rw [hm0', zero_add, hw0, div_one]; exact hw1
    exact mul_le_of_le_one_right (pow_nonneg (by linarith) _) h2 |>.trans'
      (mul_le_mul_of_nonneg_right h1
        (prod_nonneg fun i _ => div_nonneg (hw_pos _).le (hw_pos _).le))
  have hpow (x : ℝ) (A : Finset ι) : (1 + x) ^ A.card = ∑ R ∈ A.powerset, x ^ R.card := by
    rw [show (1 + x) ^ A.card = ∏ _i ∈ A, (x + 1) by rw [add_comm, Finset.prod_const],
      Finset.prod_add]
    exact sum_congr rfl fun R _ => by simp only [prod_const, one_pow, mul_one]
  calc ∑ T : Finset ι, (∏ i ∈ T, (w (mult i + 1) / w (mult i))) * biasedFourierCoeff p g T ^ 2
      ≤ ∑ T : Finset ι, (1 + δ) ^ (T ∩ U).card * biasedFourierCoeff p g T ^ 2 :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hterm_le T) (sq_nonneg _)
    _ = ∑ T : Finset ι, ∑ R ∈ U.powerset,
          if R ⊆ T then δ ^ R.card * biasedFourierCoeff p g T ^ 2 else 0 := by
        refine sum_congr rfl fun T _ => ?_
        rw [hpow, sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ (fun R _ => rfl)
        ext R; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]; tauto
    _ = ∑ R ∈ U.powerset, δ ^ R.card * ∑ T with R ⊆ T, biasedFourierCoeff p g T ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun R _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, mul_sum]
    _ ≤ ∑ R ∈ U.powerset, δ ^ R.card *
          ((p * (1 - p) * r ^ 2) ^ R.card * bernoulliAverage p (fun x => g x ^ 2)) :=
        sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
          (sum_biasedFourierCoeff_sq_le_of_isGlobal hp hp1 hg R) (pow_nonneg hδ _)
    _ = bernoulliAverage p (fun x => g x ^ 2) * (1 + θ) ^ U.card := by
        rw [hpow θ U, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        unfold θ; rw [← mul_assoc, mul_comm _ (bernoulliAverage p _), ← mul_pow]

/-- Peeling step `k → k + 1` in the `r`-global `2`-to-`2m` bootstrap. -/
private theorem global_two_to_2m_peel_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m)
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1) :
    ∑ S : Fin (k + 1) → Finset ι,
        (∏ i : ι, peelWeight m p ρ r (k + 1) (univ.filter fun j : Fin (k + 1) => i ∈ S j).card) *
          ∏ j : Fin (k + 1), biasedFourierCoeff p g (S j) ^ 2 ≤
      bernoulliAverage p (fun x => g x ^ 2) *
        ∑ S : Fin k → Finset ι,
          (∏ i : ι, peelWeight m p ρ r k (univ.filter fun j : Fin k => i ∈ S j).card) *
            ∏ j : Fin k, biasedFourierCoeff p g (S j) ^ 2 := by
  set w := peelWeight m p ρ r
  set δ := max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1)
  set θ := δ * (p * (1 - p) * r ^ 2)
  obtain ⟨hA_le, hratio, hw_pos⟩ := peelWeight_bounds hm hk1 hkm hp hp1 hρ hcrit
  let consFin : Finset ι → (Fin k → Finset ι) → (Fin (k + 1) → Finset ι) :=
    fun T S' => Fin.cons (α := fun _ => Finset ι) T S'
  have hsplit_sum : ∑ S : Fin (k + 1) → Finset ι,
        (∏ i : ι, w (k + 1) (univ.filter fun j : Fin (k + 1) => i ∈ S j).card) *
          ∏ j : Fin (k + 1), biasedFourierCoeff p g (S j) ^ 2 =
      ∑ S' : Fin k → Finset ι, ∑ T : Finset ι,
        (∏ i : ι, w (k + 1) (univ.filter fun j : Fin (k + 1) => i ∈ consFin T S' j).card) *
          (biasedFourierCoeff p g T ^ 2 * ∏ j : Fin k, biasedFourierCoeff p g (S' j) ^ 2) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun S => (fun j => S j.succ, S 0)) (fun _ _ => mem_univ _)
      (fun S₁ _ S₂ _ h => by
        funext j
        refine Fin.cases (congrArg Prod.snd h) (fun l => congrFun (congrArg Prod.fst h) l) j)
      (fun ⟨S', T⟩ _ => ⟨consFin T S', mem_univ _, by ext j <;> simp [consFin]⟩)
      (fun S _ => by
        have hcons : consFin (S 0) (fun j => S j.succ) = S := by
          funext j; refine Fin.cases rfl (fun l => rfl) j
        rw [hcons, Fin.prod_univ_succ])
  rw [hsplit_sum, mul_sum]
  refine sum_le_sum fun S' _ => ?_
  let mult : ι → ℕ := fun i => (univ.filter fun j : Fin k => i ∈ S' j).card
  let U : Finset ι := univ.filter fun i : ι => 1 ≤ mult i
  have hmult_cons (T : Finset ι) (i : ι) :
      (univ.filter fun j : Fin (k + 1) => i ∈ consFin T S' j).card =
        mult i + if i ∈ T then 1 else 0 := by
    have hcard := Fin.sum_univ_succ
      (fun j : Fin (k + 1) => if i ∈ consFin T S' j then (1 : ℕ) else 0)
    simp only [Finset.sum_boole, Nat.cast_id, consFin, Fin.cons_zero, Fin.cons_succ] at hcard
    change (univ.filter fun j : Fin (k + 1) => i ∈ consFin T S' j).card = _
    rw [hcard]; unfold mult; split_ifs <;> omega
  have hprod_factor (T : Finset ι) :
      ∏ i : ι, w (k + 1) (univ.filter fun j : Fin (k + 1) => i ∈ consFin T S' j).card =
        (∏ i : ι, w (k + 1) (mult i)) * ∏ i ∈ T, (w (k + 1) (mult i + 1) / w (k + 1) (mult i)) := by
    simp_rw [hmult_cons]
    have hite : ∏ i ∈ T, (w (k + 1) (mult i + 1) / w (k + 1) (mult i)) =
        ∏ i : ι, if i ∈ T then w (k + 1) (mult i + 1) / w (k + 1) (mult i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [hite, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact (mul_div_cancel₀ _ (hw_pos _ _).ne').symm
    · rw [add_zero, mul_one]
  have hinner := peel_inner_sum_le hp hp1 (le_max_left _ _) (hw_pos (k + 1))
    (by simp [peelWeight]) hA_le hratio hg mult
  have hmerge : (∏ i : ι, w (k + 1) (mult i)) * (1 + θ) ^ U.card = ∏ i : ι, w k (mult i) := by
    rw [show (1 + θ) ^ U.card = ∏ i : ι, if 1 ≤ mult i then 1 + θ else 1 by
      rw [← Finset.prod_filter, Finset.prod_const], ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h0 : mult i = 0
    · simp [h0, w, peelWeight]
    · have h1 : 1 ≤ mult i := by omega
      simp only [h1, ↓reduceIte, w, peelWeight, h0]
      change ((1 + θ) ^ (m - (k + 1)) *
          (ρ ^ (2 * mult i) * multilinearWeight m p (mult i))) * (1 + θ) =
        (1 + θ) ^ (m - k) * (ρ ^ (2 * mult i) * multilinearWeight m p (mult i))
      rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ, mul_right_comm]
  have hprod_nn : 0 ≤ (∏ i : ι, w (k + 1) (mult i)) *
      ∏ j : Fin k, biasedFourierCoeff p g (S' j) ^ 2 :=
    mul_nonneg (prod_nonneg fun i _ => (hw_pos _ _).le) (prod_nonneg fun j _ => sq_nonneg _)
  calc ∑ T : Finset ι,
        (∏ i : ι, w (k + 1) (univ.filter fun j : Fin (k + 1) => i ∈ consFin T S' j).card) *
          (biasedFourierCoeff p g T ^ 2 * ∏ j : Fin k, biasedFourierCoeff p g (S' j) ^ 2)
      = ((∏ i : ι, w (k + 1) (mult i)) * ∏ j : Fin k, biasedFourierCoeff p g (S' j) ^ 2) *
          ∑ T : Finset ι, (∏ i ∈ T, (w (k + 1) (mult i + 1) / w (k + 1) (mult i))) *
            biasedFourierCoeff p g T ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun T _ => ?_; rw [hprod_factor]; ring
    _ ≤ ((∏ i : ι, w (k + 1) (mult i)) * ∏ j : Fin k, biasedFourierCoeff p g (S' j) ^ 2) *
          (bernoulliAverage p (fun x => g x ^ 2) * (1 + θ) ^ U.card) :=
        mul_le_mul_of_nonneg_left hinner hprod_nn
    _ = bernoulliAverage p (fun x => g x ^ 2) *
          ((∏ i : ι, w k (mult i)) * ∏ j : Fin k, biasedFourierCoeff p g (S' j) ^ 2) := by
        rw [← hmerge]; ring

/-- Rewrites the `m`-fold damped multilinear sum into `peelWeight m p ρ r m`. -/
private theorem global_two_to_2m_rewrite_m {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (p ρ r : ℝ) (g : (ι → Bool) → ℝ) :
    ∑ S : Fin m → Finset ι,
        (∏ i : ι, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, (ρ ^ (S j).card * biasedFourierCoeff p g (S j)) ^ 2 =
      ∑ S : Fin m → Finset ι,
        (∏ i : ι, peelWeight m p ρ r m (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, biasedFourierCoeff p g (S j) ^ 2 := by
  refine sum_congr rfl fun S _ => ?_
  have hcard_sum : ∑ j : Fin m, (S j).card =
      ∑ i : ι, (univ.filter fun j : Fin m => i ∈ S j).card := by
    have h1 (j : Fin m) : (S j).card = ∑ i : ι, if i ∈ S j then 1 else 0 := by simp
    simp_rw [h1]; rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp
  have hprod_rho : ∏ j : Fin m, (ρ ^ (S j).card * biasedFourierCoeff p g (S j)) ^ 2 =
      (∏ i : ι, ρ ^ (2 * (univ.filter fun j : Fin m => i ∈ S j).card)) *
        ∏ j : Fin m, biasedFourierCoeff p g (S j) ^ 2 := by
    simp_rw [mul_pow, ← pow_mul, mul_comm _ 2]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcard_sum]
  rw [hprod_rho, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  unfold peelWeight
  by_cases h0 : (univ.filter fun j : Fin m => i ∈ S j).card = 0
  · simp [h0, multilinearWeight]
  · simp only [h0, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]; ring

/-- Base case `k = 1` of the `r`-global `2`-to-`2m` bootstrap. -/
private theorem global_two_to_2m_base_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1)
    (g : (ι → Bool) → ℝ) :
    ∑ S : Fin 1 → Finset ι,
        (∏ i : ι, peelWeight m p ρ r 1 (univ.filter fun j : Fin 1 => i ∈ S j).card) *
          ∏ j : Fin 1, biasedFourierCoeff p g (S j) ^ 2 ≤
      bernoulliAverage p (fun x => g x ^ 2) := by
  have hA1 : peelWeight m p ρ r 1 1 ≤ 1 := by
    have hw1 : peelWeight m p ρ r 1 1 = (8 / 3 : ℝ) * m * ρ ^ 2 *
        (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) *
          (p * (1 - p) * r ^ 2)) ^ (m - 1) := by
      unfold peelWeight multilinearWeight
      simp only [one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        show 2 * 1 - 2 = 0 by norm_num, pow_zero, mul_one]; ring
    exact hw1 ▸ hcrit
  have hA1_nn : 0 ≤ peelWeight m p ρ r 1 1 := by
    unfold peelWeight; simp only [one_ne_zero, ↓reduceIte]
    have := multilinearWeight_pos (by omega : 1 ≤ m) hp hp1 1
    have : 0 ≤ max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) *
        (p * (1 - p) * r ^ 2) :=
      mul_nonneg (le_max_left _ _) (mul_nonneg (mul_pos hp (by linarith)).le (sq_nonneg r))
    positivity
  rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1]
  have hbij : ∑ S : Fin 1 → Finset ι,
        (∏ i : ι, peelWeight m p ρ r 1 (univ.filter fun j : Fin 1 => i ∈ S j).card) *
          ∏ j : Fin 1, biasedFourierCoeff p g (S j) ^ 2 =
      ∑ S : Finset ι, peelWeight m p ρ r 1 1 ^ S.card * biasedFourierCoeff p g S ^ 2 := by
    refine Finset.sum_nbij (fun f => f 0) (fun _ _ => mem_univ _)
      (fun f₁ _ f₂ _ h => funext fun j => by rw [Fin.eq_zero j]; exact h)
      (fun S _ => ⟨fun _ => S, mem_univ _, rfl⟩) (fun f _ => ?_)
    rw [Fin.prod_univ_one]; congr 1
    have hcard (i : ι) :
        (univ.filter fun j : Fin 1 => i ∈ f j).card = if i ∈ f 0 then 1 else 0 := by
      by_cases hi : i ∈ f 0
      · have : (univ.filter fun j : Fin 1 => i ∈ f j) = {0} := by
          ext j; simp [Fin.eq_zero j, hi]
        rw [this, card_singleton, ite_eq_left hi]
      · have : (univ.filter fun j : Fin 1 => i ∈ f j) = ∅ := by
          ext j; simp [Fin.eq_zero j, hi]
        rw [this, card_empty, ite_eq_right hi]
    simp_rw [hcard]
    rw [show (∏ i : ι, peelWeight m p ρ r 1 (if i ∈ f 0 then 1 else 0)) =
        ∏ i : ι, if i ∈ f 0 then peelWeight m p ρ r 1 1 else 1 from
      prod_congr rfl fun i _ => by split_ifs <;> simp [peelWeight]]
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  rw [hbij]
  exact sum_le_sum fun S _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hA1_nn hA1)

/-- **Criterion for `r`-global `2`-to-`2m` `p`-biased hypercontractivity**: for `m ≥ 2`,
`0 < p < 1`, `ρ ≥ 0`, and `r`-global `g`, if
`η (1 + max(0, η M_p² / 2 - 1) · p (1 - p) r²)^(m - 1) ≤ 1` with `η = (8 / 3) m ρ²`, then
`𝔼_p[(T_ρ g)^(2 m)] ≤ (𝔼_p[g²])^m`. -/
theorem global_two_to_2m_of_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ (2 * m)) ≤
      bernoulliAverage p (fun x => g x ^ 2) ^ m := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · simp_rw [biasedNoiseOp_zero]
    rw [bernoulliAverage_const, bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1,
      ← biasedFourierCoeff_empty p g, pow_mul]
    have hle : biasedFourierCoeff p g ∅ ^ 2 ≤ ∑ S : Finset ι, biasedFourierCoeff p g S ^ 2 :=
      Finset.single_le_sum (fun S _ => sq_nonneg _) (mem_univ ∅)
    exact pow_le_pow_left₀ (sq_nonneg _) hle m
  · have hstep0 := multilinear_two_to_2m hm hp hp1 (fun _ : Fin m => biasedNoiseOp p ρ g)
    have hprod_pow (x : ι → Bool) : (∏ _j : Fin m, biasedNoiseOp p ρ g x ^ 2) =
        biasedNoiseOp p ρ g x ^ (2 * m) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    simp_rw [hprod_pow, biasedFourierCoeff_biasedNoiseOp hp hp1] at hstep0
    have hind : ∀ k : ℕ, 1 ≤ k → k ≤ m →
        ∑ S : Fin k → Finset ι,
          (∏ i : ι, peelWeight m p ρ r k (univ.filter fun j : Fin k => i ∈ S j).card) *
            ∏ j : Fin k, biasedFourierCoeff p g (S j) ^ 2 ≤
          bernoulliAverage p (fun x => g x ^ 2) ^ k := by
      intro k hk1 hkm
      induction k, hk1 using Nat.le_induction with
      | base =>
        rw [pow_one]
        exact global_two_to_2m_base_one hm hp hp1 hρ0 hcrit g
      | succ k hk ih =>
        have hpeel := global_two_to_2m_peel_step hm hk hkm hp hp1 hρ0 hg hcrit
        have hgnn : 0 ≤ bernoulliAverage p (fun x => g x ^ 2) :=
          bernoulliAverage_nonneg hp.le hp1.le fun x => sq_nonneg _
        exact hpeel.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) hgnn).trans
          (le_of_eq (by rw [pow_succ'])))
    exact hstep0.trans ((global_two_to_2m_rewrite_m m p ρ r g) ▸ hind m (by omega) le_rfl)

/-- `L^{2m}`-to-`L^2` norm form of `global_two_to_2m_of_criterion`. -/
theorem biasedLpNorm_two_mul_le_of_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    biasedLpNorm p (2 * m) (biasedNoiseOp p ρ g) ≤ biasedLpNorm p 2 g :=
  biasedLpNorm_even_le_two hp.le hp1.le (by omega)
    (global_two_to_2m_of_criterion hm hp hp1 hρ hcrit hg)

/-- Shared upper bound `max(0, η M_p² / 2 - 1) · p (1 - p) r² ≤ η r² / 2` for `η ≥ 0`. -/
private theorem delta_mul_pq_r_sq_le {p η r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hη : 0 ≤ η) :
    max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2) ≤ η * r ^ 2 / 2 := by
  have h1 : max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) ≤ η * biasedMaxAbs p ^ 2 / 2 :=
    max_le (by positivity) (by linarith)
  have hpqr : 0 ≤ p * (1 - p) * r ^ 2 := mul_nonneg (mul_pos hp (by linarith)).le (sq_nonneg r)
  have hMp := (biasedMaxAbs_sq_mul_pq_lt_one hp hp1).le
  calc max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)
      ≤ (η * biasedMaxAbs p ^ 2 / 2) * (p * (1 - p) * r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hpqr
    _ = (η * r ^ 2 / 2) * (biasedMaxAbs p ^ 2 * (p * (1 - p))) := by ring
    _ ≤ (η * r ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hMp (by positivity)
    _ = η * r ^ 2 / 2 := mul_one _

/-- Elementary bound `log X / √X ≤ 1` for every `X > 0`. -/
private theorem real_log_div_sqrt_le_one {X : ℝ} (hX0 : 0 < X) : Real.log X / √X ≤ 1 := by
  set u := √X
  have hu : 0 < u := Real.sqrt_pos.2 hX0
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hle1 : u / Real.exp 1 ≤ Real.exp (u / Real.exp 1 - 1) := by
    linarith [Real.add_one_le_exp (u / Real.exp 1 - 1)]
  have hle2 : u ≤ Real.exp (u / Real.exp 1) := by
    rw [Real.exp_sub] at hle1
    exact (div_le_div_iff_of_pos_right hepos).1 hle1
  have hlogu : Real.log u ≤ u / Real.exp 1 := by
    calc Real.log u ≤ Real.log (Real.exp (u / Real.exp 1)) := Real.log_le_log hu hle2
      _ = u / Real.exp 1 := Real.log_exp _
  have hlogX : Real.log X = 2 * Real.log u := by
    have hsq : X = u ^ 2 := (Real.sq_sqrt hX0.le).symm
    rw [hsq, Real.log_pow]; norm_num
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [hlogX, div_le_one hu]
  have h2u : 2 * Real.log u ≤ 2 / Real.exp 1 * u := by
    calc 2 * Real.log u ≤ 2 * (u / Real.exp 1) := by linarith
      _ = 2 / Real.exp 1 * u := by ring
  have h2e : 2 / Real.exp 1 ≤ 1 := (div_le_one hepos).2 he2
  nlinarith

/-- **Explicit logarithmic rate for `r`-global `2`-to-`2m` hypercontractivity**: for `m ≥ 2`,
`0 < p < 1`, and `r ≥ 1`, `‖T_ρ g‖_{2m} ≤ ‖g‖_2` holds at
`ρ = √(3 log(m r²) / 8) / (m r)`. -/
theorem global_two_to_2m_log_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 1 ≤ r)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    biasedLpNorm p (2 * m) (biasedNoiseOp p (√(3 * Real.log (m * r ^ 2) / 8) / (m * r)) g) ≤
      biasedLpNorm p 2 g := by
  set X : ℝ := (m : ℝ) * r ^ 2
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hX2 : 2 ≤ X := by unfold X; nlinarith
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set ρ := √(3 * Real.log X / 8) / ((m : ℝ) * r)
  have hρ : 0 ≤ ρ := by positivity
  refine biasedLpNorm_two_mul_le_of_criterion hm hp hp1 hρ ?_ hg
  have hη_eq : (8 / 3 : ℝ) * m * ρ ^ 2 = Real.log X / X := by
    unfold ρ X
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hmne : (m : ℝ) ≠ 0 := by linarith
    have hrne : r ≠ 0 := by linarith
    field_simp [hmne, hrne]
  set η := (8 / 3 : ℝ) * m * ρ ^ 2
  have hη_nn : 0 ≤ η := by positivity
  have hbase : 1 + max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2) ≤
      1 + η * r ^ 2 / 2 := add_le_add le_rfl (delta_mul_pq_r_sq_le hp hp1 hη_nn)
  have hterm : η * r ^ 2 / 2 = Real.log X / (2 * m) := by
    rw [hη_eq]; unfold X
    have hrne : r ≠ 0 := by linarith
    have hmne : (m : ℝ) ≠ 0 := by linarith
    field_simp [hrne, hmne]
  have hexp_le : (1 + η * r ^ 2 / 2) ^ (m - 1) ≤
      Real.exp ((m - 1 : ℕ) * (Real.log X / (2 * m))) := by
    rw [hterm, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (Real.log X / (2 * m))]) _
  have hexp_half : Real.exp ((m - 1 : ℕ) * (Real.log X / (2 * m))) ≤ Real.exp (Real.log X / 2) := by
    refine Real.exp_le_exp.2 ?_
    have hcast : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have h1 : ((m - 1 : ℕ) : ℝ) * (Real.log X / (2 * m)) ≤ m * (Real.log X / (2 * m)) :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    have h2 : (m : ℝ) * (Real.log X / (2 * m)) = Real.log X / 2 := by
      have hmne : (m : ℝ) ≠ 0 := by linarith
      field_simp [hmne]
    linarith
  have hsqrtX : Real.exp (Real.log X / 2) = √X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX0]; ring_nf
  calc η * (1 + max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^ (m - 1)
      ≤ η * (1 + η * r ^ 2 / 2) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) hη_nn
    _ ≤ η * Real.exp ((m - 1 : ℕ) * (Real.log X / (2 * m))) :=
        mul_le_mul_of_nonneg_left hexp_le hη_nn
    _ ≤ η * Real.exp (Real.log X / 2) := mul_le_mul_of_nonneg_left hexp_half hη_nn
    _ = Real.log X / X * √X := by rw [hη_eq, hsqrtX]
    _ = Real.log X / √X := by
        have hsq : √X * √X = X := Real.mul_self_sqrt hX0.le
        have hne : √X ≠ 0 := (Real.sqrt_pos.2 hX0).ne'
        rw [show Real.log X / X * √X = Real.log X / (√X * √X) * √X by rw [hsq]]
        field_simp [hne]
    _ ≤ 1 := real_log_div_sqrt_le_one hX0

/-- **Explicit power rate for `r`-global `2`-to-`2m` hypercontractivity**: for `m ≥ 2`,
`0 < p < 1`, and `r ≥ 2 ^ (m / 2)`, `‖T_ρ g‖_{2m} ≤ ‖g‖_2` holds at
`ρ = √(3 / (8 m)) · r ^ (-(1 - 1 / m))`. -/
theorem global_two_to_2m_power_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p r : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hr : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ r)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    biasedLpNorm p (2 * m)
        (biasedNoiseOp p (√(3 / (8 * (m : ℝ))) * r ^ (-(1 - 1 / (m : ℝ)))) g) ≤
      biasedLpNorm p 2 g := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hr
  set ρ := √(3 / (8 * (m : ℝ))) * r ^ (-(1 - 1 / (m : ℝ)))
  have hρ : 0 ≤ ρ := by positivity
  refine biasedLpNorm_two_mul_le_of_criterion hm hp hp1 hρ ?_ hg
  set η := (8 / 3 : ℝ) * m * ρ ^ 2
  have hη_nn : 0 ≤ η := by positivity
  have hη_eq : η = (r ^ (-(2 / (m : ℝ)))) ^ (m - 1) := by
    unfold η ρ
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (r ^ _),
      ← Real.rpow_mul hr0.le, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0.le]
    have hc : (8 / 3 : ℝ) * m * (3 / (8 * m)) = 1 := by field_simp [hm0.ne']
    rw [← mul_assoc, hc, one_mul]
    congr 1
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
    rw [hcast]; push_cast; field_simp [hm0.ne']
  have hterm : η * r ^ 2 = r ^ (2 / (m : ℝ)) := by
    unfold η ρ
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hc : (8 / 3 : ℝ) * m * (3 / (8 * m)) = 1 := by field_simp [hm0.ne']
    rw [← mul_assoc, hc, one_mul, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0.le,
      ← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
    congr 1; push_cast; field_simp [hm0.ne']; ring
  have h2le : (2 : ℝ) ≤ r ^ (2 / (m : ℝ)) := by
    have h1 : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 / (m : ℝ)) ≤ r ^ (2 / (m : ℝ)) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos two_pos _).le hr (by positivity)
    rw [← Real.rpow_mul two_pos.le,
      show (m : ℝ) / 2 * (2 / (m : ℝ)) = 1 by field_simp [hm0.ne'], Real.rpow_one] at h1
    exact h1
  have hinv_le : r ^ (-(2 / (m : ℝ))) ≤ 1 / 2 := by
    rw [Real.rpow_neg hr0.le, one_div]; exact inv_anti₀ two_pos h2le
  have hbase : 1 + max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2) ≤
      1 + r ^ (2 / (m : ℝ)) / 2 := by
    have := delta_mul_pq_r_sq_le (r := r) hp hp1 hη_nn
    rw [hterm] at this; linarith
  calc η * (1 + max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^ (m - 1)
      ≤ η * (1 + r ^ (2 / (m : ℝ)) / 2) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) hη_nn
    _ = (r ^ (-(2 / (m : ℝ))) * (1 + r ^ (2 / (m : ℝ)) / 2)) ^ (m - 1) := by
        rw [hη_eq, ← mul_pow]
    _ = (r ^ (-(2 / (m : ℝ))) + 1 / 2) ^ (m - 1) := by
        congr 1
        rw [mul_add, mul_one, mul_div_assoc', ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)

end MultilinearTwoToTwoM

end Cslib.BitString

