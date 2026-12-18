/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing.Commutator
public import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field

/-!
# Energy of products of affine forms

Prototype. The energies `E_i` of `Commutator.lean` sum to at most `deg · ∑ F²` for a function of
degree at most `deg` (from cslib's `totalInfluence_le_mul_expect_sq_of_degree`); a product
`∏ L_j ^ s_j` of affine forms has degree at most `∑ s_j`; taking absolute values does not raise
the energy.
-/

public section

namespace Cslib.EdgeSlicing

open Finset Cslib.BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem derivative_sq (i : ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    derivative i g x ^ 2 = (g x - g (flip i x)) ^ 2 / 4 := by
  unfold derivative flip
  cases h : x i
  · have : Function.update x i false = x := by rw [← h]; simp
    rw [this]; simp; ring
  · have : Function.update x i true = x := by rw [← h]; simp
    rw [this]; simp; ring

theorem sum_derivative_sq (i : ι) (g : (ι → Bool) → ℝ) :
    ∑ x, derivative i g x ^ 2 = energy i g := by
  unfold energy; rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [derivative_sq]; ring

/-- Energies sum to at most degree times mass. -/
theorem sum_energy_le_of_mem_lowDegree (g : (ι → Bool) → ℝ) {d : ℕ}
    (hg : g ∈ lowDegree ℝ ι d) : ∑ i, energy i g ≤ d * mass g := by
  have h := totalInfluence_le_mul_expect_sq_of_degree g hg
  unfold totalInfluence influence at h
  simp only [Finset.expect_eq_sum_div_card, sum_derivative_sq] at h
  rw [← Finset.sum_div] at h
  have hc : (0 : ℝ) < (#(univ : Finset (ι → Bool)) : ℝ) := by
    exact_mod_cast card_pos.mpr univ_nonempty
  unfold mass
  rw [div_le_iff₀ hc] at h
  rw [mul_div_assoc', div_mul_cancel₀ _ hc.ne'] at h
  exact h

theorem energy_abs_le (i : ι) (g : (ι → Bool) → ℝ) :
    energy i (fun x => |g x|) ≤ energy i g := by
  unfold energy
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num)
  exact sq_le_sq.mpr (by simpa using abs_abs_sub_abs_le_abs_sub (g x) (g (flip i x)))

theorem mass_abs (g : (ι → Bool) → ℝ) : mass (fun x => |g x|) = mass g := by
  unfold mass; simp

omit [DecidableEq ι] in
theorem aff_mem_lowDegree (b : ℝ) (a : ι → ℝ) : aff b a ∈ lowDegree ℝ ι 1 := by
  have h : aff b a = (fun _ => b + ∑ k, a k) + ∑ k, (-2 * a k) • (fun x => bitVal ℝ (x k)) := by
    funext x
    simp only [aff, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      signVal_eq_one_sub_two_mul_bitVal]
    rw [add_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [h]
  exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bitVal_mem_lowDegree k))

omit [Fintype ι] [DecidableEq ι] in
theorem prod_pow_mem_lowDegree {α : Type*} (t : Finset α) (f : α → (ι → Bool) → ℝ)
    (s : α → ℕ) (hf : ∀ j ∈ t, f j ∈ lowDegree ℝ ι 1) :
    ∏ j ∈ t, f j ^ s j ∈ lowDegree ℝ ι (∑ j ∈ t, s j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one_mem_lowDegree (R := ℝ) (ι := ι) 0
  | insert j t hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have h1 := pow_mem_lowDegree (hf j (mem_insert_self j t)) (s j)
    rw [mul_one] at h1
    exact mul_mem_lowDegree h1 (ih fun k hk => hf k (mem_insert_of_mem hk))

end Cslib.EdgeSlicing
