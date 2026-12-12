/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.SeedList
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-!
# Common seeds for two families of tests

A single seed must control both the means of the first family and a sum of
squared means in each row of the second family. We add the two costs before
applying the short-list argument. The pointwise bound on each row keeps
the estimate independent of its length.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

variable {ι B T : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]

private noncomputable def testMean (b : ι → Bool) (r : (ι → Bool) × (ι × Bool → Bool))
    (f : (ι × Bool → Bool) → ℝ) : ℝ :=
  𝔼 z, f ((selected r.1).piecewise (fun p => r.2 p ^^ b p.1) z)

private theorem expect_sq_testMean_le (b : ι → Bool) (f : (ι × Bool → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (𝔼 r, testMean b r f ^ 2) ≤ (𝔼 x, f x) ^ (4 / 3 : ℝ) := by
  let shift (x : ι × Bool → Bool) (p : ι × Bool) := x p ^^ b p.1
  have hshift : Function.Involutive shift := by
    intro x
    funext p
    simp [shift]
  rw [Fintype.expect_prod_type]
  refine le_trans ?_ (expect_sq_pairAverage_le f hf)
  apply expect_le_expect
  intro s _
  exact le_of_eq (Fintype.expect_equiv (hshift.toPerm shift) _ _ fun _ => rfl)

private theorem expect_sum_sq_testMean_le {I : Type*} [Fintype I]
    (b : ι → Bool) (f : I → (ι × Bool → Bool) → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (hf : ∀ i x, f i x ∈ Set.Icc 0 1) (ha : ∀ i, 𝔼 x, f i x ≤ ξ)
    (hs : ∀ x, ∑ i, f i x ≤ 16) :
    (𝔼 r, ∑ i, testMean b r (f i) ^ 2) ≤ 16 * ξ ^ (1 / 3 : ℝ) := by
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ i, (𝔼 x, f i x) * ξ ^ (1 / 3 : ℝ) := by
      refine sum_le_sum fun i _ => (expect_sq_testMean_le b (f i) (hf i)).trans ?_
      have hi : 0 ≤ 𝔼 x, f i x := expect_nonneg fun x _ => (hf i x).1
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add' hi (by norm_num),
        Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi (ha i) (by norm_num)) hi
    _ ≤ _ := by
      rw [← sum_mul, ← expect_sum_comm]
      exact mul_le_mul_of_nonneg_right (expect_le univ_nonempty fun x _ => hs x)
        (Real.rpow_nonneg hξ.le _)

/-- One list of seeds works for all rows. Within any row, the same seed
controls every individual test in `L` and every sum of squares in `H`. -/
theorem exists_promise_seeds (L H : Finset T) (g : T → ((ι × Fin 4) × Bool → Bool) → ℝ)
    (t : T → ι → ((ι × Fin 4) × Bool → Bool) → ℝ) (bits : B → ι × Fin 4 → Bool)
    {u α ξ K : ℝ} (hu : 0 < u) (hξ : 0 < ξ) (hK : 0 < K)
    (hl : 4 * (L.card : ℝ) * α ^ (4 / 3 : ℝ) ≤ u ^ 2)
    (hh : 4 * K * (H.card : ℝ) * 16 * ξ ^ (1 / 3 : ℝ) ≤ u ^ 2)
    (hg : ∀ T ∈ L, ∀ x, g T x ∈ Set.Icc 0 1)
    (ha : ∀ T ∈ L, 𝔼 x, g T x ≤ α)
    (ht : ∀ T ∈ H, ∀ i x, t T i x ∈ Set.Icc 0 1)
    (htξ : ∀ T ∈ H, ∀ i, 𝔼 x, t T i x ≤ ξ)
    (hs : ∀ T ∈ H, ∀ x, ∑ i, t T i x ≤ 16)
    {m : ℕ} (hm : Fintype.card B < 2 ^ m) :
    ∃ (s : Fin m → ι × Fin 4 → Bool) (x : Fin m → (ι × Fin 4) × Bool → Bool),
      ∀ b : B, ∃ k,
        (∀ T ∈ L, (𝔼 z, g T ((selected (s k)).piecewise (fun p => x k p ^^ bits b p.1) z)) < u) ∧
        ∀ T ∈ H, (∑ i, (𝔼 z, t T i
          ((selected (s k)).piecewise (fun p => x k p ^^ bits b p.1) z)) ^ 2) < u ^ 2 / K := by
  let light b r T := testMean (bits b) r (g T) ^ 2
  let heavy b r T := ∑ i, testMean (bits b) r (t T i) ^ 2
  have hl₀ b r T : 0 ≤ light b r T := sq_nonneg _
  have hh₀ b r T : 0 ≤ heavy b r T := sum_nonneg fun _ _ => sq_nonneg _
  let cost b r := (∑ T ∈ L, light b r T) + K * ∑ T ∈ H, heavy b r T
  have hc b r : 0 ≤ cost b r :=
    add_nonneg (sum_nonneg fun _ _ => hl₀ b r _)
      (mul_nonneg hK.le (sum_nonneg fun _ _ => hh₀ b r _))
  have he b : 𝔼 r, cost b r ≤ u ^ 2 / 2 := by
    have h₁ : (𝔼 r, ∑ T ∈ L, light b r T) ≤ u ^ 2 / 4 := by
      rw [expect_sum_comm]
      calc
        _ ≤ ∑ _T ∈ L, α ^ (4 / 3 : ℝ) := by
          refine sum_le_sum fun T hT => (expect_sq_testMean_le (bits b) (g T) (hg T hT)).trans ?_
          exact Real.rpow_le_rpow (expect_nonneg fun x _ => (hg T hT x).1) (ha T hT)
            (by norm_num)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          linarith only [hl]
    have h₂ : K * (𝔼 r, ∑ T ∈ H, heavy b r T) ≤ u ^ 2 / 4 := by
      rw [expect_sum_comm]
      calc
        _ ≤ K * ∑ _T ∈ H, 16 * ξ ^ (1 / 3 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun T hT => ?_) hK.le
          exact expect_sum_sq_testMean_le (bits b) (t T) hξ (ht T hT) (htξ T hT) (hs T hT)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          linarith only [hh]
    unfold cost
    rw [expect_add_distrib, ← mul_expect]
    linarith only [h₁, h₂]
  obtain ⟨p, hp⟩ := exists_low_cost_list cost hc (by positivity) he hm
  refine ⟨fun k => (p k).1, fun k => (p k).2, fun b => ?_⟩
  obtain ⟨k, hk⟩ := hp b
  unfold cost at hk
  refine ⟨k, fun T hT => ?_, fun T hT => ?_⟩
  · by_contra! hge
    apply hk.not_ge
    refine (pow_le_pow_left₀ hu.le hge 2).trans ?_
    exact le_add_of_le_of_nonneg
      (single_le_sum (f := light b (p k)) (fun _ _ => hl₀ b (p k) _) hT)
      (mul_nonneg hK.le (sum_nonneg fun _ _ => hh₀ b (p k) _))
  · rw [lt_div_iff₀ hK, mul_comm]
    refine lt_of_le_of_lt ?_ hk
    exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => hl₀ b (p k) _)
      (mul_le_mul_of_nonneg_left
        (single_le_sum (f := heavy b (p k)) (fun _ _ => hh₀ b (p k) _) hT) hK.le)

end Cslib.Communication.Lifting
