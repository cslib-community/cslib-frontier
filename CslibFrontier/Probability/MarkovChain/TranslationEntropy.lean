/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.SparseObstruction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Random translations that spread every placement carry entropy

A step of the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1] (the bound on `mk`): let `G`
be a finite group of exponent two and `Z` a random translation of `G` with weights `w` and entropy
`H = ∑ -w log₂ w`. If, for every placement `f` of `G` in every space of a family of complete CAT(0)
spaces without ports, the mean squared distance of two independent uniform points is at most `K`
times the mean squared length of the translation by `Z`, then
`|G| < (16 (2^{8K(H+1)} + 1))^{2⌈7000(1 + 4K)⌉}` (`Cslib.RotationMap.card_lt_of_translation`), so
`log |G| = O_K(1 + H)`.

The proof is the paper's. Drop the translations of weight below `2^{-8K(H+1)}`: by Markov's
inequality for the information `-log₂ w`, they carry weight at most `1/(8K)`, and each fixed
translation costs at most `4` times the mean squared distance, so the remaining translations satisfy
the comparison with `2K`. They form a symmetric kernel (the group has exponent two) with at most
`2^{8K(H+1)} + 1` atoms in a row, and the sparse-row obstruction
(`Cslib.RotationMap.card_lt_pow_of_sparse`) applies. (The paper drops the weights below `2^{-H/η}`;
the `+1` here avoids the case `H = 0`.)

## Main results

* `Cslib.RotationMap.card_lt_of_translation`: the bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.RotationMap

variable {G : Type} [Fintype G]

/-- **Markov's inequality for the information**: the weights below `2^{-t}` sum to at most `H/t`
for `t > 0`, where `H = ∑ -w log₂ w`. -/
theorem sum_small_le {w : G → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) (t : ℝ) :
    (∑ z ∈ univ.filter (fun z => w z < 2 ^ (-t)), w z) * t ≤
      ∑ z, -(w z * logb 2 (w z)) := by
  have hterm : ∀ z, 0 ≤ -(w z * logb 2 (w z)) := fun z => by
    rcases (hw0 z).lt_or_eq with hpos | h0
    · have := logb_nonpos one_lt_two hpos.le (hw1 z)
      nlinarith
    · rw [← h0]; simp
  calc (∑ z ∈ univ.filter (fun z => w z < 2 ^ (-t)), w z) * t
      = ∑ z ∈ univ.filter (fun z => w z < 2 ^ (-t)), w z * t := sum_mul _ _ _
    _ ≤ ∑ z ∈ univ.filter (fun z => w z < 2 ^ (-t)), -(w z * logb 2 (w z)) := by
        refine sum_le_sum fun z hz => ?_
        rw [mem_filter] at hz
        rcases (hw0 z).lt_or_eq with hpos | h0
        · have hlog : logb 2 (w z) < -t := by
            rw [logb_lt_iff_lt_rpow one_lt_two hpos]
            exact hz.2
          nlinarith
        · rw [← h0]; simp
    _ ≤ ∑ z, -(w z * logb 2 (w z)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => hterm z

/-- The number of weights at least `τ > 0` is at most `1/τ`. -/
theorem card_large_le {w : G → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hw : ∑ z, w z = 1) {τ : ℝ} (hτ : 0 < τ) :
    (#(univ.filter fun z => τ ≤ w z) : ℝ) ≤ 1 / τ := by
  rw [le_div_iff₀ hτ]
  calc (#(univ.filter fun z => τ ≤ w z) : ℝ) * τ = ∑ z ∈ univ.filter (fun z => τ ≤ w z), τ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ univ.filter (fun z => τ ≤ w z), w z := sum_le_sum fun z hz => (mem_filter.1 hz).2
    _ ≤ ∑ z, w z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => hw0 z
    _ = 1 := hw

/-- A fixed translation costs at most four times the mean squared distance. -/
theorem expect_dist_add_le [AddCommGroup G] [Nonempty G] {X : Type*} [PseudoMetricSpace X]
    (f : G → X) (z : G) :
    𝔼 s, dist (f s) (f (s + z)) ^ 2 ≤ 4 * 𝔼 s, 𝔼 t, dist (f s) (f t) ^ 2 := by
  have hpt : ∀ s t, dist (f s) (f (s + z)) ^ 2 ≤
      2 * dist (f s) (f t) ^ 2 + 2 * dist (f t) (f (s + z)) ^ 2 := by
    intro s t
    have := dist_triangle (f s) (f t) (f (s + z))
    nlinarith [sq_nonneg (dist (f s) (f t) - dist (f t) (f (s + z))), dist_nonneg (x := f s)
      (y := f (s + z))]
  have h1 : 𝔼 s, dist (f s) (f (s + z)) ^ 2 ≤
      𝔼 s, 𝔼 t, (2 * dist (f s) (f t) ^ 2 + 2 * dist (f t) (f (s + z)) ^ 2) := by
    refine expect_le_expect fun s _ => ?_
    rw [← expect_const (univ_nonempty (α := G)) (dist (f s) (f (s + z)) ^ 2)]
    exact expect_le_expect fun t _ => hpt s t
  have h2 : 𝔼 s, 𝔼 t, dist (f t) (f (s + z)) ^ 2 = 𝔼 s, 𝔼 t, dist (f s) (f t) ^ 2 := by
    rw [expect_comm]
    refine expect_congr rfl fun t _ => ?_
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun s => rfl
  simp only [expect_add_distrib, ← mul_expect] at h1
  linarith

/-- The entropy `∑ -w log₂ w` of weights in `[0, 1]` is nonnegative. -/
theorem entropy_nonneg' {w : G → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    0 ≤ ∑ z, -(w z * logb 2 (w z)) := by
  refine sum_nonneg fun z _ => ?_
  rcases (hw0 z).lt_or_eq with hpos | h0
  · have := logb_nonpos one_lt_two hpos.le (hw1 z)
    nlinarith
  · rw [← h0]; simp

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]

/-- **Random translations that spread every placement carry entropy**: for a group `G` of exponent
two with `|G| ≥ 2`, translation weights `w` of entropy `H`, and `K > 0`, if the mean squared
distance of two independent uniform points is at most `K` times the mean squared length of the
random translation for every placement in every space of a family without ports, then
`|G| < (16 (2^{8K(H+1)} + 1))^{2⌈7000(1 + 4K)⌉}`. -/
theorem card_lt_of_translation [AddCommGroup G] (hno : ¬HasPorts X)
    (h2 : ∀ g : G, g + g = 0) (hG : 2 ≤ Fintype.card G) {w : G → ℝ} (hw0 : ∀ z, 0 ≤ w z)
    (hw : ∑ z, w z = 1) {K : ℝ} (hK : 0 < K)
    (hcomp : ∀ k (f : G → X k), (𝔼 s, 𝔼 t, dist (f s) (f t) ^ 2) ≤
      K * 𝔼 s, ∑ z, w z * dist (f s) (f (s + z)) ^ 2) :
    (Fintype.card G : ℝ) < (16 * (2 ^ (8 * K * (∑ z, -(w z * logb 2 (w z)) + 1)) + 1)) ^
      (2 * ⌈7000 * (1 + 4 * K)⌉₊) := by
  classical
  have : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  have hw1 : ∀ z, w z ≤ 1 := fun z => by
    rw [← hw]; exact single_le_sum (fun z _ => hw0 z) (mem_univ z)
  set H := ∑ z, -(w z * logb 2 (w z)) with hH
  have hH0 : 0 ≤ H := entropy_nonneg' hw0 hw1
  set t := 8 * K * (H + 1) with ht
  have ht0 : 0 < t := by positivity
  set τ : ℝ := 2 ^ (-t) with hτ
  have hτ0 : 0 < τ := by positivity
  -- The kept translations, and the mass of the dropped ones.
  set S := univ.filter fun z => τ ≤ w z with hS
  set out := ∑ z ∈ univ.filter (fun z => w z < τ), w z with hout
  have hout0 : 0 ≤ out := sum_nonneg fun z _ => hw0 z
  have hout_le : out ≤ 1 / (8 * K) := by
    have h := sum_small_le hw0 hw1 t
    rw [← hτ, ← hout, ← hH] at h
    rw [le_div_iff₀ (by positivity)]
    have : out * t ≤ H := h
    rw [ht] at this
    nlinarith
  -- The truncated kernel.
  set w' : G → ℝ := fun z => (if τ ≤ w z then w z else 0) + (if z = 0 then out else 0) with hw'
  set P : G → G → ℝ := fun s u => w' (u - s) with hP
  have hneg : ∀ g : G, -g = g := fun g => neg_eq_of_add_eq_zero_left (h2 g)
  have hsym : ∀ s u, P s u = P u s := fun s u => by
    simp only [hP]
    rw [← neg_sub, hneg]
  have hw'0 : ∀ z, 0 ≤ w' z := fun z => by
    simp only [hw']
    split_ifs <;> linarith [hw0 z]
  have hP0 : ∀ s u, 0 ≤ P s u := fun s u => hw'0 _
  have hsum_shift : ∀ (s : G) (g : G → ℝ), ∑ u, P s u * g u = ∑ z, w' z * g (s + z) := by
    intro s g
    exact (Fintype.sum_equiv (Equiv.addLeft s) _ _ fun z => by
      simp only [hP, Equiv.coe_addLeft, add_sub_cancel_left]).symm
  have hsplitw : ∑ z ∈ S, w z + out = 1 := by
    rw [hS, hout, ← hw, ← sum_filter_add_sum_filter_not univ (fun z => τ ≤ w z)]
    congr 1
    exact sum_congr (filter_congr fun z _ => not_le.symm) fun _ _ => rfl
  have hw'sum : ∑ z, w' z = 1 := by
    simp only [hw', sum_add_distrib]
    rw [← sum_filter, sum_ite_eq', ite_eq_left (mem_univ _)]
    exact hsplitw
  have hrow : ∀ s, ∑ u, P s u = 1 := fun s => by
    have := hsum_shift s fun _ => 1
    simp only [mul_one] at this
    rw [this, hw'sum]
  have hsparse : ∀ s, #{u | 0 < P s u} ≤ #S + 1 := by
    intro s
    have hsub : univ.filter (fun u => 0 < P s u) ⊆ (insert (0 : G) S).image (s + ·) := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_image]
      refine ⟨u - s, ?_, by simp⟩
      rw [mem_insert, hS, mem_filter]
      by_contra hcon
      push Not at hcon
      have hz : u - s ≠ 0 := hcon.1
      have : P s u = 0 := by
        simp only [hP, hw', ite_eq_right hz, add_zero]
        rw [ite_eq_right (not_le.2 (hcon.2 (mem_univ _)))]
      linarith [hu.2]
    calc #{u | 0 < P s u} ≤ #((insert (0 : G) S).image (s + ·)) := card_le_card hsub
      _ ≤ #(insert (0 : G) S) := card_image_le
      _ ≤ #S + 1 := card_insert_le _ _
  -- The comparison for the truncated kernel, with constant `2K`.
  have hpoinc : ∀ k (f : G → X k), (𝔼 s, 𝔼 u, dist (f s) (f u) ^ 2) ≤
      (2 * K) * 𝔼 s, ∑ u, P s u * dist (f s) (f u) ^ 2 := by
    intro k f
    set V := 𝔼 s, 𝔼 u, dist (f s) (f u) ^ 2
    have hsplit : ∀ s, ∑ z, w z * dist (f s) (f (s + z)) ^ 2 =
        ∑ u, P s u * dist (f s) (f u) ^ 2 +
          ∑ z ∈ univ.filter (fun z => w z < τ), w z * dist (f s) (f (s + z)) ^ 2 := by
      intro s
      rw [hsum_shift s fun u => dist (f s) (f u) ^ 2]
      simp only [hw', add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        ite_true, add_zero, dist_self]
      rw [sq, mul_zero, mul_zero, add_zero, ← sum_filter,
        ← sum_filter_add_sum_filter_not univ (fun z => τ ≤ w z)]
      congr 1
      exact sum_congr (filter_congr fun z _ => not_le) fun _ _ => rfl
    have hout_term : 𝔼 s, ∑ z ∈ univ.filter (fun z => w z < τ),
        w z * dist (f s) (f (s + z)) ^ 2 ≤ out * (4 * V) := by
      rw [expect_sum_comm, hout, sum_mul]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (expect_dist_add_le f z) (hw0 z)
    have h := hcomp k f
    simp only [hsplit, expect_add_distrib] at h
    have hE0 : 0 ≤ 𝔼 s, ∑ u, P s u * dist (f s) (f u) ^ 2 :=
      expect_nonneg fun s _ => sum_nonneg fun u _ => mul_nonneg (hP0 s u) (sq_nonneg _)
    have hV0 : 0 ≤ V := expect_nonneg fun s _ => expect_nonneg fun u _ => sq_nonneg _
    have hKout : K * (out * (4 * V)) ≤ V / 2 := by
      have h8 : out * (8 * K) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hout_le
      nlinarith
    nlinarith
  -- The sparse-row obstruction.
  have hS1 : 1 ≤ #S + 1 := by omega
  have hmain := card_lt_pow_of_sparse hno hG hsym hP0 hrow hsparse hS1 (by positivity) hpoinc
  have hcardS : (#S : ℝ) ≤ 2 ^ t := by
    have h1 : 1 / τ = 2 ^ t := by rw [hτ, Real.rpow_neg (by norm_num), one_div, inv_inv]
    exact (card_large_le hw0 hw hτ0).trans_eq h1
  have hexp : 2 * ⌈7000 * (1 + 2 * (2 * K))⌉₊ = 2 * ⌈7000 * (1 + 4 * K)⌉₊ := by ring_nf
  rw [hexp] at hmain
  calc (Fintype.card G : ℝ) < ((8 * (2 * (#S + 1)) : ℕ) : ℝ) ^ (2 * ⌈7000 * (1 + 4 * K)⌉₊) := by
        exact_mod_cast hmain
    _ ≤ (16 * (2 ^ t + 1)) ^ (2 * ⌈7000 * (1 + 4 * K)⌉₊) := by
        gcongr
        push_cast
        nlinarith

end Cslib.RotationMap
