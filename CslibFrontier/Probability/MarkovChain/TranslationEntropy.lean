/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MarkovChain.SparseObstruction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.LinarithCast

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
open Cslib.Probability.PMF
open scoped BigOperators

namespace Cslib.RotationMap

variable {G : Type} [Fintype G]

/-- The surprisal bound controls the total probability of discarded atoms. -/
private theorem sum_small_le (p : PMF G) (t : ℝ) :
    (∑ z ∈ univ.filter (fun z => (p z).toReal < 2 ^ (-t)), (p z).toReal) * t ≤ entropy p := by
  rw [entropy_eq_sum_surprisal, sum_mul]
  refine (sum_le_sum fun z hz => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg p z))
  by_cases hp : z ∈ p.support
  · have ht : t ≤ surprisal p z :=
      le_of_lt (lt_of_not_ge fun h =>
        (mem_filter.mp hz).2.not_ge ((surprisal_le_iff_mass_ge p z hp).mp h))
    exact mul_le_mul_of_nonneg_left ht ENNReal.toReal_nonneg
  · simp [not_not.mp hp]

/-- A fixed translation costs at most four times the mean squared distance. -/
private theorem expect_dist_add_le [AddCommGroup G] [Nonempty G] {X : Type*} [PseudoMetricSpace X]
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

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]

/-- **Random translations that spread every placement carry entropy**: for a group `G` of exponent
two with `|G| ≥ 2`, translation weights `w` of entropy `H`, and `K > 0`, if the mean squared
distance of two independent uniform points is at most `K` times the mean squared length of the
random translation for every placement in every space of a family without ports, then
`|G| < (16 (2^{8K(H+1)} + 1))^{2⌈7000(1 + 4K)⌉}`. -/
theorem card_lt_of_translation [AddCommGroup G] (hno : ¬HasPorts X)
    (h2 : ∀ g : G, g + g = 0) (hG : 2 ≤ Fintype.card G) (p : PMF G) {K : ℝ} (hK : 0 < K)
    (hcomp : ∀ k (f : G → X k), (𝔼 s, 𝔼 t, dist (f s) (f t) ^ 2) ≤
      K * 𝔼 s, ∑ z, (p z).toReal * dist (f s) (f (s + z)) ^ 2) :
    (Fintype.card G : ℝ) < (16 * (2 ^ (8 * K * (entropy p + 1)) + 1)) ^
      (2 * ⌈7000 * (1 + 4 * K)⌉₊) := by
  classical
  have : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  let w : G → ℝ := fun z => (p z).toReal
  have hw0 (z : G) : 0 ≤ w z := ENNReal.toReal_nonneg
  have hw : ∑ z, w z = 1 := sum_toReal p
  have hH0 := entropy_nonneg p
  let t := 8 * K * (entropy p + 1)
  let τ : ℝ := 2 ^ (-t)
  let S := univ.filter fun z => τ ≤ w z
  let out := ∑ z ∈ Sᶜ, w z
  have hScompl : Sᶜ = univ.filter (fun z => w z < τ) := by
    ext z
    simp [S, not_le]
  have hout0 : 0 ≤ out := sum_nonneg fun z _ => hw0 z
  have hout_le : out * (8 * K) ≤ 1 := by
    have h : out * t ≤ entropy p := by
      simpa only [out, hScompl] using sum_small_le p t
    have hKout : 0 ≤ out * (8 * K) := by positivity
    by_contra! hlt
    dsimp only [t] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) hH0]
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
  have hsum_shift : ∀ (s : G) (g : G → ℝ), ∑ u, P s u * g u = ∑ z, w' z * g (s + z) := by
    intro s g
    exact (Fintype.sum_equiv (Equiv.addLeft s) _ _ fun z => by
      simp only [hP, Equiv.coe_addLeft, add_sub_cancel_left]).symm
  have hw'sum : ∑ z, w' z = 1 := by
    simp only [hw', sum_add_distrib]
    rw [← sum_filter, sum_ite_eq', ite_eq_left (mem_univ _)]
    exact (sum_add_sum_compl S w).trans hw
  have hrow : ∀ s, ∑ u, P s u = 1 := fun s => by
    have := hsum_shift s fun _ => 1
    simp only [mul_one] at this
    rw [this, hw'sum]
  have hsparse : ∀ s, #{u | 0 < P s u} ≤ #S + 1 := by
    intro s
    refine (card_le_card (t := (insert (0 : G) S).image (s + ·)) ?_).trans
      (card_image_le.trans (card_insert_le _ _))
    intro u hu
    refine mem_image.mpr ⟨u - s, ?_, by simp⟩
    by_cases hz : u - s = 0
    · exact mem_insert.mpr (Or.inl hz)
    · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun h => ?_⟩))
      simp only [mem_filter, hP, hw', hz, ite_eq_right h.not_ge, ite_false, add_zero,
        lt_self_iff_false, and_false] at hu
  -- The comparison for the truncated kernel, with constant `2K`.
  have hpoinc : ∀ k (f : G → X k), (𝔼 s, 𝔼 u, dist (f s) (f u) ^ 2) ≤
      (2 * K) * 𝔼 s, ∑ u, P s u * dist (f s) (f u) ^ 2 := by
    intro k f
    set V := 𝔼 s, 𝔼 u, dist (f s) (f u) ^ 2
    have hsplit : ∀ s, ∑ z, w z * dist (f s) (f (s + z)) ^ 2 =
        ∑ u, P s u * dist (f s) (f u) ^ 2 +
          ∑ z ∈ Sᶜ, w z * dist (f s) (f (s + z)) ^ 2 := by
      intro s
      rw [hsum_shift s fun u => dist (f s) (f u) ^ 2]
      simp only [hw', add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        ite_true, add_zero, dist_self]
      rw [sq, mul_zero, mul_zero, add_zero, ← sum_filter]
      exact (sum_add_sum_compl S _).symm
    have hout_term : 𝔼 s, ∑ z ∈ Sᶜ,
        w z * dist (f s) (f (s + z)) ^ 2 ≤ out * (4 * V) := by
      rw [expect_sum_comm]
      change _ ≤ (∑ z ∈ Sᶜ, w z) * (4 * V)
      rw [sum_mul]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (expect_dist_add_le f z) (hw0 z)
    have h := hcomp k f
    change V ≤ K * 𝔼 s, ∑ z, w z * dist (f s) (f (s + z)) ^ 2 at h
    simp only [hsplit, expect_add_distrib] at h
    have hV0 : 0 ≤ V := expect_nonneg fun s _ => expect_nonneg fun u _ => sq_nonneg _
    have hKout : K * (out * (4 * V)) ≤ V / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hout_le hV0]
    nlinarith
  -- The sparse-row obstruction.
  have hmain := card_lt_pow_of_sparse hno hG hsym (fun _ _ => hw'0 _) hrow hsparse
    (by omega) (by positivity) hpoinc
  have hcardS : (#S : ℝ) ≤ 2 ^ t := by
    have hcard := card_filter_mul_le_sum univ (fun z => τ ≤ w z) w (fun z _ => hw0 z)
      (fun _ _ hz => hz)
    rw [hw] at hcard
    have hτ0 : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
    have hdiv := (le_div_iff₀ hτ0).mpr hcard
    simpa only [S, τ, Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), one_div, inv_inv] using hdiv
  have hexp : 2 * ⌈7000 * (1 + 2 * (2 * K))⌉₊ = 2 * ⌈7000 * (1 + 4 * K)⌉₊ := by ring_nf
  rw [hexp] at hmain
  calc (Fintype.card G : ℝ) < ((8 * (2 * (#S + 1)) : ℕ) : ℝ) ^ (2 * ⌈7000 * (1 + 4 * K)⌉₊) := by
        exact_mod_cast hmain
    _ ≤ (16 * (2 ^ t + 1)) ^ (2 * ⌈7000 * (1 + 4 * K)⌉₊) := by
        gcongr
        cast_nlinarith

end Cslib.RotationMap
