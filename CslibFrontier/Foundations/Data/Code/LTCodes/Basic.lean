/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Tactic.LinarithCast
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LT Codes: Ideal and Robust Soliton Distributions

This module formalizes the degree distributions of Luby Transform (LT) codes [Luby2002].

## Main definitions

* `idealSoliton`, `idealSolitonPMF`: Ideal Soliton weights and `PMF` on `Finset.Icc 1 K`.
* `ltReleaseProb`, `ltCoverageProb`: single-step release and cumulative coverage kernels.
* `robustSolitonTau`, `robustSolitonNorm`, `robustSoliton`, `robustSolitonPMF`: Robust Soliton
  augmentation `τ`, normalization `β`, weights, and `PMF` on `Finset.Icc 1 K` with free `R, δ : ℝ`.

## Main results

* `release_kernel_eq`: binomial rewrite of the single-term LT release kernel.
* `idealSoliton_nonneg`, `sum_idealSoliton_eq_one`, `idealSolitonPMF_apply`,
  `idealSolitonPMF_toReal`, `expectedDegree_idealSoliton_eq`, `expectedDegree_idealSoliton`,
  `idealSoliton_release_prob_eq`, `ltCoverageProb_eq_sum_release`, `idealSoliton_cov_sum_eq`:
  Ideal Soliton normalization, `PMF` evaluation, logarithmic expected degree, exact `1 / K`
  release identity, and exact cumulative coverage sum.
* `robustSolitonTau_nonneg`, `one_le_robustSolitonNorm`, `robustSoliton_nonneg`,
  `sum_robustSoliton_eq_one`, `robustSolitonPMF_apply`, `robustSolitonPMF_toReal`,
  `robustSoliton_overhead_le`, `expectedDegree_robustSoliton_le`,
  `expectedDegree_robustSoliton_le_log`: Robust Soliton nonnegativity, unit-mass normalization,
  `PMF` evaluation, overhead upper bound, and logarithmic expected degree bounds.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal

/-! ### Binomial Release-Kernel Identity -/

/-- Binomial identity `d * (d - 1) * C(K, d) = K * (K - 1) * C(K - 2, d - 2)` for `2 ≤ d ≤ K`. -/
private theorem mul_choose_eq_mul_choose_sub_two {K d : ℕ} (hd : 2 ≤ d) (hdK : d ≤ K) :
    d * (d - 1) * K.choose d = K * (K - 1) * (K - 2).choose (d - 2) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (K' + 2) * (K' + 1).choose (d' + 1) = (K' + 2).choose (d' + 2) * (d' + 2) := by
    simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (K' + 1) (d' + 1)
  have h2 : (K' + 1) * K'.choose d' = (K' + 1).choose (d' + 1) * (d' + 1) :=
    Nat.add_one_mul_choose_eq K' d'
  calc
    (d' + 2) * (d' + 1) * (K' + 2).choose (d' + 2)
        = (d' + 1) * ((K' + 2).choose (d' + 2) * (d' + 2)) := by ring
    _ = (d' + 1) * ((K' + 2) * (K' + 1).choose (d' + 1)) := by rw [← h1]
    _ = (K' + 2) * ((K' + 1).choose (d' + 1) * (d' + 1)) := by ring
    _ = (K' + 2) * ((K' + 1) * K'.choose d') := by rw [← h2]
    _ = (K' + 2) * (K' + 1) * K'.choose d' := by ring

/-- Exact cross-multiplied release binomial identity in `ℕ`. -/
private theorem choose_release_nat_eq {K L d : ℕ} (hL : 1 ≤ L) (hd : 2 ≤ d)
    (hdL : d + L ≤ K + 1) :
    K * L * (K - L - 1).choose (d - 2) * (K - 1).choose L =
      d * (d - 1) * K.choose d * (K - d).choose (L - 1) := by
  have hdK : d ≤ K := by omega
  have hL1 : L * (K - 1).choose L = (K - 1) * (K - 2).choose (L - 1) := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq K' L').symm
  have hsym : (K - 2).choose (L - 1) * (K - L - 1).choose (d - 2) =
      (K - 2).choose (d - 2) * (K - d).choose (L - 1) := by
    have h1 := Nat.choose_mul (n := K - 2) (k := L + d - 3) (s := L - 1) (by omega)
    have h2 := Nat.choose_mul (n := K - 2) (k := L + d - 3) (s := d - 2) (by omega)
    have h3 : (L + d - 3).choose (L - 1) = (L + d - 3).choose (d - 2) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [show K - 2 - (L - 1) = K - L - 1 by omega,
      show L + d - 3 - (L - 1) = d - 2 by omega] at h1
    rw [show K - 2 - (d - 2) = K - d by omega,
      show L + d - 3 - (d - 2) = L - 1 by omega, ← h3] at h2
    exact h1.symm.trans h2
  calc
    K * L * (K - L - 1).choose (d - 2) * (K - 1).choose L
        = K * (L * (K - 1).choose L) * (K - L - 1).choose (d - 2) := by ring
    _ = K * ((K - 1) * (K - 2).choose (L - 1)) * (K - L - 1).choose (d - 2) := by rw [hL1]
    _ = K * (K - 1) * ((K - 2).choose (L - 1) * (K - L - 1).choose (d - 2)) := by ring
    _ = K * (K - 1) * ((K - 2).choose (d - 2) * (K - d).choose (L - 1)) := by rw [hsym]
    _ = K * (K - 1) * (K - 2).choose (d - 2) * (K - d).choose (L - 1) := by ring
    _ = d * (d - 1) * K.choose d * (K - d).choose (L - 1) := by
          rw [← mul_choose_eq_mul_choose_sub_two hd hdK]

/-- Real-valued single-term LT release kernel rewrite:
`L * C(K - L - 1, d - 2) / C(K, d) = (d * (d - 1) / K) * (C(K - d, L - 1) / C(K - 1, L))`. -/
theorem release_kernel_eq {K L d : ℕ} (hL : 1 ≤ L) (hd : 2 ≤ d) (hdL : d + L ≤ K + 1) :
    ((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ) =
      ((d : ℝ) * ((d : ℝ) - 1) / (K : ℝ)) *
        (((K - d).choose (L - 1) : ℝ) / ((K - 1).choose L : ℝ)) := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc1 : (0 : ℝ) < (K.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < ((K - 1).choose L : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnat : ((K * L * (K - L - 1).choose (d - 2) * (K - 1).choose L : ℕ) : ℝ) =
      ((d * (d - 1) * K.choose d * (K - d).choose (L - 1) : ℕ) : ℝ) := by
    exact_mod_cast choose_release_nat_eq hL hd hdL
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hnat
  field_simp [hK.ne', hc1.ne', hc2.ne']
  linarith

/-! ### Ideal Soliton Distribution -/

/-- The **Ideal Soliton Distribution** `ρ(d)` on `K` input symbols [Luby2002]:
`ρ(1) = 1 / K`, `ρ(d) = 1 / (d * (d - 1))` for `2 ≤ d ≤ K`, and `0` otherwise. -/
@[expose] noncomputable def idealSoliton (K d : ℕ) : ℝ :=
  if d = 1 ∧ 1 ≤ K then (1 : ℝ) / (K : ℝ)
  else if 2 ≤ d ∧ d ≤ K then (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1))
  else 0

/-- Every weight of the Ideal Soliton distribution is nonnegative. -/
theorem idealSoliton_nonneg (K d : ℕ) : 0 ≤ idealSoliton K d := by
  unfold idealSoliton
  split_ifs with h1 h2
  · positivity
  · have : (1 : ℝ) ≤ (d : ℝ) - 1 := by cast_linarith [h2.1]
    positivity
  · exact le_rfl

/-- Exact telescoping sum of `1 / (d * (d - 1))` for `2 ≤ d ≤ K`. -/
private theorem sum_inv_mul_pred {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 2 K, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) = 1 - (1 : ℝ) / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hm0, hm1]
    ring

/-- The Ideal Soliton distribution sums to `1` over `1 ≤ d ≤ K`. -/
theorem sum_idealSoliton_eq_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, idealSoliton K d = 1 := by
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnm : (1 : ℕ) ∉ Finset.Icc 2 K := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnm]
  have h1 : idealSoliton K 1 = (1 : ℝ) / (K : ℝ) := by simp [idealSoliton, hK]
  have hrest : ∑ d ∈ Finset.Icc 2 K, idealSoliton K d =
      ∑ d ∈ Finset.Icc 2 K, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have h2 := Finset.mem_Icc.mp hd
    simp [idealSoliton, show d ≠ 1 by omega, h2.1, h2.2]
  rw [h1, hrest, sum_inv_mul_pred hK]
  ring

/-- Verification proof that nonnegative weights `w` summing to `1` on `Icc 1 K` yield unit `PMF`
mass. -/
private theorem pmfOfIcc_sum_eq {K : ℕ} (w : ℕ → ℝ) (hw0 : ∀ d, 0 ≤ w d)
    (hw1 : ∑ d ∈ Finset.Icc 1 K, w d = 1) :
    ∑ d : Finset.Icc 1 K, ENNReal.ofReal (w d.val) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => hw0 d.val),
    show ∑ d : Finset.Icc 1 K, w d.val = ∑ d ∈ Finset.Icc 1 K, w d from
      Finset.sum_coe_sort _ _,
    hw1, ENNReal.ofReal_one]

/-- The Ideal Soliton distribution as a `PMF` on `Finset.Icc 1 K`. -/
@[expose] noncomputable def idealSolitonPMF {K : ℕ} (hK : 1 ≤ K) : PMF (Finset.Icc 1 K) :=
  PMF.ofFintype (fun d => ENNReal.ofReal (idealSoliton K d.val))
    (by exact pmfOfIcc_sum_eq (idealSoliton K) (idealSoliton_nonneg K) (sum_idealSoliton_eq_one hK))

@[simp] theorem idealSolitonPMF_apply {K : ℕ} (hK : 1 ≤ K) (d : Finset.Icc 1 K) :
    idealSolitonPMF hK d = ENNReal.ofReal (idealSoliton K d.val) := by
  rw [idealSolitonPMF, PMF.ofFintype_apply]

theorem idealSolitonPMF_toReal {K : ℕ} (hK : 1 ≤ K) (d : Finset.Icc 1 K) :
    (idealSolitonPMF hK d).toReal = idealSoliton K d.val := by
  rw [idealSolitonPMF_apply, ENNReal.toReal_ofReal (idealSoliton_nonneg K d.val)]

/-- Exact expected degree under the Ideal Soliton distribution: `E[d] = 1 / K + H_{K - 1}`. -/
theorem expectedDegree_idealSoliton_eq {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * idealSoliton K d =
      (1 : ℝ) / (K : ℝ) + (harmonic (K - 1) : ℝ) := by
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnm : (1 : ℕ) ∉ Finset.Icc 2 K := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnm]
  have h1 : ((1 : ℕ) : ℝ) * idealSoliton K 1 = (1 : ℝ) / (K : ℝ) := by
    simp [idealSoliton, hK]
  have hrest : ∑ d ∈ Finset.Icc 2 K, (d : ℝ) * idealSoliton K d = (harmonic (K - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd
      have := Finset.mem_Icc.mp hd
      simp only [Finset.mem_Icc]
      omega
    · intro a ha b hb hab
      have := Finset.mem_Icc.mp ha
      have := Finset.mem_Icc.mp hb
      omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      have h2 := Finset.mem_Icc.mp hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [idealSoliton, show d ≠ 1 by omega, false_and, ↓reduceIte, h2.1, h2.2, and_self]
      rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp [hd0]
  rw [h1, hrest]

/-- Expected degree bound for the Ideal Soliton distribution: `E[d] ≤ 1 + log K`. -/
theorem expectedDegree_idealSoliton {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * idealSoliton K d ≤ 1 + Real.log (K : ℝ) := by
  rw [expectedDegree_idealSoliton_eq hK]
  have hH : (1 : ℝ) / (K : ℝ) + (harmonic (K - 1) : ℝ) = (harmonic K : ℝ) := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      one_div, add_comm]
  rw [hH]
  exact harmonic_le_one_add_log K

/-- Single-step release probability under degree weights `w : ℕ → ℝ` when `L` input symbols
remain unprocessed (`1 ≤ L ≤ K - 1`). -/
@[expose] noncomputable def ltReleaseProb (K : ℕ) (w : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 (K - L + 1),
    w d * (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))

/-- Reversed hockey-stick identity over `Finset.Icc a b`:
`∑ x ∈ Icc a b, ((M - x).choose s : ℝ) = ((M - a + 1).choose (s + 1) : ℝ)` when `M - b = s`. -/
private theorem sum_Icc_sub_choose {M a b s : ℕ} (ha : a ≤ b) (hb : b ≤ M) (hMs : M - b = s) :
    ∑ x ∈ Finset.Icc a b, (((M - x).choose s : ℕ) : ℝ) =
      (((M - a + 1).choose (s + 1) : ℕ) : ℝ) := by
  have hbij : ∑ x ∈ Finset.Icc a b, (((M - x).choose s : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc s (M - a), ((j.choose s : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun x _ => M - x) ?_ ?_ ?_ ?_
    · intro x hx
      have := Finset.mem_Icc.mp hx
      simp only [Finset.mem_Icc]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have := Finset.mem_Icc.mp hx₁
      have := Finset.mem_Icc.mp hx₂
      omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨M - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [hbij, ← Nat.cast_sum, Nat.sum_Icc_choose (M - a) s]

/-- Exact Ideal Soliton single-step release identity [Luby2002]:
for every `1 ≤ L ≤ K - 1`, the release probability under `idealSoliton K` equals `1 / K`. -/
theorem idealSoliton_release_prob_eq {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    ltReleaseProb K (idealSoliton K) L = (1 : ℝ) / (K : ℝ) := by
  unfold ltReleaseProb
  have hterm : ∀ d ∈ Finset.Icc 2 (K - L + 1),
      idealSoliton K d * (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ)) =
        ((1 : ℝ) / ((K : ℝ) * ((K - 1).choose L : ℝ))) * (((K - d).choose (L - 1) : ℝ)) := by
    intro d hd
    have h2 := Finset.mem_Icc.mp hd
    have hdK : d ≤ K := by omega
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : (d : ℝ) - 1 ≠ 0 := by cast_linarith [h2.1]
    rw [release_kernel_eq hL h2.1 (by omega)]
    simp only [idealSoliton, show d ≠ 1 by omega, false_and, ↓reduceIte, h2.1, hdK, and_self]
    field_simp [hd0, hd1]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_Icc_sub_choose (M := K) (a := 2) (b := K - L + 1) (s := L - 1)
      (by omega) (by omega) (by omega),
    show K - 2 + 1 = K - 1 by omega, show L - 1 + 1 = L by omega]
  have hc : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hc]

/-- Cumulative coverage probability of a fixed input symbol under weights `w` when `L` input
symbols remain unprocessed. -/
@[expose] noncomputable def ltCoverageProb (K : ℕ) (w : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (K - L + 1),
    w d * (((K - L).choose (d - 1) : ℝ) / (K.choose d : ℝ))

/-- Hockey-stick sum of `C(K - m - 1, d - 2)` for `m ∈ Icc L (K - d + 1)`. -/
private theorem sum_Icc_choose_release_col {K L d : ℕ} (hL : 1 ≤ L) (hd : 2 ≤ d)
    (hdL : d ≤ K - L + 1) :
    ∑ m ∈ Finset.Icc L (K - d + 1), (((K - m - 1).choose (d - 2) : ℕ) : ℝ) =
      (((K - L).choose (d - 1) : ℕ) : ℝ) := by
  simp only [Nat.sub_right_comm _ _ 1]
  rw [sum_Icc_sub_choose (M := K - 1) (a := L) (b := K - d + 1) (s := d - 2)
      (by omega) (by omega) (by omega),
    show K - 1 - L + 1 = K - L by omega, show d - 2 + 1 = d - 1 by omega]

/-- Exact telescoping link between `ltCoverageProb` and `ltReleaseProb`:
`ltCoverageProb K w L = w 1 / K + ∑_{m=L}^{K-1} ltReleaseProb K w m / m`. -/
theorem ltCoverageProb_eq_sum_release {K L : ℕ} (w : ℕ → ℝ) (hL : 1 ≤ L) (hLK : L ≤ K) :
    ltCoverageProb K w L =
      w 1 / (K : ℝ) + ∑ m ∈ Finset.Icc L (K - 1), ltReleaseProb K w m / (m : ℝ) := by
  have hsplit : Finset.Icc 1 (K - L + 1) = insert 1 (Finset.Icc 2 (K - L + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnm : (1 : ℕ) ∉ Finset.Icc 2 (K - L + 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [ltCoverageProb, hsplit, Finset.sum_insert hnm]
  have h1 : w 1 * (((K - L).choose 0 : ℝ) / (K.choose 1 : ℝ)) = w 1 / (K : ℝ) := by
    simp [div_eq_mul_inv]
  rw [h1]
  congr 1
  have hinner : ∑ m ∈ Finset.Icc L (K - 1), ltReleaseProb K w m / (m : ℝ) =
      ∑ m ∈ Finset.Icc L (K - 1), ∑ d ∈ Finset.Icc 2 (K - L + 1),
        if d ≤ K - m + 1 then w d * (((K - m - 1).choose (d - 2) : ℝ) / (K.choose d : ℝ))
        else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.mp hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ltReleaseProb, Finset.sum_div, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 2 (K - L + 1)).filter (fun d => d ≤ K - m + 1) =
        Finset.Icc 2 (K - m + 1) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp [hm0]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_Icc.mp hd
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc L (K - 1)).filter (fun m => d ≤ K - m + 1) =
      Finset.Icc L (K - d + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, ← Finset.mul_sum, ← Finset.sum_div, sum_Icc_choose_release_col hL hd'.1 hd'.2]

/-- Exact Ideal Soliton cumulative coverage sum:
`K * ltCoverageProb K (idealSoliton K) L = ∑_{m = L}^K 1 / m`. -/
theorem idealSoliton_cov_sum_eq {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    (K : ℝ) * ltCoverageProb K (idealSoliton K) L =
      ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
  have hK : 1 ≤ K := by omega
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ltCoverageProb_eq_sum_release (idealSoliton K) hL hLK]
  have h1 : idealSoliton K 1 = (1 : ℝ) / (K : ℝ) := by simp [idealSoliton, hK]
  have hsum : ∑ m ∈ Finset.Icc L (K - 1), ltReleaseProb K (idealSoliton K) m / (m : ℝ) =
      ∑ m ∈ Finset.Icc L (K - 1), ((1 : ℝ) / (K : ℝ)) / (m : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.mp hm
    rw [idealSoliton_release_prob_eq (by omega) hm'.2]
  have hKsplit : ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) =
      (1 : ℝ) / (K : ℝ) + ∑ m ∈ Finset.Icc L (K - 1), (1 : ℝ) / (m : ℝ) := by
    rw [show Finset.Icc L K = Finset.Icc L ((K - 1) + 1) by
          congr 1
          omega,
      Finset.sum_Icc_succ_top (by omega : L ≤ (K - 1) + 1), show K - 1 + 1 = K by omega,
      add_comm]
  rw [h1, hsum, hKsplit, mul_add, Finset.mul_sum,
    show (K : ℝ) * ((1 : ℝ) / (K : ℝ) / (K : ℝ)) = (1 : ℝ) / (K : ℝ) by field_simp [hK0]]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp [hK0]

/-! ### Robust Soliton Distribution -/

/-- The Robust Soliton augmentation `τ(d)` with free real parameters `R, δ : ℝ`:
`τ(d) = R / (d * K)` for `1 ≤ d ≤ K` with `d < ⌊K / R⌋₊`, `R * log (R / δ) / K` at the spike
degree `M = ⌊K / R⌋₊` when `1 ≤ M ≤ K`, and `0` otherwise. Unlike [Luby2002]—which sets
`R = c * log (K / δ) * √K` with `K / R` treated as an integer—this parameterized variant allows
arbitrary positive reals `R, δ` and drops the spike from `robustSolitonNorm` (while keeping
`τ(d) = 0` for `d > K`) when `⌊K / R⌋₊ ∉ Finset.Icc 1 K` (i.e., for `K ≥ 1` and `R > 0`, when
`R > K` or `R ≤ K / (K + 1)`, while `R ≤ 0` gives `⌊K / R⌋₊ = 0`). -/
@[expose] noncomputable def robustSolitonTau (K : ℕ) (R δ : ℝ) (d : ℕ) : ℝ :=
  if K = 0 ∨ K < d then 0
  else if 1 ≤ d ∧ d < ⌊(K : ℝ) / R⌋₊ then R / ((d : ℝ) * (K : ℝ))
  else if d = ⌊(K : ℝ) / R⌋₊ ∧ 1 ≤ d then R * Real.log (R / δ) / (K : ℝ)
  else 0

/-- The Robust Soliton normalization constant `β = 1 + ∑_{d=1}^K τ(d)` (omitting the spike at
`⌊K / R⌋₊` when `⌊K / R⌋₊ ∉ Finset.Icc 1 K`). -/
@[expose] noncomputable def robustSolitonNorm (K : ℕ) (R δ : ℝ) : ℝ :=
  1 + ∑ d ∈ Finset.Icc 1 K, robustSolitonTau K R δ d

/-- The **Robust Soliton Distribution** `μ(d) = (ρ(d) + τ(d)) / β` for free positive reals
`R, δ : ℝ` [Luby2002]. -/
@[expose] noncomputable def robustSoliton (K : ℕ) (R δ : ℝ) (d : ℕ) : ℝ :=
  (idealSoliton K d + robustSolitonTau K R δ d) / robustSolitonNorm K R δ

/-- Nonnegativity of `τ(d)` whenever `0 < δ < R`. -/
theorem robustSolitonTau_nonneg {K : ℕ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (d : ℕ) :
    0 ≤ robustSolitonTau K R δ d := by
  have hR : 0 < R := hδ.trans hδR
  have hlog : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  unfold robustSolitonTau
  split_ifs <;> positivity

/-- `β ≥ 1` whenever `0 < δ < R`. -/
theorem one_le_robustSolitonNorm {K : ℕ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    1 ≤ robustSolitonNorm K R δ := by
  unfold robustSolitonNorm
  have hsum : 0 ≤ ∑ d ∈ Finset.Icc 1 K, robustSolitonTau K R δ d :=
    Finset.sum_nonneg fun d _ => robustSolitonTau_nonneg (K := K) hδ hδR d
  linarith

/-- Nonnegativity of `robustSoliton K R δ d`. -/
theorem robustSoliton_nonneg {K : ℕ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (d : ℕ) :
    0 ≤ robustSoliton K R δ d := by
  have hβ : 0 < robustSolitonNorm K R δ := by linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  exact div_nonneg (add_nonneg (idealSoliton_nonneg K d) (robustSolitonTau_nonneg hδ hδR d)) hβ.le

/-- The Robust Soliton distribution sums to `1` over `1 ≤ d ≤ K`. -/
theorem sum_robustSoliton_eq_one {K : ℕ} {R δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) :
    ∑ d ∈ Finset.Icc 1 K, robustSoliton K R δ d = 1 := by
  have hβ : robustSolitonNorm K R δ ≠ 0 := by
    linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  unfold robustSoliton
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_idealSoliton_eq_one hK,
    ← robustSolitonNorm, div_self hβ]

/-- The Robust Soliton distribution as a `PMF` on `Finset.Icc 1 K`. -/
@[expose] noncomputable def robustSolitonPMF {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) : PMF (Finset.Icc 1 K) :=
  PMF.ofFintype (fun d => ENNReal.ofReal (robustSoliton K R δ d.val))
    (by
      exact pmfOfIcc_sum_eq (robustSoliton K R δ) (robustSoliton_nonneg hδ hδR)
        (sum_robustSoliton_eq_one hK hδ hδR))

@[simp] theorem robustSolitonPMF_apply {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (d : Finset.Icc 1 K) :
    robustSolitonPMF hK hδ hδR d = ENNReal.ofReal (robustSoliton K R δ d.val) := by
  rw [robustSolitonPMF, PMF.ofFintype_apply]

theorem robustSolitonPMF_toReal {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (d : Finset.Icc 1 K) :
    (robustSolitonPMF hK hδ hδR d).toReal = robustSoliton K R δ d.val := by
  rw [robustSolitonPMF_apply, ENNReal.toReal_ofReal (robustSoliton_nonneg hδ hδR d.val)]

/-- Helper upper bound on the harmonic part of `∑ τ(d)`. -/
private theorem sum_tau_body_le {K n : ℕ} {R : ℝ} (hR : 0 < R) (hRK : R ≤ (K : ℝ))
    (hn : n ≤ ⌊(K : ℝ) / R⌋₊) :
    ∑ d ∈ Finset.Icc 1 n, R / ((d : ℝ) * (K : ℝ)) ≤
      (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R)) := by
  have hKR1 : (1 : ℝ) ≤ (K : ℝ) / R := (one_le_div hR).mpr hRK
  have hlogKR : 0 ≤ Real.log ((K : ℝ) / R) := Real.log_nonneg hKR1
  have hrewrite : ∑ d ∈ Finset.Icc 1 n, R / ((d : ℝ) * (K : ℝ)) =
      (R / (K : ℝ)) * (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Rat.cast_inv, Rat.cast_natCast]
    ring
  rw [hrewrite]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [harmonic_zero, Rat.cast_zero, mul_zero]
    positivity
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnKR : (n : ℝ) ≤ (K : ℝ) / R :=
      (by exact_mod_cast hn : (n : ℝ) ≤ (⌊(K : ℝ) / R⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    linarith [harmonic_le_one_add_log n, Real.log_le_log (Nat.cast_pos.mpr hn1) hnKR]

/-- **Robust Soliton Overhead Bound**:
`β ≤ 1 + (R / K) * (1 + log (K / R) + log (R / δ))` whenever `0 < δ < R ≤ K`. -/
theorem robustSoliton_overhead_le {K : ℕ} {R δ : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) (hRK : R ≤ (K : ℝ)) :
    robustSolitonNorm K R δ ≤
      1 + (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R) + Real.log (R / δ)) := by
  unfold robustSolitonNorm
  set M := ⌊(K : ℝ) / R⌋₊
  have hR : 0 < R := hδ.trans hδR
  have hK : 1 ≤ K := Nat.cast_pos.mp (hR.trans_le hRK)
  have hKne : K ≠ 0 := by omega
  have hKR1 : (1 : ℝ) ≤ (K : ℝ) / R := (one_le_div hR).mpr hRK
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hKR1)
  have hlogRd : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  have halg : (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R) + Real.log (R / δ)) =
      (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R)) + R * Real.log (R / δ) / (K : ℝ) := by ring
  by_cases hMK : M ≤ K
  · have hsum_eq : ∑ d ∈ Finset.Icc 1 K, robustSolitonTau K R δ d =
        (∑ d ∈ Finset.Icc 1 (M - 1), R / ((d : ℝ) * (K : ℝ))) +
          R * Real.log (R / δ) / (K : ℝ) := by
      have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 K := Finset.Icc_subset_Icc_right hMK
      rw [← Finset.sum_subset hsub]
      · rw [show Finset.Icc 1 M = Finset.Icc 1 ((M - 1) + 1) by
              congr 1
              omega,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ (M - 1) + 1), show M - 1 + 1 = M by omega]
        congr 1
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hd' := Finset.mem_Icc.mp hd
          simp [robustSolitonTau, hKne, show ¬ K < d by omega, hd'.1, show d < M by omega, M]
        · simp [robustSolitonTau, hKne, show ¬ K < M by omega, hM1, M]
      · intro d hd hnot
        have hd' := Finset.mem_Icc.mp hd
        have hgt : M < d := by
          simp only [Finset.mem_Icc] at hnot
          omega
        simp [robustSolitonTau, hKne, show ¬ K < d by omega, show ¬ (d < M) by omega,
          show d ≠ M by omega, M]
    rw [hsum_eq, halg]
    linarith [sum_tau_body_le (K := K) (n := M - 1) hR hRK (Nat.sub_le M 1)]
  · have hsum_eq : ∑ d ∈ Finset.Icc 1 K, robustSolitonTau K R δ d =
        ∑ d ∈ Finset.Icc 1 K, R / ((d : ℝ) * (K : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      simp [robustSolitonTau, hKne, show ¬ K < d by omega, hd'.1, show d < M by omega, M]
    rw [hsum_eq, halg]
    have hsp : 0 ≤ R * Real.log (R / δ) / (K : ℝ) := by positivity
    linarith [sum_tau_body_le (K := K) (n := K) hR hRK (by omega)]

/-- Helper bound `⌊K / R⌋₊ * R / K ≤ 1` for `1 ≤ K` and `0 < R`. -/
private theorem floor_div_mul_le {K : ℕ} {R : ℝ} (hK : 1 ≤ K) (hR : 0 < R) :
    (⌊(K : ℝ) / R⌋₊ : ℝ) * R / (K : ℝ) ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.mpr hK)]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hR.le).trans_eq
    (div_mul_cancel₀ _ hR.ne')

/-- Body contribution to `∑ d * τ(d)` is at most `1`. -/
private theorem sum_mul_tau_body_le {K : ℕ} {R δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) :
    ∑ d ∈ (Finset.Icc 1 K).filter (· < ⌊(K : ℝ) / R⌋₊),
      (d : ℝ) * robustSolitonTau K R δ d ≤ 1 := by
  set M := ⌊(K : ℝ) / R⌋₊
  have hconst : ∑ d ∈ (Finset.Icc 1 K).filter (· < M), (d : ℝ) * robustSolitonTau K R δ d =
      ∑ _d ∈ (Finset.Icc 1 K).filter (· < M), R / (K : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdM⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdK⟩
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [robustSolitonTau, show K ≠ 0 by omega, show ¬ K < d by omega, or_self,
      ↓reduceIte, hd1, hdM, and_self, M]
    field_simp [hd0]
  have hcard : ((Finset.Icc 1 K).filter (· < M)).card ≤ M :=
    (Finset.card_le_card fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2).trans_eq
      (Finset.card_range M)
  have hR : 0 < R := hδ.trans hδR
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  calc
    (((Finset.Icc 1 K).filter (· < M)).card : ℝ) * (R / (K : ℝ))
        ≤ (M : ℝ) * (R / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg hR.le (Nat.cast_nonneg K))
    _ = (M : ℝ) * R / (K : ℝ) := by ring
    _ ≤ 1 := floor_div_mul_le hK hR

/-- Spike contribution to `∑ d * τ(d)` is at most `log (R / δ)`. -/
private theorem sum_mul_tau_spike_le {K : ℕ} {R δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) :
    ∑ d ∈ (Finset.Icc 1 K).filter (fun d => ¬ (d < ⌊(K : ℝ) / R⌋₊)),
      (d : ℝ) * robustSolitonTau K R δ d ≤ Real.log (R / δ) := by
  set M := ⌊(K : ℝ) / R⌋₊
  have hKne : K ≠ 0 := by omega
  have hlogRd : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  by_cases hM : M ∈ Finset.Icc 1 K
  · rw [Finset.sum_eq_single M]
    · rcases Finset.mem_Icc.mp hM with ⟨hM1, hMK⟩
      simp only [robustSolitonTau, hKne, show ¬ K < M by omega, or_self, ↓reduceIte, lt_irrefl,
        and_false, hM1, and_self, M]
      rw [show (M : ℝ) * (R * Real.log (R / δ) / (K : ℝ)) =
        ((M : ℝ) * R / (K : ℝ)) * Real.log (R / δ) by ring]
      simpa using mul_le_mul_of_nonneg_right (floor_div_mul_le hK (hδ.trans hδR)) hlogRd.le
    · intro d hd hdM
      have hdK := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      simp [robustSolitonTau, hKne, show ¬ K < d by omega, (Finset.mem_filter.mp hd).2, hdM, M]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hM, lt_irrefl M⟩) hnot
  · exact (Finset.sum_eq_zero fun d hd => by
      have hd' := Finset.mem_filter.mp hd
      have hdK := (Finset.mem_Icc.mp hd'.1).2
      simp [robustSolitonTau, hKne, show ¬ K < d by omega, hd'.2,
        show d ≠ M from fun heq => hM (heq ▸ hd'.1), M]).trans_le hlogRd.le

/-- **Expected Degree Bound for Robust Soliton**:
`E_μ[d] ≤ 2 + log K + log (R / δ)` for all `1 ≤ K` and `0 < δ < R`. -/
theorem expectedDegree_robustSoliton_le {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤
      2 + Real.log (K : ℝ) + Real.log (R / δ) := by
  have hrewrite : ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d =
      (∑ d ∈ Finset.Icc 1 K, (d : ℝ) * idealSoliton K d +
        ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSolitonTau K R δ d) /
        robustSolitonNorm K R δ := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by
      unfold robustSoliton
      ring
  have hnum0 : 0 ≤ ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * idealSoliton K d +
      ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSolitonTau K R δ d :=
    add_nonneg
      (Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg d) (idealSoliton_nonneg K d))
      (Finset.sum_nonneg fun d _ =>
        mul_nonneg (Nat.cast_nonneg d) (robustSolitonTau_nonneg hδ hδR d))
  have htau : ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSolitonTau K R δ d ≤ 1 + Real.log (R / δ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (· < ⌊(K : ℝ) / R⌋₊)]
    linarith [sum_mul_tau_body_le hK hδ hδR, sum_mul_tau_spike_le hK hδ hδR]
  rw [hrewrite]
  have hdiv := div_le_self hnum0 (one_le_robustSolitonNorm (K := K) hδ hδR)
  linarith [expectedDegree_idealSoliton hK]

/-- Explicit `O(log (K / δ))` expected degree bound: `E_μ[d] ≤ 2 + 2 * log (K / δ)`
whenever `0 < δ ≤ 1` and `δ < R ≤ K`. -/
theorem expectedDegree_robustSoliton_le_log {K : ℕ} {R δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδR : δ < R) (hRK : R ≤ (K : ℝ)) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤
      2 + 2 * Real.log ((K : ℝ) / δ) := by
  have hR0 : 0 < R := hδ.trans hδR
  have hK0 : (0 : ℝ) < (K : ℝ) := hR0.trans_le hRK
  have hK : 1 ≤ K := Nat.cast_pos.mp hK0
  have h1 : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) / δ) :=
    Real.log_le_log hK0 (le_div_iff₀ hδ |>.mpr (by nlinarith))
  have h2 : Real.log (R / δ) ≤ Real.log ((K : ℝ) / δ) :=
    Real.log_le_log (div_pos hR0 hδ) (div_le_div_of_nonneg_right hRK hδ.le)
  linarith [expectedDegree_robustSoliton_le hK hδ hδR]

end Cslib.Code.LTCodes
