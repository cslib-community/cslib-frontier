/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSensitivityInfluence
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Probability.EfronStein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Peres block moments and exact chain-crossing identities

Block-partition identities and moment bounds underlying the exact constant in Peres's theorem for
linear threshold functions [Peres][Peres2004], [O'Donnell, Section 5.5][ODonnell2014].

## Main definitions
* `Cslib.BitString.blockSum`, `Cslib.BitString.binomWeight`, `Cslib.BitString.blockMidSum`,
  `Cslib.BitString.blockPairDiff`, `Cslib.BitString.blockPairDiffSqSum`,
  `Cslib.BitString.chainCrossingProb`.

## Main results
* `Cslib.BitString.binomWeight_le_succ`, `Cslib.BitString.binomWeight_mid_eq_centralBinom`,
  `Cslib.BitString.noiseSensitivity_inv_eq_abel_sum`,
  `Cslib.BitString.chainCrossingProb_eq_expect_rademacher`.
* `Cslib.BitString.centralBinom_div_four_pow_lt_inv_sqrt`,
  `Cslib.BitString.choose_half_div_two_pow_lt_sqrt`,
  `Cslib.BitString.binomWeight_le_mid_mul_exp`, `Cslib.BitString.binomWeight_mid_lt_sqrt`.
* `Cslib.BitString.exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos`,
  `Cslib.BitString.expect_abs_blockSum_le`, `Cslib.BitString.expect_blockMidSum_le`,
  `Cslib.BitString.expect_abs_blockSum_mul_le`, `Cslib.BitString.le_expect_blockPairDiffSqSum`.
* `Cslib.BitString.variance_blockPairDiffSqSum_le` ([EfronStein1981], [Steele1986]),
  `Cslib.BitString.expect_sum_blockPairDiff_pow_three_le`.

## References
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
* [B. Efron, C. Stein, *The Jackknife Estimate of Variance*][EfronStein1981]
* [J. M. Steele, *An Efron-Stein Inequality for Nonsymmetric Statistics*][Steele1986]
-/

public section

namespace Cslib.BitString

open Finset Function Filter Topology
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Block sums, binomial weights, and chain-crossing probability -/

/-- The signed weight sum of coordinates mapped into block `r : Fin m`. -/
@[expose] def blockSum {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m) (r : Fin m) : ℝ :=
  ∑ i with π i = r, a i * signVal (z i)

/-- The normalized binomial weight `C(m - 1, k - 1) / 2 ^ (m - 1)` appearing in Peres's
chain-crossing identity. -/
@[expose] noncomputable def binomWeight (m k : ℕ) : ℝ :=
  ((m - 1).choose (k - 1) : ℝ) / 2 ^ (m - 1)

/-- The sum of absolute block sums over the middle blocks `ℓ ≤ r < m - ℓ`. -/
@[expose] noncomputable def blockMidSum {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (ℓ : ℕ) : ℝ :=
  ∑ r : Fin m with ℓ ≤ r.val ∧ r.val < m - ℓ, |blockSum a z π r|

/-- The absolute difference `||W_r| - |W_{m - 1 - r}||` of the `r`-th outer block pair. -/
@[expose] noncomputable def blockPairDiff {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (ℓ : ℕ) (hℓ : 2 * ℓ ≤ m) (r : Fin ℓ) : ℝ :=
  |(|blockSum a z π ⟨r.val, by omega⟩| - |blockSum a z π ⟨m - 1 - r.val, by omega⟩|)|

/-- The sum of squares of the `ℓ` outer paired block differences. -/
@[expose] noncomputable def blockPairDiffSqSum {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (ℓ : ℕ) (hℓ : 2 * ℓ ≤ m) : ℝ :=
  ∑ r : Fin ℓ, blockPairDiff a z π ℓ hℓ r ^ 2

/-- The probability over uniform `(z, π)` that the canonical monotone chain crosses the
threshold within the middle blocks `ℓ ≤ r < m - ℓ`. -/
@[expose] noncomputable def chainCrossingProb (a : ι → ℝ) (θ : ℝ) (m ℓ : ℕ) : ℝ :=
  𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
    if |(∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
        (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) - θ| <
      blockMidSum a z π ℓ then (1 : ℝ) else 0

/-! ### Part A: Binomial weights, Abel summation, pair-swap symmetry, and Wallis bounds -/

/-- The binomial weights `binomWeight m ℓ` are nondecreasing up to the midpoint
`L = (m - 1) / 2`. -/
theorem binomWeight_le_succ {m ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ (m - 1) / 2) :
    binomWeight m ℓ ≤ binomWeight m (ℓ + 1) := by
  simp only [binomWeight, Nat.add_sub_cancel]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hmul : (m - 1).choose ℓ * ℓ = (m - 1).choose (ℓ - 1) * (m - ℓ) := by
    have h := Nat.choose_succ_right_eq (m - 1) (ℓ - 1)
    rwa [Nat.sub_add_cancel hℓ1, show m - 1 - (ℓ - 1) = m - ℓ by omega] at h
  exact_mod_cast Nat.le_of_mul_le_mul_right
    (hmul ▸ Nat.mul_le_mul_left _ (by omega : ℓ ≤ m - ℓ)) (by omega)

/-- For `m ≥ 1`, the midpoint binomial weight equals the normalized central binomial coefficient
`C(2 ⌊m / 2⌋, ⌊m / 2⌋) / 4 ^ ⌊m / 2⌋`. -/
theorem binomWeight_mid_eq_centralBinom {m : ℕ} (hm : 1 ≤ m) :
    binomWeight m ((m - 1) / 2 + 1) = ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
  simp only [binomWeight, Nat.add_sub_cancel]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, show (2 * s + 1) / 2 = s by omega,
      show 2 * (s + 1) / 2 = s + 1 by omega]
    have hchoose : (2 * (s + 1)).choose (s + 1) = 2 * (2 * s + 1).choose s := by
      have hsymm : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
        rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1), show 2 * s + 1 - s = s + 1 by omega]
      rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Nat.choose_succ_succ, hsymm]
      omega
    have h4 : (4 : ℝ) ^ (s + 1) = 2 * 2 ^ (2 * s + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ',
        show 2 * (s + 1) = 2 * s + 1 + 1 by omega]
    rw [hchoose, h4]; push_cast; ring
  · rw [show 2 * r + 1 - 1 = 2 * r by omega, show (2 * r) / 2 = r by omega,
      show (2 * r + 1) / 2 = r by omega, show (4 : ℝ) ^ r = 2 ^ (2 * r) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]

/-! #### Shared private helpers -/

private theorem signVal_decide_neg_mul (x : ℝ) : signVal (decide (x < 0)) * x = |x| := by
  by_cases hx : x < 0
  · simp only [hx, decide_true, signVal_true, abs_of_neg hx]; ring
  · simp only [hx, decide_false, signVal_false, abs_of_nonneg (not_lt.mp hx), one_mul]

private theorem card_filter_mid_fin {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) :
    #{r : Fin m | ℓ ≤ r.val ∧ r.val < m - ℓ} = m - 2 * ℓ :=
  (Finset.card_nbij (fun r : Fin m => r.val - ℓ)
    (fun r hr => mem_range.mpr (by dsimp only; have := (mem_filter.mp hr).2; omega))
    (fun r₁ hr₁ r₂ hr₂ h => by
      dsimp only at h
      have := (mem_filter.mp (mem_coe.mp hr₁)).2; have := (mem_filter.mp (mem_coe.mp hr₂)).2
      exact Fin.ext (by omega))
    (fun n hn => ⟨⟨n + ℓ, by have := mem_range.mp (mem_coe.mp hn); omega⟩,
      by simp only [mem_coe, mem_filter, mem_univ, true_and]
         have := mem_range.mp (mem_coe.mp hn); omega,
      by dsimp only; omega⟩)).trans (card_range (m - 2 * ℓ))

private def prodFunEquiv (α β : Type*) : ((ι → α) × (ι → β)) ≃ (ι → α × β) :=
  ⟨fun p i => (p.1 i, p.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
    fun _ => rfl, fun _ => rfl⟩

/-! #### Helpers for Lemma 4.1 -/

private theorem totalInfluence_comp_add_right {m : ℕ} (g : (Fin m → Bool) → Bool)
    (s : Fin m → Bool) :
    totalInfluence (fun w => signVal (g (w + s))) = totalInfluence (fun w => signVal (g w)) := by
  refine sum_congr rfl fun j _ => ?_
  simp only [influence_signVal]
  have hupd (w : Fin m → Bool) : update w j (!w j) + s = update (w + s) j (!(w + s) j) := by
    funext r; by_cases hr : r = j
    · subst hr; simp only [Pi.add_apply, update_self, Bool.add_eq_xor]
      cases w r <;> cases s r <;> rfl
    · simp only [Pi.add_apply, update_of_ne hr]
  simp only [hupd]
  exact Fintype.expect_equiv (Equiv.addRight s) _ _ fun _ => rfl

private theorem sum_choose_mul_sub_eq_sum_binomWeight {m : ℕ} (hm : 1 ≤ m) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) / 2 ^ m) * ((2 * (k : ℝ) - m) / m) * F k) =
      ∑ k ∈ Finset.Icc 1 m, binomWeight m k * ((F k - F (k - 1)) / 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h2m : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have h2p : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  have hIcc : (∑ k ∈ Finset.Icc 1 m, binomWeight m k * ((F k - F (k - 1)) / 2)) =
      ∑ j ∈ Finset.range m, binomWeight m (j + 1) * ((F (j + 1) - F j) / 2) := by
    rw [show Finset.Icc 1 m = (Finset.range m).image (· + 1) by
          ext k; simp only [mem_Icc, mem_image, mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ => by omega⟩,
      Finset.sum_image (fun _ _ _ _ h => by omega)]
    exact sum_congr rfl fun _ _ => by simp only [Nat.add_sub_cancel]
  have hA : (∑ k ∈ Finset.range (m + 1), (if 1 ≤ k then binomWeight m k / 2 else 0) * F k) =
      ∑ j ∈ Finset.range m, (binomWeight m (j + 1) / 2) * F (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [show ¬(1 ≤ 0) by omega, ite_false, zero_mul, add_zero]
    exact sum_congr rfl fun _ _ => by simp only [show ∀ j : ℕ, 1 ≤ j + 1 by omega, ite_true]
  have hB : (∑ k ∈ Finset.range (m + 1), (if k < m then binomWeight m (k + 1) / 2 else 0) * F k) =
      ∑ j ∈ Finset.range m, (binomWeight m (j + 1) / 2) * F j := by
    rw [Finset.sum_range_succ]; simp only [lt_self_iff_false, ite_false, zero_mul, add_zero]
    exact sum_congr rfl fun j hj => by simp only [mem_range.mp hj, ite_true]
  rw [hIcc, show (∑ j ∈ Finset.range m, binomWeight m (j + 1) * ((F (j + 1) - F j) / 2)) =
      (∑ j ∈ Finset.range m, (binomWeight m (j + 1) / 2) * F (j + 1)) -
        ∑ j ∈ Finset.range m, (binomWeight m (j + 1) / 2) * F j by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring,
    ← hA, ← hB, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← sub_mul]; congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Nat.choose_zero_right, Nat.cast_one, CharP.cast_eq_zero, mul_zero, zero_sub,
      show ¬(1 ≤ 0) by omega, ite_false, show 0 < m by omega, ite_true, binomWeight,
      Nat.add_sub_cancel, h2m]
    field_simp
  · by_cases hlt : k < m
    · simp only [show 1 ≤ k by omega, hlt, ite_true, binomWeight, Nat.add_sub_cancel, h2m]
      have h1 : (k : ℝ) * (m.choose k : ℝ) = m * ((m - 1).choose (k - 1) : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
        rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hk1] at hnat
        exact_mod_cast (by linarith : k * m.choose k = m * (m - 1).choose (k - 1))
      have h2 : (m.choose k : ℝ) = ((m - 1).choose (k - 1) : ℝ) + ((m - 1).choose k : ℝ) := by
        have hnat := Nat.choose_succ_succ (m - 1) (k - 1)
        simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hm, Nat.sub_add_cancel hk1] at hnat
        exact_mod_cast hnat
      field_simp; nlinarith
    · obtain rfl : k = m := by omega
      simp only [Nat.choose_self, Nat.cast_one, show 1 ≤ k by omega, ite_true,
        show ¬(k < k) by omega, ite_false, sub_zero, binomWeight, h2m]; field_simp; ring

private theorem sum_crossing_antitone {b : ℕ → Bool} (hb : Antitone b) {p q : ℕ} (hpq : p ≤ q) :
    (∑ k ∈ Finset.Icc (p + 1) q, (signVal (b k) - signVal (b (k - 1))) / 2) =
      if b p = true ∧ b q = false then 1 else 0 := by
  have hsum : (∑ k ∈ Finset.Icc (p + 1) q, (signVal (b k) - signVal (b (k - 1))) / 2) =
      (signVal (b q) - signVal (b p)) / 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq; clear hpq; induction d with
    | zero => simp only [add_zero, show Finset.Icc (p + 1) p = ∅ by
        ext; simp only [mem_Icc, notMem_empty, iff_false]; omega, sum_empty, sub_self, zero_div]
    | succ d ih =>
      rw [show Finset.Icc (p + 1) (p + (d + 1)) =
            insert (p + d + 1) (Finset.Icc (p + 1) (p + d)) by
            ext k; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel, ← add_assoc]
      ring
  rw [hsum]; have hle : b q ≤ b p := hb hpq
  cases h1 : b p <;> cases h2 : b q
  · simp only [signVal_false, sub_self, zero_div, Bool.false_eq_true, false_and, ite_false]
  · rw [h1, h2] at hle; exact absurd (hle rfl) Bool.false_ne_true
  · simp only [signVal_false, signVal_true, and_self, ite_true]; norm_num
  · simp only [signVal_true, sub_self, zero_div, Bool.true_eq_false, and_false, ite_false]

private theorem binomWeight_eq_abel_sum {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    binomWeight m k = binomWeight m 1 + ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2),
        if ℓ + 1 ≤ k ∧ k ≤ m - ℓ then binomWeight m (ℓ + 1) - binomWeight m ℓ else 0 := by
  let d := min (k - 1) (m - k)
  have hsymm : binomWeight m k = binomWeight m (d + 1) := by
    simp only [binomWeight, Nat.add_sub_cancel]; congr 1
    by_cases h : k - 1 ≤ m - k
    · rw [show d = k - 1 from min_eq_left h]
    · rw [show d = m - k from min_eq_right (by omega)]
      have := Nat.choose_symm (show k - 1 ≤ m - 1 by omega)
      rw [show m - 1 - (k - 1) = m - k by omega] at this; exact_mod_cast this.symm
  rw [hsymm, ← sum_filter,
    show (Finset.Icc 1 ((m - 1) / 2)).filter (fun ℓ => ℓ + 1 ≤ k ∧ k ≤ m - ℓ) =
      Finset.Icc 1 d by ext ℓ; simp only [mem_filter, mem_Icc]; omega]
  suffices ∀ t : ℕ, binomWeight m 1 + ∑ ℓ ∈ Finset.Icc 1 t,
      (binomWeight m (ℓ + 1) - binomWeight m ℓ) = binomWeight m (t + 1) from (this d).symm
  intro t; induction t with
  | zero => simp only [show Finset.Icc 1 0 = ∅ by decide, sum_empty, add_zero]
  | succ t ih =>
    rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
          ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp only [mem_Icc]; omega)]; linarith

/-- Any Boolean vector `w : Fin m → Bool` can be permuted so that its `false` entries occupy
the prefix `r < #{i | w i = false}`. -/
private theorem exists_perm_comp_eq_prefixThreshold {m : ℕ} (w : Fin m → Bool) :
    ∃ σ : Equiv.Perm (Fin m), ∀ r, w (σ r) = decide (#{i : Fin m | w i = false} ≤ r.val) := by
  set k := #{i : Fin m | w i = false}
  have hk_le : k ≤ m := by
    simpa only [card_univ, Fintype.card_fin] using
      card_le_univ (Finset.univ.filter fun r : Fin m => w r = false)
  have hcard_lt : Fintype.card {i : Fin m // i.val < k} = k := by
    rw [Fintype.card_subtype]
    exact (Finset.card_nbij (fun i : Fin m => i.val)
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := mem_range.mp hn; omega⟩,
        by simp only [mem_coe, mem_filter, mem_univ, true_and]; exact mem_range.mp hn, rfl⟩)).trans
      (card_range k)
  have hcard_w : Fintype.card {r : Fin m // w r = false} = k := Fintype.card_subtype _
  have hcard_ge : Fintype.card {i : Fin m // ¬i.val < k} = m - k := by
    have := Fintype.card_subtype_compl (fun i : Fin m => i.val < k)
    rw [Fintype.card_fin, hcard_lt] at this; omega
  have hcard_wc : Fintype.card {r : Fin m // ¬w r = false} = m - k := by
    have := Fintype.card_subtype_compl (fun r : Fin m => w r = false)
    rw [Fintype.card_fin, hcard_w] at this; omega
  let e₁ := Fintype.equivOfCardEq (hcard_lt.trans hcard_w.symm)
  let e₂ := Fintype.equivOfCardEq (hcard_ge.trans hcard_wc.symm)
  refine ⟨(Equiv.sumCompl (fun i : Fin m => i.val < k)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun r : Fin m => w r = false))), fun r => ?_⟩
  by_cases hr : r.val < k
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin m => i.val < k) hr, Sum.map_inl,
      Equiv.sumCompl_apply_inl, (e₁ ⟨r, hr⟩).property, show ¬(k ≤ r.val) by omega, decide_false]
  · have hwt : w (e₂ ⟨r, hr⟩).val = true := Bool.eq_true_of_not_eq_false (e₂ ⟨r, hr⟩).property
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply,
      Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin m => i.val < k) hr, Sum.map_inr,
      Equiv.sumCompl_apply_inr, hwt, show k ≤ r.val by omega, decide_true]

/-- The count of Boolean vectors in `Fin m → Bool` with `k` `false` entries is `C(m, k)`. -/
private theorem card_filter_count_false_eq_choose (m k : ℕ) :
    #(Finset.univ.filter fun w : Fin m → Bool => #{r : Fin m | w r = false} = k) = m.choose k := by
  rw [Finset.card_nbij (fun w => Finset.univ.filter fun r : Fin m => w r = false)
    (fun w hw => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hw).2⟩)
    (fun w₁ _ w₂ _ heq => funext fun r => by
      have hr := Finset.ext_iff.mp heq r; simp only [mem_filter, mem_univ, true_and] at hr
      cases h1 : w₁ r <;> cases h2 : w₂ r <;> simp_all)
    (fun s hs => ⟨fun r => decide (r ∉ s), by
      simp only [mem_coe, mem_filter, mem_univ, true_and]; convert (mem_powersetCard.mp hs).2
      ext r; simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_not],
      by ext r; simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_not]⟩),
    card_powersetCard, card_univ, Fintype.card_fin]

/-- Abel summation of binomial weights against an antitone Boolean chain `b : ℕ → Bool`. -/
private theorem abel_sum_antitone_crossing {m : ℕ} {b : ℕ → Bool} (hb : Antitone b) :
    (∑ k ∈ Finset.Icc 1 m, binomWeight m k * ((signVal (b k) - signVal (b (k - 1))) / 2)) =
      binomWeight m 1 * (if b 0 = true ∧ b m = false then (1 : ℝ) else 0) +
        ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2), (binomWeight m (ℓ + 1) - binomWeight m ℓ) *
          (if b ℓ = true ∧ b (m - ℓ) = false then (1 : ℝ) else 0) := by
  have hsplit :
      (∑ k ∈ Finset.Icc 1 m, binomWeight m k * ((signVal (b k) - signVal (b (k - 1))) / 2)) =
      binomWeight m 1 * (∑ k ∈ Finset.Icc 1 m, (signVal (b k) - signVal (b (k - 1))) / 2) +
      ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2), (binomWeight m (ℓ + 1) - binomWeight m ℓ) *
        (∑ k ∈ Finset.Icc (ℓ + 1) (m - ℓ), (signVal (b k) - signVal (b (k - 1))) / 2) := by
    rw [sum_congr rfl fun k hk => by
        rw [binomWeight_eq_abel_sum (mem_Icc.mp hk).1 (mem_Icc.mp hk).2, add_mul, sum_mul],
      sum_add_distrib, ← mul_sum, Finset.sum_comm]
    congr 1; refine sum_congr rfl fun ℓ hℓ => ?_; rw [mul_sum]; have := mem_Icc.mp hℓ
    refine (sum_subset (s₁ := Finset.Icc (ℓ + 1) (m - ℓ))
      (fun _ hk => by simp only [mem_Icc] at hk ⊢; omega)
      (fun _ _ hnot => by
        simp only [mem_Icc] at hnot; simp only [hnot, ite_false, zero_mul])).symm.trans
      (sum_congr rfl fun _ hk => by
        simp only [mem_Icc] at hk; simp only [hk.1, hk.2, and_self, ite_true])
  rw [hsplit, show Finset.Icc 1 m = Finset.Icc (0 + 1) m from rfl,
    sum_crossing_antitone hb (Nat.zero_le m)]
  congr 1; refine sum_congr rfl fun ℓ hℓ => ?_
  rw [sum_crossing_antitone hb (by have := (mem_Icc.mp hℓ).2; omega)]

omit [DecidableEq ι] in
/-- Threshold chain crossing at level `ℓ` (`2 * ℓ ≤ m`) is equivalent to the outer-prefix
difference lying within `blockMidSum a z π ℓ` of `θ`. -/
private theorem blockSum_chain_crossing_iff {m : ℕ} (a : ι → ℝ) (θ : ℝ)
    (z : ι → Bool) (π : ι → Fin m) {ℓ : ℕ} (hℓ : 2 * ℓ ≤ m)
    (hne : ∑ r : Fin m, |blockSum a z π r| * signVal (decide (m - ℓ ≤ r.val)) - θ ≠ 0) :
    (decide (∑ r : Fin m, |blockSum a z π r| * signVal (decide (ℓ ≤ r.val)) - θ < 0) = true ∧
      decide (∑ r : Fin m, |blockSum a z π r| * signVal (decide (m - ℓ ≤ r.val)) - θ < 0) = false) ↔
      |(∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
          (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) - θ| < blockMidSum a z π ℓ := by
  set A := ∑ r : Fin m with r.val < ℓ, |blockSum a z π r|
  set B := blockMidSum a z π ℓ
  set C := ∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|
  have hval (k : ℕ) : ∑ r : Fin m, |blockSum a z π r| * signVal (decide (k ≤ r.val)) =
      (∑ r : Fin m with r.val < k, |blockSum a z π r|) -
        ∑ r : Fin m with k ≤ r.val, |blockSum a z π r| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < k),
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun r hr => by
        have := (mem_filter.mp hr).2
        simp only [show ¬(k ≤ r.val) by omega, decide_false, signVal_false, mul_one]
    · exact sum_congr (by ext r; simp only [mem_filter, mem_univ, true_and, not_lt])
        fun r hr => by simp only [(mem_filter.mp hr).2, decide_true, signVal_true, mul_neg_one]
  have hsum_union (p q r : Fin m → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
      (hd : ∀ x, ¬(p x ∧ q x)) (he : ∀ x, r x ↔ p x ∨ q x) :
      (∑ x : Fin m with r x, |blockSum a z π x|) =
        (∑ x : Fin m with p x, |blockSum a z π x|) + ∑ x : Fin m with q x, |blockSum a z π x| := by
    rw [← sum_union (Finset.disjoint_filter.mpr fun x _ h1 h2 => hd x ⟨h1, h2⟩)]
    exact sum_congr (by ext x; simp only [mem_union, mem_filter, mem_univ, true_and, he])
      fun _ _ => rfl
  have hval1 : ∑ r : Fin m, |blockSum a z π r| * signVal (decide (ℓ ≤ r.val)) = A - (B + C) := by
    rw [hval]; congr 1; exact hsum_union _ _ _ (fun _ h => by omega) (fun _ => by omega)
  have hval2 :
      ∑ r : Fin m, |blockSum a z π r| * signVal (decide (m - ℓ ≤ r.val)) = (A + B) - C := by
    rw [hval]; congr 1; exact hsum_union _ _ _ (fun _ h => by omega) (fun _ => by omega)
  rw [hval2] at hne
  simp only [hval1, hval2, decide_eq_true_iff, decide_eq_false_iff_not, not_lt, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ => by have := lt_of_le_of_ne h2 hne.symm; constructor <;> linarith,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

omit [DecidableEq ι] in
/-- After flipping each block `r` whose `blockSum` is negative, the block-restricted LTF has
nonnegative weights `|blockSum a z π r|`, satisfies the strict sign inequality, and is monotone. -/
private theorem blockSum_signed_monotone {f : (ι → Bool) → Bool} {a : ι → ℝ} {θ : ℝ}
    (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ)) {m : ℕ}
    (z : ι → Bool) (π : ι → Fin m) :
    let s : Fin m → Bool := fun r => decide (blockSum a z π r < 0)
    let h : (Fin m → Bool) → Bool := fun w => f (z + fun i => (w + s) (π i))
    (∀ w, 0 < signVal (h w) * (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ)) ∧
    (∀ w, h w = decide (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ < 0)) ∧
    Monotone h := by
  intro s h
  have hsign (w : Fin m → Bool) :
      0 < signVal (h w) * (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ) := by
    have h0 := hf (z + fun i => (w + s) (π i))
    have hlin : ∑ i, a i * signVal ((z + fun i => (w + s) (π i)) i) =
        ∑ r : Fin m, blockSum a z π r * signVal ((w + s) r) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun r _ => ?_; simp only [blockSum, sum_mul]
      exact sum_congr rfl fun i hi => by
        simp only [Pi.add_apply, Bool.add_eq_xor, signVal_xor, (mem_filter.mp hi).2, mul_assoc]
    rw [hlin] at h0; convert h0 using 3
    exact sum_congr rfl fun r _ => by
      simp only [Pi.add_apply, Bool.add_eq_xor, signVal_xor, s]
      rw [← signVal_decide_neg_mul (blockSum a z π r)]; ring
  have hdecide (w : Fin m → Bool) :
      h w = decide (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ < 0) := by
    have hp := hsign w
    cases hval : h w <;>
      simp only [hval, signVal_false, signVal_true, one_mul, neg_mul, Left.neg_pos_iff] at hp
    · simp only [not_lt.mpr hp.le, decide_false]
    · simp only [hp, decide_true]
  refine ⟨hsign, hdecide, fun w₁ w₂ hw => ?_⟩
  simp only [hdecide, Bool.le_iff_imp]; intro ht
  refine decide_eq_true (lt_of_le_of_lt (sub_le_sub_right (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) θ) (of_decide_eq_true ht))
  have hr := hw r; cases h1 : w₁ r <;> cases h2 : w₂ r
  · exact le_rfl
  · simp only [signVal_true, signVal_false]; norm_num
  · rw [h1, h2] at hr; exact absurd (hr rfl) Bool.false_ne_true
  · exact le_rfl

/-- **Lemma 4.1 (Exact Chain-Crossing Identity & Abel Summation)** [Peres][Peres2004],
[O'Donnell, Section 5.5][ODonnell2014]. -/
theorem noiseSensitivity_inv_eq_abel_sum {f : (ι → Bool) → Bool} {a : ι → ℝ} {θ : ℝ}
    (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ)) {m : ℕ} (hm : 1 ≤ m) :
    noiseSensitivity (m : ℝ)⁻¹ f =
      binomWeight m 1 * chainCrossingProb a θ m 0 +
        ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2),
          (binomWeight m (ℓ + 1) - binomWeight m ℓ) * chainCrossingProb a θ m ℓ := by
  have : NeZero m := ⟨by omega⟩
  rw [noiseSensitivity_inv_eq_expect_totalInfluence, mul_expect]
  let s : (ι → Bool) → (ι → Fin m) → (Fin m → Bool) := fun z π r => decide (blockSum a z π r < 0)
  let h : (ι → Bool) → (ι → Fin m) → (Fin m → Bool) → Bool :=
    fun z π w => f (z + fun i => (w + s z π) (π i))
  have hsign (z : ι → Bool) (π : ι → Fin m) (w : Fin m → Bool) :
      0 < signVal (h z π w) * (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ) :=
    (blockSum_signed_monotone hf z π).1 w
  have hdecide (z : ι → Bool) (π : ι → Fin m) (w : Fin m → Bool) :
      h z π w = decide (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ < 0) :=
    (blockSum_signed_monotone hf z π).2.1 w
  have hmono (z : ι → Bool) (π : ι → Fin m) : Monotone (h z π) :=
    (blockSum_signed_monotone hf z π).2.2
  let cPt : ℕ → Fin m → Bool := fun k r => decide (k ≤ r.val)
  have hstep_z (z : ι → Bool) :
      ((m : ℝ)⁻¹ * 𝔼 π : ι → Fin m,
          totalInfluence fun w : Fin m → Bool => signVal (f (z + fun i => w (π i)))) =
        𝔼 π : ι → Fin m, ∑ k ∈ Finset.Icc 1 m,
          binomWeight m k * ((signVal (h z π (cPt k)) - signVal (h z π (cPt (k - 1)))) / 2) := by
    have hinf (π : ι → Fin m) :
        totalInfluence (fun w : Fin m → Bool => signVal (f (z + fun i => w (π i)))) =
          𝔼 w : Fin m → Bool, signVal (h z π w) * ∑ r : Fin m, signVal (w r) := by
      rw [← totalInfluence_comp_add_right (fun w => f (z + fun i => w (π i))) (s z π),
        totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone (hmono z π)]
      simp only [fourierCoeff, chi, prod_singleton, ← signVal_eq_neg_one_pow,
        ← expect_sum_comm, ← mul_sum]
    have hsym (w : Fin m → Bool) :
        (𝔼 π : ι → Fin m, signVal (h z π w)) =
          𝔼 π : ι → Fin m, signVal (h z π (cPt #{r : Fin m | w r = false})) := by
      obtain ⟨σ, hwσ⟩ := exists_perm_comp_eq_prefixThreshold w
      refine Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl ι) σ.symm) _ _ fun π =>
        congrArg signVal (by
          rw [hdecide, hdecide]; refine congrArg (fun x => decide (x - θ < 0)) ?_
          rw [← Equiv.sum_comp σ]; refine sum_congr rfl fun r _ => ?_
          have hblk : blockSum a z (σ.symm ∘ π) r = blockSum a z π (σ r) := by
            simp only [blockSum, comp_apply]
            exact sum_congr (by
              ext i; simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_eq]) fun _ _ => rfl
          change |blockSum a z π (σ r)| * signVal (w (σ r)) =
            |blockSum a z (σ.symm ∘ π) r| * signVal (cPt #{r : Fin m | w r = false} r)
          rw [hblk, hwσ])
    have hsum_sign (w : Fin m → Bool) :
        ∑ r : Fin m, signVal (w r) = 2 * (#{r : Fin m | w r = false} : ℝ) - m := by
      have hpt (r : Fin m) : signVal (w r) = 2 * (if w r = false then (1 : ℝ) else 0) - 1 := by
        cases w r <;> simp only [signVal_false, signVal_true, ite_true, Bool.true_eq_false,
          ite_false] <;> norm_num
      simp only [hpt, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    calc ((m : ℝ)⁻¹ * 𝔼 π : ι → Fin m,
            totalInfluence fun w : Fin m → Bool => signVal (f (z + fun i => w (π i))))
        = (m : ℝ)⁻¹ * 𝔼 w : Fin m → Bool,
            (∑ r : Fin m, signVal (w r)) * 𝔼 π : ι → Fin m, signVal (h z π w) := by
          congr 1; simp only [hinf]; rw [Finset.expect_comm]
          exact expect_congr rfl fun _ _ => by rw [mul_comm, ← expect_mul]
      _ = (2 ^ m : ℝ)⁻¹ * ∑ w : Fin m → Bool, ((2 * (#{r : Fin m | w r = false} : ℝ) - m) / m) *
            𝔼 π : ι → Fin m, signVal (h z π (cPt #{r : Fin m | w r = false})) := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, ← mul_assoc, mul_comm (m : ℝ)⁻¹,
            mul_assoc, mul_sum]
          congr 1; exact sum_congr rfl fun w _ => by rw [hsum_sign, hsym, div_eq_inv_mul]; ring
      _ = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) / 2 ^ m) * ((2 * (k : ℝ) - m) / m) *
              𝔼 π : ι → Fin m, signVal (h z π (cPt k)) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun w : Fin m → Bool => #{r : Fin m | w r = false})
            (t := Finset.range (m + 1)) (fun w _ => mem_range.mpr (Nat.lt_succ_of_le (by
              simpa only [card_univ, Fintype.card_fin] using
                card_le_univ (Finset.univ.filter fun r : Fin m => w r = false)))), mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2], sum_const,
            card_filter_count_false_eq_choose, nsmul_eq_mul]; ring
      _ = 𝔼 π : ι → Fin m, ∑ k ∈ Finset.Icc 1 m, binomWeight m k *
            ((signVal (h z π (cPt k)) - signVal (h z π (cPt (k - 1)))) / 2) := by
          rw [sum_choose_mul_sub_eq_sum_binomWeight hm, expect_sum_comm]
          exact sum_congr rfl fun _ _ => by
            rw [← expect_sub_distrib, Finset.expect_div, ← mul_expect]
  have hstep3 (z : ι → Bool) (π : ι → Fin m) :
      (∑ k ∈ Finset.Icc 1 m,
          binomWeight m k * ((signVal (h z π (cPt k)) - signVal (h z π (cPt (k - 1)))) / 2)) =
        binomWeight m 1 * (if |(∑ r : Fin m with r.val < 0, |blockSum a z π r|) -
            (∑ r : Fin m with m - 0 ≤ r.val, |blockSum a z π r|) - θ| < blockMidSum a z π 0
          then (1 : ℝ) else 0) +
        ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2), (binomWeight m (ℓ + 1) - binomWeight m ℓ) *
          (if |(∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
              (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) - θ| < blockMidSum a z π ℓ
            then (1 : ℝ) else 0) := by
    have hb_anti : Antitone (fun k => h z π (cPt k)) := fun k₁ k₂ hk => hmono z π fun r => by
      simp only [cPt, Bool.le_iff_imp, decide_eq_true_eq]; exact fun h2 => le_trans hk h2
    have hcross (ℓ : ℕ) (hℓ : 2 * ℓ ≤ m) : (h z π (cPt ℓ) = true ∧ h z π (cPt (m - ℓ)) = false) ↔
        |(∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
            (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) - θ| < blockMidSum a z π ℓ := by
      simp only [hdecide, cPt]
      exact blockSum_chain_crossing_iff a θ z π hℓ fun h0 => by
        have hp := hsign z π (cPt (m - ℓ)); rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
    rw [abel_sum_antitone_crossing hb_anti,
      if_congr (by simpa only [Nat.sub_zero] using hcross 0 (by omega)) rfl rfl]
    congr 1; refine sum_congr rfl fun ℓ hℓ => ?_
    rw [if_congr (hcross ℓ (by have := (mem_Icc.mp hℓ).2; omega)) rfl rfl]
  rw [expect_congr rfl fun z _ => (hstep_z z).trans (expect_congr rfl fun π _ => hstep3 z π)]
  simp only [expect_add_distrib, expect_sum_comm, ← mul_expect, chainCrossingProb]

/-! #### Lemma 4.2: Pair-Swap Symmetry -/

private def pairSwapFun {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) (j : Fin m) : Fin m :=
  if h1 : j.val < ℓ then if ε ⟨j.val, h1⟩ then ⟨m - 1 - j.val, by omega⟩ else j
  else if h2 : m - ℓ ≤ j.val then
    if ε ⟨m - 1 - j.val, by omega⟩ then ⟨m - 1 - j.val, by omega⟩ else j
  else j

private theorem pairSwapFun_involutive {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) :
    Function.Involutive (pairSwapFun hℓ ε) := by
  intro j; have hj := j.isLt
  by_cases h1 : j.val < ℓ
  · cases hε : ε ⟨j.val, h1⟩
    · simp only [pairSwapFun, h1, dite_true, hε, Bool.false_eq_true, ite_false]
    · have hidx : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin ℓ) = ⟨j.val, h1⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [pairSwapFun, h1, dite_true, hε, ite_true, show ¬(m - 1 - j.val < ℓ) by omega,
        show m - ℓ ≤ m - 1 - j.val by omega, dite_false, hidx]
      exact Fin.ext (by dsimp only; omega)
  · by_cases h2 : m - ℓ ≤ j.val
    · cases hε : ε ⟨m - 1 - j.val, by omega⟩
      · simp only [pairSwapFun, h1, h2, dite_false, dite_true, hε, Bool.false_eq_true, ite_false]
      · simp only [pairSwapFun, h1, h2, dite_false, dite_true, hε, ite_true,
          show m - 1 - j.val < ℓ by omega]
        exact Fin.ext (by dsimp only; omega)
    · simp only [pairSwapFun, h1, h2, dite_false]

private def pairSwap {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) : Equiv.Perm (Fin m) :=
  (pairSwapFun_involutive hℓ ε).toPerm

omit [DecidableEq ι] in
private theorem blockSum_comp_pairSwap {m ℓ : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) (r : Fin m) :
    blockSum a z (pairSwap hℓ ε ∘ π) r = blockSum a z π (pairSwap hℓ ε r) := by
  have hinv (j : Fin m) : pairSwap hℓ ε (pairSwap hℓ ε j) = j := pairSwapFun_involutive hℓ ε j
  simp only [blockSum, comp_apply]
  exact sum_congr (by
    ext i; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩) fun _ _ => rfl

/-- **Lemma 4.2 (Pair-Swap Symmetry)** for `chainCrossingProb`. -/
theorem chainCrossingProb_eq_expect_rademacher (a : ι → ℝ) (θ : ℝ) {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) :
    chainCrossingProb a θ m ℓ =
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, 𝔼 ε : Fin ℓ → Bool,
        if |∑ r : Fin ℓ, signVal (ε r) * blockPairDiff a z π ℓ hℓ r - θ| <
          blockMidSum a z π ℓ then (1 : ℝ) else 0 := by
  simp only [chainCrossingProb]; refine expect_congr rfl fun z _ => ?_
  let d : (ι → Fin m) → Fin ℓ → ℝ := fun π r =>
    |blockSum a z π ⟨r.val, by omega⟩| - |blockSum a z π ⟨m - 1 - r.val, by omega⟩|
  have houter (π : ι → Fin m) : (∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
      (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) = ∑ r : Fin ℓ, d π r := by
    have hL := Finset.sum_nbij (s := (Finset.univ : Finset (Fin ℓ)))
      (t := Finset.univ.filter fun r : Fin m => r.val < ℓ)
      (fun r => (⟨r.val, by omega⟩ : Fin m))
      (fun r _ => by simp only [mem_filter, mem_univ, true_and, r.isLt])
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j hj => ⟨⟨j.val, (mem_filter.mp (mem_coe.mp hj)).2⟩,
        mem_coe.mpr (mem_univ _), Fin.ext rfl⟩)
      (fun _ _ => rfl) (f := fun r : Fin ℓ => |blockSum a z π ⟨r.val, by omega⟩|)
      (g := fun r : Fin m => |blockSum a z π r|)
    have hR := Finset.sum_nbij (s := (Finset.univ : Finset (Fin ℓ)))
      (t := Finset.univ.filter fun r : Fin m => m - ℓ ≤ r.val)
      (fun r => (⟨m - 1 - r.val, by omega⟩ : Fin m))
      (fun r _ => by simp only [mem_filter, mem_univ, true_and]; omega)
      (fun _ _ _ _ h => by
        have := congrArg (Fin.val : Fin m → ℕ) h; dsimp only at this; exact Fin.ext (by omega))
      (fun j hj => ⟨⟨m - 1 - j.val, by
          have := (mem_filter.mp (mem_coe.mp hj)).2; have := j.isLt; omega⟩,
        mem_coe.mpr (mem_univ _), Fin.ext (by
          dsimp only; have := (mem_filter.mp (mem_coe.mp hj)).2; have := j.isLt; omega)⟩)
      (fun _ _ => rfl) (f := fun r : Fin ℓ => |blockSum a z π ⟨m - 1 - r.val, by omega⟩|)
      (g := fun r : Fin m => |blockSum a z π r|)
    rw [← hL, ← hR, sum_sub_distrib]
  have hswap (ε : Fin ℓ → Bool) (π : ι → Fin m) :
      ∑ r : Fin ℓ, d (pairSwap hℓ ε ∘ π) r = ∑ r : Fin ℓ, signVal (ε r) * d π r := by
    refine sum_congr rfl fun r _ => ?_; have hr := r.isLt; simp only [d, blockSum_comp_pairSwap]
    have hlt : pairSwap hℓ ε ⟨r.val, by omega⟩ =
        if ε r then ⟨m - 1 - r.val, by omega⟩ else ⟨r.val, by omega⟩ := by
      simp only [pairSwap, Function.Involutive.coe_toPerm, pairSwapFun, hr, dite_true, Fin.eta]
    have hge : pairSwap hℓ ε ⟨m - 1 - r.val, by omega⟩ =
        if ε r then ⟨r.val, by omega⟩ else ⟨m - 1 - r.val, by omega⟩ := by
      have hidx : (⟨m - 1 - (m - 1 - r.val), by omega⟩ : Fin ℓ) = r :=
        Fin.ext (by dsimp only; omega)
      simp only [pairSwap, Function.Involutive.coe_toPerm, pairSwapFun,
        show ¬(m - 1 - r.val < ℓ) by omega, show m - ℓ ≤ m - 1 - r.val by omega,
        dite_false, dite_true, hidx]
      split_ifs
      · exact Fin.ext (by dsimp only; omega)
      · rfl
    rw [hlt, hge]
    cases ε r <;> simp only [Bool.false_eq_true, ite_false, ite_true, signVal_false, signVal_true,
      one_mul, neg_mul, neg_sub]
  have hmid (ε : Fin ℓ → Bool) (π : ι → Fin m) :
      blockMidSum a z (pairSwap hℓ ε ∘ π) ℓ = blockMidSum a z π ℓ :=
    sum_congr rfl fun j hj => by
      have := (mem_filter.mp hj).2; rw [blockSum_comp_pairSwap]
      simp only [pairSwap, Function.Involutive.coe_toPerm, pairSwapFun,
        show ¬(j.val < ℓ) by omega, show ¬(m - ℓ ≤ j.val) by omega, dite_false]
  simp only [houter]
  have h1 :
      (𝔼 π : ι → Fin m, if |∑ r : Fin ℓ, d π r - θ| < blockMidSum a z π ℓ then (1 : ℝ) else 0) =
      𝔼 ε : Fin ℓ → Bool, 𝔼 π : ι → Fin m,
        if |∑ r : Fin ℓ, signVal (ε r) * d π r - θ| < blockMidSum a z π ℓ then (1 : ℝ) else 0 :=
    (Fintype.expect_const (ι := Fin ℓ → Bool) _).symm.trans <| expect_congr rfl fun ε _ =>
      (Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl ι) (pairSwap hℓ ε)) _ _ fun π => by
        change (if |∑ r, signVal (ε r) * d π r - θ| < blockMidSum a z π ℓ then (1 : ℝ) else 0) =
          if |∑ r, d (pairSwap hℓ ε ∘ π) r - θ| < blockMidSum a z (pairSwap hℓ ε ∘ π) ℓ then
            (1 : ℝ) else 0
        rw [hswap, hmid]).symm
  rw [h1, Finset.expect_comm]; refine expect_congr rfl fun π _ =>
    (Fintype.expect_equiv (Equiv.addRight fun r => decide (d π r < 0)) _ _ fun ε => ?_).symm
  congr 1
  refine congrArg (· < blockMidSum a z π ℓ)
    (congrArg abs (congrArg (· - θ) (sum_congr rfl fun r _ => ?_)))
  change signVal (ε r) * |d π r| = signVal (ε r + decide (d π r < 0)) * d π r
  rw [Bool.add_eq_xor, signVal_xor, mul_assoc, signVal_decide_neg_mul]

/-! #### Lemma 4.5: Wallis and Binomial Ratio Bounds -/

/-- **Lemma 4.5(1) (Sharp Wallis upper bound)**: `C(2r, r) / 4^r < 1 / √(π (r + 1 / 4))`. -/
theorem centralBinom_div_four_pow_lt_inv_sqrt (r : ℕ) :
    ((2 * r).choose r : ℝ) / 4 ^ r < 1 / √(Real.pi * (r + 1 / 4)) := by
  let c : ℕ → ℝ := fun n => (Nat.centralBinom n : ℝ) / 4 ^ n
  let a : ℕ → ℝ := fun n => c n ^ 2 * ((n : ℝ) + 1 / 4)
  have hc_pos (n : ℕ) : 0 < c n := by have := Nat.centralBinom_pos n; positivity
  have ha_strictMono : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    have hdiff : a (n + 1) - a n = c n ^ 2 / (4 * (2 * (n : ℝ) + 2) ^ 2) := by
      simp only [a, c, Real.centralBinom_div_four_pow_succ, Nat.cast_add, Nat.cast_one]
      have : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
      field_simp; ring
    have : 0 < c n ^ 2 / (4 * (2 * (n : ℝ) + 2) ^ 2) := by have := hc_pos n; positivity
    linarith
  have ha_tendsto : Tendsto a atTop (𝓝 (1 / Real.pi)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (4 * (2 * (n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (((tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_two' ℝ)).atTop_add
          tendsto_const_nhds).const_mul_atTop (by norm_num))
    have hfrac :
        Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 4) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
      have hlim : Tendsto (fun n : ℕ => 1 / 2 - 1 / (4 * (2 * (n : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      refine hlim.congr fun n => ?_; have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    have hprod := hfrac.mul (Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity))
    rw [show (1 / 2 : ℝ) * (Real.pi / 2)⁻¹ = 1 / Real.pi by
      have := Real.pi_pos.ne'; field_simp] at hprod
    refine hprod.congr fun n => ?_; rw [Real.Wallis.inv_W_eq]
    have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    simp only [a, c]; field_simp
  have ha_lt : a r < 1 / Real.pi := (ha_strictMono (Nat.lt_succ_self r)).trans_le <|
    ge_of_tendsto ha_tendsto (eventually_atTop.mpr ⟨r + 1, fun _ hn => ha_strictMono.monotone hn⟩)
  have hpi := Real.pi_pos
  have hsq : c r ^ 2 < 1 / (Real.pi * ((r : ℝ) + 1 / 4)) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 := mul_lt_mul_of_pos_left ha_lt hpi; rw [mul_one_div_cancel hpi.ne'] at h1
    simpa only [a, mul_assoc, mul_left_comm] using h1
  have hsqrt : c r < √(1 / (Real.pi * ((r : ℝ) + 1 / 4))) := by
    rw [← Real.sqrt_sq (hc_pos r).le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  simpa only [c, Nat.centralBinom_eq_two_mul_choose] using hsqrt

/-- **Lemma 4.5(2)**: `C(d, ⌊d / 2⌋) / 2 ^ d < √(2 / (π d))` for all `d ≥ 1`. -/
theorem choose_half_div_two_pow_lt_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (d.choose (d / 2) : ℝ) / 2 ^ d < √(2 / (Real.pi * d)) := by
  have hpi := Real.pi_pos
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' d
  · have hr : 1 ≤ r := by omega
    rw [show 2 * r / 2 = r by omega, show (2 : ℝ) ^ (2 * r) = 4 ^ r by rw [pow_mul]; norm_num]
    refine (centralBinom_div_four_pow_lt_inv_sqrt r).trans ?_
    rw [show √(2 / (Real.pi * ((2 * r : ℕ) : ℝ))) = 1 / √(Real.pi * r) by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℝ) / (Real.pi * (2 * r)) = 1 / (Real.pi * r) by field_simp,
        Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
  · have hchoose : ((2 * r + 1).choose ((2 * r + 1) / 2) : ℝ) / 2 ^ (2 * r + 1) =
        ((2 * (r + 1)).choose (r + 1) : ℝ) / 4 ^ (r + 1) := by
      simpa only [binomWeight, show 2 * r + 2 - 1 = 2 * r + 1 by omega, Nat.add_sub_cancel,
        show (2 * r + 2) / 2 = r + 1 by omega] using
        binomWeight_mid_eq_centralBinom (m := 2 * r + 2) (by omega)
    rw [hchoose]; refine (centralBinom_div_four_pow_lt_inv_sqrt (r + 1)).trans ?_
    rw [show √(2 / (Real.pi * ((2 * r + 1 : ℕ) : ℝ))) = 1 / √(Real.pi * ((r : ℝ) + 1 / 2)) by
      push_cast
      rw [show (2 : ℝ) / (Real.pi * (2 * (r : ℝ) + 1)) = 1 / (Real.pi * ((r : ℝ) + 1 / 2)) by
          have : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
          field_simp, Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by push_cast; nlinarith))

private theorem nonneg_of_hasDerivAt_nonneg_Icc {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ s, HasDerivAt f (f' s) s) (h0 : 0 ≤ f 0) (h' : ∀ s ∈ Set.Icc 0 b, 0 ≤ f' s) :
    ∀ t ∈ Set.Icc 0 b, 0 ≤ f t := fun t ht =>
  h0.trans (monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hf s).deriv]; exact h' s (interior_subset hs))
    ⟨le_rfl, hb⟩ ht ht.1)

private theorem one_sub_div_one_add_le_exp_neg_two_mul {x : ℝ} (hx : 0 ≤ x) :
    (1 - x) / (1 + x) ≤ Real.exp (-(2 * x)) := by
  have h0x := nonneg_of_hasDerivAt_nonneg_Icc hx
    (f := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t)
    (f' := fun t => t * (Real.exp t - Real.exp (-t)))
    (fun t => by
      convert (((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_neg t).exp).sub
        (((hasDerivAt_id' t).const_sub 1).mul (Real.hasDerivAt_exp t)) using 1; ring)
    (by simp only [add_zero, neg_zero, Real.exp_zero, sub_zero, mul_one, sub_self, le_rfl])
    (fun t ht => mul_nonneg ht.1
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [ht.1])))) x ⟨hx, le_rfl⟩
  rw [div_le_iff₀ (by linarith : 0 < 1 + x)]
  calc 1 - x = ((1 - x) * Real.exp x) * Real.exp (-x) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ ((1 + x) * Real.exp (-x)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-(2 * x)) * (1 + x) := by
        rw [mul_assoc, ← Real.exp_add, show -x + -x = -(2 * x) by ring, mul_comm]

/-- **Lemma 4.5(3a) (Gaussian tail of binomial weights)**. -/
theorem binomWeight_le_mid_mul_exp {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ (m - 1) / 2) :
    binomWeight m ℓ ≤
      binomWeight m ((m - 1) / 2 + 1) * Real.exp (-(((m : ℝ) - 2 * ℓ) ^ 2 / (2 * m))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ (m - 1) / 2 →
      binomWeight m r ≤ binomWeight m (r + 1) * Real.exp (-(2 * ((m : ℝ) - 2 * r) / m)) := by
    intro r hr1 hrL
    have hmr : (m : ℝ) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ r by omega))
    have hratio : binomWeight m r = ((r : ℝ) / ((m : ℝ) - r)) * binomWeight m (r + 1) := by
      simp only [binomWeight, Nat.add_sub_cancel]
      have hmul : ((m - 1).choose r : ℝ) * r = ((m - 1).choose (r - 1) : ℝ) * ((m : ℝ) - r) := by
        have h := Nat.choose_succ_right_eq (m - 1) (r - 1)
        rw [Nat.sub_add_cancel hr1, show m - 1 - (r - 1) = m - r by omega] at h
        have h' : (((m - 1).choose r * r : ℕ) : ℝ) =
            (((m - 1).choose (r - 1) * (m - r) : ℕ) : ℝ) := by exact_mod_cast h
        push_cast [Nat.cast_sub (show r ≤ m by omega)] at h'; exact h'
      have : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
      rw [div_mul_div_comm, mul_comm (r : ℝ), hmul]; field_simp
    rw [hratio, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by simp only [binomWeight]; positivity)
    set x : ℝ := ((m : ℝ) - 2 * r) / m
    have h2r : (2 * r : ℝ) ≤ m := by exact_mod_cast (show 2 * r ≤ m by omega)
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hmpos.le
    rw [show (r : ℝ) / ((m : ℝ) - r) = (1 - x) / (1 + x) by
        simp only [x]
        rw [show 1 + ((m : ℝ) - 2 * r) / m = 2 * ((m : ℝ) - r) / m by field_simp; ring,
          show 1 - ((m : ℝ) - 2 * r) / m = 2 * (r : ℝ) / m by field_simp; ring]
        field_simp,
      show -(2 * ((m : ℝ) - 2 * r) / m) = -(2 * x) by simp only [x]; ring]
    exact one_sub_div_one_add_le_exp_neg_two_mul hx0
  let L := (m - 1) / 2
  have hprod : ∀ d : ℕ, ℓ + d ≤ L + 1 → binomWeight m ℓ ≤ binomWeight m (ℓ + d) *
        Real.exp (-(2 / (m : ℝ) * ∑ j ∈ Finset.range d, ((m : ℝ) - 2 * ((ℓ + j : ℕ) : ℝ)))) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [add_zero, Finset.range_zero, sum_empty, mul_zero, neg_zero, Real.exp_zero,
        mul_one, le_refl]
    | succ d ih =>
      intro hd; refine (ih (by omega)).trans <| (mul_le_mul_of_nonneg_right
        (hstep (ℓ + d) (by omega) (by omega)) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_assoc]; congr 2; ring
  have hmain := hprod (L + 1 - ℓ) (by omega); rw [show ℓ + (L + 1 - ℓ) = L + 1 by omega] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by simp only [binomWeight]; positivity))
  set n := L + 1 - ℓ
  have hsum_j : 2 * ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    clear hmain hprod hstep hℓL hℓ1; induction n with
    | zero => simp only [Finset.range_zero, sum_empty, mul_zero, CharP.cast_eq_zero, zero_mul]
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hsum_val :
      (∑ j ∈ Finset.range n, ((m : ℝ) - 2 * ((ℓ + j : ℕ) : ℝ))) =
        (n : ℝ) * ((m : ℝ) - 2 * ℓ - n + 1) := by
    rw [show (∑ j ∈ Finset.range n, ((m : ℝ) - 2 * ((ℓ + j : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range n, (((m : ℝ) - 2 * ℓ) - 2 * (j : ℝ)) from
          sum_congr rfl fun _ _ => by push_cast; ring,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, hsum_j]; ring
  have hquad : ((m : ℝ) - 2 * ℓ) ^ 2 / 4 ≤ (n : ℝ) * ((m : ℝ) - 2 * ℓ - n + 1) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
    · have h2n : ((2 * n : ℕ) : ℝ) = ((2 * r - 2 * ℓ : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * n = 2 * r - 2 * ℓ by omega)
      push_cast [Nat.cast_sub (show 2 * ℓ ≤ 2 * r by omega)] at h2n ⊢; nlinarith
    · have h2n : ((2 * n : ℕ) : ℝ) = ((2 * r + 1 + 1 - 2 * ℓ : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * n = 2 * r + 1 + 1 - 2 * ℓ by omega)
      push_cast [Nat.cast_sub (show 2 * ℓ ≤ 2 * r + 1 + 1 by omega)] at h2n ⊢; nlinarith
  rw [hsum_val]
  have := mul_le_mul_of_nonneg_left hquad (show (0 : ℝ) ≤ 2 / m by positivity)
  have : 2 / (m : ℝ) * (((m : ℝ) - 2 * ℓ) ^ 2 / 4) = ((m : ℝ) - 2 * ℓ) ^ 2 / (2 * m) := by
    field_simp; ring
  linarith

/-- **Lemma 4.5(3b)**: for `m ≥ 2`, `binomWeight m ((m - 1) / 2 + 1) < √(2 / (π (m - 1 / 2)))`. -/
theorem binomWeight_mid_lt_sqrt {m : ℕ} (hm : 2 ≤ m) :
    binomWeight m ((m - 1) / 2 + 1) < √(2 / (Real.pi * ((m : ℝ) - 1 / 2))) := by
  rw [binomWeight_mid_eq_centralBinom (by omega)]
  refine (centralBinom_div_four_pow_lt_inv_sqrt (m / 2)).trans_le ?_
  have hpi := Real.pi_pos; have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [show √(2 / (Real.pi * ((m : ℝ) - 1 / 2))) = 1 / √(Real.pi * (((m : ℝ) - 1 / 2) / 2)) by
    rw [show (2 : ℝ) / (Real.pi * ((m : ℝ) - 1 / 2)) = 1 / (Real.pi * (((m : ℝ) - 1 / 2) / 2)) by
      have : (m : ℝ) - 1 / 2 ≠ 0 := by linarith
      field_simp, Real.sqrt_div zero_le_one, Real.sqrt_one]]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hpi.le))
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show 2 * r / 2 = r by omega]; push_cast; linarith
  · rw [show (2 * r + 1) / 2 = r by omega]; push_cast; linarith

/-! ### Part B: Huygens–Cusa, Fourier `|x|`, sparse Khintchine, and negative correlation -/

/-- **Lemma 4.3(1) (Huygens–Cusa exponential cosine bound)**. -/
theorem exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos {p u : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 3) :
    Real.exp (-(p * u ^ 2 / 2)) ≤ 1 - p * (1 - Real.cos u) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.exp (-(p * x ^ 2 / 2)) ≤ 1 - p * (1 - Real.cos x) by
    simpa only [sq_abs, Real.cos_abs] using hnonneg |u| (abs_nonneg u)
  intro x hx
  have hconv_at (y : ℝ) :
      Real.exp (-(p * y ^ 2 / 2)) ≤ (1 - 3 * p) + (3 * p) * Real.exp (-(y ^ 2 / 6)) := by
    rw [show -(p * y ^ 2 / 2) = (1 - 3 * p) * 0 + (3 * p) * (-(y ^ 2 / 6)) by ring]
    simpa only [smul_eq_mul, Real.exp_zero, mul_one] using
      convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(y ^ 2 / 6)))
        (by linarith) (by linarith) (by ring)
  by_cases hpi : Real.pi ≤ x
  · have hexp_32 : (3 : ℝ) < Real.exp (3 / 2) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, sum_empty, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at h
      linarith
    have hexp_pi : Real.exp (-(Real.pi ^ 2 / 6)) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 3),
        one_div, inv_inv]
      exact (hexp_32.trans (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three]))).le
    have hsq : Real.pi ^ 2 ≤ x ^ 2 := by nlinarith [Real.pi_pos]
    have hmono : Real.exp (-(p * x ^ 2 / 2)) ≤ Real.exp (-(p * Real.pi ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [hconv_at Real.pi, Real.neg_one_le_cos x]
  · have hψ2 : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Real.sin t - t * Real.cos t := fun t ht => by
      by_cases hhalf : t ≤ Real.pi / 2
      · exact nonneg_of_hasDerivAt_nonneg_Icc (by linarith [Real.pi_pos])
          (f := fun s => Real.sin s - s * Real.cos s) (f' := fun s => s * Real.sin s)
          (fun s => by
            convert (Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))
              using 1; ring)
          (by simp only [Real.sin_zero, zero_mul, sub_zero, le_rfl])
          (fun s hs => mul_nonneg hs.1
            (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))))
          t ⟨ht.1, hhalf⟩
      · nlinarith [ht.1, Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2,
          Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.mp hhalf).le
            (by linarith [ht.2, Real.pi_pos])]
    have hψ1 := nonneg_of_hasDerivAt_nonneg_Icc Real.pi_pos.le
      (f := fun s => 2 - 2 * Real.cos s - s * Real.sin s)
      (f' := fun s => Real.sin s - s * Real.cos s)
      (fun s => by
        convert (((Real.hasDerivAt_cos s).const_mul 2).const_sub 2).sub
          ((hasDerivAt_id' s).mul (Real.hasDerivAt_sin s)) using 1; ring)
      (by simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_self, le_rfl]) hψ2
    have hψ0 := nonneg_of_hasDerivAt_nonneg_Icc Real.pi_pos.le
      (f := fun s => s * (2 + Real.cos s) - 3 * Real.sin s)
      (f' := fun s => 2 - 2 * Real.cos s - s * Real.sin s)
      (fun s => by
        convert ((hasDerivAt_id' s).mul ((Real.hasDerivAt_cos s).const_add 2)).sub
          ((Real.hasDerivAt_sin s).const_mul 3) using 1; ring)
      (by simp only [zero_mul, Real.sin_zero, mul_zero, sub_self, le_rfl]) hψ1
    have h3le := nonneg_of_hasDerivAt_nonneg_Icc Real.pi_pos.le
      (f := fun s => (2 + Real.cos s) * Real.exp (s ^ 2 / 6) - 3)
      (f' := fun s => (s * (2 + Real.cos s) - 3 * Real.sin s) / 3 * Real.exp (s ^ 2 / 6))
      (fun s => by
        convert (((Real.hasDerivAt_cos s).const_add 2).mul
          ((hasDerivAt_pow 2 s).div_const 6).exp).sub_const 3 using 1; ring)
      (by
        simp only [Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
        norm_num)
      (fun s hs => mul_nonneg (div_nonneg (hψ0 s hs) (by norm_num)) (Real.exp_pos _).le)
      x ⟨hx, (not_le.mp hpi).le⟩
    have hthird : Real.exp (-(x ^ 2 / 6)) ≤ (2 + Real.cos x) / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), Real.exp_neg, mul_comm _ (3 : ℝ),
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    nlinarith [hconv_at x]

/-! #### Improper Fourier and Gaussian integrals for Lemma 4.3 -/

private theorem integrableOn_expect {α : Type*} [Fintype α] (g : α → ℝ → ℝ)
    (hg : ∀ a, MeasureTheory.IntegrableOn (g a) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun t => 𝔼 a : α, g a t) (Set.Ioi 0) := by
  have hsum : ∀ s : Finset α, MeasureTheory.IntegrableOn (fun t => ∑ a ∈ s, g a t) (Set.Ioi 0) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp only [sum_empty]; exact MeasureTheory.integrable_zero ..
    | insert a s ha ih => simp only [sum_insert ha]; exact (hg a).add ih
  rw [show (fun t => 𝔼 a : α, g a t) = fun t => (∑ a : α, g a t) / (Fintype.card α : ℝ) from
    funext fun _ => Fintype.expect_eq_sum_div_card _]
  exact (hsum Finset.univ).div_const _

private theorem integral_expect_comm {α : Type*} [Fintype α] (g : α → ℝ → ℝ)
    (hg : ∀ a, MeasureTheory.IntegrableOn (g a) (Set.Ioi 0)) :
    (𝔼 a : α, ∫ t in Set.Ioi (0 : ℝ), g a t) = ∫ t in Set.Ioi (0 : ℝ), 𝔼 a : α, g a t := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_finsetSum Finset.univ fun a _ => hg a]

private theorem expect2_integral_comm {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ → ℝ)
    (hg : ∀ a b, MeasureTheory.IntegrableOn (g a b) (Set.Ioi 0)) :
    (𝔼 a : α, 𝔼 b : β, ∫ t in Set.Ioi (0 : ℝ), g a b t) =
      ∫ t in Set.Ioi (0 : ℝ), 𝔼 a : α, 𝔼 b : β, g a b t := by
  rw [expect_congr rfl fun a _ => integral_expect_comm (g a) (hg a),
    integral_expect_comm _ fun a => integrableOn_expect (g a) (hg a)]

private theorem one_sub_cos_le_sq_div_two (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  linarith [exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos
      (p := 1 / 3) (u := u) (by norm_num) le_rfl,
    Real.add_one_le_exp (-(1 / 3 * u ^ 2 / 2))]

private theorem integrableOn_one_div_one_add_sq_Ioi :
    MeasureTheory.IntegrableOn (fun s : ℝ => 1 / (1 + s ^ 2)) (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun s _ => Real.hasDerivAt_arctan s)
    (fun _ _ => by positivity) (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

private theorem integrableOn_Ioi_of_bounds {f : ℝ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcont : ContinuousOn f (Set.Ioi 0)) (hnn : ∀ t > 0, 0 ≤ f t)
    (hle1 : ∀ t, 0 < t → t ≤ 1 → f t ≤ C₁) (hgt1 : ∀ t, 1 < t → f t ≤ C₂ / t ^ 2) :
    MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
  refine (integrableOn_one_div_one_add_sq_Ioi.const_mul (2 * (C₁ + C₂))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht; rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ht0), mul_one_div]
  by_cases h1 : t ≤ 1
  · refine (hle1 t ht0 h1).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have h1' : 1 < t := not_le.mp h1
    refine (hgt1 t h1').trans ((div_le_div_iff₀ (sq_pos_of_pos ht0) (by positivity)).mpr ?_)
    have : 1 ≤ t ^ 2 := by nlinarith
    nlinarith

private theorem integrableOn_one_sub_cos_div_sq_Ioi (x : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.cos (t * x)) / t ^ 2) (Set.Ioi 0) :=
  integrableOn_Ioi_of_bounds (C₁ := x ^ 2 / 2) (C₂ := 2) (by positivity) (by norm_num)
    ((continuousOn_const.sub
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn).div
      (continuous_pow 2).continuousOn fun _ ht => pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne')
    (fun t _ => div_nonneg (by linarith [Real.cos_le_one (t * x)]) (sq_nonneg t))
    (fun t ht _ => (div_le_iff₀ (sq_pos_of_pos ht)).mpr <|
      (one_sub_cos_le_sq_div_two (t * x)).trans_eq (by ring))
    (fun t _ =>
      div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * x)]) (sq_nonneg t))

/-- Laplace integral `∫₀^∞ s exp(-s u) ds = 1 / u²` for `u > 0`. -/
private theorem integrableOn_and_integral_mul_exp_neg_Ioi {u : ℝ} (hu : 0 < u) :
    MeasureTheory.IntegrableOn (fun s : ℝ => s * Real.exp (-(s * u))) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s * u)) = 1 / u ^ 2 := by
  let G : ℝ → ℝ := fun s => -((u * s + 1) / u ^ 2) * Real.exp (-u * s)
  have hG' (s : ℝ) : HasDerivAt G (s * Real.exp (-(s * u))) s := by
    convert (((((hasDerivAt_id' s).const_mul u).add_const 1).div_const (u ^ 2)).neg).mul
      ((hasDerivAt_id' s).const_mul (-u)).exp using 1
    have := hu.ne'; simp only [Pi.neg_apply, show -(s * u) = -u * s by ring]; field_simp; ring
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have hmul : Tendsto (fun s : ℝ => u * s) atTop atTop := tendsto_id.const_mul_atTop hu
    have h1 : Tendsto (fun s : ℝ => (u * s) * Real.exp (-(u * s))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
    have h3 := tendsto_const_nhds (x := -(1 / u ^ 2)).mul
      (h1.add (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul))
    simp only [add_zero, mul_zero] at h3
    exact h3.congr fun s => by simp only [G, neg_mul, Function.comp_def]; ring
  have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * Real.exp (-(s * u)) := fun _ hs =>
    mul_nonneg (Set.mem_Ioi.mp hs).le (Real.exp_pos _).le
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hG' s) hnn hGlim, ?_⟩
  have hs := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun s _ => hG' s) hnn hGlim
  simp only [G, mul_zero, zero_add, Real.exp_zero, mul_one, zero_sub, neg_neg] at hs
  exact hs

/-- Laplace transform `∫₀^∞ (1 - cos u) s exp(-s u) du = 1 / (1 + s²)` for `s > 0`. -/
private theorem integrableOn_and_integral_one_sub_cos_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn
        (fun u : ℝ => (1 - Real.cos u) * s * Real.exp (-(s * u))) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) * s * Real.exp (-(s * u)) = 1 / (1 + s ^ 2) := by
  let H : ℝ → ℝ := fun u =>
    (-1 + s * (s * Real.cos u - Real.sin u) / (1 + s ^ 2)) * Real.exp (-s * u)
  have hH' (u : ℝ) : HasDerivAt H ((1 - Real.cos u) * s * Real.exp (-(s * u))) u := by
    convert (((((Real.hasDerivAt_cos u).const_mul s).sub (Real.hasDerivAt_sin u)).const_mul s
        |>.div_const (1 + s ^ 2) |>.const_add (-1)).mul
      ((hasDerivAt_id' u).const_mul (-s)).exp) using 1
    have : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    simp only [Pi.sub_apply, show -(s * u) = -s * u by ring]; field_simp; ring
  have hHlim : Tendsto H atTop (𝓝 0) := by
    have hexp : Tendsto (fun u : ℝ => Real.exp (-(s * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
    let C : ℝ := 1 + s * (s + 1) / (1 + s ^ 2)
    refine squeeze_zero_norm' (a := fun u => C * Real.exp (-(s * u)))
      (Eventually.of_forall fun u => ?_) (by simpa only [mul_zero] using hexp.const_mul C)
    rw [Real.norm_eq_abs, abs_mul, neg_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h2 : |s * Real.cos u - Real.sin u| ≤ s + 1 := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos hs]
      linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u) hs.le, Real.abs_sin_le_one u])
    have h3 : |s * (s * Real.cos u - Real.sin u) / (1 + s ^ 2)| ≤ s * (s + 1) / (1 + s ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by positivity : (0 : ℝ) < 1 + s ^ 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hs.le) (by positivity)
    have h1 := abs_add_le (-1 : ℝ) (s * (s * Real.cos u - Real.sin u) / (1 + s ^ 2))
    simp only [abs_neg, abs_one] at h1; linarith
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.cos u) * s * Real.exp (-(s * u)) := fun u _ =>
    mul_nonneg (mul_nonneg (by linarith [Real.cos_le_one u]) hs.le) (Real.exp_pos _).le
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hH' u) hnn hHlim, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun u _ => hH' u) hnn hHlim]
  simp only [H, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, mul_zero, Real.exp_zero]
  have : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
  field_simp; ring

private theorem integral_one_sub_cos_div_sq_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2 = Real.pi / 2 := by
  let φ : ℝ → ℝ → ℝ := fun u s => (1 - Real.cos u) * s * Real.exp (-(s * u))
  have hφ_nn {u s : ℝ} (hs : 0 ≤ s) : 0 ≤ φ u s :=
    mul_nonneg (mul_nonneg (by linarith [Real.cos_le_one u]) hs) (Real.exp_pos _).le
  have hmeas : AEMeasurable (Function.uncurry fun u s : ℝ => ENNReal.ofReal (φ u s))
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => φ p.1 p.2)).measurable.aemeasurable
  have hint1 : MeasureTheory.IntegrableOn (fun u : ℝ => (1 - Real.cos u) / u ^ 2) (Set.Ioi 0) :=
    (integrableOn_one_sub_cos_div_sq_Ioi 1).congr_fun
      (fun _ _ => by dsimp only; rw [mul_one]) measurableSet_Ioi
  have hatan : ∫ s in Set.Ioi (0 : ℝ), 1 / (1 + s ^ 2) = Real.pi / 2 := by
    simpa only [Real.arctan_zero, sub_zero] using
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
        (a := (0 : ℝ)) (fun s _ => Real.hasDerivAt_arctan s) (fun _ _ => by positivity)
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hL : ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2) =
      ENNReal.ofReal (Real.pi / 2) :=
    calc _ = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) :=
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint1
            (Filter.Eventually.of_forall fun u =>
              div_nonneg (by linarith [Real.cos_le_one u]) (sq_nonneg u))
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ u s) :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
            obtain ⟨hint, hval⟩ := integrableOn_and_integral_mul_exp_neg_Ioi hu
            have h1 : MeasureTheory.IntegrableOn (φ u) (Set.Ioi 0) :=
              MeasureTheory.IntegrableOn.congr_fun (hint.const_mul (1 - Real.cos u))
                (fun _ _ => by simp only [φ]; ring) measurableSet_Ioi
            have h2 : ∫ s in Set.Ioi (0 : ℝ), φ u s = (1 - Real.cos u) / u ^ 2 := by
              rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
                  (g := fun s => (1 - Real.cos u) * (s * Real.exp (-(s * u))))
                  (fun _ _ => by simp only [φ, mul_assoc]),
                MeasureTheory.integral_const_mul, hval]; ring
            rw [← h2, MeasureTheory.ofReal_integral_eq_lintegral_ofReal h1]
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
            exact hφ_nn (Set.mem_Ioi.mp hs).le
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ u s) :=
          MeasureTheory.lintegral_lintegral_swap hmeas
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + s ^ 2)) :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun s hs => by
            obtain ⟨hint, hval⟩ := integrableOn_and_integral_one_sub_cos_mul_exp_neg_Ioi hs
            rw [← hval, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
            exact Filter.Eventually.of_forall fun _ => hφ_nn (Set.mem_Ioi.mp hs).le
      _ = ENNReal.ofReal (Real.pi / 2) := by
          rw [← hatan]
          exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            integrableOn_one_div_one_add_sq_Ioi
            (Filter.Eventually.of_forall fun _ => by positivity)).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u _ =>
    div_nonneg (by linarith [Real.cos_le_one u]) (sq_nonneg u)) (by positivity)).mp hL

private theorem abs_eq_two_div_pi_mul_integral (x : ℝ) :
    |x| = (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * x)) / t ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [abs_zero, mul_zero, Real.cos_zero, sub_self, zero_div, MeasureTheory.integral_zero]
  have habs : 0 < |x| := abs_pos.mpr hx
  have hrew : (∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * x)) / t ^ 2) =
      |x| ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (|x| * t)) / (|x| * t) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hct : Real.cos (t * x) = Real.cos (|x| * t) := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h, mul_comm]
      · rw [abs_of_neg h, neg_mul, Real.cos_neg, mul_comm]
    rw [hct]; have := habs.ne'; have := (Set.mem_Ioi.mp ht).ne'; field_simp
  rw [hrew, MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 habs,
    mul_zero, smul_eq_mul, integral_one_sub_cos_div_sq_Ioi]
  have := Real.pi_pos.ne'; have := habs.ne'; field_simp

private theorem integrableOn_one_sub_exp_div_sq_Ioi :
    MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2) (Set.Ioi 0) :=
  integrableOn_Ioi_of_bounds (C₁ := 1 / 2) (C₂ := 1) (by norm_num) zero_le_one
    ((continuousOn_const.sub
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).continuousOn).div
      (continuous_pow 2).continuousOn fun _ ht => pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne')
    (fun t _ => div_nonneg
      (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(t ^ 2 / 2) ≤ 0)]) (sq_nonneg t))
    (fun t ht _ => (div_le_iff₀ (sq_pos_of_pos ht)).mpr
      (by linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]))
    (fun t _ =>
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(t ^ 2 / 2))]) (sq_nonneg t))

private theorem integral_one_sub_exp_div_sq_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2 = √(Real.pi / 2) := by
  let K : ℝ → ℝ := fun t => if t = 0 then 0 else -(1 - Real.exp (-(t ^ 2 / 2))) / t
  have he_nn (t : ℝ) : 0 ≤ 1 - Real.exp (-(t ^ 2 / 2)) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(t ^ 2 / 2) ≤ 0)]
  have hK_cont : ContinuousWithinAt K (Set.Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨2 * ε, by linarith, fun t ht hdist => ?_⟩
    simp only [K, ite_true, Real.dist_eq, sub_zero] at hdist ⊢
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | hpos
    · simp only [ite_true, abs_zero]; exact hε
    · simp only [hpos.ne', ite_false, abs_div, abs_neg, abs_of_pos hpos, abs_of_nonneg (he_nn t)]
      have h1 : (1 - Real.exp (-(t ^ 2 / 2))) / t ≤ t / 2 :=
        (div_le_div_iff₀ hpos (by norm_num)).mpr (by linarith [Real.add_one_le_exp (-(t ^ 2 / 2))])
      rw [abs_of_pos hpos] at hdist; linarith
  have hK_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt K ((1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2 - Real.exp (-(t ^ 2 / 2))) t :=
    fun t ht => by
      have ht0 : 0 < t := ht
      refine HasDerivAt.congr_of_eventuallyEq
        (f := fun s => -(1 - Real.exp (-(s ^ 2 / 2))) / s) ?_ (by
          filter_upwards [Ioi_mem_nhds ht0] with s hs
          simp only [K, (Set.mem_Ioi.mp hs).ne', ite_false])
      convert (((((hasDerivAt_pow 2 t).div_const 2).neg.exp.const_sub 1).neg).div
        (hasDerivAt_id' t) ht0.ne') using 1
      have := ht0.ne'; simp only [Pi.neg_apply]; field_simp; ring
  have hK_lim : Tendsto K atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => t⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    have ht0 : 0 < t := ht
    simp only [K, ht0.ne', ite_false, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht0,
      abs_of_nonneg (he_nn t)]
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr ht0.le) (by linarith [Real.exp_pos (-(t ^ 2 / 2))])
  have hgauss_int :
      MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn (s := Set.Ioi 0)).congr_fun
      (fun _ _ => by dsimp only; congr 1; ring) measurableSet_Ioi
  have hzero := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hK_cont hK_deriv
    (integrableOn_one_sub_exp_div_sq_Ioi.sub hgauss_int) hK_lim
  simp only [K, ite_true, sub_self] at hzero
  rw [MeasureTheory.integral_sub integrableOn_one_sub_exp_div_sq_Ioi hgauss_int] at hzero
  have hgauss_val : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 2)) = √(Real.pi / 2) := by
    have h := integral_gaussian_Ioi (1 / 2)
    rw [show (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) = fun t => Real.exp (-(t ^ 2 / 2)) from
      funext fun _ => by congr 1; ring] at h
    rw [h, show √(Real.pi / (1 / 2)) / 2 = √(2 * Real.pi) / √(2 ^ 2) by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; congr 2; ring,
      ← Real.sqrt_div (by positivity)]
    congr 1; ring
  linarith

/-! #### Characteristic function and second moment of block sums -/

private theorem expect_cos_sum_blockSum {m : ℕ} (a : ι → ℝ) (c : Fin m → ℝ) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (∑ r : Fin m, c r * blockSum a z π r) =
      ∏ i, 𝔼 r : Fin m, Real.cos (c r * a i) := by
  have hsum (z : ι → Bool) (π : ι → Fin m) :
      ∑ r : Fin m, c r * blockSum a z π r = ∑ i, c (π i) * a i * signVal (z i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_; simp only [blockSum, mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; ring
  have hC :
      (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
        Complex.exp ((↑(∑ r : Fin m, c r * blockSum a z π r) : ℂ) * Complex.I)) =
      ↑(∏ i, 𝔼 r : Fin m, Real.cos (c r * a i)) := by
    have hprod (z : ι → Bool) (π : ι → Fin m) :
        Complex.exp ((↑(∑ r : Fin m, c r * blockSum a z π r) : ℂ) * Complex.I) =
          ∏ i, Complex.exp ((↑(c (π i) * a i * signVal (z i)) : ℂ) * Complex.I) := by
      rw [hsum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    simp only [hprod]
    rw [← Fintype.expect_prod_type (fun p : (ι → Bool) × (ι → Fin m) =>
        ∏ i, Complex.exp ((↑(c (p.2 i) * a i * signVal (p.1 i)) : ℂ) * Complex.I)),
      Fintype.expect_equiv (prodFunEquiv (ι := ι) Bool (Fin m))
        (fun p : (ι → Bool) × (ι → Fin m) =>
          ∏ i, Complex.exp ((↑(c (p.2 i) * a i * signVal (p.1 i)) : ℂ) * Complex.I))
        (fun f : ι → Bool × Fin m =>
          ∏ i, Complex.exp ((↑(c (f i).2 * a i * signVal (f i).1) : ℂ) * Complex.I))
        fun _ => rfl,
      ← Fintype.prod_expect (fun i (q : Bool × Fin m) =>
        Complex.exp ((↑(c q.2 * a i * signVal q.1) : ℂ) * Complex.I)),
      Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_; rw [Fintype.expect_prod_type, Finset.expect_comm]
    have hbool (r : Fin m) :
        (𝔼 b : Bool, Complex.exp ((↑(c r * a i * signVal b) : ℂ) * Complex.I)) =
          (Real.cos (c r * a i) : ℂ) := by
      rw [Fintype.expect_bool]
      simp only [signVal_false, signVal_true, mul_one, mul_neg, Complex.ofReal_neg,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; ring
    simp only [hbool, Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast]
  calc 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (∑ r : Fin m, c r * blockSum a z π r)
      = 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
          (Complex.exp ((↑(∑ r : Fin m, c r * blockSum a z π r) : ℂ) * Complex.I)).re :=
        expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by
          rw [Complex.exp_mul_I]
          simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im, add_zero]
    _ = (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
          Complex.exp ((↑(∑ r : Fin m, c r * blockSum a z π r) : ℂ) * Complex.I)).re := by
        simp only [Fintype.expect_eq_sum_div_card, Complex.re_sum, ← Complex.ofReal_natCast,
          Complex.div_ofReal_re]
    _ = ∏ i, 𝔼 r : Fin m, Real.cos (c r * a i) := by rw [hC, Complex.ofReal_re]

private theorem expect_cos_mul_blockSum {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) (t : ℝ) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r) =
      ∏ i, (1 - (1 - Real.cos (t * a i)) / m) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h := expect_cos_sum_blockSum a (update (0 : Fin m → ℝ) r t)
  have hlhs (z : ι → Bool) (π : ι → Fin m) :
      ∑ r' : Fin m, update (0 : Fin m → ℝ) r t r' * blockSum a z π r' = t * blockSum a z π r := by
    rw [Finset.sum_eq_single r
      (fun _ _ hne => by simp only [update_of_ne hne, Pi.zero_apply, zero_mul])
      (fun h => absurd (mem_univ r) h), update_self]
  simp only [hlhs] at h
  rw [h]; refine prod_congr rfl fun i _ => ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    show (∑ r' : Fin m, Real.cos (update (0 : Fin m → ℝ) r t r' * a i)) =
      ∑ r' : Fin m, (1 - if r' = r then 1 - Real.cos (t * a i) else 0) from
        sum_congr rfl fun r' _ => by
          by_cases hr : r' = r
          · subst hr; simp only [update_self, ite_true]; ring
          · simp only [update_of_ne hr, Pi.zero_apply, zero_mul, Real.cos_zero, hr,
              ite_false, sub_zero],
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq']
  simp only [mem_univ, ite_true]; field_simp

private theorem expect_cos_mul_cos_blockSum {m : ℕ} [NeZero m] (a : ι → ℝ) {r₁ r₂ : Fin m}
    (hne : r₁ ≠ r₂) (s t : ℝ) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
      Real.cos (s * blockSum a z π r₁) * Real.cos (t * blockSum a z π r₂) =
      ∏ i, (1 - (1 - Real.cos (s * a i)) / m - (1 - Real.cos (t * a i)) / m) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hpair (u : ℝ) :
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
        Real.cos (s * blockSum a z π r₁ + u * blockSum a z π r₂) =
      ∏ i, (1 - (1 - Real.cos (s * a i)) / m - (1 - Real.cos (u * a i)) / m) := by
    let c : Fin m → ℝ := update (update (0 : Fin m → ℝ) r₁ s) r₂ u
    have h := expect_cos_sum_blockSum a c
    have hlhs (z : ι → Bool) (π : ι → Fin m) :
        ∑ r' : Fin m, c r' * blockSum a z π r' =
          s * blockSum a z π r₁ + u * blockSum a z π r₂ := by
      rw [← sum_subset (subset_univ ({r₁, r₂} : Finset (Fin m))) fun _ _ hr' => by
        simp only [mem_insert, mem_singleton, not_or] at hr'
        simp only [c, update_of_ne hr'.2, update_of_ne hr'.1, Pi.zero_apply, zero_mul],
        sum_pair hne]
      simp only [c, update_self, update_of_ne hne]
    simp only [hlhs] at h
    rw [h]; refine prod_congr rfl fun i _ => ?_
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      show (∑ r' : Fin m, Real.cos (c r' * a i)) =
        ∑ r' : Fin m, (1 - (if r' = r₁ then 1 - Real.cos (s * a i) else 0) -
          (if r' = r₂ then 1 - Real.cos (u * a i) else 0)) from sum_congr rfl fun r' _ => by
          by_cases h2 : r' = r₂
          · subst h2; simp only [c, update_self, hne.symm, ite_false, ite_true]; ring
          · by_cases h1 : r' = r₁
            · subst h1; simp only [c, update_of_ne h2, update_self, h2, ite_true, ite_false]; ring
            · simp only [c, update_of_ne h2, update_of_ne h1, Pi.zero_apply, zero_mul,
                Real.cos_zero, h1, h2, ite_false, sub_zero],
      sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [mem_univ, ite_true]; field_simp
  have htrig (z : ι → Bool) (π : ι → Fin m) :
      Real.cos (s * blockSum a z π r₁) * Real.cos (t * blockSum a z π r₂) =
      (Real.cos (s * blockSum a z π r₁ + t * blockSum a z π r₂) +
        Real.cos (s * blockSum a z π r₁ + (-t) * blockSum a z π r₂)) / 2 := by
    rw [neg_mul, ← sub_eq_add_neg, Real.cos_add, Real.cos_sub]; ring
  simp only [htrig, ← Finset.expect_div, expect_add_distrib, hpair t, hpair (-t)]
  rw [show (∏ i, (1 - (1 - Real.cos (s * a i)) / m - (1 - Real.cos ((-t) * a i)) / m)) =
      ∏ i, (1 - (1 - Real.cos (s * a i)) / m - (1 - Real.cos (t * a i)) / m) from
      prod_congr rfl fun _ _ => by rw [neg_mul, Real.cos_neg]]; ring

private theorem expect_blockSum_sq {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum a z π r ^ 2 = (∑ i, a i ^ 2) / m := by
  have hexp (z : ι → Bool) (π : ι → Fin m) : blockSum a z π r ^ 2 = ∑ i, ∑ j,
      (if π i = r ∧ π j = r then a i * a j else 0) * (signVal (z i) * signVal (z j)) := by
    simp only [blockSum, sq, sum_filter, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h1 : π i = r <;> by_cases h2 : π j = r <;>
      simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false, zero_mul, mul_zero]
    ring
  simp only [hexp]; rw [Finset.expect_comm]; simp only [expect_sum_comm]
  have hinner (i j : ι) : (𝔼 π : ι → Fin m, 𝔼 z : ι → Bool,
      (if π i = r ∧ π j = r then a i * a j else 0) * (signVal (z i) * signVal (z j))) =
        if i = j then a i ^ 2 / m else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [ite_true, and_self, signVal_mul_self, mul_one, Fintype.expect_const]
      rw [← Fintype.expect_expect_update
        (fun π : ι → Fin m => if π i = r then a i * a i else 0) i]
      have hc : (𝔼 c : Fin m, if c = r then a i * a i else 0) = a i ^ 2 / m := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_ite_eq']
        simp only [mem_univ, ite_true, sq]
      simp only [update_self, hc, Fintype.expect_const]
    · simp only [hij, ite_false]; refine expect_eq_zero fun _ _ => ?_
      rw [← mul_expect, Fintype.expect_apply_pair (fun b₁ b₂ => signVal b₁ * signVal b₂) hij]
      have h0 : 𝔼 b : Bool, signVal b = 0 := by
        rw [Fintype.expect_bool, signVal_false, signVal_true]; norm_num
      simp only [← mul_expect, h0, mul_zero, expect_const_zero]
  simp only [hinner, sum_ite_eq, mem_univ, ite_true, sum_div]

/-! #### Sparse Khintchine and negative correlation (Lemma 4.3(2)–(3)) -/

private theorem expect_abs_blockSum_eq_integral {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) :
    (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r|) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
        (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r)) / t ^ 2 := by
  simp only [abs_eq_two_div_pi_mul_integral, ← mul_expect]
  rw [expect2_integral_comm (fun z π t => (1 - Real.cos (t * blockSum a z π r)) / t ^ 2)
    (fun _ _ => integrableOn_one_sub_cos_div_sq_Ioi _)]
  congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
  simp only [← Finset.expect_div, expect_sub_distrib, Fintype.expect_const]

private theorem integrableOn_expect_one_sub_cos_div_sq {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r)) / t ^ 2)
      (Set.Ioi 0) := by
  rw [show (fun t : ℝ =>
        (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r)) / t ^ 2) =
      fun t => 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, (1 - Real.cos (t * blockSum a z π r)) / t ^ 2 from
    funext fun _ => by simp only [← Finset.expect_div, expect_sub_distrib, Fintype.expect_const]]
  exact integrableOn_expect _ fun _ =>
    integrableOn_expect _ fun _ => integrableOn_one_sub_cos_div_sq_Ioi _

/-- **Lemma 4.3(2a) (Sparse Khintchine)**: `𝔼 |blockSum a z π r| ≤ √(2 / π)`. -/
theorem expect_abs_blockSum_le {m : ℕ} (hm : 3 ≤ m) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = m)
    (r : Fin m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r| ≤ √(2 / Real.pi) := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h13 : (1 : ℝ) / m ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hcos_lb (t : ℝ) :
      Real.exp (-(t ^ 2 / 2)) ≤
        𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r) := by
    rw [expect_cos_mul_blockSum]
    calc Real.exp (-(t ^ 2 / 2)) = ∏ i, Real.exp (-(1 / (m : ℝ) * (t * a i) ^ 2 / 2)) := by
          rw [← Real.exp_sum]; congr 1
          rw [show (∑ i, -(1 / (m : ℝ) * (t * a i) ^ 2 / 2)) = -(t ^ 2 / (2 * m) * ∑ i, a i ^ 2) by
              rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring, ha]
          field_simp
      _ ≤ ∏ i, (1 - (1 - Real.cos (t * a i)) / m) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
            simpa only [one_div_mul_eq_div] using
              exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos
                (p := 1 / m) (u := t * a i) (by positivity) h13
  rw [expect_abs_blockSum_eq_integral]
  calc (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
          (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r)) / t ^ 2
      ≤ (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2 :=
        mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on
          (integrableOn_expect_one_sub_cos_div_sq a r)
          integrableOn_one_sub_exp_div_sq_Ioi measurableSet_Ioi fun t _ =>
            div_le_div_of_nonneg_right (by linarith [hcos_lb t]) (sq_nonneg t)) (by positivity)
    _ = (2 / Real.pi) * √(Real.pi / 2) := by rw [integral_one_sub_exp_div_sq_Ioi]
    _ = √((2 / Real.pi) ^ 2 * (Real.pi / 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ = √(2 / Real.pi) := by congr 1; have := Real.pi_pos.ne'; field_simp

/-- **Lemma 4.3(2b)**: `𝔼 [blockMidSum a z π ℓ] ≤ (m - 2 ℓ) √(2 / π)`. -/
theorem expect_blockMidSum_le {m ℓ : ℕ} (hm : 3 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockMidSum a z π ℓ ≤
      ((m - 2 * ℓ : ℕ) : ℝ) * √(2 / Real.pi) := by
  simp only [blockMidSum, expect_sum_comm]
  refine (sum_le_sum fun r _ => expect_abs_blockSum_le hm ha r).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_filter_mid_fin hℓ]

/-- **Lemma 4.3(3a) (Pairwise negative correlation)**: `𝔼 [|W_{r₁}| * |W_{r₂}|] ≤ 2 / π`. -/
theorem expect_abs_blockSum_mul_le {m : ℕ} (hm : 4 ≤ m) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = m)
    {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r₁| * |blockSum a z π r₂| ≤ 2 / Real.pi := by
  have : NeZero m := ⟨by omega⟩
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  let W : Fin m → (ι → Bool) → (ι → Fin m) → ℝ := fun r z π => blockSum a z π r
  let f : (ι → Bool) → (ι → Fin m) → ℝ → ℝ → ℝ := fun z π s t =>
    ((1 - Real.cos (s * W r₁ z π)) / s ^ 2) * ((1 - Real.cos (t * W r₂ z π)) / t ^ 2)
  have hint_t (z : ι → Bool) (π : ι → Fin m) (s : ℝ) :
      MeasureTheory.IntegrableOn (fun t => f z π s t) (Set.Ioi 0) :=
    (integrableOn_one_sub_cos_div_sq_Ioi _).const_mul _
  have hint_s (z : ι → Bool) (π : ι → Fin m) :
      MeasureTheory.IntegrableOn (fun s => ∫ t in Set.Ioi (0 : ℝ), f z π s t) (Set.Ioi 0) := by
    simp only [f, MeasureTheory.integral_const_mul]
    exact (integrableOn_one_sub_cos_div_sq_Ioi _).mul_const _
  have hnc (s t : ℝ) :
      (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
        (1 - Real.cos (s * W r₁ z π)) * (1 - Real.cos (t * W r₂ z π))) ≤
        (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (s * W r₁ z π)) *
          (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * W r₂ z π)) := by
    have hcov : (𝔼 z, 𝔼 π, Real.cos (s * W r₁ z π) * Real.cos (t * W r₂ z π)) ≤
        (𝔼 z, 𝔼 π, Real.cos (s * W r₁ z π)) * (𝔼 z, 𝔼 π, Real.cos (t * W r₂ z π)) := by
      simp only [W, expect_cos_mul_cos_blockSum a hne, expect_cos_mul_blockSum, ← prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · rw [show 1 - (1 - Real.cos (s * a i)) / m - (1 - Real.cos (t * a i)) / m =
            (m - (1 - Real.cos (s * a i)) - (1 - Real.cos (t * a i))) / m by field_simp]
        exact div_nonneg
          (by linarith [Real.neg_one_le_cos (s * a i), Real.neg_one_le_cos (t * a i)]) hmpos.le
      · have h1 : 0 ≤ (1 - Real.cos (s * a i)) / m :=
          div_nonneg (by linarith [Real.cos_le_one (s * a i)]) hmpos.le
        have h2 : 0 ≤ (1 - Real.cos (t * a i)) / m :=
          div_nonneg (by linarith [Real.cos_le_one (t * a i)]) hmpos.le
        nlinarith
    have hpt (z : ι → Bool) (π : ι → Fin m) :
        (1 - Real.cos (s * W r₁ z π)) * (1 - Real.cos (t * W r₂ z π)) =
          1 - Real.cos (s * W r₁ z π) - Real.cos (t * W r₂ z π) +
            Real.cos (s * W r₁ z π) * Real.cos (t * W r₂ z π) := by ring
    simp only [hpt, expect_add_distrib, expect_sub_distrib, Fintype.expect_const]; linarith
  let g₁ : ℝ → ℝ := fun s => (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (s * W r₁ z π)) / s ^ 2
  let g₂ : ℝ → ℝ := fun t => (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * W r₂ z π)) / t ^ 2
  have hprod_int (z : ι → Bool) (π : ι → Fin m) :
      |W r₁ z π| * |W r₂ z π| =
        (4 / Real.pi ^ 2) * ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f z π s t := by
    rw [abs_eq_two_div_pi_mul_integral, abs_eq_two_div_pi_mul_integral]
    simp only [f, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]; ring
  have h1 : (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |W r₁ z π| * |W r₂ z π|) ≤
      (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |W r₁ z π|) *
        (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |W r₂ z π|) := by
    simp only [hprod_int, ← mul_expect]
    rw [expect2_integral_comm (fun z π s => ∫ t in Set.Ioi (0 : ℝ), f z π s t) hint_s,
      expect_abs_blockSum_eq_integral a r₁, expect_abs_blockSum_eq_integral a r₂]
    calc (4 / Real.pi ^ 2) * ∫ s in Set.Ioi (0 : ℝ), 𝔼 z, 𝔼 π, ∫ t in Set.Ioi (0 : ℝ), f z π s t
        ≤ (4 / Real.pi ^ 2) * ∫ s in Set.Ioi (0 : ℝ), g₁ s * ∫ t in Set.Ioi (0 : ℝ), g₂ t := by
          refine mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on
            (integrableOn_expect _ fun z => integrableOn_expect _ (hint_s z))
            ((integrableOn_expect_one_sub_cos_div_sq a r₁).mul_const _)
            measurableSet_Ioi fun s _ => ?_) (by positivity)
          rw [expect2_integral_comm (fun z π t => f z π s t) (fun z π => hint_t z π s),
            ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_mono_on
            (integrableOn_expect _ fun z => integrableOn_expect _ (hint_t z · s))
            ((integrableOn_expect_one_sub_cos_div_sq a r₂).const_mul (g₁ s))
            measurableSet_Ioi fun t _ => ?_
          simp only [f, g₁, g₂, div_mul_div_comm, ← Finset.expect_div]
          exact div_le_div_of_nonneg_right (hnc s t) (by positivity)
      _ = ((2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), g₁ s) *
            ((2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g₂ t) := by
          rw [MeasureTheory.integral_mul_const]; ring
  exact h1.trans <| (mul_le_mul (expect_abs_blockSum_le (by omega) ha r₁)
    (expect_abs_blockSum_le (by omega) ha r₂)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- **Lemma 4.3(3b)**: `(1 - 2 / π) * (2 ℓ) ≤ 𝔼 [blockPairDiffSqSum a z π ℓ hℓ]`. -/
theorem le_expect_blockPairDiffSqSum {m ℓ : ℕ} (hm : 4 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    (1 - 2 / Real.pi) * (2 * ℓ : ℝ) ≤
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockPairDiffSqSum a z π ℓ hℓ := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  simp only [blockPairDiffSqSum, expect_sum_comm]
  rw [show (1 - 2 / Real.pi) * (2 * ℓ : ℝ) = ∑ _r : Fin ℓ, 2 * (1 - 2 / Real.pi) by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
  refine sum_le_sum fun r _ => ?_
  have hr := r.isLt
  have hne : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨m - 1 - r.val, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hsq (z : ι → Bool) (π : ι → Fin m) :
      blockPairDiff a z π ℓ hℓ r ^ 2 =
        blockSum a z π ⟨r.val, by omega⟩ ^ 2 + blockSum a z π ⟨m - 1 - r.val, by omega⟩ ^ 2 -
          2 * (|blockSum a z π ⟨r.val, by omega⟩| *
            |blockSum a z π ⟨m - 1 - r.val, by omega⟩|) := by
    simp only [blockPairDiff, sq_abs]
    have := sq_abs (blockSum a z π ⟨r.val, by omega⟩)
    have := sq_abs (blockSum a z π ⟨m - 1 - r.val, by omega⟩)
    nlinarith
  simp only [hsq, expect_sub_distrib, expect_add_distrib, ← mul_expect, expect_blockSum_sq,
    ha, div_self hmpos.ne']
  linarith [expect_abs_blockSum_mul_le hm ha hne]

/-! ### Part C: Symmetric Efron–Stein variance bound and third-moment bound (Lemma 4.4) -/

private theorem expect_blockSum_pow_four {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum a z π r ^ 4 =
      3 / (m : ℝ) ^ 2 * (∑ i, a i ^ 2) ^ 2 + (1 / (m : ℝ) - 3 / (m : ℝ) ^ 2) * ∑ i, a i ^ 4 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let S : Finset ι → (ι → Bool) → (ι → Fin m) → ℝ := fun s z π =>
    ∑ i ∈ s, if π i = r then a i * signVal (z i) else 0
  have hS_sq (s : Finset ι) :
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, S s z π ^ 2 = (∑ i ∈ s, a i ^ 2) / m := by
    let a' : ι → ℝ := fun i => if i ∈ s then a i else 0
    have hEq (z : ι → Bool) (π : ι → Fin m) : S s z π = blockSum a' z π r := by
      simp only [S, blockSum, sum_filter, a']
      exact (sum_congr rfl fun i hi => by simp only [hi, ite_true]).trans
        (sum_subset (subset_univ s) fun i _ hi => by simp only [hi, ite_false, zero_mul, ite_self])
    have hsum : ∑ i, a' i ^ 2 = ∑ i ∈ s, a i ^ 2 := by
      simp only [a', ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter]
    simpa only [hEq, hsum] using expect_blockSum_sq a' r
  have hS_four : ∀ s : Finset ι, 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, S s z π ^ 4 =
      3 / (m : ℝ) ^ 2 * (∑ i ∈ s, a i ^ 2) ^ 2 +
        (1 / (m : ℝ) - 3 / (m : ℝ) ^ 2) * ∑ i ∈ s, a i ^ 4 := by
    intro s; induction s using Finset.induction with
    | empty =>
      simp only [S, sum_empty, zero_pow (by decide : 4 ≠ 0), expect_const_zero,
        zero_pow two_ne_zero, mul_zero, add_zero]
    | insert k s hk ih =>
      have hS_upd_z (z : ι → Bool) (π : ι → Fin m) (b : Bool) : S s (update z k b) π = S s z π :=
        sum_congr rfl fun _ hi => by rw [update_of_ne (fun h => hk (by subst h; exact hi))]
      have hS_upd_π (z : ι → Bool) (π : ι → Fin m) (c : Fin m) : S s z (update π k c) = S s z π :=
        sum_congr rfl fun _ hi => by rw [update_of_ne (fun h => hk (by subst h; exact hi))]
      have hindep (fX : Bool → Fin m → ℝ) (fY : (ι → Bool) → (ι → Fin m) → ℝ)
          (hYz : ∀ z π b, fY (update z k b) π = fY z π)
          (hYπ : ∀ z π c, fY z (update π k c) = fY z π) :
          (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, fX (z k) (π k) * fY z π) =
            (𝔼 b : Bool, 𝔼 c : Fin m, fX b c) * (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, fY z π) := by
        rw [← Fintype.expect_expect_update
          (fun z : ι → Bool => 𝔼 π : ι → Fin m, fX (z k) (π k) * fY z π) k]
        have hπ (z : ι → Bool) (b : Bool) : (𝔼 π : ι → Fin m, fX b (π k) * fY z π) =
            (𝔼 c : Fin m, fX b c) * (𝔼 π : ι → Fin m, fY z π) := by
          rw [← Fintype.expect_expect_update (fun π : ι → Fin m => fX b (π k) * fY z π) k]
          simp only [update_self, hYπ, ← expect_mul]; rw [← mul_expect]
        simp only [update_self, hYz, hπ, ← expect_mul, ← mul_expect]
      have hX_odd {n : ℕ} (hn : Odd n) :
          𝔼 b : Bool, 𝔼 c : Fin m, (if c = r then a k * signVal b else 0) ^ n = 0 := by
        rw [Finset.expect_comm]; refine expect_eq_zero fun c _ => ?_
        rw [Fintype.expect_bool, signVal_false, signVal_true]
        split_ifs
        · rw [mul_one, mul_neg_one, hn.neg_pow, add_neg_cancel, zero_div]
        · rw [zero_pow hn.pos.ne', add_zero, zero_div]
      have hX_even {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
          𝔼 b : Bool, 𝔼 c : Fin m, (if c = r then a k * signVal b else 0) ^ n = a k ^ n / m := by
        rw [Finset.expect_comm]
        have hb (c : Fin m) :
            (𝔼 b : Bool, (if c = r then a k * signVal b else 0) ^ n) =
              if c = r then a k ^ n else 0 := by
          rw [Fintype.expect_bool, signVal_false, signVal_true]
          split_ifs
          · rw [mul_one, mul_neg_one, hn.neg_pow]; ring
          · rw [zero_pow hn0, add_zero, zero_div]
        simp only [hb, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_ite_eq',
          mem_univ, ite_true]
      have hexp (z : ι → Bool) (π : ι → Fin m) : S (insert k s) z π ^ 4 =
          (if π k = r then a k * signVal (z k) else 0) ^ 4 * 1 +
          4 * ((if π k = r then a k * signVal (z k) else 0) ^ 3 * S s z π) +
          6 * ((if π k = r then a k * signVal (z k) else 0) ^ 2 * S s z π ^ 2) +
          4 * ((if π k = r then a k * signVal (z k) else 0) ^ 1 * S s z π ^ 3) + S s z π ^ 4 := by
        simp only [S, sum_insert hk]; ring
      simp only [hexp, expect_add_distrib, ← mul_expect]
      rw [hindep (fun b c => (if c = r then a k * signVal b else 0) ^ 4) (fun _ _ => 1)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl),
        hindep (fun b c => (if c = r then a k * signVal b else 0) ^ 3) (fun z π => S s z π)
          hS_upd_z hS_upd_π,
        hindep (fun b c => (if c = r then a k * signVal b else 0) ^ 2) (fun z π => S s z π ^ 2)
          (fun z π b => by rw [hS_upd_z]) (fun z π c => by rw [hS_upd_π]),
        hindep (fun b c => (if c = r then a k * signVal b else 0) ^ 1) (fun z π => S s z π ^ 3)
          (fun z π b => by rw [hS_upd_z]) (fun z π c => by rw [hS_upd_π]),
        hX_even (by decide) (by decide), hX_odd (by decide),
        hX_even (by decide) (by decide), hX_odd (by decide),
        Fintype.expect_const, Fintype.expect_const, hS_sq s, ih, sum_insert hk, sum_insert hk]
      field_simp; ring
  simpa only [S, blockSum, sum_filter] using hS_four Finset.univ

/-- Efron–Stein variance inequality on product-function spaces `(ι → α) × (ι → β)`. -/
private theorem efronStein_prod_fun_le {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (F : (ι → α) × (ι → β) → ℝ) :
    2 * (𝔼 p : (ι → α) × (ι → β), (F p - 𝔼 q : (ι → α) × (ι → β), F q) ^ 2) ≤
      ∑ i : ι, 𝔼 u : ι → α × β, 𝔼 x : α × β, 𝔼 x' : α × β,
        (F (fun k => (update u i x k).1, fun k => (update u i x k).2) -
          F (fun k => (update u i x' k).1, fun k => (update u i x' k).2)) ^ 2 := by
  let V : (ι → α × β) → ℝ := fun u => F (fun i => (u i).1, fun i => (u i).2)
  let e := Fintype.equivFin ι
  let g : (Fin (Fintype.card ι) → α × β) → ℝ := fun u => V (fun i => u (e i))
  have hvar2 : 2 * (𝔼 p : (ι → α) × (ι → β), (F p - 𝔼 q, F q) ^ 2) =
      𝔼 u, 𝔼 v, (g u - g v) ^ 2 := by
    have hpair : 2 * (𝔼 x, (F x - 𝔼 y, F y) ^ 2) = 𝔼 x, 𝔼 y, (F x - F y) ^ 2 := by
      set μ := 𝔼 y, F y
      have h0 : 𝔼 x, (F x - μ) = 0 := by rw [expect_sub_distrib, Fintype.expect_const, sub_self]
      have h1 (y : (ι → α) × (ι → β)) :
          (𝔼 x, (F x - F y) ^ 2) = (𝔼 x, (F x - μ) ^ 2) + (F y - μ) ^ 2 := by
        rw [show (𝔼 x, (F x - F y) ^ 2) =
            𝔼 x, ((F x - μ) ^ 2 + 2 * (μ - F y) * (F x - μ) + (F y - μ) ^ 2) from
            expect_congr rfl fun _ _ => by ring,
          expect_add_distrib, expect_add_distrib, ← mul_expect, h0, mul_zero, add_zero,
          Fintype.expect_const]
      rw [Finset.expect_comm]; simp only [h1, expect_add_distrib, Fintype.expect_const]; ring
    rw [hpair]
    let eAll := (prodFunEquiv (ι := ι) α β).trans (e.arrowCongr (Equiv.refl (α × β)))
    have hg_eq (p' : (ι → α) × (ι → β)) : g (eAll p') = F p' := by
      simp only [g, eAll, prodFunEquiv, V, Equiv.trans_apply, Equiv.coe_fn_mk,
        Equiv.arrowCongr_apply, comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact Fintype.expect_equiv eAll _ _ fun p =>
      Fintype.expect_equiv eAll _ _ fun q => by rw [hg_eq p, hg_eq q]
  rw [hvar2]
  refine (Fintype.expect_expect_sq_sub_le_sum_expect_expect_sq_sub_update g).trans_eq ?_
  rw [← e.symm.sum_comp]; refine sum_congr rfl fun j _ => ?_
  have hstep : (𝔼 u, 𝔼 x', (g u - g (update u j x')) ^ 2) =
      𝔼 u : ι → α × β, 𝔼 x' : α × β, (V u - V (update u (e.symm j) x')) ^ 2 :=
    Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl (α × β))) _ _ fun u =>
      expect_congr rfl fun x' _ => by
        have heu : (e.symm.arrowCongr (Equiv.refl (α × β))) u = fun i => u (e i) :=
          funext fun _ => by
            simp only [Equiv.arrowCongr_apply, comp_apply, Equiv.refl_apply, Equiv.symm_symm]
        have hupd : (fun i => update u j x' (e i)) = update (fun i => u (e i)) (e.symm j) x' :=
          update_comp_equiv u e j x'
        simp only [g, heu, hupd]
  rw [hstep, ← Fintype.expect_expect_update (fun u : ι → α × β =>
      𝔼 x' : α × β, (V u - V (update u (e.symm j) x')) ^ 2) (e.symm j)]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => by rw [update_idem]

/-- Centered perturbation inequality for `(|x + t| - |y|)² - (|x| - |y|)² - a²` when `|t| = |a|`. -/
private theorem abs_pairDiffSq_pert_le {a x y t : ℝ} (ht : |t| = |a|) :
    |((|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2) - a ^ 2| ≤ 2 * |a| * (|x| + |y|) := by
  have ht2 : t ^ 2 = a ^ 2 := by rw [← sq_abs, ht, sq_abs]
  have hsq : |x + t| ^ 2 - |x| ^ 2 = 2 * t * x + a ^ 2 := by rw [sq_abs, sq_abs]; nlinarith
  rw [show ((|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2) - a ^ 2 =
    2 * t * x - 2 * |y| * (|x + t| - |x|) by linarith]
  have hd : |(|x + t| - |x|)| ≤ |a| := by
    simpa only [add_sub_cancel_left, ht] using abs_abs_sub_abs_le_abs_sub (x + t) x
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_abs, ht]
  nlinarith [abs_nonneg y]

/-- Uncentered squared perturbation bound for `(|x + t| - |y|)² - (|x| - |y|)²` when `|t| = |a|`. -/
private theorem sq_pairDiffSq_pert_le {a x y t : ℝ} (ht : |t| = |a|) :
    ((|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2) ^ 2 ≤ 8 * a ^ 2 * (x ^ 2 + y ^ 2) + 2 * a ^ 4 := by
  set d := |x + t| - |x|
  have hd2 : d ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs d, ← sq_abs a]
    exact sq_le_sq.mpr (by
      simpa only [d, add_sub_cancel_left, ht, abs_abs] using abs_abs_sub_abs_le_abs_sub (x + t) x)
  have hxy : (|x| - |y|) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have := sq_abs x; have := sq_abs y; nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  rw [show (|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2 = d * (2 * (|x| - |y|) + d) by simp only [d]; ring,
    mul_pow]
  have h2 : (2 * (|x| - |y|) + d) ^ 2 ≤ 8 * (|x| - |y|) ^ 2 + 2 * d ^ 2 := by
    nlinarith [sq_nonneg (2 * (|x| - |y|) - d)]
  nlinarith [sq_nonneg d, sq_nonneg a, sq_nonneg x, sq_nonneg y]

/-- Difference of two centered squared pair-difference perturbations when `|t₁| = |t₂| = |a|`. -/
private theorem sq_pairDiffSq_pert_sub_le {a x₁ y₁ t₁ x₂ y₂ t₂ : ℝ}
    (ht₁ : |t₁| = |a|) (ht₂ : |t₂| = |a|) :
    ((((|x₁ + t₁| - |y₁|) ^ 2 - (|x₁| - |y₁|) ^ 2) - a ^ 2) -
      (((|x₂ + t₂| - |y₂|) ^ 2 - (|x₂| - |y₂|) ^ 2) - a ^ 2)) ^ 2 ≤
      16 * a ^ 2 * (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2) := by
  have habs : |(((|x₁ + t₁| - |y₁|) ^ 2 - (|x₁| - |y₁|) ^ 2) - a ^ 2) -
      (((|x₂ + t₂| - |y₂|) ^ 2 - (|x₂| - |y₂|) ^ 2) - a ^ 2)| ≤
      2 * |a| * (|x₁| + |y₁| + |x₂| + |y₂|) :=
    (abs_sub _ _).trans <|
      (add_le_add (abs_pairDiffSq_pert_le ht₁) (abs_pairDiffSq_pert_le ht₂)).trans_eq (by ring)
  have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq1
  have := sq_abs x₁; have := sq_abs y₁; have := sq_abs x₂; have := sq_abs y₂; have := sq_abs a
  have hcs : (|x₁| + |y₁| + |x₂| + |y₂|) ^ 2 ≤ 4 * (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2) := by
    nlinarith [sq_nonneg (|x₁| - |y₁|), sq_nonneg (|x₁| - |x₂|), sq_nonneg (|x₁| - |y₂|),
      sq_nonneg (|y₁| - |x₂|), sq_nonneg (|y₁| - |y₂|), sq_nonneg (|x₂| - |y₂|)]
  nlinarith [sq_nonneg a]

/-- Moving coordinate `i` to `(b, c)` adds `a i * signVal b` only to block `c`. -/
private theorem blockSum_update_eq {m : ℕ} (a : ι → ℝ) (i : ι) (u : ι → Bool × Fin m)
    (b : Bool) (c j : Fin m) :
    blockSum a (fun k => (update u i (b, c) k).1) (fun k => (update u i (b, c) k).2) j =
      blockSum (update a i 0) (fun k => (u k).1) (fun k => (u k).2) j +
        if c = j then a i * signVal b else 0 := by
  simp only [blockSum, sum_filter]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    show (∑ k ∈ Finset.univ.erase i,
        if (update u i (b, c) k).2 = j then a k * signVal (update u i (b, c) k).1 else 0) =
      ∑ k ∈ Finset.univ.erase i, if (u k).2 = j then update a i 0 k * signVal (u k).1 else 0
      from sum_congr rfl fun _ hk => by simp only [update_of_ne (mem_erase.mp hk).1],
    update_self, update_self, zero_mul, ite_self, zero_add, add_comm]

/-- Rewriting the `p`-th outer-pair summand when perturbing block `j` (`isOuter j`) by `t₁` and
its mirror block `bar j` by `t₂`. -/
private theorem outer_pair_term_eq {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (W0 : Fin m → ℝ)
    (j : Fin m) (hj : j.val < ℓ ∨ m - ℓ ≤ j.val) (t₁ t₂ : ℝ) :
    let p : Fin ℓ := if h : j.val < ℓ then ⟨j.val, h⟩
      else ⟨m - 1 - j.val, by have := j.isLt; rcases hj with _ | _ <;> omega⟩
    let bar : Fin m := ⟨m - 1 - j.val, by omega⟩
    (|W0 ⟨p.val, by omega⟩ + (if j = ⟨p.val, by omega⟩ then t₁ else t₂)| -
      |W0 ⟨m - 1 - p.val, by omega⟩ + (if j = ⟨m - 1 - p.val, by omega⟩ then t₁ else t₂)|) ^ 2 =
      (|W0 j + t₁| - |W0 bar + t₂|) ^ 2 := by
  intro p bar
  have hjlt := j.isLt
  have hne : j ≠ bar := fun h => by
    have := congrArg Fin.val h; dsimp only [bar] at this; rcases hj with _ | _ <;> omega
  by_cases h1 : j.val < ℓ
  · rw [show (⟨p.val, by omega⟩ : Fin m) = j from Fin.ext (by simp only [p, h1, dite_true]),
      show (⟨m - 1 - p.val, by omega⟩ : Fin m) = bar from
        Fin.ext (by simp only [p, bar, h1, dite_true])]
    simp only [hne, ite_true, ite_false]
  · have := hj.resolve_left h1
    rw [show (⟨p.val, by omega⟩ : Fin m) = bar from Fin.ext (by simp only [p, bar, h1, dite_false]),
      show (⟨m - 1 - p.val, by omega⟩ : Fin m) = j from
        Fin.ext (by simp only [p, h1, dite_false]; omega)]
    simp only [hne, ite_true, ite_false]; ring

/-- Outer-block difference bound when moving coordinate `i` from `(b₁, r)` to `(b₂, s)`. -/
private theorem blockPairDiffSqSum_update_sub_outer_le {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (i : ι) (u : ι → Bool × Fin m) (b₁ b₂ : Bool) (r s : Fin m) :
    let V : (ι → Bool × Fin m) → ℝ := fun v =>
      blockPairDiffSqSum a (fun k => (v k).1) (fun k => (v k).2) ℓ hℓ
    let W0 : Fin m → ℝ := fun j => blockSum (update a i 0) (fun k => (u k).1) (fun k => (u k).2) j
    let bar : Fin m → Fin m := fun j => ⟨m - 1 - j.val, by omega⟩
    let isOuter : Fin m → Prop := fun j => j.val < ℓ ∨ m - ℓ ≤ j.val
    (V (update u i (b₁, r)) - V (update u i (b₂, s))) ^ 2 ≤
      if isOuter r ∧ isOuter s then
        16 * a i ^ 2 * (W0 r ^ 2 + W0 (bar r) ^ 2 + W0 s ^ 2 + W0 (bar s) ^ 2)
      else if isOuter r then 8 * a i ^ 2 * (W0 r ^ 2 + W0 (bar r) ^ 2) + 2 * a i ^ 4
      else if isOuter s then 8 * a i ^ 2 * (W0 s ^ 2 + W0 (bar s) ^ 2) + 2 * a i ^ 4
      else 0 := by
  intro V W0 bar isOuter
  have hbar_invol (j : Fin m) : bar (bar j) = j := Fin.ext (by dsimp only [bar]; omega)
  let pairOf (j : Fin m) (hj : isOuter j) : Fin ℓ :=
    if h : j.val < ℓ then ⟨j.val, h⟩
    else ⟨m - 1 - j.val, by have := j.isLt; rcases hj with _ | _ <;> omega⟩
  have hpairOf_mem (j : Fin m) (hj : isOuter j) (p : Fin ℓ) :
      (j = ⟨p.val, by omega⟩ ∨ j = ⟨m - 1 - p.val, by omega⟩) ↔ p = pairOf j hj := by
    have hp := p.isLt; have hjlt := j.isLt; simp only [pairOf, Fin.ext_iff]
    split_ifs with h
    · exact ⟨fun h' => by rcases h' with h' | h' <;> (dsimp only at h' ⊢; omega),
        fun h' => Or.inl (by dsimp only at h' ⊢; omega)⟩
    · have := hj.resolve_left h
      exact ⟨fun h' => by rcases h' with h' | h' <;> (dsimp only at h' ⊢; omega),
        fun h' => Or.inr (by dsimp only at h' ⊢; omega)⟩
  have hpairOf_not (j : Fin m) (hj : ¬isOuter j) (p : Fin ℓ) :
      j ≠ ⟨p.val, by omega⟩ ∧ j ≠ ⟨m - 1 - p.val, by omega⟩ := by
    have hp := p.isLt; simp only [isOuter, not_or, not_lt, not_le] at hj
    constructor <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have hpair_zero (j : Fin m) (hj : isOuter j) :
      (|W0 ⟨(pairOf j hj).val, by omega⟩| - |W0 ⟨m - 1 - (pairOf j hj).val, by omega⟩|) ^ 2 =
        (|W0 j| - |W0 (bar j)|) ^ 2 := by
    simpa only [ite_self, add_zero] using outer_pair_term_eq hℓ W0 j hj 0 0
  have hΔ (c₁ c₂ : Bool) (j₁ j₂ : Fin m) :
      V (update u i (c₁, j₁)) - V (update u i (c₂, j₂)) = ∑ p : Fin ℓ,
        ((|W0 ⟨p.val, by omega⟩ + if j₁ = ⟨p.val, by omega⟩ then a i * signVal c₁ else 0| -
          |W0 ⟨m - 1 - p.val, by omega⟩ +
            if j₁ = ⟨m - 1 - p.val, by omega⟩ then a i * signVal c₁ else 0|) ^ 2 -
        (|W0 ⟨p.val, by omega⟩ + if j₂ = ⟨p.val, by omega⟩ then a i * signVal c₂ else 0| -
          |W0 ⟨m - 1 - p.val, by omega⟩ +
            if j₂ = ⟨m - 1 - p.val, by omega⟩ then a i * signVal c₂ else 0|) ^ 2) := by
    simp only [V, blockPairDiffSqSum, ← sum_sub_distrib, blockPairDiff, sq_abs,
      blockSum_update_eq, W0]
  have hone (c₁ c₂ : Bool) (j₁ j₂ : Fin m) (hj₁ : isOuter j₁) (hj₂ : ¬isOuter j₂) :
      (V (update u i (c₁, j₁)) - V (update u i (c₂, j₂))) ^ 2 ≤
        8 * a i ^ 2 * (W0 j₁ ^ 2 + W0 (bar j₁) ^ 2) + 2 * a i ^ 4 := by
    rw [hΔ c₁ c₂ j₁ j₂, Finset.sum_eq_single (pairOf j₁ hj₁) (fun p _ hne => by
      have hnr := not_or.mp ((hpairOf_mem j₁ hj₁ p).not.mpr hne); have hns := hpairOf_not j₂ hj₂ p
      simp only [hnr.1, hnr.2, hns.1, hns.2, ite_false, sub_self]) (fun h => absurd (mem_univ _) h)]
    have hns := hpairOf_not j₂ hj₂ (pairOf j₁ hj₁); simp only [hns.1, hns.2, ite_false, add_zero]
    rw [outer_pair_term_eq hℓ W0 j₁ hj₁ (a i * signVal c₁) 0, hpair_zero j₁ hj₁, add_zero]
    exact sq_pairDiffSq_pert_le (by rw [abs_mul, abs_signVal, mul_one])
  by_cases hr : isOuter r <;> by_cases hs : isOuter s
  · simp only [hr, hs, and_self, ite_true]
    have hΔeq : V (update u i (b₁, r)) - V (update u i (b₂, s)) =
        (((|W0 r + a i * signVal b₁| - |W0 (bar r)|) ^ 2 - (|W0 r| - |W0 (bar r)|) ^ 2) - a i ^ 2) -
        (((|W0 s + a i * signVal b₂| - |W0 (bar s)|) ^ 2 -
          (|W0 s| - |W0 (bar s)|) ^ 2) - a i ^ 2) := by
      by_cases hsame : pairOf r hr = pairOf s hs
      · rw [hΔ b₁ b₂ r s, Finset.sum_eq_single (pairOf r hr) (fun p _ hne => by
          have hnr := not_or.mp ((hpairOf_mem r hr p).not.mpr hne)
          have hns := not_or.mp ((hpairOf_mem s hs p).not.mpr (hsame ▸ hne))
          simp only [hnr.1, hnr.2, hns.1, hns.2, ite_false, sub_self])
          (fun h => absurd (mem_univ _) h)]
        rcases (show s = r ∨ s = bar r by
          have h1 := (hpairOf_mem s hs (pairOf r hr)).mpr hsame
          have h2 := (hpairOf_mem r hr (pairOf r hr)).mpr rfl
          have := (pairOf r hr).isLt; simp only [Fin.ext_iff, bar] at h1 h2 ⊢; omega) with rfl | rfl
        · rw [outer_pair_term_eq hℓ W0 s hr (a i * signVal b₁) 0,
            outer_pair_term_eq hℓ W0 s hr (a i * signVal b₂) 0]; simp only [add_zero]; ring
        · rw [outer_pair_term_eq hℓ W0 r hr (a i * signVal b₁) 0, hsame,
            outer_pair_term_eq hℓ W0 (bar r) hs (a i * signVal b₂) 0]
          change ((|W0 r + a i * signVal b₁| - |W0 (bar r) + 0|) ^ 2 -
            (|W0 (bar r) + a i * signVal b₂| - |W0 (bar (bar r)) + 0|) ^ 2) = _
          rw [hbar_invol]; simp only [add_zero]; ring
      · rw [hΔ b₁ b₂ r s, ← sum_subset (subset_univ ({pairOf r hr, pairOf s hs} : Finset (Fin ℓ)))
            (fun p _ hp => by
              simp only [mem_insert, mem_singleton, not_or] at hp
              have hnr := not_or.mp ((hpairOf_mem r hr p).not.mpr hp.1)
              have hns := not_or.mp ((hpairOf_mem s hs p).not.mpr hp.2)
              simp only [hnr.1, hnr.2, hns.1, hns.2, ite_false, sub_self]), sum_pair hsame]
        have hns_r := not_or.mp ((hpairOf_mem s hs (pairOf r hr)).not.mpr hsame)
        have hnr_s := not_or.mp ((hpairOf_mem r hr (pairOf s hs)).not.mpr (Ne.symm hsame))
        simp only [hns_r.1, hns_r.2, hnr_s.1, hnr_s.2, ite_false, add_zero]
        rw [outer_pair_term_eq hℓ W0 r hr (a i * signVal b₁) 0, hpair_zero r hr,
          outer_pair_term_eq hℓ W0 s hs (a i * signVal b₂) 0, hpair_zero s hs]
        simp only [add_zero]; ring
    rw [hΔeq]
    exact sq_pairDiffSq_pert_sub_le (by rw [abs_mul, abs_signVal, mul_one])
      (by rw [abs_mul, abs_signVal, mul_one])
  · simp only [hr, hs, and_false, ite_false, ite_true]; exact hone b₁ b₂ r s hr hs
  · simp only [hr, hs, false_and, ite_false, ite_true]
    rw [show (V (update u i (b₁, r)) - V (update u i (b₂, s))) ^ 2 =
      (V (update u i (b₂, s)) - V (update u i (b₁, r))) ^ 2 by ring]
    exact hone b₂ b₁ s r hs hr
  · simp only [hr, hs, and_self, ite_false]
    rw [hΔ b₁ b₂ r s, sum_eq_zero fun p _ => by
      have hnr := hpairOf_not r hr p; have hns := hpairOf_not s hs p
      simp only [hnr.1, hnr.2, hns.1, hns.2, ite_false, sub_self], zero_pow two_ne_zero]

/-- **Lemma 4.4(1) (Symmetric Efron–Stein variance bound)** [EfronStein1981], [Steele1986]. -/
theorem variance_blockPairDiffSqSum_le {m ℓ : ℕ} (hm : 4 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    𝔼 p : (ι → Bool) × (ι → Fin m),
      (blockPairDiffSqSum a p.1 p.2 ℓ hℓ -
        𝔼 q : (ι → Bool) × (ι → Fin m), blockPairDiffSqSum a q.1 q.2 ℓ hℓ) ^ 2 ≤
      48 * m + 2 * ((m - 2 * ℓ : ℕ) : ℝ) / m * ∑ i, a i ^ 4 := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let V : (ι → Bool × Fin m) → ℝ := fun u =>
    blockPairDiffSqSum a (fun i => (u i).1) (fun i => (u i).2) ℓ hℓ
  let isOuter : Fin m → Prop := fun j => j.val < ℓ ∨ m - ℓ ≤ j.val
  let bar : Fin m → Fin m := fun j => ⟨m - 1 - j.val, by omega⟩
  have hprob_mid :
      (𝔼 j : Fin m, if ¬isOuter j then (1 : ℝ) else 0) = ((m - 2 * ℓ : ℕ) : ℝ) / m := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_boole,
      show (Finset.univ.filter fun j : Fin m => ¬isOuter j) =
          Finset.univ.filter fun j : Fin m => ℓ ≤ j.val ∧ j.val < m - ℓ by
        ext j; simp only [mem_filter, mem_univ, true_and, isOuter, not_or, not_lt, not_le],
      card_filter_mid_fin hℓ]
  have hcoord (i : ι) : (𝔼 u : ι → Bool × Fin m, 𝔼 x : Bool × Fin m, 𝔼 x' : Bool × Fin m,
      (V (update u i x) - V (update u i x')) ^ 2) ≤
      96 * a i ^ 2 + 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m * a i ^ 4 := by
    let W0 : (ι → Bool × Fin m) → Fin m → ℝ := fun u j =>
      blockSum (update a i 0) (fun k => (u k).1) (fun k => (u k).2) j
    have hW0_sq (j : Fin m) : 𝔼 u : ι → Bool × Fin m, W0 u j ^ 2 ≤ 1 := by
      have heq : (𝔼 u : ι → Bool × Fin m, W0 u j ^ 2) =
          𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum (update a i 0) z π j ^ 2 := by
        rw [← Fintype.expect_prod_type
          (fun p : (ι → Bool) × (ι → Fin m) => blockSum (update a i 0) p.1 p.2 j ^ 2)]
        exact (Fintype.expect_equiv (prodFunEquiv Bool (Fin m)) _ _ fun _ => rfl).symm
      rw [heq, expect_blockSum_sq, div_le_one hmpos, ← ha]
      exact sum_le_sum fun k _ => by
        rcases eq_or_ne k i with rfl | hk
        · simp only [update_self, zero_pow two_ne_zero, sq_nonneg]
        · simp only [update_of_ne hk, le_refl]
    have hcase (b₁ b₂ : Bool) (r s : Fin m) :
        (𝔼 u : ι → Bool × Fin m, (V (update u i (b₁, r)) - V (update u i (b₂, s))) ^ 2) ≤
          64 * a i ^ 2 + (16 * a i ^ 2 + 2 * a i ^ 4) *
            ((if ¬isOuter r then (1 : ℝ) else 0) + (if ¬isOuter s then 1 else 0)) := by
      refine (expect_le_expect fun u _ =>
        blockPairDiffSqSum_update_sub_outer_le hℓ i u b₁ b₂ r s).trans ?_
      dsimp only [isOuter]
      by_cases hr : r.val < ℓ ∨ m - ℓ ≤ r.val <;> by_cases hs : s.val < ℓ ∨ m - ℓ ≤ s.val
      · simp only [hr, hs, and_self, ite_true, not_true_eq_false, ite_false, add_zero, mul_zero]
        rw [← mul_expect, expect_add_distrib, expect_add_distrib, expect_add_distrib]
        nlinarith [hW0_sq r, hW0_sq (bar r), hW0_sq s, hW0_sq (bar s), sq_nonneg (a i)]
      · simp only [hr, hs, and_false, ite_false, ite_true, not_true_eq_false, not_false_eq_true,
          zero_add, mul_one]
        rw [expect_add_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
        nlinarith [hW0_sq r, hW0_sq (bar r), sq_nonneg (a i)]
      · simp only [hr, hs, false_and, ite_false, ite_true, not_true_eq_false, not_false_eq_true,
          add_zero, mul_one]
        rw [expect_add_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
        nlinarith [hW0_sq s, hW0_sq (bar s), sq_nonneg (a i)]
      · simp only [hr, hs, and_self, ite_false, not_false_eq_true, ite_true, Fintype.expect_const]
        positivity
    rw [Finset.expect_comm, expect_congr rfl fun _ _ => Finset.expect_comm ..]
    calc (𝔼 x : Bool × Fin m, 𝔼 x' : Bool × Fin m, 𝔼 u : ι → Bool × Fin m,
            (V (update u i x) - V (update u i x')) ^ 2)
        ≤ 𝔼 x : Bool × Fin m, 𝔼 x' : Bool × Fin m, (64 * a i ^ 2 + (16 * a i ^ 2 + 2 * a i ^ 4) *
            ((if ¬isOuter x.2 then (1 : ℝ) else 0) + (if ¬isOuter x'.2 then 1 else 0))) :=
          expect_le_expect fun x _ => expect_le_expect fun x' _ => hcase x.1 x'.1 x.2 x'.2
      _ = 64 * a i ^ 2 + (16 * a i ^ 2 + 2 * a i ^ 4) * (2 * ((m - 2 * ℓ : ℕ) : ℝ) / m) := by
          simp only [Fintype.expect_prod_type, expect_add_distrib, Fintype.expect_const,
            ← mul_expect, hprob_mid]; ring
      _ ≤ 96 * a i ^ 2 + 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m * a i ^ 4 := by
          have hbm : ((m - 2 * ℓ : ℕ) : ℝ) / m ≤ 1 :=
            (div_le_one hmpos).mpr (by exact_mod_cast Nat.sub_le m (2 * ℓ))
          rw [show 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m = 4 * (((m - 2 * ℓ : ℕ) : ℝ) / m) by ring,
            show 2 * ((m - 2 * ℓ : ℕ) : ℝ) / m = 2 * (((m - 2 * ℓ : ℕ) : ℝ) / m) by ring]
          nlinarith [sq_nonneg (a i)]
  have hsum := (efronStein_prod_fun_le (fun p : (ι → Bool) × (ι → Fin m) =>
    blockPairDiffSqSum a p.1 p.2 ℓ hℓ)).trans (sum_le_sum fun i _ => hcoord i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha] at hsum
  have h4 : 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m = 2 * (2 * ((m - 2 * ℓ : ℕ) : ℝ) / m) := by ring
  rw [h4] at hsum; linarith

/-- **Lemma 4.4(2) (Third-moment bound)**:
`𝔼 [∑ r, blockPairDiff a z π ℓ hℓ r ^ 3] ≤ m √(3 + (∑ a_i^4) / m)`. -/
theorem expect_sum_blockPairDiff_pow_three_le {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, ∑ r : Fin ℓ, blockPairDiff a z π ℓ hℓ r ^ 3 ≤
      (m : ℝ) * √(3 + (∑ i, a i ^ 4) / m) := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hW3 (r : Fin m) :
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r| ^ 3 ≤ √(3 + (∑ i, a i ^ 4) / m) := by
    let W : (ι → Bool) × (ι → Fin m) → ℝ := fun p => blockSum a p.1 p.2 r
    have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ (fun p => |W p|) (fun p => W p ^ 2)
    have h3 :
        (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r| ^ 3) =
          𝔼 p : (ι → Bool) × (ι → Fin m), |W p| * W p ^ 2 := by
      rw [Fintype.expect_prod_type]
      exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by
        simp only [W]; rw [pow_succ, sq_abs, mul_comm]
    have h2 : (𝔼 p : (ι → Bool) × (ι → Fin m), |W p| ^ 2) = 1 := by
      simp only [sq_abs, Fintype.expect_prod_type, W, expect_blockSum_sq, ha, div_self hmpos.ne']
    have h4 : (𝔼 p : (ι → Bool) × (ι → Fin m), (W p ^ 2) ^ 2) ≤ 3 + (∑ i, a i ^ 4) / m := by
      rw [Fintype.expect_prod_type,
        show (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, (W (z, π) ^ 2) ^ 2) =
          𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum a z π r ^ 4 from
          expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by simp only [W]; ring,
        expect_blockSum_pow_four, ha, show 3 / (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = 3 by field_simp,
        sub_mul, one_div_mul_eq_div]
      have : 0 ≤ 3 / (m : ℝ) ^ 2 * ∑ i, a i ^ 4 :=
        mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
      linarith
    rw [h3]; refine hcs.trans ?_; rw [h2, Real.sqrt_one, one_mul]; exact Real.sqrt_le_sqrt h4
  have hcube (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |x - y| ^ 3 ≤ x ^ 3 + y ^ 3 := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (y - x)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
  simp only [expect_sum_comm]
  calc (∑ r : Fin ℓ, 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockPairDiff a z π ℓ hℓ r ^ 3)
      ≤ ∑ _r : Fin ℓ, (√(3 + (∑ i, a i ^ 4) / m) + √(3 + (∑ i, a i ^ 4) / m)) :=
        sum_le_sum fun r _ => (expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
          hcube _ _ (abs_nonneg _) (abs_nonneg _)).trans <| by
            simp only [expect_add_distrib]; exact add_le_add (hW3 _) (hW3 _)
    _ = (2 * (ℓ : ℝ)) * √(3 + (∑ i, a i ^ 4) / m) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (m : ℝ) * √(3 + (∑ i, a i ^ 4) / m) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (Real.sqrt_nonneg _)

end Cslib.BitString
