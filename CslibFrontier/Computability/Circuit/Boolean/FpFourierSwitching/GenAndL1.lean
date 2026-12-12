/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact `L₁` Fourier spectrum of generalized `AND` gates and `R_q` shrinkage over `ZMod p`

This module computes the exact closed-form Fourier spectrum, level-`k` `L₁` mass, total `L₁`
mass `(2 (p - 1) / p)^n`, and `R_q`-expected `L₁` mass `((p - 1)(1 + q) / p)^n` for generalized
`AND` gates (`genAnd`) over `(ZMod p)^n` (`p ≥ 1`, prime or composite), establishing the sharp
`q = 1 / (p - 1)` phase transition (`((p - 1)(1 + q) / p) < 1`) that separates non-Boolean
(`p ≥ 3`) switching from the Boolean (`p = 2`) case ([Wang2026], [Tal2017]). For generalized `OR`
gates (`genOr = 1 - genAnd`), it shows agreement with `genAnd` on all nonzero-frequency Fourier
magnitudes (`α ≠ 0`) and hence on all `L₂` Fourier tails of degree `k ≥ 1`. It also computes the
exact `L₂` Fourier tail `(p - 1) / p²` of generalized parity `1[∑ xᵢ = 0]` for `1 ≤ n`. Note that
`CircuitSwitching` uses a combinatorial `p`-ary Razborov encoding rather than the Fourier-analytic
`L₁` switching engine of [Wang2026]; `GenAndL1` supplies the exact `L₁` / `R_q` harmonic tooling
independently.

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.genAnd`: generalized `AND` gate `1[∀ i, x i ≠ a i]`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.genNonzeroAnd`: nonzero `AND` gate `1[∀ i, x i ≠ 0]`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.genOr`: generalized `OR` gate `1 - genAnd p n a`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.genParityZero`: generalized parity indicator
  `1[∑ i, x i = 0]`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpRestrictWeight`: `R_q` product restriction weight.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.norm_fpFourierCoeff_genAnd`: exact Fourier norms of
  generalized `AND`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierLevelL1_genAnd`: exact level-`k` `L₁` mass
  `C(n, k) ((p - 1) / p)^n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierL1_genAnd`: exact total `L₁` mass
  `(2 (p - 1) / p)^n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.expect_fpFourierL1_restrict_genAnd`: exact expected
  `L₁` mass `((p - 1)(1 + q) / p)^n` under `R_q`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fp_l1_phase_transition`: sharp `q < 1 / (p - 1)`
  contraction threshold `((p - 1)(1 + q) / p) < 1` over `𝔽_p` (yielding exponential decay of
  `R_q`-expected `L₁` mass for `q ∈ [0, 1]`).
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierTail_genParityZero`: exact top-degree
  Fourier tail `(p - 1) / p²` of generalized parity for `1 ≤ n`.

## References

* [A. Tal, *Tight bounds on the Fourier spectrum of `AC⁰`*][Tal2017]
* [Y. Wang, *A Fourier-Analytic Switching Lemma over `𝔽_p` and the `AC⁰` Lower Bound for
  Generalized Parity*][Wang2026]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset AddChar Cslib.Fourier

variable {p n : ℕ}

/-- Generalized `AND` gate over `𝔽_p` with forbidden values `a`: `1` iff `∀ i, x i ≠ a i`. -/
@[expose] def genAnd (p n : ℕ) (a : Fin n → ZMod p) (x : Fin n → ZMod p) : ℂ :=
  if ∀ i, x i ≠ a i then 1 else 0

/-- Generalized nonzero-`AND` gate over `𝔽_p`: `1` iff `∀ i, x i ≠ 0`, else `0`. -/
abbrev genNonzeroAnd (p n : ℕ) (x : Fin n → ZMod p) : ℂ :=
  genAnd p n 0 x

/-- Generalized `OR` gate over `𝔽_p`: `1` iff `∃ i, x i = a i`, else `0`. -/
@[expose] def genOr (p n : ℕ) (a : Fin n → ZMod p) (x : Fin n → ZMod p) : ℂ :=
  1 - genAnd p n a x

/-- Generalized parity indicator over `𝔽_p`: `1` iff `∑ i, x i = 0`, else `0`. -/
@[expose] def genParityZero (p n : ℕ) (x : Fin n → ZMod p) : ℂ :=
  if ∑ i, x i = 0 then 1 else 0

/-- Product `R_q` restriction weight of a free-coordinate set `J` and fixed word `z`
(independent of `z`). -/
@[expose] noncomputable def fpRestrictWeight (p n : ℕ) (q : ℝ) (J : Finset (Fin n)) : ℝ :=
  q ^ #J * (1 - q) ^ (n - #J) * ((p : ℝ) ^ n)⁻¹

private lemma sum_ne_stdAddChar [NeZero p] (a₀ r : ZMod p) :
    ∑ b : ZMod p, (if b ≠ a₀ then (1 : ℂ) else 0) * ZMod.stdAddChar (b * -r) =
      if r = 0 then (p : ℂ) - 1 else -ZMod.stdAddChar (a₀ * -r) := by
  have h0 := sum_mulShift (-r) (ZMod.isPrimitive_stdAddChar p)
  rw [← add_sum_erase _ _ (mem_univ a₀)] at h0
  simp only [ZMod.card, neg_eq_zero] at h0
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [sum_congr (show univ.filter (· ≠ a₀) = univ.erase a₀ by ext; simp) fun _ _ => rfl]
  by_cases hr : r = 0
  · simp only [hr, ite_true, neg_zero, mul_zero, map_zero_eq_one] at h0 ⊢
    linear_combination h0
  · simp only [hr, ite_false] at h0 ⊢
    linear_combination h0

private lemma sum_finset_pow_mul_pow (a b : ℝ) :
    ∑ J : Finset (Fin n), a ^ #J * b ^ (n - #J) = (a + b) ^ n := by
  rw [← sum_fiberwise_of_maps_to (g := fun J : Finset (Fin n) => #J) (t := range (n + 1))
    fun J _ => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ J).trans_eq (Fintype.card_fin n)))]
  have hfiber (k : ℕ) :
      ∑ J ∈ (univ : Finset (Finset (Fin n))) with #J = k, a ^ #J * b ^ (n - #J) =
        (n.choose k : ℝ) * (a ^ k * b ^ (n - k)) := by
    have heq : (univ.filter fun J : Finset (Fin n) => #J = k) =
        (univ : Finset (Fin n)).powersetCard k := by
      ext J; simp [mem_powersetCard]
    rw [heq, sum_congr rfl fun J hJ => by rw [(mem_powersetCard.1 hJ).2], sum_const,
      card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hfiber, add_pow]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- Exact Fourier coefficients of `genAnd p n a`. -/
theorem fpFourierCoeff_genAnd (p n : ℕ) [NeZero p] (a α : Fin n → ZMod p) :
    fourierCoeff (genAnd p n a) (zmodPiChar α) =
      ((p : ℂ) ^ n)⁻¹ *
        ∏ i : Fin n, if α i = 0 then (p : ℂ) - 1 else -ZMod.stdAddChar (a i * -α i) := by
  rw [fourierCoeff_eq_inv_mul_sum,
    show (Fintype.card (Fin n → ZMod p) : ℂ) = (p : ℂ) ^ n by simp [Fintype.card_pi, ZMod.card]]
  congr 1
  simp_rw [← zmodPiChar_neg_left, ← sum_ne_stdAddChar]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [genAnd, zmodPiChar_eq_prod, Pi.neg_apply, prod_mul_distrib, mul_comm (x _)]
  by_cases hx : ∀ i, x i ≠ a i
  · simp [hx]
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [ite_eq_right_iff.2 fun h => absurd h hx, zero_mul,
      prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

/-- Exact Fourier coefficient norms of `genAnd p n a`. -/
theorem norm_fpFourierCoeff_genAnd (p n : ℕ) [NeZero p] (a α : Fin n → ZMod p) :
    ‖fourierCoeff (genAnd p n a) (zmodPiChar α)‖ =
      ∏ i : Fin n, if α i = 0 then ((p : ℝ) - 1) / p else (1 : ℝ) / p := by
  rw [fpFourierCoeff_genAnd, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_prod,
    show ((p : ℝ) ^ n)⁻¹ = ∏ _i : Fin n, (p : ℝ)⁻¹ by simp, ← prod_mul_distrib]
  have hn : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    rw [show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg
        (sub_nonneg.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)))]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : α i = 0
  · simp [hi, hn, div_eq_inv_mul]
  · simp only [hi, ite_false, norm_neg]
    have h1 : ‖(ZMod.stdAddChar (a i * -α i) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [h1, mul_one, one_div]

/-- Exact total `L₁` Fourier mass `(2 (p - 1) / p)^n` of `genAnd p n a`. -/
theorem fpFourierL1_genAnd (p n : ℕ) [NeZero p] (a : Fin n → ZMod p) :
    fourierL1 (genAnd p n a) = (2 * ((p : ℝ) - 1) / p) ^ n := by
  simp only [fourierL1_eq_sum_zmodPiChar, norm_fpFourierCoeff_genAnd]
  rw [← Fintype.prod_sum fun (_ : Fin n) (b : ZMod p) =>
      if b = 0 then ((p : ℝ) - 1) / p else (1 : ℝ) / p,
    prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)),
    show (if (0 : ZMod p) = 0 then ((p : ℝ) - 1) / p else (1 : ℝ) / p) =
      ((p : ℝ) - 1) / p from by simp,
    sum_congr rfl fun b hb => ite_eq_right_iff.2 fun h => absurd h (mem_erase.1 hb).1,
    sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)), Nat.cast_one]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  field_simp [hp]
  ring

private lemma card_freqSupp_eq (p n k : ℕ) [NeZero p] :
    #(univ.filter fun α : Fin n → ZMod p => #(freqSupp α) = k) =
      n.choose k * (p - 1) ^ k := by
  simpa only [subset_univ, and_true, card_univ, Fintype.card_fin] using
    card_freqSupp_eq_subset p n k univ

/-- **Exact level-`k` `L₁` Fourier mass of generalized `AND`**:
`L_{1,k}[genAnd p n a] = C(n, k) ((p - 1) / p)^n`. -/
theorem fpFourierLevelL1_genAnd (p n k : ℕ) [NeZero p] (a : Fin n → ZMod p) :
    levelL1 (genAnd p n a) k = (n.choose k : ℝ) * (((p : ℝ) - 1) / p) ^ n := by
  rcases lt_or_ge n k with hnk | hkn
  · have hemp : (univ.filter fun α : Fin n → ZMod p => #(freqSupp α) = k) = ∅ := by
      ext α
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have hle : #(freqSupp α) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    rw [levelL1_eq_sum, hemp, sum_empty, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul]
  · have hval (α : Fin n → ZMod p) (hα : #(freqSupp α) = k) :
        ‖fourierCoeff (genAnd p n a) (zmodPiChar α)‖ =
          (((p : ℝ) - 1) / p) ^ (n - k) * ((1 : ℝ) / p) ^ k := by
      rw [norm_fpFourierCoeff_genAnd, prod_ite, prod_const, prod_const]
      have h1 : #(univ.filter fun i : Fin n => ¬ α i = 0) = k := hα
      have h0 : #(univ.filter fun i : Fin n => α i = 0) = n - k := by
        have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (p := fun i => α i = 0)
        simp only [card_univ, Fintype.card_fin] at hs
        omega
      rw [h0, h1]
    rw [levelL1_eq_sum, sum_congr rfl fun α hα => hval α (mem_filter.1 hα).2,
      sum_const, nsmul_eq_mul, card_freqSupp_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)), Nat.cast_one]
    have hpow : (((p : ℝ) - 1) ^ k * ((((p : ℝ) - 1) / p) ^ (n - k) * ((1 : ℝ) / p) ^ k)) =
        (((p : ℝ) - 1) / p) ^ n := by
      rw [div_pow, div_pow, one_pow]
      have hexp : n - k + k = n := Nat.sub_add_cancel hkn
      have hnum : ((p : ℝ) - 1) ^ k * ((p : ℝ) - 1) ^ (n - k) = ((p : ℝ) - 1) ^ n := by
        rw [← pow_add, add_comm, hexp]
      have hden : (p : ℝ) ^ (n - k) * (p : ℝ) ^ k = (p : ℝ) ^ n := by
        rw [← pow_add, hexp]
      calc ((p : ℝ) - 1) ^ k * (((p : ℝ) - 1) ^ (n - k) / (p : ℝ) ^ (n - k) * (1 / (p : ℝ) ^ k))
          = (((p : ℝ) - 1) ^ k * ((p : ℝ) - 1) ^ (n - k)) / ((p : ℝ) ^ (n - k) * (p : ℝ) ^ k) := by
            ring
        _ = ((p : ℝ) - 1) ^ n / (p : ℝ) ^ n := by rw [hnum, hden]
        _ = (((p : ℝ) - 1) / p) ^ n := (div_pow ..).symm
    rw [mul_assoc, hpow]

/-- For nonzero frequencies `α ≠ 0`, `genOr p n a` has the same Fourier magnitude as
`genAnd p n a`. -/
theorem norm_fpFourierCoeff_genOr_of_ne_zero [NeZero p] (a : Fin n → ZMod p)
    {α : Fin n → ZMod p} (hα : α ≠ 0) :
    ‖fourierCoeff (genOr p n a) (zmodPiChar α)‖ =
      ‖fourierCoeff (genAnd p n a) (zmodPiChar α)‖ := by
  have hcoeff : fourierCoeff (genOr p n a) (zmodPiChar α) =
      -fourierCoeff (genAnd p n a) (zmodPiChar α) := by
    change fourierCoeff ((fun _ => (1 : ℂ)) - genAnd p n a) (zmodPiChar α) = _
    simp [map_sub, fourierCoeff_const, hα]
  rw [hcoeff, norm_neg]

/-- For every `k ≥ 1`, `genOr p n a` and `genAnd p n a` have identical `L₂` Fourier tails. -/
theorem fpFourierTail_genOr_eq [NeZero p] (a : Fin n → ZMod p) {k : ℕ} (hk : 1 ≤ k) :
    fourierTail (genOr p n a) k = fourierTail (genAnd p n a) k := by
  simp only [fourierTail_eq_sum]
  refine sum_congr rfl fun α hα => ?_
  have hne : α ≠ 0 := by
    rintro rfl
    have hc : k ≤ #(freqSupp (0 : Fin n → ZMod p)) := (mem_filter.1 hα).2
    simp only [freqSupp_zero, card_empty] at hc
    omega
  rw [norm_fpFourierCoeff_genOr_of_ne_zero a hne]

/-- Exact Fourier expansion of the generalized parity indicator `1[∑ xᵢ = 0]`. -/
theorem genParityZero_eq_avg_chiFp [NeZero p] (x : Fin n → ZMod p) :
    genParityZero p n x = (p : ℂ)⁻¹ * ∑ r : ZMod p, zmodPiChar (fun _ => r) x := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hchi (r : ZMod p) :
      zmodPiChar (fun _ : Fin n => r) x = ZMod.stdAddChar (r * ∑ i, x i) := by
    rw [zmodPiChar_apply, mul_sum]
  simp_rw [hchi, sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, genParityZero]
  split_ifs <;> simp [hp]

/-- Exact Fourier coefficients of `genParityZero p n` for `1 ≤ n`. -/
theorem fpFourierCoeff_genParityZero [NeZero p] (hn : 1 ≤ n) (α : Fin n → ZMod p) :
    fourierCoeff (genParityZero p n) (zmodPiChar α) =
      if ∃ r : ZMod p, α = fun _ => r then (p : ℂ)⁻¹ else 0 := by
  have hlin : fourierCoeff (genParityZero p n) (zmodPiChar α) =
      (p : ℂ)⁻¹ * ∑ r : ZMod p,
        fourierCoeff (⇑(zmodPiChar (fun _ : Fin n => r))) (zmodPiChar α) := by
    rw [show genParityZero p n = fun x =>
        (p : ℂ)⁻¹ * ∑ r : ZMod p, zmodPiChar (fun _ => r) x from
      funext genParityZero_eq_avg_chiFp, fourierCoeff_const_mul, fourierCoeff_finset_sum]
  rw [hlin]
  simp only [fourierCoeff_char, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : ∃ r : ZMod p, α = fun _ => r
  · obtain ⟨r₀, hr₀⟩ := h
    rw [ite_eq_left_iff.2 fun hn' => absurd ⟨r₀, hr₀⟩ hn']
    have hinj : ∀ r : ZMod p, (α = fun _ => r) ↔ r = r₀ := fun r => by
      refine ⟨fun h' => ?_, fun h' => h' ▸ hr₀⟩
      have h0 := congrFun (hr₀.symm.trans h') ⟨0, hn⟩
      exact h0.symm
    simp_rw [hinj, sum_ite_eq', mem_univ, ite_true, mul_one]
  · rw [ite_eq_right_iff.2 fun h' => absurd h' h]
    have hz : ∀ r : ZMod p, (if α = fun _ => r then (1 : ℂ) else 0) = 0 := fun r =>
      ite_eq_right_iff.2 fun hr => absurd ⟨r, hr⟩ h
    simp [hz]

/-- **Exact top-degree Fourier tail of generalized parity**: for `1 ≤ n`,
`W^{≥n}[1[∑ xᵢ = 0]] = (p - 1) / p²`. -/
theorem fpFourierTail_genParityZero [NeZero p] (hn : 1 ≤ n) :
    fourierTail (genParityZero p n) n = ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
  let S := (univ.erase (0 : ZMod p)).image (fun r : ZMod p => fun _ : Fin n => r)
  have hsupp (r : ZMod p) (hr : r ≠ 0) : #(freqSupp (fun _ : Fin n => r)) = n := by
    have h : freqSupp (fun _ : Fin n => r) = univ := by ext i; simp [hr]
    rw [h, card_univ, Fintype.card_fin]
  have hsub : S ⊆ univ.filter fun α : Fin n → ZMod p => n ≤ #(freqSupp α) := by
    intro α hα
    rcases mem_image.1 hα with ⟨r, hr, rfl⟩
    exact mem_filter.2 ⟨mem_univ _, (hsupp r (mem_erase.1 hr).1).ge⟩
  rw [fourierTail_eq_sum, ← sum_subset hsub]
  · rw [sum_image]
    · have hval (r : ZMod p) :
          ‖fourierCoeff (genParityZero p n) (zmodPiChar (fun _ => r))‖ ^ 2 = ((p : ℝ) ^ 2)⁻¹ := by
        rw [fpFourierCoeff_genParityZero hn, ite_eq_left_iff.2 fun h => absurd ⟨r, rfl⟩ h,
          norm_inv, Complex.norm_natCast, inv_pow]
      simp_rw [hval, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)), Nat.cast_one, div_eq_mul_inv]
    · intro r₁ _ r₂ _ h12
      exact congrFun h12 ⟨0, hn⟩
  · intro α hα hαS
    rw [fpFourierCoeff_genParityZero hn]
    have hno : ¬ ∃ r : ZMod p, α = fun _ => r := by
      rintro ⟨r, rfl⟩
      by_cases hr : r = 0
      · subst hr
        have hc := (mem_filter.1 hα).2
        simp [freqSupp] at hc
        omega
      · exact hαS (mem_image.2 ⟨r, mem_erase.2 ⟨hr, mem_univ _⟩, rfl⟩)
    simp [hno]

private lemma norm_fpFourierCoeff_genAnd_piecewise_of_ok [NeZero p] (a : Fin n → ZMod p)
    (J : Finset (Fin n)) {z : Fin n → ZMod p} (hz : ∀ i ∉ J, z i ≠ a i) (α : Fin n → ZMod p) :
    ‖fourierCoeff (fun x => genAnd p n a (J.piecewise x z)) (zmodPiChar α)‖ =
      ∏ i : Fin n,
        if i ∈ J then (if α i = 0 then ((p : ℝ) - 1) / p else (1 : ℝ) / p)
        else (if α i = 0 then (1 : ℝ) else 0) := by
  have h1 (i : Fin n) (r : ZMod p) :
      ∑ b : ZMod p, (if i ∈ J → b ≠ a i then (1 : ℂ) else 0) * ZMod.stdAddChar (b * -r) =
        if i ∈ J then (if r = 0 then (p : ℂ) - 1 else -ZMod.stdAddChar (a i * -r))
        else (if r = 0 then (p : ℂ) else 0) := by
    by_cases hi : i ∈ J
    · simpa [hi] using sum_ne_stdAddChar (a i) r
    · simp only [hi, IsEmpty.forall_iff, ite_true, one_mul, ite_false]
      simpa [ZMod.card] using sum_mulShift (-r) (ZMod.isPrimitive_stdAddChar p)
  have hsum : ∑ x : Fin n → ZMod p,
        genAnd p n a (J.piecewise x z) * zmodPiChar (-α) x =
      ∏ i : Fin n,
        if i ∈ J then (if α i = 0 then (p : ℂ) - 1 else -ZMod.stdAddChar (a i * -α i))
        else (if α i = 0 then (p : ℂ) else 0) := by
    simp_rw [← h1]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [genAnd, zmodPiChar_eq_prod, Pi.neg_apply, prod_mul_distrib, mul_comm (x _)]
    have heq : (∀ i, J.piecewise x z i ≠ a i) ↔ ∀ i, i ∈ J → x i ≠ a i := by
      refine ⟨fun h i hi => by simpa [hi] using h i, fun h i => ?_⟩
      by_cases hi : i ∈ J
      · simpa [hi] using h i hi
      · simpa [hi] using hz i hi
    by_cases hx : ∀ i, i ∈ J → x i ≠ a i
    · rw [ite_eq_left_iff.2 fun h => absurd (heq.2 hx) h, one_mul,
        prod_eq_one fun i _ => ite_eq_left_iff.2 fun h => absurd (hx i) h, one_mul]
    · obtain ⟨i, hi⟩ := not_forall.1 hx
      rw [ite_eq_right_iff.2 fun h => absurd (heq.1 h) hx, zero_mul,
        prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]
  rw [fourierCoeff_eq_inv_mul_sum,
    show (Fintype.card (Fin n → ZMod p) : ℂ) = (p : ℂ) ^ n by simp [Fintype.card_pi, ZMod.card]]
  simp_rw [← zmodPiChar_neg_left]
  rw [hsum, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_prod,
    show ((p : ℝ) ^ n)⁻¹ = ∏ _i : Fin n, (p : ℝ)⁻¹ by simp, ← prod_mul_distrib]
  have hn : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    rw [show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg
        (sub_nonneg.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)))]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> by_cases hα : α i = 0
  · simp [hi, hα, hn, div_eq_inv_mul]
  · simp only [hi, hα, ite_true, ite_false, norm_neg]
    have h1' : ‖(ZMod.stdAddChar (a i * -α i) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [h1', mul_one, one_div]
  · simp [hi, hα, inv_mul_cancel₀ hp]
  · simp [hi, hα]

/-- Exact `L₁` Fourier mass of a restricted generalized `AND` gate under `(J, z)`. -/
theorem fpFourierL1_genAnd_piecewise (p n : ℕ) [NeZero p] (a : Fin n → ZMod p)
    (J : Finset (Fin n)) (z : Fin n → ZMod p) :
    fourierL1 (fun x => genAnd p n a (J.piecewise x z)) =
      if ∀ i ∉ J, z i ≠ a i then (2 * ((p : ℝ) - 1) / p) ^ #J else 0 := by
  by_cases hz : ∀ i ∉ J, z i ≠ a i
  · rw [ite_eq_left_iff.2 fun h => absurd hz h]
    simp only [fourierL1_eq_sum_zmodPiChar, norm_fpFourierCoeff_genAnd_piecewise_of_ok a J hz]
    rw [← Fintype.prod_sum fun (i : Fin n) (b : ZMod p) =>
        if i ∈ J then (if b = 0 then ((p : ℝ) - 1) / p else (1 : ℝ) / p)
        else (if b = 0 then (1 : ℝ) else 0)]
    have hfactor (i : Fin n) :
        (∑ b : ZMod p, if i ∈ J then (if b = 0 then ((p : ℝ) - 1) / p else (1 : ℝ) / p)
          else (if b = 0 then (1 : ℝ) else 0)) =
          if i ∈ J then 2 * ((p : ℝ) - 1) / p else 1 := by
      by_cases hi : i ∈ J
      · simp only [hi, ite_true]
        rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)),
          show (if (0 : ZMod p) = 0 then ((p : ℝ) - 1) / p else (1 : ℝ) / p) =
            ((p : ℝ) - 1) / p from by simp,
          sum_congr rfl fun b hb => ite_eq_right_iff.2 fun h => absurd h (mem_erase.1 hb).1,
          sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)), Nat.cast_one]
        have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
        field_simp [hp]; ring
      · simp only [hi, ite_false]
        rw [sum_ite_eq']
        simp
    simp_rw [hfactor]
    rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  · rw [ite_eq_right_iff.2 fun h => absurd h hz]
    obtain ⟨i₀, hi₀J, hzi⟩ : ∃ i, i ∉ J ∧ z i = a i := by
      push Not at hz; exact hz
    have hzero (x : Fin n → ZMod p) : genAnd p n a (J.piecewise x z) = 0 := by
      simp only [genAnd]
      refine ite_eq_right_iff.2 fun h => ?_
      have h' := h i₀
      simp [hi₀J, hzi] at h'
    rw [show (fun x => genAnd p n a (J.piecewise x z)) = 0 from funext hzero, fourierL1_zero]

/-- The `R_q` product restriction weights sum to `1` over all `(J, z)`. -/
theorem sum_fpRestrictWeight (p n : ℕ) [NeZero p] (q : ℝ) :
    ∑ J : Finset (Fin n), ∑ _z : Fin n → ZMod p, fpRestrictWeight p n q J = 1 := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  have hinner (J : Finset (Fin n)) :
      ∑ _z : Fin n → ZMod p, fpRestrictWeight p n q J = q ^ #J * (1 - q) ^ (n - #J) := by
    simp only [fpRestrictWeight, sum_const, card_univ, Fintype.card_pi, ZMod.card,
      prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hp]
  simp_rw [hinner]
  rw [sum_finset_pow_mul_pow]
  simp

private lemma count_surviving_outside [NeZero p] (a : Fin n → ZMod p) (J : Finset (Fin n)) :
    ∑ z : Fin n → ZMod p, (if ∀ i ∉ J, z i ≠ a i then (1 : ℝ) else 0) =
      (p : ℝ) ^ #J * ((p : ℝ) - 1) ^ (n - #J) := by
  have hprod : ∑ z : Fin n → ZMod p, (if ∀ i ∉ J, z i ≠ a i then (1 : ℝ) else 0) =
      ∏ i : Fin n, ∑ b : ZMod p, (if i ∉ J → b ≠ a i then (1 : ℝ) else 0) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : ∀ i ∉ J, z i ≠ a i
    · rw [ite_eq_left_iff.2 fun h => absurd hz h,
        prod_eq_one fun i _ => ite_eq_left_iff.2 fun h => absurd (hz i) h]
    · obtain ⟨i, hi⟩ := not_forall.1 hz
      rw [ite_eq_right_iff.2 fun h => absurd h hz, prod_eq_zero (mem_univ i) (by simp [hi])]
  rw [hprod]
  have hf (i : Fin n) :
      (∑ b : ZMod p, if i ∉ J → b ≠ a i then (1 : ℝ) else 0) =
        if i ∈ J then (p : ℝ) else (p : ℝ) - 1 := by
    by_cases hi : i ∈ J
    · simp [hi, ZMod.card]
    · simp only [hi, not_false_eq_true, forall_const, ite_false]
      rw [← sum_filter,
        sum_congr (show univ.filter (· ≠ a i) = univ.erase (a i) by ext; simp) fun _ _ => rfl,
        sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)), Nat.cast_one]
  simp_rw [hf, prod_ite, prod_const]
  have hc1 : #(univ.filter fun i : Fin n => i ∈ J) = #J := by
    rw [filter_mem_eq_inter, univ_inter]
  have hc2 : #(univ.filter fun i : Fin n => i ∉ J) = n - #J := by
    have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun i => i ∈ J)
    simp only [card_univ, Fintype.card_fin] at hs
    omega
  rw [hc1, hc2]

/-- **Exact `R_q`-expected `L₁` mass of generalized `AND` over `𝔽_p`**:
`𝔼_{(J, z) ~ R_q}[L₁[genAnd|_{J, z}]] = ((p - 1)(1 + q) / p)^n`. -/
theorem expect_fpFourierL1_restrict_genAnd (p n : ℕ) [NeZero p] (a : Fin n → ZMod p) (q : ℝ) :
    ∑ J : Finset (Fin n), ∑ z : Fin n → ZMod p,
      fpRestrictWeight p n q J * fourierL1 (fun x => genAnd p n a (J.piecewise x z)) =
        (((p : ℝ) - 1) * (1 + q) / p) ^ n := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hterm (J : Finset (Fin n)) :
      ∑ z : Fin n → ZMod p,
        fpRestrictWeight p n q J * fourierL1 (fun x => genAnd p n a (J.piecewise x z)) =
        (q * (2 * ((p : ℝ) - 1) / p)) ^ #J * ((1 - q) * (((p : ℝ) - 1) / p)) ^ (n - #J) := by
    simp_rw [fpFourierL1_genAnd_piecewise, ← mul_sum]
    have hsplit : ∑ z : Fin n → ZMod p,
        (if ∀ i ∉ J, z i ≠ a i then (2 * ((p : ℝ) - 1) / p) ^ #J else 0) =
        (∑ z : Fin n → ZMod p, if ∀ i ∉ J, z i ≠ a i then (1 : ℝ) else 0) *
          (2 * ((p : ℝ) - 1) / p) ^ #J := by
      rw [sum_mul]
      exact sum_congr rfl fun z _ => by split_ifs <;> simp
    rw [hsplit, count_surviving_outside a J, fpRestrictWeight]
    have hJle : #J ≤ n := (card_le_univ J).trans_eq (Fintype.card_fin n)
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ #J * (p : ℝ) ^ (n - #J) := by
      rw [← pow_add, Nat.add_sub_of_le hJle]
    rw [hpn, mul_inv]
    simp only [mul_pow, div_pow]
    have hpJ : (p : ℝ) ^ #J ≠ 0 := pow_ne_zero _ hp
    have hpC : (p : ℝ) ^ (n - #J) ≠ 0 := pow_ne_zero _ hp
    field_simp [hpJ, hpC]
  simp_rw [hterm]
  rw [sum_finset_pow_mul_pow]
  congr 1
  field_simp [hp]
  ring

/-- **Sharp `q = 1 / (p - 1)` phase transition over `𝔽_p`**: for `p ≥ 2` and any `q : ℝ`, the
`R_q`-expected `L₁` base `((p - 1) * (1 + q)) / p` from `expect_fpFourierL1_restrict_genAnd` is
strictly less than `1` if and only if `q < 1 / (p - 1)`. For valid restriction probabilities
`q ∈ [0, 1]`, this base is nonnegative, so the condition characterizes exponential decay in `n`
of the expected `L₁` mass `((p - 1) * (1 + q) / p)^n`. -/
theorem fp_l1_phase_transition {p : ℕ} (hp : 2 ≤ p) {q : ℝ} :
    q < 1 / ((p : ℝ) - 1) ↔ ((p : ℝ) - 1) * (1 + q) / p < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (by omega : 1 < p))
  rw [lt_div_iff₀ hp1_pos, div_lt_one hp_pos]
  constructor <;> intro h <;> linarith

end Cslib.Circuits.Boolean.FpFourierSwitching
