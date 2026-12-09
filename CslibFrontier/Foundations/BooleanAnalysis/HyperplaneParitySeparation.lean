/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Tactic.Linarith

/-!
# Hyperplane-Atom Parity Separation

Proves the sharp `⌈n / 2⌉` hyperplane-atom parity separation lower bound: given `n, h : ℕ`,
weights `w : Fin h → Fin n → ℝ` (degenerate `w i = 0` permitted), and thresholds `c : Fin h → ℝ`,
if the incidence sets `I(y) = {i | ∑ r, w i r * (y r).toNat = c i}` separate even-weight inputs
`parity n y = false` from odd-weight inputs `parity n y' = true`, then `(n + 1) / 2 ≤ h`, and this
bound is exact for every `n : ℕ`.

## Main definitions

* `Cslib.BitString.hyperplaneIncidence`: incidence finset `{i : Fin h | w i · y = c i}` on
  `{0, 1}ⁿ`.

## Main results

* `Cslib.BitString.hyperplane_parity_separation`: incidence separation of even vs. odd Hamming
  weight inputs requires `(n + 1) / 2` hyperplanes.
* `Cslib.BitString.hyperplane_parity_separation_of_pos`: parity separation via a real linear
  combination of hyperplane equality indicators forces `(n + 1) / 2` atoms.
* `Cslib.BitString.hyperplane_parity_separation_sharp`: explicit `(n + 1) / 2`-hyperplane parity
  separation construction for every `n : ℕ`.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- Incidence finset `{i : Fin h | ∑ r, w i r * (y r).toNat = c i}` of `y : BitString n` against
`(w, c)`. Zero weight vectors (`w i = 0`) are permitted. -/
@[expose] noncomputable def hyperplaneIncidence {n h : ℕ} (w : Fin h → Fin n → ℝ)
    (c : Fin h → ℝ) (y : BitString n) : Finset (Fin h) :=
  univ.filter fun i => (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = c i

private theorem mem_hyperplaneIncidence {n h : ℕ} {w : Fin h → Fin n → ℝ} {c : Fin h → ℝ}
    {y : BitString n} {i : Fin h} :
    i ∈ hyperplaneIncidence w c y ↔ (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = c i := by
  simp [hyperplaneIncidence]

private theorem linear_sub_const_mem_lowDegree {n : ℕ} (v : Fin n → ℝ) (d : ℝ) :
    (fun y : BitString n => (∑ r : Fin n, v r * ((y r).toNat : ℝ)) - d) ∈
      lowDegree ℝ (Fin n) 1 := by
  have hsum : (fun y : BitString n => ∑ r : Fin n, v r * ((y r).toNat : ℝ)) =
      ∑ r : Fin n, v r • fun y : BitString n => bitVal ℝ (y r) := by
    ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bitVal]
    exact Finset.sum_congr rfl fun r _ => by cases y r <;> simp
  refine Submodule.sub_mem _ ?_ (const_mem_lowDegree 1 d)
  rw [hsum]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ (v r) (bitVal_mem_lowDegree (R := ℝ) r)

private theorem prod_linear_mem_lowDegree {n h : ℕ} (w : Fin h → Fin n → ℝ) (c : Fin h → ℝ)
    (S : Finset (Fin h)) :
    (fun y : BitString n => ∏ i ∈ S, ((∑ r : Fin n, w i r * ((y r).toNat : ℝ)) - c i)) ∈
      lowDegree ℝ (Fin n) #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty, card_empty]; exact one_mem_lowDegree 0
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi]
    have hmul :
        (fun y : BitString n =>
          ∏ j ∈ insert i S, ((∑ r : Fin n, w j r * ((y r).toNat : ℝ)) - c j)) =
        (fun y => (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) - c i) *
          (fun y => ∏ j ∈ S, ((∑ r : Fin n, w j r * ((y r).toNat : ℝ)) - c j)) := by
      funext y; simp [prod_insert hi]
    rw [hmul, Nat.add_comm]
    exact mul_mem_lowDegree (linear_sub_const_mem_lowDegree (w i) (c i)) ih

private theorem parity_chi_univ {n : ℕ} (y : BitString n) :
    chi ℝ (univ : Finset (Fin n)) y = signVal (parity n y) := by
  rw [chi_eq_signVal_parityOn]; rfl

/-- **Hyperplane-atom parity separation lower bound**: for all `n : ℕ`, if the incidence finsets
`hyperplaneIncidence w c` separate even-weight inputs (`parity n y = false`) from odd-weight
inputs (`parity n y' = true`), then `(n + 1) / 2 ≤ h`. -/
theorem hyperplane_parity_separation {n h : ℕ} (w : Fin h → Fin n → ℝ) (c : Fin h → ℝ)
    (hsep : ∀ y y' : BitString n, parity n y = false → parity n y' = true →
      hyperplaneIncidence w c y ≠ hyperplaneIncidence w c y') :
    (n + 1) / 2 ≤ h := by
  classical
  obtain ⟨y₀, -, hy₀_min⟩ :=
    Finset.univ.exists_min_image (fun y => #(hyperplaneIncidence w c y)) Finset.univ_nonempty
  let J := hyperplaneIncidence w c y₀
  let S := Jᶜ
  let ε₀ : ℝ := signVal (parity n y₀)
  let P : BitString n → ℝ := fun y => ∏ i ∈ S, ((∑ r : Fin n, w i r * ((y r).toNat : ℝ)) - c i)
  have hPy₀ : P y₀ ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_
    have hiJ : i ∉ J := mem_compl.mp hi
    exact fun heq => hiJ (mem_hyperplaneIncidence.mpr heq)
  have hPopp : ∀ y : BitString n, parity n y ≠ parity n y₀ → P y = 0 := by
    intro y hpar
    by_contra hnz
    have hsub : S ⊆ (hyperplaneIncidence w c y)ᶜ := fun i hi => by
      have hsub_ne := prod_ne_zero_iff.mp hnz i hi
      exact mem_compl.mpr fun hm => hsub_ne (sub_eq_zero.mpr (mem_hyperplaneIncidence.mp hm))
    have heq : hyperplaneIncidence w c y = J :=
      Finset.eq_of_subset_of_card_le (compl_subset_compl.mp hsub) (hy₀_min y (mem_univ y))
    cases hpy₀ : parity n y₀ <;> cases hpy : parity n y
    · exact hpar (hpy.trans hpy₀.symm)
    · exact hsep y₀ y hpy₀ hpy heq.symm
    · exact hsep y y₀ hpy hpy₀ heq
    · exact hpar (hpy.trans hpy₀.symm)
  have hvanish : (fun y : BitString n => chi ℝ univ y * P y - ε₀ * P y) = 0 := by
    funext y
    by_cases hp : parity n y = parity n y₀
    · simp only [Pi.zero_apply, parity_chi_univ, hp, ε₀, sub_self]
    · simp only [Pi.zero_apply, hPopp y hp, mul_zero, sub_zero]
  have hcoeff (A : Finset (Fin n)) : fourierCoeff P Aᶜ = ε₀ * fourierCoeff P A := by
    have h0 : fourierCoeff (fun y => chi ℝ univ y * P y - ε₀ * P y) A = 0 := by
      rw [hvanish]; simp [fourierCoeff]
    rw [fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_chi_mul, sub_eq_zero] at h0
    have hsym : symmDiff (univ : Finset (Fin n)) A = Aᶜ := by
      ext x; simp [mem_symmDiff]
    rwa [hsym] at h0
  have hP_deg : P ∈ lowDegree ℝ (Fin n) #S := prod_linear_mem_lowDegree w c S
  obtain ⟨A, hAne⟩ : ∃ A : Finset (Fin n), fourierCoeff P A ≠ 0 := by
    by_contra hall; push Not at hall
    exact hPy₀ (by
      rw [← sum_fourierCoeff_mul_chi P y₀]
      exact Finset.sum_eq_zero fun A _ => by rw [hall A, zero_mul])
  have hε_ne : ε₀ ≠ 0 := by cases hpy : parity n y₀ <;> simp [ε₀, hpy]
  have hAc_ne : fourierCoeff P Aᶜ ≠ 0 := by rw [hcoeff A]; exact mul_ne_zero hε_ne hAne
  have hle1 : #A ≤ #S :=
    not_lt.mp fun hgt => hAne (fourierCoeff_eq_zero_of_mem_lowDegree hP_deg hgt)
  have hle2 : #Aᶜ ≤ #S :=
    not_lt.mp fun hgt => hAc_ne (fourierCoeff_eq_zero_of_mem_lowDegree hP_deg hgt)
  have hcardA : #A + #Aᶜ = n := by simp
  have hS_le : #S ≤ h := (Finset.card_le_univ S).trans_eq (Fintype.card_fin h)
  omega

/-- Parity separation by a real linear combination of hyperplane equality indicators forces
`(n + 1) / 2 ≤ h`. -/
theorem hyperplane_parity_separation_of_pos {n h : ℕ} (w : Fin h → Fin n → ℝ)
    (c : Fin h → ℝ) (β₀ : ℝ) (β : Fin h → ℝ)
    (hpos : ∀ y : BitString n, 0 < signVal (parity n y) *
      (β₀ + ∑ i : Fin h, β i * if (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = c i then 1 else 0)) :
    (n + 1) / 2 ≤ h := by
  refine hyperplane_parity_separation w c fun y y' hy hy' heq => ?_
  have hs (z : BitString n) :
      (∑ i : Fin h, β i * if (∑ r : Fin n, w i r * ((z r).toNat : ℝ)) = c i then 1 else 0) =
        ∑ i ∈ hyperplaneIncidence w c z, β i := by
    rw [hyperplaneIncidence, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have h1 := hpos y; have h2 := hpos y'
  rw [hy, signVal_false, one_mul, hs] at h1
  rw [hy', signVal_true, neg_one_mul, hs, ← heq] at h2
  linarith

private theorem sharp_eval_eq {n : ℕ} (y : BitString n) :
    let h := (n + 1) / 2
    let w : Fin h → Fin n → ℝ := fun _ _ => 1
    let c : Fin h → ℝ := fun i => (2 * i.val + 1 : ℝ)
    signVal (parity n y) * (1 - 2 * ∑ i : Fin h,
      if (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = c i then (1 : ℝ) else 0) = 1 := by
  intro h w c
  let wt := ∑ r : Fin n, (y r).toNat
  have hpar : parity n y = decide (wt % 2 = 1) := by
    simp only [wt, parity, parityOn, decide_eq_decide]
    have hcard : #{i : Fin n | y i = true} = wt := by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun r _ => by cases y r <;> rfl
    rw [hcard]
  have hw_le : wt ≤ n := by
    simpa [wt] using (Finset.sum_le_card_nsmul Finset.univ (fun r => (y r).toNat) 1 fun r _ =>
      by cases y r <;> simp).trans_eq (by simp)
  have hmatch (i : Fin h) :
      ((∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = c i) ↔ (wt = 2 * i.val + 1) := by
    rw [show (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = (wt : ℝ) by simp [w, wt],
      show c i = ((2 * i.val + 1 : ℕ) : ℝ) by push_cast [c]; rfl, Nat.cast_inj]
  have hsum0 : (∑ i : Fin h,
      if (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = c i then (1 : ℝ) else 0) =
      if wt % 2 = 1 then 1 else 0 := by
    simp_rw [hmatch]
    rcases Nat.mod_two_eq_zero_or_one wt with heven | hodd
    · rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => absurd h (by omega)
    · rw [ite_eq_left_iff.mpr fun h => absurd hodd h]
      have hi0 : wt / 2 < h := by dsimp only [h]; omega
      let i₀ : Fin h := ⟨wt / 2, hi0⟩
      rw [Finset.sum_eq_single i₀
        (fun j _ hj => ite_eq_right_iff.mpr fun he =>
          absurd (Fin.ext (by dsimp [i₀]; omega)) hj)
        (fun hm => absurd (Finset.mem_univ _) hm)]
      exact ite_eq_left_iff.mpr fun hne => absurd (by dsimp [i₀]; omega) hne
  rw [hsum0, hpar]
  rcases Nat.mod_two_eq_zero_or_one wt with h0 | h1
  · simp [h0]
  · simp [h1]; norm_num

/-- Sharpness of `hyperplane_parity_separation` for every `n`: the `(n + 1) / 2` odd-sum
hyperplanes `∑ r, (y r).toNat = 2 * i + 1` separate even and odd parities on `BitString n`. -/
theorem hyperplane_parity_separation_sharp {n : ℕ} :
    let h := (n + 1) / 2
    let w : Fin h → Fin n → ℝ := fun _ _ => 1
    let c : Fin h → ℝ := fun i => (2 * i.val + 1 : ℝ)
    (∀ y : BitString n, signVal (parity n y) *
      (1 - 2 * ∑ i : Fin h,
        if (∑ r : Fin n, w i r * ((y r).toNat : ℝ)) = c i then (1 : ℝ) else 0) = 1) ∧
    (∀ y y' : BitString n, parity n y = false → parity n y' = true →
      hyperplaneIncidence w c y ≠ hyperplaneIncidence w c y') := by
  intro h w c
  refine ⟨sharp_eval_eq, fun y y' hy hy' heq => ?_⟩
  have h1 := sharp_eval_eq y; have h2 := sharp_eval_eq y'
  dsimp only at h1 h2
  rw [hy, signVal_false, one_mul] at h1
  rw [hy', signVal_true, neg_one_mul] at h2
  have hs (z : BitString n) :
      (∑ i : Fin h, if (∑ r : Fin n, w i r * ((z r).toNat : ℝ)) = c i then (1 : ℝ) else 0) =
        (#(hyperplaneIncidence w c z) : ℝ) := by
    rw [Finset.sum_boole, hyperplaneIncidence, Finset.card_filter]
  rw [hs, heq, ← hs y'] at h1
  linarith

end Cslib.BitString
