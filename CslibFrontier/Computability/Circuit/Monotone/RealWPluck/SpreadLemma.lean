/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Bernoulli
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.SpreadLemmaCore
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Contained Robust Sunflower / Spread Lemma

Proves the self-contained spread lemma at threshold `1 / 2` (`lemma0_spread_half`) and for
arbitrary failure probability `ε > 0` (`lemma0_spread_eps`) under the product Bernoulli
measure `Ber(p)^U` [AlweissLovettWuZhang2021], [Rao2020], [BellChueluechaWarnke2021].

The threshold-`1 / 2` bound combines the multi-round halving drop bound from `SpreadLemmaCore`
with strict antitonicity of the halving exponents `ℓ / 2 ^ (i + 1) + 1`, a geometric series
comparison, Markov's inequality, Bernoulli's inequality, and density monotonicity. The
arbitrary-error bound follows by applying `lemma0_spread_half` to the `t`-fold product
(`tensorFamily`) of `H` with `t = ⌈1 / ε⌉`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.lemma0_spread_half`: if `H ⊆ 2^U` is nonempty and `r`-spread
  of width `≤ ℓ`, `p ∈ (0, 1]`, and `r ≥ 6 * (⌊log₂ ℓ⌋ + 1) / p`, then
  `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1 / 2`.
* `Cslib.Circuits.Monotone.RealWPluck.lemma0_spread_eps`: if `H ⊆ 2^U` is nonempty and `r`-spread
  of width `≤ ℓ`, `p ∈ (0, 1]`, `ε > 0`, and `r ≥ 6 * (⌊log₂(⌈1 / ε⌉ * ℓ)⌋ + 1) / p`, then
  `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1 - ε`.

## References

* [R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [T. Bell, S. Chueluecha, and L. Warnke, *Note on sunflowers*][BellChueluechaWarnke2021]
* [A. Rao, *Coding for sunflowers*][Rao2020]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Geometric series bound for the halving exponents -/

private lemma halving_strictAnti {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    StrictAnti (fun i : Fin (Nat.log 2 ℓ + 1) => ℓ / 2 ^ (i.val + 1) + 1) := by
  intro i j hij
  have hstep : ∀ k : ℕ, k < Nat.log 2 ℓ + 1 → ℓ / 2 ^ (k + 1) < ℓ / 2 ^ k := by
    intro k hk
    have hpow : 2 ^ k ≤ ℓ := by
      calc
        2 ^ k ≤ 2 ^ Nat.log 2 ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
    have hpos : 1 ≤ ℓ / 2 ^ k := Nat.div_pos hpow (pow_pos (by norm_num) k)
    have hdiv : ℓ / 2 ^ (k + 1) = (ℓ / 2 ^ k) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv]
    omega
  have hmono : ∀ a b : ℕ, a < b → b ≤ Nat.log 2 ℓ + 1 → ℓ / 2 ^ b < ℓ / 2 ^ a := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hEq : a = b
      · subst hEq
        exact hstep a (by omega)
      · exact lt_trans (hstep b (by omega)) (ih (by omega) (by omega))
  have hlt : ℓ / 2 ^ (j.val + 1) < ℓ / 2 ^ (i.val + 1) :=
    hmono (i.val + 1) (j.val + 1) (by omega) (by omega)
  dsimp only
  omega

private lemma sum_geom_halving_lt_half {ℓ : ℕ} {α : ℝ}
    (hℓ : 1 ≤ ℓ) (hα0 : 0 < α) (hα6 : α < 1 / 6) :
    (∑ i : Fin (Nat.log 2 ℓ + 1),
      (1 / 4 : ℝ) * (4 * α) ^ (ℓ / 2 ^ (i.val + 1) + 1)) < 1 / 2 := by
  let K := Nat.log 2 ℓ + 1
  let m : Fin K → ℕ := fun i => ℓ / 2 ^ (i.val + 1) + 1
  have hinj : Function.Injective m := (halving_strictAnti hℓ).injective
  have hsub : Finset.univ.image m ⊆ Finset.Icc 1 (ℓ + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.add_le_add_right (Nat.div_le_self ℓ _) 1⟩
  have hc0 : 0 ≤ 4 * α := by linarith
  have hc1 : 4 * α < 1 := by linarith
  have hgeom :
      (∑ j ∈ Finset.Icc 1 (ℓ + 1), (1 / 4 : ℝ) * (4 * α) ^ j) =
      α * ((1 - (4 * α) ^ (ℓ + 1)) / (1 - 4 * α)) := by
    have hIcc : Finset.Icc 1 (ℓ + 1) = (Finset.range (ℓ + 1)).image (fun i => i + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have hfactor : ∀ i : ℕ, (1 / 4 : ℝ) * (4 * α) ^ (i + 1) = α * (4 * α) ^ i := by
      intro i
      rw [pow_succ']
      ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hc1)]
    have hne : 1 - 4 * α ≠ 0 := by linarith
    have hne' : 4 * α - 1 ≠ 0 := by linarith
    have hdiv : ((4 * α) ^ (ℓ + 1) - 1) / (4 * α - 1) =
        (1 - (4 * α) ^ (ℓ + 1)) / (1 - 4 * α) := by
      rw [div_eq_div_iff hne' hne]
      ring
    rw [hdiv]
  calc
    (∑ i : Fin K, (1 / 4 : ℝ) * (4 * α) ^ (m i))
      = ∑ j ∈ Finset.univ.image m, (1 / 4 : ℝ) * (4 * α) ^ j :=
          (Finset.sum_image (f := fun j => (1 / 4 : ℝ) * (4 * α) ^ j)
            (fun a _ b _ h => hinj h)).symm
    _ ≤ ∑ j ∈ Finset.Icc 1 (ℓ + 1), (1 / 4 : ℝ) * (4 * α) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (by norm_num) (pow_nonneg hc0 j)
    _ = α * ((1 - (4 * α) ^ (ℓ + 1)) / (1 - 4 * α)) := hgeom
    _ ≤ α / (1 - 4 * α) := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          have hpow : 0 ≤ (4 * α) ^ (ℓ + 1) := pow_nonneg hc0 _
          nlinarith
    _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith

/-! ### Spread lemma at threshold `1 / 2` -/

private lemma roundState_active_nonempty_gt_half {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {q r : ℝ} {H : Finset (Finset U)}
    (hℓ : 1 ≤ ℓ) (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hqr : q * r = 6)
    (hH_ne : H.Nonempty) (hH_width : ∀ A ∈ H, A.card ≤ ℓ)
    (hH_spread : ∀ S : Finset U,
      ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ (r ^ S.card)⁻¹ * (H.card : ℝ)) :
    let K : ℕ := Nat.log 2 ℓ + 1
    (1 : ℝ) / 2 <
      ∑ W : Fin K → Finset U,
        if (roundState H ℓ K W).active.Nonempty then prodWeight q W else 0 := by
  classical
  intro K
  let α : ℝ := (1 - q) / (q * r)
  have hα_eq : α = (1 - q) / 6 := by dsimp only [α]; rw [hqr]
  have hα0 : 0 < α := by rw [hα_eq]; linarith
  have hα6 : α < 1 / 6 := by rw [hα_eq]; linarith
  have hdrop := roundState_drop_sum hq0 hq1 hr0 (by linarith) hH_width hH_spread K
  have hgeom := sum_geom_halving_lt_half hℓ hα0 hα6
  have hHpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hH_ne)
  have hmarkov :
      (∑ W : Fin K → Finset U, if (roundState H ℓ K W).active = ∅ then prodWeight q W else 0) *
        (H.card : ℝ) ≤
      ∑ W : Fin K → Finset U, prodWeight q W * ((H \ (roundState H ℓ K W).active).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun W _ => ?_
    split_ifs with hE
    · rw [hE, Finset.sdiff_empty]
    · rw [zero_mul]
      exact mul_nonneg (prodWeight_nonneg (le_of_lt hq0) (le_of_lt hq1) W) (Nat.cast_nonneg _)
  have hfail_lt :
      (∑ W : Fin K → Finset U, if (roundState H ℓ K W).active = ∅ then prodWeight q W else 0) <
        1 / 2 := by
    have hmul :
        (∑ W : Fin K → Finset U, if (roundState H ℓ K W).active = ∅ then prodWeight q W else 0) *
          (H.card : ℝ) < (1 / 2 : ℝ) * (H.card : ℝ) :=
      lt_of_le_of_lt (le_trans hmarkov hdrop) (mul_lt_mul_of_pos_right hgeom hHpos)
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hHpos)
  have hsum1 :
      (∑ W : Fin K → Finset U, if (roundState H ℓ K W).active = ∅ then prodWeight q W else 0) +
      (∑ W : Fin K → Finset U,
        if (roundState H ℓ K W).active.Nonempty then prodWeight q W else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_prodWeight (U := U) q K]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases hE : (roundState H ℓ K W).active = ∅
    · simp only [hE, ↓reduceIte, Finset.not_nonempty_empty, add_zero]
    · have hne : (roundState H ℓ K W).active.Nonempty := Finset.ne_empty_iff_nonempty.mp hE
      simp only [hE, hne, ↓reduceIte, zero_add]
  linarith

private lemma bernoulliProb_hit_one {U : Type*} [Fintype U] {H : Finset (Finset U)}
    (hH_ne : H.Nonempty) :
    bernoulliProb (1 : ℝ) (fun Y => ∃ A ∈ H, A ⊆ Y) = 1 := by
  classical
  unfold bernoulliProb
  rw [Finset.sum_eq_single (Finset.univ : Finset U)]
  · obtain ⟨A, hA⟩ := hH_ne
    have hhit : ∃ B ∈ H, B ⊆ Finset.univ := ⟨A, hA, Finset.subset_univ A⟩
    simp only [hhit, ↓reduceIte, bernoulliWeight, Finset.card_univ, one_pow, sub_self,
      Nat.sub_self, pow_zero, mul_one]
  · intro Y _ hne
    have hlt : Y.card < Fintype.card U := by
      have hsub : Y ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Y, hne⟩
      simpa only [Finset.card_univ] using Finset.card_lt_card hsub
    have hpos : Fintype.card U - Y.card ≠ 0 := by omega
    simp only [bernoulliWeight, sub_self, zero_pow hpos, mul_zero, ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma roundState_active_le_hit {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {q : ℝ} {H : Finset (Finset U)}
    (hq0 : 0 < q) (hq1 : q < 1) (hH_width : ∀ A ∈ H, A.card ≤ ℓ) :
    let K : ℕ := Nat.log 2 ℓ + 1
    (∑ W : Fin K → Finset U,
      if (roundState H ℓ K W).active.Nonempty then prodWeight q W else 0) ≤
    bernoulliProb (1 - (1 - q) ^ K) (fun Y => ∃ A ∈ H, A ⊆ Y) := by
  classical
  intro K
  have hwK : ℓ / 2 ^ K = 0 :=
    Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ℓ)
  have hbiUnion :
      (∑ W : Fin K → Finset U,
        prodWeight q W * (if ∃ A ∈ H, A ⊆ Finset.univ.biUnion W then (1 : ℝ) else 0)) =
      bernoulliProb (1 - (1 - q) ^ K) (fun Y => ∃ A ∈ H, A ⊆ Y) := by
    rw [sum_prodWeight_biUnion (f := fun Y : Finset U => if ∃ A ∈ H, A ⊆ Y then (1 : ℝ) else 0)]
    unfold bernoulliProb
    refine Finset.sum_congr rfl fun Y _ => by split_ifs <;> ring
  rw [← hbiUnion]
  refine Finset.sum_le_sum fun W _ => ?_
  by_cases hne : (roundState H ℓ K W).active.Nonempty
  · obtain ⟨A, hA⟩ := hne
    rcases roundState_invariants hH_width K W with ⟨_, _, hcard, hrep⟩
    have hcard0 : (roundState H ℓ K W).residual A = ∅ := by
      have hc := hcard A hA
      rw [hwK] at hc
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    rcases hrep A hA with ⟨B, hBH, hBeq⟩
    rw [hcard0] at hBeq
    have hex : ∃ B ∈ H, B ⊆ Finset.univ.biUnion W :=
      ⟨B, hBH, Finset.sdiff_eq_empty_iff_subset.mp hBeq.symm⟩
    have hne' : (roundState H ℓ K W).active.Nonempty := ⟨A, hA⟩
    simp only [hne', hex, ↓reduceIte, mul_one, le_refl]
  · simp only [hne, ↓reduceIte]
    refine mul_nonneg (prodWeight_nonneg (le_of_lt hq0) (le_of_lt hq1) W) ?_
    split_ifs <;> norm_num

/-- **Self-Contained Robust Sunflower / Spread Lemma at Threshold `1/2`**
([AlweissLovettWuZhang2021], [CavalarKumarRossman2022]): for any finite universe `U`, `ℓ : ℕ`,
`p ∈ (0, 1]`, and nonempty `r`-spread family `H ⊆ 2^U` of width `≤ ℓ`, if
`r ≥ 6 (⌊log_2 ℓ⌋ + 1) / p`, then `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1/2`. -/
theorem lemma0_spread_half {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {p r : ℝ} {H : Finset (Finset U)}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hH : IsSpread r ℓ H)
    (hr : 6 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) / p ≤ r) :
    (1 : ℝ) / 2 < bernoulliProb p (fun Y => ∃ A ∈ H, A ⊆ Y) := by
  classical
  rcases hH with ⟨hH_ne, hH_width, hH_spread⟩
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · rw [bernoulliProb_hit_one hH_ne]
    norm_num
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · obtain ⟨A, hA⟩ := hH_ne
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hH_width A hA))
    have hall : (fun Y : Finset U => ∃ B ∈ H, B ⊆ Y) = fun _ => True := by
      funext Y
      exact propext ⟨fun _ => trivial, fun _ => ⟨A, hA, hA0 ▸ Finset.empty_subset Y⟩⟩
    rw [hall, bernoulliProb_true]
    norm_num
  let K : ℕ := Nat.log 2 ℓ + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le (Nat.log 2 ℓ))
  have hr6 : 6 < r := by
    refine lt_of_lt_of_le ?_ hr
    rw [lt_div_iff₀ hp0]
    cast_nlinarith [hK1, hp_lt1]
  have hr0 : 0 < r := by linarith
  let q : ℝ := 6 / r
  have hq0 : 0 < q := div_pos (by norm_num) hr0
  have hq1 : q < 1 := by
    change 6 / r < 1
    exact (div_lt_one hr0).mpr hr6
  have hqr : q * r = 6 := by
    change 6 / r * r = 6
    exact div_mul_cancel₀ 6 (ne_of_gt hr0)
  have hsucc_gt := roundState_active_nonempty_gt_half hℓ hq0 hq1 hr0 hqr hH_ne hH_width hH_spread
  have hhit_le := roundState_active_le_hit hq0 hq1 hH_width
  let p' : ℝ := 1 - (1 - q) ^ K
  have hp'0 : 0 ≤ p' := by
    have hpow : (1 - q) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hp'_le_p : p' ≤ p := by
    have hbern : 1 + (K : ℝ) * (-q) ≤ (1 + (-q)) ^ K :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -q) K
    have h1 : 1 - (1 - q) ^ K ≤ (K : ℝ) * q := by
      have hpow : (1 + (-q)) ^ K = (1 - q) ^ K := by ring
      linarith
    have h2 : (K : ℝ) * q ≤ p := by
      have hmul : 6 * (K : ℝ) ≤ r * p := (div_le_iff₀ hp0).mp hr
      change (K : ℝ) * (6 / r) ≤ p
      rw [mul_div_assoc', div_le_iff₀ hr0]
      linarith
    exact le_trans h1 h2
  have hmono := bernoulliProb_mono_param (E := fun Y => ∃ A ∈ H, A ⊆ Y)
    hp'0 hp'_le_p hp1
    (fun _ _ hAB ⟨C, hCH, hCA⟩ => ⟨C, hCH, Finset.Subset.trans hCA hAB⟩)
  exact lt_of_lt_of_le hsucc_gt (le_trans hhit_le hmono)

/-! ### Tensor amplification for arbitrary error `ε ∈ (0, 1 / 2]` -/

private def sliceEquiv {U : Type*} [Fintype U] [DecidableEq U] (t : ℕ) :
    Finset (U × Fin t) ≃ (Fin t → Finset U) where
  toFun Y i := Finset.univ.filter (fun u : U => (u, i) ∈ Y)
  invFun f := Finset.univ.filter (fun x : U × Fin t => x.fst ∈ f x.snd)
  left_inv Y := by
    ext ⟨u, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  right_inv f := by
    ext i u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_sliceEquiv_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (Y : Finset (U × Fin t)) (i : Fin t) (u : U) :
    u ∈ sliceEquiv t Y i ↔ (u, i) ∈ Y := by
  simp only [sliceEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_sliceEquiv_symm_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (f : Fin t → Finset U) (x : U × Fin t) :
    x ∈ (sliceEquiv t).symm f ↔ x.fst ∈ f x.snd := by
  simp only [sliceEquiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_eq_sum_slice {U : Type*} [Fintype U] [DecidableEq U] (t : ℕ)
    (Y : Finset (U × Fin t)) :
    Y.card = ∑ i : Fin t, (sliceEquiv t Y i).card := by
  have h : Y = Finset.univ.biUnion (fun i : Fin t =>
      (sliceEquiv t Y i).image (fun u => (u, i))) := by
    ext ⟨u, i⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_sliceEquiv_iff]
    constructor
    · intro hY
      exact ⟨i, u, hY, rfl⟩
    · rintro ⟨j, v, hv, hEq⟩
      cases hEq
      exact hv
  conv_lhs => rw [h]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ hEq => congrArg Prod.fst hEq)
  · intro i _ j _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.snd hEq).symm

private lemma bernoulliWeight_eq_prod_slices {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (p : ℝ) (Y : Finset (U × Fin t)) :
    bernoulliWeight p Y = ∏ i : Fin t, bernoulliWeight p (sliceEquiv t Y i) := by
  rw [bernoulliWeight_eq_prod, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bernoulliWeight_eq_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp only [mem_sliceEquiv_iff]

private lemma bernoulliProb_forall_slices {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (p : ℝ) (E : Finset U → Prop) :
    bernoulliProb p (fun Y : Finset (U × Fin t) => ∀ i : Fin t, E (sliceEquiv t Y i)) =
    (bernoulliProb p E) ^ t := by
  classical
  unfold bernoulliProb
  rw [← Equiv.sum_comp (sliceEquiv t).symm]
  trans (∑ f : Fin t → Finset U, ∏ i : Fin t,
      (if E (f i) then bernoulliWeight p (f i) else 0))
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [bernoulliWeight_eq_prod_slices]
    simp_rw [Equiv.apply_symm_apply]
    split_ifs with h
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [h i, ↓reduceIte]
    · rw [not_forall] at h
      rcases h with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
  · rw [← Fintype.prod_sum
        (fun (_ : Fin t) (Y : Finset U) => if E Y then bernoulliWeight p Y else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def tensorFamily {U : Type*} [Fintype U] [DecidableEq U]
    (H : Finset (Finset U)) (t : ℕ) : Finset (Finset (U × Fin t)) :=
  (Fintype.piFinset (fun _ : Fin t => H)).image (sliceEquiv t).symm

private lemma tensorFamily_card {U : Type*} [Fintype U] [DecidableEq U]
    (H : Finset (Finset U)) (t : ℕ) :
    (tensorFamily H t).card = H.card ^ t := by
  unfold tensorFamily
  rw [Finset.card_image_of_injective _ (sliceEquiv t).symm.injective,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sliceEquiv_symm_subset_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (f : Fin t → Finset U) (Y : Finset (U × Fin t)) :
    (sliceEquiv t).symm f ⊆ Y ↔ ∀ i : Fin t, f i ⊆ sliceEquiv t Y i := by
  simp only [Finset.subset_iff, Prod.forall, mem_sliceEquiv_symm_iff, mem_sliceEquiv_iff]
  exact ⟨fun h i u hu => h u i hu, fun h u i hu => h i hu⟩

private lemma subset_sliceEquiv_symm_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (S : Finset (U × Fin t)) (f : Fin t → Finset U) :
    S ⊆ (sliceEquiv t).symm f ↔ ∀ i : Fin t, sliceEquiv t S i ⊆ f i := by
  simp only [Finset.subset_iff, Prod.forall, mem_sliceEquiv_symm_iff, mem_sliceEquiv_iff]
  exact ⟨fun h i u hu => h u i hu, fun h u i hu => h i hu⟩

private lemma tensorFamily_hit_iff {U : Type*} [Fintype U] [DecidableEq U]
    (H : Finset (Finset U)) (t : ℕ) (Y : Finset (U × Fin t)) :
    (∃ A ∈ tensorFamily H t, A ⊆ Y) ↔
      ∀ i : Fin t, ∃ A ∈ H, A ⊆ sliceEquiv t Y i := by
  constructor
  · rintro ⟨A, hA, hAY⟩ i
    rcases Finset.mem_image.mp hA with ⟨f, hf, rfl⟩
    have hfH : ∀ j, f j ∈ H := Fintype.mem_piFinset.mp hf
    have hsub := (sliceEquiv_symm_subset_iff t f Y).mp hAY
    exact ⟨f i, hfH i, hsub i⟩
  · intro h
    let f : Fin t → Finset U := fun i => Classical.choose (h i)
    have hf_spec : ∀ i, f i ∈ H ∧ f i ⊆ sliceEquiv t Y i := fun i => Classical.choose_spec (h i)
    refine ⟨(sliceEquiv t).symm f, ?_, ?_⟩
    · refine Finset.mem_image.mpr
        ⟨f, Fintype.mem_piFinset.mpr fun i => (hf_spec i).left, rfl⟩
    · exact (sliceEquiv_symm_subset_iff t f Y).mpr fun i => (hf_spec i).right

private lemma tensorFamily_isSpread {U : Type*} [Fintype U] [DecidableEq U]
    {r : ℝ} {ℓ : ℕ} {H : Finset (Finset U)} (t : ℕ)
    (hH : IsSpread r ℓ H) :
    IsSpread r (t * ℓ) (tensorFamily H t) := by
  rcases hH with ⟨⟨A₀, hA₀⟩, hH_width, hH_spread⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(sliceEquiv t).symm (fun _ => A₀), ?_⟩
    exact Finset.mem_image.mpr ⟨fun _ => A₀, Fintype.mem_piFinset.mpr fun _ => hA₀, rfl⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨f, hf, rfl⟩
    have hfH : ∀ i, f i ∈ H := Fintype.mem_piFinset.mp hf
    rw [card_eq_sum_slice]
    simp_rw [Equiv.apply_symm_apply]
    calc
      (∑ i : Fin t, (f i).card) ≤ ∑ _ : Fin t, ℓ :=
          Finset.sum_le_sum fun i _ => hH_width (f i) (hfH i)
      _ = t * ℓ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S
    have hfilt : (tensorFamily H t).filter (fun A => S ⊆ A) =
        (Fintype.piFinset (fun i : Fin t => H.filter (fun A => sliceEquiv t S i ⊆ A))).image
          (sliceEquiv t).symm := by
      ext A
      simp only [Finset.mem_filter, tensorFamily, Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨f, hfH, rfl⟩, hSA⟩
        refine ⟨f, fun i => ⟨hfH i, ?_⟩, rfl⟩
        exact (subset_sliceEquiv_symm_iff t S f).mp hSA i
      · rintro ⟨f, hf, rfl⟩
        refine ⟨⟨f, fun i => (hf i).left, rfl⟩, ?_⟩
        exact (subset_sliceEquiv_symm_iff t S f).mpr fun i => (hf i).right
    rw [hfilt, Finset.card_image_of_injective _ (sliceEquiv t).symm.injective,
      Fintype.card_piFinset, Nat.cast_prod]
    calc
      (∏ i : Fin t, ((H.filter (fun A => sliceEquiv t S i ⊆ A)).card : ℝ))
        ≤ ∏ i : Fin t, ((r ^ (sliceEquiv t S i).card)⁻¹ * (H.card : ℝ)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ =>
              hH_spread (sliceEquiv t S i)
      _ = (∏ i : Fin t, (r ^ (sliceEquiv t S i).card)⁻¹) * (∏ _ : Fin t, (H.card : ℝ)) :=
            Finset.prod_mul_distrib
      _ = (∏ i : Fin t, r ^ (sliceEquiv t S i).card)⁻¹ * ((H.card : ℝ) ^ t) := by
            rw [Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (r ^ (∑ i : Fin t, (sliceEquiv t S i).card))⁻¹ * ((tensorFamily H t).card : ℝ) := by
            rw [Finset.prod_pow_eq_pow_sum, tensorFamily_card, Nat.cast_pow]
      _ = (r ^ S.card)⁻¹ * ((tensorFamily H t).card : ℝ) := by
            rw [← card_eq_sum_slice]

/-- **Self-Contained Robust Sunflower / Spread Lemma for Arbitrary Error `ε`**
([AlweissLovettWuZhang2021], [CavalarKumarRossman2022]): for any finite universe `U`, `ℓ : ℕ`,
`p ∈ (0, 1]`, `ε > 0`, and nonempty `r`-spread family `H ⊆ 2^U` of width `≤ ℓ`, if
`r ≥ 6 (⌊log_2(⌈1/ε⌉ ℓ)⌋ + 1) / p`, then `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1 - ε`. -/
theorem lemma0_spread_eps {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {p ε r : ℝ} {H : Finset (Finset U)}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε)
    (hH : IsSpread r ℓ H)
    (hr : 6 * ((Nat.log 2 (Nat.ceil (1 / ε) * ℓ) + 1 : ℕ) : ℝ) / p ≤ r) :
    1 - ε < bernoulliProb p (fun Y => ∃ A ∈ H, A ⊆ Y) := by
  let t : ℕ := Nat.ceil (1 / ε)
  have h1_le_tε : (1 : ℝ) ≤ (t : ℝ) * ε := by
    have hceil : 1 / ε ≤ (t : ℝ) := Nat.le_ceil (1 / ε)
    have hmul : (1 / ε) * ε ≤ (t : ℝ) * ε := mul_le_mul_of_nonneg_right hceil (le_of_lt hε0)
    have hcancel : (1 / ε) * ε = 1 := one_div_mul_cancel (ne_of_gt hε0)
    linarith
  have hHt : IsSpread r (t * ℓ) (tensorFamily H t) := tensorFamily_isSpread t hH
  have hhalf := lemma0_spread_half hp0 hp1 hHt hr
  have hprob_eq :
      bernoulliProb p (fun Y : Finset (U × Fin t) => ∃ A ∈ tensorFamily H t, A ⊆ Y) =
      (bernoulliProb p (fun Y : Finset U => ∃ A ∈ H, A ⊆ Y)) ^ t := by
    have hEvent :
        (fun Y : Finset (U × Fin t) => ∃ A ∈ tensorFamily H t, A ⊆ Y) =
        (fun Y : Finset (U × Fin t) => ∀ i : Fin t, ∃ A ∈ H, A ⊆ sliceEquiv t Y i) := by
      funext Y
      exact propext (tensorFamily_hit_iff H t Y)
    rw [hEvent]
    exact bernoulliProb_forall_slices t p (fun Y => ∃ A ∈ H, A ⊆ Y)
  rw [hprob_eq] at hhalf
  set P : ℝ := bernoulliProb p (fun Y : Finset U => ∃ A ∈ H, A ⊆ Y)
  have hP0 : 0 ≤ P := bernoulliProb_nonneg (le_of_lt hp0) hp1 _
  by_contra hnot
  have hle : P ≤ 1 - ε := not_lt.mp hnot
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hP_inv : P ≤ (1 + ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1pε_pos]
    nlinarith [sq_nonneg ε]
  have hbern : (2 : ℝ) ≤ (1 + ε) ^ t := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε) t
    linarith
  have hPt_le : P ^ t ≤ (1 : ℝ) / 2 := by
    calc
      P ^ t ≤ ((1 + ε)⁻¹) ^ t := pow_le_pow_left₀ hP0 hP_inv t
      _ = ((1 + ε) ^ t)⁻¹ := inv_pow (1 + ε) t
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbern
      _ = (1 : ℝ) / 2 := by norm_num
  linarith

end Cslib.Circuits.Monotone.RealWPluck
