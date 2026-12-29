/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
public import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable influences, juntas, and pseudorandomness separations

This module formalizes O'Donnell's Chapter 6 results relating Fourier regularity, small influences,
and small stable influences [O'Donnell, Fact 6.8, Exercises 6.3 and 6.5(a–h)][ODonnell2014]:

* **Expected stable influence of a uniformly random Boolean function** (Fact 6.8): for any
  coordinate `i` and any `δ ≠ 2` (in particular `δ ∈ [0, 1]`),
  `𝔼_{f : (ι → Bool) → Bool} Infᵢ^{(1 - δ)}[f] = (1 - δ / 2) ^ n / (2 - δ)`
  (`BitString.expect_stableInfluence_signVal`), derived from `𝔼_f f̂(S)² = 2⁻ⁿ`
  (`BitString.expect_fourierCoeff_signVal_sq`).
* **Nonconstant `k`-juntas have a notable coordinate** (Exercise 6.3): every nonconstant Boolean
  function depending on a set `J` of at most `k` coordinates has some `i ∈ J` with
  `Infᵢ^{(1 - δ)}[f] ≥ (1 / 2 - δ / 2) ^ (k - 1) / k` for `δ ∈ [0, 1]`
  (`BitString.exists_stableInfluence_ge_of_dependsOn`).
* **Pseudorandomness comparisons and separations** (Exercise 6.5(a–h)):
  - (a) `ε`-small influences imply `√ε`-regularity
    (`BitString.isFourierRegular_sqrt_of_influence_le`).
  - (b) For every positive even `n = 2 m`, the inner product `IP_{2m}` is `2⁻ᵐ`-regular yet has
    every influence equal to `1 / 2`, so it fails to have `ε`-small influences for any `ε < 1 / 2`
    (`BitString.exists_isFourierRegular_two_pow_neg_not_influence_le`).
  - (c) On any nonempty cube, the full parity `χ_univ` has `((1 - δ) ^ (n - 1), δ)`-small stable
    influences yet is not `ε`-regular for any `ε < 1`
    (`BitString.exists_stableInfluence_le_not_isFourierRegular`).
  - (d–e) For `f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})`, `Inf₀^{(1 - δ)}[f] = Stab_{1 - δ}[Maj]`
    (`BitString.stableInfluence_zero_xor_majority`), which is at least `1 - √δ` for `δ ∈ [0, 1]`
    (`BitString.one_sub_sqrt_le_stableInfluence_zero_xor_majority`), while `f` is
    `1 / √(2 m + 1)`-regular (`BitString.isFourierRegular_xor_majority`).
  - (f) `(ε, δ)`-small stable influences (`0 ≤ δ < 1`) imply `(√(ε / (1 - δ) ^ (k - 1)), k)`-
    regularity (`BitString.abs_fourierCoeff_le_sqrt_div_of_stableInfluence_le`).
  - (g) `(ε, 1)`-small stable influences are equivalent to `(√ε, 1)`-regularity for `0 ≤ ε`
    (`BitString.forall_stableInfluence_zero_le_iff_abs_fourierCoeff_le_sqrt`).
  - (h) A monotone Boolean function that is `(ε, 1)`-regular is both `ε`-regular and has `ε`-small
    influences (`BitString.isFourierRegular_of_monotone_of_abs_fourierCoeff_singleton_le`,
    `BitString.influence_le_of_monotone_of_abs_fourierCoeff_singleton_le`).

## Main results

* `Cslib.BitString.expect_fourierCoeff_signVal_sq`,
  `Cslib.BitString.expect_stableInfluence_signVal`: Fact 6.8.
* `Cslib.BitString.exists_stableInfluence_ge_of_dependsOn`: Exercise 6.3.
* `Cslib.BitString.isFourierRegular_sqrt_of_influence_le`: Exercise 6.5(a).
* `Cslib.BitString.exists_isFourierRegular_two_pow_neg_not_influence_le`: Exercise 6.5(b).
* `Cslib.BitString.exists_stableInfluence_le_not_isFourierRegular`: Exercise 6.5(c).
* `Cslib.BitString.stableInfluence_zero_xor_majority`,
  `Cslib.BitString.one_sub_sqrt_le_stableInfluence_zero_xor_majority`: Exercise 6.5(d).
* `Cslib.BitString.isFourierRegular_xor_majority`: Exercise 6.5(e).
* `Cslib.BitString.abs_fourierCoeff_le_sqrt_div_of_stableInfluence_le`: Exercise 6.5(f).
* `Cslib.BitString.stableInfluence_zero`,
  `Cslib.BitString.forall_stableInfluence_zero_le_iff_abs_fourierCoeff_le_sqrt`: Exercise 6.5(g).
* `Cslib.BitString.isFourierRegular_of_monotone_of_abs_fourierCoeff_singleton_le`,
  `Cslib.BitString.influence_le_of_monotone_of_abs_fourierCoeff_singleton_le`: Exercise 6.5(h).

## Usage

Open `Cslib.BitString`. In Exercise 6.3, a `k`-junta is expressed with Mathlib's
`Function.DependsOn f (J : Set ι)` and `#J ≤ k`, matching `FriedgutJunta`. In Exercise 6.5(b) and
6.5(c), positivity of the dimension (`0 < m`, `Nonempty ι`) is required because on the empty cube
every function has vacuously `ε`-small influences and is `0`-regular. In Exercise 6.5(d–e),
`x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})` is realized as the Boolean function
`fun x => x 0 ^^ majority (2 * m + 1) (Fin.tail x)` on `Fin (2 * m + 2) → Bool`, whose sign value
is `signVal (x 0) * signVal (majority (2 * m + 1) (Fin.tail x))`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.1 and §6.6, pp. 145–146,
  163–164.
-/

public section

namespace Cslib.BitString

open Finset Function Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fact 6.8: Expected stable influence of a random Boolean function -/

/-- For distinct inputs `x ≠ y`, the signs `signVal (f x)` and `signVal (f y)` of a uniformly
random Boolean function `f` are uncorrelated. -/
private theorem expect_signVal_mul_signVal_of_ne {x y : ι → Bool} (hxy : x ≠ y) :
    𝔼 f : (ι → Bool) → Bool, signVal (f x) * signVal (f y) = 0 := by
  have hinv : Function.Involutive (fun f : (ι → Bool) → Bool => update f x (!f x)) := fun f => by
    funext z
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz]
  let flip : ((ι → Bool) → Bool) ≃ ((ι → Bool) → Bool) :=
    ⟨fun f => update f x (!f x), fun f => update f x (!f x), hinv, hinv⟩
  have hneg : ∀ f, signVal (flip f x) * signVal (flip f y) = -(signVal (f x) * signVal (f y)) :=
    fun f => by
      have hff : flip f = update f x (!f x) := rfl
      rw [hff, update_self, update_of_ne hxy.symm, signVal_not, neg_mul]
  have hsum : ∑ f : (ι → Bool) → Bool, signVal (f x) * signVal (f y) =
      -(∑ f : (ι → Bool) → Bool, signVal (f x) * signVal (f y)) := by
    calc ∑ f : (ι → Bool) → Bool, signVal (f x) * signVal (f y)
        = ∑ f : (ι → Bool) → Bool, signVal (flip f x) * signVal (flip f y) :=
            (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
      _ = ∑ f : (ι → Bool) → Bool, -(signVal (f x) * signVal (f y)) :=
            sum_congr rfl fun f _ => hneg f
      _ = -(∑ f : (ι → Bool) → Bool, signVal (f x) * signVal (f y)) := by rw [sum_neg_distrib]
  rw [Fintype.expect_eq_sum_div_card, show ∑ f : (ι → Bool) → Bool,
    signVal (f x) * signVal (f y) = 0 by linarith, zero_div]

/-- The expected squared Fourier coefficient of a uniformly random Boolean function on `n` bits is
`2⁻ⁿ` for every subset `S`. -/
theorem expect_fourierCoeff_signVal_sq (S : Finset ι) :
    𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S ^ 2 =
      1 / (2 : ℝ) ^ Fintype.card ι := by
  have hsq (f : (ι → Bool) → Bool) :
      fourierCoeff (fun x => signVal (f x)) S ^ 2 =
        (∑ x : ι → Bool, ∑ y : ι → Bool,
          (signVal (f x) * signVal (f y)) * (chi ℝ S x * chi ℝ S y)) /
            ((2 : ℝ) ^ Fintype.card ι) ^ 2 := by
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card, div_pow, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, sq, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  simp_rw [hsq]
  rw [← expect_div]
  simp_rw [expect_sum_comm, ← expect_mul]
  have hinner (x : ι → Bool) :
      ∑ y : ι → Bool, (𝔼 f : (ι → Bool) → Bool, signVal (f x) * signVal (f y)) *
        (chi ℝ S x * chi ℝ S y) = 1 := by
    rw [sum_eq_single x]
    · simp [signVal_mul_self, chi_mul_chi]
    · intro y _ hyx
      rw [expect_signVal_mul_signVal_of_ne hyx.symm, zero_mul]
    · intro h
      exact absurd (mem_univ x) h
  simp_rw [hinner]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_one, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp

/-- **Expected stable influence of a random Boolean function**
[O'Donnell, Fact 6.8][ODonnell2014]: for a uniformly random Boolean function
`f : (ι → Bool) → Bool`, any coordinate `i : ι`, and any `δ ≠ 2` (in particular `δ ∈ [0, 1]`),
`𝔼_f Infᵢ^{(1 - δ)}[f] = (1 - δ / 2) ^ n / (2 - δ)`. -/
theorem expect_stableInfluence_signVal {δ : ℝ} (hδ : δ ≠ 2) (i : ι) :
    𝔼 f : (ι → Bool) → Bool, stableInfluence (1 - δ) i (fun x => signVal (f x)) =
      (1 - δ / 2) ^ Fintype.card ι / (2 - δ) := by
  simp_rw [stableInfluence_eq_sum]
  rw [expect_sum_comm]
  simp_rw [← mul_expect, expect_fourierCoeff_signVal_sq]
  have hbij : ∑ S with i ∈ S, (1 - δ) ^ (#S - 1) * (1 / (2 : ℝ) ^ Fintype.card ι) =
      (∑ T ∈ (univ.erase i).powerset, (1 - δ) ^ #T) * (1 / (2 : ℝ) ^ Fintype.card ι) := by
    rw [← sum_mul]
    congr 1
    refine sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powerset]
      exact erase_subset_erase i (subset_univ S)
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 : i ∈ S₁ := (mem_filter.1 hS₁).right
      have h2 : i ∈ S₂ := (mem_filter.1 hS₂).right
      rw [← insert_erase h1, ← insert_erase h2, h]
    · intro T hT
      have hiT : i ∉ T := fun h => (mem_erase.1 (mem_powerset.1 hT h)).left rfl
      exact ⟨insert i T, mem_filter.2 ⟨mem_univ _, mem_insert_self i T⟩, erase_insert hiT⟩
    · intro S hS
      rw [card_erase_of_mem (mem_filter.1 hS).right]
  rw [hbij]
  have hpow : ∑ T ∈ (univ.erase i).powerset, (1 - δ) ^ #T = (2 - δ) ^ (Fintype.card ι - 1) := by
    have hprod := prod_one_add (s := univ.erase i) (f := fun _ : ι => (1 - δ))
    simp only [prod_const, card_erase_of_mem (mem_univ i), card_univ] at hprod
    rw [← hprod, show (1 : ℝ) + (1 - δ) = 2 - δ by ring]
  rw [hpow]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hsub : 2 - δ ≠ 0 := sub_ne_zero.2 hδ.symm
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hpow_card : (2 - δ) ^ Fintype.card ι = (2 - δ) ^ (Fintype.card ι - 1) * (2 - δ) := by
    rw [← pow_succ, show Fintype.card ι - 1 + 1 = Fintype.card ι by omega]
  rw [show (1 - δ / 2 : ℝ) = (2 - δ) / 2 by ring, div_pow, hpow_card]
  field_simp

/-! ### Exercise 6.3: Nonconstant `k`-juntas have a notable coordinate -/

/-- If `f` depends only on `J`, then every Fourier coefficient outside the subsets of `J`
vanishes. -/
private theorem fourierCoeff_eq_zero_of_dependsOn {f : (ι → Bool) → ℝ} {J S : Finset ι}
    (hdep : DependsOn f (J : Set ι)) (hS : ¬S ⊆ J) : fourierCoeff f S = 0 := by
  obtain ⟨j, hjS, hjJ⟩ := not_subset.1 hS
  have hinv : Function.Involutive (fun x : ι → Bool => update x j (!x j)) := fun x => by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun x => update x j (!x j), fun x => update x j (!x j), hinv, hinv⟩
  have hneg : ∀ x, f (flip x) * chi ℝ S (flip x) = -(f x * chi ℝ S x) := fun x => by
    have hfx : flip x = update x j (!x j) := rfl
    have hf : f (flip x) = f x := hdep fun i hi => by
      have hij : i ≠ j := fun h => hjJ (h ▸ hi)
      rw [hfx, update_of_ne hij]
    have hchi : chi ℝ S (flip x) = -chi ℝ S x := by
      rw [chi, chi, ← mul_prod_erase _ _ hjS, ← mul_prod_erase _ _ hjS]
      have hrest : ∏ i ∈ S.erase j, (-1 : ℝ) ^ (flip x i).toNat =
          ∏ i ∈ S.erase j, (-1 : ℝ) ^ (x i).toNat :=
        prod_congr rfl fun i hi => by rw [hfx, update_of_ne (ne_of_mem_erase hi)]
      rw [hrest, hfx, update_self]
      cases x j <;> norm_num
    rw [hf, hchi, mul_neg]
  have hsum : ∑ x, f x * chi ℝ S x = -(∑ x, f x * chi ℝ S x) := by
    calc ∑ x, f x * chi ℝ S x
        = ∑ x, f (flip x) * chi ℝ S (flip x) := (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
      _ = ∑ x, -(f x * chi ℝ S x) := sum_congr rfl fun x _ => hneg x
      _ = -(∑ x, f x * chi ℝ S x) := by rw [sum_neg_distrib]
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card,
    show ∑ x, f x * chi ℝ S x = 0 by linarith, zero_div]

/-- The expectation of a `J`-junta equals the expectation of its restriction to `J → Bool`. -/
theorem expect_signVal_eq_restrict {f : (ι → Bool) → Bool} {J : Finset ι}
    (hdep : DependsOn f (J : Set ι)) :
    (𝔼 x : ι → Bool, signVal (f x)) =
      𝔼 a : J → Bool, signVal (f fun i => if hi : i ∈ J then a ⟨i, hi⟩ else false) := by
  let g : (J → Bool) → Bool := fun a => f fun i => if hi : i ∈ J then a ⟨i, hi⟩ else false
  have hfg (x : ι → Bool) : f x = g fun i => x i.val := hdep fun i hi => by
    have hiJ : i ∈ J := hi
    simp [hiJ]
  let e : (ι → Bool) ≃ ((J → Bool) × ((Jᶜ : Finset ι) → Bool)) :=
    { toFun := fun x => (fun i => x i.val, fun i => x i.val)
      invFun := fun p i => if hi : i ∈ J then p.fst ⟨i, hi⟩ else p.snd ⟨i, mem_compl.2 hi⟩
      left_inv := fun x => funext fun i => by by_cases hi : i ∈ J <;> simp [hi]
      right_inv := fun p => Prod.ext (funext fun i => by simp [i.property])
        (funext fun i => by simp [mem_compl.1 i.property]) }
  have h1 := (Fintype.expect_equiv e (fun x => signVal (f x))
    (fun p => signVal (g p.fst)) fun x => by rw [hfg]; rfl).trans
    (Fintype.expect_prod_type (fun p : (J → Bool) × ((Jᶜ : Finset ι) → Bool) =>
      signVal (g p.fst)))
  simpa [Fintype.expect_const] using h1

/-- A nonconstant Boolean function on a finite nonempty cube `α` has variance at least
`(1 / 2) ^ (card α - 1)`. -/
theorem variance_ge_of_nonconst {α : Type*} [Fintype α] [DecidableEq α]
    {g : (α → Bool) → Bool} (hnc : ∃ a b, g a ≠ g b) (hpos_card : 1 ≤ Fintype.card α) :
    (1 / 2 : ℝ) ^ (Fintype.card α - 1) ≤ 1 - (𝔼 a : α → Bool, signVal (g a)) ^ 2 := by
  let c : ℕ := #{a : α → Bool | g a = true}
  obtain ⟨a₀, b₀, hab⟩ := hnc
  have hc_pos : 1 ≤ c := by
    have ⟨z, hz⟩ : ∃ z, g z = true := by
      cases ha : g a₀ <;> cases hb : g b₀
      · exact absurd (ha.trans hb.symm) hab
      · exact ⟨b₀, hb⟩
      · exact ⟨a₀, ha⟩
      · exact absurd (ha.trans hb.symm) hab
    exact card_pos.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  have hc_lt : c ≤ 2 ^ Fintype.card α - 1 := by
    have ⟨z, hz⟩ : ∃ z, g z = false := by
      cases ha : g a₀ <;> cases hb : g b₀
      · exact ⟨a₀, ha⟩
      · exact ⟨a₀, ha⟩
      · exact ⟨b₀, hb⟩
      · exact absurd (ha.trans hb.symm) hab
    have hlt : c < #(univ : Finset (α → Bool)) :=
      card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun heq => by
        have hmem : z ∈ univ.filter (fun u => g u = true) := by rw [heq]; exact mem_univ _
        rw [mem_filter, hz] at hmem
        exact Bool.false_ne_true hmem.right⟩)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool] at hlt
    omega
  have hmean : 𝔼 a : α → Bool, signVal (g a) = 1 - 2 * ((c : ℝ) / (2 : ℝ) ^ Fintype.card α) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat]
    have hsum : ∑ a : α → Bool, signVal (g a) = (2 : ℝ) ^ Fintype.card α - 2 * (c : ℝ) := by
      have hsign (a : α → Bool) : signVal (g a) = 1 - if g a = true then 2 else 0 := by
        cases g a <;> norm_num
      simp_rw [hsign, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_one, Nat.cast_pow, Nat.cast_ofNat, sum_ite, sum_const_zero, add_zero, sum_const,
        nsmul_eq_mul, mul_comm _ (2 : ℝ)]
      rfl
    rw [hsum]
    have h2 : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
    field_simp
  rw [hmean]
  have h2pow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [show Fintype.card α = (Fintype.card α - 1) + 1 by omega, pow_succ']
  have hprod : ((2 : ℝ) ^ Fintype.card α - 1) ≤ (c : ℝ) * ((2 : ℝ) ^ Fintype.card α - (c : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have h2 : (c : ℝ) + 1 ≤ (2 : ℝ) ^ Fintype.card α := by
      exact_mod_cast (show c + 1 ≤ 2 ^ Fintype.card α by omega)
    nlinarith
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
    exact_mod_cast (show 2 ^ 1 ≤ 2 ^ Fintype.card α from Nat.pow_le_pow_right (by omega) hpos_card)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card α - 1) := by positivity
  rw [one_div, inv_pow, show (1 : ℝ) - (1 - 2 * ((c : ℝ) / (2 : ℝ) ^ Fintype.card α)) ^ 2 =
      4 * ((c : ℝ) * ((2 : ℝ) ^ Fintype.card α - (c : ℝ))) / ((2 : ℝ) ^ Fintype.card α) ^ 2 by
      field_simp; ring,
    le_div_iff₀ (sq_pos_of_pos hpos), h2pow, ← le_div_iff₀' (inv_pos.2 hpowpos)]
  field_simp
  nlinarith

/-- **Nonconstant `k`-juntas have a notable coordinate**
[O'Donnell, Exercise 6.3][ODonnell2014]: if `f : (ι → Bool) → Bool` is nonconstant and depends on
a set `J` of at most `k` coordinates, then for every `δ ∈ [0, 1]` there exists `i ∈ J` with
`Infᵢ^{(1 - δ)}[f] ≥ (1 / 2 - δ / 2) ^ (k - 1) / k`. -/
theorem exists_stableInfluence_ge_of_dependsOn {f : (ι → Bool) → Bool} {J : Finset ι} {k : ℕ}
    (hdep : DependsOn f (J : Set ι)) (hJk : #J ≤ k) (hnc : ∃ x y, f x ≠ f y)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ∃ i ∈ J,
      (1 / 2 - δ / 2) ^ (k - 1) / k ≤ stableInfluence (1 - δ) i (fun x => signVal (f x)) := by
  let F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hdepF : DependsOn F (J : Set ι) := fun x y hxy => congrArg signVal (hdep hxy)
  have hJne : J.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (hdep fun i hi => by simp [h] at hi)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (card_pos.2 hJne).trans_le hJk
  have hsumJ : ∑ i ∈ J, stableInfluence (1 - δ) i F =
      ∑ S, (#S : ℝ) * (1 - δ) ^ (#S - 1) * fourierCoeff F S ^ 2 := by
    rw [sum_subset (subset_univ J) fun i _ hi => by
      rw [stableInfluence_eq_sum]
      refine sum_eq_zero fun S hS => ?_
      rw [fourierCoeff_eq_zero_of_dependsOn hdepF fun hsub => hi (hsub (mem_filter.1 hS).right)]
      ring]
    simp_rw [stableInfluence_eq_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  have hvar : (1 / 2 : ℝ) ^ (k - 1) ≤ 𝔼 x, (F x - 𝔼 y, F y) ^ 2 := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, show ∑ S with S ≠ ∅, fourierCoeff F S ^ 2 =
        1 - (𝔼 x, signVal (f x)) ^ 2 by
      rw [← sum_fourierCoeff_sq_signVal f, ← sum_erase_add _ _ (mem_univ ∅), fourierCoeff_empty,
        filter_ne']
      ring, expect_signVal_eq_restrict hdep]
    obtain ⟨x, y, hxy⟩ := hnc
    have hncJ : ∃ a b : J → Bool,
        f (fun i => if hi : i ∈ J then a ⟨i, hi⟩ else false) ≠
          f (fun i => if hi : i ∈ J then b ⟨i, hi⟩ else false) :=
      ⟨fun i => x i.val, fun i => y i.val, fun h => hxy <|
        (hdep fun i hi => by have hiJ : i ∈ J := hi; simp [hiJ]).trans
          (h.trans (hdep fun i hi => by have hiJ : i ∈ J := hi; simp [hiJ]).symm)⟩
    have h1 := variance_ge_of_nonconst hncJ (by simpa using card_pos.2 hJne)
    rw [Fintype.card_coe] at h1
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show #J - 1 ≤ k - 1 by omega)).trans h1
  have htotal : (1 / 2 - δ / 2) ^ (k - 1) ≤ ∑ i ∈ J, stableInfluence (1 - δ) i F := by
    rw [hsumJ]
    calc (1 / 2 - δ / 2) ^ (k - 1)
        = (1 - δ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k - 1) := by rw [← mul_pow]; congr 1; ring
      _ ≤ (1 - δ) ^ (k - 1) * 𝔼 x, (F x - 𝔼 y, F y) ^ 2 :=
          mul_le_mul_of_nonneg_left hvar (pow_nonneg (by linarith) _)
      _ ≤ ∑ S, (#S : ℝ) * (1 - δ) ^ (#S - 1) * fourierCoeff F S ^ 2 := by
          rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, mul_sum, sum_filter]
          refine sum_le_sum fun S _ => ?_
          by_cases hS : S = ∅
          · simp [hS]
          · simp only [hS, ne_eq, not_false_eq_true, ↓reduceIte]
            by_cases hsub : S ⊆ J
            · have hS1 : (1 : ℝ) ≤ (#S : ℝ) := by
                exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hS)
              have hSk : #S ≤ k := (card_le_card hsub).trans hJk
              have hpow : (1 - δ) ^ (k - 1) ≤ (1 - δ) ^ (#S - 1) :=
                pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
              exact mul_le_mul_of_nonneg_right
                (hpow.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hS1)) (sq_nonneg _)
            · rw [fourierCoeff_eq_zero_of_dependsOn hdepF hsub]
              simp
  by_contra! hlt
  have hsum_lt := sum_lt_sum_of_nonempty hJne hlt
  rw [sum_const, nsmul_eq_mul] at hsum_lt
  have hbound : (#J : ℝ) * ((1 / 2 - δ / 2) ^ (k - 1) / k) ≤ (1 / 2 - δ / 2) ^ (k - 1) := by
    rw [mul_div_assoc', div_le_iff₀ hk_pos, mul_comm _ (k : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJk)
      (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ / 2) _)
  linarith

/-! ### Exercise 6.5: Regularity, small influences, and small stable influences -/

/-- **Exercise 6.5(a)** [O'Donnell, Exercise 6.5(a)][ODonnell2014]: if `f : (ι → Bool) → ℝ` has
`ε`-small influences, then `f` is `√ε`-regular. -/
theorem isFourierRegular_sqrt_of_influence_le {ε : ℝ} {f : (ι → Bool) → ℝ}
    (hinf : ∀ i, influence i f ≤ ε) : IsFourierRegular (√ε) f := by
  intro S hS
  obtain ⟨i, hi⟩ := hS
  have hsq : fourierCoeff f S ^ 2 ≤ ε := by
    have h1 := pow_mul_fourierCoeff_sq_le_stableInfluence (ρ := 1) zero_le_one hi f
    rw [one_pow, one_mul, stableInfluence_one] at h1
    exact h1.trans (hinf i)
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hsq

/-- **Exercise 6.5(b)** [O'Donnell, Exercise 6.5(b)][ODonnell2014]: for every positive even
dimension `2 * m`, the inner product `IP_{2m}` is `2⁻ᵐ`-regular yet does not have `ε`-small
influences for any `ε < 1 / 2` (in fact every coordinate has influence `1 / 2`). -/
theorem exists_isFourierRegular_two_pow_neg_not_influence_le {m : ℕ} (hm : 0 < m) :
    ∃ f : BitString (m + m) → Bool,
      IsFourierRegular (1 / (2 : ℝ) ^ m) (fun x => signVal (f x)) ∧
        ∀ ε < 1 / 2, ¬∀ i, influence i (fun x => signVal (f x)) ≤ ε := by
  let f : BitString (m + m) → Bool := fun z => fstBits z ⬝ᵥ sndBits z
  refine ⟨f, ?_, ?_⟩
  · intro S _
    rw [abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits]
  · intro ε hε hall
    let i0 : Fin (m + m) := ⟨0, by omega⟩
    have hinf : influence i0 (fun z => signVal (f z)) = 1 / 2 := by
      rw [influence_eq_sum_fourierCoeff_sq]
      have hterm : ∀ S : Finset (Fin (m + m)),
          fourierCoeff (fun z => signVal (f z)) S ^ 2 = (1 / (2 : ℝ) ^ m) ^ 2 := fun S => by
        rw [← sq_abs, abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits]
      simp_rw [hterm, sum_const, nsmul_eq_mul]
      have hcard : #{S : Finset (Fin (m + m)) | i0 ∈ S} = 2 ^ (m + m - 1) := by
        have hbij : #{S : Finset (Fin (m + m)) | i0 ∈ S} = #(univ.erase i0).powerset :=
          card_bij (fun S _ => S.erase i0)
            (fun S _ => mem_powerset.2 (erase_subset_erase i0 (subset_univ S)))
            (fun S₁ h₁ S₂ h₂ h => by
              rw [← insert_erase (mem_filter.1 h₁).right, ← insert_erase (mem_filter.1 h₂).right,
                h])
            (fun T hT => ⟨insert i0 T, mem_filter.2 ⟨mem_univ _, mem_insert_self i0 T⟩,
              erase_insert fun h => (mem_erase.1 (mem_powerset.1 hT h)).left rfl⟩)
        rw [hbij, card_powerset, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
      have hpow2 : (2 : ℝ) ^ (m + m) = (2 : ℝ) ^ (m + m - 1) * 2 := by
        rw [← pow_succ, show m + m - 1 + 1 = m + m by omega]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← pow_mul, mul_two, hpow2]
      have h2 : (2 : ℝ) ^ (m + m - 1) ≠ 0 := by positivity
      field_simp
    linarith [hall i0]

/-- **Exercise 6.5(c)** [O'Donnell, Exercise 6.5(c)][ODonnell2014]: on any nonempty cube, the full
parity has `((1 - δ) ^ (n - 1), δ)`-small stable influences yet is not `ε`-regular for any `ε < 1`.
-/
theorem exists_stableInfluence_le_not_isFourierRegular [Nonempty ι] (δ : ℝ) :
    ∃ f : (ι → Bool) → Bool,
      (∀ i, stableInfluence (1 - δ) i (fun x => signVal (f x)) ≤
        (1 - δ) ^ (Fintype.card ι - 1)) ∧
        ∀ ε < 1, ¬IsFourierRegular ε (fun x => signVal (f x)) := by
  refine ⟨parityOn univ, ?_, ?_⟩
  · intro i
    have heq : (fun x : ι → Bool => signVal (parityOn univ x)) = chi ℝ univ :=
      funext fun x => (chi_eq_signVal_parityOn univ x).symm
    rw [heq, stableInfluence_eq_sum, sum_eq_single univ]
    · simp [fourierCoeff_chi]
    · intro S _ hSu
      rw [fourierCoeff_chi, ite_eq_right (Ne.symm hSu)]
      ring
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ (univ : Finset ι), mem_univ i⟩) h
  · intro ε hε
    have heq : (fun x : ι → Bool => signVal (parityOn univ x)) = chi ℝ univ :=
      funext fun x => (chi_eq_signVal_parityOn univ x).symm
    rw [heq]
    exact not_isFourierRegular_chi univ_nonempty hε

/-- On `[0, 1]`, `cos (π / 2 * t) ≤ 1 - t ^ 2`. -/
theorem cos_pi_div_two_mul_le_one_sub_sq {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    cos (π / 2 * t) ≤ 1 - t ^ 2 := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀'
  · simp
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
  · simp
  let h : ℝ → ℝ := fun u => 1 - u ^ 2 - cos (π / 2 * u)
  let h' : ℝ → ℝ := fun u => π / 2 * sin (π / 2 * u) - 2 * u
  have hderiv (u : ℝ) : HasDerivAt h (h' u) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * u ^ 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (by simpa using hasDerivAt_pow 2 u)
    have h2 : HasDerivAt (fun x : ℝ => cos (π / 2 * x)) (-sin (π / 2 * u) * (π / 2)) u := by
      have hm : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (π / 2)
      exact (hasDerivAt_cos (π / 2 * u)).comp u hm
    convert h1.sub h2 using 1
    simp only [h', pow_one]
    ring
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    fun u _ => (hderiv u).continuousAt.continuousWithinAt
  by_contra! hlt
  have hht : h t < 0 := by simp [h]; linarith
  obtain ⟨a, ⟨ha₀, hat⟩, ha⟩ := exists_hasDerivAt_eq_slope h h' ht₀'
    (hcont.mono (Set.Icc_subset_Icc_right ht₁)) (fun u _ => hderiv u)
  obtain ⟨b, ⟨htb, hb₁⟩, hb⟩ := exists_hasDerivAt_eq_slope h h' ht₁'
    (hcont.mono (Set.Icc_subset_Icc_left ht₀)) (fun u _ => hderiv u)
  have ha_neg : h' a < 0 := by
    have h0 : h 0 = 0 := by simp [h]
    rw [ha, h0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hht ht₀'
  have hb_pos : 0 < h' b := by
    have h1 : h 1 = 0 := by simp [h]
    rw [hb, h1, zero_sub]
    exact div_pos (neg_pos.2 hht) (sub_pos.2 ht₁')
  have hab : a < b := hat.trans htb
  have hb_pos' : 0 < b := ha₀.trans hab
  have hsin_conc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show π / 2 * b ∈ Set.Icc 0 π from ⟨by positivity, by nlinarith [pi_pos]⟩)
    (show (0 : ℝ) ≤ 1 - a / b by rw [sub_nonneg, div_le_one hb_pos']; exact hab.le)
    (show (0 : ℝ) ≤ a / b by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hsin_conc
  have harg : a / b * (π / 2 * b) = π / 2 * a := by field_simp
  rw [harg] at hsin_conc
  have hconc : a / b * h' b ≤ h' a := by
    simp only [h']
    have hmul : a / b * (π / 2 * sin (π / 2 * b)) ≤ π / 2 * sin (π / 2 * a) := by
      have := mul_le_mul_of_nonneg_left hsin_conc (by positivity : (0 : ℝ) ≤ π / 2)
      linarith
    have hlin : a / b * (2 * b) = 2 * a := by field_simp
    linarith
  have hpos_rhs : 0 < a / b * h' b := mul_pos (div_pos ha₀ hb_pos') hb_pos
  linarith

/-- On `[0, 1]`, `1 - √δ ≤ (2 / π) * arcsin (1 - δ)`. -/
theorem one_sub_sqrt_le_two_div_pi_mul_arcsin {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    1 - √δ ≤ 2 / π * arcsin (1 - δ) := by
  have hsq : √δ ^ 2 = δ := sq_sqrt hδ₀
  have ht₀ : 0 ≤ √δ := sqrt_nonneg δ
  have ht₁ : √δ ≤ 1 := by rw [sqrt_le_one]; exact hδ₁
  have hcos : cos (π / 2 * √δ) ≤ 1 - δ := by
    simpa only [hsq] using cos_pi_div_two_mul_le_one_sub_sq ht₀ ht₁
  have hsin : sin (π / 2 * (1 - √δ)) ≤ 1 - δ := by
    have heq : π / 2 * (1 - √δ) = π / 2 - π / 2 * √δ := by ring
    rw [heq, sin_pi_div_two_sub]
    exact hcos
  have harcsin : π / 2 * (1 - √δ) ≤ arcsin (1 - δ) := by
    have h1 := arcsin_le_arcsin hsin
    rw [arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos])] at h1
    exact h1
  have hpi : 0 < π := pi_pos
  rw [show 2 / π * arcsin (1 - δ) = arcsin (1 - δ) / (π / 2) by field_simp]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < π / 2)]
  linarith

/-- The Fourier coefficient of `x₀ · g(x₁, …, xₙ)` vanishes if `0 ∉ S` and equals the Fourier
coefficient of `g` on `S.preimage Fin.succ` if `0 ∈ S`. -/
private theorem fourierCoeff_xor_tail {n : ℕ} (g : (Fin n → Bool) → Bool)
    (S : Finset (Fin (n + 1))) :
    fourierCoeff (fun x : Fin (n + 1) → Bool => signVal (x 0 ^^ g (Fin.tail x))) S =
      if 0 ∈ S then
        fourierCoeff (fun y => signVal (g y))
          (S.preimage Fin.succ (Fin.succ_injective n).injOn)
      else 0 := by
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun x => (x 0, Fin.tail x)
      invFun := fun p => Fin.cons p.fst p.snd
      left_inv := fun x => Fin.cons_self_tail x
      right_inv := fun ⟨b, y⟩ => by simp }
  let T : Finset (Fin n) := S.preimage Fin.succ (Fin.succ_injective n).injOn
  have hchi (b : Bool) (y : Fin n → Bool) :
      chi ℝ S (Fin.cons b y) = (if 0 ∈ S then signVal b else 1) * chi ℝ T y := by
    rw [chi, chi]
    by_cases h0 : 0 ∈ S
    · rw [ite_eq_left h0]
      have hsplit : S = insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩) := by
        ext i
        cases i using Fin.cases with
        | zero => simp [h0]
        | succ j => simp [T]
      have h0not : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
      rw [hsplit, prod_insert h0not, prod_map]
      congr 1
      cases b <;> norm_num
    · rw [ite_eq_right h0, one_mul]
      have hsplit : S = T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext i
        cases i using Fin.cases with
        | zero => simp [h0]
        | succ j => simp [T]
      rw [hsplit, prod_map]
      exact prod_congr rfl fun j _ => by simp
  rw [fourierCoeff]
  have heq := (Fintype.expect_equiv e
    (fun x : Fin (n + 1) → Bool => signVal (x 0 ^^ g (Fin.tail x)) * chi ℝ S x)
    (fun p : Bool × (Fin n → Bool) =>
      signVal (p.fst ^^ g p.snd) * chi ℝ S (Fin.cons p.fst p.snd))
    fun x => by simp [e]).trans
    (Fintype.expect_prod_type _)
  rw [heq]
  dsimp only
  simp_rw [hchi, signVal_xor]
  by_cases h0 : 0 ∈ S
  · simp only [h0, ↓reduceIte]
    have hstep (b : Bool) :
        𝔼 y : Fin n → Bool, signVal b * signVal (g y) * (signVal b * chi ℝ T y) =
          fourierCoeff (fun y => signVal (g y)) T := by
      rw [fourierCoeff]
      refine expect_congr rfl fun y _ => ?_
      calc signVal b * signVal (g y) * (signVal b * chi ℝ T y)
          = (signVal b * signVal b) * (signVal (g y) * chi ℝ T y) := by ring
        _ = signVal (g y) * chi ℝ T y := by rw [signVal_mul_self, one_mul]
    simp_rw [hstep, Fintype.expect_const]
    rfl
  · simp only [h0, ↓reduceIte, one_mul, Fintype.expect_bool, signVal_false, signVal_true,
      neg_mul, expect_neg_distrib]
    ring

/-- **Exercise 6.5(d), exact identity** [O'Donnell, Exercise 6.5(d)][ODonnell2014]: for
`f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})`, the `(1 - δ)`-stable influence of coordinate `0` equals
`Stab_{1 - δ}[Maj_{2m+1}]` for every `δ : ℝ`. -/
theorem stableInfluence_zero_xor_majority (m : ℕ) (δ : ℝ) :
    stableInfluence (1 - δ) 0
        (fun x : Fin (2 * m + 2) → Bool => signVal (x 0 ^^ majority (2 * m + 1) (Fin.tail x))) =
      noiseStability (1 - δ) (fun y => signVal (majority (2 * m + 1) y)) := by
  rw [stableInfluence_eq_sum, noiseStability_eq_sum]
  refine sum_bij (fun S _ => S.preimage Fin.succ (Fin.succ_injective (2 * m + 1)).injOn)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro S₁ h₁ S₂ h₂ h
    ext i
    cases i using Fin.cases with
    | zero => simp [(mem_filter.1 h₁).right, (mem_filter.1 h₂).right]
    | succ j =>
      have := Finset.ext_iff.1 h j
      simpa [mem_preimage] using this
  · intro T _
    refine ⟨insert 0 (T.map ⟨Fin.succ, Fin.succ_injective (2 * m + 1)⟩),
      mem_filter.2 ⟨mem_univ _, mem_insert_self _ _⟩, ?_⟩
    ext j
    simp
  · intro S hS
    have h0 : 0 ∈ S := (mem_filter.1 hS).right
    have hcard : #(S.preimage Fin.succ (Fin.succ_injective (2 * m + 1)).injOn) = #S - 1 := by
      have hmap : (S.preimage Fin.succ (Fin.succ_injective (2 * m + 1)).injOn).map
          ⟨Fin.succ, Fin.succ_injective (2 * m + 1)⟩ = S.erase 0 := by
        ext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp
      rw [← card_map ⟨Fin.succ, Fin.succ_injective (2 * m + 1)⟩, hmap, card_erase_of_mem h0]
    rw [fourierCoeff_xor_tail, ite_eq_left h0, hcard]

/-- **Exercise 6.5(d), lower bound** [O'Donnell, Exercise 6.5(d)][ODonnell2014]: for `δ ∈ [0, 1]`
(in particular `δ ∈ (0, 1)`), `f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})` satisfies
`Inf₀^{(1 - δ)}[f] ≥ 1 - √δ`, so `f` does not have `(ε, δ)`-small stable influences unless
`ε ≥ 1 - √δ`. -/
theorem one_sub_sqrt_le_stableInfluence_zero_xor_majority (m : ℕ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) :
    1 - √δ ≤ stableInfluence (1 - δ) 0
      (fun x : Fin (2 * m + 2) → Bool => signVal (x 0 ^^ majority (2 * m + 1) (Fin.tail x))) := by
  rw [stableInfluence_zero_xor_majority]
  exact (one_sub_sqrt_le_two_div_pi_mul_arcsin hδ₀ hδ₁).trans
    (le_noiseStability_signVal_majority (by linarith) (by linarith) m)

/-- **Exercise 6.5(e)** [O'Donnell, Exercise 6.5(e)][ODonnell2014]:
`f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})` on `Fin (2 * m + 2) → Bool` is `(1 / √(2 * m + 1))`-
regular. -/
theorem isFourierRegular_xor_majority (m : ℕ) :
    IsFourierRegular (1 / √(2 * m + 1 : ℝ))
      (fun x : Fin (2 * m + 2) → Bool => signVal (x 0 ^^ majority (2 * m + 1) (Fin.tail x))) := by
  intro S _
  rw [fourierCoeff_xor_tail]
  split_ifs with h0
  · let T := S.preimage Fin.succ (Fin.succ_injective (2 * m + 1)).injOn
    have hle : |fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) T| ≤
        (2 * m).choose m / (4 : ℝ) ^ m := by
      have h1 := abs_fourierCoeff_signVal_majority_le_singleton m T 0
      rwa [fourierCoeff_signVal_majority_singleton] at h1
    have hsq : ((2 * m).choose m / (4 : ℝ) ^ m) ^ 2 ≤ 1 / (2 * m + 1 : ℝ) := by
      have hw1 : levelWeight 1 (fun y => signVal (majority (2 * m + 1) y)) =
          (2 * m + 1 : ℝ) * ((2 * m).choose m / (4 : ℝ) ^ m) ^ 2 := by
        have h := levelWeight_signVal_majority_of_odd m 0
        simp only [mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
          div_one, one_mul] at h
        rw [h]
        push_cast
        ring
      have hle1 : levelWeight 1 (fun y => signVal (majority (2 * m + 1) y)) ≤ 1 := by
        rw [levelWeight, ← sum_fourierCoeff_sq_signVal (majority (2 * m + 1))]
        exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      rw [hw1] at hle1
      rw [le_div_iff₀' (by positivity : (0 : ℝ) < 2 * m + 1)]
      exact hle1
    have hroot : (2 * m).choose m / (4 : ℝ) ^ m ≤ 1 / √(2 * m + 1 : ℝ) := by
      have h1 := sqrt_le_sqrt hsq
      rw [sqrt_sq (by positivity), sqrt_div zero_le_one, sqrt_one] at h1
      exact h1
    exact hle.trans hroot
  · rw [abs_zero]
    positivity

/-- **Exercise 6.5(f)** [O'Donnell, Exercise 6.5(f)][ODonnell2014]: if `f : (ι → Bool) → ℝ` has
`(ε, δ)`-small stable influences with `0 ≤ δ < 1`, then `f` is `(η, k)`-regular for
`η = √(ε / (1 - δ) ^ (k - 1))`. -/
theorem abs_fourierCoeff_le_sqrt_div_of_stableInfluence_le {ε δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {k : ℕ} {f : (ι → Bool) → ℝ} (hinf : ∀ i, stableInfluence (1 - δ) i f ≤ ε)
    {S : Finset ι} (hS : S.Nonempty) (hSk : #S ≤ k) :
    |fourierCoeff f S| ≤ √(ε / (1 - δ) ^ (k - 1)) := by
  obtain ⟨i, hi⟩ := hS
  have h1 := pow_mul_fourierCoeff_sq_le_stableInfluence (ρ := 1 - δ) (by linarith) hi f
  have hpow : (1 - δ) ^ (k - 1) ≤ (1 - δ) ^ (#S - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have h2 : (1 - δ) ^ (k - 1) * fourierCoeff f S ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans (h1.trans (hinf i))
  have hpos : 0 < (1 - δ) ^ (k - 1) := pow_pos (by linarith) _
  have hsq : fourierCoeff f S ^ 2 ≤ ε / (1 - δ) ^ (k - 1) :=
    (le_div_iff₀' hpos).2 h2
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hsq

/-- At rate `ρ = 0`, the stable influence of `i` equals `f̂({i}) ^ 2`. -/
theorem stableInfluence_zero (i : ι) (f : (ι → Bool) → ℝ) :
    stableInfluence 0 i f = fourierCoeff f {i} ^ 2 := by
  rw [stableInfluence_eq_sum, sum_eq_single {i}]
  · simp
  · intro S hS hne
    have hi : i ∈ S := (mem_filter.1 hS).right
    have hgt : 1 < #S := by
      have hsub : {i} ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 hi, hne.symm⟩
      simpa using card_lt_card hsub
    rw [zero_pow (by omega), zero_mul]
  · intro h
    exact absurd (mem_filter.2 ⟨mem_univ ({i} : Finset ι), mem_singleton_self i⟩) h

/-- **Exercise 6.5(g)** [O'Donnell, Exercise 6.5(g)][ODonnell2014]: for `0 ≤ ε`, a function
`f : (ι → Bool) → ℝ` has `(ε, 1)`-small stable influences if and only if it is `(√ε, 1)`-regular. -/
theorem forall_stableInfluence_zero_le_iff_abs_fourierCoeff_le_sqrt {ε : ℝ} (hε : 0 ≤ ε)
    (f : (ι → Bool) → ℝ) :
    (∀ i, stableInfluence (1 - 1) i f ≤ ε) ↔
      ∀ S : Finset ι, S.Nonempty → #S ≤ 1 → |fourierCoeff f S| ≤ √ε := by
  simp only [sub_self, stableInfluence_zero]
  constructor
  · intro h S hSne hS1
    obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hS1 (card_pos.2 hSne))
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (h i)
  · intro h i
    have hi := h {i} (singleton_nonempty i) le_rfl
    have hsq : |fourierCoeff f {i}| ^ 2 ≤ √ε ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hi 2
    rwa [sq_abs, sq_sqrt hε] at hsq

/-- **Exercise 6.5(h), small influences** [O'Donnell, Exercise 6.5(h)][ODonnell2014]: a monotone
Boolean function that is `(ε, 1)`-regular has `ε`-small influences. -/
theorem influence_le_of_monotone_of_abs_fourierCoeff_singleton_le {ε : ℝ} {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hreg : ∀ i, |fourierCoeff (fun x => signVal (f x)) {i}| ≤ ε) (i : ι) :
    influence i (fun x => signVal (f x)) ≤ ε := by
  rw [influence_eq_fourierCoeff_singleton_of_monotone hf]
  exact (le_abs_self _).trans (hreg i)

/-- **Exercise 6.5(h), full regularity** [O'Donnell, Exercise 6.5(h)][ODonnell2014]: a monotone
Boolean function that is `(ε, 1)`-regular is `ε`-regular. -/
theorem isFourierRegular_of_monotone_of_abs_fourierCoeff_singleton_le {ε : ℝ}
    {f : (ι → Bool) → Bool} (hf : Monotone f)
    (hreg : ∀ i, |fourierCoeff (fun x => signVal (f x)) {i}| ≤ ε) :
    IsFourierRegular ε (fun x => signVal (f x)) := by
  intro S hS
  obtain ⟨i, hi⟩ := hS
  have hderiv : fourierCoeff (fun x => signVal (f x)) S =
      fourierCoeff (derivative i (fun x => signVal (f x))) (S.erase i) := by
    rw [fourierCoeff_derivative, ite_eq_right (notMem_erase i S), insert_erase hi]
  have hsing : 𝔼 x, derivative i (fun y => signVal (f y)) x =
      fourierCoeff (fun x => signVal (f x)) {i} := by
    rw [← fourierCoeff_empty, fourierCoeff_derivative, ite_eq_right (notMem_empty i),
      insert_empty_eq]
  rw [hderiv, fourierCoeff]
  calc |𝔼 x, derivative i (fun y => signVal (f y)) x * chi ℝ (S.erase i) x|
      ≤ 𝔼 x, |derivative i (fun y => signVal (f y)) x * chi ℝ (S.erase i) x| :=
        abs_expect_le _ _
    _ = 𝔼 x, derivative i (fun y => signVal (f y)) x := by
        refine expect_congr rfl fun x _ => ?_
        rw [abs_mul, abs_chi, mul_one,
          abs_of_nonneg (derivative_signVal_nonneg_of_monotone hf i x)]
    _ = fourierCoeff (fun x => signVal (f x)) {i} := hsing
    _ ≤ |fourierCoeff (fun x => signVal (f x)) {i}| := le_abs_self _
    _ ≤ ε := hreg i

/-! ### Boundary witnesses -/

/-- The positivity hypothesis `0 < m` in Exercise 6.5(b) is necessary: on `Fin 0`, every Boolean
function vacuously has `0`-small influences (`0 < 1 / 2`). -/
private example (f : BitString 0 → Bool) :
    ∀ i : Fin 0, influence i (fun x => signVal (f x)) ≤ 0 := fun i => Fin.elim0 i

/-- The nonemptiness hypothesis in Exercise 6.5(c) is necessary: on `Fin 0`, every Boolean function
is `0`-regular (`0 < 1`). -/
private example (f : (Fin 0 → Bool) → Bool) :
    IsFourierRegular 0 (fun x => signVal (f x)) := fun S hS => by
  obtain ⟨i, _⟩ := hS
  exact Fin.elim0 i

/-- The hypothesis `0 ≤ ε` in Exercise 6.5(g) is necessary in Lean because `√(-1) = 0`: the zero
function on `Fin 1` satisfies `|f̂(S)| ≤ √(-1)` for all `S`, yet `Inf₀^{(0)}[0] = 0 > -1`. -/
private example :
    (∀ S : Finset (Fin 1), S.Nonempty → #S ≤ 1 →
        |fourierCoeff (fun _ : Fin 1 → Bool => (0 : ℝ)) S| ≤ √(-1)) ∧
      ¬∀ i : Fin 1, stableInfluence (1 - 1) i (fun _ : Fin 1 → Bool => (0 : ℝ)) ≤ -1 := by
  refine ⟨fun S _ _ => by simp [fourierCoeff_const], fun h => ?_⟩
  have := h 0
  rw [sub_self, stableInfluence_zero, fourierCoeff_const] at this
  simp at this
  linarith

end Cslib.BitString
