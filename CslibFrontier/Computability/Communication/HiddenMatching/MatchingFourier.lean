/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.HiddenMatching.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier.Combinatorics
import CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier.Fourier
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching-inclusion Fourier identities and `L₁` bias bounds

Combines the combinatorial counting machinery (`MatchingFourier.Combinatorics`) and Boolean-Fourier
level-weight inequalities (`MatchingFourier.Fourier`) to prove the exact matching-inclusion
probability, ratio decay, and Fourier / `L₁` bias bounds for Hidden Matching (`HM_n`)
[BarYossefJayramKerenidis2004] and Boolean Hidden Matching (`BHM_{n, m}`)
[GavinskyKempeKerenidisRazDeWolf2007].

## Main results

* `Cslib.Communication.card_partialMatching`, `Cslib.Communication.card_partialMatching_pos`:
  exact cardinality of `PartialMatching n m`.
* `Cslib.Communication.prob_exists_edgeVertices_eq`,
  `Cslib.Communication.choose_div_choose_two_mul_le`: exact matching-inclusion probability and
  ratio decay bound.
* `Cslib.Communication.chi_parityVec`, `Cslib.Communication.hm_set_expect_edge_sq_le`,
  `Cslib.Communication.bhm_set_l1_bias_sq_le`: character pullback and Fourier / `L₁` bias bounds.

## References

* [Z. Bar-Yossef, T. S. Jayram, I. Kerenidis, *Exponential Separation of Quantum and Classical
  One-Way Communication Complexity*][BarYossefJayramKerenidis2004]
* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Finset Real
open scoped BigOperators

/-! ### 1. Matching cardinality, inclusion probability, and ratio decay -/

section MatchingCombinatorics

/-- Exact cardinality of `PartialMatching n m`:
`Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m)`. -/
theorem card_partialMatching (n m : ℕ) :
    Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m) := by
  have hcard := Fintype.card_congr (embeddingEquivPartialMatching n m)
  rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    mul_comm m 2] at hcard
  exact hcard.symm

/-- `PartialMatching n m` is nonempty whenever `m ≤ n`. -/
theorem card_partialMatching_pos {n m : ℕ} (hmn : m ≤ n) :
    0 < Fintype.card (PartialMatching n m) := by
  have h := card_partialMatching n m
  have hpos : 0 < (2 * n).descFactorial (2 * m) :=
    Nat.descFactorial_pos.mpr (by omega)
  have h2 : 0 < 2 ^ m := Nat.two_pow_pos m
  nlinarith

/-- **Exact matching-inclusion probability** [GavinskyKempeKerenidisRazDeWolf2007]:
for any `S ⊆ Fin (2 * n)` of size `2 * k` (`k ≤ m ≤ n`), the fraction of `M : PartialMatching n m`
satisfying `∃ T, M.edgeVertices T = S` is exactly `choose m k / choose (2 * n) (2 * k)`. -/
theorem prob_exists_edgeVertices_eq {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    ((#(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) : ℝ) /
      Fintype.card (PartialMatching n m)) =
      (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) := by
  classical
  let Ts : Finset (Finset (Fin m)) := Finset.univ.powersetCard k
  have hunion :
      (Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) =
      Ts.biUnion (fun T => Finset.univ.filter fun M : PartialMatching n m =>
        M.edgeVertices T = S) := by
    ext M
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, Ts, mem_powersetCard,
      subset_univ]
    constructor
    · rintro ⟨T, hT⟩
      have hcard : #T = k := by
        have := M.card_edgeVertices T
        rw [hT, hS] at this
        omega
      exact ⟨T, hcard, hT⟩
    · rintro ⟨T, -, hT⟩
      exact ⟨T, hT⟩
  have hdisj : Set.PairwiseDisjoint (Ts : Set (Finset (Fin m)))
      (fun T => Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) := by
    intro T₁ _ T₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    exact hne (edgeVertices_injective M (e1.trans e2.symm))
  have hcard_nat :
      #(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) *
        Nat.choose (2 * n) (2 * k) =
      Nat.choose m k * Fintype.card (PartialMatching n m) := by
    rw [hunion, card_biUnion hdisj, sum_mul]
    have hterm : ∀ T ∈ Ts,
        #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
          Nat.choose (2 * n) (2 * k) = Fintype.card (PartialMatching n m) := fun T hT =>
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) <|
        (card_partialMatching_edgeVertices_mul_choose_two_pow hmn T
          (mem_powersetCard.mp hT).2 S hS).trans (card_partialMatching n m).symm
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card (PartialMatching n m) := by
    exact_mod_cast card_partialMatching_pos hmn
  have hch_pos : (0 : ℝ) < Nat.choose (2 * n) (2 * k) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * k ≤ 2 * n)
  rw [div_eq_div_iff hcard_pos.ne' hch_pos.ne']
  exact_mod_cast hcard_nat

/-- **Combinatorial ratio decay** [GavinskyKempeKerenidisRazDeWolf2007]:
for `1 ≤ k ≤ m` and `2 * m ≤ n`,
`choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k`. -/
theorem choose_div_choose_two_mul_le {n m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : 2 * m ≤ n) :
    (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) ≤ ((k : ℝ) / (2 * n)) ^ k := by
  have hmn' : m ≤ n := by omega
  rw [choose_div_choose_two_mul_eq_prod hkm hmn']
  have hsplit :
      (∏ j ∈ range k, (((m - j : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) /
        (((n - j : ℕ) : ℝ) * ((2 * n - 2 * j - 1 : ℕ) : ℝ))) =
      (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
      (∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) / ((2 * n - 2 * j - 1 : ℕ) : ℝ)) := by
    have h1 :
        (∏ j ∈ range k, (((m - j : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) /
          (((n - j : ℕ) : ℝ) * ((2 * n - 2 * j - 1 : ℕ) : ℝ))) =
        (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
        ((∏ j ∈ range k, ((2 * j + 1 : ℕ) : ℝ)) /
          (∏ j ∈ range k, ((2 * n - 2 * j - 1 : ℕ) : ℝ))) := by
      simp only [div_mul_div_comm, prod_div_distrib, prod_mul_distrib]
    have hrefl :
        (∏ j ∈ range k, ((2 * j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) := by
      rw [← Finset.prod_range_reflect (fun j => ((2 * j + 1 : ℕ) : ℝ)) k]
      refine prod_congr rfl fun j hj => ?_
      have hjlt : j < k := mem_range.mp hj
      congr 1
      omega
    rw [h1, hrefl, ← prod_div_distrib]
  rw [hsplit]
  have hp1 : (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
    refine (Finset.prod_le_prod₀ (g := fun _ => (1 / 2 : ℝ)) (fun _ _ => by positivity)
      fun j hj => ?_).trans_eq (by simp only [prod_const, card_range])
    have hjlt : j < k := mem_range.mp hj
    have hpos : (0 : ℝ) < (n - j : ℕ) := by exact_mod_cast (by omega : 0 < n - j)
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    have hnat : (m - j) * 2 ≤ 1 * (n - j) := by omega
    exact_mod_cast hnat
  have hp2 : (∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) / ((2 * n - 2 * j - 1 : ℕ) : ℝ)) ≤
      ((k : ℝ) / n) ^ k := by
    refine (Finset.prod_le_prod₀ (g := fun _ => ((k : ℝ) / n)) (fun _ _ => by positivity)
      fun j hj => ?_).trans_eq (by simp only [prod_const, card_range])
    have hjlt : j < k := mem_range.mp hj
    have hpos1 : (0 : ℝ) < (2 * n - 2 * j - 1 : ℕ) := by
      exact_mod_cast (by omega : 0 < 2 * n - 2 * j - 1)
    have hpos2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : (2 * k - 2 * j - 1) * n ≤ k * (2 * n - 2 * j - 1) := by
      have hk_le_n : k ≤ n := by omega
      have ha1 : 2 * j ≤ 2 * k := by omega
      have ha2 : 1 ≤ 2 * k - 2 * j := by omega
      have hb1 : 2 * j ≤ 2 * n := by omega
      have hb2 : 1 ≤ 2 * n - 2 * j := by omega
      zify [ha1, ha2, hb1, hb2]
      nlinarith
    exact_mod_cast hnat
  have hnonneg2 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  calc (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
        (∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) / ((2 * n - 2 * j - 1 : ℕ) : ℝ))
      ≤ (1 / 2 : ℝ) ^ k * ((k : ℝ) / n) ^ k :=
        mul_le_mul hp1 hp2 (prod_nonneg fun _ _ => by positivity) hnonneg2
    _ = ((k : ℝ) / (2 * n)) ^ k := by
        rw [← mul_pow]
        congr 1
        ring

end MatchingCombinatorics

/-! ### 2. Character pullback and Fourier / `L₁` bias bounds -/

section FourierBounds

/-- Pulling back the character `χ_T` along `x ↦ M.parityVec x` gives the character
`χ_{M.edgeVertices T}` on `BitString (2 * n)`. -/
theorem chi_parityVec {n m : ℕ} (M : PartialMatching n m) (T : Finset (Fin m))
    (x : BitString (2 * n)) :
    BitString.chi ℝ T (M.parityVec x) = BitString.chi ℝ (M.edgeVertices T) x := by
  rw [BitString.chi, BitString.chi, PartialMatching.edgeVertices,
    prod_image (fun _ _ _ _ h => M.embed.injective h), prod_product]
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.prod_bool]
  change (-1 : ℝ) ^ (x (M.left r) ^^ x (M.right r)).toNat =
    (-1 : ℝ) ^ (x (M.right r)).toNat * (-1 : ℝ) ^ (x (M.left r)).toNat
  cases x (M.left r) <;> cases x (M.right r) <;> norm_num

/-- Average over `M : PartialMatching n m` of `∑_{T : #T = k} g (M.edgeVertices T)` equals
`(choose m k / choose (2 * n) (2 * k)) * ∑_{S : #S = 2 * k} g S`. -/
private theorem avg_partialMatching_sum_edgeVertices_card_eq {n m k : ℕ} (hkm : k ≤ m)
    (hmn : m ≤ n) (g : Finset (Fin (2 * n)) → ℝ) :
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k),
        g (M.edgeVertices T) =
      ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k), g S := by
  classical
  have hinner (M : PartialMatching n m) :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => #T = k), g (M.edgeVertices T)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k),
        if (∃ T, M.edgeVertices T = S) then g S else 0 := by
    rw [← sum_filter]
    have hfilt :
        ((Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2 * k).filter
          fun S => ∃ T, M.edgeVertices T = S) =
        (Finset.univ.filter fun T : Finset (Fin m) => #T = k).image M.edgeVertices := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hS2k, T, rfl⟩
        exact ⟨T, by have := M.card_edgeVertices T; omega, rfl⟩
      · rintro ⟨T, hTk, rfl⟩
        exact ⟨by rw [M.card_edgeVertices, hTk], T, rfl⟩
    rw [hfilt, sum_image (fun _ _ _ _ h => edgeVertices_injective M h)]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul,
    prob_exists_edgeVertices_eq hkm hmn S (mem_filter.mp hS).2]

/-- **Expected degree-2 matching Fourier weight bound for `HM_n`**
[BarYossefJayramKerenidis2004]: for `n ≥ 1` and any nonempty
`A : Finset (BitString (2 * n))` with density `α` and `L = log α⁻¹`,
`(1 / |PartialMatching n n|) * ∑ M, ∑ r, f̂_A({M.left r, M.right r})² ≤ (9 L² + 3) α² / (2n - 1)`.
-/
theorem hm_set_expect_edge_sq_le {n : ℕ} (hn : 1 ≤ n) (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) :
    (Fintype.card (PartialMatching n n) : ℝ)⁻¹ *
      ∑ M : PartialMatching n n, ∑ r : Fin n,
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          {M.left r, M.right r} ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x) ^ 2 /
          (2 * n - 1) := by
  classical
  have hα : 0 < 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x := by
    rw [expect_indicator_finset_eq]
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  have hsingle (M : PartialMatching n n) :
      (∑ r : Fin n, BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
        {M.left r, M.right r} ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => #T = 1),
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          (M.edgeVertices T) ^ 2 := by
    have hedge (r : Fin n) : M.edgeVertices {r} = {M.left r, M.right r} := by
      ext v
      simp only [PartialMatching.mem_edgeVertices_iff, mem_singleton, mem_insert, exists_eq_left]
    have hfilt : (Finset.univ.filter fun T : Finset (Fin n) => #T = 1) =
        Finset.univ.image (fun r : Fin n => ({r} : Finset (Fin n))) := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_image, card_eq_one, eq_comm]
    rw [hfilt, sum_image (fun _ _ _ _ h => singleton_injective h)]
    exact sum_congr rfl fun r _ => by rw [hedge]
  simp_rw [hsingle]
  rw [avg_partialMatching_sum_edgeVertices_card_eq (k := 1) hn le_rfl
    (fun S => BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2)]
  have hch_ratio : (Nat.choose n 1 : ℝ) / (Nat.choose (2 * n) 2 : ℝ) = (2 * (n : ℝ) - 1)⁻¹ := by
    have hch2 : Nat.choose (2 * n) 2 = n * (2 * n - 1) := by
      rw [Nat.choose_two_right, show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [Nat.choose_one_right, hch2, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [div_mul_eq_div_div, div_self hnr, one_div]
  rw [show 2 * 1 = 2 by rfl, hch_ratio, div_eq_inv_mul]
  have hpos : (0 : ℝ) ≤ (2 * (n : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by cast_linarith [hn])
  have hlw := levelWeight_two_indicator_le (A : Set (Fin (2 * n) → Bool)) hα
  rw [BitString.levelWeight] at hlw
  exact mul_le_mul_of_nonneg_left hlw hpos

/-- Fourier coefficient of the scaled pushforward density `w ↦ 2^m * |{x ∈ A | M x = w}| / |A|`
equals `f̂_A(M(T)) / α`. -/
private theorem fourierCoeff_parityVec_density {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) (M : PartialMatching n m) (T : Finset (Fin m)) :
    BitString.fourierCoeff
        (fun w : BitString m =>
          (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card)) T =
      BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) (M.edgeVertices T) /
        (𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x) := by
  classical
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcardm : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hcard2n : (Fintype.card (BitString (2 * n)) : ℝ) = (2 ^ (2 * n) : ℝ) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  rw [expect_indicator_finset_eq, BitString.fourierCoeff, BitString.fourierCoeff,
    Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, card_univ, card_univ,
    hcardm, hcard2n]
  have hlhs :
      (∑ w : BitString m,
        (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card) *
          BitString.chi ℝ T w) / (2 ^ m : ℝ) =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
    rw [Finset.sum_div]
    have hsimp (w : BitString m) :
        (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card) *
          BitString.chi ℝ T w / (2 ^ m : ℝ) =
        (A.card : ℝ)⁻¹ * ∑ x ∈ A.filter (fun x => M.parityVec x = w),
          BitString.chi ℝ T (M.parityVec x) := by
      rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
      field_simp
    rw [sum_congr rfl (fun w _ => hsimp w), ← Finset.mul_sum,
      Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
  have hrhs :
      (∑ x : BitString (2 * n),
        (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x *
          BitString.chi ℝ (M.edgeVertices T) x) =
      ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
    rw [← sum_subset (subset_univ A)]
    · exact sum_congr rfl fun x hx => by
        simp only [Set.indicator, Finset.mem_coe, ite_eq_left hx, Pi.one_apply, one_mul,
          chi_parityVec]
    · intro x _ hx
      simp only [Set.indicator, Finset.mem_coe, ite_eq_right hx, zero_mul]
  rw [hlhs, hrhs]
  field_simp

/-- For a fixed nonempty set `A ⊆ BitString (2 * n)` and matching `M : PartialMatching n m`,
the scaled difference `d_M(w) = 2^m (p_M(w) - q_M(w))` has Fourier coefficients
`0` on even `|T|` and `(2 / α) * f̂_A(M(T))` on odd `|T|`. -/
private theorem bhm_single_matching_l1_sq_le {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) (M : PartialMatching n m) :
    ((1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (4 * (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x) ^ 2)⁻¹ *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => Odd #T),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T) ^ 2 := by
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  have hα_pos : 0 < α := by
    rw [show α = (A.card : ℝ) / (2 ^ (2 * n) : ℝ) from expect_indicator_finset_eq A]
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  let f : BitString m → ℝ := fun w =>
    (2 ^ m : ℝ) * (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card)
  let d : BitString m → ℝ := fun w => f w - f (fun r => !w r)
  have hL1_eq : (∑ w : BitString m,
      |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
        ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) =
      𝔼 w : BitString m, |d w| := by
    have hcardm : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by
      simp [Fintype.card_fin, Fintype.card_bool]
    rw [Finset.expect_eq_sum_div_card, card_univ, hcardm, Finset.sum_div]
    refine sum_congr rfl fun w _ => ?_
    have hdw : d w = (2 ^ m : ℝ) *
        (((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card) := by
      dsimp only [d, f]
      ring
    rw [hdw, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
    field_simp
  have hfc_d (T : Finset (Fin m)) :
      BitString.fourierCoeff d T =
        if Odd #T then
          (2 / α) * BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T)
        else 0 := by
    change BitString.fourierCoeff (fun w => f w - f (fun r => !w r)) T = _
    rw [BitString.fourierCoeff_sub, BitString.fourierCoeff_comp_not,
      fourierCoeff_parityVec_density A hA M T]
    by_cases hodd : Odd #T
    · rw [ite_eq_left hodd, Odd.neg_one_pow hodd]
      ring
    · rw [ite_eq_right hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]
      ring
  have hcs : (𝔼 w : BitString m, |d w|) ^ 2 ≤ 𝔼 w : BitString m, d w ^ 2 := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, card_univ]
    have hcardpos : (0 : ℝ) < Fintype.card (BitString m) := by positivity
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcardpos) hcardpos]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitString m)))
      (f := fun w => |d w|)
    simp only [card_univ, sq_abs] at hsq
    nlinarith
  rw [hL1_eq, mul_pow]
  calc (1 / 4 : ℝ) ^ 2 * (𝔼 w : BitString m, |d w|) ^ 2
      ≤ (1 / 4 : ℝ) ^ 2 * (𝔼 w : BitString m, d w ^ 2) := by gcongr
    _ = (1 / 16 : ℝ) * ∑ T : Finset (Fin m), BitString.fourierCoeff d T ^ 2 := by
        rw [BitString.expect_sq_eq_sum_fourierCoeff_sq]
        norm_num
    _ = (4 * α ^ 2)⁻¹ *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => Odd #T),
            BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
              (M.edgeVertices T) ^ 2 := by
        simp_rw [hfc_d, apply_ite (· ^ 2), zero_pow two_ne_zero, mul_pow, div_pow,
          show (2 : ℝ) ^ 2 = 4 by norm_num]
        rw [← sum_filter, ← Finset.mul_sum, ← mul_assoc]
        congr 1
        field_simp
        ring

/-- Averaging `bhm_single_matching_l1_sq_le` over all `M : PartialMatching n m` groups matching
parities by cardinality `k ∈ [1, m]` and yields the weighted `levelWeight (2 * k)` sum. -/
private theorem bhm_avg_l1_sq_le_levelWeight_sum {n m : ℕ} (hmn : m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty) :
    let α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
    (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, ((1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) := by
  classical
  intro α
  have hpart : (Finset.univ.filter fun T : Finset (Fin m) => 1 ≤ #T) =
      (Icc 1 m).biUnion (fun k => Finset.univ.filter fun T : Finset (Fin m) => #T = k) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
    exact ⟨fun h1 => ⟨#T, ⟨h1, (card_le_univ T).trans_eq (Fintype.card_fin m)⟩, rfl⟩,
      fun ⟨_, ⟨h1, _⟩, h⟩ => h ▸ h1⟩
  have hdisj : Set.PairwiseDisjoint (Icc 1 m : Set ℕ)
      (fun k => Finset.univ.filter fun T : Finset (Fin m) => #T = k) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun T h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  calc (Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
        ∑ M : PartialMatching n m, ((1 / 4 : ℝ) * ∑ w : BitString m,
          |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
            ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2
      ≤ (4 * α ^ 2)⁻¹ * ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
          ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
            BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
              (M.edgeVertices T) ^ 2) := by
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine sum_le_sum fun M _ => (bhm_single_matching_l1_sq_le A hA M).trans ?_
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
          fun _ _ _ => sq_nonneg _) (by positivity)
        simp only [mem_filter, mem_univ, true_and] at hT ⊢
        obtain ⟨j, hj⟩ := hT
        omega
    _ = (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
          ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
            BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) := by
        congr 1
        simp_rw [hpart, sum_biUnion hdisj]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [BitString.levelWeight]
        exact avg_partialMatching_sum_edgeVertices_card_eq (mem_Icc.mp hk).2 hmn
          (fun S => BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2)

/-- **Expected `L₁` distinguishing bias bound for `BHM_{n, m}`**
[GavinskyKempeKerenidisRazDeWolf2007]: for `1 ≤ n` with `2 * m ≤ n` and any nonempty
set `A : Finset (BitString (2 * n))` of density `α` with `L = log α⁻¹` satisfying `3 * L ≤ √n`,
the average over `M : PartialMatching n m` of `(1 / 4) * ∑ w, |p_M w - q_M w|` has square at
most `(9 * L ^ 2 + 3) / (4 * n)`. -/
theorem bhm_set_l1_bias_sq_le {n m : ℕ} (hn : 1 ≤ n) (hmn : 2 * m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty)
    (hL : 3 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
        (1 : BitString (2 * n) → ℝ) x)⁻¹ ≤ Real.sqrt n) :
    ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, (1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) / (4 * n) := by
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  have hmn' : m ≤ n := by omega
  have hcardM_pos : (0 : ℝ) < Fintype.card (PartialMatching n m) := by
    exact_mod_cast card_partialMatching_pos hmn'
  let β : PartialMatching n m → ℝ := fun M =>
    (1 / 4 : ℝ) * ∑ w : BitString m,
      |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
        ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|
  have hcsM : ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ * ∑ M, β M) ^ 2 ≤
      (Fintype.card (PartialMatching n m) : ℝ)⁻¹ * ∑ M, β M ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul,
      div_le_div_iff₀ (sq_pos_of_pos hcardM_pos) hcardM_pos]
    have hsq := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (PartialMatching n m))) (f := β)
    simp only [card_univ] at hsq
    nlinarith
  have hratio : (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
      (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((k : ℝ) / (2 * n)) ^ k *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) :=
    mul_le_mul_of_nonneg_left
      (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (choose_div_choose_two_mul_le (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hmn)
        (BitString.levelWeight_nonneg _ _))
      (by positivity)
  exact hcsM.trans ((bhm_avg_l1_sq_le_levelWeight_sum hmn' A hA).trans
    (hratio.trans (bhm_levelWeight_indicator_pow_sum_le hn hmn A hA hL)))

end FourierBounds

end Cslib.Communication
