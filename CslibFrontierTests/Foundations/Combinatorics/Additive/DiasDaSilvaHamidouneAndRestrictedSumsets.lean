/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets
import Mathlib.Tactic.NormNum

assert_not_exists Real

/-!
# Verification tests for `DiasDaSilvaHamidouneAndRestrictedSumsets`

Concrete non-vacuity checks and `assert_not_exists Real` verification for
`CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets`.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.DiasDaSilvaHamidoune

open Cslib.Combinatorics.Additive

/-! ### 1. Concrete `ZMod 101` DSH, binary weighted EH, nested AP, subset sums, and Olson -/

/-- Concrete `ZMod 101` Dias da Silva–Hamidoune AP check (`k = 5, c = 20`: `min 101 76 = 76`). -/
example :
    let A : Finset (ZMod 101) :=
      (Finset.range 20).image fun j => (0 : ZMod 101) + j • (1 : ZMod 101)
    A.card = 20 ∧ (restrictedKSumset 5 A).card = 76 := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  simpa using card_restrictedKSumset_ap_zmod (p := 101) (k := 5) (c := 20)
    (by decide) (by decide) (by decide) (0 : ZMod 101) (1 : ZMod 101) one_ne_zero

/-- Concrete `ZMod 101` nested AP asymmetric Erdős–Heilbronn check (`c₁ = 10, c₂ = 20 → 28`). -/
example :
    let A₁ : Finset (ZMod 101) :=
      (Finset.range 10).image fun j => (0 : ZMod 101) + j • (1 : ZMod 101)
    let A₂ : Finset (ZMod 101) :=
      (Finset.range 20).image fun j => (0 : ZMod 101) + j • (1 : ZMod 101)
    A₁.card = 10 ∧ A₂.card = 20 ∧ (restrictedSumset A₁ A₂).card = 28 := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  simpa using card_restrictedSumset_ap_zmod_of_lt (p := 101) (c₁ := 10) (c₂ := 20)
    (by decide) (by decide) (by decide) (0 : ZMod 101) (1 : ZMod 101) one_ne_zero

/-- Concrete `ZMod 101` binary weighted restricted sumset contrast:
`α = 1, β = 2` (`α + β ≠ 0`) reaches `min 101 (2|A| - 2) = 101` at `|A| = 52`, whereas
`α = 1, β = -1` (`A ˆ- A`, `α + β = 0`) reaches `min 100 (2|A| - 2) = 100`. -/
example (A : Finset (ZMod 101)) (hA : A.card = 52) :
    101 ≤ (weightedRestrictedKSumset ![(1 : ZMod 101), 2] A).card ∧
    100 ≤ (weightedRestrictedKSumset ![(1 : ZMod 101), -1] A).card := by
  have h10 : (1 : ZMod 101) ≠ 0 := by decide
  have h20 : (2 : ZMod 101) ≠ 0 := by decide
  have h12ne : (1 : ZMod 101) ≠ 2 := by decide
  have hm10 : (-1 : ZMod 101) ≠ 0 := by decide
  have h1m1ne : (1 : ZMod 101) ≠ -1 := by decide
  have h12 : (1 : ZMod 101) + 2 ≠ 0 := by decide
  have h1m1 : (1 : ZMod 101) + (-1) = 0 := by decide
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  have h1 := card_binaryWeightedRestrictedSumset_ge_charP (K := ZMod 101) (p := 101)
    (α := (1 : ZMod 101)) (β := (2 : ZMod 101)) h10 h20 h12ne (by omega : 2 ≤ A.card)
  have h2 := card_binaryWeightedRestrictedSumset_ge_charP (K := ZMod 101) (p := 101)
    (α := (1 : ZMod 101)) (β := (-1 : ZMod 101)) h10 hm10 h1m1ne (by omega : 2 ≤ A.card)
  rw [ite_eq_right h12, hA] at h1
  rw [ite_eq_left h1m1, hA] at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Concrete `ZMod 101` subset-sum extremal (`c = 10 → 31`), Olson surjectivity (`|A| = 20`,
`404 ≤ 406`), and zero-sum-free subset (`m = 13`, `182 < 202`). -/
example (A : Finset (ZMod 101)) (hA : A.card = 20) (g : ZMod 101) :
    (∃ B : Finset (ZMod 101), (0 : ZMod 101) ∉ B ∧ B.card = 10 ∧
        (finsetSubsetSums B).card = 31) ∧
    (∃ T : Finset (ZMod 101), T ⊆ A ∧ T.Nonempty ∧ ∑ x ∈ T, x = g) ∧
    (∃ C : Finset (ZMod 101), C.card = 13 ∧
        ∀ T : Finset (ZMod 101), T ⊆ C → T.Nonempty → ∑ x ∈ T, x ≠ 0) := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using exists_finsetSubsetSums_card_eq_zmod (p := 101) (c := 10) (by decide)
  · exact olson_forall_exists_nonempty_subset_sum_eq (by rw [hA]; norm_num) g
  · exact exists_zero_sum_free_subset_zmod (p := 101) (m := 13) (by decide)

/-! ### 2. Snevily pincer (`ZMod 97` vs. `ZMod 98`) & Dyson–Vandermonde (`k = 3`) -/

/-- Odd-prime cyclic Snevily on `ZMod 97` contrasted with Hall–Paige impossibility on `ZMod 98`,
plus exact `k = 3` Dyson–Vandermonde coefficient `-6`. -/
example (A B : Finset (ZMod 97)) (hcard : A.card = B.card) :
    (∃ e : A ≃ B, Function.Injective fun a : A => a.val + (e a).val) ∧
    (¬ ∃ e : ZMod (2 * 49) ≃ ZMod (2 * 49),
        Function.Injective fun x : ZMod (2 * 49) => x + e x) ∧
    (vandermondeMvPoly ℤ 3 ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) = -6 := by
  have : Fact (Nat.Prime 97) := ⟨by decide⟩
  refine ⟨snevily_zmod_odd_prime (by decide) A B hcard, not_snevily_zmod_even (by decide), ?_⟩
  have h := dyson_vandermonde_sq_coeff 3
  rw [h]
  decide

/-! ### 3. Three-tier `ZMod n` composite dichotomies contrasted at `n = 4, 5, 6, 9, 15` -/

example :
    (¬ ∀ A B : Finset (ZMod 4), A.Nonempty → B.Nonempty → A.card ≠ B.card →
        min 4 (A.card + B.card - 2) ≤ (restrictedSumset A B).card) ∧
    (∀ A B : Finset (ZMod 5), A.Nonempty → B.Nonempty → A.card ≠ B.card →
        min 5 (A.card + B.card - 2) ≤ (restrictedSumset A B).card) ∧
    (∀ (k : ℕ) (A : Finset (ZMod 4)), 1 ≤ k → k ≤ A.card →
        min 4 (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card) ∧
    (¬ ∀ (k : ℕ) (A : Finset (ZMod 6)), 1 ≤ k → k ≤ A.card →
        min 6 (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card) ∧
    (¬ ∀ (k : ℕ) (A : Finset (ZMod 9)), 1 ≤ k → k ≤ A.card →
        min 9 (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card) ∧
    (∀ A : Finset (ZMod 9), 2 ≤ A.card →
        min 9 (2 * A.card - 3) ≤ (restrictedSumset A A).card) ∧
    (¬ ∀ A : Finset (ZMod 15), 2 ≤ A.card →
        min 15 (2 * A.card - 3) ≤ (restrictedSumset A A).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [asymErdosHeilbronn_zmod_iff_prime (by decide)]; decide
  · rw [asymErdosHeilbronn_zmod_iff_prime (by decide)]; decide
  · rw [diasDaSilvaHamidoune_zmod_iff (by decide)]; right; rfl
  · rw [diasDaSilvaHamidoune_zmod_iff (by decide)]; decide
  · rw [diasDaSilvaHamidoune_zmod_iff (by decide)]; decide
  · rw [erdosHeilbronn_self_zmod_iff (by decide)]; right; right; rfl
  · rw [erdosHeilbronn_self_zmod_iff (by decide)]; decide

end CslibFrontierTests.Foundations.Combinatorics.Additive.DiasDaSilvaHamidoune
