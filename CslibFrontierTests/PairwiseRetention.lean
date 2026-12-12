/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Retention
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for pairwise independent hash retention and hitting bounds

Checks polynomial hash retention over `𝔽₅` (including direct seed counting) and Goldreich's
pairwise-independent generator hitting bounds on an affine family over `𝔽₂`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PairwiseRetention

open Cslib Cslib.Probability Finset
open scoped BigOperators

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem hp :
    IsPairwiseIndependentHash (polynomialHash : (Fin 2 → ZMod 5) → ZMod 5 → ZMod 5) :=
  (isKWiseIndependentHash_polynomialHash 2).isPairwiseIndependentHash le_rfl

example (x : ZMod 5) :
    dens {c : Fin 2 → ZMod 5 | polynomialHash c x ∈ ({0, 1} : Finset _)} = 2 / 5 := by
  rw [hp.dens_filter_apply_mem, show #({0, 1} : Finset (ZMod 5)) = 2 by decide]
  norm_num [ZMod.card]

example : #{c : Fin 2 → ZMod 5 | polynomialHash c 3 ∈ ({0, 1} : Finset _)} = 10 := by decide

example : dens {c : Fin 2 → ZMod 5 |
    polynomialHash c 0 ∈ ({0, 1} : Finset _) ∧ polynomialHash c 1 ∈ ({0, 1} : Finset _)} =
      4 / 25 := by
  rw [hp.dens_filter_apply_mem_and_apply_mem (by decide),
    show #({0, 1} : Finset (ZMod 5)) = 2 by decide]
  norm_num [ZMod.card]

example : 𝔼 c : Fin 2 → ZMod 5,
    (#{x ∈ (univ : Finset (ZMod 5)) | polynomialHash c x ∈ ({0, 1} : Finset _)} : ℚ) = 2 := by
  rw [hp.expect_card_filter_apply_mem, show #({0, 1} : Finset (ZMod 5)) = 2 by decide]
  norm_num [ZMod.card]

-- Goldreich Exercise 7.23 shape and concrete affine family on `𝔽₂`.
example {n : ℕ} (G : (Fin (2 * n) → Bool) → Fin n → Fin n → Bool)
    (hG : IsPairwiseIndependentHash G) (T : Finset (Fin n → Bool)) :
    min (n * dens T) 1 / 2 ≤ dens {s | ∃ j, G s j ∈ T} ∧
      (2 * n * dens T ≤ 1 → 3 / 4 * (n * dens T) ≤ dens {s | ∃ j, G s j ∈ T}) := by
  have h1 := hG.min_mul_div_two_le_dens_filter_exists_apply_mem univ T
  have h2 := fun hT => hG.three_quarters_mul_le_dens_filter_exists_apply_mem (S := univ) (B := T) hT
  simp only [card_univ, Fintype.card_fin, mem_univ, true_and] at h1 h2
  exact ⟨h1, h2⟩

example : (1 / 2 : ℚ≥0) ≤
    dens {p | ∃ x ∈ (univ : Finset (Fin 1 → ZMod 2)),
      affineHash (F := ZMod 2) (m := Fin 1) (n := Fin 1) p x ∈
        ({0} : Finset (Fin 1 → ZMod 2))} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key := (isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin 1)
    (n := Fin 1)).min_mul_div_two_le_dens_filter_exists_apply_mem univ {0}
  have hS : #(univ : Finset (Fin 1 → ZMod 2)) = 2 := by
    rw [card_univ, Fintype.card_pi, prod_const, ZMod.card, card_univ, Fintype.card_fin]; rfl
  have hT : dens ({0} : Finset (Fin 1 → ZMod 2)) = 1 / 2 := by
    rw [dens_singleton, Fintype.card_pi, prod_const, ZMod.card, card_univ, Fintype.card_fin]
    norm_num
  rw [hS, hT] at key
  norm_num at key ⊢
  exact key

end CslibFrontierTests.PairwiseRetention
