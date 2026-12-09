/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Foundations.Combinatorics.Additive.LaceyMcClainCorners
-- upstream: local-only (tests)

/-!
# Tests for `LaceyMcClainCorners`

Concrete closed witnesses exercising Mathlib's `IsCornerFree` (both positive diagonals and negative
L-shaped triples), the all-prime explicit corners threshold and pure-`ℕ` threshold (at both `p = 2`
and odd prime `p = 3`), the strictly sub-`p^(2n)` nontriviality regime for the explicit exponent-`1`
cardinality bound, the all-`k ≥ 4` sign-quadrant box-norm sub-rectangle increment, the finite-set
Bhattacharyya inequality, and `#print axioms` guards on every public theorem.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.LaceyMcClainCorners

open Cslib.Combinatorics.Additive Finset Real

/-! ### 1. Positive and negative witnesses for `IsCornerFree` on `(Fin n → ZMod p)²` -/

/-- The diagonal `{(x, x) | x ∈ 𝔽_pⁿ}` in `(Fin n → ZMod p)²`. -/
def diagCornerFreeMod (p n : ℕ) [NeZero p] :
    Finset ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
  (univ : Finset (Fin n → ZMod p)).image fun x => (x, x)

/-- Every diagonal `diagCornerFreeMod p n` is corner-free. -/
theorem isCornerFree_diagCornerFreeMod (p n : ℕ) [NeZero p] :
    IsCornerFree (diagCornerFreeMod p n : Set ((Fin n → ZMod p) × (Fin n → ZMod p))) := by
  intro x₁ y₁ x₂ y₂ h
  have h1 := h.fst_fst_mem
  have h2 := h.snd_fst_mem
  simp only [diagCornerFreeMod, mem_coe, mem_image, mem_univ, true_and, Prod.mk.injEq] at h1 h2
  obtain ⟨u, rfl, rfl⟩ := h1
  obtain ⟨v, rfl, hvu⟩ := h2
  exact hvu.symm

/-- The L-shaped triple `{(0, 0), (1, 0), (0, 1)}` in `ZMod 2 × ZMod 2` is not corner-free. -/
example : ¬ IsCornerFree
    (({((0 : ZMod 2), (0 : ZMod 2)), (1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) :
      Set (ZMod 2 × ZMod 2)) := by
  intro hcf
  have h01 : (0 : ZMod 2) = 1 :=
    hcf (x₁ := 0) (y₁ := 0) (x₂ := 1) (y₂ := 1)
      ⟨mem_coe.mpr (by decide), mem_coe.mpr (by decide), mem_coe.mpr (by decide), by decide⟩
  exact absurd h01 (by decide)

/-! ### 2. Concrete witnesses for `logb_lt_laceyMcClain_of_isCornerFree` and pure-`ℕ` threshold -/

/-- Concrete `p = 2, n = 2` diagonal witness (`α₀ = 1 / 4`) for
`logb_lt_laceyMcClain_of_isCornerFree`. -/
example :
    Real.logb 2 (2 : ℕ) < (2 : ℝ) ^ 21 * (1 / 4 : ℝ)⁻¹ * Real.logb 2 (1 / (1 / 4 : ℝ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : ((diagCornerFreeMod 2 2).card : ℝ) = 4 := by
    dsimp only [diagCornerFreeMod]
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  exact logb_lt_laceyMcClain_of_isCornerFree 2 (n := 2) (by decide) (by norm_num) (by norm_num)
    (isCornerFree_diagCornerFreeMod 2 2) (by rw [hcard]; norm_num)

/-- Concrete odd-prime `p = 3, n = 1` diagonal witness (`α₀ = 1 / 3`) for
`logb_lt_laceyMcClain_of_isCornerFree`. -/
example :
    Real.logb 2 (1 : ℕ) < (2 : ℝ) ^ 21 * (1 / 3 : ℝ)⁻¹ * Real.logb 2 (1 / (1 / 3 : ℝ)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : ((diagCornerFreeMod 3 1).card : ℝ) = 3 := by
    dsimp only [diagCornerFreeMod]
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  exact logb_lt_laceyMcClain_of_isCornerFree 3 (n := 1) le_rfl (by norm_num) (by norm_num)
    (isCornerFree_diagCornerFreeMod 3 1) (by rw [hcard]; norm_num)

/-- Concrete pure-`ℕ` witness (`p = 2, n = 2, q = 4`) for
`lt_two_pow_laceyMcClain_of_isCornerFree`. -/
example : 2 < 2 ^ (2 ^ 21 * 4 * Nat.clog 2 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : (diagCornerFreeMod 2 2).card = 4 := by
    dsimp only [diagCornerFreeMod]
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    decide
  exact lt_two_pow_laceyMcClain_of_isCornerFree 2 (n := 2) (q := 4) (by decide)
    (isCornerFree_diagCornerFreeMod 2 2) (by rw [hcard]; decide)

/-- Concrete odd-prime pure-`ℕ` witness (`p = 3, n = 1, q = 3`) for
`lt_two_pow_laceyMcClain_of_isCornerFree`. -/
example : 1 < 2 ^ (2 ^ 21 * 3 * Nat.clog 2 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : (diagCornerFreeMod 3 1).card = 3 := by
    dsimp only [diagCornerFreeMod]
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    decide
  exact lt_two_pow_laceyMcClain_of_isCornerFree 3 (n := 1) (q := 3) (by decide)
    (isCornerFree_diagCornerFreeMod 3 1) (by rw [hcard]; decide)

/-! ### 3. Strictly sub-`p^(2n)` nontriviality regime for `card_le_laceyMcClain_of_isCornerFree` -/

/-- For every prime `p` and `n = 2 ^ (2 ^ 27)`, the exponent-`1` bound is strictly smaller than
`p ^ (2 * n)` (`2 ^ 22 * 27 / 2 ^ 27 = 27 / 32 < 1`). -/
example (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k = 2 ^ 27)
    {A : Finset ((Fin (2 ^ k) → ZMod p) × (Fin (2 ^ k) → ZMod p))}
    (hcf : IsCornerFree (A : Set ((Fin (2 ^ k) → ZMod p) × (Fin (2 ^ k) → ZMod p)))) :
    (A.card : ℝ) < (p : ℝ) ^ (2 * 2 ^ k) := by
  have hp : p.Prime := Fact.out
  have hk2 : 2 ≤ k := by rw [hk]; exact Nat.le_self_pow (by decide : 27 ≠ 0) 2
  have hn : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have hbd := card_le_laceyMcClain_of_isCornerFree p hn hcf
  have hL1 : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ 27 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, hk, Nat.cast_pow, Nat.cast_ofNat]
  have hL2 : Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) = 27 := by
    rw [hL1, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
  have hfac_lt : (2 : ℝ) ^ 22 *
      (Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) / Real.logb 2 ((2 ^ k : ℕ) : ℝ)) < 1 := by
    rw [hL2, hL1]; norm_num
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (2 * 2 ^ k) := pow_pos (Nat.cast_pos.mpr hp.pos) _
  have hstrict : (2 : ℝ) ^ 22 * (p : ℝ) ^ (2 * 2 ^ k) *
      (Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) / Real.logb 2 ((2 ^ k : ℕ) : ℝ)) <
      (p : ℝ) ^ (2 * 2 ^ k) := by
    have hmul := mul_lt_mul_of_pos_right hfac_lt hp_pos
    linarith
  exact lt_of_le_of_lt hbd hstrict

/-! ### 4. Concrete witness for `exists_subrect_density_increment` -/

/-- The `2 × 2` identity matrix `A = {(0, 0), (1, 1)} ⊆ (Fin 2)²` has density `1 / 2` and
normalized box norm `1 / 16 = 1 * (1 / 2) ^ 4`, exercising `exists_subrect_density_increment`
at `k = 4, c₀ = 1`. -/
example :
    let A : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    ∃ (B₁' B₂' : Finset (Fin 2)), B₁'.Nonempty ∧ B₂'.Nonempty ∧
      (1 / 2 : ℝ) + (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (4 - 3) <
        ((A.filter fun p => p.1 ∈ B₁' ∧ p.2 ∈ B₂').card : ℝ) /
          ((B₁'.card : ℝ) * (B₂'.card : ℝ)) := by
  dsimp only
  let B : Finset (Fin 2) := univ
  let A : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  have hcardA : (A.card : ℝ) = 2 := by exact_mod_cast (by decide : A.card = 2)
  have hcardB : (B.card : ℝ) = 2 := by exact_mod_cast (by decide : B.card = 2)
  have hα : (A.card : ℝ) / ((B.card : ℝ) * (B.card : ℝ)) = 1 / 2 := by
    rw [hcardA, hcardB]; norm_num
  have hbox : (1 : ℝ) * ((A.card : ℝ) / ((B.card : ℝ) * (B.card : ℝ))) ^ 4 ≤
      (∑ x ∈ B, ∑ x' ∈ B, ∑ y ∈ B, ∑ y' ∈ B,
        ((if (x, y) ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / ((B.card : ℝ) * (B.card : ℝ))) *
        ((if (x, y') ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / ((B.card : ℝ) * (B.card : ℝ))) *
        ((if (x', y) ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / ((B.card : ℝ) * (B.card : ℝ))) *
        ((if (x', y') ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / ((B.card : ℝ) * (B.card : ℝ)))) /
      ((B.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2) := by
    rw [hα, hcardB]
    simp only [B, A, Fin.sum_univ_two, mem_insert, mem_singleton, Prod.mk.injEq]
    norm_num
  obtain ⟨B₁', B₂', _, _, h1, h2, hdens, _⟩ :=
    exists_subrect_density_increment (B₁ := B) (B₂ := B) univ_nonempty univ_nonempty
      (A := A) (subset_univ _) (by decide) (k := 4) le_rfl (c₀ := 1) zero_lt_one le_rfl hbox
  rw [hα] at hdens
  exact ⟨B₁', B₂', h1, h2, hdens⟩

/-! ### 5. Concrete non-uniform witness for `avg_le_one_sub_sq_div_eight_of_l1_sq` -/

/-- On a 2-point set with values `(7 / 5, 1 / 5)` (mean square `1`, mean `L¹` deviation `24 / 25`),
`avg_le_one_sub_sq_div_eight_of_l1_sq` yields `4 / 5 ≤ 1 - (24 / 25)² / 8`. -/
example : (4 / 5 : ℝ) ≤ 1 - (24 / 25 : ℝ) ^ 2 / 8 := by
  let a : Bool → ℝ := fun b => if b then (7 / 5 : ℝ) else (1 / 5 : ℝ)
  have hcard : ((univ : Finset Bool).card : ℝ) = 2 := by
    simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat]
  have h := avg_le_one_sub_sq_div_eight_of_l1_sq (S := (univ : Finset Bool))
    univ_nonempty a (fun b _ => by cases b <;> dsimp only [a] <;> norm_num)
    (by rw [hcard, Fintype.sum_bool]; dsimp only [a]; norm_num)
    (by norm_num : (0 : ℝ) ≤ 24 / 25)
    (by rw [hcard, Fintype.sum_bool]; dsimp only [a]; norm_num)
  rw [hcard, Fintype.sum_bool] at h
  dsimp only [a] at h
  norm_num at h ⊢

/-! ### 6. Standard-axiom guards on every public theorem -/

/-- info: 'Cslib.Combinatorics.Additive.exists_subrect_density_increment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.exists_subrect_density_increment

/-- info: 'Cslib.Combinatorics.Additive.avg_le_one_sub_sq_div_eight_of_l1_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.avg_le_one_sub_sq_div_eight_of_l1_sq

/-- info: 'Cslib.Combinatorics.Additive.logb_lt_laceyMcClain_of_isCornerFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.logb_lt_laceyMcClain_of_isCornerFree

/-- info: 'Cslib.Combinatorics.Additive.lt_two_pow_laceyMcClain_of_isCornerFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.lt_two_pow_laceyMcClain_of_isCornerFree

/-- info: 'Cslib.Combinatorics.Additive.card_le_laceyMcClain_of_isCornerFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.card_le_laceyMcClain_of_isCornerFree

end CslibFrontierTests.Foundations.Combinatorics.Additive.LaceyMcClainCorners
