/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs

/-!
# Tests for `DetPermLowerBound`

Concrete witnesses exercising sharp `n = 1` and `n = 2` non-commutative arithmetic formulas for
`noncommPermanent` and `cayleyDeterminant` (over `ℚ` and `ZMod 2`), free-constants formula-to-ABP
compilation (`Formula.exists_labelledBP_of_leafSize`), and refined `palindrome`/`doubled` lower
bounds.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.BranchingPrograms FreeAlgebra

/-- Concrete `n = 1` sharpness: the single-variable formula `.input 0` computes
`noncommPermanent ℚ 1` and meets `2 ^ 1 = F.leafSize + 1 = F.size + 2`. -/
theorem test_perm1_formula_sharp :
    let F : Formula (arithSignature ℚ) (1 * 1) := .input 0
    F.noncommPolynomial = noncommPermanent ℚ 1 ∧
      F.leafSize = 1 ∧ F.size = 0 ∧ 2 ^ 1 ≤ F.leafSize + 1 := by
  intro F
  have hpoly : F.noncommPolynomial = noncommPermanent ℚ 1 := by
    rw [Formula.noncommPolynomial_input, noncommPermanent]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
    rw [huniv, Finset.sum_singleton]
    simp [FreeMonoid.ofFn, permWord, finProdFinEquiv]
  exact ⟨hpoly, rfl, rfl,
    F.two_pow_le_leafSize_add_one_of_weaklyEquivalent (hpoly ▸ WeaklyEquivalent.refl _)⟩

/-- Concrete `n = 2` formula `(x₀ * x₃) + (x₁ * x₂)` computing `noncommPermanent ℚ 2`, paired with
free-constants compilation to a general ABP of size `4 ≤ s ≤ 5`. -/
theorem test_perm2_formula_and_compilation :
    ∃ (F : Formula (arithSignature ℚ) (2 * 2)) (s : ℕ)
      (P : LabelledBP (NoncommAffineForm ℚ (Fin (2 * 2))) s),
      F.noncommPolynomial = noncommPermanent ℚ 2 ∧
      P.value NoncommAffineForm.value = noncommPermanent ℚ 2 ∧
      4 ≤ s ∧ s ≤ 5 := by
  let F : Formula (arithSignature ℚ) (2 * 2) :=
    .gate₂ .add rfl
      (.gate₂ .mul rfl (.input 0) (.input 3))
      (.gate₂ .mul rfl (.input 1) (.input 2))
  have hF : F.noncommPolynomial = noncommPermanent ℚ 2 := by
    have hL : F.noncommPolynomial = ι ℚ 0 * ι ℚ 3 + ι ℚ 1 * ι ℚ 2 := by
      simp [F, Formula.gate₂]
    have hR : noncommPermanent ℚ 2 = ι ℚ 0 * ι ℚ 3 + ι ℚ 1 * ι ℚ 2 := by
      rw [noncommPermanent]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp [FreeMonoid.ofFn, permWord, List.ofFn_succ, finProdFinEquiv]
    rw [hL, hR]
  have hleaf : F.leafSize = 4 := by decide
  obtain ⟨s, P, hP, _, hle⟩ := F.exists_labelledBP_of_leafSize
  rw [hF] at hP
  have hlb := LabelledBP.two_pow_le_of_weaklyEquivalent P (hP ▸ WeaklyEquivalent.refl _)
  exact ⟨F, s, P, hF, hP, hlb, by omega⟩

/-- Concrete `n = 2` lower bound for `cayleyDeterminant` over `ZMod 2`: `2 ^ 2 ≤ F.leafSize + 1`
and `2 ^ 2 ≤ F.size + 2`. -/
theorem test_det2_char2_formula (F : Formula (arithSignature (ZMod 2)) (2 * 2))
    (hF : F.noncommPolynomial = cayleyDeterminant (ZMod 2) 2) :
    4 ≤ F.leafSize + 1 ∧ 4 ≤ F.size + 2 :=
  ⟨F.two_pow_le_leafSize_add_one_of_weaklyEquivalent
      (hF ▸ weaklyEquivalent_cayleyDeterminant_noncommPermanent),
   F.two_pow_le_size_add_two_of_weaklyEquivalent
      (hF ▸ weaklyEquivalent_cayleyDeterminant_noncommPermanent)⟩

/-- Concrete non-trivial `palindrome` and `doubled` general-ABP and formula lower bounds at
`n = 2, m = 2`: `s ≥ 6`, `leafSize ≥ 5`, `size ≥ 4`. -/
theorem test_palindrome_doubled_concrete
    {s : ℕ} (P : LabelledBP (NoncommAffineForm ℚ (Fin 2)) s)
    (hP : P.value NoncommAffineForm.value = palindrome ℚ (Fin 2) 2)
    (F : Formula (arithSignature ℚ) 2)
    (hF : F.noncommPolynomial = doubled ℚ (Fin 2) 2) :
    6 ≤ s ∧ 5 ≤ F.leafSize ∧ 4 ≤ F.size :=
  ⟨by simpa using LabelledBP.pow_add_two_le_of_value_eq_palindrome (by decide) P hP,
    F.pow_add_one_le_leafSize_doubled (by decide) (by decide) hF,
    F.pow_le_size_doubled hF⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound
