/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and non-vacuity / boundary witnesses for probabilistic polynomial sparsity lower bounds

Checks concrete non-vacuity and boundary witnesses for all main results in
`CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds`:
1. All-ring Boolean Schwartz–Zippel over a non-domain ring with zero divisors (`ZMod 6`, where
   `2 * 3 = 0`): a concrete degree-`1` function on `3` bits attains the exact `2 ^ (3 - 1) = 4`
   minimum support size.
2. Exact deterministic `AND_m` monomial witness (`sparsity = 1`, `degree = m`, `error = 0`) and
   non-vacuous application of `andBool_sparsity_degree_error_tradeoff` & `andBool_degree_error_lb`
   over `ZMod 6` (arbitrary basis `{1, 4}` with zero-divisor gap `4 - 1 = 3`).
3. Non-vacuous boundary witness for `not_exists_probPoly_disjBool` and
   `not_exists_probPoly_compBool` over `ZMod 4` with nilpotent true-value `b = 2` (`2 ^ 2 = 0`).
4. Concrete instantiation of Theorem 7 (`exists_probPoly_compBool_pmOne` over `ℚ` and `ZMod 3`)
   and its integer obstruction (`compBool_two_int_pmOne_error_ge_quarter` over `ℤ`).
5. Concrete instantiation of `majority_probPoly_sparsity_exp_lb` over `ZMod 2` (`n = 255`) and
   `ZMod 3` (`n = 1023`).
-/

namespace CslibFrontierTests.ProbabilisticPolySparsityLowerBounds

open Cslib Cslib.BitString Cslib.Circuits.Boolean.ProbabilisticPoly Finset MvPolynomial

/-- Non-domain witness (`ZMod 6`, zero divisor `3`): the degree-`1` function `x ↦ 3 * x 0` on `3`
bits is nonzero on `4 = 2 ^ (3 - 1)` inputs, matching `card_ne_zero_ge_of_mem_lowDegree` tightly. -/
example :
    2 ^ (Fintype.card (Fin 3) - 1) ≤
      #(univ.filter fun x : BitString 3 => (3 : ZMod 6) * bitVal (ZMod 6) (x 0) ≠ 0) := by
  have hmem : (fun x : BitString 3 => (3 : ZMod 6) * bitVal (ZMod 6) (x 0)) ∈
      lowDegree (ZMod 6) (Fin 3) 1 :=
    Submodule.smul_mem _ (3 : ZMod 6) (bitVal_mem_lowDegree 0)
  have h := card_ne_zero_ge_of_mem_lowDegree hmem ⟨fun _ => true, by decide⟩
  convert h

/-- Exact 1-monomial deterministic witness for `AND_3` over `{0, 1}` in `ZMod 6`:
`p = X 0 * X 1 * X 2` has sparsity `1`, total degree `3`, and error `0`. -/
example :
    let exactAnd3Poly : ProbPoly (ZMod 6) (Fin 3) :=
      ProbPoly.uniform Unit fun _ => X 0 * X 1 * X 2
    exactAnd3Poly.SparsityLe 1 ∧
    exactAnd3Poly.DegreeLe 3 ∧
    exactAnd3Poly.ComputesWithError 0 1 (andBool 3) 0 := by
  intro exactAnd3Poly
  have hmono : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 6)) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun x => ?_⟩
  · change (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 6)).support.card ≤ 1
    rw [hmono]
    exact Finset.card_le_one.2 fun a ha b hb => by
      have ha' := MvPolynomial.support_monomial_subset ha
      have hb' := MvPolynomial.support_monomial_subset hb
      simp only [Finset.mem_singleton] at ha' hb'
      exact ha'.trans hb'.symm
  · change (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 6)).totalDegree ≤ 3
    have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) (ZMod 6)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le _ (1 : ZMod 6)).trans_eq
        (by rw [Finsupp.sum_single_index rfl]; rfl)
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX 0) (hX 1)))
        (hX 2))
  · have heval :
        MvPolynomial.eval (encodeBits (0 : ZMod 6) 1 x) (X 0 * X 1 * X 2) =
          encodeBit (0 : ZMod 6) 1 (andBool 3 x) := by
      simp only [map_mul, MvPolynomial.eval_X, encodeBits, encodeBit_zero_one, andBool]
      have hall : (∀ i : Fin 3, x i = true) ↔ (x 0 = true ∧ x 1 = true ∧ x 2 = true) := by
        constructor
        · intro h; exact ⟨h 0, h 1, h 2⟩
        · rintro ⟨h0', h1', h2'⟩ i; fin_cases i <;> assumption
      have hdec : decide (∀ i : Fin 3, x i = true) =
          decide (x 0 = true ∧ x 1 = true ∧ x 2 = true) := decide_eq_decide.2 hall
      rw [hdec]
      have hbool : ∀ a b c : Bool,
          bitVal (ZMod 6) a * bitVal (ZMod 6) b * bitVal (ZMod 6) c =
            bitVal (ZMod 6) (decide (a = true ∧ b = true ∧ c = true)) := by decide
      exact hbool (x 0) (x 1) (x 2)
    have hzero : exactAnd3Poly.errorProb 0 1 (andBool 3) x = 0 := by
      simp only [ProbPoly.errorProb, exactAnd3Poly, ProbPoly.uniform]
      exact Finset.sum_eq_zero fun _ _ => ite_eq_left heval
    exact hzero.le

/-- Non-vacuous check of `andBool_degree_error_lb` over a non-domain ring `ZMod 6` with non-standard
zero-divisor basis `{a, b} = {1, 4}` (`4 - 1 = 3` is a zero divisor): any degree-`≤ 1` probabilistic
polynomial for `andBool 3` has error `≥ 1 / 5`. -/
example {ε : ℝ} (P : ProbPoly (ZMod 6) (Fin 3))
    (hD : P.DegreeLe 1)
    (herr : P.ComputesWithError (1 : ZMod 6) 4 (andBool 3) ε) :
    1 / 5 ≤ ε := by
  have h := andBool_degree_error_lb (show (1 : ZMod 6) ≠ 4 by decide) P hD herr (by decide)
  norm_num at h
  linarith

/-- Concrete non-vacuity check of Theorem 3 / 16 (`not_exists_probPoly_andBool`) over `ZMod 6` with
basis `{1, 4}`. -/
example :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ {S D : ℕ} {ε : ℝ} (P : ProbPoly (ZMod 6) (Fin m)),
        (S : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℝ) / c) →
        (D : ℝ) ≤ (m : ℝ) / c →
        ε ≤ (2 : ℝ) ^ (-(1 * (m : ℝ) / c)) →
        P.SparsityLe S →
        P.DegreeLe D →
        ¬ P.ComputesWithError (1 : ZMod 6) 4 (andBool m) ε :=
  not_exists_probPoly_andBool (show (1 : ZMod 6) ≠ 4 by decide) (by norm_num) (by norm_num)

/-- Concrete non-vacuity check of Theorem 4 (`not_exists_probPoly_disjBool`) and Theorem 5
(`not_exists_probPoly_compBool`) over `ZMod 4` with nilpotent true-value `b = 2` (`2 ^ 2 = 0`). -/
example :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {S : ℕ} {ε : ℝ} (P : ProbPoly (ZMod 4) (Fin n ⊕ Fin n)),
        (S : ℝ) ≤ (c + 1) * (2 : ℝ) ^ (1 * (n : ℝ) / c) →
        ε ≤ (c + 1) / (2 : ℝ) ^ (1 * (n : ℝ) / c) →
        P.SparsityLe S →
        ¬ P.ComputesWithError (0 : ZMod 4) 2 (disjBool n) ε :=
  not_exists_probPoly_disjBool (show (2 : ZMod 4) ≠ 0 by decide) (fun c => c + 1)
    (by norm_num) (by norm_num)

example :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {S : ℕ} {ε : ℝ} (P : ProbPoly (ZMod 4) (Fin n ⊕ Fin n)),
        (S : ℝ) ≤ (c + 1) * (2 : ℝ) ^ (1 * (n : ℝ) / c) →
        ε ≤ (c + 1) / (2 : ℝ) ^ (1 * (n : ℝ) / c) →
        P.SparsityLe S →
        ¬ P.ComputesWithError (0 : ZMod 4) 2 (compBool n) ε :=
  not_exists_probPoly_compBool (show (2 : ZMod 4) ≠ 0 by decide) (fun c => c + 1)
    (by norm_num) (by norm_num)

/-- Concrete non-vacuity check of Theorem 7 (`exists_probPoly_compBool_pmOne`) over `ℚ` and
`ZMod 3`, yielding sparsity `≤ 8` and error `≤ 1 / 8` for `compBool 5`. -/
example :
    ∃ P : ProbPoly ℚ (Fin 5 ⊕ Fin 5),
      P.SparsityLe 8 ∧ P.ComputesWithError (-1) 1 (compBool 5) (1 / 8) := by
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.2 (by norm_num)
  have h := exists_probPoly_compBool_pmOne h2 5 3
  norm_num at h
  exact h

example :
    ∃ P : ProbPoly (ZMod 3) (Fin 5 ⊕ Fin 5),
      P.SparsityLe 8 ∧ P.ComputesWithError (-1) 1 (compBool 5) (1 / 8) := by
  have h2 : IsUnit (2 : ZMod 3) := isUnit_iff_ne_zero.2 (by decide)
  have h := exists_probPoly_compBool_pmOne h2 5 3
  norm_num at h
  exact h

/-- Concrete check of the integer obstruction `compBool_two_int_pmOne_error_ge_quarter`. -/
example (P : ProbPoly ℤ (Fin 2 ⊕ Fin 2)) :
    ¬ P.ComputesWithError (-1) 1 (compBool 2) (1 / 5) := fun h => by
  have hge := compBool_two_int_pmOne_error_ge_quarter P h
  linarith

/-- Concrete non-vacuity check of `majority_probPoly_sparsity_exp_lb` over `ZMod 2` (`n = 255`
gives `Nat.sqrt 256 / 8 - 1 = 1`, hence `2 ≤ 8 * S`) and over `ZMod 3` (`n = 1023` gives
`Nat.sqrt 1024 / 8 - 1 = 3`, `(3 / 2) = 1`, hence `2 ≤ 8 * S`). -/
example {S : ℕ} (P : ProbPoly (ZMod 2) (Fin 255)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority 255) (1 / 4)) :
    2 ≤ 8 * S := by
  have h := majority_probPoly_sparsity_exp_lb (p := 2) (by decide) (le_refl _) P hS herr
  have hsq : Nat.sqrt (255 + 1) = 16 := by
    rw [show 255 + 1 = 16 * 16 by norm_num, Nat.sqrt_eq]
  rw [hsq] at h
  norm_num at h
  exact h

example {S : ℕ} (P : ProbPoly (ZMod 3) (Fin 1023)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority 1023) (1 / 4)) :
    2 ≤ 8 * S := by
  have h := majority_probPoly_sparsity_exp_lb (p := 3) (by decide) (le_refl _) P hS herr
  have hsq : Nat.sqrt (1023 + 1) = 32 := by
    rw [show 1023 + 1 = 32 * 32 by norm_num, Nat.sqrt_eq]
  rw [hsq] at h
  norm_num at h
  exact h

/-- Super-constant lower bound witness (`n = 4095`, `ZMod 2`): `128 ≤ 8 * S`, i.e., `16 ≤ S`. -/
example {S : ℕ} (P : ProbPoly (ZMod 2) (Fin 4095)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority 4095) (1 / 4)) :
    16 ≤ S := by
  have h := majority_probPoly_sparsity_exp_lb (p := 2) (by decide) (le_refl _) P hS herr
  have hsq : Nat.sqrt (4095 + 1) = 64 := by
    rw [show 4095 + 1 = 64 * 64 by norm_num, Nat.sqrt_eq]
  rw [hsq] at h
  norm_num at h
  omega

end CslibFrontierTests.ProbabilisticPolySparsityLowerBounds
