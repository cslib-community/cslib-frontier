/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.SchwartzZippel
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the all-ring Boolean Schwartz–Zippel lemma

Checks concrete non-vacuous and tight witnesses of
`Cslib.BitString.card_ne_zero_ge_of_mem_lowDegree` over non-domain commutative rings with zero
divisors and nilpotents (`ZMod 6`, `ZMod 4`), including the `d ≥ n` boundary.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.SchwartzZippel

open Cslib Cslib.BitString Finset

/-- Non-domain witness (`ZMod 6`, zero divisor `3`): the degree-`1` function `x ↦ 3 * x 0` on `3`
bits satisfies `card_ne_zero_ge_of_mem_lowDegree` and attains the exact minimum support size
`2 ^ (3 - 1) = 4`. -/
example :
    2 ^ (Fintype.card (Fin 3) - 1) ≤
        #(univ.filter fun x : BitString 3 => (3 : ZMod 6) * bitVal (ZMod 6) (x 0) ≠ 0) ∧
      #(univ.filter fun x : BitString 3 => (3 : ZMod 6) * bitVal (ZMod 6) (x 0) ≠ 0) = 4 := by
  have hmem : (fun x : BitString 3 => (3 : ZMod 6) * bitVal (ZMod 6) (x 0)) ∈
      lowDegree (ZMod 6) (Fin 3) 1 :=
    Submodule.smul_mem _ (3 : ZMod 6) (bitVal_mem_lowDegree 0)
  have h := card_ne_zero_ge_of_mem_lowDegree hmem ⟨fun _ => true, by decide⟩
  exact ⟨by convert h, by decide⟩

/-- Nilpotent witness (`ZMod 4`, where `2 ^ 2 = 0`): the degree-`2` monomial `x ↦ 2 * x 0 * x 1`
on `3` bits satisfies `card_ne_zero_ge_of_mem_lowDegree` and attains the exact minimum support size
`2 ^ (3 - 2) = 2`. -/
example :
    2 ^ (Fintype.card (Fin 3) - 2) ≤
        #(univ.filter fun x : BitString 3 =>
          (2 : ZMod 4) * monomial (ZMod 4) ({0, 1} : Finset (Fin 3)) x ≠ 0) ∧
      #(univ.filter fun x : BitString 3 =>
        (2 : ZMod 4) * monomial (ZMod 4) ({0, 1} : Finset (Fin 3)) x ≠ 0) = 2 := by
  have hmem : (fun x : BitString 3 =>
      (2 : ZMod 4) * monomial (ZMod 4) ({0, 1} : Finset (Fin 3)) x) ∈
      lowDegree (ZMod 4) (Fin 3) 2 :=
    Submodule.smul_mem _ (2 : ZMod 4) (monomial_mem_lowDegree (by decide))
  have hne : (2 : ZMod 4) * monomial (ZMod 4) ({0, 1} : Finset (Fin 3)) (fun _ => true) ≠ 0 := by
    rw [monomial_apply]
    decide
  have h := card_ne_zero_ge_of_mem_lowDegree hmem ⟨fun _ => true, hne⟩
  have hfilt : (univ.filter fun x : BitString 3 =>
      (2 : ZMod 4) * monomial (ZMod 4) ({0, 1} : Finset (Fin 3)) x ≠ 0) =
      univ.filter fun x : BitString 3 => x 0 = true ∧ x 1 = true := by
    ext x
    simp only [mem_filter, mem_univ, true_and, monomial_apply, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq]
    cases x 0 <;> cases x 1 <;> decide
  exact ⟨by convert h, by rw [hfilt]; decide⟩

/-- Boundary witness (`d ≥ n`): when `d = 4 > 3 = Fintype.card (Fin 3)`, truncated `ℕ` subtraction
gives `2 ^ (3 - 4) = 1`, which is tight for the full-cube monomial `x ↦ 3 * x 0 * x 1 * x 2`
over `ZMod 6`. -/
example :
    2 ^ (Fintype.card (Fin 3) - 4) ≤
        #(univ.filter fun x : BitString 3 => (3 : ZMod 6) * monomial (ZMod 6) univ x ≠ 0) ∧
      #(univ.filter fun x : BitString 3 => (3 : ZMod 6) * monomial (ZMod 6) univ x ≠ 0) = 1 := by
  have hmem : (fun x : BitString 3 => (3 : ZMod 6) * monomial (ZMod 6) univ x) ∈
      lowDegree (ZMod 6) (Fin 3) 4 :=
    Submodule.smul_mem _ (3 : ZMod 6) (monomial_mem_lowDegree (by decide))
  have hne : (3 : ZMod 6) * monomial (ZMod 6) (univ : Finset (Fin 3)) (fun _ => true) ≠ 0 := by
    rw [monomial_apply]
    decide
  have h := card_ne_zero_ge_of_mem_lowDegree hmem ⟨fun _ => true, hne⟩
  have hfilt : (univ.filter fun x : BitString 3 =>
      (3 : ZMod 6) * monomial (ZMod 6) univ x ≠ 0) = {fun _ => true} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, monomial_apply, true_imp_iff,
      funext_iff]
    by_cases hx : ∀ i : Fin 3, x i = true
    · simp only [hx]
      decide
    · simp only [hx, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false]
  exact ⟨by convert h, by rw [hfilt, card_singleton]⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.SchwartzZippel
