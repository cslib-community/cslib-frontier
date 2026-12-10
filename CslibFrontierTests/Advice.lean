/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.Advice.Hierarchy
import CslibFrontier.Computability.Complexity.Classes.Advice.LengthComparison

/-!
# Polynomial advice clients and boundary cases

Prefix substitution preserves live suffix inputs, including empty prefixes and suffixes.
The empty and full languages inhabit the advice class using actual constant-time deciders.
Also checks strictness boundaries (`P = P/0 ⊂ P/1 ⊂ P/poly`) and the exact-length non-monotonicity
contract.
-/

namespace CslibFrontierTests.Advice

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

example (x : BitString 2) (r : BitString 2) :
    (substitute (prependInputs (fun _ : Fin 1 => true)) ![false, true]) 0 = true ∧
    (substitute (prependInputs (fun _ : Fin 1 => true)) ![false, true]) 1 = false ∧
    substitute (prependInputs (n := 2) Fin.elim0) x = x ∧
    substitute (prependInputs (n := 0) r) Fin.elim0 = r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [substitute_prependInputs]
    rfl
  · rw [substitute_prependInputs]
    rfl
  · rw [substitute_prependInputs]
    ext i
    fin_cases i <;> rfl
  · rw [substitute_prependInputs]
    ext i
    fin_cases i <;> rfl

private theorem top_mem_advice : (⊤ : Language Bool) ∈ PAdvice := by
  refine ⟨fun _ => [], (by change PolynomiallyBounded fun _ : ℕ => 0; fun_prop),
    Set.univ, ?_, fun _ => Iff.rfl⟩
  exact ⟨fun _ => true, ComputableInPolyTime.const _, fun _ => by simp⟩

private theorem zero_mem_advice : (0 : Language Bool) ∈ PAdvice := by
  refine ⟨fun _ => [true], (by change PolynomiallyBounded fun _ : ℕ => 1; fun_prop),
    ∅, ?_, fun _ => Iff.rfl⟩
  exact ⟨fun _ => false, ComputableInPolyTime.const _, fun _ => by simp⟩

example :
    (⊤ : Language Bool) ∈ PPoly ∧
    (0 : Language Bool) ∈ PPoly ∧
    (⊤ : Language Bool) ∈ PAdvice ∧
    (0 : Language Bool) ∈ PAdvice :=
  ⟨PAdvice_subset_PPoly top_mem_advice,
    PAdvice_subset_PPoly zero_mem_advice,
    PPoly_eq_PAdvice ▸ PPoly.of_advice PPoly.top_mem (fun _ => [])
      (by change PolynomiallyBounded fun _ : ℕ => 0; fun_prop) (fun _ => Iff.rfl),
    PPoly_subset_PAdvice PPoly.zero_mem⟩

-- Strict hierarchy boundary: `P = P/0 ⊂ P/1 ⊂ P/poly` and maximal truth-table schedule.
example : P encBits ⊂ PWithAdvice (fun _ => 1) ∧
    PWithAdvice (fun _ => 1) ⊂ PPoly ∧
    PWithAdvice (fun n => 2 ^ n - 1) ⊂ PWithAdvice (fun n => 2 ^ n) :=
  ⟨by rw [← PWithAdvice_zero_eq_P]; exact PWithAdvice_const_ssubset_succ 0,
    PWithAdvice_const_ssubset_PPoly 1,
    PWithAdvice_pred_ssubset (fun n => Nat.two_pow_pos n)
      (Filter.Eventually.of_forall (fun _ => le_rfl))⟩

-- Exact-length non-monotonicity: capacity and unbounded gap alone do not imply inclusion.
example : ¬ ∀ lower gap : ℕ → ℕ,
    (∀ n, lower n + gap n ≤ 2 ^ n) → (∀ b, ∃ n, b < gap n) →
      PWithAdvice lower ⊆ PWithAdvice (fun n => lower n + gap n) := by
  intro h
  obtain ⟨lower, gap, L, _, _, _, hcap, hunbounded, hL, hnot⟩ :=
    exists_nonmonotone_advice_bounds
  exact hnot (h lower gap hcap hunbounded hL)

end CslibFrontierTests.Advice
