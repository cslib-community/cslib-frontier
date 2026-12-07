/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticLowerBound
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Thresholds
import Mathlib.Tactic.NormNum

/-!
# Client tests for agnostic online learning regret lower bounds

Concrete instantiations of:
* `thresholdClass ℕ` (`littlestoneDim = ⊤`) suffering linear `T / 2` expected mistakes on
  realizable sequences of every length `T`;
* `thresholdClassUpTo 15` (`littlestoneDim = 4`) suffering at least `2` expected regret at
  horizon `T = 16`;
* `Set.univ : ConceptClass (Fin 2) Bool` (`HasMistakeTree 2`) exhibiting both the exact-block
  `√(d (d k) / 8)` and general-horizon `√(2 T / 16)` lower bounds.
-/

set_option linter.privateModule false

open Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)

-- Infinite Littlestone dimension (`thresholdClass ℕ`): linear `T / 2` expected regret.
example (A : RandomizedLearner ℕ) (T : ℕ) :
    ∃ S : List (ℕ × Bool), S.length = T ∧ Realizable (thresholdClass ℕ) S ∧
      (T : ℝ) / 2 ≤ expectedMistakes A S :=
  exists_realizable_expectedMistakes_ge_of_littlestoneDim_eq_top
    (littlestoneDim_thresholdClass (α := ℕ)) T A

-- Concrete `thresholdClassUpTo 15` (`littlestoneDim = 4`): lower bound `≥ 2` at `T = 16`.
example (A : RandomizedLearner ℕ) :
    ∃ S : List (ℕ × Bool), S.length = 16 ∧
      ∃ c ∈ thresholdClassUpTo 15,
        (S.countP fun p => c p.1 ≠ p.2) + 2 ≤ expectedMistakes A S := by
  have hdim : littlestoneDim (thresholdClassUpTo 15) = (4 : ℕ) := by
    rw [littlestoneDim_thresholdClassUpTo]
    exact congrArg Nat.cast (by decide : Nat.log 2 (15 + 1) = 4)
  obtain ⟨S, hlen, c, hc, hreg⟩ :=
    exists_expectedMistakes_ge_of_littlestoneDim_eq (by decide : 1 ≤ 4) hdim (by decide : 4 ≤ 16) A
  refine ⟨S, hlen, c, hc, ?_⟩
  have h2 : √((4 * 16 : ℝ) / 16) = 2 := by
    rw [show (4 * 16 : ℝ) / 16 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [Nat.cast_ofNat, h2] using hreg

-- Exact-block and general-horizon lower bounds on `Set.univ : ConceptClass (Fin 2) Bool`.
private theorem hasMistakeTree_two_finTwo :
    HasMistakeTree 2 (Set.univ : ConceptClass (Fin 2) Bool) := by
  rw [hasMistakeTree_succ_bool]
  refine ⟨0, fun y₀ => ?_⟩
  rw [hasMistakeTree_succ_bool]
  refine ⟨1, fun y₁ => ?_⟩
  refine ⟨fun x => if x = 0 then y₀ else y₁, ?_⟩
  simp [versionSpace]

example (T : ℕ) (hT : 2 ≤ T) (A : RandomizedLearner (Fin 2)) :
    ∃ S : List (Fin 2 × Bool), S.length = T ∧
      ∃ c ∈ (Set.univ : ConceptClass (Fin 2) Bool),
        (S.countP fun p => c p.1 ≠ p.2) + √((2 * T : ℝ) / 16) ≤ expectedMistakes A S :=
  exists_expectedMistakes_ge_of_hasMistakeTree (by decide : 1 ≤ 2) hasMistakeTree_two_finTwo hT A

example (A : RandomizedLearner (Fin 2)) :
    ∃ S : List (Fin 2 × Bool), S.length = 4 ∧
      ∃ c ∈ (Set.univ : ConceptClass (Fin 2) Bool),
        (S.countP fun p => c p.1 ≠ p.2) + 1 ≤ expectedMistakes A S := by
  obtain ⟨S, hlen, c, hc, hreg⟩ :=
    exists_expectedMistakes_ge_of_hasMistakeTree_mul hasMistakeTree_two_finTwo 2 A
  refine ⟨S, hlen, c, hc, ?_⟩
  have h1 : √((2 * (2 * 2) : ℝ) / 8) = 1 := by
    rw [show (2 * (2 * 2) : ℝ) / 8 = 1 by norm_num, Real.sqrt_one]
  simpa only [Nat.cast_ofNat, h1] using hreg
