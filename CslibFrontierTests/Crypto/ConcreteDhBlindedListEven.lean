/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiffieHellman.BlindedListConcrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Baseline and enumeration attack checks for Blinded-CDH and List-CDH

Regression checks for `CslibFrontier/Crypto/Computational/DiffieHellman/BlindedListConcrete.lean`
through an ordinary (non-public) import:

* Exact `ZMod 5` evaluations: `(2 * 5 - 1) / 5 ^ 2 = 9 / 25` for `blindedCDHExperiment` and
  `blindedCDHPairExperiment`, and `(5 + 4 * 3) / 5 ^ 2 = 17 / 25` for `listCDHExperiment` at
  `L = 3`, `Q = 4`.
* Evaluation via `@[simp]` interface lemmas without exposing adversary definitions, and uniform
  strict PPT certification of `enumListAdversary (fun n => n + 1)` over `schnorrGroups`.
* Family-level lower bounds over setups bounded above by `B` (without redundant `0 < B`
  assumptions), including a mixed-order setup exercising both `F.order d < L n` and
  `L n ≤ F.order d` in `succProbability_listCDHGame_enumList_ge`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteDhBlindedListEven

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private theorem zmod5_injective : Function.Injective fun c : ZMod 5 => c • (1 : ZMod 5) := by
  intro a b h
  simpa only [smul_eq_mul, mul_one] using h

example :
    Experiment.succProbability
        (blindedCDHExperiment 5 (1 : ZMod 5) fun _ _ _ _ => pure ⟨0, 0⟩) =
      (9 : ℝ≥0) / 25 := by
  rw [PrimeOrderGroupFamily.succProbability_blindedCDHExperiment_zero 5 1 zmod5_injective,
    ← NNReal.coe_inj]
  push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 2 * 5)]
  norm_num

example :
    Experiment.succProbability
        (blindedCDHPairExperiment 5 (1 : ZMod 5) fun _ _ _ => pure ⟨0, 1, 0, 0, 0⟩) =
      (9 : ℝ≥0) / 25 := by
  rw [PrimeOrderGroupFamily.succProbability_blindedCDHPairExperiment_zero 5 1 zmod5_injective,
    ← NNReal.coe_inj]
  push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 2 * 5)]
  norm_num

example :
    Experiment.succProbability (listCDHExperiment 5 (1 : ZMod 5) 4
        fun _ _ => pure (List.ofFn fun i : Fin 3 => (i.val : ZMod 5) • (1 : ZMod 5))) =
      (17 : ℝ≥0) / 25 := by
  rw [PrimeOrderGroupFamily.succProbability_listCDHExperiment_enumList 5 1 zmod5_injective 4 3
    (by decide) (by decide) (by decide), ← NNReal.coe_inj]
  push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 5)]
  norm_num

example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (a b u v : F.Carrier d) :
    F.blindedZeroAdversary n d a b u v = pure ⟨0, 0⟩ ∧
      F.blindedPairZeroAdversary n d a b u = pure ⟨0, 1, 0, 0, 0⟩ ∧
      F.enumListAdversary (fun _ => 2) n d a b =
        pure (List.ofFn fun i : Fin 2 => (i.val : ZMod (F.order d)) • F.generator d) := by
  simp

example : (schnorrGroups.enumListAdversary (fun n => n + 1)).IsPPT :=
  schnorrGroups.isPPT_enumListAdversary (by polytime)

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hB : ∀ d ∈ (setup 2).support, F.order d ≤ 5) :
    (9 : ℝ≥0) / 25 ≤ Game.succProbability (F.blindedCDHGame setup F.blindedZeroAdversary 2) ∧
      (9 : ℝ≥0) / 25 ≤
        Game.succProbability (F.blindedCDHPairGame setup F.blindedPairZeroAdversary 2) := by
  have hval : (9 : ℝ≥0) / 25 = (2 * (5 : ℝ≥0) - 1) / (5 : ℝ≥0) ^ 2 := by
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 2 * 5)]
    norm_num
  rw [hval]
  exact ⟨F.succProbability_blindedCDHGame_blindedZeroAdversary_ge setup 2 5 hB,
    F.succProbability_blindedCDHPairGame_blindedPairZeroAdversary_ge setup 2 5 hB⟩

example (F : PrimeOrderGroupFamily) (d₂ d₅ : F.Desc) (h₂ : F.order d₂ = 2) (h₅ : F.order d₅ = 5) :
    let setup : ℕ → PMF F.Desc := fun _ => (PMF.uniformOfFintype Bool).map fun b => cond b d₂ d₅
    (4 : ℝ≥0) / 5 ≤
      Game.succProbability
        (F.listCDHGame setup (fun _ => 4) (F.enumListAdversary (fun _ => 4)) 0) := by
  intro setup
  have hB : ∀ d ∈ (setup 0).support, F.order d ≤ 5 := by
    intro d hd
    rw [PMF.mem_support_map_iff] at hd
    obtain ⟨b, _, rfl⟩ := hd
    cases b <;> simp [h₂, h₅]
  exact F.succProbability_listCDHGame_enumList_ge setup (fun _ => 4) (fun _ => 4) 0 5
    le_rfl (by decide) hB

end CslibFrontierTests.Crypto.ConcreteDhBlindedListEven
