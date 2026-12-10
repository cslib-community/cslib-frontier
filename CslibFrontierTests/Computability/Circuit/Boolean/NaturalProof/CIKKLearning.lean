/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.CIKKLearning
import CslibFrontier.Computability.Circuit.Boolean.Razborov.Useful
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Tests for `CIKKLearning`

Unconditional client instantiations exercising `subexpUseful_AC0Mod_two_rankProperty`,
`exists_subexp_cikkLearner_constDepth_of_isNatural`, and
`exists_quasipoly_cikkLearner_constDepth_of_isNatural` with `Razborov.isNatural_PPoly_rankProperty`
discharged directly.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.CIKKLearning

open Filter Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.NaturalProof
open Cslib.MachineLearning.UniformLearning

/-- Unconditional subexponential usefulness of Razborov's rank property against depth-`2`
`AC⁰[2]` circuits (`subexpUseful_AC0Mod_two_rankProperty`). -/
example :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ ℓ in atTop,
      ∀ G : Circuit Unbounded.extSignature ℓ 1, G.depth ≤ 2 →
        (G.size : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) →
        ∀ F ∈ Razborov.rankProperty Razborov.sliceLevel ℓ,
          ¬ G.Computes (Unbounded.extInterpretation (modGate 2)) (single F) :=
  subexpUseful_AC0Mod_two_rankProperty 2

/-- Unconditional client instantiation of `exists_subexp_cikkLearner_constDepth_of_isNatural` for
`AC⁰[2]` discharging `IsNatural` via `Razborov.isNatural_PPoly_rankProperty` and `IsUseful` via
`Razborov.isUseful_AC0Mod_two_rankProperty`. -/
example :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ),
      (∀ m, D m ⊆ Razborov.rankProperty Razborov.sliceLevel m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | ∃ Cn : Circuit Unbounded.extSignature n 1,
            Cn.Computes (Unbounded.extInterpretation (modGate 2)) (single f) ∧
              Cn.depth ≤ 2 ∧ Cn.size ≤ n ^ 2 + 1}
          (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ ⌊(n : ℝ) ^ ((1 : ℝ) / 2)⌋₊) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ ⌊(n : ℝ) ^ ((1 : ℝ) / 2)⌋₊ :=
  exists_subexp_cikkLearner_constDepth_of_isNatural (Signature.Hom.id _)
    (Razborov.isNatural_PPoly_rankProperty Razborov.sliceLevel)
    Razborov.isUseful_AC0Mod_two_rankProperty 2
    (s := fun n => n ^ 2 + 1) (invErr := fun _ => 4) (invConf := fun _ => 4)
    (by fun_prop) (by fun_prop) (fun _ => by decide) (by fun_prop) (fun _ => by decide)
    (by norm_num)

/-- Unconditional client instantiation of `exists_quasipoly_cikkLearner_constDepth_of_isNatural` for
`AC⁰[2]` using `Razborov.isNatural_PPoly_rankProperty` and `subexpUseful_AC0Mod_two_rankProperty`
with quadratic target size and constant error and confidence schedules. -/
example :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ) (K : ℕ),
      (∀ m, D m ⊆ Razborov.rankProperty Razborov.sliceLevel m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | ∃ Cn : Circuit Unbounded.extSignature n 1,
            Cn.Computes (Unbounded.extInterpretation (modGate 2)) (single f) ∧
              Cn.depth ≤ 3 ∧ Cn.size ≤ n ^ 2 + 1}
          (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K)) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K) :=
  exists_quasipoly_cikkLearner_constDepth_of_isNatural (Signature.Hom.id _)
    (Razborov.isNatural_PPoly_rankProperty Razborov.sliceLevel)
    subexpUseful_AC0Mod_two_rankProperty 3
    (s := fun n => n ^ 2 + 1) (invErr := fun _ => 4) (invConf := fun _ => 4)
    (by fun_prop) (by fun_prop) (fun _ => by decide) (by fun_prop) (fun _ => by decide)

end CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.CIKKLearning
