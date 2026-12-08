/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Measure.Supermartingale
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Tests for resource-bounded supermartingales, Ville's inequality, and exactification

Strict-`module` client tests exercising supermartingale level-sum bounds, Ville's maximal
cylinder-measure inequality, cylinder survival, polynomial-time exactification of strict
p-supermartingales, the p-supermartingale characterizations of `HasPMeasureZero` and
`HasMeasureZeroInE`, and the uncountable p-measure-zero class `twoThirdsSparse`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.Measure.Supermartingale

open Cslib.Complexity Cslib.Complexity.Measure Turing Turing.MultiTapeTM

/-- Strict (non-martingale) dyadic p-supermartingale `halfDecay w = 1 / 2 ^ w.length`, whose
one-step average is `(1 / 2) * halfDecay w < halfDecay w`, exercising polynomial-time
exactification `IsPSupermartingale.isPMartingale_exactify` and Ville's inequality. -/
private noncomputable def halfDecay (w : List Bool) : ℝ :=
  1 / (2 : ℝ) ^ w.length

private theorem isPSupermartingale_halfDecay : IsPSupermartingale halfDecay where
  isSupermartingale :=
    { nonneg := fun _ => by unfold halfDecay; positivity
      super := fun w => by
        simp only [halfDecay, List.length_append, List.length_singleton, pow_succ]
        have h : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ w.length := by positivity
        linarith [show (1 / ((2 : ℝ) ^ w.length * 2) + 1 / ((2 : ℝ) ^ w.length * 2)) / 2 =
          (1 / 2) * (1 / (2 : ℝ) ^ w.length) by ring] }
  exists_approx := by
    refine ⟨fun p => 2 ^ p.1 >>> p.2.length, ?_, fun r w => ?_⟩
    · open ComputableInPolyTime in
      exact binary_shiftRight' (binary_two_pow.comp (fst encUnary encBits))
        (unary_to_binary.comp (length_bits.comp (snd encUnary encBits)))
    · dsimp only
      rw [Nat.shiftRight_eq_div_pow]
      set q : ℕ := 2 ^ r / 2 ^ w.length
      have hP : (0 : ℝ) < 2 ^ r := by positivity
      have hL : (0 : ℝ) < 2 ^ w.length := by positivity
      have h1 : (q : ℝ) ≤ (2 ^ r : ℝ) / 2 ^ w.length :=
        (le_div_iff₀ hL).mpr (by exact_mod_cast Nat.div_mul_le_self (2 ^ r) (2 ^ w.length))
      have h2 : (2 ^ r : ℝ) / 2 ^ w.length < q + 1 :=
        (div_lt_iff₀ hL).mpr <| by
          exact_mod_cast (Nat.add_one_mul q (2 ^ w.length)).symm ▸
            Nat.lt_div_mul_add (a := 2 ^ r) (by positivity)
      rw [show halfDecay w = (2 ^ r : ℝ) / 2 ^ w.length / 2 ^ r by unfold halfDecay; field_simp,
        ← sub_div, abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Concrete verification that `halfDecay` is strictly non-conservative, while `exactify halfDecay`
-- is a genuine p-martingale with `exactify halfDecay [false] = 1 > halfDecay [false] = 1 / 2`.
example :
    ¬ IsMartingale halfDecay ∧
    IsPMartingale (exactify halfDecay) ∧
    exactify halfDecay [] = 1 ∧
    exactify halfDecay [false] = 1 ∧
    halfDecay [false] < exactify halfDecay [false] ∧
    (∑ u : Fin 2 → Bool, halfDecay ([] ++ List.ofFn u)) ≤ (2 : ℝ) ^ 2 * halfDecay [] ∧
    (∑ u : Fin 2 → Bool, exactify halfDecay ([] ++ List.ofFn u)) =
      (2 : ℝ) ^ 2 * exactify halfDecay [] ∧
    (∃ A ∈ cylinder [true], A ∉ successSet halfDecay) ∧
    ¬ HasPMeasureZero (cylinder [true]) := by
  refine ⟨fun hm => ?_, isPSupermartingale_halfDecay.isPMartingale_exactify,
    by simp [halfDecay], ?_, ?_,
    isPSupermartingale_halfDecay.isSupermartingale.sum_extensions_le [] 2,
    isPSupermartingale_halfDecay.isSupermartingale.isMartingale_exactify.sum_extensions_eq [] 2,
    isPSupermartingale_halfDecay.isSupermartingale.exists_mem_cylinder_notMem_successSet [true],
    not_hasPMeasureZero_cylinder [true]⟩
  · have h := hm.average []
    norm_num [halfDecay] at h
  · norm_num [exactify, halfDecay]
  · norm_num [exactify, halfDecay]

-- Concrete verification of Ville's inequality on `biasedMartingale` over the two-element
-- prefix-free set `{[false, false], [true, false, false, false, false]}` (total cylinder measure
-- `9 / 32 ≤ 4 / 9`), the p-supermartingale characterizations, and the uncountable p-measure-zero
-- class `twoThirdsSparse`.
example :
    let S : Finset (List Bool) := {[false, false], [true, false, false, false, false]}
    (∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length) ≤ 4 / 9 ∧
    HasPMeasureZero twoThirdsSparse ∧
    HasMeasureZeroInE twoThirdsSparse ∧
    (∃ d, IsPSupermartingale d ∧ twoThirdsSparse ⊆ successSet d) ∧
    (∃ d, IsPSupermartingale d ∧ twoThirdsSparse ∩ E encBits ⊆ successSet d) ∧
    ¬ twoThirdsSparse.Countable := by
  intro S
  have hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v := by decide
  have hge : ∀ w ∈ S, (9 / 4 : ℝ) ≤ biasedMartingale w := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> norm_num [biasedMartingale]
  have hville := isMartingale_biasedMartingale.isSupermartingale.cylinderMeasure_le_div hpf
    (by norm_num : (0 : ℝ) < 9 / 4) hge
  exact ⟨hville.trans_eq (by norm_num [biasedMartingale]), hasPMeasureZero_twoThirdsSparse,
    hasPMeasureZero_twoThirdsSparse.hasMeasureZeroInE,
    hasPMeasureZero_iff_exists_pSupermartingale.mp hasPMeasureZero_twoThirdsSparse,
    hasMeasureZeroInE_iff_exists_pSupermartingale.mp
      hasPMeasureZero_twoThirdsSparse.hasMeasureZeroInE,
    not_countable_twoThirdsSparse⟩

end CslibFrontierTests.Computability.Complexity.Classes.Measure.Supermartingale
