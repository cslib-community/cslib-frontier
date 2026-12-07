/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DiscreteForrelation
import CslibFrontier.Computability.Circuit.Boolean.AC0
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for discrete Raz–Tal Forrelation and `AC⁰` indistinguishability

Concrete checks for `sum_walshHat_sq`, `sum_shiftedForrelation_sq`,
`expect_uniform_shiftedForrelation_sq`, `sum_discreteRTProb`, `discreteRT_ac0_indistinguishable`,
`abs_expect_cond_sub_le`, and `liftedSlice_ac0_preserve`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.DiscreteForrelation

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Circuits.Boolean.Forrelation
open scoped BigOperators

/-- Parseval and shifted Forrelation identities on concrete 1-bit Boolean functions. -/
example (x' : BitString 1) :
    (∑ y : BitString 1, walshHat (fun x => x 0) y ^ 2 = 1) ∧
    (∑ x : BitString 1, shiftedForrelation (fun x => x 0) (fun x => x 0) x ^ 2 = 1) ∧
    (𝔼 fg : (BitString 1 → Bool) × (BitString 1 → Bool),
      shiftedForrelation fg.1 fg.2 x' ^ 2 = ((2 : ℝ) ^ 1)⁻¹) :=
  ⟨sum_walshHat_sq _, sum_shiftedForrelation_sq _ _, expect_uniform_shiftedForrelation_sq x'⟩

/-- Probability normalization and parameter bounds for `discreteRT 1`. -/
example (x : BitString (2 * 2 ^ 1)) :
    0 ≤ discreteRTProb 1 x ∧
    (∑ y : BitString (2 * 2 ^ 1), discreteRTProb 1 y = 1) ∧
    0 < rtEps 1 ∧ rtEps 1 < 1 / 56 :=
  ⟨discreteRTProb_nonneg 1 x, sum_discreteRTProb 1, rtEps_pos le_rfl, rtEps_lt_one_div_56 le_rfl⟩

/-- Non-vacuous check of `discreteRT_ac0_indistinguishable` on a 1-gate constant circuit. -/
example {n : ℕ} (hn : 11 ≤ n) :
    let C : Circuit Unbounded.signature (2 * 2 ^ n) 1 := constCircuit (.id _) false
    |(∑ x : BitString (2 * 2 ^ n),
        discreteRTProb n x * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
      (𝔼 x : BitString (2 * 2 ^ n), bitVal ℝ (C.eval Unbounded.interpretation x 0))| ≤
      rtAC0Bound n 1 1 2 / 2 := by
  intro C
  have hpow : 2 ^ 11 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hℓ2 : 2 ≤ (2 * 2 ^ n) / (16 * 2 + 1) ^ (1 + 1) :=
    Nat.le_div_iff_mul_le (by norm_num) |>.2 (by omega)
  exact discreteRT_ac0_indistinguishable (by omega) C (depth_constCircuit_le false)
    (size_constCircuit false).le (by norm_num) hℓ2

/-- Non-vacuous check of `liftedSlice_ac0_preserve` on a 1-gate constant circuit. -/
example :
    let C : Circuit Unbounded.signature (2 ^ (2 * 1)) 1 := constCircuit (.id _) false
    ∃ C' : Circuit Unbounded.signature (2 * 2 ^ 1) 1,
      (∀ f g : BitString 1 → Bool,
        C'.eval Unbounded.interpretation (encodePair f g) 0 =
          C.eval Unbounded.interpretation
            (MCSP.truthTable (2 * 1) (liftedSlice 0 (fun _ => none) f g)) 0) ∧
      C'.depth ≤ C.depth + 1 ∧ C'.size ≤ C.size + 2 :=
  liftedSlice_ac0_preserve (n := 1) (m := 1) 0 (fun _ => none) (constCircuit (.id _) false)

/-- Non-vacuous conditioning TV-distance bound on `Fin 3` with distinct distributions
`p = (1/2, 1/4, 1/4)` and `q = (1/4, 1/2, 1/4)` and distinct good events `G₁ = (· ≠ 2)` and
`G₂ = (· ≠ 0)` (LHS `= 1/3`, RHS `= 3/4 < 1`). -/
example :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    let h : Fin 3 → ℝ := ![1, 0, 1]
    |(∑ i with i ≠ (2 : Fin 3), p i * h i) / (∑ i with i ≠ (2 : Fin 3), p i) -
      (∑ i with i ≠ (0 : Fin 3), q i * h i) / (∑ i with i ≠ (0 : Fin 3), q i)| ≤
      |(∑ i : Fin 3, p i * h i) - (∑ i : Fin 3, q i * h i)| +
        (∑ i with ¬ i ≠ (2 : Fin 3), p i) + (∑ i with ¬ i ≠ (0 : Fin 3), q i) := by
  intro p q h
  exact abs_expect_cond_sub_le
    (fun i => by fin_cases i <;> norm_num [p])
    (fun i => by fin_cases i <;> norm_num [q])
    (by norm_num [Fin.sum_univ_three, p])
    (by norm_num [Fin.sum_univ_three, q])
    (fun i => by fin_cases i <;> norm_num [h])
    (· ≠ (2 : Fin 3)) (· ≠ (0 : Fin 3))
    (sum_pos' (fun i _ => by fin_cases i <;> norm_num [p])
      ⟨0, by simp, by norm_num [p]⟩)
    (sum_pos' (fun i _ => by fin_cases i <;> norm_num [q])
      ⟨1, by simp, by norm_num [q]⟩)

end CslibFrontierTests.Computability.Circuit.Boolean.DiscreteForrelation
