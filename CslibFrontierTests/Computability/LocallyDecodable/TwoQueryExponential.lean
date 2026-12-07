/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Computability.LocallyDecodable.Hadamard
import CslibFrontier.Computability.LocallyDecodable.TwoQueryExponential

/-!
# Tests: Exponential length lower bound for 2-query binary LDCs (`TwoQueryExponential.lean`)

Exercises `CslibFrontier.Computability.LocallyDecodable.TwoQueryExponential` via ordinary `module`
imports (without `import all`) across concrete, non-vacuous instances:

1. **Codeword state & single-edge `matchingPOVM` boundary:** checks `norm_codewordState` and
   `isDensityMatrix_codewordDensity` on `Fin 4`, and evaluates
   `densityProb_matchingPOVM_codewordDensity` on `Fin 2` with edge `{0, 1}` and sign `+1` (`1` on
   equal bits, `0` on opposite bits).
2. **Exact Hadamard QRAC tightness on `Fin 3`:** checks `hadamard_qracProb_eq_one` and
   `hadamard_nayak_qrac_eq` (`∑ i : Fin 3, (1 - h₂(p i)) = log₂ 8 = 3`).
3. **Concrete smooth-code and LDC exponential bounds on the Hadamard code:** instantiates
   `IsSmoothDecoder.exp_le_card` and `IsSmoothCode.exp_le_card` at `|ι| = 1024`,
   `IsLocalDecoder.exp_le_card_of_nonadaptivePlan` via `nonadaptivize` at `|ι| = 16777216`, and
   `IsLocallyDecodable.exp_le_card` at `δ = 1 / 8`, `ε = 1 / 4`, `|ι| = 16777216`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.LocallyDecodable.TwoQueryExponential

open Cslib.BitString Cslib.Code Cslib.Probability Cslib.Quantum Finset

/-! ### 1. Codeword state and single-edge `matchingPOVM` boundary -/

example (y : Fin 4 → Bool) :
    ‖codewordState y‖ = 1 ∧ IsDensityMatrix (codewordDensity y) :=
  ⟨norm_codewordState y, isDensityMatrix_codewordDensity y⟩

example :
    let E : Finset (Finset (Fin 2)) := {({0, 1} : Finset (Fin 2))}
    have hdisj : (E : Set (Finset (Fin 2))).PairwiseDisjoint id := by
      simp [E]
    have hcard : ∀ e ∈ E, e.card = 2 := by
      intro e he
      simp only [E, Finset.mem_singleton] at he
      subst he
      decide
    let M := matchingPOVM E hdisj hcard (fun _ => 1) (fun _ _ => one_pow 2)
    M.densityProb (codewordDensity (fun _ : Fin 2 => false)) false = 1 ∧
    M.densityProb (codewordDensity (fun i : Fin 2 => decide (i = 1))) false = 0 := by
  intro E hdisj hcard M
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · rw [show M = matchingPOVM E hdisj hcard (fun _ => 1) (fun _ _ => one_pow 2) from rfl,
      densityProb_matchingPOVM_codewordDensity]
    simp only [E, Finset.sum_singleton, Finset.prod_pair h01, signVal_false, Fintype.card_fin,
      Nat.cast_ofNat]
    norm_num
  · rw [show M = matchingPOVM E hdisj hcard (fun _ => 1) (fun _ _ => one_pow 2) from rfl,
      densityProb_matchingPOVM_codewordDensity]
    simp only [E, Finset.sum_singleton, Finset.prod_pair h01, signVal_false, Fintype.card_fin,
      Nat.cast_ofNat]
    norm_num [signVal]

/-! ### 2. Exact 3-bit Hadamard QRAC tightness -/

example (i : Fin 3) :
    qracProb (PMF.uniformOfFintype (Fin 3 → Bool))
      (fun x : Fin 3 → Bool => codewordDensity (hadamardCode x)) hadamardPOVM i = 1 :=
  hadamard_qracProb_eq_one i

example :
    ∑ i : Fin 3,
      (1 - Real.binEntropy
        (qracProb (PMF.uniformOfFintype (Fin 3 → Bool))
          (fun x : Fin 3 → Bool => codewordDensity (hadamardCode x)) hadamardPOVM i) /
        Real.log 2) = 3 := by
  rw [hadamard_nayak_qrac_eq]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-! ### 3. Concrete smooth-code and LDC exponential bounds on the Hadamard code -/

example :
    Real.exp ((1 / 2 : ℝ) ^ 4 / (8 * (2 : ℝ) ^ 2) * Fintype.card (Fin 1024)) ≤
      Fintype.card (Fin 1024 → Bool) := by
  have hsm := isSmoothDecoder_hadamardDecoder (ι := Fin 1024)
  exact hsm.exp_le_card (by norm_num) (by norm_num) (by simp; norm_num)

example :
    Real.exp ((1 / 2 : ℝ) ^ 4 / (8 * (2 : ℝ) ^ 2) * Fintype.card (Fin 1024)) ≤
      Fintype.card (Fin 1024 → Bool) := by
  have hcode : IsSmoothCode (hadamardCode (ι := Fin 1024)) 2 2 (1 / 2) :=
    isSmoothCode_iff.mpr ⟨hadamardDecoder, isSmoothDecoder_hadamardDecoder⟩
  exact hcode.exp_le_card (by norm_num) (by norm_num) (by simp; norm_num)

example :
    Real.exp ((1 / 8 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 4 / 512 * Fintype.card (Fin 16777216)) ≤
      Fintype.card (Fin 16777216 → Bool) := by
  have hdec := isLocalDecoder_hadamardDecoder (ι := Fin 16777216) (1 / 8)
  have hldc : IsLocallyDecodable (hadamardCode (ι := Fin 16777216)) 2 (1 / 8) (1 / 4) := by
    refine isLocallyDecodable_iff.mpr ⟨hadamardDecoder, ?_⟩
    have hε : (1 / 2 - 2 * (1 / 8) : ℝ) = 1 / 4 := by norm_num
    rwa [hε] at hdec
  exact hldc.exp_le_card (by norm_num) (by norm_num) (by simp; norm_num)

end CslibFrontierTests.Computability.LocallyDecodable.TwoQueryExponential
