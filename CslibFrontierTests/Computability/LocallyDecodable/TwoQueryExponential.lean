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

1. Single-edge `matchingPOVM` boundary on `Fin 2` (`1` on equal bits, `0` on opposite bits).
2. Exact Hadamard QRAC tightness on `Fin 3` (`∑ i : Fin 3, (1 - h₂(p i)) = log₂ 8 = 3`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.LocallyDecodable.TwoQueryExponential

open Cslib.BitString Cslib.Code Cslib.Probability Cslib.Quantum Finset

/-! ### 1. Single-edge `matchingPOVM` boundary -/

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

example :
    ∑ i : Fin 3,
      (1 - Real.binEntropy
        (qracProb (PMF.uniformOfFintype (Fin 3 → Bool))
          (fun x : Fin 3 → Bool => codewordDensity (hadamardCode x)) hadamardPOVM i) /
        Real.log 2) = 3 := by
  rw [hadamard_nayak_qrac_eq]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

end CslibFrontierTests.Computability.LocallyDecodable.TwoQueryExponential
