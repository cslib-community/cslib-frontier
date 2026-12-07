/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.BooleanAnalysis.ParityPTFCorrelation
import CslibFrontier.Foundations.Data.BitString.Threshold

/-! # Non-vacuity and sharpness checks for ABFR parity–PTF correlation bounds -/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.ParityPTFCorrelation

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### `n = 1` sanity checks (`threshold 1 1` and `parity 1`) -/

/-- On `n = 1`, `threshold 1 1` is a degree-1 PTF satisfying all ABFR bounds. -/
example : 2 * #{x : BitString 1 | threshold 1 1 x = parity 1 x} ≤
    2 ^ 1 + (1 + 1) * Nat.choose 1 (1 / 2) :=
  abfr_card_agree_parity_le_of_isPTF (isPTF_one_threshold 1 1)

example : |𝔼 x : BitString 1, signVal (threshold 1 1 x) * signVal (parity 1 x)| ≤
    (1 + 1 : ℝ) / Real.sqrt (1 + 1) :=
  abfr_parity_correlation_le_of_isPTF (isPTF_one_threshold 1 1)

example : (#{x : BitString 1 | threshold 1 1 x = parity 1 x} : ℝ) / 2 ^ 1 ≤
    1 / 2 + (1 + 1 : ℝ) / (2 * Real.sqrt (1 + 1)) :=
  abfr_dens_agree_parity_le_of_isPTF (isPTF_one_threshold 1 1)

/-! ### `n = 2` tightness checks (`NAND₂` attains exact ABFR agreement bound `3 = 2² - 1`) -/

/-- `NAND₂ = !(threshold 2 2)` is a degree-1 PTF. -/
private theorem isPTF_one_nand2 : IsPTF 1 (fun x : BitString 2 => !threshold 2 2 x) :=
  IsPTFOn.not (isPTF_one_threshold 2 2)

/-- `NAND₂` agrees with `parity 2` on exactly `3` of `4` inputs, attaining equality in
`card_agree_parity_le_sub_of_mem_lowDegree` at `n = 2, d = 1, m = 0`. -/
example : #{x : BitString 2 | (!threshold 2 2 x) = parity 2 x} = 3 := by
  decide

example : 2 * #{x : BitString 2 | (!threshold 2 2 x) = parity 2 x} ≤
    2 ^ 2 + (1 + 1) * Nat.choose 2 (2 / 2) :=
  abfr_card_agree_parity_le_of_isPTF isPTF_one_nand2

example : |𝔼 x : BitString 2, signVal (!threshold 2 2 x) * signVal (parity 2 x)| ≤
    (1 + 1 : ℝ) / Real.sqrt (2 + 1) :=
  abfr_parity_correlation_le_of_isPTF isPTF_one_nand2

/-- Tightness of `not_weakPTF_parity_of_lt`: no nonzero degree-1 real polynomial weakly
sign-represents `parity 2`. -/
example {P : BitString 2 → ℝ} (hP : P ∈ lowDegree ℝ (Fin 2) 1) (hne : P ≠ 0)
    (hagree : ∀ x, P x ≠ 0 → 0 < signVal (parity 2 x) * P x) : False :=
  not_weakPTF_parity_of_lt (by omega) hP hne hagree

/-- Direct application of `card_agree_parity_le_sub_of_mem_lowDegree` on a concrete degree-1
polynomial witnessing `NAND₂`: `x ↦ weight x - 3 / 2` strictly agrees in sign with `parity 2` on
at most `2 ^ 2 - #{S : Finset (Fin 2) | #S ≤ 0} = 3` inputs. -/
example :
    #{x : BitString 2 | 0 < signVal (parity 2 x) * ((weight x : ℝ) - 3 / 2)} ≤
      2 ^ 2 - #{S : Finset (Fin 2) | #S ≤ 0} := by
  have hdeg : (fun x : BitString 2 => (weight x : ℝ) - 3 / 2) ∈ lowDegree ℝ (Fin 2) 1 := by
    have hfun : (fun x : BitString 2 => (weight x : ℝ) - 3 / 2) =
        (∑ i : Fin 2, fun x : BitString 2 => bitVal ℝ (x i)) - fun _ => (3 / 2 : ℝ) := by
      funext x
      simp only [Pi.sub_apply, Finset.sum_apply, weight, bitVal, Finset.sum_boole]
    rw [hfun]
    exact sub_mem (sum_mem_lowDegree _ fun i _ => bitVal_mem_lowDegree i) (const_mem_lowDegree 1 _)
  exact card_agree_parity_le_sub_of_mem_lowDegree hdeg (by omega)

/-! ### `n = 3` sharpness checks (`majority 3` achieves `|𝔼| = 1 / 2 = Θ(1 / √n)`) -/

/-- `majority 3` is a degree-1 PTF (`threshold 3 2`). -/
private theorem isPTF_one_majority3 : IsPTF 1 (majority 3) :=
  isPTF_one_threshold 3 2

/-- `!majority 3` agrees with `parity 3` on `6` of `8` inputs (density `3 / 4`,
correlation `1 / 2`), matching ABFR's `O(1 / √n)` asymptotic correlation rate for LTFs. -/
example : #{x : BitString 3 | (!majority 3 x) = parity 3 x} = 6 := by
  decide

example : 2 * #{x : BitString 3 | majority 3 x = parity 3 x} ≤
    2 ^ 3 + (1 + 1) * Nat.choose 3 (3 / 2) :=
  abfr_card_agree_parity_le_of_isPTF isPTF_one_majority3

example : |𝔼 x : BitString 3, signVal (majority 3 x) * signVal (parity 3 x)| ≤
    (1 + 1 : ℝ) / Real.sqrt (3 + 1) :=
  abfr_parity_correlation_le_of_isPTF isPTF_one_majority3

example : (#{x : BitString 3 | (!majority 3 x) = parity 3 x} : ℝ) / 2 ^ 3 ≤
    1 / 2 + (1 + 1 : ℝ) / (2 * Real.sqrt (3 + 1)) :=
  abfr_dens_agree_parity_le_of_isPTF (IsPTFOn.not isPTF_one_majority3)

/-! ### Axiom audits -/

/--
info: 'Cslib.BitString.card_agree_parity_le_sub_of_mem_lowDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.card_agree_parity_le_sub_of_mem_lowDegree

/--
info: 'Cslib.BitString.not_weakPTF_parity_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.not_weakPTF_parity_of_lt

/--
info: 'Cslib.BitString.abfr_card_agree_parity_le_of_isPTF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.abfr_card_agree_parity_le_of_isPTF

/--
info: 'Cslib.BitString.abfr_parity_correlation_le_of_isPTF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.abfr_parity_correlation_le_of_isPTF

/--
info: 'Cslib.BitString.abfr_dens_agree_parity_le_of_isPTF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.abfr_dens_agree_parity_le_of_isPTF

end CslibFrontierTests.Foundations.BooleanAnalysis.ParityPTFCorrelation
