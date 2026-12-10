/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.PeresSharpGlobal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for sharp global Peres bounds and finite-dimension optimality of majority

Concrete instantiations, boundary values, and counterexample checks for the three parts of
`CslibFrontier.Foundations.BooleanAnalysis.PeresSharpGlobal`:

* Part A: exact majority total influence (`m = 0, 1, 2, 3, 4`), unate total-influence bound on a
  non-monotone unate function, and central-binomial Peres bounds at reciprocal and non-reciprocal
  noise rates.
* Part B: sublinearity `NS_δ[f] / δ`, weighted Szarek level-`≤ 1` and unbalanced-safe bounds on
  3-bit AND (`threshold 3 3`), sharp global constant `5 √7 / 16`, and compatibility with the
  `(√2)⁻¹` universal lower bound.
* Part C: optimality of `majority 1` and `majority 3` among unate functions, even-dimension
  suboptimality of `majority 2`, concrete evaluations of `weightedMajorityCounterexample 1`, exact
  `n = 5` noise-sensitivity crossover on both sides of `(1 - 1 / √5) / 2`, and non-existence of a
  universal LTF maximizer on 5 bits.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PeresSharpGlobal

open Cslib Cslib.BitString Finset

/-! ### Part A: Exact majority influence, unate bound, and central-binomial Peres bounds -/

/-- Exact total influence of majority on `m = 0, 1, 2, 3, 4` bits (covering both odd and even
dimensions). -/
example :
    totalInfluence (fun x : BitString 0 => signVal (majority 0 x)) = 0 ∧
    totalInfluence (fun x : BitString 1 => signVal (majority 1 x)) = 1 ∧
    totalInfluence (fun x : BitString 2 => signVal (majority 2 x)) = 1 ∧
    totalInfluence (fun x : BitString 3 => signVal (majority 3 x)) = 3 / 2 ∧
    totalInfluence (fun x : BitString 4 => signVal (majority 4 x)) = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [totalInfluence_majority_eq_card_mul_centralBinom]
      norm_num [Nat.choose]

/-- A concrete non-monotone unate function on 3 bits (`(!x 0) && x 1 || x 2`): antitone in bit 0
and monotone in bits 1 and 2. -/
private def mixedUnate3 : BooleanFunction 3 :=
  fun x => (!x 0 && x 1) || x 2

private theorem isUnate_mixedUnate3 : IsUnate mixedUnate3 := by
  intro i
  fin_cases i
  · exact Or.inr fun x => by
      change ((!Function.update x 0 true 0 && Function.update x 0 true 1) ||
          Function.update x 0 true 2) ≤
        ((!Function.update x 0 false 0 && Function.update x 0 false 1) ||
          Function.update x 0 false 2)
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      cases x 1 <;> cases x 2 <;> decide
  · exact Or.inl fun x => by
      change ((!Function.update x 1 false 0 && Function.update x 1 false 1) ||
          Function.update x 1 false 2) ≤
        ((!Function.update x 1 true 0 && Function.update x 1 true 1) ||
          Function.update x 1 true 2)
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      cases x 0 <;> cases x 2 <;> decide
  · exact Or.inl fun x => by
      change ((!Function.update x 2 false 0 && Function.update x 2 false 1) ||
          Function.update x 2 false 2) ≤
        ((!Function.update x 2 true 0 && Function.update x 2 true 1) ||
          Function.update x 2 true 2)
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      cases x 0 <;> cases x 1 <;> decide

/-- `mixedUnate3` is genuinely non-monotone (witnessing that `IsUnate` strictly extends
`Monotone`). -/
example : ¬ Monotone mixedUnate3 := by
  intro hmono
  have hle : (![false, true, false] : BitString 3) ≤ ![true, true, false] := by
    intro i
    fin_cases i <;> decide
  have hval := hmono hle
  revert hval
  decide

/-- The sharp unate influence bound yields `I[mixedUnate3] ≤ 3 / 2`. -/
example : totalInfluence (fun x => signVal (mixedUnate3 x)) ≤ 3 / 2 := by
  have h := isUnate_mixedUnate3.totalInfluence_le_card_mul_centralBinom
  norm_num [Nat.choose] at h
  exact h

/-- Central-binomial Peres bound at reciprocal `δ = 1 / 4` (`m = 4`, `C(4, 2) / 4^2 = 3 / 8`) and
floor bound at non-reciprocal `δ = 3 / 10` (`⌊10 / 3⌋ = 3`, `C(2, 1) / 4 = 1 / 2`). -/
example :
    noiseSensitivity (1 / 4) (majority 3) ≤ 3 / 8 ∧
    noiseSensitivity (3 / 10) (majority 3) ≤ 1 / 2 := by
  have hptf : IsPTF 1 (majority 3) := isPTF_one_threshold 3 2
  refine ⟨?_, ?_⟩
  · have h := hptf.noiseSensitivity_inv_le_centralBinom (m := 4) (by decide)
    norm_num [Nat.choose] at h
    exact h
  · have h := hptf.noiseSensitivity_le_centralBinom_floor (δ := 3 / 10) (by norm_num) (by norm_num)
    have hfl : ⌊((3 / 10 : ℝ)⁻¹)⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    rw [hfl] at h
    norm_num [Nat.choose] at h
    exact h

/-! ### Part B: Sublinearity, unbalanced-safe Szarek bounds, and global constant sandwich -/

/-- Sublinearity `NS_{1/2}[Maj_3] / (1/2) ≤ NS_{1/4}[Maj_3] / (1/4)`. -/
example :
    2 * noiseSensitivity (1 / 2) (majority 3) ≤ 4 * noiseSensitivity (1 / 4) (majority 3) := by
  have h := noiseSensitivity_div_antitone (majority 3) (δ₁ := 1 / 4) (δ₂ := 1 / 2)
    (by norm_num) (by norm_num) le_rfl
  linarith

/-- Weighted Szarek level-`≤ 1` bound, unbalanced-safe Szarek noise-sensitivity bound, and sharp
global `5 √7 / 16` bound instantiated on the unbalanced 3-bit AND (`threshold 3 3`). -/
example :
    1 / 4 ≤ levelWeight 0 (fun x => signVal (threshold 3 3 x)) +
      (1 / 2) * levelWeight 1 (fun x => signVal (threshold 3 3 x)) ∧
    noiseSensitivity (1 / 4) (threshold 3 3) ≤ 3 / 8 ∧
    noiseSensitivity (1 / 4) (threshold 3 3) ≤ 5 * √7 / 32 := by
  have hptf : IsPTF 1 (threshold 3 3) := isPTF_one_threshold 3 3
  refine ⟨?_, ?_, ?_⟩
  · have h := hptf.le_levelWeight_zero_add_mul_levelWeight_one (ρ := 1 / 2)
      (by norm_num) (by norm_num)
    linarith
  · have h := hptf.noiseSensitivity_le_one_add_two_mul_div_four (δ := 1 / 4)
      (by norm_num) (by norm_num)
    linarith
  · have h := hptf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul (δ := 1 / 4)
      (by norm_num) (by norm_num)
    have hsq : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at h
    linarith

/-- Consistency of the sharp global upper bound `5 √7 / 16` with the `(√2)⁻¹` universal lower
bound. -/
example : (√2)⁻¹ ≤ 5 * √7 / 16 :=
  inv_sqrt_two_le_of_forall_isPTF_one_noiseSensitivity_le fun _ _ hf _ hδ0 hδ1 =>
    hf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul hδ0 hδ1

/-! ### Part C: Finite-dimension optimality and weighted-majority counterexamples -/

/-- Optimality of `majority 1` on the antitone negated 1-bit dictator and of `majority 3` on the
non-monotone unate function `mixedUnate3`. -/
example :
    noiseSensitivity (1 / 4) (fun x : BitString 1 => !x 0) ≤
      noiseSensitivity (1 / 4) (majority 1) ∧
    noiseSensitivity (1 / 4) mixedUnate3 ≤
      noiseSensitivity (1 / 4) (majority 3) := by
  refine ⟨?_, ?_⟩
  · refine noiseSensitivity_le_majority_one ?_ (by norm_num) (by norm_num)
    intro i
    fin_cases i
    exact Or.inr fun x => by
      change (!Function.update x 0 true 0) ≤ !Function.update x 0 false 0
      simp only [Function.update_self]
      decide
  · exact noiseSensitivity_le_majority_three isUnate_mixedUnate3 (by norm_num) (by norm_num)

/-- Even-dimension suboptimality: on 2 bits, the 1-bit dictator strictly beats `majority 2` at
`δ = 1 / 2`. -/
example :
    noiseSensitivity (1 / 2) (majority 2) <
      noiseSensitivity (1 / 2) (fun x : BitString 2 => x 0) :=
  noiseSensitivity_majority_even_lt_dictator (m := 1) le_rfl

/-- Concrete boundary evaluations of `weightedMajorityCounterexample 1` (`w = (1, 1, 1, 2, 2)`):
three weight-1 `true` bits lose to two weight-2 `false` bits (disagreeing with `majority 5`),
while two weight-2 `true` bits beat three weight-1 `false` bits (also disagreeing with
`majority 5`). -/
example :
    weightedMajorityCounterexample 1 ![true, true, true, false, false] = false ∧
    majority 5 ![true, true, true, false, false] = true ∧
    weightedMajorityCounterexample 1 ![false, false, false, true, true] = true ∧
    majority 5 ![false, false, false, true, true] = false ∧
    weightedMajorityCounterexample 1 ![true, true, false, true, false] = true ∧
    weightedMajorityCounterexample 1 ![true, false, false, true, false] = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [majority_eq_true_iff]
    decide
  · decide
  · rw [Bool.eq_false_iff, ne_eq, majority_eq_true_iff]
    decide
  · decide
  · decide

/-- Exact degree-one Fourier weight gap: `0` at `k = 0` (`n = 3`, where `f_3 = Maj_3`) and `1 / 64`
at `k = 1` (`n = 5`). -/
example :
    levelWeight 1 (fun x => signVal (majority 3 x)) -
        levelWeight 1 (fun x => signVal (weightedMajorityCounterexample 0 x)) = 0 ∧
    levelWeight 1 (fun x => signVal (majority 5 x)) -
        levelWeight 1 (fun x => signVal (weightedMajorityCounterexample 1 x)) = 1 / 64 := by
  refine ⟨?_, ?_⟩
  · have h := levelWeight_one_majority_sub_weightedMajorityCounterexample 0
    norm_num [Nat.choose] at h
    exact h
  · have h := levelWeight_one_majority_sub_weightedMajorityCounterexample 1
    norm_num [Nat.choose] at h
    exact h

/-- Exact `n = 5` noise-sensitivity crossover: `weightedMajorityCounterexample 1` is an LTF that
strictly beats `majority 5` at `δ = 2 / 5` (gap `3 / 2500`), strictly loses to `majority 5` at
`δ = 1 / 10` (gap `-99 / 25000`), and ties `majority 5` at `δ = 1 / 2`. -/
example :
    IsPTF 1 (weightedMajorityCounterexample 1) ∧
    noiseSensitivity (2 / 5) (majority 5) <
      noiseSensitivity (2 / 5) (weightedMajorityCounterexample 1) ∧
    noiseSensitivity (1 / 10) (weightedMajorityCounterexample 1) <
      noiseSensitivity (1 / 10) (majority 5) ∧
    noiseSensitivity (1 / 2) (weightedMajorityCounterexample 1) =
      noiseSensitivity (1 / 2) (majority 5) := by
  refine ⟨isPTF_one_weightedMajorityCounterexample 1, ?_, ?_, ?_⟩
  · have h := noiseSensitivity_weightedMajorityCounterexample_one_sub_majority (2 / 5)
    linarith
  · have h := noiseSensitivity_weightedMajorityCounterexample_one_sub_majority (1 / 10)
    linarith
  · have h := noiseSensitivity_weightedMajorityCounterexample_one_sub_majority (1 / 2)
    linarith

/-- Non-existence of a universal LTF maximizer in dimension `n = 5` (`k = 1`): in particular,
`majority 5` cannot maximize `NS_δ` over all 5-bit LTFs uniformly across `(0, 1 / 2)`. -/
example :
    ¬ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ g : BooleanFunction 5, IsPTF 1 g →
      noiseSensitivity δ g ≤ noiseSensitivity δ (majority 5) := fun h =>
  not_exists_universal_maximizer_isPTF_one (k := 1) le_rfl
    ⟨majority 5, isPTF_one_threshold 5 3, h⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.PeresSharpGlobal
