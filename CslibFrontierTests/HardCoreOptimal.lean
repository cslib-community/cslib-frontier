/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.HardCore.Optimal
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.RandomFunction
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Foundations.Data.Nat.Power

/-! Full-cube optimal-density hard-core measure variant and conditional set corollary: the
hypotheses of the measure and set variants hold together for a random function, and a function that
is easy on more than a `1 - (1 / 2 - ε) δ` fraction of the inputs has no hard-core measure of
density `δ`, so hardness `δ / 2` cannot be relaxed beyond the advantage. -/

namespace CslibFrontierTests.HardCoreOptimal

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

private theorem randomFunction_hard_two_pow_40 {n : ℕ} (hn : 400 ≤ n) :
    ∃ f : BooleanFunction n, ∃ S : ℕ, 2 ^ 40 ≤ S ∧
      ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 3 / 4 := by
  obtain ⟨f, S, hS, hf⟩ := exists_forall_complexity_le_card_agree_lt hn
  have h40 : (2 : ℝ) ^ (40 : ℝ) ≤ 2 ^ ((n : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 40 * 10 ≤ n))
  have hS' : (2 : ℝ) ^ 40 ≤ S := by
    rw [show (2 : ℝ) ^ 40 = 2 ^ ((40 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    exact_mod_cast h40.trans hS
  refine ⟨f, S, by exact_mod_cast hS', fun g hg => ?_⟩
  have h := hf g hg
  have hS4 : (1 : ℝ) / S ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) hS')
  linarith

/-- **The hypotheses hold together (measure form).** On `n ≥ 400` bits, a random function is hard
on average for some size `S ≥ 2 ^ (n / 10) ≥ 2 ^ 40` (`exists_forall_complexity_le_card_agree_lt`),
so every function of complexity at most `S` agrees with it on at most a `3 / 4 = 1 - δ / 2`
fraction of the inputs for `δ = 1 / 2`. With `ε = 1 / 4` and `k = 16` samples (`4 ε² δ² k = 1`),
it has a hard-core measure of density `1 / 2` and advantage `1 / 4` against circuits of size
`(S - 578) / 16 ≥ 2 ^ 35`. Hardness `1 / 4` gives only density `1 / 4` in Impagliazzo's form
`exists_isHardCoreMeasure`. -/
example {n : ℕ} (hn : 400 ≤ n) : ∃ f : BooleanFunction n, ∃ s : ℕ, 2 ^ 35 ≤ s ∧
    ∃ M, IsHardCoreMeasure f s (1 / 2) (1 / 4) M := by
  obtain ⟨f, S, hSn, hf⟩ := randomFunction_hard_two_pow_40 hn
  refine ⟨f, (S - (2 + 16 * (2 * (16 + 2)))) / 16, by omega, ?_⟩
  exact exists_isHardCoreMeasure_optimal_of_le (k := 16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by omega) fun g hg => by linarith [hf g hg]

/-- **The hypotheses hold together (set form).** On `n ≥ 400` bits, the same random function `f`
satisfies both the `3 / 4`-agreement hardness bound and the counting condition for `s = 2 ^ 33`,
`δ = 1 / 2`, `ε = 1 / 8`, `γ = 1 / 16`, `k = 64` (`4 ε² δ² k = 1`), yielding a hard-core set of
density `1 / 2` and nontrivial advantage `ε + 2 γ = 1 / 4 < 1 / 2` against circuits of size
`2 ^ 33`. -/
example {n : ℕ} (hn : 400 ≤ n) :
    ∃ f : BooleanFunction n, ∃ H, IsHardCoreSet f (2 ^ 33) (1 / 2) (1 / 8 + 2 * (1 / 16)) H := by
  obtain ⟨f, S, hSn, hf⟩ := randomFunction_hard_two_pow_40 hn
  have hL : computableFunctionsLogBound n (2 ^ 33) + 1 ≤ 2 ^ 70 * n := by
    have hp := computableFunctionsLogBound_le_poly n (2 ^ 33)
    nlinarith
  have hexpN : 2 ^ 82 * n ≤ 2 ^ n := by
    have hw : 2 * (n - 82) < 2 ^ (n - 82) := Nat.two_mul_lt_two_pow (by omega)
    calc 2 ^ 82 * n ≤ 2 ^ 82 * 2 ^ (n - 82) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hLt : (computableFunctionsLogBound n (2 ^ 33) : ℝ) + 1 < (2 : ℝ) ^ n / 2048 := by
    have hnat : 4096 * (computableFunctionsLogBound n (2 ^ 33) + 1) ≤ 2 ^ n :=
      (Nat.mul_le_mul_left 4096 hL).trans
        ((show 4096 * (2 ^ 70 * n) = 2 ^ 82 * n by ring).le.trans hexpN)
    have hreal : (4096 : ℝ) * ((computableFunctionsLogBound n (2 ^ 33) : ℝ) + 1) ≤
        (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  refine ⟨f, exists_isHardCoreSet_optimal (k := 64) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun g hg => ?_) ?_⟩
  · have h := hf g (hg.trans (by omega))
    linarith
  · have hC : ((computableFunctions n (2 ^ 33)).ncard : ℝ) + 1 ≤
        (2 : ℝ) ^ (computableFunctionsLogBound n (2 ^ 33) + 1) := by
      have hc : (computableFunctions n (2 ^ 33)).ncard ≤
          2 ^ computableFunctionsLogBound n (2 ^ 33) :=
        card_computableFunctions_le_two_pow n (2 ^ 33)
      have hc' : ((computableFunctions n (2 ^ 33)).ncard : ℝ) ≤
          (2 : ℝ) ^ computableFunctionsLogBound n (2 ^ 33) := by exact_mod_cast hc
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ computableFunctionsLogBound n (2 ^ 33) := by
        exact_mod_cast Nat.one_le_two_pow
      rw [pow_succ (2 : ℝ) (computableFunctionsLogBound n (2 ^ 33))]
      linarith
    have h2e : (2 : ℝ) ^ (computableFunctionsLogBound n (2 ^ 33) + 1) ≤
        Real.exp (computableFunctionsLogBound n (2 ^ 33) + 1 : ℝ) := by
      calc (2 : ℝ) ^ (computableFunctionsLogBound n (2 ^ 33) + 1)
          ≤ Real.exp 1 ^ (computableFunctionsLogBound n (2 ^ 33) + 1) := by
            gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
        _ = Real.exp (computableFunctionsLogBound n (2 ^ 33) + 1 : ℝ) := by
            rw [← Real.exp_natCast_mul, mul_one]; push_cast; rfl
    have harg : -2 * (1 / 16 * (1 / 2) * (1 - 1 / 2) : ℝ) ^ 2 * 2 ^ n = -(2 ^ n / 2048) := by
      ring
    rw [harg]
    calc (((computableFunctions n (2 ^ 33)).ncard : ℝ) + 1) * Real.exp (-(2 ^ n / 2048))
        ≤ Real.exp (computableFunctionsLogBound n (2 ^ 33) + 1 : ℝ) *
            Real.exp (-(2 ^ n / 2048)) := by gcongr; exact hC.trans h2e
      _ = Real.exp ((computableFunctionsLogBound n (2 ^ 33) + 1 : ℝ) - 2 ^ n / 2048) := by
            rw [← Real.exp_add, sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

/-- **Sharpness.** AND on two bits is true on one input, so the constant `false` errs on a quarter
of the inputs: hardness is at most `1 / 4`, below `δ / 2 = 3 / 10` for `δ = 3 / 5`. A hard-core
measure of density `3 / 5` and advantage `1 / 20` against circuits with one gate would certify
hardness `(1 / 2 - 1 / 20) (3 / 5) = 27 / 100` (`IsHardCoreMeasure.mul_le_card_ne`), so there is
none. -/
example (M : BitString 2 → ℝ) :
    ¬IsHardCoreMeasure (fun x : BitString 2 => x 0 && x 1) 1 (3 / 5) (1 / 20) M := by
  intro hM
  have h := hM.mul_le_card_ne (by norm_num) (g := fun _ => false) (by rw [complexity_const])
  have hcount : #{x : BitString 2 | (fun _ => false) x ≠ (x 0 && x 1)} = 1 := by decide
  rw [hcount] at h
  norm_num at h

end CslibFrontierTests.HardCoreOptimal
