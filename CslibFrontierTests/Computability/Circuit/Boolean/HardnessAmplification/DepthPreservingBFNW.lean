/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Runtime-scoping witnesses for `HasIOSubexpDetCAPPAt`

Checks both positive and negative runtime-scoping behavior of the lifted `∀ᶠ m in atTop` bound in
`Cslib.Complexity.HasIOSubexpDetCAPPAt`:
* the constant-`0` estimator satisfies `HasIOSubexpDetCAPPAt` globally with `T := 0` on the
  non-vacuous class of unsatisfiable De Morgan circuits;
* a time function exceeding `2 ^ Nat.nthRoot 2 m` on odd arities fails the lifted `∀ᶠ m in atTop`
  runtime bound on `c.size ≤ 1` for every constant `C₀`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM

private theorem constFalse_size_and_satCount (m : ℕ) :
    let c : Circuit Boolean.signature m 1 :=
      Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0
    c.size ≤ 1 ∧ c.satCount Boolean.interpretation = 0 := by
  refine ⟨le_rfl, ?_⟩
  rw [Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  simp [Circuit.eval_oneGate, Boolean.interpretation]

/-- Positive witness: the constant-`0` estimator satisfies `HasIOSubexpDetCAPPAt` globally on the
non-vacuous class of unsatisfiable De Morgan circuits. -/
example :
    (∀ m, ∃ c : Circuit Boolean.signature m 1, c.satCount Boolean.interpretation = 0) ∧
    HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp
      (fun _ c => c.satCount Boolean.interpretation = 0) := by
  refine ⟨fun m => ⟨_, (constFalse_size_and_satCount m).2⟩, fun r _ => ?_⟩
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const
    (encIn := Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1)
    (encOut := encRat) (0 : ℚ)
  let K := max c (encRat (0 : ℚ)).length
  have hO : ComputableInOWithOutput (fun _ : Σ n, Circuit Boolean.signature n 1 => (0 : ℚ))
      (Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1) encRat
      (fun _ => 0) (fun _ => 0) :=
    ⟨K, hc.mono (fun _ => by dsimp only [K]; omega) (fun _ => Nat.zero_le _),
      fun _ => by dsimp only [K]; omega⟩
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, hO,
    Filter.Eventually.of_forall fun _ _ _ => Nat.zero_le _,
    (Filter.eventually_ge_atTop 0).frequently.mono fun m _ c hsat => ?_⟩
  rw [hsat, Nat.cast_zero, zero_div, sub_zero, abs_zero]
  norm_num

/-- Negative witness: a time function exceeding `2 ^ Nat.nthRoot 2 m` on all odd arities fails the
lifted `∀ᶠ m in atTop` runtime bound on `c.size ≤ 1` for every constant `C₀`. -/
example :
    ∀ C₀ : ℕ, ¬ (∀ᶠ m : ℕ in Filter.atTop, ∀ c : Circuit Boolean.signature m 1, c.size ≤ 1 →
      (if m % 2 = 1 then 2 ^ (m + 1) else 0) ≤ C₀ * 2 ^ Nat.nthRoot 2 m + C₀) := by
  intro C₀ h
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 h
  set k := max (C₀ + 4) M₀
  set m := 2 * k ^ 2 + 1
  have hk4 : 4 ≤ k := by omega
  have hm_ge : M₀ ≤ m := by
    have hM0k : M₀ ≤ k := le_max_right _ _
    dsimp only [m]
    nlinarith
  have hm_odd : m % 2 = 1 := by omega
  have hbd := hM₀ m hm_ge (Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0)
    (constFalse_size_and_satCount m).1
  simp only [hm_odd, ↓reduceIte] at hbd
  have hnr_le : Nat.nthRoot 2 m ≤ 2 * k := by
    by_contra! hgt
    have hsq : (2 * k + 1) ^ 2 ≤ m := (Nat.le_nthRoot_iff (by decide)).1 hgt
    dsimp only [m] at hsq
    nlinarith
  have hpow_le : 2 ^ Nat.nthRoot 2 m ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right Nat.two_pos hnr_le
  have hC0_le : C₀ + 1 ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  have hupper : C₀ * 2 ^ Nat.nthRoot 2 m + C₀ ≤ 2 ^ (3 * k) := by
    have hC0_le2 : C₀ ≤ 2 ^ (2 * k) :=
      le_trans (by omega) (hC0_le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    have h1 : C₀ * 2 ^ Nat.nthRoot 2 m + C₀ ≤ (C₀ + 1) * 2 ^ (2 * k) := by
      have hmul := Nat.mul_le_mul_left C₀ hpow_le
      linarith
    have h2 : (C₀ + 1) * 2 ^ (2 * k) ≤ 2 ^ k * 2 ^ (2 * k) := Nat.mul_le_mul_right _ hC0_le
    have h3 : 2 ^ k * 2 ^ (2 * k) = 2 ^ (3 * k) := by
      rw [← pow_add, show k + 2 * k = 3 * k by omega]
    omega
  have hlt : 2 ^ (3 * k) < 2 ^ (m + 1) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by dsimp only [m]; nlinarith)
  omega

end CslibFrontierTests.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW
