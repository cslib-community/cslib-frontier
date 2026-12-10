/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP
import Mathlib.Tactic.NormNum

/-!
# Tests for Chen–Tell depth–wire bootstrapping and Toeplitz schedule LP

Concrete numerical checks for the IPS97 Fibonacci schedule (`optVal`, `optSchedule`,
`dualMultiplier`, `toeplitzOp`) and geometric-weight characteristic root bounds, plus non-vacuous
instantiations of Chen–Tell depth–wire bootstrapping on `parity` (`d = 2`) and `PUnit` (`C₀ = 0`).
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Threshold.BootstrappingAndLP

open Filter Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Threshold.ToeplitzLP

/-! ### IPS97 Fibonacci schedule and geometric characteristic root bounds -/

example :
    optVal 1 ipsAlpha 2 = 1 / 2 ∧
    optVal 1 ipsAlpha 3 = 1 / 4 ∧
    optSchedule ipsAlpha 3 ⟨0, by decide⟩ = 1 / 4 ∧
    optSchedule ipsAlpha 3 ⟨1, by decide⟩ = 1 / 2 ∧
    dualMultiplier ipsAlpha 3 ⟨0, by decide⟩ = 1 / 2 ∧
    dualMultiplier ipsAlpha 3 ⟨1, by decide⟩ = 1 / 4 ∧
    (∀ ℓ : Fin 3, toeplitzOp 1 ipsAlpha (optSchedule ipsAlpha 3) ℓ = 1 / 4) ∧
    (17 / 8 : ℝ) < abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg
      one_lt_geomWeight_zero 2 (by decide) ∧
    abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg
      one_lt_geomWeight_zero 2 (by decide) < 35 / 16 := by
  have hfib2 : Nat.fib 2 = 1 := by decide
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib4 : Nat.fib 4 = 3 := by decide
  have hfib5 : Nat.fib 5 = 5 := by decide
  have hval2 : optVal 1 ipsAlpha 2 = 1 / 2 := by
    have h := optVal_ipsAlpha (d := 3) (by decide); rw [hfib4] at h; norm_num at h; exact h
  have hval3 : optVal 1 ipsAlpha 3 = 1 / 4 := by
    have h := optVal_ipsAlpha (d := 4) (by decide); rw [hfib5] at h; norm_num at h; exact h
  have hgeom := abelCharRoot_geom_bounds (k := 2) (by decide)
  refine ⟨hval2, hval3, ?_, ?_, ?_, ?_, fun ℓ => by rw [toeplitzOp_optSchedule, hval3],
    by linarith [hgeom.1], by linarith [hgeom.2]⟩
  · have h := optSchedule_ipsAlpha (d := 4) (by decide) ⟨0, by decide⟩
    simp only [hfib3, hfib5] at h; norm_num at h; exact h
  · have h := optSchedule_ipsAlpha (d := 4) (by decide) ⟨1, by decide⟩
    simp only [hfib4, hfib5] at h; norm_num at h; exact h
  · have h := dualMultiplier_ipsAlpha (d := 4) (by decide) ⟨0, by decide⟩
    simp only [hfib3, hfib5] at h; norm_num at h; exact h
  · have h := dualMultiplier_ipsAlpha (d := 4) (by decide) ⟨1, by decide⟩
    simp only [hfib2, hfib5] at h; norm_num at h; exact h

/-! ### Chen–Tell bootstrapping instantiations (`parity` at `d = 2` and `PUnit` with `C₀ = 0`) -/

example :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (parity n)) ∧
        D.depth ≤ 15 ∧
        (D.totalFanIn : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3)) ∧
    (let encUnit : PUnit ↪ BitString 1 := ⟨fun _ _ => false, fun _ _ _ => rfl⟩
     ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
       ∃ D : Circuit Threshold.signature n 1,
         D.Computes Threshold.interpretation (single ((groupWordLanguage encUnit).slice n)) ∧
         D.depth ≤ d * 3 + 2 ∧
         (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (((2 : ℝ) / (2 - 1)) ^ d - 1))) := by
  constructor
  · obtain ⟨C, hC, htrade⟩ := Threshold.exists_parity_depth_wire_tradeoff
    refine ⟨C * 2, by positivity, ?_⟩
    filter_upwards [htrade 2 (by decide)] with n ⟨D, hDc, hDd, hDw⟩
    have hexp : (1 : ℝ) + 1 / ((2 : ℝ) ^ (2 : ℕ) - 1) = (4 : ℝ) / 3 := by norm_num
    rw [hexp] at hDw
    exact ⟨D, hDc, hDd, by simpa only [Nat.cast_ofNat] using hDw⟩
  · intro encUnit
    refine exists_depth_wire_tradeoff_groupWordLanguage (G := PUnit) le_rfl encUnit
      (k := 2) (d₀ := 1) (C₀ := 0) le_rfl ?_
    filter_upwards with m
    refine ⟨Circuit.oneGate (σ := Threshold.signature) (.threshold 0 0) Fin.elim0, ?_,
      (Circuit.depth_oneGate _ _).le, ?_⟩
    · intro x; funext o
      rw [Subsingleton.elim o 0, Circuit.eval_oneGate, Threshold.interpretation_threshold,
        threshold_zero_right, single_apply, Eq.comm, slice_groupWordLanguage_eq_true_iff]
    · have h0 : (Circuit.oneGate (σ := Threshold.signature) (n := m) (.threshold 0 0)
          Fin.elim0).totalFanIn = 0 :=
        Circuit.cost_program_oneGate (σ := Threshold.signature) (.threshold 0 0) Fin.elim0
          Threshold.signature.Arity
      simp [h0]

end CslibFrontierTests.Computability.Circuit.Boolean.Threshold.BootstrappingAndLP
