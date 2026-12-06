/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping

/-!
# Tests for Chen–Tell depth–wire bootstrapping

Ordinary-`import` client checks exercising:

* Concrete `Threshold.totalFanIn_parityCircuit_le` check on `Threshold.parityCircuit 4`.
* Unconditional non-vacuous instantiation on `parity` (`Multiplicative (ZMod 2)`, `k = 2`) at
  concrete depths `d = 2` (`O(n ^ (4 / 3))` wires) and `d = 3` (`O(n ^ (8 / 7))` wires).
* Concrete non-vacuous instantiation of `exists_depth_wire_tradeoff_groupWordLanguage` on `PUnit`.
* Client signatures of `exists_depth_wire_tradeoff_s5WordLanguage`,
  `exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires`, and
  `TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound`.
-/

set_option linter.privateModule false

open Filter Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace CslibFrontierTests.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping

/-- Concrete wire-count witness on `Threshold.parityCircuit 4`. -/
example : (Threshold.parityCircuit 4).totalFanIn ≤ 24 :=
  (Threshold.totalFanIn_parityCircuit_le 4).trans (by decide)

/-- Concrete non-vacuous instantiation of Chen–Tell bootstrapping on `parity` at depth parameter
`d = 2`: depth-`≤ 15` threshold circuits with `O(n ^ (4 / 3))` wires. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (parity n)) ∧
        D.depth ≤ 15 ∧
        (D.totalFanIn : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  obtain ⟨C, hC, htrade⟩ := Threshold.exists_parity_depth_wire_tradeoff
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [htrade 2 (by decide)] with n ⟨D, hDc, hDd, hDw⟩
  refine ⟨D, hDc, hDd, ?_⟩
  have hexp : (1 : ℝ) + 1 / ((2 : ℝ) ^ (2 : ℕ) - 1) = (4 : ℝ) / 3 := by norm_num
  rw [hexp] at hDw
  simpa only [Nat.cast_ofNat] using hDw

/-- Concrete non-vacuous instantiation of Chen–Tell bootstrapping on `parity` at depth parameter
`d = 3`: depth-`≤ 21` threshold circuits with `O(n ^ (8 / 7))` wires. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (parity n)) ∧
        D.depth ≤ 21 ∧
        (D.totalFanIn : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 7) := by
  obtain ⟨C, hC, htrade⟩ := Threshold.exists_parity_depth_wire_tradeoff
  refine ⟨C * 3, by positivity, ?_⟩
  filter_upwards [htrade 3 (by decide)] with n ⟨D, hDc, hDd, hDw⟩
  refine ⟨D, hDc, hDd, ?_⟩
  have hexp : (1 : ℝ) + 1 / ((2 : ℝ) ^ (3 : ℕ) - 1) = (8 : ℝ) / 7 := by norm_num
  rw [hexp] at hDw
  simpa only [Nat.cast_ofNat] using hDw

/-- Concrete non-vacuous instantiation of `exists_depth_wire_tradeoff_groupWordLanguage` on the
trivial 1-element group (`PUnit`) with `w = 1`, `k = 2`, `d₀ = 1` (witnessing `C₀ = 0`). -/
example :
    let encUnit : PUnit ↪ BitString 1 := ⟨fun _ _ => false, fun _ _ _ => rfl⟩
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single ((groupWordLanguage encUnit).slice n)) ∧
        D.depth ≤ d * 3 + 2 ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (((2 : ℝ) / (2 - 1)) ^ d - 1)) := by
  intro encUnit
  refine exists_depth_wire_tradeoff_groupWordLanguage (G := PUnit) le_rfl encUnit
    (k := 2) (d₀ := 1) (C₀ := 0) le_rfl ?_
  filter_upwards with m
  refine ⟨Circuit.oneGate (σ := Threshold.signature) (.threshold 0 0) Fin.elim0, ?_, ?_, ?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0, Circuit.eval_oneGate, Threshold.interpretation_threshold,
      threshold_zero_right, single_apply, Eq.comm, slice_groupWordLanguage_eq_true_iff]
  · exact (Circuit.depth_oneGate _ _).le
  · have h0 : (Circuit.oneGate (σ := Threshold.signature) (n := m) (.threshold 0 0)
        Fin.elim0).totalFanIn = 0 :=
      Circuit.cost_program_oneGate (σ := Threshold.signature) (.threshold 0 0) Fin.elim0
        Threshold.signature.Arity
    simp [h0]

/-- Client check for the `s5WordLanguage` bootstrapping and separation headlines. -/
example :
    (∀ (k d₀ : ℕ) (C₀ : ℝ), 2 ≤ k →
      (∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
        D.Computes Threshold.interpretation (single (s5WordLanguage.slice m)) ∧
        D.depth ≤ d₀ ∧ (D.totalFanIn : ℝ) ≤ C₀ * (m : ℝ) ^ k) →
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
        ∃ D : Circuit Threshold.signature n 1,
          D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) ∧
          D.depth ≤ d * (d₀ + 2) + 2 ∧
          (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (((k : ℝ) / (k - 1)) ^ d - 1))) ∧
    (s5WordLanguage ∈ TC0Wires →
      ∃ (β : ℝ) (a : ℕ) (C : ℝ), 1 < β ∧ 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
        ∃ D : Circuit Threshold.signature n 1,
          D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) ∧
          D.depth ≤ a * d + a ∧
          (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (β ^ d - 1))) ∧
    ((∀ γ : ℝ, 1 < γ → ∀ᶠ D in atTop, ∀ C : ℝ, ∃ᶠ n in atTop,
      ∀ E : Circuit Threshold.signature n 1,
        E.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → E.depth ≤ D →
          C * (n : ℝ) ^ (1 + γ ^ (-(D : ℝ))) < E.totalFanIn) → TC0Wires ⊂ NC 1) :=
  ⟨fun _ _ _ hk hC => exists_depth_wire_tradeoff_s5WordLanguage hk hC,
    exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires,
    TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping
