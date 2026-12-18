/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.EdgeSlicing.ParityCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.GoldenRatioParity

/-!
# Depth-two parity: the wire complexity is `n²` up to a logarithm

Prototype. Combines the lower bound `mul_le_wireCount_of_computes_parity_of_depth_le_two`
(Wang–Zhang edge slicing + Paturi–Saks Lemma 1) with the Paturi–Saks construction
`exists_goldenRatio_parity_circuit` at depth `2` (`F₃ - 1 = 1`, so the exponent is `2`).
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

/-- Some depth-two weighted threshold circuit computes parity on `m` bits with at most `132 m²`
active wires. -/
theorem exists_parity_depth_le_two_wireCount_le (m : ℕ) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧ C.depth ≤ 2 ∧
      (C.wireCount : ℝ) ≤ 132 * (m : ℝ) ^ 2 := by
  obtain ⟨C, hC, hd, hw⟩ := exists_goldenRatio_parity_circuit (D := 2) (m := m) le_rfl
  refine ⟨C, hC, hd, ?_⟩
  have hfib : (Nat.fib (2 + 1) : ℝ) = 2 := by norm_num [Nat.fib_add_two]
  have hexp : (1 : ℝ) + 1 / ((Nat.fib (2 + 1) : ℝ) - 1) = 2 := by rw [hfib]; norm_num
  rw [hexp] at hw
  have h2 : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 := by
    exact_mod_cast Real.rpow_natCast (m : ℝ) 2
  rw [h2] at hw
  have h66 : (66 : ℝ) * ((2 : ℕ) : ℝ) = 132 := by norm_num
  rw [h66] at hw
  exact hw

/-- **Depth-two parity is `Θ̃(n²)` in wires.** On `N + 1` bits some depth-two circuit computes
parity with at most `132 (N + 1)²` wires, and every depth-two circuit computing parity has
`(N + 1) N ≤ 2 (20 ⌊log₃ N⌋ + 8) · wireCount`. -/
theorem parity_depth_two_wireCount_tight (N : ℕ) :
    (∃ C : Circuit signature (N + 1) 1,
      C.Computes interpretation (single (parity (N + 1))) ∧ C.depth ≤ 2 ∧
      (C.wireCount : ℝ) ≤ 132 * ((N + 1 : ℕ) : ℝ) ^ 2) ∧
    ∀ C : Circuit signature (N + 1) 1,
      C.Computes interpretation (single (parity (N + 1))) → C.depth ≤ 2 →
      (N + 1) * N ≤ 2 * (20 * Nat.log 3 N + 8) * C.wireCount :=
  ⟨exists_parity_depth_le_two_wireCount_le (N + 1),
    fun C hC hd => mul_le_wireCount_of_computes_parity_of_depth_le_two C hC hd⟩

end Cslib.Circuits.Boolean.WeightedThreshold
