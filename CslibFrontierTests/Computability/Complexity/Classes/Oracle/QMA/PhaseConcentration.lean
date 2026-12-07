/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration

/-!
# Tests for `PhaseConcentration`

Non-vacuous concrete witnesses exercising `exists_phaseState_forall_witness_acceptProb_close` and
`aaronson_kuperberg_query_witness_tradeoff`.
-/

public section

namespace CslibFrontierTests.OracleQMAPhaseConcentration

open Cslib.Quantum

/-- Non-vacuous witness of `exists_phaseState_forall_witness_acceptProb_close` at `n = 9`, `m = 0`,
`T = 1`, `ε = 1 / 3` (`32 * 1^2 * 1 = 32 < (1 / 9) * 512`): a 1-query 9-qubit circuit cannot
distinguish all 9-qubit Boolean phase-state reflections from the identity oracle by `1 / 3`. -/
example :
    let qCircuit : UnitaryOracleCircuit := [.query ⟨false, none, List.range 9⟩]
    ∃ f : (Fin 9 → Bool) → Bool,
      ∀ _ : Fin 0 → Bool,
        |measureProb ((UnitaryOracleCircuit.toCircuit 9
              (plantReflection (fun _ => 1) 9 (phaseState f) (norm_phaseState f)) qCircuit).eval
              (ket (fun _ => false))) (accepting 9) -
          measureProb ((UnitaryOracleCircuit.toCircuit 9 (fun _ => 1) qCircuit).eval
              (ket (fun _ => false))) (accepting 9)| < (1 / 3 : ℝ) := by
  intro qCircuit
  have hwf : ∀ g ∈ qCircuit, g.WellFormed 9 := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨List.nodup_range, fun w hw => List.mem_range.mp hw, fun _ h => by cases h⟩
  have hcnt : qCircuit.queryCountAt 9 = 1 := by decide
  refine exists_phaseState_forall_witness_acceptProb_close (V := fun _ => 1) rfl qCircuit hwf
    (fun _ => ket (fun _ => false)) (fun _ => norm_ket _) (by norm_num) ?_
  rw [hcnt]
  norm_num

/-- Instantiation of `aaronson_kuperberg_query_witness_tradeoff` at `ε = 1 / 3` on a general
well-formed unitary-oracle circuit: distinguishing every `n`-qubit Boolean phase-state reflection
from `I` with an `m`-bit classical witness forces `2^n ≤ 288 * T^2 * (m + 1)`. -/
example {W n m : ℕ} (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed W)
    (init : (Fin m → Bool) → Qubits W) (hinit : ∀ y, ‖init y‖ = 1)
    (hdist : ∀ f : (Fin n → Bool) → Bool, ∃ y : Fin m → Bool,
      (1 / 3 : ℝ) ≤ |measureProb ((UnitaryOracleCircuit.toCircuit W
              (plantReflection (fun _ => 1) n (phaseState f) (norm_phaseState f)) codes).eval
              (init y)) (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W (fun _ => 1) codes).eval (init y))
            (accepting W)|) :
    (2 : ℝ) ^ n ≤ 288 * (codes.queryCountAt n : ℝ) ^ 2 * (m + 1 : ℝ) := by
  have h := aaronson_kuperberg_query_witness_tradeoff (V := fun _ => 1) rfl codes hcodes init hinit
    (by norm_num : (0 : ℝ) < 1 / 3) hdist
  linarith

end CslibFrontierTests.OracleQMAPhaseConcentration
