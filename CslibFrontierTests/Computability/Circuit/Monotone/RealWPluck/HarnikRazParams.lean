/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams

/-!
# Tests for `RealWPluck.HarnikRazParams`

Concrete checks for `prop_hr_parameters_sound`, `hrR_ge_two`, `hrQ_ge_eight_mul_hrR`,
`hrN_ge_self`, `hrN_strictMono_from`, `hrEll_hrN`, `mem_padToN_iff_lt`,
`not_mem_padToN_of_ge`, `padToN_subset_iff`, `padToN_nonempty`, `evalWire_gate_eq_evalPrefix`,
and `evalPrefix_succ_last`.
-/

public section

namespace CslibFrontierTests.RealWPluckHarnikRazParams

open Cslib.Circuits.Monotone.RealWPluck

/-- Parameter lower bounds, `prop_hr_parameters_sound`, strict monotonicity, and `hrEll_hrN`
at `k = 2, ℓ = 10` (plus `hrR_ge_two` at the sharp boundary `ℓ = 1`). -/
example :
    2 ≤ hrR 2 1 ∧
      8 * hrR 2 10 ≤ hrQ 2 10 ∧
      10 ≤ hrN 2 10 ∧
      hrN 2 10 < hrN 2 11 ∧
      hrEll 2 (hrN 2 10) = 10 := by
  have _ := prop_hr_parameters_sound (k := 2) (ℓ := 10) (by decide) (le_refl _)
  exact ⟨hrR_ge_two (by decide),
    hrQ_ge_eight_mul_hrR (by decide),
    hrN_ge_self (by decide) (by decide),
    hrN_strictMono_from (by decide) (le_refl _) (by decide),
    hrEll_hrN (by decide) (le_refl _)⟩

/-- `padToN` membership, dummy-coordinate exclusion, subset reflection, and nonemptiness
on `Fin 2 × Fin 3` embedded into `Fin 8`. -/
example :
    (⟨1, by decide⟩ : Fin 8) ∈ padToN (m := 2) (q := 3) 8 {(0, 1)} ∧
      (⟨6, by decide⟩ : Fin 8) ∉ padToN (m := 2) (q := 3) 8 {(0, 1)} ∧
      (padToN (m := 2) (q := 3) 8 {(0, 1)} ⊆ padToN (m := 2) (q := 3) 8 {(0, 1), (1, 2)} ↔
        ({(0, 1)} : Finset (Fin 2 × Fin 3)) ⊆ {(0, 1), (1, 2)}) ∧
      (padToN (m := 2) (q := 3) 8 {(0, 1)}).Nonempty := by
  refine ⟨?_, not_mem_padToN_of_ge _ ⟨6, by decide⟩ (by decide),
    padToN_subset_iff (by decide) (by decide) _ _,
    padToN_nonempty (by decide) ⟨(0, 1), by simp⟩⟩
  rw [mem_padToN_iff_lt (by decide) _ ⟨1, by decide⟩ (by decide)]
  simp

/-- `evalWire_gate_eq_evalPrefix` and `evalPrefix_succ_last` on a 1-gate `max` circuit. -/
example :
    let C : MonotoneRealCircuit 2 2 1 :=
      { gateFn := fun _ v => max (v 0) (v 1)
        gateMono := fun _ _ _ hab => max_le_max (hab 0) (hab 1)
        gateIn := fun _ j => if j = 0 then Wire.input 0 else Wire.input 1
        out := Wire.gate 0 }
    C.evalWire {0} (g := 1) (by decide) (Wire.gate ⟨0, by decide⟩) =
        C.evalPrefix {0} 1 (by decide) ⟨0, by decide⟩ ∧
      C.evalPrefix {0} 1 (by decide) ⟨0, by decide⟩ = 1 := by
  intro C
  refine ⟨evalWire_gate_eq_evalPrefix C {0} (by decide) ⟨0, by decide⟩, ?_⟩
  rw [evalPrefix_succ_last C {0} (by decide)]
  simp [C, MonotoneRealCircuit.evalWire]

end CslibFrontierTests.RealWPluckHarnikRazParams
