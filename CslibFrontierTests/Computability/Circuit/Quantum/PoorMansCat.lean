/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.PoorMansCat`

Strict-`module` client tests exercising binary register encoding, shifted `p`-cat states, the
Round-1 depth-3 poor man's `p`-cat preparation circuit, and the Round-2 depth-2 coherent
phase-QFT readout circuit.
-/

namespace CslibFrontierTests.Computability.Circuit.Quantum.PoorMansCat

open Cslib.Quantum

/-- Concrete Round-1 out-of-range zero-probability boundary witness on `n = 3, p = 3`. -/
example :
    let wBad : Fin (2 * Nat.clog 2 3) → Bool := encodeRegs 2 (Nat.clog 2 3) ![3, 0]
    measureProb (Circuit.run (poorMansCatCircuit 3 3 (by omega)) (fun _ => false))
      (Finset.univ.filter fun u => u ∘ catBondEmb 3 3 = wBad) = 0 := by
  intro wBad
  refine poorMansCat_bondProb_outOfRange 3 3 (by omega) (by omega) wBad ⟨0, ?_⟩
  have hdec : decodeRegs wBad 0 = 3 :=
    decodeRegs_encodeRegs ![3, 0] (fun i => by fin_cases i <;> decide) 0
  omega

/-- Concrete Round-2 depth-2 phase-QFT parity readout for `p = 2, n = 3` on a weight-2 input:
measuring data parity succeeds with exact probability `1` for `false`. -/
example :
    let φ : Fin 2 → ℂ := fun a => if a = 0 then 1 else -1
    have hφ : ∀ a, ‖φ a‖ = 1 := fun a => by fin_cases a <;> simp [φ]
    let x : Cslib.BitString 3 := ![true, false, true]
    measureProb
      (Circuit.eval (catPhaseQftCircuit 2 3 (by omega) φ hφ)
        (tensorInputState x (shiftedCatState 2 3 (fun _ => 0))))
      (Finset.univ.filter fun u =>
        Cslib.parity 3 (fun i =>
          (u ∘ round2DataEmb 2 3) (regEmb 3 (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)) =
          false) = 1 := by
  intro φ hφ x
  rw [catPhaseQft_two_measure_parity 3 (by omega) φ hφ (fun _ => 0) 0 x (fun _ _ => rfl) false]
  have hw : Cslib.BitString.weight x = 2 := by decide
  rw [hw]
  have h0 : φ 0 = 1 := rfl
  have h1 : φ 1 = -1 := rfl
  rw [h0, h1]
  norm_num

end CslibFrontierTests.Computability.Circuit.Quantum.PoorMansCat
