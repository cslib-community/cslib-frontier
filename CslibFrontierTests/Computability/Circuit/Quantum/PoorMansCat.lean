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

/-- Concrete `b = 2` register encoding/decoding and `p = 3` shifted cat state properties. -/
example :
    bitsToNat (natToBits 2 2) = 2 ∧
    bitsToNat (fun _ : Fin 2 => false) = 0 ∧
    decodeRegs (encodeRegs 2 2 ![1, 2]) 0 = 1 ∧
    decodeRegs (encodeRegs 2 2 ![1, 2]) 1 = 2 ∧
    ‖pGHzState 3 3 (by omega)‖ = 1 ∧
    ‖shiftedCatState 3 3 ![0, 1, 2]‖ = 1 :=
  ⟨bitsToNat_natToBits (by omega), bitsToNat_zero 2,
   decodeRegs_encodeRegs ![1, 2] (fun i => by fin_cases i <;> decide) 0,
   decodeRegs_encodeRegs ![1, 2] (fun i => by fin_cases i <;> decide) 1,
   norm_pGHzState 3 3 (by omega) (by omega),
   norm_shiftedCatState 3 3 (by omega) (by omega) ![0, 1, 2]⟩

/-- Concrete Round-1 depth-3 poor man's `3`-cat preparation on `n = 3` data registers: circuit
depth, wire disjointness, arity bound, exact uniform bond probability, and out-of-range zero
probability. -/
example :
    let z : Fin 2 → Fin 3 := ![1, 2]
    let wBad : Fin (2 * Nat.clog 2 3) → Bool := encodeRegs 2 (Nat.clog 2 3) ![3, 0]
    (poorMansCatLayeredCircuit 3 3 (by omega)).length = 3 ∧
    (∀ L ∈ poorMansCatLayeredCircuit 3 3 (by omega), IsDisjointLayer L) ∧
    (∀ L ∈ poorMansCatLayeredCircuit 3 3 (by omega), ∀ g ∈ L, g.arity ≤ 2 * Nat.clog 2 3) ∧
    measureProb (Circuit.run (poorMansCatCircuit 3 3 (by omega)) (fun _ => false))
      (Finset.univ.filter fun u =>
        u ∘ catBondEmb 3 3 = encodeRegs 2 (Nat.clog 2 3) fun j => (z j).val) =
      ((3 : ℝ) ^ 2)⁻¹ ∧
    measureProb (Circuit.run (poorMansCatCircuit 3 3 (by omega)) (fun _ => false))
      (Finset.univ.filter fun u => u ∘ catBondEmb 3 3 = wBad) = 0 := by
  intro z wBad
  refine ⟨poorMansCatLayeredCircuit_depth 3 3 (by omega),
    poorMansCatLayeredCircuit_disjoint 3 3 (by omega),
    poorMansCatLayeredCircuit_arity 3 3 (by omega),
    poorMansCat_bondProb_eq 3 3 (by omega) (by omega) z,
    poorMansCat_bondProb_outOfRange 3 3 (by omega) (by omega) wBad ⟨0, ?_⟩⟩
  have hdec : decodeRegs wBad 0 = 3 :=
    decodeRegs_encodeRegs ![3, 0] (fun i => by fin_cases i <;> decide) 0
  omega

/-- Concrete Round-2 depth-2 phase-QFT parity readout for `p = 2, n = 3` on a weight-2 input:
measuring data parity succeeds with exact probability `1` for `false` and `0` for `true`. -/
example :
    let φ : Fin 2 → ℂ := fun a => if a = 0 then 1 else -1
    have hφ : ∀ a, ‖φ a‖ = 1 := fun a => by fin_cases a <;> simp [φ]
    let x : Cslib.BitString 3 := ![true, false, true]
    (catPhaseQftLayeredCircuit 2 3 (by omega) φ hφ).length = 2 ∧
    (∀ L ∈ catPhaseQftLayeredCircuit 2 3 (by omega) φ hφ, IsDisjointLayer L) ∧
    (∀ L ∈ catPhaseQftLayeredCircuit 2 3 (by omega) φ hφ, ∀ g ∈ L, g.arity ≤ 1 + Nat.clog 2 2) ∧
    measureProb
      (Circuit.eval (catPhaseQftCircuit 2 3 (by omega) φ hφ)
        (tensorInputState x (shiftedCatState 2 3 (fun _ => 0))))
      (Finset.univ.filter fun u =>
        Cslib.parity 3 (fun i =>
          (u ∘ round2DataEmb 2 3) (regEmb 3 (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)) =
          false) = 1 := by
  intro φ hφ x
  refine ⟨catPhaseQftLayeredCircuit_depth 2 3 (by omega) φ hφ,
    catPhaseQftLayeredCircuit_disjoint 2 3 (by omega) φ hφ,
    catPhaseQftLayeredCircuit_arity 2 3 (by omega) φ hφ, ?_⟩
  rw [catPhaseQft_two_measure_parity 3 (by omega) φ hφ (fun _ => 0) 0 x (fun _ _ => rfl) false]
  have hw : Cslib.BitString.weight x = 2 := by decide
  rw [hw]
  have h0 : φ 0 = 1 := rfl
  have h1 : φ 1 = -1 := rfl
  rw [h0, h1]
  norm_num

end CslibFrontierTests.Computability.Circuit.Quantum.PoorMansCat
