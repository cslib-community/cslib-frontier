/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.CoherentUncompute
public import CslibFrontier.Computability.Circuit.Quantum.DyadicProbComp
public import CslibFrontier.Computability.Circuit.Quantum.MultiBitFromPPT
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleLift

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Concrete Boundary and Non-Vacuity Witnesses for Quantum-Oracle Regev Wire and Lift Layers

External `module` client verifying concrete boundary behavior, nontrivial mid-circuit channel
preservation, classical multi-bit `IsPPTOn` recovery, dyadic `ProbComp` simulation, and stateless
`q`-adic lifting / grid-target witnesses:

* `QuantumOracleWire`: `n = 0`/`m = 0` boundary lengths, `n = 2, q = 5, g = 2` sample packing
  round-trip, signed secret decoding modulo `q`, nontrivial mid-circuit channel event preservation,
  and exact classical `IsPPTOn` biased-coin recovery inside `UniformCircuitFamily`.
* `DyadicProbComp` / `MultiBitFromPPT`: dyadic amplitude representation and `ProbComp` simulation
  of the 1-qubit Hadamard circuit plus Hadamard coin-layer measurement uniformity.
* `RegevQuantumOracleLift`: concrete `qftGridTargetOfBits` encoding round-trip witness.
-/

public section

namespace CslibFrontierTests.Crypto.RegevQuantumOracle

open Cslib Cslib.Crypto Cslib.Crypto.LWE.TorusGrid Cslib.Probability Cslib.ProbComp Cslib.Quantum
open Cslib.Quantum.GateCode Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Fixed-Width Wire Format Boundaries and Round-Trip -/

/-- Boundary lengths at `n = 0, m = 0` and exact fixed-width sample/secret round-trips at
`n = 2, q = 5, g = 2, m = 2` with negative secret coordinates. -/
theorem witness_wire_boundaries_and_roundtrip :
    lweSecretBitLen 0 2 = 0 ∧
    torusLWEInputLen 3 0 2 0 0 = 7 ∧
    decodeSecretFixed 0 2 [] = [] ∧
    lweSecretBitLen 3 5 ≤ torusLWEInputLen 1 3 5 2 0 ∧
    unpackTorusSamplesFixed 2 5 2 2
        (packTorusSamplesFixed 2 5 2 2 [([1, 4], 13), ([3, 0], 19)]) =
      [([1, 4], 13), ([3, 0], 19)] ∧
    ∀ j : Fin 2,
      ((decodeSecretFixed 2 5 (packSecretFixed 2 5 [-3, 7])).getD j.val 0 : ZMod 5) =
        ((([-3, 7] : List ℤ)).getD j.val 0 : ZMod 5) := by
  refine ⟨by decide, by decide, by decide, lweSecretBitLen_le_torusLWEInputLen 1 3 5 2 0,
    unpackTorusSamplesFixed_packTorusSamplesFixed rfl ?_,
    fun j => decodeSecretFixed_packSecretFixed_zmod (by decide : 0 < 5) [-3, 7] j⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

/-! ### 2. Mid-Circuit Channel Family and Nontrivial Exact Unitary Preservation -/

/-- Concrete 2-qubit+ `UniformChannelCircuitFamily` executing a Hadamard gate, a mid-circuit
projective `.measure`, a classically conditioned `.condGate`, and a `.reset`. -/
def testChannelOracle : UniformChannelCircuitFamily where
  width w := max w 2
  ops _ :=
    [ .unitary ⟨false, ⟨true, 0, []⟩⟩,
      .measure 0,
      .condGate 0 ⟨false, ⟨false, 1, []⟩⟩,
      .reset 0 ]
  computableInPolyTime_width := unary_max' id' (const 2)
  computableInPolyTime_ops := const _
  le_width w := le_max_left w 2
  width_pos w := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right w 2)
  wellFormed w op hop := by
    have hw : 2 ≤ max w 2 := le_max_right w 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · simp only [ChannelOpCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed]
      exact ⟨by omega, trivial⟩
    · simp only [ChannelOpCode.WellFormed]; omega
    · simp only [ChannelOpCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed,
        PhaseGateCode.qubits, GateCode.qubits]
      exact ⟨by omega, ⟨by decide, by decide, fun i hi => by simp at hi; omega⟩, by decide⟩
    · simp only [ChannelOpCode.WellFormed]; omega

/-- Exact agreement between `channelTorusLWESolverProb` and `testChannelOracle.toCircuitFamily` on
the nontrivial outcome event `fun raw => raw.getD 0 0 = 1`. -/
theorem witness_channel_exact_unitary_eq :
    channelTorusLWESolverProb testChannelOracle 1 1 2 0 1 [([0], 0)] (fun raw => raw.getD 0 0 = 1) =
      ((quantumTorusLWESolverPMF testChannelOracle.toCircuitFamily 1 1 2 0 1
        [([0], 0)]).toOuterMeasure {raw | raw.getD 0 0 = 1}).toReal :=
  (quantumTorusLWESolverPMF_toCircuitFamily_eq testChannelOracle 1 1 2 0 1 [([0], 0)]
    (fun raw => raw.getD 0 0 = 1)).symm

/-! ### 3. Classical Multi-Bit `IsPPTOn` Recovery, Dyadic Bridge, and Lift Grid Witness -/

/-- Simple randomized classical LWE solver returning `[1]` or `[0]` with probability `1 / 2`. -/
@[expose] noncomputable def coinFlipLWESolver (_ : ℕ) (_ : List (List ℕ × ℕ)) : ProbComp (List ℤ) :=
  (fun b => [if b then (1 : ℤ) else 0]) <$> ProbComp.uniform Bool

private theorem isPPTOn_coinFlipLWESolver :
    IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun x => coinFlipLWESolver x.1 x.2) :=
  (isPPTOn_uniform_bool (encProd encUnary encLWESamples)).map
    (ComputableInPolyTime.of_finite (fun b : Bool => [if b then (1 : ℤ) else 0]))

/-- Exact multi-bit classical `IsPPTOn` recovery witness inside `UniformCircuitFamily`. -/
theorem witness_classical_isPPTOn_recovery :
    ∃ F : UniformCircuitFamily, ∀ s : Fin 1 → ZMod 2,
      (quantumTorusLWESolverPMF F 1 1 2 0 1 [([1], 0)]).map
          (fun raw => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j)) =
        (ProbComp.eval (coinFlipLWESolver 1 [([1], 0)])).map
          (fun raw => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j)) := by
  obtain ⟨F, hF⟩ := exists_quantumTorusLWESolver_of_isPPTOn (const 1) (const 2) (const 0)
    (const 1) isPPTOn_coinFlipLWESolver
  refine ⟨F, fun s => hF 1 [([1], 0)] (by decide) rfl ?_ s⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  decide

/-- Dyadic amplitude + `ProbComp` simulation, Hadamard coin-layer uniformity, and `Lift`
grid-target bit-decoding witnesses. -/
theorem witness_dyadic_hadamard_and_lift :
    (∃ p : ProbComp (Fin 1 → Bool),
      ProbComp.eval p = Circuit.measure (Circuit.ofCodes 1 [⟨true, 0, []⟩]) (fun _ => false)) ∧
    Circuit.measure (Circuit.ofCodes 1 (hadamardCodes 0 1 ++ [])) (fun _ => false) =
      (PMF.uniformOfFintype (Fin 1 → Bool)).map
        (fun r => classicalRun [] (glue (blockEmb 0 (le_refl (0 + 1))) r (fun _ => false))) ∧
    qftGridTargetOfBits 2 3 (4 : ℤ) (encodeVecModPow2 (![(1 : ZMod (2 ^ 3)), 6])) =
      qftGridTargetList 4 (2 ^ 3) (![(1 : ZMod (2 ^ 3)), 6]) :=
  ⟨exists_probComp_eval_eq_measure_ofCodes 1 [⟨true, 0, []⟩] (fun _ => false),
    measure_run_hadamard_append_classical (le_refl (0 + 1)) (fun _ h => (List.not_mem_nil h).elim)
      (fun _ => false) (fun _ => rfl),
    qftGridTargetOfBits_encodeVec _⟩

end CslibFrontierTests.Crypto.RegevQuantumOracle

end
