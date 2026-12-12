/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Complexity.Classes.QIP.QMA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontierTests.QMA

/-! Quantum interactive proofs: a direct one-message verifier where acceptance depends on the
prover's action, languages in `QIP` via `QMA ⊆ QIP`, and the interactive verifier of a `QMA`
verifier on the empty input (where qubit `0` is a witness qubit) and on a no-instance against
provers with arbitrary finite private workspace. -/

namespace CslibFrontierTests.QuantumInteractiveProofs

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open CslibFrontierTests.BQP CslibFrontierTests.QMA

/-! ### Direct one-message interaction -/

/-- On empty input there is one verifier qubit and one message qubit. The final turn
copies the returned message bit to the verifier's output qubit. -/
private abbrev verifier : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := 1
  exchangeTurns _ := [[]]
  finalTurn _ := [(false, ⟨false, 0, [1]⟩)]
  computableInPolyTime_privateWidth := .unary_succ
  computableInPolyTime_messageWidth := .const 1
  computableInPolyTime_exchangeTurns := .const _
  computableInPolyTime_finalTurn := .const _
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed n gs hgs g hg := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl
    · simp at hg
    · simp only [List.mem_singleton] at hg
      subst g
      simp [PhaseGateCode.WellFormed, GateCode.WellFormed]

private theorem interaction_flip :
    verifier.interaction 0 (p := 0) (fun _ => Gate.not) =
      Circuit.ofCodes 2 [⟨false, 1, []⟩, ⟨false, 0, [1]⟩] := by
  have hV : verifier.verifierWires 0 0 = Function.Embedding.refl (Fin 2) := by
    ext i
    rfl
  change [⟨1, Gate.not, verifier.proverWires 0 0⟩] ++
    (Circuit.ofPhaseCodes 2 [(false, ⟨false, 0, [1]⟩)]).mapWires
      (verifier.verifierWires 0 0) = _
  rw [hV]
  have hP : verifier.proverWires 0 0 =
      (⟨![1], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 2) := by
    ext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    rfl
  rw [hP]
  simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, Circuit.ofCodes,
    GateCode.toPlacedGate?, Circuit.mapWires, PlacedGate.mapWires]

/-- The prover can send a one, which the verifier reads on its final turn. -/
example : verifier.acceptProb [] (p := 0) (fun _ => Gate.not) = 1 := by
  have hclass : GateCode.IsClassical 2 [⟨false, 1, []⟩, ⟨false, 0, [1]⟩] := by
    simp [GateCode.IsClassical, GateCode.WellFormed]
  change measureProb ((verifier.interaction 0 (p := 0) (fun _ => Gate.not)).run
    (inputState 2 [])) (accepting 2) = 1
  rw [interaction_flip, Circuit.run_ofCodes hclass, measureProb_ket]
  have hmem : GateCode.classicalRun [⟨false, 1, []⟩, ⟨false, 0, [1]⟩] (inputState 2 [])
      ∈ accepting 2 := by
    rw [mem_accepting (by decide)]
    decide
  simp only [hmem, ↓reduceIte]

/-- Sending the unchanged zero message is rejected with certainty. -/
example : verifier.acceptProb [] (p := 0) (fun _ => 1) = 0 := by
  have hV : verifier.verifierWires 0 0 = Function.Embedding.refl (Fin 2) := by
    ext i; rfl
  have hinter : verifier.interaction 0 (p := 0) (fun _ => 1) =
      ⟨1, 1, verifier.proverWires 0 0⟩ :: Circuit.ofCodes 2 [⟨false, 0, [1]⟩] := by
    change [⟨1, 1, verifier.proverWires 0 0⟩] ++
      (Circuit.ofPhaseCodes 2 [(false, ⟨false, 0, [1]⟩)]).mapWires
        (verifier.verifierWires 0 0) = _
    rw [hV]
    simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, Circuit.ofCodes,
      GateCode.toPlacedGate?, Circuit.mapWires, PlacedGate.mapWires]
  have hclass : GateCode.IsClassical 2 [⟨false, 0, [1]⟩] := by
    simp [GateCode.IsClassical, GateCode.WellFormed]
  have hone : (⟨1, 1, verifier.proverWires 0 0⟩ : PlacedGate 2).eval (ket (inputState 2 [])) =
      ket (inputState 2 []) := by
    simp [PlacedGate.eval, PlacedGate.matrix]
  change measureProb ((verifier.interaction 0 (p := 0) (fun _ => 1)).run
    (inputState 2 [])) (accepting 2) = 0
  rw [hinter, Circuit.run, Circuit.eval_cons, hone, Circuit.eval_ofCodes_ket hclass,
    measureProb_ket]
  have hnot : GateCode.classicalRun [⟨false, 0, [1]⟩] (inputState 2 []) ∉ accepting 2 := by
    rw [mem_accepting (by decide)]
    decide
  simp only [hnot, ↓reduceIte]

/-! ### `QMA ⊆ QIP` and boundary witnesses -/

-- A language whose empty word is a member only through the prover's message.
example : HeadOrEmpty ∈ QIP encBits := QMA_subset_QIP headOrEmpty_mem_QMA

-- `BQP ⊆ QIP`, through `BQP ⊆ QMA`: the prover's message is empty.
example : FirstBit ∈ QIP encBits := QMA_subset_QIP (BQP_subset_QMA firstBit_mem_BQP)

/-- The interactive verifier of `readWitness`: one message qubit, measured by the verifier. -/
private abbrev readMessage : UniformInteractiveVerifier := .ofVerifierFamily readWitness

-- On the empty input the witness qubit of `readWitness` is its qubit `0`. The interactive verifier
-- receives it as its message qubit and swaps it back: a prover without private qubits that sends
-- `|1⟩` is accepted with certainty.
example : ∃ strategy : readMessage.Strategy 0 0, readMessage.acceptProb [] strategy = 1 := by
  obtain ⟨strategy, h⟩ := UniformInteractiveVerifier.exists_strategy_ofVerifierFamily
    readWitness [] (ket fun _ => true) (norm_ket _)
  refine ⟨strategy, h.trans ?_⟩
  rw [acceptProb_readWitness_ket]
  rfl

-- Soundness quantifies over the prover's private register: on the word `0`, which is not in
-- `HeadOrEmpty`, no prover is accepted, with any number `p` of private qubits.
example (p : ℕ) (strategy : readMessage.Strategy 1 p) :
    readMessage.acceptProb [false] strategy = 0 :=
  le_antisymm
    (UniformInteractiveVerifier.acceptProb_ofVerifierFamily_le readWitness [false]
      (fun ψ _ => le_of_eq (UniformVerifierFamily.acceptProb_eq_zero_of_forall_ket _ _
        (fun z => by rw [acceptProb_readWitness_ket]; rfl) ψ)) strategy)
    (UniformInteractiveVerifier.acceptProb_nonneg _ _ _)

end CslibFrontierTests.QuantumInteractiveProofs
