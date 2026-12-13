/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QMIP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Quantum.Bell

set_option linter.privateModule false

namespace CslibFrontierTests.QuantumMultiprover

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

private abbrev twoProvers : UniformMultiproverVerifier where
  privateWidth n := n + 1
  messageWidth _ := 2
  exchangeTurns _ := []
  finalTurn _ := []
  computableInPolyTime_privateWidth := .unary_succ
  computableInPolyTime_messageWidth := .const 2
  computableInPolyTime_exchangeTurns := .const _
  computableInPolyTime_finalTurn := .const _
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed := by simp
  proverCount _ := 2
  messagePerProver _ := 1
  computableInPolyTime_proverCount := .const 2
  computableInPolyTime_messagePerProver := .const 1
  proverCount_pos _ := by decide
  messageWidth_eq _ := rfl

/-- The two local registers have interleaved indices in the joint register. -/
example : (twoProvers.proverWires 0 1 0 0 : Fin 5) = 1 ∧
    twoProvers.proverWires 0 1 0 1 = 3 ∧
    twoProvers.proverWires 0 1 1 0 = 2 ∧
    twoProvers.proverWires 0 1 1 1 = 4 := by decide

private noncomputable def sharedBell : Qubits 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finTwoArrowEquiv Bool).symm bell

example : ‖sharedBell‖ = 1 := by simp [sharedBell]

/-- Giving the parties an entangled private state leaves the initial verifier bit at zero. -/
example : twoProvers.acceptProb [] (p := 1) sharedBell (fun _ _ => 1) = 0 := by
  let wires : Fin 2 ↪ Fin 5 := Fin.natAddEmb 3
  change measureProb (Circuit.eval [] (embedState wires (inputState 5 []) sharedBell))
    (accepting 5) = 0
  rw [Circuit.eval_nil, measureProb]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [embedState_apply]
  have hoff : ¬ AgreeOff wires y (inputState 5 []) := by
    intro h
    have h0 := h (0 : Fin 5) (by decide)
    have hy0 := (mem_accepting (by decide)).mp hy
    change y 0 = false at h0
    change y 0 = true at hy0
    rw [hy0] at h0
    contradiction
  simp [hoff]

/-- Non-vacuity: the two-prover verifier decides the input-reading language `{x | x[0] = true}`
in `QMIP` with arbitrary entangled prover workspaces. -/
example : {x : List Bool | x.getD 0 false = true} ∈ QMIP encBits := by
  refine ⟨twoProvers, fun x hx => ?_, fun x hx p state strategy _ => ?_⟩
  · refine ⟨1, sharedBell, fun _ _ => 1, by simp [sharedBell], ?_⟩
    set N := x.length + 1 + 2 + 2 * 1
    let wires : Fin 2 ↪ Fin N := Fin.natAddEmb (x.length + 1 + 2)
    have h0 : ∀ i : Fin 2, wires i ≠ ⟨0, by omega⟩ := fun i h => by
      have hval : x.length + 1 + 2 + i.val = 0 := congrArg Fin.val h
      omega
    have hprob : twoProvers.acceptProb x (p := 1) sharedBell (fun _ _ => 1) = 1 := by
      change measureProb (Circuit.eval [] (embedState wires (inputState N x) sharedBell))
        (accepting N) = 1
      rw [Circuit.eval_nil]
      have hcompl : measureProb (embedState wires (inputState N x) sharedBell) (accepting N) =
          measureProb (embedState wires (inputState N x) sharedBell) Finset.univ := by
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        rw [embedState_apply]
        have hoff : ¬ AgreeOff wires y (inputState N x) := fun h => by
          have hy0 := h ⟨0, by omega⟩ h0
          rw [inputState] at hy0
          exact hy ((mem_accepting (by omega)).mpr (hy0.trans hx))
        simp [hoff]
      rw [hcompl, measureProb_univ, LinearIsometry.norm_map]
      simp [sharedBell]
    change 2 / 3 ≤ twoProvers.acceptProb x (p := 1) sharedBell (fun _ _ => 1)
    rw [hprob]
    norm_num
  · set N := x.length + 1 + 2 + 2 * p
    let wires : Fin (2 * p) ↪ Fin N := Fin.natAddEmb (x.length + 1 + 2)
    have h0 : ∀ i : Fin (2 * p), wires i ≠ ⟨0, by omega⟩ := fun i h => by
      have hval : x.length + 1 + 2 + i.val = 0 := congrArg Fin.val h
      omega
    have hprob : twoProvers.acceptProb x state strategy = 0 := by
      change measureProb (Circuit.eval [] (embedState wires (inputState N x) state))
        (accepting N) = 0
      rw [Circuit.eval_nil, measureProb]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [embedState_apply]
      have hoff : ¬ AgreeOff wires y (inputState N x) := fun h => by
        have hy0 := h ⟨0, by omega⟩ h0
        have hy1 := (mem_accepting (by omega)).mp hy
        rw [inputState] at hy0
        exact hx (hy0.symm.trans hy1)
      simp [hoff]
    change twoProvers.acceptProb x state strategy ≤ 1 / 3
    rw [hprob]
    norm_num

end CslibFrontierTests.QuantumMultiprover
