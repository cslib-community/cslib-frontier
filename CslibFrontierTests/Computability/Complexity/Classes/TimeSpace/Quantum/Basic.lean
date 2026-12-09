/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.Basic

/-!
# Tests and non-vacuity witnesses for `TimeSpace.Quantum.Basic`

Verifies concrete witnesses for `ChannelOp.WellFormed`, `ChannelOp.acceptProb`,
`QuantumExecInSpace`, `RandRunsInWriteSet`, and the embeddings `RAMTISP_subset_PrTISP_RAM` and
`RAMTISP_subset_BQTISP_RAM` on `palindromeLang`.
-/

namespace CslibFrontierTests.TimeSpace.Quantum.Basic

open Cslib.Quantum Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM

example : ChannelOp.WellFormed 1 (.not 0) := by decide
example : ChannelOp.WellFormed 2 (.cnot 0 1) := by decide
example : ¬ ChannelOp.WellFormed 2 (.cnot 1 1) := by decide
example : ¬ ChannelOp.WellFormed 1 (.hadamard 1) := by decide

example : ChannelOp.acceptProb 1 [] = 0 := ChannelOp.acceptProb_one_nil
example : ChannelOp.acceptProb 1 [.not 0] = 1 := ChannelOp.acceptProb_one_not

example : 0 ≤ ChannelOp.acceptProb 2 [.hadamard 0, .cnot 0 1, .measure 1, .reset 1] :=
  ChannelOp.acceptProb_nonneg (fun op hop => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> decide)

example : ChannelOp.acceptProb 2 [.hadamard 0, .cnot 0 1] ≤ 1 :=
  ChannelOp.acceptProb_le_one (fun op hop => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> decide)

example :
    let prog : QuantumProgram .additive 1 :=
      [.op (.const ⟨0, by decide⟩ 0), .qop (.not ⟨0, by decide⟩), .halt]
    QuantumExecInSpace 4 1 prog ∅ (.init []) [.not 0] 3 := by
  intro prog
  let s₀ : State 1 := .init []
  let d₁ : Data 1 := s₀.data.set ⟨0, by decide⟩ 0
  let s₁ : State 1 := ⟨1, d₁⟩
  let s₂ : State 1 := ⟨2, d₁⟩
  have h1 : QuantumStep 4 1 prog ∅ s₀ s₁ none :=
    QuantumStep.op rfl (by simp [Op.eval, Data.put_of_fits (fits_zero 4), d₁])
      (by simp [Op.probes, Probe.writes])
  have h2 : QuantumStep 4 1 prog ∅ s₁ s₂ (some (.not 0)) := by
    have hres : (QuantumRegOp.not ⟨0, by decide⟩).resolve d₁ = .not 0 := by
      simp [QuantumRegOp.resolve, d₁, Data.set]
    rw [← hres]
    exact QuantumStep.qop (w := 4) (q := 1) (p := prog) (W := ∅)
      (s := s₁) (qo := .not ⟨0, by decide⟩) rfl (by rw [hres]; decide)
  exact ⟨s₂, 2, (QuantumRunsInSpace.refl s₀).tail h1 |>.tail h2, rfl, rfl⟩

example : RandRunsInWriteSet 4 ([.halt ⟨0, by decide⟩] : Program .additive 1) ∅ 1
    (.running (.init [])) := by
  refine ⟨?_, fun cfg hmem => ?_⟩
  · simp [probes, State.init, Probe.writes]
  · trivial

example : palindromeLang ∈ PrTISP_RAM .additive encBits id (fun _ => 1) :=
  RAMTISP_subset_PrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const

example : palindromeLang ∈ BQTISP_RAM .additive encBits id (fun _ => 1) :=
  RAMTISP_subset_BQTISP_RAM palindrome_mem_RAMTISP_additive_linear_const

example : palindromeLang ∈ PrTISP_RAM .additive encBits (fun n => n + 1) (fun n => n + 1) :=
  PrTISP_RAM_mono (t₁ := id) (s₁ := fun _ => 1) (fun _ => Nat.le_succ _)
    (fun n => Nat.le_add_left 1 n)
    (RAMTISP_subset_PrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

example : palindromeLang ∈ BQTISP_RAM .additive encBits (fun n => n + 1) (fun n => n + 1) :=
  BQTISP_RAM_mono (t₁ := id) (s₁ := fun _ => 1) (fun _ => Nat.le_succ _)
    (fun n => Nat.le_add_left 1 n)
    (RAMTISP_subset_BQTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

end CslibFrontierTests.TimeSpace.Quantum.Basic
