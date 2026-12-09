/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned
import CslibFrontier.Tactic.PPT

/-!
# Tests for Partitioned Batch Single-Server cPIR

Non-vacuity witnesses for `CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned` on a
concrete 3-color partitioned database `(c : Fin 3) → (Fin 2 → Bool)` with whole-table download
per color:
- `PartitionedCPIR.toSingleServerCPIR` exact zero-error correctness (`IsCorrectOn`),
- statistical correctness (`IsStatCorrectOn`, `δ = 0`), framed communication bound,
- concrete parallel hybrid bound (`partitionedCPIR_parallel_advantage_le_sum`),
- uniform strict-PPT certificates (`isPPT_slotDistinguisher`, `isPPTOn_batchServerQueryWord`),
  and asymptotic parallel privacy (`isCompPrivate_toSingleServerCPIR`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational

private def trivialFin2CPIR : SingleServerCPIR (Fin 2) Bool where
  query _ _ := pure ([], [])
  answer _ D _ := List.ofFn D
  reconstruct _ i _ ans := ans.getD i.val false

private def testPartitionedCPIR : PartitionedCPIR 3 (fun _ => Fin 2) Bool where
  proto _ := trivialFin2CPIR

/-- Concrete 3-color witness on `Fin 3 → (Fin 2 → Bool)`: zero-error correctness, statistical
correctness, framed communication bound, concrete parallel hybrid bound, PPT certificates, and
`IsCompPrivate`. -/
example (D : PartitionedDB 3 (fun _ => Fin 2) Bool) (idx₀ idx₁ : Fin 3 → Fin 2) (n : ℕ)
    (dist : (Fin 3 → List Bool) → Experiment) (wordDist : Distinguisher)
    (hWordDist : IsPPT encBool wordDist) (c : Fin 3) :
    testPartitionedCPIR.toSingleServerCPIR.IsCorrectOn D.toBatchFn ∧
    testPartitionedCPIR.toSingleServerCPIR.IsStatCorrectOn D.toBatchFn (fun _ => 0) ∧
    testPartitionedCPIR.toSingleServerCPIR.HasCommBound (fun _ => ∑ _ : Fin 3, (2 * 2 + 2)) ∧
    (Game.advantage (ProbComp.eval (batchServerQuery testPartitionedCPIR n idx₀ >>= dist))
        (ProbComp.eval (batchServerQuery testPartitionedCPIR n idx₁ >>= dist)) ≤
      ∑ j : Fin 3,
        Game.advantage
          (ProbComp.eval ((testPartitionedCPIR.proto j).serverQuery n (idx₀ j) >>=
            slotDistinguisher testPartitionedCPIR idx₀ idx₁ dist n j))
          (ProbComp.eval ((testPartitionedCPIR.proto j).serverQuery n (idx₁ j) >>=
            slotDistinguisher testPartitionedCPIR idx₀ idx₁ dist n j))) ∧
    IsPPT encBool (fun m q =>
      slotDistinguisher testPartitionedCPIR idx₀ idx₁ (fun qs => wordDist m (encFinFn 3 encBits qs))
        m c q) ∧
    IsPPTOn encUnary encBits (fun m => batchServerQueryWord testPartitionedCPIR m idx₀) ∧
    testPartitionedCPIR.toSingleServerCPIR.IsCompPrivate := by
  have hcorr : ∀ j : Fin 3, (testPartitionedCPIR.proto j).IsCorrect := fun _ m x i => by
    rw [SingleServerCPIR.run_eq]
    fin_cases i <;> simp [testPartitionedCPIR, trivialFin2CPIR, List.getD]
  have hstat : ∀ j : Fin 3, (testPartitionedCPIR.proto j).IsStatCorrect 0 := fun j =>
    (hcorr j).isStatCorrect_zero
  have hcomm : ∀ j : Fin 3, (testPartitionedCPIR.proto j).HasCommBound (fun _ => 2) :=
    fun _ m x i r q hsupp => by
      simp only [testPartitionedCPIR, trivialFin2CPIR, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨rfl, rfl⟩
      simp [testPartitionedCPIR, trivialFin2CPIR]
  have hsq : ∀ j i m, (testPartitionedCPIR.proto j).serverQuery m i = pure [] := fun _ i m => by
    rw [SingleServerCPIR.serverQuery_eq]
    simp [testPartitionedCPIR, trivialFin2CPIR]
  have hpriv : ∀ j : Fin 3, (testPartitionedCPIR.proto j).IsCompPrivate := fun _ i₀ i₁ => by
    simp only [hsq]
    exact ComputationallyIndistinguishable.refl _
  have hppt : ∀ j i, IsPPTOn encUnary encBits
      (fun m => (testPartitionedCPIR.proto j).serverQuery m i) := fun _ i => by
    simp only [hsq]
    ppt
  have hstatOn : testPartitionedCPIR.toSingleServerCPIR.IsStatCorrectOn D.toBatchFn
      (fun _ => 0) := by
    simpa using isStatCorrectOn_toSingleServerCPIR testPartitionedCPIR hstat D
  refine ⟨isCorrectOn_toSingleServerCPIR testPartitionedCPIR hcorr D,
    hstatOn,
    hasCommBound_toSingleServerCPIR testPartitionedCPIR hcomm,
    partitionedCPIR_parallel_advantage_le_sum testPartitionedCPIR idx₀ idx₁ n dist,
    isPPT_slotDistinguisher testPartitionedCPIR idx₀ idx₁ wordDist hWordDist c
      (fun j => hppt j (idx₀ j)) (fun j => hppt j (idx₁ j)),
    isPPTOn_batchServerQueryWord testPartitionedCPIR idx₀ fun j => hppt j (idx₀ j),
    isCompPrivate_toSingleServerCPIR testPartitionedCPIR hpriv hppt⟩
