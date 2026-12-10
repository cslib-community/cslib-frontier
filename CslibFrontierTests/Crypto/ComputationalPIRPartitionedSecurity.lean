/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.PartitionedSecurity

/-!
# Tests for Two-Hop Adaptive cPIR Composition and the LWE Partitioned Instantiation

Non-vacuity witnesses for `CslibFrontier.Crypto.Protocols.PIR.Computational.PartitionedSecurity`
on a concrete 3-color (`P = 3`) `lwePartitionedCPIR` instance (`r = col = ![2, 2, 2]`, `n = 2`,
`w = 8`, `η = 1`, `B = 1`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
open scoped BigOperators

/-- Concrete 3-color `lwePartitionedCPIR` witness: the noise margin holds, so the batch run is
exactly correct (`isCorrect_lwePartitionedCPIR`), every supported batch query obeys the evaluated
additive wire bound `288` from `hasCommBound_lwePartitionedCPIR`, the two-hop partitioned run
retrieves `D₂ (nextIdx (D₁ i₁))` (`twoHopRun_partitionedCPIR_correct`), and the plain two-hop run
on one `lweBlockMatrixCPIR` block is correct (`twoHopRun_correct_on`). -/
example
    (D₁ D₂ : PartitionedDB 3 (fun c : Fin 3 =>
      Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c)) (Fin (2 ^ 1)))
    (i₁ : (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (nextIdx : (Fin 3 → Fin (2 ^ 1)) →
      (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (flatD₁ flatD₂ : Fin 2 × Fin 2 → Fin (2 ^ 1)) (fi₁ : Fin 2 × Fin 2)
    (flatNext : Fin (2 ^ 1) → Fin 2 × Fin 2) (κ : ℕ) (st qs : (c : Fin 3) → List Bool) :
    let r : Fin 3 → ℕ := ![2, 2, 2]
    let col : Fin 3 → ℕ := ![2, 2, 2]
    let S := lwePartitionedCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) r col 1
    let P := lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1
    (ProbComp.eval (batchRun S κ D₁ i₁) = PMF.pure (fun c => D₁ c (i₁ c))) ∧
      ((st, qs) ∈ (ProbComp.eval (batchQuery S κ i₁)).support →
        ∑ c : Fin 3, ((qs c).length + (batchAnswer S κ D₁ qs c).length) ≤ 288) ∧
      (ProbComp.eval (twoHopRun S.toSingleServerCPIR S.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
      (ProbComp.eval (twoHopRun P P flatNext κ flatD₁ flatD₂ fi₁) =
        PMF.pure (flatD₂ (flatNext (flatD₁ fi₁)))) := by
  intro r col S P
  have hmargin : ∀ c : Fin 3, ∀ _ : ℕ,
      1 < 8 ∧ 2 ^ (1 + 1) * (col c * (2 ^ 1 - 1) * 1) < 2 ^ 8 := fun c _ => by
    fin_cases c <;> decide
  have hP : P.IsCorrect := isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩
  refine ⟨isCorrect_lwePartitionedCPIR hmargin κ D₁ i₁, fun hsupp => ?_, ?_, ?_⟩
  · have h := hasCommBound_lwePartitionedCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) r col 1
      κ D₁ i₁ st qs hsupp
    have h288 : ∑ c : Fin 3, (col c + r c) * ((fun _ => 2) κ + 1) * (fun _ => 8) κ = 288 := by
      simp only [Fin.sum_univ_three, col, r]
      decide
    exact h.trans h288.le
  · exact twoHopRun_partitionedCPIR_correct S S nextIdx
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c))
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c)) κ D₁ D₂ i₁
  · exact twoHopRun_correct_on P P flatNext (hP.isCorrectOn flatD₁) (hP.isCorrectOn flatD₂) κ fi₁
