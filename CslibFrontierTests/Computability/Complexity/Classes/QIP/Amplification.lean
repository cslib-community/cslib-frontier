/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification
import Mathlib.Tactic.NormNum

/-! `QIP.Amplification`: concrete tests for parallel repetition and error reduction for 3-message
QIP. -/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Amplification

open Cslib Cslib.Quantum

/-- Parallel repetition of a concrete 3-message always-accepting verifier preserves value `1` for
`k = 3` parallel copies. -/
example :
    let V : QIPVerifier 3 Unit Unit := ⟨(), (), Finset.univ, fun _ => 1⟩
    qipUnitaryValue (parallelRepeatVerifier V 3) = 1 := by
  intro V
  have h1 : (trivialUnitaryProver V).acceptProb = 1 := by
    unfold UnitaryProver.acceptProb acceptProbVec
    have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin 1 =>
        x.fst.fst ∈ V.acc) = Finset.univ := by
      ext x
      simp [V]
    rw [hfilt, measureProb_univ, (trivialUnitaryProver V).norm_finalState, one_pow]
  exact (qip3_parallel_amplification V 3).1 ⟨0, trivialUnitaryProver V, h1⟩

/-- Parallel repetition of a concrete 3-message always-rejecting verifier has value `0`, and
arbitrary error amplification from soundness `s = 1 / 2` to `ε = 1 / 100` produces a uniform
repetition count `k` preserving perfect completeness on an always-accepting verifier. -/
example :
    let Vacc : QIPVerifier 3 Unit Unit := ⟨(), (), Finset.univ, fun _ => 1⟩
    let Vrej : QIPVerifier 3 Unit Unit := ⟨(), (), ∅, fun _ => 1⟩
    qipUnitaryValue (parallelRepeatVerifier Vrej 3) = 0 ∧
      ∃ k : ℕ,
        qipUnitaryValue (parallelRepeatVerifier Vacc k) = 1 ∧
        qipUnitaryValue (parallelRepeatVerifier Vrej k) ≤ 1 / 100 := by
  intro Vacc Vrej
  have hacc : (trivialUnitaryProver Vacc).acceptProb = 1 := by
    unfold UnitaryProver.acceptProb acceptProbVec
    have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin 1 =>
        x.fst.fst ∈ Vacc.acc) = Finset.univ := by
      ext x
      simp [Vacc]
    rw [hfilt, measureProb_univ, (trivialUnitaryProver Vacc).norm_finalState, one_pow]
  have hrej : qipUnitaryValue Vrej ≤ 0 := by
    rw [qipUnitaryValue_le_iff]
    intro d P
    unfold UnitaryProver.acceptProb acceptProbVec measureProb
    have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin (d + 1) =>
        x.fst.fst ∈ Vrej.acc) = ∅ := by
      ext x
      simp [Vrej]
    rw [hfilt, Finset.sum_empty]
  have h3 : qipUnitaryValue (parallelRepeatVerifier Vrej 3) = 0 :=
    le_antisymm (by simpa using (qip3_parallel_amplification Vrej 3).2 le_rfl hrej)
      (qipUnitaryValue_nonneg _)
  obtain ⟨k, hk⟩ := qip3_parallel_amplification_arbitrary (s := 1 / 2) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h3, k, (hk Vacc).1 ⟨0, trivialUnitaryProver Vacc, hacc⟩,
    (hk Vrej).2 (hrej.trans (by norm_num))⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Amplification
