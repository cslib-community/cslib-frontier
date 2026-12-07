/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Basic

/-! `QIP.Basic`: concrete tests for QIP verifiers, unitary provers, and channel provers. -/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

open Cslib Cslib.Quantum

/-- Concrete always-accepting 3-message verifier has acceptance probability `1` for the trivial
unitary prover (and its embedded CPTP channel prover) and optimal unitary value `1`. -/
example :
    let V : QIPVerifier 3 Unit Unit := ⟨(), (), Finset.univ, fun _ => 1⟩
    (trivialUnitaryProver V).acceptProb = 1 ∧
      (trivialUnitaryProver V).toChannelProver.acceptProb = 1 ∧
      qipUnitaryValue V = 1 := by
  intro V
  have h1 : (trivialUnitaryProver V).acceptProb = 1 := by
    unfold UnitaryProver.acceptProb acceptProbVec
    have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin 1 =>
        x.fst.fst ∈ V.acc) = Finset.univ := by
      ext x
      simp [V]
    rw [hfilt, measureProb_univ, (trivialUnitaryProver V).norm_finalState, one_pow]
  refine ⟨h1, ?_, le_antisymm (qipUnitaryValue_le_one _)
    (h1 ▸ acceptProb_le_qipUnitaryValue _ (trivialUnitaryProver V))⟩
  rw [ChannelProver.acceptProb_toChannelProver, h1]

/-- Concrete always-rejecting 3-message verifier has acceptance probability `0` for every unitary
prover and optimal unitary value `0`. -/
example :
    let V : QIPVerifier 3 Unit Unit := ⟨(), (), ∅, fun _ => 1⟩
    qipUnitaryValue V = 0 := by
  intro V
  refine le_antisymm ?_ (qipUnitaryValue_nonneg _)
  rw [qipUnitaryValue_le_iff]
  intro d P
  unfold UnitaryProver.acceptProb acceptProbVec measureProb
  have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin (d + 1) =>
      x.fst.fst ∈ V.acc) = ∅ := by
    ext x
    simp [V]
  rw [hfilt, Finset.sum_empty]

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
