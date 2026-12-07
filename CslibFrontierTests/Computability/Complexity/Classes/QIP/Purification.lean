/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Purification

/-! `QIP.Purification`: concrete tests for Stinespring dilation, purification, and bounded
prover workspace. -/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Purification

open Cslib Cslib.Quantum Matrix
open scoped Kronecker

/-- Concrete Stinespring dilation test on the 1-qubit identity CPTP channel. -/
example :
    ∃ U : unitaryGroup (Bool × Fin (CPTPChannel.id (ι₁ := Bool)).krausCount) ℂ,
      ∀ ρ : Matrix Bool Bool ℂ,
        partialTraceRight
          ((U : Matrix _ _ ℂ) *
            (ρ ⊗ₖ pureState (ket (⟨0, (CPTPChannel.id (ι₁ := Bool)).krausCount_pos⟩ :
              Fin (CPTPChannel.id (ι₁ := Bool)).krausCount))) *
            (U : Matrix _ _ ℂ)ᴴ) = ρ := by
  obtain ⟨U, hU⟩ := stinespring_dilation (CPTPChannel.id (ι₁ := Bool))
  exact ⟨U, fun ρ => by simpa using hU ρ⟩

/-- On the concrete always-accepting verifier, general CPTP-channel value and bounded-workspace
unitary value both equal `1`. -/
example :
    let V : QIPVerifier 3 Unit Unit := ⟨(), (), Finset.univ, fun _ => 1⟩
    qipChannelValue V = 1 ∧
      qipUnitaryValueBounded V (boundedProverDim V) = 1 := by
  intro V
  have h1 : (trivialUnitaryProver V).acceptProb = 1 := by
    unfold UnitaryProver.acceptProb acceptProbVec
    have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin 1 =>
        x.fst.fst ∈ V.acc) = Finset.univ := by
      ext x
      simp [V]
    rw [hfilt, measureProb_univ, (trivialUnitaryProver V).norm_finalState, one_pow]
  have hu : qipUnitaryValue V = 1 :=
    le_antisymm (qipUnitaryValue_le_one _)
      (h1 ▸ acceptProb_le_qipUnitaryValue _ (trivialUnitaryProver V))
  refine ⟨by rw [qipValue_channel_eq_unitary, hu], ?_⟩
  rw [← qipValue_channel_eq_unitary_bounded, qipValue_channel_eq_unitary, hu]

/-- On the concrete always-rejecting verifier, general CPTP-channel value equals `0`. -/
example :
    let V : QIPVerifier 3 Unit Unit := ⟨(), (), ∅, fun _ => 1⟩
    qipChannelValue V = 0 := by
  intro V
  rw [qipValue_channel_eq_unitary]
  refine le_antisymm ?_ (qipUnitaryValue_nonneg _)
  rw [qipUnitaryValue_le_iff]
  intro d P
  unfold UnitaryProver.acceptProb acceptProbVec measureProb
  have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin (d + 1) =>
      x.fst.fst ∈ V.acc) = ∅ := by
    ext x
    simp [V]
  rw [hfilt, Finset.sum_empty]

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Purification
