/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization

/-! `QIP.Parallelization`: concrete tests for Kitaev–Watrous round halving and `m`-to-`3`
parallelization. -/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Parallelization

open Cslib Cslib.Quantum

/-- Concrete round-count arithmetic for `halveMessages`. -/
example : halveMessages 4 = 3 ∧ halveMessages 5 = 3 ∧ halveMessages 8 = 5 := by
  decide

/-- Compressing a concrete 4-message always-accepting verifier preserves perfect completeness `1`
in 3 messages. -/
example :
    let V : QIPVerifier 4 Unit Unit := ⟨(), (), Finset.univ, fun _ => 1⟩
    qipUnitaryValue (compressToThreeVerifier V (by decide)) = 1 := by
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
  exact (kitaevWatrous_m_to_three V (by decide)).2.1 hu

/-- Compressing a concrete 4-message always-rejecting verifier (`s = 0`) satisfies the explicit
Kitaev–Watrous soundness bound `≤ 1 - 1 / 16` (and `≤ 1 / 2` after one 4-to-3 halving step). -/
example :
    let V : QIPVerifier 4 Unit Unit := ⟨(), (), ∅, fun _ => 1⟩
    qipUnitaryValue (fourToThreeVerifier V) ≤ 1 / 2 ∧
      qipUnitaryValue (compressToThreeVerifier V (by decide)) ≤
        1 - (1 - 0) / (4 : ℝ) ^ 2 := by
  intro V
  have h0 : qipUnitaryValue V ≤ 0 := by
    rw [qipUnitaryValue_le_iff]
    intro d P
    unfold UnitaryProver.acceptProb acceptProbVec measureProb
    have hfilt : (Finset.univ.filter fun x : (Unit × Unit) × Fin (d + 1) =>
        x.fst.fst ∈ V.acc) = ∅ := by
      ext x
      simp [V]
    rw [hfilt, Finset.sum_empty]
  refine ⟨?_, (kitaevWatrous_m_to_three V (by decide)).2.2 le_rfl zero_le_one h0⟩
  have hstep := kitaevWatrous_four_to_three_soundness V le_rfl h0
  simpa using hstep

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Parallelization
