/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.PerfectCompleteness
import Mathlib.Tactic.NormNum

/-!
# Concrete Tests for Single-Instance QIP Perfect Completeness

Concrete boundary and tightness witnesses for `Cslib.Quantum.toPerfectCompleteness`,
`Cslib.Quantum.padZeroToTwo`, and `Cslib.Quantum.toThreeMessagePerfect` on 2-qubit verifiers that
always reject (value `0`) or always accept (value `1`), and on a perfect-completeness verifier of
exact intermediate value `1 / 2` built from them.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.PerfectCompleteness

open Cslib.Quantum

/-- A 2-qubit `m`-message verifier accepting on the private outcomes in `S` with identity steps. -/
private noncomputable def constVerifier (m : ℕ) (S : Finset Bool) : QIPVerifier m Bool Bool where
  v0 := false
  m0 := false
  acc := S
  step _ := 1

private theorem acceptProb_constVerifier_empty {m : ℕ} {PReg : Type*} [Fintype PReg]
    [DecidableEq PReg] (P : UnitaryProver (constVerifier m ∅) PReg) : P.acceptProb = 0 := by
  simp [UnitaryProver.acceptProb, acceptProbVec, measureProb, constVerifier]

private theorem acceptProb_constVerifier_univ {m : ℕ} {PReg : Type*} [Fintype PReg]
    [DecidableEq PReg] (P : UnitaryProver (constVerifier m Finset.univ) PReg) :
    P.acceptProb = 1 := by
  have h := measureProb_univ P.finalState
  rw [show ‖P.finalState‖ = 1 from P.norm_stateAfter _ _, one_pow] at h
  simpa [UnitaryProver.acceptProb, acceptProbVec, constVerifier] using h

/-- `(√(a · 0) + √((1 - a)(1 - 0)))² = 1 - a`: the soundness and honest bounds at `q = 0`. -/
private theorem sq_sqrt_zero {a : ℝ} (ha1 : a ≤ 1) :
    (Real.sqrt (a * 0) + Real.sqrt ((1 - a) * (1 - 0))) ^ 2 = 1 - a := by
  rw [mul_zero, Real.sqrt_zero, zero_add, sub_zero, mul_one, Real.sq_sqrt (by linarith)]

private theorem qipUnitaryValue_constVerifier_empty (m : ℕ) :
    qipUnitaryValue (constVerifier m ∅) = 0 :=
  le_antisymm ((qipUnitaryValue_le_iff _).mpr fun _ P => (acceptProb_constVerifier_empty P).le)
    (qipUnitaryValue_nonneg _)

/-- Boundary `m = 0` through `padZeroToTwo`, and tightness of the soundness bound at `b = 0`:
padding the always-rejecting `0`-message verifier and applying `toPerfectCompleteness` with
`a = 1 / 3` gives value exactly `1 - a = 2 / 3`. -/
example :
    qipUnitaryValue (toPerfectCompleteness (padZeroToTwo (constVerifier 0 ∅)) (1 / 3)
      (by norm_num) (by norm_num)) = 2 / 3 := by
  have hV : qipUnitaryValue (padZeroToTwo (constVerifier 0 ∅)) = 0 := by
    rw [qipUnitaryValue_padZeroToTwo, qipUnitaryValue_constVerifier_empty]
  refine le_antisymm ?_ ?_
  · have h := (toPerfectCompleteness_soundness _ (1 / 3) (by norm_num) (by norm_num) hV.le
      (by norm_num)).1
    rw [sq_sqrt_zero (by norm_num)] at h
    linarith
  · obtain ⟨Q, hQ⟩ := toPerfectCompleteness_completeness _ (by norm_num) (1 / 3) (by norm_num)
      (by norm_num) (trivialUnitaryProver (padZeroToTwo (constVerifier 0 ∅))) zero_le_one le_rfl
    have hp : (trivialUnitaryProver (padZeroToTwo (constVerifier 0 ∅))).acceptProb = 0 :=
      le_antisymm (hV ▸ acceptProb_le_qipUnitaryValue _ _) (by
        unfold UnitaryProver.acceptProb acceptProbVec
        exact measureProb_nonneg _ _)
    rw [hp, one_mul, sq_sqrt_zero (by norm_num)] at hQ
    linarith [acceptProb_le_qipUnitaryValue _ Q]

/-- Boundaries `a = 0` (with acceptance probability `0`) and `a = 1` (with acceptance probability
`1`), and dilution `a = 1 / 2 < 1` at `m = 1`: each admits a prover accepting with probability
exactly `1`. -/
example :
    (∃ Q : UnitaryProver (toPerfectCompleteness (constVerifier 1 ∅) 0 le_rfl zero_le_one) (Fin 1),
      Q.acceptProb = 1) ∧
    (∃ Q : UnitaryProver (toPerfectCompleteness (constVerifier 1 Finset.univ) 1 zero_le_one le_rfl)
      (Fin 1), Q.acceptProb = 1) ∧
    ∃ Q : UnitaryProver (toPerfectCompleteness (constVerifier 1 Finset.univ) (1 / 2)
      (by norm_num) (by norm_num)) (Fin 1), Q.acceptProb = 1 :=
  ⟨toPerfectCompleteness_perfect _ le_rfl 0 _ _ (trivialUnitaryProver _)
      (acceptProb_constVerifier_empty _).ge,
    toPerfectCompleteness_perfect _ le_rfl 1 _ _ (trivialUnitaryProver _)
      (acceptProb_constVerifier_univ _).ge,
    toPerfectCompleteness_perfect _ le_rfl _ _ _ (trivialUnitaryProver _) (by
      rw [acceptProb_constVerifier_univ]
      norm_num)⟩

/-- A `3`-message perfect-completeness verifier of exact intermediate value `1 / 2`, with an
honest prover attaining it. -/
private theorem half_witness :
    (∃ Q : UnitaryProver (toPerfectCompleteness (constVerifier 1 ∅) (1 / 2) (by norm_num)
      (by norm_num)) (Fin 1), Q.acceptProb = 1 / 2) ∧
    qipUnitaryValue (toPerfectCompleteness (constVerifier 1 ∅) (1 / 2) (by norm_num)
      (by norm_num)) ≤ 1 / 2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := toPerfectCompleteness_completeness _ le_rfl (1 / 2) (by norm_num)
      (by norm_num) (trivialUnitaryProver (constVerifier 1 ∅)) zero_le_one le_rfl
    rw [acceptProb_constVerifier_empty, one_mul, sq_sqrt_zero (by norm_num)] at hQ
    exact ⟨Q, hQ.trans (by norm_num)⟩
  · have h := (toPerfectCompleteness_soundness _ (1 / 2) (by norm_num) (by norm_num)
      (qipUnitaryValue_constVerifier_empty 1).le (by norm_num)).1
    rw [sq_sqrt_zero (by norm_num)] at h
    linarith

/-- Odd `m = 3` with acceptance probability exactly `a = 1 / 2`: perfect completeness. -/
example :
    ∃ Q : UnitaryProver (toPerfectCompleteness (toPerfectCompleteness (constVerifier 1 ∅) (1 / 2)
      (by norm_num) (by norm_num)) (1 / 2) (by norm_num) (by norm_num)) (Fin 1),
      Q.acceptProb = 1 := by
  obtain ⟨P, hP⟩ := half_witness.1
  exact toPerfectCompleteness_perfect _ (by norm_num) _ _ _ P hP.ge

/-- Tightness at an intermediate value: on the value-`1 / 2` verifier, `a = 3 / 4` gives value
exactly `(√(3 / 4 · 1 / 2) + √(1 / 4 · 1 / 2))² = (2 + √3) / 4`. -/
example :
    qipUnitaryValue (toPerfectCompleteness (toPerfectCompleteness (constVerifier 1 ∅) (1 / 2)
      (by norm_num) (by norm_num)) (3 / 4) (by norm_num) (by norm_num)) =
      (Real.sqrt (3 / 4 * (1 / 2)) + Real.sqrt ((1 - 3 / 4) * (1 - 1 / 2))) ^ 2 := by
  obtain ⟨P, hP⟩ := half_witness.1
  refine le_antisymm (toPerfectCompleteness_soundness _ (3 / 4) (by norm_num) (by norm_num)
    half_witness.2 (by norm_num)).1 ?_
  obtain ⟨Q, hQ⟩ := toPerfectCompleteness_completeness _ (by norm_num) (3 / 4) (by norm_num)
    (by norm_num) P zero_le_one le_rfl
  rw [hP, one_mul] at hQ
  exact hQ ▸ acceptProb_le_qipUnitaryValue _ Q

/-- Even `m = 2` soundness at concrete gaps: `a = 2 / 3`, `b = 1 / 3` gives at most `8 / 9`, and
`a = 1 / 2`, `b = 1 / 3` gives at most `35 / 36`. -/
example :
    qipUnitaryValue (toPerfectCompleteness (constVerifier 2 ∅) (2 / 3) (by norm_num)
      (by norm_num)) ≤ 8 / 9 ∧
    qipUnitaryValue (toPerfectCompleteness (constVerifier 2 ∅) (1 / 2) (by norm_num)
      (by norm_num)) ≤ 35 / 36 := by
  have hV : qipUnitaryValue (constVerifier 2 ∅) ≤ 1 / 3 := by
    rw [qipUnitaryValue_constVerifier_empty]
    norm_num
  refine ⟨(toPerfectCompleteness_soundness _ _ _ _ hV (by norm_num)).2.trans (by norm_num),
    (toPerfectCompleteness_soundness _ _ _ _ hV (by norm_num)).2.trans (by norm_num)⟩

/-- End-to-end `3`-message reduction: `10` parallel repetitions drive soundness of the rejecting
`1`-message verifier at `a = 1` to at most `1 / 3`, while the accepting verifier at `a = 1 / 2`
keeps a prover accepting with probability exactly `1`. -/
example :
    qipUnitaryValue (toThreeMessagePerfect (constVerifier 1 ∅) 1 zero_le_one le_rfl 10) ≤ 1 / 3 ∧
    ∃ (d : ℕ) (Q : UnitaryProver (toThreeMessagePerfect (constVerifier 1 Finset.univ) (1 / 2)
      (by norm_num) (by norm_num) 10) (Fin 10 → Fin (d + 1))), Q.acceptProb = 1 := by
  refine ⟨(toThreeMessagePerfect_soundness _ 1 _ _ 10
    (qipUnitaryValue_constVerifier_empty 1).le zero_le_one).trans (by norm_num), ?_⟩
  exact (toThreeMessagePerfect_completeness _ le_rfl _ _ _ 10).1
    ⟨0, trivialUnitaryProver _, by rw [acceptProb_constVerifier_univ]; norm_num⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.PerfectCompleteness
