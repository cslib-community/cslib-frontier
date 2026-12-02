/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Computability.Interactive.Unambiguous
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.PolynomialAgreement

/-!
# Unambiguity of the sumcheck protocol

First-deviation unambiguity (`Verifier.Unambiguous`) for `Cslib.Interactive.Sumcheck`:
* Each sumcheck round `Sumcheck.round d P i` (`i < n`) is `(d / |F|)`-unambiguous for the
  prescribed deterministic prover `Sumcheck.roundPrescribed P i` sending
  `Sumcheck.roundPoly P x.challenges` (`Sumcheck.round_unambiguous`).
* `Sumcheck.finalCheck P` is `0`-unambiguous (`Sumcheck.finalCheck_unambiguous`).
* Composing `n` rounds via `Verifier.Unambiguous.iterate` and appending `finalCheck` via
  `Verifier.Unambiguous.append` yields `(n * (d / |F|))`-unambiguity for `Sumcheck.proof d P`
  (`Sumcheck.proof_unambiguous`), from which exact soundness follows via
  `Verifier.Unambiguous.sound`.

## Main definitions

* `Cslib.Interactive.Sumcheck.roundPrescribed`: prescribed deterministic prover for one sumcheck
  round.
* `Cslib.Interactive.Sumcheck.proofPrescribed`: prescribed deterministic prover for the full
  sumcheck proof system `Sumcheck.proof d P`.

## Main results

* `Cslib.Interactive.Sumcheck.round_unambiguous`: each round `i < n` is `(d / |F|)`-unambiguous.
* `Cslib.Interactive.Sumcheck.finalCheck_unambiguous`: `finalCheck` is `0`-unambiguous.
* `Cslib.Interactive.Sumcheck.proof_unambiguous`: `Sumcheck.proof d P` is
  `(n * (d / |F|))`-unambiguous.
-/

public section

namespace Cslib.Interactive.Sumcheck

open scoped ENNReal
open Spec

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (d : ℕ)
  (P : MvPolynomial (Fin n) F)

/-- Prescribed deterministic prover for one sumcheck round: send `roundPoly P x.challenges`. -/
@[expose] noncomputable def roundPrescribed (i : ℕ) :
    Claim F i → ProverStrategy Id (roundSpec F) Unit :=
  fun x => (roundPoly P x.challenges, fun _ => ())

/-- Prescribed deterministic prover for the full sumcheck proof system `Sumcheck.proof d P`. -/
@[expose] noncomputable def proofPrescribed :
    Claim F 0 → ProverStrategy Id (iterSpec (fun _ => roundSpec F) n ++ []) Unit :=
  (Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
      (round d P) n).verifier.appendPrescribed
    (Reduction.iteratePrescribed (round d P) (roundPrescribed P)
      (fun _ => ⟨fun _ => 0, 0⟩) n)
    (fun _ => ()) ⟨fun _ => 0, 0⟩

/-- Each sumcheck round `i < n` is `(d / |F|)`-unambiguous. -/
theorem round_unambiguous (hP : ∀ j, P.degreeOf j ≤ d) {i : ℕ} (hi : i < n) :
    (round d P i).verifier.Unambiguous (roundPrescribed P i)
      (language (rel P i)) (language (rel P (i + 1))) ((d : ℝ≥0∞) / Fintype.card F) where
  prescribed_iff x c := by
    have hdeg : (roundPoly P x.challenges).natDegree ≤ d :=
      natDegree_roundPoly_le d P hP hi x.challenges
    have hsum : (roundPoly P x.challenges).eval 0 + (roundPoly P x.challenges).eval 1 =
        partialSum P x.challenges :=
      roundPoly_eval_zero_add_one P hi x.challenges
    change (∃ y ∈ language (rel P (i + 1)),
        (if accepts d x.value (roundPoly P x.challenges) then
          some ⟨Fin.snoc x.challenges c.1, (roundPoly P x.challenges).eval c.1⟩
        else none) = some y) ↔ x ∈ language (rel P i)
    by_cases hv : partialSum P x.challenges = x.value
    · have hacc : accepts d x.value (roundPoly P x.challenges) := ⟨hdeg, hsum.trans hv⟩
      rw [ite_eq_left hacc]
      exact ⟨fun _ => ⟨(), hv⟩,
        fun _ => ⟨⟨Fin.snoc x.challenges c.1, (roundPoly P x.challenges).eval c.1⟩,
          ⟨(), (eval_roundPoly_eq P x.challenges c.1).symm⟩, rfl⟩⟩
    · have hnot : ¬ accepts d x.value (roundPoly P x.challenges) :=
        fun h => hv (hsum.symm.trans h.2)
      rw [ite_eq_right hnot]
      constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨_, h⟩; exact False.elim (hv h)
  unambiguous x := by
    refine ⟨fun g hne α st' => ?_, fun _ => trivial⟩
    have hrun :
        plainLaw (runStrategy [.verifier F] (round d P i).verifier.samplers st') =
          (Probability.PMF.uniformOfFintype F).bind fun z =>
            (plainLaw (st' z)).bind fun a => PMF.pure ((z, ()), a) := by
      simp only [runStrategy, plainLaw_bind, plainLaw_sample, plainLaw_pure, PMF.pure_bind]
      change (ProbComp.eval (ProbComp.uniform F)).bind _ = _
      rw [ProbComp.eval_uniform]
    rw [hrun]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
      {z : F | accepts d x.value g ∧ g.eval z = (roundPoly P x.challenges).eval z}
      _ 0 fun z _ hz => ?_).trans ?_
    · refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
      rw [PMF.toOuterMeasure_pure_apply]
      refine le_of_eq (ite_eq_right fun ⟨y, ⟨_, hy⟩, hout⟩ => ?_)
      change (if accepts d x.value g then some ⟨Fin.snoc x.challenges z, g.eval z⟩ else none) =
        some y at hout
      split_ifs at hout with hacc
      obtain rfl := Option.some.inj hout
      exact hz ⟨hacc, ((eval_roundPoly_eq P x.challenges z).trans hy).symm⟩
    · rw [add_zero]
      by_cases hacc : accepts d x.value g
      · exact Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
          (q := roundPoly P x.challenges) hne hacc.1
          (natDegree_roundPoly_le d P hP hi x.challenges) fun _ hz => hz.2
      · simp [hacc]

omit [Fintype F] in
/-- The zero-round final check of sumcheck is `0`-unambiguous. -/
theorem finalCheck_unambiguous :
    (finalCheck P).verifier.Unambiguous (fun _ => ())
      (language (rel P n)) Set.univ 0 where
  prescribed_iff x _ := by
    change (∃ y ∈ Set.univ,
      (if MvPolynomial.eval x.challenges P = x.value then some () else none) = some y) ↔
      x ∈ language (rel P n)
    simp [language, rel, partialSum_self]
  unambiguous _ := trivial

/-- **Multi-round sumcheck is unambiguous**: composing `n` rounds with `finalCheck` gives an
`(n * (d / |F|))`-unambiguous interactive proof. -/
theorem proof_unambiguous (hP : ∀ j, P.degreeOf j ≤ d) :
    (proof d P).verifier.Unambiguous (proofPrescribed d P)
      (language (rel P 0)) Set.univ (n * ((d : ℝ≥0∞) / Fintype.card F)) := by
  have hiter := Verifier.Unambiguous.iterate
    (R := round d P) (P := roundPrescribed P)
    (L := fun i => language (rel P i)) (ε := fun _ => (d : ℝ≥0∞) / Fintype.card F)
    (fun _ => ⟨fun _ => 0, 0⟩) n fun _ hi => round_unambiguous d P hP hi
  have h := hiter.append (finalCheck_unambiguous P) ⟨fun _ => 0, 0⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_zero] at h
  exact h

end Cslib.Interactive.Sumcheck
