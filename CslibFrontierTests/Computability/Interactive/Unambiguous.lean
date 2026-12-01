/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Computability.Interactive.Unambiguous
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.PolynomialAgreement
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for unambiguous interactive reductions and sequential composition

Non-trivial witnesses exercising `CslibFrontier/Computability/Interactive/Unambiguous.lean`:
* Every sumcheck round `Sumcheck.round d P i` (`i < n`) is `(d / |F|)`-unambiguous for the
  prescribed deterministic prover sending `Sumcheck.roundPoly P x.challenges`.
* `Sumcheck.finalCheck P` is `0`-unambiguous.
* Iterating `Sumcheck.round` via `Verifier.Unambiguous.iterate` and appending `Sumcheck.finalCheck`
  via `Verifier.Unambiguous.append` proves that the multi-round `Sumcheck.proof d P` is
  `(n * (d / |F|))`-unambiguous, yielding exact soundness via `Verifier.Unambiguous.sound`.
* Concrete instantiation for the 2-variable linear polynomial `X 0 + X 1` over `ZMod 5`
  (soundness bound `2 / 5 < 1`).
-/

public section

namespace CslibFrontierTests.Unambiguous

open Cslib Cslib.Interactive Cslib.Interactive.Sumcheck Cslib.Probability
open scoped ENNReal

section SumcheckUnambiguous

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (d : ℕ)
  (P : MvPolynomial (Fin n) F)

/-- Prescribed deterministic prover for one sumcheck round: send `roundPoly P x.challenges`. -/
noncomputable def sumcheckRoundPrescribed (i : ℕ) :
    Claim F i → ProverStrategy Id (roundSpec F) Unit :=
  fun x => (roundPoly P x.challenges, fun _ => ())

/-- Each sumcheck round `i < n` is `(d / |F|)`-unambiguous. -/
theorem sumcheck_round_unambiguous (hP : ∀ j, P.degreeOf j ≤ d) {i : ℕ} (hi : i < n) :
    (Sumcheck.round d P i).verifier.Unambiguous (sumcheckRoundPrescribed P i)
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
    classical
    refine ⟨fun g hne α st' => ?_, fun _ => trivial⟩
    have hrun :
        (plainLaw (runStrategy [.verifier F]
          (Sumcheck.round d P i).verifier.samplers st')).toOuterMeasure
          {r | ∃ y ∈ language (rel P (i + 1)),
            (Sumcheck.round d P i).verifier.outputOn x (g, r.1) = some y} =
        ∑' z : F, (PMF.uniformOfFintype F) z *
          ∑' a : α, (plainLaw (st' z)) a *
            if ∃ y ∈ language (rel P (i + 1)),
                (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y then 1 else 0 := by
      simp only [runStrategy, plainLaw_bind, plainLaw_sample, plainLaw_pure,
        PMF.pure_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
      change ∑' z : F, (ProbComp.eval (ProbComp.uniform F)) z * _ = _
      rw [ProbComp.eval_uniform]
      rfl
    rw [hrun]
    by_cases hacc : accepts d x.value g
    · have hpred (z : F) :
          (∃ y ∈ language (rel P (i + 1)),
            (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y) ↔
            g.eval z = (roundPoly P x.challenges).eval z := by
        change (∃ y ∈ language (rel P (i + 1)),
          (if accepts d x.value g then some ⟨Fin.snoc x.challenges z, g.eval z⟩ else none) =
            some y) ↔ _
        rw [ite_eq_left hacc]
        constructor
        · rintro ⟨_, ⟨_, hy⟩, hout⟩
          obtain rfl := Option.some.inj hout
          change partialSum P (Fin.snoc x.challenges z) = g.eval z at hy
          exact ((eval_roundPoly_eq P x.challenges z).trans hy).symm
        · intro hz
          exact ⟨⟨Fin.snoc x.challenges z, g.eval z⟩,
            ⟨(), (eval_roundPoly_eq P x.challenges z).symm.trans hz.symm⟩, rfl⟩
      have hsum_eq :
          ∑' z : F, (PMF.uniformOfFintype F) z *
            ∑' a : α, (plainLaw (st' z)) a *
              (if ∃ y ∈ language (rel P (i + 1)),
                  (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y
                then (1 : ℝ≥0∞) else 0) =
          (PMF.uniformOfFintype F).toOuterMeasure
            {z | g.eval z = (roundPoly P x.challenges).eval z} := by
        rw [PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_congr fun z => congrArg ((PMF.uniformOfFintype F) z * ·) ?_
        by_cases hz : g.eval z = (roundPoly P x.challenges).eval z
        · rw [Set.indicator_of_mem
            (show z ∈ {z | g.eval z = (roundPoly P x.challenges).eval z} from hz)]
          have h1 : ∀ a : α, (plainLaw (st' z)) a *
              (if ∃ y ∈ language (rel P (i + 1)),
                  (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y
                then (1 : ℝ≥0∞) else 0) = (plainLaw (st' z)) a := fun a => by
            rw [ite_eq_left ((hpred z).mpr hz), mul_one]
          simp_rw [h1]
          exact (plainLaw (st' z)).tsum_coe
        · rw [Set.indicator_of_notMem
            (show z ∉ {z | g.eval z = (roundPoly P x.challenges).eval z} from hz)]
          have h0 : ∀ a : α, (plainLaw (st' z)) a *
              (if ∃ y ∈ language (rel P (i + 1)),
                  (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y
                then (1 : ℝ≥0∞) else 0) = 0 := fun a => by
            rw [ite_eq_right (mt (hpred z).mp hz), mul_zero]
          simp_rw [h0, tsum_zero]
      rw [hsum_eq]
      exact PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq (q := roundPoly P x.challenges)
        hne hacc.1 (natDegree_roundPoly_le d P hP hi x.challenges) fun _ hz => hz
    · have hzero (z : F) :
          ¬ ∃ y ∈ language (rel P (i + 1)),
            (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y := by
        rintro ⟨y, _, hout⟩
        change (if accepts d x.value g then some ⟨Fin.snoc x.challenges z, g.eval z⟩ else none) =
          some y at hout
        rw [ite_eq_right hacc] at hout
        cases hout
      have hterm0 (z : F) :
          (PMF.uniformOfFintype F) z *
            ∑' a : α, (plainLaw (st' z)) a *
              (if ∃ y ∈ language (rel P (i + 1)),
                  (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y
                then (1 : ℝ≥0∞) else 0) = 0 := by
        have hinner (a : α) : (plainLaw (st' z)) a *
            (if ∃ y ∈ language (rel P (i + 1)),
                (Sumcheck.round d P i).verifier.outputOn x (g, (z, ())) = some y
              then (1 : ℝ≥0∞) else 0) = 0 := by
          rw [ite_eq_right (hzero z), mul_zero]
        simp_rw [hinner, tsum_zero, mul_zero]
      simp_rw [hterm0, tsum_zero]
      exact zero_le

omit [Fintype F] in
/-- The zero-round final check of sumcheck is `0`-unambiguous. -/
theorem sumcheck_finalCheck_unambiguous :
    (Sumcheck.finalCheck P).verifier.Unambiguous (fun _ => ())
      (language (rel P n)) Set.univ 0 where
  prescribed_iff x _ := by
    change (∃ y ∈ Set.univ,
      (if MvPolynomial.eval x.challenges P = x.value then some () else none) = some y) ↔
      x ∈ language (rel P n)
    simp [language, rel, partialSum_self]
  unambiguous _ := trivial

/-- **Multi-round sumcheck is unambiguous**: composing `n` rounds with `finalCheck` gives an
`(n * (d / |F|))`-unambiguous interactive proof. -/
theorem sumcheck_proof_unambiguous (hP : ∀ j, P.degreeOf j ≤ d) :
    (Sumcheck.proof d P).verifier.Unambiguous
      ((Reduction.iterate (s := fun _ => roundSpec F) (S := Claim F) (W := fun _ => Unit)
          (Sumcheck.round d P) n).verifier.appendPrescribed
        (Reduction.iteratePrescribed (Sumcheck.round d P) (sumcheckRoundPrescribed P)
          (fun _ => ⟨fun _ => 0, 0⟩) n)
        (fun _ => ()) ⟨fun _ => 0, 0⟩)
      (language (rel P 0)) Set.univ (n * ((d : ℝ≥0∞) / Fintype.card F)) := by
  have hiter := Verifier.Unambiguous.iterate
    (R := Sumcheck.round d P) (P := sumcheckRoundPrescribed P)
    (L := fun i => language (rel P i)) (ε := fun _ => (d : ℝ≥0∞) / Fintype.card F)
    (fun _ => ⟨fun _ => 0, 0⟩) n fun _ hi => sumcheck_round_unambiguous d P hP hi
  have h := hiter.append (sumcheck_finalCheck_unambiguous P) ⟨fun _ => 0, 0⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_zero] at h
  exact h

end SumcheckUnambiguous

section ConcreteWitness

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def linPoly : MvPolynomial (Fin 2) (ZMod 5) :=
  MvPolynomial.X 0 + MvPolynomial.X 1

private theorem deg_linPoly (j : Fin 2) : linPoly.degreeOf j ≤ 1 := by
  refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega
  · rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega

/-- Concrete 2-round unambiguous interactive proof over `ZMod 5`, yielding exact soundness `2 / 5`
against all adaptive randomized provers via `Verifier.Unambiguous.sound`. -/
example :
    (Sumcheck.proof 1 linPoly).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (rel linPoly 0)) Set.univ ((2 : ℝ≥0∞) / 5) := by
  have h := (sumcheck_proof_unambiguous 1 linPoly deg_linPoly).sound
  have heq : ((2 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) / (Fintype.card (ZMod 5) : ℝ≥0∞)) =
      (2 : ℝ≥0∞) / 5 := by
    simp [ZMod.card, div_eq_mul_inv]
  exact heq ▸ h

end ConcreteWitness

end CslibFrontierTests.Unambiguous
