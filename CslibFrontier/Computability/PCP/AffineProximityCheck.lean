/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.VanishingReedSolomonCheck
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Computability.PCP.AffineConstraintComposition
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Combining affine consistency with proximity checks

One seed drives the labeling check, the vanishing check via a quotient oracle, and the
affine consistency check. The same uniformly sampled point serves the two pointwise
comparisons. For an unsatisfiable constraint instance, either a proximity check supplies
a rejection bound, or nearby codewords force rejection in the consistency check.

## Main results

* `Cslib.PCP.affineProximityCheck_rejection_ge_of_reedSolomonChecks`: rejection for the
  combined check given rejection guarantees for the two supplied Reed–Solomon checks.

## References

* [BenSassonSudan2008], §3.3.1, pp. 567–568 and §4.1, proof of Lemma 3.12.
-/

public section

namespace Cslib.PCP

open Code Finset Polynomial

variable {F Seed LabelProof QuotientProof : Type*} [Field F] [DecidableEq F]

/-- Check the labeling and vanishing words, then compare their values at one shared address.
The labeling and quotient checks and the address decoder receive the same seed. -/
@[expose] noncomputable def affineProximityCheck {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (H : Finset F) (point : Seed → F)
    (checkLabeling : (F → F) → LabelProof → Seed → Bool)
    (checkQuotient : (F → F) → QuotientProof → Seed → Bool)
    (labeling comparison quotient : F → F) (labelProof : LabelProof)
    (quotientProof : QuotientProof) (seed : Seed) : Bool :=
  checkLabeling labeling labelProof seed &&
    vanishingReedSolomonCheck id H point checkQuotient comparison quotient quotientProof seed &&
    decide (comparison (point seed) = MvPolynomial.eval
      (Fin.snoc (fun i => labeling (scale i * point seed + offset i)) (point seed)) constraint)

/-- Semantic composition step for the soundness proof of [BenSassonSudan2008], §3.3.1,
pp. 567–568. The two supplied Reed–Solomon checks handle words outside their error budgets.
For close words the affine consistency test rejects on more than 88% of points.
The vanishing check uses the quotient bound at distance one two-hundredth and
may lose rejection probability down to that threshold. -/
theorem affineProximityCheck_rejection_ge_of_reedSolomonChecks [Fintype F] {k d : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F)
    (scale offset : Fin k → F) (hscale : ∀ i, scale i ≠ 0)
    (H : Finset F) (haddress : constraint.degreeOf (Fin.last k) ≤ H.card - 1)
    (hanswer : ∀ i : Fin k, constraint.degreeOf i.castSucc ≤ d)
    (hfield : 100 * ((k * d + 1) * (H.card - 1)) < Fintype.card F)
    (hunsat : ∀ A : F[X], A.natDegree ≤ H.card - 1 → ∃ x ∈ H,
      MvPolynomial.eval (Fin.snoc (fun i => A.eval (scale i * x + offset i)) x)
        constraint ≠ 0)
    (coins : PMF Seed) (point : Seed → F)
    (huniform : coins.map point = Cslib.Probability.PMF.uniformOfFintype F)
    (checkLabeling : (F → F) → LabelProof → Seed → Bool)
    (checkQuotient : (F → F) → QuotientProof → Seed → Bool)
    (labeling comparison quotient : F → F) (labelProof : LabelProof)
    (quotientProof : QuotientProof) {sLabel sQuotient : ℝ}
    (hLabel : (∀ w ∈ reedSolomon id H.card,
      Fintype.card F < 10 * (k * hammingDist labeling w)) →
      sLabel ≤ (coins.toOuterMeasure
        {seed | checkLabeling labeling labelProof seed = false}).toReal)
    (hQuotient : ∀ v proof,
      (∀ w ∈ reedSolomon id (((k * d + 1) * (H.card - 1) + 1) - H.card),
        (1 : ℝ) / 200 ≤ (hammingDist v w : ℝ) / Fintype.card F) →
      sQuotient ≤ (coins.toOuterMeasure {seed | checkQuotient v proof seed = false}).toReal) :
    min sLabel (min sQuotient (1 / 200)) ≤
      (coins.toOuterMeasure
        {seed | affineProximityCheck constraint scale offset H point checkLabeling checkQuotient
          labeling comparison quotient labelProof quotientProof seed = false}).toReal := by
  classical
  let cutoff := (k * d + 1) * (H.card - 1) + 1
  let reject : Set Seed := {seed |
    affineProximityCheck constraint scale offset H point checkLabeling checkQuotient
      labeling comparison quotient labelProof quotientProof seed = false}
  have liftReject (event : Set Seed) (h : event ⊆ reject) :
      (coins.toOuterMeasure event).toReal ≤ (coins.toOuterMeasure reject).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono coins h
  by_cases hfarLabel : ∀ w ∈ reedSolomon (id : F → F) H.card,
      Fintype.card F < 10 * (k * hammingDist labeling w)
  · refine (min_le_left _ _).trans ((hLabel hfarLabel).trans (liftReject _ ?_))
    intro seed hseed
    change checkLabeling labeling labelProof seed = false at hseed
    simp [reject, affineProximityCheck, hseed]
  push Not at hfarLabel
  by_cases hfarComparison : ∀ w ∈ vanishingReedSolomon (id : F → F) H cutoff,
      Fintype.card F < 100 * hammingDist comparison w
  · have hfar (w : F → F) (hw : w ∈ vanishingReedSolomon id H cutoff) :
        (1 : ℝ) / 100 ≤ (hammingDist comparison w : ℝ) / Fintype.card F := by
      have h := hfarComparison w hw
      have hcard : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
      rw [le_div_iff₀ hcard]
      have h' : (Fintype.card F : ℝ) ≤ 100 * hammingDist comparison w := by
        exact_mod_cast h.le
      linarith
    have hhalf : (1 : ℝ) / 100 / 2 = 1 / 200 := by norm_num
    have hquot : ∀ v proof,
        (∀ w ∈ reedSolomon id (cutoff - H.card),
          (1 : ℝ) / 100 / 2 ≤ (hammingDist v w : ℝ) / Fintype.card F) →
        sQuotient ≤ (coins.toOuterMeasure {seed | checkQuotient v proof seed = false}).toReal := by
      simpa only [cutoff, hhalf] using hQuotient
    have hv := vanishingReedSolomonCheck_rejection_ge (k := cutoff) coins point huniform
      checkQuotient hquot comparison quotient quotientProof hfar
    rw [hhalf] at hv
    refine (min_le_right _ _).trans (hv.trans (liftReject _ ?_))
    intro seed hseed
    change vanishingReedSolomonCheck id H point checkQuotient
      comparison quotient quotientProof seed = false at hseed
    simp [reject, affineProximityCheck, hseed]
  push Not at hfarComparison
  obtain ⟨labelWord, hlabelWord, hlabelError⟩ := hfarLabel
  obtain ⟨comparisonWord, hcomparisonWord, hcomparisonError⟩ := hfarComparison
  obtain ⟨A, hA, rfl⟩ := mem_reedSolomon.mp hlabelWord
  obtain ⟨B, hB, hvanish, rfl⟩ := mem_vanishingReedSolomon.mp hcomparisonWord
  have hnatDegree {p : F[X]} {n : ℕ} (hp : p.degree < n) : p.natDegree ≤ n - 1 := by
    by_cases hzero : p = 0
    · simp [hzero]
    · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hzero).2 hp)
  have hdegA := hnatDegree hA
  have hdegB : B.natDegree ≤ (k * d + 1) * (H.card - 1) := by
    simpa only [cutoff, Nat.add_sub_cancel] using hnatDegree hB
  let agrees (x : F) : Prop := comparison x = MvPolynomial.eval
    (Fin.snoc (fun i => labeling (scale i * x + offset i)) x) constraint
  have hagree : 100 * #{x | agrees x} < 12 * Fintype.card F :=
    affineConstraint_agreement_lt_twelve_percent constraint scale offset hscale H
      A B labeling comparison hvanish haddress hanswer hdegA hdegB hfield
      hlabelError hcomparisonError (hunsat A hdegA)
  let mismatch : Set F := {x | ¬ agrees x}
  have hprob : (22 : ℝ) / 25 < (coins.toOuterMeasure (point ⁻¹' mismatch)).toReal := by
    rw [← PMF.toOuterMeasure_map_apply, huniform,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hsplit : #{x | agrees x} + #{x | ¬ agrees x} = Fintype.card F := by
      simpa only [card_univ] using
        (card_filter_add_card_filter_not (s := (univ : Finset F)) (p := agrees))
    have hcount : 22 * Fintype.card F < 25 * #{x | ¬ agrees x} := by omega
    have hcard : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    rw [lt_div_iff₀ hcard]
    change 22 / 25 * (Fintype.card F : ℝ) < (#{x | ¬ agrees x} : ℝ)
    have hcount' : 22 * (Fintype.card F : ℝ) < 25 * (#{x | ¬ agrees x} : ℝ) := by
      exact_mod_cast hcount
    linarith
  have hfloor : (1 : ℝ) / 200 ≤ 22 / 25 := by norm_num
  refine ((min_le_right _ _).trans (min_le_right _ _)).trans
    (hfloor.trans (hprob.le.trans (liftReject _ ?_)))
  intro seed hseed
  have hne : comparison (point seed) ≠ MvPolynomial.eval
      (Fin.snoc (fun i => labeling (scale i * point seed + offset i)) (point seed))
        constraint := hseed
  simp [reject, affineProximityCheck, hne]

end Cslib.PCP
