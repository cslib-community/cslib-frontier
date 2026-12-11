/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineConstraintComposition
public import CslibFrontier.Computability.PCP.VanishingReedSolomonCheck
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast

/-!
# Combining affine consistency with proximity checks

In `Cslib.PCP.affineProximityCheck`, one seed drives the labeling check, the vanishing check
via a quotient oracle, and the affine consistency check. The same point serves both
comparisons. For an unsatisfiable constraint instance, either a proximity check supplies
a rejection bound, or nearby codewords force rejection in the consistency check.

## Main results

* `Cslib.PCP.affineProximityCheck_rejection_ge_of_reedSolomonChecks`: rejection for the
  combined check given rejection guarantees for the two supplied Reed–Solomon checks.
* `Cslib.PCP.evalPure_affineProximityOracleCheck`: the fixed-seed query program implements
  the Boolean check with deterministic oracle replies.
* `Cslib.PCP.isQueryBounded_affineProximityOracleCheck`: the combined query budget on
  every reply path.
* `Cslib.PCP.isCostBounded_affineProximityRandomCheck`: the fair-bit and query budgets
  for the shared-tape program.
* `Cslib.PCP.affineProximityRandomCheck_rejection_ge_of_reedSolomonChecks`:
  soundness transfers from the two subchecks run on their prescribed tape prefixes.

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
    decide (comparison (point seed) = affineConstraintEval constraint scale offset labeling
      (point seed))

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
      affineConstraintEval constraint scale offset A.eval x ≠ 0)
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
    (hQuotient : (∀ w ∈ reedSolomon id (k * d * (H.card - 1)),
        (1 : ℝ) / 200 ≤ (hammingDist quotient w : ℝ) / Fintype.card F) →
      sQuotient ≤ (coins.toOuterMeasure
        {seed | checkQuotient quotient quotientProof seed = false}).toReal) :
    min sLabel (min sQuotient (1 / 200)) ≤
      (coins.toOuterMeasure
        {seed | affineProximityCheck constraint scale offset H point checkLabeling checkQuotient
          labeling comparison quotient labelProof quotientProof seed = false}).toReal := by
  classical
  let cutoff := (k * d + 1) * (H.card - 1) + 1
  let reject : Set Seed := {seed |
    affineProximityCheck constraint scale offset H point checkLabeling checkQuotient
      labeling comparison quotient labelProof quotientProof seed = false}
  have liftReject {event : Set Seed} (h : event ⊆ reject) :
      (coins.toOuterMeasure event).toReal ≤ (coins.toOuterMeasure reject).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono coins h
  by_cases hfarLabel : ∀ w ∈ reedSolomon (id : F → F) H.card,
      Fintype.card F < 10 * (k * hammingDist labeling w)
  · refine (min_le_left _ _).trans ((hLabel hfarLabel).trans (liftReject ?_))
    intro seed (hseed : checkLabeling labeling labelProof seed = false)
    simp [reject, affineProximityCheck, hseed]
  have hcard : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hfarComparison : ∀ w ∈ vanishingReedSolomon (id : F → F) H cutoff,
      Fintype.card F < 100 * hammingDist comparison w
  · have hfar (w : F → F) (hw : w ∈ vanishingReedSolomon id H cutoff) :
        (1 : ℝ) / 100 ≤ (hammingDist comparison w : ℝ) / Fintype.card F := by
      rw [le_div_iff₀ hcard]
      cast_linarith only [hfarComparison w hw]
    have hcut : cutoff - H.card = k * d * (H.card - 1) := by
      have hH := Finset.card_pos.mpr ((hunsat 0 (by simp)).imp fun _ h => h.1)
      simp only [cutoff, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.sub_add_cancel hH,
        Nat.add_sub_cancel]
    have hhalf : (1 : ℝ) / 100 / 2 = 1 / 200 := by norm_num
    have hv := vanishingReedSolomonCheck_rejection_ge (k := cutoff) coins point huniform
      checkQuotient comparison quotient quotientProof
      (by simpa only [hcut, hhalf] using hQuotient) hfar
    rw [hhalf] at hv
    refine (min_le_right _ _).trans (hv.trans (liftReject ?_))
    intro seed (hseed : vanishingReedSolomonCheck id H point checkQuotient
      comparison quotient quotientProof seed = false)
    simp [reject, affineProximityCheck, hseed]
  push Not at hfarLabel hfarComparison
  obtain ⟨labelWord, hlabelWord, hlabelError⟩ := hfarLabel
  obtain ⟨comparisonWord, hcomparisonWord, hcomparisonError⟩ := hfarComparison
  obtain ⟨A, hA, rfl⟩ := mem_reedSolomon.mp hlabelWord
  obtain ⟨B, hB, hvanish, rfl⟩ := mem_vanishingReedSolomon.mp hcomparisonWord
  have hdegA := natDegree_le_pred_of_degree_lt hA
  have hdegB : B.natDegree ≤ (k * d + 1) * (H.card - 1) := by
    simpa only [cutoff, Nat.add_sub_cancel] using natDegree_le_pred_of_degree_lt hB
  let agrees (x : F) : Prop :=
    comparison x = affineConstraintEval constraint scale offset labeling x
  have hagree : 100 * #{x | agrees x} < 12 * Fintype.card F :=
    affineConstraint_agreement_lt_twelve_percent constraint scale offset hscale H
      A B labeling comparison hvanish haddress hanswer hdegA hdegB hfield
      hlabelError hcomparisonError (hunsat A hdegA)
  have hprob : (1 : ℝ) / 200 ≤ (coins.toOuterMeasure (point ⁻¹' {x | ¬ agrees x})).toReal := by
    rw [← PMF.toOuterMeasure_map_apply, huniform,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, le_div_iff₀ hcard]
    have hsplit : #{x | agrees x} + #{x | ¬ agrees x} = Fintype.card F := by
      simpa only [card_univ] using card_filter_add_card_filter_not (s := univ) agrees
    have hcount : Fintype.card F ≤ 200 * #{x | ¬ agrees x} := by omega
    change 1 / 200 * (Fintype.card F : ℝ) ≤ (#{x | ¬ agrees x} : ℝ)
    cast_linarith only [hcount]
  refine ((min_le_right _ _).trans (min_le_right _ _)).trans
    (hprob.trans (liftReject ?_))
  intro seed (hseed : ¬ agrees (point seed))
  simp [reject, affineProximityCheck, agrees, hseed]

section OracleQueries

open OracleComp

/-- The left channel holds the labeling word and its proof. The right channel holds
the comparison word, followed by the quotient word and its proof. Word queries take
a field address and return one field element. -/
abbrev AffineProximityOracleSpec {κLabel κQuotient : Type} (F : Type)
    (labelSpec : OracleSpec κLabel) (quotientSpec : OracleSpec κQuotient) :
    OracleSpec ((F ⊕ κLabel) ⊕ F ⊕ F ⊕ κQuotient) :=
  ((fun _ : F => F) ⊕ₒ labelSpec) ⊕ₒ (fun _ : F => F) ⊕ₒ (fun _ : F => F) ⊕ₒ quotientSpec

variable {F Seed κLabel κQuotient : Type} [Field F] [DecidableEq F]
  {labelSpec : OracleSpec κLabel} {quotientSpec : OracleSpec κQuotient}

/-- Run the labeling and vanishing checks at one seed, rejecting as soon as either fails.
On acceptance, read the labeling word at the affine query locations and the comparison word
at the shared address, then check the constraint. -/
@[expose]
noncomputable def affineProximityOracleCheck {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (H : Finset F) (point : Seed → F)
    (checkLabeling : Seed → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
    (checkQuotient : Seed → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool)
    (seed : Seed) : OracleComp (AffineProximityOracleSpec F labelSpec quotientSpec) Bool := do
  if ← liftLeft (checkLabeling seed) then
    if ← liftRight (vanishingReedSolomonOracleCheck id H point checkQuotient seed) then
      let x := point seed
      let answers ← OracleComp.pi (α := fun _ : Fin k => F) fun i =>
        query (spec := AffineProximityOracleSpec F labelSpec quotientSpec)
          (.inl (.inl (scale i * x + offset i)))
      let comparison ← query (.inr (.inl x))
      return decide (comparison = MvPolynomial.eval (Fin.snoc answers x) constraint)
    else
      return false
  else
    return false

/-- Deterministic word and proof replies give exactly the Boolean check at each seed. -/
theorem evalPure_affineProximityOracleCheck {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (H : Finset F) (point : Seed → F)
    (checkLabeling : Seed → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
    (checkQuotient : Seed → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool)
    (labeling comparison quotient : F → F)
    (labelProof : (i : κLabel) → labelSpec i) (quotientProof : (i : κQuotient) → quotientSpec i)
    (seed : Seed) :
    evalPure (sumPure (sumPure labeling labelProof)
        (sumPure comparison (sumPure quotient quotientProof)))
      (affineProximityOracleCheck constraint scale offset H point
        checkLabeling checkQuotient seed) =
      affineProximityCheck constraint scale offset H point
        (fun w p t => evalPure (sumPure w p) (checkLabeling t))
        (fun w p t => evalPure (sumPure w p) (checkQuotient t))
        labeling comparison quotient labelProof quotientProof seed := by
  simp only [affineProximityOracleCheck, evalPure_bind, evalPure_liftLeft, affineProximityCheck]
  cases evalPure (sumPure labeling labelProof) (checkLabeling seed)
  · simp
  simp only [Bool.true_and, ↓reduceIte, evalPure_bind, evalPure_liftRight,
    evalPure_vanishingReedSolomonOracleCheck]
  cases vanishingReedSolomonCheck id H point
      (fun w p t => evalPure (sumPure w p) (checkQuotient t))
      comparison quotient quotientProof seed
  · simp
  simp only [↓reduceIte, evalPure_bind, evalPure_pi, evalPure_query, sumPure_inl, sumPure_inr,
    evalPure_pure, Bool.true_and, affineConstraintEval]
  exact decide_eq_decide.mpr Iff.rfl

/-- The verifier uses at most the two supplied query budgets plus `k + 3` field queries.
The vanishing check uses two of these, and the affine comparison reads `k` labeling
values and one comparison value. The bound holds on every reply path. -/
theorem isQueryBounded_affineProximityOracleCheck {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (H : Finset F) (point : Seed → F)
    (checkLabeling : Seed → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
    (checkQuotient : Seed → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool) (seed : Seed)
    {qLabel qQuotient : ℕ} (hlabel : (checkLabeling seed).IsQueryBounded qLabel)
    (hquotient : (checkQuotient seed).IsQueryBounded qQuotient) :
    (affineProximityOracleCheck constraint scale offset H point checkLabeling checkQuotient
      seed).IsQueryBounded (qLabel + qQuotient + k + 3) := by
  unfold affineProximityOracleCheck
  refine IsCostBounded.mono (n := qLabel + (qQuotient + 2 + (k + 1))) ?_ (by omega)
  refine (hlabel.liftLeft fun _ => le_rfl).bind fun accepted => ?_
  cases accepted
  · exact .pure _ _
  have hvanish := isQueryBounded_vanishingReedSolomonOracleCheck id H point checkQuotient
    seed hquotient
  refine (hvanish.liftRight fun _ => le_rfl).bind fun accepted => ?_
  cases accepted
  · exact .pure _ _
  refine IsCostBounded.bind ?_ fun _ => (IsCostBounded.query _).bind fun _ => .pure _ 0
  refine (isCostBounded_pi (c := 1) ?_).mono ?_
  · exact fun _ => IsCostBounded.query _
  · simp

/-- Sample one fair-bit tape. The labeling verifier, quotient verifier, and address decoder
receive prefixes of lengths `rLabel`, `rQuotient`, and `l`, respectively. -/
@[expose]
noncomputable def affineProximityRandomCheck {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (H : Finset F) (rLabel rQuotient l : ℕ) (point : List Bool → F)
    (checkLabeling : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
    (checkQuotient : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool) :
    ProbOracleComp (AffineProximityOracleSpec F labelSpec quotientSpec) Bool := do
  let tape ← ProbOracleComp.sample (BitString.sampleList (max rLabel (max rQuotient l)))
  liftRight (affineProximityOracleCheck constraint scale offset H (point ∘ List.take l)
    (checkLabeling ∘ List.take rLabel) (checkQuotient ∘ List.take rQuotient) tape)

/-- The shared tape uses at most the longest prefix length in fair bits and the fixed-seed
verifier's query budget. The two prices independently weight fair bits and external calls. -/
theorem isCostBounded_affineProximityRandomCheck {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (H : Finset F) (rLabel rQuotient l : ℕ) (point : List Bool → F)
    (checkLabeling : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
    (checkQuotient : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool)
    {qLabel qQuotient : ℕ}
    (hlabel : ∀ seed, seed.length = rLabel → (checkLabeling seed).IsQueryBounded qLabel)
    (hquotient : ∀ seed, seed.length = rQuotient → (checkQuotient seed).IsQueryBounded qQuotient)
    (coinPrice : ℕ → ℕ) (queryPrice : ℕ) :
    IsCostBounded (Sum.elim coinPrice (fun _ => queryPrice))
      (affineProximityRandomCheck constraint scale offset H rLabel rQuotient l point
        checkLabeling checkQuotient)
      (max rLabel (max rQuotient l) * coinPrice 1 + (qLabel + qQuotient + k + 3) * queryPrice) :=
  ProbOracleComp.isCostBounded_sampleList_bind_liftRight (max rLabel (max rQuotient l))
    (fun tape hlen => isQueryBounded_affineProximityOracleCheck constraint scale offset H
      (point ∘ List.take l) (checkLabeling ∘ List.take rLabel) (checkQuotient ∘ List.take rQuotient)
      tape
      (hlabel (tape.take rLabel) (by rw [List.length_take, hlen, min_eq_left (le_max_left ..)]))
      (hquotient (tape.take rQuotient) (by
        rw [List.length_take, hlen, min_eq_left ((le_max_left ..).trans (le_max_right ..))])))
    coinPrice queryPrice

/-- With deterministic replies, the randomized program has the law of the semantic
check on a uniform tape of the longest prefix length. -/
theorem evalWith_affineProximityRandomCheck {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (H : Finset F) (rLabel rQuotient l : ℕ) (point : List Bool → F)
    (checkLabeling : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
    (checkQuotient : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool)
    (labeling comparison quotient : F → F)
    (labelProof : (i : κLabel) → labelSpec i) (quotientProof : (i : κQuotient) → quotientSpec i) :
    evalWith (sumHandler ProbComp.unifOracle (fun i => PMF.pure
        (sumPure (sumPure labeling labelProof) (sumPure comparison (sumPure quotient quotientProof))
          i)))
      (affineProximityRandomCheck constraint scale offset H rLabel rQuotient l point
        checkLabeling checkQuotient) =
      (BitString.uniformList (max rLabel (max rQuotient l))).map
        (affineProximityCheck constraint scale offset H (point ∘ List.take l)
          (fun w p t => evalPure (sumPure w p) (checkLabeling (t.take rLabel)))
          (fun w p t => evalPure (sumPure w p) (checkQuotient (t.take rQuotient)))
          labeling comparison quotient labelProof quotientProof) := by
  simp only [affineProximityRandomCheck, evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, BitString.eval_sampleList,
    evalWith_sumHandler_liftRight, evalWith_pure_oracle, evalPure_affineProximityOracleCheck]
  rfl

/-- Conditional soundness for the typed oracle program in the affine consistency step of
[BenSassonSudan2008], §3.3.1. Each verifier's guarantee uses its own uniform prefix.
Uniformity of the address decoder is required on its prefix. -/
theorem affineProximityRandomCheck_rejection_ge_of_reedSolomonChecks [Fintype F] {k d : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F)
    (scale offset : Fin k → F) (hscale : ∀ i, scale i ≠ 0)
    (H : Finset F) (haddress : constraint.degreeOf (Fin.last k) ≤ H.card - 1)
    (hanswer : ∀ i : Fin k, constraint.degreeOf i.castSucc ≤ d)
    (hfield : 100 * ((k * d + 1) * (H.card - 1)) < Fintype.card F)
    (hunsat : ∀ A : F[X], A.natDegree ≤ H.card - 1 → ∃ x ∈ H,
      affineConstraintEval constraint scale offset A.eval x ≠ 0)
    (rLabel rQuotient l : ℕ) (point : List Bool → F)
    (huniform : (BitString.uniformList l).map point = Cslib.Probability.PMF.uniformOfFintype F)
    (checkLabeling : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
    (checkQuotient : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool)
    (labeling comparison quotient : F → F)
    (labelProof : (i : κLabel) → labelSpec i) (quotientProof : (i : κQuotient) → quotientSpec i)
    {sLabel sQuotient : ℝ}
    (hLabel : (∀ w ∈ reedSolomon id H.card,
        Fintype.card F < 10 * (k * hammingDist labeling w)) →
      sLabel ≤ ((BitString.uniformList rLabel).toOuterMeasure
        {t | evalPure (sumPure labeling labelProof) (checkLabeling t) = false}).toReal)
    (hQuotient : (∀ w ∈ reedSolomon id (k * d * (H.card - 1)),
        (1 : ℝ) / 200 ≤ (hammingDist quotient w : ℝ) / Fintype.card F) →
      sQuotient ≤ ((BitString.uniformList rQuotient).toOuterMeasure
        {t | evalPure (sumPure quotient quotientProof) (checkQuotient t) = false}).toReal) :
    min sLabel (min sQuotient (1 / 200)) ≤
      ((evalWith (sumHandler ProbComp.unifOracle (fun i => PMF.pure
          (sumPure (sumPure labeling labelProof)
            (sumPure comparison (sumPure quotient quotientProof)) i)))
        (affineProximityRandomCheck constraint scale offset H rLabel rQuotient l point
          checkLabeling checkQuotient)).toOuterMeasure {b | b = false}).toReal := by
  rw [evalWith_affineProximityRandomCheck, PMF.toOuterMeasure_map_apply]
  refine affineProximityCheck_rejection_ge_of_reedSolomonChecks constraint scale offset hscale
    H haddress hanswer hfield hunsat _ (point ∘ List.take l) ?_
    (fun w p t => evalPure (sumPure w p) (checkLabeling (t.take rLabel)))
    (fun w p t => evalPure (sumPure w p) (checkQuotient (t.take rQuotient)))
    labeling comparison quotient labelProof quotientProof ?_ ?_
  · rw [← PMF.map_comp, BitString.uniformList_take, huniform]
    exact le_max_of_le_right (le_max_right rQuotient l)
  · intro h
    have bound := hLabel h
    rw [← BitString.uniformList_take (le_max_left rLabel (max rQuotient l)),
      PMF.toOuterMeasure_map_apply] at bound
    exact bound
  · intro h
    have bound := hQuotient h
    rw [← BitString.uniformList_take (n := max rLabel (max rQuotient l))
      (le_max_of_le_right (le_max_left rQuotient l)), PMF.toOuterMeasure_map_apply] at bound
    exact bound

end OracleQueries

end Cslib.PCP
