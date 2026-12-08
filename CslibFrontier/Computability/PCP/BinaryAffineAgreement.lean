/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineProximityCheck
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.List.GetD

/-!
# Typed agreement for the binary affine verifier

Interpret the binary field requests through the power basis of the supplied irreducible
modulus. The constraint uses the decoded affine slots in order and the evaluation point
last, as in the semantic affine proximity check.

## Main results

* `Cslib.PCP.eval_run_binaryAffineRandomCheck_of_subcheck_agreement`: the executable program
  has the typed semantic outcome law when the two subchecks agree on their tape prefixes.
* `Cslib.PCP.binaryAffineRandomCheck_rejection_ge_of_subcheck_agreement`: carries the semantic
  rejection bound to the executable program given agreement and rejection bounds for the
  two supplied subchecks.
-/

public section

namespace Cslib.PCP

open BinaryField Code OracleComp Probability
open scoped Polynomial

section

variable {Op α : Type} (labelChannel comparisonChannel quotientChannel : Op)
  (prepare : α → BinaryAffineVerifierInput)
  (checkLabeling checkQuotient : α × List Bool → WordOracleComp Op Bool)
  (a : α)
  [Fact (Irreducible (polyOfBits ((prepare a).modulusTail ++ [true])))]

local notation "P" => prepare a
local notation "g" => polyOfBits (BinaryAffineVerifierInput.modulusTail P ++ [true])
local notation "B" => modulusBasis (BinaryAffineVerifierInput.modulusTail P)
local notation "F" => AdjoinRoot g

/-- With fixed word replies, the binary verifier has the semantic affine proximity law
when its labeling and quotient subchecks have the specified Boolean outcomes on their
respective prefixes. The supplied term polynomial represents the typed constraint after
renaming variables by their indices. Each field function reads the word reply at the
canonical address and decodes it using the supplied basis. -/
theorem eval_run_binaryAffineRandomCheck_of_subcheck_agreement
    (constraint : MvPolynomial (Fin ((P).slots.length + 1)) F)
    (hconstraint : polynomialOfTerms B (P).terms = MvPolynomial.rename Fin.val constraint)
    (hroots : ((P).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup)
    (reply : Op × List Bool → List Bool) (labelAccept quotientAccept : List Bool → Bool)
    (hlabel : ∀ seed, seed.length = (P).labelingWidth →
      ProbComp.eval ((checkLabeling (a, seed)).run (fun q => pure (reply q))) =
        PMF.pure (labelAccept seed))
    (hquotient : ∀ seed, seed.length = (P).quotientWidth →
      ProbComp.eval ((checkQuotient (a, seed)).run (fun q => pure (reply q))) =
        PMF.pure (quotientAccept seed)) :
    let word (op : Op) (x : F) := fieldOfBits B (reply (op, fieldBits B x))
    let scale (i : Fin (P).slots.length) := AdjoinRoot.mk g (polyOfBits (P).slots[i.val].scale)
    let offset (i : Fin (P).slots.length) := AdjoinRoot.mk g (polyOfBits (P).slots[i.val].offset)
    let H := ((P).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    ProbComp.eval ((binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel
      prepare checkLabeling checkQuotient a).run (fun q => pure (reply q))) =
      (BitString.uniformList (max (P).labelingWidth (max (P).quotientWidth (P).pointWidth))).map
        (affineProximityCheck constraint scale offset H
          (fun tape => (decodeBinaryEvaluationPoint g (P).pointWidth tape : F))
          (fun _ (_ : Unit) tape => labelAccept (tape.take (P).labelingWidth))
          (fun _ (_ : Unit) tape => quotientAccept (tape.take (P).quotientWidth))
          (word labelChannel) (word comparisonChannel) (word quotientChannel) () ()) := by
  rw [run_binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
    checkLabeling checkQuotient a reply hroots]
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hlength := BitString.length_of_mem_support_uniformList htape
  have hlabelLength : (tape.take (P).labelingWidth).length = (P).labelingWidth := by
    rw [List.length_take, hlength, min_eq_left (le_max_left ..)]
  have hquotientLength : (tape.take (P).quotientWidth).length = (P).quotientWidth := by
    rw [List.length_take, hlength, min_eq_left ((le_max_left ..).trans (le_max_right ..))]
  simp only [hlabel _ hlabelLength, PMF.pure_bind]
  dsimp only [Function.comp_apply]
  unfold affineProximityCheck vanishingReedSolomonCheck
  dsimp only
  cases labelAccept (tape.take (P).labelingWidth)
  · simp
  simp only [ite_true, ProbComp.eval_bind, hquotient _ hquotientLength, PMF.pure_bind,
    ProbComp.eval_pure, Bool.true_and, id_eq]
  let e : BinaryEvaluationInput := ⟨(P).modulusTail, (P).pointWidth, (P).roots, tape⟩
  let point : F := decodeBinaryEvaluationPoint g (P).pointWidth tape
  have hpoint : fieldOfBits B e.address = point := e.fieldOfBits_address
  have haddress : fieldBits B point = e.address := e.fieldBits_decodePoint
  have hslot (slot : AffineLabelSlot) :
      fieldBits B (AdjoinRoot.mk g (polyOfBits slot.scale) * point +
        AdjoinRoot.mk g (polyOfBits slot.offset)) = slot.address (P).modulusTail e.address := by
    rw [← hpoint, fieldOfBits_modulusBasis_of_length_le _ _ e.length_address.le,
      ← slot.mk_polyOfBits_address,
      ← fieldOfBits_modulusBasis_of_length_le _ _ (slot.length_address _ _).le]
    exact fieldBits_fieldOfBits_of_length B (slot.length_address _ _)
  simp only [Bool.and_assoc, hconstraint, MvPolynomial.eval_rename]
  simp only [e, point] at haddress
  simp only [haddress]
  apply congrArg PMF.pure
  congr 2
  apply congrArg (fun rhs : F =>
    decide (fieldOfBits B (reply (comparisonChannel, e.address)) = rhs))
  unfold affineConstraintEval
  apply congrArg (fun values => MvPolynomial.eval values constraint)
  funext i
  rw [Function.comp_apply]
  let labels := (P).slots.map fun slot =>
    fieldOfBits B (reply (labelChannel, slot.address (P).modulusTail e.address))
  change (labels ++ [point]).getD i.val 0 = _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [labels, point]
  · have hj : j.val < labels.length := by simpa only [labels, List.length_map] using j.isLt
    rw [Fin.snoc_castSucc, Fin.val_castSucc, List.getD_append _ _ _ _ hj,
      List.getD_eq_getElem _ _ hj]
    simp only [labels, List.getElem_map]
    rw [hslot]

/-- Transfer the semantic affine rejection bound to the executable verifier with fixed
raw replies. The constraint and outcomes of the two supplied subchecks must agree with
the decoded verifier. Each subcheck's distance guarantee uses its own uniform prefix,
and a prefix at least as wide as the basis samples the entire evaluation field. -/
theorem binaryAffineRandomCheck_rejection_ge_of_subcheck_agreement
    [Fintype F] {d : ℕ} {sLabel sQuotient : ℝ}
    (constraint : MvPolynomial (Fin ((P).slots.length + 1)) F)
    (hconstraint : polynomialOfTerms B (P).terms = MvPolynomial.rename Fin.val constraint)
    (hroots : ((P).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup)
    (hwidth : (P).modulusTail.length ≤ (P).pointWidth)
    (reply : Op × List Bool → List Bool) (labelAccept quotientAccept : List Bool → Bool)
    (hlabel : ∀ seed, seed.length = (P).labelingWidth →
      ProbComp.eval ((checkLabeling (a, seed)).run (fun q => pure (reply q))) =
        PMF.pure (labelAccept seed))
    (hquotient : ∀ seed, seed.length = (P).quotientWidth →
      ProbComp.eval ((checkQuotient (a, seed)).run (fun q => pure (reply q))) =
        PMF.pure (quotientAccept seed)) :
    let k := (P).slots.length
    let word (op : Op) (x : F) := fieldOfBits B (reply (op, fieldBits B x))
    let scale (i : Fin k) := AdjoinRoot.mk g (polyOfBits (P).slots[i.val].scale)
    let offset (i : Fin k) := AdjoinRoot.mk g (polyOfBits (P).slots[i.val].offset)
    let H := ((P).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    (∀ i, scale i ≠ 0) →
    constraint.degreeOf (Fin.last k) ≤ H.card - 1 →
    (∀ i : Fin k, constraint.degreeOf i.castSucc ≤ d) →
    100 * ((k * d + 1) * (H.card - 1)) < Fintype.card F →
    (∀ A : F[X], A.natDegree ≤ H.card - 1 → ∃ x ∈ H,
      affineConstraintEval constraint scale offset A.eval x ≠ 0) →
    ((∀ w ∈ reedSolomon id H.card,
        Fintype.card F < 10 * (k * hammingDist (word labelChannel) w)) →
      sLabel ≤ ((BitString.uniformList (P).labelingWidth).toOuterMeasure
        {seed | labelAccept seed = false}).toReal) →
    ((∀ w ∈ reedSolomon id (k * d * (H.card - 1)),
        (1 : ℝ) / 200 ≤ (hammingDist (word quotientChannel) w : ℝ) / Fintype.card F) →
      sQuotient ≤ ((BitString.uniformList (P).quotientWidth).toOuterMeasure
        {seed | quotientAccept seed = false}).toReal) →
    min sLabel (min sQuotient (1 / 200)) ≤
      ((ProbComp.eval ((binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel
        prepare checkLabeling checkQuotient a).run (fun q => pure (reply q)))).toOuterMeasure
          {b | b = false}).toReal := by
  intro k word scale offset H hscale haddress hanswer hfield hunsat hfarLabel hfarQuotient
  rw [eval_run_binaryAffineRandomCheck_of_subcheck_agreement labelChannel comparisonChannel
    quotientChannel prepare checkLabeling checkQuotient a constraint hconstraint hroots
    reply labelAccept quotientAccept hlabel hquotient, PMF.toOuterMeasure_map_apply]
  have huniform := uniformList_map_decodeBinaryEvaluationPoint_modulus (P).modulusTail hwidth
    (le_max_of_le_right (le_max_right (P).quotientWidth (P).pointWidth) :
      (P).pointWidth ≤ max (P).labelingWidth (max (P).quotientWidth (P).pointWidth))
  refine affineProximityCheck_rejection_ge_of_reedSolomonChecks constraint scale offset hscale
    H haddress hanswer hfield hunsat _ _ huniform _ _ (word labelChannel) (word comparisonChannel)
    (word quotientChannel) () () ?_ ?_
  · intro h
    have bound := hfarLabel h
    have hwidth := le_max_left (P).labelingWidth (max (P).quotientWidth (P).pointWidth)
    rw [← BitString.uniformList_take hwidth, PMF.toOuterMeasure_map_apply] at bound
    exact bound
  · intro h
    have bound := hfarQuotient h
    have hwidth : (P).quotientWidth ≤
        max (P).labelingWidth (max (P).quotientWidth (P).pointWidth) :=
      le_max_of_le_right (le_max_left ..)
    rw [← BitString.uniformList_take hwidth, PMF.toOuterMeasure_map_apply] at bound
    exact bound

end

end Cslib.PCP
