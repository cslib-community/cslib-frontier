/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineWordComparison
public import CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import Mathlib.Data.List.GetD

/-!
# A shared-tape binary affine verifier

One sampled tape supplies prefixes to the labeling check, the quotient check, and the
field point decoder. The product and affine comparisons query the same comparison channel
at that point. Each phase runs only when the preceding phase accepts.

## Main results

* `Cslib.PCP.isOraclePPTOn_binaryAffineRandomCheck`: strict oracle time for the shared-tape
  composition given certificates for the two supplied checks and input preparation.
* `Cslib.PCP.run_binaryAffineRandomCheck`: for fixed replies, both comparisons have their
  decoded field semantics.
-/

public section

namespace Cslib.PCP

open BinaryField Probability Turing.MultiTapeTM ComputableInPolyTime

/-- Explicit field and constraint data and the three tape prefix lengths. -/
structure BinaryAffineVerifierInput where
  /-- The modulus coefficients below its leading one, in increasing degree order. -/
  modulusTail : List Bool
  /-- The vanishing points as coefficient words in the same power basis. -/
  roots : List (List Bool)
  /-- The affine queries in variable order. -/
  slots : List AffineLabelSlot
  /-- Terms of the polynomial on the replies followed by the evaluation point. -/
  terms : List PolynomialTerm
  /-- Length of the prefix supplied to the labeling verifier. -/
  labelingWidth : ℕ
  /-- Length of the prefix supplied to the quotient verifier. -/
  quotientWidth : ℕ
  /-- Length of the prefix interpreted as a field point. -/
  pointWidth : ℕ

namespace BinaryAffineVerifierInput

/-- Delimit the modulus tail, the root words, slots, terms, labeling width, and quotient width
in that order, then append the point width. Each list delimits its elements and each width
is unary. -/
enc_structure enc : BinaryAffineVerifierInput where
  modulusTail : encBits, roots : (encList encBits), slots : (encList AffineLabelSlot.enc),
  terms : (encList PolynomialTerm.enc), labelingWidth : encUnary, quotientWidth : encUnary,
  pointWidth : encUnary

private def evaluationInput (p : BinaryAffineVerifierInput) (tape : List Bool) :
    BinaryEvaluationInput :=
  ⟨p.modulusTail, p.pointWidth, p.roots, tape⟩

private def comparisonInput (p : BinaryAffineVerifierInput) (tape : List Bool) :
    AffineWordComparison :=
  ⟨p.modulusTail, powerMulTable (p.modulusTail ++ [true]), p.slots, p.terms,
    (p.evaluationInput tape).address⟩

end BinaryAffineVerifierInput

/-- The fixed-width request address decodes to the point selected by the tape prefix. -/
theorem BinaryEvaluationInput.fieldOfBits_address (e : BinaryEvaluationInput) :
    let g := polyOfBits (e.modulusTail ++ [true])
    fieldOfBits (modulusBasis e.modulusTail) e.address =
      (decodeBinaryEvaluationPoint g e.width e.tape : AdjoinRoot g) :=
  (fieldOfBits_modulusBasis_of_length_le _ _ e.length_address.le).trans e.mk_polyOfBits_address

section

variable {Op α : Type} (labelChannel comparisonChannel quotientChannel : Op)
  (prepare : α → BinaryAffineVerifierInput)
  (checkLabeling checkQuotient : α × List Bool → WordOracleComp Op Bool)

private def binaryAffineCheckOnTape (a : α) (tape : List Bool) : WordOracleComp Op Bool := do
  let p := prepare a
  if ← checkLabeling (a, tape.take p.labelingWidth) then
    if ← (p.evaluationInput tape).checkVanishing comparisonChannel quotientChannel
        (checkQuotient (a, tape.take p.quotientWidth)) then
      (p.comparisonInput tape).check labelChannel comparisonChannel
    else
      return false
  else
    return false

/-- Sample a fair-bit tape of the longest of the three prefix lengths, then run the labeling,
vanishing and affine comparison phases. The supplied labeling and quotient callbacks receive
their respective prefixes. -/
noncomputable def binaryAffineRandomCheck (a : α) : WordOracleComp Op Bool := do
  let p := prepare a
  let tape ← ProbOracleComp.sample
    (BitString.sampleList (max p.labelingWidth (max p.quotientWidth p.pointWidth)))
  binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
    checkLabeling checkQuotient a tape

private theorem fieldOfBits_getD_labels {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F]
    {n : ℕ} (B : Module.Basis (Fin n) (ZMod 2) F)
    (slots : List AffineLabelSlot) (label : AffineLabelSlot → List Bool)
    (address : List Bool) (i : ℕ) :
    fieldOfBits B (((slots.map fun slot => (label slot).take n) ++ [address]).getD i []) =
      ((slots.map fun slot => fieldOfBits B (label slot)) ++
        [fieldOfBits B address]).getD i 0 := by
  rw [← List.getD_map _ [] (fieldOfBits B)]
  simp only [List.map_append, List.map_map, List.map_singleton, Function.comp_def,
    fieldOfBits_take, fieldOfBits_nil]

/-- On fixed raw replies the shared-tape program runs the supplied subchecks and tests the
decoded vanishing and affine equations at the same field point. The affine variables are the
decoded labels followed by that point, with zero for missing variables. The supplied modulus is
irreducible and the vanishing points are distinct after decoding. -/
theorem run_binaryAffineRandomCheck (a : α) (reply : Op × List Bool → List Bool)
    [Fact (Irreducible (polyOfBits ((prepare a).modulusTail ++ [true])))]
    (hroots : ((prepare a).roots.map
      (AdjoinRoot.mk (polyOfBits ((prepare a).modulusTail ++ [true])) ∘ polyOfBits)).Nodup) :
    let p := prepare a
    let g := polyOfBits (p.modulusTail ++ [true])
    let B := modulusBasis p.modulusTail
    let roots := (p.roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let oracle := fun q => pure (reply q)
    (binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a).run oracle = do
      let tape ← BitString.sampleList (max p.labelingWidth (max p.quotientWidth p.pointWidth))
      if ← (checkLabeling (a, tape.take p.labelingWidth)).run oracle then
        let accepted ← (checkQuotient (a, tape.take p.quotientWidth)).run oracle
        let e : BinaryEvaluationInput := ⟨p.modulusTail, p.pointWidth, p.roots, tape⟩
        let point : AdjoinRoot g := decodeBinaryEvaluationPoint g p.pointWidth tape
        let value (op : Op) := fieldOfBits B (reply (op, e.address))
        let labels := p.slots.map fun slot =>
          fieldOfBits B (reply (labelChannel, slot.address p.modulusTail e.address))
        let values := labels ++ [point]
        return accepted &&
          decide (value comparisonChannel = (Lagrange.nodal roots id).eval point *
            value quotientChannel) &&
          decide (value comparisonChannel =
            MvPolynomial.eval (fun i => values.getD i 0) (polynomialOfTerms B p.terms))
      else
        return false := by
  simp only [binaryAffineRandomCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  congr 1
  funext tape
  simp only [binaryAffineCheckOnTape, ProbOracleComp.run_bind]
  congr 1
  funext accepted
  cases accepted
  · simp
  · have hvanish := ((prepare a).evaluationInput tape).run_checkVanishing
      comparisonChannel quotientChannel
      (checkQuotient (a, tape.take (prepare a).quotientWidth)) reply hroots
    simp only [← fieldOfBits_modulusBasis] at hvanish
    simp only [↓reduceIte, ProbOracleComp.run_bind, hvanish, bind_assoc]
    congr 1
    funext quotientAccepted
    cases quotientAccepted
    · simp
    · simp only [Bool.true_and, pure_bind]
      have hcompare := AffineWordComparison.run_check labelChannel comparisonChannel
        ((prepare a).comparisonInput tape) (isMulTable_modulusBasis (prepare a).modulusTail) reply
      split
      next hpass =>
        have hproduct := of_decide_eq_true hpass
        rw [hcompare]
        simp only [BinaryAffineVerifierInput.comparisonInput, fieldOfBits_getD_labels,
          BinaryAffineVerifierInput.evaluationInput]
        let e : BinaryEvaluationInput :=
          ⟨(prepare a).modulusTail, (prepare a).pointWidth, (prepare a).roots, tape⟩
        have hpoint : fieldOfBits (modulusBasis (prepare a).modulusTail) e.address =
            (decodeBinaryEvaluationPoint (polyOfBits ((prepare a).modulusTail ++ [true]))
              (prepare a).pointWidth tape : AdjoinRoot _) := e.fieldOfBits_address
        simp only [e] at hpoint
        simp only [hpoint]
        apply congrArg pure
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true]
        exact ⟨fun h => ⟨decide_eq_true hproduct, decide_eq_true (of_decide_eq_true h)⟩,
          fun h => decide_eq_true (of_decide_eq_true h.2)⟩
      next hfail =>
        have hproduct := mt decide_eq_true hfail
        rw [ProbOracleComp.run_pure]
        apply congrArg pure
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true]
        exact ⟨fun h => Bool.noConfusion h, fun h => (hproduct (of_decide_eq_true h.1)).elim⟩

private theorem isOraclePPTOn_binaryAffineCheckOnTape [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool}
    (hprepare : ComputableInPolyTime prepare encIn BinaryAffineVerifierInput.enc)
    (hlabeling : IsOraclePPTOn (encProd encIn encBits) encBool checkLabeling)
    (hquotient : IsOraclePPTOn (encProd encIn encBits) encBool checkQuotient) :
    IsOraclePPTOn (encProd encIn encBits) encBool
      (fun p => binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel
        prepare checkLabeling checkQuotient p.1 p.2) := by
  let encTape := encProd encIn encBits
  have hp := hprepare.comp (fst encIn encBits)
  have htape := snd encIn encBits
  have hmod := BinaryAffineVerifierInput.enc_modulusTail_polyTime hp
  have hlabelPrefix : ComputableInPolyTime
      (fun p : α × List Bool => (p.1, p.2.take (prepare p.1).labelingWidth)) encTape encTape :=
    (fst _ _).prod (bitsTakeWithInput htape
      (BinaryAffineVerifierInput.enc_labelingWidth_polyTime hp))
  have hquotPrefix : ComputableInPolyTime
      (fun p : α × List Bool => (p.1, p.2.take (prepare p.1).quotientWidth)) encTape encTape :=
    (fst _ _).prod (bitsTakeWithInput htape
      (BinaryAffineVerifierInput.enc_quotientWidth_polyTime hp))
  have heval : ComputableInPolyTime
      (fun p : α × List Bool => (prepare p.1).evaluationInput p.2)
      encTape BinaryEvaluationInput.enc :=
    BinaryEvaluationInput.enc_mk_polyTime hmod
      (BinaryAffineVerifierInput.enc_pointWidth_polyTime hp)
      (BinaryAffineVerifierInput.enc_roots_polyTime hp) htape
  have hvanish := BinaryEvaluationInput.isOraclePPTOn_checkVanishing
    comparisonChannel quotientChannel heval (hquotient.preprocess hquotPrefix)
  have htable : ComputableInPolyTime
      (fun p : α × List Bool => powerMulTable ((prepare p.1).modulusTail ++ [true]))
      encTape encTable := by fun_prop
  have hcompareInput : ComputableInPolyTime
      (fun p : α × List Bool => (prepare p.1).comparisonInput p.2)
      encTape AffineWordComparison.enc :=
    AffineWordComparison.enc_mk_polyTime hmod htable
      (BinaryAffineVerifierInput.enc_slots_polyTime hp)
      (BinaryAffineVerifierInput.enc_terms_polyTime hp)
      (BinaryEvaluationInput.computableInPolyTime_address.comp heval)
  unfold binaryAffineCheckOnTape
  refine IsOraclePPTOn.bind_with (hlabeling.preprocess hlabelPrefix) ?_
  refine IsOraclePPTOn.cond (snd _ _) ?_ (by fun_prop)
  refine IsOraclePPTOn.bind_with (hvanish.preprocess (fst _ _)) ?_
  have hkeep := (fst encTape encBool).comp (fst (encProd encTape encBool) encBool)
  have hword := AffineWordComparison.isOraclePPTOn_check labelChannel comparisonChannel
  exact IsOraclePPTOn.cond (snd _ _)
    ((hword.preprocess hcompareInput).preprocess hkeep) (by fun_prop)

/-- Strict oracle polynomial time charges for tape generation, field arithmetic and all bounded
reply reads. The two supplied verifiers are certified on pairs of the input and a tape prefix. -/
theorem isOraclePPTOn_binaryAffineRandomCheck [DecidableEq Op] [Finite Op] {encIn : α ↪ List Bool}
    (hprepare : ComputableInPolyTime prepare encIn BinaryAffineVerifierInput.enc)
    (hlabeling : IsOraclePPTOn (encProd encIn encBits) encBool checkLabeling)
    (hquotient : IsOraclePPTOn (encProd encIn encBits) encBool checkQuotient) :
    IsOraclePPTOn encIn encBool
      (binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
        checkLabeling checkQuotient) := by
  have hl := BinaryAffineVerifierInput.enc_labelingWidth_polyTime hprepare
  have hq := BinaryAffineVerifierInput.enc_quotientWidth_polyTime hprepare
  have hx := BinaryAffineVerifierInput.enc_pointWidth_polyTime hprepare
  have hwidth := unary_max.comp (hl.prod (unary_max.comp (hq.prod hx)))
  exact IsOraclePPTOn.bind_with (hwidth.sampleList).isOraclePPTOn
    (isOraclePPTOn_binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel
      prepare checkLabeling checkQuotient hprepare hlabeling hquotient)

end

end Cslib.PCP
