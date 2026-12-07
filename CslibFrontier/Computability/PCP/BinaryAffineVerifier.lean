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

/-!
# A shared-tape binary affine verifier

One sampled tape supplies prefixes to the labeling check, the quotient check, and the
field point decoder. The product and affine comparisons query the same comparison channel
at that point. Each phase runs only when the preceding phase accepts.

## Main results

* `Cslib.PCP.isOraclePPTOn_binaryAffineRandomCheck`: strict oracle time for the shared-tape
  composition given certificates for the two supplied checks and input preparation.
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
