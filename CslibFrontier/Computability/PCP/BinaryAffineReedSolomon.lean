/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineProximityWordCheck
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.PCP.BinaryAffineAgreement
import CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
import CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.Code.VanishingReedSolomon
import CslibFrontier.Tactic.LinarithCast

/-!
# A binary affine verifier with encoded Reed–Solomon subchecks

Use the supplied ordered basis and the modulus of the affine evaluation data for both
Reed–Solomon subchecks. Their data channels are the labeling and quotient channels,
respectively. The auxiliary proof channels are distinct. The two checks use their
designated prefixes of the shared affine tape. The native version tests each word at the
one-eighth cutoff. The paired version also tests each word multiplied by a supplied monomial,
using a separate proof for each multiple. The reduction from source instances to the encoded
affine inputs remains under #8457.

The full-field paired verifier constructs the coordinate masks and computes the tape widths
and monomial shifts from the supplied affine data and answer degree bound.

## Main definitions

* `binaryAffineCanonicalPairedReedSolomonRandomCheck`: the full-field affine verifier with
  paired checks for the labeling and quotient words.

## Main results

* `isOraclePPTOn_binaryAffineReedSolomonRandomCheck`: strict oracle time for the composition.
* `isOraclePPTOn_binaryAffineCanonicalPairedReedSolomonRandomCheck`: strict oracle time for
  the paired composition, including computation of the binary exponents.
* `binaryAffineCanonicalPairedReedSolomonRandomCheck_complete`: a satisfying labeling gives
  an oracle that accepts with probability one.
* `binaryAffineCanonicalPairedReedSolomonRandomCheck_rejection_ge`: a quantitative rejection
  bound for unsatisfiable affine constraints.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal Polynomial

private abbrev Channel := AffineProximityWordOp Unit Unit
private abbrev PairedChannel := AffineProximityWordOp Bool Bool

private def reedSolomonSubcheck {α Op : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (check : α → ℕ → List (List (List Bool)) → List (List Bool) → List Bool →
      WordOracleComp Op Bool)
    (p : α × List Bool) : WordOracleComp Op Bool :=
  let tail := (prepare p.1).modulusTail
  check p.1 tail.length (BinaryField.powerMulTable (tail ++ [true])) (basisWords p.1) p.2

/-- Use fixed-tape encoded Reed–Solomon checks for both the labeling and quotient words.
The affine preparation supplies the shared-tape prefix lengths. The supplied basis words
are used for both checks, with distinct auxiliary proof channels. -/
noncomputable def binaryAffineReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (a : α) : WordOracleComp (AffineProximityWordOp Unit Unit) Bool :=
  binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) prepare
    (reedSolomonSubcheck prepare basisWords (fun _ =>
      reedSolomonEncodedOracleCheckOnTapeWithChannels (.inl (.inl ())) (.inl (.inr ()))))
    (reedSolomonSubcheck prepare basisWords (fun _ =>
      reedSolomonEncodedOracleCheckOnTapeWithChannels (.inr (.inr (.inl ())))
        (.inr (.inr (.inr ()))))) a

private theorem isOraclePPTOn_reedSolomonSubcheck {α : Type} {input : α ↪ List Bool}
    (dataChannel proofChannel : Channel)
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits)) :
    IsOraclePPTOn (encProd input encBits) encBool
      (reedSolomonSubcheck prepare basisWords (fun _ =>
        reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel proofChannel)) := by
  have hinput := fst input encBits
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime (hprepare.comp hinput)
  exact isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel proofChannel
    (length_bits.comp htail)
    (BinaryField.computableInPolyTime_powerMulTable.comp (htail.bitsAppend (const [true])))
    (hbasis.comp hinput) (snd input encBits)

/-- The assembled shared-tape checker is strict oracle PPT given certificates for the affine
preparation and the framed basis words. Reply handling is bounded on all five channels. -/
theorem isOraclePPTOn_binaryAffineReedSolomonRandomCheck {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits)) :
    IsOraclePPTOn input encBool (binaryAffineReedSolomonRandomCheck prepare basisWords) :=
  isOraclePPTOn_binaryAffineRandomCheck _ _ _ _ _ _ hprepare
    (isOraclePPTOn_reedSolomonSubcheck _ _ hprepare hbasis)
    (isOraclePPTOn_reedSolomonSubcheck _ _ hprepare hbasis)

private def pairedReedSolomonSubcheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (data original shifted : PairedChannel) (exponent : α → ℕ) :
    α × List Bool → WordOracleComp PairedChannel Bool :=
  reedSolomonSubcheck prepare basisWords fun x w table basis tape =>
    reedSolomonEncodedOracleCheckOnTapePaired data original shifted w table basis tape (exponent x)

/-- Check both the labeling and quotient words and their respective monomial multiples.
Both tests of a pair read the same data channel and receive the same tape prefix. Within each
proof channel, `false` selects the original proof and `true` selects the shifted proof. -/
private noncomputable def binaryAffinePairedReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (labelingExponent quotientExponent : α → ℕ) (a : α) :
    WordOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) prepare
    (pairedReedSolomonSubcheck prepare basisWords (.inl (.inl ())) (.inl (.inr false))
      (.inl (.inr true)) labelingExponent)
    (pairedReedSolomonSubcheck prepare basisWords (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true))) quotientExponent) a

/-- The paired affine checker is strict oracle PPT given polynomial-time preparation of the
affine data, basis words and both binary exponents. It bounds reply handling on every channel. -/
private theorem isOraclePPTOn_binaryAffinePairedReedSolomonRandomCheck
    {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    {labelingExponent quotientExponent : α → ℕ}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits))
    (hlabeling : ComputableInPolyTime labelingExponent input encNat)
    (hquotient : ComputableInPolyTime quotientExponent input encNat) :
    IsOraclePPTOn input encBool (binaryAffinePairedReedSolomonRandomCheck prepare basisWords
      labelingExponent quotientExponent) := by
  have hinput := fst input encBits
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime (hprepare.comp hinput)
  have hcheck (data original shifted : AffineProximityWordOp Bool Bool) {exponent : α → ℕ}
      (h : ComputableInPolyTime exponent input encNat) :=
    isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapePaired data original shifted
      (length_bits.comp htail)
      (BinaryField.computableInPolyTime_powerMulTable.comp (htail.bitsAppend (const [true])))
      (hbasis.comp hinput) (snd input encBits) (h.comp hinput)
  exact isOraclePPTOn_binaryAffineRandomCheck _ _ _ _ _ _ hprepare
    (hcheck _ _ _ hlabeling) (hcheck _ _ _ hquotient)

private def canonicalPreparation (input : BinaryAffineVerifierInput) : BinaryAffineVerifierInput :=
  let width := input.modulusTail.length
  let coins := reedSolomonTapeBudget width
  { input with labelingWidth := coins, quotientWidth := coins, pointWidth := width }

private theorem canonicalPreparation_polyTime : ComputableInPolyTime canonicalPreparation
    BinaryAffineVerifierInput.enc BinaryAffineVerifierInput.enc := by
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime id'
  have hw := length_bits.comp htail
  have hcoins := computableInPolyTime_reedSolomonTapeBudget.comp hw
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail
    (BinaryAffineVerifierInput.enc_roots_polyTime id')
    (BinaryAffineVerifierInput.enc_slots_polyTime id')
    (BinaryAffineVerifierInput.enc_terms_polyTime id') hcoins hcoins hw

private def nativeCutoff (p : BinaryAffineVerifierInput) : ℕ :=
  2 ^ p.modulusTail.length / 8

/-- Prepare the paired affine verifier using the supplied modulus tail followed by its monic
leading bit. The constructor uses the full coordinate basis and derives the three tape widths
and the shifts from the affine input and the binary answer degree bound. Each shift is the
native cutoff minus its target cutoff, with natural subtraction giving zero if the target
exceeds the native cutoff. -/
noncomputable def binaryAffineCanonicalPairedReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) :
    WordOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffinePairedReedSolomonRandomCheck (canonicalPreparation ∘ prepare)
    (fun x => BitString.listSingles (prepare x).modulusTail.length)
    (fun x => nativeCutoff (prepare x) - (prepare x).roots.length)
    (fun x => nativeCutoff (prepare x) -
      (prepare x).slots.length * answerDegree x * ((prepare x).roots.length - 1)) a

/-- The full-field verifier is strict oracle PPT in the encoded affine data and binary answer
degree bound. The field-size power is kept in binary when computing the shifts. -/
theorem isOraclePPTOn_binaryAffineCanonicalPairedReedSolomonRandomCheck
    {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {answerDegree : α → ℕ}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hdegree : ComputableInPolyTime answerDegree input encNat) :
    IsOraclePPTOn input encBool (binaryAffineCanonicalPairedReedSolomonRandomCheck
      prepare answerDegree) := by
  have hw := length_bits.comp (BinaryAffineVerifierInput.enc_modulusTail_polyTime hprepare)
  have hcutoff := binary_div' (binary_two_pow.comp hw) (const 8)
  have hroots := (length_list encBits).comp
    (BinaryAffineVerifierInput.enc_roots_polyTime hprepare)
  have hslots := (length_list AffineLabelSlot.enc).comp
    (BinaryAffineVerifierInput.enc_slots_polyTime hprepare)
  have hquotient := binary_mul' (binary_mul' (unary_to_binary.comp hslots) hdegree)
    (unary_to_binary.comp (unary_sub' hroots (const 1)))
  exact isOraclePPTOn_binaryAffinePairedReedSolomonRandomCheck
    (canonicalPreparation_polyTime.comp hprepare) (bitsSingles.comp hw)
    (binary_sub' hcutoff (unary_to_binary.comp hroots)) (binary_sub' hcutoff hquotient)

private theorem listSingles_eq_basisWords {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F]
    {w : ℕ} (B : Module.Basis (Fin w) (ZMod 2) F) :
    BitString.listSingles w = List.ofFn (BinaryField.fieldBits B ∘ B) := by
  rw [BitString.listSingles_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  change (Pi.single i true : Fin w → Bool) j = BitString.bitEquiv (B.equivFun (B i) j)
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self]
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same, Finsupp.single_eq_same, map_one]
    rfl
  · simp only [Pi.single_apply, ite_eq_right h, Finsupp.single_eq_of_ne h, map_zero]

private noncomputable def canonicalPairedSubcheck (p : BinaryAffineVerifierInput)
    (data original shifted : PairedChannel) (cutoff : ℕ) :
    Unit × List Bool → WordOracleComp PairedChannel Bool :=
  let B := BinaryField.modulusBasis p.modulusTail
  let n := Nat.card (AdjoinRoot (polyOfBits (p.modulusTail ++ [true])))
  pairedReedSolomonSubcheck (fun _ : Unit => canonicalPreparation p)
    (fun _ => List.ofFn (BinaryField.fieldBits B ∘ B)) data original shifted
    (fun _ => n / 8 - cutoff)

private theorem exists_affinePairedSubcheck_accept {p : BinaryAffineVerifierInput}
    (hw : 2 ≤ p.modulusTail.length)
    (hmod : p.modulusTail ++ [true] = BinaryField.modulusBits p.modulusTail.length)
    (data original shifted : PairedChannel) (reply : PairedChannel × List Bool → List Bool)
    (cutoff : ℕ) :
    let w := p.modulusTail.length
    let F := AdjoinRoot (polyOfBits (p.modulusTail ++ [true]))
    let B := BinaryField.modulusBasis p.modulusTail
    let n := Nat.card F
    let denominator := 200 + 10 * p.slots.length
    let subcheck := canonicalPairedSubcheck p data original shifted cutoff
    let verdict := fun tape => ProbComp.eval ((subcheck ((), tape)).run (fun q => pure (reply q)))
    let bound := 1 / ((denominator : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (w - 5))
    ∃ accept : List Bool → Bool, (∀ tape, verdict tape = PMF.pure (accept tape)) ∧
      ((∀ f : F[X], f.degree < cutoff → n ≤ denominator * Nat.card {x : F |
        BinaryField.fieldOfBits B (reply (data, BinaryField.fieldBits B x)) ≠ f.eval x}) →
        bound.toReal ≤ ((BitString.uniformList (reedSolomonTapeBudget w)).toOuterMeasure
          {seed | accept seed = false}).toReal) := by
  intro w F B n denominator subcheck verdict bound
  have hdet (tape : List Bool) : ∃ b, verdict tape = PMF.pure b := by
    obtain ⟨b, hb⟩ := exists_run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure
      data original shifted w (BinaryField.powerMulTable (p.modulusTail ++ [true]))
      (List.ofFn (BinaryField.fieldBits B ∘ B)) tape (n / 8 - cutoff) reply
    exact ⟨b, (congrArg ProbComp.eval hb).trans (ProbComp.eval_pure _)⟩
  let accept : List Bool → Bool := fun tape => (hdet tape).choose
  have haccept : verdict = PMF.pure ∘ accept := funext fun tape => (hdet tape).choose_spec
  refine ⟨accept, fun tape => (hdet tape).choose_spec, fun hfar => ?_⟩
  rw [show {seed | accept seed = false} = accept ⁻¹' ({false} : Set Bool) from rfl,
    ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, PMF.map, ← haccept]
  have hfinite : bound ≠ ∞ := by
    apply ENNReal.div_ne_top ENNReal.one_ne_top
    positivity
  apply (ENNReal.toReal_le_toReal hfinite (PMF.apply_ne_top _ _)).mpr
  by_contra! hsmall
  have hdenom : 3 ≤ denominator := by dsimp [denominator]; omega
  obtain ⟨f, hf, herror⟩ := exists_polynomial_close_of_canonicalPairedRejection hw hmod
    data original shifted reply hdenom hsmall
  exact (not_lt_of_ge (hfar f (hf.trans_le (by exact_mod_cast min_le_left cutoff (n / 8))))) herror

private theorem exists_affineComparisonAndQuotient {K : Type*} [Field K] {k d : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) K) (scale offset : Fin k → K)
    (H : Finset K) (hH : H.Nonempty) (labeling : K[X]) (hlabel : labeling.natDegree ≤ H.card - 1)
    (haddress : constraint.degreeOf (Fin.last k) ≤ H.card - 1)
    (hanswer : ∀ i : Fin k, constraint.degreeOf i.castSucc ≤ d)
    (hzero : ∀ x ∈ H, affineConstraintEval constraint scale offset labeling.eval x = 0) :
    ∃ comparison quotient : K[X], quotient.degree < (k * d * (H.card - 1) : ℕ) ∧
      (∀ x, comparison.eval x = affineConstraintEval constraint scale offset labeling.eval x) ∧
      ∀ x, comparison.eval x = (Lagrange.nodal H id).eval x * quotient.eval x := by
  classical
  let quotientDegree := k * d * (H.card - 1)
  have hs : ∑ i : Fin k, constraint.degreeOf i.castSucc ≤ k * d := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hanswer i)
  obtain ⟨comparison, hdegree, heval⟩ :=
    exists_affineConstraintComposition constraint labeling scale offset
  have hcomparison : comparison.degree < (quotientDegree + H.card : ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    exact_mod_cast (show comparison.natDegree < quotientDegree + H.card from
      (hdegree.trans (Nat.add_le_add (Nat.mul_le_mul hs hlabel) haddress)).trans_lt
        (by have := hH.card_pos; dsimp only [quotientDegree]; omega))
  have hvanishing : comparison.eval ∈ Code.vanishingReedSolomon id H (quotientDegree + H.card) :=
    Code.mem_vanishingReedSolomon.mpr
      ⟨comparison, hcomparison, fun x hx => (heval x).trans (hzero x hx), rfl⟩
  obtain ⟨word, hword, heq⟩ := Code.mem_vanishingReedSolomon_iff_quotient.mp hvanishing
  rw [Nat.add_sub_cancel] at hword
  obtain ⟨quotient, hquotient, rfl⟩ := Code.mem_reedSolomon.mp hword
  exact ⟨comparison, quotient, hquotient, heval, fun x => (congrFun heq x).symm⟩

section

variable {α : Type} (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α)

local notation "p" => prepare a
local notation "answerBound" => answerDegree a
local notation "g" => polyOfBits (BinaryAffineVerifierInput.modulusTail p ++ [true])
local notation "F" => AdjoinRoot g
local notation "B" => BinaryField.modulusBasis (BinaryAffineVerifierInput.modulusTail p)

private theorem natCard_affineField : Nat.card F = 2 ^ (p).modulusTail.length := by
  rw [Nat.card_congr (B).equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card, ZMod.card]

private theorem run_canonicalPairedVerifier_eq [fieldFact : Fact (Irreducible g)]
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (hroots : ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup) :
    let h := ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset.card
    (binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a).run
      (fun q => pure (reply q)) =
      (binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ())))
        (fun _ : Unit => canonicalPreparation p)
        (canonicalPairedSubcheck p (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) h)
        (canonicalPairedSubcheck p (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
          (.inr (.inr (.inr true))) ((p).slots.length * answerBound * (h - 1))) ()).run
            (fun q => pure (reply q)) := by
  intro h
  let _ : Fact (Irreducible (polyOfBits ((canonicalPreparation p).modulusTail ++ [true]))) :=
    fieldFact
  have hrootCount : h = (p).roots.length :=
    (List.toFinset_card_of_nodup hroots).trans (List.length_map _)
  simp only [binaryAffineCanonicalPairedReedSolomonRandomCheck,
    binaryAffinePairedReedSolomonRandomCheck, Function.comp_def, canonicalPairedSubcheck]
  rw [run_binaryAffineRandomCheck _ _ _ (fun x => canonicalPreparation (prepare x))
      _ _ a reply (by exact hroots),
    run_binaryAffineRandomCheck _ _ _ (fun _ : Unit => canonicalPreparation p)
      _ _ () reply (by exact hroots)]
  simp only [pairedReedSolomonSubcheck, reedSolomonSubcheck, listSingles_eq_basisWords B,
    ← hrootCount, nativeCutoff, ← natCard_affineField prepare a, Function.comp_def]

/-- For a nonempty set of vanishing points and a satisfying labeling polynomial of degree
at most `|H| - 1`, there is a fixed oracle that makes the canonical paired affine verifier
accept with probability one. The two target cutoffs must fit the native cutoff. The oracle
supplies the labeling, composed constraint polynomial, nodal quotient, and the two proof pairs. -/
theorem binaryAffineCanonicalPairedReedSolomonRandomCheck_complete
    [fieldFact : Fact (Irreducible g)]
    (hmod : (p).modulusTail ++ [true] = BinaryField.modulusBits (p).modulusTail.length)
    (constraint : MvPolynomial (Fin ((p).slots.length + 1)) F)
    (hconstraint : @BinaryField.polynomialOfTerms F _ _ _ B (p).terms =
      MvPolynomial.rename Fin.val constraint)
    (hroots : ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup)
    (labeling : F[X]) :
    let k := (p).slots.length
    let H := ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let scale (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].scale)
    let offset (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].offset)
    H.Nonempty → labeling.natDegree ≤ H.card - 1 →
    constraint.degreeOf (Fin.last k) ≤ H.card - 1 →
    (∀ i : Fin k, constraint.degreeOf i.castSucc ≤ answerBound) →
    H.card ≤ Nat.card F / 8 → k * answerBound * (H.card - 1) ≤ Nat.card F / 8 →
    (∀ x ∈ H, affineConstraintEval constraint scale offset labeling.eval x = 0) →
    ∃ reply : AffineProximityWordOp Bool Bool × List Bool → List Bool,
      ProbComp.eval ((binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a).run
        (fun q => pure (reply q))) = PMF.pure true := by
  intro k H scale offset hH hlabel haddress hanswer hlabelCutoff hquotientCutoff hzero
  classical
  let quotientDegree := k * answerBound * (H.card - 1)
  have hlabelDegree : labeling.degree < (H.card : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast
      (show labeling.natDegree < H.card by have := hH.card_pos; omega))
  obtain ⟨comparison, quotient, hquotientDegree, heval, hproduct⟩ :=
    exists_affineComparisonAndQuotient constraint scale offset H hH labeling hlabel
      haddress hanswer hzero
  have hw : 2 ≤ (p).modulusTail.length := by
    rw [natCard_affineField prepare a] at hlabelCutoff
    by_contra! hwidth
    have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (p).modulusTail.length ≤ 1 by omega)
    have := hH.card_pos
    omega
  let labelChannel : PairedChannel := .inl (.inl ())
  let comparisonChannel : PairedChannel := .inr (.inl ())
  let quotientChannel : PairedChannel := .inr (.inr (.inl ()))
  let answer (f : F[X]) (addr : List Bool) :=
    BinaryField.fieldBits B (f.eval (BinaryField.fieldOfBits B addr))
  have hanswerEval (f : F[X]) (x : F) :
      BinaryField.fieldOfBits B (answer f (BinaryField.fieldBits B x)) = f.eval x := by
    simp only [answer, BinaryField.fieldOfBits_fieldBits]
  obtain ⟨labelReply, hlabelData, hlabelProof⟩ := exists_proofs_canonicalPairedCheck_of_degree_lt
    hw hmod labelChannel (.inl (.inr false)) (.inl (.inr true))
    (by decide) (by decide) (by decide) hlabelCutoff labeling hlabelDegree
    (answer labeling) (hanswerEval labeling)
  obtain ⟨quotientReply, hquotientData, hquotientProof⟩ :=
    exists_proofs_canonicalPairedCheck_of_degree_lt hw hmod quotientChannel
      (.inr (.inr (.inr false))) (.inr (.inr (.inr true))) (by decide) (by decide) (by decide)
      hquotientCutoff quotient hquotientDegree (answer quotient) (hanswerEval quotient)
  let reply : PairedChannel × List Bool → List Bool := fun
    | (.inl (.inl ()), addr) => answer labeling addr
    | (.inl (.inr bit), addr) => labelReply (.inl (.inr bit), addr)
    | (.inr (.inl ()), addr) => answer comparison addr
    | (.inr (.inr (.inl ())), addr) => answer quotient addr
    | (.inr (.inr (.inr bit)), addr) => quotientReply (.inr (.inr (.inr bit)), addr)
  let prepared := canonicalPreparation p
  let _ : Fact (Irreducible (polyOfBits (prepared.modulusTail ++ [true]))) := fieldFact
  let labelCheck := canonicalPairedSubcheck p labelChannel (.inl (.inr false)) (.inl (.inr true))
    H.card
  let quotientCheck := canonicalPairedSubcheck p quotientChannel (.inr (.inr (.inr false)))
    (.inr (.inr (.inr true))) quotientDegree
  have hlabelLaw (tape : List Bool) (htape : tape.length = prepared.labelingWidth) :
      ProbComp.eval ((labelCheck ((), tape)).run (fun q => pure (reply q))) = PMF.pure true :=
    hlabelProof reply (fun addr => (hlabelData addr).symm) (fun _ => rfl) (fun _ => rfl) tape htape
  have hquotientLaw (tape : List Bool) (htape : tape.length = prepared.quotientWidth) :
      ProbComp.eval ((quotientCheck ((), tape)).run (fun q => pure (reply q))) = PMF.pure true :=
    hquotientProof reply (fun addr => (hquotientData addr).symm) (fun _ => rfl) (fun _ => rfl)
      tape htape
  refine ⟨reply, ?_⟩
  rw [run_canonicalPairedVerifier_eq prepare answerDegree a reply hroots]
  refine (eval_run_binaryAffineRandomCheck_of_subcheck_agreement labelChannel comparisonChannel
    quotientChannel (fun _ : Unit => prepared) labelCheck quotientCheck () constraint hconstraint
    hroots reply (fun _ => true) (fun _ => true) hlabelLaw hquotientLaw).trans ?_
  let coins := BitString.uniformList
    (max prepared.labelingWidth (max prepared.quotientWidth prepared.pointWidth))
  refine Eq.trans ?_ (PMF.map_const coins true)
  apply congrArg (coins.map ·)
  funext seed
  let point : F := decodeBinaryEvaluationPoint g (p).modulusTail.length seed
  simp only [prepared, canonicalPreparation, reply, labelChannel, comparisonChannel,
    quotientChannel, Function.const_apply, affineProximityCheck, vanishingReedSolomonCheck,
    Bool.true_and, id_eq]
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
  · erw [hanswerEval, hanswerEval]
    exact hproduct point
  · erw [hanswerEval, funext (hanswerEval labeling)]
    exact heval point

/-- For the canonical modulus and the full power basis, the paired affine verifier rejects
an unsatisfiable constraint system with probability at least
`1 / ((200 + 10 * slots) * factor)`, where `factor` is the Reed–Solomon soundness
factor. The affine degree budgets determine the monomial exponents. Both Reed–Solomon pairs
use uniform prefixes of the same tape and their own proof channels. All tape widths and basis
words are computed from the modulus width. This applies the
consistency argument of [BenSassonSudan2008], §3.3.1 to the canonical word verifier. -/
theorem binaryAffineCanonicalPairedReedSolomonRandomCheck_rejection_ge
    [fieldFact : Fact (Irreducible g)]
    (hw : 2 ≤ (p).modulusTail.length)
    (hmod : (p).modulusTail ++ [true] = BinaryField.modulusBits (p).modulusTail.length)
    (constraint : MvPolynomial (Fin ((p).slots.length + 1)) F)
    (hconstraint : @BinaryField.polynomialOfTerms F _ _ _ B (p).terms =
      MvPolynomial.rename Fin.val constraint)
    (hroots : ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    let k := (p).slots.length
    let H := ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let scale (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].scale)
    let offset (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].offset)
    let bound := (1 : ℝ≥0∞) / (((200 + 10 * k : ℕ) : ℝ≥0∞) *
      (880 : ℝ≥0∞) ^ Nat.clog 2 ((p).modulusTail.length - 5))
    (∀ i, scale i ≠ 0) →
    constraint.degreeOf (Fin.last k) ≤ H.card - 1 →
    (∀ i : Fin k, constraint.degreeOf i.castSucc ≤ answerBound) →
    100 * ((k * answerBound + 1) * (H.card - 1)) < Nat.card F →
    (∀ f : F[X], f.natDegree ≤ H.card - 1 →
      ∃ x ∈ H, affineConstraintEval constraint scale offset f.eval x ≠ 0) →
    bound ≤ (ProbComp.eval ((binaryAffineCanonicalPairedReedSolomonRandomCheck
      prepare answerDegree a).run (fun q => pure (reply q)))) false := by
  intro k H scale offset bound hscale haddress hanswer hfield hunsat
  classical
  let _ : Finite F := Finite.of_equiv _ (B).equivFun.toEquiv.symm
  let fieldFintype : Fintype F := Fintype.ofFinite F
  have hfield' : 100 * ((k * answerBound + 1) * (H.card - 1)) < Fintype.card F := by
    simpa only [Nat.card_eq_fintype_card] using hfield
  let prepared := canonicalPreparation p
  let _ : Fact (Irreducible (polyOfBits (prepared.modulusTail ++ [true]))) := fieldFact
  rw [run_canonicalPairedVerifier_eq prepare answerDegree a reply hroots]
  let labelChannel : PairedChannel := .inl (.inl ())
  let quotientChannel : PairedChannel := .inr (.inr (.inl ()))
  let labelCheck := canonicalPairedSubcheck p labelChannel (.inl (.inr false)) (.inl (.inr true))
    H.card
  let quotientCheck := canonicalPairedSubcheck p quotientChannel (.inr (.inr (.inr false)))
    (.inr (.inr (.inr true))) (k * answerBound * (H.card - 1))
  obtain ⟨labelAccept, hlabelLaw, hlabelBound⟩ := exists_affinePairedSubcheck_accept
    hw hmod labelChannel (.inl (.inr false)) (.inl (.inr true)) reply H.card
  obtain ⟨quotientAccept, hquotientLaw, hquotientBound⟩ := exists_affinePairedSubcheck_accept
    hw hmod quotientChannel (.inr (.inr (.inr false))) (.inr (.inr (.inr true))) reply
    (k * answerBound * (H.card - 1))
  let word (data : PairedChannel) (x : F) :=
    BinaryField.fieldOfBits B (reply (data, BinaryField.fieldBits B x))
  have hdist (data : PairedChannel) (f : F[X]) :
      Nat.card {x : F | word data x ≠ f.eval x} = hammingDist (word data) f.eval := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_ofPred_eq, hammingDist]
  have hmain := @binaryAffineRandomCheck_rejection_ge_of_subcheck_agreement _ Unit
    labelChannel (.inr (.inl ())) quotientChannel (fun _ => prepared)
    labelCheck quotientCheck () fieldFact fieldFintype answerBound bound.toReal bound.toReal
    constraint hconstraint hroots le_rfl reply
    labelAccept quotientAccept (fun tape _ => hlabelLaw tape) (fun tape _ => hquotientLaw tape)
    hscale haddress hanswer hfield' hunsat
  have hbound : bound.toReal ≤ (1 / 200 : ℝ) := by
    simp only [bound, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    apply one_div_le_one_div_of_le (by norm_num)
    have hdenom : (200 : ℝ) ≤ ((200 + 10 * k : ℕ) : ℝ) := by exact_mod_cast (by omega :
      200 ≤ 200 + 10 * k)
    exact hdenom.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  rw [min_eq_left hbound, min_self] at hmain
  have hfinite : bound ≠ ∞ := by
    apply ENNReal.div_ne_top ENNReal.one_ne_top
    positivity
  apply (ENNReal.toReal_le_toReal hfinite (PMF.apply_ne_top _ _)).mp
  rw [← PMF.toOuterMeasure_apply_singleton]
  apply hmain
  · intro hfar
    apply hlabelBound
    intro f hf
    change Nat.card F ≤ (200 + 10 * k) * Nat.card {x : F | word labelChannel x ≠ f.eval x}
    erw [hdist labelChannel f, Nat.card_eq_fintype_card]
    refine (hfar f.eval (Code.eval_mem_reedSolomon id hf)).le.trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (show 10 * k ≤ 200 + 10 * k by omega)
  · intro hfar
    apply hquotientBound
    intro f hf
    change Nat.card F ≤ (200 + 10 * k) * Nat.card {x : F | word quotientChannel x ≠ f.eval x}
    erw [hdist quotientChannel f, Nat.card_eq_fintype_card]
    have hf' := hfar f.eval (Code.eval_mem_reedSolomon id hf)
    change (1 / 200 : ℝ) ≤ (hammingDist (word quotientChannel) f.eval : ℝ) / Fintype.card F at hf'
    have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hpos] at hf'
    have hq : Fintype.card F ≤ 200 * hammingDist (word quotientChannel) f.eval := by
      cast_linarith only [hf']
    exact hq.trans (Nat.mul_le_mul_right _ (by omega))

end

end Cslib.PCP
