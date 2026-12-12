/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- Reduce the assembled verifier programs and their affine comparison, vanishing, and leaf phases.
import all CslibFrontier.Computability.PCP.AffineLabelReads
import all CslibFrontier.Computability.PCP.AffineWordComparison
import all CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
import all CslibFrontier.Computability.PCP.BinaryAffineVerifier
import all CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import all CslibFrontier.Computability.PCP.ReedSolomonLeafCheck
import all CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
import all CslibFrontier.Computability.PCP.ReedSolomonFunctionOracle
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import all CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.PCP.BinaryEvaluationDomain
import CslibFrontier.Computability.PCP.VanishingReedSolomonCheck
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import Mathlib.Algebra.Field.Rat

/-!
# Algebraic PCP runtime and Reed–Solomon verifier tests

Executable monadic traces and completeness/rejection fixtures for affine label reads, affine word
comparison, vanishing Reed–Solomon checks, Reed–Solomon leaf checks, and the shared-tape binary
affine Reed–Solomon verifier.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPAlgebraicRuntime

open Cslib Cslib.BinaryField Cslib.PCP Cslib.Probability OracleComp
open scoped ENNReal Polynomial

/-! ### Affine label reads and word comparison -/

-- Over X² + X + 1, read X · X and X + (X + 1) in order; extra oracle reply bit is dropped.
example :
    (readAffineLabels true
        [⟨[false, true], []⟩, ⟨[true], [true, true]⟩] [true, true] [false, true]).run
        (fun (channel, addr) => pure (if channel then addr ++ [true] else [])) =
      pure [[true, true], [true, false]] := by
  rw [run_readAffineLabels]
  rfl

private def wordCompInput : AffineWordComparison where
  modulusTail := [true, true]
  table := powerMulTable [true, true, true]
  slots := [⟨[true], [true]⟩]
  terms := [⟨[true], [0]⟩, ⟨[true], [1]⟩]
  point := [false, true]

private def wordCompReply (corrupt : Bool) (request : Bool × List Bool) : List Bool :=
  if request.1 then
    if request.2 = [true, true] then [true, true, true] else []
  else if request.2 = [false, true] ∧ corrupt = false then [true] else []

example (corrupt : Bool) :
    (wordCompInput.check true false).run (fun request => pure (wordCompReply corrupt request)) =
      pure !corrupt := by
  simp only [AffineWordComparison.check, ProbOracleComp.run_bind, run_readAffineLabels, pure_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
  cases corrupt <;> rfl

/-! ### Vanishing Reed–Solomon and product checks -/

example :
    {seed : Bool | vanishingReedSolomonCheck (fun _ : Bool => (0 : ℚ)) ∅ id
      (fun _ (_ : Unit) seed => !seed) (fun i => if i then 1 else 0) (fun _ => 0) () seed =
        false} = {true} := by
  ext seed
  cases seed <;> simp [vanishingReedSolomonCheck, Lagrange.nodal_empty]

example (reply : Bool) :
    evalPure (sumPure (fun _ : Bool => (1 : ℚ)) (sumPure (fun _ : Bool => (1 : ℚ))
        (fun _ : Unit => reply)))
      (vanishingReedSolomonOracleCheck (proofSpec := fun _ : Unit => Bool)
        (fun _ : Bool => (0 : ℚ)) ∅ (fun _ => true) (fun _ => query (Sum.inr ())) ()) = reply := by
  rw [evalPure_vanishingReedSolomonOracleCheck]
  simp [vanishingReedSolomonCheck, Lagrange.nodal_empty]

-- Modulo zero the surplus bit survives reduction, so truncating the tape changes the result.
example :
    (decodeBinaryEvaluationPoint (0 : (ZMod 2)[X]) 1 [true, true] : AdjoinRoot 0) ≠
      AdjoinRoot.mk 0 (polyOfBits [true, true]) := by
  change AdjoinRoot.mk 0 (polyOfBits [true]) ≠ AdjoinRoot.mk 0 (polyOfBits [true, true])
  rw [ne_eq, AdjoinRoot.mk_eq_mk, zero_dvd_iff]
  intro h
  have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) (sub_eq_zero.mp h)
  simp [BitString.bitEquiv_symm_true] at hcoeff

example (correct : Bool) :
    (BinaryEvaluationInput.productCheck false true
      { modulusTail := [true, true], width := 3, roots := [[false, false]],
        tape := [true, false, true, true] }).run
      (fun call => pure (if call.2 = [false, true] then
        if call.1 then [false, true, true] else [correct, true, true]
        else if call.1 then [] else [true])) = pure correct := by
  cases correct <;> rfl

example :
    (BinaryEvaluationInput.productCheck false true
      { modulusTail := [true, true], width := 2, roots := [[true, true]],
        tape := [false, true] }).run
      (fun call => pure (if call.1 then [true, false] else [true])) = pure true := rfl

-- A rejecting quotient verifier leaves both product channels untouched.
example :
    (binaryVanishingRandomCheck false true (fun _ : Unit => [true]) (fun _ => [])
      (fun _ => 0) (fun _ => 0) (fun _ => pure false) ()).runLog
      (fun _ => pure [true]) = pure (false, []) := rfl

/-! ### Reed–Solomon leaf checks -/

example :
    fieldOfBits (modulusBasis [true, true]) [false, true, true] =
      AdjoinRoot.root (polyOfBits ([true, true] ++ [true])) := by
  rw [fieldOfBits_modulusBasis]
  change AdjoinRoot.mk _ (polyOfBits [false, true]) = _
  rw [show polyOfBits [false, true] = Polynomial.X from
    (polyOfBits_bits 2).trans polyOfCode_two, AdjoinRoot.mk_X]

example :
    let points := BitString.enumList 3
    let word := points.map fun point => (point, [true, false, false])
    let corrupted := word.set 7 (points.getD 7 [], [false, false, false])
    points.length = 8 ∧ points.Nodup ∧
      reedSolomonLeafCheck (fieldTable 3) 3 word = true ∧
      reedSolomonLeafCheck (fieldTable 3) 3 corrupted = false := by
  decide +kernel

example :
    let basis := [[true, false, false], [false, true, false], [false, false, true]]
    let check := reedSolomonEncodedOracleCheck 3 (fieldTable 3) basis
    let answer := [true, false, false, true]
    let corrupt := fun q : Bool × List Bool =>
      if q = (false, [true, true, true]) then [false, false, false, true] else answer
    check.run (fun _ => pure answer) = pure true ∧
      check.run (fun q => pure (corrupt q)) = pure false := by
  dsimp only
  simp (disch := decide) only [reedSolomonEncodedOracleCheck, checkEncodedPath,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, sampleReedSolomonEncodedPath_of_small,
    pure_bind, reedSolomonLeafOracleCheck, ProbOracleComp.run_map,
    ReedSolomonLeafRequestPlan.run_read, map_pure]
  constructor <;> apply congrArg (pure : Bool → ProbComp Bool) <;> decide +kernel

/-! ### Shared-tape binary affine verifier and Reed–Solomon composition -/

private def tapeInput : BinaryAffineVerifierInput where
  modulusTail := [true, true]
  roots := []
  slots := [⟨[true], [true]⟩]
  terms := [⟨[true], [0]⟩, ⟨[true], [1]⟩]
  labelingWidth := 1
  quotientWidth := 2
  pointWidth := 2

private def tapeReply (corrupt : Bool) (request : Fin 3 × List Bool) : List Bool :=
  if request.1 = 0 then [!corrupt, true, true] else [true]

example (corrupt : Bool) :
    (binaryAffineCheckOnTape (0 : Fin 3) 1 2 (fun _ : Unit => tapeInput)
      (fun p => pure (p.2 == [false])) (fun p => pure (p.2 == [false, true]))
      () [false, true, true]).runLog (fun q => pure (tapeReply corrupt q)) =
      pure (!corrupt, [((1, [false, true]), [true]), ((2, [false, true]), [true]),
        ((0, [true, true]), [!corrupt, true, true]), ((1, [false, true]), [true])]) := by
  cases corrupt <;> rfl

private abbrev reedSolomonInput : BinaryAffineVerifierInput where
  modulusTail := [true, true, false]
  roots := []
  slots := [⟨[true], [true]⟩]
  terms := [⟨[false, true], [0]⟩]
  labelingWidth := 0
  quotientWidth := 0
  pointWidth := 0

private def reedSolomonBasis : List (List Bool) :=
  [[true, false, false], [false, true, false], [false, false, true]]

private def reedSolomonReply {LabelProof QuotientProof : Type} (corrupt : Bool)
    (q : AffineProximityWordOp LabelProof QuotientProof × List Bool) : List Bool :=
  match q.1 with
  | .inl (.inl ()) => [!corrupt, false, false, true]
  | .inr (.inl ()) | .inr (.inr (.inl ())) => [false, true]
  | _ => []

private noncomputable def runReedSolomonFixture {LabelProof QuotientProof : Type}
    (check : FunctionOracleComp (AffineProximityWordOp LabelProof QuotientProof) Bool)
    (corrupt : Bool) :=
  OracleComp.interpret (m := Id) (fun n => (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))
    (check.runLog (fun q => pure (reedSolomonReply corrupt q)))

private noncomputable def affineRun :=
  runReedSolomonFixture (binaryAffineReedSolomonRandomCheck (fun _ : Unit => reedSolomonInput)
    (fun _ => reedSolomonBasis) ())

example :
    (affineRun false).1 = true ∧ (affineRun true).1 = false ∧
    (affineRun false).2.contains ((.inl (.inl ()), [false, false, true]),
      [true, false, false, true]) = true ∧
    (affineRun false).2.contains ((.inr (.inr (.inl ())), [false, false, true]),
      [false, true]) = true := by
  decide +kernel

example :
    let check (labelingExponent quotientExponent : ℕ) := runReedSolomonFixture
      (binaryAffinePairedReedSolomonRandomCheck (fun _ : Unit => reedSolomonInput)
        (fun _ => reedSolomonBasis) (fun _ => labelingExponent)
        (fun _ => quotientExponent) ()) false
    let reachedQuotient (log : List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool)) :=
      log.any fun entry => entry.1.1 == .inr (.inr (.inl ()))
    (check 0 0).1 = true ∧ (check 1 0).1 = false ∧ (check 0 1).1 = false ∧
      reachedQuotient (check 1 0).2 = false ∧ reachedQuotient (check 0 1).2 = true := by
  decide +kernel

private abbrev gf8Input (includeLabel : Bool) : BinaryAffineVerifierInput :=
  { reedSolomonInput with
    roots := [[]]
    terms := if includeLabel then [⟨[true], [0]⟩, ⟨[true], []⟩] else [⟨[true], []⟩] }

private noncomputable abbrev gf8Modulus := polyOfBits (reedSolomonInput.modulusTail ++ [true])
private noncomputable abbrev GF8 := AdjoinRoot gf8Modulus

private theorem gf8Canonical :
    reedSolomonInput.modulusTail ++ [true] = modulusBits 3 := by decide +kernel

local instance : Fact (Irreducible gf8Modulus) := ⟨by
  rw [gf8Modulus, gf8Canonical, polyOfBits_modulusBits (by decide : 3 ≠ 0)]
  exact irreducible_leastIrreducible 3⟩

private noncomputable def gf8Constraint (includeLabel : Bool) : MvPolynomial (Fin 2) GF8 :=
  if includeLabel then MvPolynomial.X 0 + 1 else 1

private def gf8Degree (includeLabel : Bool) : ℕ := if includeLabel then 1 else 0

private theorem gf8OneResidue : AdjoinRoot.mk gf8Modulus (polyOfBits [true]) = 1 := by
  simpa only [polyOfBits_cons, BitString.bitEquiv_symm_true, Polynomial.C_1, polyOfBits_nil,
    mul_zero, add_zero] using map_one (AdjoinRoot.mk gf8Modulus)

private theorem gf8Terms (includeLabel : Bool) :
    @polynomialOfTerms GF8 _ _ _ (modulusBasis reedSolomonInput.modulusTail)
      (gf8Input includeLabel).terms = MvPolynomial.rename Fin.val (gf8Constraint includeLabel) := by
  cases includeLabel <;>
    simp [polynomialOfTerms_eq_sum, gf8Constraint, fieldOfBits_modulusBasis_one]

private theorem gf8Roots (includeLabel : Bool) :
    ((gf8Input includeLabel).roots.map (AdjoinRoot.mk gf8Modulus ∘ polyOfBits)).toFinset = {0} := by
  simp [polyOfBits_nil]

private theorem gf8Card : Nat.card GF8 = 8 :=
  natCard_adjoinRoot_append_true reedSolomonInput.modulusTail

example :
    ∃ reply : AffineProximityWordOp Bool Bool × List Bool → List Bool,
      ProbComp.eval ((binaryAffineCanonicalPairedReedSolomonRandomCheck gf8Input gf8Degree true).run
        (fun q => pure (reply q))) = PMF.pure true := by
  classical
  apply binaryAffineCanonicalPairedReedSolomonRandomCheck_complete gf8Input gf8Degree true
    gf8Canonical (gf8Constraint true) (gf8Terms true) (by simp [gf8Input]) 1
  · rw [gf8Roots]; exact Finset.singleton_nonempty _
  · rw [gf8Roots, Finset.card_singleton, Polynomial.natDegree_one]
  · change MvPolynomial.degreeOf (Fin.last 1) (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) GF8) ≤
      (((gf8Input true).roots.map (AdjoinRoot.mk gf8Modulus ∘ polyOfBits)).toFinset).card - 1
    rw [gf8Roots]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (by simp [MvPolynomial.degreeOf_X])
  · intro i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change MvPolynomial.degreeOf (0 : Fin 2) (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) GF8) ≤ 1
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (by simp)
  · rw [gf8Roots, Finset.card_singleton, gf8Card]
  · rw [gf8Roots, Finset.card_singleton]; exact Nat.zero_le _
  · intro x _
    have hone : (1 : GF8) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using
        congrArg (algebraMap (ZMod 2) GF8) (by decide : (1 : ZMod 2) + 1 = 0)
    have hindex : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    simp only [affineConstraintEval, gf8Constraint, ite_true, Polynomial.eval_one]
    change MvPolynomial.eval (Fin.snoc (fun _ => (1 : GF8)) (x : GF8))
      (MvPolynomial.X (0 : Fin 2) + 1) = 0
    rw [map_add, MvPolynomial.eval_X, map_one, hindex, Fin.snoc_castSucc, hone]

example (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    let verdict := ProbComp.eval
      ((binaryAffineCanonicalPairedReedSolomonRandomCheck gf8Input gf8Degree false).run
        (fun q => pure (reply q)))
    (1 : ℝ≥0∞) / 210 ≤ verdict false := by
  classical
  have h := binaryAffineCanonicalPairedReedSolomonRandomCheck_rejection_ge gf8Input gf8Degree
    false (by decide) gf8Canonical (gf8Constraint false) (gf8Terms false) (by simp) reply
    (fun i => by
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change AdjoinRoot.mk gf8Modulus (polyOfBits [true]) ≠ 0
      exact gf8OneResidue.symm ▸ one_ne_zero)
    (by rw [show gf8Constraint false = 1 from rfl, MvPolynomial.degreeOf_one]; exact Nat.zero_le _)
    (fun i => (MvPolynomial.degreeOf_one i.castSucc).le)
    (by rw [gf8Roots, Finset.card_singleton, gf8Card]; decide)
    (fun _ _ => ⟨0, by rw [gf8Roots]; exact Finset.mem_singleton_self _,
      by simp only [affineConstraintEval, gf8Constraint, Bool.false_eq_true,
        ite_false, map_one, ne_eq, one_ne_zero, not_false_eq_true]⟩)
  have hdepth : Nat.clog 2 ((gf8Input false).modulusTail.length - 5) = 0 := by decide
  have hdenominator : 200 + 10 * (gf8Input false).slots.length = 210 := rfl
  simpa only [hdepth, hdenominator, pow_zero, mul_one, Nat.cast_ofNat] using h

end CslibFrontierTests.PCPAlgebraicRuntime
