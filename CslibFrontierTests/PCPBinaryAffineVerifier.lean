/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- Reduce the assembled programs and their affine comparison and vanishing phases.
import all CslibFrontier.Computability.PCP.AffineLabelReads
import all CslibFrontier.Computability.PCP.AffineWordComparison
import all CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
import all CslibFrontier.Computability.PCP.BinaryAffineVerifier
import all CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
-- Reduce replay, the routed checker, and the leaf plan's routing and membership.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import all CslibFrontier.Computability.PCP.ReedSolomonLeafCheck
import all CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
import all CslibFrontier.Computability.PCP.ReedSolomonWordOracle
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import all CslibFrontier.Languages.Probabilistic.BitString -- Reduce the empty tape sampler.
import CslibFrontier.Languages.Probabilistic.Oracle.RunState

/-! Checked shared-tape executions of the affine verifier and its Reed–Solomon composition. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPBinaryAffineVerifier

open Cslib PCP Probability
open scoped ENNReal

private def input : BinaryAffineVerifierInput where
  modulusTail := [true, true]
  roots := []
  slots := [⟨[true], [true]⟩]
  terms := [⟨[true], [0]⟩, ⟨[true], [1]⟩]
  labelingWidth := 1
  quotientWidth := 2
  pointWidth := 2

private def reply (corrupt : Bool) (request : Fin 3 × List Bool) : List Bool :=
  if request.1 = 0 then [!corrupt, true, true] else [true]

-- The labeling and quotient callbacks inspect different prefixes of one tape.
-- Both comparisons read at X, and the label at X + 1 is read with an extra bit.
example (corrupt : Bool) :
    (binaryAffineCheckOnTape (0 : Fin 3) 1 2 (fun _ : Unit => input)
      (fun p => pure (p.2 == [false])) (fun p => pure (p.2 == [false, true]))
      () [false, true, true]).runLog (fun q => pure (reply corrupt q)) =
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
    (check : WordOracleComp (AffineProximityWordOp LabelProof QuotientProof) Bool)
    (corrupt : Bool) :=
  OracleComp.interpret (m := Id) (fun n => (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))
    (check.runLog (fun q => pure (reedSolomonReply corrupt q)))

private noncomputable def affineRun :=
  runReedSolomonFixture (binaryAffineReedSolomonRandomCheck (fun _ : Unit => reedSolomonInput)
    (fun _ => reedSolomonBasis) ())

-- Both Reed–Solomon checks accept constant words over the eight distinct field points.
-- The affine comparison multiplies the label by X, so changing its constant breaks only
-- that comparison. The prior tests' requests use their respective data channels.
example :
    (affineRun false).1 = true ∧ (affineRun true).1 = false ∧
    (affineRun false).2.contains ((.inl (.inl ()), [false, false, true]),
      [true, false, false, true]) = true ∧
    (affineRun false).2.contains ((.inr (.inr (.inl ())), [false, false, true]),
      [false, true]) = true := by
  decide +kernel

-- Either shifted check alone rejects when its exponent changes from zero to one.
-- A label shift rejects before any quotient query. A quotient shift reaches its data channel.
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

-- The degree-three modulus gives three bits per prefix and the three coordinate vectors.
-- With one root, the labeling cutoff is one and the quotient cutoff is zero.
example :
    let input := { reedSolomonInput with roots := [[]] }
    let prepared := { input with labelingWidth := 3, quotientWidth := 3, pointWidth := 3 }
    binaryAffineCanonicalPairedReedSolomonRandomCheck (fun _ : Unit => input) (fun _ => 1) () =
      binaryAffinePairedReedSolomonRandomCheck (fun _ : Unit => prepared)
        (fun _ => reedSolomonBasis) (fun _ => 0) (fun _ => 1) () := by
  unfold binaryAffineCanonicalPairedReedSolomonRandomCheck
  congr 1
  · funext _
    change 2 ^ 3 / 8 - 1 = 0
    decide
  · funext _
    change 2 ^ 3 / 8 - 1 * 1 * (1 - 1) = 1
    decide

private abbrev gf8Input (includeLabel : Bool) : BinaryAffineVerifierInput :=
  { reedSolomonInput with
    roots := [[]]
    terms := if includeLabel then [⟨[true], [0]⟩, ⟨[true], []⟩] else [⟨[true], []⟩] }

private noncomputable abbrev gf8Modulus := polyOfBits (reedSolomonInput.modulusTail ++ [true])
private noncomputable abbrev GF8 := AdjoinRoot gf8Modulus

private theorem gf8Canonical :
    reedSolomonInput.modulusTail ++ [true] = BinaryField.modulusBits 3 := by decide +kernel

local instance : Fact (Irreducible gf8Modulus) := ⟨by
  rw [gf8Modulus, gf8Canonical, BinaryField.polyOfBits_modulusBits (by decide : 3 ≠ 0)]
  exact irreducible_leastIrreducible 3⟩

private noncomputable def gf8Constraint (includeLabel : Bool) : MvPolynomial (Fin 2) GF8 :=
  if includeLabel then MvPolynomial.X 0 + 1 else 1

private def gf8Degree (includeLabel : Bool) : ℕ := if includeLabel then 1 else 0

private theorem gf8OneResidue : AdjoinRoot.mk gf8Modulus (polyOfBits [true]) = 1 := by
  simpa only [polyOfBits_cons, BitString.bitEquiv_symm_true, Polynomial.C_1, polyOfBits_nil,
    mul_zero, add_zero] using map_one (AdjoinRoot.mk gf8Modulus)

private theorem gf8Terms (includeLabel : Bool) :
    @BinaryField.polynomialOfTerms GF8 _ _ _ (BinaryField.modulusBasis reedSolomonInput.modulusTail)
      (gf8Input includeLabel).terms = MvPolynomial.rename Fin.val (gf8Constraint includeLabel) := by
  have hone : BinaryField.fieldOfBits (BinaryField.modulusBasis reedSolomonInput.modulusTail)
      [true] = 1 := by
    rw [BinaryField.fieldOfBits_modulusBasis_of_length_le _ _ (by decide)]
    exact gf8OneResidue
  cases includeLabel <;> simp [BinaryField.polynomialOfTerms_eq_sum, gf8Constraint, hone]

private theorem gf8Roots (includeLabel : Bool) :
    ((gf8Input includeLabel).roots.map (AdjoinRoot.mk gf8Modulus ∘ polyOfBits)).toFinset = {0} := by
  simp [polyOfBits_nil]

private theorem gf8Card : Nat.card GF8 = 8 := by
  rw [Nat.card_congr (BinaryField.modulusBasis reedSolomonInput.modulusTail).equivFun.toEquiv,
    Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  rfl

-- A nonzero constant labeling solves the constraint X₀ + 1 at the root 0. The public
-- completeness theorem supplies one accepting oracle for the canonical paired verifier.
example :
    ∃ reply : AffineProximityWordOp Bool Bool × List Bool → List Bool,
      ProbComp.eval ((binaryAffineCanonicalPairedReedSolomonRandomCheck gf8Input gf8Degree true).run
        (fun q => pure (reply q))) = PMF.pure true := by
  classical
  apply binaryAffineCanonicalPairedReedSolomonRandomCheck_complete gf8Input gf8Degree true
    gf8Canonical (gf8Constraint true) (gf8Terms true) (by simp [gf8Input]) 1
  · rw [gf8Roots]
    exact Finset.singleton_nonempty _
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
  · rw [gf8Roots, Finset.card_singleton]
    exact Nat.zero_le _
  · intro x _
    have hone : (1 : GF8) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using
        congrArg (algebraMap (ZMod 2) GF8) (by decide : (1 : ZMod 2) + 1 = 0)
    have hindex : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    simp only [affineConstraintEval, gf8Constraint, ite_true, Polynomial.eval_one]
    change MvPolynomial.eval (Fin.snoc (fun _ => (1 : GF8)) (x : GF8))
      (MvPolynomial.X (0 : Fin 2) + 1) = 0
    rw [map_add, MvPolynomial.eval_X, map_one, hindex, Fin.snoc_castSucc, hone]

-- The constant constraint one fails at the same root. The rejection theorem gives a
-- strictly positive probability bound for every fixed oracle on the prepared verifier.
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
    (by
      rw [show gf8Constraint false = 1 from rfl, MvPolynomial.degreeOf_one]
      exact Nat.zero_le _)
    (fun i => (MvPolynomial.degreeOf_one i.castSucc).le)
    (by
      rw [gf8Roots, Finset.card_singleton, gf8Card]
      decide)
    (fun _ _ => ⟨0, by
      rw [gf8Roots]
      exact Finset.mem_singleton_self _,
      by simp only [affineConstraintEval, gf8Constraint, Bool.false_eq_true,
      ite_false, map_one, ne_eq, one_ne_zero, not_false_eq_true]⟩)
  have hdepth : Nat.clog 2 ((gf8Input false).modulusTail.length - 5) = 0 := by decide
  have hdenominator : 200 + 10 * (gf8Input false).slots.length = 210 := rfl
  simpa only [hdepth, hdenominator, pow_zero, mul_one, Nat.cast_ofNat] using h

end CslibFrontierTests.PCPBinaryAffineVerifier
