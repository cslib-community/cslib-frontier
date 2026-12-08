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

private def reedSolomonInput : BinaryAffineVerifierInput where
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

end CslibFrontierTests.PCPBinaryAffineVerifier
