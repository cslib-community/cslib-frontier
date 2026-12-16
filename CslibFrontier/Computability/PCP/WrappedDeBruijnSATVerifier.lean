/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
public import CslibFrontier.Computability.PCP.WrappedDeBruijnSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.PCP.WrappedDeBruijnVerifier

/-!
# The paired affine verifier for SAT

Use the selected wrapped graph and its encoded successor-triple clause list to verify arbitrary
CNFs. The paired affine verifier has strict oracle polynomial time, perfect completeness, and
inverse-polylogarithmic rejection against fixed replies.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnSATVerifier`: the paired affine verifier on an input CNF.

## Main results

* `Cslib.PCP.isOraclePPTOn_wrappedDeBruijnSATVerifier`: strict oracle polynomial time on
  the binary-variable CNF encoding.
* `Cslib.PCP.wrappedDeBruijnSATVerifier_correct`: completeness and rejection in terms of SAT.
-/

public section

namespace Cslib.PCP

open Cslib.Complexity Cslib.Logic.PL Probability
open scoped ENNReal

/-- Run the paired affine check on the compiled wrapped clauses of a SAT formula. -/
noncomputable def wrappedDeBruijnSATVerifier (labelingWidth quotientWidth : ℕ) (φ : CNF ℕ) :
    FunctionOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffineCanonicalPairedReedSolomonRandomCheck
    (fun ψ => wrappedDeBruijnCompiledAffineInput
      (wrappedDeBruijnClockTail (wrappedDeBruijnSATLayerRequest ψ))
      (wrappedDeBruijnSATLabelWidth ψ + 1)
      (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest ψ)) [[false], [true]]
      (wrappedDeBruijnEncodedCNFAccepts
        ((wrappedDeBruijnSATClauses ψ).map wrappedDeBruijnEncodedClauseOf)
        (wrappedDeBruijnSATLabelWidth ψ + 1)
        (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest ψ)))
      labelingWidth quotientWidth) (fun _ => 2) φ

open Turing.MultiTapeTM ComputableInPolyTime in
/-- On the binary-variable CNF encoding, the composed SAT verifier is strict oracle
polynomial time, including clause generation and affine input preparation. -/
theorem isOraclePPTOn_wrappedDeBruijnSATVerifier (labelingWidth quotientWidth : ℕ) :
    IsOraclePPTOn encCNF encBool (wrappedDeBruijnSATVerifier labelingWidth quotientWidth) := by
  have hlayers := computableInPolyTime_wrappedDeBruijnSATLayerRequest
  have hk := unary_add' computableInPolyTime_wrappedDeBruijnSATLabelWidth (const 1)
  have horder := computableInPolyTime_wrappedDeBruijnClockOrder.comp hlayers
  have haccepts := computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts
    computableInPolyTime_wrappedDeBruijnSATClauses hk horder
  unfold wrappedDeBruijnSATVerifier
  exact isOraclePPTOn_wrappedDeBruijnCompiledAffineVerifier_selectedClock
    (labelingWidth := labelingWidth) (quotientWidth := quotientWidth) hlayers hk
    (const [[false], [true]]) polyBounded_wrappedDeBruijnSATRequestedVertices haccepts

/-- A satisfiable formula admits a fixed reply function giving acceptance with probability one.
For an unsatisfiable formula, every fixed reply function is rejected with at least the
inverse-polylogarithmic bound for the padded graph. -/
theorem wrappedDeBruijnSATVerifier_correct (labelingWidth quotientWidth : ℕ) (φ : CNF ℕ) :
    let verifier := wrappedDeBruijnSATVerifier labelingWidth quotientWidth φ
    let Reply := AffineProximityWordOp Bool Bool × List Bool → List Bool
    let points := 2 ^ (Nat.clog 2 (max (wrappedDeBruijnSATLayerRequest φ) 2) +
      (wrappedDeBruijnSATLabelWidth φ + 1) + 2)
    let threshold := 3700 * (points - 1)
    (φ ∈ SAT → ∃ reply : Reply,
      ProbComp.eval (verifier.run (fun x => pure (reply x))) = PMF.pure true) ∧
    (φ ∉ SAT → ∀ reply : Reply,
      (1 : ℝ≥0∞) / (380 * (2 * ((Nat.log 2 threshold + 2 : ℕ) : ℝ≥0∞)) ^ 10) ≤
        (ProbComp.eval (verifier.run (fun x => pure (reply x)))) false) := by
  have h := wrappedDeBruijnCNFVerifier_correct wrappedDeBruijnSATLayerRequest
    (fun ψ => wrappedDeBruijnSATLabelWidth ψ + 1) wrappedDeBruijnSATClauses φ
    labelingWidth quotientWidth
  rw [satisfiable_wrappedDeBruijnSATClauses_iff] at h
  exact h

end Cslib.PCP
