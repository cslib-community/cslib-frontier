/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
public import CslibFrontier.Computability.PCP.ReedSolomonLeafCheck
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum

/-!
# The assembled encoded additive Reed–Solomon verifier

Sample an encoded path, compile the requests for its leaf and run the leaf membership test.
External queries distinguish the input word from proof data by their Boolean tag. The reader
uses at most the supplied coordinate width from each reply.

The program is strict oracle PPT in the supplied unary width, multiplication table and root
basis. It draws at most `k + 4 * Nat.clog 2 (k - 5)` private bits and issues at most 64 external
queries for `k` root basis words. The resource bounds apply to arbitrary encodings and replies.
Distributional agreement with the codec-backed `reedSolomonWordOracleCheck` for fixed input
and proof data remains open in #10719, along with the proof-size, completeness and soundness
results for the executable program.

## Main definitions

* `reedSolomonEncodedOracleCheck`: sample, compile and check a leaf through a word oracle.

## Main results

* `isOraclePPTOn_reedSolomonEncodedOracleCheck`: strict multitape oracle time.
* `isCostBounded_reedSolomonEncodedOracleCheck`: separate charges for coins and external calls.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM

/-- Sample the path before querying, then compile and check the sampled leaf. False request
tags read the input word and true tags read the proof. -/
noncomputable def reedSolomonEncodedOracleCheck (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : WordOracleComp Bool Bool := do
  let path ← ProbOracleComp.sample (sampleReedSolomonEncodedPath width table parent)
  reedSolomonLeafOracleCheck table
    (ReedSolomonLeafRequestPlan.ofPathFrames width table path.frames path.basis)

/-- The entire check is strict oracle PPT. The input preparation computes the unary width,
table and root basis, and every external reply is processed at the supplied width. -/
theorem isOraclePPTOn_reedSolomonEncodedOracleCheck {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    IsOraclePPTOn input encBool
      (fun x => reedSolomonEncodedOracleCheck (width x) (table x) (parent x)) := by
  unfold reedSolomonEncodedOracleCheck
  refine IsOraclePPTOn.bind_with
    (isPPTOn_sampleReedSolomonEncodedPath hwidth htable hparent).isOraclePPTOn ?_
  have hinput := ComputableInPolyTime.fst input ReedSolomonEncodedPath.enc
  have hpath := ComputableInPolyTime.snd input ReedSolomonEncodedPath.enc
  exact isOraclePPTOn_reedSolomonLeafOracleCheck (htable.comp hinput)
    (ReedSolomonLeafRequestPlan.computableInPolyTime_ofPathFrames
      (hwidth.comp hinput) (htable.comp hinput)
      (ReedSolomonEncodedPath.enc_frames_polyTime hpath)
      (ReedSolomonEncodedPath.enc_basis_polyTime hpath))

/-- On every possible execution, charge at most the path sampler's binary draws and 64
external calls. Each external call is charged uniformly. -/
theorem isCostBounded_reedSolomonEncodedOracleCheck (coinCost : ℕ → ℕ) (queryCost : ℕ)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (reedSolomonEncodedOracleCheck width table parent)
      ((parent.length + 4 * Nat.clog 2 (parent.length - 5)) * coinCost 1 + 64 * queryCost) := by
  unfold reedSolomonEncodedOracleCheck
  rw [ProbOracleComp.sample_eq_liftLeft]
  refine ((isCostBounded_sampleReedSolomonEncodedPath coinCost width table parent).liftLeft
    (fun _ => le_rfl)).bind fun path => ?_
  let plan := ReedSolomonLeafRequestPlan.ofPathFrames width table path.frames path.basis
  have hrequests :=
    ReedSolomonLeafRequestPlan.length_requests_ofPathFrames_le width table path.frames path.basis
  exact (isCostBounded_reedSolomonLeafOracleCheck table plan coinCost queryCost).mono
    (Nat.mul_le_mul_right _ hrequests)

end Cslib.PCP
