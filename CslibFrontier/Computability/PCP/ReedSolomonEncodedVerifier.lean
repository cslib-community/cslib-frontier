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
import CslibFrontier.Languages.Probabilistic.Oracle.BinaryQueryCover
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum

/-!
# The assembled encoded additive Reed–Solomon verifier

Sample an encoded path, compile the requests for its leaf and run the leaf membership test.
External queries distinguish the input word from proof data by their Boolean tag. The reader
uses at most the supplied coordinate width from each reply.

The program is strict oracle PPT in the supplied unary width, multiplication table and root
basis. It draws at most `k + 4 * Nat.clog 2 (k - 5)` private bits and issues at most 64 external
queries for `k` root basis words. The resource bounds apply to arbitrary encodings and replies.
A single finite address set covers the proof channel across all runs. Distributional agreement
with the codec-backed `reedSolomonWordOracleCheck` for fixed input and proof data remains open
in #10719, along with completeness and soundness for the executable program.

## Main definitions

* `reedSolomonEncodedOracleCheck`: sample, compile and check a leaf through a word oracle.

## Main results

* `isOraclePPTOn_reedSolomonEncodedOracleCheck`: strict multitape oracle time.
* `isCostBounded_reedSolomonEncodedOracleCheck`: separate charges for coins and external calls.
* `exists_proofAddresses_reedSolomonEncodedOracleCheck`: a bounded cover of proof addresses.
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

/-- All proof requests of the encoded program lie in a single set of at most
`64 * 2 ^ (k + 4 * Nat.clog 2 (k - 5))` addresses, where `k` is the root basis length.
Storing one reply word of the supplied width per address gives the corresponding bit bound. -/
theorem exists_proofAddresses_reedSolomonEncodedOracleCheck (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) :
    ∃ cells : Finset (List Bool),
      cells.card ≤ 64 * 2 ^ (parent.length + 4 * Nat.clog 2 (parent.length - 5)) ∧
      (reedSolomonEncodedOracleCheck width table parent).QueriesSatisfy
        (fun q => q.1 = true → q.2 ∈ cells) := by
  classical
  let sampler := sampleReedSolomonEncodedPath width table parent
  have hbits : sampler.IsQueryBounded (parent.length + 4 * Nat.clog 2 (parent.length - 5)) := by
    simpa only [Nat.mul_one] using
      isCostBounded_sampleReedSolomonEncodedPath (fun _ => 1) width table parent
  have hbinary : OracleComp.QueriesSatisfy (· = 1) sampler := by
    simpa only [OracleComp.QueriesSatisfy, ite_true, Nat.mul_zero] using
      isCostBounded_sampleReedSolomonEncodedPath
        (fun q => @ite ℕ (q = 1) (Classical.propDecidable _) 0 1) width table parent
  let plan (path : ReedSolomonEncodedPath) :=
    ReedSolomonLeafRequestPlan.ofPathFrames width table path.frames path.basis
  obtain ⟨cover, hcard, hcover⟩ := ProbOracleComp.exists_finset_query_cover_sample_bind
    (count := 64) hbits hbinary (fun path => (plan path).requests.toFinset)
    (fun path _ => (List.toFinset_card_le _).trans
      (ReedSolomonLeafRequestPlan.length_requests_ofPathFrames_le
        width table path.frames path.basis))
    (fun path _ => (queriesSatisfy_reedSolomonLeafOracleCheck table (plan path)).mono
      fun _ h => List.mem_toFinset.mpr h)
  let proofRequests := cover.filter fun q => q.1 = true
  let cells := proofRequests.image Prod.snd
  refine ⟨cells, Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcard), ?_⟩
  exact hcover.mono fun q hq htag =>
    Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hq, htag⟩)

end Cslib.PCP
