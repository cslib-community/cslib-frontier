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
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum

/-!
# The assembled encoded additive Reed–Solomon verifier

Sample an encoded path, compile the requests for its leaf and run the leaf membership test.
External queries distinguish the input word from proof data by their Boolean tag. The reader
uses at most the supplied coordinate width from each reply.

The program is strict oracle PPT in the supplied unary width, multiplication table and root
basis. It draws at most `k + 4 * Nat.clog 2 (k - 5)` private bits and issues at most 64 external
queries for `k` root basis words. The resource bounds apply to arbitrary encodings and replies.
A single finite address set covers the proof channel across all runs. A table of fixed-width
replies on just those addresses preserves the decision distribution for every fixed input word.
At a terminal root the program agrees with the codec-backed `reedSolomonWordOracleCheck`
against every fixed word oracle. Recursive distributional agreement, completeness and soundness
remain open in #10719.

## Main definitions

* `reedSolomonEncodedOracleCheck`: sample, compile and check a leaf through a word oracle.

## Main results

* `isOraclePPTOn_reedSolomonEncodedOracleCheck`: strict multitape oracle time.
* `isCostBounded_reedSolomonEncodedOracleCheck`: separate charges for coins and external calls.
* `exists_proofAddresses_reedSolomonEncodedOracleCheck`: a bounded cover of proof addresses.
* `exists_proofTable_reedSolomonEncodedOracleCheck`: bounded proof storage preserving fixed runs.
* `run_reedSolomonEncodedOracleCheck_of_small`: terminal membership of the decoded input word.
* `run_reedSolomonEncodedOracleCheck_eq_wordOracleCheck_of_small`: terminal-root agreement.
* `eval_run_reedSolomonEncodedOracleCheck_of_large`: decision law after one descent.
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

open Classical in
/-- At a terminal basis, the assembled verifier decides membership of the decoded input
word in the Reed–Solomon code on that domain. -/
theorem run_reedSolomonEncodedOracleCheck_of_small {w k : ℕ} (hw : 2 ≤ w) (hk : k ≤ 6)
    {tab : List (List (List Bool))}
    (htab : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) tab)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Module.Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    let word := fun z : L => BinaryField.fieldOfBits B
      (reply (false, List.ofFn (BinaryField.basisEquivBits B z.val)))
    (reedSolomonEncodedOracleCheck w tab parent).run (fun a => pure (reply a)) =
      pure (decide (word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8))) := by
  intro B parent word
  have hlength : parent.length ≤ 6 := by simpa only [parent, List.length_ofFn] using hk
  rw [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    sampleReedSolomonEncodedPath_of_small _ _ hlength, pure_bind]
  exact run_reedSolomonLeafOracleCheck_ofPathFrames_nil hw hk htab b reply

/-- On a root of dimension at most six, the encoded and codec-backed verifiers have the
same run against any fixed word replies. Both stop immediately at the root and check its word. -/
theorem run_reedSolomonEncodedOracleCheck_eq_wordOracleCheck_of_small {w : ℕ} (hw : 2 ≤ w)
    {tab : List (List (List Bool))}
    (htab : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) tab)
    (bases : ReedSolomonBases (BinaryField w)) (L : Submodule (ZMod 2) (BinaryField w))
    (hsmall : Module.finrank (ZMod 2) L ≤ 6) (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (bases L i).val)
    (reedSolomonEncodedOracleCheck w tab parent).run (fun a => pure (reply a)) =
      (reedSolomonWordOracleCheck B bases L).run (fun a => pure (reply a)) := by
  intro B parent
  have hlength : parent.length ≤ 6 := by simpa only [parent, List.length_ofFn] using hsmall
  rw [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    sampleReedSolomonEncodedPath_of_small _ _ hlength, pure_bind,
    run_reedSolomonWordOracleCheck, AdditiveReedSolomonPath.sampler, dite_eq_left hsmall, pure_bind]
  have hleaf := run_reedSolomonLeafOracleCheck_ofPathFrames hw htab
    (AdditiveReedSolomonPath.leaf (bases := bases) hsmall) (bases L) reply
  dsimp only at hleaf
  rw [AdditiveReedSolomonPath.requestFrames_leaf] at hleaf
  exact hleaf

/-- At a nonterminal root, the decision law is one sampled descent followed by a fresh
encoded check on that child. The child oracle routes each request through the sampled frame.
This holds for arbitrary fixed replies and raw basis and multiplication words. -/
theorem eval_run_reedSolomonEncodedOracleCheck_of_large (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (hlarge : 6 < parent.length)
    (reply : Bool × List Bool → List Bool) :
    ProbComp.eval ((reedSolomonEncodedOracleCheck width table parent).run
      (fun a => pure (reply a))) =
      (ProbComp.eval (sampleReedSolomonPathStep width table parent)).bind fun step =>
        ProbComp.eval ((reedSolomonEncodedOracleCheck width table step.child).run
          (fun a => pure (reply (reedSolomonPullbackRequest table
            step.frame.parent step.frame.row step.frame.choice a)))) := by
  simp only [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, eval_sampleReedSolomonEncodedPath_of_large _ _ _ hlarge,
    PMF.bind_bind, PMF.bind_map]
  congr 1
  funext step
  congr 1
  funext path
  exact congrArg ProbComp.eval
    (run_reedSolomonLeafOracleCheck_ofPathFrames_cons width table step.frame
      path.frames path.basis reply)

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

private theorem run_encodedOracleCheck_congr (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) {left right : Bool × List Bool → List Bool}
    (h : ∀ q, BitString.ofList width (left q) = BitString.ofList width (right q)) :
    (reedSolomonEncodedOracleCheck width table parent).run (fun q => pure (left q)) =
      (reedSolomonEncodedOracleCheck width table parent).run (fun q => pure (right q)) := by
  simp only [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  congr 1
  funext path
  apply run_reedSolomonLeafOracleCheck_congr
  intro q _
  rw [ReedSolomonLeafRequestPlan.width_ofPathFrames]
  exact h q

/-- A single bounded address set covers every proof request. A table of fixed-width replies
on this same set, with an empty default outside it, preserves the run for every fixed input
oracle, including when the original proof replies are shorter or longer than the width. -/
theorem exists_proofTable_reedSolomonEncodedOracleCheck (width : ℕ)
    (multiplication : List (List (List Bool))) (parent : List (List Bool)) :
    ∃ cells : Finset (List Bool),
      cells.card * width ≤ 64 * 2 ^ (parent.length + 4 * Nat.clog 2 (parent.length - 5)) * width ∧
      (reedSolomonEncodedOracleCheck width multiplication parent).QueriesSatisfy
        (fun q => q.1 = true → q.2 ∈ cells) ∧
      ∀ proofReply : List Bool → List Bool, ∃ table : cells → BitString width,
        ∀ inputReply : List Bool → List Bool,
          (reedSolomonEncodedOracleCheck width multiplication parent).run
              (fun q => pure (if q.1 then proofReply q.2 else inputReply q.2)) =
            (reedSolomonEncodedOracleCheck width multiplication parent).run
              (fun q => pure (if q.1 then
                if h : q.2 ∈ cells then List.ofFn (table ⟨q.2, h⟩) else []
              else inputReply q.2)) := by
  classical
  obtain ⟨cells, hcard, hcover⟩ :=
    exists_proofAddresses_reedSolomonEncodedOracleCheck width multiplication parent
  refine ⟨cells, Nat.mul_le_mul_right _ hcard, hcover, fun proofReply => ?_⟩
  let table (address : cells) := BitString.ofList width (proofReply address.val)
  refine ⟨table, fun inputReply => ?_⟩
  let program := reedSolomonEncodedOracleCheck width multiplication parent
  let normalize (reply : Bool × List Bool → List Bool) (q : Bool × List Bool) :=
    List.ofFn (BitString.ofList width (reply q))
  have hnormalize (reply : Bool × List Bool → List Bool) :
      program.run (fun q => pure (reply q)) = program.run (fun q => pure (normalize reply q)) :=
    run_encodedOracleCheck_congr width multiplication parent
      (fun q => (BitString.ofList_ofFn _).symm)
  change program.run _ = program.run _
  conv_lhs => rw [hnormalize]
  conv_rhs => rw [hnormalize]
  unfold ProbOracleComp.run
  apply OracleComp.QueriesSatisfy.interpret_congr hcover
  intro q hq
  cases q with
  | inl _ => rfl
  | inr q =>
    rcases q with ⟨b, address⟩
    cases b
    · rfl
    · have hmem : address ∈ cells := hq rfl
      simp [OracleComp.sumHandler, normalize, table, hmem]

end Cslib.PCP
