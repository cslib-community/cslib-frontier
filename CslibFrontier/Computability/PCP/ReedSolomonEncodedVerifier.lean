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
import CslibFrontier.Computability.PCP.ReedSolomonProofTree
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.BinaryQueryCover
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind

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
For root ranks at most seven, the decision distribution agrees with the codec-backed
`reedSolomonWordOracleCheck` against every fixed word oracle. For any input codeword,
a fixed proof gives perfect completeness. For arbitrary fixed replies, the rejection
probability bounds the decoded input's relative distance to the code up to a rank-dependent
factor. At every rank, the decision distribution agrees with the field-valued check
that carries the ordered basis along each branch. The paper-facing field-symbol formulation
and the comparison with the codec-backed verifier's global basis assignment above rank seven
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
* `eval_run_reedSolomonEncodedOracleCheck_eq_wordOracleCheck_of_finrank_le_seven`: agreement
  through the first recursive rank.
* `eval_run_reedSolomonEncodedOracleCheck_eq_basisRandomCheck`: agreement at every rank
  with field-valued recursion along the chosen bases.
* `exists_proof_reedSolomonEncodedOracleCheck_of_mem`: perfect completeness.
* `exists_reedSolomon_close_of_encoded_rejection`: quantitative soundness.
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

open Module in
private theorem eval_run_reedSolomonEncodedOracleCheck_of_split
    {F : Type} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]
    {w k : ℕ} (B : Basis (Fin w) (ZMod 2) F) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable B table) {L : Submodule (ZMod 2) F}
    (b : Basis (Fin k) (ZMod 2) L) (hk : 7 ≤ k) (reply : Bool × List Bool → List Bool) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) (by omega)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) =
        (Probability.PMF.uniformOfFintype Bool).bind fun row =>
          if row then (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
            ProbComp.eval ((reedSolomonEncodedOracleCheck w table
              (reedSolomonRowBasisWords parent (encode label.val))).run
              (fun q => pure (reply (reedSolomonPullbackRequest table parent true
                (encode label.val) q))))
          else (Probability.PMF.uniformOfFintype split.columnLabels).bind fun label =>
            ProbComp.eval ((reedSolomonEncodedOracleCheck w table
              (reedSolomonColumnBasisWords table parent)).run
              (fun q => pure (reply (reedSolomonPullbackRequest table parent false
                (encode label.val) q)))) := by
  intro split encode parent
  let : Finite F := Module.finite_of_finite (ZMod 2)
  have hlarge : 6 < parent.length := by
    simpa only [parent, List.length_ofFn] using (show 6 < k by omega)
  have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  rw [eval_run_reedSolomonEncodedOracleCheck_of_large _ _ _ hlarge,
    show ProbComp.eval (sampleReedSolomonPathStep w table parent) = _
      from eval_sampleReedSolomonPathStep_of_basis B htable _ hv hk,
    PMF.bind_bind, ProbComp.eval_uniform]
  congr 1
  funext row
  have uniformLabel {S : Submodule (ZMod 2) F} {d : ℕ} (basis : Basis (Fin d) (ZMod 2) S) :
      ProbComp.eval (AdditiveReedSolomonPath.uniformBasisBits basis) =
        @Probability.PMF.uniformOfFintype S (Fintype.ofFinite S) inferInstance :=
    @AdditiveReedSolomonPath.eval_uniformBasisBits _ _ _ _ (Fintype.ofFinite S) _ basis
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    uniformLabel, PMF.bind_map] <;> rfl

/-- For an input codeword, a fixed proof makes the encoded verifier accept with
probability one. The proof works for every input reply function that decodes to the
codeword at its encoded coordinates. Child proofs use the ordered bases computed
by the verifier along each path. -/
theorem exists_proof_reedSolomonEncodedOracleCheck_of_mem {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Module.Basis (Fin k) (ZMod 2) L)
    {word : L → BinaryField w} (hword : word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8)) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    ∃ proof : List Bool → List Bool, ∀ input : List Bool → List Bool,
      (∀ z : L, BinaryField.fieldOfBits B (input (encode z.val)) = word z) →
      ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
        (fun q => pure (if q.1 then proof q.2 else input q.2))) = PMF.pure true := by
  classical
  let B := BinaryField.basis (by omega : w ≠ 0)
  let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    by_cases hsmall : k ≤ 6
    · refine ⟨fun _ => [], fun input hagree => ?_⟩
      have hleaf := run_reedSolomonEncodedOracleCheck_of_small hw hsmall htable b
        (fun q => if q.1 then [] else input q.2)
      let decoded := fun z : L => BinaryField.fieldOfBits B (input (encode z.val))
      change (reedSolomonEncodedOracleCheck w table parent).run
        (fun q => pure (if q.1 then [] else input q.2)) =
          pure (decide (decoded ∈ Code.reedSolomon Subtype.val (Nat.card L / 8))) at hleaf
      change ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
        (fun q => pure (if q.1 then [] else input q.2))) = PMF.pure true
      rw [hleaf, show decoded = word from funext hagree, decide_eq_true hword, ProbComp.eval_pure]
    have hk : 7 ≤ k := by omega
    have hk' : 5 ≤ k := by omega
    have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk'
    obtain ⟨cells, hrows, hcolumns⟩ :=
      ReedSolomonSplit.exists_proofValues_mem_reedSolomon_slices b hk' hword
    let combined := split.combinedTable word cells
    have childProof {d : ℕ} {S : Submodule (ZMod 2) (BinaryField w)} (hd : d < k)
        (childWords : List (List Bool)) {basis : Module.Basis (Fin d) (ZMod 2) S}
        (hbasis : childWords = List.ofFn (encode ∘ Subtype.val ∘ basis))
        (slice : S → BinaryField w)
        (hmem : slice ∈ Code.reedSolomon Subtype.val (Nat.card S / 8)) :
        ∃ proof : List Bool → List Bool, ∀ input : List Bool → List Bool,
          (∀ z : S, BinaryField.fieldOfBits B (input (encode z.val)) = slice z) →
          ProbComp.eval ((reedSolomonEncodedOracleCheck w table childWords).run
            (fun q => pure (if q.1 then proof q.2 else input q.2))) = PMF.pure true := by
      rw [hbasis]
      exact ih d hd basis hmem
    choose rows hrow using fun label : split.rowLabels =>
      childProof (d := k / 2 + 3) (by omega) _
        (reedSolomonRowBasisWords_of_basis B _ hv hk' label.val)
        (fun z => combined z (split.vertical.eval label.val)) (hrows label)
    choose columns hcolumn using fun label : split.columnLabels =>
      childProof (d := k - k / 2) (by omega) _
        (reedSolomonColumnBasisWords_of_basis B htable _ hv hk')
        (fun z => combined label z) (hcolumns label)
    obtain ⟨base, _, hcells, hrowProof, hcolumnProof⟩ := split.exists_reply_of_slices B L
      (fun _ => []) (encode ∘ cells) rows columns
    let proof := fun q => base (true, q)
    refine ⟨proof, fun input hagree => ?_⟩
    let reply := fun q : Bool × List Bool => if q.1 then proof q.2 else input q.2
    have hcombined : split.combinedTableOfReply B L reply = combined := by
      refine split.combinedTableOfReply_eq B L input proof word cells hagree fun a => ?_
      change BinaryField.fieldOfBits B (base (true, (split.encodeTableSource B (.inr a)).2)) =
        cells a
      rw [← split.encodeTableSource_proof_tag B a, Prod.eta, hcells,
        Function.comp_apply, BinaryField.fieldOfBits_ofFn_eq_basisEquivBits_symm,
        AddEquiv.symm_apply_apply]
    have hchild {S : Submodule (ZMod 2) (BinaryField w)} {slice : S → BinaryField w}
        {row : Bool} {label : List Bool} {child : List (List Bool)}
        {childProof : List Bool → List Bool}
        (hproof : ∀ q, base (reedSolomonPullbackRequest table parent row label (true, q)) =
          childProof q)
        (haccept : ∀ childInput : List Bool → List Bool,
          (∀ z : S, BinaryField.fieldOfBits B (childInput (encode z.val)) = slice z) →
          ProbComp.eval ((reedSolomonEncodedOracleCheck w table child).run
            (fun q => pure (if q.1 then childProof q.2 else childInput q.2))) = PMF.pure true)
        (hdecode : (fun z : S => BinaryField.fieldOfBits B (reply
          (reedSolomonPullbackRequest table parent row label (false, encode z.val)))) = slice) :
        ProbComp.eval ((reedSolomonEncodedOracleCheck w table child).run
          (fun q => pure (reply (reedSolomonPullbackRequest table parent row label q)))) =
          PMF.pure true := by
      let childInput := fun x =>
        reply (reedSolomonPullbackRequest table parent row label (false, x))
      convert haccept childInput (congrFun hdecode) using 3
      ext ⟨tag, payload⟩
      cases tag
      · rfl
      · let address := reedSolomonPullbackRequest table parent row label (true, payload)
        have htag : address.1 = true := reedSolomonPullbackRequest_proof_tag _ _ _ _ _
        change pure (reply address) = pure (childProof payload)
        apply congrArg pure
        rw [show reply address = base address by
          simp only [reply, htag, ite_true, proof]
          exact congrArg base (Prod.ext htag.symm rfl)]
        exact hproof payload
    change ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) = PMF.pure true
    rw [show ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) = _
        from eval_run_reedSolomonEncodedOracleCheck_of_split B htable b hk reply]
    refine (PMF.bind_congr_on_support _ _ _ fun row _ => ?_).trans (PMF.bind_const _ _)
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      refine (PMF.bind_congr_on_support _ _ _ fun label _ => ?_).trans (PMF.bind_const _ _)
    · refine hchild (hcolumnProof table parent label) (hcolumn label) ?_
      rw [← hcombined]
      exact fieldOfBits_reedSolomonPullbackRequest_column B htable b hk' reply label
    · refine hchild (hrowProof table parent label) (hrow label) ?_
      rw [← hcombined]
      exact fieldOfBits_reedSolomonPullbackRequest_row B htable b hk' reply label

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

open Module
open scoped ENNReal

/-- Against any fixed replies, the encoded verifier has the same decision distribution
as the field-valued traversal carrying the ordered basis along each branch. The typed
input and proof replies are obtained by decoding the corresponding tagged word replies. -/
theorem eval_run_reedSolomonEncodedOracleCheck_eq_basisRandomCheck {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (basis : Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run (fun q => pure (reply q))) =
      reedSolomonBasisRandomCheck basis
        (fun z => BinaryField.fieldOfBits B (reply (false, encode z.val)))
        (fun path x y =>
          BinaryField.fieldOfBits B (reply (reedSolomonProofCellRequest B path x y))) := by
  let B := BinaryField.basis (by omega : w ≠ 0)
  let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
  let decodeWord {S : Submodule (ZMod 2) (BinaryField w)} (answer : Bool × List Bool → List Bool)
      (z : S) := BinaryField.fieldOfBits B (answer (false, encode z.val))
  let decodeProof (answer : Bool × List Bool → List Bool) path x y :=
    BinaryField.fieldOfBits B (answer (reedSolomonProofCellRequest B path x y))
  induction k using Nat.strong_induction_on generalizing L reply with
  | ind k ih =>
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    change ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) =
        reedSolomonBasisRandomCheck basis (decodeWord reply) (decodeProof reply)
    by_cases hsmall : k ≤ 6
    · rw [reedSolomonBasisRandomCheck_of_small basis hsmall]
      exact (congrArg ProbComp.eval
        (run_reedSolomonEncodedOracleCheck_of_small hw hsmall htable basis reply)).trans
        (ProbComp.eval_pure _)
    have hk : 7 ≤ k := by omega
    have hsplit : 5 ≤ k := by omega
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ basis) hsplit
    let combined := split.combinedTable (L := L) (decodeWord reply)
      (fun a => decodeProof reply [] a.val.1 a.val.2)
    have hcombined := split.combinedTableOfReply_eq_proofCells B L reply
    change split.combinedTableOfReply B L reply = combined at hcombined
    let pulled := fun row label =>
      reply ∘ reedSolomonPullbackRequest table parent row (encode label)
    have child {d : ℕ} {S : Submodule (ZMod 2) (BinaryField w)} {b : Basis (Fin d) (ZMod 2) S}
        (hd : d < k) (row : Bool) (label : BinaryField w) {childWords : List (List Bool)}
        (hb : childWords = List.ofFn (encode ∘ Subtype.val ∘ b))
        (slice : S → BinaryField w) (hword : decodeWord (pulled row label) = slice) :
        ProbComp.eval ((reedSolomonEncodedOracleCheck w table childWords).run
          (fun q => pure (pulled row label q))) =
          reedSolomonBasisRandomCheck b slice
            (fun path => decodeProof reply ((if row then .inl label else .inr label) :: path)) := by
      rw [hb]
      refine (ih d hd b (pulled row label)).trans ?_
      apply congrArg₂ (reedSolomonBasisRandomCheck b) hword
      funext path x y
      exact congrArg (BinaryField.fieldOfBits B ∘ reply)
        (reedSolomonPullbackRequest_proofCell B table parent row label path x y)
    have hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    rw [show ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) = _
        from eval_run_reedSolomonEncodedOracleCheck_of_split B htable basis hk reply,
      reedSolomonBasisRandomCheck_of_large basis hk]
    congr 1
    funext row
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> funext label
    · refine child (d := k - k / 2) (by omega) false label.val
        (reedSolomonColumnBasisWords_of_basis B htable _ hv hsplit) _ ?_
      change _ = (fun z : split.columnSpace => combined label z)
      rw [← hcombined]
      exact fieldOfBits_reedSolomonPullbackRequest_column B htable basis hsplit reply label
    · refine child (d := k / 2 + 3) (by omega) true label.val
        (reedSolomonRowBasisWords_of_basis B _ hv hsplit label.val) _ ?_
      change _ = (fun z : split.rowSpace label => combined z (split.vertical.eval label))
      rw [← hcombined]
      exact fieldOfBits_reedSolomonPullbackRequest_row B htable basis hsplit reply label

/-- At a root of dimension at most seven, the assembled encoded verifier and the
codec-backed verifier have the same decision distribution for all fixed replies.
A rank-seven root splits into terminal children, where the decision depends only
on the evaluation subspace. The child basis order may therefore differ. -/
theorem eval_run_reedSolomonEncodedOracleCheck_eq_wordOracleCheck_of_finrank_le_seven
    {w : ℕ} (hw : 2 ≤ w) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    (bases : ReedSolomonBases (BinaryField w)) (L : Submodule (ZMod 2) (BinaryField w))
    (hsmall : finrank (ZMod 2) L ≤ 7) (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (bases L i).val)
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run (fun q => pure (reply q))) =
      ProbComp.eval ((reedSolomonWordOracleCheck B bases L).run (fun q => pure (reply q))) := by
  let B := BinaryField.basis (by omega : w ≠ 0)
  let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
  let parent := List.ofFn (encode ∘ Subtype.val ∘ bases L)
  let k := finrank (ZMod 2) L
  change ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
    (fun q => pure (reply q))) =
      ProbComp.eval ((reedSolomonWordOracleCheck B bases L).run (fun q => pure (reply q)))
  by_cases hroot : k ≤ 6
  · exact congrArg ProbComp.eval
      (run_reedSolomonEncodedOracleCheck_eq_wordOracleCheck_of_small hw htable bases L hroot reply)
  have hk : 7 ≤ k := by omega
  have hk' : 5 ≤ k := by omega
  let split := reedSolomonSplitOfSubmodule bases L hk
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have terminal {d : ℕ} {S : Submodule (ZMod 2) (BinaryField w)} (hd : d ≤ 6)
      {child : List (List Bool)} {basis : Basis (Fin d) (ZMod 2) S}
      (answer : Bool × List Bool → List Bool)
      (hbasis : child = List.ofFn (encode ∘ Subtype.val ∘ basis)) :
      ProbComp.eval ((reedSolomonEncodedOracleCheck w table child).run (fun q => pure (answer q))) =
        ProbComp.eval ((reedSolomonWordOracleCheck B bases S).run (fun q => pure (answer q))) := by
    rw [hbasis]
    have hS : finrank (ZMod 2) S ≤ 6 := by
      rwa [finrank_eq_card_basis basis, Fintype.card_fin]
    apply congrArg ProbComp.eval
    exact (run_reedSolomonEncodedOracleCheck_of_small hw hd htable basis answer).trans
      ((run_reedSolomonEncodedOracleCheck_of_small hw hS htable (bases S) answer).symm.trans
        (run_reedSolomonEncodedOracleCheck_eq_wordOracleCheck_of_small hw htable bases S hS answer))
  rw [show ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
    (fun q => pure (reply q))) = _
      from eval_run_reedSolomonEncodedOracleCheck_of_split B htable (bases L) hk reply,
    eval_run_reedSolomonWordOracleCheck_of_large B htable bases L hk reply]
  congr 1
  funext row
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> funext label
  · exact terminal (S := split.columnSpace) (d := k - k / 2) (by omega) _
      (reedSolomonColumnBasisWords_of_basis B htable _ hv hk')
  · exact terminal (S := split.rowSpace label) (d := k / 2 + 3) (by omega) _
      (reedSolomonRowBasisWords_of_basis B _ hv hk' label.val)

private theorem exists_reedSolomon_count_le_encoded_rejection {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    let word := fun z : L => BinaryField.fieldOfBits B (reply (false, encode z.val))
    ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ codeword z} : ℝ≥0∞) ≤
        (Nat.card L : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) *
          ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
            (fun q => pure (reply q))) false := by
  classical
  let B := BinaryField.basis (by omega : w ≠ 0)
  let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
  let result := fun (parent : List (List Bool)) (reply : Bool × List Bool → List Bool) =>
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run (fun q => pure (reply q)))
  induction k using Nat.strong_induction_on generalizing L reply with
  | ind k ih =>
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    let word := fun z : L => BinaryField.fieldOfBits B (reply (false, encode z.val))
    change ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ codeword z} : ℝ≥0∞) ≤
        (Nat.card L : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) * result parent reply false
    by_cases hsmall : k ≤ 6
    · have hleaf : result parent reply =
          PMF.pure (decide (word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8))) := by
        exact (congrArg ProbComp.eval
          (run_reedSolomonEncodedOracleCheck_of_small hw hsmall htable b reply)).trans
          (ProbComp.eval_pure _)
      rw [hleaf, Nat.clog_of_right_le_one (show k - 5 ≤ 1 by omega), pow_zero, mul_one]
      exact exists_reedSolomon_count_le_decide_rejection word
    have hk : 7 ≤ k := by omega
    have hk' : 5 ≤ k := by omega
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk'
    let f := split.combinedTableOfReply B L reply
    let pulled := fun row label => reply ∘ reedSolomonPullbackRequest table parent row label
    let rows := fun label : split.rowLabels =>
      result (reedSolomonRowBasisWords parent (encode label.val)) (pulled true (encode label.val))
    let columns := fun label : split.columnLabels =>
      result (reedSolomonColumnBasisWords table parent) (pulled false (encode label.val))
    have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    have childBound {d : ℕ} {S : Submodule (ZMod 2) (BinaryField w)} (hd : d < k)
        {child : List (List Bool)} {reply' : Bool × List Bool → List Bool}
        {slice : S → BinaryField w} {basis : Basis (Fin d) (ZMod 2) S}
        (hbasis : child = List.ofFn (encode ∘ Subtype.val ∘ basis))
        (hslice : (fun z : S => BinaryField.fieldOfBits B (reply' (false, encode z.val))) = slice) :
        ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card S / 8),
          (Nat.card {z : S | slice z ≠ codeword z} : ℝ≥0∞) ≤
            (Nat.card S : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) S - 5) *
              result child reply' false := by
      rw [hbasis, ← hslice, finrank_eq_card_basis basis, Fintype.card_fin]
      exact ih d hd basis reply'
    obtain ⟨codeword, hcode, hdist⟩ :=
      ReedSolomonSplit.exists_reedSolomon_graph_of_slice_rejection b hk f rows columns
        (fun label => childBound (d := k / 2 + 3) (by omega)
          (reedSolomonRowBasisWords_of_basis B _ hv hk' label.val)
          (fieldOfBits_reedSolomonPullbackRequest_row B htable b hk' reply label))
        (fun label => childBound (d := k - k / 2) (by omega)
          (reedSolomonColumnBasisWords_of_basis B htable _ hv hk')
          (fieldOfBits_reedSolomonPullbackRequest_column B htable b hk' reply label))
    have hresult := eval_run_reedSolomonEncodedOracleCheck_of_split B htable b hk reply
    change result parent reply = _ at hresult
    refine ⟨codeword, hcode, ?_⟩
    rw [hresult]
    change (Nat.card {z : L | f z (split.vertical.eval z) ≠ codeword z} : ℝ≥0∞) ≤ _ at hdist
    simp only [f, ReedSolomonSplit.combinedTableOfReply_on_graph] at hdist
    exact hdist

/-- For every fixed reply function, rejection by the encoded verifier bounds the
decoded input's relative symbol distance to the Reed–Solomon code, up to
`880 ^ Nat.clog 2 (k - 5)` at rank `k`.

The verifier uses `BinaryField w` with `2 ≤ w` and a valid multiplication table.
Each request carries an input or proof tag and a bit-list address. Replies are arbitrary
bit lists, decoded from their first `w` bits with missing bits set to zero.

The proof uses the inductive distance transfer of [BenSassonSudan2008], Lemma 6.11
(pp. 591–594). For `k ≥ 3`, the strict cutoff `Nat.card L / 8` gives the same inclusive
degree `2 ^ (k - 3) - 1` as in the paper. Below rank three the code contains only the
zero word. The paper's formulation with field-symbol input and structured proof data
remains open in #10719. -/
theorem exists_reedSolomon_close_of_encoded_rejection {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    let word := fun z : L => BinaryField.fieldOfBits B (reply (false, encode z.val))
    ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ codeword z} : ℝ≥0∞) / Nat.card L ≤
        (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) *
          ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
            (fun q => pure (reply q))) false := by
  intro B encode parent word
  obtain ⟨codeword, hcode, hdist⟩ := exists_reedSolomon_count_le_encoded_rejection hw htable b reply
  refine ⟨codeword, hcode, ?_⟩
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by simp)]
  convert hdist using 1
  ac_rfl

end Cslib.PCP
