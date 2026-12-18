/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VDAF.Basic
public import CslibFrontier.Crypto.Protocols.VDAF.FLP
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# The `Prio3` Verifiable Distributed Aggregation Function

Formalization of the `Prio3` VDAF construction (`draft-irtf-cfrg-vdaf`, Section 7.4, tracking issue
`#18077`) over any finite field `F`, any arithmetic validity circuit `flp : FLP F inputLen numMul`,
any linear truncation map `truncate : (Fin inputLen → F) →+ Agg`, and any aggregator count `s ≥ 1`
(in particular all `s ≥ 2`).

Each client computes a blinded FLP proof `π ← flp.prove x` and additively secret-shares
`⟨x, π⟩ : Prio3InputShare F inputLen numMul` across `s` aggregators via
`Cslib.ProbComp.sampleAdditiveShares`. In one preparation round (`prepRounds = 1`), aggregator `j`
evaluates the strictly linear FLP query `flp.query r x_j π_j`, `prepSharesToPrep` sums all `s`
query shares into the full verifier message `flp.query r (∑ x_j) (∑ π_j)`, and `prepNext` runs
`flp.decide` before emitting the truncated share `truncate x_j`.

## Main definitions

* `Cslib.Crypto.Protocols.VDAF.Prio3InputShare`, `Cslib.Crypto.Protocols.VDAF.Prio3PrepState`:
  structured input-share and preparation-state records for `Prio3`.
* `Cslib.Crypto.Protocols.VDAF.prio3VDAF`: the `Prio3` VDAF instantiation over any `FLP` and linear
  `truncate` map.
* `Cslib.Crypto.Protocols.VDAF.prio3ValidReport`: report validity predicate requiring the
  reconstructed measurement `∑ j, (inShares j).measurementShare` to satisfy `flp.circuit.Valid`.
* `Cslib.Crypto.Protocols.VDAF.uncheckedPrio3VDAF`: ablation of `prio3VDAF` omitting the FLP
  `decide` check in `prepNext`, used to witness the necessity of FLP verification for robustness.

## Main results

* `Cslib.Crypto.Protocols.VDAF.prio3_correct`: exact honest-run correctness (`IsCorrect`) for all
  valid measurement batches and all `s ≥ 1`.
* `Cslib.Crypto.Protocols.VDAF.prio3_robustness_le`: exact VDAF robustness (`IsRobust`) with zero
  disagreement error and invalid-acceptance error bounded by `flp.soundnessError`
  (`(2 * numMul) / (|F| - numMul)`).
* `Cslib.Crypto.Protocols.VDAF.prio3_privacy`: exact `(s - 1)`-privacy (`IsTPrivate`) against any
  static coalition of up to `s - 1` aggregators, even when observing all preparation transcripts
  and all aggregators' final aggregate shares.
* `Cslib.Crypto.Protocols.VDAF.uncheckedPrio3_robustness_attack_advantage_one`: checked negative
  attack witness showing that omitting the FLP `decide` check lets a malicious client inject any
  invalid measurement with acceptance probability `= 1`.

## References

* R. Barnes, D. Cook, C. Patton, P. Schoppmann,
  *Verifiable Distributed Aggregation Functions* (`draft-irtf-cfrg-vdaf`), Section 7.4.
* D. Boneh, E. Boyle, H. Corrigan-Gibbs, N. Gilboa, Y. Ishai,
  *Zero-Knowledge Proofs on Secret-Shared Data via Fully Linear PCPs*, CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.Protocols.VDAF

open Cslib.Crypto Cslib.Probability
open scoped BigOperators NNReal

/-! ### `Prio3` records and `AddCommGroup` structure -/

/-- Per-aggregator `Prio3` input share pairing an additive share of the measurement vector with an
additive share of the FLP proof. -/
@[ext]
structure Prio3InputShare (F : Type) (inputLen numMul : ℕ) where
  /-- Additive share of the client's measurement vector. -/
  measurementShare : Fin inputLen → F
  /-- Additive share of the client's FLP proof. -/
  proofShare : FLPProof F numMul

namespace Prio3InputShare

variable {F : Type} {inputLen numMul : ℕ}

/-- Equivalence between `Prio3InputShare F inputLen numMul` and its pair of coordinate fields. -/
@[expose] def equivProd (F : Type) (inputLen numMul : ℕ) :
    Prio3InputShare F inputLen numMul ≃ (Fin inputLen → F) × FLPProof F numMul where
  toFun sh := (sh.measurementShare, sh.proofShare)
  invFun
    | (x, π) => ⟨x, π⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance [DecidableEq F] : DecidableEq (Prio3InputShare F inputLen numMul) :=
  (equivProd F inputLen numMul).decidableEq

instance [Nonempty F] : Nonempty (Prio3InputShare F inputLen numMul) :=
  (equivProd F inputLen numMul).nonempty

instance [Fintype F] : Fintype (Prio3InputShare F inputLen numMul) :=
  Fintype.ofEquiv _ (equivProd F inputLen numMul).symm

instance [Zero F] : Zero (Prio3InputShare F inputLen numMul) :=
  ⟨⟨0, 0⟩⟩

instance [Add F] : Add (Prio3InputShare F inputLen numMul) :=
  ⟨fun a b => ⟨a.measurementShare + b.measurementShare, a.proofShare + b.proofShare⟩⟩

instance [Neg F] : Neg (Prio3InputShare F inputLen numMul) :=
  ⟨fun a => ⟨-a.measurementShare, -a.proofShare⟩⟩

instance [Sub F] : Sub (Prio3InputShare F inputLen numMul) :=
  ⟨fun a b => ⟨a.measurementShare - b.measurementShare, a.proofShare - b.proofShare⟩⟩

/-- Addition of `Prio3InputShare` values adds `measurementShare` coordinatewise. -/
@[simp] theorem add_measurementShare [Add F] (a b : Prio3InputShare F inputLen numMul) :
    (a + b).measurementShare = a.measurementShare + b.measurementShare := rfl

/-- Addition of `Prio3InputShare` values adds `proofShare` coordinatewise. -/
@[simp] theorem add_proofShare [Add F] (a b : Prio3InputShare F inputLen numMul) :
    (a + b).proofShare = a.proofShare + b.proofShare := rfl

/-- Zero `Prio3InputShare` has `measurementShare = 0`. -/
@[simp] theorem zero_measurementShare [Zero F] :
    (0 : Prio3InputShare F inputLen numMul).measurementShare = 0 := rfl

/-- Zero `Prio3InputShare` has `proofShare = 0`. -/
@[simp] theorem zero_proofShare [Zero F] :
    (0 : Prio3InputShare F inputLen numMul).proofShare = 0 := rfl

/-- Subtraction of `Prio3InputShare` values subtracts `measurementShare` coordinatewise. -/
@[simp] theorem sub_measurementShare [Sub F] (a b : Prio3InputShare F inputLen numMul) :
    (a - b).measurementShare = a.measurementShare - b.measurementShare := rfl

/-- Subtraction of `Prio3InputShare` values subtracts `proofShare` coordinatewise. -/
@[simp] theorem sub_proofShare [Sub F] (a b : Prio3InputShare F inputLen numMul) :
    (a - b).proofShare = a.proofShare - b.proofShare := rfl

instance [AddCommGroup F] : AddCommGroup (Prio3InputShare F inputLen numMul) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Prio3InputShare.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Prio3InputShare.ext (zero_add _) (zero_add _)
  add_zero a := Prio3InputShare.ext (add_zero _) (add_zero _)
  neg_add_cancel a := Prio3InputShare.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := Prio3InputShare.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := Prio3InputShare.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private theorem sum_measurementShare {ι : Type*} [AddCommGroup F]
    (s : Finset ι) (f : ι → Prio3InputShare F inputLen numMul) :
    (∑ j ∈ s, f j).measurementShare = ∑ j ∈ s, (f j).measurementShare := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_measurementShare]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_measurementShare, ih]

private theorem sum_proofShare {ι : Type*} [AddCommGroup F]
    (s : Finset ι) (f : ι → Prio3InputShare F inputLen numMul) :
    (∑ j ∈ s, f j).proofShare = ∑ j ∈ s, (f j).proofShare := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_proofShare]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_proofShare, ih]

end Prio3InputShare

/-- Local preparation state carried by a `Prio3` aggregator between `prepInit` and `prepNext`. -/
structure Prio3PrepState (F Agg : Type) where
  /-- Joint challenge field element `r` used by `FLP.decide`. -/
  verifyKey : F
  /-- Precomputed truncated output share released if `FLP.decide` accepts. -/
  outShare : Agg

/-! ### `Prio3` VDAF construction -/

section Prio3Scheme

variable {F Agg : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Agg]
variable {inputLen numMul : ℕ}

/-- The `s`-aggregator `Prio3` VDAF (`draft-irtf-cfrg-vdaf`, Section 7.4) instantiated over an
arithmetic-circuit FLP `flp` and linear output truncation map `truncate`. -/
@[expose] noncomputable def prio3VDAF (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) :
    VDAF s (Fin inputLen → F) Unit flp.Challenge Unit Unit
      (Prio3InputShare F inputLen numMul) (Prio3PrepState F Agg)
      (FLPVerifierMsg F) (FLPVerifierMsg F) Agg Agg Agg where
  prepRounds := 1
  sampleVerifyKey := $ᵗ flp.Challenge
  shard := fun x _ => do
    let π ← flp.prove x
    let shares ← ProbComp.sampleAdditiveShares s ⟨x, π⟩
    pure ⟨(), shares⟩
  prepInit := fun r _ _ _ _ sh =>
    some ⟨⟨r.val, truncate sh.measurementShare⟩, flp.query r.val sh.measurementShare sh.proofShare⟩
  prepSharesToPrep := fun _ prepShares =>
    some (∑ j : Fin s, prepShares j)
  prepNext := fun st msg =>
    if flp.decide st.verifyKey msg then
      .finish st.outShare
    else
      .reject
  aggregate := fun _ outs => outs.sum
  unshard := fun _ aggShares _ => some (∑ j : Fin s, aggShares j)

/-- Report validity for `Prio3`: the sum of the submitted measurement shares satisfies the FLP
validity circuit. -/
@[expose] def prio3ValidReport (flp : FLP F inputLen numMul) {s : ℕ}
    (_aggParam : Unit) (_pubShare : Unit)
    (inShares : Fin s → Prio3InputShare F inputLen numMul) : Prop :=
  flp.circuit.Valid (∑ j : Fin s, (inShares j).measurementShare)

/-- Ablation of `prio3VDAF` that omits the FLP `decide` check in `prepNext`, accepting every
submitted share unconditionally. Used to witness that FLP verification is necessary for
robustness. -/
@[expose] noncomputable def uncheckedPrio3VDAF (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) :
    VDAF s (Fin inputLen → F) Unit flp.Challenge Unit Unit
      (Prio3InputShare F inputLen numMul) (Prio3PrepState F Agg)
      (FLPVerifierMsg F) (FLPVerifierMsg F) Agg Agg Agg :=
  { prio3VDAF flp truncate s with
    prepNext := fun st _ => .finish st.outShare }

private theorem prio3_runPrep_eq (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ)
    (r : flp.Challenge) (inShares : Fin s → Prio3InputShare F inputLen numMul) :
    (prio3VDAF flp truncate s).runPrep r () () () inShares =
      let prepShares : Fin s → FLPVerifierMsg F :=
        fun j => flp.query r.val (inShares j).measurementShare (inShares j).proofShare
      let msg : FLPVerifierMsg F :=
        flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
          (∑ j : Fin s, (inShares j).proofShare)
      ⟨[⟨prepShares, some msg⟩],
        fun j =>
          if flp.decide r.val msg then
            some (truncate (inShares j).measurementShare)
          else
            none⟩ := by
  have hsum : (∑ j : Fin s, flp.query r.val (inShares j).measurementShare
      (inShares j).proofShare) =
      flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
        (∑ j : Fin s, (inShares j).proofShare) :=
    flp.query_sum r.val Finset.univ (fun j => (inShares j).measurementShare)
      (fun j => (inShares j).proofShare)
  simp only [VDAF.runPrep, VDAF.runPrepSteps, prio3VDAF, VDAF.sequenceFin_some, hsum]
  congr 1
  funext j
  by_cases hdec : flp.decide r.val
      (flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
        (∑ j : Fin s, (inShares j).proofShare)) = true
  · simp only [hdec, ↓reduceIte, VDAF.PrepStep.toFinish?]
  · simp only [hdec, Bool.false_eq_true, ↓reduceIte, VDAF.PrepStep.toFinish?]

private theorem prio3_shard_support_valid (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (r : flp.Challenge) {x : Fin inputLen → F} (hx : flp.circuit.Valid x)
    {sh : VDAF.ShardOutput Unit (Prio3InputShare F inputLen numMul) s}
    (hsh : sh ∈ (ProbComp.eval ((prio3VDAF flp truncate s).shard x ())).support) :
    (∑ j : Fin s, (sh.inputShares j).measurementShare) = x ∧
    ∀ j : Fin s,
      ((prio3VDAF flp truncate s).runPrep r () () () sh.inputShares).outShares j =
        some (truncate (sh.inputShares j).measurementShare) := by
  simp only [prio3VDAF, pmf_norm] at hsh
  rw [PMF.mem_support_bind_iff] at hsh
  rcases hsh with ⟨π, hπ, hsh⟩
  rw [PMF.mem_support_bind_iff] at hsh
  rcases hsh with ⟨shares, hshares, hsh⟩
  rw [PMF.mem_support_pure_iff] at hsh
  subst hsh
  have hsum_all := ProbComp.sum_sampleAdditiveShares _ hshares
  have hsum_x : ∑ j : Fin s, (shares j).measurementShare = x := by
    rw [← Prio3InputShare.sum_measurementShare, hsum_all]
  have hsum_π : ∑ j : Fin s, (shares j).proofShare = π := by
    rw [← Prio3InputShare.sum_proofShare, hsum_all]
  refine ⟨hsum_x, fun j => ?_⟩
  rw [prio3_runPrep_eq]
  have hdec : flp.decide r.val (flp.query r.val
      (∑ i : Fin s, (shares i).measurementShare) (∑ i : Fin s, (shares i).proofShare)) = true := by
    rw [hsum_x, hsum_π]
    exact flp.decide_query_of_mem_support_prove hx hπ r.val
  simp only [hdec, ↓reduceIte]

/-! ### Headline Theorem 1: Exact Honest-Run Correctness -/

private theorem prio3_runBatchPrep_support (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (I : Finset (Fin s)) (r : flp.Challenge) :
    ∀ (reports : List (VDAF.Report (Fin inputLen → F) Unit)),
      (∀ rep ∈ reports, flp.circuit.Valid rep.measurement) →
      ∀ trace ∈ (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () reports)).support,
        trace.allReportsAccepted = true ∧
        (∑ j : Fin s, (trace.outShares j).sum) =
          (reports.map (fun rep => truncate rep.measurement)).sum
  | [], _, trace, hsupp => by
      simp only [VDAF.runBatchPrep, pmf_norm] at hsupp
      rw [PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      simp only [List.sum_nil, Finset.sum_const_zero, List.map_nil, and_self]
  | rep :: rest, hvalid, trace, hsupp => by
      have hrep : flp.circuit.Valid rep.measurement := hvalid rep List.mem_cons_self
      have hrest : ∀ r' ∈ rest, flp.circuit.Valid r'.measurement :=
        fun r' hr' => hvalid r' (List.mem_cons_of_mem rep hr')
      simp only [VDAF.runBatchPrep, pmf_norm] at hsupp
      rw [PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨sh, hsh, hsupp⟩
      rw [PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨tail, htail, hsupp⟩
      rw [PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      have ⟨hsum_x, hout⟩ := prio3_shard_support_valid flp truncate s r hrep hsh
      have hih := prio3_runBatchPrep_support flp truncate s I r rest hrest tail htail
      have hall :
          ((prio3VDAF flp truncate s).runPrep r () () () sh.inputShares).allAccepted = true := by
        simp only [VDAF.PrepTranscript.allAccepted, hout, Option.isSome_some, implies_true,
          decide_true]
      refine ⟨by simp only [hall, hih.1, Bool.and_self], ?_⟩
      dsimp only
      have hnonce : rep.nonce = () := rfl
      have hpub : sh.publicShare = () := rfl
      rw [hnonce, hpub]
      simp only [hout, List.sum_cons, Finset.sum_add_distrib, ← map_sum, hsum_x, hih.2,
        List.map_cons]

/-- **Headline Theorem 1 (`Prio3` Correctness)**: for every finite field `F`, FLP `flp`, linear
truncation map `truncate`, and aggregator count `s ≥ 1` (in particular all `s ≥ 2`), `prio3VDAF`
recovers the exact aggregate `(ms.map truncate).sum` with probability `1` on every batch of valid
measurements. -/
theorem prio3_correct (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s] :
    (prio3VDAF flp truncate s).IsCorrect
      (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map truncate).sum) := by
  intro ⟨⟩ reports hvalid
  simp only [VDAF.runHonestBatch, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun trace hsupp => ?_
  have ⟨hacc, hsum⟩ := prio3_runBatchPrep_support flp truncate s ∅ r reports hvalid trace hsupp
  simp only [hacc, ↓reduceIte, prio3VDAF, hsum, List.map_map, Function.comp_def, ProbComp.eval_pure]

/-! ### Headline Theorem 2: Exact VDAF Robustness from FLP Soundness -/

/-- **Headline Theorem 2 (`Prio3` Robustness)**: for any malicious client submitting arbitrary
malformed input shares `inShares : Fin s → Prio3InputShare F inputLen numMul`:
1. Honest aggregators never disagree (`disagreementGame` has success probability `0`).
2. Whenever the reconstructed measurement `∑ j, (inShares j).measurementShare` fails
   `flp.circuit.Valid`, the probability over uniform `r ←$ flp.Challenge` that any honest
   aggregator accepts is at most `flp.soundnessError` (`(2 * numMul) / (|F| - numMul)`). -/
theorem prio3_robustness_le (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s] :
    (prio3VDAF flp truncate s).IsRobust (prio3ValidReport flp) flp.soundnessError where
  disagreement_le := by
    intro _ _ _ inShares
    have hconst : ∀ r : flp.Challenge,
        (!((prio3VDAF flp truncate s).runPrep r () () () inShares).consistent) = false := by
      intro r
      rw [prio3_runPrep_eq]
      by_cases hdec : flp.decide r.val
          (flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
            (∑ j : Fin s, (inShares j).proofShare)) = true
      · simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.allAccepted, hdec,
          ↓reduceIte, Option.isSome_some, implies_true, decide_true, Bool.true_or, Bool.not_true]
      · simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.anyAccepted, hdec,
          Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, exists_false,
          decide_false, Bool.not_false, Bool.or_true, Bool.not_true]
    have hgame : (prio3VDAF flp truncate s).disagreementGame () () () inShares =
        PMF.pure false := by
      simp only [VDAF.disagreementGame, pmf_norm, hconst, PMF.bind_const]
    rw [hgame]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero, zero_le]
  invalidAccept_le := by
    intro _ _ _ inShares hinvalid
    have hgame : (prio3VDAF flp truncate s).invalidAcceptGame () () () inShares =
        flp.verifyGame (∑ j : Fin s, (inShares j).measurementShare)
          (∑ j : Fin s, (inShares j).proofShare) := by
      have hpoint : ∀ r : flp.Challenge,
          ((prio3VDAF flp truncate s).runPrep r () () () inShares).anyAccepted =
            flp.decide r.val (flp.query r.val
              (∑ j : Fin s, (inShares j).measurementShare)
              (∑ j : Fin s, (inShares j).proofShare)) := by
        intro r
        rw [prio3_runPrep_eq]
        by_cases hdec : flp.decide r.val
            (flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
              (∑ j : Fin s, (inShares j).proofShare)) = true
        · simp only [VDAF.PrepTranscript.anyAccepted, hdec, ↓reduceIte, Option.isSome_some,
            decide_eq_true_eq]
          exact ⟨0, trivial⟩
        · simp only [VDAF.PrepTranscript.anyAccepted, hdec, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_none, exists_false, decide_false]
      simp only [VDAF.invalidAcceptGame, FLP.verifyGame, pmf_norm, hpoint]
      rfl
    rw [hgame]
    exact flp.succProbability_verifyGame_le hinvalid _

/-! ### Headline Theorem 3: Exact `(s - 1)`-Privacy -/

private structure SimOneOutput (F Agg : Type) (inputLen numMul s : ℕ)
    (I : Finset (Fin s)) (j₀ : Fin s) where
  reportView : VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
    (FLPVerifierMsg F) (FLPVerifierMsg F) s I
  partialOut : (k : Finset.univ.erase j₀) → Agg

private structure SimBatchOutput (F Agg : Type) (inputLen numMul s : ℕ)
    (I : Finset (Fin s)) (j₀ : Fin s) where
  reportViews : List (VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
    (FLPVerifierMsg F) (FLPVerifierMsg F) s I)
  partialAgg : (k : Finset.univ.erase j₀) → Agg

private noncomputable def prio3SimOne (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge) :
    ProbComp (SimOneOutput F Agg inputLen numMul s I j₀) := do
  let v ← flp.simVerifier r.val
  let sub ← $ᵗ ((k : Finset.univ.erase j₀) → Prio3InputShare F inputLen numMul)
  let prepShares : Fin s → FLPVerifierMsg F := fun j =>
    if h : j = j₀ then
      v - ∑ k : Finset.univ.erase j₀,
        flp.query r.val (sub k).measurementShare (sub k).proofShare
    else
      flp.query r.val
        (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).measurementShare
        (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).proofShare
  let rv : VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
      (FLPVerifierMsg F) (FLPVerifierMsg F) s I :=
    ⟨(), fun j => sub ⟨j.val, Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ j.property),
      Finset.mem_univ j.val⟩⟩, [⟨prepShares, some v⟩]⟩
  let pOut : (k : Finset.univ.erase j₀) → Agg := fun k => truncate (sub k).measurementShare
  pure ⟨rv, pOut⟩

private noncomputable def prio3SimBatch (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge) :
    List Unit → ProbComp (SimBatchOutput F Agg inputLen numMul s I j₀)
  | [] => pure ⟨[], fun _ => 0⟩
  | _ :: rest => do
      let one ← prio3SimOne flp truncate I j₀ hj₀ r
      let tail ← prio3SimBatch flp truncate I j₀ hj₀ r rest
      pure ⟨one.reportView :: tail.reportViews, fun k => one.partialOut k + tail.partialAgg k⟩

private def finishAggShares {s : ℕ} (j₀ : Fin s) (agg : Agg)
    (partialAgg : (k : Finset.univ.erase j₀) → Agg) : Fin s → Agg :=
  fun j =>
    if h : j = j₀ then
      agg - ∑ k : Finset.univ.erase j₀, partialAgg k
    else
      partialAgg ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩

private noncomputable def prio3Simulator (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) :
    Unit → List Unit → Agg →
      ProbComp (VDAF.BatchCoalitionView flp.Challenge Unit
        (Prio3InputShare F inputLen numMul) (FLPVerifierMsg F) (FLPVerifierMsg F) Agg s I) :=
  fun _ nonces agg => do
    let r ← $ᵗ flp.Challenge
    let batch ← prio3SimBatch flp truncate I j₀ hj₀ r nonces
    pure ⟨r, batch.reportViews, finishAggShares j₀ agg batch.partialAgg⟩

private theorem prio3_simOne_eq_real (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge)
    {x : Fin inputLen → F} (hx : flp.circuit.Valid x) :
    ProbComp.eval (do
      let sh ← (prio3VDAF flp truncate s).shard x ()
      let tr := (prio3VDAF flp truncate s).runPrep r () () () sh.inputShares
      let rv : VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
          (FLPVerifierMsg F) (FLPVerifierMsg F) s I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let pOut : (k : Finset.univ.erase j₀) → Agg :=
        fun k => truncate (sh.inputShares k.val).measurementShare
      pure (SimOneOutput.mk rv pOut)) =
    ProbComp.eval (prio3SimOne flp truncate I j₀ hj₀ r) := by
  have hreal_step : ∀ π : FLPProof F numMul,
      (ProbComp.eval (ProbComp.sampleAdditiveShares s (Prio3InputShare.mk x π))).map
        (fun shares =>
          let tr := (prio3VDAF flp truncate s).runPrep r () () () shares
          SimOneOutput.mk ⟨(), I.restrict shares, tr.rounds⟩
            (fun k : Finset.univ.erase j₀ => truncate (shares k.val).measurementShare)) =
      (PMF.uniformOfFintype ((k : Finset.univ.erase j₀) → Prio3InputShare F inputLen numMul)).map
        (fun sub =>
          let v := flp.query r.val x π
          let prepShares : Fin s → FLPVerifierMsg F := fun j =>
            if h : j = j₀ then
              v - ∑ k : Finset.univ.erase j₀,
                flp.query r.val (sub k).measurementShare (sub k).proofShare
            else
              flp.query r.val
                (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).measurementShare
                (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).proofShare
          SimOneOutput.mk
            ⟨(), fun j => sub ⟨j.val, Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ j.property),
              Finset.mem_univ j.val⟩⟩, [⟨prepShares, some v⟩]⟩
            (fun k : Finset.univ.erase j₀ => truncate (sub k).measurementShare)) := by
    intro π
    rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ (Prio3InputShare.mk x π),
      PMF.map_comp]
    congr 1
    funext sub
    have hsum_all : ∑ j : Fin s, ProbComp.completeSharesErase j₀ ⟨x, π⟩ sub j = ⟨x, π⟩ :=
      ProbComp.sum_completeSharesErase j₀ ⟨x, π⟩ sub
    have hsum_x : ∑ j : Fin s,
        (ProbComp.completeSharesErase j₀ ⟨x, π⟩ sub j).measurementShare = x := by
      rw [← Prio3InputShare.sum_measurementShare, hsum_all]
    have hsum_π : ∑ j : Fin s,
        (ProbComp.completeSharesErase j₀ ⟨x, π⟩ sub j).proofShare = π := by
      rw [← Prio3InputShare.sum_proofShare, hsum_all]
    have htr := prio3_runPrep_eq flp truncate s r (ProbComp.completeSharesErase j₀ ⟨x, π⟩ sub)
    simp only [Function.comp_def, htr, hsum_x, hsum_π]
    congr 1
    · congr 1
      · funext ⟨j, hj⟩
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        simp only [Finset.restrict, ProbComp.completeSharesErase, hne, ↓reduceDIte]
      · congr 1
        congr 1
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp only [ProbComp.completeSharesErase, ↓reduceDIte,
            Prio3InputShare.sub_measurementShare, Prio3InputShare.sub_proofShare,
            Prio3InputShare.sum_measurementShare, Prio3InputShare.sum_proofShare,
            flp.query_sub, flp.query_sum]
        · simp only [ProbComp.completeSharesErase, hj, ↓reduceDIte]
    · funext ⟨k, hk⟩
      have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      simp only [ProbComp.completeSharesErase, hne, ↓reduceDIte]
  have hshard_eq :
      ProbComp.eval (do
        let sh ← (prio3VDAF flp truncate s).shard x ()
        let tr := (prio3VDAF flp truncate s).runPrep r () () () sh.inputShares
        let rv : VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
            (FLPVerifierMsg F) (FLPVerifierMsg F) s I :=
          ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
        let pOut : (k : Finset.univ.erase j₀) → Agg :=
          fun k => truncate (sh.inputShares k.val).measurementShare
        pure (SimOneOutput.mk rv pOut)) =
      (ProbComp.eval (flp.prove x)).bind (fun π =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares s (Prio3InputShare.mk x π))).map
          (fun shares =>
            let tr := (prio3VDAF flp truncate s).runPrep r () () () shares
            SimOneOutput.mk ⟨(), I.restrict shares, tr.rounds⟩
              (fun k : Finset.univ.erase j₀ => truncate (shares k.val).measurementShare))) := by
    simp only [pmf_norm]
    have hsh : (prio3VDAF flp truncate s).shard x () =
        (do
          let π ← flp.prove x
          let shares ← ProbComp.sampleAdditiveShares s (Prio3InputShare.mk x π)
          pure ⟨(), shares⟩) := rfl
    rw [hsh]
    simp only [pmf_norm]
    rfl
  rw [hshard_eq]
  simp only [hreal_step]
  have hzk := flp.flp_zk hx r
  simp only [pmf_norm] at hzk
  have hfactor :
      (ProbComp.eval (flp.prove x)).bind (fun π =>
        (PMF.uniformOfFintype ((k : Finset.univ.erase j₀) →
            Prio3InputShare F inputLen numMul)).map (fun sub =>
          let v := flp.query r.val x π
          let prepShares : Fin s → FLPVerifierMsg F := fun j =>
            if h : j = j₀ then
              v - ∑ k : Finset.univ.erase j₀,
                flp.query r.val (sub k).measurementShare (sub k).proofShare
            else
              flp.query r.val
                (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).measurementShare
                (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).proofShare
          SimOneOutput.mk
            ⟨(), fun j => sub ⟨j.val, Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ j.property),
              Finset.mem_univ j.val⟩⟩, [⟨prepShares, some v⟩]⟩
            (fun k : Finset.univ.erase j₀ => truncate (sub k).measurementShare))) =
      ((ProbComp.eval (flp.prove x)).bind (fun π => PMF.pure (flp.query r.val x π))).bind
        (fun v =>
          (PMF.uniformOfFintype ((k : Finset.univ.erase j₀) →
              Prio3InputShare F inputLen numMul)).bind (fun sub =>
            let prepShares : Fin s → FLPVerifierMsg F := fun j =>
              if h : j = j₀ then
                v - ∑ k : Finset.univ.erase j₀,
                  flp.query r.val (sub k).measurementShare (sub k).proofShare
              else
                flp.query r.val
                  (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).measurementShare
                  (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).proofShare
            PMF.pure (SimOneOutput.mk
              ⟨(), fun j => sub ⟨j.val, Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ j.property),
                Finset.mem_univ j.val⟩⟩, [⟨prepShares, some v⟩]⟩
              (fun k : Finset.univ.erase j₀ => truncate (sub k).measurementShare)))) := by
    simp only [pmf_norm]
    rfl
  rw [hfactor, hzk]
  simp only [prio3SimOne, pmf_norm, ProbComp.eval_uniform]

private theorem prio3_simBatch_eq_real (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge) :
    ∀ (reports : List (VDAF.Report (Fin inputLen → F) Unit)),
      (∀ rep ∈ reports, flp.circuit.Valid rep.measurement) →
      (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () reports)).map
        (fun trace => SimBatchOutput.mk trace.reportViews
          (fun k : Finset.univ.erase j₀ => (trace.outShares k.val).sum)) =
      ProbComp.eval (prio3SimBatch flp truncate I j₀ hj₀ r (reports.map VDAF.Report.nonce))
  | [], _ => by
      simp only [VDAF.runBatchPrep, prio3SimBatch, List.map_nil, pmf_norm, List.sum_nil]
  | rep :: rest, hvalid => by
      have hrep : flp.circuit.Valid rep.measurement := hvalid rep List.mem_cons_self
      have hrest : ∀ r' ∈ rest, flp.circuit.Valid r'.measurement :=
        fun r' hr' => hvalid r' (List.mem_cons_of_mem rep hr')
      have ih := prio3_simBatch_eq_real flp truncate s I j₀ hj₀ r rest hrest
      have hone := prio3_simOne_eq_real flp truncate s I j₀ hj₀ r hrep
      have hstep :
          (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () (rep :: rest))).map
            (fun trace => SimBatchOutput.mk trace.reportViews
              (fun k : Finset.univ.erase j₀ => (trace.outShares k.val).sum)) =
          (ProbComp.eval ((prio3VDAF flp truncate s).shard rep.measurement ())).bind (fun sh =>
            (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () rest)).map
              (fun tail =>
                let tr := (prio3VDAF flp truncate s).runPrep r () () () sh.inputShares
                SimBatchOutput.mk
                  (⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩ :: tail.reportViews)
                  (fun k : Finset.univ.erase j₀ =>
                    truncate (sh.inputShares k.val).measurementShare +
                      (tail.outShares k.val).sum))) := by
        simp only [VDAF.runBatchPrep, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun sh hsh => ?_
        have hout := (prio3_shard_support_valid flp truncate s r hrep hsh).2
        change (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () rest)).map _ = _
        congr 1
        funext tail
        congr 1
        funext k
        simp only [hout k.val, List.sum_cons]
      rw [hstep]
      have hrewrite :
          (ProbComp.eval ((prio3VDAF flp truncate s).shard rep.measurement ())).bind (fun sh =>
            (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () rest)).map
              (fun tail =>
                let tr := (prio3VDAF flp truncate s).runPrep r () () () sh.inputShares
                SimBatchOutput.mk
                  (⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩ :: tail.reportViews)
                  (fun k : Finset.univ.erase j₀ =>
                    truncate (sh.inputShares k.val).measurementShare +
                      (tail.outShares k.val).sum))) =
          (ProbComp.eval (do
            let sh ← (prio3VDAF flp truncate s).shard rep.measurement ()
            let tr := (prio3VDAF flp truncate s).runPrep r () () () sh.inputShares
            let rv : VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
                (FLPVerifierMsg F) (FLPVerifierMsg F) s I :=
              ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
            let pOut : (k : Finset.univ.erase j₀) → Agg :=
              fun k => truncate (sh.inputShares k.val).measurementShare
            pure (SimOneOutput.mk rv pOut))).bind (fun one =>
              ((ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () rest)).map
                (fun tail => SimBatchOutput.mk tail.reportViews
                  (fun k : Finset.univ.erase j₀ => (tail.outShares k.val).sum))).map
                (fun tail => SimBatchOutput.mk
                  (one.reportView :: tail.reportViews)
                  (fun k => one.partialOut k + tail.partialAgg k))) := by
        simp only [pmf_norm]
      rw [hrewrite, hone, ih]
      simp only [List.map_cons, prio3SimBatch, pmf_norm]
      rfl

/-- **Headline Theorem 3 (`Prio3` `(s - 1)`-Privacy)**: for every coalition `I` of at most `s - 1`
corrupted aggregators, the joint distribution of the verification key, all per-report coalition
views (including every honest aggregator's broadcast preparation shares), and all aggregators' final
aggregate shares is perfectly simulatable from the report count and aggregate sum alone. -/
theorem prio3_privacy (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s] :
    (prio3VDAF flp truncate s).IsTPrivate (s - 1)
      (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map truncate).sum) := by
  intro I hI
  have hne : I ≠ Finset.univ := by
    intro huniv
    subst huniv
    have hcard : (Finset.univ : Finset (Fin s)).card = s := by
      simp only [Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < s := NeZero.pos s
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, j₀ ∉ I := by
    by_contra! h
    exact hne (Finset.eq_univ_iff_forall.mpr h)
  refine ⟨prio3Simulator flp truncate I j₀ hj₀, fun _ reports hvalid => ?_⟩
  simp only [VDAF.realBatchView, prio3Simulator, pmf_norm]
  change (ProbComp.eval ($ᵗ flp.Challenge)).bind _ = (ProbComp.eval ($ᵗ flp.Challenge)).bind _
  congr 1
  funext r
  have hagg :
      (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () reports)).bind
        (fun trace => PMF.pure
          (VDAF.BatchCoalitionView.mk r trace.reportViews
            (fun j => (prio3VDAF flp truncate s).aggregate () (trace.outShares j)))) =
      ((ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () reports)).map
        (fun trace => SimBatchOutput.mk trace.reportViews
          (fun k : Finset.univ.erase j₀ => (trace.outShares k.val).sum))).map
        (fun batch => VDAF.BatchCoalitionView.mk r batch.reportViews
          (finishAggShares j₀ ((reports.map VDAF.Report.measurement).map truncate).sum
            batch.partialAgg)) := by
    rw [PMF.map_comp]
    change (ProbComp.eval ((prio3VDAF flp truncate s).runBatchPrep I r () reports)).map _ = _
    refine PMF.map_congr_on_support _ _ _ fun trace hsupp => ?_
    have hsum := (prio3_runBatchPrep_support flp truncate s I r reports hvalid trace hsupp).2
    simp only [Function.comp_def, List.map_map, prio3VDAF]
    congr 1
    funext j
    by_cases hj : j = j₀
    · subst hj
      simp only [finishAggShares, ↓reduceDIte]
      have hsplit : (∑ i : Fin s, (trace.outShares i).sum) =
          (trace.outShares j).sum + ∑ k : Finset.univ.erase j, (trace.outShares k.val).sum := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.sum_attach]
        rfl
      rw [← hsum, hsplit, add_sub_cancel_right]
    · simp only [finishAggShares, hj, ↓reduceDIte]
  rw [hagg, prio3_simBatch_eq_real flp truncate s I j₀ hj₀ r reports hvalid]
  rfl

/-! ### Checked Negative Attack Witness (Omitting the FLP Check) -/

/-- **Checked Negative Attack Witness**: when the FLP `decide` check is omitted
(`uncheckedPrio3VDAF`), any invalid measurement `x` (`¬ flp.circuit.Valid x`) can be split into
malformed input shares that violate `prio3ValidReport` yet are accepted by honest aggregators with
exact probability `1`. -/
theorem uncheckedPrio3_robustness_attack_advantage_one (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (x : Fin inputLen → F) (hx : ¬ flp.circuit.Valid x) :
    ∃ inShares : Fin s → Prio3InputShare F inputLen numMul,
      ¬ prio3ValidReport flp () () inShares ∧
      Game.succProbability
        ((uncheckedPrio3VDAF flp truncate s).invalidAcceptGame () () () inShares) = 1 := by
  let inShares : Fin s → Prio3InputShare F inputLen numMul :=
    fun j => if j = 0 then ⟨x, 0⟩ else 0
  have hsum : ∑ j : Fin s, (inShares j).measurementShare = x := by
    rw [Finset.sum_eq_single (0 : Fin s)]
    · simp only [inShares, ↓reduceIte]
    · intro j _ hj
      simp only [inShares, hj, ↓reduceIte, Prio3InputShare.zero_measurementShare]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  refine ⟨inShares, by simp only [prio3ValidReport, hsum]; exact hx, ?_⟩
  have hgame : (uncheckedPrio3VDAF flp truncate s).invalidAcceptGame () () () inShares =
      PMF.pure true := by
    have hconst : ∀ r : flp.Challenge,
        ((uncheckedPrio3VDAF flp truncate s).runPrep r () () () inShares).anyAccepted = true := by
      intro r
      simp only [VDAF.runPrep, VDAF.runPrepSteps, uncheckedPrio3VDAF, prio3VDAF,
        VDAF.sequenceFin_some, VDAF.PrepStep.toFinish?, VDAF.PrepTranscript.anyAccepted,
        Option.isSome_some, decide_eq_true_eq]
      exact ⟨0, trivial⟩
    simp only [VDAF.invalidAcceptGame, pmf_norm, hconst, PMF.bind_const]
  rw [hgame]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

end Prio3Scheme

/-! ### Concrete finite-field non-vacuity witnesses (`F = ZMod 17`, `s = 2`) -/

section ConcreteWitnesses

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def prio3CountPts17 : Fin 2 → ZMod 17 :=
  Fin.cases 0 (fun _ => 1)

private theorem prio3CountPts17_injective : Function.Injective prio3CountPts17 := by
  decide

private def prio3CountFLP17 : FLP (ZMod 17) 1 1 where
  circuit := prio3CountCircuit (ZMod 17)
  pts := prio3CountPts17
  pts_injective := prio3CountPts17_injective

private def evalZeroHom {F : Type} [AddCommGroup F] {n : ℕ} [NeZero n] :
    (Fin n → F) →+ F where
  toFun x := x 0
  map_zero' := rfl
  map_add' _ _ := rfl

private example :
    let flp := prio3CountFLP17
    let v := prio3VDAF flp (evalZeroHom (F := ZMod 17) (n := 1)) 2
    let xValid : Fin 1 → ZMod 17 := fun _ => 1
    let xInvalid : Fin 1 → ZMod 17 := fun _ => 2
    flp.circuit.Valid xValid ∧
    ¬ flp.circuit.Valid xInvalid ∧
    Pr[flp.honestVerifyGame xValid] = 1 ∧
    (flp.soundnessError : ℝ) < 1 ∧
    v.IsCorrect (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map (evalZeroHom (F := ZMod 17) (n := 1))).sum) ∧
    v.IsRobust (prio3ValidReport flp) flp.soundnessError ∧
    v.IsTPrivate 1 (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map (evalZeroHom (F := ZMod 17) (n := 1))).sum) ∧
    ∃ inShares : Fin 2 → Prio3InputShare (ZMod 17) 1 1,
      ¬ prio3ValidReport flp () () inShares ∧
      Game.succProbability
        ((uncheckedPrio3VDAF flp (evalZeroHom (F := ZMod 17) (n := 1)) 2).invalidAcceptGame
          () () () inShares) = 1 := by
  have hxV : prio3CountFLP17.circuit.Valid (fun _ => (1 : ZMod 17)) :=
    (prio3CountCircuit_valid_iff _).mpr (Or.inr rfl)
  have hxI : ¬ prio3CountFLP17.circuit.Valid (fun _ => (2 : ZMod 17)) := by
    dsimp only [prio3CountFLP17]
    rw [prio3CountCircuit_valid_iff]
    decide
  have hlt : (prio3CountFLP17.soundnessError : ℝ) < 1 := by
    rw [FLP.coe_soundnessError, ZMod.card 17]
    norm_num
  exact ⟨hxV, hxI, prio3CountFLP17.flp_complete hxV, hlt,
    prio3_correct prio3CountFLP17 evalZeroHom 2,
    prio3_robustness_le prio3CountFLP17 evalZeroHom 2,
    prio3_privacy prio3CountFLP17 evalZeroHom 2,
    uncheckedPrio3_robustness_attack_advantage_one prio3CountFLP17 evalZeroHom 2 _ hxI⟩

private def prio3SumPts17 : Fin 5 → ZMod 17 :=
  fun i => (i.val : ZMod 17)

private theorem prio3SumPts17_injective : Function.Injective prio3SumPts17 := by
  decide

private def prio3SumFLP17 : FLP (ZMod 17) 4 4 where
  circuit := prio3SumCircuit (ZMod 17) 3
  pts := prio3SumPts17
  pts_injective := prio3SumPts17_injective

private example :
    let flp := prio3SumFLP17
    let xValid : Fin 4 → ZMod 17 := ![5, 1, 0, 1]
    let xInvalid : Fin 4 → ZMod 17 := ![5, 1, 1, 1]
    flp.circuit.Valid xValid ∧
    ¬ flp.circuit.Valid xInvalid ∧
    (flp.soundnessError : ℝ) < 1 := by
  have hxV : prio3SumFLP17.circuit.Valid (![5, 1, 0, 1] : Fin 4 → ZMod 17) := by
    dsimp only [prio3SumFLP17]
    rw [prio3SumCircuit_valid_iff]
    refine ⟨by decide, fun i => ?_⟩
    fin_cases i <;> simp
  have hxI : ¬ prio3SumFLP17.circuit.Valid (![5, 1, 1, 1] : Fin 4 → ZMod 17) := by
    dsimp only [prio3SumFLP17]
    rw [prio3SumCircuit_valid_iff]
    rintro ⟨hsum, _⟩
    revert hsum
    decide
  have hlt : (prio3SumFLP17.soundnessError : ℝ) < 1 := by
    rw [FLP.coe_soundnessError, ZMod.card 17]
    norm_num
  exact ⟨hxV, hxI, hlt⟩

end ConcreteWitnesses

end Cslib.Crypto.Protocols.VDAF
