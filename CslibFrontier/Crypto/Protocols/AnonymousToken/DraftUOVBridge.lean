/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Classical-ROM draft-issuer conservation via UOV hash-and-sign

Reduces the extracted-witness classical-ROM draft-issuer credit-conservation game
(`romDraftExtractedConservationExperiment`, combining `IssuerPolicy` (`agreeIssue`, `chooseRefund`),
`(V4)` range checks `< bound`, and a shared lazy random oracle `ROMSignature.oracle`) to
`UOV.HashAndSign.romExtractedConservationExperiment` via `romDraftBridgeAdversary`, and specializes
to deterministic unsalted `UOV.HashAndSign.detScheme` and salted `UOV.HashAndSign.saltedScheme`
(`INV + PS_1 + PS + birthday/salt + CS.binding`).

## Scope and model boundaries

* **Extracted-witness classical-ROM model**: operates in the extracted-witness draft setting (no
  unextracted VOLEitH leaf extraction or QROM reduction); all bounds are concrete query-bounded
  `PMF`/`ProbOracleComp` inequalities parameterized by request count `q_R` and direct hash queries
  `q_H`, and no runtime certificate is claimed for `romDraftBridgeAdversary` (#7068).
* **Query accounting (`romDraftRequestCost`, `romDraftDirectHashCost`)**: `.agreeIssue` calls
  make no signing or RO query and carry `0` cost, `.issue` checks the extracted commitment and signs
  without invoking `scheme.verify`, and only `.spend` calls execute `scheme.verify` against the RO;
  together `.issue` and `.spend` calls each count `1` toward `q_R` and up to `vQ` RO verification
  queries (`q_H + q_R * vQ`).
* **Commitment-domain range boundary (`t < bound`)**:
  `romDraftExtractedConservation_detScheme_succProbability_le` and
  `romDraftExtractedConservation_saltedScheme_succProbability_le` accept a commitment scheme
  `CS` typed over unbounded `Nullifier × Context × ℕ`; finite-field commitments reducing `t : ℕ`
  modulo `q` (such as `t ↦ (t : ZMod q)`) collide trivially at `t = 0` vs `t = q` on unbounded `ℕ`
  and are only binding on `t < bound` (for `bound ≤ q`). Because `romDraftBridgeAdversary` enforces
  `t < bound` on every accepted request, `detCommitmentBindingReduction_romDraftBridge_credit_lt`
  and `saltedCommitmentBindingReduction_romDraftBridge_credit_lt` certify that every non-trivial
  collision emitted by the binding reductions satisfies `msg₀.2.2 < bound ∧ msg₁.2.2 < bound`,
  yielding range-bounded `Fin bound` commitment-scheme variants
  (`romDraftExtractedConservation_detScheme_succProbability_le_of_finBound`,
  `romDraftExtractedConservation_saltedScheme_succProbability_le_of_finBound`) and zero-binding-term
  corollaries (`bindingExperiment_detCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn`,
  `bindingExperiment_saltedCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn`).

## Main definitions

* `ROMDraftExtractedAdversary`, `romDraftRequestCost`, `romDraftDirectHashCost`,
  `ROMDraftExtractedCallBounded`: adaptive adversary and query-budget predicates.
* `romDraftExtractedHandler`, `runROMDraftExtractedConservation`,
  `romDraftExtractedConservationExperiment`: lazy classical-ROM draft-issuer game at
  `tag = Prod.mk`.
* `romDraftBridgeAdversary`: simulation reduction to `UOV.HashAndSign.ROMExtractedAdversary`.

## Main results

* `romDraftBridgeAdversary_callBounded`: maps `ROMDraftExtractedCallBounded A q_R q_H` (with
  verification RO bound `vQ`) to `UOV.HashAndSign.ROMExtractedCallBounded ... q_R (q_H + q_R * vQ)`.
* `eval_romDraftExtractedConservationExperiment_eq`: exact law equality between
  `romDraftExtractedConservationExperiment` and `UOV.HashAndSign.romExtractedConservationExperiment`
  on `romDraftBridgeAdversary`.
* `romDraftExtractedConservation_detScheme_succProbability_le`,
  `romDraftExtractedConservation_saltedScheme_succProbability_le`: concrete classical-ROM
  draft-issuer conservation bounds with loss factor `q_H + 2 * q_R + 1` for
  `UOV.HashAndSign.detScheme` and `saltedScheme`.
* `detCommitmentBindingReduction_romDraftBridge_credit_lt`,
  `saltedCommitmentBindingReduction_romDraftBridge_credit_lt`,
  `detCommitmentBindingReductionFin`, `saltedCommitmentBindingReductionFin`,
  `romDraftExtractedConservation_detScheme_succProbability_le_of_finBound`,
  `romDraftExtractedConservation_saltedScheme_succProbability_le_of_finBound`,
  `bindingExperiment_detCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn`,
  `bindingExperiment_saltedCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn`:
  range-bounded (`t < bound`) commitment-binding bridges for finite-field commitments.

## Implementation notes

Both the real lazy-ROM draft handler (`romDraftExtractedHandler`) and the reduction handler
(`romDraftBridgeHandler`) instantiate the shared parametric transition `romDraftStep`. The exact
distribution equivalence (`eval_romDraftExtractedConservationExperiment_eq`) couples the joint
execution (`romDraftJointStep`) to `romDraftExtractedHandler` via
`ProbOracleComp.runWith_map_state_extra_of_redundant`, using
`RandomOracle.mem_support_run_memoize_lookup` for verify-replay idempotence on `.spend` calls and
`runWith_norm`/`pmf_norm` for monadic normalization. Query preservation
(`romDraftBridgeAdversary_callBounded`) unifies request-count and direct-hash bounds through
`draftStepBridgeCost` and `isCostBounded_romDraftBridgeStep`.

## References

* [H. Kosuge and K. Xagawa, *Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle
  Model*, ePrint 2022/1359][KosugeXagawa2022], Theorem 1 (p. 18; classical-ROM `INV + PS` bound)
  and Figure 4 (p. 10; preimage-sampling game `PS`).
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Issuance, Spending, and Parameters (`(V4)`
  range checks and out-of-band issuance/refund policy).
-/

public section

namespace Cslib.Crypto.AnonymousToken.DraftUOVBridge

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.IssuerBridge
open scoped BigOperators ENNReal NNReal

variable {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest
  IssueHint : Type}

/-! ### Adversary model and query-cost predicates -/

/-- Adaptive adversary against the classical-ROM draft-issuer VOLE-ACT conservation game:
receives `pk` and queries `DraftQuery` and the external random oracle `Query → Digest`. -/
abbrev ROMDraftExtractedAdversary
    (Nullifier Context Opening Commitment PK Sig Query Digest IssueHint : Type) :=
  PK → ProbOracleComp
    ((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint => draftReply Sig q) ⊕ₒ
      (fun _ : Query => Digest))
    Context

/-- Cost function counting draft issuance/spend requests (`.issue`, `.spend`) of a
`ROMDraftExtractedAdversary` (`0` for `.agreeIssue` and direct hash queries), defined via
`IssuerBridge.draftVerifyCost`. -/
@[expose] def romDraftRequestCost :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ :=
  Sum.elim IssuerBridge.draftVerifyCost (fun _ => 0)

/-- Cost function counting direct random-oracle queries (`.inr`) of a
`ROMDraftExtractedAdversary`. -/
@[expose] def romDraftDirectHashCost :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Separate draft-request (`q_R`) and direct random-oracle (`q_H`) call budgets for a
`ROMDraftExtractedAdversary`. -/
structure ROMDraftExtractedCallBounded
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    (q_R q_H : ℕ) : Prop where
  /-- Bound `q_R` on `.issue` and `.spend` draft requests (`.agreeIssue` and direct RO calls cost
  `0`). -/
  requestBounded : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) romDraftRequestCost) (A pk) q_R
  /-- Bound `q_H` on direct random-oracle queries. -/
  directHashBounded : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) romDraftDirectHashCost) (A pk) q_H

/-! ### Draft-issuer transition, lazy-ROM game, and bridge adversary -/

section DraftTransition

variable [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
  (com : Nullifier → Context → ℕ → Opening → Commitment)

/-- Admissibility guard checked by the stateful draft-issuer spend endpoint prior to verification
and refund selection. -/
@[expose] def romDraftSpendPreCond (bound : ℕ)
    (req : DraftSpendRequest Nullifier Context Opening Commitment Sig)
    (accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig)) : Bool :=
  req.withinRange bound &&
    decide (com req.newNullifier req.ctx req.newCredit req.newOpening = req.changeCommitment) &&
    decide (req.oldCredit + req.oldRefund = req.newCredit + req.debit) &&
    !Conservation.hasSpentNullifier accepted req.ctx req.nullifier

/-- Parametric stateful transition for one draft-issuer or RO query, instantiated by both
`romDraftExtractedHandler` and `romDraftBridgeHandler`. -/
@[expose] def romDraftStep
    {M : Type → Type} [Monad M]
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (mSample : ∀ {α : Type}, ProbComp α → M α)
    (mVerify : Commitment × ℕ → Sig → M Bool)
    (mSign : Conservation.Request Nullifier Context Opening Commitment Sig → M (Option Sig))
    (mHash : Query → M Digest)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (st : IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    M ((((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
            draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) ×
        IssuerState Nullifier Context Opening Commitment Sig PolicyState) :=
  match q with
  | .inl (.agreeIssue ctx hint) => do
      let (amt?, pst') ← mSample ((policy.agreeIssue ctx hint).run st.policyState)
      pure (agreeIssueTransition ctx amt? pst' st)
  | .inl (.issue req) =>
      match acceptDraftIssue com bound req st with
      | none => pure (none, st)
      | some creq => do
          let sig? ← mSign creq
          match sig? with
          | none => pure (none, st)
          | some sig => pure (commitDraftIssue req.ticket creq sig st)
  | .inl (.spend req) =>
      if romDraftSpendPreCond com bound req st.accepted then do
        let ok ← mVerify
          (Credit.target com Prod.mk ⟨req.nullifier, req.ctx, req.oldCredit, req.oldRefund⟩
            req.oldOpening)
          req.signature
        if ok then do
          let (refund?, pst') ← mSample
            ((policy.chooseRefund req.ctx req.nullifier req.debit
              req.changeCommitment).run st.policyState)
          let st₁ := { st with policyState := pst' }
          match acceptedSpendRefund bound refund? with
          | none => pure (none, st₁)
          | some refund => do
              let creq : Conservation.Request Nullifier Context Opening Commitment Sig :=
                .spend (req.toSpendRequest refund)
              let sig? ← mSign creq
              match sig? with
              | none => pure (none, st₁)
              | some sig => pure (commitDraftSpend refund creq sig st₁)
        else
          pure (none, st)
      else
        pure (none, st)
  | .inr x => mHash x >>= fun d => pure (d, st)

variable (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
  (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
  (bound : ℕ)

section LazyROM

variable [DecidableEq Query] [Fintype Digest] [Nonempty Digest]

/-- Lazy-ROM draft-issuer handler combining `IssuerPolicy` (`agreeIssue`, `chooseRefund`) and `(V4)`
range checks (`< bound`) with a shared `ROMSignature.Scheme` at `tag = Prod.mk`. -/
@[expose] noncomputable def romDraftExtractedHandler (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (st : List (Query × Digest) ×
      IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    PMF ((((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
            draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) ×
        (List (Query × Digest) ×
          IssuerState Nullifier Context Opening Commitment Sig PolicyState)) :=
  ((romDraftStep (M := StateT (List (Query × Digest)) PMF) com policy bound
      (fun p => StateT.lift (ProbComp.eval p))
      (fun tgt sig =>
        OracleComp.interpret (ROMSignature.oracle Digest) (scheme.verify keys.1 tgt sig))
      (fun creq => do
        let coins ← StateT.lift (scheme.signCoins keys.2 (creq.signedMessage Prod.mk))
        let sig ← OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 (creq.signedMessage Prod.mk) coins)
        pure (some sig))
      (fun x => ROMSignature.oracle Digest x) q st.2).run st.1).map
    fun ((reply, ist'), cache') => (reply, (cache', ist'))

/-- Execute `A` in the lazy classical-ROM draft-issuer VOLE-ACT conservation game. -/
@[expose] noncomputable def runROMDraftExtractedConservation
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    PMF (Context × List (Query × Digest) ×
      IssuerState Nullifier Context Opening Commitment Sig PolicyState) := do
  let keys ← scheme.keyGen
  let pst₀ ← ProbComp.eval policy.init
  ProbOracleComp.runWith (romDraftExtractedHandler com scheme policy bound keys) (A keys.1)
    ([], ⟨pst₀, [], [], []⟩)

/-- Classical-ROM draft-issuer VOLE-ACT credit-conservation experiment at `tag = Prod.mk`. -/
@[expose] noncomputable def romDraftExtractedConservationExperiment
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    PMF Bool :=
  (runROMDraftExtractedConservation com scheme policy bound A).map fun (targetCtx, _, ist) =>
    decide (Conservation.issuedAmount ist.accepted targetCtx +
      Conservation.grantedRefund ist.accepted targetCtx <
      Conservation.spentDebit ist.accepted targetCtx)

end LazyROM

private abbrev romDraftBridgeHandler (pk : PK) :
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query) →
      StateT (IssuerState Nullifier Context Opening Commitment Sig PolicyState)
        (ProbOracleComp
          ((fun _ : Conservation.Request Nullifier Context Opening Commitment Sig =>
            Option Sig) ⊕ₒ (fun _ : Query => Digest)))
        (((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
            draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) :=
  romDraftStep com policy bound
    ProbOracleComp.sample
    (fun tgt sig => OracleComp.interpret (fun x => ProbOracleComp.query (Sum.inr x))
      (scheme.verify pk tgt sig))
    (fun creq => ProbOracleComp.query (Sum.inl creq))
    (fun x => ProbOracleComp.query (Sum.inr x))

/-- Explicit reduction from a draft-issuer classical-ROM adversary
`ROMDraftExtractedAdversary` to `UOV.HashAndSign.ROMExtractedAdversary`. Simulates `agreeIssue`,
`chooseRefund`, and `(V4)` range checks locally, pre-evaluates `(V1)` via the shared ROM oracle
before refund selection, and forwards accepted `Conservation.Request` calls to the underlying
`UOV.HashAndSign.romExtractedIssuerHandler`. -/
@[expose] def romDraftBridgeAdversary
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    UOV.HashAndSign.ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query
      Digest := fun pk => do
  let pst₀ ← ProbOracleComp.sample policy.init
  let st₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState := ⟨pst₀, [], [], []⟩
  let (ctx, _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (romDraftStep com policy bound
        ProbOracleComp.sample
        (fun tgt sig => OracleComp.interpret (fun x => ProbOracleComp.query (Sum.inr x))
          (scheme.verify pk tgt sig))
        (fun creq => ProbOracleComp.query (Sum.inl creq))
        (fun x => ProbOracleComp.query (Sum.inr x))))
    (A pk)).run st₀
  return ctx

/-! ### Simulation equivalence and query preservation -/

section SimulationProofs

variable [DecidableEq Query] [Fintype Digest] [Nonempty Digest]

private theorem runWith_romExtracted_verify {α : Type} (keys : PK × SK)
    (prog : OracleComp (fun _ : Query => Digest) α)
    (cache : List (Query × Digest))
    (accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig)) :
    ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
        (OracleComp.interpret (fun x => ProbOracleComp.query (.inr x)) prog) (cache, accepted) =
      ((OracleComp.interpret (ROMSignature.oracle Digest) prog).run cache).map
        fun (res, cache') => (res, (cache', accepted)) := by
  induction prog generalizing cache with
  | pure b => simp [runWith_norm]
  | liftBind x k ih =>
    change ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
        (OracleComp.interpret (fun x => ProbOracleComp.query (.inr x))
          (OracleComp.query x >>= k)) (cache, accepted) =
      ((OracleComp.interpret (ROMSignature.oracle Digest)
          (OracleComp.query x >>= k)).run cache).map fun (res, cache') => (res, (cache', accepted))
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    simp only [UOV.HashAndSign.romExtractedIssuerHandler, pmf_norm, PMF.map]
    refine congrArg (PMF.bind ((ROMSignature.oracle Digest x).run cache)) (funext fun p => ?_)
    rcases p with ⟨d, cache₁⟩
    simpa [StateT.run, PMF.map, Function.comp_def] using ih d cache₁

private noncomputable def romDraftJointStep (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (s : IssuerState Nullifier Context Opening Commitment Sig PolicyState ×
      (List (Query × Digest) ×
        List (Conservation.Request Nullifier Context Opening Commitment Sig))) :
    PMF
      ((((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
          draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) ×
        (IssuerState Nullifier Context Opening Commitment Sig PolicyState ×
          (List (Query × Digest) ×
            List (Conservation.Request Nullifier Context Opening Commitment Sig)))) :=
  (ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
    (romDraftBridgeHandler com scheme policy bound keys.1 q s.1) s.2).map
    fun ((a, b), c) => (a, b, c)

/-- One joint step of the bridge and the UOV issuer tracks the extracted handler's state together
with the UOV issuer's copy of the accepted requests. -/
private theorem romDraftJointStep_map_state (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    (cache : List (Query × Digest))
    (accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig))
    (hinv : accepted = ist.accepted) :
    (romDraftJointStep com scheme policy bound keys q (ist, cache, accepted)).map
        (fun (a, ist', cache', accepted') => (a, (cache', ist'), accepted')) =
      (romDraftExtractedHandler com scheme policy bound keys q (cache, ist)).map
        (fun (a, t) => (a, t, t.2.accepted)) := by
  subst hinv
  rcases q with (⟨ctx, hint⟩ | req | req) | x <;>
    simp only [romDraftJointStep, romDraftBridgeHandler, romDraftExtractedHandler, romDraftStep] <;>
    dsimp only [OracleSpec.sum, draftReply]
  · -- `.agreeIssue`: both sides sample `policy.agreeIssue` and update `pending`.
    simp only [runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
    refine congrArg (PMF.bind _) (funext fun ⟨amt?, pst'⟩ => ?_)
    cases amt? <;> simp [agreeIssueTransition, runWith_norm, pmf_norm]
  · -- `.issue`: if `acceptDraftIssue` succeeds, the UOV issuer re-checks commitment opening `hir`.
    rcases hacc : acceptDraftIssue com bound req ist with _ | creq
    · simp [runWith_norm, pmf_norm]
    obtain ⟨agreed, -, hir, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
    simp only [runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
    simp [UOV.HashAndSign.romExtractedIssuerHandler, hir, commitDraftIssue,
      Conservation.Request.signedMessage, PMF.map]
  · -- `.spend`: pre-verify via shared RO, then replay cached verification inside UOV issuer.
    split_ifs with hpre
    swap
    · simp [runWith_norm, pmf_norm]
    simp only [runWith_norm, pmf_norm, StateT.run_bind]
    rw [runWith_romExtracted_verify]
    simp only [PMF.map, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ok, cache₁⟩ hok => ?_
    cases ok
    · simp [runWith_norm, pmf_norm]
    simp only [↓reduceIte, runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
    refine congrArg (PMF.bind _) (funext fun ⟨refund?, pst'⟩ => ?_)
    rcases refund? with _ | refund
    · simp [acceptedSpendRefund, runWith_norm, pmf_norm]
    dsimp only [acceptedSpendRefund]
    split_ifs with href
    swap
    · simp [runWith_norm, pmf_norm]
    -- Cached RO verification replays deterministically to `(true, cache₁)`.
    obtain ⟨_, _, _, hreplay⟩ := RandomOracle.mem_support_run_memoize_lookup _ _ hok
    have hreplay' :
        (OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.verify keys.1
            (Credit.target com Prod.mk ⟨req.nullifier, req.ctx, req.oldCredit, req.oldRefund⟩
              req.oldOpening)
            req.signature)).run cache₁ = PMF.pure (true, cache₁) :=
      hreplay cache₁ fun _ _ h => h
    simp only [romDraftSpendPreCond, Bool.and_eq_true] at hpre
    simp only [runWith_norm, pmf_norm, UOV.HashAndSign.romExtractedIssuerHandler,
      DraftSpendRequest.toSpendRequest, Conservation.SpendRequest.inputNote]
    simp [hpre, hreplay', Conservation.Request.signedMessage, commitDraftSpend, PMF.map]
  · -- Direct RO query: forwarded identically to `ROMSignature.oracle`.
    simp [runWith_norm, pmf_norm, UOV.HashAndSign.romExtractedIssuerHandler, PMF.map]

end SimulationProofs

private def draftStepBridgeCost (cReq cHash vCost : ℕ) :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ
  | .inl (.agreeIssue _ _) => 0
  | .inl (.issue _) => cReq
  | .inl (.spend _) => vCost + cReq
  | .inr _ => cHash

private theorem isCostBounded_romDraftBridgeStep (pk : PK)
    {cTgt : Conservation.Request Nullifier Context Opening Commitment Sig ⊕ Query → ℕ}
    {cReq cHash vCost : ℕ}
    (hcReq : ∀ creq, cTgt (.inl creq) = cReq)
    (hcHash : ∀ x, cTgt (.inr x) = cHash)
    (hVerify : ∀ m sig, IsCostBounded (Sum.elim (fun _ => 0) cTgt)
      (OracleComp.interpret (fun x => ProbOracleComp.query
        (spec := (fun _ : Conservation.Request Nullifier Context Opening Commitment Sig =>
          Option Sig) ⊕ₒ (fun _ : Query => Digest)) (.inr x))
        (scheme.verify pk m sig)) vCost)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    {Q : ℕ}
    (hA : IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost cReq cHash vCost)) (A pk) Q) :
    IsCostBounded (Sum.elim (fun _ => 0) cTgt)
      (romDraftBridgeAdversary com scheme policy bound A pk)
      Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun pst₀ =>
    (ProbOracleComp.IsCostBounded.run_interpret (fun q st => ?_) hA
      (⟨pst₀, [], [], []⟩ :
        IssuerState Nullifier Context Opening Commitment Sig PolicyState)).bind_pure
  rcases q with (⟨ctx, hint⟩ | req | req) | x <;>
    simp only [StateT.run, romDraftStep, draftStepBridgeCost]
  · -- `.agreeIssue`: policy sampling only (`0` cost).
    refine ProbOracleComp.isCostBounded_sample_bind fun ⟨amt?, _⟩ => ?_
    cases amt? <;> exact .pure _ 0
  · -- `.issue`: at most one forwarded `Conservation.Request` (`cReq`).
    cases acceptDraftIssue com bound req st with
    | none => exact .pure _ cReq
    | some creq =>
      refine ((ProbOracleComp.isCostBounded_query cTgt (.inl creq)).mono
        (hcReq creq).le).bind_zero_right fun sig? => ?_
      cases sig? <;> exact .pure _ 0
  · -- `.spend`: verification (`vCost`) followed by at most one forwarded spend (`cReq`).
    split_ifs
    · refine (hVerify _ req.signature).bind fun ok => ?_
      split_ifs
      · refine ProbOracleComp.isCostBounded_sample_bind fun ⟨refund?, _⟩ => ?_
        cases refund? with
        | none => exact .pure _ cReq
        | some refund =>
          dsimp only [acceptedSpendRefund]
          split_ifs
          · refine ((ProbOracleComp.isCostBounded_query cTgt
              (.inl (Conservation.Request.spend (req.toSpendRequest refund)))).mono
              (hcReq _).le).bind_zero_right fun sig? => ?_
            cases sig? <;> exact .pure _ 0
          · exact .pure _ cReq
      · exact .pure _ cReq
    · exact .pure _ (vCost + cReq)
  · -- Direct RO query (`cHash`).
    exact ((ProbOracleComp.isCostBounded_query cTgt (.inr x)).mono (hcHash x).le).bind_pure

/-- Query preservation for `romDraftBridgeAdversary`: maps `ROMDraftExtractedCallBounded A q_R q_H`
together with verification RO bound `vQ` to `UOV.HashAndSign.ROMExtractedCallBounded ... q_R
(q_H + q_R * vQ)`. -/
theorem romDraftBridgeAdversary_callBounded
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    {q_R q_H vQ : ℕ}
    (hA : ROMDraftExtractedCallBounded A q_R q_H)
    (hver : ∀ pk m sig, (scheme.verify pk m sig).IsQueryBounded vQ) :
    UOV.HashAndSign.ROMExtractedCallBounded
      (romDraftBridgeAdversary com scheme policy bound A) q_R (q_H + q_R * vQ) := by
  intro pk
  refine ⟨?_, ?_⟩
  · -- Draft request budget `q_R`: verification queries cost `0` toward `romRequestCost`.
    have hIn :
        IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost 1 0 0)) (A pk) q_R :=
      (hA.requestBounded pk).of_le fun q => by
        rcases q with k | ((⟨_, _⟩ | _ | _) | _) <;>
          simp [romDraftRequestCost, IssuerBridge.draftVerifyCost, draftStepBridgeCost]
    exact isCostBounded_romDraftBridgeStep com scheme policy bound pk
      (fun _ => rfl) (fun _ => rfl)
      (fun m sig => by
        induction (scheme.verify pk m sig) with
        | pure b => exact OracleComp.IsCostBounded.pure b 0
        | liftBind x k ih =>
          exact OracleComp.IsCostBounded.liftBind_iff.mpr
            ⟨by simp [UOV.HashAndSign.romRequestCost], fun d => ih d⟩)
      A hIn
  · -- Direct hash budget `q_H + q_R * vQ`: each `.spend` adds up to `vQ` RO queries.
    have hscale :
        IsCostBounded (fun x => Sum.elim (fun _ => 0) romDraftRequestCost x * vQ) (A pk)
          (q_R * vQ) :=
      (hA.requestBounded pk).mul_of_le fun _ => le_rfl
    have hIn :
        IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost 0 1 vQ)) (A pk)
          (q_H + q_R * vQ) :=
      ((hA.directHashBounded pk).add hscale).of_le fun q => by
        rcases q with k | ((⟨_, _⟩ | _ | _) | _) <;>
          simp [romDraftDirectHashCost, romDraftRequestCost, IssuerBridge.draftVerifyCost,
            draftStepBridgeCost]
    exact isCostBounded_romDraftBridgeStep com scheme policy bound pk
      (fun _ => rfl) (fun _ => rfl)
      (fun m sig => (hver pk m sig).interpret fun x =>
        ProbOracleComp.isCostBounded_query UOV.HashAndSign.romDirectHashCost (.inr x))
      A hIn

/-- Exact trace coupling between `runROMDraftExtractedConservation` and
`UOV.HashAndSign.runROMExtractedConservation` on `romDraftBridgeAdversary`. -/
private theorem map_runROMDraftExtractedConservation_eq
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    (runROMDraftExtractedConservation com scheme policy bound A).map
        (fun (ctx, _, ist) => (ctx, ist.accepted)) =
      (UOV.HashAndSign.runROMExtractedConservation com scheme
        (romDraftBridgeAdversary com scheme policy bound A)).map
        (fun (ctx, _, accepted) => (ctx, accepted)) := by
  simp only [runROMDraftExtractedConservation, UOV.HashAndSign.runROMExtractedConservation,
    romDraftBridgeAdversary, pmf_norm, PMF.map_bind]
  refine congrArg (PMF.bind scheme.keyGen) (funext fun keys => ?_)
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind (ProbComp.eval policy.init)) (funext fun pst₀ => ?_)
  let ist₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState :=
    ⟨pst₀, [], [], []⟩
  let joint := ProbOracleComp.runWith
    (romDraftJointStep com scheme policy bound keys) (A keys.1) (ist₀, ([], []))
  have hlhs :
      (ProbOracleComp.runWith (romDraftExtractedHandler com scheme policy bound keys)
          (A keys.1) ([], ist₀)).map (fun (ctx, _, ist) => (ctx, ist.accepted)) =
        joint.map fun (ctx, _, _, accepted) => (ctx, accepted) := by
    have h := congrArg (PMF.map fun (ctx, _, accepted) => (ctx, accepted))
      (ProbOracleComp.runWith_map_state_extra_of_redundant
        (romDraftJointStep com scheme policy bound keys)
        (romDraftExtractedHandler com scheme policy bound keys)
        (fun (ist, cache, _) => (cache, ist))
        (fun (_, _, accepted) => accepted)
        (fun t => t.2.accepted)
        (fun q ⟨ist, cache, accepted⟩ =>
          romDraftJointStep_map_state com scheme policy bound keys q ist cache accepted)
        (A keys.1) (ist₀, ([], [])) rfl)
    rw [PMF.map_comp, PMF.map_comp] at h
    exact h.symm
  have hrhs :
      ((ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
          (do
            let (ctx, _) ← (OracleComp.interpret
              (OracleComp.sumHandler
                (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (romDraftBridgeHandler com scheme policy bound keys.1))
              (A keys.1)).run ist₀
            pure ctx) ([], [])).map fun (ctx, _, accepted) => (ctx, accepted)) =
        joint.map fun (ctx, _, _, accepted) => (ctx, accepted) := by
    rw [ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_run_interpret
        (romDraftBridgeHandler com scheme policy bound keys.1)
        (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
        (A keys.1) ist₀ ([], [])]
    change (((ProbOracleComp.runWith (romDraftJointStep com scheme policy bound keys)
        (A keys.1) (ist₀, ([], []))).map fun (a, b, c) => ((a, b), c)).bind fun ((ctx, _), s) =>
        ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
          (pure ctx) s).map (fun (ctx, _, accepted) => (ctx, accepted)) = _
    simp only [runWith_norm, pmf_norm, PMF.map]
    rfl
  dsimp only [Function.comp_def]
  rw [hlhs, hrhs]

/-- Exact experiment equivalence between `romDraftExtractedConservationExperiment` and
`UOV.HashAndSign.romExtractedConservationExperiment` applied to `romDraftBridgeAdversary`:
relies on `ProbOracleComp.runWith_map_state_extra_of_redundant` and `ROMSignature.oracle`
verify-replay idempotence. -/
theorem eval_romDraftExtractedConservationExperiment_eq
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    romDraftExtractedConservationExperiment com scheme policy bound A =
      UOV.HashAndSign.romExtractedConservationExperiment com scheme
        (romDraftBridgeAdversary com scheme policy bound A) := by
  have h1 := congrArg (PMF.map fun (targetCtx, accepted) =>
    decide (Conservation.issuedAmount accepted targetCtx +
      Conservation.grantedRefund accepted targetCtx <
      Conservation.spentDebit accepted targetCtx))
    (map_runROMDraftExtractedConservation_eq com scheme policy bound A)
  simpa only [romDraftExtractedConservationExperiment,
    UOV.HashAndSign.romExtractedConservationExperiment, PMF.map_comp, Function.comp_def] using h1

private def RequestCreditLt (bound : ℕ) :
    Conservation.Request Nullifier Context Opening Commitment Sig → Prop
  | .issue ir => ir.amount < bound
  | .spend sr => sr.oldCredit < bound ∧ sr.newCredit < bound

private theorem romDraftSpendStep_credit_lt
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (keys : PK × SK)
    (req : DraftSpendRequest Nullifier Context Opening Commitment Sig)
    (cache : List (Query × Digest))
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    (hinv : ∀ r ∈ ist.accepted, RequestCreditLt bound r)
    {reply ist' cache'}
    (hstep : ((reply, ist'), cache') ∈
      ((romDraftStep (M := StateT (List (Query × Digest)) PMF) com policy bound
        (fun p => StateT.lift (ProbComp.eval p))
        (fun tgt sig =>
          OracleComp.interpret (ROMSignature.oracle Digest) (scheme.verify keys.1 tgt sig))
        (fun creq => do
          let coins ← StateT.lift (scheme.signCoins keys.2 (creq.signedMessage Prod.mk))
          let sig ← OracleComp.interpret (ROMSignature.oracle Digest)
            (scheme.sign keys.2 (creq.signedMessage Prod.mk) coins)
          pure (some sig))
        (fun x => ROMSignature.oracle Digest x) (.inl (.spend req)) ist).run cache).support) :
    ∀ r ∈ ist'.accepted, RequestCreditLt bound r := by
  by_cases hpre : romDraftSpendPreCond com bound req ist.accepted = true
  · supp_cases hstep [romDraftStep, hpre, ↓reduceIte, StateT.run_bind] with ⟨⟨ok, c₁⟩, _, ht⟩
    cases ok
    · supp_cases ht [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, PMF.monad_pure_eq_pure]
      exact hinv
    · supp_cases ht [↓reduceIte, StateT.run_bind, StateT.run_lift] with ⟨⟨⟨ref?, _⟩, _⟩, _, ht2⟩
      rcases href : acceptedSpendRefund bound ref? with _ | refund
      · supp_cases ht2 [href, StateT.run_pure, PMF.monad_pure_eq_pure]
        exact hinv
      · supp_cases ht2 [href, StateT.run_bind, StateT.run_lift, StateT.run_pure,
          PMF.monad_pure_eq_pure] with ⟨⟨sig?, _⟩, _, ht3⟩
        cases sig?
        · supp_cases ht3 [StateT.run_pure, PMF.monad_pure_eq_pure]
          exact hinv
        · supp_cases ht3 [commitDraftSpend, StateT.run, Pure.pure, StateT.pure]
          simp only [romDraftSpendPreCond, DraftSpendRequest.withinRange, Bool.and_eq_true,
            decide_eq_true_eq] at hpre
          exact fun r hr => (List.mem_append.mp hr).elim (hinv r) fun h =>
            List.mem_singleton.mp h ▸ ⟨hpre.1.1.1.2.1, hpre.1.1.1.2.2.2⟩
  · supp_cases hstep [romDraftStep, hpre, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
      PMF.monad_pure_eq_pure]
    exact hinv

private theorem romDraftExtractedHandler_credit_lt
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (st : List (Query × Digest) ×
      IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    (hinv : ∀ r ∈ st.2.accepted, RequestCreditLt bound r)
    {a st'}
    (hstep : (a, st') ∈ (romDraftExtractedHandler com scheme policy bound keys q st).support) :
    ∀ r ∈ st'.2.accepted, RequestCreditLt bound r := by
  rcases st with ⟨cache, ist⟩
  supp_cases hstep [romDraftExtractedHandler] with ⟨⟨⟨reply, ist'⟩, cache'⟩, hstep, rfl, rfl⟩
  rcases q with (⟨ctx, hint⟩ | req | req) | x
  · supp_cases hstep [romDraftStep, StateT.run_bind, StateT.run_lift] with ⟨⟨⟨a?, p'⟩, _⟩, _, ht⟩
    simp only [StateT.run, Pure.pure, StateT.pure, PMF.mem_support_pure_iff] at ht
    rw [show ist' = (agreeIssueTransition ctx a? p' ist).2 from congrArg (·.1.2) ht]
    cases a? <;> exact hinv
  · rcases hacc : acceptDraftIssue com bound req ist with _ | creq
    · supp_cases hstep [romDraftStep, hacc, StateT.run_pure, PMF.monad_pure_eq_pure]
      exact hinv
    · supp_cases hstep [romDraftStep, hacc, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        PMF.monad_pure_eq_pure] with ⟨⟨sig?, _⟩, _, ht⟩
      cases sig?
      · supp_cases ht [StateT.run_pure, PMF.monad_pure_eq_pure]
        exact hinv
      · supp_cases ht [commitDraftIssue, StateT.run, Pure.pure, StateT.pure]
        rcases hpend : ist.pending[req.ticket]? with _ | agreed
        · simp [acceptDraftIssue, hpend] at hacc
        · simp only [acceptDraftIssue, hpend] at hacc
          split_ifs at hacc with hcond
          obtain rfl := Option.some.inj hacc
          exact fun r hr => (List.mem_append.mp hr).elim (hinv r) fun h =>
            List.mem_singleton.mp h ▸ hcond.2.2.1
  · exact romDraftSpendStep_credit_lt com scheme policy bound keys req cache ist hinv hstep
  · supp_cases hstep [romDraftStep, StateT.run_bind, StateT.run_pure, PMF.monad_pure_eq_pure]
    exact hinv

private theorem runROMExtractedConservation_romDraftBridge_credit_lt
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    {ctx cache accepted}
    (hsupp : (ctx, cache, accepted) ∈
      (UOV.HashAndSign.runROMExtractedConservation com scheme
        (romDraftBridgeAdversary com scheme policy bound A)).support) :
    ∀ r ∈ accepted, RequestCreditLt bound r := by
  have hmem : (ctx, accepted) ∈ ((runROMDraftExtractedConservation com scheme policy bound A).map
      fun (ctx, _, ist) => (ctx, ist.accepted)).support := by
    rw [map_runROMDraftExtractedConservation_eq]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨(ctx, cache, accepted), hsupp, by simp⟩
  supp_cases hmem with ⟨⟨ctx', cache', ist'⟩, hrun, _, rfl⟩
  supp_cases hrun [runROMDraftExtractedConservation, PMF.monad_bind_eq_bind] with
    ⟨keys, _, pst₀, _, hsteps⟩
  exact ProbOracleComp.runWith_invariant (romDraftExtractedHandler com scheme policy bound keys)
    (fun st => ∀ r ∈ st.2.accepted, RequestCreditLt bound r)
    (fun q st hinv _ _ => romDraftExtractedHandler_credit_lt com scheme policy bound keys q st hinv)
    (A keys.1) ([], ⟨pst₀, [], [], []⟩) (by simp) ctx' (cache', ist') hsteps

private theorem romFindBindingCollision_credit_lt
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    {accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig)}
    (hacc : ∀ r ∈ accepted, RequestCreditLt bound r) :
    let col := UOV.HashAndSign.romFindBindingCollision com accepted
    col.msg₀ ≠ col.msg₁ → col.msg₀.2.2 < bound ∧ col.msg₁.2.2 < bound := by
  intro col hne
  dsimp only [col, UOV.HashAndSign.romFindBindingCollision] at hne ⊢
  rcases hforg : Conservation.findNoteForgery accepted with _ | tok
  · simp [hforg, Conservation.noteBindingCollisionOrTrivial] at hne
  · simp only [hforg, Option.bind_some] at hne ⊢
    rcases hfind : accepted.find? _ with _ | r
    · simp [hfind, Conservation.noteBindingCollisionOrTrivial] at hne
    · obtain ⟨s, hs, rfl, _⟩ := Conservation.findNoteForgery_eq_some hforg
      have h0 : s.oldCredit < bound := (hacc (.spend s) (Conservation.mem_reqs_of_mem_spends hs)).1
      have h1 : r.outputPayload.message.credit < bound := by
        have hr := hacc r (List.mem_of_find?_eq_some hfind)
        cases r with | issue _ => exact hr | spend _ => exact hr.2
      simpa [hfind, Conservation.noteBindingCollisionOrTrivial, Conservation.noteBindingCollision,
        Conservation.SpendRequest.inputPayload, Conservation.SpendRequest.inputNote] using ⟨h0, h1⟩

private theorem mem_support_imp_of_map_eq {α : Type} (μ : PMF α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) (heq : (μ.map p) true = (μ.map q) true)
    {x : α} (hx : x ∈ μ.support) (hq : q x = true) : p x = true := by
  classical
  by_contra hnp
  have hsplit (f : α → Bool) : (μ.map f) true = (if f x = true then μ x else 0) +
      ∑' a, if a = x then 0 else if f a = true then μ a else 0 := by
    rw [PMF.map_apply, tsum_eq_add_tsum_ite x]
    exact congrArg₂ (· + ·) (by cases f x <;> simp)
      (tsum_congr fun a => by by_cases ha : a = x <;> cases f a <;> simp [ha])
  simp only [hsplit p, hsplit q, eq_false hnp, hq, ↓reduceIte, zero_add] at heq
  have hle : (∑' a, if a = x then 0 else if p a = true then μ a else 0) ≤
      ∑' a, if a = x then 0 else if q a = true then μ a else 0 :=
    tsum_le_tsum fun a => by
      split_ifs <;> first | rfl | exact bot_le | exact absurd (hpq a ‹_›) ‹_›
  have hfin : (∑' a, if a = x then 0 else if q a = true then μ a else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (PMF.apply_ne_top (μ.map q) true)
      ((le_add_left le_rfl).trans_eq (by simpa only [hq, ↓reduceIte] using (hsplit q).symm))
  exact hx (le_antisymm ((ENNReal.add_le_add_iff_right hfin).mp
    ((heq ▸ hle).trans_eq (zero_add _).symm)) bot_le)

end DraftTransition

/-! ### UOV hash-and-sign specializations (`detScheme` and `saltedScheme`) -/

section UOVSpecializations

variable {K Target Preimage : Type}
  [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
  [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
  [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
  (com : Nullifier → Context → ℕ → Opening → Commitment)
  (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
  (hCS : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
  (sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage)
  (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
  (bound : ℕ)
include hCS

/-- Draft-issuer classical-ROM VOLE-ACT credit conservation for deterministic unsalted
hash-and-sign `UOV.HashAndSign.detScheme sys` over `IssuerPolicy`, `(V4)` range checks `bound`,
and commitment scheme `CS` matching `com` (original to this library): combines
`eval_romDraftExtractedConservationExperiment_eq` and `romDraftBridgeAdversary_callBounded`
(`vQ = 1`) with
`UOV.HashAndSign.romExtractedConservationExperiment_detScheme_succProbability_le`. Here the
target/PS₁ loss factor `q_H + q_R + q_R + 1` is one more than the direct-hash budget of
`UOV.HashAndSign.romTargetForger` run on `romDraftBridgeAdversary`: `q_H` for the adversary's own RO
queries; `q_R` for the bridge's verification of each `.spend` before refund selection
(`romDraftBridgeAdversary_callBounded`, `vQ = 1`); a second `q_R` for the target issuer's
verification of the forwarded spend (`UOV.HashAndSign.romTargetForger_callBounded`), which repeats
the bridge's queries against the cache but is still counted by the call bound; and `1` for the final
verification of the forgery. Signing requests are counted by `q_R` in the `PS` and collision terms,
not in this factor; no runtime certificate is claimed for `romDraftBridgeAdversary` (#7068). -/
theorem romDraftExtractedConservation_detScheme_succProbability_le
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target IssueHint)
    {q_R q_H : ℕ} (hA : ROMDraftExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com
          (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A) ≤
      (q_H + q_R + q_R + 1 : ℝ≥0) *
        ((Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (UOV.HashAndSign.detInverter sys (q_H + q_R + q_R)
              (UOV.HashAndSign.romTargetForger com
                (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  policy bound A)))).succProbability +
          (UOV.HashAndSign.psExperimentReal sys
              (UOV.HashAndSign.detPSOneDistinguisher sys (q_H + q_R + q_R)
                (UOV.HashAndSign.romTargetForger com
                  (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  (romDraftBridgeAdversary com
                    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A)))
              ).advantage
            (UOV.HashAndSign.psExperimentSim sys
              (UOV.HashAndSign.detPSOneDistinguisher sys (q_H + q_R + q_R)
                (UOV.HashAndSign.romTargetForger com
                  (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  (romDraftBridgeAdversary com
                    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A))))) +
      (UOV.HashAndSign.psExperimentReal sys
          (UOV.HashAndSign.detPSDistinguisher sys
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
              (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                policy bound A)))).advantage
        (UOV.HashAndSign.psExperimentSim sys
          (UOV.HashAndSign.detPSDistinguisher sys
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
              (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                policy bound A)))) +
      ((q_R + (q_H + q_R + q_R)).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ +
      (CS.bindingExperiment
        (UOV.HashAndSign.detCommitmentBindingReduction com sys
          (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
            policy bound A))).succProbability := by
  rw [eval_romDraftExtractedConservationExperiment_eq]
  have hcb := romDraftBridgeAdversary_callBounded com
    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A hA
    (UOV.HashAndSign.detScheme_verify_isQueryBounded sys)
  simpa only [mul_one, Nat.cast_add, add_assoc] using
    UOV.HashAndSign.romExtractedConservationExperiment_detScheme_succProbability_le com CS hCS sys
      (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
        policy bound A)
      hcb

/-- Draft-issuer classical-ROM VOLE-ACT credit conservation for salted hash-and-sign
`UOV.HashAndSign.saltedScheme sys Salt` over `IssuerPolicy`, `(V4)` range checks `bound`, and
commitment scheme `CS` matching `com` (original to this library): combines
`eval_romDraftExtractedConservationExperiment_eq` and `romDraftBridgeAdversary_callBounded`
(`vQ = 1`) with
`UOV.HashAndSign.romExtractedConservationExperiment_saltedScheme_succProbability_le`. Here the
target loss factor `q_H + q_R + q_R + 1` is one more than the direct-hash budget of
`UOV.HashAndSign.romTargetForger` run on `romDraftBridgeAdversary`: `q_H` for the adversary's own RO
queries; `q_R` for the bridge's verification of each `.spend` before refund selection
(`romDraftBridgeAdversary_callBounded`, `vQ = 1`); a second `q_R` for the target issuer's
verification of the forwarded spend (`UOV.HashAndSign.romTargetForger_callBounded`), which repeats
the bridge's queries against the cache but is still counted by the call bound; and `1` for the final
verification of the forgery. Signing requests are counted by `q_R` in the `PS` and collision terms,
not in this factor; no runtime certificate is claimed for `romDraftBridgeAdversary` (#7068). -/
theorem romDraftExtractedConservation_saltedScheme_succProbability_le {Salt : Type}
    [DecidableEq Salt] [Fintype Salt] [Inhabited Salt]
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target IssueHint)
    {q_R q_H : ℕ} (hA : ROMDraftExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com
          (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound A) ≤
      (q_H + q_R + q_R + 1 : ℝ≥0) *
        (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (UOV.HashAndSign.saltedInverter sys Salt (q_H + q_R + q_R)
              (UOV.HashAndSign.romTargetForger com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
                (romDraftBridgeAdversary com
                  (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                  A)))).succProbability +
      (UOV.HashAndSign.psExperimentReal sys
          (UOV.HashAndSign.saltedPSDistinguisher sys Salt
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
              (romDraftBridgeAdversary com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                A)))).advantage
        (UOV.HashAndSign.psExperimentSim sys
          (UOV.HashAndSign.saltedPSDistinguisher sys Salt
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
              (romDraftBridgeAdversary com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                A)))) +
      ((q_R * (q_H + q_R + q_R) + q_R.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ +
      (CS.bindingExperiment
        (UOV.HashAndSign.saltedCommitmentBindingReduction com sys
          (romDraftBridgeAdversary com
            (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
            A))).succProbability := by
  rw [eval_romDraftExtractedConservationExperiment_eq]
  have hcb := romDraftBridgeAdversary_callBounded com
    (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound A hA
    (UOV.HashAndSign.saltedScheme_verify_isQueryBounded (Salt := Salt) sys)
  simpa only [mul_one, Nat.cast_add, add_assoc] using
    UOV.HashAndSign.romExtractedConservationExperiment_saltedScheme_succProbability_le com CS hCS
      sys (romDraftBridgeAdversary com
        (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound A)
      hcb

end UOVSpecializations

/-! ### Range-bounded (`t < bound`) commitment-binding bridges -/

section RangeBoundedBinding

variable {K Target Preimage : Type}
  [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
  [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
  [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
  (com : Nullifier → Context → ℕ → Opening → Commitment)
  (sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage)
  (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
  (bound : ℕ)

private def trivialAnyCS :
    Crypto.Commitment.Scheme Unit (Nullifier × Context × ℕ) Commitment Opening where
  keyGen := pure ()
  commit _ _ := pure (default, default)
  verify _ _ _ _ := true
  nontrivial_msg := ⟨(default, default, 0), (default, default, 1), fun h => by simp at h⟩

private def trivialBoundCS (bound : ℕ) :
    Crypto.Commitment.Scheme Unit (Nullifier × Context × ℕ) Commitment Opening where
  keyGen := pure ()
  commit _ _ := pure (default, default)
  verify _ m _ _ := decide (m.2.2 < bound)
  nontrivial_msg := ⟨(default, default, 0), (default, default, 1), fun h => by simp at h⟩

private theorem bindingReduction_romDraftBridge_credit_lt
    {Sig Query Digest : Type} [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    (red : Unit → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening))
    (hEq : ∀ (CS : Crypto.Commitment.Scheme Unit (Nullifier × Context × ℕ) Commitment Opening),
      UOV.HashAndSign.romBindingExperiment com CS scheme
        (romDraftBridgeAdversary com scheme policy bound A) =
        ProbComp.eval (CS.bindingExperiment red))
    {col} (hcol : col ∈ (ProbComp.eval (red ())).support) (hne : col.msg₀ ≠ col.msg₁) :
    col.msg₀.2.2 < bound ∧ col.msg₁.2.2 < bound := by
  let csA := trivialAnyCS (Nullifier := Nullifier) (Context := Context)
    (Commitment := Commitment) (Opening := Opening)
  let csB := trivialBoundCS (Nullifier := Nullifier) (Context := Context)
    (Commitment := Commitment) (Opening := Opening) bound
  have hrom :
      UOV.HashAndSign.romBindingExperiment com csB scheme
          (romDraftBridgeAdversary com scheme policy bound A) =
        UOV.HashAndSign.romBindingExperiment com csA scheme
          (romDraftBridgeAdversary com scheme policy bound A) := by
    simp only [UOV.HashAndSign.romBindingExperiment, csA, csB, trivialAnyCS, trivialBoundCS,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨ctx, cache, accepted⟩ hsupp => ?_
    have hlt := romFindBindingCollision_credit_lt com bound
      (runROMExtractedConservation_romDraftBridge_credit_lt com scheme policy bound A hsupp)
    dsimp only [Crypto.Commitment.Scheme.isBindingCollision]
    by_cases h : (UOV.HashAndSign.romFindBindingCollision com accepted).msg₀ =
        (UOV.HashAndSign.romFindBindingCollision com accepted).msg₁
    · simp [h]
    · obtain ⟨h0, h1⟩ := hlt h
      simp [h, h0, h1]
  have hbind : ProbComp.eval (csB.bindingExperiment red) true =
      ProbComp.eval (csA.bindingExperiment red) true := by
    rw [← hEq csB, ← hEq csA, hrom]
  simp only [Crypto.Commitment.Scheme.bindingExperiment, csA, csB, trivialAnyCS, trivialBoundCS,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    Crypto.Commitment.Scheme.isBindingCollision, Bool.and_true] at hbind
  change ((ProbComp.eval (red ())).map
      (fun c => decide (c.msg₀ ≠ c.msg₁) && decide (c.msg₀.2.2 < bound) &&
        decide (c.msg₁.2.2 < bound))) true =
    ((ProbComp.eval (red ())).map (fun c => decide (c.msg₀ ≠ c.msg₁))) true at hbind
  have hok := mem_support_imp_of_map_eq (ProbComp.eval (red ()))
    (fun c => decide (c.msg₀ ≠ c.msg₁) && decide (c.msg₀.2.2 < bound) &&
      decide (c.msg₁.2.2 < bound))
    (fun c => decide (c.msg₀ ≠ c.msg₁))
    (fun c hc => by
      simp only [Bool.and_eq_true] at hc
      exact hc.1.1)
    hbind hcol (decide_eq_true hne)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.2, hok.2⟩

/-- Every non-trivial collision (`msg₀ ≠ msg₁`) in the support of `detCommitmentBindingReduction`
applied to `romDraftBridgeAdversary ... bound A` has both credit coordinates strictly below `bound`.
-/
theorem detCommitmentBindingReduction_romDraftBridge_credit_lt
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target IssueHint)
    (k : K) {col}
    (hcol : col ∈ (ProbComp.eval
      (UOV.HashAndSign.detCommitmentBindingReduction com sys
        (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
          policy bound A) k)).support)
    (hne : col.msg₀ ≠ col.msg₁) :
    (let (_, _, c₀) := col.msg₀; c₀ < bound) ∧ (let (_, _, c₁) := col.msg₁; c₁ < bound) :=
  bindingReduction_romDraftBridge_credit_lt com policy bound
    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) A
    (UOV.HashAndSign.detCommitmentBindingReduction com sys
      (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
        policy bound A))
    (fun CS => UOV.HashAndSign.romBindingExperiment_detScheme_eq com CS sys _)
    hcol hne

/-- Every non-trivial collision (`msg₀ ≠ msg₁`) in the support of `saltedCommitmentBindingReduction`
applied to `romDraftBridgeAdversary ... bound A` has both credit coordinates strictly below `bound`.
-/
theorem saltedCommitmentBindingReduction_romDraftBridge_credit_lt {Salt : Type}
    [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target IssueHint)
    (k : K) {col}
    (hcol : col ∈ (ProbComp.eval
      (UOV.HashAndSign.saltedCommitmentBindingReduction (Salt := Salt) com sys
        (romDraftBridgeAdversary com (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
          policy bound A) k)).support)
    (hne : col.msg₀ ≠ col.msg₁) :
    (let (_, _, c₀) := col.msg₀; c₀ < bound) ∧ (let (_, _, c₁) := col.msg₁; c₁ < bound) :=
  bindingReduction_romDraftBridge_credit_lt com policy bound
    (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) A
    (UOV.HashAndSign.saltedCommitmentBindingReduction (Salt := Salt) com sys
      (romDraftBridgeAdversary com (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
        policy bound A))
    (fun CS => UOV.HashAndSign.romBindingExperiment_saltedScheme_eq (Salt := Salt) com CS sys _)
    hcol hne

/-- Clamp an unbounded-`ℕ` binding collision into `Nullifier × Context × Fin bound` when both
credit coordinates lie below `bound`, falling back to a trivial non-collision otherwise. -/
@[expose] def clampBindingCollisionFin {bound : ℕ} (hbound : 0 < bound)
    (col : Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening) :
    Crypto.Commitment.BindingCollision (Nullifier × Context × Fin bound) Commitment Opening :=
  let (nf₀, ctx₀, c₀) := col.msg₀
  let (nf₁, ctx₁, c₁) := col.msg₁
  if h : c₀ < bound ∧ c₁ < bound then
    { commitment := col.commitment
      msg₀ := (nf₀, ctx₀, ⟨c₀, h.1⟩)
      opening₀ := col.opening₀
      msg₁ := (nf₁, ctx₁, ⟨c₁, h.2⟩)
      opening₁ := col.opening₁ }
  else
    { commitment := col.commitment
      msg₀ := (nf₀, ctx₀, ⟨0, hbound⟩)
      opening₀ := col.opening₀
      msg₁ := (nf₀, ctx₀, ⟨0, hbound⟩)
      opening₁ := col.opening₀ }

/-- Range-bounded `Fin bound` commitment-binding reduction for deterministic unsalted
`UOV.HashAndSign.detScheme sys`. -/
@[expose] noncomputable def detCommitmentBindingReductionFin {bound : ℕ} (hbound : 0 < bound)
    (A : UOV.HashAndSign.ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Option Preimage) (Commitment × ℕ) Target) :
    K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × Fin bound) Commitment Opening) :=
  fun k => clampBindingCollisionFin hbound <$>
    UOV.HashAndSign.detCommitmentBindingReduction com sys A k

/-- Range-bounded `Fin bound` commitment-binding reduction for salted
`UOV.HashAndSign.saltedScheme sys Salt`. -/
@[expose] noncomputable def saltedCommitmentBindingReductionFin {Salt : Type}
    [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] {bound : ℕ} (hbound : 0 < bound)
    (A : UOV.HashAndSign.ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target) :
    K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × Fin bound) Commitment Opening) :=
  fun k => clampBindingCollisionFin hbound <$>
    UOV.HashAndSign.saltedCommitmentBindingReduction (Salt := Salt) com sys A k

private def liftedNatCS {bound : ℕ}
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × Fin bound) Commitment Opening) :
    Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening where
  keyGen := CS.keyGen
  commit _ _ := pure (default, default)
  verify _ m c o := decide (com m.1 m.2.1 m.2.2 o = c)
  nontrivial_msg := ⟨(default, default, 0), (default, default, 1), fun h => by simp at h⟩

private theorem succProbability_bindingExperiment_clampFin_eq {bound : ℕ} (hbound : 0 < bound)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × Fin bound) Commitment Opening)
    (hCS : ∀ k nf ctx (t : Fin bound) c o,
      CS.verify k (nf, ctx, t) c o = decide (com nf ctx t.val o = c))
    (red : K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening))
    (hsupp : ∀ k col, col ∈ (ProbComp.eval (red k)).support →
      col.msg₀ ≠ col.msg₁ → col.msg₀.2.2 < bound ∧ col.msg₁.2.2 < bound) :
    ((liftedNatCS com CS).bindingExperiment red).succProbability =
      (CS.bindingExperiment
        (fun k => clampBindingCollisionFin hbound <$> red k)).succProbability := by
  have heval : ProbComp.eval ((liftedNatCS com CS).bindingExperiment red) =
      ProbComp.eval
        (CS.bindingExperiment (fun k => clampBindingCollisionFin hbound <$> red k)) := by
    simp only [Crypto.Commitment.Scheme.bindingExperiment, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.bind_map, liftedNatCS]
    refine PMF.bind_congr_on_support _ _ _ fun k _ =>
      PMF.bind_congr_on_support _ _ _ fun col hcol => congrArg PMF.pure ?_
    by_cases hne : col.msg₀ = col.msg₁
    · simp only [Crypto.Commitment.Scheme.isBindingCollision, hne, ne_eq, not_true_eq_false,
        decide_false, Bool.false_and, clampBindingCollisionFin]
      split_ifs <;> simp
    · obtain ⟨h0, h1⟩ := hsupp k col hcol hne
      have hfinNe :
          (col.msg₀.1, col.msg₀.2.1, (⟨col.msg₀.2.2, h0⟩ : Fin bound)) ≠
            (col.msg₁.1, col.msg₁.2.1, (⟨col.msg₁.2.2, h1⟩ : Fin bound)) := by
        intro h
        rcases Prod.mk.inj h with ⟨h1', h2'⟩
        rcases Prod.mk.inj h2' with ⟨h2'', h3''⟩
        exact hne (Prod.ext h1' (Prod.ext h2'' (congrArg Fin.val h3'')))
      simp only [Crypto.Commitment.Scheme.isBindingCollision, clampBindingCollisionFin, h0, h1,
        and_self, ↓reduceDIte, hCS, hne, hfinNe, ne_eq, not_false_eq_true, decide_true,
        Bool.true_and]
  exact congrArg (fun p => (p true).toNNReal) heval

/-- Range-bounded `Fin bound` commitment-scheme variant of
`romDraftExtractedConservation_detScheme_succProbability_le`: requires `CS.verify` to match `com`
only for `t : Fin bound` (supporting finite-field commitments such as `t ↦ (t : ZMod q)` for
`bound ≤ q`). -/
theorem romDraftExtractedConservation_detScheme_succProbability_le_of_finBound
    (hbound : 0 < bound)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × Fin bound) Commitment Opening)
    (hCS : ∀ k nf ctx (t : Fin bound) c o,
      CS.verify k (nf, ctx, t) c o = decide (com nf ctx t.val o = c))
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target IssueHint)
    {q_R q_H : ℕ} (hA : ROMDraftExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com
          (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A) ≤
      (q_H + q_R + q_R + 1 : ℝ≥0) *
        ((Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (UOV.HashAndSign.detInverter sys (q_H + q_R + q_R)
              (UOV.HashAndSign.romTargetForger com
                (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  policy bound A)))).succProbability +
          (UOV.HashAndSign.psExperimentReal sys
              (UOV.HashAndSign.detPSOneDistinguisher sys (q_H + q_R + q_R)
                (UOV.HashAndSign.romTargetForger com
                  (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  (romDraftBridgeAdversary com
                    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A)))
              ).advantage
            (UOV.HashAndSign.psExperimentSim sys
              (UOV.HashAndSign.detPSOneDistinguisher sys (q_H + q_R + q_R)
                (UOV.HashAndSign.romTargetForger com
                  (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  (romDraftBridgeAdversary com
                    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A))))) +
      (UOV.HashAndSign.psExperimentReal sys
          (UOV.HashAndSign.detPSDistinguisher sys
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
              (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                policy bound A)))).advantage
        (UOV.HashAndSign.psExperimentSim sys
          (UOV.HashAndSign.detPSDistinguisher sys
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
              (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                policy bound A)))) +
      ((q_R + (q_H + q_R + q_R)).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ +
      (CS.bindingExperiment
        (detCommitmentBindingReductionFin com sys hbound
          (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
            policy bound A))).succProbability := by
  unfold detCommitmentBindingReductionFin
  rw [← succProbability_bindingExperiment_clampFin_eq com hbound CS hCS _
    fun k _ hcol hne => detCommitmentBindingReduction_romDraftBridge_credit_lt com sys policy
      bound A k hcol hne]
  exact romDraftExtractedConservation_detScheme_succProbability_le com (liftedNatCS com CS)
    (fun _ _ _ _ _ _ => rfl) sys policy bound A hA

/-- Range-bounded `Fin bound` commitment-scheme variant of
`romDraftExtractedConservation_saltedScheme_succProbability_le`: requires `CS.verify` to match
`com` only for `t : Fin bound`. -/
theorem romDraftExtractedConservation_saltedScheme_succProbability_le_of_finBound {Salt : Type}
    [DecidableEq Salt] [Fintype Salt] [Inhabited Salt]
    (hbound : 0 < bound)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × Fin bound) Commitment Opening)
    (hCS : ∀ k nf ctx (t : Fin bound) c o,
      CS.verify k (nf, ctx, t) c o = decide (com nf ctx t.val o = c))
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target IssueHint)
    {q_R q_H : ℕ} (hA : ROMDraftExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com
          (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound A) ≤
      (q_H + q_R + q_R + 1 : ℝ≥0) *
        (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (UOV.HashAndSign.saltedInverter sys Salt (q_H + q_R + q_R)
              (UOV.HashAndSign.romTargetForger com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
                (romDraftBridgeAdversary com
                  (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                  A)))).succProbability +
      (UOV.HashAndSign.psExperimentReal sys
          (UOV.HashAndSign.saltedPSDistinguisher sys Salt
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
              (romDraftBridgeAdversary com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                A)))).advantage
        (UOV.HashAndSign.psExperimentSim sys
          (UOV.HashAndSign.saltedPSDistinguisher sys Salt
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
              (romDraftBridgeAdversary com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                A)))) +
      ((q_R * (q_H + q_R + q_R) + q_R.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ +
      (CS.bindingExperiment
        (saltedCommitmentBindingReductionFin (Salt := Salt) com sys hbound
          (romDraftBridgeAdversary com
            (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
            A))).succProbability := by
  unfold saltedCommitmentBindingReductionFin
  rw [← succProbability_bindingExperiment_clampFin_eq com hbound CS hCS _
    fun k _ hcol hne => saltedCommitmentBindingReduction_romDraftBridge_credit_lt (Salt := Salt)
      com sys policy bound A k hcol hne]
  exact romDraftExtractedConservation_saltedScheme_succProbability_le com (liftedNatCS com CS)
    (fun _ _ _ _ _ _ => rfl) sys policy bound A hA

omit [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment] in
private theorem bindingExperiment_eq_zero_of_credit_lt_injOn
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hCS : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (hinj : ∀ nf₁ ctx₁ t₁ o₁ nf₂ ctx₂ t₂ o₂, t₁ < bound → t₂ < bound →
      com nf₁ ctx₁ t₁ o₁ = com nf₂ ctx₂ t₂ o₂ → nf₁ = nf₂ ∧ ctx₁ = ctx₂ ∧ t₁ = t₂)
    (red : K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening))
    (hsupp : ∀ k col, col ∈ (ProbComp.eval (red k)).support →
      col.msg₀ ≠ col.msg₁ → col.msg₀.2.2 < bound ∧ col.msg₁.2.2 < bound) :
    (CS.bindingExperiment red).succProbability = 0 := by
  have hfalse : ProbComp.eval (CS.bindingExperiment red) = PMF.pure false := by
    simp only [Crypto.Commitment.Scheme.bindingExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun k _ =>
      (PMF.bind_congr_on_support _ _ _ fun col hcol => congrArg PMF.pure ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    by_cases hne : col.msg₀ = col.msg₁
    · simp [Crypto.Commitment.Scheme.isBindingCollision, hne]
    · obtain ⟨h0, h1⟩ := hsupp k col hcol hne
      simp only [Crypto.Commitment.Scheme.isBindingCollision, hCS, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      by_cases hc0 : com col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2 col.opening₀ = col.commitment
      · right
        intro hc1
        obtain ⟨h1', h2', h3'⟩ := hinj _ _ _ _ _ _ _ _ h0 h1 (hc0.trans hc1.symm)
        exact hne (Prod.ext h1' (Prod.ext h2' h3'))
      · left
        exact Or.inr hc0
  simp [Experiment.succProbability, Game.succProbability, hfalse]

/-- When `com` is injective in `(nf, ctx, t)` on `t < bound`, the commitment-binding term of
`romDraftExtractedConservation_detScheme_succProbability_le` vanishes identically even if `com`
collides for `t ≥ bound`. -/
theorem bindingExperiment_detCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hCS : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (hinj : ∀ nf₁ ctx₁ t₁ o₁ nf₂ ctx₂ t₂ o₂, t₁ < bound → t₂ < bound →
      com nf₁ ctx₁ t₁ o₁ = com nf₂ ctx₂ t₂ o₂ → nf₁ = nf₂ ∧ ctx₁ = ctx₂ ∧ t₁ = t₂)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target IssueHint) :
    (CS.bindingExperiment
      (UOV.HashAndSign.detCommitmentBindingReduction com sys
        (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
          policy bound A))).succProbability = 0 :=
  bindingExperiment_eq_zero_of_credit_lt_injOn com bound CS hCS hinj _
    fun k _ hcol hne => detCommitmentBindingReduction_romDraftBridge_credit_lt com sys policy
      bound A k hcol hne

/-- When `com` is injective in `(nf, ctx, t)` on `t < bound`, the commitment-binding term of
`romDraftExtractedConservation_saltedScheme_succProbability_le` vanishes identically even if `com`
collides for `t ≥ bound`. -/
theorem bindingExperiment_saltedCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn
    {Salt : Type} [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hCS : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (hinj : ∀ nf₁ ctx₁ t₁ o₁ nf₂ ctx₂ t₂ o₂, t₁ < bound → t₂ < bound →
      com nf₁ ctx₁ t₁ o₁ = com nf₂ ctx₂ t₂ o₂ → nf₁ = nf₂ ∧ ctx₁ = ctx₂ ∧ t₁ = t₂)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target IssueHint) :
    (CS.bindingExperiment
      (UOV.HashAndSign.saltedCommitmentBindingReduction (Salt := Salt) com sys
        (romDraftBridgeAdversary com (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
          policy bound A))).succProbability = 0 :=
  bindingExperiment_eq_zero_of_credit_lt_injOn com bound CS hCS hinj _
    fun k _ hcol hne => saltedCommitmentBindingReduction_romDraftBridge_credit_lt (Salt := Salt)
      com sys policy bound A k hcol hne

end RangeBoundedBinding

end Cslib.Crypto.AnonymousToken.DraftUOVBridge
