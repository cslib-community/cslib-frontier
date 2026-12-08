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
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind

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
@[expose] def romDraftRequestCost
    {Nullifier Context Opening Commitment Sig Query IssueHint : Type} :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ :=
  Sum.elim IssuerBridge.draftVerifyCost (fun _ => 0)

/-- Cost function counting direct random-oracle queries (`.inr`) of a
`ROMDraftExtractedAdversary`. -/
@[expose] def romDraftDirectHashCost
    {Nullifier Context Opening Commitment Sig Query IssueHint : Type} :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Separate draft-request (`q_R`) and direct random-oracle (`q_H`) call budgets for a
`ROMDraftExtractedAdversary`. -/
@[expose] def ROMDraftExtractedCallBounded
    {Nullifier Context Opening Commitment PK Sig Query Digest IssueHint : Type}
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    (q_R q_H : ℕ) : Prop :=
  ∀ pk,
    IsCostBounded (Sum.elim (fun _ => 0) romDraftRequestCost) (A pk) q_R ∧
    IsCostBounded (Sum.elim (fun _ => 0) romDraftDirectHashCost) (A pk) q_H

/-- Admissibility guard checked by the stateful draft-issuer spend endpoint prior to verification
and refund selection. -/
@[expose] def romDraftSpendPreCond {Nullifier Context Opening Commitment Sig : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment) (bound : ℕ)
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
    {PolicyState Nullifier Context Opening Commitment Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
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

/-- Lazy-ROM draft-issuer handler combining `IssuerPolicy` (`agreeIssue`, `chooseRefund`) and `(V4)`
range checks (`< bound`) with a shared `ROMSignature.Scheme` at `tag = Prod.mk`. -/
@[expose] noncomputable def romDraftExtractedHandler
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK)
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
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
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
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    PMF Bool :=
  (runROMDraftExtractedConservation com scheme policy bound A).map fun (targetCtx, _, ist) =>
    decide (Conservation.issuedAmount ist.accepted targetCtx +
      Conservation.grantedRefund ist.accepted targetCtx <
      Conservation.spentDebit ist.accepted targetCtx)

private def romDraftBridgeHandler
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (pk : PK) :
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
def romDraftBridgeAdversary
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    UOV.HashAndSign.ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query
      Digest := fun pk => do
  let pst₀ ← ProbOracleComp.sample policy.init
  let st₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState := ⟨pst₀, [], [], []⟩
  let (ctx, _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (romDraftBridgeHandler com scheme policy bound pk))
    (A pk)).run st₀
  return ctx

private theorem runWith_romExtracted_verify
    {Nullifier Context Opening Commitment PK SK Sig Query Digest α : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest) (keys : PK × SK)
    (prog : OracleComp (fun _ : Query => Digest) α)
    (cache : List (Query × Digest))
    (accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig)) :
    ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
        (OracleComp.interpret (fun x => ProbOracleComp.query (.inr x)) prog) (cache, accepted) =
      ((OracleComp.interpret (ROMSignature.oracle Digest) prog).run cache).map
        fun (res, cache') => (res, (cache', accepted)) := by
  induction prog generalizing cache with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | liftBind x k ih =>
    change ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
        (OracleComp.interpret (fun x => ProbOracleComp.query (.inr x))
          (OracleComp.query x >>= k)) (cache, accepted) =
      ((OracleComp.interpret (ROMSignature.oracle Digest)
          (OracleComp.query x >>= k)).run cache).map fun (res, cache') => (res, (cache', accepted))
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    simp only [UOV.HashAndSign.romExtractedIssuerHandler, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind ((ROMSignature.oracle Digest x).run cache)) (funext fun p => ?_)
    rcases p with ⟨d, cache₁⟩
    simpa [StateT.run, PMF.map] using ih d cache₁

private theorem acceptDraftIssue_valid
    {PolicyState Nullifier Context Opening Commitment Sig : Type}
    [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment) (bound : ℕ)
    (req : DraftIssueRequest Nullifier Opening Commitment)
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    {creq : Conservation.Request Nullifier Context Opening Commitment Sig}
    (h : acceptDraftIssue com bound req ist = some creq) :
    ∃ ir, creq = .issue ir ∧ com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment := by
  simp only [acceptDraftIssue] at h
  cases hpen : ist.pending[req.ticket]? with
  | none => simp [hpen] at h
  | some agreed =>
    simp only [hpen] at h
    split_ifs at h with hcond
    rcases Option.some.inj h with rfl
    exact ⟨⟨agreed.ctx, agreed.amount, req.commitment, req.nullifier, req.opening⟩, rfl,
      hcond.2.2.2⟩

private noncomputable def romDraftJointStep
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK)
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
private theorem romDraftJointStep_map_state
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (s : IssuerState Nullifier Context Opening Commitment Sig PolicyState ×
      (List (Query × Digest) ×
        List (Conservation.Request Nullifier Context Opening Commitment Sig)))
    (hinv : s.2.2 = s.1.accepted) :
    (romDraftJointStep com scheme policy bound keys q s).map
        (fun (a, s') => (a, (s'.2.1, s'.1), s'.2.2)) =
      (romDraftExtractedHandler com scheme policy bound keys q (s.2.1, s.1)).map
        (fun (a, t) => (a, t, t.2.accepted)) := by
  rcases s with ⟨ist, cache, accepted⟩
  obtain rfl : accepted = ist.accepted := hinv
  rcases q with (⟨ctx, hint⟩ | req | req) | x <;>
    simp only [romDraftJointStep, romDraftBridgeHandler, romDraftExtractedHandler, romDraftStep] <;>
    dsimp only [OracleSpec.sum, draftReply] <;>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, StateT.run_bind,
      StateT.run_lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind,
      Function.comp_def, PMF.pure_bind]
  · refine congrArg (PMF.bind _) (funext fun ⟨amt?, pst'⟩ => ?_)
    cases amt? <;> simp [agreeIssueTransition, ProbOracleComp.runWith_pure, PMF.pure_bind]
  · rcases hacc : acceptDraftIssue com bound req ist with _ | creq
    · simp [ProbOracleComp.runWith_pure, PMF.pure_bind]
    obtain ⟨ir, rfl, hir⟩ := acceptDraftIssue_valid com bound req ist hacc
    simp [ProbOracleComp.runWith_query, UOV.HashAndSign.romExtractedIssuerHandler, hir,
      commitDraftIssue, Conservation.Request.signedMessage, ProbOracleComp.runWith_pure,
      PMF.pure_bind, Function.comp_def]
  · split_ifs with hpre
    swap
    · simp [ProbOracleComp.runWith_pure, PMF.pure_bind]
    simp only [ProbOracleComp.runWith_bind, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    rw [runWith_romExtracted_verify]
    simp only [PMF.map, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ok, cache₁⟩ hok => ?_
    cases ok
    · simp [ProbOracleComp.runWith_pure, PMF.pure_bind]
    simp only [↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨refund?, pst'⟩ => ?_)
    rcases refund? with _ | refund
    · simp [acceptedSpendRefund, ProbOracleComp.runWith_pure, PMF.pure_bind]
    dsimp only [acceptedSpendRefund]
    split_ifs with href
    swap
    · simp [ProbOracleComp.runWith_pure, PMF.pure_bind]
    have hreplay :=
      (RandomOracle.mem_support_run_memoize_lookup _ _ hok).2.2.2 cache₁ fun _ _ h => h
    change (OracleComp.interpret (ROMSignature.oracle Digest) _).run cache₁ =
      PMF.pure (true, cache₁) at hreplay
    simp only [romDraftSpendPreCond, Bool.and_eq_true] at hpre
    simp [ProbOracleComp.runWith_query, UOV.HashAndSign.romExtractedIssuerHandler,
      DraftSpendRequest.toSpendRequest, Conservation.SpendRequest.inputNote, hpre, hreplay,
      Conservation.Request.signedMessage, commitDraftSpend, ProbOracleComp.runWith_pure,
      PMF.pure_bind, Function.comp_def]
  · simp [ProbOracleComp.runWith_query, UOV.HashAndSign.romExtractedIssuerHandler,
      ProbOracleComp.runWith_pure, PMF.pure_bind]

private def draftStepBridgeCost
    {Nullifier Context Opening Commitment Sig Query IssueHint : Type}
    (cReq cHash vCost : ℕ) :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ
  | .inl (.agreeIssue _ _) => 0
  | .inl (.issue _) => cReq
  | .inl (.spend _) => vCost + cReq
  | .inr _ => cHash

private theorem isCostBounded_romDraftBridgeStep
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (pk : PK)
    {cTgt : Conservation.Request Nullifier Context Opening Commitment Sig ⊕ Query → ℕ}
    {cReq cHash vCost : ℕ}
    (hcReq : ∀ creq, cTgt (.inl creq) = cReq)
    (hcHash : ∀ x, cTgt (.inr x) = cHash)
    (hVerify : ∀ m sig, IsCostBounded (Sum.elim (fun _ => 0) cTgt)
      (OracleComp.interpret (fun x => ProbOracleComp.query
        (spec := (fun _ : Conservation.Request Nullifier Context Opening Commitment Sig =>
          Option Sig) ⊕ₒ (fun _ : Query => Digest)) (.inr x))
        (scheme.verify pk m sig)) vCost)
    (A : PK → ProbOracleComp
      ((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
          draftReply Sig q) ⊕ₒ
        (fun _ : Query => Digest))
      Context)
    {Q : ℕ}
    (hA : IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost cReq cHash vCost)) (A pk) Q) :
    IsCostBounded (Sum.elim (fun _ => 0) cTgt)
      (do
        let pst₀ ← ProbOracleComp.sample policy.init
        let st₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState :=
          ⟨pst₀, [], [], []⟩
        let (ctx, _) ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (romDraftBridgeHandler com scheme policy bound pk))
          (A pk)).run st₀
        return ctx)
      Q := by
  rw [← Nat.zero_add Q]
  refine (ProbOracleComp.isCostBounded_sample _ _).bind fun pst₀ => ?_
  dsimp only
  rw [← Nat.add_zero Q]
  refine (OracleComp.IsCostBounded.run_interpret (fun r st => ?_) hA
    (⟨pst₀, [], [], []⟩ : IssuerState Nullifier Context Opening Commitment Sig PolicyState)).bind
    fun (_, _) => OracleComp.IsCostBounded.pure _ 0
  rcases r with k | q
  · simpa only [OracleComp.sumHandler, StateT.run_lift, Sum.elim_inl] using
      ((ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin k)).bind fun a =>
        OracleComp.IsCostBounded.pure (a, st) 0).mono (Nat.zero_le 0)
  · rcases q with (⟨ctx, hint⟩ | req | req) | x <;>
      simp only [OracleComp.sumHandler, Sum.elim_inr, StateT.run, romDraftBridgeHandler,
        romDraftStep, agreeIssueTransition, acceptedSpendRefund, draftStepBridgeCost]
    · change IsCostBounded _ _ (0 + 0)
      refine (ProbOracleComp.isCostBounded_sample _ _).bind fun p => ?_
      rcases p with ⟨amt?, pst'⟩
      dsimp only
      cases amt? <;> exact OracleComp.IsCostBounded.pure _ 0
    · cases acceptDraftIssue com bound req st with
      | none => exact OracleComp.IsCostBounded.pure _ cReq
      | some creq =>
        rw [← Nat.add_zero cReq]
        refine ((ProbOracleComp.isCostBounded_query cTgt (.inl creq)).mono
          (hcReq creq).le).bind fun sig? => ?_
        cases sig? <;> exact OracleComp.IsCostBounded.pure _ 0
    · split_ifs
      · refine (hVerify _ req.signature).bind fun ok => ?_
        split_ifs
        · rw [← Nat.zero_add cReq]
          refine (ProbOracleComp.isCostBounded_sample _ _).bind fun p => ?_
          rcases p with ⟨refund?, pst'⟩
          dsimp only
          cases refund? with
          | none => exact OracleComp.IsCostBounded.pure _ cReq
          | some refund =>
            dsimp only
            split_ifs
            · rw [← Nat.add_zero cReq]
              refine ((ProbOracleComp.isCostBounded_query cTgt
                (.inl (Conservation.Request.spend (req.toSpendRequest refund)))).mono
                (hcReq _).le).bind fun sig? => ?_
              cases sig? <;> exact OracleComp.IsCostBounded.pure _ 0
            · exact OracleComp.IsCostBounded.pure _ cReq
        · exact OracleComp.IsCostBounded.pure _ cReq
      · exact OracleComp.IsCostBounded.pure _ (vCost + cReq)
    · rw [← Nat.add_zero cHash]
      exact ((ProbOracleComp.isCostBounded_query cTgt (.inr x)).mono (hcHash x).le).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Query preservation for `romDraftBridgeAdversary`: maps `ROMDraftExtractedCallBounded A q_R q_H`
together with verification RO bound `vQ` to `UOV.HashAndSign.ROMExtractedCallBounded ... q_R
(q_H + q_R * vQ)`. -/
theorem romDraftBridgeAdversary_callBounded
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    {q_R q_H vQ : ℕ}
    (hA : ROMDraftExtractedCallBounded A q_R q_H)
    (hver : ∀ pk m sig, (scheme.verify pk m sig).IsQueryBounded vQ) :
    UOV.HashAndSign.ROMExtractedCallBounded
      (romDraftBridgeAdversary com scheme policy bound A) q_R (q_H + q_R * vQ) := by
  intro pk
  refine ⟨?_, ?_⟩
  · have hIn :
        IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost 1 0 0)) (A pk) q_R :=
      (hA pk).1.of_le fun q => by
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
  · have hscale :
        IsCostBounded (fun x => Sum.elim (fun _ => 0) romDraftRequestCost x * vQ) (A pk)
          (q_R * vQ) :=
      (hA pk).1.mul_of_le fun _ => le_rfl
    have hIn :
        IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost 0 1 vQ)) (A pk)
          (q_H + q_R * vQ) :=
      ((hA pk).2.add hscale).of_le fun q => by
        rcases q with k | ((⟨_, _⟩ | _ | _) | _) <;>
          simp [romDraftDirectHashCost, romDraftRequestCost, IssuerBridge.draftVerifyCost,
            draftStepBridgeCost]
    exact isCostBounded_romDraftBridgeStep com scheme policy bound pk
      (fun _ => rfl) (fun _ => rfl)
      (fun m sig => (hver pk m sig).interpret fun x =>
        ProbOracleComp.isCostBounded_query UOV.HashAndSign.romDirectHashCost (.inr x))
      A hIn

/-- Exact experiment equivalence between `romDraftExtractedConservationExperiment` and
`UOV.HashAndSign.romExtractedConservationExperiment` applied to `romDraftBridgeAdversary`:
relies on `ProbOracleComp.runWith_map_state_extra_of_redundant` and `ROMSignature.oracle`
verify-replay idempotence. -/
theorem eval_romDraftExtractedConservationExperiment_eq
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    romDraftExtractedConservationExperiment com scheme policy bound A =
      UOV.HashAndSign.romExtractedConservationExperiment com scheme
        (romDraftBridgeAdversary com scheme policy bound A) := by
  have htrace :
      (runROMDraftExtractedConservation com scheme policy bound A).map
          (fun (ctx, _, ist) => (ctx, ist.accepted)) =
        (UOV.HashAndSign.runROMExtractedConservation com scheme
          (romDraftBridgeAdversary com scheme policy bound A)).map
          (fun (ctx, _, accepted) => (ctx, accepted)) := by
    simp only [runROMDraftExtractedConservation, UOV.HashAndSign.runROMExtractedConservation,
      romDraftBridgeAdversary, PMF.monad_bind_eq_bind, PMF.map_bind]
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
          joint.map fun (ctx, s') => (ctx, s'.2.2) := by
      have h := congrArg (PMF.map fun (ctx, _, accepted) => (ctx, accepted))
        (ProbOracleComp.runWith_map_state_extra_of_redundant
          (romDraftJointStep com scheme policy bound keys)
          (romDraftExtractedHandler com scheme policy bound keys)
          (fun s => (s.2.1, s.1)) (fun s => s.2.2) (fun t => t.2.accepted)
          (romDraftJointStep_map_state com scheme policy bound keys) (A keys.1) (ist₀, ([], []))
          rfl)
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
          joint.map fun (ctx, s') => (ctx, s'.2.2) := by
      rw [ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_run_interpret
          (romDraftBridgeHandler com scheme policy bound keys.1)
          (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
          (A keys.1) ist₀ ([], [])]
      change (((ProbOracleComp.runWith (romDraftJointStep com scheme policy bound keys)
          (A keys.1) (ist₀, ([], []))).map fun (a, b, c) => ((a, b), c)).bind fun x =>
          ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
            (pure x.1.1) x.2).map (fun (ctx, _, accepted) => (ctx, accepted)) = _
      simp only [ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      rfl
    dsimp only [Function.comp_def]
    rw [hlhs, hrhs]
  have h1 := congrArg (PMF.map fun (targetCtx, accepted) =>
    decide (Conservation.issuedAmount accepted targetCtx +
      Conservation.grantedRefund accepted targetCtx <
      Conservation.spentDebit accepted targetCtx)) htrace
  simpa only [romDraftExtractedConservationExperiment,
    UOV.HashAndSign.romExtractedConservationExperiment, PMF.map_comp, Function.comp_def] using h1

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
    {PolicyState Nullifier Context Opening Commitment PK SK K Target Preimage IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hCS : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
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
theorem romDraftExtractedConservation_saltedScheme_succProbability_le
    {PolicyState Nullifier Context Opening Commitment PK SK K Salt Target Preimage
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target] [Fintype Salt] [Inhabited Salt]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hCS : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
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

end Cslib.Crypto.AnonymousToken.DraftUOVBridge
