/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Functionality.VSS

/-!
# Executable Trace and Module-Client Tests for Ideal VSS (`fvss`)

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`:

1. **Honest deal, open, and reconstruction trace (`n = 3, dealer = 0, C = {2}`)**: checks receipt
   delivery (`.dealt`), rejection of premature `deliverOpen` before `honestOpen` and `openReq`,
   unlocking of `openedSecret` on the first honest `openReq`, and consistent `.reconstructed 42`.
2. **Honest-dealer non-preemption, write-once `submitted`, early delivery, receipt-before-open, and
   corrupt-only `openReq` isolation**: checks that non-dealer `.deal 99`, second dealer `.deal 43`,
   `finalizeDeal` before `deal`, `deliverDeal 1` before `finalizeDeal`, `corruptDeal none` against
   an honest dealer, honest `.openReq` after `finalizeDeal` but before `deliverDeal 1`, and corrupt
   party `2`'s `.openReq`/`.deliverOpen 2` all fail to overwrite, pre-empt, or reveal the secret.
3. **Corrupt-dealer consistent reconstruction and binding (`n = 3, dealer = 0, C = {0}`)**: checks
   that once a corrupt dealer latches `some 77`, later `corruptDeal none`/`some 99` are ignored and
   both honest parties reconstruct `77`.
4. **Corrupt-dealer unanimous abort (`n = 3, dealer = 0, C = {0}`)**: checks that latching `none`
   delivers `.aborted` to both honest parties and turns later `corruptDeal`/`openReq`/`deliverOpen`
   into no-ops.
5. **Deal-phase parity-leakage privacy witness**: exercises `fvss_deal_privacy` with non-constant
   parity leakage `fun s : ℕ => s % 2` on distinct secrets `2` and `4` along a 4-query
   environment/adversary program `parityDealProg`.
6. **Commitment-leakage separation for `fvssCommitted`**: checks that `fvssCommitted 3 0 ℕ ℕ 1`
   produces distinct backdoor `.poll` replies for secrets `2` and `5`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCVSSFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

private def runStep {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (st : VSSState n S) (act : (Fin n × VSSInput S) ⊕ VSSBackQ n S) : VSSState n S :=
  match act with
  | .inl (i, x) => (st.onInput dealer i x).2
  | .inr q => (st.onBackdoor dealer leak q).2

private def runTrace {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (init : VSSState n S) (acts : List ((Fin n × VSSInput S) ⊕ VSSBackQ n S)) : VSSState n S :=
  acts.foldl (runStep dealer leak) init

/-! ### 1. Honest deal + open + reconstruct (`n = 3, dealer = 0, C = {2}`) -/

private def honestAfterDeal : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({2} : Finset (Fin 3)) }
    [ .inl (0, .deal 42),
      .inr .finalizeDeal,
      .inr (.deliverDeal 0),
      .inr (.deliverDeal 1),
      .inr (.deliverOpen 0) ]

private def honestAfterParty1Open : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestAfterDeal
    [ .inl (1, .openReq),
      .inr (.deliverOpen 0),
      .inr (.deliverOpen 1) ]

private def honestAfterBothOpen : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestAfterParty1Open
    [ .inl (0, .openReq),
      .inr (.deliverOpen 0) ]

private theorem honestDeal_open_reconstruct_trace :
    honestAfterDeal.partyView 0 = some .dealt ∧
      honestAfterDeal.partyView 1 = some .dealt ∧
      (honestAfterDeal.status fun _ => ()).openedSecret = none ∧
      honestAfterParty1Open.honestOpen = true ∧
      (honestAfterParty1Open.status fun _ => ()).openedSecret = some 42 ∧
      honestAfterParty1Open.partyView 0 = some .dealt ∧
      honestAfterParty1Open.partyView 1 = some (.reconstructed 42) ∧
      honestAfterBothOpen.partyView 0 = some (.reconstructed 42) ∧
      honestAfterBothOpen.partyView 1 = some (.reconstructed 42) := by
  decide

/-! ### 2. Non-preemption, write-once `submitted`, early delivery, receipt-before-open -/

private def honestPreemptAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({2} : Finset (Fin 3)) }
    [ .inl (1, .deal 99),
      .inr .finalizeDeal,
      .inr (.deliverDeal 1),
      .inr (.corruptDeal none),
      .inl (1, .openReq) ]

private def receiptBeforeOpenAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestPreemptAttempt
    [ .inl (0, .deal 42),
      .inl (0, .deal 43),
      .inr .finalizeDeal,
      .inl (1, .openReq),
      .inr (.deliverOpen 1) ]

private def corruptOnlyOpenAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) receiptBeforeOpenAttempt
    [ .inr (.deliverDeal 2),
      .inl (2, .openReq),
      .inr (.deliverOpen 2) ]

private theorem honestDealer_negative_rules_and_isolation :
    honestPreemptAttempt.submitted = none ∧
      honestPreemptAttempt.dealOutcome = none ∧
      honestPreemptAttempt.dealtDelivered = ∅ ∧
      honestPreemptAttempt.openReqs = ∅ ∧
      honestPreemptAttempt.honestOpen = false ∧
      receiptBeforeOpenAttempt.submitted = some 42 ∧
      receiptBeforeOpenAttempt.dealOutcome = some (some 42) ∧
      receiptBeforeOpenAttempt.honestOpen = false ∧
      receiptBeforeOpenAttempt.openReqs = ∅ ∧
      receiptBeforeOpenAttempt.openDelivered = ∅ ∧
      receiptBeforeOpenAttempt.partyView 1 = none ∧
      corruptOnlyOpenAttempt.honestOpen = false ∧
      (corruptOnlyOpenAttempt.status fun _ => ()).openedSecret = none ∧
      corruptOnlyOpenAttempt.openDelivered = ∅ ∧
      corruptOnlyOpenAttempt.partyView 2 = some .dealt := by
  decide

/-! ### 3. Corrupt-dealer consistent reconstruction & binding (`C = {0}`) -/

private def corruptDealtState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({0} : Finset (Fin 3)) }
    [ .inr (.corruptDeal (some 77)),
      .inr (.deliverDeal 1),
      .inr (.deliverDeal 2),
      .inr (.corruptDeal none),
      .inr (.corruptDeal (some 99)) ]

private def corruptReconstructedState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) corruptDealtState
    [ .inl (1, .openReq),
      .inl (2, .openReq),
      .inr (.deliverOpen 1),
      .inr (.deliverOpen 2) ]

private theorem corruptDealer_consistent_and_binding :
    corruptDealtState.dealOutcome = some (some 77) ∧
      corruptDealtState.partyView 1 = some .dealt ∧
      corruptDealtState.partyView 2 = some .dealt ∧
      corruptReconstructedState.partyView 1 = some (.reconstructed 77) ∧
      corruptReconstructedState.partyView 2 = some (.reconstructed 77) := by
  decide

/-! ### 4. Corrupt-dealer unanimous abort (`C = {0}`) -/

private def corruptAbortedState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({0} : Finset (Fin 3)) }
    [ .inr (.corruptDeal none),
      .inr (.deliverDeal 1),
      .inr (.deliverDeal 2),
      .inr (.corruptDeal (some 77)),
      .inl (1, .openReq),
      .inr (.deliverOpen 1) ]

private theorem corruptDealer_unanimous_abort :
    corruptAbortedState.dealOutcome = some none ∧
      corruptAbortedState.partyView 1 = some .aborted ∧
      corruptAbortedState.partyView 2 = some .aborted ∧
      corruptAbortedState.openReqs = ∅ ∧
      corruptAbortedState.openDelivered = ∅ := by
  decide

/-! ### 5. Deal-phase parity-leakage privacy witness -/

private def parityDealProg :
    VSSProg 3 ℕ ℕ (Option (VSSOutput ℕ) × RoutedNetR (VSSOutput ℕ) (VSSBackR 3 ℕ ℕ)) := do
  let _ ← queryAdv (.inr .finalizeDeal)
  let _ ← queryAdv (.inr (.deliverDeal 1))
  let back ← queryAdv (.inr .poll)
  let out1 ← queryParty 1 .poll
  return (out1, back)

/-- Under non-constant parity leakage `· % 2`, secrets `2` and `4` induce the exact same output
computation along the 4-query deal-phase program `parityDealProg`. -/
private theorem fvss_parity_deal_privacy (κ : ℕ) :
    (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 2)).2) =
      (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 4)).2) := by
  refine fvss_deal_privacy (0 : Fin 3) (· % 2) κ {2} (by decide) (by decide) parityDealProg ?_
  dsimp only [parityDealProg]
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  exact OracleComp.QueriesSatisfy.pure _

/-! ### 6. Commitment leakage witness for `fvssCommitted` -/

/-- In `fvssCommitted 3 0 ℕ ℕ (1 : ℕ)`, backdoor `.poll` produces distinct replies for secrets `2`
and `5`, witnessing that `fvssCommitted` leaks `s • (1 : ℕ)`. -/
private theorem fvssCommitted_leaks_commitment :
    let F := fvssCommitted 3 (0 : Fin 3) ℕ ℕ (1 : ℕ)
    let st2 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 2)).2
    let st5 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 5)).2
    ((F.onBackdoor .poll st2).eval).map Prod.fst ≠
      ((F.onBackdoor .poll st5).eval).map Prod.fst := by
  intro F st2 st5 h
  have hpure : PMF.pure (st2.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 =
      PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 := by
    simpa only [F, fvssCommitted, fvss, ProbComp.eval_pure, PMF.pure_map] using h
  have hmem : (st2.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 ∈
      (PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1).support := by
    rw [← hpure, PMF.mem_support_pure_iff]
  rw [PMF.mem_support_pure_iff] at hmem
  have hst : (st2.status (fun s : ℕ => s • (1 : ℕ))).submittedLeak =
      (st5.status (fun s : ℕ => s • (1 : ℕ))).submittedLeak :=
    congrArg VSSStatus.submittedLeak (VSSBackR.status.inj hmem)
  have hsmul : (2 : ℕ) • (1 : ℕ) = (5 : ℕ) • (1 : ℕ) := by
    simpa only [st2, st5, VSSState.onInput, VSSState.status, Option.isNone_none, and_self,
      ↓reduceIte, Option.map_some, Option.some.injEq] using hst
  revert hsmul
  decide

end CslibFrontierTests.Crypto.UCVSSFunctionality
