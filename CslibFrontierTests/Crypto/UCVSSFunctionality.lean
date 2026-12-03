/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Functionality.VSS
import Mathlib.Tactic.NormNum.Prime

/-!
# Executable Trace and Module-Client Tests for Ideal VSS (`fvss`)

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean` through its ordinary public interface
(`NoHonestOpenReq`, `fvss`, `fvssHiding`, `fvssCommitted`, and all eight public theorems):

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
5. **Public theorem instantiations**: exercises `fvss_polyBounded`, `fvss_deal_consistency`,
   `fvss_agreement`, `fvss_binding`, `fvss_validity_of_init`, `fvss_validity`, and
   `fvss_deal_privacy` (with non-constant parity leakage `fun s : ℕ => s % 2` on distinct secrets
   `2` and `4`).
6. **Concrete `schnorrGroups` `(23, 11, 2)` contrast (`fvssCommitted` vs. `fvssHiding`)**:
   exercises `fvssCommitted 3 0 Q23 G23 g` directly (showing distinct backdoor `.poll` replies for
   secrets `2` and `5` via `smul_generator_injective`) alongside `fvssHiding_deal_privacy` on an
   explicit 7-query deal-phase program including corrupt `.openReq`.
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

private theorem mem_support_runFrom_pure {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (κ : ℕ) (C : Finset (Fin n)) (s : VSSState n S) :
    ((), s) ∈ (Machine.closeEval
      ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom
        (pure ()) s)).support := by
  let s' : (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).State := s
  change ((), s') ∈ (Machine.closeEval
    ((corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom (pure ()) s')).support
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff]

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

/-! ### 5. Public theorem instantiations on concrete states and parity leakage -/

private def parityDealProg :
    VSSProg 3 ℕ ℕ (Option (VSSOutput ℕ) × RoutedNetR (VSSOutput ℕ) (VSSBackR 3 ℕ ℕ)) := do
  let _ ← queryAdv (.inr .finalizeDeal)
  let _ ← queryAdv (.inr (.deliverDeal 1))
  let back ← queryAdv (.inr .poll)
  let out1 ← queryParty 1 .poll
  return (out1, back)

private theorem instantiate_vss_headline_theorems (κ : ℕ) :
    ((fvssHiding 3 (0 : Fin 3) ℕ).toProtocol.PolyBounded 0) ∧
    (corruptAbortedState.partyView 2 ≠ some .dealt) ∧
    (∀ v w, corruptReconstructedState.partyView 1 = some (.reconstructed v) →
      corruptReconstructedState.partyView 2 = some (.reconstructed w) → v = w) ∧
    (∃ v, corruptDealtState.dealOutcome = some (some v) ∧
      corruptDealtState.partyView 2 ≠ some .aborted) ∧
    ((({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).partyView 1) ≠ some .aborted) ∧
    ((({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 42)).2.partyView 1
      ≠ some .aborted) ∧
    (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 2)).2) =
      (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 4)).2) := by
  have hcons := fvss_deal_consistency (0 : Fin 3) (fun _ : ℕ => ()) κ {0} (pure ())
    (mem_support_runFrom_pure (0 : Fin 3) (fun _ : ℕ => ()) κ {0} corruptAbortedState)
    (i := 1) (j := 2) (by decide)
  have hbind := fvss_binding (0 : Fin 3) (fun _ : ℕ => ()) κ {0} (pure ())
    (mem_support_runFrom_pure (0 : Fin 3) (fun _ : ℕ => ()) κ {0} corruptDealtState)
    (i := 1) (by decide)
  have hvalInit := fvss_validity_of_init (0 : Fin 3) (fun _ : ℕ => ()) κ {2} (by decide) (pure ())
    (mem_support_runFrom_pure (0 : Fin 3) (fun _ : ℕ => ()) κ {2} { corrupt := {2} })
  have hval := fvss_validity (0 : Fin 3) (fun _ : ℕ => ()) κ {2} (by decide) 42 (pure ())
    (mem_support_runFrom_pure (0 : Fin 3) (fun _ : ℕ => ()) κ {2}
      (({ corrupt := {2} } : VSSState 3 ℕ).onInput 0 0 (.deal 42)).2)
  refine ⟨fvss_polyBounded 3 (0 : Fin 3) ℕ Unit (fun _ => ()), hcons.1,
    fun v w hv hw => fvss_agreement (0 : Fin 3) (fun _ : ℕ => ()) κ {0} (pure ())
      (mem_support_runFrom_pure (0 : Fin 3) (fun _ : ℕ => ()) κ {0} corruptReconstructedState)
      hv hw,
    let ⟨v, hv, hno, _⟩ := hbind; ⟨v, hv, hno 2⟩, hvalInit.1 1, hval.1 1, ?_⟩
  refine fvss_deal_privacy (0 : Fin 3) (· % 2) κ {2} (by decide) (by decide) parityDealProg ?_
  dsimp only [parityDealProg]
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  exact OracleComp.QueriesSatisfy.pure _

/-! ### 6. Concrete `schnorrGroups` `(23, 11, 2)` contrast: `fvssCommitted` vs. `fvssHiding` -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev Q23 : Type := ZMod (schnorrGroups.order d23)
private abbrev G23 : Type := schnorrGroups.Carrier d23

/-- In `fvssCommitted 3 0 Q23 G23 g` over `schnorrGroups d23`, backdoor `.poll` produces distinct
replies for secrets `2` and `5`, witnessing that `fvssCommitted` leaks `s • g`. -/
private theorem fvssCommitted_d23_leaks_commitment :
    let g : G23 := schnorrGroups.generator d23
    let F := fvssCommitted 3 (0 : Fin 3) Q23 G23 g
    let st2 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 Q23).onInput 0 0 (.deal 2)).2
    let st5 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 Q23).onInput 0 0 (.deal 5)).2
    ((F.onBackdoor .poll st2).eval).map Prod.fst ≠
      ((F.onBackdoor .poll st5).eval).map Prod.fst := by
  intro g F st2 st5 h
  have hpure : PMF.pure (st2.onBackdoor (0 : Fin 3) (fun s => s • g) .poll).1 =
      PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s => s • g) .poll).1 := by
    simpa only [F, fvssCommitted, fvss, ProbComp.eval_pure, PMF.pure_map] using h
  have hmem : (st2.onBackdoor (0 : Fin 3) (fun s => s • g) .poll).1 ∈
      (PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s => s • g) .poll).1).support := by
    rw [← hpure, PMF.mem_support_pure_iff]
  rw [PMF.mem_support_pure_iff] at hmem
  have hst : (st2.status (fun s => s • g)).submittedLeak =
      (st5.status (fun s => s • g)).submittedLeak :=
    congrArg VSSStatus.submittedLeak (VSSBackR.status.inj hmem)
  have hsmul : (2 : Q23) • g = (5 : Q23) • g := by
    simpa only [st2, st5, VSSState.onInput, VSSState.status, Option.isNone_none, and_self,
      ↓reduceIte, Option.map_some, Option.some.injEq] using hst
  have h11 : (2 : ZMod 11) = (5 : ZMod 11) := schnorrGroups.smul_generator_injective d23 hsmul
  revert h11
  decide

private def dealPhaseProg :
    VSSProg 3 Q23 Unit
      (Option (VSSOutput Q23) × RoutedNetR (VSSOutput Q23) (VSSBackR 3 Q23 Unit)) := do
  let _ ← queryAdv (.inr .finalizeDeal)
  let _ ← queryAdv (.inr (.deliverDeal 1))
  let _ ← queryAdv (.inr (.deliverDeal 2))
  let _ ← queryAdv (.inl (2, .openReq))
  let _ ← queryAdv (.inr (.deliverOpen 2))
  let back ← queryAdv (.inr .poll)
  let out1 ← queryParty 1 .poll
  return (out1, back)

/-- In `fvssHiding` over `Q23`, the 7-query deal-phase program `dealPhaseProg` (including corrupt
party `2`'s `.openReq` and `.deliverOpen 2`) yields the exact same output computation for secrets
`2` and `5`. -/
private theorem fvssHiding_d23_dealPhase_privacy (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    (Prod.fst <$> (corruptRouter C ((fvssHiding 3 (0 : Fin 3) Q23).toProtocol κ C)).runFrom
        dealPhaseProg (({ corrupt := C } : VSSState 3 Q23).onInput 0 0 (.deal 2)).2) =
      (Prod.fst <$> (corruptRouter C ((fvssHiding 3 (0 : Fin 3) Q23).toProtocol κ C)).runFrom
        dealPhaseProg (({ corrupt := C } : VSSState 3 Q23).onInput 0 0 (.deal 5)).2) := by
  intro C
  refine fvssHiding_deal_privacy (0 : Fin 3) κ C (by decide) 2 5 dealPhaseProg ?_
  dsimp only [dealPhaseProg]
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  exact OracleComp.QueriesSatisfy.pure _

end CslibFrontierTests.Crypto.UCVSSFunctionality
