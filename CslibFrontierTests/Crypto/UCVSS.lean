/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Behavioral and Codec Tests for `UCVSS/Protocol`

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean` over the concrete Schnorr
group `(23, 11, 2)` (`n = 3, t = 1`, `dealer = 0`):

1. **Share codecs and domain boundaries (`codec23`, `shareDom`):** concrete round-trip encoding and
   decoding on `ZMod 11`, plus rejection of malformed bitstrings (`[false]`, out-of-range length
   `11`).
2. **Complaint detection & resolution validation (`hasComplaint`, `validResMap`):** concrete
   acceptance of valid resolution shares and rejection of tampered (`+ 1`) or missing shares via
   `schnorrGroups.smul_generator_injective`.
3. **Honest-dealer trace with corrupt complaint (`C = {2}`) & negative protocol boundaries:** checks
   dealer commit/share emission, honest share verification (`stepPartyCheckPure`), corrupt
   party-`2` complaint routing (`VSSNetState.stepRouted`), dealer resolution
   (`stepDealerResolvePure`), honest `.dealt` finalization (`stepFinishDealPure`), non-dealer
   write rejection on `fvssNet`, premature check/open no-ops, corrupt-dealer commit-abort, and
   invalid-resolution abort (`finishDealOfReplies`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.UCVSS
open Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Concrete `(23, 11, 2)` Schnorr group, parameters, and share codec -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev Q23 : Type := ZMod (schnorrGroups.order d23)
private abbrev G23 : Type := schnorrGroups.Carrier d23

private instance : NeZero (schnorrGroups.order d23) := ⟨by decide⟩

private def g23 : G23 := schnorrGroups.generator d23

private noncomputable def params23 : Shamir.Params Q23 (Fin 3) where
  threshold := 1
  threshold_lt_card := by simp only [Fintype.card_fin]; omega
  point i := ((i.val + 1 : ℕ) : Q23)
  point_injective := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  point_nonzero i := by fin_cases i <;> decide

private def codec23 : ShareCodec Q23 :=
  ShareCodec.ofZMod (schnorrGroups.order d23)

private theorem codec23_concrete_and_malformed :
    codec23.enc (0 : Q23) = [] ∧
      codec23.enc (4 : Q23) = [true, true, true, true] ∧
      codec23.dec [] = some (0 : Q23) ∧
      codec23.dec [true, true, true, true] = some (4 : Q23) ∧
      shareDom codec23 0 [true, true, true, true] = true ∧
      codec23.dec [false] = none ∧
      codec23.dec (List.replicate 11 true) = none ∧
      shareDom codec23 0 [false] = false ∧
      shareDom codec23 0 (List.replicate 11 true) = false :=
  ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Complaint detection and Feldman resolution validation (`validResMap`) -/

private theorem hasComplaint_concrete :
    hasComplaint (fun _ : Fin 3 => some false) = false ∧
      hasComplaint (Function.update (fun _ : Fin 3 => some false) 2 (some true)) = true :=
  ⟨rfl, rfl⟩

private theorem validResMap_d23_accepts_good_and_rejects_tampered :
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let compl : Fin 3 → Option Bool := Function.update (fun _ => some false) 1 (some true)
    let goodRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1) else none
    let badRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1 + 1) else none
    let missingRes : Fin 3 → Option Q23 := fun _ => none
    validResMap params23 g23 C_vec compl goodRes = true ∧
      validResMap params23 g23 C_vec compl badRes = false ∧
      validResMap params23 g23 C_vec compl missingRes = false := by
  intro r C_vec compl goodRes badRes missingRes
  have hgood : Shamir.Feldman.verifyShare params23 g23 C_vec 1 (Shamir.share params23 r 4 1) :=
    Shamir.Feldman.verifyShare_commit params23 g23 r 4 1
  have hbad : ¬ Shamir.Feldman.verifyShare params23 g23 C_vec 1
      (Shamir.share params23 r 4 1 + 1) := by
    intro hv
    have hsm : (Shamir.share params23 r 4 1 + 1) • g23 = (Shamir.share params23 r 4 1) • g23 :=
      hv.trans hgood.symm
    have heq := schnorrGroups.smul_generator_injective d23 hsm
    simp at heq
  refine ⟨?_, ?_, ?_⟩
  · rw [validResMap, List.all_eq_true]; intro j _
    fin_cases j <;> simp [compl, goodRes, hgood]
  · simp [validResMap, List.finRange, compl, badRes, hbad]
  · simp [validResMap, List.finRange, compl, missingRes]

/-! ### 3. Honest-dealer trace with corrupt complaint (`C = {2}`) and negative boundaries -/

private theorem honest_dealer_step1 (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let st0 : VSSHybridState 3 Q23 G23 params23 := { dealerInput := some 4 }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p1 := stepDealerWithRand 0 params23 g23 codec23 r 4 st0 stN0
    p1.1.dealerSent = true ∧
      p1.2.commitBcast.submitted = some (Shamir.Feldman.commit params23 g23 r 4) ∧
      (p1.2.shareChan 0).msg = some (codec23.enc (Shamir.share params23 r 4 0)) ∧
      (p1.2.shareChan 1).msg = some (codec23.enc (Shamir.share params23 r 4 1)) := by
  intro C r st0 stN0 p1
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp [p1, stepDealerWithRand, sendSharesNet, List.finRange, VSSNetState.onInput,
      SmtState.input, shareDom, codec23.dec_enc, stN0, VSSNetState.init]

private theorem honest_dealer_fake_complaint_to_dealt (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let st0 : VSSHybridState 3 Q23 G23 params23 := { dealerInput := some 4 }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p1 := stepDealerWithRand 0 params23 g23 codec23 r 4 st0 stN0
    let stN2 := (p1.2.stepRouted 0 codec23 C (.inr (.commitB .finalize))).2
    let stN3 := (stN2.stepRouted 0 codec23 C (.inr (.commitB (.deliver 0)))).2
    let stN4 := (stN3.stepRouted 0 codec23 C (.inr (.commitB (.deliver 1)))).2
    let stN5 := (stN4.stepRouted 0 codec23 C (.inr (.shareB 0 .arm))).2
    let stN6 := (stN5.stepRouted 0 codec23 C (.inr (.shareB 1 .arm))).2
    let stN7 := flushSharesNet 0 codec23 (List.finRange 3) stN6
    let stN8 := (stN7.stepRouted 0 codec23 C (.inr (.shareB 0 .deliver))).2
    let stN9 := (stN8.stepRouted 0 codec23 C (.inr (.shareB 1 .deliver))).2
    let p10 := stepPartyCheckPure 0 params23 g23 codec23 0 p1.1 stN9
    let p11 := stepPartyCheckPure 0 params23 g23 codec23 1 p10.1 p10.2
    let stN12 := (p11.2.stepRouted 0 codec23 C (.inl (2, .sendComplain true))).2
    let stN13 := (stN12.stepRouted 0 codec23 C (.inr (.complainB 0 .finalize))).2
    let stN14 := (stN13.stepRouted 0 codec23 C (.inr (.complainB 1 .finalize))).2
    let stN15 := (stN14.stepRouted 0 codec23 C
      (.inr (.complainB 2 (.corruptBroadcast (some true))))).2
    let stN16 := (stN15.stepRouted 0 codec23 C (.inr (.complainB 0 (.deliver 0)))).2
    let stN17 := (stN16.stepRouted 0 codec23 C (.inr (.complainB 1 (.deliver 0)))).2
    let stN18 := (stN17.stepRouted 0 codec23 C (.inr (.complainB 2 (.deliver 0)))).2
    let p19 := stepDealerResolvePure 0 params23 codec23 p11.1 stN18
    let stN20 := (p19.2.stepRouted 0 codec23 C (.inr (.complainB 0 (.deliver 1)))).2
    let stN21 := (stN20.stepRouted 0 codec23 C (.inr (.complainB 1 (.deliver 1)))).2
    let stN22 := (stN21.stepRouted 0 codec23 C (.inr (.complainB 2 (.deliver 1)))).2
    let stN23 := (stN22.stepRouted 0 codec23 C (.inr (.resolveB .finalize))).2
    let stN24 := (stN23.stepRouted 0 codec23 C (.inr (.resolveB (.deliver 1)))).2
    let p25 := stepFinishDealPure 0 params23 g23 codec23 1 p19.1 stN24
    p10.1.checked 0 = true ∧
      p11.1.checked 1 = true ∧
      p19.1.dealerResolved = true ∧
      p25.1.dealOut 1 = some true ∧
      p25.1.partyView 1 = some .dealt := by
  intro C r st0 stN0 p1 stN2 stN3 stN4 stN5 stN6 stN7 stN8 stN9 p10 p11 stN12 stN13 stN14 stN15
    stN16 stN17 stN18 p19 stN20 stN21 stN22 stN23 stN24 p25
  have hchk0 : p10.1.checked 0 = true ∧ (p10.2.complainBcast 0).submitted = some false := by
    simp [p10, stepPartyCheckPure, p1, stepDealerWithRand, sendSharesNet, shareDom,
      Option.isNone, r, C, st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3,
      stN2, flushSharesNet, List.finRange, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor, Option.map,
      codec23.dec_enc, Shamir.Feldman.verifyShare_commit]
  have hchk1 : p11.1.checked 1 = true ∧ (p11.2.complainBcast 1).submitted = some false := by
    simp [p11, stepPartyCheckPure, p10, p1, stepDealerWithRand, sendSharesNet, shareDom,
      Option.isNone, r, C, st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3,
      stN2, flushSharesNet, List.finRange, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor, Option.map,
      codec23.dec_enc, Shamir.Feldman.verifyShare_commit]
  have hres : p19.1.dealerResolved = true := by
    simp [p19, stepDealerResolvePure, p11, stepPartyCheckPure, p10, p1, stepDealerWithRand,
      sendSharesNet, shareDom, Option.isNone, st0, stN0, VSSNetState.init, C, r, stN18, stN17,
      stN16, stN15, stN14, stN13, stN12, stN9, stN8, stN7, stN6, stN5, stN4, stN3, stN2,
      flushSharesNet, SmtState.input, SmtState.backdoor, codec23.dec_enc,
      Shamir.Feldman.verifyShare_commit, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, Option.map, pollComplainMap, hasComplaint, List.finRange,
      Fin.forall_fin_succ]
  have hfin : p25.1.dealOut 1 = some true ∧ p25.1.openOut 1 = none := by
    simp [p25, stepFinishDealPure, finishDealOfReplies, validResMap, p19, stepDealerResolvePure,
      C, r, stN24, stN23, stN22, stN21, stN20, stN18, stN17, stN16, stN15, stN14, stN13, stN12,
      p11, stepPartyCheckPure, p10, p1, stepDealerWithRand, sendSharesNet, shareDom, Option.isNone,
      st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3, stN2, flushSharesNet,
      SmtState.input, SmtState.backdoor, codec23.dec_enc, Shamir.Feldman.verifyShare_commit,
      VSSNetState.stepRouted, routedPure, routeNet, VSSNetState.onInput, VSSNetState.onBackdoor,
      BroadcastState.onInput, BroadcastState.onBackdoor, Option.map, pollComplainMap, hasComplaint,
      List.finRange, Fin.forall_fin_succ]
  refine ⟨?_, hchk1.1, hres, hfin.1, ?_⟩
  · simpa [p19, stepDealerResolvePure] using hchk0.1
  · simp [VSSHybridState.partyView, hfin.1, hfin.2]

private theorem negative_protocol_and_subroutine_boundaries (κ : ℕ) :
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ {0}
    let stNAbort := ((((stN0.stepRouted 0 codec23 {0}
      (.inr (.commitB (.corruptBroadcast none)))).2).stepRouted 0 codec23 {0}
      (.inr (.commitB (.deliver 1)))).2)
    (stN0.onInput 0 codec23 1 (.sendShare 0 [])).2 = stN0 ∧
      (stN0.onInput 0 codec23 1 (.sendCommit fun _ => 0)).2 = stN0 ∧
      (stepPartyCheckPure 0 params23 g23 codec23 1 st0 stN0).1.checked 1 = false ∧
      (stepOpenPure 0 params23 codec23 1 { st0 with openReq := fun _ => true } stN0).1.openSent 1 =
        false ∧
      (stepFinishDealPure 0 params23 g23 codec23 1 st0 stNAbort).1.partyView 1 =
        some .aborted := by
  intro st0 stN0 stNAbort
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [stepFinishDealPure, st0, stNAbort, VSSNetState.stepRouted, routedPure, routeNet,
    VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
    BroadcastState.onBackdoor, Option.map, VSSHybridState.partyView, stN0, VSSNetState.init]

private theorem invalid_resolution_forces_abort :
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let compl : Fin 3 → Option Bool := Function.update (fun _ => some false) 1 (some true)
    let badRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1 + 1) else none
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let st1 := finishDealOfReplies params23 g23 1 st0 C_vec compl
      (some (.resolveOut (.delivered (some badRes))))
    st1.dealOut 1 = some false ∧ st1.partyView 1 = some .aborted := by
  intro r C_vec compl badRes st0 st1
  have hbad : ¬ Shamir.Feldman.verifyShare params23 g23 C_vec 1
      (Shamir.share params23 r 4 1 + 1) := by
    intro hv
    have hgood := Shamir.Feldman.verifyShare_commit params23 g23 r 4 1
    have hsm : (Shamir.share params23 r 4 1 + 1) • g23 = (Shamir.share params23 r 4 1) • g23 :=
      hv.trans hgood.symm
    have heq := schnorrGroups.smul_generator_injective d23 hsm
    simp at heq
  have hval : validResMap params23 g23 C_vec compl badRes = false := by
    simp [validResMap, List.finRange, compl, badRes, hbad]
  refine ⟨?_, ?_⟩ <;> simp [st1, st0, finishDealOfReplies, hval, VSSHybridState.partyView]

end CslibFrontierTests.Crypto.UCVSS
