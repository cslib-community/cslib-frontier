/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for Two-Party `fAuthGMWWord 2` over Bit OT

`AuthGMWFromHComMul.AuthGMW2WordOfBitOT` emulates `(fAuthGMWWord 2 cap).toProtocol` by
`authGMW2WordProtocolOfBitOT cap` directly over 1-out-of-2 bit OT (`fot Bool`, including
`(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT inside `hCom2BitOTWordProtocol`), into the
uncapped target `authGMW2Target`, which imposes no `Computational.ExecCap` on the untruncated
ideal execution (`#10521`). This module restates the emulation into the
`Computational.Profile.execCut` target `authGMWExecCutTarget 2 cap control` (reused and publicly
re-exported from `AuthGMWMultiParty.AuthGMWExecCut`) and certifies that both untruncated closed
executions have uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Every routed reply of `fAuthGMWWord 2 cap` encodes in at
  most `authGMWDummyReplyBound 2` bits, so `protocolCap_fAuthGMWWord` and
  `execCap_fAuthGMWWord_of_cost` (reused from `AuthGMWMultiParty.AuthGMWExecCut`) discharge full
  ideal-side `Computational.ExecCap` for every `cap : ℕ → ℕ` and every strict-PPT simulator
  against any environment with a uniform polynomial-time computable unary
  `WordInterface.requestCost` bound, and `tests_authGMWExecCutTarget_iff` reduces target admission
  to strict PPT of the environment together with `Computational.AdversaryCap`.
* **Simulator request cost.** In `authGMW2SimWord cap`, party queries and `fHComMul` subroutine
  queries emit zero ideal-network calls, while each outer `AGMWNetQ` activation emits at most three
  calls to `authGMWIdealNetPort 2` of total `WordInterface.requestCost` at most
  `4 * |q| + 64`. Because `hybridSim` forwards inner bit-OT `fHComMul` subroutine traffic strictly
  through the zero-cost subroutine branch of `authGMW2SimWord cap`, both
  `adversaryRequestCostBounded_authGMW2SimWord` and
  `adversaryRequestCostBounded_authGMW2WordSimOfBitOT` hold for every capacity schedule
  `cap : ℕ → ℕ` with no computability or growth hypothesis on `cap`.
* **Environment restriction and `C = {1}` closure.** Because a strict-PPT certificate bounds a
  reply only relative to the request and stored state, an environment feeding replies back as
  requests can double their length per round. The simulator-, adversary-, protocol-, and
  corruption-set-independent source profile `authGMW2WordOfBitOTExecCutSource` therefore retains
  `SteadyAdversaryAdmissible` and restricts environments to those with a polynomial-time computable
  unary bound on their total `WordInterface.requestCost`. Under this bound (and the resulting
  real- and ideal-side reply caps), the absorbed strict-PPT environment `absorbAdversary C A Z`
  matches a multi-tape PTM simulation with polynomially bounded total call count (including private
  coins) on both executions, discharging the call-budget premise of
  `advantage_authGMW2WordProtocolOfBitOT_dummy_le` at `C = {1}` without any extra `C`- or
  `A`-dependent condition in the source profile.
* **Real `ExecCap` and closed output PPT.** On the real side,
  `execCap_authGMW2WordProtocolOfBitOT_of_cost` and `isPPT_real_exec_authGMW2WordOfBitOT_execCut`
  require only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (not
  `SteadyAdversaryAdmissible`), transporting the environment's request-cost bound via
  `hasPolyRequestCost_absorbAdversary` and applying `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `authGMW2WordProtocolOfBitOT_isPPT`.

The protocol and simulators are unchanged from `AuthGMWFromHComMul.AuthGMW2WordOfBitOT`, so the
pointwise distinguishing advantage remains bounded by `authGMW2OfBitOTTotalErr cap κ q` (and by
`authGMW2OfBitOTErr cap κ` whenever `C ≠ {1}`, tightening to
`mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` when `(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.
The remaining restrictions are:

* **Synchronous barrier (`_of_syncBarrier`).** Inherited from `authGMW2HybridWord`, the protocol
  retains the monolithic `AGMWNetQ.finalizeWire` activation (reading both honest parties'
  uncommunicated `wireCmd` lists, skipping corrupted parties, and marking honest ready logs in one
  step) and `Finset.Nonempty`-gated `AGMWNetQ.abort`. All witness and emulation theorems carry the
  `_of_syncBarrier` suffix.
* **Hybrid functionality and inline channels (`#1212`).** The only remaining ideal subroutine is
  `fot Bool` (across nested dynamic-SID sessions, plus `(fot Bool).embedPair 1 0 _` for `1 → 0`
  bit OT; no OT reversal and no ideal commitment or string-OT hybrid remains). Authenticated
  channels in `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modelled inline, and
  challenge deliveries in the committed-AND and committed-multiplication layers accept
  adversary-supplied bit lists.
* **Adversaries (`#5293`).** `authGMW2WordOfBitOTExecCutSource` retains
  `SteadyAdversaryAdmissible` from `authGMW2OfBitOTSource` (`dummyAdversary` is covered directly
  by `authGMW2OfBitOTSource_eligible_dummy` and the dummy witness, while
  `execCap_authGMW2WordProtocolOfBitOT_of_cost` and `isPPT_real_exec_authGMW2WordOfBitOT_execCut`
  require only `Adversary.IsPPT` and `AdversaryRequestCostBounded`).
* **Environments (`#10521`).** The uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of oracle replies, not only reachable ones, excluding environments with
  unbounded reply feedback that `authGMW2OfBitOTSource` admits.
* **Capacity schedule and auxiliary input.** Reused `protocolCap_fAuthGMWWord`,
  `tests_authGMWExecCutTarget_iff`, and `execCap_fAuthGMWWord_of_cost`, as well as
  `adversaryRequestCostBounded_authGMW2SimWord` and
  `adversaryRequestCostBounded_authGMW2WordSimOfBitOT`, hold for arbitrary `cap : ℕ → ℕ` (including
  super-polynomial `cap κ = 2 ^ κ` and `cap κ = 2 ^ 2 ^ κ`). The real-side cap, witnesses,
  emulation, and closed-execution PPT theorems require `ComputableInPolyTime cap encUnary encUnary`
  (inherited from `authGMW2WordProtocolOfBitOT_isPPT`, matching the bit-OT string width).
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice. `authGMW2WordOfBitOTExecCutSource` is `noncomputable` (inheriting from
  `authGMW2OfBitOTRealNetPort`), while `authGMW2WordProtocolOfBitOT` and `authGMW2WordSimOfBitOT`
  remain unchanged from `AuthGMW2WordOfBitOT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2WordOfBitOTExecCutSource`: `authGMW2OfBitOTSource` with its
  tester predicate replaced by a simulator-, adversary-, protocol-, and corruption-set-independent
  polynomial-time computable unary `WordInterface.requestCost` bound on the environment (pairing
  with `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget` re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `adversaryRequestCostBounded_authGMW2SimWord`,
  `adversaryRequestCostBounded_authGMW2WordSimOfBitOT`: ideal-network request-cost bounds for
  arbitrary `cap : ℕ → ℕ`.
* `execCap_authGMW2WordProtocolOfBitOT_of_cost`: real-side execution cap requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` (reusing `execCap_fAuthGMWWord_of_cost` on
  the ideal side).
* `authGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `authGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`: `Profile.execCut` witnesses
  and `Computational.EmulatesOn` for `(fAuthGMWWord 2 cap).toProtocol` directly over `fot Bool`.
* `isPPT_ideal_exec_authGMW2WordOfBitOT_execCut`,
  `isPPT_real_exec_authGMW2WordOfBitOT_execCut`: uniform closed strict-PPT output laws for the
  untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `authGMW2OfBitOTSource control` with its tester
predicate replaced by a uniform polynomial-time computable unary `WordInterface.requestCost` bound
on `WordInterface.exec (authGMWPartyPort 2) control`, whatever replies the environment receives
(`#10521`, `#5293`). The condition mentions neither the adversary, simulator, protocol, nor
corruption set. -/
@[expose] noncomputable def authGMW2WordOfBitOTExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R :=
  { authGMW2OfBitOTSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Simulator request-cost bounds -/

private abbrev agmw2IdealReqCost :
    ℕ ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2) → ℕ :=
  (WordInterface.net (authGMWIdealNetPort 2)).requestCost

private theorem length_encFin2_le (i : Fin 2) : (encFinEnum (Fin 2) i).length ≤ 1 := by
  fin_cases i <;> decide

private def agmwIdealBackPayloadLen : AuthGMWBackQ 2 → ℕ
  | .queryWire w op | .deliverWire w op => 2 * (encNat w).length + (encAuthGMWWireOp 2 op).length
  | .queryOpen w _ | .deliverOpen w _ => 2 * (encNat w).length
  | .abort => 0

private theorem length_agmwIdealBack_le (bq : AuthGMWBackQ 2) :
    ((authGMWIdealNetPort 2).query (.inr bq)).length ≤ agmwIdealBackPayloadLen bq + 12 := by
  cases bq with
  | abort =>
    change (true :: (authGMWBackPort 2).query _).length ≤ _
    rw [authGMWBackPort_query_apply]
    simp only [authGMWBackQEquiv, Equiv.coe_fn_mk, agmwIdealBackPayloadLen, encSilentOption_none]
    decide
  | queryWire w op | deliverWire w op =>
    change (true :: (authGMWBackPort 2).query _).length ≤ _
    rw [authGMWBackPort_query_apply]
    simp only [authGMWBackQEquiv, Equiv.coe_fn_mk, agmwIdealBackPayloadLen, encAuthGMWWireOp]
    enc_len [encSilentOption_some]
  | queryOpen w r | deliverOpen w r =>
    have hr := length_encFin2_le r
    change (true :: (authGMWBackPort 2).query _).length ≤ _
    rw [authGMWBackPort_query_apply]
    simp only [authGMWBackQEquiv, Equiv.coe_fn_mk, agmwIdealBackPayloadLen]
    enc_len [encSilentOption_some]

private theorem length_agmwIdealParty_corruptVote_le (hm : HComMulWordState) (j : Fin 2)
    (w : ℕ) (op : AuthGMWWireOp 2) :
    ((authGMWIdealNetPort 2).query (.inl (j, agmwCorruptVoteWord hm j w op))).length ≤
      2 * (encNat w).length + (encAuthGMWWireOp 2 op).length + 20 := by
  have hj := length_encFin2_le j
  cases op with
  | input owner =>
    have ho := length_encFin2_le owner
    have hb : (encBool (if j = owner then
        ((hm.hcomAnd.hcom.bank j).bits.lookup (agmwSlotShare w)).getD false else false)).length =
        1 := by cases (if j = owner then _ else _) <;> rfl
    dsimp only [agmwCorruptVoteWord]
    change (false :: encProd (encFinEnum (Fin 2)) (authGMWInputPort 2).query _).length ≤ _
    rw [List.length_cons, length_encProd, authGMWInputPort_query_apply]
    simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
    enc_len [hb]
  | gate g =>
    have hop : (encAuthGMWGateOp g).length ≤ (encAuthGMWWireOp 2 (.gate g)).length := by
      change _ ≤ (encSum (encFinEnum (Fin 2)) encAuthGMWGateOp (.inr g)).length
      enc_len
    change (false :: encProd (encFinEnum (Fin 2)) (authGMWInputPort 2).query
      (j, .gate w g)).length ≤ _
    rw [List.length_cons, length_encProd, authGMWInputPort_query_apply]
    simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
    enc_len

private theorem length_agmwIdealParty_open_le (i : Fin 2) (w : ℕ) (r : Fin 2) :
    ((authGMWIdealNetPort 2).query (.inl (i, .openTo w r))).length ≤ 2 * (encNat w).length + 14 ∧
      ((authGMWIdealNetPort 2).query (.inl (i, .queryOpen w))).length ≤
        (encNat w).length + 14 := by
  have hi := length_encFin2_le i
  have hr := length_encFin2_le r
  constructor <;>
    · change (false :: encProd (encFinEnum (Fin 2)) (authGMWInputPort 2).query _).length ≤ _
      rw [List.length_cons, length_encProd, authGMWInputPort_query_apply]
      simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
      enc_len

private theorem isCostBounded_qBack_bind {α : Type} (bq : AuthGMWBackQ 2)
    {k : AuthGMWBackR 2 → ProbOracleComp AGMWIdealNetSpec α} {m B : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded agmw2IdealReqCost (k r) m)
    (hq : ((authGMWIdealNetPort 2).query (.inr bq)).length + 1 + m ≤ B) :
    OracleComp.IsCostBounded agmw2IdealReqCost (qAGMWIdealBack bq >>= k) B := by
  rw [qAGMWIdealBack, bind_assoc]
  refine ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr bq))).bind fun r => ?_).mono hq
  rcases r with _ | br <;> simpa only [pure_bind] using hk _

private theorem isCostBounded_qParty_bind {α : Type} (i : Fin 2) (x : AuthGMWInput 2)
    {k : Option AuthGMWOutput → ProbOracleComp AGMWIdealNetSpec α} {m B : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded agmw2IdealReqCost (k r) m)
    (hq : ((authGMWIdealNetPort 2).query (.inl (i, x))).length + 1 + m ≤ B) :
    OracleComp.IsCostBounded agmw2IdealReqCost (qAGMWIdealParty i x >>= k) B := by
  rw [qAGMWIdealParty, bind_assoc]
  refine ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (i, x)))).bind fun r => ?_).mono hq
  rcases r with out | _ <;> simpa only [pure_bind] using hk _

private theorem isCostBounded_party_then_back {α : Type} (i : Fin 2) (x : AuthGMWInput 2)
    (bq : AuthGMWBackQ 2) {k : AuthGMWBackR 2 → ProbOracleComp AGMWIdealNetSpec α} {B : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded agmw2IdealReqCost (k r) 0)
    (hq : ((authGMWIdealNetPort 2).query (.inl (i, x))).length +
      ((authGMWIdealNetPort 2).query (.inr bq)).length + 2 ≤ B) :
    OracleComp.IsCostBounded agmw2IdealReqCost
      ((qAGMWIdealParty i x >>= fun _ => pure ()) >>= fun _ => qAGMWIdealBack bq >>= k) B :=
  ((isCostBounded_qParty_bind i x (fun _ => .pure _ 0) le_rfl).bind
    fun _ => isCostBounded_qBack_bind bq hk le_rfl).mono (by omega)

private def agmwNetQPayloadLen : AGMWNetQ → ℕ
  | .startWire _ w op | .finalizeWire w op => 2 * (encNat w).length + (encAuthGMWWireOp 2 op).length
  | .startOpen _ w _ | .sendOpen w _ | .finalizeOpen w _ => 2 * (encNat w).length
  | .initZero _ | .finishAndShare _ _ | .abort => 0

private theorem length_encAGMWNetQ_ge (q : AGMWNetQ) :
    agmwNetQPayloadLen q ≤ (encAGMWNetQ q).length := by
  cases q <;> simp only [agmwNetQPayloadLen] <;>
    first | exact Nat.zero_le _ | enc_len [encAGMWNetQ_apply, encAGMWNetQ_toSum]

private theorem isCostBounded_agmwSimNetWord (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    (sS : AGMWSimWordState) :
    OracleComp.IsCostBounded agmw2IdealReqCost (agmwSimNetWord c C q sS)
      (4 * (agmwNetPort.query q).length + 64) := by
  change OracleComp.IsCostBounded agmw2IdealReqCost _ (4 * (encAGMWNetQ q).length + 64)
  have hq := length_encAGMWNetQ_ge q
  cases q with
  | initZero _ | finishAndShare _ _ => exact .pure _ _
  | startWire i w op =>
    have hb := length_agmwIdealBack_le (.queryWire w op)
    dsimp only [agmwSimNetWord, agmwSimStartWireWord, agmwNetQPayloadLen, agmwIdealBackPayloadLen]
      at hq hb ⊢
    split_ifs
    · exact isCostBounded_qBack_bind _ (fun _ => .pure _ 0) (by omega)
    · exact .pure _ _
  | finalizeWire w op =>
    have hb := length_agmwIdealBack_le (.deliverWire w op)
    have hp0 := length_agmwIdealParty_corruptVote_le sS.hm 0 w op
    have hp1 := length_agmwIdealParty_corruptVote_le sS.hm 1 w op
    dsimp only [agmwSimNetWord, agmwSimFinalizeWireWord, agmwSubmitCorruptVoteWord,
      agmwNetQPayloadLen, agmwIdealBackPayloadLen] at hq hb ⊢
    split_ifs
    · exact isCostBounded_party_then_back _ _ _ (fun _ => .pure _ 0) (by omega)
    · exact isCostBounded_party_then_back _ _ _ (fun _ => .pure _ 0) (by omega)
    · simpa only [pure_bind] using isCostBounded_qBack_bind _ (fun _ => .pure _ 0) (by omega)
    · exact .pure _ _
  | startOpen i w r =>
    have hb := length_agmwIdealBack_le (.queryOpen w r)
    dsimp only [agmwSimNetWord, agmwSimStartOpenWord, agmwNetQPayloadLen, agmwIdealBackPayloadLen]
      at hq hb ⊢
    split_ifs
    · exact isCostBounded_qBack_bind _ (fun _ => .pure _ 0) (by omega)
    · exact .pure _ _
  | sendOpen w r =>
    have hb := length_agmwIdealBack_le (.deliverOpen w r)
    obtain ⟨hp1, hp2⟩ := length_agmwIdealParty_open_le r w r
    dsimp only [agmwSimNetWord, agmwSimSendOpenWord, agmwNetQPayloadLen, agmwIdealBackPayloadLen]
      at hq hb ⊢
    split_ifs
    · exact isCostBounded_qParty_bind _ _ (fun _ => isCostBounded_qBack_bind _ (fun _ =>
        isCostBounded_qParty_bind _ _ (fun _ => .pure _ 0) le_rfl) le_rfl) (by omega)
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
    · exact .pure _ _
  | finalizeOpen w r =>
    have hb := length_agmwIdealBack_le (.deliverOpen w r)
    have hp := (length_agmwIdealParty_open_le (1 - r) w r).1
    dsimp only [agmwSimNetWord, agmwSimFinalizeOpenWord, agmwNetQPayloadLen,
      agmwIdealBackPayloadLen] at hq hb ⊢
    split_ifs
    · exact isCostBounded_party_then_back _ _ _ (fun _ => .pure _ 0) (by omega)
    · simpa only [pure_bind] using isCostBounded_qBack_bind _ (fun _ => .pure _ 0) (by omega)
    · exact .pure _ _
  | abort =>
    have hb := length_agmwIdealBack_le .abort
    dsimp only [agmwSimNetWord, agmwSimAbortWord, agmwIdealBackPayloadLen] at hb ⊢
    split_ifs
    · exact .pure _ _
    · exact isCostBounded_qBack_bind _ (fun _ => .pure _ 0) (by omega)
    · exact .pure _ _

private def agmw2SimWordExtCost : AGMWRealQ → ℕ
  | .inr (.inl q) => 4 * (agmwNetPort.query q).length + 64
  | _ => 0

private theorem isCostBounded_authGMW2SimWord_handle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWRealQ) (sS : AGMWSimWordState) :
    OracleComp.IsCostBounded agmw2IdealReqCost (((authGMW2SimWord cap κ C).handle q).run sS)
      (agmw2SimWordExtCost q) := by
  rcases q with _ | (q | _)
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isCostBounded_agmwSimNetWord (cap κ) C q sS)
  · exact .pure _ _

private theorem polyBounded_linear_decode_len {Q R : Type} (port : WordPort Q R) :
    PolyBounded (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => 4 * (port.query (port.queryDecoder.decode x.2)).length + 64) := by
  let budget : PPTParam 2 → List Bool → ℕ := fun _ req =>
    4 * (port.query (port.queryDecoder.decode req)).length + 64
  have hB : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := port.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [budget]
  exact hB.polyBounded

/-- `authGMW2SimWord cap` satisfies `AdversaryRequestCostBounded` over
`(authGMWIdealNetPort 2, agmwRealNetPort)` for every capacity schedule `cap : ℕ → ℕ` (no
computability or growth assumption on `cap` is required): party queries and `fHComMul` subroutine
queries emit zero ideal-network calls, and each outer `AGMWNetQ` query emits at most three calls
whose total `requestCost` is linear in its encoded length. -/
theorem adversaryRequestCostBounded_authGMW2SimWord (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded (authGMWIdealNetPort 2) agmwRealNetPort (authGMW2SimWord cap) := by
  refine ⟨fun _ req =>
      4 * (agmwRealNetPort.query (agmwRealNetPort.queryDecoder.decode req)).length + 64,
    polyBounded_linear_decode_len agmwRealNetPort, fun p req sS =>
      (isCostBounded_authGMW2SimWord_handle cap p.secParam p.corrupted _ sS).mono ?_⟩
  dsimp only
  generalize agmwRealNetPort.queryDecoder.decode req = q
  rcases q with _ | (nq | _)
  · exact Nat.zero_le _
  · change 4 * (agmwNetPort.query nq).length + 64 ≤
      4 * (true :: false :: agmwNetPort.query nq).length + 64
    simp only [List.length_cons]
    omega
  · exact Nat.zero_le _

/-- `authGMW2WordSimOfBitOT cap` satisfies `AdversaryRequestCostBounded` over
`(authGMWIdealNetPort 2, authGMW2OfBitOTRealNetPort)` for every capacity schedule `cap : ℕ → ℕ`
(no computability or growth assumption on `cap` is required): party queries and inner bit-OT
`fHComMul` subroutine queries emit zero ideal-network calls, while outer `AGMWNetQ` queries
forward directly to `authGMW2SimWord cap`. -/
theorem adversaryRequestCostBounded_authGMW2WordSimOfBitOT (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded (authGMWIdealNetPort 2) authGMW2OfBitOTRealNetPort
      (authGMW2WordSimOfBitOT cap) := by
  refine ⟨fun _ req =>
      4 * (authGMW2OfBitOTRealNetPort.query
        (authGMW2OfBitOTRealNetPort.queryDecoder.decode req)).length + 64,
    polyBounded_linear_decode_len authGMW2OfBitOTRealNetPort, fun p req ⟨sSub, sOuter⟩ => ?_⟩
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret
      (isCostBounded_authGMW2SimWord_handle cap p.secParam p.corrupted) ?_ sOuter)
  dsimp only
  generalize authGMW2OfBitOTRealNetPort.queryDecoder.decode req = q
  rcases q with pq | (nq | subQ)
  · exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) agmw2SimWordExtCost)
        (.inr (.inl pq)))).bind fun _ => .pure _ 0).mono (Nat.zero_le _)
  · refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) agmw2SimWordExtCost)
        (.inr (.inr (.inl nq))))).bind fun _ => .pure _ 0).mono ?_
    change 4 * (agmwNetPort.query nq).length + 64 + 0 ≤
      4 * (true :: false :: agmwNetPort.query nq).length + 64
    simp only [List.length_cons]
    omega
  · refine ((OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) _).interpret
      (cost' := Sum.elim (fun _ => 0) agmw2SimWordExtCost) fun
        | .inl k => OracleComp.IsCostBounded.query
            (cost := Sum.elim (fun _ => 0) agmw2SimWordExtCost) (.inl k)
        | .inr rq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) agmw2SimWordExtCost)
              (.inr (.inr (.inr rq))))).mono (Nat.zero_le _)

/-! ### 3. Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment with a uniform polynomial-time computable unary
`WordInterface.requestCost` bound, the untruncated real execution of
`authGMW2WordProtocolOfBitOT cap` carries full `Computational.ExecCap` (`#10521`). -/
theorem execCap_authGMW2WordProtocolOfBitOT_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort control
      (authGMW2WordProtocolOfBitOT cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost,
    ((authGMW2WordProtocolOfBitOT_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort 2))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort control
        hAcost C Z hcost)⟩

/-! ### 4. Call-bounded PTM transfer for `C = {1}` under `ExecCap` -/

private theorem poly_envParam_le {f : EnvParam → ℕ} {c d κ r rB zB : ℕ} {z : List Bool}
    (hf : ∀ a, f a ≤ c * ((encEnvParam a).length + 1) ^ d) (hr : r ≤ rB) (hz : z.length ≤ zB) :
    f ⟨κ, r, z⟩ ≤ c * (2 * κ + 2 * rB + zB + 7) ^ d := by
  have hlen : (encEnvParam ⟨κ, r, z⟩).length ≤ 2 * κ + 2 * r + z.length + 6 := by
    enc_len [encEnvParam_apply, encEnvParamFields]
  exact (hf ⟨κ, r, z⟩).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

private theorem closeEval_runFrom_eq_runWith {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) (s : M.State) :
    Machine.closeEval (M.runFrom prog s) =
      ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) prog s := by
  rw [Machine.closeEval_runFrom_eq_interpret, ProbOracleComp.runWith_eq_run_interpret]
  refine congrArg (fun h => StateT.run (OracleComp.interpret (m := StateT M.State PMF) h prog) s)
    (funext fun q => funext fun t => ?_)
  rcases q with k | q
  · change Machine.closeEval (StateT.run (StateT.lift (ProbOracleComp.sample (.unifFin k))) t) =
      StateT.run (StateT.lift (ProbComp.unifOracle k)) t
    rw [StateT.run_lift, StateT.run_lift, Machine.closeEval_bind, Machine.closeEval_sample,
      ProbComp.eval_unifFin]
    simp only [Machine.closeEval_pure]
    rfl
  · rfl

private theorem runWith_lowerWith_of_repliesFitOn {ιE α : Type} {E : ιE → Type}
    {M : Machine OracleSpec.empty E} {iE : WordInterface E} {L : ℕ}
    {prog : ProbOracleComp E α} {s0 : M.State} {u : PUnit}
    (hfit : RepliesFitOn M WordInterface.empty iE 0 L (fun q => q.1.elim) prog s0 u) :
    let o := fun q t => Machine.closeEval ((M.handle q).run t)
    ProbOracleComp.runWith (iE.encodeOracle o) (ProbOracleComp.lowerWith iE L prog) s0 =
      ProbOracleComp.runWith o prog s0 := by
  intro o
  induction hfit with
  | pure a s0 _ =>
    change ProbOracleComp.runWith (iE.encodeOracle o) (ProbOracleComp.lowerWith iE L (pure a)) s0 =
      ProbOracleComp.runWith o (pure a) s0
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  | @coin k cont s0 _ _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (.unifFin k) >>= cont) := rfl
    rw [hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext ih)
  | @query q cont s0 u fits _ ih =>
    cases u
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    rw [hq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query, iE.encodeOracle_apply, iE.decodeQuery_request, PMF.bind_map,
      PMF.bind_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    have hm : (x, PUnit.unit) ∈ (ProbOracleComp.runWith (fun q => q.1.elim)
        (ProbOracleComp.lowerWith WordInterface.empty 0 ((M.handle q).run s0))
        PUnit.unit).support := by
      rw [runWith_lowerWith_empty]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    dsimp only [Function.comp_def, Prod.map_apply, id_eq]
    rw [List.take_of_length_le (fits _ hm), iE.decodeReply_reply]
    exact ih _ hm

private theorem mem_support_comp_handle {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {A : Machine I E} {P : Machine OracleSpec.empty I} {iI : WordInterface I} {b : ℕ}
    (hP : ∀ q r, (iI.reply q r).length ≤ b) {q : ιE} {sA : A.State} {sP : P.State}
    {oE : WordInterface.empty.Channel × List Bool → StateT PUnit PMF (List Bool)}
    {x : (E q × (A.comp P).State) × PUnit}
    (hx : x ∈ (ProbOracleComp.runWith oE (ProbOracleComp.lowerWith
      WordInterface.empty 0 (((A.comp P).handle q).run (sA, sP))) PUnit.unit).support) :
    ((x.1.1, x.1.2.1), x.1.2.2) ∈ (ProbOracleComp.runWith (iI.encodeOracle fun q s =>
      Machine.closeEval ((P.handle q).run s))
      (ProbOracleComp.lowerWith iI b ((A.handle q).run sA)) sP).support := by
  rcases x with ⟨⟨xr, xsA, xsP⟩, ⟨⟩⟩
  rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨r, sA', sP'⟩, h1, h2⟩ := hx
  change (r, sA', sP') ∈ (Machine.closeEval
    (Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP)).support at h1
  rw [Machine.closeEval_map, closeEval_runFrom_eq_runWith,
    ← ProbOracleComp.runWith_lowerWith_of_inv iI _ (fun _ => True)
      (fun q' _ _ y _ => ⟨hP q' y.1, trivial⟩) _ sP trivial, PMF.mem_support_map_iff] at h1
  obtain ⟨⟨⟨r', sA''⟩, sP''⟩, hy, hEq⟩ := h1
  exact ((Prod.mk.inj h2).1.symm.trans hEq.symm) ▸ hy

private theorem repliesFitOn_comp_of_global_inner {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    {A : Machine I E} {P : Machine OracleSpec.empty I} {iI : WordInterface I} {iE : WordInterface E}
    {b L : ℕ} (hP : ∀ q r, (iI.reply q r).length ≤ b) {prog : ProbOracleComp E α}
    {sA : A.State} {sP : P.State}
    (hfit : RepliesFitOn A iI iE b L
      (iI.encodeOracle fun q s => Machine.closeEval ((P.handle q).run s)) prog sA sP) :
    RepliesFitOn (A.comp P) WordInterface.empty iE 0 L (fun q => q.1.elim)
      prog (sA, sP) PUnit.unit := by
  induction hfit with
  | pure a sA sP => exact RepliesFitOn.pure (m := A.comp P) a (sA, sP) PUnit.unit
  | coin _ ih => exact .coin ih
  | @query q cont sA sP fits _ ih =>
    exact .query (fun _ hx => fits _ (mem_support_comp_handle hP hx))
      (fun _ hx => ih _ (mem_support_comp_handle hP hx))

private theorem isQueryBounded_ptm_runFrom {k : ℕ} {Control Op : Type} [DecidableEq Op]
    (M : MultiTapePTM k Bool Control Op) {inp : List Bool} :
    ∀ (fuel : ℕ) (cfg : MultiTapeMachine.Config k Bool Control Op inp),
      OracleComp.IsQueryBounded (M.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op w => ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
        fuel cfg) (2 * fuel)
  | 0, _ => by rw [MultiTapePTM.runFrom_zero]; exact OracleComp.IsCostBounded.pure _ 0
  | fuel + 1, cfg => by
    rw [MultiTapePTM.runFrom_succ]
    cases cfg.tapes.state with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some ctrl =>
      refine ((Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform Bool)).bind
        (m := 1 + 2 * fuel) fun coin => ?_).mono (by omega)
      cases M.tr ctrl cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
      | step _ _ _ => exact (isQueryBounded_ptm_runFrom M fuel _).mono (by omega)
      | query _ _ => exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind
          fun _ => isQueryBounded_ptm_runFrom M fuel _).mono (by omega)

private noncomputable def liftPTMProg {ιE : Type} {E : ιE → Type} (iE : WordInterface E) {k : ℕ}
    {Control : Type} (M_E : MultiTapePTM k Bool Control iE.Channel)
    (fuel : ℕ) (inp : List Bool) : ProbOracleComp E Bool :=
  Decoder.bool.decode <$> ProbOracleComp.simulate
    (fun cw : iE.Channel × List Bool =>
      iE.reply (iE.decodeQuery cw.1 cw.2) <$> ProbOracleComp.query (iE.decodeQuery cw.1 cw.2))
    (M_E.runOracle fuel inp)

private theorem eval_run_ptm_lift_eq {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {k : ℕ} {Control : Type} (M_E : MultiTapePTM k Bool Control iE.Channel)
    {fuel L : ℕ} {inp : List Bool} {prog : ProbOracleComp E Bool}
    (M : Machine OracleSpec.empty E)
    (hsim : ∀ (o : iE.Channel × List Bool → StateT M.State PMF (List Bool)) (s : M.State),
      ProbOracleComp.runWith o (encBool <$> ProbOracleComp.lowerWith iE L prog) s =
        ProbOracleComp.runWith o (M_E.runOracle fuel inp) s)
    (hfit : ∀ s ∈ M.init.eval.support,
      RepliesFitOn M WordInterface.empty iE 0 L (fun q => q.1.elim) prog s PUnit.unit) :
    (M.run prog).eval = (M.run (liftPTMProg iE M_E fuel inp)).eval := by
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  rw [closeEval_runFrom_eq_runWith, closeEval_runFrom_eq_runWith,
    ← runWith_lowerWith_of_repliesFitOn (hfit s hs)]
  have hlift : ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
        (liftPTMProg iE M_E fuel inp) s =
      (ProbOracleComp.runWith
        (iE.encodeOracle fun q t => Machine.closeEval ((M.handle q).run t))
        (M_E.runOracle fuel inp) s).map (Prod.map Decoder.bool.decode id) := by
    dsimp only [liftPTMProg]
    uc_norm [runWith_norm]
    refine congrArg (fun f => (ProbOracleComp.runWith f _ s).map _)
      (funext fun ⟨ch, w⟩ => funext fun t => by rw [iE.encodeOracle_apply]; rfl)
  rw [hlift, PMF.map_comp, ← hsim _ s, ProbOracleComp.runWith_map, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun ⟨b, _⟩ => by
    simp only [Function.comp_def, Prod.map_apply, Decoder.decode_enc])

private theorem close_authGMW2WordOfBitOT_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : HasPolyRequestCost (authGMWPartyPort 2) control Z) :
    Computational.Close (exec (authGMW2WordProtocolOfBitOT cap) A C Z)
      (exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2WordSimOfBitOT cap) A) C Z) := by
  have hE := hZ.absorbAdversary_of_reachable hA C
    ((hA.liftAdversary (party := authGMWPartyPort 2)).replyCapOn_of_cost C Z hcost)
  obtain ⟨cap₁, hcap₁, hfit₁⟩ :=
    (execCap_authGMW2WordProtocolOfBitOT_of_cost hcap hA hAcost C Z hcost).2
  obtain ⟨cap₂, hcap₂, hfit₂⟩ := ((authGMW2WordSimOfBitOT_isPPT hcap).liftAdversary
    (party := authGMWPartyPort 2)).replyCapOn_of_cost C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort control
      hAcost C Z hcost)
  obtain ⟨T, hTpoly, _, _, _, _, M_E, hME⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hE
  obtain ⟨c₁, d₁, h₁⟩ := hcap₁.polyBounded.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hcap₂.polyBounded.exists_le
  obtain ⟨cT, dT, hT⟩ := hTpoly.exists_le
  intro draw hdraw
  obtain ⟨cD, dD, hD⟩ := hdraw.length_le
  let bZ (κ : ℕ) := cD * (κ + 1) ^ dD
  let bL (κ : ℕ) := max (c₁ * (2 * κ + 2 * 0 + bZ κ + 7) ^ d₁)
    (c₂ * (2 * κ + 2 * authGMWDummyReplyBound 2 + bZ κ + 7) ^ d₂)
  let q (κ : ℕ) := 2 * (cT * (2 * κ + 2 * bL κ + bZ κ + 7) ^ dT)
  have hqPoly : PolynomiallyBounded q := by dsimp only [q, bL, bZ]; fun_prop
  refine negligible_of_le (negligible_authGMW2OfBitOTTotalErr hcap.polynomiallyBounded hqPoly)
    fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hzLen : z.length ≤ bZ κ := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hD κ z hz
  let L := max (cap₁ ⟨κ, 0, z⟩) (cap₂ ⟨κ, authGMWDummyReplyBound 2, z⟩)
  have hL : L ≤ bL κ := max_le_max (poly_envParam_le h₁ le_rfl hzLen)
    (poly_envParam_le h₂ le_rfl hzLen)
  have hTle : 2 * T ⟨κ, L, z⟩ ≤ q κ := Nat.mul_le_mul_left 2 (poly_envParam_le hT hL hzLen)
  let iE := WordInterface.exec (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort
  let E' : Environment 2 (AuthGMWInput 2) AuthGMWOutput _ _ := fun _ _ =>
    liftPTMProg iE M_E (T ⟨κ, L, z⟩) (encEnvParam ⟨κ, L, z⟩)
  have hreal : (exec (authGMW2WordProtocolOfBitOT cap) A C Z κ z).eval =
      (exec (authGMW2WordProtocolOfBitOT cap) (dummyAdversary 2 _ _) C E' κ z).eval := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_dummyAdversary]
    exact eval_run_ptm_lift_eq M_E (corruptRouter C (authGMW2WordProtocolOfBitOT cap κ C))
      (fun o s => (hME ⟨κ, L, z⟩ _ o s).1) fun s hs =>
        (hfit₁ ⟨κ, 0, z⟩ PUnit (fun q => q.1.elim) PUnit.unit s hs).mono_cap (le_max_left _ _)
  have hideal : (exec (fAuthGMWWord 2 cap).toProtocol
        (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z).eval =
      (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfBitOT cap) C E' κ z).eval := by
    rw [exec_compSim]
    refine eval_run_ptm_lift_eq M_E
      (execMachine (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfBitOT cap) κ C)
      (fun o s => (hME ⟨κ, L, z⟩ _ o s).1) fun ⟨sS, sF⟩ hs => ?_
    dsimp only [execMachine, Machine.comp] at hs
    supp_cases hs
    refine (repliesFitOn_comp_of_global_inner (b := authGMWDummyReplyBound 2) (fun rq r => by
        rcases rq with _ | _
        · exact (Nat.le_succ _).trans (length_authGMWIdealNetPort_reply_le 2 (.inl r))
        · exact length_authGMWIdealNetPort_reply_le 2 r)
      (hfit₂ ⟨κ, authGMWDummyReplyBound 2, z⟩ _ _ sF sS ‹_›)).mono_cap (le_max_right _ _)
  have hadv := advantage_authGMW2WordProtocolOfBitOT_dummy_le cap C E' κ (q κ) z
    (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isQueryBounded_simulate_withSamples
        (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
        (isQueryBounded_ptm_runFrom M_E _ _))).mono hTle)
  rwa [advantage, ← hreal, ← hideal] at hadv

/-! ### 5. Emulation into the execution-capped target -/

/-- Intermediate synchronous-barrier step of `#1212` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; static corruption `C : Finset (Fin 2)`,
pull-based word-port model directly over `fot Bool` with inline authenticated channels,
`authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated
`AGMWNetQ.abort`, `authGMW2WordOfBitOTExecCutSource`'s `SteadyAdversaryAdmissible` adversary class
`#5293` specialized here to `dummyAdversary`, and uniform polynomial-time unary
`WordInterface.requestCost` environment budget `#10521`): `authGMW2WordSimOfBitOT cap` simulates
`dummyAdversary` against `authGMW2WordProtocolOfBitOT cap` for `(fAuthGMWWord 2 cap).toProtocol`
across all four static corruption sets and carries full `Computational.ExecCap` into
`authGMWExecCutTarget 2 cap authGMW2OfBitOTRealNetPort`. -/
theorem authGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort
      (authGMW2WordOfBitOTExecCutSource authGMW2OfBitOTRealNetPort)
      (authGMWExecCutTarget 2 cap authGMW2OfBitOTRealNetPort)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
        (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR))
      (authGMW2WordSimOfBitOT cap) where
  eligible := ⟨authGMW2WordSimOfBitOT_isPPT hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_of_cost 2 cap (authGMW2WordSimOfBitOT_isPPT hcap) C Z hZ.2⟩
  close C Z hZ :=
    (close_authGMW2WordOfBitOT_of_cost hcap authGMW2OfBitOTSource_eligible_dummy.1
      authGMW2OfBitOTSource_eligible_dummy.2.requestCostBounded C Z hZ.1 hZ.2).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate synchronous-barrier step of `#1212` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; static corruption `C : Finset (Fin 2)`,
pull-based word-port model directly over `fot Bool` with inline authenticated channels,
`authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated
`AGMWNetQ.abort`, `SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time
unary `WordInterface.requestCost` environment budget `#10521`):
`compSim (authGMW2WordSimOfBitOT cap) A` simulates every
`authGMW2WordOfBitOTExecCutSource`-eligible adversary `A` against
`authGMW2WordProtocolOfBitOT cap` for `(fAuthGMWWord 2 cap).toProtocol` across all four static
corruption sets and carries full `Computational.ExecCap` into
`authGMWExecCutTarget 2 cap control`. -/
theorem authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2WordOfBitOTExecCutSource control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control
      (authGMW2WordOfBitOTExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (authGMW2WordSimOfBitOT cap) A) where
  eligible := ⟨isPPT_compSim_authGMW2WordSimOfBitOT hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fAuthGMWWord_of_cost 2 cap
    (isPPT_compSim_authGMW2WordSimOfBitOT hcap hA.2) C Z hZ.2⟩
  close C Z hZ := close_authGMW2WordOfBitOT_of_cost hcap hA.1 hA.2.requestCostBounded C Z hZ.1 hZ.2

/-- Intermediate synchronous-barrier step of `#1212` proving asymptotic `Computational.EmulatesOn`
(not unrestricted `Computational.Realizes`, `Computational.BoundedEmulation`, or ITM UC
[Canetti2020]; static corruption `C : Finset (Fin 2)`, pull-based word-port model directly over
`fot Bool` with inline authenticated channels, `authGMW2HybridWord`'s monolithic
`AGMWNetQ.finalizeWire` barrier and `Finset.Nonempty`-gated `AGMWNetQ.abort`,
`SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time unary
`WordInterface.requestCost` environment budget `#10521`): uniform strict-PPT emulation of
`(fAuthGMWWord 2 cap).toProtocol` by `authGMW2WordProtocolOfBitOT cap` into
`authGMWExecCutTarget 2 cap control`, for every static corruption set `C ∈ {∅, {0}, {1}, {0, 1}}`
and every control port. -/
theorem authGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2WordOfBitOTExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier hcap control hA⟩

/-! ### 6. Strict-PPT output laws of the untruncated executions -/

/-- Under `authGMW2WordOfBitOTExecCutSource` (synchronous-barrier / `fot Bool` model boundary of
`#1212`, `#10521`, `#5293`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `(fAuthGMWWord 2 cap).toProtocol` with
`compSim (authGMW2WordSimOfBitOT cap) A`. -/
theorem isPPT_ideal_exec_authGMW2WordOfBitOT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2WordOfBitOTExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : (authGMW2WordOfBitOTExecCutSource control).Tests (authGMWPartyPort 2) control A C Z) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 cap).toProtocol
      (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z) :=
  (authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier hcap control hA).isPPT_ideal_exec
    rfl (fun h => h.2) (WordPort.computable_partyIndex (authGMWInputPort 2))
    (fAuthGMWWord_isPPT 2 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hZ

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and any strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound (synchronous-barrier / `fot Bool` model boundary
of `#1212`, `#10521`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law
of the untruncated real execution of `authGMW2WordProtocolOfBitOT cap` with `A`. -/
theorem isPPT_real_exec_authGMW2WordOfBitOT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfBitOT cap) A C Z κ z) :=
  have hcaps := execCap_authGMW2WordProtocolOfBitOT_of_cost hcap hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort 2))
    (authGMW2WordProtocolOfBitOT_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
