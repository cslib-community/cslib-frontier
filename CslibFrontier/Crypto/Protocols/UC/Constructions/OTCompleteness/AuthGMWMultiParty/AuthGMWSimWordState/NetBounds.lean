/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Bounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Encoded-State Growth Constants, `init`, and `simNetWord` Bounds for `authGMWSimWord`

Defines the fixed-`n` growth slopes/constants and initial-size bounds for `authGMWSimWord`, proves
the initial encoded-state length bound (`length_encAuthGMWSimWordState_init_le`), and proves the
state-independent additive encoded-state growth bound (`length_simNetWord_le`) for the outer
`simNetWord` handler (#1212).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.simGrowthSlope`, `simGrowthConst`,
  `simInitLenBound`: fixed-`n` growth slope, growth constant, and initial-size bound.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.length_encAuthGMWSimWordState_init_le`: encoded
  length bound for `AuthGMWSimWordState.init`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.length_simNetWord_le`: state-independent
  additive state-growth bound for `simNetWord`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.length_encSimState`, `length_encMultiHCom`,
  `slen_mk3_le`: shared encoded-state length decomposition and component-combination lemmas.

## Scope and guarantees

All declarations live in this library's fixed-`n` (`[NeZero n]`), static-corruption, pull-based
word-port UC model (`Execution.lean`, `HetMultiSession.lean`, `PPT.lean`, #1212). No uniform
strict-PPT certificate for `authGMWSimWord` and no equivalence with interactive Turing machine UC
[Canetti2020] is claimed here.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

open Turing.MultiTapeTM Cslib.Probability
open AuthGMWSim (IdealNetSpec edgeParty edgeCorrupt isPivot pivot? qIdealParty qIdealBack
  forCorrupt)
open AuthGMWWordState (HybridState PartyState PubState WireState SacState OpenState
  encWireState encWireState_apply encWireStateFields encSacState encSacState_apply encSacStateFields
  encOpenState encOpenState_apply encOpenStateFields encPartyState encPartyState_apply
  encPartyStateFields encPubState encPubState_apply encPubStateFields encHybridState
  encHybridState_apply encHybridStateFields wireOpAsInput wireOpAsAnd wireOpAsAnd_wireCmdAt_lt
  slotLenBound)

/-! ### Growth, initial-size, and request-cost constants -/

/-- Linear slope (in the decoded request length) of `authGMWSimWord`'s additive encoded-state
growth and step reply bound. -/
@[expose] def simGrowthSlope (n : ℕ) : ℕ :=
  131072 * (pairCount n + n + 1)

/-- Per-activation additive constant (independent of the current state and `PPTParam.replyBound`,
polynomial in `(κ, cap κ)` via `slotLenBound`) of `authGMWSimWord`'s encoded-state growth and
step reply bound. -/
@[expose] def simGrowthConst (n κ c : ℕ) : ℕ :=
  1048576 * (pairCount n + n + 1) * (n + slotLenBound n κ c + 1)

/-- Upper bound on `(encAuthGMWSimWordState n (init n κ c C)).length`. -/
@[expose] def simInitLenBound (n κ c : ℕ) : ℕ :=
  512 * (pairCount n + 1) * (slotLenBound n κ c + 1) + 512 * n + 256

local macro "enc_netq" : tactic =>
  `(tactic| enc_len [encAuthGMWNetQ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    authGMWNetQEquiv, Equiv.coe_fn_mk])

/-! ### Exact encoded-state length formulas and `init` bound -/

/-- Bit-length decomposition of `encAuthGMWSimWordState`. -/
theorem length_encSimState {n : ℕ} (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n s).length =
      2 * (encHybridState n s.st).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) s.pivotSacD).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) s.pivotSacV).length +
      2 * (encList (encProd (encProd encNat (encFinEnum (Fin n))) encBool) s.pivotOpenD).length +
      2 * (encMultiHComWordState s.mh).length +
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + 5 := by
  enc_len [encAuthGMWSimWordState_apply, encAuthGMWSimWordStateFields]

private theorem length_encWire {n : ℕ} (ws : WireState n) :
    (encWireState n ws).length =
      2 * (encList (encProd encNat (encAuthGMWWireOp n)) ws.wireCmd).length +
      2 * (encList (encProd encNat encBool) ws.inputVal).length +
      2 * (encBool ws.zeroCommitted).length +
      2 * (encList encNat ws.started).length +
      2 * (encList (encProd encNat encBool) ws.share).length +
      2 * (encList (encProd encNat encBool) ws.locAnd).length +
      2 * (encList (encProd encNat (encFinFn n encBool)) ws.crossShare).length +
      (encList encNat ws.ready).length + 7 := by
  enc_len [encWireState_apply, encWireStateFields]

private theorem length_encSac (sc : SacState) :
    (encSacState sc).length =
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.mask).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.prod).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.coin).length +
      2 * (encList (encProd encNat encNat) sc.coinOpened).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.dOpen).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.vOpen).length +
      (encList (encProd encNat encNat) sc.verified).length + 6 := by
  enc_len [encSacState_apply, encSacStateFields]

private theorem length_encOpen {n : ℕ} (os : OpenState n) :
    (encOpenState n os).length =
      2 * (encList (encProd encNat (encFinEnum (Fin n))) os.openVote).length +
      2 * (encList (encProd encNat (encFinEnum (Fin n))) os.openStarted).length +
      2 * (encList (encProd encNat (encFinEnum (Fin n))) os.openSent).length +
      2 * (encList (encProd encNat encBool) os.opened).length +
      (encBool os.aborted).length + 4 := by
  enc_len [encOpenState_apply, encOpenStateFields]

private theorem length_encParty {n : ℕ} (p : PartyState n) :
    (encPartyState n p).length =
      2 * (encWireState n p.wire).length +
      2 * (encList (encProd (encAuthGMWSyncKey n) encBool) p.syncMask).length +
      2 * (encList (encAuthGMWSyncKey n) p.syncVerified).length +
      2 * (encSacState p.sac).length +
      (encOpenState n p.openSt).length + 4 := by
  enc_len [encPartyState_apply, encPartyStateFields]

private theorem length_encPub {n : ℕ} (pub : PubState n) :
    (encPubState n pub).length =
      2 * (encList (encProd (encAuthGMWSyncKey n) encBool) pub.syncChallenge).length +
      2 * (encList (encProd (encAuthGMWSyncKey n) encBool) pub.syncResponse).length +
      (encList (encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n))))
        pub.openReady).length + 2 := by
  enc_len [encPubState_apply, encPubStateFields]

private theorem length_encHybrid {n : ℕ} (st : HybridState n) :
    (encHybridState n st).length =
      2 * (encFinFn n (encPartyState n) st.party).length + (encPubState n st.pub).length + 1 := by
  enc_len [encHybridState_apply, encHybridStateFields]

/-- Bit-length decomposition of `encMultiHComWordState`. -/
theorem length_encMultiHCom (mh : MultiHComWordState) :
    (encMultiHComWordState mh).length =
      2 * (encNat mh.cap).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) mh.bits).length +
      2 * (encList (encProd encNat (encProd encNat encNat)) mh.comDelivered).length +
      2 * (encList (encProd (encProd encNat (encList encNat)) encBool) mh.opened).length +
      2 * (encList (encProd encNat (encProd (encList encNat) encNat)) mh.openDelivered).length +
      (encList encNat mh.aborted).length + 5 := by
  enc_len [encMultiHComWordState_apply, encMultiHComWordStateFields]

private theorem length_encBoolRow {n : ℕ} (f : Fin n → Bool) :
    (encFinFn n encBool f).length = 3 * n := by
  rw [length_encFinFn]; simp [Nat.mul_comm]

/-- Encoded length of `AuthGMWSimWordState.init n κ c C` is bounded by `simInitLenBound n κ c`. -/
theorem length_encAuthGMWSimWordState_init_le (n κ c : ℕ) (C : Finset (Fin n)) :
    (encAuthGMWSimWordState n (init n κ c C)).length ≤ simInitLenBound n κ c := by
  have hm : (encNat (mpGMWMultiStride n κ * c)).length ≤ slotLenBound n κ c :=
    Nat.le_add_right _ _
  have hp : (encNat (1 + mpGMWPairStride κ * c)).length ≤ slotLenBound n κ c :=
    Nat.le_add_left _ _
  have hst : (encHybridState n ({} : HybridState n)).length ≤ 170 * n + 8 := by
    have h0 : (encPartyState n ({} : PartyState n)).length ≤ 40 := by
      enc_len [length_encParty, length_encWire, length_encSac, length_encOpen, encList_nil]
    have hp0 : (encPubState n ({} : HybridState n).pub).length = 2 := by
      change (encPubState n ({} : PubState n)).length = 2
      enc_len [length_encPub, encList_nil]
    rw [length_encHybrid, length_encFinFn]
    have hsum : ∑ i : Fin n, (2 * (encPartyState n (({} : HybridState n).party i)).length + 1) ≤
        81 * n := by
      rw [show (∑ i : Fin n, (2 * (encPartyState n (({} : HybridState n).party i)).length + 1)) =
          n * (2 * (encPartyState n ({} : PartyState n)).length + 1) by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]]
      exact (Nat.mul_le_mul_left n (by omega :
        2 * (encPartyState n ({} : PartyState n)).length + 1 ≤ 81)).trans_eq (Nat.mul_comm n 81)
    omega
  have hmh : (encMultiHComWordState (MultiHComWordState.init (mpGMWMultiStride n κ * c))).length ≤
      2 * slotLenBound n κ c + 5 := by
    rw [length_encMultiHCom]; dsimp only [MultiHComWordState.init]
    simp only [encList_nil, List.length_nil]; omega
  have hhm : (encFinFn (pairCount n) encHComMulWordState
      (fun e => HComMulWordState.init (1 + mpGMWPairStride κ * c) (edgeCorrupt C e))).length ≤
      pairCount n * (32 * slotLenBound n κ c + 225) := by
    have hhm0 : (encFinFn (pairCount n) encHComMulWordState
        (fun e => HComMulWordState.init (1 + mpGMWPairStride κ * c) (edgeCorrupt C e))).length ≤
        pairCount n * (2 * (16 * slotLenBound n κ c + 112) + 1) := by
      refine length_encFinFn_le (pairCount n) encHComMulWordState _ fun e => ?_
      rw [length_encHComMulWordState]
      have hba : (encHComAndWordState
          (HComAndWordState.init (1 + mpGMWPairStride κ * c))).length ≤
          16 * slotLenBound n κ c + 80 := by
        enc_len [HComAndWordState.init, HCom2WordState.init, HComWordState.init,
          encHComAndWordState_apply, encHComAndWordStateFields, encHCom2WordState_apply,
          encHCom2WordStateFields, encHComWordState_apply, encHComWordStateFields]
      have hfm : (encMulFlagsWord ({} : MulFlagsWord)).length ≤ 8 := by decide
      dsimp only [HComMulWordState.init]; enc_len
    exact hhm0.trans_eq (by ring)
  have hmul : pairCount n * (32 * slotLenBound n κ c + 225) ≤
      512 * (pairCount n + 1) * (slotLenBound n κ c + 1) := by nlinarith only []
  rw [length_encSimState]; dsimp only [init]
  simp only [encList_nil, List.length_nil, mul_zero, add_zero]
  unfold simInitLenBound; nlinarith

/-! ### Component state-growth helpers -/

private theorem le_add_zero (a : ℕ) : a ≤ a + 0 := Nat.le_add_right a 0

/-- Combines component length increments on `st`, `mh`, and `hm` into an `encAuthGMWSimWordState`
bound. -/
theorem slen_mk3_le {n : ℕ} (s : AuthGMWSimWordState n) (st' : HybridState n)
    (mh' : MultiHComWordState) (hm' : PairMapWord n) {dSt dMH dHM : ℕ}
    (hSt : (encHybridState n st').length ≤ (encHybridState n s.st).length + dSt)
    (hMH : (encMultiHComWordState mh').length ≤ (encMultiHComWordState s.mh).length + dMH)
    (hHM : (encFinFn (pairCount n) encHComMulWordState hm').length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + dHM) :
    (encAuthGMWSimWordState n { s with st := st', mh := mh', hm := hm' }).length ≤
      (encAuthGMWSimWordState n s).length + (2 * dSt + 2 * dMH + dHM) := by
  rw [length_encSimState, length_encSimState]; dsimp only; omega

private theorem slen_updSt_le {n : ℕ} (s : AuthGMWSimWordState n) (st' : HybridState n) {d : ℕ}
    (h : (encHybridState n st').length ≤ (encHybridState n s.st).length + d) :
    (encAuthGMWSimWordState n { s with st := st' }).length ≤
      (encAuthGMWSimWordState n s).length + 2 * d :=
  (slen_mk3_le s st' s.mh s.hm h (le_add_zero _) (le_add_zero _)).trans (by omega)

private theorem slen_updParty_mh_hm_le {n : ℕ} (s : AuthGMWSimWordState n) (i : Fin n)
    (p' : PartyState n) (mh' : MultiHComWordState) (hm' : PairMapWord n) {dP dMH dHM : ℕ}
    (hP : (encPartyState n p').length ≤ (encPartyState n (s.st.party i)).length + dP)
    (hMH : (encMultiHComWordState mh').length ≤ (encMultiHComWordState s.mh).length + dMH)
    (hHM : (encFinFn (pairCount n) encHComMulWordState hm').length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + dHM) :
    (encAuthGMWSimWordState n
        { s with st := s.st.updParty i p', mh := mh', hm := hm' }).length ≤
      (encAuthGMWSimWordState n s).length + (8 * dP + 2 * dMH + dHM) := by
  have hst : (encHybridState n (s.st.updParty i p')).length ≤
      (encHybridState n s.st).length + 4 * dP := by
    have hu := length_encFinFn_update_le (encPartyState n) s.st.party i p' hP
    rw [length_encHybrid, length_encHybrid]; dsimp only [HybridState.updParty]; omega
  exact (slen_mk3_le s _ mh' hm' hst hMH hHM).trans (by omega)

private theorem slen_updParty_le {n : ℕ} (s : AuthGMWSimWordState n) (i : Fin n)
    (p' : PartyState n) {d : ℕ}
    (hp : (encPartyState n p').length ≤ (encPartyState n (s.st.party i)).length + d) :
    (encAuthGMWSimWordState n { s with st := s.st.updParty i p' }).length ≤
      (encAuthGMWSimWordState n s).length + 8 * d :=
  (slen_updParty_mh_hm_le s i p' s.mh s.hm hp (le_add_zero _) (le_add_zero _)).trans (by omega)

private theorem slen_wire_mh_hm_le {n : ℕ} (s : AuthGMWSimWordState n) (i : Fin n)
    (ws : WireState n) (mh' : MultiHComWordState) (hm' : PairMapWord n) {dW dMH dHM : ℕ}
    (hW : (encWireState n ws).length ≤ (encWireState n (s.st.party i).wire).length + dW)
    (hMH : (encMultiHComWordState mh').length ≤ (encMultiHComWordState s.mh).length + dMH)
    (hHM : (encFinFn (pairCount n) encHComMulWordState hm').length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + dHM) :
    (encAuthGMWSimWordState n
        { s with st := s.st.updWire i ws, mh := mh', hm := hm' }).length ≤
      (encAuthGMWSimWordState n s).length + (16 * dW + 2 * dMH + dHM) := by
  have hp : (encPartyState n { s.st.party i with wire := ws }).length ≤
      (encPartyState n (s.st.party i)).length + 2 * dW := by
    rw [length_encParty, length_encParty]; dsimp only; omega
  exact (slen_updParty_mh_hm_le s i _ mh' hm' hp hMH hHM).trans (by omega)

private theorem slen_sac_mh_hm_le {n : ℕ} (s : AuthGMWSimWordState n) (i : Fin n)
    (sc : SacState) (mh' : MultiHComWordState) (hm' : PairMapWord n) {dSc dMH dHM : ℕ}
    (hSc : (encSacState sc).length ≤ (encSacState (s.st.party i).sac).length + dSc)
    (hMH : (encMultiHComWordState mh').length ≤ (encMultiHComWordState s.mh).length + dMH)
    (hHM : (encFinFn (pairCount n) encHComMulWordState hm').length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + dHM) :
    (encAuthGMWSimWordState n
        { s with st := s.st.updSac i sc, mh := mh', hm := hm' }).length ≤
      (encAuthGMWSimWordState n s).length + (16 * dSc + 2 * dMH + dHM) := by
  have hp : (encPartyState n { s.st.party i with sac := sc }).length ≤
      (encPartyState n (s.st.party i)).length + 2 * dSc := by
    rw [length_encParty, length_encParty]; dsimp only; omega
  exact (slen_updParty_mh_hm_le s i _ mh' hm' hp hMH hHM).trans (by omega)

private theorem slen_open_hm_le {n : ℕ} (s : AuthGMWSimWordState n) (i : Fin n)
    (os : OpenState n) (hm' : PairMapWord n) {dO dHM : ℕ}
    (hO : (encOpenState n os).length ≤ (encOpenState n (s.st.party i).openSt).length + dO)
    (hHM : (encFinFn (pairCount n) encHComMulWordState hm').length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + dHM) :
    (encAuthGMWSimWordState n { s with st := s.st.updOpen i os, hm := hm' }).length ≤
      (encAuthGMWSimWordState n s).length + (8 * dO + dHM) := by
  have hp : (encPartyState n { s.st.party i with openSt := os }).length ≤
      (encPartyState n (s.st.party i)).length + dO := by
    rw [length_encParty, length_encParty]; dsimp only; omega
  exact (slen_updParty_mh_hm_le s i _ s.mh hm' hp (le_add_zero _) hHM).trans (by omega)

private theorem slen_updSyncCh_le {n : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n) (x : Bool) :
    (encHybridState n (st.updSyncCh sk x)).length ≤
      (encHybridState n st).length + (8 * (encAuthGMWSyncKey n sk).length + 10) := by
  rw [length_encHybrid, length_encHybrid]; dsimp only [HybridState.updSyncCh]
  enc_len [length_encPub, encList_cons]

private theorem slen_updSyncResp_le {n : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (x : Bool) :
    (encHybridState n (st.updSyncResp sk x)).length ≤
      (encHybridState n st).length + (8 * (encAuthGMWSyncKey n sk).length + 10) := by
  rw [length_encHybrid, length_encHybrid]; dsimp only [HybridState.updSyncResp]
  enc_len [length_encPub, encList_cons]

private theorem slen_updOpenReady_le {n : ℕ} (st : HybridState n) (i : Fin n) (w : ℕ)
    (r : Fin n) :
    (encHybridState n (st.updOpenReady i w r)).length ≤
      (encHybridState n st).length + (4 * (encNat w).length + 6 * n + 8) := by
  have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin n)).le
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  rw [length_encHybrid, length_encHybrid]; dsimp only [HybridState.updOpenReady]
  enc_len [length_encPub, encList_cons]

private theorem slen_setReadyAll_le {n : ℕ} (s : AuthGMWSimWordState n) (C : Finset (Fin n))
    (w : ℕ) :
    (encAuthGMWSimWordState n { s with st := s.st.setReadyAll C w }).length ≤
      (encAuthGMWSimWordState n s).length + (32 * n * (encNat w).length + 16 * n) := by
  have hsum : (encFinFn n (encPartyState n) (s.st.setReadyAll C w).party).length ≤
      (encFinFn n (encPartyState n) s.st.party).length + n * (8 * (encNat w).length + 4) := by
    rw [length_encFinFn, length_encFinFn]
    refine (Finset.sum_le_sum (g := fun i =>
        (2 * (encPartyState n (s.st.party i)).length + 1) + (8 * (encNat w).length + 4))
      fun i _ => ?_).trans_eq (by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Nat.mul_add])
    dsimp only [HybridState.setReadyAll]
    split_ifs
    · exact Nat.le_add_right _ _
    · rw [length_encParty, length_encParty, length_encWire, length_encWire, encList_cons]
      dsimp only; enc_len
  have hst : (encHybridState n (s.st.setReadyAll C w)).length ≤
      (encHybridState n s.st).length + (16 * n * (encNat w).length + 8 * n) := by
    rw [length_encHybrid, length_encHybrid]
    dsimp only [HybridState.setReadyAll] at hsum ⊢; nlinarith
  exact (slen_updSt_le s _ hst).trans (by nlinarith)

private theorem slen_setAbortAll_le {n : ℕ} (s : AuthGMWSimWordState n) (C : Finset (Fin n)) :
    (encAuthGMWSimWordState n { s with st := s.st.setAbortAll C }).length ≤
      (encAuthGMWSimWordState n s).length := by
  have hst : (encHybridState n (s.st.setAbortAll C)).length ≤
      (encHybridState n s.st).length + 0 := by
    dsimp only [HybridState.setAbortAll]
    split_ifs
    · rw [length_encHybrid, length_encHybrid, length_encFinFn, length_encFinFn]
      have hsum : ∀ i : Fin n,
          (2 * (encPartyState n (if i ∈ C then s.st.party i else { s.st.party i with
            openSt := { (s.st.party i).openSt with aborted := true } })).length + 1) =
          2 * (encPartyState n (s.st.party i)).length + 1 := fun i => by
        split_ifs
        · rfl
        · rw [length_encParty, length_encParty, length_encOpen, length_encOpen]; simp
      rw [Finset.sum_congr rfl fun i _ => hsum i]
    · exact le_add_zero _
  exact (slen_updSt_le s _ hst).trans (by omega)

private theorem slen_updPivotSacD_le {n : ℕ} (s : AuthGMWSimWordState n) (w t : ℕ) (d0 : Bool) :
    (encAuthGMWSimWordState n { s with pivotSacD := ((w, t), d0) :: s.pivotSacD }).length ≤
      (encAuthGMWSimWordState n s).length +
        (16 * (encNat w).length + 8 * (encNat t).length + 18) := by
  rw [length_encSimState, length_encSimState]; dsimp only; enc_len [encList_cons]

private theorem slen_updPivotSacV_le {n : ℕ} (s : AuthGMWSimWordState n) (w t : ℕ) (v0 : Bool) :
    (encAuthGMWSimWordState n { s with pivotSacV := ((w, t), v0) :: s.pivotSacV }).length ≤
      (encAuthGMWSimWordState n s).length +
        (16 * (encNat w).length + 8 * (encNat t).length + 18) := by
  rw [length_encSimState, length_encSimState]; dsimp only; enc_len [encList_cons]

private theorem slen_updPivotOpenD_le {n : ℕ} (s : AuthGMWSimWordState n) (w : ℕ) (r : Fin n)
    (d : Bool) :
    (encAuthGMWSimWordState n { s with pivotOpenD := ((w, r), d) :: s.pivotOpenD }).length ≤
      (encAuthGMWSimWordState n s).length + (16 * (encNat w).length + 8 * n + 18) := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  rw [length_encSimState, length_encSimState]; dsimp only; enc_len [encList_cons]

/-! ### Shadow `MultiHComWordState` and `HComMulWordState` growth bounds -/

private theorem mhlen_commit_le {n : ℕ} (mh : MultiHComWordState) (i : Fin n) (id : ℕ) (b : Bool) :
    (encMultiHComWordState (mhCommitWord mh i id b)).length ≤
      (encMultiHComWordState mh).length + (8 * (encNat id).length + 16 * n + 32) := by
  have hi := (length_encNat_le_self i.val).trans i.isLt.le
  dsimp only [mhCommitWord, MultiHComWordState.stepInput]
  split_ifs
  · rw [length_encMultiHCom, length_encMultiHCom, encList_cons]; dsimp only; enc_len
  · dsimp only; omega

private theorem mhlen_setOpened_le {n : ℕ} (mh : MultiHComWordState) (i : Fin n) (ids : List ℕ)
    (v : Bool) :
    (encMultiHComWordState (mhSetOpenedWord mh i ids v)).length ≤
      (encMultiHComWordState mh).length + (8 * (encList encNat ids).length + 16 * n + 18) := by
  have hi := (length_encNat_le_self i.val).trans i.isLt.le
  dsimp only [mhSetOpenedWord]
  rw [length_encMultiHCom, length_encMultiHCom, encList_cons]; dsimp only; enc_len

private theorem mhlen_commitCrossAll_le {n : ℕ} (κ w : ℕ) (i : Fin n) (cross : Fin n → Bool)
    (mh : MultiHComWordState) {B : ℕ}
    (hB : ∀ j : Fin n, (encNat (mpGMWMultiSlot n κ w (.cross j))).length ≤ B) :
    (encMultiHComWordState (mhCommitCrossAllWord κ w i cross mh)).length ≤
      (encMultiHComWordState mh).length + n * (8 * B + 16 * n + 32) := by
  have hfold : ∀ (l : List (Fin n)) (acc : MultiHComWordState),
      (encMultiHComWordState (l.foldl (fun acc j =>
        if i ≠ j then mhCommitWord acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j)
        else acc) acc)).length ≤
      (encMultiHComWordState acc).length + l.length * (8 * B + 16 * n + 32) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j rest ih =>
      intro acc; simp only [List.foldl_cons, List.length_cons]
      split_ifs
      · have hm := mhlen_commit_le acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j)
        have hj := hB j
        refine (ih _).trans ?_; rw [Nat.add_mul, Nat.one_mul]; omega
      · refine (ih acc).trans ?_; rw [Nat.add_mul, Nat.one_mul]; omega
  simpa only [mhCommitCrossAllWord, List.length_finRange] using hfold (List.finRange n) mh

private theorem hmlen_stepInput_le (hm : HComMulWordState) (role : Fin 2) (x : HComMulInput) {d : ℕ}
    (hx : (encHComMulInput x).length ≤ d) :
    (encHComMulWordState (hmStepWord role x hm)).length ≤
      (encHComMulWordState hm).length + (128 * d + 512) := by
  have h1 := HComMulWordState.length_stepInput_le (role, x) hm
  have hr := ((length_encFinEnum_lt role).trans_eq (Nat.card_fin 2)).le
  have h2 : (hcomMulPartyPort.query (role, x)).length ≤ 2 * (encHComMulInput x).length + 5 := by
    change (encProd (encFinEnum (Fin 2)) encHComMulInput (role, x)).length ≤ _; enc_len
  dsimp only [hmStepWord] at h1 ⊢; omega

private theorem hmlen_simProveAnd_le (role : Fin 2) (a b d : ℕ) (hm : HComMulWordState) :
    (encHComMulWordState (HComMulWordState.simProveAnd role a b d hm)).length ≤
      (encHComMulWordState hm).length +
        (16 * ((encNat a).length + (encNat b).length + (encNat d).length) + 64) := by
  have hslot : (encAndSlotState (.pending a b)).length ≤
      2 * (encNat a).length + (encNat b).length + 6 := by
    simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      andSlotEquiv, Equiv.coe_fn_mk, length_encSum, Sum.elim_inl, Sum.elim_inr]
    enc_len
  dsimp only [HComMulWordState.simProveAnd]; split_ifs
  all_goals first
    | omega
    | (rw [length_encHComMulWordState, length_encHComMulWordState]; dsimp only
       enc_len [encHComAndWordState_apply, encHComAndWordStateFields, encList_cons, hslot])

private theorem hmlen_setBankOpened_le (hm : HComMulWordState) (role : Fin 2) (ids : List ℕ)
    (v : Bool) :
    (encHComMulWordState (hm.setBankOpened role ids v)).length ≤
      (encHComMulWordState hm).length + (32 * (encList encNat ids).length + 128) := by
  have h := length_encHComAndWordState_setBankOpened_le hm.hcomAnd role ids v
  rw [length_encHComMulWordState, length_encHComMulWordState]
  dsimp only [HComMulWordState.setBankOpened]; omega

private theorem hmlen_updPair_le {n : ℕ} (hm : PairMapWord n) (i j : Fin n)
    (g : Fin 2 → HComMulWordState → HComMulWordState) {d : ℕ}
    (hg : ∀ role h, (encHComMulWordState (g role h)).length ≤ (encHComMulWordState h).length + d) :
    (encFinFn (pairCount n) encHComMulWordState (updPairWord i j g hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + 2 * d := by
  dsimp only [updPairWord]
  cases findPair? i j with
  | none => exact Nat.le_add_right _ _
  | some e => exact length_encFinFn_update_le _ hm e _ (hg _ _)

private theorem hmlen_applyPairPeers_le {n : ℕ} (hm : PairMapWord n) (i : Fin n)
    (g : Fin 2 → Fin n → HComMulWordState → HComMulWordState) {d : ℕ}
    (hg : ∀ role peer h,
      (encHComMulWordState (g role peer h)).length ≤ (encHComMulWordState h).length + d) :
    (encFinFn (pairCount n) encHComMulWordState (applyPairPeersWord i g hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + 2 * pairCount n * d := by
  rw [length_encFinFn, length_encFinFn]
  refine (Finset.sum_le_sum (g := fun e =>
      (2 * (encHComMulWordState (hm e)).length + 1) + 2 * d) fun e _ => ?_).trans_eq (by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; ring)
  dsimp only [applyPairPeersWord]
  rcases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with _ | role
  · exact Nat.le_add_right _ _
  · dsimp only; have := hg role (edgeParty e (1 - role)) (hm e); omega

private theorem hmlen_applyStep_le {n : ℕ} (hm : PairMapWord n) (i : Fin n)
    (f : Fin 2 → Fin n → HComMulInput) {B : ℕ}
    (hf : ∀ role peer, (encHComMulInput (f role peer)).length ≤ B) :
    (encFinFn (pairCount n) encHComMulWordState
        (applyPairPeersWord i (fun role peer => hmStepWord role (f role peer)) hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length +
        2 * pairCount n * (128 * B + 512) := by
  refine hmlen_applyPairPeers_le hm i (fun role peer => hmStepWord role (f role peer))
    (d := 128 * B + 512) ?_
  intro role peer h; exact hmlen_stepInput_le h role _ (hf role peer)

private theorem hmlen_updStep_le {n : ℕ} (hm : PairMapWord n) (i j : Fin n)
    (f : Fin 2 → HComMulInput) {B : ℕ}
    (hf : ∀ role, (encHComMulInput (f role)).length ≤ B) :
    (encFinFn (pairCount n) encHComMulWordState
        (updPairWord i j (fun role => hmStepWord role (f role)) hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + 2 * (128 * B + 512) := by
  refine hmlen_updPair_le hm i j (fun role => hmStepWord role (f role)) (d := 128 * B + 512) ?_
  intro role h; exact hmlen_stepInput_le h role _ (hf role)

private theorem hmlen_updBankOpened_le {n : ℕ} (hm : PairMapWord n) (i j : Fin n)
    (ids : List ℕ) (v : Bool) :
    (encFinFn (pairCount n) encHComMulWordState
        (updPairWord i j (fun role h => h.setBankOpened role ids v) hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length +
        2 * (32 * (encList encNat ids).length + 128) := by
  refine hmlen_updPair_le hm i j (fun role h => h.setBankOpened role ids v)
    (d := 32 * (encList encNat ids).length + 128) ?_
  intro role h; exact hmlen_setBankOpened_le h role ids v

/-! ### Slot, `MulSpec`, and opening-list length bounds -/

private theorem len_ms_le {n κ c w : ℕ} {sl : AuthGMWMultiSlot n} (hw : w < c)
    (hsl : sl.inBounds κ) : (encNat (mpGMWMultiSlot n κ w sl)).length ≤ slotLenBound n κ c :=
  (length_encNat_mono (Nat.le_of_lt (mpGMWMultiSlot_lt hw hsl))).trans (Nat.le_add_right _ _)

private theorem len_ps_le {n κ c w : ℕ} {sl : AuthGMWPairSlot} (hw : w < c)
    (hsl : sl.inBounds κ) : (encNat (mpGMWPairSlot κ w sl)).length ≤ slotLenBound n κ c :=
  (length_encNat_mono (Nat.le_of_lt (mpGMWPairSlot_lt hw hsl))).trans (Nat.le_add_left _ _)

private theorem len_mid_le {n κ c w : ℕ} {mid : AuthGMWMulId} (hw : w < c)
    (hm : mid.inBounds κ) : (encNat (mpGMWMulId κ w mid)).length ≤ slotLenBound n κ c :=
  (length_encNat_mono (Nat.le_of_lt (mpGMWMulId_lt hw hm))).trans (Nat.le_add_left _ _)

private theorem len_zero_le {n κ c : ℕ} : (encNat mpGMWPairZero).length ≤ slotLenBound n κ c := by
  change (encNat 0).length ≤ _; simp [encNat_apply]

private theorem len_ms_share_of_lt {n κ c : ℕ} (hc : 0 < c) (w' : ℕ) :
    (encNat (mpGMWMultiSlot n κ w' .share)).length ≤ (encNat w').length + slotLenBound n κ c := by
  have hm := (length_encNat_mono (Nat.le_mul_of_pos_right (mpGMWMultiStride n κ) hc)).trans
    (Nat.le_add_right _ (encNat (1 + mpGMWPairStride κ * c)).length)
  change (encNat (w' * mpGMWMultiStride n κ + 0)).length ≤ _; rw [Nat.add_zero]
  refine (length_encNat_mul_le w' _).trans ?_; rw [slotLenBound]; omega

private theorem len_ps_share_of_lt {n κ c : ℕ} (hc : 0 < c) (w' : ℕ) :
    (encNat (mpGMWPairSlot κ w' .share)).length ≤ (encNat w').length + slotLenBound n κ c + 2 := by
  have hp := (length_encNat_mono ((Nat.le_mul_of_pos_right (mpGMWPairStride κ) hc).trans
    (Nat.le_add_left _ 1))).trans (Nat.le_add_left _ (encNat (mpGMWMultiStride n κ * c)).length)
  have h0 : (encNat 1).length = 1 := by decide
  change (encNat (1 + w' * mpGMWPairStride κ + 0)).length ≤ _; rw [Nat.add_zero]
  refine (length_encNat_add_le_add 1 (w' * mpGMWPairStride κ)).trans ?_
  have hm := length_encNat_mul_le w' (mpGMWPairStride κ)
  rw [slotLenBound]; omega

private theorem len_encHComMulInput_commit_le {id : ℕ} {b : Bool} {B : ℕ}
    (hid : (encNat id).length ≤ B) : (encHComMulInput (.commit id b)).length ≤ 2 * B + 8 := by
  rw [encHComMulInput_apply]; enc_len [encHComMulInput_toSum]

private theorem len_encHComMulInput_reqMul_le {m : ℕ} {sp : MulSpec} {B : ℕ}
    (hm : (encNat m).length ≤ B) (ha : (encNat sp.idA).length ≤ B) (hb : (encNat sp.idB).length ≤ B)
    (hu : (encNat sp.idU).length ≤ B) (hv : (encNat sp.idV).length ≤ B) :
    (encHComMulInput (.reqMul m sp)).length ≤ 16 * B + 32 := by
  rw [encHComMulInput_apply]; enc_len [encHComMulInput_toSum, encMulSpec_apply, encMulSpecFields]

private theorem len_goodIds_le {ids : List ℕ} {k B : ℕ}
    (hk : ids.length ≤ k) (hB : ∀ x ∈ ids, (encNat x).length ≤ B) :
    (encList encNat ids).length ≤ k * (2 * B + 1) :=
  (length_encList_le encNat ids hB).trans (Nat.mul_le_mul_right _ hk)

private theorem len_linAnd_le {n κ c w : ℕ} (hw : w < c) (i : Fin n) :
    (encList encNat (mpGMWLinAnd κ w i)).length ≤ (n + 2) * (2 * slotLenBound n κ c + 1) := by
  refine len_goodIds_le ?_ ?_
  · simp only [mpGMWLinAnd, List.length_cons, List.length_map]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right ((List.length_filter_le _ (List.finRange n)).trans_eq
        List.length_finRange) 1) 1
  · intro x hx; simp only [mpGMWLinAnd, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩
    all_goals exact len_ms_le (n := n) (κ := κ) hw (by simp [AuthGMWMultiSlot.inBounds])

private theorem len_gateOpen_le {n κ c w : ℕ} {i : Fin n} {op : AuthGMWWireOp n}
    {ids : List ℕ} {b : Bool} (hw : w < c) (hgo : mpGMWGateOpen κ i w op = some (ids, b)) :
    (encList encNat ids).length ≤
      3 * (2 * ((encAuthGMWWireOp n op).length + slotLenBound n κ c) + 1) := by
  have hc : 0 < c := Nat.zero_lt_of_lt hw
  refine len_goodIds_le ?_ ?_
  · rcases op with _ | (_ | _ | ⟨_, _⟩ | _) <;>
      simp only [mpGMWGateOpen, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hgo
    all_goals rcases hgo with ⟨rfl, _⟩; simp
  · intro x hx
    rcases op with _ | (_ | w₁ | ⟨w₁, w₂⟩ | _) <;>
      simp only [mpGMWGateOpen, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hgo
    · rcases hgo with ⟨rfl, _⟩
      exact (List.mem_singleton.mp hx ▸ len_ms_le hw (by simp [AuthGMWMultiSlot.inBounds])).trans
        (Nat.le_add_left _ _)
    · rcases hgo with ⟨rfl, _⟩
      have hw1 := (length_encAuthGMWWireOp_gate_le n w₁ 0).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (len_ms_le hw (by simp [AuthGMWMultiSlot.inBounds])).trans (Nat.le_add_left _ _)
      · exact (len_ms_share_of_lt hc w₁).trans (by omega)
    · rcases hgo with ⟨rfl, _⟩
      have hw12 := (length_encAuthGMWWireOp_gate_le n w₁ w₂).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (len_ms_le hw (by simp [AuthGMWMultiSlot.inBounds])).trans (Nat.le_add_left _ _)
      · exact (len_ms_share_of_lt hc w₁).trans (by omega)
      · exact (len_ms_share_of_lt hc w₂).trans (by omega)

private theorem len_sacIds_le {n κ c w w₁ w₂ t : ℕ} (hw : w < c) (ht : t < κ + 1) :
    (encList encNat (mpGMWSacCoinIds n κ w t)).length ≤ 3 * (2 * slotLenBound n κ c + 1) ∧
    (∀ e, w₁ < c → (encList encNat (mpGMWSacDIds n κ w w₁ t e)).length ≤
      3 * (2 * slotLenBound n κ c + 1)) ∧
    (∀ e d, w₂ < c → (encList encNat (mpGMWSacVIds n κ w w₂ t e d)).length ≤
      3 * (2 * slotLenBound n κ c + 1)) := by
  refine ⟨len_goodIds_le (by simp [mpGMWSacCoinIds]) (fun _ hx =>
      List.mem_singleton.mp hx ▸ len_ms_le hw ht), fun e h1 => len_goodIds_le ?_ ?_,
      fun e d h2 => len_goodIds_le ?_ ?_⟩
  · cases e <;> simp [mpGMWSacDIds]
  · intro x hx
    cases e <;> simp only [mpGMWSacDIds, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    · subst hx; exact len_ms_le hw ht
    · rcases hx with rfl | rfl
      exacts [len_ms_le hw ht, len_ms_le h1 (by simp [AuthGMWMultiSlot.inBounds])]
  · cases e <;> cases d <;> simp [mpGMWSacVIds]
  · intro x hx
    cases e <;> cases d <;> simp only [mpGMWSacVIds, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    · subst hx; exact len_ms_le hw ht
    · rcases hx with rfl | rfl
      exacts [len_ms_le hw ht, len_ms_le h2 (by simp [AuthGMWMultiSlot.inBounds])]
    · rcases hx with rfl | rfl
      exacts [len_ms_le hw ht, len_ms_le hw (by simp [AuthGMWMultiSlot.inBounds])]
    · change _ ∈ [mpGMWMultiSlot n κ w (.sacProd t), mpGMWMultiSlot n κ w .share,
        mpGMWMultiSlot n κ w₂ .share] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [len_ms_le hw ht, len_ms_le hw (by simp [AuthGMWMultiSlot.inBounds]),
        len_ms_le h2 (by simp [AuthGMWMultiSlot.inBounds])]

private theorem syncKey_valid_parts {n κ c : ℕ} {sk : AuthGMWSyncKey n}
    (hv : sk.valid κ c = true) :
    sk.wire < c ∧ sk.round < κ + 1 ∧ sk.kind.inBounds κ ∧
      (sk.kind.multiSlot sk.verifier).inBounds κ ∧ sk.kind.pairSlot.inBounds κ := by
  simp only [AuthGMWSyncKey.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hk : sk.kind.inBounds κ := by
    cases h : sk.kind <;> simp_all [AuthGMWSyncKind.inBoundsBool, AuthGMWSyncKind.inBounds]
  refine ⟨hv.1.1.2, hv.1.2, hk, ?_, ?_⟩
  · cases h : sk.kind <;> simp_all [AuthGMWSyncKind.multiSlot, AuthGMWSyncKind.inBounds]
  · cases h : sk.kind <;> simp_all [AuthGMWSyncKind.pairSlot, AuthGMWSyncKind.inBounds]

private theorem len_syncIds_le {n κ c : ℕ} {sk : AuthGMWSyncKey n} (hv : sk.valid κ c = true)
    (ch : Bool) :
    (encList encNat (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch)).length ≤
      2 * (2 * slotLenBound n κ c + 1) ∧
    (encList encNat (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch)).length ≤
      2 * (2 * slotLenBound n κ c + 1) := by
  obtain ⟨hw, hr, hk, hm, hp⟩ := syncKey_valid_parts hv
  cases ch <;> constructor <;>
    refine len_goodIds_le (by simp [mpGMWSyncCheckIds, mpGMWPairCheckIds]) fun x hx => ?_
  · simp only [mpGMWSyncCheckIds, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
    subst hx; exact len_ms_le hw ⟨hk, hr⟩
  · simp only [mpGMWPairCheckIds, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
    subst hx; exact len_ps_le hw ⟨hk, hr⟩
  · simp only [mpGMWSyncCheckIds, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exacts [len_ms_le hw ⟨hk, hr⟩, len_ms_le hw hm]
  · simp only [mpGMWPairCheckIds, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exacts [len_ps_le hw ⟨hk, hr⟩, len_ps_le hw hp]

private theorem len_pairLins_le {n κ c w : ℕ} (hw : w < c) (r : Fin 2) :
    (encList encNat (mpGMWPairLinIn κ w)).length ≤ 3 * (2 * slotLenBound n κ c + 1) ∧
    (encList encNat (mpGMWPairLinCross κ w)).length ≤ 3 * (2 * slotLenBound n κ c + 1) ∧
    (encList encNat (mpGMWPairLinOpen κ w r)).length ≤ 3 * (2 * slotLenBound n κ c + 1) := by
  refine ⟨len_goodIds_le (by simp [mpGMWPairLinIn]) ?_,
    len_goodIds_le (by simp [mpGMWPairLinCross]) ?_,
    len_goodIds_le (by simp [mpGMWPairLinOpen]) ?_⟩
  · intro _ hx; simp only [mpGMWPairLinIn, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact len_ps_le hw (by simp [AuthGMWPairSlot.inBounds])
  · intro _ hx; simp only [mpGMWPairLinCross, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact len_ps_le hw (by simp [AuthGMWPairSlot.inBounds])
  · intro _ hx; simp only [mpGMWPairLinOpen, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact len_ps_le hw (by simp [AuthGMWPairSlot.inBounds])

/-! ### Additive state-growth combinators for `simNetWord` -/

private abbrev SimStateGrows {n : ℕ} [NeZero n] (lim κ c qlen : ℕ) (s : AuthGMWSimWordState n)
    (prog : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)) : Prop :=
  ∀ s' ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim prog),
    (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c)

private abbrev SimGrowsWithin {n : ℕ} [NeZero n] (lim κ c qlen : ℕ) (s : AuthGMWSimWordState n)
    (prog : ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n)) : Prop :=
  ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim prog),
    (encAuthGMWSimWordState n y.2).length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c)

private theorem ssg_pure {n : ℕ} [NeZero n] {lim κ c qlen : ℕ} {s s' : AuthGMWSimWordState n}
    (h : (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c)) :
    SimStateGrows lim κ c qlen s (pure s') := fun _ hy =>
  WordInterface.eq_of_mem_lowerWith_pure hy ▸ h

private theorem ssg_self {n : ℕ} [NeZero n] {lim κ c qlen : ℕ} {s : AuthGMWSimWordState n} :
    SimStateGrows lim κ c qlen s (pure s) := ssg_pure (Nat.le_add_right _ _)

private theorem ssg_ite {n : ℕ} [NeZero n] {lim κ c qlen : ℕ} {s : AuthGMWSimWordState n}
    {P : Prop} [Decidable P] {t e : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (ht : P → SimStateGrows lim κ c qlen s t) (he : ¬P → SimStateGrows lim κ c qlen s e) :
    SimStateGrows lim κ c qlen s (if P then t else e) :=
  iteInduction (motive := SimStateGrows lim κ c qlen s) ht he

private theorem ssg_bind {n : ℕ} [NeZero n] {α : Type} {lim κ c qlen : ℕ}
    {s : AuthGMWSimWordState n} {p : ProbOracleComp (IdealNetSpec n) α}
    {k : α → ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (hk : ∀ a, SimStateGrows lim κ c qlen s (k a)) : SimStateGrows lim κ c qlen s (p >>= k) :=
  fun y hy => let ⟨a, _, ha⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy; hk a y ha

private theorem ssg_to_sgw {n : ℕ} [NeZero n] {lim κ c qlen : ℕ} {s : AuthGMWSimWordState n}
    {r : AuthGMWNetR} {p : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (hp : SimStateGrows lim κ c qlen s p) :
    SimGrowsWithin lim κ c qlen s ((fun s' => (r, s')) <$> p) := fun y hy => by
  rw [map_eq_pure_bind, WordInterface.mem_lowerWith_bind_iff] at hy
  obtain ⟨s', hs', hret⟩ := hy
  rw [WordInterface.eq_of_mem_lowerWith_pure hret]; exact hp s' hs'

private theorem sgw_mono {n : ℕ} [NeZero n] {lim κ c q₁ q₂ : ℕ} {s : AuthGMWSimWordState n}
    {prog : ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n)}
    (h : SimGrowsWithin lim κ c q₁ s prog) (hle : q₁ ≤ q₂) :
    SimGrowsWithin lim κ c q₂ s prog := fun y hy =>
  (h y hy).trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _) _)

private theorem sgw_pure {n : ℕ} [NeZero n] {lim κ c qlen : ℕ} {s s' : AuthGMWSimWordState n}
    {r : AuthGMWNetR}
    (h : (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c)) :
    SimGrowsWithin lim κ c qlen s (pure (r, s')) := fun _ hy =>
  WordInterface.eq_of_mem_lowerWith_pure hy ▸ h

private theorem sgw_self {n : ℕ} [NeZero n] {lim κ c qlen : ℕ} {s : AuthGMWSimWordState n}
    {r : AuthGMWNetR} : SimGrowsWithin lim κ c qlen s (pure (r, s)) :=
  sgw_pure (Nat.le_add_right _ _)

private theorem sgw_ite {n : ℕ} [NeZero n] {lim κ c qlen : ℕ} {s : AuthGMWSimWordState n}
    {P : Prop} [Decidable P]
    {t e : ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n)}
    (ht : P → SimGrowsWithin lim κ c qlen s t) (he : ¬P → SimGrowsWithin lim κ c qlen s e) :
    SimGrowsWithin lim κ c qlen s (if P then t else e) :=
  iteInduction (motive := SimGrowsWithin lim κ c qlen s) ht he

private theorem sgw_bind {n : ℕ} [NeZero n] {α : Type} {lim κ c qlen : ℕ}
    {s : AuthGMWSimWordState n} {p : ProbOracleComp (IdealNetSpec n) α}
    {k : α → ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n)}
    (hk : ∀ a, SimGrowsWithin lim κ c qlen s (k a)) : SimGrowsWithin lim κ c qlen s (p >>= k) :=
  fun y hy => let ⟨a, _, ha⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy; hk a y ha

private theorem slen_le_budget {n κ c qlen : ℕ} {s s' : AuthGMWSimWordState n}
    (h : (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length +
        (131072 * (pairCount n + n + 1) * qlen +
          524288 * (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) +
          131072 * (n * n) + 393216)) :
    (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c) := by
  have h1 : 131072 * (pairCount n + n + 1) * qlen ≤ simGrowthSlope n * qlen := by
    unfold simGrowthSlope; exact le_rfl
  have h2 : 524288 * (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) +
      131072 * (n * n) + 393216 ≤ simGrowthConst n κ c := by
    unfold simGrowthConst
    have hnn : n * n ≤ (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) := by nlinarith
    have h11 : 1 ≤ (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) := by nlinarith
    nlinarith
  omega

private theorem slen_le_budget_of {n κ c qlen : ℕ} {s s' : AuthGMWSimWordState n} {d : ℕ}
    (h : (encAuthGMWSimWordState n s').length ≤ (encAuthGMWSimWordState n s).length + d)
    (hd : d ≤ 131072 * (pairCount n + n + 1) * qlen +
      524288 * (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) +
      131072 * (n * n) + 393216) :
    (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c) :=
  slen_le_budget (h.trans (Nat.add_le_add_left hd _))

/-! ### Per-handler growth proofs for `simNetWord` -/

private theorem slen_simStartWireBody_input_le {n κ c w : ℕ} (hw : w < c) (i owner : Fin n)
    (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n)
    (hop : wireOpAsInput (some op) = some owner) :
    (encAuthGMWSimWordState n (simStartWireBodyWord κ i w op s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((encNat w).length + (encAuthGMWWireOp n op).length) +
          simGrowthConst n κ c) := by
  dsimp only [simStartWireBodyWord]; rw [hop]; split_ifs
  · have hreq := len_encHComMulInput_reqMul_le (sp := mpGMWSpecIn κ w)
      (len_mid_le (n := n) (κ := κ) (mid := .input) hw (by simp [AuthGMWMulId.inBounds]))
      (len_zero_le (n := n) (κ := κ) (c := c)) (len_zero_le (n := n) (κ := κ) (c := c))
      (len_ps_le (n := n) (κ := κ) (sl := .inShare) hw (by simp [AuthGMWPairSlot.inBounds]))
      (len_ps_le (n := n) (κ := κ) (sl := .inShare) hw (by simp [AuthGMWPairSlot.inBounds]))
    let req := HComMulInput.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)
    have hhm1 := hmlen_applyStep_le s.hm i (fun _ _ => req) fun _ _ => hreq
    have hhm2 := hmlen_updStep_le s.hm i owner (fun _ => req) fun _ => hreq
    have hhm : (encFinFn (pairCount n) encHComMulWordState
        (if i = owner then applyPairPeersWord i (fun role _ => hmStepWord role req) s.hm
          else updPairWord i owner (fun role => hmStepWord role req) s.hm)).length ≤
        (encFinFn (pairCount n) encHComMulWordState s.hm).length +
          (2 * (pairCount n + 1) * (128 * (16 * slotLenBound n κ c + 32) + 512)) := by
      split_ifs
      · exact hhm1.trans (by nlinarith)
      · exact hhm2.trans (by nlinarith)
    have hst : (encWireState n { (s.st.party i).wire with
        wireCmd := (w, op) :: (s.st.party i).wire.wireCmd
        started := w :: (s.st.party i).wire.started }).length ≤
        (encWireState n (s.st.party i).wire).length +
          (12 * (encNat w).length + 4 * (encAuthGMWWireOp n op).length + 10) := by
      enc_len [length_encWire, encList_cons]
    exact slen_le_budget_of (slen_wire_mh_hm_le s i _ s.mh _ hst (le_add_zero _) hhm)
      (by nlinarith only [])
  · exact Nat.le_add_right _ _

private theorem hmlen_startWireAnd_le {n κ c w w₁ w₂ : ℕ} (hw : w < c) (i : Fin n)
    (hm : PairMapWord n) (loc : Bool) :
    let B := (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length + slotLenBound n κ c + 2
    (encFinFn (pairCount n) encHComMulWordState
      (applyPairPeersWord i (fun role _ h =>
        let h1 := hmStepWord role (.commit (mpGMWPairSlot κ w .locAnd) loc) h
        let h2 := HComMulWordState.simProveAnd role (mpGMWPairSlot κ w₁ .share)
          (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd) h1
        let h3 := hmStepWord role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂)) h2
        hmStepWord role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂)) h3) hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length +
        2 * pairCount n * (4608 * B + 12288) := by
  intro B
  have hc : 0 < c := Nat.zero_lt_of_lt hw
  have hw12 := (length_encAuthGMWWireOp_gate_le n w₁ w₂).2.2
  have hs1 := len_ps_share_of_lt (n := n) (κ := κ) hc w₁
  have hs2 := len_ps_share_of_lt (n := n) (κ := κ) hc w₂
  have hps (sl : AuthGMWPairSlot) (hsl : sl.inBounds κ) :
      (encNat (mpGMWPairSlot κ w sl)).length ≤ B :=
    (len_ps_le (n := n) hw hsl).trans (by dsimp only [B]; omega)
  have hAB := len_encHComMulInput_reqMul_le (sp := mpGMWSpecAB κ w w₁ w₂) (B := B)
    ((len_mid_le (n := n) (κ := κ) (mid := .ab) hw (by simp [AuthGMWMulId.inBounds])).trans
      (by dsimp only [B]; omega))
    (hs1.trans (by dsimp only [B]; omega)) (hs2.trans (by dsimp only [B]; omega))
    (hps .mulAB (by simp [AuthGMWPairSlot.inBounds]))
    (hps .mulAB (by simp [AuthGMWPairSlot.inBounds]))
  have hBA := len_encHComMulInput_reqMul_le (sp := mpGMWSpecBA κ w w₁ w₂) (B := B)
    ((len_mid_le (n := n) (κ := κ) (mid := .ba) hw (by simp [AuthGMWMulId.inBounds])).trans
      (by dsimp only [B]; omega))
    (hs2.trans (by dsimp only [B]; omega)) (hs1.trans (by dsimp only [B]; omega))
    (hps .mulBA (by simp [AuthGMWPairSlot.inBounds]))
    (hps .mulBA (by simp [AuthGMWPairSlot.inBounds]))
  refine hmlen_applyPairPeers_le hm i _ (d := 4608 * B + 12288) fun role _ h => ?_
  have hPL := len_ps_le (n := n) (κ := κ) (sl := .locAnd) hw (by simp [AuthGMWPairSlot.inBounds])
  have e1 := hmlen_stepInput_le h role _ (len_encHComMulInput_commit_le (b := loc) hPL)
  have e2 := hmlen_simProveAnd_le role (mpGMWPairSlot κ w₁ .share)
    (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd)
    (hmStepWord role (.commit (mpGMWPairSlot κ w .locAnd) loc) h)
  have e3 := hmlen_stepInput_le (HComMulWordState.simProveAnd role (mpGMWPairSlot κ w₁ .share)
    (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd)
    (hmStepWord role (.commit (mpGMWPairSlot κ w .locAnd) loc) h)) role _ hAB
  have e4 := hmlen_stepInput_le (hmStepWord role (.reqMul (mpGMWMulId κ w .ab)
    (mpGMWSpecAB κ w w₁ w₂)) (HComMulWordState.simProveAnd role (mpGMWPairSlot κ w₁ .share)
    (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd)
    (hmStepWord role (.commit (mpGMWPairSlot κ w .locAnd) loc) h))) role _ hBA
  have h12 : (encNat (mpGMWPairSlot κ w₁ .share)).length +
      (encNat (mpGMWPairSlot κ w₂ .share)).length +
      (encNat (mpGMWPairSlot κ w .locAnd)).length ≤ 2 * B + slotLenBound n κ c := by
    dsimp only [B]; omega
  exact (e4.trans (Nat.add_le_add_right (e3.trans (Nat.add_le_add_right
    (e2.trans (Nat.add_le_add_right e1 _)) _)) _)).trans (by dsimp only [B] at *; omega)

private theorem slen_simStartWireBody_and_le {n κ c w w₁ w₂ : ℕ} (hw : w < c) (i : Fin n)
    (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simStartWireBodyWord κ i w (.gate (.and w₁ w₂)) s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n *
            ((encNat w).length + (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length) +
          simGrowthConst n κ c) := by
  have hmh : ∀ loc : Bool, (encMultiHComWordState
      (mhCommitWord s.mh i (mpGMWMultiSlot n κ w .locAnd) loc)).length ≤
      (encMultiHComWordState s.mh).length + (8 * slotLenBound n κ c + 16 * n + 32) := fun loc => by
    have := len_ms_le (n := n) (κ := κ) (sl := .locAnd) hw (by simp [AuthGMWMultiSlot.inBounds])
    exact (mhlen_commit_le s.mh i (mpGMWMultiSlot n κ w .locAnd) loc).trans (by omega)
  have hst : ∀ b : Bool, (encWireState n { (s.st.party i).wire with
      wireCmd := (w, .gate (.and w₁ w₂)) :: (s.st.party i).wire.wireCmd
      started := w :: (s.st.party i).wire.started
      locAnd := (w, b) :: (s.st.party i).wire.locAnd }).length ≤
      (encWireState n (s.st.party i).wire).length +
        (20 * (encNat w).length + 4 * (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length + 20) :=
    fun b => by enc_len [length_encWire, encList_cons]
  dsimp only [simStartWireBodyWord, wireOpAsInput, wireOpAsAnd]
  refine slen_le_budget_of (slen_wire_mh_hm_le s i _ _ _ (hst _) (hmh _)
    (hmlen_startWireAnd_le hw i s.hm _)) ?_
  have hmul : pairCount n * (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length ≤
      (pairCount n + 1) *
        ((encNat w).length + (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length) := by
    nlinarith only []
  nlinarith only [hmul]

private theorem slen_simStartWireBody_le {n κ c w : ℕ} (hw : w < c) (i : Fin n)
    (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simStartWireBodyWord κ i w op s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((encNat w).length + (encAuthGMWWireOp n op).length) +
          simGrowthConst n κ c) := by
  cases hi : wireOpAsInput (some op) with
  | some owner => exact slen_simStartWireBody_input_le hw i owner op s hi
  | none =>
    cases ha : wireOpAsAnd (some op) with
    | some _ =>
      rcases op with _ | (_ | _ | _ | ⟨w₁, w₂⟩) <;>
        simp only [wireOpAsAnd, reduceCtorEq, Option.some.injEq] at ha
      exact slen_simStartWireBody_and_le hw i s
    | none =>
      have hS := len_ms_le (n := n) (κ := κ) (sl := .share) hw
        (by simp [AuthGMWMultiSlot.inBounds])
      have hPS := len_ps_le (n := n) (κ := κ) (sl := .share) hw
        (by simp [AuthGMWPairSlot.inBounds])
      let sh := AuthGMWWordState.localShareWord i (s.st.party i).wire.share op
      have hmh1 := mhlen_commit_le s.mh i (mpGMWMultiSlot n κ w .share) sh
      have hhm := hmlen_applyStep_le s.hm i _ fun _ _ =>
        len_encHComMulInput_commit_le (b := sh) hPS
      have hst : ∀ b : Bool, (encWireState n { (s.st.party i).wire with
          wireCmd := (w, op) :: (s.st.party i).wire.wireCmd
          started := w :: (s.st.party i).wire.started
          share := (w, b) :: (s.st.party i).wire.share }).length ≤
          (encWireState n (s.st.party i).wire).length +
            (20 * (encNat w).length + 4 * (encAuthGMWWireOp n op).length + 20) :=
        fun b => by enc_len [length_encWire, encList_cons]
      have hmh : (encMultiHComWordState (match mpGMWGateOpen κ i w op with
          | some (ids, exp) =>
            mhSetOpenedWord (mhCommitWord s.mh i (mpGMWMultiSlot n κ w .share) sh) i ids exp
          | none => mhCommitWord s.mh i (mpGMWMultiSlot n κ w .share) sh)).length ≤
          (encMultiHComWordState s.mh).length +
            (48 * (encAuthGMWWireOp n op).length + 64 * slotLenBound n κ c + 32 * n + 80) := by
        cases hgo : mpGMWGateOpen κ i w op with
        | none => dsimp only; exact hmh1.trans (by omega)
        | some p =>
          dsimp only
          have hids := len_gateOpen_le hw hgo
          have hmh2 := mhlen_setOpened_le (mhCommitWord s.mh i (mpGMWMultiSlot n κ w .share) sh)
            i p.1 p.2
          omega
      dsimp only [simStartWireBodyWord]; rw [hi, ha]
      exact slen_le_budget_of (slen_wire_mh_hm_le s i _ _ _ (hst sh) hmh hhm)
        (by nlinarith only [])

private theorem slen_simFinishInput_le {n κ c : ℕ} (i : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simFinishInputWord κ c i w s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * (encNat w).length + simGrowthConst n κ c) := by
  dsimp only [simFinishInputWord]; split_ifs with hg
  · have hw : w < c := by simp_all
    have hS := len_ms_le (n := n) (κ := κ) (sl := .share) hw
      (by simp [AuthGMWMultiSlot.inBounds])
    have hPS := len_ps_le (n := n) (κ := κ) (sl := .share) hw
      (by simp [AuthGMWPairSlot.inBounds])
    have hhm1 : ∀ b : Bool, (encFinFn (pairCount n) encHComMulWordState
        (applyPairPeersWord i (fun role _ =>
          hmStepWord role (.commit (mpGMWPairSlot κ w .share) b)) s.hm)).length ≤
        (encFinFn (pairCount n) encHComMulWordState s.hm).length +
          2 * pairCount n * (128 * (2 * slotLenBound n κ c + 8) + 512) :=
      fun b => hmlen_applyStep_le s.hm i _ fun _ _ => len_encHComMulInput_commit_le (b := b) hPS
    have hmh : ∀ b : Bool, (encMultiHComWordState
        (mhCommitWord s.mh i (mpGMWMultiSlot n κ w .share) b)).length ≤
        (encMultiHComWordState s.mh).length + (8 * slotLenBound n κ c + 16 * n + 32) :=
      fun b => (mhlen_commit_le s.mh i (mpGMWMultiSlot n κ w .share) b).trans (by omega)
    have hst : ∀ b : Bool, (encWireState n { (s.st.party i).wire with
        share := (w, b) :: (s.st.party i).wire.share }).length ≤
        (encWireState n (s.st.party i).wire).length + (8 * (encNat w).length + 10) :=
      fun b => by enc_len [length_encWire, encList_cons]
    cases wireOpAsInput ((s.st.party i).wireCmdAt c w)
    · dsimp only; exact Nat.le_add_right _ _
    · rename_i owner; dsimp only
      split_ifs
      · cases collectPeerMulWord s.hm i (mpGMWMulId κ w .input) with
        | none => exact Nat.le_add_right _ _
        | some _ =>
          exact slen_le_budget_of (slen_wire_mh_hm_le s i _ _ _ (hst _) (hmh _) (hhm1 _))
            (by nlinarith only [])
      · cases authGMWExtractMulShare
            (pairReplyWord s.hm i owner (.queryMul (mpGMWMulId κ w .input))) with
        | none => exact Nat.le_add_right _ _
        | some _ =>
          have hlin := (len_pairLins_le (n := n) (κ := κ) hw 0).1
          have hhm2 (b : Bool) := hmlen_updBankOpened_le (applyPairPeersWord i (fun role _ =>
              hmStepWord role (.commit (mpGMWPairSlot κ w .share) b)) s.hm) i owner
            (mpGMWPairLinIn κ w) false
          exact slen_le_budget_of (slen_wire_mh_hm_le s i _ _ _ (hst _) (hmh _)
            (dHM := 2 * pairCount n * (128 * (2 * slotLenBound n κ c + 8) + 512) +
              2 * (32 * (3 * (2 * slotLenBound n κ c + 1)) + 128))
            ((fun b => (hhm2 b).trans (by have := hhm1 b; omega)) _)) (by nlinarith only [])
  · exact Nat.le_add_right _ _

private theorem slen_simFinishAnd_le {n κ c : ℕ} (i : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simFinishAndWord κ c i w s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * (encNat w).length + simGrowthConst n κ c) := by
  dsimp only [simFinishAndWord]; split_ifs with hg
  · have hw : w < c := by simp_all
    cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
    | none => exact Nat.le_add_right _ _
    | some _ =>
      have hS := len_ms_le (n := n) (κ := κ) (sl := .share) hw
        (by simp [AuthGMWMultiSlot.inBounds])
      have hC := len_ps_le (n := n) (κ := κ) (sl := .cross) hw
        (by simp [AuthGMWPairSlot.inBounds])
      have hC2 := len_ps_le (n := n) (κ := κ) (sl := .share) hw
        (by simp [AuthGMWPairSlot.inBounds])
      have hlin := len_linAnd_le (n := n) (κ := κ) hw i
      have hpl := (len_pairLins_le (n := n) (κ := κ) hw 0).2.1
      let cross := (collectPeerCrossWord s.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).2
      let sh := ((s.st.party i).wire.locAnd.lookup w).getD false ^^ xorPeers i cross
      let mh1 := mhCommitCrossAllWord κ w i cross s.mh
      have hmh : (encMultiHComWordState (mhSetOpenedWord
          (mhCommitWord mh1 i (mpGMWMultiSlot n κ w .share) sh)
          i (mpGMWLinAnd κ w i) false)).length ≤
          (encMultiHComWordState s.mh).length +
            (n * (8 * slotLenBound n κ c + 16 * n + 32) +
              (8 * slotLenBound n κ c + 16 * n + 32) +
              (8 * ((n + 2) * (2 * slotLenBound n κ c + 1)) + 16 * n + 18)) := by
        have h1 := mhlen_commitCrossAll_le κ w i cross s.mh fun j =>
          len_ms_le (n := n) (κ := κ) (sl := .cross j) hw (by simp [AuthGMWMultiSlot.inBounds])
        have h2 := mhlen_commit_le mh1 i (mpGMWMultiSlot n κ w .share) sh
        have h3 := mhlen_setOpened_le (mhCommitWord mh1 i (mpGMWMultiSlot n κ w .share) sh)
          i (mpGMWLinAnd κ w i) false
        dsimp only [mh1] at h2 h3 ⊢
        omega
      let hm1 := applyPairPeersWord i (fun role j h =>
        (hmStepWord role (.commit (mpGMWPairSlot κ w .cross) (cross j)) h).setBankOpened
          role (mpGMWPairLinCross κ w) false) s.hm
      have hhm1 : (encFinFn (pairCount n) encHComMulWordState hm1).length ≤
          (encFinFn (pairCount n) encHComMulWordState s.hm).length +
            2 * pairCount n * (128 * (2 * slotLenBound n κ c + 8) + 512 +
              (32 * (3 * (2 * slotLenBound n κ c + 1)) + 128)) :=
        hmlen_applyPairPeers_le s.hm i _ fun role j h => by
          have h1 := hmlen_stepInput_le h role _ (len_encHComMulInput_commit_le (b := cross j) hC)
          have h2 := hmlen_setBankOpened_le
            (hmStepWord role (.commit (mpGMWPairSlot κ w .cross) (cross j)) h)
            role (mpGMWPairLinCross κ w) false
          omega
      have hcr := length_encBoolRow cross
      have hst : (encWireState n { (s.st.party i).wire with
          share := (w, sh) :: (s.st.party i).wire.share
          crossShare := (w, cross) :: (s.st.party i).wire.crossShare }).length ≤
          (encWireState n (s.st.party i).wire).length +
            (16 * (encNat w).length + 12 * n + 20) := by
        enc_len [length_encWire, encList_cons]
      have hhm2 := hmlen_applyStep_le hm1 i (fun _ _ => .commit (mpGMWPairSlot κ w .share) sh)
        fun _ _ => len_encHComMulInput_commit_le (b := sh) hC2
      have hhm_all := hhm2.trans ((Nat.add_le_add_right hhm1 _).trans_eq (Nat.add_assoc _ _ _))
      exact slen_le_budget_of (slen_wire_mh_hm_le s i _ _ _ hst hmh hhm_all) (by nlinarith only [])
  · cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) <;> exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

private theorem sgw_simInitZero {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (s : AuthGMWSimWordState n) :
    SimGrowsWithin lim κ c (encAuthGMWNetQ n (.initZero i)).length s
      (pure (.ack, simInitZeroWord C i s)) := by
  refine sgw_pure ?_
  dsimp only [simInitZeroWord]; split_ifs <;> try exact Nat.le_add_right _ _
  have hcom := len_encHComMulInput_commit_le (id := mpGMWPairZero) (b := false) (B := 4) (by decide)
  have hhm := hmlen_applyStep_le s.hm i _ fun _ _ => hcom
  have hst : ∀ a : WireState n, (encWireState n { a with zeroCommitted := true }).length ≤
      (encWireState n a).length + 0 := fun a => by enc_len [length_encWire]
  exact slen_le_budget_of
    (slen_wire_mh_hm_le s i _ s.mh _ (hst (s.st.party i).wire) (le_add_zero _) hhm)
    (by nlinarith only [])

private theorem sgw_simStartWire {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    SimGrowsWithin lim κ c (encAuthGMWNetQ n (.startWire i w op)).length s
      ((fun s' => (.ack, s')) <$> simStartWireWord κ c C i w op s) := by
  have hq : (encNat w).length + (encAuthGMWWireOp n op).length ≤
      (encAuthGMWNetQ n (.startWire i w op)).length := by enc_netq
  dsimp only [simStartWireWord]
  refine @ssg_to_sgw n _ lim κ c _ s .ack _ (ssg_ite (fun _ => ssg_self) fun _ =>
    ssg_ite (fun hg => ssg_bind fun br => ssg_pure ?_) fun _ => ssg_self)
  split_ifs
  · have hw : w < c := by simp_all
    exact (slen_simStartWireBody_le hw i op s).trans
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _) _)
  · exact Nat.le_add_right _ _

private theorem slen_simSacStartBody_le {n κ c w w₂ t : ℕ} (hw : w < c) (h2 : w₂ < c)
    (ht : t < κ + 1) (i : Fin n) (a : Bool) (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simSacStartBodyWord κ i w w₂ t a s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((encNat w).length + (encNat t).length) + simGrowthConst n κ c) := by
  have hS := len_ms_le (n := n) (κ := κ) (sl := .sacMask t) hw ht
  have hP := len_ps_le (n := n) (κ := κ) (sl := .sacMask t) hw ht
  have hS2 := len_ps_le (n := n) (κ := κ) (sl := .share) h2 (by simp [AuthGMWPairSlot.inBounds])
  have hcom := len_encHComMulInput_commit_le (b := a) hP
  have hAY := len_encHComMulInput_reqMul_le (sp := mpGMWSpecSacAY κ w w₂ t)
    (len_mid_le (n := n) (κ := κ) (mid := .sacAY t) hw ht) hP hS2
    (len_ps_le (n := n) (κ := κ) (sl := .sacMulAY t) hw ht)
    (len_ps_le (n := n) (κ := κ) (sl := .sacMulAY t) hw ht)
  have hYA := len_encHComMulInput_reqMul_le (sp := mpGMWSpecSacYA κ w w₂ t)
    (len_mid_le (n := n) (κ := κ) (mid := .sacYA t) hw ht) hS2 hP
    (len_ps_le (n := n) (κ := κ) (sl := .sacMulYA t) hw ht)
    (len_ps_le (n := n) (κ := κ) (sl := .sacMulYA t) hw ht)
  have hhm : (encFinFn (pairCount n) encHComMulWordState
      (applyPairPeersWord i (fun role _ h =>
        let h1 := hmStepWord role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h
        let h2 := hmStepWord role (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)) h1
        hmStepWord role (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t)) h2)
        s.hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length +
        2 * pairCount n * (4608 * slotLenBound n κ c + 12288) := by
    refine hmlen_applyPairPeers_le s.hm i _ (d := 4608 * slotLenBound n κ c + 12288)
      fun role _ h => ?_
    have e1 := hmlen_stepInput_le h role _ hcom
    have e2 := hmlen_stepInput_le (hmStepWord role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h)
      role _ hAY
    have e3 := hmlen_stepInput_le (hmStepWord role (.reqMul (mpGMWMulId κ w (.sacAY t))
      (mpGMWSpecSacAY κ w w₂ t)) (hmStepWord role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h))
      role _ hYA
    exact (e3.trans (Nat.add_le_add_right (e2.trans (Nat.add_le_add_right e1 _)) _)).trans
      (by omega)
  have hmh := mhlen_commit_le s.mh i (mpGMWMultiSlot n κ w (.sacMask t)) a
  have hsc : (encSacState { (s.st.party i).sac with
      mask := ((w, t), a) :: (s.st.party i).sac.mask }).length ≤
      (encSacState (s.st.party i).sac).length +
        (16 * (encNat w).length + 8 * (encNat t).length + 20) := by
    enc_len [length_encSac, encList_cons]
  dsimp only [simSacStartBodyWord]
  exact slen_le_budget_of (slen_sac_mh_hm_le s i _ _ _ hsc hmh hhm) (by nlinarith only [hS])

private theorem slen_sac_simple_le {n κ c qlen : ℕ} (s : AuthGMWSimWordState n) (i : Fin n)
    (w t : ℕ) (hq : (encNat w).length + (encNat t).length ≤ qlen) (sc : SacState)
    (hl : (encSacState sc).length ≤ (encSacState (s.st.party i).sac).length +
      (24 * (encNat w).length + 12 * (encNat t).length + 24))
    (mh' : MultiHComWordState) (hmh : (encMultiHComWordState mh').length ≤
      (encMultiHComWordState s.mh).length + (48 * slotLenBound n κ c + 16 * n + 48)) :
    (encAuthGMWSimWordState n { s with st := s.st.updSac i sc, mh := mh' }).length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c) := by
  have h1 := slen_sac_mh_hm_le s i sc mh' s.hm hl hmh (le_add_zero _)
  have hq' : 384 * (encNat w).length + 192 * (encNat t).length ≤ 384 * qlen := by omega
  exact slen_le_budget_of h1 (by nlinarith only [hq'])

private theorem ssg_simSacStart {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimStateGrows lim κ c ((encNat w).length + (encNat t).length) s
      (simSacStartWord κ c C i w t s) := by
  dsimp only [simSacStartWord]
  refine ssg_ite (fun hg => ?_) fun _ => ssg_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases ha : wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact ssg_self
  | some ws =>
    have ⟨_, h2⟩ := wireOpAsAnd_wireCmdAt_lt ha
    exact ssg_ite (fun _ => ssg_pure (slen_simSacStartBody_le hw h2 ht i false s))
      fun _ => ssg_bind fun a => ssg_pure (slen_simSacStartBody_le hw h2 ht i a s)

private theorem slen_simSacFinishProd_le {n κ c : ℕ} (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simSacFinishProdWord κ c i w t s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((encNat w).length + (encNat t).length) + simGrowthConst n κ c) := by
  dsimp only [simSacFinishProdWord]; split_ifs with hg
  · obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
    cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
    | none => exact Nat.le_add_right _ _
    | some _ =>
      cases collectPeerMulPairXorWord s.hm i _ _ with
      | none => exact Nat.le_add_right _ _
      | some _ =>
        exact slen_sac_simple_le s i w t le_rfl _ (by enc_len [length_encSac, encList_cons]) _
          ((mhlen_commit_le s.mh i (mpGMWMultiSlot n κ w (.sacProd t)) _).trans (by
            have := len_ms_le (n := n) (sl := .sacProd t) hw ht; omega))
  · exact Nat.le_add_right _ _

private theorem ssg_simSacCommitCoin {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimStateGrows lim κ c ((encNat w).length + (encNat t).length) s
      (simSacCommitCoinWord κ c C i w t s) := by
  dsimp only [simSacCommitCoinWord]
  refine ssg_ite (fun hg => ?_) fun _ => ssg_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact ssg_self
  | some _ =>
    refine ssg_ite (fun _ => ?_) fun _ => ssg_self
    have hmk (eBit : Bool) : (encAuthGMWSimWordState n
        { s with
          st := s.st.updSac i
            { (s.st.party i).sac with coin := ((w, t), eBit) :: (s.st.party i).sac.coin },
          mh := mhCommitWord s.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit }).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((encNat w).length + (encNat t).length) + simGrowthConst n κ c) :=
      slen_sac_simple_le s i w t le_rfl _ (by enc_len [length_encSac, encList_cons]) _
        ((mhlen_commit_le s.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit).trans (by
          have := len_ms_le (n := n) (sl := .sacCoin t) hw ht; omega))
    exact ssg_ite (fun _ => ssg_pure (hmk false)) fun _ => ssg_bind fun e => ssg_pure (hmk e)

private theorem ssg_simSacOpenCoin {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimStateGrows lim κ c ((encNat w).length + (encNat t).length) s
      (simSacOpenCoinWord κ c C i w t s) := by
  dsimp only [simSacOpenCoinWord]
  refine ssg_ite (fun hg => ?_) fun _ => ssg_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  have hids := (len_sacIds_le (n := n) (w₁ := 0) (w₂ := 0) hw ht).1
  have hmh := mhlen_setOpened_le s.mh i (mpGMWSacCoinIds n κ w t)
  exact ssg_ite (fun _ => ssg_bind fun eBit => ssg_pure (slen_sac_simple_le s i w t le_rfl _
      (by enc_len [length_encSac, encList_cons]) _ ((hmh eBit).trans (by omega))))
    fun _ => ssg_pure (slen_sac_simple_le s i w t le_rfl _
      (by enc_len [length_encSac, encList_cons]) _ ((hmh _).trans (by omega)))

private theorem ssg_simSacOpenD {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimStateGrows lim κ c ((encNat w).length + (encNat t).length) s
      (simSacOpenDWord κ c C i w t s) := by
  dsimp only [simSacOpenDWord]
  refine ssg_ite (fun hg => ?_) fun _ => ssg_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases ha : wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact ssg_self
  | some ws =>
    have ⟨h1, _⟩ := wireOpAsAnd_wireCmdAt_lt ha
    cases collectPeerMHOpenWord s.mh i (mpGMWSacCoinIds n κ w t) with
    | none => exact ssg_self
    | some peerE =>
      let e := ((s.st.party i).sac.coin.lookup (w, t)).getD false ^^ peerE
      have hids := (len_sacIds_le (n := n) (w₁ := ws.1) (w₂ := 0) hw ht).2.1 e h1
      have hmh := mhlen_setOpened_le s.mh i (mpGMWSacDIds n κ w ws.1 t e)
      have hsc : (encSacState { (s.st.party i).sac with
          dOpen := ((w, t), e) :: (s.st.party i).sac.dOpen }).length ≤
          (encSacState (s.st.party i).sac).length +
            (16 * (encNat w).length + 8 * (encNat t).length + 20) := by
        enc_len [length_encSac, encList_cons]
      have hbase (dVal : Bool) : (encAuthGMWSimWordState n
          { s with
            st := s.st.updSac i
              { (s.st.party i).sac with dOpen := ((w, t), e) :: (s.st.party i).sac.dOpen },
            mh := mhSetOpenedWord s.mh i (mpGMWSacDIds n κ w ws.1 t e) dVal }).length ≤
          (encAuthGMWSimWordState n s).length +
            (256 * (encNat w).length + 128 * (encNat t).length +
              2 * (48 * slotLenBound n κ c + 16 * n + 48) + 320) :=
        (slen_sac_mh_hm_le s i _ _ s.hm hsc
          (dMH := 48 * slotLenBound n κ c + 16 * n + 48) ((hmh dVal).trans (by omega))
          (le_add_zero _)).trans (by omega)
      refine ssg_ite (fun _ => ssg_bind fun d0 => ssg_pure ?_) fun _ => ssg_pure ?_
      · let sc' : SacState := { (s.st.party i).sac with
          dOpen := ((w, t), e) :: (s.st.party i).sac.dOpen }
        let mh' := mhSetOpenedWord s.mh i (mpGMWSacDIds n κ w ws.1 t e) d0
        have hpiv := slen_updPivotSacD_le { s with st := s.st.updSac i sc', mh := mh' } w t d0
        exact slen_le_budget_of
          ((hpiv.trans (Nat.add_le_add_right (hbase d0) _)).trans_eq (Nat.add_assoc _ _ _))
          (by nlinarith only [])
      · exact slen_le_budget_of (hbase _) (by nlinarith only [])

private theorem slen_simSacOpenVBody_le {n κ c w w₂ t : ℕ} (s : AuthGMWSimWordState n)
    (i : Fin n) (hw : w < c) (ht : t < κ + 1) (h2 : w₂ < c) (e d v : Bool) :
    let sc' : SacState :=
      { (s.st.party i).sac with vOpen := ((w, t), d) :: (s.st.party i).sac.vOpen }
    (encAuthGMWSimWordState n { s with
      st := s.st.updSac i sc'
      mh := mhSetOpenedWord s.mh i (mpGMWSacVIds n κ w w₂ t e d) v }).length ≤
      (encAuthGMWSimWordState n s).length +
        (16 * (16 * (encNat w).length + 8 * (encNat t).length + 20) +
          2 * (48 * slotLenBound n κ c + 16 * n + 48) + 0) := by
  intro sc'
  have hids := (len_sacIds_le (n := n) (w₁ := 0) (w₂ := w₂) hw ht).2.2 e d h2
  have hmh : (encMultiHComWordState
      (mhSetOpenedWord s.mh i (mpGMWSacVIds n κ w w₂ t e d) v)).length ≤
      (encMultiHComWordState s.mh).length + (48 * slotLenBound n κ c + 16 * n + 48) :=
    (mhlen_setOpened_le s.mh i (mpGMWSacVIds n κ w w₂ t e d) v).trans (by omega)
  have hsc : (encSacState sc').length ≤
      (encSacState (s.st.party i).sac).length +
        (16 * (encNat w).length + 8 * (encNat t).length + 20) := by
    dsimp only [sc']; enc_len [length_encSac, encList_cons]
  exact slen_sac_mh_hm_le s i sc' _ s.hm hsc hmh (le_add_zero _)

private theorem slen_simSacOpenV_le {n κ c : ℕ} (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simSacOpenVWord κ c C i w t s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((encNat w).length + (encNat t).length) + simGrowthConst n κ c) := by
  dsimp only [simSacOpenVWord]; split_ifs with hg hpiv
  · obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
    cases ha : wireOpAsAnd ((s.st.party i).wireCmdAt c w) <;> dsimp only
    · exact Nat.le_add_right _ _
    · rename_i ws
      have ⟨_, h2⟩ := wireOpAsAnd_wireCmdAt_lt ha
      cases collectPeerMHOpenWord s.mh i _ <;> dsimp only
      · exact Nat.le_add_right _ _
      · rename_i peerD
        let e := ((s.st.party i).sac.dOpen.lookup (w, t)).getD false
        let d := ((s.pivotSacD.lookup (w, t)).getD false) ^^ peerD
        let sc' : SacState := { (s.st.party i).sac with
          vOpen := ((w, t), d) :: (s.st.party i).sac.vOpen }
        let v0 := pivotSacVValWord κ C i s.mh s.hm w ws.1 ws.2 t e d
        have hbase := slen_simSacOpenVBody_le (κ := κ) (c := c) s i hw ht h2 e d v0
        have hpv := slen_updPivotSacV_le { s with
          st := s.st.updSac i sc'
          mh := mhSetOpenedWord s.mh i (mpGMWSacVIds n κ w ws.2 t e d) v0 } w t v0
        exact slen_le_budget_of
          ((hpv.trans (Nat.add_le_add_right hbase _)).trans_eq (Nat.add_assoc _ _ _))
          (by nlinarith only [])
  · obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
    cases ha : wireOpAsAnd ((s.st.party i).wireCmdAt c w) <;> dsimp only
    · exact Nat.le_add_right _ _
    · rename_i ws
      have ⟨_, h2⟩ := wireOpAsAnd_wireCmdAt_lt ha
      cases collectPeerMHOpenWord s.mh i _ <;> dsimp only
      · exact Nat.le_add_right _ _
      · rename_i peerD
        let e := ((s.st.party i).sac.dOpen.lookup (w, t)).getD false
        let d := (((s.st.party i).sac.mask.lookup (w, t)).getD false) ^^
          (e && ((s.st.party i).wire.share.lookup ws.1).getD false) ^^ peerD
        exact slen_le_budget_of
          (slen_simSacOpenVBody_le (κ := κ) (c := c) s i hw ht h2 e d _) (by nlinarith only [])
  · exact Nat.le_add_right _ _

private theorem slen_simSacVerify_le {n κ c : ℕ} (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simSacVerifyWord κ c C i w t s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((encNat w).length + (encNat t).length) + simGrowthConst n κ c) := by
  dsimp only [simSacVerifyWord]
  let sc' : SacState := { (s.st.party i).sac with
    verified := (w, t) :: (s.st.party i).sac.verified }
  have hleaf : (encAuthGMWSimWordState n { s with st := s.st.updSac i sc' }).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((encNat w).length + (encNat t).length) + simGrowthConst n κ c) := by
    have hsc : (encSacState sc').length ≤ (encSacState (s.st.party i).sac).length +
        (4 * (encNat w).length + 2 * (encNat t).length + 8) := by
      dsimp only [sc']; enc_len [length_encSac, encList_cons]
    exact slen_le_budget_of (slen_sac_mh_hm_le s i sc' s.mh s.hm hsc (le_add_zero _)
      (le_add_zero _)) (by nlinarith only [])
  by_cases hg :
      (decide (w < c) && decide (t < κ + 1) && !(s.st.party i).openSt.aborted &&
        ((s.st.party i).sac.vOpen.lookup (w, t)).isSome &&
        !(s.st.party i).sac.verified.contains (w, t)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
    cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) <;> dsimp only
    · exact Nat.le_add_right _ _
    · cases collectPeerMHOpenWord s.mh i _ <;> dsimp only
      · exact Nat.le_add_right _ _
      · split_ifs <;> first | exact hleaf | exact Nat.le_add_right _ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]; exact Nat.le_add_right _ _

private theorem sgw_simSyncCommitMask {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (s : AuthGMWSimWordState n) :
    SimGrowsWithin lim κ c (encAuthGMWSyncKey n sk).length s
      (simSyncCommitMaskWord κ c C sk s) := by
  dsimp only [simSyncCommitMaskWord]
  refine sgw_ite (fun _ => sgw_ite (fun hg => ?_) fun _ => sgw_self) fun _ => sgw_self
  obtain ⟨hw, hr, hk, _, _⟩ := syncKey_valid_parts (by simp_all : sk.valid κ c = true)
  have hbody (r : Bool) : SimGrowsWithin lim κ c (encAuthGMWSyncKey n sk).length s
      (pure (.ack, simSyncCommitBodyWord κ sk r s)) := by
    have hmh := mhlen_commit_le s.mh sk.sender
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) r
    have hms := len_ms_le (n := n) (κ := κ) (sl := .mask sk.verifier sk.kind sk.round) hw ⟨hk, hr⟩
    have hps := len_ps_le (n := n) (κ := κ) (sl := .mask sk.kind sk.round) hw ⟨hk, hr⟩
    have hhm := hmlen_updStep_le s.hm sk.sender sk.verifier _
      fun _ => len_encHComMulInput_commit_le (b := r) hps
    have hP : (encPartyState n { s.st.party sk.sender with
        syncMask := (sk, r) :: (s.st.party sk.sender).syncMask }).length ≤
        (encPartyState n (s.st.party sk.sender)).length +
          (8 * (encAuthGMWSyncKey n sk).length + 16) := by
      enc_len [length_encParty, encList_cons]
    exact sgw_pure (slen_le_budget_of (slen_updParty_mh_hm_le s sk.sender _ _ _ hP
      (dMH := 8 * slotLenBound n κ c + 16 * n + 32) (hmh.trans (by omega)) hhm)
      (by nlinarith only []))
  exact sgw_ite (fun _ => hbody false) fun _ => sgw_bind hbody

private theorem sgw_simSyncChallenge {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    SimGrowsWithin lim κ c (encAuthGMWSyncKey n sk).length s
      (simSyncChallengeWord κ c C sk b s) := by
  have hch (x : Bool) : SimGrowsWithin lim κ c (encAuthGMWSyncKey n sk).length s
      (pure (.pubBit (some x), { s with st := s.st.updSyncCh sk x })) :=
    sgw_pure (slen_le_budget_of (slen_updSt_le s _ (slen_updSyncCh_le s.st sk x))
      (by nlinarith only []))
  dsimp only [simSyncChallengeWord]
  exact sgw_ite (fun _ => sgw_ite (fun _ => sgw_ite (fun _ => hch b)
    fun _ => sgw_ite (fun _ => sgw_bind hch) fun _ => sgw_self) fun _ => sgw_self)
    fun _ => sgw_self

private theorem sgw_simSyncRespond {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    SimGrowsWithin lim κ c (encAuthGMWSyncKey n sk).length s
      (simSyncRespondWord κ c C sk b s) := by
  dsimp only [simSyncRespondWord]
  refine sgw_ite (fun _ => sgw_ite (fun hg => ?_) fun _ => sgw_self) fun _ => sgw_self
  cases s.st.pub.syncChallenge.lookup sk with
  | none => exact sgw_self
  | some ch =>
    refine sgw_ite (fun _ => sgw_pure (slen_le_budget_of
        (slen_updSt_le s _ (slen_updSyncResp_le s.st sk b)) (by nlinarith only [])))
      fun _ => sgw_ite (fun _ => ?_) fun _ => sgw_self
    have hbody (z : Bool) : SimGrowsWithin lim κ c (encAuthGMWSyncKey n sk).length s
        (pure (.pubBit (some z), simSyncRespondBodyWord κ sk ch z s)) := by
      obtain ⟨hm, hp⟩ := len_syncIds_le (n := n) (by simp_all : sk.valid κ c = true) ch
      have hmh := mhlen_setOpened_le s.mh sk.sender
        (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) z
      have hhm := hmlen_updBankOpened_le s.hm sk.sender sk.verifier
        (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) z
      exact sgw_pure (slen_le_budget_of (slen_mk3_le s _ _ _ (slen_updSyncResp_le s.st sk z)
        (dMH := 32 * slotLenBound n κ c + 16 * n + 40) (hmh.trans (by omega)) hhm)
        (by nlinarith only [hp]))
    exact sgw_ite (fun _ => sgw_bind hbody) fun _ => hbody _

private theorem slen_simSyncVerify_le {n κ c : ℕ} (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n (simSyncVerifyWord κ c C sk s)).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * (encAuthGMWSyncKey n sk).length + simGrowthConst n κ c) := by
  have hP : (encPartyState n { s.st.party sk.verifier with
      syncVerified := sk :: (s.st.party sk.verifier).syncVerified }).length ≤
      (encPartyState n (s.st.party sk.verifier)).length +
        (4 * (encAuthGMWSyncKey n sk).length + 2) := by
    enc_len [length_encParty, encList_cons]
  have hleaf : (encAuthGMWSimWordState n { s with
      st := s.st.updParty sk.verifier { s.st.party sk.verifier with
        syncVerified := sk :: (s.st.party sk.verifier).syncVerified } }).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * (encAuthGMWSyncKey n sk).length + simGrowthConst n κ c) :=
    slen_le_budget_of (slen_updParty_le s sk.verifier _ hP) (by nlinarith only [])
  dsimp only [simSyncVerifyWord]
  split_ifs
  · cases s.st.pub.syncChallenge.lookup sk <;> cases s.st.pub.syncResponse.lookup sk <;>
      dsimp only
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · split_ifs
      · exact hleaf
      · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

private theorem sgw_simSyncVerify {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (s : AuthGMWSimWordState n) :
    SimGrowsWithin lim κ c (encAuthGMWSyncKey n sk).length s
      (pure (.ack, simSyncVerifyWord κ c C sk s)) :=
  sgw_pure (slen_simSyncVerify_le C sk s)

private theorem ssg_simStartOpen {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    SimStateGrows lim κ c (encNat w).length s (simStartOpenWord κ c C i w r s) := by
  dsimp only [simStartOpenWord]
  refine ssg_ite (fun _ => ssg_ite (fun _ => ?_) fun _ => ssg_self)
    fun _ => ssg_ite (fun hg => ssg_bind fun br => ssg_ite (fun _ => ssg_pure ?_)
      fun _ => ssg_self) fun _ => ssg_self
  · exact ssg_pure (slen_le_budget_of (slen_updSt_le s _ (slen_updOpenReady_le s.st i w r))
      (by nlinarith only []))
  have hw : w < c := by simp_all
  have hreq (rRole : Fin 2) := len_encHComMulInput_reqMul_le (sp := mpGMWSpecPad κ w rRole)
    (len_mid_le (n := n) (κ := κ) (mid := .pad rRole) hw (by simp [AuthGMWMulId.inBounds]))
    (len_zero_le (n := n) (κ := κ) (c := c)) (len_zero_le (n := n) (κ := κ) (c := c))
    (len_ps_le (n := n) (κ := κ) (sl := .pad rRole) hw (by simp [AuthGMWPairSlot.inBounds]))
    (len_ps_le (n := n) (κ := κ) (sl := .pad rRole) hw (by simp [AuthGMWPairSlot.inBounds]))
  have hhm1 := hmlen_applyStep_le s.hm i _ fun _ j => hreq (pairRoleOf r j)
  have hhm2 := hmlen_updStep_le s.hm i r _ fun _ => hreq (pairRoleOf r i)
  have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin n)).le
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  let os' : OpenState n := { (s.st.party i).openSt with
    openStarted := (w, r) :: (s.st.party i).openSt.openStarted }
  have hos : (encOpenState n os').length ≤
      (encOpenState n (s.st.party i).openSt).length + (8 * (encNat w).length + 4 * n + 6) := by
    dsimp only [os']; enc_len [length_encOpen, encList_cons]
  have hst : (encHybridState n ((s.st.updOpen i os').updOpenReady i w r)).length ≤
      (encHybridState n s.st).length + (36 * (encNat w).length + 22 * n + 32) := by
    have hp : (encPartyState n { s.st.party i with openSt := os' }).length ≤
        (encPartyState n (s.st.party i)).length + (8 * (encNat w).length + 4 * n + 6) := by
      rw [length_encParty, length_encParty]; dsimp only; omega
    have hu : (encFinFn n (encPartyState n) (s.st.updOpen i os').party).length ≤
        (encFinFn n (encPartyState n) s.st.party).length +
          2 * (8 * (encNat w).length + 4 * n + 6) :=
      length_encFinFn_update_le (encPartyState n) s.st.party i
        { s.st.party i with openSt := os' } hp
    have hst0 : (encHybridState n (s.st.updOpen i os')).length ≤
        (encHybridState n s.st).length + 4 * (8 * (encNat w).length + 4 * n + 6) := by
      rw [length_encHybrid, length_encHybrid]
      dsimp only [HybridState.updOpen, HybridState.updParty] at hu ⊢
      linarith only [hu]
    exact (slen_updOpenReady_le (s.st.updOpen i os') i w r).trans
      ((Nat.add_le_add_right hst0 (4 * (encNat w).length + 6 * n + 8)).trans_eq (by ring))
  exact slen_le_budget_of (slen_mk3_le s _ s.mh _ hst (le_add_zero _)
      (dHM := 2 * (pairCount n + 1) * (128 * (16 * slotLenBound n κ c + 32) + 512))
      (by split_ifs; exacts [hhm1.trans (by nlinarith only []), hhm2.trans (by nlinarith only [])]))
    (by nlinarith only [])

private theorem ssg_simSendOpen {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    SimStateGrows lim κ c (encNat w).length s (simSendOpenWord κ c C i w r s) := by
  dsimp only [simSendOpenWord]
  refine ssg_ite (fun _ => ssg_ite (fun _ => ssg_self) fun _ => ssg_ite (fun hg => ?_)
    fun _ => ssg_self) fun _ => ssg_self
  have hw : w < c := by simp_all
  cases authGMWExtractMulShare (pairReplyWord s.hm i r _) with
  | none => exact ssg_self
  | some _ =>
    have hbody (d : Bool) : (encAuthGMWSimWordState n (simSendOpenBodyWord κ i r w d s)).length ≤
        (encAuthGMWSimWordState n s).length +
          (64 * (encNat w).length + 32 * n + 384 * slotLenBound n κ c + 512) := by
      have hlin := (len_pairLins_le (n := n) (κ := κ) hw (pairRoleOf r i)).2.2
      have hhm := hmlen_updBankOpened_le s.hm i r (mpGMWPairLinOpen κ w (pairRoleOf r i)) d
      have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin n)).le
      have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
      have hos : (encOpenState n { (s.st.party i).openSt with
          openSent := (w, r) :: (s.st.party i).openSt.openSent }).length ≤
          (encOpenState n (s.st.party i).openSt).length + (8 * (encNat w).length + 4 * n + 6) := by
        enc_len [length_encOpen, encList_cons]
      exact (slen_open_hm_le s i _ _ hos hhm).trans (by omega)
    refine ssg_ite (fun _ => ssg_ite (fun _ => ssg_bind fun _ => ssg_bind fun _ =>
        ssg_bind fun _ => ssg_pure ?_) fun _ => ssg_bind fun d => ssg_pure ?_)
      fun _ => ssg_pure ?_
    · exact slen_le_budget_of (hbody _) (by nlinarith only [])
    · have hpiv := slen_updPivotOpenD_le (simSendOpenBodyWord κ i r w d s) w r d
      exact slen_le_budget_of
        ((hpiv.trans (Nat.add_le_add_right (hbody d) _)).trans_eq (Nat.add_assoc _ _ _))
        (by nlinarith only [])
    · exact slen_le_budget_of (hbody _) (by nlinarith only [])

private theorem ssg_simFinalizeOpen {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    SimStateGrows lim κ c (encNat w).length s (simFinalizeOpenWord κ c C w r s) := by
  dsimp only [simFinalizeOpenWord]
  refine ssg_ite (fun _ => ssg_self) fun _ => ssg_ite (fun _ => ?_) fun _ => ssg_self
  cases collectPeerOpenWord κ w s.hm r with
  | none => exact ssg_self
  | some _ =>
    refine ssg_bind fun _ => ssg_bind fun _ => ssg_pure ?_
    have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
    have hos : (encOpenState n { (s.st.party r).openSt with
        opened := (w, false) :: (s.st.party r).openSt.opened }).length ≤
        (encOpenState n (s.st.party r).openSt).length + (8 * (encNat w).length + 10) := by
      enc_len [length_encOpen, encList_cons]
    exact slen_le_budget_of (slen_open_hm_le s r _ s.hm hos (le_add_zero _))
      (by nlinarith only [])

private theorem sgw_ite_pure {n : ℕ} [NeZero n] {lim κ c qlen : ℕ}
    {s s' : AuthGMWSimWordState n} {P : Prop} [Decidable P] {r : AuthGMWNetR}
    (h : (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c)) :
    SimGrowsWithin lim κ c qlen s (pure (r, if P then s else s')) := by
  by_cases hP : P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
    exact sgw_self
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
    exact sgw_pure h

/-- Every lowered activation of `simNetWord κ c C nq s` grows `encAuthGMWSimWordState n` by at
most `simGrowthSlope n * |(authGMWNetPort n).query nq| + simGrowthConst n κ c`, independently of
`s` and `lim`. -/
theorem length_simNetWord_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n) (y : AuthGMWNetR × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim (simNetWord κ c C nq s))) :
    (encAuthGMWSimWordState n y.2).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((authGMWNetPort n).query nq).length + simGrowthConst n κ c) := by
  have hgw : SimGrowsWithin lim κ c (encAuthGMWNetQ n nq).length s (simNetWord κ c C nq s) := by
    dsimp only [simNetWord]
    cases nq with
    | initZero i => exact sgw_simInitZero κ c lim C i s
    | startWire i w op => exact sgw_simStartWire κ c lim C i w op s
    | finishInputShare i w =>
      exact sgw_mono (sgw_ite_pure (slen_simFinishInput_le i w s)) (by enc_netq)
    | finishAndShare i w =>
      exact sgw_mono (sgw_ite_pure (slen_simFinishAnd_le i w s)) (by enc_netq)
    | sacStart i w t =>
      exact sgw_mono (sgw_ite (fun _ => sgw_self) fun _ =>
        ssg_to_sgw (ssg_simSacStart κ c lim C i w t s)) (by enc_netq)
    | sacFinishProd i w t =>
      exact sgw_mono (sgw_ite_pure (slen_simSacFinishProd_le i w t s)) (by enc_netq)
    | sacCommitCoin i w t =>
      exact sgw_mono (sgw_ite (fun _ => sgw_self) fun _ =>
        ssg_to_sgw (ssg_simSacCommitCoin κ c lim C i w t s)) (by enc_netq)
    | sacOpenCoin i w t =>
      exact sgw_mono (sgw_ite (fun _ => sgw_self) fun _ =>
        ssg_to_sgw (ssg_simSacOpenCoin κ c lim C i w t s)) (by enc_netq)
    | sacOpenD i w t =>
      exact sgw_mono (sgw_ite (fun _ => sgw_self) fun _ =>
        ssg_to_sgw (ssg_simSacOpenD κ c lim C i w t s)) (by enc_netq)
    | sacOpenV i w t =>
      exact sgw_mono (sgw_ite_pure (slen_simSacOpenV_le C i w t s)) (by enc_netq)
    | sacVerify i w t =>
      exact sgw_mono (sgw_ite_pure (slen_simSacVerify_le C i w t s)) (by enc_netq)
    | syncCommitMask sk => exact sgw_mono (sgw_simSyncCommitMask κ c lim C sk s) (by enc_netq)
    | syncChallenge sk b => exact sgw_mono (sgw_simSyncChallenge κ c lim C sk b s) (by enc_netq)
    | syncRespond sk b => exact sgw_mono (sgw_simSyncRespond κ c lim C sk b s) (by enc_netq)
    | syncVerify sk => exact sgw_mono (sgw_simSyncVerify κ c lim C sk s) (by enc_netq)
    | finalizeWire w op =>
      have hq : (encNat w).length ≤ (encAuthGMWNetQ n (.finalizeWire w op)).length := by
        enc_netq
      refine sgw_mono (ssg_to_sgw ?_) hq
      dsimp only [simFinalizeWireWord]
      cases pivot? C with
      | none => exact ssg_self
      | some _ =>
        refine ssg_ite (fun _ => ssg_bind fun _ => ssg_bind fun _ => ssg_pure ?_)
          fun _ => ssg_self
        exact slen_le_budget_of (slen_setReadyAll_le s C w) (by nlinarith only [])
    | startOpen i w r =>
      exact sgw_mono (ssg_to_sgw (ssg_simStartOpen κ c lim C i r w s)) (by enc_netq)
    | sendOpen i w r =>
      exact sgw_mono (ssg_to_sgw (ssg_simSendOpen κ c lim C i r w s)) (by enc_netq)
    | finalizeOpen w r =>
      exact sgw_mono (ssg_to_sgw (ssg_simFinalizeOpen κ c lim C w r s)) (by enc_netq)
    | abort =>
      exact ssg_to_sgw (ssg_ite (fun _ => ssg_ite (fun _ => ssg_self) fun _ => ssg_bind fun _ =>
        ssg_pure ((slen_setAbortAll_le s C).trans (Nat.le_add_right _ _))) fun _ => ssg_self)
  exact hgw y hy

end Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

end
