/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.NetBounds
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Encoded-State Growth, Reply-Length, and Request-Cost Bounds for `authGMWSimWord`

Proves the quantitative bounds consumed by `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState` to
assemble the uniform strict-PPT certificate for `authGMWSimWord n cap` and its composition via
`PPTCertificate.isPPT_comp_of_steady` (#1212):

1. **Initial state bound (`length_encAuthGMWSimWordState_init_le`):** `(encAuthGMWSimWordState n
   (init n κ c C)).length` is bounded by `simInitLenBound n κ c` (linear in `pairCount n` and
   `AuthGMWWordState.slotLenBound n κ c`, via the companion NetBounds module).
2. **State-independent additive growth (`length_simNetWord_le`, `bounds_handleWord`,
   `authGMWSimWord_stepBounds`):** every supported activation of `authGMWSimWord` (lowered over any
   reply bound) increases `(encAuthGMWSimWordState n s).length` by at most
   `simGrowthSlope n * |q| + simGrowthConst n κ (cap κ)`, independently of `s` and
   `PPTParam.replyBound` (reusing `AuthGMWWordState.slotLenBound`, `HComMulWordState` bounds, and
   `MultiHComWordState` transitions).
3. **Reply-length bounds (`bounds_handleWord`, `authGMWSimWord_stepBounds`):** outer `simNetWord`
   replies encode in at most `3` bits on `authGMWNetPort n` (`5` bits on `authGMWRealNetPort n`),
   session-`0` subroutine replies encode in `≤ 2 * |q| + 16` bits, and pairwise subroutine replies
   encode in `≤ (encAuthGMWSimWordState n s).length + 64 * |q| + 256` bits (matching
   `PPTCertificate.isPPT_comp_of_steady`).
4. **Outgoing request cost (`isCostBounded_handleWord`, `isCostBounded_authGMWSimWord`):** every
   activation issues ideal-network queries of total
   `(WordInterface.net (authGMWIdealNetPort n)).requestCost` at most `simCostBound n q`, depending
   only on `n` and `|(authGMWRealNetPort n).query q|`.
5. **Polytime growth witnesses (`computable_simStepFactor`, `polyBounded_simGrowth`):** ready-to-use
   `ComputableInPolyTime` and `PolyBounded` witnesses for `AuthGMWSimWordState`'s strict-PPT
   certificate.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.simStepFactor`, `simCostBound` (alongside
  `simGrowthSlope`, `simGrowthConst`, `simInitLenBound` re-exported from the companion
  NetBounds module): fixed-`n` step-factor and outgoing request-cost bounds.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.bounds_handleWord`, `authGMWSimWord_stepBounds`:
  combined reply-length and additive state-growth bounds for `handleWord` and `authGMWSimWord`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.isCostBounded_handleWord`,
  `isCostBounded_authGMWSimWord`: outgoing ideal-network `requestCost` bounds.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.computable_simStepFactor`,
  `polyBounded_simGrowth`: polynomial-time and polynomial-bound witnesses for downstream strict-PPT
  certification (with `length_encAuthGMWSimWordState_init_le` and `length_simNetWord_le`
  re-exported from the companion NetBounds module).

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

local macro "enc_netq" : tactic =>
  `(tactic| enc_len [encAuthGMWNetQ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    authGMWNetQEquiv, Equiv.coe_fn_mk])

/-! ### Step-factor and request-cost definitions -/

/-- Combined per-unit step factor `simGrowthSlope n + simGrowthConst n κ c` matching
`PPTCertificate.isPPT_comp_of_steady`. -/
@[expose] def simStepFactor (n κ c : ℕ) : ℕ :=
  simGrowthSlope n + simGrowthConst n κ c

/-- State-independent upper bound on the outgoing
`(WordInterface.net (authGMWIdealNetPort n)).requestCost` of one `handleWord` activation. -/
@[expose] noncomputable def simCostBound (n : ℕ) [NeZero n] (q : AuthGMWRealQ n) : ℕ :=
  (n + 2) * (2 * ((authGMWRealNetPort n).query q).length + 3 * n + 32)

/-! ### Shadow `MultiHComWordState` and pair-update helpers -/

private theorem slen_le_simBudget {n κ c qlen : ℕ} {s s' : AuthGMWSimWordState n} {d : ℕ}
    (h : (encAuthGMWSimWordState n s').length ≤ (encAuthGMWSimWordState n s).length + d)
    (hd : d ≤ 131072 * (pairCount n + n + 1) * qlen + 1048576) :
    (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c) := by
  have hc : 1048576 ≤ simGrowthConst n κ c := by unfold simGrowthConst; nlinarith
  unfold simGrowthSlope; omega

private theorem slen_updHm_le {n : ℕ} (s : AuthGMWSimWordState n) (e : Fin (pairCount n))
    (h' : HComMulWordState) {d : ℕ}
    (hd : (encHComMulWordState h').length ≤ (encHComMulWordState (s.hm e)).length + d) :
    (encAuthGMWSimWordState n { s with hm := Function.update s.hm e h' }).length ≤
      (encAuthGMWSimWordState n s).length + 2 * d :=
  (slen_mk3_le s s.st s.mh _ (Nat.le_add_right _ 0) (Nat.le_add_right _ 0)
    (length_encFinFn_update_le _ s.hm e h' hd)).trans (by omega)

private theorem mhlen_stepInput_le {n : ℕ} [NeZero n] (i : Fin n) (x : MultiHComInput n)
    (mh : MultiHComWordState) :
    (encMultiHComWordState (mh.stepInput i x).2).length ≤
      (encMultiHComWordState mh).length +
        (8 * ((multiHComPartyPort n).query (i, x)).length + 32) := by
  have hi := length_encNat_le_self i.val
  cases x with
  | commit id b =>
    have hq := length_commit_le_multiHComPartyPort i id b
    dsimp only [MultiHComWordState.stepInput]; split_ifs
    · rw [length_encMultiHCom, length_encMultiHCom, encList_cons]; dsimp only; enc_len
    · dsimp only; omega
  | openLin ids =>
    have hq := length_openLin_le_multiHComPartyPort i ids
    dsimp only [MultiHComWordState.stepInput]; split_ifs
    · rw [length_encMultiHCom, length_encMultiHCom, encList_cons]; dsimp only; enc_len
    · dsimp only; omega
  | queryCommit _ _ | queryOpen _ _ =>
    dsimp only [MultiHComWordState.stepInput]; split_ifs <;> (dsimp only; omega)

private theorem mhlen_stepBackdoor_le {n : ℕ} [NeZero n] (q : MultiHComBackdoor n)
    (mh : MultiHComWordState) :
    (encMultiHComWordState (mh.stepBackdoor q).2).length ≤
      (encMultiHComWordState mh).length + (8 * ((multiHComBackPort n).query q).length + 32) := by
  cases q with
  | queryCommit _ _ | queryOpen _ _ =>
    dsimp only [MultiHComWordState.stepBackdoor]; omega
  | deliverCommit sender id r =>
    have hq := length_deliverCommit_le_multiHComBackPort sender id r
    have hs := length_encNat_le_self sender.val
    have hr := length_encNat_le_self r.val
    dsimp only [MultiHComWordState.stepBackdoor]; split_ifs
    · rw [length_encMultiHCom, length_encMultiHCom, encList_cons]; dsimp only; enc_len
    · dsimp only; omega
  | deliverOpen sender ids r =>
    have hq := length_deliverOpen_le_multiHComBackPort sender ids r
    have hs := length_encNat_le_self sender.val
    have hr := length_encNat_le_self r.val
    dsimp only [MultiHComWordState.stepBackdoor]; split_ifs
    · rw [length_encMultiHCom, length_encMultiHCom, encList_cons]; dsimp only; enc_len
    · dsimp only; omega
  | abort sender =>
    have hq := length_abort_le_multiHComBackPort sender
    have hs := length_encNat_le_self sender.val
    dsimp only [MultiHComWordState.stepBackdoor]
    rw [length_encMultiHCom, length_encMultiHCom, encList_cons]; dsimp only; enc_len

/-! ### Subroutine handler, combined `handleWord` bounds, and polytime growth witnesses -/

private theorem bounds_simSubWord_zero {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (AuthGMWSubIn n 0) (AuthGMWSubBackQ n 0)) (s : AuthGMWSimWordState n) :
    let subQ0 : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n) := subQ
    let res := routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor subQ0 s.mh
    ((authGMWSubNetPort n 0).reply res.1).length ≤
        2 * ((authGMWSubNetPort n 0).query subQ).length + 16 ∧
      (encAuthGMWSimWordState n { s with mh := res.2 }).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWSubNetPort n 0).query subQ).length +
            simGrowthConst n κ c) := by
  intro subQ0 res
  have h1 := MultiHComWordState.stepInput_toMultiHComState (n := n)
  have h2 := MultiHComWordState.stepBackdoor_toMultiHComState (n := n)
  have hqm {qm qs : ℕ} (hle : qm ≤ qs) :
      16 * qm ≤ 131072 * (pairCount n + n + 1) * qs := by nlinarith only [hle]
  rcases subQ with ⟨i, x⟩ | bq
  · let x0 : MultiHComInput n := x
    change ((authGMWSubNetPort n 0).reply (routedPure C MultiHComWordState.stepInput
        MultiHComWordState.stepBackdoor (.inl (i, x0)) s.mh).1).length ≤ _ ∧
      (encAuthGMWSimWordState n { s with mh := (routedPure C MultiHComWordState.stepInput
        MultiHComWordState.stepBackdoor (.inl (i, x0)) s.mh).2 }).length ≤ _
    simp only [routedPure_inl]
    have hqq : ((authGMWSubNetPort n 0).query (.inl (i, x))).length =
        ((multiHComPartyPort n).query (i, x0)).length + 1 := rfl
    have hqr : ((authGMWSubNetPort n 0).reply (.inl (s.mh.stepInput i x0).1)).length =
        ((multiHComPartyPort n).reply (s.mh.stepInput i x0).1).length + 1 := rfl
    split_ifs
    · have hf : (s.mh.stepInput i x0).1 = ((s.mh.toMultiHComState n).stepInput i x0).1 :=
        congrArg Prod.fst (h1 i x0 s.mh)
      have hr := length_reply_multiHComPartyPort_le i x0 (s.mh.toMultiHComState n)
      have hs := slen_mk3_le s s.st (s.mh.stepInput i x0).2 s.hm (Nat.le_add_right _ 0)
        (mhlen_stepInput_le i x0 s.mh) (Nat.le_add_right _ 0)
      have hq' : ((multiHComPartyPort n).query (i, x0)).length ≤
          ((authGMWSubNetPort n 0).query (.inl (i, x))).length := by rw [hqq]; omega
      refine ⟨?_, slen_le_simBudget hs (by nlinarith only [hqm hq'])⟩
      change ((authGMWSubNetPort n 0).reply (.inl (s.mh.stepInput i x0).1)).length ≤
        2 * ((authGMWSubNetPort n 0).query (.inl (i, x))).length + 16
      rw [hqr, hqq, hf]
      omega
    · have hn : ((authGMWSubNetPort n 0).reply (.inl none)).length ≤ 16 := by
        change (false :: encSilentOption (encMultiHComOutput n) none).length ≤ 16
        simp
      refine ⟨?_, Nat.le_add_right _ _⟩
      change ((authGMWSubNetPort n 0).reply (.inl none)).length ≤
        2 * ((authGMWSubNetPort n 0).query (.inl (i, x))).length + 16
      exact hn.trans (Nat.le_add_left _ _)
  · let bq0 : MultiHComBackdoor n := bq
    change ((authGMWSubNetPort n 0).reply (routedPure C MultiHComWordState.stepInput
        MultiHComWordState.stepBackdoor (.inr bq0) s.mh).1).length ≤ _ ∧
      (encAuthGMWSimWordState n { s with mh := (routedPure C MultiHComWordState.stepInput
        MultiHComWordState.stepBackdoor (.inr bq0) s.mh).2 }).length ≤ _
    simp only [routedPure_inr]
    have hqq : ((authGMWSubNetPort n 0).query (.inr bq)).length =
        ((multiHComBackPort n).query bq0).length + 1 := rfl
    have hqr : ((authGMWSubNetPort n 0).reply (.inr (s.mh.stepBackdoor bq0).1)).length =
        ((multiHComBackPort n).reply (s.mh.stepBackdoor bq0).1).length + 1 := rfl
    have hf : (s.mh.stepBackdoor bq0).1 = ((s.mh.toMultiHComState n).stepBackdoor bq0).1 :=
      congrArg Prod.fst (h2 bq0 s.mh)
    have hr := length_reply_multiHComBackPort_le bq0 (s.mh.toMultiHComState n)
    have hs := slen_mk3_le s s.st (s.mh.stepBackdoor bq0).2 s.hm (Nat.le_add_right _ 0)
      (mhlen_stepBackdoor_le bq0 s.mh) (Nat.le_add_right _ 0)
    have hq' : ((multiHComBackPort n).query bq0).length ≤
        ((authGMWSubNetPort n 0).query (.inr bq)).length := by rw [hqq]; omega
    refine ⟨?_, slen_le_simBudget hs (by nlinarith only [hqm hq'])⟩
    change ((authGMWSubNetPort n 0).reply (.inr (s.mh.stepBackdoor bq0).1)).length ≤
      2 * ((authGMWSubNetPort n 0).query (.inr bq)).length + 16
    rw [hqr, hqq, hf]
    omega

private theorem hcomMulWordState_entry_le {n : ℕ} (s : AuthGMWSimWordState n)
    (e : Fin (pairCount n)) :
    (encHComMulWordState (s.hm e)).length ≤ (encAuthGMWSimWordState n s).length := by
  have h1 := length_encSimState s
  have h2 : (encHComMulWordState (s.hm e)).length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length := by
    rw [length_encFinFn]
    have hs := Finset.single_le_sum (f := fun k => 2 * (encHComMulWordState (s.hm k)).length + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    omega
  omega

private theorem bounds_simSubWord_pair_in {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (i : Fin n) (x : HComMulInput) (s : AuthGMWSimWordState n)
    (y : RoutedNetR HComMulOutput HComMulBackR × HComMulWordState)
    (hy : y ∈ (ProbComp.eval (simPairRoutedWord κ C e (.inl (i, x)) (s.hm e))).support) :
    ((authGMWSubNetPort n e.succ).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          64 * ((authGMWSubNetPort n e.succ).query (.inl (i, x))).length + 256 ∧
      (encAuthGMWSimWordState n { s with hm := Function.update s.hm e y.2 }).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWSubNetPort n e.succ).query (.inl (i, x))).length +
            simGrowthConst n κ c) := by
  rw [ProbComp.support_eval] at hy
  have hhm_le := hcomMulWordState_entry_le s e
  have hq : ∀ role : Fin 2, (hcomMulPartyPort.query (role, x)).length ≤
      ((authGMWSubNetPort n e.succ).query (.inl (i, x))).length + 4 := fun role => by
    have hr := ((length_encFinEnum_lt role).trans_eq (Nat.card_fin 2)).le
    change (encProd (encFinEnum (Fin 2)) encHComMulInput (role, x)).length ≤
      (false :: encProd (encFinEnum (Fin n)) encHComMulInput (i, x)).length + 4
    enc_len
  have hnone : ((authGMWSubNetPort n e.succ).reply (.inl none)).length ≤
        (encAuthGMWSimWordState n s).length +
          64 * ((authGMWSubNetPort n e.succ).query (.inl (i, x))).length + 256 ∧
      (encAuthGMWSimWordState n { s with hm := Function.update s.hm e (s.hm e) }).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWSubNetPort n e.succ).query (.inl (i, x))).length +
            simGrowthConst n κ c) := by
    have hn : ((authGMWSubNetPort n e.succ).reply (.inl none)).length ≤ 256 := by
      change (false :: encSilentOption encHComMulOutput none).length ≤ 256; simp
    rw [Function.update_eq_self]
    exact ⟨hn.trans (Nat.le_add_left _ _), Nat.le_add_right _ _⟩
  dsimp only [simPairRoutedWord] at hy; split_ifs at hy
  · rcases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with _ | role
    · simp only [hpi] at hy
      rw [OracleComp.eq_of_mem_supportWith_pure hy]; exact hnone
    · simp only [hpi] at hy
      rw [OracleComp.eq_of_mem_supportWith_pure hy]; dsimp only
      have hr := HComMulWordState.length_reply_stepInput_le role x (s.hm e)
      have hs : (encHComMulWordState ((s.hm e).stepInput role x).2).length ≤
          (encHComMulWordState (s.hm e)).length +
            64 * (hcomMulPartyPort.query (role, x)).length + 192 :=
        HComMulWordState.length_stepInput_le (role, x) (s.hm e)
      have hq' := hq role
      have hupd := slen_updHm_le s e _ (hs.trans_eq (Nat.add_assoc _ _ _))
      have hrep : ((authGMWSubNetPort n e.succ).reply (.inl ((s.hm e).stepInput role x).1 :
          RoutedNetR (AuthGMWSubOut n e.succ) (AuthGMWSubBackR n e.succ))).length =
          (hcomMulPartyPort.reply ((s.hm e).stepInput role x).1).length + 1 := rfl
      refine ⟨?_, slen_le_simBudget hupd (by nlinarith only [hq'])⟩
      change ((authGMWSubNetPort n e.succ).reply (.inl ((s.hm e).stepInput role x).1 :
        RoutedNetR (AuthGMWSubOut n e.succ) (AuthGMWSubBackR n e.succ))).length ≤ _
      omega
  · rw [OracleComp.eq_of_mem_supportWith_pure hy]; exact hnone

private theorem bounds_simSubWord_pair_back_cm {n : ℕ} [NeZero n] (κ c : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n)) (mId : ℕ) (cs : Bool) (s : AuthGMWSimWordState n)
    (res : HComMulBackR × HComMulWordState)
    (hres : res ∈ OracleComp.support (simPairBackdoorWord κ C e (.computeMul mId cs) (s.hm e)))
    (hq : (hcomMulBackPort.query (.computeMul mId cs)).length + 1 ≤
      ((authGMWSubNetPort n e.succ).query (.inr (.computeMul mId cs))).length) :
    ((authGMWSubNetPort n e.succ).reply (.inr res.1)).length ≤
        (encAuthGMWSimWordState n s).length +
          64 * ((authGMWSubNetPort n e.succ).query (.inr (.computeMul mId cs))).length + 256 ∧
      (encAuthGMWSimWordState n { s with hm := Function.update s.hm e res.2 }).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n *
            ((authGMWSubNetPort n e.succ).query (.inr (.computeMul mId cs))).length +
            simGrowthConst n κ c) := by
  have hAck : ((authGMWSubNetPort n e.succ).reply (.inr .ack)).length ≤ 256 := by
    change (true :: hcomMulBackPort.reply .ack).length ≤ 256
    simp only [List.length_cons, Order.add_one_le_iff]
    decide
  have hmul (v : Bool) :
      (encHComMulWordState (simPairComputeMulWith κ C e v mId cs (s.hm e))).length ≤
      (encHComMulWordState (s.hm e)).length +
        (64 * (hcomMulBackPort.query (.computeMul mId cs)).length + 192) := by
    dsimp only [simPairComputeMulWith]
    repeat' split
    all_goals first
      | omega
      | exact (HComMulWordState.length_addShares_le (s.hm e) mId cs _).trans (by omega)
  dsimp only [simPairBackdoorWord] at hres
  split_ifs at hres
  · obtain ⟨v, _, hres'⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
    rw [OracleComp.eq_of_mem_supportWith_pure hres']
    dsimp only
    exact ⟨hAck.trans (Nat.le_add_left _ _),
      slen_le_simBudget (slen_updHm_le s e _ (hmul v)) (by nlinarith only [hq])⟩
  · rw [OracleComp.eq_of_mem_supportWith_pure hres]
    dsimp only
    exact ⟨hAck.trans (Nat.le_add_left _ _),
      slen_le_simBudget (slen_updHm_le s e _ (hmul false)) (by nlinarith only [hq])⟩

private theorem bounds_simSubWord_pair_back {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (bq : HComMulBackdoor) (s : AuthGMWSimWordState n)
    (y : RoutedNetR HComMulOutput HComMulBackR × HComMulWordState)
    (hy : y ∈ (ProbComp.eval (simPairRoutedWord κ C e (.inr bq) (s.hm e))).support) :
    ((authGMWSubNetPort n e.succ).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          64 * ((authGMWSubNetPort n e.succ).query (.inr bq)).length + 256 ∧
      (encAuthGMWSimWordState n { s with hm := Function.update s.hm e y.2 }).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWSubNetPort n e.succ).query (.inr bq)).length +
            simGrowthConst n κ c) := by
  rw [ProbComp.support_eval] at hy
  have hhm_le := hcomMulWordState_entry_le s e
  have hq : (hcomMulBackPort.query bq).length + 1 ≤
      ((authGMWSubNetPort n e.succ).query (.inr bq)).length := by
    change (encHComMulBackdoor bq).length + 1 ≤ (true :: encHComMulBackdoor bq).length
    simp
  dsimp only [simPairRoutedWord] at hy
  obtain ⟨res, hres, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  rw [OracleComp.eq_of_mem_supportWith_pure hret]
  dsimp only
  by_cases hcm : ∃ mId cs, bq = .computeMul mId cs
  · rcases hcm with ⟨mId, cs, rfl⟩
    exact bounds_simSubWord_pair_back_cm κ c C e mId cs s res hres hq
  · have hstep : simPairBackdoorWord κ C e bq (s.hm e) =
        pure ((s.hm e).stepBackdoorWith false bq) := by
      cases bq <;> simp_all [simPairBackdoorWord]
    rw [hstep] at hres
    let r1 : HComMulBackR × HComMulWordState := (s.hm e).stepBackdoorWith false bq
    have hres_eq : res = r1 := OracleComp.eq_of_mem_supportWith_pure hres
    subst hres_eq
    have hr : (hcomMulBackPort.reply r1.1).length ≤
        (encHComMulWordState (s.hm e)).length + 64 * (hcomMulBackPort.query bq).length + 256 :=
      HComMulWordState.length_reply_stepBackdoorWith_le false bq (s.hm e)
    have hs : (encHComMulWordState r1.2).length ≤
        (encHComMulWordState (s.hm e)).length + 64 * (hcomMulBackPort.query bq).length + 192 :=
      HComMulWordState.length_stepBackdoorWith_le false bq (s.hm e)
    have hupd := slen_updHm_le s e r1.2 (hs.trans_eq (Nat.add_assoc _ _ _))
    have hrep : ((authGMWSubNetPort n e.succ).reply
        (.inr r1.1 : RoutedNetR (AuthGMWSubOut n e.succ) (AuthGMWSubBackR n e.succ))).length =
        (hcomMulBackPort.reply r1.1).length + 1 := rfl
    refine ⟨?_, slen_le_simBudget hupd (by nlinarith only [hq])⟩
    change ((authGMWSubNetPort n e.succ).reply
      (.inr r1.1 : RoutedNetR (AuthGMWSubOut n e.succ) (AuthGMWSubBackR n e.succ))).length ≤ _
    omega

private theorem bounds_simSubWord_lift {n : ℕ} [NeZero n] (κ c : ℕ)
    (j : Fin (pairCount n + 1)) (subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (r : RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j)) (s s' : AuthGMWSimWordState n)
    (hr : ((authGMWSubNetPort n j).reply r).length ≤
      (encAuthGMWSimWordState n s).length +
        64 * ((authGMWSubNetPort n j).query subQ).length + 256)
    (hs : (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((authGMWSubNetPort n j).query subQ).length + simGrowthConst n κ c)) :
    ((authGMWRealNetPort n).reply (.inr (.inr ⟨j, r⟩))).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length +
            simGrowthConst n κ c) ∧
      (encAuthGMWSimWordState n s').length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length +
            simGrowthConst n κ c) := by
  have hq : ((authGMWSubNetPort n j).query subQ).length ≤
      ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length := by
    change _ ≤ (true :: true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
      (j, (authGMWSubNetPort n j).query subQ)).length
    enc_len
  have hre : ((authGMWRealNetPort n).reply (.inr (.inr ⟨j, r⟩))).length ≤
      ((authGMWSubNetPort n j).reply r).length + 2 * (pairCount n + 1) + 4 := by
    have hj := ((length_encFinite_lt j).trans_eq (Nat.card_fin (pairCount n + 1))).le
    change (true :: true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
      (j, (authGMWSubNetPort n j).reply r)).length ≤ _
    enc_len
  have hmul : 64 * ((authGMWSubNetPort n j).query subQ).length ≤
      simGrowthSlope n * ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length := by
    unfold simGrowthSlope; nlinarith only [hq]
  have hcon : 256 + (2 * (pairCount n + 1) + 4) ≤ simGrowthConst n κ c := by
    unfold simGrowthConst; nlinarith only []
  have hst := hs.trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _) _)
  exact ⟨hre.trans (by linarith only [hr, hmul, hcon]), hst⟩

private theorem bounds_simSubWord {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (j : Fin (pairCount n + 1)) (subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (s : AuthGMWSimWordState n) (y : AuthGMWRealR n × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim (simSubWord κ C j subQ s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length +
            simGrowthConst n κ c) ∧
      (encAuthGMWSimWordState n y.2).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length +
            simGrowthConst n κ c) := by
  have hy' := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨e, rfl⟩
  · let subQ0 : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n) := subQ
    change y ∈ OracleComp.support (simSubWord κ C 0 subQ0 s) at hy'
    dsimp only [simSubWord] at hy'
    rw [Fin.cases_zero] at hy'
    rw [OracleComp.eq_of_mem_supportWith_pure hy']
    obtain ⟨hr, hs⟩ := bounds_simSubWord_zero κ c C subQ s
    exact bounds_simSubWord_lift κ c 0 subQ _ s _ (hr.trans (by omega)) hs
  · let subQe : RoutedNetQ n HComMulInput HComMulBackdoor := subQ
    change y ∈ OracleComp.support (simSubWord κ C e.succ subQe s) at hy'
    dsimp only [simSubWord] at hy'
    rw [Fin.cases_succ] at hy'
    obtain ⟨res, hres, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
    rw [OracleComp.eq_of_mem_supportWith_pure hret]
    simp only [ProbOracleComp.support_sample] at hres
    obtain ⟨hr, hs⟩ : ((authGMWSubNetPort n e.succ).reply res.1).length ≤
        (encAuthGMWSimWordState n s).length +
          64 * ((authGMWSubNetPort n e.succ).query subQe).length + 256 ∧
        (encAuthGMWSimWordState n { s with hm := Function.update s.hm e res.2 }).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWSubNetPort n e.succ).query subQe).length +
            simGrowthConst n κ c) := by
      rcases hsub : subQe with ⟨i, x⟩ | bq
      · rw [hsub] at hres; exact bounds_simSubWord_pair_in κ c C e i x s res hres
      · rw [hsub] at hres; exact bounds_simSubWord_pair_back κ c C e bq s res hres
    exact bounds_simSubWord_lift κ c e.succ subQe res.1 s _ hr hs

private theorem length_handleWord_reply_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) (y : AuthGMWRealR n × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim (handleWord κ c C q s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((authGMWRealNetPort n).query q).length + simGrowthConst n κ c) := by
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
    have h0 : ((authGMWRealNetPort n).reply (.inl none)).length ≤ 16 := by
      change (false :: (authGMWPartyPort n).reply none).length ≤ 16
      simp [authGMWPartyPort, WordPort.party]
    have hc : 16 ≤ simGrowthConst n κ c := by unfold simGrowthConst; nlinarith
    dsimp only; omega
  · rw [handleWord, map_eq_pure_bind, WordInterface.mem_lowerWith_bind_iff] at hy
    obtain ⟨⟨r, _⟩, _, hret⟩ := hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    have hr := length_authGMWNetPort_reply_le n r
    have hre : ((authGMWRealNetPort n).reply (.inr (.inl r))).length ≤
        ((authGMWNetPort n).reply r).length + 2 := by
      change (true :: false :: (authGMWNetPort n).reply r).length ≤ _
      simp only [List.length_cons]; omega
    have hc : 5 ≤ simGrowthConst n κ c := by unfold simGrowthConst; nlinarith
    dsimp only; omega
  · exact (bounds_simSubWord κ c lim C j subQ s y hy).1

/-- Combined single-activation reply-length and state-independent additive encoded-state growth
bounds for `handleWord κ c C q s`, independent of `s` and `lim`. -/
theorem bounds_handleWord {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) (y : AuthGMWRealR n × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim (handleWord κ c C q s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query q).length + simGrowthConst n κ c) ∧
      (encAuthGMWSimWordState n y.2).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query q).length + simGrowthConst n κ c) := by
  refine ⟨length_handleWord_reply_le κ c lim C q s y hy, ?_⟩
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · rw [WordInterface.eq_of_mem_lowerWith_pure hy]; exact Nat.le_add_right _ _
  · rw [handleWord, map_eq_pure_bind, WordInterface.mem_lowerWith_bind_iff] at hy
    obtain ⟨⟨r, s'⟩, hrs, hret⟩ := hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    have hq : ((authGMWNetPort n).query nq).length ≤
        ((authGMWRealNetPort n).query (.inr (.outer nq))).length := by
      change _ ≤ (true :: false :: (authGMWNetPort n).query nq).length
      simp only [List.length_cons]; omega
    exact (length_simNetWord_le κ c lim C nq s (r, s') hrs).trans (by nlinarith)
  · exact (bounds_simSubWord κ c lim C j subQ s y hy).2

/-- `PPTCertificate.isPPT_comp_of_steady`-ready step bound for `authGMWSimWord n cap`. -/
theorem authGMWSimWord_stepBounds {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (p : PPTParam n)
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) (y : AuthGMWRealR n × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) p.replyBound
      (((authGMWSimWord n cap p.secParam p.corrupted).handle q).run s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          simStepFactor n p.secParam (cap p.secParam) *
            (((authGMWRealNetPort n).query q).length + 1) ∧
      (encAuthGMWSimWordState n y.2).length ≤
        (encAuthGMWSimWordState n s).length +
          simStepFactor n p.secParam (cap p.secParam) *
            (((authGMWRealNetPort n).query q).length + 1) := by
  obtain ⟨hr, hs⟩ := bounds_handleWord p.secParam (cap p.secParam) p.replyBound p.corrupted q s y hy
  have hle : simGrowthSlope n * ((authGMWRealNetPort n).query q).length +
      simGrowthConst n p.secParam (cap p.secParam) ≤
      simStepFactor n p.secParam (cap p.secParam) *
        (((authGMWRealNetPort n).query q).length + 1) := by
    unfold simStepFactor; nlinarith
  exact ⟨hr.trans (by omega), hs.trans (by omega)⟩

/-- `simStepFactor n p.secParam (cap p.secParam)` is computable in polynomial time from
`encPPTParam n` to `encUnary` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem computable_simStepFactor (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun p : PPTParam n => simStepFactor n p.secParam (cap p.secParam))
      (encPPTParam n) encUnary := by
  have hκ : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    realize_ppt
  have hmLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWMultiCap n hcap).encoding_comp.comp hκ)
  have hpLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWPairCap hcap).encoding_comp.comp hκ)
  dsimp only [Function.comp_def, authGMWMultiCap, authGMWPairCap] at hmLen hpLen
  realize_ppt [simStepFactor, simGrowthSlope, simGrowthConst, slotLenBound]

/-- Polynomial bound for `simStepFactor n p.secParam (cap p.secParam) * (|q| + 1)` over
`encProd (encPPTParam n) encBits`. -/
theorem polyBounded_simGrowth (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => simStepFactor n x.1.secParam (cap x.1.secParam) *
        (((authGMWRealNetPort n).query
          ((authGMWRealNetPort n).queryDecoder.decode x.2)).length + 1)) := by
  have hκ : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
  have hmLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWMultiCap n hcap).encoding_comp.comp hκ)
  have hpLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWPairCap hcap).encoding_comp.comp hκ)
  have hqLen := ComputableInPolyTime.length_bits.comp
    ((authGMWRealNetPort n).queryDecoder.computableInPolyTime.encoding_comp.comp
      (.snd (encPPTParam n) encBits))
  dsimp only [Function.comp_def, authGMWMultiCap, authGMWPairCap] at hmLen hpLen hqLen
  exact (by realize_ppt [simStepFactor, simGrowthSlope, simGrowthConst, slotLenBound] :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      simStepFactor n x.1.secParam (cap x.1.secParam) *
        (((authGMWRealNetPort n).query
          ((authGMWRealNetPort n).queryDecoder.decode x.2)).length + 1))
      (encProd (encPPTParam n) encBits) encUnary).polyBounded

/-! ### Outgoing `WordInterface.requestCost` bounds -/

private abbrev idealCost (n : ℕ) [NeZero n] :=
  (WordInterface.net (authGMWIdealNetPort n)).requestCost

private theorem cost_ite {n : ℕ} [NeZero n] {α : Type} {P : Prop} [Decidable P]
    {a b : ProbOracleComp (IdealNetSpec n) α} {B : ℕ}
    (ha : P → a.IsCostBounded (idealCost n) B) (hb : b.IsCostBounded (idealCost n) B) :
    (if P then a else b).IsCostBounded (idealCost n) B :=
  iteInduction (motive := (OracleComp.IsCostBounded (idealCost n) · B)) ha fun _ => hb

private theorem cost_map {n : ℕ} [NeZero n] {α β : Type} {f : α → β}
    {p : ProbOracleComp (IdealNetSpec n) α} {B : ℕ}
    (hp : p.IsCostBounded (idealCost n) B) :
    (f <$> p).IsCostBounded (idealCost n) B := by
  rw [map_eq_pure_bind]; exact hp.bind_pure

private theorem cost_qIdealParty {n : ℕ} [NeZero n] (i : Fin n) (x : AuthGMWInput n) :
    (qIdealParty i x).IsCostBounded (idealCost n)
      (((authGMWPartyPort n).query (i, x)).length + 2) := by
  refine ((ProbOracleComp.isCostBounded_query (spec := IdealNetSpec n) _
    (.inl (i, x))).bind_zero_right fun r => by cases r <;> exact .pure _ 0).mono ?_
  change (false :: (authGMWPartyPort n).query (i, x)).length + 1 ≤ _
  simp only [List.length_cons]; omega

private theorem cost_qIdealBack {n : ℕ} [NeZero n] (bq : AuthGMWBackQ n) :
    (qIdealBack bq).IsCostBounded (idealCost n) (((authGMWBackPort n).query bq).length + 2) := by
  refine ((ProbOracleComp.isCostBounded_query (spec := IdealNetSpec n) _
    (.inr bq)).bind_zero_right fun r => by cases r <;> exact .pure _ 0).mono ?_
  change (true :: (authGMWBackPort n).query bq).length + 1 ≤ _
  simp only [List.length_cons]; omega

private theorem cost_forCorrupt {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (f : Fin n → AuthGMWInput n) {B : ℕ}
    (hf : ∀ j ∈ C, ((authGMWPartyPort n).query (j, f j)).length + 2 ≤ B) :
    (forCorrupt C f).IsCostBounded (idealCost n) (n * B) := by
  have hfold : ∀ l : List (Fin n),
      (∀ j ∈ l, j ∈ C → ((authGMWPartyPort n).query (j, f j)).length + 2 ≤ B) →
      (l.foldlM (fun _ j => if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ())
        ()).IsCostBounded (idealCost n) (l.length * B) := by
    intro l hl
    induction l with
    | nil => exact (OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le _)
    | cons j rest ih =>
      simp only [List.foldlM_cons, List.length_cons]
      have hstep :
          (if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ()).IsCostBounded
          (idealCost n) B := by
        split_ifs with hj
        · exact ((cost_qIdealParty j (f j)).bind_pure).mono (hl j (List.mem_cons_self ..) hj)
        · exact .pure _ _
      exact (hstep.bind fun _ => ih fun k hk => hl k (List.mem_cons_of_mem _ hk)).mono
        (by nlinarith)
  simpa only [forCorrupt, List.length_finRange] using hfold (List.finRange n) fun j _ => hf j

private theorem cost_openTo_le {n : ℕ} [NeZero n] (j r : Fin n) (w : ℕ) :
    ((authGMWPartyPort n).query (j, .openTo w r)).length + 2 ≤
      2 * (encNat w).length + 3 * n + 10 := by
  have hj := ((length_encFinEnum_lt j).trans_eq (Nat.card_fin n)).le
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query (j, .openTo w r)).length + 2 ≤ _
  rw [length_encProd, authGMWInputPort_query_apply]; simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
  enc_len

private theorem cost_deliverOpen_le {n : ℕ} [NeZero n] (w : ℕ) (r : Fin n) :
    ((authGMWBackPort n).query (.deliverOpen w r)).length + 2 ≤
      2 * (encNat w).length + 2 * n + 10 := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  enc_len [encSilentOption_some]

private theorem cost_queryOpen_le {n : ℕ} [NeZero n] (r : Fin n) (w : ℕ) :
    ((authGMWPartyPort n).query (r, .queryOpen w)).length + 2 ≤
      2 * (encNat w).length + 3 * n + 10 := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query (r, .queryOpen w)).length + 2 ≤ _
  rw [length_encProd, authGMWInputPort_query_apply]; simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
  enc_len

private theorem cost_corruptVote_le {n : ℕ} [NeZero n] (κ : ℕ) (h₀ j : Fin n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) :
    ((authGMWPartyPort n).query (j, corruptWireVoteWord κ h₀ j mh hm w op)).length + 2 ≤
      2 * (encNat w).length + 2 * (encAuthGMWWireOp n op).length + 3 * n + 16 := by
  have hj := ((length_encFinEnum_lt j).trans_eq (Nat.card_fin n)).le
  cases op with
  | input owner =>
    have ho := ((length_encFinEnum_lt owner).trans_eq (Nat.card_fin n)).le
    have hop :
        (encAuthGMWWireOp n (.input owner)).length = (encFinEnum (Fin n) owner).length + 1 := rfl
    change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query _).length + 2 ≤ _
    rw [length_encProd, authGMWInputPort_query_apply]
    simp only [corruptWireVoteWord, authGMWInputEquiv, Equiv.coe_fn_mk]; enc_len
  | gate g =>
    have hop : (encAuthGMWWireOp n (.gate g)).length = (encAuthGMWGateOp g).length + 1 := rfl
    change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query _).length + 2 ≤ _
    rw [length_encProd, authGMWInputPort_query_apply]
    simp only [corruptWireVoteWord, authGMWInputEquiv, Equiv.coe_fn_mk]; enc_len

private theorem cost_deliverWire_le {n : ℕ} [NeZero n] (w : ℕ) (op : AuthGMWWireOp n) :
    ((authGMWBackPort n).query (.deliverWire w op)).length + 2 ≤
      2 * (encNat w).length + 2 * (encAuthGMWWireOp n op).length + 2 * n + 16 := by
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  dsimp only [encAuthGMWWireOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  enc_len [encSilentOption_some]

private theorem cost_queryWire_le {n : ℕ} [NeZero n] (w : ℕ) (op : AuthGMWWireOp n) :
    ((authGMWBackPort n).query (.queryWire w op)).length + 2 ≤
      2 * (encNat w).length + 2 * (encAuthGMWWireOp n op).length + 2 * n + 16 := by
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  dsimp only [encAuthGMWWireOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  enc_len [encSilentOption_some]

private theorem cost_pure {n : ℕ} [NeZero n] {α : Type} (x : α) (B : ℕ) :
    (pure x : ProbOracleComp (IdealNetSpec n) α).IsCostBounded (idealCost n) B :=
  .pure x B

private theorem cost_simSendOpen {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n)
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.sendOpen sender w r) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.sendOpen sender w r)).length + 3 * n + 32)) := by
  have hq : (encNat w).length ≤ ((authGMWNetPort n).query (.sendOpen sender w r)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simSendOpenWord]
  refine cost_map (cost_ite
    (fun _ => cost_ite (fun _ => cost_pure _ _) (cost_ite ?_ (cost_pure _ _)))
    (cost_pure _ _))
  intro _
  cases authGMWExtractMulShare (pairReplyWord s.hm sender r _) with
  | none => exact cost_pure _ _
  | some _ =>
    refine cost_ite (fun _ => cost_ite (fun _ => ?_)
      (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)) (cost_pure _ _)
    refine ((cost_forCorrupt C (fun _ => .openTo w r) fun j _ => cost_openTo_le j r w).bind
      fun _ => (cost_qIdealBack (.deliverOpen w r)).bind fun _ =>
      (cost_qIdealParty r (.queryOpen w)).bind_pure).mono ?_
    have hd := cost_deliverOpen_le (n := n) w r
    have hqu := cost_queryOpen_le r w
    nlinarith only [hq, hd, hqu]

private theorem cost_simFinalizeWire {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (w : ℕ) (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.finalizeWire w op) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.finalizeWire w op)).length + 3 * n + 32)) := by
  have hq : (encNat w).length + (encAuthGMWWireOp n op).length ≤
      ((authGMWNetPort n).query (.finalizeWire w op)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simFinalizeWireWord]
  cases pivot? C with
  | none => exact cost_map (cost_pure _ _)
  | some h₀ =>
    refine (cost_map (cost_ite (fun _ =>
      (cost_forCorrupt C (fun j => corruptWireVoteWord κ h₀ j s.mh s.hm w op) fun j _ =>
        cost_corruptVote_le κ h₀ j s.mh s.hm w op).bind fun _ =>
      (cost_qIdealBack (.deliverWire w op)).bind_pure) (cost_pure _ _))).mono ?_
    have hd := cost_deliverWire_le (n := n) w op; nlinarith only [hq, hd]

private theorem cost_simStartWire {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.startWire i w op) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.startWire i w op)).length + 3 * n + 32)) := by
  have hq : (encNat w).length + (encAuthGMWWireOp n op).length ≤
      ((authGMWNetPort n).query (.startWire i w op)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simStartWireWord]
  refine (cost_map (cost_ite (fun _ => cost_pure _ _)
    (cost_ite (fun _ => (cost_qIdealBack (.queryWire w op)).bind_pure) (cost_pure _ _)))).mono ?_
  have hdw := cost_queryWire_le (n := n) w op; nlinarith only [hq, hdw]

private theorem cost_queryOpenBack_le {n : ℕ} [NeZero n] (w : ℕ) (r : Fin n) :
    ((authGMWBackPort n).query (.queryOpen w r)).length + 2 ≤ 2 * (encNat w).length + n + 8 := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  enc_len [encSilentOption_some]

private theorem cost_simStartOpen {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.startOpen i w r) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.startOpen i w r)).length + 3 * n + 32)) := by
  have hq : (encNat w).length ≤ ((authGMWNetPort n).query (.startOpen i w r)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simStartOpenWord]
  refine (cost_map (cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _) (cost_pure _ _))
    (cost_ite (fun _ => (cost_qIdealBack (.queryOpen w r)).bind_zero_right fun _ =>
      cost_ite (fun _ => cost_pure _ _) (cost_pure _ _)) (cost_pure _ _)))).mono ?_
  have hd := cost_queryOpenBack_le w r; nlinarith only [hq, hd]

private theorem cost_simFinalizeOpen {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.finalizeOpen w r) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.finalizeOpen w r)).length + 3 * n + 32)) := by
  have hq : (encNat w).length ≤ ((authGMWNetPort n).query (.finalizeOpen w r)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simFinalizeOpenWord]
  refine cost_map (cost_ite (fun _ => cost_pure _ _) (cost_ite ?_ (cost_pure _ _)))
  intro _
  cases collectPeerOpenWord κ w s.hm r with
  | none => exact cost_pure _ _
  | some _ =>
    refine ((cost_forCorrupt C (fun _ => .openTo w r) fun j _ => cost_openTo_le j r w).bind
      fun _ => (cost_qIdealBack (.deliverOpen w r)).bind_pure).mono ?_
    have hd := cost_deliverOpen_le (n := n) w r
    nlinarith only [hq, hd]

private theorem cost_simSacZero {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n)
    (hnq : (∃ i w t, nq = .sacStart i w t) ∨ (∃ i w t, nq = .sacCommitCoin i w t) ∨
      (∃ i w t, nq = .sacOpenCoin i w t) ∨ (∃ i w t, nq = .sacOpenD i w t)) :
    (simNetWord κ c C nq s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query nq).length + 3 * n + 32)) := by
  rcases hnq with ⟨i, w, t, rfl⟩ | ⟨i, w, t, rfl⟩ | ⟨i, w, t, rfl⟩ | ⟨i, w, t, rfl⟩
  · dsimp only [simNetWord, simSacStartWord]
    refine cost_ite (fun _ => cost_pure _ _) (cost_map (cost_ite ?_ (cost_pure _ _)))
    intro _; cases wireOpAsAnd _ with
    | none => exact cost_pure _ _
    | some _ =>
      exact cost_ite (fun _ => cost_pure _ _)
        (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)
  · dsimp only [simNetWord, simSacCommitCoinWord]
    refine cost_ite (fun _ => cost_pure _ _) (cost_map (cost_ite ?_ (cost_pure _ _)))
    intro _; cases wireOpAsAnd _ with
    | none => exact cost_pure _ _
    | some _ =>
      exact cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
        (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)) (cost_pure _ _)
  · dsimp only [simNetWord, simSacOpenCoinWord]
    exact cost_ite (fun _ => cost_pure _ _) (cost_map (cost_ite (fun _ => cost_ite (fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _) (cost_pure _ _))
      (cost_pure _ _)))
  · dsimp only [simNetWord, simSacOpenDWord]
    refine cost_ite (fun _ => cost_pure _ _) (cost_map (cost_ite ?_ (cost_pure _ _)))
    intro _; cases wireOpAsAnd _ with
    | none => exact cost_pure _ _
    | some _ => cases collectPeerMHOpenWord s.mh i _ with
      | none => exact cost_pure _ _
      | some _ =>
        exact cost_ite (fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _) (cost_pure _ _)

private theorem isCostBounded_simNetWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C nq s).IsCostBounded (WordInterface.net (authGMWIdealNetPort n)).requestCost
      ((n + 2) * (2 * ((authGMWNetPort n).query nq).length + 3 * n + 32)) := by
  cases nq with
  | initZero _ | finishInputShare _ _ | finishAndShare _ _ | sacFinishProd _ _ _
  | sacOpenV _ _ _ | sacVerify _ _ _ | syncVerify _ => exact .pure _ _
  | startWire i w op => exact cost_simStartWire κ c C i w op s
  | sacStart i w t => exact cost_simSacZero κ c C _ s (.inl ⟨i, w, t, rfl⟩)
  | sacCommitCoin i w t => exact cost_simSacZero κ c C _ s (.inr (.inl ⟨i, w, t, rfl⟩))
  | sacOpenCoin i w t => exact cost_simSacZero κ c C _ s (.inr (.inr (.inl ⟨i, w, t, rfl⟩)))
  | sacOpenD i w t => exact cost_simSacZero κ c C _ s (.inr (.inr (.inr ⟨i, w, t, rfl⟩)))
  | syncCommitMask sk =>
    dsimp only [simNetWord, simSyncCommitMaskWord]
    exact cost_ite (fun _ => cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
      (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)) (cost_pure _ _))
      (cost_pure _ _)
  | syncChallenge sk b =>
    dsimp only [simNetWord, simSyncChallengeWord]
    exact cost_ite (fun _ => cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
      (cost_ite (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)
        (cost_pure _ _))) (cost_pure _ _)) (cost_pure _ _)
  | syncRespond sk b =>
    dsimp only [simNetWord, simSyncRespondWord]
    refine cost_ite (fun _ => cost_ite ?_ (cost_pure _ _)) (cost_pure _ _)
    intro _; cases s.st.pub.syncChallenge.lookup sk with
    | none => exact cost_pure _ _
    | some _ =>
      exact cost_ite (fun _ => cost_pure _ _) (cost_ite (fun _ => cost_ite (fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _) (cost_pure _ _))
        (cost_pure _ _))
  | finalizeWire w op => exact cost_simFinalizeWire κ c C w op s
  | startOpen i w r => exact cost_simStartOpen κ c C i w r s
  | sendOpen sender w r => exact cost_simSendOpen κ c C sender w r s
  | finalizeOpen w r => exact cost_simFinalizeOpen κ c C w r s
  | abort =>
    dsimp only [simNetWord, simAbortWord]
    refine (cost_map (cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
      ((cost_qIdealBack .abort).bind_pure)) (cost_pure _ _))).mono ?_
    have ha : ((authGMWBackPort n).query .abort).length + 2 ≤ 4 := by
      rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]; enc_len
    nlinarith only [ha]

/-- State-independent outgoing `(WordInterface.net (authGMWIdealNetPort n)).requestCost` bound for
one activation of `handleWord κ c C q s`. -/
theorem isCostBounded_handleWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    (handleWord κ c C q s).IsCostBounded
      (WordInterface.net (authGMWIdealNetPort n)).requestCost (simCostBound n q) := by
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · exact .pure _ _
  · have hq : ((authGMWNetPort n).query nq).length ≤
        ((authGMWRealNetPort n).query (.inr (.outer nq))).length := by
      change _ ≤ (true :: false :: (authGMWNetPort n).query nq).length
      simp only [List.length_cons]; omega
    dsimp only [handleWord]
    exact (cost_map (isCostBounded_simNetWord κ c C nq s)).mono
      (by unfold simCostBound; nlinarith only [hq])
  · refine Fin.cases (fun _ => ?_) (fun e subQ => ?_) j subQ
    · simp only [handleWord, simSubWord, Fin.cases_zero]; exact .pure _ _
    · simp only [handleWord, simSubWord, Fin.cases_succ]
      exact ((ProbOracleComp.isCostBounded_sample _
        (simPairRoutedWord κ C e subQ (s.hm e))).bind_pure).mono (Nat.zero_le _)

/-- Outgoing `(WordInterface.net (authGMWIdealNetPort n)).requestCost` bound for
`authGMWSimWord n cap`. -/
theorem isCostBounded_authGMWSimWord {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    (((authGMWSimWord n cap κ C).handle q).run s).IsCostBounded
      (WordInterface.net (authGMWIdealNetPort n)).requestCost (simCostBound n q) :=
  isCostBounded_handleWord κ (cap κ) C q s

/-! ### Checked instantiation and usability witnesses -/

/- Boundary `n = 1` (`pairCount 1 = 0`) and `n = 3` (`pairCount 3 = 3`) with `cap := id`:
`init` size bound, `handleWord` step bounds, `requestCost` bound, and polytime step-factor /
growth witnesses all instantiate cleanly. -/
private example (C : Finset (Fin 1)) (q : AuthGMWRealQ 1) :
    (encAuthGMWSimWordState 1 (init 1 2 2 C)).length ≤ simInitLenBound 1 2 2 ∧
      (((authGMWSimWord 1 id 2 C).handle q).run (init 1 2 2 C)).IsCostBounded
        (WordInterface.net (authGMWIdealNetPort 1)).requestCost (simCostBound 1 q) ∧
      ComputableInPolyTime (fun p : PPTParam 1 => simStepFactor 1 p.secParam (id p.secParam))
        (encPPTParam 1) encUnary :=
  ⟨length_encAuthGMWSimWordState_init_le 1 2 2 C,
    isCostBounded_authGMWSimWord id 2 C q _,
    computable_simStepFactor 1 ComputableInPolyTime.unary_to_binary⟩

private example (p : PPTParam 3) (q : AuthGMWRealQ 3) (s : AuthGMWSimWordState 3)
    (y : AuthGMWRealR 3 × AuthGMWSimWordState 3)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort 3)) p.replyBound
      (((authGMWSimWord 3 id p.secParam p.corrupted).handle q).run s))) :
    ((authGMWRealNetPort 3).reply y.1).length ≤
        (encAuthGMWSimWordState 3 s).length +
          simStepFactor 3 p.secParam (id p.secParam) *
            (((authGMWRealNetPort 3).query q).length + 1) ∧
      (encAuthGMWSimWordState 3 y.2).length ≤
        (encAuthGMWSimWordState 3 s).length +
          simStepFactor 3 p.secParam (id p.secParam) *
            (((authGMWRealNetPort 3).query q).length + 1) ∧
      PolyBounded (fun x : PPTParam 3 × List Bool => (encProd (encPPTParam 3) encBits x).length)
        (fun x => simStepFactor 3 x.1.secParam (id x.1.secParam) *
          (((authGMWRealNetPort 3).query
            ((authGMWRealNetPort 3).queryDecoder.decode x.2)).length + 1)) :=
  let h := authGMWSimWord_stepBounds (n := 3) id p q s y hy
  ⟨h.1, h.2, polyBounded_simGrowth 3 ComputableInPolyTime.unary_to_binary⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

end
