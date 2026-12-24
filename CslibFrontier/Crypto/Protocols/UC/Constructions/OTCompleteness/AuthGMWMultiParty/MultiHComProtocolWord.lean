/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.SubPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for `multiHComHybridWord` and `multiHComWordProtocol`

Certifies uniform strict polynomial time for the word-state counterpart of `multiHComProtocol`
(`MultiHComProtocol.lean`, #1212): each embedded pairwise `fHCom2Word` subroutine
(`multiHComPairSubsWord_isPPT`), the
`n`-party multi-session hybrid protocol (`multiHComHybridWord_isPPT`), and the composed
`fHCom2Word`-hybrid protocol (`multiHComWordProtocol_isPPT`).

The association-list word states (`MultiHComPartyWordState`, `MultiHComPubWordState`,
`MultiHComHybridWordState`), protocol definitions (`multiHComPairSubsWord`, `multiHComHybridWord`,
`multiHComWordProtocol`), and exact UC execution equivalences (`eval_exec_multiHComPairSubsWord_eq`,
`eval_exec_composeFamily_multiHComHybridWord_eq`, `eval_exec_multiHComWordProtocol_eq`) are publicly
imported from `MultiHComProtocolWord.Hybrid`; the scoped network word ports
(`MultiHComProtocolWord.multiHComNetPort`, `multiHComSubPartyPort`, `multiHComSubNetPort`,
`multiHComCompNetPort`, `multiHComRealNetPort`) are publicly imported from
`MultiHComProtocolWord.Ports`, reusing `multiHComPartyPort` from `MultiHComPorts.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComPairSubsWord_isPPT`: uniform strict-PPT certificate for each
  embedded pairwise `fHCom2Word` session `multiHComPairSubsWord n cap e` over
  `(multiHComSubPartyPort n, hcom2BackPort)`.
* `Cslib.Crypto.Protocols.UC.multiHComHybridWord_isPPT`: uniform strict-PPT certificate
  (`HetMultiHybridProtocol.IsPPT`) for `multiHComHybridWord n cap` over
  `(multiHComPartyPort n, multiHComNetPort n, fun _ => multiHComSubPartyPort n)`.
* `Cslib.Crypto.Protocols.UC.multiHComWordProtocol_isPPT`: uniform strict-PPT certificate
  (`Protocol.IsPPT`) for `multiHComWordProtocol n cap` over
  `(multiHComPartyPort n, multiHComCompNetPort n)`.

## Scope and guarantees

1. **Fixed party count `n ≥ 1`:** all three strict-PPT certificates hold for every fixed `n : ℕ`
   with `[NeZero n]` (including `n = 1`, where `pairCount 1 = 0`, and `n = 2`, where
   `pairCount 2 = 1`) and every `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to
   binary `encNat`. The party count `n` is a constant, not a function of `κ`. At `n = 0`,
   `MultiHComCompNetQ 0` is empty so no total word port exists, while the exact execution
   equivalences in `MultiHComProtocolWord.Hybrid` still hold.
2. **Steady composition:** `multiHComHybridWord`'s additive encoded-state growth depends only on
   the decoded request length and the constant `n` (never on `PPTParam.replyBound` or the current
   state), and its per-activation `WordInterface.requestCost` is bounded by a polynomial in `κ` and
   the decoded request length, so `multiHComWordProtocol_isPPT` composes via
   `PPTCertificate.isPPT_comp_of_steady` against the linear-growth `sessionRouter` certificate.
3. **Model boundary:** only the word-state protocol and its pairwise `fHCom2Word` hybrid network
   are certified here (no word-state simulator or `Computational.EmulatesOn` theorem is proved in
   this module). `multiHComHybridWord` retains `MultiHComProtocol.lean`'s implicit non-equivocating
   authenticated broadcast (`MultiHComHybridWordState.pub`) and unconditional synchronous abort
   (`MultiHComHybridWordState.setAbortAll`) in this library's static-corruption, pull-based
   word-port UC model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability MultiHComProtocolWord

/-! ### Encoded-state length and growth bounds -/

private theorem length_encParty {n : ℕ} (p : MultiHComPartyWordState n) :
    (encMultiHComPartyWordState n p).length =
      2 * (encList (encProd encNat encBool) p.localBit).length +
      2 * (encList (encList encNat) p.openReq).length +
      2 * (encList encNat p.dataCommitted).length +
      2 * (encList (encProd (encMaskKey n) encBool) p.mask).length +
      2 * (encList (encList encNat) p.openSent).length +
      2 * (encList (encProd (encFinEnum (Fin n)) encNat) p.comDelivered).length +
      2 * (encList (encProd (encProd (encFinEnum (Fin n)) (encList encNat)) encBool)
        p.opened).length +
      (encList (encFinEnum (Fin n)) p.aborted).length + 7 := by
  enc_len [encMultiHComPartyWordState_apply, encMultiHComPartyWordStateFields]

private theorem length_encPub {n : ℕ} (pub : MultiHComPubWordState n) :
    (encMultiHComPubWordState n pub).length =
      2 * (encList (encVerKey n) pub.pubAckMask).length +
      2 * (encList (encProd (encCheckKey n) encBool) pub.challenge).length +
      2 * (encList (encProd (encCheckKey n) encBool) pub.response).length +
      (encList (encVerKey n) pub.pubVer).length + 3 := by
  enc_len [encMultiHComPubWordState_apply, encMultiHComPubWordStateFields]

private theorem length_encHybrid {n : ℕ} (st : MultiHComHybridWordState n) :
    (encMultiHComHybridWordState n st).length =
      2 * (encFinFn n (encMultiHComPartyWordState n) st.party).length +
      (encMultiHComPubWordState n st.pub).length + 1 := by
  enc_len [encMultiHComHybridWordState_apply, encMultiHComHybridWordStateFields]

private theorem length_updParty_le {n : ℕ} (st : MultiHComHybridWordState n) (i : Fin n)
    (p' : MultiHComPartyWordState n) {d : ℕ}
    (hp : (encMultiHComPartyWordState n p').length ≤
      (encMultiHComPartyWordState n (st.party i)).length + d) :
    (encMultiHComHybridWordState n (st.updParty i p')).length ≤
      (encMultiHComHybridWordState n st).length + 4 * d := by
  have hu := length_encFinFn_update_le (encMultiHComPartyWordState n) st.party i p' hp
  rw [length_encHybrid, length_encHybrid]
  dsimp only [MultiHComHybridWordState.updParty]
  omega

private theorem length_setPub_le {n : ℕ} (st : MultiHComHybridWordState n)
    (pub' : MultiHComPubWordState n) {d : ℕ}
    (hp : (encMultiHComPubWordState n pub').length ≤
      (encMultiHComPubWordState n st.pub).length + d) :
    (encMultiHComHybridWordState n { st with pub := pub' }).length ≤
      (encMultiHComHybridWordState n st).length + d := by
  rw [length_encHybrid, length_encHybrid]
  dsimp only
  omega

private theorem length_setAbortAll_le {n : ℕ} (C : Finset (Fin n)) (sender : Fin n)
    (st : MultiHComHybridWordState n) :
    (encMultiHComHybridWordState n (st.setAbortAll C sender)).length ≤
      (encMultiHComHybridWordState n st).length + 4 * n * (2 * n + 1) := by
  have hs : (encFinEnum (Fin n) sender).length ≤ n := by
    have hlt : sender.val < n := sender.isLt
    enc_len [encFinEnum_fin_apply]
  have hsum : (encFinFn n (encMultiHComPartyWordState n) (st.setAbortAll C sender).party).length ≤
      (encFinFn n (encMultiHComPartyWordState n) st.party).length + 2 * n * (2 * n + 1) := by
    rw [length_encFinFn, length_encFinFn]
    calc
      _ ≤ ∑ i : Fin n, ((2 * (encMultiHComPartyWordState n (st.party i)).length + 1) +
          2 * (2 * n + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [MultiHComHybridWordState.setAbortAll]
        split_ifs
        · omega
        · rw [length_encParty, length_encParty, encList_cons]
          dsimp only
          enc_len
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring
  rw [length_encHybrid, length_encHybrid]
  dsimp only [MultiHComHybridWordState.setAbortAll] at hsum ⊢
  nlinarith

private theorem length_partyStepInput_le {n : ℕ} [NeZero n] (c : ℕ) (q : Fin n × MultiHComInput n)
    (p : MultiHComPartyWordState n) :
    (encMultiHComPartyWordState n (p.stepInput c q.1 q.2).2).length ≤
      (encMultiHComPartyWordState n p).length +
        8 * ((multiHComPartyPort n).query q).length + 16 := by
  rcases q with ⟨i, x⟩
  cases x with
  | commit id b =>
    dsimp only [MultiHComPartyWordState.stepInput]
    split_ifs
    · have hq := length_commit_le_multiHComPartyPort i id b
      rw [length_encParty, length_encParty, encList_cons]
      dsimp only
      enc_len
    · dsimp only
      omega
  | openLin ids =>
    dsimp only [MultiHComPartyWordState.stepInput]
    split_ifs
    · have hq := length_openLin_le_multiHComPartyPort i ids
      rw [length_encParty, length_encParty, encList_cons]
      dsimp only
      enc_len
    · dsimp only
      omega
  | queryCommit _ _ | queryOpen _ _ =>
    dsimp only [MultiHComPartyWordState.stepInput]
    split_ifs <;> dsimp only <;> omega

private abbrev hybridGrowthConst (n : ℕ) : ℕ := 4 * n * (2 * n + 1) + 128

private theorem eq_of_mem_low_pure {n : ℕ} [NeZero n] {α : Type} {lim : ℕ} {a y : α}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim (pure a))) : y = a := by
  rw [ProbOracleComp.lowerWith_pure] at hy
  exact OracleComp.eq_of_mem_supportWith_pure hy

private theorem mem_low_bind {n : ℕ} [NeZero n] {α β : Type} {lim : ℕ}
    {p : ProbOracleComp (MultiHComSubSpec n) α}
    {k : α → ProbOracleComp (MultiHComSubSpec n) β} {y : β}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim (p >>= k))) :
    ∃ a, y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim (k a)) := by
  rw [ProbOracleComp.lowerWith_bind] at hy
  obtain ⟨a, _, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  exact ⟨a, ha⟩

private theorem pure_stay_le {n : ℕ} [NeZero n] {lim d : ℕ} {r : MultiHComNetR}
    {st : MultiHComHybridWordState n} {y : MultiHComNetR × MultiHComHybridWordState n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim (pure (r, st)))) :
    (encMultiHComHybridWordState n y.2).length ≤
      (encMultiHComHybridWordState n st).length + d := by
  rw [eq_of_mem_low_pure hy]
  exact Nat.le_add_right _ _

private abbrev NetGrowsBy {n : ℕ} [NeZero n] (lim : ℕ) (st : MultiHComHybridWordState n)
    (q : MultiHComNetQ n)
    (prog : ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n)) :
    Prop :=
  ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim prog),
    (encMultiHComHybridWordState n y.2).length ≤
      (encMultiHComHybridWordState n st).length +
        (64 * (encMultiHComNetQ n q).length + hybridGrowthConst n)

private theorem pure_updParty_le {n : ℕ} [NeZero n] {lim qlen k : ℕ} {r : MultiHComNetR}
    {st : MultiHComHybridWordState n} {i : Fin n} {p' : MultiHComPartyWordState n}
    {y : MultiHComNetR × MultiHComHybridWordState n}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (subIface n) lim (pure (r, st.updParty i p'))))
    (hk : k ≤ qlen)
    (hp : (encMultiHComPartyWordState n p').length ≤
      (encMultiHComPartyWordState n (st.party i)).length + (8 * k + 12)) :
    (encMultiHComHybridWordState n y.2).length ≤
      (encMultiHComHybridWordState n st).length + (64 * qlen + hybridGrowthConst n) := by
  rw [eq_of_mem_low_pure hy]
  have hu := length_updParty_le st i p' hp
  dsimp only [hybridGrowthConst]
  omega

private theorem pure_setPub_le {n : ℕ} [NeZero n] {lim qlen k : ℕ} {r : MultiHComNetR}
    {st : MultiHComHybridWordState n} {pub' : MultiHComPubWordState n}
    {y : MultiHComNetR × MultiHComHybridWordState n}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (subIface n) lim (pure (r, { st with pub := pub' }))))
    (hk : k ≤ qlen)
    (hp : (encMultiHComPubWordState n pub').length ≤
      (encMultiHComPubWordState n st.pub).length + (8 * k + 12)) :
    (encMultiHComHybridWordState n y.2).length ≤
      (encMultiHComHybridWordState n st).length + (64 * qlen + hybridGrowthConst n) := by
  rw [eq_of_mem_low_pure hy]
  have hs := length_setPub_le st pub' hp
  dsimp only [hybridGrowthConst]
  omega

private theorem length_netAckMask_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (vk : VerKey n) (st : MultiHComHybridWordState n) :
    NetGrowsBy lim st (.ackMask vk) (netAckMask κ c C vk st) := by
  intro y hy
  have hq : (encVerKey n vk).length ≤ (encMultiHComNetQ n (.ackMask vk)).length := by
    enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk]
  have hp : (encMultiHComPubWordState n
      { st.pub with pubAckMask := vk :: st.pub.pubAckMask }).length ≤
      (encMultiHComPubWordState n st.pub).length + (8 * (encVerKey n vk).length + 12) := by
    enc_len [length_encPub, encList_cons]
  dsimp only [netAckMask] at hy
  split_ifs at hy <;> try exact pure_stay_le hy
  · exact pure_setPub_le hy hq hp
  · obtain ⟨_, h1⟩ := mem_low_bind hy
    obtain ⟨_, h2⟩ := mem_low_bind h1
    split_ifs at h2
    · exact pure_setPub_le h2 hq hp
    · exact pure_stay_le h2

private theorem length_netSampleChallenge_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (ck : CheckKey n) (b : Bool) (st : MultiHComHybridWordState n) :
    NetGrowsBy lim st (.sampleChallenge ck b) (netSampleChallenge κ c C ck b st) := by
  intro y hy
  have hq : (encCheckKey n ck).length ≤ (encMultiHComNetQ n (.sampleChallenge ck b)).length := by
    enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk]
  have hp (ch : Bool) : (encMultiHComPubWordState n
      { st.pub with challenge := (ck, ch) :: st.pub.challenge }).length ≤
      (encMultiHComPubWordState n st.pub).length + (8 * (encCheckKey n ck).length + 12) := by
    enc_len [length_encPub, encList_cons]
  dsimp only [netSampleChallenge] at hy
  split_ifs at hy
  · exact pure_setPub_le hy hq (hp b)
  · obtain ⟨ch, h1⟩ := mem_low_bind hy
    exact pure_setPub_le h1 hq (hp ch)
  · exact pure_stay_le hy

private theorem length_netRespondCheck_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (ck : CheckKey n) (b : Bool) (st : MultiHComHybridWordState n) :
    NetGrowsBy lim st (.respondCheck ck b) (netRespondCheck κ c C ck b st) := by
  intro y hy
  have hq : (encCheckKey n ck).length ≤ (encMultiHComNetQ n (.respondCheck ck b)).length := by
    enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk]
  have hp (z : Bool) : (encMultiHComPubWordState n
      { st.pub with response := (ck, z) :: st.pub.response }).length ≤
      (encMultiHComPubWordState n st.pub).length + (8 * (encCheckKey n ck).length + 12) := by
    enc_len [length_encPub, encList_cons]
  dsimp only [netRespondCheck] at hy
  cases hch : st.pub.challenge.lookup ck <;> simp only [hch] at hy <;>
    split_ifs at hy <;> try exact pure_stay_le hy
  · exact pure_setPub_le hy hq (hp b)
  · obtain ⟨_, h1⟩ := mem_low_bind hy
    exact pure_setPub_le h1 hq (hp _)

private theorem length_netVerifyCheck_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (vk : VerKey n) (st : MultiHComHybridWordState n) :
    NetGrowsBy lim st (.verifyCheck vk) (netVerifyCheck κ c C vk st) := by
  intro y hy
  have hq : (encVerKey n vk).length ≤ (encMultiHComNetQ n (.verifyCheck vk)).length := by
    enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk]
  have hp : (encMultiHComPubWordState n { st.pub with pubVer := vk :: st.pub.pubVer }).length ≤
      (encMultiHComPubWordState n st.pub).length + (8 * (encVerKey n vk).length + 12) := by
    enc_len [length_encPub, encList_cons]
  dsimp only [netVerifyCheck] at hy
  cases h1 : st.pub.challenge.lookup vk.check <;>
    cases h2 : st.pub.response.lookup vk.check <;>
    simp only [h1, h2] at hy <;> split_ifs at hy <;> try exact pure_stay_le hy
  · exact pure_setPub_le hy hq hp
  · obtain ⟨_, h1⟩ := mem_low_bind hy
    split_ifs at h1
    · exact pure_setPub_le h1 hq hp
    · exact pure_stay_le h1

private theorem length_netHandleWord_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (st : MultiHComHybridWordState n)
    (y : MultiHComNetR × MultiHComHybridWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim
      (netHandleWord κ c C q st))) :
    (encMultiHComHybridWordState n y.2).length ≤
      (encMultiHComHybridWordState n st).length +
        (64 * ((multiHComNetPort n).query q).length + hybridGrowthConst n) := by
  change _ ≤ _ + (64 * (encMultiHComNetQ n q).length + hybridGrowthConst n)
  cases q with
  | ackMask vk => exact length_netAckMask_le κ c lim C vk st y hy
  | sampleChallenge ck b => exact length_netSampleChallenge_le κ c lim C ck b st y hy
  | respondCheck ck b => exact length_netRespondCheck_le κ c lim C ck b st y hy
  | verifyCheck vk => exact length_netVerifyCheck_le κ c lim C vk st y hy
  | commitData sender id =>
    dsimp only [netHandleWord, netCommitData] at hy
    cases hlb : (st.party sender).localBit.lookup id <;> simp only [hlb] at hy <;>
      split_ifs at hy <;> try exact pure_stay_le hy
    obtain ⟨_, h1⟩ := mem_low_bind hy
    exact pure_updParty_le h1 (k := (encNat id).length)
      (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk])
      (by enc_len [length_encParty, encList_cons])
  | commitMask ck =>
    dsimp only [netHandleWord, netCommitMask] at hy
    split_ifs at hy <;> try exact pure_stay_le hy
    obtain ⟨_, h1⟩ := mem_low_bind hy
    obtain ⟨_, h2⟩ := mem_low_bind h1
    exact pure_updParty_le h2 (k := (encMaskKey n (ck.id, ck.challenger, ck.round)).length)
      (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk, encCheckKey_apply,
        encCheckKeyFields, encMaskKey])
      (by enc_len [length_encParty, encList_cons])
  | deliverCommit r sender id =>
    dsimp only [netHandleWord, netDeliverCommit] at hy
    split_ifs at hy <;> try exact pure_stay_le hy
    exact pure_updParty_le hy (k := (encProd (encFinEnum (Fin n)) encNat (sender, id)).length)
      (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk])
      (by enc_len [length_encParty, encList_cons])
  | execOpen sender ids =>
    dsimp only [netHandleWord, netExecOpen] at hy
    split_ifs at hy <;> try exact pure_stay_le hy
    obtain ⟨_, h1⟩ := mem_low_bind hy
    exact pure_updParty_le h1 (k := (encList encNat ids).length)
      (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk])
      (by enc_len [length_encParty, encList_cons])
  | deliverOpen r sender ids =>
    dsimp only [netHandleWord, netDeliverOpen] at hy
    split_ifs at hy <;> try exact pure_stay_le hy
    obtain ⟨res, h1⟩ := mem_low_bind hy
    cases hex : extractPairOpened (ids.map (multiHComDataSlot n κ)) res <;>
      simp only [hex] at h1 <;> try exact pure_stay_le h1
    exact pure_updParty_le h1
      (k := (encProd (encFinEnum (Fin n)) (encList encNat) (sender, ids)).length)
      (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk])
      (by enc_len [length_encParty, encList_cons])
  | abort sender =>
    dsimp only [netHandleWord] at hy
    rw [eq_of_mem_low_pure hy]
    refine (length_setAbortAll_le C sender st).trans ?_
    dsimp only [hybridGrowthConst]
    omega

/-! ### Strict-PPT certificate for `multiHComHybridWord` -/

private theorem multiHComHybridWordCert_handle (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    let iE := WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (multiHComHybridWord n cap) (subIface n) iE
        (fun _ _ => WordCodec.ofDecoder (multiHComHybridWordStateDecoder n))
        x.1 x.2.1 x.2.2) := by
  intro iE
  let E := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hsd := (multiHComHybridWordStateDecoder n).computableInPolyTime
  have hpd := (multiHComPartyPort n).queryDecoder.computableInPolyTime
  have hnd := (multiHComNetPort n).queryDecoder.computableInPolyTime
  have hencS : ComputableInPolyTime (encMultiHComHybridWordState n)
      (encMultiHComHybridWordState n) encBits := .of_eq fun _ => rfl
  have hencPR : ComputableInPolyTime (multiHComPartyPort n).reply
      (multiHComPartyPort n).reply encBits := .of_eq fun _ => rfl
  have hencNR : ComputableInPolyTime (multiHComNetPort n).reply
      (multiHComNetPort n).reply encBits := .of_eq fun _ => rfl
  have hmem : ComputableInPolyTime (fun x : Finset (Fin n) × Fin n => decide (x.2 ∈ x.1))
      (encProd (encFinite (Finset (Fin n))) (encFinEnum (Fin n))) encBool := .of_finite _
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (multiHComHybridWord n cap) (subIface n) iE
      (fun _ _ => WordCodec.ofDecoder (multiHComHybridWordStateDecoder n))
      x.1 (ch, x.2.1.2) x.2.2)
    (by
      unfold encHandlerCall
      realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · have hstep := computable_partyStepInput n
    have hf : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
          let q := (multiHComPartyPort n).queryDecoder.decode x.2.1.2
          let st := (multiHComHybridWordStateDecoder n).decode x.2.2
          if q.1 ∈ x.1.corrupted then
            ((multiHComPartyPort n).reply none, encMultiHComHybridWordState n st)
          else
            let r := (st.party q.1).stepInput (cap x.1.secParam) q.1 q.2
            ((multiHComPartyPort n).reply r.1,
              encMultiHComHybridWordState n (st.updParty q.1 r.2)))
        E (encProd encBits encBits) := by
      unfold E encHandlerCall
      realize_ppt
    refine hf.isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => ?_
    dsimp only [wordHandle, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordCodec.ofDecoder, multiHComHybridWord, StateT.run]
    split_ifs <;> simp only [ProbOracleComp.lowerWith_pure, map_pure] <;> rfl
  · have hprep : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
          ((x.1, (multiHComHybridWordStateDecoder n).decode x.2.2),
            (multiHComNetPort n).queryDecoder.decode x.2.1.2))
        E (encProd (encProd (encPPTParam n) (encMultiHComHybridWordState n))
          (multiHComNetPort n).query) := by
      unfold E encHandlerCall
      realize_ppt
    exact (((oppt_netHandleWord n hcap).preprocess hprep).map
      ((hencNR.comp (.fst _ _)).prod (hencS.comp (.snd _ _)))).congr fun _ _ _ _ => rfl

private theorem multiHComHybridWordCert_init (n : ℕ) [NeZero n] (cap : ℕ → ℕ) :
    IsPPTOn (encPPTParam n) encBits
      (fun p => (WordCodec.ofDecoder (multiHComHybridWordStateDecoder n)).enc <$>
        (multiHComHybridWord n cap p.secParam p.corrupted).init) := by
  have hinit : ComputableInPolyTime (fun _ : PPTParam n => ({} : MultiHComHybridWordState n))
      (encPPTParam n) (encMultiHComHybridWordState n) :=
    .const ({} : MultiHComHybridWordState n)
  exact (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => rfl

private theorem multiHComHybridWordCert_preserve (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n)
    (req : (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)).Channel ×
      List Bool)
    (s : (multiHComHybridWord n cap p.secParam p.corrupted).State)
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (multiHComHybridWord n cap) (subIface n)
        (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n))
        (fun _ _ => WordCodec.ofDecoder (multiHComHybridWordStateDecoder n))
        p req ((WordCodec.ofDecoder (multiHComHybridWordStateDecoder n)).enc s))) :
    res.2.length ≤
      ((WordCodec.ofDecoder (multiHComHybridWordStateDecoder n)).enc s).length +
        (64 *
          (((multiHComPartyPort n).query
              ((multiHComPartyPort n).queryDecoder.decode req.2)).length +
            ((multiHComNetPort n).query
              ((multiHComNetPort n).queryDecoder.decode req.2)).length) +
          hybridGrowthConst n) := by
  let s0 : MultiHComHybridWordState n := s
  let sd := (multiHComHybridWordStateDecoder n).decode (encMultiHComHybridWordState n s0)
  have hsd : sd = s0 := (multiHComHybridWordStateDecoder n).decode_enc s0
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordCodec.ofDecoder, multiHComHybridWord, StateT.run] at hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    let y2 : MultiHComHybridWordState n := y.2
    change (encMultiHComHybridWordState n y2).length ≤
      (encMultiHComHybridWordState n s0).length + _
    split_ifs at hy
    · have hy2 : y2 = sd := congrArg Prod.snd (eq_of_mem_low_pure hy)
      rw [hy2, hsd]
      exact Nat.le_add_right _ _
    · let q := (multiHComPartyPort n).queryDecoder.decode w
      have hy2 : y2 = sd.updParty q.1 ((sd.party q.1).stepInput (cap p.secParam) q.1 q.2).2 :=
        congrArg Prod.snd (eq_of_mem_low_pure hy)
      have hp := length_partyStepInput_le (cap p.secParam) q (s0.party q.1)
      have hu := length_updParty_le s0 q.1 _
        (d := 8 * ((multiHComPartyPort n).query q).length + 16) (by omega)
      rw [hy2, hsd]
      refine hu.trans ?_
      dsimp only [q, hybridGrowthConst]
      omega
  · dsimp only [wordHandle] at hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hn := length_netHandleWord_le p.secParam (cap p.secParam) p.replyBound p.corrupted
      ((multiHComNetPort n).queryDecoder.decode w) sd y hy
    rw [hsd] at hn
    refine hn.trans ?_
    dsimp only [s0]
    omega

private noncomputable def multiHComHybridWordCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (multiHComHybridWord n cap) (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)) where
  codec _ _ := WordCodec.ofDecoder (multiHComHybridWordStateDecoder n)
  init := multiHComHybridWordCert_init n cap
  handle := multiHComHybridWordCert_handle n hcap
  normalize := WordCodec.computable_normalize_ofDecoder (multiHComHybridWordStateDecoder n)
  growth _ w := 64 *
    (((multiHComPartyPort n).query ((multiHComPartyPort n).queryDecoder.decode w)).length +
      ((multiHComNetPort n).query ((multiHComNetPort n).queryDecoder.decode w)).length) +
    hybridGrowthConst n
  growth_poly := ((PolyBounded.const 64).mul
    (((multiHComPartyPort n).queryDecoder.computableInPolyTime.polyBounded_length.add
      (multiHComNetPort n).queryDecoder.computableInPolyTime.polyBounded_length).comp
      (g := Prod.snd)
      (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)).add
    (.const (hybridGrowthConst n))
  preserve := multiHComHybridWordCert_preserve n cap

/-- In the word-port UC model over `(multiHComSubPartyPort n, hcom2BackPort)`, every embedded
pairwise `fHCom2Word` subroutine `multiHComPairSubsWord n cap e` is uniform strict PPT for every
fixed `n ≥ 1` whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem multiHComPairSubsWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (e : Fin (pairCount n)) :
    (multiHComPairSubsWord n cap e).IsPPT (multiHComSubPartyPort n) hcom2BackPort :=
  pairSubWord_isPPT n hcap e

/-- In the word-port UC model over
`(multiHComPartyPort n, multiHComNetPort n, fun _ => multiHComSubPartyPort n)`,
`multiHComHybridWord n cap` is uniform strict PPT (`HetMultiHybridProtocol.IsPPT`) for every fixed
`n ≥ 1` whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem multiHComHybridWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    HetMultiHybridProtocol.IsPPT (multiHComHybridWord n cap)
      (multiHComPartyPort n) (multiHComNetPort n) (fun _ => multiHComSubPartyPort n) :=
  ⟨multiHComHybridWordCert n hcap⟩

/-! ### Per-activation request-cost bounds and `multiHComWordProtocol_isPPT` -/

private abbrev subCost (n : ℕ) [NeZero n] : ℕ ⊕ SubSessionCall (pairCount n) n HComInput → ℕ :=
  Sum.elim (fun _ => 0) fun c =>
    ((multiHComSubPartyPort n).query (c.party, c.input)).length + 1

private theorem isCostBounded_sample_zero {n : ℕ} [NeZero n] {α : Type} (p : ProbComp α) :
    (ProbOracleComp.sample (spec := MultiHComSubSpec n) p).IsCostBounded (subCost n) 0 := by
  induction p with
  | pure a => exact .pure a 0
  | liftBind k cont ih =>
    exact OracleComp.IsCostBounded.liftBind (Sum.inl k) _ 0 ih

private theorem isCostBounded_qPairSub {n : ℕ} [NeZero n] {i j : Fin n} (hne : i ≠ j)
    (x : HComInput) :
    (qPairSub i j hne x).IsCostBounded (subCost n) ((encHComInput x).length + 2 * n + 2) := by
  have hi : i.val < n := i.isLt
  have hlen : ((multiHComSubPartyPort n).query (i, x)).length + 1 ≤
      (encHComInput x).length + 2 * n + 2 := by
    change (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length + 1 ≤ _
    enc_len [encFinEnum_fin_apply]
  exact (OracleComp.IsCostBounded.query (spec := probOracleSpec (MultiHComSubSpec n))
    (cost := subCost n) (Sum.inr ⟨findPair i j hne, i, x⟩)).mono hlen

private theorem isCostBounded_qAllPeers {n : ℕ} [NeZero n] (sender : Fin n) (x : HComInput) :
    (qAllPeers sender x).IsCostBounded (subCost n)
      (n * ((encHComInput x).length + 2 * n + 2)) := by
  let B := (encHComInput x).length + 2 * n + 2
  have hfold : ∀ xs : List (Fin n),
      (xs.foldlM (fun _ j =>
        if h : j ≠ sender then do
          let _ ← qPairSub sender j h.symm x
          pure ()
        else pure ()) ()).IsCostBounded (subCost n) (xs.length * B) := by
    intro xs
    induction xs with
    | nil => exact .pure () _
    | cons j rest ih =>
      rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      split_ifs with h
      · exact (isCostBounded_qPairSub h.symm x).bind_pure.bind fun _ => ih
      · exact (OracleComp.IsCostBounded.pure () B).bind fun _ => ih
  simpa only [qAllPeers, List.length_finRange, B] using hfold (List.finRange n)

private abbrev slotStride (n κ : ℕ) : ℕ := n * (κ + 1) + 1

private theorem length_dataSlot_le (n κ id : ℕ) :
    (encNat (multiHComDataSlot n κ id)).length ≤ (encNat id).length + slotStride n κ :=
  (length_encNat_mul_le id (slotStride n κ)).trans
    (Nat.add_le_add_left (length_encNat_le_self _) _)

private theorem length_maskSlot_le {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) :
    (encNat (multiHComMaskSlot κ id k t)).length ≤
      (encNat id).length + (encNat t).length + 2 * slotStride n κ + 4 := by
  have hds := length_dataSlot_le n κ id
  have hk : (encNat (k.val * (κ + 1))).length ≤ slotStride n κ :=
    (length_encNat_le_self _).trans
      ((Nat.mul_le_mul_right (κ + 1) k.isLt.le).trans (Nat.le_succ _))
  have h1 := length_encNat_add_le_add (id * slotStride n κ + 1 + k.val * (κ + 1)) t
  have h2 := length_encNat_add_le_add (id * slotStride n κ + 1) (k.val * (κ + 1))
  have h3 := length_encNat_add_le (id * slotStride n κ) 1
  dsimp only [multiHComMaskSlot, multiHComDataSlot, slotStride] at hds hk h1 h2 h3 ⊢
  omega

private theorem length_checkIds_le {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) (ch : Bool) :
    (encList encNat (multiHComCheckIds κ id k t ch)).length ≤
      4 * (encNat id).length + 2 * (encNat t).length + 6 * slotStride n κ + 10 := by
  have hds := length_dataSlot_le n κ id
  have hms := length_maskSlot_le κ id k t
  cases ch <;> simp only [multiHComCheckIds, Bool.false_eq_true, ↓reduceIte] <;>
    enc_len [encList_cons]

private theorem length_map_dataSlot_le (n κ : ℕ) (ids : List ℕ) :
    (encList encNat (ids.map (multiHComDataSlot n κ))).length ≤
      (2 * slotStride n κ + 1) * (encList encNat ids).length := by
  induction ids with
  | nil => simp
  | cons id rest ih =>
    have hds := length_dataSlot_le n κ id
    have hcons1 : (encList encNat (multiHComDataSlot n κ id ::
        rest.map (multiHComDataSlot n κ))).length =
        2 * (encNat (multiHComDataSlot n κ id)).length + 1 +
          (encList encNat (rest.map (multiHComDataSlot n κ))).length := by
      enc_len [encList_cons]
    have hcons2 : (encList encNat (id :: rest)).length =
        (2 * (encNat id).length + 1) + (encList encNat rest).length := by
      enc_len [encList_cons]
    simp only [List.map_cons, hcons1, hcons2, Nat.mul_add]
    have hmul : 2 * slotStride n κ ≤ 2 * slotStride n κ * (2 * (encNat id).length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    nlinarith

private abbrev netBudgetOfLen (n κ qlen : ℕ) : ℕ :=
  (n + 2) * (16 * slotStride n κ * (qlen + 1) + 4 * n + 64)

private theorem netBudget_of_single (n κ qlen B : ℕ)
    (hB : B ≤ 16 * slotStride n κ * (qlen + 1) + 4 * n + 64) :
    n * B ≤ netBudgetOfLen n κ qlen :=
  Nat.mul_le_mul (by omega) hB

private theorem length_ck_fields_le {n : ℕ} (ck : CheckKey n) :
    (encNat ck.id).length + (encNat ck.round).length ≤ (encCheckKey n ck).length := by
  enc_len [encCheckKey_apply, encCheckKeyFields]

private theorem isCostBounded_qAllPeers_budget {n : ℕ} [NeZero n] {α : Type}
    (κ qlen : ℕ) (sender : Fin n) (x : HComInput) (a : α)
    (hx : (encHComInput x).length ≤ 16 * slotStride n κ * (qlen + 1) + 32) :
    (qAllPeers sender x >>= fun _ => pure a).IsCostBounded (subCost n)
      (netBudgetOfLen n κ qlen) :=
  (isCostBounded_qAllPeers sender x).bind_pure.mono
    (netBudget_of_single n κ qlen _ (by omega))

private theorem isCostBounded_qPairSub_budget {n : ℕ} [NeZero n] {α : Type}
    (κ qlen : ℕ) {i j : Fin n} (hne : i ≠ j) (x : HComInput)
    {k : Option HComOutput → ProbOracleComp (MultiHComSubSpec n) α}
    (hx : (encHComInput x).length ≤ 16 * slotStride n κ * (qlen + 1) + 32)
    (hk : ∀ r, (k r).IsCostBounded (subCost n) 0) :
    (qPairSub i j hne x >>= k).IsCostBounded (subCost n) (netBudgetOfLen n κ qlen) := by
  refine ((isCostBounded_qPairSub hne x).bind hk).mono ?_
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2))
  nlinarith

private theorem length_checkIds_budget {n : ℕ} (κ qlen : ℕ) (ck : CheckKey n) (ch : Bool)
    (hq : (encCheckKey n ck).length ≤ qlen) :
    (encList encNat (multiHComCheckIds κ ck.id ck.challenger ck.round ch)).length + 8 ≤
      16 * slotStride n κ * (qlen + 1) + 32 := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  have hck := length_ck_fields_le ck
  have hids := length_checkIds_le κ ck.id ck.challenger ck.round ch
  nlinarith

private theorem length_map_dataSlot_budget (n κ qlen : ℕ) (ids : List ℕ)
    (hq : (encList encNat ids).length ≤ qlen) :
    (encList encNat (ids.map (multiHComDataSlot n κ))).length + 8 ≤
      16 * slotStride n κ * (qlen + 1) + 32 := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  have hm := length_map_dataSlot_le n κ ids
  nlinarith

private theorem length_encHComInput_commit (s : ℕ) (b : Bool) :
    (encHComInput (.commit s b)).length ≤ 2 * (encNat s).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_encHComInput_queryCommit (s : ℕ) :
    (encHComInput (.queryCommit s)).length ≤ (encNat s).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_encHComInput_openLin (ids : List ℕ) :
    (encHComInput (.openLin ids)).length ≤ (encList encNat ids).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_encHComInput_queryOpen (ids : List ℕ) :
    (encHComInput (.queryOpen ids)).length ≤ (encList encNat ids).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem isCostBounded_netAckMask {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (vk : VerKey n) (st : MultiHComHybridWordState n) :
    (netAckMask κ c C vk st).IsCostBounded (subCost n)
      (netBudgetOfLen n κ (encMultiHComNetQ n (.ackMask vk)).length) := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  have hq : (encCheckKey n vk.check).length ≤ (encMultiHComNetQ n (.ackMask vk)).length := by
    enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk, encVerKey_apply,
      encVerKeyFields]
  have hck := length_ck_fields_le vk.check
  have hds := length_dataSlot_le n κ vk.check.id
  have hms := length_maskSlot_le κ vk.check.id vk.check.challenger vk.check.round
  have hx1 := length_encHComInput_queryCommit (multiHComDataSlot n κ vk.check.id)
  have hx2 := length_encHComInput_queryCommit
    (multiHComMaskSlot κ vk.check.id vk.check.challenger vk.check.round)
  dsimp only [netAckMask]
  split_ifs with hne <;> try exact .pure _ _
  refine ((isCostBounded_qPairSub hne _).bind fun _ =>
    (isCostBounded_qPairSub hne _).bind (m := 0) fun _ => by
      split_ifs <;> exact .pure _ 0).mono ?_
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2))
  nlinarith

private theorem isCostBounded_netCommitMask {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (ck : CheckKey n) (st : MultiHComHybridWordState n) :
    (netCommitMask κ c C ck st).IsCostBounded (subCost n)
      (netBudgetOfLen n κ (encMultiHComNetQ n (.commitMask ck)).length) := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  have hq : (encCheckKey n ck).length ≤ (encMultiHComNetQ n (.commitMask ck)).length := by
    enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk]
  have hck := length_ck_fields_le ck
  have hms := length_maskSlot_le κ ck.id ck.challenger ck.round
  dsimp only [netCommitMask]
  split_ifs <;> try exact .pure _ _
  refine ((isCostBounded_sample_zero unifBool).bind fun r =>
    isCostBounded_qAllPeers_budget κ (encMultiHComNetQ n (.commitMask ck)).length ck.sender _ _
      ((length_encHComInput_commit _ r).trans (by nlinarith))).mono (by omega)

private theorem isCostBounded_netHandleWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (st : MultiHComHybridWordState n) :
    (netHandleWord κ c C q st).IsCostBounded (subCost n)
      (netBudgetOfLen n κ (encMultiHComNetQ n q).length) := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  cases q with
  | abort _ => exact .pure _ _
  | commitMask ck => exact isCostBounded_netCommitMask κ c C ck st
  | ackMask vk => exact isCostBounded_netAckMask κ c C vk st
  | deliverCommit _ _ _ =>
    dsimp only [netHandleWord, netDeliverCommit]
    split_ifs <;> exact .pure _ _
  | sampleChallenge _ _ =>
    dsimp only [netHandleWord, netSampleChallenge]
    split_ifs <;> try exact .pure _ _
    exact (isCostBounded_sample_zero unifBool).bind_pure.mono (Nat.zero_le _)
  | commitData sender id =>
    have hq : (encNat id).length ≤ (encMultiHComNetQ n (.commitData sender id)).length := by
      enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk]
    have hds := length_dataSlot_le n κ id
    dsimp only [netHandleWord, netCommitData]
    cases (st.party sender).localBit.lookup id <;> dsimp only <;>
      split_ifs <;> try exact .pure _ _
    exact isCostBounded_qAllPeers_budget κ _ sender _ _
      ((length_encHComInput_commit _ _).trans (by nlinarith))
  | respondCheck ck b =>
    dsimp only [netHandleWord, netRespondCheck]
    cases st.pub.challenge.lookup ck <;> dsimp only <;> split_ifs <;> try exact .pure _ _
    exact isCostBounded_qAllPeers_budget κ _ ck.sender _ _
      ((length_encHComInput_openLin _).trans (length_checkIds_budget κ _ ck _
        (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk])))
  | verifyCheck vk =>
    dsimp only [netHandleWord, netVerifyCheck]
    cases st.pub.challenge.lookup vk.check <;> cases st.pub.response.lookup vk.check <;>
      dsimp only <;> split_ifs with hne <;> try exact .pure _ _
    exact isCostBounded_qPairSub_budget κ _ hne _
      ((length_encHComInput_queryOpen _).trans (length_checkIds_budget κ _ vk.check _
        (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk,
          encVerKey_apply, encVerKeyFields])))
      fun _ => by split_ifs <;> exact .pure _ 0
  | execOpen sender ids =>
    dsimp only [netHandleWord, netExecOpen]
    split_ifs <;> try exact .pure _ _
    exact isCostBounded_qAllPeers_budget κ _ sender _ _
      ((length_encHComInput_openLin _).trans (length_map_dataSlot_budget n κ _ ids
        (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk])))
  | deliverOpen r sender ids =>
    dsimp only [netHandleWord, netDeliverOpen]
    split_ifs with hne <;> try exact .pure _ _
    exact isCostBounded_qPairSub_budget κ _ hne _
      ((length_encHComInput_queryOpen _).trans (length_map_dataSlot_budget n κ _ ids
        (by enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk])))
      fun res => by cases extractPairOpened _ res <;> exact .pure _ 0

private def compNetBudget (n : ℕ) [NeZero n] (p : PPTParam n) (w : List Bool) : ℕ :=
  netBudgetOfLen n p.secParam
    ((multiHComCompNetPort n).query ((multiHComCompNetPort n).queryDecoder.decode w)).length

private theorem computable_compNetBudget (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun x : PPTParam n × List Bool => compNetBudget n x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
  have hnorm := (multiHComCompNetPort n).queryDecoder.computableInPolyTime.encoding_comp
  have hqlen : ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        ((multiHComCompNetPort n).query
          ((multiHComCompNetPort n).queryDecoder.decode x.2)).length)
      (encProd (encPPTParam n) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (hnorm.comp (.snd _ _))
  realize_ppt [compNetBudget, netBudgetOfLen, slotStride]

private theorem isCostBounded_wrap_handle (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n)
    (req : (WordInterface.protocol (multiHComPartyPort n) (multiHComCompNetPort n)).Channel ×
      List Bool)
    (s : MultiHComHybridWordState n) :
    OracleComp.IsCostBounded (sessionIface n).requestCost
      (((multiHybridWrap (NR := RoutedNetR HComOutput (Option HComOutput))
          (multiHComHybridWord n cap p.secParam p.corrupted)).handle
        ((WordInterface.protocol (multiHComPartyPort n) (multiHComCompNetPort n)).decodeQuery
          req.1 req.2)).run s)
      (compNetBudget n p req.2) := by
  let M := multiHComHybridWord n cap p.secParam p.corrupted
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · have hh := multiHybridWrap_handle_inl (NQ := RoutedNetQ n HComInput HCom2Backdoor)
      (NR := RoutedNetR HComOutput (Option HComOutput)) M
      ((multiHComPartyPort n).queryDecoder.decode w) s
    refine hh.symm ▸ (isCostBounded_liftMultiParty ?_).mono (Nat.zero_le _)
    dsimp only [M, multiHComHybridWord, StateT.run]
    split_ifs <;> exact .pure _ 0
  · change OracleComp.IsCostBounded _
      (((multiHybridWrap M).handle
        (.inr ((multiHComCompNetPort n).queryDecoder.decode w))).run s) _
    dsimp only [compNetBudget]
    cases (multiHComCompNetPort n).queryDecoder.decode w with
    | outer nq =>
      have hh := multiHybridWrap_handle_inr_outer (NQ := RoutedNetQ n HComInput HCom2Backdoor)
        (NR := RoutedNetR HComOutput (Option HComOutput)) M nq s
      have hle : (encMultiHComNetQ n nq).length ≤
          ((multiHComCompNetPort n).query (.outer nq)).length := by
        change _ ≤ (false :: encMultiHComNetQ n nq).length
        simp
      refine hh.symm ▸ (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((isCostBounded_liftMultiParty
          (isCostBounded_netHandleWord p.secParam (cap p.secParam) p.corrupted nq s)).mono ?_)
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1)) _) _)
    | sub e sq =>
      have hh := multiHybridWrap_handle_inr_sub
        (NR := RoutedNetR HComOutput (Option HComOutput)) M e sq s
      have hle : ((multiHComSubNetPort n).query sq).length ≤
          ((multiHComCompNetPort n).query (.sub e sq)).length := by
        change (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor sq).length ≤
          (encMultiHComCompNetQ n (.sub e sq)).length
        enc_len [encMultiHComCompNetQ_apply, multiHComCompNetQEquiv, Equiv.coe_fn_mk]
      refine hh.symm ▸ (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query
          (cost := (sessionIface n).requestCost) (Sum.inr ⟨e, .inr sq⟩)).mono ?_)
      change ((multiHComSubNetPort n).query sq).length + 1 ≤ _
      have hS : 1 ≤ slotStride n p.secParam := Nat.succ_pos _
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2))
      nlinarith

/-- In the composed word-port UC model over `(multiHComPartyPort n, multiHComCompNetPort n)`,
`multiHComWordProtocol n cap` is uniform strict PPT (`Protocol.IsPPT`) for every fixed `n ≥ 1`
(including `n = 1` and `n = 2`) whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem multiHComWordProtocol_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiHComWordProtocol n cap).IsPPT (multiHComPartyPort n) (multiHComCompNetPort n) := by
  obtain ⟨d, hd⟩ := sessionRouterWord_exists_linear_cert n hcap
  let a := multiHybridWrapCert (multiHComHybridWordCert n hcap)
  exact a.isPPT_comp_of_steady d
    (fun _ _ _ => by
      simp only [a, multiHybridWrapCert_growth, multiHComHybridWordCert]
      exact le_rfl)
    (compNetBudget n) (computable_compNetBudget n)
    (isCostBounded_wrap_handle n cap)
    (fun _ => 256) (ComputableInPolyTime.const 256) hd

/-! ### Checked non-vacuity and boundary witnesses -/

/- Strict-PPT certificates instantiate at `n = 1` (`pairCount 1 = 0`, `cap = 0`), `n = 2`
(`pairCount 2 = 1`, constant `cap = 2`), and `n = 3` (`pairCount 3 = 3`, dynamic `cap = id`), and
lift through `Protocol.IsPPT.corruptRouter` onto `multiHComRealNetPort 3`. -/
private example :
    (multiHComWordProtocol 1 fun _ => 0).IsPPT (multiHComPartyPort 1) (multiHComCompNetPort 1) ∧
      (multiHComWordProtocol 2 fun _ => 2).IsPPT (multiHComPartyPort 2) (multiHComCompNetPort 2) ∧
      HetMultiHybridProtocol.IsPPT (multiHComHybridWord 3 id)
        (multiHComPartyPort 3) (multiHComNetPort 3) (fun _ => multiHComSubPartyPort 3) ∧
      (multiHComPairSubsWord 3 id ⟨0, by decide⟩).IsPPT
        (multiHComSubPartyPort 3) hcom2BackPort ∧
      Protocol.IsPPT (fun κ C => corruptRouter C (multiHComWordProtocol 3 id κ C))
        (multiHComPartyPort 3) (multiHComRealNetPort 3) :=
  ⟨multiHComWordProtocol_isPPT 1 (.const 0),
    multiHComWordProtocol_isPPT 2 (.const 2),
    multiHComHybridWord_isPPT 3 ComputableInPolyTime.unary_to_binary,
    multiHComPairSubsWord_isPPT 3 ComputableInPolyTime.unary_to_binary ⟨0, by decide⟩,
    (multiHComWordProtocol_isPPT 3 ComputableInPolyTime.unary_to_binary).corruptRouter
      (WordPort.computable_partyIndex (multiHComIn 3))⟩

/- `eval_exec_multiHComWordProtocol_eq` also covers the `n = 0` boundary where no word port
exists. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComCompNetQ 0) MultiHComCompNetR AdvQ AdvR)
    (Z : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) AdvQ AdvR) :
    (exec (multiHComWordProtocol 0 fun _ => 0) A ∅ Z 0 []).eval =
      (exec (multiHComProtocol 0 fun _ => 0) A ∅ Z 0 []).eval :=
  eval_exec_multiHComWordProtocol_eq 0 _ A ∅ Z 0 []

/- Concrete per-party word-state trace at `n = 3`, capacity `2`: party `1` records a valid commit,
rejects an out-of-bounds commit and duplicate slot, and logs `openLin [0]`. -/
private example :
    let p1 := (({} : MultiHComPartyWordState 3).stepInput 2 1 (.commit 0 true)).2
    let p2 := (p1.stepInput 2 1 (.commit 0 false)).2
    let p3 := (p2.stepInput 2 1 (.commit 2 true)).2
    let p4 := (p3.stepInput 2 1 (.openLin [0])).2
    p4.localBit = [(0, true)] ∧ p4.openReq = [[0]] ∧
      0 < (encMultiHComHybridWordState 3 {}).length := by
  decide

end Cslib.Crypto.Protocols.UC

end
