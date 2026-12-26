/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Certificate for `hComSim0Word`

Certifies uniform strict PPT (`hComSim0Word_isPPT`) for the computable word-state straight-line
simulator `hComSim0Word cap` (`HCom.SimWord.Core`, #1212; exact execution equivalence with
`hComSim0 cap` is `eval_exec_hComSim0Word_eq` in `HCom.SimWord.Equiv`) over `hComIdealNetPort` and
`hComRealNetPort`.

The per-activation handler strict oracle-PPT certificate is
`HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle` (`HCom.SimWord.PolyTime`). This module
proves an additive encoded-state growth and reply-length bound `O(|q|) + poly(κ, cap κ)`
(independent of `PPTParam.replyBound`) over `encHComSimWordState` / `hComSimWordStateDecoder` using
the prepend-only OT and opening tables and width cap `cap κ`, assembles `hComSim0Word_isPPT`, and
lifts closure to `compSim (hComSim0Word cap) A` for every `SteadyAdversaryAdmissible` adversary `A`
(`isPPT_compSim_hComSim0Word`).

## Main results

* `Cslib.Crypto.Protocols.UC.hComSim0WordCertificate`: explicit `PPTCertificate` for
  `hComSim0Word cap` over `hComIdealNetPort` and `hComRealNetPort`, with reply-bound-independent
  additive state growth.
* `Cslib.Crypto.Protocols.UC.hComSim0Word_isPPT`: uniform strict-PPT certificate for
  `hComSim0Word cap` (`Adversary.IsPPT (hComSim0Word cap) hComIdealNetPort hComRealNetPort`),
  matching `hComNetPort` inside `hComRealNetPort` and `fHComWord`'s ideal network port
  `hComIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComSim0Word`: uniform strict-PPT closure of
  `compSim (hComSim0Word cap) A` for every `SteadyAdversaryAdmissible` adversary `A`.

## Scope and guarantees

For any capacity schedule `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to unary
`cap κ`, `hComSim0Word_isPPT` and `isPPT_compSim_hComSim0Word` operate inside this library's
two-party, static-corruption, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean`), with `isPPT_compSim_hComSim0Word`
requiring `SteadyAdversaryAdmissible` and full word-level HCom realization composition in
unresolved scope tracked under `#1212` / `#5293` / `#10521`; no equivalence with [Canetti2020]
interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HCom HComWordInternal

private abbrev slen (s : HComSimWordState) : ℕ := (encHComSimWordState s).length

private abbrev tlen (t : SimOTTables) : ℕ := (encSimOTTables t).length

/-! ### Encoding-length expansions and lookup/sampling helpers -/

private theorem length_encSimOTTables (t : SimOTTables) :
    tlen t =
      2 * (encList (encProd encNat (encProd encBits encBits)) t.msgs).length +
      2 * (encList (encProd encNat encBool) t.choice).length +
      2 * (encList encNat t.deliv).length +
      (encList encNat t.abort).length + 3 := by
  enc_len [tlen, encSimOTTables_apply, encSimOTTablesFields]

private theorem length_encHComSimWordState (s : HComSimWordState) :
    slen s =
      2 * tlen s.sub +
      2 * (encOption (encProd (encList encBits) (encProd encBits (encList encBits)))
        s.setupResp).length +
      2 * (encList (encProd encNat encBool) s.sentD).length +
      2 * (encList (encProd (encList encNat) (encProd encBool encBits)) s.sentOpen).length +
      2 * (encList (encProd encNat encOpenEqWord) s.openEqs).length +
      2 * (encList (encProd encNat encDelQWord) s.delQ).length +
      2 * (encOption (encList encBits) s.chalEs).length +
      2 * (encList (encProd encNat encBool) s.recvD).length +
      2 * (encList (encProd (encList encNat) encBool) s.recvOpen).length +
      2 * s.deltaKnown.length +
      2 * s.deltaVals.length +
      (encOption encBits s.extractedU).length + 23 := by
  enc_len [slen, tlen, encHComSimWordState_apply, encHComSimWordStateFields, encBool_apply]

private theorem length_enc_of_lookup_eq_some {K V : Type} [BEq K] [LawfulBEq K]
    (ek : K ↪ List Bool) (ev : V ↪ List Bool) {l : List (K × V)} {k : K} {v : V}
    (h : l.lookup k = some v) :
    2 * (ev v).length + 1 ≤ (encList (encProd ek ev) l).length := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  enc_len [encList_append, encList_cons]

private theorem mem_eval_of_sample {Query α : Type} {spec : Query → Type}
    {p : ProbComp α} {a : α}
    (h : a ∈ OracleComp.support (ProbOracleComp.sample (spec := spec) p)) :
    a ∈ (ProbComp.eval p).support :=
  ProbOracleComp.support_sample p ▸ h

private theorem mem_support_ite {Query α : Type} {spec : Query → Type}
    {x : α} {p : Prop} [Decidable p] {a b : OracleComp spec α}
    (h : x ∈ OracleComp.support (if p then a else b)) :
    (p ∧ x ∈ OracleComp.support a) ∨ (¬p ∧ x ∈ OracleComp.support b) := by
  split_ifs at h with hp <;> [exact .inl ⟨hp, h⟩; exact .inr ⟨hp, h⟩]

private theorem mem_support_ite_pure {Query α : Type} {spec : Query → Type}
    {x r₀ : α} {p : Prop} [Decidable p] {b : OracleComp spec α}
    (h : x ∈ OracleComp.support (if p then pure r₀ else b)) :
    x = r₀ ∨ x ∈ OracleComp.support b := by
  split_ifs at h with hp
  · supp_cases h; exact .inl rfl
  · exact .inr h

private theorem slen_with_recvOpen (s : HComSimWordState) (ids : List ℕ) (y0 : Bool)
    (q : HComNetQ) (hq : (encList encNat ids).length ≤ (hComNetPort.query q).length) :
    slen { s with recvOpen := (ids, y0) :: s.recvOpen } ≤
      slen s + 8 * (hComNetPort.query q).length + 10 := by
  rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only
  enc_len [encList_cons, encBool_apply, hq]

private theorem length_encList_of_mem_replicate_uniformBits {k c : ℕ} {es : List (List Bool)}
    (hes : es ∈ (ProbComp.eval (OracleComp.replicate k (uniformBits c))).support) :
    (encList encBits es).length ≤ k * (2 * c + 1) := by
  rw [ProbComp.mem_support_replicate_iff] at hes
  exact length_encList_le_mul encBits hes.1.le fun e he =>
    (length_of_mem_support_uniformList (eval_uniformBits c ▸ hes.2 e he)).le

private theorem length_mem_sampleGF2Affine {c : ℕ} {eqs : List (List Bool × Bool)}
    {o : Option (List Bool)} (ho : o ∈ (ProbComp.eval (sampleGF2Affine c eqs)).support) :
    (o.getD []).length ≤ c := by
  by_cases hne : (linSol c (eqs.map fun p => (ofList c p.1, p.2))).Nonempty
  · rw [eval_sampleGF2Affine_of_nonempty hne, PMF.mem_support_map_iff] at ho
    rcases ho with ⟨_, -, rfl⟩
    simp
  · rw [eval_sampleGF2Affine_eq_pure_none (Finset.not_nonempty_iff_eq_empty.mp hne),
      PMF.mem_support_pure_iff] at ho
    subst ho
    simp

private theorem length_real_reply_outer (nr : HComNetR) :
    (hComRealNetPort.reply (.inr (.inl nr))).length = (hComNetPort.reply nr).length + 2 := by
  change (encSum hcomPartyPort.reply (encSum hComNetPort.reply fotFixedLenIdealNetPort.reply)
    (.inr (.inl nr))).length = _
  enc_len

private theorem length_real_reply_sub (rr : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :
    (hComRealNetPort.reply (.inr (.inr rr))).length =
      (fotFixedLenIdealNetPort.reply rr).length + 2 := by
  change (encSum hcomPartyPort.reply (encSum hComNetPort.reply fotFixedLenIdealNetPort.reply)
    (.inr (.inr rr))).length = _
  enc_len

private theorem length_netQuery_le_real (nq : HComNetQ) :
    (hComNetPort.query nq).length ≤ (hComRealNetPort.query (.inr (.outer nq))).length := by
  change _ ≤ (encSum hcomPartyPort.query
    (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query))
    (.inr (.inl nq))).length
  enc_len

private theorem length_subQuery_le_real (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :
    (encNat sid).length ≤ (hComRealNetPort.query (.inr (.sub sid rq))).length ∧
      (fotFixedLenIdealNetPort.query rq).length ≤
        (hComRealNetPort.query (.inr (.sub sid rq))).length := by
  change (encNat sid).length ≤ (encSum hcomPartyPort.query
      (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query))
      (.inr (.inr (sid, rq)))).length ∧
    (fotFixedLenIdealNetPort.query rq).length ≤ (encSum hcomPartyPort.query
      (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query))
      (.inr (.inr (sid, rq)))).length
  refine ⟨?_, ?_⟩ <;> enc_len

private theorem length_sendSetupResp_le_hComNetPort (es : List (List Bool)) :
    (encList encBits es).length ≤ (hComNetPort.query (.sendSetupResponse es)).length := by
  change _ ≤ (encHComNetQ (.sendSetupResponse es)).length
  rw [encHComNetQ_apply]
  enc_len [encHComNetQ_toSum]

private theorem length_hComNetPort_ack : (hComNetPort.reply .ack).length ≤ 6 := by
  change (encHComNetR .ack).length ≤ 6; rw [encHComNetR_apply]; decide

private theorem length_hComNetPort_challenge_none :
    (hComNetPort.reply (.challenge none)).length ≤ 6 := by
  change (encHComNetR (.challenge none)).length ≤ 6; rw [encHComNetR_apply]; decide

private theorem length_hComNetPort_challenge_some (es : List (List Bool)) :
    (hComNetPort.reply (.challenge (some es))).length ≤ (encList encBits es).length + 6 := by
  change (encHComNetR (.challenge (some es))).length ≤ _
  rw [encHComNetR_apply]
  enc_len [encHComNetR_toSum, encSilentOption_some]

private theorem length_hComNetPort_setupResp_none :
    (hComNetPort.reply (.setupResp none)).length ≤ 6 := by
  change (encHComNetR (.setupResp none)).length ≤ 6; rw [encHComNetR_apply]; decide

private theorem length_hComNetPort_setupResp_some (resp : SetupResp) :
    (hComNetPort.reply (.setupResp (some resp))).length ≤ (encSetupResp resp).length + 6 := by
  change (encHComNetR (.setupResp (some resp))).length ≤ _
  rw [encHComNetR_apply]
  enc_len [encHComNetR_toSum, encSilentOption_some]

private theorem length_hComNetPort_commitBit (b : Option Bool) :
    (hComNetPort.reply (.commitBit b)).length ≤ 6 := by
  change (encHComNetR (.commitBit b)).length ≤ 6
  rw [encHComNetR_apply]
  rcases b with _ | (_ | _) <;> decide

private theorem length_hComNetPort_openMsg_none :
    (hComNetPort.reply (.openMsg none)).length ≤ 6 := by
  change (encHComNetR (.openMsg none)).length ≤ 6; rw [encHComNetR_apply]; decide

private theorem length_hComNetPort_openMsg_some (v : Bool) (tag : List Bool) :
    (hComNetPort.reply (.openMsg (some (v, tag)))).length ≤ tag.length + 8 := by
  change (encHComNetR (.openMsg (some (v, tag)))).length ≤ _
  rw [encHComNetR_apply]
  enc_len [encHComNetR_toSum, encSilentOption_some, encBool_apply]

/-! ### `SimOTTables` state-growth and reply-length bounds -/

private theorem length_fotIdealReply_inl (o : Option (OTOutput (List Bool))) :
    (fotFixedLenIdealNetPort.reply (.inl o)).length =
      (fotFixedLenPartyPort.reply o).length + 1 := by
  change (encSum fotFixedLenPartyPort.reply fotBoolBackPort.reply (.inl o)).length = _
  enc_len

private theorem length_fotIdealReply_inr (br : OTBackdoorReply) :
    (fotFixedLenIdealNetPort.reply (.inr br)).length ≤ 12 := by
  have h := length_fotBoolBackPort_reply_le br
  change (encSum fotFixedLenPartyPort.reply fotBoolBackPort.reply (.inr br)).length ≤ _
  enc_len

private theorem growth_stepInput (L sid : ℕ) (i : Fin 2) (x : OTInput (List Bool))
    (t : SimOTTables) :
    (fotFixedLenPartyPort.reply (t.stepInput L sid i x).1).length ≤ tlen t + 4 ∧
      tlen (t.stepInput L sid i x).2 ≤ tlen t + 8 * (encNat sid).length + 16 * L + 20 := by
  have h0 : (fotFixedLenPartyPort.reply none).length ≤ tlen t + 4 := by
    simp [length_fotFixedLenPartyPort_reply]
  have hrep : (fotFixedLenPartyPort.reply (t.toSub L sid).ot.receiverOutput).length ≤
      tlen t + 4 := by
    rw [length_fotFixedLenPartyPort_reply]
    dsimp only [SimOTTables.toSub, OTState.receiverOutput, OTMessages.select]
    split_ifs <;> try exact Nat.le_add_left _ _
    cases hm : t.msgs.lookup sid with
    | none => exact Nat.le_add_left _ _
    | some p =>
      cases t.choice.lookup sid with
      | none => exact Nat.le_add_left _ _
      | some δ =>
        have hlu := length_enc_of_lookup_eq_some encNat (encProd encBits encBits) hm
        have htl := length_encSimOTTables t
        have hp : (if δ then p.2 else p.1).length ≤ (encProd encBits encBits p).length := by
          rcases p with ⟨m₀, m₁⟩
          cases δ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> enc_len
        simp only [Option.map_some]
        omega
  by_cases hi : i = 0 <;> simp only [SimOTTables.stepInput, hi, ↓reduceIte] <;> cases x
  · split_ifs
    · have hm0 := length_listRow L 0 ‹OTMessages (List Bool)›.m₀
      have hm1 := length_listRow L 0 ‹OTMessages (List Bool)›.m₁
      refine ⟨h0, ?_⟩
      dsimp only
      enc_len [length_encSimOTTables, encList_cons, hm0, hm1]
    · exact ⟨h0, by dsimp only; omega⟩
  · exact ⟨h0, by dsimp only; omega⟩
  · exact ⟨h0, by dsimp only; omega⟩
  · exact ⟨h0, by dsimp only; omega⟩
  · split_ifs
    · refine ⟨h0, ?_⟩
      dsimp only
      enc_len [length_encSimOTTables, encList_cons, encBool_apply]
    · exact ⟨h0, by dsimp only; omega⟩
  · exact ⟨hrep, by dsimp only; omega⟩

private theorem growth_stepBackdoor (L sid : ℕ) (bq : OTBackdoor) (t : SimOTTables) :
    (fotBoolBackPort.reply (t.stepBackdoor L sid bq).1).length ≤ 11 ∧
      tlen (t.stepBackdoor L sid bq).2 ≤ tlen t + 4 * (encNat sid).length + 4 := by
  refine ⟨length_fotBoolBackPort_reply_le _, ?_⟩
  cases bq <;> dsimp only [SimOTTables.stepBackdoor] <;> repeat' split_ifs
  all_goals first | omega | enc_len [length_encSimOTTables, encList_cons]

private theorem growth_stepRouted (C : Finset (Fin 2)) (L sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (t : SimOTTables) :
    (fotFixedLenIdealNetPort.reply (t.stepRouted C L sid rq).1).length ≤ tlen t + 12 ∧
      tlen (t.stepRouted C L sid rq).2 ≤ tlen t + 8 * (encNat sid).length + 16 * L + 20 := by
  cases rq with
  | inl ix =>
    by_cases hi : ix.1 ∈ C <;> simp only [SimOTTables.stepRouted, hi, ↓reduceIte]
    · have hi' := growth_stepInput L sid ix.1 ix.2 t
      have hrep := length_fotIdealReply_inl (t.stepInput L sid ix.1 ix.2).1
      omega
    · have hrep := length_fotIdealReply_inl none
      simp only [length_fotFixedLenPartyPort_reply] at hrep
      omega
  | inr bq =>
    have hb := growth_stepBackdoor L sid bq t
    have hrep := length_fotIdealReply_inr (t.stepBackdoor L sid bq).1
    dsimp only [SimOTTables.stepRouted]; omega

private theorem growth_fillMsgs (m : ℕ) (d : List Bool) (t : SimOTTables) :
    tlen (t.fillMsgs m d) ≤ tlen t + 4 * m * (2 * m + 3 * d.length + 3) := by
  let added := ((List.range m).filter fun sid => (t.msgs.lookup sid).isNone).map (·, (d, d))
  have hlen : added.length ≤ m := by
    simpa [added] using List.length_filter_le (fun sid => (t.msgs.lookup sid).isNone) (List.range m)
  have hadd : (encList (encProd encNat (encProd encBits encBits)) added).length ≤
      m * (2 * (2 * m + 3 * d.length + 2) + 1) := by
    refine length_encList_le_mul _ hlen fun p hp => ?_
    simp only [added, List.mem_map, List.mem_filter, List.mem_range] at hp
    rcases hp with ⟨sid, ⟨hsid, -⟩, rfl⟩
    have hnat := length_encNat_le_of_lt_two_pow (hsid.trans Nat.lt_two_pow_self)
    enc_len [hnat]
  have hmul : 2 * (m * (2 * (2 * m + 3 * d.length + 2) + 1)) ≤
      4 * m * (2 * m + 3 * d.length + 3) := by nlinarith
  dsimp only [added] at hadd; dsimp only [SimOTTables.fillMsgs]
  enc_len [length_encSimOTTables, encList_append]

private theorem growth_fillChoice (m : ℕ) (t : SimOTTables) :
    tlen (t.fillChoice m) ≤ tlen t + 10 * m * (m + 1) := by
  let added := ((List.range m).filter fun sid => (t.choice.lookup sid).isNone).map (·, false)
  have hlen : added.length ≤ m := by
    simpa [added] using
      List.length_filter_le (fun sid => (t.choice.lookup sid).isNone) (List.range m)
  have hadd : (encList (encProd encNat encBool) added).length ≤ m * (2 * (2 * m + 2) + 1) := by
    refine length_encList_le_mul _ hlen fun p hp => ?_
    simp only [added, List.mem_map, List.mem_filter, List.mem_range] at hp
    rcases hp with ⟨sid, ⟨hsid, -⟩, rfl⟩
    have hnat := length_encNat_le_of_lt_two_pow (hsid.trans Nat.lt_two_pow_self)
    enc_len [hnat, encBool_apply]
  have hmul : 2 * (m * (2 * (2 * m + 2) + 1)) ≤ 10 * m * (m + 1) := by nlinarith
  dsimp only [added] at hadd; dsimp only [SimOTTables.fillChoice]
  enc_len [length_encSimOTTables, encList_append]

/-! ### `deliver`, `subCorruptVerifier`, and `openTagLoopWord` bounds -/

private theorem length_recordDelivery (c κ sid : ℕ) (s : HComSimWordState) (δ : Bool)
    (main mask : List Bool) :
    slen (s.recordDelivery c κ sid δ main mask) ≤
      slen s + 32 * (encNat sid).length + 24 * c + 24 * κ + 8 * main.length + 4 * mask.length +
        64 := by
  have hq : (listRow c 0 main ++ listRow κ 0 mask).length = c + κ := by simp
  have ht : tlen {
      msgs := (sid, (listRow c 0 main ++ listRow κ 0 mask,
        listRow c 0 main ++ listRow κ 0 mask)) :: s.sub.msgs
      choice := s.sub.choice
      deliv := sid :: s.sub.deliv
      abort := s.sub.abort } ≤
      tlen s.sub + 12 * (encNat sid).length + 12 * c + 12 * κ + 16 := by
    enc_len [length_encSimOTTables, encList_cons, hq]
  rw [length_encHComSimWordState, length_encHComSimWordState]
  dsimp only [HComSimWordState.recordDelivery]
  enc_len [encList_cons, ht, encDelQWord_apply, encDelQWordFields, encBool_apply]

private theorem growth_deliver {c κ sid : ℕ} (hsid : sid < 4 * κ) (s : HComSimWordState)
    (δ : Bool) {s' : HComSimWordState}
    (hs' : s' ∈ (ProbComp.eval (s.deliver c κ sid δ)).support) :
    slen s' ≤ slen s + 168 * κ + 32 * c + 64 := by
  dsimp only [HComSimWordState.deliver] at hs'
  supp_cases hs' with ⟨main, hmain, mask, hmask, rfl⟩
  have hml := length_mem_sampleGF2Affine hmain
  have hkl : mask.length = κ := by
    dsimp only [HComSimWordState.deliverMask] at hmask
    cases hs : s.setupResp with
    | some v => rw [hs] at hmask; supp_cases hmask; simp [maskColumn]
    | none => rw [hs] at hmask; exact length_of_mem_support_uniformList (eval_uniformBits κ ▸ hmask)
  have hnat : (encNat sid).length ≤ 4 * κ :=
    length_encNat_le_of_lt_two_pow (hsid.trans Nat.lt_two_pow_self)
  exact (length_recordDelivery c κ sid s δ (main.getD []) mask).trans (by omega)

private theorem growth_subCorruptVerifier (c κ sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimWordState)
    {y : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimWordState}
    (hy : y ∈ (ProbComp.eval (s.subCorruptVerifier c κ sid rq)).support) :
    (hComRealNetPort.reply (.inr (.inr y.1))).length ≤ slen s + 24 ∧
      slen y.2 ≤ slen s + 16 * (hComRealNetPort.query (.inr (.sub sid rq))).length +
        168 * κ + 32 * c + 64 := by
  have hsub := length_subQuery_le_real sid rq
  have hs_sub : 2 * tlen s.sub ≤ slen s := by rw [length_encHComSimWordState]; omega
  cases rq with
  | inl ix =>
    rcases ix with ⟨i, x⟩
    by_cases hi : i = 1 <;> simp only [HComSimWordState.subCorruptVerifier, hi, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy <;> subst hy
    · have hi' := growth_stepInput (c + κ) sid 1 x s.sub
      have hrep := length_real_reply_sub (.inl (s.sub.stepInput (c + κ) sid 1 x).1)
      have hpi := length_fotIdealReply_inl (s.sub.stepInput (c + κ) sid 1 x).1
      rw [length_encHComSimWordState, length_encHComSimWordState]
      dsimp only at *
      omega
    · have hrep := length_real_reply_sub (.inl none)
      have hpi := length_fotIdealReply_inl none
      rw [length_fotFixedLenPartyPort_reply] at hpi
      dsimp only at *
      omega
  | inr bq =>
    cases bq with
    | query =>
      supp_cases hy [HComSimWordState.subCorruptVerifier]
      have hrep := length_real_reply_sub (.inr (.status (s.sub.toSub (c + κ) sid).ot.status))
      have hpi := length_fotIdealReply_inr (.status (s.sub.toSub (c + κ) sid).ot.status)
      dsimp only
      omega
    | abort =>
      supp_cases hy [HComSimWordState.subCorruptVerifier]
      have hb := growth_stepBackdoor (c + κ) sid .abort s.sub
      have hrep := length_real_reply_sub (.inr (s.sub.stepBackdoor (c + κ) sid .abort).1)
      have hpi := length_fotIdealReply_inr (s.sub.stepBackdoor (c + κ) sid .abort).1
      rw [length_encHComSimWordState, length_encHComSimWordState]
      dsimp only at *
      omega
    | deliver =>
      have hrep := length_real_reply_sub (.inr .ack)
      have hpi := length_fotIdealReply_inr .ack
      dsimp only [HComSimWordState.subCorruptVerifier] at hy
      split_ifs at hy with hcond
      · have hsid : sid < 4 * κ := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          exact hcond.1.1.1
        cases hl : s.sub.choice.lookup sid with
        | none => rw [hl] at hy; supp_cases hy; dsimp only; omega
        | some δ =>
          rw [hl] at hy; supp_cases hy with ⟨s', hs', rfl⟩
          have hd := growth_deliver hsid s δ hs'
          dsimp only
          omega
      · supp_cases hy; dsimp only; omega

private theorem growth_openTagStep {m k B : ℕ} {a : List Bool} {v bit : Bool}
    {eqs : List (ℕ × OpenEqWord)} (hk : (encNat k).length ≤ m)
    (hih : (encList (encProd encNat encOpenEqWord) eqs).length ≤
      B + k * (4 * m + 4 * a.length + 17)) :
    (encList (encProd encNat encOpenEqWord)
      ((k, { vec := a, idealVal := v, tagBit := bit }) :: eqs)).length ≤
      B + (k + 1) * (4 * m + 4 * a.length + 17) := by
  rw [Nat.succ_mul]
  enc_len [encList_cons, encOpenEqWord_apply, encOpenEqWordFields, hk, encBool_apply, hih]

private theorem growth_openTagLoopWord (c m : ℕ) (ids : List ℕ) (a : List Bool) (v : Bool)
    (sentD : List (ℕ × Bool)) (delQ : List (ℕ × DelQWord)) (openEqs : List (ℕ × OpenEqWord)) :
    ∀ k ≤ m, ∀ {res},
      res ∈ (ProbComp.eval (openTagLoopWord c ids a v sentD delQ openEqs k)).support →
        (encList (encProd encNat encOpenEqWord) res.2).length ≤
          (encList (encProd encNat encOpenEqWord) openEqs).length +
            k * (4 * m + 4 * a.length + 17) := by
  intro k hk res hres
  induction k generalizing res with
  | zero => rw [openTagLoopWord] at hres; supp_cases hres; simp
  | succ k ih =>
    dsimp only [openTagLoopWord] at hres
    supp_cases hres with ⟨⟨bits, eqs⟩, hprev, hstep⟩
    have hih := ih (Nat.le_of_succ_le hk) hprev; dsimp only at hih
    have hk_nat := length_encNat_le_of_lt_two_pow ((Nat.lt_of_succ_le hk).trans Nat.lt_two_pow_self)
    cases hl : delQ.lookup k with
    | some q => rw [hl] at hstep; supp_cases hstep; dsimp only; rw [Nat.succ_mul]; omega
    | none =>
      rw [hl] at hstep; dsimp only at hstep
      split_ifs at hstep <;> supp_cases hstep <;> exact growth_openTagStep hk_nat hih

/-! ### Per-handler state-growth and reply-length bounds for `netHandle` -/

private theorem growth_startCommitter (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState)
    {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support
      (pure (s.netStartCommitterSetup c κ C) : ProbOracleComp HComIdealNetSpec _)) :
    (hComNetPort.reply y.1).length ≤ 6 ∧
      slen y.2 ≤ slen s + 32 * κ * (11 * κ + 3 * c + 3) := by
  supp_cases hy
  have hAck := length_hComNetPort_ack
  dsimp only [HComSimWordState.netStartCommitterSetup]
  split_ifs
  · exact ⟨hAck, Nat.le_add_right _ _⟩
  · have hm := growth_fillMsgs (4 * κ) (List.replicate (c + κ) false) s.sub
    rw [List.length_replicate] at hm
    have hmul : 2 * (4 * (4 * κ) * (2 * (4 * κ) + 3 * (c + κ) + 3)) =
        32 * κ * (11 * κ + 3 * c + 3) := by ring
    refine ⟨hAck, ?_⟩
    rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only; omega

private theorem growth_startVerifier (κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState)
    {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support
      (pure (s.netStartVerifierSetup κ C) : ProbOracleComp HComIdealNetSpec _)) :
    (hComNetPort.reply y.1).length ≤ 6 ∧ slen y.2 ≤ slen s + 80 * κ * (4 * κ + 1) := by
  supp_cases hy
  have hAck := length_hComNetPort_ack
  dsimp only [HComSimWordState.netStartVerifierSetup]
  split_ifs
  · exact ⟨hAck, Nat.le_add_right _ _⟩
  · have hc := growth_fillChoice (4 * κ) s.sub
    have hmul : 2 * (10 * (4 * κ) * (4 * κ + 1)) = 80 * κ * (4 * κ + 1) := by ring
    refine ⟨hAck, ?_⟩
    rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only; omega

private theorem length_extractedU_le (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    (encOption encBits (if (0 : Fin 2) ∈ C then
      strictMajorityWord ((List.range (4 * κ)).map (s.sub.mainDiff c (c + κ)))
    else none)).length ≤ c + 1 := by
  split_ifs
  · cases hm : strictMajorityWord ((List.range (4 * κ)).map (s.sub.mainDiff c (c + κ))) with
    | none => simp [encOption]
    | some u =>
      have hum := List.mem_of_find?_eq_some hm
      rw [List.mem_map] at hum
      rcases hum with ⟨j, -, rfl⟩
      have hul : (s.sub.mainDiff c (c + κ) j).length = c := by simp [SimOTTables.mainDiff]
      enc_len [encOption_some, hul]
  · simp [encOption]

private theorem growth_sendChallenge (c κ : ℕ) (C : Finset (Fin 2))
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netSendSetupChallenge c κ C)) :
    (hComNetPort.reply y.1).length ≤ slen s + (2 * κ * (2 * c + 1) + 6) ∧
      slen y.2 ≤ slen s + (4 * κ * (2 * c + 1) + 2 * c + 6) := by
  have hnone := length_hComNetPort_challenge_none
  dsimp only [HComSimWordState.netSendSetupChallenge] at hy
  rcases mem_support_ite_pure hy with rfl | hy₁
  · dsimp only
    exact ⟨by omega, by omega⟩
  cases hc : s.chalEs with
  | some es =>
    rw [hc] at hy₁
    supp_cases hy₁
    dsimp only
    have hch := length_hComNetPort_challenge_some es
    have hse : (encList encBits es).length ≤ slen s := by
      rw [length_encHComSimWordState, hc]; enc_len [encOption_some]
    exact ⟨by omega, by omega⟩
  | none =>
    rw [hc] at hy₁
    rcases mem_support_ite_pure hy₁ with rfl | hy₂
    · dsimp only
      exact ⟨by omega, by omega⟩
    cases hpoll : pollFixedLenSubState (s.sub.toSub (c + κ)) (4 * κ) with
    | aborted =>
      simp only [hpoll] at hy₂
      supp_cases hy₂
      rw [length_encHComSimWordState, length_encHComSimWordState, hc]
      dsimp only
      omega
    | pending =>
      simp only [hpoll] at hy₂
      supp_cases hy₂
      dsimp only
      exact ⟨by omega, by omega⟩
    | ready qs =>
      simp only [hpoll] at hy₂
      supp_cases hy₂
      rename_i es hes
      have hes_b := length_encList_of_mem_replicate_uniformBits (mem_eval_of_sample hes)
      have hext := length_extractedU_le c κ C s
      have hch := length_hComNetPort_challenge_some es
      have hκc : κ * (2 * c + 1) ≤ 2 * κ * (2 * c + 1) ∧
          2 * (κ * (2 * c + 1)) ≤ 4 * κ * (2 * c + 1) := ⟨by nlinarith, by nlinarith⟩
      refine ⟨by dsimp only; omega, ?_⟩
      rw [length_encHComSimWordState, length_encHComSimWordState, hc]
      dsimp only
      enc_len [encOption_none, encOption_some, hext, hes_b, hκc.2]

private theorem growth_sendSetupResp (c κ : ℕ) (C : Finset (Fin 2))
    (es : List (List Bool)) (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netSendSetupResponse c κ C es)) :
    (hComNetPort.reply y.1).length ≤ slen s + (8 * κ * (κ + 1) + 8) ∧
      slen y.2 ≤ slen s + 4 * (hComNetPort.query (.sendSetupResponse es)).length +
        (16 * κ * (κ + 1) + 8) := by
  have hnone := length_hComNetPort_setupResp_none
  dsimp only [HComSimWordState.netSendSetupResponse] at hy
  rcases mem_support_ite_pure hy with rfl | hy₁
  · dsimp only
    exact ⟨by omega, by omega⟩
  cases hs : s.setupResp with
  | some p =>
    rcases p with ⟨es', ys, tags⟩
    rw [hs] at hy₁
    supp_cases hy₁
    dsimp only
    have hr := length_hComNetPort_setupResp_some ⟨ys, tags⟩
    have hsp : (encSetupResp ⟨ys, tags⟩).length ≤ slen s := by
      rw [length_encHComSimWordState, hs]; enc_len [encOption_some, encSetupResp_apply]
    exact ⟨by omega, by omega⟩
  | none =>
    rw [hs] at hy₁
    rcases mem_support_ite hy₁ with ⟨-, hy₂⟩ | ⟨-, hy₂⟩ <;> supp_cases hy₂ <;> dsimp only
    · rename_i ys hys cols _
      have hyl := length_of_mem_support_uniformList (eval_uniformBits κ ▸ mem_eval_of_sample hys)
      set tags := (List.range κ).map fun t =>
        (List.range (4 * κ)).map fun j => ((cols.lookup j).getD []).getD t false
      have htl : (encList encBits tags).length ≤ κ * (2 * (4 * κ) + 1) :=
        length_encList_le_mul encBits (by simp [tags]) fun row hr => by
          simp only [tags, List.mem_map, List.mem_range] at hr
          rcases hr with ⟨t, -, rfl⟩
          simp
      have hmul : 2 * κ + κ * (2 * (4 * κ) + 1) + 1 ≤ 8 * κ * (κ + 1) + 2 ∧
          4 * κ + 2 * (κ * (2 * (4 * κ) + 1)) + 6 ≤ 16 * κ * (κ + 1) + 8 :=
        ⟨by nlinarith, by nlinarith⟩
      have hsp : (encSetupResp ⟨ys, tags⟩).length ≤ 8 * κ * (κ + 1) + 2 := by
        rw [encSetupResp_apply]; enc_len [hyl, htl, hmul.1]
      have hr := length_hComNetPort_setupResp_some ⟨ys, tags⟩
      have hq := length_sendSetupResp_le_hComNetPort es
      refine ⟨by omega, ?_⟩
      rw [length_encHComSimWordState, length_encHComSimWordState, hs]
      dsimp only
      enc_len [encOption_none, encOption_some, hyl, htl, hq, hmul.2]
    · exact ⟨by omega, by omega⟩

private theorem growth_verifySetup (c κ : ℕ) (C : Finset (Fin 2)) (resp : SetupResp)
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netVerifySetup c κ C resp)) :
    (hComNetPort.reply y.1).length ≤ 6 ∧ slen y.2 ≤ slen s + (16 * κ + 4) := by
  have hAck := length_hComNetPort_ack
  dsimp only [HComSimWordState.netVerifySetup] at hy
  rcases mem_support_ite_pure hy with rfl | hy₁
  · exact ⟨hAck, by dsimp only; omega⟩
  cases hc : s.chalEs with
  | none => rw [hc] at hy₁; supp_cases hy₁; exact ⟨hAck, by dsimp only; omega⟩
  | some es =>
    rw [hc] at hy₁
    rcases mem_support_ite hy₁ with ⟨-, hy₂⟩ | ⟨-, hy₂⟩
    · supp_cases hy₂ <;> refine ⟨hAck, by
        simp [length_encHComSimWordState, hc, HComSimWordState.setupSampleMask]; omega⟩
    · rcases mem_support_ite hy₂ with ⟨-, hy₃⟩ | ⟨-, hy₃⟩ <;> supp_cases hy₃ <;> refine ⟨hAck, by
        try rw [length_encHComSimWordState, length_encHComSimWordState, hc]
        dsimp only; omega⟩

private theorem growth_sendCommit (C : Finset (Fin 2)) (id : ℕ)
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netSendCommit C id)) :
    (hComNetPort.reply y.1).length ≤ 6 ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query (.sendCommit id)).length + 10 := by
  have hcb := length_hComNetPort_commitBit
  dsimp only [HComSimWordState.netSendCommit] at hy
  rcases mem_support_ite_pure hy with rfl | hy₁
  · dsimp only; exact ⟨hcb _, by omega⟩
  cases hs : s.sentD.lookup id with
  | some d => rw [hs] at hy₁; supp_cases hy₁; dsimp only; exact ⟨hcb _, by omega⟩
  | none =>
    rw [hs] at hy₁
    rcases mem_support_ite_pure hy₁ with rfl | hy₂
    · dsimp only; exact ⟨hcb _, by omega⟩
    supp_cases hy₂
    rename_i r _ hmatch
    rcases r with _ | (_ | (_ | _ | _)) <;> supp_cases hmatch <;> dsimp only
    all_goals try exact ⟨hcb _, by omega⟩
    have hq := length_sendCommit_le_hComNetPort id
    refine ⟨hcb _, ?_⟩
    rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only
    enc_len [encList_cons, encBool_apply, hq]

private theorem growth_recvCommit (c : ℕ) (C : Finset (Fin 2)) (id : ℕ) (d : Bool)
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netRecvCommit c C id d)) :
    (hComNetPort.reply y.1).length ≤ 6 ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query (.recvCommit id d)).length + 10 := by
  have hAck := length_hComNetPort_ack
  have hq := length_recvCommit_le_hComNetPort id d
  dsimp only [HComSimWordState.netRecvCommit] at hy
  rcases mem_support_ite_pure hy with rfl | hy₁
  · dsimp only; exact ⟨hAck, by omega⟩
  rcases mem_support_ite hy₁ with ⟨-, hy₂⟩ | ⟨-, hy₂⟩
  · supp_cases hy₂; refine ⟨hAck, ?_⟩
    rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only
    enc_len [encList_cons, encBool_apply, hq]
  · rcases mem_support_ite hy₂ with ⟨-, hy₃⟩ | ⟨-, hy₃⟩ <;> supp_cases hy₃ <;> dsimp only
    · refine ⟨hAck, ?_⟩
      rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only
      enc_len [encList_cons, encBool_apply, hq]
    · exact ⟨hAck, by omega⟩

private theorem growth_sendOpen (c κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ)
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netSendOpen c κ C ids)) :
    (hComNetPort.reply y.1).length ≤ slen s + (4 * κ + 8) ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query (.sendOpen ids)).length +
        (8 * κ * (16 * κ + 4 * c + 19) + 18) := by
  have hnone := length_hComNetPort_openMsg_none
  dsimp only [HComSimWordState.netSendOpen] at hy
  rcases mem_support_ite_pure hy with rfl | hy₁
  · dsimp only; exact ⟨by omega, by omega⟩
  cases hs : s.sentOpen.lookup ids with
  | some msg =>
    rcases msg with ⟨v, tag⟩; rw [hs] at hy₁; supp_cases hy₁; dsimp only
    have hr := length_hComNetPort_openMsg_some v tag
    have hst : tag.length ≤ slen s := by
      have hlu := length_enc_of_lookup_eq_some (encList encNat) (encProd encBool encBits) hs
      have hsl := length_encHComSimWordState s
      have hp : tag.length ≤ (encProd encBool encBits (v, tag)).length := by enc_len
      omega
    exact ⟨by omega, by omega⟩
  | none =>
    rw [hs] at hy₁
    rcases mem_support_ite_pure hy₁ with rfl | hy₂
    · dsimp only; exact ⟨by omega, by omega⟩
    supp_cases hy₂
    rename_i r _ hmatch
    rcases r with _ | (_ | (_ | ⟨_, v⟩ | _)) <;> supp_cases hmatch <;> dsimp only
    all_goals try exact ⟨by omega, by omega⟩
    rename_i res hloop
    have hl := growth_openTagLoopWord c (4 * κ) ids (linVecWord c ids) v s.sentD s.delQ s.openEqs
      (4 * κ) le_rfl (mem_eval_of_sample hloop)
    have hlin : (linVecWord c ids).length = c := by simp [linVecWord]
    rw [hlin] at hl
    set tag := (List.range (4 * κ)).map fun j => (res.1.lookup j).getD false
    have htag : tag.length = 4 * κ := by simp [tag]
    have hq := length_sendOpen_le_hComNetPort ids
    have hr := length_hComNetPort_openMsg_some v tag
    have hmul : 4 * (4 * κ) + 2 * (4 * κ * (4 * (4 * κ) + 4 * c + 17)) + 18 ≤
        8 * κ * (16 * κ + 4 * c + 19) + 18 := by nlinarith
    refine ⟨by omega, ?_⟩
    rw [length_encHComSimWordState, length_encHComSimWordState]
    dsimp only
    enc_len [encList_cons, encBool_apply, htag, hq, hl, hmul]

private theorem growth_settleOpen (κ : ℕ) (ids : List ℕ) (y0 : Bool) (tag delta : List Bool)
    (s' : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s'.settleOpen κ ids y0 tag delta)) :
    (hComNetPort.reply y.1).length ≤ 6 ∧
      slen y.2 ≤ slen s' + 8 * (hComNetPort.query (.recvOpen ids y0 tag)).length + 10 := by
  have hAck := length_hComNetPort_ack
  have hq := length_recvOpen_le_hComNetPort ids y0 tag
  dsimp only [HComSimWordState.settleOpen] at hy
  rcases mem_support_ite hy with ⟨-, hy₁⟩ | ⟨-, hy₁⟩ <;> supp_cases hy₁ <;> dsimp only
  · exact ⟨hAck, slen_with_recvOpen s' ids y0 (.recvOpen ids y0 tag) hq⟩
  · refine ⟨hAck, ?_⟩
    rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only; omega

private theorem growth_recvOpen (c κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ) (y0 : Bool)
    (tag : List Bool) (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netRecvOpen c κ C ids y0 tag)) :
    (hComNetPort.reply y.1).length ≤ 6 ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query (.recvOpen ids y0 tag)).length +
        (16 * κ + 10) := by
  have hAck := length_hComNetPort_ack
  have hq := length_recvOpen_le_hComNetPort ids y0 tag
  dsimp only [HComSimWordState.netRecvOpen] at hy
  rcases mem_support_ite_pure hy with rfl | hy₁
  · dsimp only; exact ⟨hAck, by omega⟩
  rcases mem_support_ite hy₁ with ⟨-, hy₂⟩ | ⟨-, hy₂⟩
  · rcases mem_support_ite hy₂ with ⟨-, hy₃⟩ | ⟨-, hy₃⟩
    · exact (growth_settleOpen κ ids y0 tag _ s hy₃).imp_right (·.trans (by omega))
    · supp_cases hy₃
      rename_i w _ hset
      set deltaVals' := (List.range (4 * κ)).map fun j =>
        if s.deltaKnown.getD j false then s.deltaVals.getD j false else w.getD j false
      have hst := growth_settleOpen κ ids y0 tag _ _ hset
      have hs' :
          slen { s with deltaKnown := List.replicate (4 * κ) true, deltaVals := deltaVals' } ≤
            slen s + 16 * κ := by
        rw [length_encHComSimWordState, length_encHComSimWordState]
        simp only [deltaVals', List.length_replicate, List.length_map, List.length_range]; omega
      exact ⟨hst.1, hst.2.trans (by omega)⟩
  · rcases mem_support_ite hy₂ with ⟨-, hy₃⟩ | ⟨-, hy₃⟩ <;> supp_cases hy₃ <;> dsimp only
    · exact ⟨hAck, (slen_with_recvOpen s ids y0 (.recvOpen ids y0 tag) hq).trans (by omega)⟩
    · exact ⟨hAck, by omega⟩

/-! ### Uniform activation bound, `PPTCertificate`, and `Adversary.IsPPT` closure -/

private theorem toNet {c κ R B₂ G : ℕ} {nq : HComNetQ}
    {y : HComNetR × HComSimWordState} {s : HComSimWordState}
    (h : (hComNetPort.reply y.1).length ≤ R ∧ slen y.2 ≤ B₂ + G)
    (hR : R ≤ slen s + 8 * κ * (κ + c + 2) + 8)
    (hB : B₂ ≤ slen s + 8 * (hComNetPort.query nq).length)
    (hG : G ≤ 360 * (κ + 1) * (c + κ + 1) + 16) :
    (hComNetPort.reply y.1).length ≤ slen s + 8 * κ * (κ + c + 2) + 8 ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query nq).length +
        360 * (κ + 1) * (c + κ + 1) + 16 :=
  ⟨h.1.trans hR, h.2.trans (by have := Nat.add_le_add hB hG; omega)⟩

private theorem netHandle_bounds (c κ S ql : ℕ) :
    (6 ≤ S + 8 * κ * (κ + c + 2) + 8 ∧
      S + (2 * κ * (2 * c + 1) + 6) ≤ S + 8 * κ * (κ + c + 2) + 8 ∧
      S + (8 * κ * (κ + 1) + 8) ≤ S + 8 * κ * (κ + c + 2) + 8 ∧
      S + (4 * κ + 8) ≤ S + 8 * κ * (κ + c + 2) + 8) ∧
    (S ≤ S + 8 * ql ∧ S + 4 * ql ≤ S + 8 * ql ∧ S + 8 * ql ≤ S + 8 * ql) ∧
    (32 * κ * (11 * κ + 3 * c + 3) ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      80 * κ * (4 * κ + 1) ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      4 * κ * (2 * c + 1) + 2 * c + 6 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      16 * κ * (κ + 1) + 8 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      16 * κ + 4 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      10 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      8 * κ * (16 * κ + 4 * c + 19) + 18 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      16 * κ + 10 ≤ 360 * (κ + 1) * (c + κ + 1) + 16) :=
  ⟨⟨by omega, by nlinarith, by nlinarith, by nlinarith⟩, ⟨by omega, by omega, le_rfl⟩,
    ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by omega,
      by nlinarith, by nlinarith⟩⟩

private theorem growth_netSetup (c κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netHandle c κ C nq))
    (hsetup : nq = .startCommitterSetup ∨ nq = .startVerifierSetup ∨
      nq = .sendSetupChallenge ∨ (∃ es, nq = .sendSetupResponse es) ∨
      (∃ resp, nq = .verifySetup resp)) :
    (hComNetPort.reply y.1).length ≤ slen s + 8 * κ * (κ + c + 2) + 8 ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query nq).length +
        360 * (κ + 1) * (c + κ + 1) + 16 := by
  obtain ⟨⟨hr0, hr1, hr2, _⟩, ⟨hb0, hb4, _⟩, ⟨hg1, hg2, hg3, hg4, hg5, _⟩⟩ :=
    netHandle_bounds c κ (slen s) (hComNetPort.query nq).length
  dsimp only [HComSimWordState.netHandle] at hy
  rcases hsetup with rfl | rfl | rfl | ⟨es, rfl⟩ | ⟨resp, rfl⟩
  · exact toNet (growth_startCommitter c κ C s hy) hr0 hb0 hg1
  · exact toNet (growth_startVerifier κ C s hy) hr0 hb0 hg2
  · exact toNet (growth_sendChallenge c κ C s hy) hr1 hb0 hg3
  · exact toNet (growth_sendSetupResp c κ C es s hy) hr2 hb4 hg4
  · exact toNet (growth_verifySetup c κ C resp s hy) hr0 hb0 hg5

private theorem growth_netCommitOpen (c κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netHandle c κ C nq))
    (hco : (∃ id, nq = .sendCommit id) ∨ (∃ id d, nq = .recvCommit id d) ∨
      (∃ ids, nq = .sendOpen ids) ∨ (∃ ids y0 tag, nq = .recvOpen ids y0 tag)) :
    (hComNetPort.reply y.1).length ≤ slen s + 8 * κ * (κ + c + 2) + 8 ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query nq).length +
        360 * (κ + 1) * (c + κ + 1) + 16 := by
  obtain ⟨⟨hr0, _, _, hr3⟩, ⟨_, _, hb8⟩, ⟨_, _, _, _, _, hg6, hg7, hg8⟩⟩ :=
    netHandle_bounds c κ (slen s) (hComNetPort.query nq).length
  dsimp only [HComSimWordState.netHandle] at hy
  rcases hco with ⟨id, rfl⟩ | ⟨id, d, rfl⟩ | ⟨ids, rfl⟩ | ⟨ids, y0, tag, rfl⟩
  · exact toNet (growth_sendCommit C id s hy) hr0 hb8 hg6
  · exact toNet (growth_recvCommit c C id d s hy) hr0 hb8 hg6
  · exact toNet (growth_sendOpen c κ C ids s hy) hr3 hb8 hg7
  · exact toNet (growth_recvOpen c κ C ids y0 tag s hy) hr0 hb8 hg8

private theorem growth_netHandle (c κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimWordState) {y : HComNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (s.netHandle c κ C nq)) :
    (hComNetPort.reply y.1).length ≤ slen s + 8 * κ * (κ + c + 2) + 8 ∧
      slen y.2 ≤ slen s + 8 * (hComNetPort.query nq).length +
        360 * (κ + 1) * (c + κ + 1) + 16 := by
  cases nq with
  | startCommitterSetup => exact growth_netSetup c κ C _ s hy (.inl rfl)
  | startVerifierSetup => exact growth_netSetup c κ C _ s hy (.inr (.inl rfl))
  | sendSetupChallenge => exact growth_netSetup c κ C _ s hy (.inr (.inr (.inl rfl)))
  | sendSetupResponse es => exact growth_netSetup c κ C _ s hy (.inr (.inr (.inr (.inl ⟨es, rfl⟩))))
  | verifySetup resp => exact growth_netSetup c κ C _ s hy (.inr (.inr (.inr (.inr ⟨resp, rfl⟩))))
  | sendCommit id => exact growth_netCommitOpen c κ C _ s hy (.inl ⟨id, rfl⟩)
  | recvCommit id d => exact growth_netCommitOpen c κ C _ s hy (.inr (.inl ⟨id, d, rfl⟩))
  | sendOpen ids => exact growth_netCommitOpen c κ C _ s hy (.inr (.inr (.inl ⟨ids, rfl⟩)))
  | recvOpen ids y0 tag =>
    exact growth_netCommitOpen c κ C _ s hy (.inr (.inr (.inr ⟨ids, y0, tag, rfl⟩)))

private theorem growth_hComSim0Word_handle (cap : ℕ → ℕ) (p : PPTParam 2)
    (q : RoutedNetQ 2 HComInput HComCompNetQ) (s : HComSimWordState)
    {y : RoutedNetR HComOutput HComCompNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hComIdealNetPort)
      p.replyBound ((hComSim0Word cap p.secParam p.corrupted).handle q s))) :
    (hComRealNetPort.reply y.1).length ≤ slen s +
        (368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128) *
          ((hComRealNetPort.query q).length + 1) ∧
      slen y.2 ≤ slen s + 16 * (hComRealNetPort.query q).length +
        368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128 := by
  have hrepB : 8 * p.secParam * (p.secParam + cap p.secParam + 2) + 10 ≤
      368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128 ∧
      24 ≤ 368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128 := by
    refine ⟨?_, ?_⟩ <;> nlinarith
  have hstB : 168 * p.secParam + 32 * cap p.secParam + 64 ≤
      368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128 ∧
      64 * (cap p.secParam + p.secParam) + 40 ≤
        368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128 ∧
      360 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 16 ≤
        368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hqpos : 1 ≤ (hComRealNetPort.query q).length + 1 := Nat.succ_pos _
  have hmul_pos := hrepB.1.trans (Nat.le_mul_of_pos_right _ hqpos)
  have h24_mul := hrepB.2.trans (Nat.le_mul_of_pos_right _ hqpos)
  replace hy := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rcases q with _ | nq | ⟨sid, rq⟩
  · have hinl : (hComRealNetPort.reply (.inl none)).length ≤ 16 := by decide
    dsimp only [hComSim0Word] at hy; supp_cases hy; dsimp only; omega
  · dsimp only [hComSim0Word] at hy
    obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have hnet := growth_netHandle (cap p.secParam) p.secParam p.corrupted nq s hu
    have hrep := length_real_reply_outer u.1
    have hq := length_netQuery_le_real nq
    dsimp only; omega
  · dsimp only [hComSim0Word] at hy
    rcases mem_support_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      have hsv := growth_subCorruptVerifier (cap p.secParam) p.secParam sid rq s
        (mem_eval_of_sample hu)
      dsimp only; omega
    · supp_cases hy; dsimp only
      have hgr := growth_stepRouted p.corrupted (cap p.secParam + p.secParam) sid rq s.sub
      have hrep := length_real_reply_sub
        (s.sub.stepRouted p.corrupted (cap p.secParam + p.secParam) sid rq).1
      have hsub := length_subQuery_le_real sid rq
      have hs_sub : 2 * tlen s.sub ≤ slen s := by rw [length_encHComSimWordState]; omega
      have hsl : slen { s with
          sub := (s.sub.stepRouted p.corrupted (cap p.secParam + p.secParam) sid rq).2 } ≤
          slen s + 16 * (hComRealNetPort.query (.inr (.sub sid rq))).length +
            64 * (cap p.secParam + p.secParam) + 40 := by
        rw [length_encHComSimWordState, length_encHComSimWordState]; dsimp only; omega
      omega

private noncomputable def hComSimGrowth (cap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  16 * (hComRealNetPort.query (hComRealNetPort.queryDecoder.decode w)).length +
    368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128

private theorem polyBounded_hComSimGrowth {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => hComSimGrowth cap pair.1 pair.2) := by
  have hqDec := hComRealNetPort.queryDecoder.computableInPolyTime
  have hq : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool =>
        hComRealNetPort.query (hComRealNetPort.queryDecoder.decode pair.2))
      (encProd (encPPTParam 2) encBits) encBits := by
    realize_ppt
  have hκ : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt
  obtain ⟨gq, hgq_poly, hgq⟩ := hq.polyBounded_length
  obtain ⟨gκ, hgκ_poly, hgκ⟩ := hκ.polyBounded_length
  obtain ⟨gc, hgc_poly, hgc⟩ := (hcap.comp hκ).polyBounded_length
  let boundFn : PPTParam 2 × List Bool → ℕ := fun pair =>
    let n := (encProd (encPPTParam 2) encBits pair).length
    16 * gq n + 368 * (gκ n + 1) * (gc n + gκ n + 1) + 128
  have hb_poly : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      boundFn := by
    dsimp only [boundFn]
    growth_poly [hgq_poly, hgκ_poly, hgc_poly]
  refine hb_poly.mono fun pair => ?_
  have h1 := hgq pair
  have h2 := hgκ pair
  have h3 := hgc pair
  dsimp only [Function.comp_apply] at h3
  simp only [encBits_apply, encUnary_apply, List.length_replicate] at h1 h2 h3
  have hmul : 368 * (pair.1.secParam + 1) * (cap pair.1.secParam + pair.1.secParam + 1) ≤
      368 * (gκ (encProd (encPPTParam 2) encBits pair).length + 1) *
        (gc (encProd (encPPTParam 2) encBits pair).length +
          gκ (encProd (encPPTParam 2) encBits pair).length + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ h2)) (by omega)
  set ql := (hComRealNetPort.query (hComRealNetPort.queryDecoder.decode pair.2)).length
  have h1' : ql ≤ gq ((encProd (encPPTParam 2) encBits) pair).length := h1
  dsimp only [hComSimGrowth, boundFn]
  change 16 * ql + 368 * (pair.1.secParam + 1) * (cap pair.1.secParam + pair.1.secParam + 1) + 128 ≤
    _
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h1') hmul) le_rfl

private theorem preserve_hComSim0WordCertificate (cap : ℕ → ℕ)
    (p : PPTParam 2) (request : (WordInterface.net hComRealNetPort).Channel × List Bool)
    (s : HComSimWordState) (result : List Bool × List Bool)
    (hr : result ∈ OracleComp.support (wordHandle (hComSim0Word cap)
      (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort)
      (fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder) p request
      ((WordCodec.ofDecoder hComSimWordStateDecoder).enc s))) :
    result.2.length ≤ ((WordCodec.ofDecoder hComSimWordStateDecoder).enc s).length +
      hComSimGrowth cap p request.2 := by
  dsimp only [wordHandle] at hr
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  have hdec : hComSimWordStateDecoder.decode (encHComSimWordState s) = s :=
    hComSimWordStateDecoder.decode_enc s
  have hq : (WordInterface.net hComRealNetPort).decodeQuery request.1 request.2 =
      hComRealNetPort.queryDecoder.decode request.2 := rfl
  rw [hdec, hq] at hy
  have hle :=
    (growth_hComSim0Word_handle cap p (hComRealNetPort.queryDecoder.decode request.2) s hy).2
  change slen y.2 ≤ slen s + hComSimGrowth cap p request.2
  dsimp only [hComSimGrowth]
  simp only [Nat.add_assoc] at hle ⊢
  exact hle

/-- Explicit uniform strict-PPT certificate for `hComSim0Word cap` over `hComIdealNetPort` and
`hComRealNetPort`, with additive encoded-state growth independent of `PPTParam.replyBound`. -/
noncomputable def hComSim0WordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PPTCertificate (hComSim0Word cap)
      (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort) where
  codec := fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder
  init := by
    refine (ComputableInPolyTime.const (encHComSimWordState {})).isPPTOn.congr fun _ => ?_
    change (ProbComp.eval (encHComSimWordState <$> pure {}) : PMF (List Bool)) = _
    rw [map_pure, ProbComp.eval_pure]
    rfl
  handle := isOraclePPTOn_hComSim0Word_wordHandle hcap
  normalize := WordCodec.computable_normalize_ofDecoder hComSimWordStateDecoder
  growth := hComSimGrowth cap
  growth_poly := polyBounded_hComSimGrowth hcap
  preserve := preserve_hComSim0WordCertificate cap

/-- Uniform strict-PPT theorem for `hComSim0Word cap` over `hComIdealNetPort` and
`hComRealNetPort`, for any capacity schedule `cap` computable in polynomial time from unary `κ` to
unary `cap κ`. -/
theorem hComSim0Word_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComSim0Word cap).IsPPT hComIdealNetPort hComRealNetPort :=
  ⟨hComSim0WordCertificate hcap⟩

/-- Uniform strict-PPT closure of the composed simulator `compSim (hComSim0Word cap) A` for
every `SteadyAdversaryAdmissible` adversary `A` targeting `hComRealNetPort`. -/
theorem isPPT_compSim_hComSim0Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : Adversary 2 AdvQ AdvR (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR))
    (hA : SteadyAdversaryAdmissible hComRealNetPort control A) :
    (compSim (hComSim0Word cap) A).IsPPT hComIdealNetPort control := by
  obtain ⟨certA, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  let K : PPTParam 2 → ℕ := fun p =>
    368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by
    have hκ : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
      realize_ppt
    have hck : ComputableInPolyTime (fun p : PPTParam 2 => cap p.secParam)
        (encPPTParam 2) encUnary :=
      hcap.comp hκ
    dsimp only [K]
    realize_ppt
  refine PPTCertificate.isPPT_comp_of_steady certA (hComSim0WordCertificate hcap) hsteady budget
    hbudget (fun p req s => by simpa [WordInterface.net] using hsends p req.2 s) K hK
    fun p q s y hy => ?_
  have hstep := growth_hComSim0Word_handle cap p q s hy
  have hs1 : (hComRealNetPort.reply y.1).length ≤
      slen s + K p * ((hComRealNetPort.query q).length + 1) := hstep.1
  have hs2 : slen y.2 ≤ slen s + (16 * (hComRealNetPort.query q).length + K p) := by
    have h2 := hstep.2
    rw [Nat.add_assoc, Nat.add_assoc] at h2
    exact h2
  refine ⟨hs1, hs2.trans ?_⟩
  have hK_ge : 16 ≤ K p := by dsimp only [K]; nlinarith
  have hmul : 16 * (hComRealNetPort.query q).length + K p ≤
      K p * ((hComRealNetPort.query q).length + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hK_ge) _
  exact Nat.add_le_add_left hmul _

/-! ### Inline instantiation witnesses -/

private example :
    (hComSim0Word fun κ => κ).IsPPT hComIdealNetPort hComRealNetPort :=
  hComSim0Word_isPPT ComputableInPolyTime.id'

private example :
    (compSim (hComSim0Word fun κ => κ)
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
        (RoutedNetR HComOutput HComCompNetR))).IsPPT hComIdealNetPort hComRealNetPort :=
  isPPT_compSim_hComSim0Word ComputableInPolyTime.id' hComRealNetPort _
    (steadyAdversaryAdmissible_dummy 2 hComRealNetPort)

private example (s : HComSimWordState) :
    hComSimWordStateDecoder.decode (encHComSimWordState s) = s :=
  hComSimWordStateDecoder.decode_enc s

end Cslib.Crypto.Protocols.UC

end
