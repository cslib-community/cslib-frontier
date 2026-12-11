/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Exact Simulation of `stringOTProtocol` When Both Parties Are Honest (`C = ∅`)

This module proves exact distributional equality (`advantage = 0`) between `stringOTProtocol len`
with `dummyAdversary` and `fotFixedLen len` with `stringOTSim len` when neither party is corrupted
(`0 ∉ C ∧ 1 ∉ C`). Because the systematic branch matrices `[I_l | H₀ | 0]` and `[0 | H₁ | I_l]`
are full row rank on `S = ∅` for every `(H₀, H₁)`, `deliverCipher` produces exact uniform
ciphertexts and exact uniform preimages on the corresponding fibers.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOT.eval_exec_bothHonest`: exact equality for `0 ∉ C ∧ 1 ∉ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOT

open Cslib.BitString
open Cslib.BitString.LinearHash
open Cslib.Probability

private structure InvBothHonest (l M : ℕ)
    (sS : StringOTSimState (2 * l + M)) (sF : FixedLenOTState) : Prop where
  msgLen_eq : sF.msgLen = l
  idealDel_eq : sF.ot.delivered = sS.idealDelivered
  idealAb_eq : sF.ot.aborted = sS.idealAborted
  not_both : ¬ (sS.idealDelivered = true ∧ sS.idealAborted = true)
  sub_empty : ∀ sid : ℕ, (sS.sub sid).senderMsgs = none ∧ (sS.sub sid).receiverChoice = none
  sub_ge_nd : ∀ sid : ℕ, 2 * l + M ≤ sid → (sS.sub sid).delivered = false
  sub_not_both : ∀ i : Fin (2 * l + M),
    ¬ ((sS.sub i.val).delivered = true ∧ (sS.sub i.val).aborted = true)
  sub_del_imp : ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true →
    sF.ot.senderMsgs.isSome = true ∧ sF.ot.receiverChoice.isSome = true
  cipher_imp : sS.sentCipher.isSome = true → sF.ot.senderMsgs.isSome = true
  recv_imp : ∀ c, sS.recvCipher = some c → sS.sentCipher = some c
  ab_iff : sS.idealAborted = true ↔
    sS.outerAborted = true ∨ ∃ i : Fin (2 * l + M), (sS.sub i.val).aborted = true
  del_iff : sS.idealDelivered = true ↔
    sS.outerAborted = false ∧ sS.allDelivered = true ∧ sS.recvCipher.isSome = true
  msgs_len : ∀ msgs, sF.ot.senderMsgs = some msgs → msgs.m₀.length = l ∧ msgs.m₁.length = l

private def realStateBothHonest {N : ℕ} (sS : StringOTSimState N) (sF : FixedLenOTState)
    (masks : Option (BitString N × BitString N)) : StringOTState × (ℕ → OTState Bool) :=
  ({ sender :=
       { msgs := sF.ot.senderMsgs
         masks := masks.map fun p => (List.ofFn p.1, List.ofFn p.2)
         sentCipher := sS.sentCipher }
     receiver :=
       { choice := sF.ot.receiverChoice
         recvCipher := sS.recvCipher
         aborted := sS.outerAborted } },
   fun sid =>
     if h : sid < N then
       { sS.sub sid with
         senderMsgs := masks.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
         receiverChoice := sF.ot.receiverChoice }
     else sS.sub sid)

private noncomputable def maskLawBothHonest (l M : ℕ) (msgs : OTMessages (List Bool))
    (sc : Option StringOTCipher) : PMF (BitString (2 * l + M) × BitString (2 * l + M)) :=
  match sc with
  | none =>
    (PMF.uniformOfFintype (BitString (2 * l + M))).bind fun r0 =>
      (PMF.uniformOfFintype (BitString (2 * l + M))).map fun r1 => (r0, r1)
  | some c =>
    (PMF.uniformOfFinset
      (fibSet (branchMat false l M (block (ofList (l * M) c.seed0))) ∅ 0
        (ofList l c.ct0 + ofList l msgs.m₀))
      (fibSet_nonempty (isSurjOn_branchMat_empty false l M _) 0 _)).bind fun r0 =>
    (PMF.uniformOfFinset
      (fibSet (branchMat true l M (block (ofList (l * M) c.seed1))) ∅ 0
        (ofList l c.ct1 + ofList l msgs.m₁))
      (fibSet_nonempty (isSurjOn_branchMat_empty true l M _) 0 _)).map fun r1 => (r0, r1)

private noncomputable def kernelBothHonest (l M : ℕ)
    (s : StringOTSimState (2 * l + M) × FixedLenOTState) :
    PMF (StringOTState × (ℕ → OTState Bool)) :=
  match s.2.ot.senderMsgs with
  | none => PMF.pure (realStateBothHonest s.1 s.2 none)
  | some msgs =>
    (maskLawBothHonest l M msgs s.1.sentCipher).map fun p => realStateBothHonest s.1 s.2 (some p)

private def StepBH (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) : Prop :=
  (kernelBothHonest (len κ) (stringOTHashInput len κ) (sS, sF)).bind
      (fun t => realStep len κ C q t) =
    (idealStep len κ C q (sS, sF)).bind
      (fun (r, s') => (kernelBothHonest (len κ) (stringOTHashInput len κ) s').map (r, ·)) ∧
  ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C q (sS, sF)).support →
    InvBothHonest (len κ) (stringOTHashInput len κ) sS' sF'

private theorem stepBH_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hnone : sF.ot.senderMsgs = none →
      realStep len κ C q (realStateBothHonest sS sF none) =
        PMF.pure (r, realStateBothHonest sS' sF' none))
    (hsome : ∀ msgs p, sF.ot.senderMsgs = some msgs →
      p ∈ (maskLawBothHonest (len κ) (stringOTHashInput len κ) msgs sS.sentCipher).support →
      realStep len κ C q (realStateBothHonest sS sF (some p)) =
        PMF.pure (r, realStateBothHonest sS' sF' (some p)))
    (hI' : InvBothHonest (len κ) (stringOTHashInput len κ) sS' sF')
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hsc : sS'.sentCipher = sS.sentCipher := by rfl) :
    StepBH len κ C q sS sF := by
  refine ⟨?_, fun r' sS'' sF'' hy => ?_⟩
  · rw [hideal, PMF.pure_bind]
    unfold kernelBothHonest
    dsimp only
    rw [hsm, hsc]
    cases h : sF.ot.senderMsgs with
    | none =>
      rw [PMF.pure_bind, PMF.pure_map]
      exact hnone h
    | some msgs =>
      rw [PMF.bind_map, PMF.map_comp]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => hsome msgs p h hp
  · rw [hideal, PMF.mem_support_pure_iff] at hy
    rcases Prod.mk.inj hy with ⟨_, hs⟩
    rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
    exact hI'

private theorem stepBH_pure_all {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ om, realStep len κ C q (realStateBothHonest sS sF om) =
      PMF.pure (r, realStateBothHonest sS' sF' om))
    (hI' : InvBothHonest (len κ) (stringOTHashInput len κ) sS' sF')
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hsc : sS'.sentCipher = sS.sentCipher := by rfl) :
    StepBH len κ C q sS sF :=
  stepBH_pure r sS' sF' hideal (fun _ => hreal none) (fun _ p _ _ => hreal (some p)) hI' hsm hsc

private theorem mem_support_maskLawBothHonest_some {l M : ℕ} {msgs : OTMessages (List Bool)}
    {c : StringOTCipher} {p : BitString (2 * l + M) × BitString (2 * l + M)}
    (hp : p ∈ (maskLawBothHonest l M msgs (some c)).support) :
    LinearHash.hash (branchMat false l M (block (ofList (l * M) c.seed0))) p.1 =
      ofList l c.ct0 + ofList l msgs.m₀ ∧
    LinearHash.hash (branchMat true l M (block (ofList (l * M) c.seed1))) p.2 =
      ofList l c.ct1 + ofList l msgs.m₁ := by
  simp only [maskLawBothHonest, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨r0, hr0, r1, hr1, heq⟩ := hp
  have hr0' : r0 ∈ fibSet (branchMat false l M (block (ofList (l * M) c.seed0))) ∅ 0
      (ofList l c.ct0 + ofList l msgs.m₀) := by
    by_contra h
    simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply, h] at hr0
  have hr1' : r1 ∈ fibSet (branchMat true l M (block (ofList (l * M) c.seed1))) ∅ 0
      (ofList l c.ct1 + ofList l msgs.m₁) := by
    by_contra h
    simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply, h] at hr1
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨(Finset.mem_filter.mp hr0').2, (Finset.mem_filter.mp hr1').2⟩

private theorem invBothHonest_abort_ready_iff {l M : ℕ} (hpos : 0 < 2 * l + M)
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvBothHonest l M sS sF) (om : Option (BitString (2 * l + M) × BitString (2 * l + M)))
    (hom : om.isSome = sF.ot.senderMsgs.isSome) :
    (sF.ot.receiverChoice.isSome = true ∧ sS.recvCipher.isSome = true ∧
      ∃ bits, pollSubState (realStateBothHonest sS sF om).2 (2 * l + M) = .ready bits) ↔
      (sS.allDelivered = true ∧ sS.recvCipher.isSome = true) := by
  constructor
  · rintro ⟨_, hrc, bits, hp⟩
    exact ⟨allDelivered_of_pollSubState_ready
      (fun i => by simp [realStateBothHonest, i.isLt])
      (fun i => by simp [realStateBothHonest, i.isLt]) hp, hrc⟩
  · rintro ⟨hdel, hrc⟩
    have hall := (allDelivered_eq_true_iff sS).mp hdel
    obtain ⟨hsmF, hrcF⟩ := hI.sub_del_imp ⟨0, hpos⟩ (hall ⟨0, hpos⟩)
    obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp (hom.trans hsmF)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrcF
    refine ⟨hrcF, hrc, _, pollSubState_eq_ready (bits := fun i =>
      if h : i < 2 * l + M then if b then p.2 ⟨i, h⟩ else p.1 ⟨i, h⟩ else false) fun i hi => ?_⟩
    have hdi := hall ⟨i, hi⟩
    have hna : (sS.sub i).aborted = false :=
      Bool.eq_false_iff.mpr fun ha => hI.sub_not_both ⟨i, hi⟩ ⟨hdi, ha⟩
    cases b <;> simp [realStateBothHonest, hi, OTState.receiverOutput, hna, hdi, hb,
      OTMessages.select]

private theorem step_bothHonest_party0 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inl (0, x)) sS sF := by
  cases x with
  | choose _ | query =>
    exact stepBH_pure_all none sS sF (by simp [idealStep_inl_of_notMem len κ h0, fotFixedLenInput])
      (fun _ => realStep_party0_choose_or_query len κ h0 (fun _ h => by cases h) _) hI
  | send msgs =>
    cases hsm : sF.ot.senderMsgs with
    | some m0 =>
      exact stepBH_pure none sS sF
        (by simp [idealStep_inl_of_notMem len κ h0, fotFixedLenInput, hsm])
        (fun h => by simp [hsm] at h)
        (fun _ _ _ _ => realStep_party0_send_of_some len κ h0 msgs (m0 := m0)
          (by simp [realStateBothHonest, hsm])) hI
    | none =>
      have hsc : sS.sentCipher = none := by
        cases h : sS.sentCipher with
        | none => rfl
        | some c =>
          have := hI.cipher_imp (by simp [h])
          simp [hsm] at this
      have hideal : idealStep len κ C (.inl (0, .send msgs)) (sS, sF) =
          PMF.pure (none, (sS, { sF with ot :=
            { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } })) := by
        rw [idealStep_inl_of_notMem len κ h0]
        simp [fotFixedLenInput, hsm, hI.msgLen_eq]
      refine ⟨?_, fun r sS' sF' hy => ?_⟩
      · rw [hideal, PMF.pure_bind]
        unfold kernelBothHonest
        rw [hsm, PMF.pure_bind,
          realStep_party0_send_of_none len κ h0 msgs (by simp [realStateBothHonest, hsm])]
        simp only [maskLawBothHonest, hsc, PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r0 _ => ?_
        rw [PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
        dsimp only [Function.comp_def]
        congr 1
        refine Prod.ext rfl (Prod.ext (by simp [realStateBothHonest, hsm]) (funext fun sid => ?_))
        by_cases hlt : sid < stringOTCount len κ
        · simp [realStateBothHonest, sendSubState, hlt, List.getD_eq_getElem?_getD]
        · simp [realStateBothHonest, sendSubState, hlt]
      · rw [hideal, PMF.mem_support_pure_iff] at hy
        rcases Prod.mk.inj hy with ⟨_, hs⟩
        rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
        exact
          { hI with
            msgLen_eq := hI.msgLen_eq
            sub_del_imp := fun i hi => ⟨by simp, (hI.sub_del_imp i hi).2⟩
            cipher_imp := fun _ => by simp
            msgs_len := fun m hm => by
              cases Option.some.inj hm
              exact ⟨length_fitOTMessages_m₀ _ _, length_fitOTMessages_m₁ _ _⟩ }

private theorem step_bothHonest_party1_query (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF)
    (om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
    (hom : match sF.ot.senderMsgs with
      | none => om = none
      | some msgs => ∃ p, om = some p ∧
          p ∈ (maskLawBothHonest (len κ) (stringOTHashInput len κ) msgs sS.sentCipher).support) :
    realStep len κ C (.inl (1, .query)) (realStateBothHonest sS sF om) =
      PMF.pure (sF.ot.receiverOutput, realStateBothHonest sS sF om) := by
  have hpos : 0 < stringOTCount len κ := by
    simp only [stringOTCount, stringOTHashInput]
    omega
  have hq : (if sS.outerAborted then some .aborted
      else match pollSubState (realStateBothHonest sS sF om).2 (stringOTCount len κ) with
        | .aborted => some .aborted
        | .pending => none
        | .ready bits =>
          match sF.ot.receiverChoice, sS.recvCipher with
          | some b, some c =>
            some (.delivered (maskMsg b (len κ) (stringOTHashInput len κ) (c.ct b) (c.seed b) bits))
          | _, _ => none) = sF.ot.receiverOutput := by
    refine receiver_query_of_sub_eq
      (fun i => by simp [realStateBothHonest, i.isLt])
      (fun i => by simp [realStateBothHonest, i.isLt])
      hI.idealDel_eq hI.idealAb_eq hI.ab_iff
      (fun h => by
        obtain ⟨_, hall, _⟩ := hI.del_iff.mp h
        exact hall) ?_
    intro hab hnoOut hdel hnoSub
    have hall := (allDelivered_eq_true_iff sS).mp hdel
    obtain ⟨msgs, hsm⟩ := Option.isSome_iff_exists.mp (hI.sub_del_imp ⟨0, hpos⟩ (hall ⟨0, hpos⟩)).1
    rw [hsm] at hom
    obtain ⟨p, rfl, hp⟩ := hom
    let bits : ℕ → Bool := fun i =>
      if h : i < stringOTCount len κ then
        match sF.ot.receiverChoice with
        | some false => p.1 ⟨i, h⟩
        | some true => p.2 ⟨i, h⟩
        | none => false
      else false
    have hsubOut : ∀ i < stringOTCount len κ,
        ((realStateBothHonest sS sF (some p)).2 i).receiverOutput =
          some (.delivered (bits i)) := fun i hi => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.sub_del_imp ⟨i, hi⟩ (hall ⟨i, hi⟩)).2
      cases b <;> simp [bits, realStateBothHonest, hi, OTState.receiverOutput, hnoSub ⟨i, hi⟩,
        hall ⟨i, hi⟩, hb, OTMessages.select]
    rw [pollSubState_eq_ready hsubOut]
    cases hrc : sS.recvCipher with
    | none =>
      have hnd : sS.idealDelivered = false :=
        Bool.eq_false_iff.mpr fun h => by
          obtain ⟨_, _, hrc'⟩ := hI.del_iff.mp h
          simp [hrc] at hrc'
      cases sF.ot.receiverChoice <;>
        simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq, hnd]
    | some c =>
      have hd : sS.idealDelivered = true := hI.del_iff.mpr ⟨hnoOut, hdel, by simp [hrc]⟩
      rw [hI.recv_imp c hrc] at hp
      obtain ⟨h0', h1'⟩ := mem_support_maskLawBothHonest_some hp
      obtain ⟨hl0, hl1⟩ := hI.msgs_len msgs hsm
      cases hch : sF.ot.receiverChoice with
      | none => simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq, hd, hsm, hch]
      | some b =>
        have hbitsEq : (List.ofFn fun i : Fin (stringOTCount len κ) => bits i.val) =
            List.ofFn (if b then p.2 else p.1) := by
          cases b <;> congr 1 <;> funext i <;> simp [bits, i.isLt, hch]
        rw [hbitsEq]
        simp only [OTState.receiverOutput, hI.idealAb_eq, hab, Bool.false_eq_true, ↓reduceIte,
          hI.idealDel_eq, hd, hsm, hch]
        congr 2
        cases b
        · change maskMsg false (len κ) (stringOTHashInput len κ) c.ct0 c.seed0 (List.ofFn p.1) =
            msgs.m₀
          rw [maskMsg_ofFn, h0', ← add_assoc, add_self_bitString, zero_add, ofFn_ofList hl0]
        · change maskMsg true (len κ) (stringOTHashInput len κ) c.ct1 c.seed1 (List.ofFn p.2) =
            msgs.m₁
          rw [maskMsg_ofFn, h1', ← add_assoc, add_self_bitString, zero_add, ofFn_ofList hl1]
  rw [realStep_inl]
  simp only [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run,
    realStateBothHonest]
  by_cases ho : sS.outerAborted = true
  · simp only [ho, ↓reduceIte] at hq ⊢
    simp only [liftDynParty_pure]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rw [hq]
  · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hq ⊢
    change (Machine.closeEval ((eagerDynRouter C).runFrom
      (liftDynParty (pollBitOTLoop (stringOTCount len κ) >>= _)) _)).map _ = _
    rw [liftDynParty_bind]
    erw [Machine.runFrom_bind]
    rw [runFrom_eagerDynRouter_pollBitOTLoop h1]
    erw [pure_bind]
    rw [show (fun sid => if h : sid < stringOTCount len κ then
        { sS.sub sid with
          senderMsgs := om.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
          receiverChoice := sF.ot.receiverChoice } else sS.sub sid) =
        (realStateBothHonest sS sF om).2 from rfl, ← hq]
    cases pollSubState (realStateBothHonest sS sF om).2 (stringOTCount len κ) with
    | aborted | pending =>
      simp only [liftDynParty_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | ready bits =>
      cases sF.ot.receiverChoice <;> cases sS.recvCipher <;> (
        simp only [liftDynParty_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map])

private theorem step_bothHonest_party1 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inl (1, x)) sS sF := by
  cases x with
  | send msgs =>
    exact stepBH_pure_all none sS sF (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput])
      (fun _ => realStep_party1_send len κ h1 msgs _) hI
  | choose b =>
    by_cases hrc : sF.ot.receiverChoice.isNone = true
    · refine stepBH_pure_all none sS { sF with ot := { sF.ot with receiverChoice := some b } }
        (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc]) (fun om => ?_)
        { hI with sub_del_imp := fun i hi => ⟨(hI.sub_del_imp i hi).1, by simp⟩ }
      rw [realStep_party1_choose_of_none len κ h1 b (by simp [realStateBothHonest, hrc])]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl (funext fun sid => ?_))
      by_cases hlt : sid < stringOTCount len κ <;>
        simp [realStateBothHonest, chooseSubState, hlt, hrc]
    · exact stepBH_pure_all none sS sF
        (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc])
        (fun _ => realStep_party1_choose_of_some len κ h1 b
          (by simp [realStateBothHonest, Bool.eq_false_iff.mpr hrc])) hI
  | query =>
    exact stepBH_pure sF.ot.receiverOutput sS sF
      (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput])
      (fun h => step_bothHonest_party1_query len κ h1 hI none (by simp only [h]))
      (fun msgs p h hp =>
        step_bothHonest_party1_query len κ h1 hI (some p)
          (by
            simp only [h]
            exact ⟨p, rfl, hp⟩))
      hI

private def nextCipherBH {N : ℕ} (sS : StringOTSimState N) (sF : FixedLenOTState)
    (c : StringOTCipher) : StringOTSimState N × FixedLenOTState :=
  let s1 := { sS with
    sentCipher := some c
    recvCipher := if !sS.outerAborted && sS.recvCipher.isNone then some c else sS.recvCipher }
  if s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
      !s1.idealDelivered && !s1.idealAborted then
    ({ s1 with idealDelivered := true }, (fotFixedLenBackdoor .deliver sF).2)
  else (s1, sF)

private theorem invBothHonest_nextCipher {l M : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (hpos : 0 < 2 * l + M) {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvBothHonest l M sS sF) (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (c : StringOTCipher) :
    InvBothHonest l M (nextCipherBH sS sF c).1 (nextCipherBH sS sF c).2 ∧
      (nextCipherBH sS sF c).2.ot.senderMsgs = some msgs ∧
      (nextCipherBH sS sF c).1.sentCipher = some c ∧
      ∀ r0 r1, ({
        sender := { (realStateBothHonest sS sF (some (r0, r1))).1.sender with
          sentCipher := some c }
        receiver :=
          if (1 : Fin 2) ∉ C && !(realStateBothHonest sS sF (some (r0, r1))).1.receiver.aborted &&
              (realStateBothHonest sS sF (some (r0, r1))).1.receiver.recvCipher.isNone then
            { (realStateBothHonest sS sF (some (r0, r1))).1.receiver with recvCipher := some c }
          else (realStateBothHonest sS sF (some (r0, r1))).1.receiver },
        (realStateBothHonest sS sF (some (r0, r1))).2) =
        realStateBothHonest (nextCipherBH sS sF c).1 (nextCipherBH sS sF c).2 (some (r0, r1)) := by
  have hnoRc : sS.recvCipher = none := Option.eq_none_iff_forall_ne_some.mpr fun c' hc' =>
    absurd (hI.recv_imp c' hc') (by simp [hsc])
  have hnd : sS.idealDelivered = false := Bool.eq_false_iff.mpr fun hd => by
    obtain ⟨_, _, hrc⟩ := hI.del_iff.mp hd
    simp [hnoRc] at hrc
  let s1 := { sS with
    sentCipher := some c
    recvCipher := if !sS.outerAborted && sS.recvCipher.isNone then some c else sS.recvCipher }
  dsimp only [nextCipherBH]
  by_cases ht : (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
      !s1.idealDelivered && !s1.idealAborted) = true
  · rw [ite_eq_left ht]
    have hnoOut : sS.outerAborted = false := by cases ho : sS.outerAborted <;> simp_all [s1]
    have hnoAb : sS.idealAborted = false := by cases ha : sS.idealAborted <;> simp_all [s1]
    have hall : sS.allDelivered = true := by simp_all [s1, StringOTSimState.allDelivered]
    have hrcF := (hI.sub_del_imp ⟨0, hpos⟩ ((allDelivered_eq_true_iff sS).mp hall ⟨0, hpos⟩)).2
    have hbd : (fotFixedLenBackdoor .deliver sF).2 =
        { sF with ot := { sF.ot with delivered := true } } := by
      simp [fotFixedLenBackdoor, hsm, hrcF, hI.idealAb_eq, hnoAb]
    rw [hbd]
    exact ⟨{ hI with
      idealDel_eq := rfl, idealAb_eq := hI.idealAb_eq, not_both := by simp [hnoAb]
      sub_del_imp := fun i hi => ⟨by simp [hsm], (hI.sub_del_imp i hi).2⟩
      cipher_imp := fun _ => by simp [hsm]
      recv_imp := fun _ hc' => by simpa [s1, hnoOut, hnoRc] using hc'
      ab_iff := hI.ab_iff
      del_iff := by simpa [hnoOut, hnoRc, StringOTSimState.allDelivered] using hall
      msgs_len := fun m hm => hI.msgs_len m hm }, hsm, rfl,
      fun _ _ => by simp [realStateBothHonest, h1, hnoOut, hnoRc, hsm]⟩
  · rw [ite_eq_right ht]
    refine ⟨{ hI with
      cipher_imp := fun _ => by simp [hsm]
      recv_imp := fun _ hc' => by
        cases ho : sS.outerAborted <;> simp [ho, hnoRc] at hc'
        simp [hc']
      del_iff := by
        simp only [hnd, Bool.false_eq_true, false_iff, not_and]
        intro ho hall hrc
        have hnoAb : sS.idealAborted = false := Bool.eq_false_iff.mpr fun ha => by
          rcases hI.ab_iff.mp ha with ho' | ⟨i, hi⟩
          · simp [ho'] at ho
          · exact hI.sub_not_both i ⟨(allDelivered_eq_true_iff sS).mp hall i, hi⟩
        simp_all [s1, StringOTSimState.allDelivered] }, hsm, rfl, fun _ _ => ?_⟩
    simp only [realStateBothHonest, h1, not_false_eq_true, decide_true, Bool.true_and]
    split_ifs <;> rfl

private theorem step_bothHonest_deliverCipher_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF)
    (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) :
    StepBH len κ C (.inr (.inr (.outer .deliverCipher))) sS sF := by
  have hpos : 0 < stringOTCount len κ :=
    Nat.add_pos_right _ (Nat.add_pos_right _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))
  let l := len κ
  let M := stringOTHashInput len κ
  have hkeepC (c : StringOTCipher) := invBothHonest_nextCipher h1 hpos hI hsc hsm c
  have hideal : idealStep len κ C (.inr (.inr (.outer .deliverCipher))) (sS, sF) =
      (uniformList (l * M)).bind fun seed0 => (uniformList (l * M)).bind fun seed1 =>
      (uniformList l).bind fun ct0 => (uniformList l).map fun ct1 =>
        (.inr (.inl (.cipher (some { seed0, seed1, ct0, ct1 }))),
          nextCipherBH sS sF { seed0, seed1, ct0, ct1 }) := by
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverCipher, h0, decide_false, hsc, Option.isSome_none,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
      runWith_queryIdealStatus, PMF.pure_bind, OTState.status, hsm, Option.isSome_some,
      Bool.not_true, h1, not_false_eq_true, ProbOracleComp.runWith_sample, eval_uniformBits,
      PMF.bind_bind, PMF.map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    dsimp only [nextCipherBH, Function.comp_def]
    split_ifs
    · rw [ProbOracleComp.runWith_bind, runWith_idealBackdoor]
      simp [ProbOracleComp.runWith_pure]
    · simp [ProbOracleComp.runWith_pure]
    · rw [ProbOracleComp.runWith_bind, runWith_idealBackdoor]
      simp [ProbOracleComp.runWith_pure]
    · simp [ProbOracleComp.runWith_pure]
  refine ⟨?_, fun r sS' sF' hy => ?_⟩
  · rw [hideal]
    unfold kernelBothHonest
    rw [hsm, hsc, PMF.bind_map, maskLawBothHonest, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    have hstep (r0 r1 : BitString (2 * l + M)) :=
      realStep_outer_deliverCipher_active len κ h0
        (s := realStateBothHonest sS sF (some (r0, r1))) (msgs := msgs)
        (r0 := List.ofFn r0) (r1 := List.ofFn r1) (by simp [realStateBothHonest, hsc])
        (by simp [realStateBothHonest, hsm]) (by simp [realStateBothHonest])
    simp only [hstep]
    have hkeepState (c : StringOTCipher) (r0 r1 : BitString (2 * l + M)) := by
      obtain ⟨_, _, _, h⟩ := hkeepC c
      exact h r0 r1
    simp only [hkeepState]
    trans (uniformList (l * M)).bind fun s0 => (uniformList (l * M)).bind fun s1 =>
      (PMF.uniformOfFintype (BitString (2 * l + M))).bind fun r0 =>
      (PMF.uniformOfFintype (BitString (2 * l + M))).bind fun r1 =>
        let c : StringOTCipher :=
          { seed0 := s0, seed1 := s1
            ct0 := maskMsg false l M msgs.m₀ s0 (List.ofFn r0)
            ct1 := maskMsg true l M msgs.m₁ s1 (List.ofFn r1) }
        PMF.pure ((.inr (.inl (.cipher (some c))) : RoutedNetR (OTOutput (List Bool))
          StringOTCompNetR),
          realStateBothHonest (nextCipherBH sS sF c).1 (nextCipherBH sS sF c).2 (some (r0, r1)))
    · pmf_swap
    simp only [← uniformOfFinset_affSet_empty (0 : BitString (2 * l + M)), PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s0 _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun s1 _ => ?_
    rw [uniform_mask_disintegrate_pair msgs.m₀ msgs.m₁ s0 s1 (isSurjOn_branchMat_empty false l M _)
      (isSurjOn_branchMat_empty true l M _) (f := fun ct0 ct1 r0 r1 => PMF.pure
        ((.inr (.inl (.cipher (some { seed0 := s0, seed1 := s1, ct0, ct1 }))) :
          RoutedNetR (OTOutput (List Bool)) StringOTCompNetR),
          realStateBothHonest (nextCipherBH sS sF { seed0 := s0, seed1 := s1, ct0, ct1 }).1
            (nextCipherBH sS sF { seed0 := s0, seed1 := s1, ct0, ct1 }).2 (some (r0, r1))))]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ct0 _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun ct1 _ => ?_
    obtain ⟨_, hsm', hsc', _⟩ := hkeepC { seed0 := s0, seed1 := s1, ct0, ct1 }
    rw [hsm', hsc']
    simp only [maskLawBothHonest, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  · rw [hideal] at hy
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := hy
    rcases Prod.mk.inj heq with ⟨_, hs⟩
    rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
    exact (hkeepC _).1

private theorem step_bothHonest_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inr (.inr (.outer .abort))) sS sF := by
  have hpos : 0 < stringOTCount len κ := by
    simp only [stringOTCount, stringOTHashInput]
    omega
  by_cases ho : sS.outerAborted = true
  · exact stepBH_pure_all (.inr (.inl .ack)) sS sF
      (by simp [idealStep_inr, stringOTSim, h1, ho, ProbOracleComp.runWith_pure])
      (fun _ => realStep_outer_abort_noop len κ C (by simp [realStateBothHonest, ho])) hI
  · have hnoOut : sS.outerAborted = false := Bool.eq_false_iff.mpr ho
    have hguard : ((1 : Fin 2) ∈ C || sS.outerAborted) = false := by simp [h1, hnoOut]
    by_cases hready : (sS.allDelivered && sS.recvCipher.isSome) = true
    · have hreal (om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
          (hom : om.isSome = sF.ot.senderMsgs.isSome) :
          realStep len κ C (.inr (.inr (.outer .abort))) (realStateBothHonest sS sF om) =
            PMF.pure (.inr (.inl .ack), realStateBothHonest sS sF om) := by
        obtain ⟨hrcF, hrcS, _, hp⟩ :=
          (invBothHonest_abort_ready_iff hpos hI om hom).mpr (Bool.and_eq_true _ _ |>.mp hready)
        exact realStep_outer_abort_of_ready len κ h1 hnoOut hrcF hrcS hp
      exact stepBH_pure (.inr (.inl .ack)) sS sF
        (by simp [idealStep_inr, stringOTSim, hguard, hready, ProbOracleComp.runWith_pure])
        (fun h => hreal none (by simp [h])) (fun _ p h _ => hreal (some p) (by simp [h])) hI
    · have hnotBoth : ¬ (sS.allDelivered = true ∧ sS.recvCipher.isSome = true) :=
        fun h => hready (Bool.and_eq_true _ _ |>.mpr h)
      have hnd : sS.idealDelivered = false :=
        Bool.eq_false_iff.mpr fun h => by
          obtain ⟨_, hall, hrc⟩ := hI.del_iff.mp h
          exact hnotBoth ⟨hall, hrc⟩
      have hreal (om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
          (hom : om.isSome = sF.ot.senderMsgs.isSome) (sF' : FixedLenOTState)
          (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
          (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice) :
          realStep len κ C (.inr (.inr (.outer .abort))) (realStateBothHonest sS sF om) =
            PMF.pure (.inr (.inl .ack),
              realStateBothHonest { sS with outerAborted := true } sF' om) := by
        simpa [realStateBothHonest, hsm', hrc'] using
          realStep_outer_abort_of_not_ready len κ h1 (s := realStateBothHonest sS sF om)
            hnoOut fun h => hnotBoth ((invBothHonest_abort_ready_iff hpos hI om hom).mp h)
      by_cases hab : sS.idealAborted = true
      · exact stepBH_pure (.inr (.inl .ack)) { sS with outerAborted := true } sF
          (by simp [idealStep_inr, stringOTSim, hguard, hready, hab, ProbOracleComp.runWith_pure])
          (fun h => hreal none (by simp [h]) sF rfl rfl)
          (fun _ p h _ => hreal (some p) (by simp [h]) sF rfl rfl)
          { hI with
            idealAb_eq := hI.idealAb_eq, not_both := by simp [hnd]
            ab_iff := by simp [hab], del_iff := by simp [hnd] }
      · have habF : sS.idealAborted = false := Bool.eq_false_iff.mpr hab
        refine stepBH_pure (.inr (.inl .ack))
          { sS with outerAborted := true, idealAborted := true }
          { sF with ot := { sF.ot with aborted := true } } ?_
          (fun h => hreal none (by simp [h]) _ rfl rfl)
          (fun _ p h _ => hreal (some p) (by simp [h]) _ rfl rfl)
          { hI with
            idealDel_eq := hI.idealDel_eq, idealAb_eq := rfl, not_both := by simp [hnd]
            ab_iff := by simp, del_iff := by simp [hnd] }
        rw [idealStep_inr]
        simp only [stringOTSim, hguard, hready, Bool.false_eq_true, ↓reduceIte, hnd, habF,
          Bool.not_false, Bool.and_self]
        erw [ProbOracleComp.runWith_bind, runWith_idealBackdoor]
        simp [fotFixedLenBackdoor, hI.idealDel_eq, hnd, ProbOracleComp.runWith_pure]

private theorem realStep_bh_sub_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (bq : OTBackdoor) {sS sS' : StringOTSimState (stringOTCount len κ)}
    {sF sF' : FixedLenOTState}
    {om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))}
    {v : OTState Bool}
    (hsub' : sS'.sub = Function.update sS.sub sid v)
    (hsc' : sS'.sentCipher = sS.sentCipher) (hrcS' : sS'.recvCipher = sS.recvCipher)
    (hoa' : sS'.outerAborted = sS.outerAborted)
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
    (hbq : fotBoolBackdoor bq ((realStateBothHonest sS sF om).2 sid) =
      (.ack, if h : sid < stringOTCount len κ then
        { v with
          senderMsgs := om.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
          receiverChoice := sF.ot.receiverChoice } else v)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr bq)))) (realStateBothHonest sS sF om) =
      PMF.pure (.inr (.inr (.inr .ack)), realStateBothHonest sS' sF' om) := by
  rw [realStep_sub, routedPure_inr, hbq]
  dsimp only
  congr 1
  refine Prod.ext rfl (Prod.ext (by simp [realStateBothHonest, hsc', hrcS', hoa', hsm', hrc'])
    (funext fun j => ?_))
  by_cases hj : j = sid
  · subst hj
    by_cases hlt : j < stringOTCount len κ <;>
      simp [realStateBothHonest, hlt, hsub', hrc']
  · by_cases hlt : j < stringOTCount len κ <;>
      simp [realStateBothHonest, hlt, Function.update_of_ne hj, hsub', hrc']

private theorem step_bothHonest_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF := by
  by_cases hdel : (sS.sub sid).delivered = true
  · exact stepBH_pure_all (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_abort_noop len κ C sid sF hdel)
      (fun om => realStep_sub_abort_noop len κ C sid (by
        by_cases hlt : sid < stringOTCount len κ <;> simp [realStateBothHonest, hlt, hdel])) hI
  · have hnd : (sS.sub sid).delivered = false := Bool.eq_false_iff.mpr hdel
    let s1 : StringOTSimState (stringOTCount len κ) :=
      { sS with sub := Function.update sS.sub sid { sS.sub sid with aborted := true } }
    have hreal (om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
        (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
        (hsub' : sS'.sub = s1.sub) (hsc' : sS'.sentCipher = sS.sentCipher)
        (hrcS' : sS'.recvCipher = sS.recvCipher) (hoa' : sS'.outerAborted = sS.outerAborted)
        (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
        (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice) :
        realStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) (realStateBothHonest sS sF om) =
          PMF.pure (.inr (.inr (.inr .ack)), realStateBothHonest sS' sF' om) :=
      realStep_bh_sub_eq len κ C sid .abort hsub' hsc' hrcS' hoa' hsm' hrc' <| by
        by_cases hlt : sid < stringOTCount len κ <;>
          simp [fotBoolBackdoor, realStateBothHonest, hlt, hnd]
    have hdelEq (j : ℕ) : (s1.sub j).delivered = (sS.sub j).delivered := by
      by_cases hj : j = sid
      · simp [s1, hj]
      · simp [s1, Function.update_of_ne hj]
    have hbase (hIa : Bool) (sF' : FixedLenOTState) (hml : sF'.msgLen = len κ)
        (hdelF : sF'.ot.delivered = sS.idealDelivered) (habF : sF'.ot.aborted = hIa)
        (hnb : ¬ (sS.idealDelivered = true ∧ hIa = true))
        (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
        (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
        (habIff : hIa = true ↔ sS.outerAborted = true ∨
          ∃ i : Fin (stringOTCount len κ), (s1.sub i.val).aborted = true) :
        InvBothHonest (len κ) (stringOTHashInput len κ) { s1 with idealAborted := hIa } sF' :=
      { hI with
        msgLen_eq := hml, idealDel_eq := hdelF, idealAb_eq := habF, not_both := hnb
        sub_empty := fun j => by
          by_cases hj : j = sid
          · simpa [s1, hj] using hI.sub_empty sid
          · simpa [s1, Function.update_of_ne hj] using hI.sub_empty j
        sub_ge_nd := fun j hj => (hdelEq j).trans (hI.sub_ge_nd j hj)
        sub_not_both := fun i => by
          by_cases hi : i.val = sid
          · simp [s1, hi, hnd]
          · simp [s1, Function.update_of_ne hi, hI.sub_not_both i]
        sub_del_imp := fun i hi => by
          rw [hdelEq] at hi
          rw [hsm', hrc']
          exact hI.sub_del_imp i hi
        cipher_imp := fun hc => hsm'.symm ▸ hI.cipher_imp hc
        ab_iff := habIff
        del_iff := by
          simp only [StringOTSimState.allDelivered, hdelEq]
          exact hI.del_iff
        msgs_len := fun m hm => hI.msgs_len m (hsm'.symm.trans hm) }
    by_cases htrig : (sid < stringOTCount len κ && (1 : Fin 2) ∉ C && !s1.idealDelivered &&
        !s1.idealAborted) = true
    · simp only [s1, h1, not_false_eq_true, decide_true, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at htrig
      obtain ⟨⟨hlt, hnotDel⟩, habF⟩ := htrig
      refine stepBH_pure_all (.inr (.inr (.inr .ack))) { s1 with idealAborted := true }
        { sF with ot := { sF.ot with aborted := true } } ?_
        (fun om => hreal om { s1 with idealAborted := true }
          { sF with ot := { sF.ot with aborted := true } } rfl rfl rfl rfl rfl rfl)
        (hbase true { sF with ot := { sF.ot with aborted := true } } hI.msgLen_eq hI.idealDel_eq
          rfl (by simp [hnotDel]) rfl rfl
          (iff_of_true rfl (Or.inr ⟨⟨sid, hlt⟩, by simp [s1]⟩)))
      rw [idealStep_inr]
      simp only [stringOTSim, hnd, Bool.false_eq_true, ↓reduceIte, hlt, decide_true, h1,
        not_false_eq_true, hnotDel, habF, Bool.not_false, Bool.and_self]
      erw [ProbOracleComp.runWith_bind, runWith_idealBackdoor]
      simp [fotFixedLenBackdoor, hI.idealDel_eq, hnotDel, ProbOracleComp.runWith_pure, s1, hnd]
    · have htrig' : (decide (sid < stringOTCount len κ) && decide ((1 : Fin 2) ∉ C) &&
          !sS.idealDelivered && !sS.idealAborted) = false :=
        Bool.eq_false_iff.mpr htrig
      refine stepBH_pure_all (.inr (.inr (.inr .ack))) s1 sF
        (by
          rw [idealStep_inr]
          simp only [stringOTSim, hnd, Bool.false_eq_true, ↓reduceIte, htrig',
            ProbOracleComp.runWith_pure, PMF.pure_map, s1])
        (fun om => hreal om s1 sF rfl rfl rfl rfl rfl rfl) ?_
      have habIff : sS.idealAborted = true ↔ sS.outerAborted = true ∨
          ∃ i : Fin (stringOTCount len κ), (s1.sub i.val).aborted = true := by
        by_cases hlt : sid < stringOTCount len κ
        · have hnotDel : sS.idealDelivered = false :=
            Bool.eq_false_iff.mpr fun hd => by
              obtain ⟨_, hall', _⟩ := hI.del_iff.mp hd
              exact hdel ((allDelivered_eq_true_iff sS).mp hall' ⟨sid, hlt⟩)
          have habT : sS.idealAborted = true := by cases ha : sS.idealAborted <;> simp_all [s1]
          simp only [habT, true_iff]
          exact Or.inr ⟨⟨sid, hlt⟩, by simp [s1]⟩
        · have hne (i : Fin (stringOTCount len κ)) : i.val ≠ sid := fun h => hlt (h ▸ i.isLt)
          simp only [s1, Function.update_of_ne (hne _)]
          exact hI.ab_iff
      exact hbase sS.idealAborted sF hI.msgLen_eq hI.idealDel_eq hI.idealAb_eq hI.not_both
        rfl rfl habIff

private theorem step_bothHonest_sub_deliver_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    (hsr : (sF.ot.senderMsgs.isSome && sF.ot.receiverChoice.isSome) = true) :
    StepBH len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  obtain ⟨hsmT, hrcT⟩ := Bool.and_eq_true _ _ |>.mp hsr
  have hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false := by simp [hnd, hna]
  let s1 : StringOTSimState (stringOTCount len κ) :=
    { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }
  have hnotDel : sS.idealDelivered = false := Bool.eq_false_iff.mpr fun hd => by
    obtain ⟨_, hall', _⟩ := hI.del_iff.mp hd
    exact absurd ((allDelivered_eq_true_iff sS).mp hall' ⟨sid, hlt⟩) (by simp [hnd])
  have habEq (j : ℕ) : (s1.sub j).aborted = (sS.sub j).aborted := by
    by_cases hj : j = sid <;> simp [s1, hj, Function.update_of_ne]
  have hreal (p : BitString (stringOTCount len κ) × BitString (stringOTCount len κ))
      (idDel : Bool) (sF' : FixedLenOTState) (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
      (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice) :
      realStep len κ C (.inr (.inr (.sub sid (.inr .deliver))))
          (realStateBothHonest sS sF (some p)) =
        PMF.pure (.inr (.inr (.inr .ack)),
          realStateBothHonest { s1 with idealDelivered := idDel } sF' (some p)) :=
    realStep_bh_sub_eq len κ C sid .deliver rfl rfl rfl rfl hsm' hrc' <| by
      simp [fotBoolBackdoor, realStateBothHonest, hlt, hrcT, hna]
  have hbase (idDel : Bool) (sF' : FixedLenOTState) (hdelF : sF'.ot.delivered = idDel)
      (habF : sF'.ot.aborted = sS.idealAborted) (hnb : ¬ (idDel = true ∧ sS.idealAborted = true))
      (hml : sF'.msgLen = len κ) (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
      (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
      (hdelIff : idDel = true ↔
        sS.outerAborted = false ∧ s1.allDelivered = true ∧ sS.recvCipher.isSome = true) :
      InvBothHonest (len κ) (stringOTHashInput len κ) { s1 with idealDelivered := idDel } sF' :=
    { hI with
      msgLen_eq := hml, idealDel_eq := hdelF, idealAb_eq := habF, not_both := hnb
      sub_empty := fun j => by
        by_cases hj : j = sid <;> simpa [s1, hj, Function.update_of_ne] using hI.sub_empty j
      sub_ge_nd := fun j hj => by
        have hne : j ≠ sid := by
          dsimp only [stringOTCount] at hlt
          omega
        simpa [s1, Function.update_of_ne hne] using hI.sub_ge_nd j hj
      sub_not_both := fun i => by
        by_cases hi : i.val = sid <;> simp [s1, hi, Function.update_of_ne, hna, hI.sub_not_both i]
      sub_del_imp := fun i hi => by
        rw [hsm', hrc']
        by_cases heq : i.val = sid
        · exact ⟨hsmT, hrcT⟩
        · simp only [s1, Function.update_of_ne heq] at hi
          exact hI.sub_del_imp i hi
      cipher_imp := fun hc => hsm'.symm ▸ hI.cipher_imp hc
      ab_iff := by
        simp only [habEq]
        exact hI.ab_iff
      del_iff := hdelIff
      msgs_len := fun m hm => hI.msgs_len m (hsm'.symm.trans hm) }
  by_cases htrig : (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
      !s1.idealDelivered && !s1.idealAborted) = true
  · have hall1 : s1.allDelivered = true := by simp_all
    have hrcS : sS.recvCipher.isSome = true := by simp_all [s1]
    have hnoOut : sS.outerAborted = false := by cases ho : sS.outerAborted <;> simp_all [s1]
    have hnoAb : sS.idealAborted = false := by cases ha : sS.idealAborted <;> simp_all [s1]
    let sF' : FixedLenOTState := { sF with ot := { sF.ot with delivered := true } }
    refine stepBH_pure (.inr (.inr (.inr .ack))) { s1 with idealDelivered := true } sF' ?_
      (fun h => by simp [h] at hsmT) (fun _ p _ _ => hreal p true sF' rfl rfl)
      (hbase true sF' rfl hI.idealAb_eq (by simp [hnoAb]) hI.msgLen_eq rfl rfl
        (by simp [hnoOut, hall1, hrcS]))
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte,
      h0, h1, ProbOracleComp.runWith_bind, runWith_queryIdealStatus, PMF.pure_bind, OTState.status,
      hsr]
    have ht' : (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
        !s1.idealDelivered && !s1.idealAborted) = true := htrig
    dsimp only [s1] at ht'
    simp only [ht', ↓reduceIte, ProbOracleComp.runWith_bind]
    rw [runWith_idealBackdoor]
    simp [fotFixedLenBackdoor, hsmT, hrcT, hI.idealAb_eq, hnoAb,
      ProbOracleComp.runWith_pure, s1, sF']
  · have hnotReady : ¬ (sS.outerAborted = false ∧ s1.allDelivered = true ∧
        sS.recvCipher.isSome = true) := by
      rintro ⟨ho, hall1, hrcS⟩
      have hnoAb : sS.idealAborted = false := Bool.eq_false_iff.mpr fun ha => by
        rcases hI.ab_iff.mp ha with ho' | ⟨j, hj⟩
        · simp [ho'] at ho
        · have hdj := (allDelivered_eq_true_iff s1).mp hall1 j
          by_cases heq : j.val = sid
          · simp [heq, hna] at hj
          · simp only [s1, Function.update_of_ne heq] at hdj
            exact hI.sub_not_both j ⟨hdj, hj⟩
      simp_all [s1]
    have hs1Eq : { s1 with idealDelivered := sS.idealDelivered } = s1 := by
      cases sS
      rfl
    refine stepBH_pure (.inr (.inr (.inr .ack))) s1 sF ?_ (fun h => by simp [h] at hsmT)
      (fun _ p _ _ => hs1Eq ▸ hreal p sS.idealDelivered sF rfl rfl)
      (hs1Eq ▸ hbase sS.idealDelivered sF hI.idealDel_eq hI.idealAb_eq hI.not_both hI.msgLen_eq
        rfl rfl (by
          simp only [hnotDel, Bool.false_eq_true, false_iff]
          exact hnotReady))
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte,
      h0, h1, ProbOracleComp.runWith_bind, runWith_queryIdealStatus, PMF.pure_bind, OTState.status,
      hsr]
    have ht' : (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
        !s1.idealDelivered && !s1.idealAborted) = false := Bool.eq_false_iff.mpr htrig
    dsimp only [s1] at ht'
    simp [ht', ProbOracleComp.runWith_pure, s1]

private theorem step_bothHonest_sub_deliver (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
  · exact stepBH_pure_all (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_deliver_noop_da len κ C sid sF hda)
      (fun om => realStep_sub_deliver_noop len κ C sid (Or.inl <| by
        by_cases hlt : sid < stringOTCount len κ <;> simp [realStateBothHonest, hlt, hda])) hI
  · have hnd : (sS.sub sid).delivered = false := by cases hd : (sS.sub sid).delivered <;> simp_all
    have hna : (sS.sub sid).aborted = false := by cases ha : (sS.sub sid).aborted <;> simp_all
    by_cases hlt : sid < stringOTCount len κ
    · by_cases hsr : (sF.ot.senderMsgs.isSome && sF.ot.receiverChoice.isSome) = true
      · exact step_bothHonest_sub_deliver_active len κ h0 h1 sid hlt hI hnd hna hsr
      · refine stepBH_pure (.inr (.inr (.inr .ack))) sS sF ?_
          (fun _ => realStep_sub_deliver_noop len κ C sid
            (Or.inr (Or.inl (by simp [realStateBothHonest, hlt]))))
          (fun _ p h _ => realStep_sub_deliver_noop len κ C sid (Or.inr (Or.inr <| by
            have hrcF : sF.ot.receiverChoice.isSome = false := by
              cases hc : sF.ot.receiverChoice.isSome <;> simp_all
            simp [realStateBothHonest, hlt, hrcF]))) hI
        rw [idealStep_inr]
        simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt,
          ↓reduceDIte, h0, h1, ProbOracleComp.runWith_bind, runWith_queryIdealStatus, PMF.pure_bind,
          OTState.status, hsr, ProbOracleComp.runWith_pure, PMF.pure_map]
    · exact stepBH_pure_all (.inr (.inr (.inr .ack))) sS sF
        (by simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0,
          ProbOracleComp.runWith_pure])
        (fun om => realStep_sub_deliver_noop len κ C sid
          (Or.inr (Or.inl (by simp [realStateBothHonest, hlt, (hI.sub_empty sid).1])))) hI

/-- Exact `0`-error simulation when both parties are honest (`0 ∉ C ∧ 1 ∉ C`). -/
theorem eval_exec_bothHonest (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  have hpos : 0 < stringOTCount len κ := by
    simp only [stringOTCount, stringOTHashInput]
    omega
  have hstep (q : StringOTExecQ) (sS : StringOTSimState (stringOTCount len κ))
      (sF : FixedLenOTState)
      (hs : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
      StepBH len κ C q sS sF := by
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · exact step_bothHonest_party0 len κ h0 x hs
      · exact step_bothHonest_party1 len κ h1 x hs
    · exact stepBH_pure_all (.inl none) sS sF
        (by simp [idealStep_inr, stringOTSim, ProbOracleComp.runWith_pure])
        (fun _ => realStep_inr_inl len κ C i x _) hs
    · cases nq with
      | deliverCipher =>
        cases hsc : sS.sentCipher with
        | some c =>
          exact stepBH_pure_all (.inr (.inl (.cipher none))) sS sF
            (by simp [idealStep_inr, stringOTSim, simDeliverCipher, hsc,
              ProbOracleComp.runWith_pure])
            (fun _ => realStep_outer_deliverCipher_noop len κ C
              (Or.inl (by simp [realStateBothHonest, hsc]))) hs
        | none =>
          cases hsm : sF.ot.senderMsgs with
          | none =>
            refine stepBH_pure (.inr (.inl (.cipher none))) sS sF ?_
              (fun _ => realStep_outer_deliverCipher_noop len κ C
                (Or.inr (by simp [realStateBothHonest, hsm])))
              (fun _ _ h _ => by simp [hsm] at h) hs
            rw [idealStep_inr]
            simp only [stringOTSim, simDeliverCipher, h0, decide_false, hsc, Option.isSome_none,
              Bool.or_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
              runWith_queryIdealStatus, PMF.pure_bind, OTState.status, hsm, Bool.not_false,
              ProbOracleComp.runWith_pure, PMF.pure_map]
          | some msgs => exact step_bothHonest_deliverCipher_active len κ h0 h1 hs hsc hsm
      | corruptCipher c =>
        exact stepBH_pure_all (.inr (.inl .ack)) sS sF
          (by simp [idealStep_inr, stringOTSim, h0, ProbOracleComp.runWith_pure])
          (fun _ => realStep_outer_corruptCipher_noop len κ h0 c _) hs
      | abort => exact step_bothHonest_abort len κ h1 hs
    · rcases sq with ⟨i, x⟩ | bq
      · have hi : i ∉ C := by fin_cases i <;> assumption
        exact stepBH_pure_all (.inr (.inr (.inl none))) sS sF
          (by simp [idealStep_inr, stringOTSim, hi, ProbOracleComp.runWith_pure])
          (fun _ => by simp [realStep_sub, routedPure_inl, hi, Function.update_eq_self]) hs
      · cases bq with
        | query =>
          by_cases hlt : sid < stringOTCount len κ
          · refine stepBH_pure (.inr (.inr (.inr (.status
                { (sS.sub sid).status with
                  senderReady := sF.ot.senderMsgs.isSome
                  receiverReady := sF.ot.receiverChoice.isSome })))) sS sF ?_
              (fun h => by simpa [realStateBothHonest, hlt, h, OTState.status] using
                realStep_sub_query_eq len κ C sid (realStateBothHonest sS sF none))
              (fun _ p h _ => by simpa [realStateBothHonest, hlt, h, OTState.status] using
                realStep_sub_query_eq len κ C sid (realStateBothHonest sS sF (some p))) hs
            rw [idealStep_inr]
            simp only [stringOTSim, h0, h1, not_false_eq_true, decide_true, Bool.or_self,
              Bool.and_true, hlt, ↓reduceIte, ProbOracleComp.runWith_bind, runWith_queryIdealStatus,
              PMF.pure_bind, OTState.status, ProbOracleComp.runWith_pure, PMF.pure_map]
          · exact stepBH_pure_all (.inr (.inr (.inr (.status (sS.sub sid).status)))) sS sF
              (by simp [idealStep_inr, stringOTSim, h0, h1, hlt, ProbOracleComp.runWith_pure])
              (fun om => by simpa [realStateBothHonest, hlt] using
                realStep_sub_query_eq len κ C sid (realStateBothHonest sS sF om)) hs
        | abort => exact step_bothHonest_sub_abort len κ h1 sid hs
        | deliver => exact step_bothHonest_sub_deliver len κ h0 h1 sid hs
  refine eval_exec_stringOT_of_kernel len κ C
    (fun s => InvBothHonest (len κ) (stringOTHashInput len κ) s.1 s.2)
    (kernelBothHonest (len κ) (stringOTHashInput len κ))
    (fun q sS sF hs => (hstep q sS sF hs).1)
    (fun q sS sF hs y hy => by
      rcases y with ⟨r, sS', sF'⟩
      exact (hstep q sS sF hs).2 r sS' sF' hy) ?_ ?_ Z z
  · simp only [kernelBothHonest, realStateBothHonest]
    congr 1
    refine Prod.ext rfl (funext fun sid => ?_)
    by_cases hlt : sid < stringOTCount len κ <;> simp [hlt]
  · refine
      { msgLen_eq := rfl, idealDel_eq := rfl, idealAb_eq := rfl
        not_both := by simp
        sub_empty := fun _ => ⟨rfl, rfl⟩
        sub_ge_nd := fun _ _ => rfl
        sub_not_both := fun _ => by simp
        sub_del_imp := fun _ h => by simp at h
        cipher_imp := fun h => by simp at h
        recv_imp := fun _ h => by simp at h
        ab_iff := by simp
        del_iff := by
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ h _
          have := (allDelivered_eq_true_iff ({} : StringOTSimState (stringOTCount len κ))).mp h
            ⟨0, hpos⟩
          simp at this
        msgs_len := fun _ h => by simp at h }

end Cslib.Crypto.Protocols.UC.StringOT
