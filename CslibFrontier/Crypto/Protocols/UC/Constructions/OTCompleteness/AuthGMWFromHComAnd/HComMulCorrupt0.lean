/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt0Mid
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness

/-!
# Corrupt-Party-`0` Beaver Steps and Main Security Bound (`hComMulProtocol`)

Completes the `0 ∈ C ∧ 1 ∉ C` simulation proof by establishing `C0Step` for `openE`, `commitV`,
`finish1`, and `abortParty _ 1`, and combines all transitions into the main statistical closeness
bound with error `(cap κ : ℝ≥0∞) * (κ + 2 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)`.

## Main results

* `closeTo_exec_hComMul_corrupt0`: statistical security of `hComMulProtocol` against a statically
  corrupt party `0` (`0 ∈ C ∧ 1 ∉ C`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Small `linE` / `linCheckV` commitment and `xorRange` helpers -/

private theorem c0_p1XorC_eq {κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (e : MulEff) (hch : ∀ k < mulCheckReps κ, (sS.hyb.p1.choice mId k).isSome = true) :
    p1XorC (mkP1 κ sS.hyb.p1 sF e) mId (mulCheckReps κ) =
      xorRange (e.c mId) (mulCheckReps κ) := by
  dsimp only [p1XorC, mkP1]
  refine xorRange_congr fun k hk => ?_
  rcases Option.isSome_iff_exists.mp (hch k hk) with ⟨v, hv⟩
  simp [hv]

private theorem c0_p1XorV_eq {κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (e : MulEff) (hrv : ∀ k < mulCheckReps κ, (sS.hyb.p1.recvV mId k).isSome = true) :
    p1XorV (mkP1 κ sS.hyb.p1 sF e) mId (mulCheckReps κ) =
      xorRange (fun k => e.rV mId k 0) (mulCheckReps κ) := by
  dsimp only [p1XorV, mkP1]
  refine xorRange_congr fun k hk => ?_
  rcases Option.isSome_iff_exists.mp (hrv k hk) with ⟨v, hv⟩
  simp only [hv, Option.map_some, Option.getD_some]
  exact e.vList_getD κ mId k (by simp [mulOTLen])

private theorem c0_linE_allCommitted {c κ mId idB : ℕ} {b : HComState}
    (hC : ∀ k < mulCheckReps κ, (b.bits (slotChoiceC c κ mId k)).isSome = true)
    (hB : (b.bits idB).isSome = true) :
    b.allCommitted (linE c κ mId idB) = true := by
  rw [allCommitted_eq_true_iff]
  intro id hid
  simp only [linE, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hid
  rcases hid with ⟨k, hk, rfl⟩ | rfl
  · exact hC k hk
  · exact hB

private theorem c0_splitHCom_openLin_checkV {c extCap κ mId idV : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {hS hF : HComAndState} (ef : MulEff) (d vStar : Bool)
    (hidV : idV < c)
    (hV : ∀ k < mulCheckReps κ, ((hS.hcom.bank 1).bits (slotRecvV c κ mId k 0)).isSome = true)
    (hC : ∀ k < mulCheckReps κ, ((hS.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true)
    (hv : (xorRange (fun k => ef.rV mId k 0) (mulCheckReps κ) ^^
      (d && xorRange (ef.c mId) (mulCheckReps κ))) = vStar) :
    ((splitHCom c extCap C hS (hF.setBit 1 idV vStar) (ef.aux c κ)).stepInput 1
        (.openLin (linCheckV c κ mId idV d))).2 =
      (splitHCom c extCap C hS (hF.setBit 1 idV vStar) (ef.aux c κ)).setOpened 1
        (linCheckV c κ mId idV d) false := by
  set hMid := splitHCom c extCap C hS (hF.setBit 1 idV vStar) (ef.aux c κ)
  refine stepInput_openLin_eq_setOpened ?_ ?_
  · rw [allCommitted_eq_true_iff]
    intro id hid
    have hV' : ∀ k < mulCheckReps κ, ((hMid.hcom.bank 1).bits (slotRecvV c κ mId k 0)).isSome =
        true := fun k hk => by
      rw [splitHCom_bits_aux_some h1 (c_le_slotRecvV _ _ _ _ _) (hV k hk)]
      rfl
    have hC' : ∀ k < mulCheckReps κ, ((hMid.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome =
        true := fun k hk => by
      rw [splitHCom_bits_aux_some h1 (c_le_slotChoiceC _ _ _ _) (hC k hk)]
      rfl
    have hO : ((hMid.hcom.bank 1).bits idV).isSome = true := by
      rw [splitHCom_bits_user_honest h1 hidV, setBit_bank_self]
      simp
    cases d <;> simp only [linCheckV, ↓reduceIte, Bool.false_eq_true, List.append_nil,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hid
    · rcases hid with ⟨k, hk, rfl⟩ | rfl
      · exact hV' k hk
      · exact hO
    · rcases hid with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
      · exact hV' k hk
      · exact hC' k hk
      · exact hO
  · have hxV : xorRange (fun k => ((hMid.hcom.bank 1).bits
        (slotRecvV c κ mId k 0)).getD false) (mulCheckReps κ) =
        xorRange (fun k => ef.rV mId k 0) (mulCheckReps κ) :=
      xorRange_congr fun k hk => by
        rw [splitHCom_bits_aux_some h1 (c_le_slotRecvV _ _ _ _ _) (hV k hk), Option.getD_some]
        exact decodeAuxBit1_slotRecvV _ _ _ hk (by simp [mulOTLen]) ef.c ef.rV
    have hxC : xorRange (fun k => ((hMid.hcom.bank 1).bits
        (slotChoiceC c κ mId k)).getD false) (mulCheckReps κ) =
        xorRange (ef.c mId) (mulCheckReps κ) :=
      xorRange_congr fun k hk => by
        rw [splitHCom_bits_aux_some h1 (c_le_slotChoiceC _ _ _ _) (hC k hk), Option.getD_some]
        exact decodeAuxBit1_slotChoiceC _ _ _ hk ef.c ef.rV
    rw [xorBits_linCheckV, splitHCom_bits_user_honest h1 hidV, setBit_bank_self]
    dsimp only
    rw [Function.update_self, Option.getD_some, hxV, hxC, hv, Bool.xor_self]

private theorem c0_xorRange_effC_split {c κ mId jStar : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hm : mId < c) (hjS : jStar < mulCheckReps κ)
    (hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    (hhi : c0HonestIdx c κ sS mId = some jStar) (ω : C0CoinSpace c κ) :
    xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ) =
      (c0EffC c κ sS sF ω mId jStar ^^
        xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false) := by
  have h1 : xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ) =
      xorRange (fun k => if hk : k < mulCheckReps κ then
        (fun i : Fin (mulCheckReps κ) => c0EffC c κ sS sF ω mId i.val) ⟨k, hk⟩ else false)
        (mulCheckReps κ) := xorRange_congr fun k hk => by simp [hk]
  rw [h1, xorRange_eq_xor_xorOther ⟨jStar, hjS⟩ (fun i => c0EffC c κ sS sF ω mId i.val)]
  congr 1
  dsimp only [xorOther]
  refine xorRange_congr fun k _ => ?_
  split_ifs with h
  · simp [c0EffC, hm, h.1, hall, hhi, h.2]
  · rfl

private theorem c0_splitHCom_xorRange_choiceC {c extCap κ mId : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {hS hF : HComAndState} (ef : MulEff)
    (hC : ∀ k < mulCheckReps κ, ((hS.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true) :
    xorRange (fun k => ((splitHCom c extCap C hS hF (ef.aux c κ)).hcom.bank 1).bits
        (slotChoiceC c κ mId k) |>.getD false) (mulCheckReps κ) =
      xorRange (ef.c mId) (mulCheckReps κ) :=
  xorRange_congr fun k hk => by
    rw [splitHCom_bits_aux_some h1 (c_le_slotChoiceC _ _ _ _) (hC k hk), Option.getD_some]
    exact decodeAuxBit1_slotChoiceC _ _ _ hk ef.c ef.rV

private theorem c0_linD_opened_sound {c κ mId idA : ℕ} {C : Finset (Fin 2)} {d : Bool}
    {sS : HComMulSimState} {sF : HComMulState} (h0 : (0 : Fin 2) ∈ C)
    (hInv : C0Inv c κ C (sS, sF))
    (hod : (sS.hcom.stepInput 1 (.queryOpen (linD c κ mId idA))).1 =
      some (.openedLin (linD c κ mId idA) d)) :
    ∃ a, (sS.hcom.hcom.bank 0).bits idA = some a ∧ d = (c0BitR c κ sS.hcom mId ^^ a) := by
  obtain ⟨hcomD, hxorD⟩ := hInv.hcom.corruptOpenSound 0 h0 _ _ (queryOpen_eq_openedLin_imp hod)
  have haS := (allCommitted_eq_true_iff _ _).mp hcomD idA (by simp [linD])
  rcases Option.isSome_iff_exists.mp haS with ⟨a, ha⟩
  rw [xorBits_linD, ha, Option.getD_some] at hxorD
  exact ⟨a, ha, hxorD.symm⟩

private theorem c0_inv_setOpened1 {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF sF' : HComMulState} {p1' : MulP1State}
    {ids : List ℕ} {val : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hcor : sF'.corrupt = C)
    (hH' : SplitHComInv c (c + c * mulSlotStride κ) C (sS.hcom.setOpened 1 ids val) sF'.hcomAnd)
    (hb1F : OptExt (sF.hcomAnd.hcom.bank 1).bits (sF'.hcomAnd.hcom.bank 1).bits)
    (hchEq : p1'.choice = sS.hyb.p1.choice)
    (hrvEq : p1'.recvV = sS.hyb.p1.recvV)
    (hothP1 : ∀ m, m ≠ mId → C0SessInv.P1SameAt sS.hyb.p1 p1' m)
    (hothSl : ∀ m, m ≠ mId → sF'.mulSlots m = sF.mulSlots m)
    (hself : C0SessInv c κ { sS with hcom := sS.hcom.setOpened 1 ids val }
        { sF with hcomAnd := sF'.hcomAnd } mId →
      C0SessInv c κ { sS with
        hyb := { sS.hyb with p1 := p1' }
        hcom := sS.hcom.setOpened 1 ids val } sF' mId) :
    C0Inv c κ C ({ sS with
      hyb := { sS.hyb with p1 := p1' }
      hcom := sS.hcom.setOpened 1 ids val }, sF') := by
  have hb0 : OptExt (sS.hcom.hcom.bank 0).bits
      ((sS.hcom.setOpened 1 ids val).hcom.bank 0).bits := by
    rw [show (sS.hcom.setOpened 1 ids val).hcom.bank 0 = sS.hcom.hcom.bank 0 from
      setOpened_bank_other sS.hcom 1 _ _]
    exact OptExt.refl _
  have hb1 : ((sS.hcom.setOpened 1 ids val).hcom.bank 1).bits = (sS.hcom.hcom.bank 1).bits := by
    simp [setOpened_bank_self]
  refine ⟨hcor, hH', ⟨hInv.ot.msgLen, hInv.ot.msgsLen, fun sid h => by
      dsimp only
      rw [hchEq]
      exact hInv.ot.recvImp sid h⟩,
    fun id hge hid => by
      dsimp only
      rw [hrvEq]
      exact hInv.bank1Supp id hge (hb1 ▸ hid), fun m => ?_⟩
  by_cases hmm : m = mId
  · subst hmm
    exact hself ((hInv.sess m).frame (C0SessInv.P1SameAt.refl _ _) rfl hb0 hb1F
      (OptExt.refl _) (fun _ _ => congrFun hb1 _) (fun _ _ _ _ => congrFun hb1 _))
  · exact (hInv.sess m).frame (hothP1 m hmm) (hothSl m hmm) hb0 hb1F
      (OptExt.refl _) (fun _ _ => congrFun hb1 _) (fun _ _ _ _ => congrFun hb1 _)

private theorem c0_step_p1_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hdF : (sF.mulSlots mId).delivered 1 = false)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer q)))).run (sS, sF)) =
      simEval cap κ C simOutTag
        (qIdealBack (.abortMul mId 1) >>= fun _ => pure (.ack, { sS with hyb := { sS.hyb with
          p1 := { sS.hyb.p1 with
            aborted := Function.update sS.hyb.p1.aborted mId true } } })) sF)
    (hreal : ∀ ω,
      Machine.closeEval (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer q)))).run
        (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
      PMF.pure (.inr (.inl .ack),
        (⟨sS.hyb.p0, { mkP1 κ sS.hyb.p1 sF (c0Eff (cap κ) κ sS sF ω) with
            aborted := Function.update sS.hyb.p1.aborted mId true }⟩,
         (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
            ((c0Eff (cap κ) κ sS sF ω).aux (cap κ) κ),
          splitOT κ C sS.ot (c0Eff (cap κ) κ sS sF ω))))) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  refine c0Step_det (r := .inr (.inl .ack))
    (s' := ({ sS with hyb := { sS.hyb with p1 :=
      { sS.hyb.p1 with aborted := Function.update sS.hyb.p1.aborted mId true } } },
      sF.markAbort mId 1)) ?_ (fun ω => ?_) (hInv.abort1 mId) le_rfl
  · erw [hsim]
    rw [simEval_qIdealBack_bind simOutTag,
      stepBackdoor_abortMul_eq (by
        rw [show sF.cap = cap κ from hInv.hcom.capF 0]
        exact hm) hdF]
    simp only [ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
    rfl
  · dsimp only
    rw [hreal ω, c0_mkReal_abort1 h0 h1]
    rfl

/-! ### Honest party-`1` action 7: `openE` -/

private theorem c0_step_openE {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.openE mId)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.beaverE mId).isNone &&
      !sS.hyb.p1.aborted mId &&
      allNat (fun j => sS.hyb.p1.check2Ok mId j == some true) (mulCheckReps κ)) = true
  · have ⟨⟨⟨hm, hbeN⟩, _⟩, hallC2⟩ :
        ((mId < cap κ ∧ sS.hyb.p1.beaverE mId = none) ∧ sS.hyb.p1.aborted mId = false) ∧
          allNat (fun j => sS.hyb.p1.check2Ok mId j == some true) (mulCheckReps κ) = true := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
    have hc2All : ∀ k < mulCheckReps κ, sS.hyb.p1.check2Ok mId k = some true := fun k hk =>
      beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallC2 k hk)
    have hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true :=
      (hs.check1Imp 0 (hs.check2Imp 0 (hc2All 0 (by simp [mulCheckReps]))).1).2.1
    obtain ⟨sp, hreqS, hpop, hbad⟩ := hs.barrierPop hall
    have hreqF : (sF.mulSlots mId).req 1 = some sp := hs.reqSim sp hreqS
    have hidB : sp.idB < cap κ := by
      have := (hs.req1Bounds sp hreqF).2
      simp only [MulSpec.inBounds, decide_eq_true_eq] at this
      exact this.2.1
    have hhiSome : ∃ jStar, c0HonestIdx (cap κ) κ sS mId = some jStar := by
      cases hh : c0HonestIdx (cap κ) κ sS mId with
      | some jStar => exact ⟨jStar, rfl⟩
      | none =>
        obtain ⟨k, hk, hbf⟩ := hbad hh
        have hbt := (hs.check2Imp k (hc2All k hk)).2 sp hreqS
        rw [hbt] at hbf
        cases hbf
    rcases hhiSome with ⟨jStar, hhi⟩
    have hjS : jStar < mulCheckReps κ := (c0HonestIdx_some_imp hreqS hhi).1
    cases hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB with
    | none =>
      refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, hreqS, ↓reduceIte]
        rw [simEval_qIdealHComBack_bind simOutTag]
        simp only [backdoor_queryCommit_beq_isSome, hb, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1, simEval_pure]
        rfl
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg,
          hreqF, hb]
        exact realOuterEval_pure _ _ _
    | some b =>
      let sS' : Bool → HComMulSimState := fun e =>
        { sS with
          hyb := { sS.hyb with p1 := { sS.hyb.p1 with
            beaverE := Function.update sS.hyb.p1.beaverE mId (some e) } }
          hcom := sS.hcom.setOpened 1 (linE (cap κ) κ mId sp.idB) e }
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.openE mId))))).run (sS, sF)) =
          unifBool.eval.bind fun e => PMF.pure (.inr (.inl .ack), (sS' e, sF)) := by
        erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, hreqS, ↓reduceIte]
        rw [simEval_qIdealHComBack_bind simOutTag]
        simp only [backdoor_queryCommit_beq_isSome, hb, Option.isSome_some, ↓reduceIte,
          (hcomAnd_stepBackdoor_snd_query _).1]
        rw [simEval_sample_bind simOutTag]
        congr 1
        funext e
        exact simEval_pure simOutTag _ _
      let oth := xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false
      let L := c0LensChoice (cap κ) κ ⟨mId, hm⟩ ⟨jStar, hjS⟩
      have hhi' : ∀ e, c0HonestIdx (cap κ) κ (sS' e) mId = some jStar := fun e => by
        have hb0 : (sS.hcom.setOpened 1 (linE (cap κ) κ mId sp.idB) e).hcom.bank 0 =
            sS.hcom.hcom.bank 0 := setOpened_bank_other sS.hcom 1 _ _
        simp only [c0HonestIdx, sS', c0SessHonest, c0BranchOk, c0BaseOk, c0MaskOk,
          c0BitR, c0BitMaskR, c0BitMaskU, hb0]
        exact hhi
      have heffMatch : ∀ ω, c0Eff (cap κ) κ (sS' (L.get ω ^^ (b ^^ oth))) sF ω =
          c0Eff (cap κ) κ sS sF ω := fun ω => by
        have hc : ∀ m k, c0EffC (cap κ) κ (sS' (L.get ω ^^ (b ^^ oth))) sF ω m k =
            c0EffC (cap κ) κ sS sF ω m k := fun m k => by
          by_cases hmm : m = mId
          · subst hmm
            dsimp only [c0EffC]
            by_cases hk : k < mulCheckReps κ
            · simp only [hm, hk, ↓reduceDIte, sS', hall, ↓reduceIte, hhi', hhi, hbeN, hreqS,
                Function.update_self, hb, Option.getD_some]
              by_cases hkj : k = jStar
              · subst hkj
                simp only [↓reduceIte]
                change ((ω ⟨m, hm⟩ ⟨k, hk⟩ ^^ (b ^^ oth)) ^^ (b ^^ oth)) = ω ⟨m, hm⟩ ⟨k, hk⟩
                cases ω ⟨m, hm⟩ ⟨k, hk⟩ <;> cases b <;> cases oth <;> rfl
              · simp [hkj]
            · simp [hm, hk]
          · exact ((hInv.sess m).eff_eq_of_ext (sS' := sS' _) (sF' := sF) rfl rfl rfl rfl
              (Function.update_of_ne hmm _ _)
              (by
                dsimp only [sS']
                rw [show (sS.hcom.setOpened 1 _ _).hcom.bank 0 =
                  sS.hcom.hcom.bank 0 from setOpened_bank_other sS.hcom 1 _ _]
                exact OptExt.refl _)
              (OptExt.refl _) (OptExt.refl _) ω).1 k
        ext m k t <;> first | rfl | exact hc m k | simp [c0Eff, c0EffV, sS', hc m k]
      have heffIndep : ∀ e ω x,
          c0Eff (cap κ) κ (sS' e) sF (L.set ω x) = c0Eff (cap κ) κ (sS' e) sF ω := fun e ω x => by
        have hc : ∀ m k, c0EffC (cap κ) κ (sS' e) sF (L.set ω x) m k =
            c0EffC (cap κ) κ (sS' e) sF ω m k := fun m k => by
          dsimp only [c0EffC]
          by_cases hm' : m < cap κ
          · by_cases hk : k < mulCheckReps κ
            · by_cases hmm : m = mId
              · subst hmm
                simp only [hm', hk, ↓reduceDIte, sS', hall, ↓reduceIte, hhi', Function.update_self,
                  hreqS]
              · have hω : (L.set ω x) ⟨m, hm'⟩ = ω ⟨m, hm'⟩ :=
                  Function.update_of_ne (fun he => hmm (congrArg Fin.val he)) _ _
                simp only [hm', hk, ↓reduceDIte, hω]
            · simp [hm', hk]
          · simp [hm']
        ext m k t <;> first | rfl | exact hc m k | simp [c0Eff, c0EffV, hc m k]
      have hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C)
          (.inr (.inr (.outer (.openE mId)))) (sS, sF) := by
        dsimp only [KernelStepEq, c0Kernel, mkKernel]
        erw [hsim, PMF.bind_map, PMF.bind_bind unifBool.eval]
        have hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer (.openE mId))))).run
            (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
            PMF.pure (.inr (.inl .ack),
              mkRealState (cap κ) κ C (sS' (L.get ω ^^ (b ^^ oth))) sF
                (c0Eff (cap κ) κ (sS' (L.get ω ^^ (b ^^ oth))) sF ω)) := fun ω => by
          set ef := c0Eff (cap κ) κ sS sF ω
          have hjv : c0EffC (cap κ) κ sS sF ω mId jStar = L.get ω := by
            simp [c0EffC, hm, hjS, hall, hhi, hbeN, L, c0LensChoice,
              StateLens.comp, StateLens.funUpdate]
          have hval : (b ^^ xorRange (ef.c mId) (mulCheckReps κ)) = (L.get ω ^^ (b ^^ oth)) := by
            dsimp only [ef, c0Eff, oth]
            rw [c0_xorRange_effC_split (sF := sF) hm hjS hall hhi ω, hjv]
            cases b <;> cases L.get ω <;>
              cases (xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false) <;> rfl
          have hp1C : p1XorC (mkP1 κ sS.hyb.p1 sF ef) mId (mulCheckReps κ) =
              xorRange (ef.c mId) (mulCheckReps κ) :=
            c0_p1XorC_eq ef fun k hk => by
              rcases hpop k hk with ⟨_, hck, _⟩
              simp [hck]
          erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
            hreqF, hb]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _), realOuterEval_pure]
          dsimp only
          have hCBit : ∀ k < mulCheckReps κ,
              ((sS.hcom.hcom.bank 1).bits (slotChoiceC (cap κ) κ mId k)).isSome = true :=
            fun k hk => by
              rcases hpop k hk with ⟨_, _, _, hcB, _⟩
              simp [hcB]
          have hcomE : ((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
              (ef.aux (cap κ) κ)).hcom.bank 1).allCommitted (linE (cap κ) κ mId sp.idB) = true :=
            c0_linE_allCommitted (fun k hk => by
                rw [splitHCom_bits_aux_some h1 (c_le_slotChoiceC _ _ _ _) (hCBit k hk)]
                rfl)
              (by
                rw [splitHCom_bits_user_honest h1 hidB, hb]
                rfl)
          have hxorE : xorBits ((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom
              sF.hcomAnd (ef.aux (cap κ) κ)).hcom.bank 1).bits (linE (cap κ) κ mId sp.idB) =
              (L.get ω ^^ (b ^^ oth)) := by
            rw [xorBits_linE, splitHCom_bits_user_honest h1 hidB, hb, Option.getD_some,
              c0_splitHCom_xorRange_choiceC h1 ef hCBit, Bool.xor_comm, hval]
          rw [stepInput_openLin_eq_setOpened hcomE hxorE,
            splitHCom_setOpened_aux _ _ _ (linE_not_user _ _ _ _), heffMatch ω]
          have hpc : (b ^^ p1XorC (mkP1 κ sS.hyb.p1 sF ef) mId (mulCheckReps κ)) =
              (L.get ω ^^ (b ^^ oth)) := by rw [hp1C, hval]
          dsimp only [sS', mkP1] at hpc ⊢
          rw [hpc]
        simp only [Function.comp_def, hreal]
        erw [uniform_expose_xor_unifBool L (fun _ => b ^^ oth) (fun _ _ => rfl)
          (fun e ω => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
            mkRealState (cap κ) κ C (sS' e) sF (c0Eff (cap κ) κ (sS' e) sF ω)))
          fun e ω x => congrArg (fun ef => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
            mkRealState (cap κ) κ C (sS' e) sF ef)) (heffIndep e ω x)]
        congr 1
        funext e
        erw [PMF.pure_bind, PMF.map_comp]
        rfl
      refine c0Step_of_exact hex fun y hy => ?_
      erw [hsim, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨e, _, hy⟩
      erw [PMF.mem_support_pure_iff] at hy
      subst hy
      refine ⟨c0_inv_setOpened1 hInv hInv.corruptEq (hInv.hcom.setOpenedS_honest h1 _ _)
        (OptExt.refl _) rfl rfl
        (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
          rfl, rfl, rfl⟩)
        (fun _ _ => rfl) fun hfr => { hfr with
          beaverEImp := fun _ _ => ⟨hallC2, (hhi' e).symm ▸ rfl, fun sp' h' => by
            cases hreqS.symm.trans h'
            simp [hb]⟩
          beaverVSome := fun hv => by
            rcases hs.beaverVSome hv with ⟨_, _, _, _, _, _, he, _⟩
            cases hbeN.symm.trans he }, le_rfl⟩
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg,
        Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Honest party-`1` action 8: `commitV` -/

private theorem c0_beaver_share_eq {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {e a b d : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hreqS : sS.hyb.p1.req mId = some sp)
    (hbe : sS.hyb.p1.beaverE mId = some e) (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : d = (c0BitR c κ sS.hcom mId ^^ a)) (ω : C0CoinSpace c κ) :
    let ef := c0Eff c κ sS sF ω
    (xorRange (fun k => ef.rV mId k 0) (mulCheckReps κ) ^^
      (d && xorRange (ef.c mId) (mulCheckReps κ))) =
      (c0ExtractU c κ sS.hcom mId e d ^^ (a && b)) := by
  dsimp only
  have hs := hInv.sess mId
  have hall := hs.allReady_of_beaverE hbe
  obtain ⟨hallC2, hhiS, _⟩ := hs.beaverEImp e hbe
  rcases Option.isSome_iff_exists.mp hhiS with ⟨jStar, hhi⟩
  obtain ⟨hjS, hsh⟩ := c0HonestIdx_some_imp hreqS hhi
  set R0 := c0BitR c κ sS.hcom mId
  set U0 := xorRange (fun k => c0BitMaskU c κ sS.hcom mId k 0) (mulCheckReps κ)
  set C1 := xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ)
  set V1 := xorRange (fun k => c0EffV c κ sS sF ω mId k 0) (mulCheckReps κ)
  have hcorr : (U0 ^^ V1) = (R0 && C1) := by
    rw [← xorRange_xor, ← xorRange_and_left]
    refine xorRange_congr fun k hk => ?_
    have hrvK := (hs.readyImp k ((allNat_eq_true_iff _ _).mp hall k hk)).1
    have hbaseK : c0BaseOk c κ sS.hcom sS.ot sp mId k (c0EffC c κ sS sF ω mId k) = true := by
      by_cases hkj : k = jStar
      · subst hkj
        exact (c0BranchOk_parts (c0SessHonest_branch hsh _)).1
      · have hck : c0EffC c κ sS sF ω mId k = (sS.hyb.p1.choice mId k).getD false := by
          simp [c0EffC, hm, hk, hall, hhi, hkj]
        rw [hck]
        have hc2 := beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallC2 k hk)
        exact (c0BranchOk_parts ((hs.check2Imp k hc2).2 sp hreqS)).1
    have hv : c0EffV c κ sS sF ω mId k 0 =
        (c0BitMaskU c κ sS.hcom mId k 0 ^^ (c0EffC c κ sS sF ω mId k && R0)) := by
      simp only [c0EffV, hrvK, ↓reduceIte, hreqS]
      exact beq_iff_eq.mp hbaseK
    rw [hv]
    cases c0BitMaskU c κ sS.hcom mId k 0 <;> cases c0EffC c κ sS sF ω mId k <;>
      cases R0 <;> rfl
  have heEq : e = (b ^^ C1) := by
    have hsp := c0_xorRange_effC_split (sF := sF) hm hjS hall hhi ω
    have hjv : c0EffC c κ sS sF ω mId jStar =
        (e ^^ (b ^^ xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false)) := by
      simp [c0EffC, hm, hjS, hall, hhi, hbe, hreqS, hb]
    change e = (b ^^ xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ))
    rw [hsp, hjv]
    cases e <;> cases b <;>
      cases (xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false) <;> rfl
  have hdEq : d = (a ^^ R0) := hd.trans (Bool.xor_comm R0 a)
  have hbc := beaver_complete (a := a) (b := b) hcorr
  dsimp only at hbc
  rw [← hdEq, ← heEq] at hbc
  change (V1 ^^ (d && C1)) = ((((U0 ^^ (e && R0)) ^^ (d && e))) ^^ (a && b))
  rw [← hbc]
  cases ((U0 ^^ (e && R0)) ^^ (d && e)) <;> cases (V1 ^^ (d && C1)) <;> rfl

private theorem c0_step_commitV {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.commitV mId)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.beaverV mId).isNone &&
      !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨hm, hbvN⟩, _⟩ : (mId < cap κ ∧ sS.hyb.p1.beaverV mId = none) ∧
        sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hbe : sS.hyb.p1.beaverE mId with
    | none =>
      refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, hbe, ↓reduceIte]
        cases sS.hyb.p1.req mId <;> exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hbe]
        cases (sF.mulSlots mId).req 1 <;> exact realOuterEval_pure _ _ _
    | some e =>
      have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
      have hall := hs.allReady_of_beaverE hbe
      obtain ⟨sp, hreqS, hpop, _⟩ := hs.barrierPop hall
      have hreqF : (sF.mulSlots mId).req 1 = some sp := hs.reqSim sp hreqS
      have hspB : sp.inBounds (cap κ) = true := (hs.req1Bounds sp hreqF).2
      have ⟨hidA, _, _, hidV, _, _⟩ : sp.idA < cap κ ∧ sp.idB < cap κ ∧ sp.idU < cap κ ∧
          sp.idV < cap κ ∧ sp.idU ≠ sp.idA ∧ sp.idV ≠ sp.idB := by
        simpa [MulSpec.inBounds] using hspB
      rcases Option.isSome_iff_exists.mp ((hs.beaverEImp e hbe).2.2 sp hreqS) with ⟨b, hb⟩
      cases hbitV : (sF.hcomAnd.hcom.bank 1).bits sp.idV with
      | some _ =>
        refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, ↓reduceIte]
          rw [simEval_qIdealHComBack_bind simOutTag]
          simp only [bne, backdoor_queryCommit_beq_isSome, hbitV, Option.isSome_some, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1, simEval_pure]
          rfl
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
            Option.isNone_map, hg, hreqF, hbe, hbitV, Option.isNone_some, Bool.false_eq_true]
          exact realOuterEval_pure _ _ _
      | none =>
        rcases queryOpen_cases sS.hcom 1 (linD (cap κ) κ mId sp.idA) with hod | hod | ⟨d, hod⟩
        · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
          · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
            simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, ↓reduceIte]
            rw [simEval_qIdealHComBack_bind simOutTag]
            simp only [bne, backdoor_queryCommit_beq_isSome, hbitV, Option.isSome_none,
              Bool.not_false, ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1, hod,
              simEval_pure]
            rfl
          · erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
              Option.isNone_map, hg, hreqF, hbe, hbitV, Option.isNone_none]
            rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linD_not_user _ _ _ _), hod]
            exact realOuterEval_pure _ _ _
        · refine c0_step_p1_abort h0 h1 hInv hm (hs.deliv_false_of_beaverV_none hbvN) ?_ fun ω => ?_
          · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
            simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, ↓reduceIte]
            rw [simEval_qIdealHComBack_bind simOutTag]
            simp only [bne, backdoor_queryCommit_beq_isSome, hbitV, Option.isSome_none,
              Bool.not_false, ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1, hod]
            rfl
          · erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
              Option.isNone_map, hg, hreqF, hbe, hbitV, Option.isNone_none]
            rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linD_not_user _ _ _ _), hod,
              realOuterEval_pure]
            rfl
        · obtain ⟨a, ha, hdEq⟩ := c0_linD_opened_sound h0 hInv hod
          have haF : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a :=
            (hInv.hcom.corruptBits 0 h0 sp.idA hidA).symm.trans ha
          obtain ⟨hr0N, hshN⟩ := hs.beaverVNone hbvN
          let uStar := c0ExtractU (cap κ) κ sS.hcom mId e d
          let vStar := uStar ^^ (a && b)
          let sl' : MulSlot := { sF.mulSlots mId with
            req := Function.update (sF.mulSlots mId).req 0 (some sp)
            shares := some (uStar, vStar)
            outCommitted := Function.update (sF.mulSlots mId).outCommitted 1 true }
          let sF' := (sF.setMul mId sl').setBankBit 1 sp.idV vStar
          let sS' := { sS with
            hyb := { sS.hyb with p1 := { sS.hyb.p1 with
              beaverV := Function.update sS.hyb.p1.beaverV mId (some false) } }
            hcom := sS.hcom.setOpened 1 (linCheckV (cap κ) κ mId sp.idV d) false }
          have hb0Eq : sS'.hcom.hcom.bank 0 = sS.hcom.hcom.bank 0 :=
            setOpened_bank_other sS.hcom 1 _ _
          have hb1FExt : OptExt (sF.hcomAnd.hcom.bank 1).bits
              (sF'.hcomAnd.hcom.bank 1).bits := by
            dsimp only [sF', HComMulState.setBankBit, HComMulState.setMul]
            rw [Function.update_self]
            exact OptExt.update_of_none hbitV vStar
          have hosN : sS.hyb.p1.outShare mId = none := by
            cases ho : sS.hyb.p1.outShare mId with
            | none => rfl
            | some _ => simpa [hbvN] using hs.outImp (by simp [ho])
          refine c0Step_det (s' := (sS', sF')) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ le_rfl
          · have hcap0 : (sF.hcomAnd.hcom.bank 0).cap = cap κ := hInv.hcom.capF 0
            have hcor : sF.corrupt = C := hInv.corruptEq
            have hCne : C ≠ ∅ := fun he => by simp [he] at h0
            erw [closeEval_sim_outer cap κ C _ sS sF rfl]
            simp only [hComMulSimNetP1, h1, h0, hg, hreqS, hbe, ↓reduceIte]
            rw [simEval_qIdealHComBack_bind simOutTag]
            simp only [bne, backdoor_queryCommit_beq_isSome, hbitV, Option.isSome_none,
              Bool.not_false, ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1, hod]
            rw [simEval_qIdealParty_bind simOutTag h0]
            simp only [HComMulState.stepInput, HComMulState.cap, hcap0, hm, hspB,
              hr0N, Option.isNone_none, decide_true, Bool.and_self, ↓reduceIte]
            rw [simEval_qIdealBack_bind simOutTag]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [HComMulState.stepBackdoor, HComMulState.setMul, HComMulState.cap,
              hcap0, hm, Function.update_self, hshN, Option.isNone_none,
              Function.update_of_ne h10, hreqF, haF, hb, hCne,
              HComMulState.corruptMulShares, hcor, h0, ↓reduceIte,
              Function.update_idem, ProbComp.eval_pure, PMF.pure_bind]
            rw [simEval_qIdealBack_bind simOutTag]
            simp only [HComMulState.stepBackdoor, HComMulState.cap, hcap0, hm,
              Function.update_self, Function.update_idem, show (1 : Fin 2) ≠ 0 by decide,
              ↓reduceIte, hbitV, ProbComp.eval_pure, PMF.pure_bind, simEval_pure, sS', sF', sl',
              HComMulState.setBankBit, HComMulState.setMul, hcor]
            rfl
          · set ef := c0Eff (cap κ) κ sS sF ω
            have hCBit : ∀ k < mulCheckReps κ,
                ((sS.hcom.hcom.bank 1).bits (slotChoiceC (cap κ) κ mId k)).isSome = true :=
              fun k hk => by
              rcases hpop k hk with ⟨_, _, _, hcB, _⟩
              simp [hcB]
            have hVBit : ∀ k < mulCheckReps κ,
                ((sS.hcom.hcom.bank 1).bits (slotRecvV (cap κ) κ mId k 0)).isSome = true :=
              fun k hk => by
                rcases hpop k hk with ⟨_, _, _, _, hvB⟩
                simp [hvB 0 (by simp [mulOTLen])]
            have hshEq := c0_beaver_share_eq hInv hm hreqS hbe hb hdEq ω
            have hvEq : (p1XorV (mkP1 κ sS.hyb.p1 sF ef) mId (mulCheckReps κ) ^^
                (d && p1XorC (mkP1 κ sS.hyb.p1 sF ef) mId (mulCheckReps κ))) = vStar := by
              rw [c0_p1XorV_eq ef (fun k hk => by
                rcases hpop k hk with ⟨_, _, hr, _⟩
                simp [hr]),
                c0_p1XorC_eq ef (fun k hk => by
                  rcases hpop k hk with ⟨_, hc, _⟩
                  simp [hc])]
              exact hshEq
            erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
              Option.isNone_map, hg, hreqF, hbe, hbitV, Option.isNone_none]
            rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linD_not_user _ _ _ _), hod]
            dsimp only
            rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
              realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _), realOuterEval_pure]
            dsimp only [mkP1] at hvEq ⊢
            rw [hvEq]
            rw [splitHCom_commit_user_honest hInv.hcom.leCap (ef.aux (cap κ) κ) h1 hidV hbitV
              vStar]
            have heff : c0Eff (cap κ) κ sS' sF' ω = ef :=
              hInv.eff_eq_of_ext (sS' := sS') (sF' := sF') rfl rfl rfl rfl rfl
                (by
                  rw [hb0Eq]
                  exact OptExt.refl _) hb1FExt (OptExt.refl _) ω
            rw [c0_splitHCom_openLin_checkV h1 ef d vStar hidV hVBit hCBit hshEq,
              splitHCom_setOpened_aux _ _ _ (linCheckV_not_user _ _ _ _ _), heff]
            refine congrArg PMF.pure (Prod.ext rfl
              (Prod.ext (congrArg (HComMulHybridState.mk sS.hyb.p0) ?_) rfl))
            dsimp only [sS', sF', HComMulState.setBankBit, HComMulState.setMul, sl']
            congr 1 <;> funext m <;> by_cases hmm : m = mId <;> simp [hmm, hosN]
          · exact c0_inv_setOpened1 hInv hInv.corruptEq
              ((hInv.hcom.setBitF_honest h1 hidV vStar).setOpenedS_honest h1 _ _) hb1FExt rfl rfl
              (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                Function.update_of_ne hmm _ _, rfl, rfl⟩)
              (fun _ hmm => by simp [sF', HComMulState.setBankBit, HComMulState.setMul, hmm])
              fun hfr => { hfr with
                req1Bounds := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using
                    hfr.req1Bounds
                reqSim := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using hfr.reqSim
                beaverVNone := fun h => by simp at h
                beaverVSome := fun _ => ⟨sp, e, a, uStar, vStar, hreqS, hbe,
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul, sl'],
                  by
                    dsimp only
                    rw [hb0Eq]
                    exact ha,
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul, sl'],
                  by
                    dsimp only [uStar, c0ExtractU, c0BitR, c0BitMaskU] at hdEq ⊢
                    rw [show (sS.hcom.setOpened 1 (linCheckV (cap κ) κ mId sp.idV d)
                        false).hcom.bank 0 = sS.hcom.hcom.bank 0 from hb0Eq, hdEq],
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul],
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul, sl']⟩
                outImp := fun _ => by simp
                delivEq := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using hfr.delivEq
                abortEq := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using
                    hfr.abortEq }
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
        Option.isNone_map, hg, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Honest party-`1` actions 9 & 10: `finish1` and `abortParty` -/

private theorem c0_step_finish1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.finish1 mId)))) (sS, sF) := by
  have hcap : sF.cap = cap κ := hInv.hcom.capF 0
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.outShare mId).isNone &&
      !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨hm, hosN⟩, habF⟩ : (mId < cap κ ∧ sS.hyb.p1.outShare mId = none) ∧
        sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
    have hdF : (sF.mulSlots mId).delivered 1 = false := by
      rw [← hs.delivEq, hosN]
      rfl
    have habFF : (sF.mulSlots mId).aborted 1 = false := hs.abortEq.symm.trans habF
    cases hbv : sS.hyb.p1.beaverV mId with
    | none =>
      refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, hbv, ↓reduceIte]
        cases sS.hyb.p1.req mId <;> cases sS.hyb.p1.beaverE mId <;> exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hbv, Option.map_none]
        cases (sF.mulSlots mId).req 1 <;> cases sS.hyb.p1.beaverE mId <;>
          exact realOuterEval_pure _ _ _
    | some vSim =>
      rcases hs.beaverVSome (by simp [hbv]) with
        ⟨sp, e, a, u, v, hreqS, hbe, hr0, ha, hsh, huEq, hvF, hoc1⟩
      have hreqF : (sF.mulSlots mId).req 1 = some sp := hs.reqSim sp hreqS
      have hidU : sp.idU < cap κ := by
        have := (hs.req1Bounds sp hreqF).2
        simp only [MulSpec.inBounds, decide_eq_true_eq] at this
        exact this.2.2.1
      let lD := linD (cap κ) κ mId sp.idA
      let lU := linCheckU (cap κ) κ mId sp.idU e
      let od := (sS.hcom.stepInput 1 (.queryOpen lD)).1
      let ou := (sS.hcom.stepInput 1 (.queryOpen lU)).1
      have hAbort :
          (od = some .aborted ∨ (od = none ∧ ou = some .aborted) ∨
            (∃ d, od = some (.openedLin lD d) ∧ ou = some .aborted) ∨
            (∃ d w, od = some (.openedLin lD d) ∧ ou = some (.openedLin lU w) ∧
              (w == (d && e)) = false)) →
          C0Step cap κ C (.inr (.inr (.outer (.finish1 mId)))) (sS, sF) := fun hcond => by
        dsimp only [od, ou, lD, lU] at hcond
        refine c0_step_p1_abort h0 h1 hInv hm hdF ?_ fun ω => ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, ↓reduceIte]
          rcases hcond with h | ⟨hd, hu⟩ | ⟨d, hd, hu⟩ | ⟨d, w, hd, hu, hne⟩ <;>
            (
              simp only [*, Bool.false_eq_true, ↓reduceIte]
              rfl)
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
            Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some]
          rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linD_not_user _ _ _ _)]
          dsimp only
          rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linCheckU_not_user _ _ _ _ _)]
          rcases hcond with h | ⟨hd, hu⟩ | ⟨d, hd, hu⟩ | ⟨d, w, hd, hu, hne⟩ <;>
            (
              simp only [*, Bool.false_eq_true, ↓reduceIte, realOuterEval_pure]
              rfl)
      have hNoop :
          ((od = none ∧ ou = none) ∨
            (∃ w, od = none ∧ ou = some (.openedLin lU w)) ∨
            (∃ d, od = some (.openedLin lD d) ∧ ou = none)) →
          C0Step cap κ C (.inr (.inr (.outer (.finish1 mId)))) (sS, sF) := fun hcond => by
        dsimp only [od, ou, lD, lU] at hcond
        refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, ↓reduceIte]
          rcases hcond with ⟨hd, hu⟩ | ⟨w, hd, hu⟩ | ⟨d, hd, hu⟩ <;>
            (
              simp only [hd, hu]
              exact simEval_pure simOutTag _ _)
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
            Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some]
          rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linD_not_user _ _ _ _)]
          dsimp only
          rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linCheckU_not_user _ _ _ _ _)]
          rcases hcond with ⟨hd, hu⟩ | ⟨w, hd, hu⟩ | ⟨d, hd, hu⟩ <;>
            (
              simp only [hd, hu]
              exact realOuterEval_pure _ _ _)
      rcases queryOpen_cases sS.hcom 1 lD with hod | hod | ⟨d, hod⟩
      · rcases queryOpen_cases sS.hcom 1 lU with hou | hou | ⟨w, hou⟩
        · exact hNoop (Or.inl ⟨hod, hou⟩)
        · exact hAbort (Or.inr (Or.inl ⟨hod, hou⟩))
        · exact hNoop (Or.inr (Or.inl ⟨w, hod, hou⟩))
      · exact hAbort (Or.inl hod)
      · rcases queryOpen_cases sS.hcom 1 lU with hou | hou | ⟨w, hou⟩
        · exact hNoop (Or.inr (Or.inr ⟨d, hod, hou⟩))
        · exact hAbort (Or.inr (Or.inr (Or.inl ⟨d, hod, hou⟩)))
        · by_cases hw : w = (d && e)
          · obtain ⟨a', ha', hdEq⟩ := c0_linD_opened_sound h0 hInv hod
            cases Option.some.inj (ha'.symm.trans ha)
            obtain ⟨hcomU, hxorU⟩ := hInv.hcom.corruptOpenSound 0 h0 _ _
              (queryOpen_eq_openedLin_imp hou)
            rcases Option.isSome_iff_exists.mp
                ((allCommitted_eq_true_iff _ _).mp hcomU sp.idU (by simp [lU, linCheckU])) with
              ⟨u0, hu0⟩
            have hu0Eq : u0 = u := by
              dsimp only [lU] at hxorU
              rw [xorBits_linCheckU, hu0, Option.getD_some, hw, hdEq] at hxorU
              rw [huEq]
              dsimp only [c0ExtractU, c0BitR, c0BitMaskU] at hxorU ⊢
              rw [← hxorU]
              set t := (xorRange (fun j => ((sS.hcom.hcom.bank 0).bits
                (slotMaskU (cap κ) κ mId j 0)).getD false) (mulCheckReps κ) ^^
                (e && ((sS.hcom.hcom.bank 0).bits (slotR (cap κ) κ mId)).getD false))
              cases t <;> cases u0 <;> rfl
            have huF : (sF.hcomAnd.hcom.bank 0).bits sp.idU = some u := by
              rw [← hInv.hcom.corruptBits 0 h0 sp.idU hidU, hu0, hu0Eq]
            let sS' := { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
              outShare := Function.update sS.hyb.p1.outShare mId (some vSim) } } }
            let sF' := sF.deliverF mId 1
            have ⟨hcor', hhcom', hreq', hsh', hoc', hab'⟩ := deliverF_fields sF mId 1
            have hhcomInv : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C
                sS.hcom sF'.hcomAnd := by
              rw [hhcom']
              exact hInv.hcom
            have hb1Ext :
                OptExt (sF.hcomAnd.hcom.bank 1).bits (sF'.hcomAnd.hcom.bank 1).bits := by
              rw [hhcom']
              exact OptExt.refl _
            dsimp only [lD, lU] at hod hou
            refine c0Step_det (s' := (sS', sF')) (r := .inr (.inl .ack))
              ?_ (fun ω => ?_) ?_ le_rfl
            · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
              simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, hod, hou, hw,
                beq_self_eq_true, ↓reduceIte]
              have hcor : sF.corrupt = C := hInv.corruptEq
              rw [simEval_qIdealBack_bind simOutTag,
                stepBackdoor_deliverMul_eq (hcap ▸ hm) habFF hr0 hsh
                  (Or.inl (hcor ▸ h0)) (Or.inr hoc1) huF hvF,
                ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
            · erw [closeEval_real_outer]
              simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
                Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some]
              rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linD_not_user _ _ _ _)]
              dsimp only
              rw [realOuterEval_queryOpen_aux h1 hInv.hcom (linCheckU_not_user _ _ _ _ _)]
              simp only [hod, hou, hw, beq_self_eq_true, ↓reduceIte, realOuterEval_pure]
              have hc0Eff : c0Eff (cap κ) κ sS' sF' ω = c0Eff (cap κ) κ sS sF ω :=
                hInv.eff_eq_of_ext rfl rfl rfl rfl rfl (OptExt.refl _) hb1Ext (OptExt.refl _) ω
              rw [hc0Eff]
              dsimp only [sS', sF']
              simp only [hhcom', hreq', hsh']
              refine congrArg PMF.pure (Prod.ext rfl
                (Prod.ext (congrArg (HComMulHybridState.mk sS.hyb.p0) ?_) rfl))
              congr 1
              funext m
              by_cases hmm : m = mId <;> simp [hmm]
            · refine ⟨hcor'.trans hInv.corruptEq, hhcomInv,
                ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩,
                hInv.bank1Supp, fun m => ?_⟩
              by_cases hmm : m = mId
              · subst hmm
                exact { hs with
                  req1Bounds := by simpa [sF', hreq'] using hs.req1Bounds
                  reqSim := by simpa [sF', hreq'] using hs.reqSim
                  beaverEImp := by simpa [sS', sF', hhcom', c0HonestIdx] using hs.beaverEImp
                  beaverVNone := by simpa [sF', hreq', hsh'] using hs.beaverVNone
                  beaverVSome := by simpa [sF', hhcom', hreq', hsh', hoc'] using hs.beaverVSome
                  outImp := fun _ => by simp [sS', hbv]
                  delivEq := by simp [sS', sF', deliverF_delivered]
                  abortEq := by simpa [sF', hab'] using hs.abortEq }
              · have hmEq : sF'.mulSlots m = sF.mulSlots m := by
                  have hdel : (sF'.mulSlots m).delivered = (sF.mulSlots m).delivered :=
                    funext fun j => by simp [sF', deliverF_delivered, hmm]
                  change MulSlot.mk (sF'.mulSlots m).req (sF'.mulSlots m).shares
                    (sF'.mulSlots m).outCommitted (sF'.mulSlots m).delivered
                    (sF'.mulSlots m).aborted = _
                  rw [hreq' m, hsh' m, hoc' m, hdel, hab' m]
                exact (hInv.sess m).frame
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    Function.update_of_ne hmm _ _, rfl⟩
                  hmEq
                  (OptExt.refl _) hb1Ext (OptExt.refl _)
                  (fun _ _ => rfl) (fun _ _ _ _ => rfl)
          · exact hAbort (Or.inr (Or.inr (Or.inr ⟨d, w, hod, hou, beq_eq_false_iff_ne.mpr hw⟩)))
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
        Option.isNone_map, hg, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

private theorem c0_step_abortParty1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.abortParty mId 1)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.outShare mId).isNone) = true
  · have ⟨hm, hosN⟩ : mId < cap κ ∧ sS.hyb.p1.outShare mId = none := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hdF : (sF.mulSlots mId).delivered 1 = false := by
      rw [← (hInv.sess mId).delivEq, hosN]
      rfl
    refine c0_step_p1_abort h0 h1 hInv hm hdF ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, ↓reduceIte]
      rfl
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
        Option.isNone_map, hg, realOuterEval_pure]
      rfl
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
        Option.isNone_map, hg, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Main corrupt-party-`0` statistical closeness theorem -/

/-- Statistical security of `hComMulProtocol cap` against a statically corrupt party `0`
(`0 ∈ C ∧ 1 ∉ C`), with error at most `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` against any environment. -/
theorem closeTo_exec_hComMul_corrupt0 (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    CloseTo (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval
      ((cap κ : ℝ≥0∞) * (κ + 2 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)) := by
  rw [eval_exec_hComMul_eq_eager]
  refine Machine.closeTo_eval_run_of_kernel (hComMulRealEager cap κ C)
    (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C)
    (C0Inv (cap κ) κ C) (c0Kernel (cap κ) κ C) (c0Budget (cap κ) κ) _ (Z κ z)
    (mkKernel_init cap κ C (c0Eff (cap κ) κ))
    (fun s hs => by
      erw [hComMul_sim_init_eval, PMF.mem_support_pure_iff] at hs
      subst hs
      exact ⟨C0Inv.init (cap κ) κ C, c0Budget_init_le (cap κ) κ _⟩)
    (fun q ⟨sS, sF⟩ k₁ k₂ hInv hIH => ?_)
  have hstep : C0Step cap κ C q (sS, sF) := by
    rcases q with ⟨i, x⟩ | nq
    · exact c0_step_inl h0 i x hInv
    · rcases nq with ⟨i, x⟩ | cq
      · exact c0_step_inr_inl i x hInv
      · cases cq with
        | sub idx subQ =>
          fin_cases idx
          · exact c0_step_sub0 h1 subQ hInv
          · exact c0_step_sub1 h1 subQ hInv
        | outer oq =>
          cases oq with
          | initR m => exact c0_step_p0_corrupt h0 _ hInv trivial
          | startOT0 m j => exact c0_step_p0_corrupt h0 _ hInv trivial
          | respondChal1 m j es => exact c0_step_p0_corrupt h0 _ hInv trivial
          | sendChal2 m j => exact c0_step_p0_corrupt h0 _ hInv trivial
          | verifyChal2 m j => exact c0_step_p0_corrupt h0 _ hInv trivial
          | openD m => exact c0_step_p0_corrupt h0 _ hInv trivial
          | commitU m => exact c0_step_p0_corrupt h0 _ hInv trivial
          | finish0 m => exact c0_step_p0_corrupt h0 _ hInv trivial
          | startOT1 m j => exact c0_step_startOT1 m j hInv
          | commitOT1 m j => exact c0_step_commitOT1 h0 m j hInv
          | check0Com m j => exact c0_step_check0Com h0 h1 m j hInv
          | sendChal1 m j => exact c0_step_sendChal1 h0 h1 m j hInv
          | verifyChal1 m j => exact c0_step_verifyChal1 h0 h1 m j hInv
          | respondChal2 m j es => exact c0_step_respondChal2 h0 h1 m j es hInv
          | openE m => exact c0_step_openE h0 h1 m hInv
          | commitV m => exact c0_step_commitV h0 h1 m hInv
          | finish1 m => exact c0_step_finish1 h0 h1 m hInv
          | abortParty m p =>
            have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
            rcases hp with rfl | rfl
            · exact c0_step_p0_corrupt h0 _ hInv trivial
            · exact c0_step_abortParty1 h0 h1 m hInv
  exact hstep k₁ k₂ hIH

end Cslib.Crypto.Protocols.UC
