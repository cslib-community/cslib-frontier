/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestP0
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# Both-Honest Party-`1` Outer Network Steps for `hComMulProtocol`

Proves `BHStepOk` for every party-`1` outer network action when both parties are honest
(`0 ∉ C ∧ 1 ∉ C`), symmetrically to `HComMulBothHonestP0.lean`.

## Main results

* `bh_step_startOT1`, `bh_step_commitOT1`, `bh_step_check0Com`, `bh_step_sendChal1`,
  `bh_step_verifyChal1`, `bh_step_respondChal2`, `bh_step_openE`, `bh_step_commitV`,
  `bh_step_finish1`, `bh_step_abort1`: both-honest `BHStepOk` theorems for all ten party-`1`
  outer network actions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability

/-! ### Party-`1` coin lens and shared helpers -/

private def bhLensChoice {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) Bool :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.choice, set := fun s f => { s with choice := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private theorem bhLensChoice_set_other {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensChoice m j).set ω b) m').rBit = (ω m').rBit ∧
    (((bhLensChoice m j).set ω b) m').u0 = (ω m').u0 ∧
    (((bhLensChoice m j).set ω b) m').r1 = (ω m').r1 ∧
    (((bhLensChoice m j).set ω b) m').r2 = (ω m').r2 ∧
    (((bhLensChoice m j).set ω b) m').u1 = (ω m').u1 ∧
    (((bhLensChoice m j).set ω b) m').u2 = (ω m').u2 := by
  dsimp only [bhLensChoice, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensChoice_set_choice {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensChoice m j).set ω b) m').choice =
      if m' = m then Function.update (ω m).choice j b else (ω m').choice := by
  dsimp only [bhLensChoice, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bh_bits_slotChoiceC {c κ m j : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (e : MulEff) (h1 : (1 : Fin 2) ∉ C) (hj : j < mulCheckReps κ)
    (hs : ((hS.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true) :
    ((splitHCom c (c + c * mulSlotStride κ) C hS hF (e.aux c κ)).hcom.bank 1).bits
      (slotChoiceC c κ m j) = some (e.c m j) := by
  rw [splitHCom_bits_aux_some h1 (c_le_slotChoiceC c κ m j) hs]
  exact congrArg some (decodeAuxBit1_slotChoiceC c κ m hj e.c e.rV)

private theorem bh_bits_slotRecvV {c κ m j t : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (e : MulEff) (h1 : (1 : Fin 2) ∉ C) (hj : j < mulCheckReps κ) (ht : t < mulOTLen κ)
    (hs : ((hS.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = true) :
    ((splitHCom c (c + c * mulSlotStride κ) C hS hF (e.aux c κ)).hcom.bank 1).bits
      (slotRecvV c κ m j t) = some (e.rV m j t) := by
  rw [splitHCom_bits_aux_some h1 (c_le_slotRecvV c κ m j t) hs]
  exact congrArg some (decodeAuxBit1_slotRecvV c κ m hj ht e.c e.rV)

private theorem bh_p1_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    (c1' c2' : ℕ → ℕ → Option Bool)
    (hc2 : ∀ m j, c2' m j = some true → sS.hyb.p1.check2Ok m j = some true)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = PMF.pure (.inr (.inl .ack),
      ({ sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
          check1Ok := c1', check2Ok := c2',
          aborted := Function.update sS.hyb.p1.aborted mId true } } },
        bhAbortF sF mId 1)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      let e := bhEff sS sF ω
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF e).1) (mkRealState (cap κ) κ C sS sF e).2 =
        PMF.pure (.inr (.inl .ack),
          (⟨mkP0 κ sS.hyb.p0 sF e,
            { mkP1 κ sS.hyb.p1 sF e with
              check1Ok := c1', check2Ok := c2',
              aborted := Function.update sS.hyb.p1.aborted mId true }⟩,
           (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
              (e.aux (cap κ) κ), splitOT κ C sS.ot e)))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have hsEq : bhAbortS sS mId 1 sS.hyb.p0.sessOk c1' c2' =
      { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
          check1Ok := c1', check2Ok := c2',
          aborted := Function.update sS.hyb.p1.aborted mId true } } } := by
    simp [bhAbortS]
  refine bh_outer_abort 1 h0 h1 hInv sS.hyb.p0.sessOk c1' c2' (fun _ _ h => h) hc2 hq
    (hsEq ▸ hsim) (fun ω => (hreal ω).trans ?_)
  simp [hsEq, mkRealState, mkP1, h0, h1]

private theorem bh_p1_req_of_choice {c κ m j : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF m) (hch : (sS.hyb.p1.choice m j).isSome = true) :
    ∃ sp, sS.hyb.p1.req m = some sp ∧ (sF.mulSlots m).req 1 = some sp := by
  obtain ⟨sp, hq⟩ := Option.isSome_iff_exists.mp (hs.choiceImp j hch).2
  exact ⟨sp, hq, hs.p1ReqSub sp hq⟩

private theorem bh_p1XorC_eq {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hchAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.choice mId j).isSome = true)
    (ω : BHCoinSpace c κ) :
    p1XorC (mkP1 κ sS.hyb.p1 sF (bhEff sS sF ω)) mId (mulCheckReps κ) =
      xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) :=
  xorRange_congr fun j hj => by
    obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.mp (hchAll j hj)
    simp only [mkP1, hch, Option.map_some, Option.getD_some, bhEff]

private theorem bh_p1XorV_eq {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true)
    (ω : BHCoinSpace c κ) :
    p1XorV (mkP1 κ sS.hyb.p1 sF (bhEff sS sF ω)) mId (mulCheckReps κ) =
      xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) :=
  xorRange_congr fun j hj => by
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (hrvAll j hj)
    simp only [mkP1, hvs, Option.map_some, Option.getD_some]
    exact MulEff.vList_getD (bhEff sS sF ω) κ mId j (Nat.succ_pos _)

private theorem bh_beaver_v_eq_u_xor_ab (u0 a b d e : Bool) :
    ((u0 ^^ ((a ^^ d) && (e ^^ b))) ^^ (d && (e ^^ b))) =
      (((u0 ^^ (e && (a ^^ d))) ^^ (d && e)) ^^ (a && b)) := by
  cases u0 <;> cases a <;> cases b <;> cases d <;> cases e <;> rfl

private theorem bh_mulCheck_eq (R r u0 ut ch e : Bool) :
    (ut ^^ (e && u0)) =
      (((ut ^^ (ch && r)) ^^ (e && (u0 ^^ (ch && R)))) ^^ ((r ^^ (e && R)) && ch)) := by
  cases R <;> cases r <;> cases u0 <;> cases ut <;> cases ch <;> cases e <;> rfl

private theorem bhEff_vList_eq {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    (ω : BHCoinSpace c κ) {m j : ℕ} (hm : m < c) (hj : j < mulCheckReps κ) :
    (if bhEffC sS sF ω m j then (bhEff sS sF ω).m1List κ m j
      else (bhEff sS sF ω).uList κ m j) = (bhEff sS sF ω).vList κ m j := by
  cases hch : bhEffC sS sF ω m j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine List.ext_getElem (by simp [MulEff.uList_length, MulEff.vList_length]) fun t _ _ => ?_
    simp only [MulEff.uList, MulEff.vList, List.getElem_ofFn, bhEff, bhEffRecvV, hch,
      Bool.false_and, Bool.xor_false]
    cases t with
    | zero => exact bhEff_mU_zero sS sF ω hm hj
    | succ k => rfl
  · simp only [↓reduceIte]
    refine List.ext_getElem (by simp [MulEff.m1List_length, MulEff.vList_length]) fun t _ _ => ?_
    simp only [MulEff.m1List, MulEff.uList, MulEff.rList, MulEff.vList, List.getElem_zipWith,
      List.getElem_ofFn, bhEff, bhEffRecvV, hch, Bool.true_and]
    cases t with
    | zero => simp [bhEff_mU_zero sS sF ω hm hj]
    | succ k => simp [List.getElem_cons_succ, List.getElem_ofFn]

private theorem bh_xor_v0_eq {c κ mId : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    (ω : BHCoinSpace c κ) :
    xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) =
      (xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^
        (bhEffR sS sF ω mId && xorRange (bhEffC sS sF ω mId) (mulCheckReps κ))) := by
  have h1 : xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) =
      xorRange (fun j => bhEffU0 sS sF ω mId j ^^
        (bhEffR sS sF ω mId && bhEffC sS sF ω mId j)) (mulCheckReps κ) :=
    xorRange_congr fun j _ => by simp [bhEffRecvV, Bool.and_comm]
  rw [h1, xorRange_xor, xorRange_and_left]

private theorem BHOpenSound.of_setOpenedB2Loop {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {hF : HComAndState} {eff : BHCoinSpace c κ → MulEff} (hno : ∀ i : Fin 2, i ∉ C)
    {es ys as : List Bool} :
    ∀ (n : ℕ) {hS : HComAndState}, BHOpenSound c κ C hS hF eff →
      (∀ t < n, ∀ ω,
        let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank 1
        b.allCommitted (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) = true ∧
          xorBits b.bits (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) =
            as.getD t false) →
      BHOpenSound c κ C (setOpenedB2Loop c κ mId j es ys as n hS) hF eff
  | 0, _, h, _ => h
  | k + 1, hS, h, hnew => by
    have hih := BHOpenSound.of_setOpenedB2Loop hno k h (fun t ht => hnew t (Nat.lt_succ_of_lt ht))
    have hb1 : ((setOpenedB2Loop c κ mId j es ys as k hS).hcom.bank 1).bits =
        (hS.hcom.bank 1).bits := (setOpenedB2Loop_bits_other c κ mId j es ys as k hS).1 1
    exact hih.setOpened hno 1 _ _ fun ω => by
      have hk := hnew k (Nat.lt_succ_self k) ω
      exact openSound_of_optExt (fun _ _ hw => by
        simpa [splitHCom, hno 1, splitBank, hb1] using hw) hk.1 hk.2

private theorem setOpenedB2Loop_opened_of_has_user {c κ mId j : ℕ} {es ys as : List Bool}
    {ids : List ℕ} {x : ℕ} (hx : x ∈ ids) (hlt : x < c) :
    ∀ n h i, ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank i).opened ids =
      (h.hcom.bank i).opened ids
  | 0, _, _ => rfl
  | k + 1, h, i => by
    dsimp only [setOpenedB2Loop]
    rw [bh_setOpened_opened_of_ne fun _ heq => by
      have hy : x ∈ linB2 c κ mId j k (es.getD k false) (ys.getD k false) := heq ▸ hx
      simp only [linB2, List.mem_cons, List.mem_append] at hy
      have hge : c ≤ x := by
        rcases hy with rfl | hy | hy
        · exact c_le_slotRecvV ..
        · split_ifs at hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hy
          subst hy
          exact c_le_slotRecvV ..
        · split_ifs at hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hy
          subst hy
          exact c_le_slotChoiceC ..
      exact Nat.not_le_of_lt hlt hge]
    exact setOpenedB2Loop_opened_of_has_user hx hlt k h i

/-! ### 1. `startOT1` -/

private theorem bh_startOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) (hj : j < mulCheckReps κ) {sp : MulSpec}
    (hch : sS.hyb.p1.choice mId j = none) (hreqF : (sF.mulSlots mId).req 1 = some sp)
    (hbe : sS.hyb.p1.beaverE mId = none) :
    let ch' := Function.update sS.hyb.p1.choice mId
      (Function.update (sS.hyb.p1.choice mId) j (some false))
    let ot' := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2
    let sS' : HComMulSimState :=
      { sS with
        hyb := { sS.hyb with p1 := { sS.hyb.p1 with
          req := Function.update sS.hyb.p1.req mId (some sp), choice := ch' } }
        ot := ot' }
    (∀ ω : BHCoinSpace c κ, bhEff sS' sF ω = bhEff sS sF ω) ∧ BHInv c κ C sS' sF := by
  intro ch' ot' sS'
  have heff : ∀ ω : BHCoinSpace c κ, bhEff sS' sF ω = bhEff sS sF ω := fun ω => by
    have hc : bhEffC sS' sF ω = bhEffC sS sF ω := by
      funext m' j'
      dsimp only [bhEffC, sS']
      split_ifs with hm' hj' hj0 <;> try rfl
      by_cases hme : m' = mId
      · subst hme
        simp only [hbe]
      · simp only [Function.update_of_ne hme]
    exact bhEff_eq_of_base rfl hc rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  have hqExt : OptExt sS.hyb.p1.req sS'.hyb.p1.req :=
    OptExt.update_of_eq fun sp' hsp =>
      Option.some.inj (((hInv.sess mId).p1ReqSub sp' hsp).symm.trans hreqF)
  have hchExt : ∀ m' j', (sS.hyb.p1.choice m' j').isSome = true → (ch' m' j').isSome = true := by
    intro m' j' hs
    dsimp only [ch']
    by_cases hme : m' = mId
    · subst hme
      by_cases hje : j' = j <;> simp [hje, hs]
    · simp [Function.update_of_ne hme, hs]
  have hrcNone : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun _ hx => by
      simpa [hch] using (hInv.ot.recv sp mId j (by simp [hx])).2.2.2
  refine ⟨heff, hInv.corrupt, hInv.hcom,
    hInv.ot.choose_honest hm hj false hrcNone rfl rfl rfl hqExt (by simp [sS'])
      (by simp [sS', ch']) hchExt,
    fun m => ?_,
    hInv.openSound.mono (bh_notMem h0 h1) (fun _ => rfl) (fun _ => OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨ω, heff ω⟩),
    hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  have hs := hInv.sess m
  by_cases hme : m = mId
  · subst hme
    exact { hs with
      p1ReqSub := fun s' h =>
        (Option.some.inj (by simpa [sS'] using h) : sp = s') ▸ hreqF
      choiceImp := fun j' h => by
        dsimp only [sS', ch'] at h
        rw [Function.update_self] at h
        by_cases hje : j' = j
        · exact ⟨hje ▸ hj, by simp [sS']⟩
        · exact ⟨(hs.choiceImp j' (by rwa [Function.update_of_ne hje] at h)).1, by simp [sS']⟩
      recvVImp := fun j' h =>
        let ⟨hc, ho, s', hq0, hq1⟩ := hs.recvVImp j' h
        ⟨hchExt m j' hc, ho, s', hq0, hqExt m s' hq1⟩
      beaverDImp := fun d hd =>
        let ⟨hrb, hrv, s', hq0, hq1, ha⟩ := hs.beaverDImp d hd
        ⟨hrb, hrv, s', hq0, hqExt m s' hq1, ha⟩
      beaverEImp := fun e he => by simp [sS', hbe] at he
      sharesImp := fun u v hv =>
        let ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ := hs.sharesImp u v hv
        by simp [hbe] at he
      beaverVImp := fun hv =>
        let ⟨s', u, v, hq1, hsh, hb⟩ := hs.beaverVImp hv
        ⟨s', u, v, hqExt m s' hq1, hsh, hb⟩ }
  · exact hs.frame
      { req1 := by
          dsimp only [sS']
          update_simp
        choice := by
          dsimp only [sS', ch']
          update_simp
        slot0 := fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
        slot1 := fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩ }

theorem bh_step_startOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.startOT1 mId j)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.choice mId j).isNone && !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hchN⟩, _⟩ :
        ((mId < cap κ ∧ j < mulCheckReps κ) ∧ (sS.hyb.p1.choice mId j).isNone = true) ∧
          sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hch : sS.hyb.p1.choice mId j = none := Option.isNone_iff_eq_none.mp hchN
    have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
    cases hreq : (sF.mulSlots mId).req 1 with
    | none =>
      refine bh_outer_noop hInv .ack rfl ?_ (fun _ => by
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
          Option.isNone_map, hg, hreq, realOuterEval_pure])
      simp only [hComMulSimNetP1, h1, ↓reduceIte, hg]
      rw [simEval_qIdealBack_bind]
      simp only [HComMulState.stepBackdoor, hmF, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
        hreq, simEval_pure]
    | some sp =>
      have hbe : sS.hyb.p1.beaverE mId = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun e hx => by
          have hrv := ((hInv.sess mId).beaverEImp e hx).1 j hj
          simpa [hch] using ((hInv.sess mId).recvVImp j hrv).1
      have ⟨heff, hInv'⟩ := bh_startOT1_inv h0 h1 hInv hm hj hch hreq hbe
      let p1' := { sS.hyb.p1 with
        req := Function.update sS.hyb.p1.req mId (some sp)
        choice := Function.update sS.hyb.p1.choice mId
          (Function.update (sS.hyb.p1.choice mId) j (some false)) }
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.startOT1 mId j))))).run (sS, sF)) =
          PMF.pure (.inr (.inl .ack),
            ({ sS with
              hyb := { sS.hyb with p1 := p1' }
              ot := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2 }, sF)) := by
        rw [closeEval_sim_outer _ _ _ _ _ _ rfl]
        simp only [hComMulSimNetP1, h1, ↓reduceIte, hg]
        rw [simEval_qIdealBack_bind]
        simp only [HComMulState.stepBackdoor, hmF, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
          hreq, simEval_pure, p1']
        rfl
      refine ⟨mkKernel_step_resample_bool (bhLensChoice ⟨mId, hm⟩ ⟨j, hj⟩) hsim fun ω => ?_,
        fun y hy => (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy) ▸ hInv'⟩
      rw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
        Option.isNone_map, hg, hreq, realOuterEval_sample_bind]
      refine congrArg (PMF.bind unifBool.eval) (funext fun ch => ?_)
      set ω' := (bhLensChoice ⟨mId, hm⟩ ⟨j, hj⟩).set ω ch
      have hoth : ∀ m', (ω' m').rBit = (ω m').rBit ∧ (ω' m').u0 = (ω m').u0 ∧
          (ω' m').r1 = (ω m').r1 ∧ (ω' m').r2 = (ω m').r2 ∧
          (ω' m').u1 = (ω m').u1 ∧ (ω' m').u2 = (ω m').u2 :=
        bhLensChoice_set_other ⟨mId, hm⟩ ⟨j, hj⟩ ω ch
      have hRall : ∀ m, bhEffR sS sF ω m = bhEffR sS sF ω' m := fun m => by
        dsimp only [bhEffR]
        split_ifs with hm' <;> try rfl
        simp only [(hoth ⟨m, hm'⟩).1]
      have hU0all : ∀ m j', bhEffU0 sS sF ω m j' = bhEffU0 sS sF ω' m j' := fun m j' => by
        dsimp only [bhEffU0]
        split_ifs with hm' hj' hj0 <;> try rfl
        all_goals simp only [hRall m, (hoth ⟨m, hm'⟩).2.1]
      have hcong : mkRealState (cap κ) κ C sS sF (bhEff sS sF ω) =
          mkRealState (cap κ) κ C sS sF (bhEff sS sF ω') :=
        bh_mkReal_congr h0 h1 hInv (fun m _ _ => hRall m)
          (fun m hm' j' hj' _ t _ => by
            simp [bhEffMaskR, hm', hj', hRall m, (hoth ⟨m, hm'⟩).2.2.1, (hoth ⟨m, hm'⟩).2.2.2.1])
          (fun m hm' j' hj' _ t _ => by
            simp [bhEffMaskU, hm', hj', hU0all m j', (hoth ⟨m, hm'⟩).2.2.2.2.1,
              (hoth ⟨m, hm'⟩).2.2.2.2.2])
          (fun m hm' j' hj' hs => by
            simp only [bhEffC, hm', hj', ↓reduceDIte, ω', bhLensChoice_set_choice]
            by_cases hme : (⟨m, hm'⟩ : Fin (cap κ)) = ⟨mId, hm⟩
            · have hje : (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ ⟨j, hj⟩ := fun h => by
                cases hme
                cases h
                simp [hch] at hs
              simp [show m = mId from congrArg Fin.val hme, hbe, Function.update_of_ne hje]
            · simp [hme])
      have hCval : (bhEff sS sF ω').c mId j = ch := by
        simp [bhEff, bhEffC, hm, hj, hbe, ω', bhLensChoice_set_choice]
      obtain ⟨hhc, hot⟩ := Prod.mk.inj (by simpa only [mkRealState] using congrArg Prod.snd hcong)
      obtain ⟨hp0, hp1⟩ := HComMulHybridState.mk.inj
        (by simpa only [mkRealState, h0, h1, ↓reduceIte] using congrArg Prod.fst hcong)
      rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _), realOuterEval_pure]
      dsimp only
      rw [heff ω', hhc, hot, ← hCval,
        splitOT_choose_honest h1 sS.ot (bhEff sS sF ω') sp mId j false]
      simp only [← hp0]
      dsimp only [mkP1] at hp1
      have ⟨_, _, hchEq, hrvEq, _⟩ := MulP1State.mk.inj hp1
      refine congrArg (fun p => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
        (HComMulHybridState.mk _ p, _))) ?_
      simp only [p1', MulP1State.mk.injEq, true_and, and_true, hchEq, hrvEq]
      rw [congrFun hchEq mId]
      exact update2_option_map sS.hyb.p1.choice (bhEff sS sF ω').c mId j false
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
        h0, h1, ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

/-! ### 2. `commitOT1` -/

private theorem bh_commitOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) (hj : j < mulCheckReps κ) {sp : MulSpec}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (hod : (sS.hyb.p0.otData mId j).isSome = true)
    (hch : (sS.hyb.p1.choice mId j).isSome = true) (hrv : sS.hyb.p1.recvV mId j = none) :
    let zs := List.replicate (mulOTLen κ) false
    let hc1 := (sS.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
    let hc2 := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
    let rv' := Function.update sS.hyb.p1.recvV mId
      (Function.update (sS.hyb.p1.recvV mId) j (some zs))
    BHInv c κ C
      { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with recvV := rv' } }, hcom := hc2 } sF := by
  intro zs hc1 hc2 rv'
  have hslotN : ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId j)).isNone = true := by
    have hs := (hInv.sess mId).recvVSlotC hm j hj
    rw [hrv, Option.isSome_none] at hs
    exact Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp (by simp [hs]))
  have hc1Eq : hc1 = sS.hcom.setBit 1 (slotChoiceC c κ mId j) false := by
    dsimp only [hc1]
    rw [stepInput_commit_eq, hInv.hcom.capS 1]
    simp [slotChoiceC_lt hm hj, hslotN]
  have hcap1 : (hc1.hcom.bank 1).cap = c + c * mulSlotStride κ := by
    simp [hc1Eq, HComAndState.setBit, hInv.hcom.capS 1]
  have hf2 := commitListPure_frame 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
  have hopen : ∀ q, (hc2.hcom.bank q).opened = (sS.hcom.hcom.bank q).opened :=
    fun q => (hf2.2.1 q).trans (bh_commit_opened sS.hcom 1 _ _ q)
  have hb0 : (hc2.hcom.bank 0).bits = (sS.hcom.hcom.bank 0).bits := by
    have := hf2.2.2.1 0 (by decide)
    rw [this, hc1Eq]
    simp [HComAndState.setBit]
  have hrvExt : ∀ j', (sS.hyb.p1.recvV mId j').isSome = true → (rv' mId j').isSome = true := by
    intro j' hs
    dsimp only [rv']
    rw [Function.update_self]
    by_cases hje : j' = j <;> simp [hje, hs]
  refine ⟨hInv.corrupt,
    SplitHComInv.commitListS_honest h1 (slotRecvV c κ mId j) zs (mulOTLen κ)
      (hInv.hcom.commitS_honest h1 _ _),
    hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
    hInv.openSound.mono (bh_notMem h0 h1) hopen (fun _ => OptExt.refl _)
      (fun q => (bh_commit_optExt sS.hcom 1 _ _ q).trans (bh_commitList_optExt 1 _ _ _ hc1 q))
      (fun ω => ⟨ω, rfl⟩),
    hInv.openTag.of_same (hopen 0) (hopen 1) rfl rfl rfl rfl⟩
  have hs := hInv.sess m
  by_cases hme : m = mId
  · subst hme
    exact { hs with
      rBitSlot := fun hm' => hb0 ▸ hs.rBitSlot hm'
      otDataSlotR := fun hm' j' hj' t ht => hb0 ▸ hs.otDataSlotR hm' j' hj' t ht
      otDataSlotU := fun hm' j' hj' t ht => hb0 ▸ hs.otDataSlotU hm' j' hj' t ht
      recvVImp := fun j' h => by
        dsimp only [rv'] at h
        rw [Function.update_self] at h
        by_cases hje : j' = j
        · exact ⟨hje ▸ hch, hje ▸ hod, sp, hq0, hq1⟩
        · exact hs.recvVImp j' (by rwa [Function.update_of_ne hje] at h)
      recvVSlotC := fun hm' j' hj' => by
        dsimp only
        rw [hf2.2.2.2.1 _ fun t ht => slotChoiceC_ne_slotRecvV hj' hj ht, hc1Eq]
        by_cases hje : j' = j
        · subst hje
          simp [HComAndState.setBit, rv']
        · simp only [HComAndState.setBit, Function.update_self,
            Function.update_of_ne (fun he => hje (slotChoiceC_inj hj' hj he).2),
            rv', Function.update_of_ne hje, hs.recvVSlotC hm' j' hj']
      recvVSlotV := fun hm' j' hj' t ht => by
        dsimp only
        by_cases hje : j' = j
        · subst hje
          simp only [rv', Function.update_self, Option.isSome_some]
          exact hf2.2.2.2.2 t ht (hcap1.symm ▸ slotRecvV_lt hm hj ht)
        · rw [hf2.2.2.2.1 _ fun t' ht' he => hje (slotRecvV_inj hj' ht hj ht' he).2.1, hc1Eq]
          simp only [HComAndState.setBit, Function.update_self,
            Function.update_of_ne (slotChoiceC_ne_slotRecvV hj hj' ht).symm,
            rv', Function.update_of_ne hje, hs.recvVSlotV hm' j' hj' t ht]
      chal2Imp := fun j' es ys as h =>
        let ⟨ho, hr, hl⟩ := hs.chal2Imp j' es ys as h
        ⟨ho, hrvExt j' hr, hl⟩
      sessOkImp := fun j' h => hrvExt j' (hs.sessOkImp j' h)
      check2OkImp := fun j' h => hrvExt j' (hs.check2OkImp j' h)
      beaverDImp := fun d hd =>
        let ⟨hrb, hr, rest⟩ := hs.beaverDImp d hd
        ⟨hrb, fun j' hj' => hrvExt j' (hr j' hj'), rest⟩
      beaverEImp := fun e he =>
        let ⟨hr, rest⟩ := hs.beaverEImp e he
        ⟨fun j' hj' => hrvExt j' (hr j' hj'), rest⟩ }
  · exact hs.frame
      { recvV := by
          dsimp only [rv']
          update_simp
        slot0 := fun _ => by simp only [hb0, and_self, implies_true]
        slot1 := fun _ =>
          ⟨fun j' hj' => by
            dsimp only
            rw [hf2.2.2.2.1 _ fun t ht => slotChoiceC_ne_slotRecvV hj' hj ht, hc1Eq]
            simp [HComAndState.setBit,
              Function.update_of_ne (fun he => hme (slotChoiceC_inj hj' hj he).1)],
           fun j' hj' t ht => by
            dsimp only
            rw [hf2.2.2.2.1 _ fun t' ht' he => hme (slotRecvV_inj hj' ht hj ht' he).1, hc1Eq]
            simp [HComAndState.setBit,
              Function.update_of_ne (slotChoiceC_ne_slotRecvV hj hj' ht).symm]⟩ }

theorem bh_step_commitOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.commitOT1 mId j)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.recvV mId j).isNone && !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hrv⟩, _⟩ :
        ((mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p1.recvV mId j = none) ∧
          sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] using hg
    cases hch : sS.hyb.p1.choice mId j with
    | none =>
      refine bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hch]
            cases sS.hyb.p1.req mId <;> rfl)
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1,
            ↓reduceIte, Option.isNone_map, hg, hch, Option.map_none]
          cases (sF.mulSlots mId).req 1 <;> rfl)
    | some chS =>
      obtain ⟨sp, hq1, hqF1⟩ := bh_p1_req_of_choice (j := j) (hInv.sess mId) (by simp [hch])
      cases hab : (sS.ot ⟨sp, mId, j⟩).ot.aborted
      · cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered
        · refine bh_outer_noop hInv .ack rfl
            (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hch, multiOTStepIn,
                  fotFixedLenInput, OTState.receiverOutput, show (1 : Fin 2) ≠ 0 by decide,
                  hab, hdel, Bool.false_eq_true, simEval_pure])
            (fun ω => by
              simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
                Option.isNone_map, hg, hqF1, hch, Option.map_some]
              rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
              simp only [multiOTStepIn_query_snd, show (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩
                  (splitOT κ C sS.ot (bhEff sS sF ω))).1 = none by
                simp [multiOTStepIn, fotFixedLenInput, OTState.receiverOutput, splitOT,
                  show (1 : Fin 2) ≠ 0 by decide, h0, h1, hab, hdel], realOuterEval_pure])
        · obtain ⟨hmsS, hrcS⟩ := hInv.ot.deliv ⟨sp, mId, j⟩ hdel
          obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.mp hmsS
          obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hrcS
          have hsD : (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩ sS.ot).1 =
              some (.delivered (ms.select rc)) := by
            simp [multiOTStepIn, fotFixedLenInput, OTState.receiverOutput, hab, hdel, hms, hrc]
          have hlen : (ms.select rc).length = mulOTLen κ := by
            cases rc <;> simp [OTMessages.select, hInv.ot.msgLen ⟨sp, mId, j⟩ ms hms]
          obtain ⟨_, _, hq0, hod⟩ := hInv.ot.send sp mId j hmsS
          let zs := List.replicate (mulOTLen κ) false
          let hc1 := (sS.hcom.stepInput 1 (.commit (slotChoiceC (cap κ) κ mId j) false)).2
          let rv' := Function.update sS.hyb.p1.recvV mId
            (Function.update (sS.hyb.p1.recvV mId) j (some zs))
          let sS' : HComMulSimState :=
            { sS with
              hyb := { sS.hyb with p1 := { sS.hyb.p1 with recvV := rv' } }
              hcom := commitListPure 1 (slotRecvV (cap κ) κ mId j) zs (mulOTLen κ) hc1 }
          refine bh_outer_det (r := .ack) (sS' := sS') (sF' := sF) rfl
            (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hch, hsD, hlen, simEval_pure,
                  sS', rv', hc1, zs])
            (fun ω => ?_)
            (bh_commitOT1_inv h0 h1 hInv hm hj hq0 hq1 hod (by simp [hch]) hrv)
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
            Option.isNone_map, hg, hqF1, hch, Option.map_some]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
          have hrD : (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩
              (splitOT κ C sS.ot (bhEff sS sF ω))).1 =
              some (.delivered ((bhEff sS sF ω).vList κ mId j)) := by
            simp only [multiOTStepIn, fotFixedLenInput, OTState.receiverOutput, splitOT,
              show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, h0, h1, hab, hdel, hms, hrc,
              Option.map_some, Bool.false_eq_true, OTMessages.select]
            exact congrArg (some ∘ OTOutput.delivered) (bhEff_vList_eq sS sF ω hm hj)
          simp only [multiOTStepIn_query_snd, hrD, MulEff.vList_length, ↓reduceIte]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
            realOuterEval_bind_of_pure (runFrom_eager_commitList h1 _ _ _ _), realOuterEval_pure]
          dsimp only
          rw [show (bhEff sS sF ω).c mId j = (bhEff sS sF ω).aux (cap κ) κ 1
                (slotChoiceC (cap κ) κ mId j) from
                (decodeAuxBit1_slotChoiceC (cap κ) κ mId hj _ _).symm,
            splitHCom_commit_aux (hInv.hcom.capS 1) _ h1 (c_le_slotChoiceC ..) false,
            splitHCom_commitList_aux _ h1 _ _ zs (mulOTLen κ) hc1
              (by simp only [hc1, stepInput_commit_eq]
                  split_ifs <;> simp [HComAndState.setBit, hInv.hcom.capS 1])
              (fun k _ => c_le_slotRecvV ..)
              (fun k hk => by rw [MulEff.vList_getD _ _ _ _ hk, MulEff.aux,
                decodeAuxBit1_slotRecvV _ _ _ hj hk]),
            show bhEff sS' sF ω = bhEff sS sF ω from rfl]
          refine congrArg (fun p => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
            (HComMulHybridState.mk _ p, _))) ?_
          simp only [sS', rv', MulP1State.mk.injEq, true_and, and_true]
          exact update2_option_map sS.hyb.p1.recvV
            (fun m' j' => (bhEff sS sF ω).vList κ m' j') mId j zs
      · refine bh_p1_abort (mId := mId) h0 h1 hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok
          (fun _ _ h => h) rfl
          (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hch, multiOTStepIn,
                fotFixedLenInput, OTState.receiverOutput, hab]
              exact bh_simEval_abort (hInv.capF_eq.symm ▸ hm) 1 _)
          (fun ω => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF1, hch, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
            simp only [multiOTStepIn_query_snd, show (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩
                (splitOT κ C sS.ot (bhEff sS sF ω))).1 = some .aborted by
              simp [multiOTStepIn, fotFixedLenInput, OTState.receiverOutput, splitOT,
                show (1 : Fin 2) ≠ 0 by decide, h0, h1, hab], realOuterEval_pure])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
        h0, h1, ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

/-! ### 3. `check0Com` and 4. `sendChal1` -/

theorem bh_step_check0Com {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.check0Com mId j)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.recvV mId j).isSome && !sS.hyb.p1.ready0 mId j &&
      !sS.hyb.p1.aborted mId) = true
  · let ok := ((sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1 ==
        some (.committed (slotR (cap κ) κ mId))) &&
        pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom &&
        pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom
    let rd' := Function.update sS.hyb.p1.ready0 mId
      (Function.update (sS.hyb.p1.ready0 mId) j true)
    let sS' := { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with ready0 := rd' } } }
    have hrealPre : ∀ ω : BHCoinSpace (cap κ) κ,
        realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C (.check0Com mId j)
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C (if ok then sS' else sS) sF (bhEff sS sF ω)) := fun ω => by
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
        Option.isSome_map, hg]
      rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
        realOuterEval_bind_of_pure (runFrom_eager_pollCommits h1 _ _ _),
        realOuterEval_bind_of_pure (runFrom_eager_pollCommits h1 _ _ _)]
      dsimp only
      rw [(hcomAnd_stepInput_snd_query 1 _).1,
        splitHCom_queryCommit_aux hInv.hcom _ 1 (c_le_slotR ..),
        splitHCom_pollCommits_aux _ 1 _ (2 * mulCheckReps κ) (fun _ _ => c_le_slotMaskR ..),
        splitHCom_pollCommits_aux _ 1 _ (mulOTLen κ) (fun _ _ => c_le_slotMaskU ..)]
      by_cases hok : ok = true
      · dsimp only [ok] at hok ⊢
        simp only [hok, ↓reduceIte, realOuterEval_pure]
        rfl
      · dsimp only [ok] at hok ⊢
        simp only [hok, Bool.false_eq_true, ↓reduceIte, realOuterEval_pure]
    by_cases hok : ok = true
    · refine bh_outer_det (r := .ack) (sS' := sS') (sF' := sF) rfl
        (by dsimp only [ok] at hok
            simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hok, decide_false, Bool.false_and,
              Bool.false_eq_true, simEval_pure]
            rfl)
        (fun ω => by
          rw [hrealPre ω, ite_eq_left hok]
          rfl)
        ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl,
          fun m => { (hInv.sess m) with }, hInv.openSound,
          hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
    · exact bh_outer_noop hInv .ack rfl
        (by dsimp only [ok] at hok
            simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hok, Bool.false_eq_true, simEval_pure])
        (fun ω => by rw [hrealPre ω, ite_eq_right hok])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
        h0, h1, ↓reduceIte, Option.isSome_map, hg, Bool.false_eq_true])

theorem bh_step_sendChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.sendChal1 mId j)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      !sS.hyb.p1.aborted mId) = true
  · cases hc1 : sS.hyb.p1.chal1 mId j with
    | some es =>
      exact bh_outer_pure_noop hInv (.challenge (some es)) rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hc1])
        (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
          h0, h1, ↓reduceIte, hg, hc1])
    | none =>
      by_cases hall : allNat (fun j' => sS.hyb.p1.ready0 mId j') (mulCheckReps κ) = true
      · let mkS : List Bool → HComMulSimState := fun es =>
          { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
              chal1 := Function.update sS.hyb.p1.chal1 mId
                (Function.update (sS.hyb.p1.chal1 mId) j (some es)) } } }
        refine bhStepOk_bind (uniformList (mulCheckReps κ))
          (fun es => .inr (.inl (.challenge (some es)))) mkS (fun _ => sF) ?_ ?_ ?_
        · rw [closeEval_sim_outer _ _ _ _ _ _ rfl]
          simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hc1, hall, simEval_sample_bind,
            eval_uniformBits]
          exact congrArg (PMF.bind _) (funext fun es => simEval_pure _ _ _)
        · have hR : ∀ ω : BHCoinSpace (cap κ) κ, Machine.closeEval
              (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer (.sendChal1 mId j))))).run
                (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) =
              (uniformList (mulCheckReps κ)).bind fun es =>
                PMF.pure (.inr (.inl (.challenge (some es))),
                  mkRealState (cap κ) κ C (mkS es) sF (bhEff (mkS es) sF ω)) := fun ω => by
            rw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              hg, hc1, hall, realOuterEval_sample_bind, eval_uniformBits]
            exact congrArg (PMF.bind _) (funext fun es => realOuterEval_pure _ _ _)
          simp only [hR]
          pmf_swap
        · intro _ _
          exact ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl,
            fun m => { (hInv.sess m) with }, hInv.openSound,
            hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
      · exact bh_outer_pure_noop hInv (.challenge none) rfl
          (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hc1, hall, Bool.false_eq_true])
          (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
            h0, h1, ↓reduceIte, hg, hc1, hall, Bool.false_eq_true])
  · exact bh_outer_pure_noop hInv (.challenge none) rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
        h0, h1, ↓reduceIte, hg, Bool.false_eq_true])

/-! ### 5. `verifyChal1` and 6. `respondChal2` (shared `checkRecvPure` bridge) -/

private theorem bh_checkRecvPure_eq_honest {c κ m j vShift : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInvH : SplitHComInv c (c + c * mulSlotStride κ)
      C sS.hcom sF.hcomAnd)
    (linY linA : ℕ → Bool → List ℕ) (es : List Bool)
    (hYnu : ∀ t e, (linY t e).all (· < c) = false)
    (hAnu : ∀ t e, (linA t e).all (· < c) = false) :
    ∀ (n : ℕ),
      (∀ t < n, vShift + t + 1 < mulOTLen κ) →
      (∀ t < n, ∀ y a (ω : BHCoinSpace c κ),
        (sS.hcom.hcom.bank 0).opened (linY t (es.getD t false)) = some y →
        (sS.hcom.hcom.bank 0).opened (linA t (es.getD t false)) = some a →
        a = ((bhEffRecvV sS sF ω m j (vShift + t + 1) ^^
          (es.getD t false && bhEffRecvV sS sF ω m j 0)) ^^ (y && bhEffC sS sF ω m j))) →
      match checkRecvHonestPure linY linA es n sS.hcom with
      | .waiting => ∀ ω : BHCoinSpace c κ,
          checkRecvPure linY linA vShift es ((bhEff sS sF ω).vList κ m j)
            ((bhEff sS sF ω).c m j) n
            (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
              ((bhEff sS sF ω).aux c κ)) = .waiting
      | .failed => ∀ ω : BHCoinSpace c κ,
          checkRecvPure linY linA vShift es ((bhEff sS sF ω).vList κ m j)
            ((bhEff sS sF ω).c m j) n
            (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
              ((bhEff sS sF ω).aux c κ)) = .failed
      | .passed ys as =>
          ys.length = n ∧ as.length = n ∧
          (∀ ω : BHCoinSpace c κ,
            checkRecvPure linY linA vShift es ((bhEff sS sF ω).vList κ m j)
              ((bhEff sS sF ω).c m j) n
              (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
                ((bhEff sS sF ω).aux c κ)) = .passed ys) ∧
          ∀ t < n, ∀ ω : BHCoinSpace c κ,
            ((bhEffRecvV sS sF ω m j (vShift + t + 1) ^^
              (es.getD t false && bhEffRecvV sS sF ω m j 0)) ^^
              (ys.getD t false && bhEffC sS sF ω m j)) = as.getD t false
  | 0, _, _ => ⟨rfl, rfl, fun _ => rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | k + 1, hlt, hrel => by
    have ih := bh_checkRecvPure_eq_honest hInvH linY linA es hYnu hAnu k
      (fun t ht => hlt t (Nat.lt_succ_of_lt ht))
      (fun t ht => hrel t (Nat.lt_succ_of_lt ht))
    dsimp only [checkRecvHonestPure]
    cases hprev : checkRecvHonestPure linY linA es k sS.hcom with
    | waiting =>
      rw [hprev] at ih
      intro ω
      dsimp only [checkRecvPure]
      rw [ih ω]
    | failed =>
      rw [hprev] at ih
      intro ω
      dsimp only [checkRecvPure]
      rw [ih ω]
    | passed ys as =>
      rw [hprev] at ih
      rcases ih with ⟨hly, hla, hR, hval⟩
      dsimp only
      rcases bh_queryOpen_cases sS.hcom 1 (linY k (es.getD k false)) with hoy | hoy | ⟨y, hoy⟩ <;>
        rcases bh_queryOpen_cases sS.hcom 1 (linA k (es.getD k false)) with hoa | hoa | ⟨a, hoa⟩
      all_goals try
        · simp only [hoy, hoa]
          intro ω
          dsimp only [checkRecvPure]
          rw [hR ω]
          dsimp only
          rw [splitHCom_queryOpen_aux hInvH _ 1 (hYnu ..),
            splitHCom_queryOpen_aux hInvH _ 1 (hAnu ..), hoy, hoa]
      simp only [hoy, hoa]
      have hok : ∀ ω, a = ((bhEffRecvV sS sF ω m j (vShift + k + 1) ^^
          (es.getD k false && bhEffRecvV sS sF ω m j 0)) ^^ (y && bhEffC sS sF ω m j)) :=
        fun ω => hrel k (Nat.lt_succ_self k) y a ω
          (queryOpen_eq_openedLin_imp hoy) (queryOpen_eq_openedLin_imp hoa)
      refine ⟨by simp [hly], by simp [hla], fun ω => ?_, fun t ht ω => ?_⟩
      · dsimp only [checkRecvPure]
        rw [hR ω]
        dsimp only
        rw [splitHCom_queryOpen_aux hInvH _ 1 (hYnu ..),
          splitHCom_queryOpen_aux hInvH _ 1 (hAnu ..), hoy, hoa]
        dsimp only
        rw [MulEff.vList_getD _ _ _ _ (hlt k (Nat.lt_succ_self k)),
          MulEff.vList_getD _ _ _ _ (Nat.succ_pos _)]
        dsimp only [bhEff]
        simp only [← hok ω, beq_self_eq_true, ↓reduceIte]
      · by_cases htk : t < k
        · rw [List.getD_append _ _ _ _ (hly ▸ htk), List.getD_append _ _ _ _ (hla ▸ htk)]
          exact hval t htk ω
        · have hteq : t = k := by omega
          subst hteq
          rw [show (ys ++ [y]).getD t false = y from hly ▸ List.getD_append_cons_length ys [] y _,
            show (as ++ [a]).getD t false = a from hla ▸ List.getD_append_cons_length as [] a _]
          exact (hok ω).symm

theorem bh_step_verifyChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.verifyChal1 mId j)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.check1Ok mId j).isNone && !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, _⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        (sS.hyb.p1.check1Ok mId j).isNone = true) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    match hch : sS.hyb.p1.choice mId j, hrv : sS.hyb.p1.recvV mId j,
        hes : sS.hyb.p1.chal1 mId j with
    | some chS, some vsS, some es =>
      have hod := ((hInv.sess mId).recvVImp j (by simp [hrv])).2.1
      have hbr := bh_checkRecvPure_eq_honest (m := mId) (j := j) (vShift := 0) hInv.hcom
        (linY1 (cap κ) κ mId j) (linA1 (cap κ) κ mId j) es
        (fun t e => linY1_not_user ..) (fun t e => linA1_not_user ..) (mulCheckReps κ)
        (fun t ht => Nat.succ_lt_succ (by omega))
        (fun t ht y a ω hy ha => by
          have hsp := bh_linYA1_spec h0 (hInv.sess mId) hm hj ht hod
            (bhEff sS sF ω) (es.getD t false)
          rw [(hInv.openSound 0 _ y (linY1_not_user ..) hy ω).2.symm.trans hsp.1.2,
            (hInv.openSound 0 _ a (linA1_not_user ..) ha ω).2.symm.trans hsp.2.2]
          simp only [bhEff, bhEffRecvV, Nat.zero_add, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, bhEff_mU_zero sS sF ω hm hj]
          exact bh_mulCheck_eq _ _ _ _ _ _)
      cases hcr : checkRecvHonestPure (linY1 (cap κ) κ mId j) (linA1 (cap κ) κ mId j) es
          (mulCheckReps κ) sS.hcom with
      | waiting =>
        rw [hcr] at hbr
        refine bh_outer_noop hInv .ack rfl
          (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hes, hcr, simEval_pure])
          (fun ω => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              hg, hch, hrv, hes, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω,
              realOuterEval_pure])
      | passed ys as =>
        rw [hcr] at hbr
        let ok' := Function.update sS.hyb.p1.check1Ok mId
          (Function.update (sS.hyb.p1.check1Ok mId) j (some true))
        let sS' := { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with check1Ok := ok' } } }
        refine bh_outer_det (r := .ack) (sS' := sS') (sF' := sF) rfl
          (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hes, hcr, simEval_pure,
                sS', ok'])
          (fun ω => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              hg, hch, hrv, hes, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _),
              hbr.2.2.1 ω, realOuterEval_pure]
            rfl)
          ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl,
            fun m => { (hInv.sess m) with }, hInv.openSound,
            hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
      | failed =>
        rw [hcr] at hbr
        let ok' := Function.update sS.hyb.p1.check1Ok mId
          (Function.update (sS.hyb.p1.check1Ok mId) j (some false))
        refine bh_p1_abort (mId := mId) h0 h1 hInv ok' sS.hyb.p1.check2Ok (fun _ _ h => h) rfl
          (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hes, hcr]
              exact bh_simEval_abort (hInv.capF_eq.symm ▸ hm) 1 _)
          (fun ω => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              hg, hch, hrv, hes, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω,
              realOuterEval_pure])
    | none, _, _ | some _, none, _ | some _, some _, none =>
      exact bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hch, hrv, hes])
        (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1,
          ↓reduceIte, hg, hch, hrv, hes, Option.map_none, Option.map_some])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
        h0, h1, ↓reduceIte, hg, Bool.false_eq_true])

private theorem bh_linB2_spec {c κ m j t : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h1 : (1 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (hm : m < c) (hj : j < mulCheckReps κ) (ht : t < mulCheckReps κ)
    (hrv : (sS.hyb.p1.recvV m j).isSome = true) (ef : MulEff) (eb yb : Bool) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 1
    b.allCommitted (linB2 c κ m j t eb yb) = true ∧
      xorBits b.bits (linB2 c κ m j t eb yb) =
        ((ef.rV m j (mulCheckReps κ + t + 1) ^^ (eb && ef.rV m j 0)) ^^ (yb && ef.c m j)) := by
  have hlt : mulCheckReps κ + t + 1 < mulOTLen κ := Nat.succ_lt_succ (by omega)
  have hC := bh_bits_slotChoiceC (hF := sF.hcomAnd) ef h1 hj ((hs.recvVSlotC hm j hj).trans hrv)
  have hV0 := bh_bits_slotRecvV (hF := sF.hcomAnd) (t := 0) ef h1 hj (Nat.succ_pos _)
    ((hs.recvVSlotV hm j hj 0 (Nat.succ_pos _)).trans hrv)
  have hVt := bh_bits_slotRecvV (hF := sF.hcomAnd) (t := mulCheckReps κ + t + 1) ef h1 hj hlt
    ((hs.recvVSlotV hm j hj (mulCheckReps κ + t + 1) hlt).trans hrv)
  refine ⟨by cases eb <;> cases yb <;> simp [allCommitted_eq_true_iff, linB2, hC, hV0, hVt], by
    rw [xorBits_linB2, hVt, hV0, hC]
    rfl⟩

theorem bh_step_respondChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ) (es : List Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.respondChal2 mId j es)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.check1Ok mId j == some true) && (sS.hyb.p1.check2Ok mId j).isNone &&
      decide (es.length = mulCheckReps κ) && !sS.hyb.p1.aborted mId) = true
  · have ⟨hm, hj⟩ : mId < cap κ ∧ j < mulCheckReps κ :=
      (by simpa [Bool.and_eq_true] using hg : ((((_ ∧ _) ∧ _) ∧ _) ∧ _)).1.1.1.1
    match hch : sS.hyb.p1.choice mId j, hrv : sS.hyb.p1.recvV mId j with
    | some chS, some vsS =>
      have hrvS : (sS.hyb.p1.recvV mId j).isSome = true := by simp [hrv]
      have hod := ((hInv.sess mId).recvVImp j hrvS).2.1
      have hbr := bh_checkRecvPure_eq_honest (m := mId) (j := j) (vShift := mulCheckReps κ)
        hInv.hcom (linY2 (cap κ) κ mId j) (linA2 (cap κ) κ mId j) es
        (fun t e => linY2_not_user ..) (fun t e => linA2_not_user ..) (mulCheckReps κ)
        (fun t ht => Nat.succ_lt_succ (by omega)) fun t ht y a ω hy ha => by
          have hsp := bh_linYA2_spec h0 (hInv.sess mId) hm hj ht hod
            (bhEff sS sF ω) (es.getD t false)
          rw [(hInv.openSound 0 _ y (linY2_not_user ..) hy ω).2.symm.trans hsp.1.2,
            (hInv.openSound 0 _ a (linA2_not_user ..) ha ω).2.symm.trans hsp.2.2]
          simp only [bhEff, bhEffRecvV, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            bhEff_mU_zero sS sF ω hm hj]
          exact bh_mulCheck_eq _ _ _ _ _ _
      cases hcr : checkRecvHonestPure (linY2 (cap κ) κ mId j) (linA2 (cap κ) κ mId j) es
          (mulCheckReps κ) sS.hcom with
      | waiting =>
        rw [hcr] at hbr
        refine bh_outer_noop hInv .ack rfl
          (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hcr, simEval_pure])
          (fun ω => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              hg, hch, hrv, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω,
              realOuterEval_pure])
      | passed ys as =>
        rw [hcr] at hbr
        rcases hbr with ⟨_, _, hR, hval⟩
        let ok' := Function.update sS.hyb.p1.check2Ok mId
          (Function.update (sS.hyb.p1.check2Ok mId) j (some true))
        let hcom' := setOpenedB2Loop (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom
        have hB2 : ∀ t < mulCheckReps κ, ∀ ω : BHCoinSpace (cap κ) κ,
            let b := (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
              ((bhEff sS sF ω).aux (cap κ) κ)).hcom.bank 1
            b.allCommitted (linB2 (cap κ) κ mId j t (es.getD t false) (ys.getD t false)) = true
              ∧ xorBits b.bits (linB2 (cap κ) κ mId j t (es.getD t false) (ys.getD t false)) =
              as.getD t false := fun t ht ω =>
          let hsp := bh_linB2_spec h1 (hInv.sess mId) hm hj ht hrvS (bhEff sS sF ω)
            (es.getD t false) (ys.getD t false)
          ⟨hsp.1, hsp.2.trans (hval t ht ω)⟩
        refine bh_outer_det (r := .ack) (sS' :=
          { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with check2Ok := ok' } },
                    hcom := hcom' }) (sF' := sF) rfl
          (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hcr, simEval_pure,
                ok', hcom'])
          (fun ω => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              hg, hch, hrv, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hR ω,
              realOuterEval_bind_of_pure (runFrom_eager_openB2 h1 _ _ _ _ _ _ _ _),
              realOuterEval_pure, openB2Pure_eq_setOpenedB2Loop (as := as)
                (fun t ht => (hB2 t ht ω).1) (fun t ht => (hB2 t ht ω).2),
              splitHCom_setOpenedB2Loop_aux _ _ _ _ _ _ _ _ (mulCheckReps κ) _]
            rfl)
          ⟨hInv.corrupt, SplitHComInv.setOpenedB2LoopS h1 _ _ _ _ _ _ _ hInv.hcom,
            hInv.ot.of_same rfl rfl rfl rfl rfl, fun m =>
              let hs := (hInv.sess m).of_same_bits (sS' := { sS with hcom := hcom' }) (sF' := sF)
                rfl rfl rfl rfl (setOpenedB2Loop_bits_other (cap κ) κ mId j es ys as
                  (mulCheckReps κ) sS.hcom).1 (fun _ => OptExt.refl _)
              { hs with
                check2OkImp := fun j' h => by
                  dsimp only [ok'] at h
                  rcases eq_or_ne m mId with rfl | hme
                  · by_cases hje : j' = j <;> simp_all [hs.check2OkImp]
                  · exact hs.check2OkImp j' (by simpa [Function.update_of_ne hme] using h) },
            hInv.openSound.of_setOpenedB2Loop (bh_notMem h0 h1) (mulCheckReps κ) hB2,
            hInv.openTag.of_opened_has_user (fun i _ _ hx hlt =>
              setOpenedB2Loop_opened_of_has_user hx hlt (mulCheckReps κ) sS.hcom i) rfl rfl rfl rfl⟩
      | failed =>
        rw [hcr] at hbr
        let ok' := Function.update sS.hyb.p1.check2Ok mId
          (Function.update (sS.hyb.p1.check2Ok mId) j (some false))
        refine bh_p1_abort (mId := mId) h0 h1 hInv sS.hyb.p1.check1Ok ok'
          (fun m j' h => by
            dsimp only [ok'] at h
            by_cases hme : m = mId <;> by_cases hje : j' = j <;> simp_all) rfl
          (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hcr]
              exact bh_simEval_abort (hInv.capF_eq.symm ▸ hm) 1 _)
          (fun ω => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              hg, hch, hrv, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω,
              realOuterEval_pure])
    | none, _ | some _, none =>
      exact bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hch, hrv])
        (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1,
          ↓reduceIte, hg, hch, hrv, Option.map_none, Option.map_some])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
        hg, Bool.false_eq_true])

/-! ### 7. `openE` -/

private def bhOpenEState (c κ mId idB : ℕ) (sS : HComMulSimState) (e : Bool) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p1 := { sS.hyb.p1 with
      beaverE := Function.update sS.hyb.p1.beaverE mId (some e) } }
    hcom := sS.hcom.setOpened 1 (linE c κ mId idB) e }

private theorem bh_eff_openE_eq {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {b : Bool} (hbe : sS.hyb.p1.beaverE mId = none)
    (hsh : (sF.mulSlots mId).shares = none) (hq1 : sS.hyb.p1.req mId = some sp)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b) (e : Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhOpenEState c κ mId sp.idB sS e) sF ω =
      bhEff sS sF ((bhLensChoice ⟨mId, hm⟩ (bhIdx0 κ)).set ω
        ((e ^^ b) ^^ xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice)) := by
  set sS' := bhOpenEState c κ mId sp.idB sS e
  set v := (e ^^ b) ^^ xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice
  set ω' := (bhLensChoice ⟨mId, hm⟩ (bhIdx0 κ)).set ω v
  have hf : ∀ m', (ω' m').rBit = (ω m').rBit ∧ (ω' m').u0 = (ω m').u0 ∧
      (ω' m').r1 = (ω m').r1 ∧ (ω' m').r2 = (ω m').r2 ∧
      (ω' m').u1 = (ω m').u1 ∧ (ω' m').u2 = (ω m').u2 :=
    bhLensChoice_set_other ⟨mId, hm⟩ (bhIdx0 κ) ω v
  have hr : bhEffR sS' sF ω = bhEffR sS sF ω' := by
    funext m'
    dsimp only [bhEffR, sS', bhOpenEState]
    split_ifs with hm'
    · simp only [(hf ⟨m', hm'⟩).1]
    · rfl
  have hc : bhEffC sS' sF ω = bhEffC sS sF ω' := by
    funext m' j'
    dsimp only [bhEffC, sS', bhOpenEState]
    split_ifs with hm' hj' hj0 <;> try rfl
    · subst hj0
      by_cases hme : m' = mId
      · subst hme
        simp only [Function.update_self, hq1, hb, Option.getD_some, hbe, ω',
          bhLensChoice_set_choice, ↓reduceIte]
        rfl
      · have hne : (⟨m', hm'⟩ : Fin c) ≠ ⟨mId, hm⟩ := fun h => hme (congrArg Fin.val h)
        simp only [Function.update_of_ne hme, ω', bhLensChoice_set_choice, hne, ↓reduceIte]
    · simp only [ω', bhLensChoice_set_choice]
      by_cases hme : (⟨m', hm'⟩ : Fin c) = ⟨mId, hm⟩
      · have hjne : (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ bhIdx0 κ :=
          fun h => hj0 (congrArg Fin.val h)
        simp [hme, hjne]
      · simp [hme]
  have hu0 := bhEffU0_eq_of_eq_r hsh hr (fun _ _ => rfl)
    (fun _ hne => Function.update_of_ne hne _ _) (fun m' => (hf m').2.1)
  exact bhEff_eq_of_base hr hc hu0 rfl rfl (fun m' => (hf m').2.2.1.symm)
    (fun m' => (hf m').2.2.2.1.symm) (fun m' => (hf m').2.2.2.2.1.symm)
    (fun m' => (hf m').2.2.2.2.2.symm)

private theorem bh_linE_spec {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h1 : (1 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF mId) (hm : mId < c)
    {idB : ℕ} {b : Bool} (hidB : idB < c)
    (hb : (sF.hcomAnd.hcom.bank 1).bits idB = some b)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true) (ef : MulEff) :
    let bk := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 1
    bk.allCommitted (linE c κ mId idB) = true ∧
      xorBits bk.bits (linE c κ mId idB) = (xorRange (ef.c mId) (mulCheckReps κ) ^^ b) := by
  have hC : ∀ j < mulCheckReps κ,
      ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 1).bits
        (slotChoiceC c κ mId j) = some (ef.c mId j) := fun j hj =>
    bh_bits_slotChoiceC ef h1 hj ((hs.recvVSlotC hm j hj).trans (hrvAll j hj))
  have hB : ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
      (ef.aux c κ)).hcom.bank 1).bits idB = some b := by
    rw [splitHCom_bits_user_honest h1 hidB, hb]
  refine ⟨?_, ?_⟩
  · rw [allCommitted_eq_true_iff]
    intro x hx
    simp only [linE, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
    rcases hx with ⟨j, hj, rfl⟩ | rfl
    · simp [hC j hj]
    · simp [hB]
  · rw [xorBits_linE, hB, Option.getD_some]
    exact congrArg (· ^^ b) (xorRange_congr fun j hj => by simp [hC j hj])

private theorem bh_openE_inv {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec} {b : Bool}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (hidB : sp.idB < c) (hbe : sS.hyb.p1.beaverE mId = none)
    (hsh : (sF.mulSlots mId).shares = none)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true) (e : Bool) :
    BHInv c κ C (bhOpenEState c κ mId sp.idB sS e) sF := by
  have hno := bh_notMem h0 h1
  have hbits := bh_setOpened_bits sS.hcom 1 (linE c κ mId sp.idB) e
  refine ⟨hInv.corrupt, hInv.hcom.setOpenedS_honest h1 _ _,
    hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, ?_, ?_⟩
  · by_cases hme : m = mId
    · subst hme
      have hs := (hInv.sess m).of_same_bits
        (sS' := { sS with hcom := sS.hcom.setOpened 1 (linE c κ m sp.idB) e }) (sF' := sF)
        rfl rfl rfl rfl hbits (fun _ => OptExt.refl _)
      exact { hs with
        beaverEImp := fun _ _ => ⟨hrvAll, sp, hq0, hq1, by simp [hb]⟩
        sharesImp := fun u v hv => by simp [hsh] at hv }
    · exact (hInv.sess m).frame
        { be := Function.update_of_ne hme _ _
          slot0 := fun _ => by simp [bhOpenEState, hbits 0]
          slot1 := fun _ => by simp [bhOpenEState, hbits 1] }
  · have hmono := hInv.openSound.mono hno (fun _ => rfl) (fun _ => OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨_, bh_eff_openE_eq hm hbe hsh hq1 hb e ω⟩)
    refine hmono.setOpened hno 1 (linE c κ mId sp.idB) e fun ω => ?_
    have hsp := bh_linE_spec h1 (hInv.sess mId) hm hidB hb hrvAll
      (bhEff (bhOpenEState c κ mId sp.idB sS e) sF ω)
    refine ⟨hsp.1, hsp.2.trans ?_⟩
    dsimp only [bhEff]
    rw [bh_xor_c_of_beaverE (sS := bhOpenEState c κ mId sp.idB sS e) (e := e) hm hq1
      (by simp [bhOpenEState]) hb ω]
    cases e <;> cases b <;> rfl
  · refine hInv.openTag.of_setOpened 1 (linE c κ mId sp.idB) e rfl
      (fun _ _ _ _ h0 _ => absurd h0 (by decide)) (fun _ _ h => h)
      (fun m idB' _ _ _ heq => by
        have hme : m = mId := (slotChoiceC_inj (Nat.succ_pos κ) (Nat.succ_pos κ) (by
          have hh := congrArg List.head? heq
          rwa [linE_head, linE_head, Option.some.injEq] at hh)).1
        subst hme
        simp [bhOpenEState])
      (fun m e' he' => by
        by_cases hme : m = mId
        · subst hme
          simp [hbe] at he'
        · simp [bhOpenEState, Function.update_of_ne hme, he'])
      (fun _ _ _ _ _ h0 _ => absurd h0 (by decide)) (fun _ h => h)
      (fun m idV d _ _ _ heq => by
        have hh := congrArg List.head? heq
        rw [linCheckV_head, linE_head, Option.some.injEq] at hh
        exact False.elim (slotChoiceC_ne_slotRecvV (Nat.succ_pos κ) (Nat.succ_pos κ)
          (Nat.succ_pos _) hh.symm))
      (fun _ h => h)

theorem bh_step_openE {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.openE mId)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.beaverE mId).isNone &&
      !sS.hyb.p1.aborted mId &&
      allNat (fun j => sS.hyb.p1.check2Ok mId j == some true) (mulCheckReps κ)) = true
  · have ⟨⟨⟨hm, hbeN⟩, _⟩, hall⟩ :
        ((mId < cap κ ∧ (sS.hyb.p1.beaverE mId).isNone = true) ∧ sS.hyb.p1.aborted mId = false) ∧
        allNat (fun j => sS.hyb.p1.check2Ok mId j == some true) (mulCheckReps κ) = true := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hbe : sS.hyb.p1.beaverE mId = none := Option.isNone_iff_eq_none.mp hbeN
    have hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true := fun j hj =>
      (hInv.sess mId).check2OkImp j (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hall j hj))
    have hchAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.choice mId j).isSome = true := fun j hj =>
      ((hInv.sess mId).recvVImp j (hrvAll j hj)).1
    obtain ⟨_, _, sp, hq0, hq1⟩ := (hInv.sess mId).recvVImp 0 (hrvAll 0 (Nat.succ_pos κ))
    have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
    have hidB := (bh_mulSpec_bounds ((hInv.sess mId).reqInB 1 sp hqF1).2).2.1
    have hsh := (hInv.sess mId).shares_eq_none_of_beaverE_none hbe
    cases hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB with
    | none =>
      refine bh_outer_noop hInv .ack rfl ?_ (fun _ => by
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
          hg, hqF1, hb, realOuterEval_pure])
      simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, bh_simEval_queryCommit,
        backdoor_queryCommit_beq_isSome, hb, Option.isSome_none, Bool.false_eq_true, simEval_pure]
    | some b =>
      let L := bhLensChoice (c := cap κ) (κ := κ) ⟨mId, hm⟩ (bhIdx0 κ)
      let mask : BHCoinSpace (cap κ) κ → Bool := fun ω =>
        xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice ^^ b
      have hxo_inv : ∀ ω z, xorOther (bhIdx0 κ) ((L.set ω z) ⟨mId, hm⟩).choice =
          xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice := fun ω z => by
        simp only [L, bhLensChoice_set_choice, ↓reduceIte]
        exact xorOther_update_self (bhIdx0 κ) _ z
      refine bhStepOk_unifBool (r := .ack) L mask
        (fun ω z => by
          dsimp only [mask]
          rw [hxo_inv])
        (fun e => bhOpenEState (cap κ) κ mId sp.idB sS e) ?_ (fun ω => ?_)
        (fun e ω z => by
          rw [bh_eff_openE_eq hm hbe hsh hq1 hb e (L.set ω z),
            bh_eff_openE_eq hm hbe hsh hq1 hb e ω, hxo_inv]
          dsimp only [L]
          rw [(bhLensChoice ⟨mId, hm⟩ (bhIdx0 κ)).set_set])
        (bh_openE_inv h0 h1 hInv hm hq0 hq1 hidB hbe hsh hb hrvAll)
      · rw [closeEval_sim_outer _ _ _ _ _ _ rfl]
        simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, bh_simEval_queryCommit,
          backdoor_queryCommit_beq_isSome, hb, Option.isSome_some, simEval_sample_bind]
        exact congrArg (PMF.bind unifBool.eval) (funext fun e => simEval_pure _ _ _)
      · rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
          hg, hqF1, hb]
        rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _), realOuterEval_pure]
        have hxc : xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) =
            (L.get ω ^^ xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice) := by
          have h1' : xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) =
              xorRange (fun j => if hj : j < mulCheckReps κ
                then (ω ⟨mId, hm⟩).choice ⟨j, hj⟩ else false) (mulCheckReps κ) :=
            xorRange_congr fun j hj => by simp [bhEffC, hm, hj, hbe]
          rw [h1', xorRange_eq_xor_xorOther (bhIdx0 κ)]
          rfl
        have hval : (xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) ^^ b) =
            (L.get ω ^^ mask ω) := by
          rw [hxc]
          dsimp only [mask]
          cases L.get ω <;> cases xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice <;> cases b <;> rfl
        have hsp := bh_linE_spec h1 (hInv.sess mId) hm hidB hb hrvAll (bhEff sS sF ω)
        have hpx := bh_p1XorC_eq (sF := sF) hchAll ω
        dsimp only [mkP1] at hpx ⊢
        rw [stepInput_openLin_eq_setOpened hsp.1 (hsp.2.trans hval),
          splitHCom_setOpened_aux _ _ _ (linE_not_user ..), hpx, Bool.xor_comm b, hval]
        have heff : bhEff (bhOpenEState (cap κ) κ mId sp.idB sS (L.get ω ^^ mask ω)) sF ω =
            bhEff sS sF ω := by
          rw [bh_eff_openE_eq hm hbe hsh hq1 hb (L.get ω ^^ mask ω) ω,
            show (((L.get ω ^^ mask ω) ^^ b) ^^
                xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice) = L.get ω by
              dsimp only [mask]
              cases L.get ω <;> cases xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).choice <;> cases b <;> rfl]
          exact congrArg (bhEff sS sF) (L.set_get ω)
        rw [heff]
        dsimp only [bhOpenEState]
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
        h0, h1, ↓reduceIte, hg, Bool.false_eq_true])

/-! ### 8. `commitV` -/

private def bhCommitVState (c κ mId idV : ℕ) (sS : HComMulSimState) (d : Bool) :
    HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p1 := { sS.hyb.p1 with
      beaverV := Function.update sS.hyb.p1.beaverV mId (some false) } }
    hcom := sS.hcom.setOpened 1 (linCheckV c κ mId idV d) false }

private theorem bh_v_eq_u_xor_ab {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {a b d e : Bool}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    (xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) ^^
      (d && xorRange (bhEffC sS sF ω mId) (mulCheckReps κ))) =
      (((xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^ (e && bhEffR sS sF ω mId)) ^^
        (d && e)) ^^ (a && b)) := by
  have hR : bhEffR sS sF ω mId = (a ^^ d) := by simp [bhEffR, hm, hd, hq0, ha]
  rw [bh_xor_v0_eq, bh_xor_c_of_beaverE hm hq1 he hb ω, hR]
  exact bh_beaver_v_eq_u_xor_ab _ a b d e

private theorem bh_v_of_shares {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {a b d e uI vI : Bool}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (hsh : (sF.mulSlots mId).shares = some (uI, vI)) (hvEq : vI = (uI ^^ (a && b)))
    (ω : BHCoinSpace c κ) :
    (xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) ^^
      (d && xorRange (bhEffC sS sF ω mId) (mulCheckReps κ))) = vI := by
  rw [bh_v_eq_u_xor_ab hm hq0 hq1 ha hb hd he ω, bh_xor_u0_of_shares hm hsh hd he ω, hvEq]
  cases uI <;> cases (d && e) <;> cases (e && bhEffR sS sF ω mId) <;> cases (a && b) <;> rfl

private theorem bh_linCheckV_spec {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h1 : (1 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF mId) (hm : mId < c)
    {sp : MulSpec} (hidV : sp.idV < c) {d vI : Bool}
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true) (ef : MulEff)
    (hv : (xorRange (fun j => ef.rV mId j 0) (mulCheckReps κ) ^^
      (d && xorRange (ef.c mId) (mulCheckReps κ))) = vI) :
    let bk := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 1 sp.idV vI)
      (ef.aux c κ)).hcom.bank 1
    bk.allCommitted (linCheckV c κ mId sp.idV d) = true ∧
      xorBits bk.bits (linCheckV c κ mId sp.idV d) = false := by
  have hC : ∀ j < mulCheckReps κ,
      ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 1 sp.idV vI)
        (ef.aux c κ)).hcom.bank 1).bits (slotChoiceC c κ mId j) = some (ef.c mId j) := fun j hj =>
    bh_bits_slotChoiceC ef h1 hj ((hs.recvVSlotC hm j hj).trans (hrvAll j hj))
  have hV0 : ∀ j < mulCheckReps κ,
      ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 1 sp.idV vI)
        (ef.aux c κ)).hcom.bank 1).bits (slotRecvV c κ mId j 0) = some (ef.rV mId j 0) :=
    fun j hj => bh_bits_slotRecvV ef h1 hj (Nat.succ_pos _)
      ((hs.recvVSlotV hm j hj 0 (Nat.succ_pos _)).trans (hrvAll j hj))
  have hIdV : ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 1 sp.idV vI)
      (ef.aux c κ)).hcom.bank 1).bits sp.idV = some vI := by
    rw [splitHCom_bits_user_honest h1 hidV]
    simp [HComAndState.setBit]
  refine ⟨?_, ?_⟩
  · rw [allCommitted_eq_true_iff]
    intro x hx
    simp only [linCheckV, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
    rcases hx with (⟨j, hj, rfl⟩ | hx) | rfl
    · simp [hV0 j hj]
    · cases d
      · simp at hx
      · simp only [↓reduceIte, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, hj, rfl⟩
        simp [hC j hj]
    · simp [hIdV]
  · rw [xorBits_linCheckV, hIdV, Option.getD_some]
    have hxv : xorRange (fun j => (((splitHCom c (c + c * mulSlotStride κ) C sS.hcom
          (sF.hcomAnd.setBit 1 sp.idV vI) (ef.aux c κ)).hcom.bank 1).bits
            (slotRecvV c κ mId j 0)).getD false) (mulCheckReps κ) =
        xorRange (fun j => ef.rV mId j 0) (mulCheckReps κ) :=
      xorRange_congr fun j hj => by simp [hV0 j hj]
    have hxc : xorRange (fun j => (((splitHCom c (c + c * mulSlotStride κ) C sS.hcom
          (sF.hcomAnd.setBit 1 sp.idV vI) (ef.aux c κ)).hcom.bank 1).bits
            (slotChoiceC c κ mId j)).getD false) (mulCheckReps κ) =
        xorRange (ef.c mId) (mulCheckReps κ) :=
      xorRange_congr fun j hj => by simp [hC j hj]
    rw [hxv, hxc, hv]
    exact Bool.xor_self vI

private theorem bh_commitV_inv {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF1 : HComMulState}
    (hInv1 : BHInv c κ C sS sF1) (hm : mId < c) {sp : MulSpec} {a b d e uI vI : Bool}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp) (hidV : sp.idV < c)
    (ha : (sF1.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF1.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (hsh : (sF1.mulSlots mId).shares = some (uI, vI)) (hvEq : vI = (uI ^^ (a && b)))
    (hvNone : (sF1.hcomAnd.hcom.bank 1).bits sp.idV = none)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true) :
    (∀ ω : BHCoinSpace c κ,
      bhEff (bhCommitVState c κ mId sp.idV sS d) (bhCommitOutF sF1 mId 1 sp.idV vI) ω =
        bhEff sS sF1 ω) ∧
    BHInv c κ C (bhCommitVState c κ mId sp.idV sS d) (bhCommitOutF sF1 mId 1 sp.idV vI) := by
  have hno := bh_notMem h0 h1
  have hbF : ∀ q, OptExt (sF1.hcomAnd.hcom.bank q).bits
      ((bhCommitOutF sF1 mId 1 sp.idV vI).hcomAnd.hcom.bank q).bits :=
    bh_setBit_optExt vI hvNone
  have heff : ∀ ω : BHCoinSpace c κ,
      bhEff (bhCommitVState c κ mId sp.idV sS d) (bhCommitOutF sF1 mId 1 sp.idV vI) ω =
        bhEff sS sF1 ω := fun ω =>
    hInv1.eff_eq_of_bitsExt hbF (bhCommitOutF_shares sF1 mId 1 sp.idV vI) ω
  have hbitsS := bh_setOpened_bits sS.hcom 1 (linCheckV c κ mId sp.idV d) false
  refine ⟨heff, hInv1.corrupt, (hInv1.hcom.setBitF_honest h1 hidV vI).setOpenedS_honest h1 _ _,
    hInv1.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, ?_, ?_⟩
  · by_cases hme : m = mId
    · subst hme
      have hs := ((hInv1.sess m).of_same_bits
        (sS' := { sS with hcom := sS.hcom.setOpened 1 (linCheckV c κ m sp.idV d) false })
        rfl rfl rfl rfl hbitsS (fun _ => OptExt.refl _)).of_commitOut 1 sp.idV vI hvNone
      exact { hs with beaverVImp := fun _ => ⟨sp, uI, vI, hq1,
        (bhCommitOutF_shares ..).trans hsh,
        by simp [bhCommitOutF, HComMulState.setBankBit],
        by simp [bhCommitOutF, HComMulState.setBankBit, HComMulState.setMul]⟩ }
    · exact (hInv1.sess m).frame
        { bv := Function.update_of_ne hme _ _
          slot := by simp [bhCommitOutF, HComMulState.setBankBit, HComMulState.setMul, hme]
          bitsF := hbF
          slot0 := fun _ => by simp [bhCommitVState, hbitsS 0]
          slot1 := fun _ => by simp [bhCommitVState, hbitsS 1] }
  · refine (hInv1.openSound.mono hno (fun _ => rfl) hbF (fun _ => OptExt.refl _)
      (fun ω => ⟨ω, heff ω⟩)).setOpened hno 1 (linCheckV c κ mId sp.idV d) false fun ω => ?_
    dsimp only
    rw [heff ω]
    exact bh_linCheckV_spec h1 (hInv1.sess mId) hm hidV hrvAll (bhEff sS sF1 ω)
      (bh_v_of_shares hm hq0 hq1 ha hb hd he hsh hvEq ω)
  · refine hInv1.openTag.of_setOpened 1 (linCheckV c κ mId sp.idV d) false rfl
      (fun _ _ _ _ h0 _ => absurd h0 (by decide)) (fun _ _ h => h)
      (fun m idB _ _ _ heq => by
        have hh := congrArg List.head? heq
        rw [linE_head, linCheckV_head, Option.some.injEq] at hh
        exact False.elim (slotChoiceC_ne_slotRecvV (Nat.succ_pos κ) (Nat.succ_pos κ)
          (Nat.succ_pos _) hh))
      (fun _ _ h => h) (fun _ _ _ _ _ h0 _ => absurd h0 (by decide)) (fun _ h => h)
      (fun m idV' d' _ _ _ heq => by
        have hme : m = mId := (slotRecvV_inj (t₁ := 0) (t₂ := 0) (Nat.succ_pos κ)
          (Nat.succ_pos _) (Nat.succ_pos κ) (Nat.succ_pos _)
          (by simpa [linCheckV_head] using congrArg List.head? heq)).1
        subst hme
        simp [bhCommitVState])
      (fun m h => by by_cases hme : m = mId <;> simp [bhCommitVState, hme, h])

private theorem bh_commitV_real_eq {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF mId) (hm : mId < c) {sp : MulSpec} {d uI vI : Bool}
    (hidV : sp.idV < c) (hvNone : (sF.hcomAnd.hcom.bank 1).bits sp.idV = none)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true)
    (hsh : (sF.mulSlots mId).shares = some (uI, vI)) (ef : MulEff)
    (hv : (xorRange (fun j => ef.rV mId j 0) (mulCheckReps κ) ^^
      (d && xorRange (ef.c mId) (mulCheckReps κ))) = vI) :
    (⟨mkP0 κ sS.hyb.p0 sF ef,
      { mkP1 κ sS.hyb.p1 sF ef with
        bits := Function.update (sF.hcomAnd.hcom.bank 1).bits sp.idV (some vI)
        beaverV := Function.update (mkP1 κ sS.hyb.p1 sF ef).beaverV mId (some vI) }⟩,
     (((splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).stepInput 1
          (.commit sp.idV vI)).2.stepInput 1 (.openLin (linCheckV c κ mId sp.idV d))).2,
     splitOT κ C sS.ot ef) =
      mkRealState c κ C (bhCommitVState c κ mId sp.idV sS d)
        (bhCommitOutF sF mId 1 sp.idV vI) ef := by
  have hsp := bh_linCheckV_spec h1 hs hm hidV hrvAll ef hv
  rw [splitHCom_commit_user_honest (Nat.le_add_right _ _) _ h1 hidV hvNone vI,
    stepInput_openLin_eq_setOpened hsp.1 hsp.2,
    splitHCom_setOpened_aux _ _ _ (linCheckV_not_user ..)]
  simp only [mkRealState, bhCommitVState, h0, h1, ↓reduceIte, bhCommitOutF_hcom]
  refine Prod.ext (congrArg₂ HComMulHybridState.mk ?_ ?_) rfl
  · simp only [mkP0, bhCommitOutF_req, bhCommitOutF_shares, bhCommitOutF_hcom,
      HComAndState.setBit]
    update_simp
  · simp only [mkP1, bhCommitOutF_req, bhCommitOutF_shares, bhCommitOutF_hcom,
      HComAndState.setBit, MulP1State.mk.injEq, true_and, and_true]
    refine ⟨by update_simp, funext fun m' => by by_cases hme : m' = mId <;> simp [hme, hsh]⟩

theorem bh_step_commitV {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.commitV mId)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.beaverV mId).isNone &&
      !sS.hyb.p1.aborted mId) = true
  · have hm : mId < cap κ :=
      (by simpa [Bool.and_eq_true] using hg : (mId < cap κ ∧ _) ∧ _).1.1
    cases hbe : sS.hyb.p1.beaverE mId with
    | none =>
      refine bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hbe]
            cases sS.hyb.p1.req mId <;> rfl)
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
            Option.isNone_map, hg, hbe]
          cases (sF.mulSlots mId).req 1 <;> rfl)
    | some e =>
      obtain ⟨hrvAll, sp, hq0, hq1, hbS⟩ := (hInv.sess mId).beaverEImp e hbe
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbS
      have hchAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.choice mId j).isSome = true :=
        fun j hj => ((hInv.sess mId).recvVImp j (hrvAll j hj)).1
      have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
      have ⟨hidA, _, _, hidV⟩ := bh_mulSpec_bounds ((hInv.sess mId).reqInB 1 sp hqF1).2
      have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
      cases hv : (sF.hcomAnd.hcom.bank 1).bits sp.idV with
      | some _ =>
        refine bh_outer_noop hInv .ack rfl
          (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, bh_simEval_queryCommit,
                bne, backdoor_queryCommit_beq_isSome, hv, Option.isSome_some, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, simEval_pure])
          (fun _ => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_some, Bool.false_eq_true,
              realOuterEval_pure])
      | none =>
        rcases bh_queryOpen_cases sS.hcom 1 (linD (cap κ) κ mId sp.idA) with hod | hod | ⟨d, hod⟩
        · refine bh_outer_noop hInv .ack rfl
            (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, bh_simEval_queryCommit,
                  bne, backdoor_queryCommit_beq_isSome, hv, Option.isSome_none, Bool.not_false,
                  ↓reduceIte, hod, simEval_pure])
            (fun _ => by
              simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
                Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_none]
              rw [bh_realOuter_queryOpen_aux h1 hInv.hcom (linD_not_user ..), hod,
                realOuterEval_pure])
        · refine bh_p1_abort (mId := mId) h0 h1 hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok
            (fun _ _ h => h) rfl
            (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, bh_simEval_queryCommit,
                  bne, backdoor_queryCommit_beq_isSome, hv, Option.isSome_none, Bool.not_false,
                  ↓reduceIte, hod]
                exact bh_simEval_abort hmF 1 _)
            (fun _ => by
              simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
                Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_none]
              rw [bh_realOuter_queryOpen_aux h1 hInv.hcom (linD_not_user ..), hod,
                realOuterEval_pure])
        · have hbd : sS.hyb.p0.beaverD mId = some d :=
            hInv.openTag.openD mId sp.idA d hm hidA (queryOpen_eq_openedLin_imp hod)
          obtain ⟨_, _, sp', hq0', _, haS⟩ := (hInv.sess mId).beaverDImp d hbd
          cases Option.some.inj (hq0'.symm.trans hq0)
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp haS
          let mkVOut (v : Bool) (ef : MulEff) := PMF.pure
            ((Sum.inr (Sum.inl MulNetR.ack) : RoutedNetR HComMulOutput HComMulCompNetR),
              (HComMulHybridState.mk (mkP0 κ sS.hyb.p0 sF ef)
                { mkP1 κ sS.hyb.p1 sF ef with
                  bits := Function.update (sF.hcomAnd.hcom.bank 1).bits sp.idV (some v)
                  beaverV := Function.update (mkP1 κ sS.hyb.p1 sF ef).beaverV mId (some v) },
             (((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
                  (ef.aux (cap κ) κ)).stepInput 1 (.commit sp.idV v)).2.stepInput 1
                (.openLin (linCheckV (cap κ) κ mId sp.idV d))).2, splitOT κ C sS.ot ef))
          refine bhStepOk_commitOut (sS' := bhCommitVState (cap κ) κ mId sp.idV sS d)
            1 h0 h1 hInv hm hq0 hq1 ha hb hbd hbe (by simpa using hv) rfl
            (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, bh_simEval_queryCommit,
                  bne, backdoor_queryCommit_beq_isSome, hv, Option.isSome_none, Bool.not_false,
                  ↓reduceIte, hod, h0, bhCommitVState])
            (fun u ef => mkVOut (u ^^ (a && b)) ef) (fun ω => ?_)
            (fun sF1 uI vI hInv1 hhcom hsh1 hvRel hmk => ?_)
          · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_none]
            rw [bh_realOuter_queryOpen_aux h1 hInv.hcom (linD_not_user ..), hod,
              realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
              realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _), realOuterEval_pure]
            have hpc := bh_p1XorC_eq (sF := sF) hchAll ω
            have hpv := bh_p1XorV_eq (sF := sF) hrvAll ω
            dsimp only [mkP1] at hpc hpv
            rw [hpc, hpv, bh_v_eq_u_xor_ab hm hq0 hq1 ha hb hbd hbe ω]
            rfl
          · have ⟨heff, hInv'⟩ := bh_commitV_inv h0 h1 hInv1 hm hq0 hq1 hidV (hhcom ▸ ha)
              (hhcom ▸ hb) hbd hbe hsh1 hvRel (hhcom ▸ hv) hrvAll
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
            refine ⟨fun ω => ?_, hInv'⟩
            dsimp only [mkVOut]
            rw [← hvRel, heff ω, ← hhcom, ← (hmk (bhEff sS sF1 ω)).1, ← (hmk (bhEff sS sF1 ω)).2]
            exact congrArg (fun t => PMF.pure (Sum.inr (Sum.inl MulNetR.ack), t))
              (bh_commitV_real_eq h0 h1 (hInv1.sess mId) hm hidV (hhcom ▸ hv) hrvAll hsh1 _
                (bh_v_of_shares (sF := sF1) hm hq0 hq1 (hhcom ▸ ha) (hhcom ▸ hb) hbd hbe hsh1
                  hvRel ω))
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1,
        ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

/-! ### 9. `finish1` and 10. `abortParty _ 1` -/

private theorem bh_finish1_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    {sp : MulSpec} {e vSim : Bool}
    (hg : (decide (mId < cap κ) && (sS.hyb.p1.outShare mId).isNone &&
      !sS.hyb.p1.aborted mId) = true)
    (hq1 : sS.hyb.p1.req mId = some sp) (hqF1 : (sF.mulSlots mId).req 1 = some sp)
    (hbe : sS.hyb.p1.beaverE mId = some e) (hbv : sS.hyb.p1.beaverV mId = some vSim)
    (h : ((sS.hcom.stepInput 1 (.queryOpen (linD (cap κ) κ mId sp.idA))).1 = none ∧
        (sS.hcom.stepInput 1 (.queryOpen (linCheckU (cap κ) κ mId sp.idU e))).1 = none) ∨
      ((sS.hcom.stepInput 1 (.queryOpen (linD (cap κ) κ mId sp.idA))).1 = none ∧
        ∃ w, (sS.hcom.stepInput 1 (.queryOpen (linCheckU (cap κ) κ mId sp.idU e))).1 =
          some (.openedLin (linCheckU (cap κ) κ mId sp.idU e) w)) ∨
      ((∃ d, (sS.hcom.stepInput 1 (.queryOpen (linD (cap κ) κ mId sp.idA))).1 =
          some (.openedLin (linD (cap κ) κ mId sp.idA) d)) ∧
        (sS.hcom.stepInput 1 (.queryOpen (linCheckU (cap κ) κ mId sp.idU e))).1 = none)) :
    BHStepOk cap κ C (.inr (.inr (.outer (.finish1 mId)))) sS sF := by
  refine bh_outer_noop hInv .ack rfl ?_ (fun _ => ?_)
  · simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv]
    rcases h with ⟨hod, hou⟩ | ⟨hod, w, hou⟩ | ⟨⟨d, hod⟩, hou⟩ <;>
      simp only [hod, hou, simEval_pure]
  · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
      Option.isNone_map, hg, hqF1, hbe, hbv, Option.map_some]
    rw [bh_realOuter_queryOpen_aux h1 hInv.hcom (linD_not_user ..),
      bh_realOuter_queryOpen_aux h1 hInv.hcom (linCheckU_not_user ..)]
    rcases h with ⟨hod, hou⟩ | ⟨hod, w, hou⟩ | ⟨⟨d, hod⟩, hou⟩ <;>
      simp only [hod, hou, realOuterEval_pure]

theorem bh_step_finish1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.finish1 mId)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.outShare mId).isNone &&
      !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨hm, hosN⟩, hab⟩ : (mId < cap κ ∧ (sS.hyb.p1.outShare mId).isNone = true) ∧
        sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
    cases hbv : sS.hyb.p1.beaverV mId with
    | none =>
      refine bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hbv]
            cases sS.hyb.p1.req mId <;> cases sS.hyb.p1.beaverE mId <;> rfl)
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1,
            ↓reduceIte, Option.isNone_map, hg, hbv, Option.map_none]
          cases (sF.mulSlots mId).req 1 <;> cases sS.hyb.p1.beaverE mId <;> rfl)
    | some vSim =>
      obtain ⟨sp, uI, vI, hq1, hsh, hbitV, hocV⟩ := (hInv.sess mId).beaverVImp (by simp [hbv])
      obtain ⟨sp', _, _, _, e, hq0, hq1', _, _, _, hbe, _⟩ := (hInv.sess mId).sharesImp uI vI hsh
      cases Option.some.inj (hq1'.symm.trans hq1)
      have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
      have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
      have hidU := (bh_mulSpec_bounds ((hInv.sess mId).reqInB 1 sp hqF1).2).2.2.1
      have hdel1 : (sF.mulSlots mId).delivered 1 = false := by
        rw [← (hInv.sess mId).out1.1, Option.isNone_iff_eq_none.mp hosN]
        rfl
      have habF : (sF.mulSlots mId).aborted 1 = false :=
        ((hInv.sess mId).ab1 hm hosN).symm.trans hab
      let lD := linD (cap κ) κ mId sp.idA
      let lU := linCheckU (cap κ) κ mId sp.idU e
      let qD := (sS.hcom.stepInput 1 (.queryOpen lD)).1
      let qU := (sS.hcom.stepInput 1 (.queryOpen lU)).1
      have hFinAbort (h : qD = some .aborted ∨ (qD = none ∧ qU = some .aborted) ∨
            (∃ d, qD = some (.openedLin lD d) ∧ qU = some .aborted)) :
          BHStepOk cap κ C (.inr (.inr (.outer (.finish1 mId)))) sS sF := by
        refine bh_p1_abort (mId := mId) h0 h1 hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok
          (fun _ _ h => h) rfl ?_ (fun _ => ?_)
        · simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv]
          rcases h with hod | ⟨hod, hou⟩ | ⟨d, hod, hou⟩ <;>
            · dsimp only [qD, qU, lD, lU] at *
              simp only [*]
              exact bh_simEval_abort hmF 1 _
        · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
            Option.isNone_map, hg, hqF1, hbe, hbv, Option.map_some]
          rw [bh_realOuter_queryOpen_aux h1 hInv.hcom (linD_not_user ..),
            bh_realOuter_queryOpen_aux h1 hInv.hcom (linCheckU_not_user ..)]
          rcases h with hod | ⟨hod, hou⟩ | ⟨d, hod, hou⟩ <;>
            · dsimp only [qD, qU, lD, lU] at *
              simp only [*, realOuterEval_pure]
      rcases bh_queryOpen_cases sS.hcom 1 lD with hod | hod | ⟨d, hod⟩
      · rcases bh_queryOpen_cases sS.hcom 1 lU with hou | hou | ⟨w, hou⟩
        · exact bh_finish1_noop h0 h1 hInv hg hq1 hqF1 hbe hbv (Or.inl ⟨hod, hou⟩)
        · exact hFinAbort (Or.inr (Or.inl ⟨hod, hou⟩))
        · exact bh_finish1_noop h0 h1 hInv hg hq1 hqF1 hbe hbv (Or.inr (Or.inl ⟨hod, w, hou⟩))
      · exact hFinAbort (Or.inl hod)
      rcases bh_queryOpen_cases sS.hcom 1 lU with hou | hou | ⟨w, hou⟩
      · exact bh_finish1_noop h0 h1 hInv hg hq1 hqF1 hbe hbv (Or.inr (Or.inr ⟨⟨d, hod⟩, hou⟩))
      · exact hFinAbort (Or.inr (Or.inr ⟨d, hod, hou⟩))
      dsimp only [lD, lU] at hod hou
      by_cases hw : (w == (d && e)) = true
      · have hbuS := hInv.openTag.openCheckU mId sp.idU e w hm hidU (queryOpen_eq_openedLin_imp hou)
        obtain ⟨sp2, u2, v2, hq0', hsh2, hbitU, hocU⟩ := (hInv.sess mId).beaverUImp hbuS
        cases Option.some.inj (hq0'.symm.trans hq0)
        rcases Prod.mk.inj (Option.some.inj (hsh2.symm.trans hsh)) with ⟨rfl, rfl⟩
        refine bhStepOk_finish 1 h0 h1 mId hInv hsh vSim rfl ?_ fun ω => ?_
        · simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv, hod, hou, hw]
          rw [simEval_qIdealBack_bind]
          simp only [HComMulState.stepBackdoor, hmF, habF, hdel1, Bool.not_false, Bool.and_self,
            hqF0, hsh, hocU, hocV, or_true, hbitU, hbitV, and_self, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_bind, simEval_pure, bhDeliverF, bhDeliverS, Fin.reduceEq]
        · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
            Option.isNone_map, hg, hqF1, hbe, hbv, hsh, Option.map_some, Option.getD_some]
          rw [bh_realOuter_queryOpen_aux h1 hInv.hcom (linD_not_user ..),
            bh_realOuter_queryOpen_aux h1 hInv.hcom (linCheckU_not_user ..), hod, hou]
          simp only [hw, ↓reduceIte, realOuterEval_pure]
          exact congrArg (fun h => PMF.pure (Sum.inr (Sum.inl MulNetR.ack), (h, _)))
            (by simpa only [mkP1, hsh, Option.map_some, Option.getD_some, Fin.reduceEq, ↓reduceIte]
              using bh_mkP_deliverF (κ := κ) (sS := sS) 1 hsh vSim (bhEff sS sF ω))
      · refine bh_p1_abort (mId := mId) h0 h1 hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok
          (fun _ _ h => h) rfl
          (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv, hod, hou, hw,
                Bool.false_eq_true]
              exact bh_simEval_abort hmF 1 _)
          (fun _ => by
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF1, hbe, hbv, Option.map_some]
            rw [bh_realOuter_queryOpen_aux h1 hInv.hcom (linD_not_user ..),
              bh_realOuter_queryOpen_aux h1 hInv.hcom (linCheckU_not_user ..), hod, hou]
            simp only [hw, Bool.false_eq_true, ↓reduceIte, realOuterEval_pure])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1,
        ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

theorem bh_step_abort1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.abortParty mId 1)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p1.outShare mId).isNone) = true
  · have hm : mId < cap κ := by
      simpa [Bool.and_eq_true] using ((Bool.and_eq_true _ _).mp hg).1
    refine bh_p1_abort (mId := mId) h0 h1 hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok
      (fun _ _ h => h) rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg]
          exact bh_simEval_abort (hInv.capF_eq.symm ▸ hm) 1 _)
      (fun _ => by
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
          Option.isNone_map, hg, realOuterEval_pure])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1,
        h0, h1, ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

end Cslib.Crypto.Protocols.UC
