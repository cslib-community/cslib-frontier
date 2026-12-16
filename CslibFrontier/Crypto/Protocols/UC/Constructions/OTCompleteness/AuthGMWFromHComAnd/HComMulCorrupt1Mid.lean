/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Early
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Probability.PMF.Bind

/-!
# Corrupt-Party-`1` Setup and Sub-Check 1 Steps (`hComMulProtocol`)

Proves `C1Step` for honest party-`0` actions `initR`, `startOT0`, and `respondChal1` when
`0 ∉ C ∧ 1 ∈ C`, together with shared challenge-opening and coin-exposure lemmas reused by the
`sendChal2` soundness step in `HComMulCorrupt1Chal2`.

## Main results

* `Cslib.Crypto.Protocols.UC.c1_step_initR`: exact `C1Step` for `initR`.
* `Cslib.Crypto.Protocols.UC.c1_step_startOT0`: exact `C1Step` for `startOT0`.
* `Cslib.Crypto.Protocols.UC.c1_step_respondChal1`: exact `C1Step` for `respondChal1`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Small `commit` monotonicity and resampling congruence helpers -/

private theorem commit_bits_optExt (h : HComAndState) (i : Fin 2) (id : ℕ) (b : Bool) :
    OptExt (h.hcom.bank i).bits (((h.stepInput i (.commit id b)).2.hcom.bank i).bits) := by
  rw [stepInput_commit_eq]
  split_ifs with hc
  · have hn : (h.hcom.bank i).bits id = none := by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      exact hc.2
    rw [setBit_bank_self]
    exact OptExt.update_of_none hn b
  · exact OptExt.refl _

private theorem commitListPure_optExt (i : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) (h : HComAndState),
      OptExt (h.hcom.bank i).bits ((commitListPure i slotFn bs n h).hcom.bank i).bits
  | 0, _ => OptExt.refl _
  | n + 1, h =>
    (commitListPure_optExt i slotFn bs n h).trans (commit_bits_optExt _ i _ _)

private theorem c1_linPair_allCommitted {b : HComState} {s1 s2 : ℕ} (e : Bool)
    (h1 : (b.bits s1).isSome = true) (h2 : (b.bits s2).isSome = true) :
    b.allCommitted (s1 :: (if e then [s2] else [])) = true := by
  rw [allCommitted_eq_true_iff]
  intro id hid
  cases e <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons,
    List.not_mem_nil, or_false] at hid
  · exact hid ▸ h1
  · rcases hid with rfl | rfl
    · exact h1
    · exact h2

private theorem c1_ot_not_delivered_of_otData_none {c κ m k : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (sp : MulSpec) (hodN : sS.hyb.p0.otData m k = none) :
    (sS.ot ⟨sp, m, k⟩).ot.delivered = false := by
  by_contra ht
  rw [Bool.not_eq_false] at ht
  rcases (hInv.ot.delivImp ⟨sp, m, k⟩ ht).2.2 with ⟨msgs, hms, _⟩
  have h := (hInv.ot.sendImp ⟨sp, m, k⟩ (by
    dsimp only at hms ⊢
    rw [hms]
    rfl)).2.2.2
  dsimp only at h
  rw [hodN] at h
  cases h

private theorem c1_mkReal_parts_congr {c κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    {sS sS' : HComMulSimState} {sF : HComMulState} {ω ω' : C1CoinSpace c κ}
    (hInv : C1Inv c κ C (sS, sF))
    (hcd1 : sS'.chal1Data = sS.chal1Data) (hcd2 : sS'.chal2Data = sS.chal2Data)
    (hdel : ∀ m k, c1OTDeliv sS' m k = c1OTDeliv sS m k)
    (hR : ∀ m, (sS.hyb.p0.rBit m).isSome = true →
      c1EffR c κ sS sF ω m = c1EffR c κ sS' sF ω' m)
    (hSub : ∀ m k (hm : m < c) (hk : k < mulCheckReps κ),
      (sS.hyb.p0.otData m k).isSome = true →
      (ω' ⟨m, hm⟩).2 ⟨k, hk⟩ = (ω ⟨m, hm⟩).2 ⟨k, hk⟩) :
    let e := c1Eff c κ sS sF ω
    let e' := c1Eff c κ sS' sF ω'
    splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e.aux c κ) =
        splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e'.aux c κ) ∧
      splitOT κ C sS.ot e = splitOT κ C sS.ot e' ∧
      (fun m => (sS.hyb.p0.rBit m).map fun _ => e.r m) =
        (fun m => (sS.hyb.p0.rBit m).map fun _ => e'.r m) ∧
      (fun m k => (sS.hyb.p0.otData m k).map fun _ => (e.rList κ m k, e.uList κ m k)) =
        (fun m k => (sS.hyb.p0.otData m k).map fun _ => (e'.rList κ m k, e'.uList κ m k)) := by
  dsimp only
  set e := c1Eff c κ sS sF ω
  set e' := c1Eff c κ sS' sF ω'
  have hMR : ∀ m k t, (sS.hyb.p0.otData m k).isSome = true → t < 2 * mulCheckReps κ →
      e.mR m k t = e'.mR m k t := fun m k t hod _ => by
    have hrb := ((hInv.sess m).otDataImp k hod).2.1
    have hm := ((hInv.sess m).rBitImp hrb).1
    have hk := ((hInv.sess m).otDataImp k hod).1
    dsimp only [e, e', c1Eff, c1EffMR, c1LensR1, c1LensR2, c1LensSub, C1SubCoins.r1Lens,
      C1SubCoins.r2Lens, StateLens.comp, StateLens.funUpdate, StateLens.snd]
    simp only [hm, hk, ↓reduceDIte, hcd1, hcd2, (hR m hrb).symm, hSub m k hm hk hod]
  have hMU : ∀ m k t, (sS.hyb.p0.otData m k).isSome = true → t < mulOTLen κ →
      e.mU m k t = e'.mU m k t := fun m k t hod ht => by
    have hrb := ((hInv.sess m).otDataImp k hod).2.1
    have hm := ((hInv.sess m).rBitImp hrb).1
    have hk := ((hInv.sess m).otDataImp k hod).1
    have hu0 : c1EffU0 c κ sS' sF ω' m k = c1EffU0 c κ sS sF ω m k := by
      dsimp only [c1EffU0, c1LensU0, c1LensSub, C1SubCoins.u0Lens, StateLens.comp,
        StateLens.funUpdate, StateLens.snd]
      simp only [hm, hk, ↓reduceDIte, hdel m k, (hR m hrb).symm, hSub m k hm hk hod]
    cases t with
    | zero => exact hu0.symm
    | succ t =>
      have hmr : c1EffMR c κ sS' sF ω' m k t = c1EffMR c κ sS sF ω m k t :=
        (hMR m k t hod (by
          dsimp [mulOTLen] at ht
          omega)).symm
      dsimp only [e, e', c1Eff, c1EffMU, c1LensU1, c1LensU2, c1LensSub, C1SubCoins.u1Lens,
        C1SubCoins.u2Lens, StateLens.comp, StateLens.funUpdate, StateLens.snd]
      simp only [hm, hk, ↓reduceDIte, hcd1, hcd2, hdel m k, hu0, hmr, hSub m k hm hk hod]
  have hmk := c1_mkReal_congr h1 sF hInv.ot hInv.bank0Supp
    (fun m k h => ((hInv.sess m).otDataImp k h).2.1) hR hMR hMU
  dsimp only [mkRealState] at hmk
  simp only [h0, h1, ↓reduceIte] at hmk
  exact ⟨congrArg (fun x => x.2.1) hmk, congrArg (fun x => x.2.2) hmk,
    congrArg (fun x => x.1.p0.rBit) hmk, congrArg (fun x => x.1.p0.otData) hmk⟩

/-! ### Action 1: `initR` -/

theorem c1_step_initR {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.initR mId)))) (sS, sF) := by
  have hcap : sF.cap = cap κ := hInv.hcom.capF 0
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.rBit mId).isNone &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hrN⟩, habF⟩ : (mId < cap κ ∧ sS.hyb.p0.rBit mId = none) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hreq : (sF.mulSlots mId).req 0 with
    | none =>
      refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, ↓reduceIte]
        rw [simEval_qIdealBack_bind simOutTag]
        simp only [HComMulState.stepBackdoor, hcap, hm, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_bind, hreq, simEval_pure]
        rfl
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hreq,
          Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true]
        exact realOuterEval_pure _ _ _
    | some sp =>
      let hc' := (sS.hcom.stepInput 0 (.commit (slotR (cap κ) κ mId) false)).2
      let sS' : HComMulSimState :=
        { sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            req := Function.update sS.hyb.p0.req mId (some sp)
            rBit := Function.update sS.hyb.p0.rBit mId (some false) } }
          hcom := hc' }
      have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
      have hbdN : sS.hyb.p0.beaverD mId = none := by
        cases hd : sS.hyb.p0.beaverD mId with
        | none => rfl
        | some d => have := (hs.beaverDImp d hd).2.1
                    simp [hrN] at this
      have hodN : ∀ k, sS.hyb.p0.otData mId k = none := fun k => by
        cases ho : sS.hyb.p0.otData mId k with
        | none => rfl
        | some _ =>
          have hrb := (hs.otDataImp k (by simp [ho])).2.1
          simp [hrN] at hrb
      have hdelEq : ∀ m k, c1OTDeliv sS' m k = c1OTDeliv sS m k := fun m k => by
        by_cases hmm : m = mId
        · subst hmm
          have hnd : ∀ sp', (sS.ot ⟨sp', m, k⟩).ot.delivered = false :=
            fun sp' => c1_ot_not_delivered_of_otData_none hInv sp' (hodN k)
          simp only [c1OTDeliv, sS', Function.update_self, hnd, Bool.false_eq_true, ↓reduceIte]
          cases sS.hyb.p0.req m <;> simp
        · simp [c1OTDeliv, sS', Function.update_of_ne hmm]
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.initR mId))))).run (sS, sF)) =
          PMF.pure (.inr (.inl .ack), (sS', sF)) := by
        erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, ↓reduceIte]
        rw [simEval_qIdealBack_bind simOutTag]
        simp only [HComMulState.stepBackdoor, hcap, hm, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_bind, hreq, simEval_pure]
        rfl
      let L := c1LensR (cap κ) κ ⟨mId, hm⟩
      have hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C)
          (.inr (.inr (.outer (.initR mId)))) (sS, sF) := by
        refine mkKernel_step_resample_bool L hsim fun ω => ?_
        erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
          hm, decide_true, hreq, Option.isSome_some, hrN, Option.map_none, Option.isNone_none,
          habF, Bool.not_false, Bool.and_self]
        rw [realOuterEval_sample_bind]
        congr 1
        funext R
        set e' := c1Eff (cap κ) κ sS' sF (L.set ω R)
        have hRself : e'.r mId = R := by
          simp only [e', c1Eff, c1EffR, hm, ↓reduceDIte, sS', hbdN]
          exact L.get_set ω R
        have hωOth : ∀ m' (hm' : m' < cap κ), m' ≠ mId →
            (L.set ω R) ⟨m', hm'⟩ = ω ⟨m', hm'⟩ := fun m' hm' hne =>
          Function.update_of_ne (fun he => hne (congrArg Fin.val he)) _ _
        obtain ⟨hsub1, hsub2, hrbM, hodM⟩ :=
          c1_mkReal_parts_congr (sS' := sS') (ω := ω) (ω' := L.set ω R) h0 h1 hInv rfl rfl hdelEq
            (fun m' hrb => by
              have hne : m' ≠ mId := fun he => by
                rw [he, hrN] at hrb
                cases hrb
              have hm' := ((hInv.sess m').rBitImp hrb).1
              simp only [c1EffR, c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst, hm',
                ↓reduceDIte, sS', Function.update_of_ne hne, hωOth m' hm' hne])
            (fun m' k hm' _ hod => by
              have hne : m' ≠ mId := fun he => by
                rw [he, hodN k] at hod
                cases hod
              exact congrFun (congrArg Prod.snd (hωOth m' hm' hne)) _)
        rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
        dsimp only [sS', mkP0]
        have hauxR : R = e'.aux (cap κ) κ 0 (slotR (cap κ) κ mId) := by
          rw [← hRself]
          exact (decodeAuxBit0_slotR (cap κ) κ mId e'.r e'.mR e'.mU).symm
        rw [hsub1, hsub2, hrbM, hodM,
          show c1Eff (cap κ) κ sS' sF (L.set ω R) = e' from rfl, hauxR,
          splitHCom_commit_aux (hInv.hcom.capS 0) (e'.aux (cap κ) κ) h0
            (c_le_slotR _ _ _) false, ← hauxR, ← hRself,
          update_option_map sS.hyb.p0.rBit e'.r mId false]
      refine c1Step_of_exact hex fun y hy => ?_
      erw [hsim, PMF.mem_support_pure_iff] at hy
      subst hy
      have hb0Ext := commit_bits_optExt sS.hcom 0 (slotR (cap κ) κ mId) false
      have hb1Eq : hc'.hcom.bank 1 = sS.hcom.hcom.bank 1 := by
        dsimp only [hc']
        rw [stepInput_commit_eq]
        split_ifs
        · exact setBit_bank_other sS.hcom 0 _ _
        · rfl
      have hRsome : ((hc'.hcom.bank 0).bits (slotR (cap κ) κ mId)).isSome = true := by
        dsimp only [hc']
        rw [stepInput_commit_eq, hInv.hcom.capS 0]
        cases hb : (sS.hcom.hcom.bank 0).bits (slotR (cap κ) κ mId) <;>
          simp [slotR_lt hm, setBit_bank_self, hb]
      refine ⟨⟨hInv.corruptEq, hInv.hcom.commitS_honest h0 _ _,
        ⟨hInv.ot.msgLen, fun s hsm => ?_, hInv.ot.delivImp⟩, fun id hge hid => ?_,
        fun m => ?_⟩, le_rfl⟩
      · obtain ⟨hm', hj', hr', hod'⟩ := hInv.ot.sendImp s hsm
        have hne : s.mId ≠ mId := fun he => by
          dsimp only at hod'
          rw [he, hodN] at hod'
          cases hod'
        exact ⟨hm', hj', by
          simp only [sS', Function.update_of_ne hne]
          exact hr', hod'⟩
      · by_cases he : id = slotR (cap κ) κ mId
        · exact ⟨mId, hm, Or.inl ⟨he, by simp [sS']⟩⟩
        · have hid0 : ((sS.hcom.hcom.bank 0).bits id).isSome = true := by
            dsimp only [sS', hc'] at hid
            rw [stepInput_commit_eq] at hid
            split_ifs at hid
            · simpa [setBit_bank_self, Function.update_of_ne he] using hid
            · exact hid
          rcases hInv.bank0Supp id hge hid0 with ⟨m', hm', ⟨rfl, hrb⟩ | hrest⟩
          · exact ⟨m', hm', Or.inl ⟨rfl, by
              by_cases hmm : m' = mId <;> simp [sS', hmm, hrb]⟩⟩
          · exact ⟨m', hm', Or.inr hrest⟩
      · by_cases hmm : m = mId
        · subst hmm
          exact
            { req0Bounds := hs.req0Bounds
              reqSim := fun sp' h' => by
                simp only [sS', Function.update_self, Option.some.injEq] at h'
                exact h' ▸ hreq
              rBitImp := fun _ => ⟨hm, by simp [sS'], hRsome⟩
              otDataImp := fun k h => by simp [sS', hodN k] at h
              chal1Eq := hs.chal1Eq
              chal1Imp := fun k e y a h => by
                have := (hs.chal1Imp k e y a h).1
                simp [hodN k] at this
              chal2Eq := hs.chal2Eq
              chal2Imp := fun k e y a h => by
                have := (hs.chal2Imp k e y a h).1
                simp [hodN k] at this
              sessOkImp := fun k h => by
                rcases Option.isSome_iff_exists.mp (hs.sessOkImp k h).1 with ⟨⟨e, y, a⟩, hc⟩
                have := (hs.chal2Imp k e y a hc).1
                simp [hodN k] at this
              beaverDImp := fun d h => by simp [sS', hbdN] at h
              beaverUNone := hs.beaverUNone
              beaverUSome := fun h => by
                rcases hs.beaverUSome h with ⟨_, _, _, _, _, hd, _⟩
                simp [hbdN] at hd
              outImp := hs.outImp, delivEq := hs.delivEq, abortEq := hs.abortEq }
        · exact (hInv.sess m).frame
            { req := Function.update_of_ne hmm _ _, rBit := Function.update_of_ne hmm _ _ }
            rfl (hdelEq m) hb0Ext (by
              dsimp only [sS']
              rw [hb1Eq]
              exact OptExt.refl _)
            (OptExt.refl _)
  · refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      have hgf : (decide (mId < cap κ) && ((sF.mulSlots mId).req 0).isSome &&
          (sS.hyb.p0.rBit mId).isNone && !sS.hyb.p0.aborted mId) = false := by
        by_contra ht
        rw [Bool.not_eq_false] at ht
        simp only [Bool.and_eq_true] at ht hg
        exact hg ⟨⟨ht.1.1.1, ht.1.2⟩, ht.2⟩
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
        Option.isNone_map, hgf, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Action 2: `startOT0` -/

private theorem c1_startOT0_deliv_eq {sS sS' : HComMulSimState} {sp : MulSpec} {mId j : ℕ}
    {msgs : OTMessages (List Bool)}
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hot : sS'.ot = (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send msgs⟩ sS.ot).2)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false) (m k : ℕ) :
    c1OTDeliv sS' m k = c1OTDeliv sS m k := by
  dsimp only [c1OTDeliv]
  rw [hreq, hot]
  dsimp only [multiOTStepIn, fotFixedLenInput]
  cases sS.hyb.p0.req m with
  | none => rfl
  | some sp' =>
    simp only [↓reduceIte]
    by_cases hn : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isNone = true
    · simp only [hn, ↓reduceIte]
      by_cases hs : (⟨sp', m, k⟩ : MulOTSID) = ⟨sp, mId, j⟩
      · cases hs
        simp [hdelF]
      · simp [Function.update_of_ne hs]
    · simp [hn, Function.update_eq_self]

private theorem c1_startOT0_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    (hInv : C1Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hreqS : sS.hyb.p0.req mId = some sp) (hrbS : (sS.hyb.p0.rBit mId).isSome = true)
    (hodN : sS.hyb.p0.otData mId j = none) :
    let zsR := List.replicate (2 * mulCheckReps κ) false
    let zsU := List.replicate (mulOTLen κ) false
    let hc1 := commitListPure 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom
    let hc2 := commitListPure 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1
    let ot' := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2
    let od' := Function.update sS.hyb.p0.otData mId
      (Function.update (sS.hyb.p0.otData mId) j (some (zsR, zsU)))
    C1Inv c κ C
      ({ sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with otData := od' } }
          hcom := hc2, ot := ot' }, sF) := by
  dsimp only
  set zsR := List.replicate (2 * mulCheckReps κ) false
  set zsU := List.replicate (mulOTLen κ) false
  set hc1 := commitListPure 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom
  set hc2 := commitListPure 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1
  set ot' := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2
  have hInv1 := SplitHComInv.commitListS_honest h0 (slotMaskR c κ mId j) zsR
    (2 * mulCheckReps κ) hInv.hcom
  have hInv2 := SplitHComInv.commitListS_honest h0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hInv1
  have hb0Ext2 := commitListPure_optExt 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1
  have hb0Ext :=
    (commitListPure_optExt 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom).trans hb0Ext2
  obtain ⟨_, _, h1Oth, h1Ne, h1Some⟩ :=
    commitListPure_frame 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom
  obtain ⟨_, _, h2Oth, h2Ne, h2Some⟩ :=
    commitListPure_frame 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1
  have hb1Eq : hc2.hcom.bank 1 = sS.hcom.hcom.bank 1 :=
    (h2Oth 1 (by decide)).trans (h1Oth 1 (by decide))
  have hdelF := c1_ot_not_delivered_of_otData_none hInv sp hodN
  have hdelEq : ∀ m k,
      c1OTDeliv { sS with
        hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          otData := Function.update sS.hyb.p0.otData mId
            (Function.update (sS.hyb.p0.otData mId) j (some (zsR, zsU))) } }
        hcom := hc2, ot := ot' } m k = c1OTDeliv sS m k :=
    c1_startOT0_deliv_eq rfl rfl hdelF
  refine ⟨hInv.corruptEq, hInv2, ⟨fun s => ?_, fun s hsm => ?_, fun s hd => ?_⟩,
    fun id hge hid => ?_, fun m => ?_⟩
  · dsimp only [ot', multiOTStepIn, fotFixedLenInput]
    simp only [↓reduceIte]
    split_ifs <;> by_cases h : s = ⟨sp, mId, j⟩ <;>
      simp [h, show ∀ s, (sS.ot s).msgLen = mulOTLen κ from hInv.ot.msgLen]
  · dsimp only [ot', multiOTStepIn, fotFixedLenInput] at hsm
    simp only [↓reduceIte] at hsm
    by_cases h : s = ⟨sp, mId, j⟩
    · subst h
      exact ⟨hm, hj, hreqS, by simp⟩
    · have hsm0 : (sS.ot s).ot.senderMsgs.isSome = true := by
        split_ifs at hsm <;> simpa [Function.update_of_ne h] using hsm
      obtain ⟨hm', hj', hr', hod'⟩ := hInv.ot.sendImp s hsm0
      refine ⟨hm', hj', hr', ?_⟩
      by_cases hmm : s.mId = mId
      · simp only [hmm, Function.update_self]
        by_cases hkj : s.rep = j <;> simp [hkj, hmm ▸ hod']
      · simp [Function.update_of_ne hmm, hod']
  · dsimp only [ot', multiOTStepIn, fotFixedLenInput] at hd ⊢
    simp only [↓reduceIte] at hd ⊢
    by_cases h : s = ⟨sp, mId, j⟩
    · subst h
      split_ifs at hd <;> simp [hdelF] at hd
    · split_ifs at hd ⊢ <;>
        ( simp only [Function.update_of_ne h] at hd ⊢
          exact hInv.ot.delivImp s hd)
  · by_cases heU : ∃ t < mulOTLen κ, id = slotMaskU c κ mId j t
    · exact ⟨mId, hm, Or.inr ⟨j, hj, by simp, Or.inr heU⟩⟩
    · by_cases heR : ∃ t < 2 * mulCheckReps κ, id = slotMaskR c κ mId j t
      · exact ⟨mId, hm, Or.inr ⟨j, hj, by simp, Or.inl heR⟩⟩
      · push Not at heU heR
        rw [h2Ne id heU, h1Ne id heR] at hid
        rcases hInv.bank0Supp id hge hid with ⟨m', hm', hR | ⟨k, hk, hod, hform⟩⟩
        · exact ⟨m', hm', Or.inl hR⟩
        · refine ⟨m', hm', Or.inr ⟨k, hk, ?_, hform⟩⟩
          by_cases hmm : m' = mId
          · subst hmm
            by_cases hkj : k = j <;> simp [hkj, hod]
          · simp [Function.update_of_ne hmm, hod]
  · by_cases hmm : m = mId
    · subst hmm
      have hfr := (hInv.sess m).frame (sS' := { sS with hcom := hc2, ot := ot' }) (sF' := sF)
        {} rfl (hdelEq m) hb0Ext
        (by
          rw [hb1Eq]
          exact OptExt.refl _) (OptExt.refl _)
      exact { hfr with
        otDataImp := fun k hk => by
          simp only [Function.update_self] at hk
          by_cases hkj : k = j
          · subst hkj
            exact ⟨hj, hrbS,
              fun t ht => hb0Ext2.isSome (h1Some t ht (by
                rw [hInv.hcom.capS 0]
                exact slotMaskR_lt hm hj ht)),
              fun t ht => h2Some t ht (by
                rw [hInv1.capS 0]
                exact slotMaskU_lt hm hj ht)⟩
          · rw [Function.update_of_ne hkj] at hk
            exact hfr.otDataImp k hk
        chal1Imp := fun k e y a hc => by
          obtain ⟨hod, hcons⟩ := hfr.chal1Imp k e y a hc
          exact ⟨by
            simp only [Function.update_self]
            by_cases hkj : k = j <;> simp [hkj, hod],
            hcons⟩
        chal2Imp := fun k e y a hc => by
          obtain ⟨hod, hbC, hbV, hcons, hgood⟩ := hfr.chal2Imp k e y a hc
          exact ⟨by
            simp only [Function.update_self]
            by_cases hkj : k = j <;> simp [hkj, hod],
            hbC, hbV, hcons, hgood⟩ }
    · exact (hInv.sess m).frame
        { otData := Function.update_of_ne hmm _ _ } rfl (hdelEq m) hb0Ext (by
          rw [hb1Eq]
          exact OptExt.refl _) (OptExt.refl _)

theorem c1_step_startOT0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.startOT0 mId j)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p0.otData mId j).isNone && !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hodN⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p0.otData mId j = none) ∧ sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hrb : sS.hyb.p0.rBit mId with
    | none =>
      refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, hrb, ↓reduceIte]
        cases sS.hyb.p0.req mId <;> exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          Option.isNone_map, hg, hrb, Option.map_none]
        cases (sF.mulSlots mId).req 0 <;> exact realOuterEval_pure _ _ _
    | some rSim =>
      have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
      rcases Option.isSome_iff_exists.mp (hs.rBitImp (by simp [hrb])).2.1 with ⟨sp, hreqS⟩
      have hreqF : (sF.mulSlots mId).req 0 = some sp := hs.reqSim sp hreqS
      let K := mulCheckReps κ
      let zsR := List.replicate (2 * K) false
      let zsU := List.replicate (mulOTLen κ) false
      let hc1 := commitListPure 0 (slotMaskR (cap κ) κ mId j) zsR (2 * K) sS.hcom
      let hc2 := commitListPure 0 (slotMaskU (cap κ) κ mId j) zsU (mulOTLen κ) hc1
      let ot' := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2
      let sS' : HComMulSimState :=
        { sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            otData := Function.update sS.hyb.p0.otData mId
              (Function.update (sS.hyb.p0.otData mId) j (some (zsR, zsU))) } }
          hcom := hc2, ot := ot' }
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.startOT0 mId j))))).run (sS, sF)) =
          PMF.pure (.inr (.inl .ack), (sS', sF)) := by
        erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, hreqS, hrb, ↓reduceIte]
        exact simEval_pure simOutTag _ _
      have hcd1N : sS.chal1Data mId j = none := by
        cases h : sS.chal1Data mId j with
        | none => rfl
        | some d => rcases d with ⟨e, y, a⟩
                    have := (hs.chal1Imp j e y a h).1
                    simp [hodN] at this
      have hcd2N : sS.chal2Data mId j = none := by
        cases h : sS.chal2Data mId j with
        | none => rfl
        | some d => rcases d with ⟨e, y, a⟩
                    have := (hs.chal2Imp j e y a h).1
                    simp [hodN] at this
      have hdelF := c1_ot_not_delivered_of_otData_none hInv sp hodN
      have hdelEq : ∀ m k, c1OTDeliv sS' m k = c1OTDeliv sS m k :=
        c1_startOT0_deliv_eq rfl rfl hdelF
      have hdelN : c1OTDeliv sS' mId j = none := by
        rw [hdelEq]
        simp [c1OTDeliv, hreqS, hdelF]
      let L := c1LensSub (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
      have hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C)
          (.inr (.inr (.outer (.startOT0 mId j)))) (sS, sF) := by
        dsimp only [KernelStepEq, c1Kernel, mkKernel]
        erw [hsim, PMF.pure_bind, PMF.bind_map, PMF.map_comp]
        have hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer (.startOT0 mId j))))).run
            (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
            (uniformList (2 * K)).bind fun rM => (uniformList (2 * K + 1)).bind fun uM =>
              PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C sS' sF
                (c1Eff (cap κ) κ sS' sF (L.set ω (packSubCoins K rM uM)))) := fun ω => by
          erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
            Option.isNone_map, hg, hreqF, hrb, Option.map_some]
          rw [realOuterEval_sample_bind, eval_uniformBits]
          refine PMF.bind_congr_on_support _ _ _ fun rM hrM => ?_
          have hlr : rM.length = 2 * K := length_of_mem_support_uniformList hrM
          rw [realOuterEval_sample_bind, eval_uniformBits]
          change (uniformList (2 * K + 1)).bind _ = _
          refine PMF.bind_congr_on_support _ _ _ fun uM huM => ?_
          have hlu : uM.length = 2 * K + 1 := length_of_mem_support_uniformList huM
          set ω' := L.set ω (packSubCoins K rM uM)
          set e' := c1Eff (cap κ) κ sS' sF ω'
          have hωR : ∀ m' : Fin (cap κ), (ω' m').1 = (ω m').1 := fun m' => by
            dsimp only [ω', L, c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd]
            by_cases h : m' = ⟨mId, hm⟩ <;> simp [h]
          have hωSelf : (ω' ⟨mId, hm⟩).2 ⟨j, hj⟩ = packSubCoins K rM uM := L.get_set ω _
          have hReq : ∀ m', c1EffR (cap κ) κ sS sF ω m' = c1EffR (cap κ) κ sS' sF ω' m' :=
            fun m' => by
              simp only [c1EffR, c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst, sS',
                hωR]
          obtain ⟨hsub1, hsub2, hrbM, hodM⟩ :=
            c1_mkReal_parts_congr (sS' := sS') (ω := ω) (ω' := ω') h0 h1 hInv rfl rfl hdelEq
              (fun m' _ => hReq m') (fun m' k hm' hk' hod => by
                dsimp only [ω', L, c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd]
                by_cases hme : (⟨m', hm'⟩ : Fin _) = ⟨mId, hm⟩
                · cases hme
                  have hke : (⟨k, hk'⟩ : Fin _) ≠ ⟨j, hj⟩ := fun he => by
                    cases he
                    rw [hodN] at hod
                    cases hod
                  simp [Function.update_of_ne hke]
                · simp [Function.update_of_ne hme])
          have hrSelf : ∀ t < 2 * K, rM.getD t false = e'.mR mId j t := fun t ht => by
            dsimp only [e', c1Eff, c1EffMR, sS', c1LensR1, c1LensR2, c1LensSub, C1SubCoins.r1Lens,
              C1SubCoins.r2Lens, StateLens.comp, StateLens.funUpdate, StateLens.snd]
            by_cases ht1 : t < K
            · simp [hm, hj, ht1, hcd1N, hωSelf, packSubCoins, K]
            · have ht2 : t - K < K := by omega
              simp only [hm, hj, ht1, ht2, ↓reduceDIte, hcd2N, hωSelf, packSubCoins, K,
                Nat.add_sub_cancel' (Nat.le_of_not_lt ht1)]
          have huSelf : ∀ t < mulOTLen κ, uM.getD t false = e'.mU mId j t := fun t ht => by
            cases t with
            | zero =>
              simp [e', c1Eff, c1EffMU, c1EffU0, c1LensU0, c1LensSub, C1SubCoins.u0Lens,
                StateLens.comp, StateLens.funUpdate, StateLens.snd, hm, hj, hdelN, hωSelf,
                packSubCoins]
            | succ t =>
              dsimp only [e', c1Eff, c1EffMU, c1LensU1, c1LensU2, c1LensSub, C1SubCoins.u1Lens,
                C1SubCoins.u2Lens, StateLens.comp, StateLens.funUpdate, StateLens.snd]
              by_cases ht1 : t < K
              · simp [hm, hj, ht1, sS', hcd1N, hdelN, hωSelf, packSubCoins, K]
              · have ht2 : t - K < K := by
                  dsimp [mulOTLen, K] at ht ⊢
                  omega
                have hcd2' : sS'.chal2Data mId j = none := hcd2N
                simp only [hm, hj, ht1, ht2, ↓reduceDIte, hcd2', hdelN, hωSelf, packSubCoins, K,
                  Nat.add_sub_cancel' (Nat.le_of_not_lt ht1)]
          have hrList : rM = e'.rList κ mId j := by
            rw [← List.ofFn_getD_eq_of_length false hlr]
            dsimp only [MulEff.rList]
            congr 1
            funext t
            exact hrSelf t.val t.isLt
          have huList : uM = e'.uList κ mId j := by
            rw [← List.ofFn_getD_eq_of_length false hlu]
            dsimp only [MulEff.uList]
            congr 1
            funext t
            exact huSelf t.val t.isLt
          rw [realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
            realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
            realOuterEval_bind_of_pure (runFrom_eager_qOT h0 _ _ _), realOuterEval_pure]
          dsimp only [sS', mkP0]
          have hRm : (c1Eff (cap κ) κ sS sF ω).r mId = e'.r mId := hReq mId
          rw [hsub1, hsub2,
            splitHCom_commitList_aux (e'.aux (cap κ) κ) h0 (slotMaskR (cap κ) κ mId j) rM zsR
              (2 * K) sS.hcom (hInv.hcom.capS 0) (fun t _ => c_le_slotMaskR _ _ _ _ t)
              (fun t ht => (hrSelf t ht).trans
                (decodeAuxBit0_slotMaskR (cap κ) κ mId hj ht e'.r e'.mR e'.mU).symm),
            splitHCom_commitList_aux (e'.aux (cap κ) κ) h0 (slotMaskU (cap κ) κ mId j) uM zsU
              (mulOTLen κ) hc1
              ((commitListPure_cap 0 _ _ _ sS.hcom 0).trans (hInv.hcom.capS 0))
              (fun t _ => c_le_slotMaskU _ _ _ _ t)
              (fun t ht => (huSelf t ht).trans
                (decodeAuxBit0_slotMaskU (cap κ) κ mId hj ht e'.r e'.mR e'.mU).symm),
            hRm, hrList, huList]
          have hotEq := splitOT_send_honest h0 sS.ot e' sp mId j
            (hInv.ot.msgLen ⟨sp, mId, j⟩) ⟨zsU, zsU⟩
          dsimp only [MulEff.m1List] at hotEq ⊢
          rw [hotEq, hrbM, hodM, congrFun hodM mId,
            update2_option_map sS.hyb.p0.otData (fun m k => (e'.rList κ m k, e'.uList κ m k))
              mId j (zsR, zsU)]
        simp only [Function.comp_def, hreal]
        exact resample_subCoins L fun ω =>
          PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
            mkRealState (cap κ) κ C sS' sF (c1Eff (cap κ) κ sS' sF ω))
      refine c1Step_of_exact hex fun y hy => ?_
      erw [hsim, PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨c1_startOT0_inv h0 hInv hm hj hreqS (by simp [hrb]) hodN, le_rfl⟩
  · refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
        Option.isNone_map, hg, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Shared Sub-check 1 / Sub-check 2 helpers -/

private theorem c1_chal_derA_bit (vt v0 c' e r mr : Bool) :
    ((vt ^^ (c' && mr)) ^^ (e && (v0 ^^ (c' && r)))) =
      ((vt ^^ (e && v0)) ^^ ((mr ^^ (e && r)) && c')) := by
  cases vt <;> cases v0 <;> cases c' <;> cases e <;> cases r <;> cases mr <;> rfl

theorem c1_chal_as_der_eq {c κ mId j : ℕ} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) {c' : Bool} {vs : List Bool} (es : List Bool)
    (hcdN : (if p2 then sS.chal2Data mId j else sS.chal1Data mId j) = none)
    (hdelS : c1OTDeliv sS mId j = some (c', vs)) (ω : C1CoinSpace c κ)
    (t : Fin (mulCheckReps κ)) :
    (c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val + 1) ^^
        (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) =
      ((vs.getD ((if p2 then mulCheckReps κ else 0) + t.val + 1) false ^^
          (es.getD t.val false && vs.getD 0 false)) ^^
        ((c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val) ^^
            (es.getD t.val false && c1EffR c κ sS sF ω mId)) && c')) := by
  have hU0 : c1EffU0 c κ sS sF ω mId j =
      (vs.getD 0 false ^^ (c' && c1EffR c κ sS sF ω mId)) := by
    simp [c1EffU0, hm, hj, hdelS]
  cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] at hcdN ⊢
  · have hU : c1EffMU c κ sS sF ω mId j (t.val + 1) =
        (vs.getD (t.val + 1) false ^^ (c' && c1EffMR c κ sS sF ω mId j t.val)) := by
      simp [c1EffMU, hm, hj, t.isLt, hcdN, hdelS]
    rw [hU0, hU]
    exact c1_chal_derA_bit _ _ _ _ _ _
  · have hnl : ¬ mulCheckReps κ + t.val < mulCheckReps κ := by omega
    have hU : c1EffMU c κ sS sF ω mId j (mulCheckReps κ + t.val + 1) =
        (vs.getD (mulCheckReps κ + t.val + 1) false ^^
          (c' && c1EffMR c κ sS sF ω mId j (mulCheckReps κ + t.val))) := by
      simp [c1EffMU, hm, hj, hnl, hcdN, hdelS]
    rw [hU0, hU]
    exact c1_chal_derA_bit _ _ _ _ _ _

theorem c1_openCheckPair_splitHCom {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (hF : HComAndState) (ef : MulEff)
    (idx : ℕ → ℕ) (hidx : ∀ t < mulCheckReps κ, idx t < 2 * mulCheckReps κ)
    (linY linA : ℕ → Bool → List ℕ) (es ys as : List Bool)
    (hRS : ((sS.hcom.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hmRS : ∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ mId j t)).isSome = true)
    (hmUS : ∀ t < mulOTLen κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ mId j t)).isSome = true)
    (hY : ∀ t e, linY t e = slotMaskR c κ mId j (idx t) :: (if e then [slotR c κ mId] else []))
    (hA : ∀ t e, linA t e =
      slotMaskU c κ mId j (idx t + 1) :: (if e then [slotMaskU c κ mId j 0] else []))
    (hxorY : ∀ (bits : ℕ → Option Bool) t e, xorBits bits (linY t e) =
      ((bits (slotMaskR c κ mId j (idx t))).getD false ^^
        (e && (bits (slotR c κ mId)).getD false)))
    (hxorA : ∀ (bits : ℕ → Option Bool) t e, xorBits bits (linA t e) =
      ((bits (slotMaskU c κ mId j (idx t + 1))).getD false ^^
        (e && (bits (slotMaskU c κ mId j 0)).getD false)))
    (hnuY : ∀ t < mulCheckReps κ, (linY t (es.getD t false)).all (· < c) = false)
    (hnuA : ∀ t < mulCheckReps κ, (linA t (es.getD t false)).all (· < c) = false)
    (hys : ∀ t < mulCheckReps κ,
      ys.getD t false = (ef.mR mId j (idx t) ^^ (es.getD t false && ef.r mId)))
    (has : ∀ t < mulCheckReps κ,
      as.getD t false = (ef.mU mId j (idx t + 1) ^^ (es.getD t false && ef.mU mId j 0))) :
    openCheckPairPure linY linA es (mulCheckReps κ)
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom hF (ef.aux c κ)) =
      splitHCom c (c + c * mulSlotStride κ) C
        (setOpenedPairLoop linY linA es ys as (mulCheckReps κ) sS.hcom) hF (ef.aux c κ) := by
  have hidxU : ∀ t < mulCheckReps κ, idx t + 1 < mulOTLen κ := fun t ht => by
    have := hidx t ht
    dsimp [mulOTLen]
    omega
  rw [openCheckPairPure_eq_setOpenedPairLoop (ys := ys) (as := as)
    (fun t ht => by
      rw [hY]
      exact c1_linPair_allCommitted (es.getD t false)
        (by
          rw [splitHCom_bits_aux_some h0 (c_le_slotMaskR _ _ _ _ _) (hmRS _ (hidx t ht))]
          rfl)
        (by
          rw [splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hRS]
          rfl))
    (fun t ht => by
      rw [hA]
      exact c1_linPair_allCommitted (es.getD t false)
        (by
          rw [splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _) (hmUS _ (hidxU t ht))]
          rfl)
        (by
          rw [splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _)
            (hmUS 0 (by simp [mulOTLen]))]
          rfl))
    (fun t ht => by
      rw [hxorY, splitHCom_bits_aux_some h0 (c_le_slotMaskR _ _ _ _ _) (hmRS _ (hidx t ht)),
        splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hRS, Option.getD_some, Option.getD_some,
        hys t ht]
      simp only [MulEff.aux, decodeAuxBit0_slotMaskR _ _ _ hj (hidx t ht), decodeAuxBit0_slotR])
    (fun t ht => by
      rw [hxorA, splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _) (hmUS _ (hidxU t ht)),
        splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _) (hmUS 0 (by simp [mulOTLen])),
        Option.getD_some, Option.getD_some, has t ht]
      simp only [MulEff.aux, decodeAuxBit0_slotMaskU _ _ _ hj (hidxU t ht),
        decodeAuxBit0_slotMaskU _ _ _ hj (show 0 < mulOTLen κ by simp [mulOTLen])])]
  exact splitHCom_setOpenedPairLoop_aux hF _ _ _ _ _ _ _ _ hnuY hnuA

theorem c1_eff_chal_match {c κ mId j : ℕ} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS sS' : HComMulSimState} (sF : HComMulState) (es ys as : List Bool)
    (ω : C1CoinSpace c κ)
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD)
    (hot : sS'.ot = sS.ot)
    (hcd1 : sS'.chal1Data = if p2 then sS.chal1Data else
      Function.update sS.chal1Data mId (Function.update (sS.chal1Data mId) j (some (es, ys, as))))
    (hcd2 : sS'.chal2Data = if p2 then
      Function.update sS.chal2Data mId (Function.update (sS.chal2Data mId) j (some (es, ys, as)))
      else sS.chal2Data)
    (hys : ∀ t < mulCheckReps κ, ys.getD t false =
      (c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t) ^^
        (es.getD t false && c1EffR c κ sS sF ω mId)))
    (has : ∀ t < mulCheckReps κ, as.getD t false =
      (c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t + 1) ^^
        (es.getD t false && c1EffU0 c κ sS sF ω mId j))) :
    c1Eff c κ sS' sF ω = c1Eff c κ sS sF ω := by
  have hR : ∀ m, c1EffR c κ sS' sF ω m = c1EffR c κ sS sF ω m := fun m => by
    simp only [c1EffR, hreq, hbd]
  have hdel : ∀ m k, c1OTDeliv sS' m k = c1OTDeliv sS m k := fun m k => by
    simp only [c1OTDeliv, hreq, hot]
  have hU0 : ∀ m k, c1EffU0 c κ sS' sF ω m k = c1EffU0 c κ sS sF ω m k := fun m k => by
    simp only [c1EffU0, hdel m k, hR m]
  have hMR : ∀ m k t, c1EffMR c κ sS' sF ω m k t = c1EffMR c κ sS sF ω m k t := fun m k t => by
    by_cases hmm : m = mId
    · subst hmm
      by_cases hkj : k = j
      · subst hkj
        cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hcd1 hcd2 hys
        · by_cases ht1 : t < mulCheckReps κ
          · have hL : c1EffMR c κ sS' sF ω m k t =
                (ys.getD t false ^^ (es.getD t false && c1EffR c κ sS sF ω m)) := by
              simp only [c1EffMR, hm, hj, ht1, ↓reduceDIte, hcd1, Function.update_self, hR m]
            rw [hL, hys t ht1, Nat.zero_add, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · simp only [c1EffMR, hm, hj, ht1, ↓reduceDIte, hcd2, hR m]
        · by_cases ht1 : t < mulCheckReps κ
          · simp only [c1EffMR, hm, hj, ht1, ↓reduceDIte, hcd1, hR m]
          · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ
            · have hL : c1EffMR c κ sS' sF ω m k t =
                  (ys.getD (t - mulCheckReps κ) false ^^
                    (es.getD (t - mulCheckReps κ) false && c1EffR c κ sS sF ω m)) := by
                simp only [c1EffMR, hm, hj, ht1, ht2, ↓reduceDIte, hcd2, Function.update_self, hR m]
              rw [hL, hys _ ht2, Nat.add_sub_cancel' (Nat.le_of_not_lt ht1),
                Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            · simp only [c1EffMR, hm, hj, ht1, ht2, ↓reduceDIte]
      · cases p2 <;> simp only [c1EffMR, hcd1, hcd2, ↓reduceIte, Bool.false_eq_true,
          Function.update_self, Function.update_of_ne hkj, hR m]
    · cases p2 <;> simp only [c1EffMR, hcd1, hcd2, ↓reduceIte, Bool.false_eq_true,
        Function.update_of_ne hmm, hR m]
  ext m k t
  · exact hR m
  · exact hMR m k t
  · cases t with
    | zero => exact hU0 m k
    | succ t =>
      dsimp only [c1Eff]
      by_cases hmm : m = mId
      · subst hmm
        by_cases hkj : k = j
        · subst hkj
          cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hcd1 hcd2 has
          · by_cases ht1 : t < mulCheckReps κ
            · have hL : c1EffMU c κ sS' sF ω m k (t + 1) =
                  (as.getD t false ^^ (es.getD t false && c1EffU0 c κ sS sF ω m k)) := by
                simp only [c1EffMU, hm, hj, ht1, ↓reduceDIte, hcd1, Function.update_self, hU0 m k]
              rw [hL, has t ht1, Nat.zero_add, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            · simp only [c1EffMU, hm, hj, ht1, ↓reduceDIte, hcd2, hdel m k, hU0 m k, hMR m k t]
          · by_cases ht1 : t < mulCheckReps κ
            · simp only [c1EffMU, hm, hj, ht1, ↓reduceDIte, hcd1, hdel m k, hU0 m k, hMR m k t]
            · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ
              · have hL : c1EffMU c κ sS' sF ω m k (t + 1) =
                    (as.getD (t - mulCheckReps κ) false ^^
                      (es.getD (t - mulCheckReps κ) false && c1EffU0 c κ sS sF ω m k)) := by
                  simp only [c1EffMU, hm, hj, ht1, ht2, ↓reduceDIte, hcd2, Function.update_self,
                    hU0 m k]
                rw [hL, has _ ht2, Nat.add_sub_cancel' (Nat.le_of_not_lt ht1),
                  Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
              · simp only [c1EffMU, hm, hj, ht1, ht2, ↓reduceDIte]
        · cases p2 <;> simp only [c1EffMU, hcd1, hcd2, ↓reduceIte, Bool.false_eq_true,
            Function.update_self, Function.update_of_ne hkj, hdel m k, hU0 m k, hMR m k t]
      · cases p2 <;> simp only [c1EffMU, hcd1, hcd2, ↓reduceIte, Bool.false_eq_true,
          Function.update_of_ne hmm, hdel m k, hU0 m k, hMR m k t]
  · rfl
  · rfl

theorem c1_eff_set_chal_eq {c κ mId j : ℕ} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    (sS : HComMulSimState) (sF : HComMulState)
    (hcd : (if p2 then sS.chal2Data mId j else sS.chal1Data mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Fin (mulCheckReps κ) → Bool) :
    c1Eff c κ sS sF ((if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω ∧
    c1Eff c κ sS sF ((if p2 then c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω := by
  have hgen : ∀ ω' : C1CoinSpace c κ,
      (∀ m', (ω' m').1 = (ω m').1) →
      (∀ m' k', (m', k') ≠ (⟨mId, hm⟩, ⟨j, hj⟩) → (ω' m').2 k' = (ω m').2 k') →
      ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).u0 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).u0 →
      (if p2 then ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).r1 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).r1
        else ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).r2 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).r2) →
      (if p2 then ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).u1 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).u1
        else ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).u2 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).u2) →
      c1Eff c κ sS sF ω' = c1Eff c κ sS sF ω := fun ω' hr hoth hu0 hro huo => by
    have hR : ∀ m, c1EffR c κ sS sF ω' m = c1EffR c κ sS sF ω m := fun m => by
      simp only [c1EffR, c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst, hr]
    have hMR : ∀ m k t, c1EffMR c κ sS sF ω' m k t = c1EffMR c κ sS sF ω m k t := fun m k t => by
      dsimp only [c1EffMR, c1LensR1, c1LensR2, c1LensSub, C1SubCoins.r1Lens, C1SubCoins.r2Lens,
        StateLens.comp, StateLens.funUpdate, StateLens.snd]
      by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
        simp only [hm', hk', ↓reduceDIte, hR]
      by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin _), (⟨j, hj⟩ : Fin _))
      · cases hmk
        cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hcd hro <;>
          rcases Option.isSome_iff_exists.mp hcd with ⟨⟨_, _, _⟩, hd⟩ <;>
          by_cases ht1 : t < mulCheckReps κ <;> simp [ht1, hd, hro]
      · simp only [hoth _ _ hmk]
    have hU0 : ∀ m k, c1EffU0 c κ sS sF ω' m k = c1EffU0 c κ sS sF ω m k := fun m k => by
      dsimp only [c1EffU0, c1LensU0, c1LensSub, C1SubCoins.u0Lens, StateLens.comp,
        StateLens.funUpdate, StateLens.snd]
      by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
        simp only [hm', hk', ↓reduceDIte, hR]
      by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin _), (⟨j, hj⟩ : Fin _))
      · cases hmk
        simp only [hu0]
      · simp only [hoth _ _ hmk]
    ext m k t
    · exact hR m
    · exact hMR m k t
    · cases t with
      | zero => exact hU0 m k
      | succ t =>
        dsimp only [c1Eff, c1EffMU, c1LensU1, c1LensU2, c1LensSub, C1SubCoins.u1Lens,
          C1SubCoins.u2Lens, StateLens.comp, StateLens.funUpdate, StateLens.snd]
        by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
          simp only [hm', hk', ↓reduceDIte, hU0, hMR]
        by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin _), (⟨j, hj⟩ : Fin _))
        · cases hmk
          cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hcd huo <;>
            rcases Option.isSome_iff_exists.mp hcd with ⟨⟨_, _, _⟩, hd⟩ <;>
            by_cases ht1 : t < mulCheckReps κ <;> simp [ht1, hd, huo]
        · simp only [hoth _ _ hmk]
    · rfl
    · rfl
  cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    refine ⟨hgen _ ?_ ?_ ?_ ?_ ?_, hgen _ ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    first
    | (intro m' k' hne
       dsimp only [c1LensR1, c1LensR2, c1LensU1, c1LensU2, c1LensSub, C1SubCoins.r1Lens,
         C1SubCoins.r2Lens, C1SubCoins.u1Lens, C1SubCoins.u2Lens, StateLens.comp,
         StateLens.funUpdate, StateLens.snd]
       by_cases hm' : m' = ⟨mId, hm⟩
       · subst hm'
         have hk' : k' ≠ ⟨j, hj⟩ := fun he => hne (by rw [he])
         simp [hk']
       · simp [hm'])
    | (intro m'
       dsimp only [c1LensR1, c1LensR2, c1LensU1, c1LensU2, c1LensSub, C1SubCoins.r1Lens,
         C1SubCoins.r2Lens, C1SubCoins.u1Lens, C1SubCoins.u2Lens, StateLens.comp,
         StateLens.funUpdate, StateLens.snd]
       by_cases h : m' = ⟨mId, hm⟩ <;> simp [h])
    | (simp [c1LensR1, c1LensR2, c1LensU1, c1LensU2, c1LensSub, C1SubCoins.r1Lens,
          C1SubCoins.r2Lens, C1SubCoins.u1Lens, C1SubCoins.u2Lens, StateLens.comp,
          StateLens.funUpdate, StateLens.snd])

theorem c1_chal_expose_undeliv {c κ mId j : ℕ} {β : Type} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    (sS : HComMulSimState) (sF : HComMulState) (es : List Bool)
    (hdelN : c1OTDeliv sS mId j = none)
    (G : List Bool → List Bool → C1CoinSpace c κ → PMF β)
    (hGR : ∀ ys as ω x, G ys as ((if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = G ys as ω)
    (hGU : ∀ ys as ω x, G ys as ((if p2 then c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = G ys as ω) :
    (PMF.uniformOfFintype (C1CoinSpace c κ)).bind (fun ω =>
      G (List.ofFn fun t : Fin (mulCheckReps κ) =>
          (if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
            else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
            (es.getD t.val false && c1EffR c κ sS sF ω mId))
        (List.ofFn fun t : Fin (mulCheckReps κ) =>
          (if p2 then c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
            else c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
            (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) ω) =
    (uniformList (mulCheckReps κ)).bind fun ys =>
      (uniformList (mulCheckReps κ)).bind fun as =>
        (PMF.uniformOfFintype (C1CoinSpace c κ)).bind fun ω => G ys as ω := by
  set LR := if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩ else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩
  set LU := if p2 then c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩ else c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩
  rw [LR.uniform_expose_xor_uniformList
    (fun ω t => es.getD t.val false && c1EffR c κ sS sF ω mId)
    (fun ω x => funext fun t => by
      cases p2 <;> simp [LR, c1EffR, hm, c1LensR, c1LensR1, c1LensR2, c1LensSub,
        C1SubCoins.r1Lens, C1SubCoins.r2Lens, StateLens.comp, StateLens.funUpdate, StateLens.fst,
        StateLens.snd])
    (fun ys ω => G ys (List.ofFn fun t : Fin (mulCheckReps κ) =>
      LU.get ω t ^^ (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) ω)
    (fun ys ω x => by
      have hu : LU.get (LR.set ω x) = LU.get ω := by
        cases p2 <;> simp [LR, LU, c1LensR1, c1LensR2, c1LensU1, c1LensU2, c1LensSub,
          C1SubCoins.r1Lens, C1SubCoins.r2Lens, C1SubCoins.u1Lens, C1SubCoins.u2Lens,
          StateLens.comp, StateLens.funUpdate, StateLens.snd]
      have hu0 : c1EffU0 c κ sS sF (LR.set ω x) mId j = c1EffU0 c κ sS sF ω mId j := by
        cases p2 <;> simp [LR, c1EffU0, hm, hj, hdelN, c1LensU0, c1LensR1, c1LensR2, c1LensSub,
          C1SubCoins.u0Lens, C1SubCoins.r1Lens, C1SubCoins.r2Lens, StateLens.comp,
          StateLens.funUpdate, StateLens.snd]
      simp only [hu, hu0, hGR ys _ ω x])]
  congr 1
  funext ys
  exact LU.uniform_expose_xor_uniformList
    (fun ω t => es.getD t.val false && c1EffU0 c κ sS sF ω mId j)
    (fun ω x => funext fun t => by
      cases p2 <;> simp [LU, c1EffU0, hm, hj, hdelN, c1LensU0, c1LensU1, c1LensU2, c1LensSub,
        C1SubCoins.u0Lens, C1SubCoins.u1Lens, C1SubCoins.u2Lens, StateLens.comp,
        StateLens.funUpdate, StateLens.snd])
    (fun as ω => G ys as ω) (fun as ω x => hGU ys as ω x)

theorem c1_inv_setOpenedPairLoop {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS sS' : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv c κ C (sS, sF)) (linY linA : ℕ → Bool → List ℕ)
    (es ys as : List Bool) (n : ℕ)
    (hhc : sS'.hcom = setOpenedPairLoop linY linA es ys as n sS.hcom)
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hrb : sS'.hyb.p0.rBit = sS.hyb.p0.rBit)
    (hod : sS'.hyb.p0.otData = sS.hyb.p0.otData)
    (hot : sS'.ot = sS.ot)
    (hoth : ∀ m, m ≠ mId → P0SameAt sS sS' m)
    (hself : sS'.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1 →
      C1SessInv c κ { sS with hcom := sS'.hcom } sF mId →
      C1SessInv c κ sS' sF mId) :
    C1Inv c κ C (sS', sF) := by
  obtain ⟨hbits, hb1⟩ := setOpenedPairLoop_bits_other linY linA es ys as n sS.hcom
  have hb0' : (sS'.hcom.hcom.bank 0).bits = (sS.hcom.hcom.bank 0).bits := hhc ▸ hbits 0
  have hb1' : sS'.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1 := hhc ▸ hb1
  have hH' := hhc ▸ SplitHComInv.setOpenedPairLoopS h0 linY linA es ys as n hInv.hcom
  refine ⟨hInv.corruptEq, hH',
    ⟨by
      dsimp only
      rw [hot]
      exact hInv.ot.msgLen,
     fun s hs => by
       dsimp only at hs ⊢
       rw [hot] at hs
       rw [hreq, hod]
       exact hInv.ot.sendImp s hs,
     fun s hd => by
       dsimp only at hd ⊢
       rw [hot] at hd ⊢
       exact hInv.ot.delivImp s hd⟩,
    fun id hge hid => by
      dsimp only at hid ⊢
      rw [hrb, hod]
      exact hInv.bank0Supp id hge (hb0' ▸ hid),
    fun m => ?_⟩
  by_cases hmm : m = mId
  · subst hmm
    exact hself hb1' ((hInv.sess m).frame (sS' := { sS with hcom := sS'.hcom }) (sF' := sF)
      {} rfl (fun _ => rfl) (hb0' ▸ OptExt.refl _) (hb1' ▸ OptExt.refl _) (OptExt.refl _))
  · exact (hInv.sess m).frame (hoth m hmm) rfl (fun k => by simp only [c1OTDeliv, hreq, hot])
      (hb0' ▸ OptExt.refl _) (hb1' ▸ OptExt.refl _) (OptExt.refl _)

/-! ### Action 3: `respondChal1` -/

private theorem c1_respondChal1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (hodS : (sS.hyb.p0.otData mId j).isSome = true) (es ys as : List Bool)
    (hcons : ∀ c' vs, c1OTDeliv sS mId j = some (c', vs) →
      c1ChalConsist (mulCheckReps κ) 0 c' vs es ys as) :
    C1Inv c κ C
      ({ sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            chal1Done := Function.update sS.hyb.p0.chal1Done mId
              (Function.update (sS.hyb.p0.chal1Done mId) j true) } }
          hcom := setOpenedPairLoop (linY1 c κ mId j) (linA1 c κ mId j) es ys as
            (mulCheckReps κ) sS.hcom
          chal1Data := Function.update sS.chal1Data mId
            (Function.update (sS.chal1Data mId) j (some (es, ys, as))) }, sF) :=
  c1_inv_setOpenedPairLoop h0 hInv (linY1 c κ mId j) (linA1 c κ mId j)
    es ys as (mulCheckReps κ) rfl rfl rfl rfl rfl
    (fun _ hmm =>
      { chal1Done := Function.update_of_ne hmm _ _, cd1 := Function.update_of_ne hmm _ _ })
    (fun _ hfr => { hfr with
      chal1Eq := fun k => by
        simp only [Function.update_self]
        by_cases hkj : k = j
        · simp [hkj]
        · simpa [Function.update_of_ne hkj] using (hInv.sess mId).chal1Eq k
      chal1Imp := fun k e' y' a' hc => by
        simp only [Function.update_self] at hc
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          exact ⟨hodS, hcons⟩
        · rw [Function.update_of_ne hkj] at hc
          exact hfr.chal1Imp k e' y' a' hc })

theorem c1_step_respondChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ) (es : List Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.respondChal1 mId j es)))) (sS, sF) := by
  let K := mulCheckReps κ
  by_cases hg : (decide (mId < cap κ) && decide (j < K) && (sS.hyb.p0.otData mId j).isSome &&
      !sS.hyb.p0.chal1Done mId j && decide (es.length = K) && !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨⟨⟨⟨hm, hj⟩, hodS⟩, hc1F⟩, _⟩, _⟩ :
        ((((mId < cap κ ∧ j < K) ∧ (sS.hyb.p0.otData mId j).isSome = true) ∧
          sS.hyb.p0.chal1Done mId j = false) ∧ es.length = K) ∧
          sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    obtain ⟨_, hrbS, hmRS, hmUS⟩ := hs.otDataImp j hodS
    obtain ⟨_, hreqIS, hRS⟩ := hs.rBitImp hrbS
    rcases Option.isSome_iff_exists.mp hreqIS with ⟨sp, hreqS⟩
    have hcd1N : sS.chal1Data mId j = none := by
      have h := hs.chal1Eq j
      rw [hc1F] at h
      exact Option.not_isSome_iff_eq_none.mp (by simp [h])
    let mkS : List Bool → List Bool → HComMulSimState := fun ys as =>
      { sS with
        hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          chal1Done := Function.update sS.hyb.p0.chal1Done mId
            (Function.update (sS.hyb.p0.chal1Done mId) j true) } }
        hcom := setOpenedPairLoop (linY1 (cap κ) κ mId j) (linA1 (cap κ) κ mId j) es ys as K sS.hcom
        chal1Data := Function.update sS.chal1Data mId
          (Function.update (sS.chal1Data mId) j (some (es, ys, as))) }
    let LR1 := c1LensR1 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
    let ysOf : C1CoinSpace (cap κ) κ → List Bool := fun ω =>
      List.ofFn fun t : Fin K =>
        c1EffMR (cap κ) κ sS sF ω mId j t.val ^^
          (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
    let asOf : C1CoinSpace (cap κ) κ → List Bool := fun ω =>
      List.ofFn fun t : Fin K =>
        c1EffMU (cap κ) κ sS sF ω mId j (t.val + 1) ^^
          (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j)
    have hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.respondChal1 mId j es))))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
        PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C (mkS (ysOf ω) (asOf ω)) sF
          (c1Eff (cap κ) κ (mkS (ysOf ω) (asOf ω)) sF ω)) := fun ω => by
      have hmatch : c1Eff (cap κ) κ (mkS (ysOf ω) (asOf ω)) sF ω = c1Eff (cap κ) κ sS sF ω :=
        c1_eff_chal_match false hm hj sF es (ysOf ω) (asOf ω) ω rfl rfl rfl rfl rfl
          (fun t ht => by simp only [ysOf, List.getD_ofFn_of_lt _ ht false, Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add])
          (fun t ht => by simp only [asOf, List.getD_ofFn_of_lt _ ht false, Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add])
      erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
        Option.isSome_map, hg, K]
      rw [realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _), realOuterEval_pure]
      dsimp only
      rw [c1_openCheckPair_splitHCom h0 hj sF.hcomAnd (c1Eff (cap κ) κ sS sF ω) id
        (fun t ht => by
          dsimp only [id]
          omega) (linY1 (cap κ) κ mId j) (linA1 (cap κ) κ mId j)
        es (ysOf ω) (asOf ω) hRS hmRS hmUS
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ => by
          rw [xorBits_linY1]
          rfl)
        (fun _ _ _ => by
          rw [xorBits_linA1]
          rfl)
        (fun t _ => linY1_not_user _ _ _ _ t _) (fun t _ => linA1_not_user _ _ _ _ t _)
        (fun t ht => List.getD_ofFn_of_lt _ ht false)
        (fun t ht => List.getD_ofFn_of_lt _ ht false), hmatch]
    have hindep : ∀ ys as ω x,
        c1Eff (cap κ) κ (mkS ys as) sF (LR1.set ω x) = c1Eff (cap κ) κ (mkS ys as) sF ω ∧
        c1Eff (cap κ) κ (mkS ys as) sF
          ((c1LensU1 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
          c1Eff (cap κ) κ (mkS ys as) sF ω := fun ys as ω x =>
      c1_eff_set_chal_eq false hm hj (mkS ys as) sF (by simp [mkS]) ω x
    have hysForm : ∀ ω, ysOf ω = List.ofFn fun t : Fin K =>
        LR1.get ω t ^^ (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId) := fun ω =>
      congrArg List.ofFn (funext fun t => by simp [c1EffMR, hm, hj, t.isLt, hcd1N, LR1, K])
    cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered
    · have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.respondChal1 mId j es))))).run (sS, sF)) =
          (uniformList K).bind fun ys => (uniformList K).bind fun as =>
            PMF.pure (.inr (.inl .ack), (mkS ys as, sF)) := by
        erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, hreqS, sampleOrDeriveA, hdel, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, K]
        rw [simEval_sample_bind simOutTag, eval_uniformBits]
        congr 1
        funext ys
        rw [simEval_sample_bind simOutTag, eval_uniformBits]
        congr 1
        funext as
        exact simEval_pure simOutTag _ _
      have hdelN : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreqS, hdel]
      have hasForm : ∀ ω, asOf ω = List.ofFn fun t : Fin K =>
          (c1LensU1 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
            (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j) := fun ω => by
        dsimp only [asOf]
        congr 1
        funext t
        simp [c1EffMU, hm, hj, t.isLt, hcd1N, hdelN, K]
      have hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C)
          (.inr (.inr (.outer (.respondChal1 mId j es)))) (sS, sF) := by
        dsimp only [KernelStepEq, c1Kernel, mkKernel]
        erw [hsim, PMF.bind_map]
        simp only [Function.comp_def, hreal, hysForm, hasForm]
        erw [c1_chal_expose_undeliv false hm hj sS sF es hdelN
          (fun ys as ω => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
            mkRealState (cap κ) κ C (mkS ys as) sF (c1Eff (cap κ) κ (mkS ys as) sF ω)))
          (fun ys as ω x => by
            simp only [↓reduceIte, Bool.false_eq_true]
            rw [(hindep ys as ω x).1])
          (fun ys as ω x => by
            simp only [↓reduceIte, Bool.false_eq_true]
            rw [(hindep ys as ω x).2])]
        erw [PMF.bind_bind (uniformList K)]
        congr 1
        funext ys
        erw [PMF.bind_bind (uniformList K)]
        congr 1
        funext as
        erw [PMF.pure_bind, PMF.map_comp]
        rfl
      refine c1Step_of_exact hex fun y hy => ?_
      erw [hsim, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨ys, _, hy⟩
      erw [PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨as, _, hy⟩
      erw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨c1_respondChal1_inv h0 hInv hodS es ys as
        (fun _ _ hd => by
          rw [hdelN] at hd
          cases hd), le_rfl⟩
    · obtain ⟨habOT, hrcS, msgs, hmsgs, _, _⟩ := hInv.ot.delivImp ⟨sp, mId, j⟩ hdel
      dsimp only at habOT hrcS hmsgs
      rcases Option.isSome_iff_exists.mp hrcS with ⟨c', hrc⟩
      let vs := msgs.select c'
      let derA : List Bool → List Bool := fun ys =>
        List.ofFn fun t : Fin K =>
          ((vs.getD (0 + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
            (ys.getD t.val false && c'))
      have hdelS : c1OTDeliv sS mId j = some (c', vs) := by
        simp [c1OTDeliv, hreqS, hdel, hrc, hmsgs, vs]
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.respondChal1 mId j es))))).run (sS, sF)) =
          (uniformList K).bind fun ys =>
            PMF.pure (.inr (.inl .ack), (mkS ys (derA ys), sF)) := by
        erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, hreqS, sampleOrDeriveA, h1, decide_true, hdel,
          Bool.and_self, ↓reduceIte, hrc, OTState.receiverOutput, habOT, Bool.false_eq_true,
          hmsgs, K]
        rw [simEval_sample_bind simOutTag, eval_uniformBits]
        congr 1
        funext ys
        simp only [pure_bind]
        exact simEval_pure simOutTag _ _
      have hasDer : ∀ ω, asOf ω = derA (ysOf ω) := fun ω =>
        congrArg List.ofFn (funext fun t => by
          simpa [ysOf, List.getD_ofFn_of_lt _ t.isLt false] using
            c1_chal_as_der_eq false hm hj sF es hcd1N hdelS ω t)
      have hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C)
          (.inr (.inr (.outer (.respondChal1 mId j es)))) (sS, sF) := by
        dsimp only [KernelStepEq, c1Kernel, mkKernel]
        erw [hsim, PMF.bind_map]
        simp only [Function.comp_def, hreal, hasDer, hysForm]
        erw [LR1.uniform_expose_xor_uniformList
          (fun ω t => es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
          (fun ω x => funext fun t => by
            simp [c1EffR, hm, LR1, c1LensR, c1LensR1, c1LensSub, C1SubCoins.r1Lens,
              StateLens.comp, StateLens.funUpdate, StateLens.fst, StateLens.snd])
          (fun ys ω => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
            mkRealState (cap κ) κ C (mkS ys (derA ys)) sF
              (c1Eff (cap κ) κ (mkS ys (derA ys)) sF ω)))
          (fun ys ω x => by rw [(hindep ys (derA ys) ω x).1])]
        erw [PMF.bind_bind (uniformList K)]
        congr 1
        funext ys
        erw [PMF.pure_bind, PMF.map_comp]
        rfl
      refine c1Step_of_exact hex fun y hy => ?_
      erw [hsim, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨ys, _, hy⟩
      erw [PMF.mem_support_pure_iff] at hy
      subst hy
      refine ⟨c1_respondChal1_inv h0 hInv hodS es ys (derA ys) fun c'' vs'' hd => ?_, le_rfl⟩
      rw [hdelS] at hd
      cases hd
      intro t ht
      simp only [derA, List.getD_ofFn_of_lt _ ht false]
  · refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte, K]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
        Option.isSome_map, hg, Bool.false_eq_true, K]
      exact realOuterEval_pure _ _ _

end Cslib.Crypto.Protocols.UC
