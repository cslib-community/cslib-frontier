/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1State
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import Mathlib.Data.List.GetD

/-!
# Corrupt-Party-`1` Step Drivers and Subroutine Transitions (`hComMulProtocol`)

Proves `C1Step` for `0 ∉ C ∧ 1 ∈ C` on the universal ports, corrupt party-`1` outer actions,
and `sub1` (including corrupt receiver `1`'s `.query` and lazy OT output sampling on `.deliver`).

## Main definitions

* `C1Step`: single-step budgeted `CloseTo` obligation for the `0 ∉ C ∧ 1 ∈ C` kernel.

## Main results

* `c1Step_of_exact`, `c1Step_det`, `c1Step_noop`: step constructors.
* `c1_step_sub0`, `c1_step_inl`, `c1_step_inr_inl`, `c1_step_p1_corrupt`, `c1_step_sub1`:
  universal port, corrupt party-`1` outer, and OT subroutine transitions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### `C1Step` predicate and compact step constructors -/

/-- Single-step budgeted `CloseTo` obligation for the `0 ∉ C ∧ 1 ∈ C` kernel. -/
@[expose] def C1Step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComMulExecQ)
    (s : HComMulSimState × HComMulState) : Prop :=
  ∀ (k₁ : HComMulExecSpec q × HComMulRealState → PMF Bool)
    (k₂ : HComMulExecSpec q × (HComMulSimState × HComMulState) → PMF Bool),
    (∀ r s', C1Inv (cap κ) κ C s' →
      CloseTo ((c1Kernel (cap κ) κ C s').bind fun t => k₁ (r, t)) (k₂ (r, s'))
        (c1Budget (cap κ) κ s')) →
    CloseTo
      ((c1Kernel (cap κ) κ C s).bind fun t =>
        (Machine.closeEval (((hComMulRealEager cap κ C).handle q).run t)).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).bind k₂)
      (c1Budget (cap κ) κ s)

theorem c1Step_of_exact {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState}
    (hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C) q s)
    (hkeep : ∀ y ∈ (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).support,
      C1Inv (cap κ) κ C y.2 ∧ c1Budget (cap κ) κ y.2 ≤ c1Budget (cap κ) κ s) :
    C1Step cap κ C q s := fun _ _ hIH => by
  erw [← PMF.bind_bind, hex, PMF.bind_bind]
  refine CloseTo.bind_right _ fun y hy => ?_
  erw [PMF.bind_map]
  obtain ⟨hI, hB⟩ := hkeep y hy
  exact (hIH y.1 y.2 hI).mono hB

theorem c1Step_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s s' : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s'))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c1Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s'.1 s'.2 (c1Eff (cap κ) κ s'.1 s'.2 ω)))
    (hInv' : C1Inv (cap κ) κ C s') (hbud : c1Budget (cap κ) κ s' ≤ c1Budget (cap κ) κ s) :
    C1Step cap κ C q s :=
  c1Step_of_exact (mkKernel_step_det hsim hreal) fun y hy => by
    erw [hsim, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv', hbud⟩

theorem c1Step_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState} {r : HComMulExecSpec q} (hInv : C1Inv (cap κ) κ C s)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c1Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s.1 s.2 (c1Eff (cap κ) κ s.1 s.2 ω))) :
    C1Step cap κ C q s :=
  c1Step_det hsim hreal hInv le_rfl

/-- Congruence of `mkRealState` on `r, mR, mU` for `0 ∉ C ∧ 1 ∈ C`. -/
theorem c1_mkReal_congr {c κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    {sS : HComMulSimState} (sF : HComMulState) {e₁ e₂ : MulEff}
    (hot : C1OTInv c κ sS.hyb.p0 sS.ot) (hsupp : C1Bank0Supp c κ sS.hyb.p0 sS.hcom)
    (hodR : ∀ m j, (sS.hyb.p0.otData m j).isSome = true → (sS.hyb.p0.rBit m).isSome = true)
    (hr : ∀ m, (sS.hyb.p0.rBit m).isSome = true → e₁.r m = e₂.r m)
    (hmR : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < 2 * mulCheckReps κ →
      e₁.mR m j t = e₂.mR m j t)
    (hmU : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < mulOTLen κ →
      e₁.mU m j t = e₂.mU m j t) :
    mkRealState c κ C sS sF e₁ = mkRealState c κ C sS sF e₂ := by
  have hrl : ∀ m j, (sS.hyb.p0.otData m j).isSome = true → e₁.rList κ m j = e₂.rList κ m j :=
    fun m j h => by
      dsimp only [MulEff.rList]
      congr 1
      funext t
      exact hmR m j t.val h t.isLt
  have hul : ∀ m j, (sS.hyb.p0.otData m j).isSome = true → e₁.uList κ m j = e₂.uList κ m j :=
    fun m j h => by
      dsimp only [MulEff.uList]
      congr 1
      funext t
      exact hmU m j t.val h t.isLt
  dsimp only [mkRealState]
  simp only [h0, h1, ↓reduceIte]
  refine Prod.ext (congrArg (fun p => HComMulHybridState.mk p sS.hyb.p1) ?_) (Prod.ext ?_ ?_)
  · dsimp only [mkP0]
    congr 1
    · funext m
      cases hx : sS.hyb.p0.rBit m <;> simp [hr m, hx]
    · funext m j
      cases hx : sS.hyb.p0.otData m j with
      | none => rfl
      | some _ => simp [hrl m j (by simp [hx]), hul m j (by simp [hx])]
  · refine splitHCom_congr_aux fun i hi id hge hs => ?_
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact (hi h1).elim
    subst hi0
    rcases hsupp id hge hs with ⟨m, _, ⟨rfl, hrb⟩ | ⟨j, hj, hod, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩⟩
    · simp only [MulEff.aux, decodeAuxBit0_slotR]
      exact hr m hrb
    · simp only [MulEff.aux, decodeAuxBit0_slotMaskR c κ m hj ht]
      exact hmR m j t hod ht
    · simp only [MulEff.aux, decodeAuxBit0_slotMaskU c κ m hj ht]
      exact hmU m j t hod ht
  · funext sid
    dsimp only [splitOT]
    simp only [h0, h1, ↓reduceIte]
    cases hx : (sS.ot sid).ot.senderMsgs with
    | none => rfl
    | some _ =>
      have hod := (hot.sendImp sid (by simp [hx])).2.2.2
      simp only [Option.map_some, MulEff.m1List, hul _ _ hod, hrl _ _ hod,
        hr _ (hodR _ _ hod)]

theorem c1_mkReal_abort0 {c κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sS : HComMulSimState) (sF : HComMulState) (mId : ℕ) (e : MulEff) :
    mkRealState c κ C
      { sS with hyb := { sS.hyb with p0 :=
          { sS.hyb.p0 with aborted := Function.update sS.hyb.p0.aborted mId true } } }
      (sF.markAbort mId 0) e =
      (⟨{ mkP0 κ sS.hyb.p0 sF e with
          aborted := Function.update sS.hyb.p0.aborted mId true }, sS.hyb.p1⟩,
       (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e.aux c κ),
        splitOT κ C sS.ot e)) := by
  dsimp only [mkRealState, HComMulState.markAbort, HComMulState.setMul, mkP0]
  simp only [h0, h1, ↓reduceIte]
  have hreq : (fun m => (Function.update sF.mulSlots mId
      { sF.mulSlots mId with aborted := Function.update (sF.mulSlots mId).aborted 0 true } m).req 0)
      = fun m => (sF.mulSlots m).req 0 := funext fun m => by by_cases hm : m = mId <;> simp [hm]
  have hsh : ∀ m, (Function.update sF.mulSlots mId
      { sF.mulSlots mId with aborted := Function.update (sF.mulSlots mId).aborted 0 true } m).shares
      = (sF.mulSlots m).shares := fun m => by by_cases hm : m = mId <;> simp [hm]
  simp only [hreq, hsh]

/-! ### `sub0`, `inl`, `inr.inl`, and corrupt `P1` outer -/

theorem c1_step_sub0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 0 subQ))) (sS, sF) := by
  have ⟨hH', hfr⟩ := splitHCom_sub0_inv hInv.hcom subQ
  have hEff : ∀ hS' hF', Sub0Frame C sS.hcom sF.hcomAnd hS' hF' →
      ∀ ω, c1Eff (cap κ) κ { sS with hcom := hS' } { sF with hcomAnd := hF' } ω =
        c1Eff (cap κ) κ sS sF ω := fun hS' hF' hf ω =>
    hInv.eff_eq_of_same (sS' := { sS with hcom := hS' }) (sF' := { sF with hcomAnd := hF' })
      rfl rfl rfl rfl (fun _ _ => rfl) (hf.bitsExtF 0) ω
  refine c1Step_of_exact (mkKernel_step_sub0 subQ hInv.hcom hEff) fun y hy => ?_
  erw [closeEval_sim_sub0 cap κ C subQ sS sF (hInv.hcom.capF 0), PMF.mem_support_pure_iff] at hy
  subst hy
  refine ⟨⟨hInv.corruptEq, hH', hInv.ot,
    fun id hge hs => hInv.bank0Supp id hge ((hfr.honestBitsS 0 h0) ▸ hs), fun m => ?_⟩, le_rfl⟩
  exact (hInv.sess m).frame
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl)
    (hfr.bitsExtS 0) (hfr.bitsExtS 1) (hfr.bitsExtF 0)

theorem c1_step_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (i : Fin 2) (x : HComMulInput)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inl (i, x)) (sS, sF) := by
  have hEff : ∀ sF', InlFrame sF sF' → ∀ ω,
      c1Eff (cap κ) κ sS sF' ω = c1Eff (cap κ) κ sS sF ω := fun sF' hf ω =>
    hInv.eff_eq_of_same (sS' := sS) (sF' := sF') rfl rfl rfl rfl (fun _ _ => rfl) (hf.bitsExtF 0) ω
  refine c1Step_of_exact (mkKernel_step_inl i x hInv.hcom (hInv.toMulOutAgree h1) hEff)
    fun y hy => ?_
  erw [closeEval_sim_inl] at hy
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte] at hy
    erw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv, le_rfl⟩
  · simp only [hi, ↓reduceIte] at hy
    erw [PMF.mem_support_pure_iff] at hy
    subst hy
    have ⟨hH', hfr, hq1⟩ := inl_step_inv hInv.hcom hi x
    have h1ne : (1 : Fin 2) ≠ i := fun he => hi (he ▸ h1)
    have hcap : sF.cap = cap κ := hInv.hcom.capF 0
    refine ⟨⟨hfr.corruptEq.trans hInv.corruptEq, hH', hInv.ot, hInv.bank0Supp, fun m => ?_⟩, le_rfl⟩
    have hs : C1SessInv (cap κ) κ sS sF m := hInv.sess m
    exact { hs with
      req0Bounds := fun sp hr => (hfr.reqOther m 0 sp hr).elim (hs.req0Bounds sp)
        (fun hb => hcap ▸ hb)
      reqSim := fun sp hr => hfr.reqExt m 0 sp (hs.reqSim sp hr)
      beaverDImp := fun d hd => by
        obtain ⟨hall, hr, hba⟩ := hs.beaverDImp d hd
        exact ⟨hall, hr, fun sp hsp => (hfr.bitsExtF 0).isSome (hba sp hsp)⟩
      beaverUNone := fun hu => by
        rw [hq1 m 1 h1ne, hfr.sharesEq m]
        exact hs.beaverUNone hu
      beaverUSome := fun hu => by
        rcases hs.beaverUSome hu with ⟨sp, d, u, v, hr, hd, hr1, hsh, hv, hbu, hoc⟩
        exact ⟨sp, d, u, v, hr, hd, (hq1 m 1 h1ne).trans hr1, (hfr.sharesEq m).trans hsh,
          hv, hfr.bitsExtF 0 _ _ hbu, (congrFun (hfr.outComEq m) 0).trans hoc⟩
      delivEq := by
        rw [hfr.delivEq m]
        exact hs.delivEq
      abortEq := by
        rw [hfr.abortEq m]
        exact hs.abortEq }

theorem c1_step_inr_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inl (i, x))) (sS, sF) := by
  obtain ⟨hex, hsim⟩ := mkKernel_step_inr_inl cap κ C (c1Eff (cap κ) κ) i x sS sF
  exact c1Step_of_exact hex fun y hy => by
    erw [hsim, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv, le_rfl⟩

theorem c1_step_p1_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (q : MulNetQ) {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hq : match q with
      | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ | .sendChal1 _ _ | .verifyChal1 _ _
      | .respondChal2 _ _ _ | .openE _ | .commitV _ | .finish1 _ | .abortParty _ 1 => True
      | _ => False) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  let r : MulNetR := match q with | .sendChal1 _ _ => .challenge none | _ => .ack
  refine c1Step_noop (r := .inr (.inl r)) hInv ?_ fun ω => ?_
  · cases q <;> try (cases hq)
    all_goals try (
      rename_i p
      fin_cases p
      cases hq)
    all_goals
      erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP1 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP1, h1, ↓reduceIte, r]
      exact simEval_pure simOutTag _ _
  · cases q <;> try (cases hq)
    all_goals try (
      rename_i p
      fin_cases p
      cases hq)
    all_goals
      erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, h1, ↓reduceIte, r]
      exact realOuterEval_pure _ _ _

/-! ### `sub1`: corrupt receiver `1` input and lazy OT `.deliver` -/

private theorem c1_deliver_state_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {c' v0 : Bool}
    {v1 v2 : List Bool} (hInv : C1Inv c κ C (sS, sF))
    (hreq : sS.hyb.p0.req mId = some sp)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (habF : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c')
    (hl1 : v1.length = mulCheckReps κ) (hl2 : v2.length = mulCheckReps κ)
    (hv1 : ∀ es ys as, sS.chal1Data mId j = some (es, ys, as) →
      v1 = List.ofFn fun t : Fin (mulCheckReps κ) =>
        ((as.getD t.val false ^^ (es.getD t.val false && v0)) ^^ (ys.getD t.val false && c')))
    (hv2 : ∀ es ys as, sS.chal2Data mId j = some (es, ys, as) →
      v2 = List.ofFn fun t : Fin (mulCheckReps κ) =>
        ((as.getD t.val false ^^ (es.getD t.val false && v0)) ^^ (ys.getD t.val false && c'))) :
    let vs := v0 :: (v1 ++ v2)
    let st := sS.ot ⟨sp, mId, j⟩
    let st' : FixedLenOTState :=
      { st with ot := { st.ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } }
    C1Inv c κ C ({ sS with ot := Function.update sS.ot ⟨sp, mId, j⟩ st' }, sF) := by
  dsimp only
  set vs := v0 :: (v1 ++ v2)
  set st' : FixedLenOTState :=
    { sS.ot ⟨sp, mId, j⟩ with
      ot := { (sS.ot ⟨sp, mId, j⟩).ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } }
  set sS' := { sS with ot := Function.update sS.ot ⟨sp, mId, j⟩ st' }
  have hvsLen : vs.length = mulOTLen κ := by
    simp [vs, hl1, hl2, mulOTLen]
    omega
  have hdelOld : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreq, hdelF]
  have hdelSelf : c1OTDeliv sS' mId j = some (c', vs) := by
    simp only [c1OTDeliv, sS', hreq, Function.update_self, st', ↓reduceIte, hrc, OTMessages.select,
      ite_self]
  have hdelOth : ∀ m k, (m, k) ≠ (mId, j) → c1OTDeliv sS' m k = c1OTDeliv sS m k :=
    fun m k hne => by
      dsimp only [c1OTDeliv, sS']
      cases sS.hyb.p0.req m with
      | none => rfl
      | some sp' =>
        have hsne : (⟨sp', m, k⟩ : MulOTSID) ≠ ⟨sp, mId, j⟩ := fun he => by
          cases he
          exact hne rfl
        dsimp only
        rw [Function.update_of_ne hsne]
  refine ⟨hInv.corruptEq, hInv.hcom, ⟨fun s => ?_, fun s hs => ?_, fun s hd => ?_⟩,
    hInv.bank0Supp, fun m => ?_⟩
  · by_cases h : s = ⟨sp, mId, j⟩
    · subst h
      simp only [sS', Function.update_self, st']
      exact hInv.ot.msgLen _
    · simp only [sS', Function.update_of_ne h]
      exact hInv.ot.msgLen s
  · by_cases h : s = ⟨sp, mId, j⟩
    · subst h
      exact hInv.ot.sendImp _ hsm
    · simp only [sS', Function.update_of_ne h] at hs
      exact hInv.ot.sendImp s hs
  · by_cases h : s = ⟨sp, mId, j⟩
    · subst h
      exact ⟨by simp [sS', st', habF], by simp [sS', st', hrc], ⟨vs, vs⟩,
        by simp [sS', st'], hvsLen, hvsLen⟩
    · simp only [sS', Function.update_of_ne h] at hd ⊢
      exact hInv.ot.delivImp s hd
  · by_cases hmm : m = mId
    · subst hmm
      have hs : C1SessInv c κ sS sF m := hInv.sess m
      exact { hs with
        chal1Imp := fun k es ys as hc => by
          obtain ⟨hod, hcons⟩ := hs.chal1Imp k es ys as hc
          refine ⟨hod, fun c'' vs'' hd => ?_⟩
          by_cases hkj : k = j
          · subst hkj
            rw [hdelSelf] at hd
            cases hd
            intro t ht
            simp only [Nat.zero_add, vs, List.getD_cons_succ, List.getD_cons_zero]
            rw [List.getD_append _ _ _ _ (hl1.symm ▸ ht), hv1 es ys as hc,
              List.getD_ofFn_of_lt _ ht false]
            cases as.getD t false <;> cases (es.getD t false && v0) <;>
              cases (ys.getD t false && c') <;> rfl
          · rw [hdelOth m k (fun he => hkj (Prod.mk.inj he).2)] at hd
            exact hcons c'' vs'' hd
        chal2Imp := fun k es ys as hc => by
          obtain ⟨hod, hbC, hbV, hcons, hgood⟩ := hs.chal2Imp k es ys as hc
          refine ⟨hod, hbC, hbV, fun c'' vs'' hd => ?_, ?_⟩
          · by_cases hkj : k = j
            · subst hkj
              rw [hdelSelf] at hd
              cases hd
              intro t ht
              have hge : v1.length ≤ mulCheckReps κ + t := by omega
              simp only [vs, List.getD_cons_succ, List.getD_cons_zero]
              rw [List.getD_append_right _ _ _ _ hge, hl1, Nat.add_sub_cancel_left,
                hv2 es ys as hc, List.getD_ofFn_of_lt _ ht false]
              cases as.getD t false <;> cases (es.getD t false && v0) <;>
                cases (ys.getD t false && c') <;> rfl
            · rw [hdelOth m k (fun he => hkj (Prod.mk.inj he).2)] at hd
              exact hcons c'' vs'' hd
          · by_cases hkj : k = j
            · subst hkj
              rcases hgood with hL | ⟨_, _, hd, _⟩
              · exact Or.inl hL
              · rw [hdelOld] at hd
                cases hd
            · rcases hgood with hL | ⟨c'', vs'', hd, hce, hve⟩
              · exact Or.inl hL
              · exact Or.inr ⟨c'', vs'', (hdelOth m k (fun he => hkj (Prod.mk.inj he).2)).trans hd,
                  hce, hve⟩
        sessOkImp := fun k hk => by
          obtain ⟨hcd, c'', vs'', hd, hce, hve⟩ := hs.sessOkImp k hk
          have hkj : k ≠ j := fun he => by
            rw [he, hdelOld] at hd
            cases hd
          exact ⟨hcd, c'', vs'', (hdelOth m k (fun he => hkj (Prod.mk.inj he).2)).trans hd,
            hce, hve⟩ }
    · exact (hInv.sess m).frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
        (fun k => hdelOth m k (fun he => hmm (Prod.mk.inj he).1))
        (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)

private theorem c1_deliver_eff_props {c κ mId j : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {c' : Bool}
    (hm : mId < c) (hj : j < mulCheckReps κ) (hreq : sS.hyb.p0.req mId = some sp)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c') :
    let mkS : Bool → List Bool → List Bool → HComMulSimState := fun v0 v1 v2 =>
      let vs := v0 :: (v1 ++ v2)
      let st := sS.ot ⟨sp, mId, j⟩
      { sS with
        ot := Function.update sS.ot ⟨sp, mId, j⟩
          { st with ot := { st.ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } } }
    (∀ (ω : C1CoinSpace c κ) (v1 v2 : List Bool),
      v1.length = mulCheckReps κ →
      (sS.chal1Data mId j = none →
        v1 = List.ofFn fun t : Fin (mulCheckReps κ) =>
          (c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
            (c' && c1EffMR c κ sS sF ω mId j t.val)) →
      (sS.chal2Data mId j = none →
        v2 = List.ofFn fun t : Fin (mulCheckReps κ) =>
          (c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
            (c' && c1EffMR c κ sS sF ω mId j (mulCheckReps κ + t.val))) →
      c1Eff c κ (mkS ((c1LensU0 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω ^^
        (c' && c1EffR c κ sS sF ω mId)) v1 v2) sF ω = c1Eff c κ sS sF ω) ∧
    (∀ v0 v1 v2 (ω : C1CoinSpace c κ),
      (∀ x, c1Eff c κ (mkS v0 v1 v2) sF ((c1LensU0 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
        c1Eff c κ (mkS v0 v1 v2) sF ω) ∧
      (∀ x, c1Eff c κ (mkS v0 v1 v2) sF ((c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
        c1Eff c κ (mkS v0 v1 v2) sF ω) ∧
      (∀ x, c1Eff c κ (mkS v0 v1 v2) sF ((c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
        c1Eff c κ (mkS v0 v1 v2) sF ω)) := by
  dsimp only
  set mkS : Bool → List Bool → List Bool → HComMulSimState := fun v0 v1 v2 =>
    let vs := v0 :: (v1 ++ v2)
    let st := sS.ot ⟨sp, mId, j⟩
    { sS with
      ot := Function.update sS.ot ⟨sp, mId, j⟩
        { st with ot := { st.ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } } }
  have hdelOld : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreq, hdelF]
  have hdelSelf : ∀ v0 v1 v2, c1OTDeliv (mkS v0 v1 v2) mId j = some (c', v0 :: (v1 ++ v2)) :=
    fun v0 v1 v2 => by
      simp only [c1OTDeliv, mkS, hreq, Function.update_self, ↓reduceIte, hrc, OTMessages.select,
        ite_self]
  have hdelOth : ∀ v0 v1 v2 m k, (m, k) ≠ (mId, j) →
      c1OTDeliv (mkS v0 v1 v2) m k = c1OTDeliv sS m k := fun v0 v1 v2 m k hne => by
    dsimp only [c1OTDeliv, mkS]
    cases sS.hyb.p0.req m with
    | none => rfl
    | some sp' =>
      have hsne : (⟨sp', m, k⟩ : MulOTSID) ≠ ⟨sp, mId, j⟩ := fun he => by
        cases he
        exact hne rfl
      dsimp only
      rw [Function.update_of_ne hsne]
  constructor
  · intro ω v1 v2 hl1 hv1 hv2
    set v0 := (c1LensU0 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω ^^ (c' && c1EffR c κ sS sF ω mId)
    have hR : ∀ m, c1EffR c κ (mkS v0 v1 v2) sF ω m = c1EffR c κ sS sF ω m := fun _ => rfl
    have hMR : ∀ m k t, c1EffMR c κ (mkS v0 v1 v2) sF ω m k t = c1EffMR c κ sS sF ω m k t :=
      fun _ _ _ => rfl
    have hU0 : ∀ m k, c1EffU0 c κ (mkS v0 v1 v2) sF ω m k = c1EffU0 c κ sS sF ω m k :=
      fun m k => by
        by_cases hmk : (m, k) = (mId, j)
        · cases hmk
          simp only [c1EffU0, hm, hj, ↓reduceDIte, hdelSelf, hdelOld, List.getD_cons_zero, hR, v0]
          change ((((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).1 ^^ (c' && c1EffR c κ sS sF ω mId)) ^^
            (c' && c1EffR c κ sS sF ω mId)) = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).1
          cases ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).1 <;> cases (c' && c1EffR c κ sS sF ω mId) <;> rfl
        · simp only [c1EffU0, hdelOth v0 v1 v2 m k hmk, hR]
    ext m k t
    · exact hR m
    · exact hMR m k t
    · cases t with
      | zero => exact hU0 m k
      | succ t =>
        by_cases hmk : (m, k) = (mId, j)
        · cases hmk
          dsimp only [c1Eff, c1EffMU]
          simp only [hm, hj, ↓reduceDIte]
          have hU0' : c1EffU0 c κ (mkS v0 v1 v2) sF ω mId j = c1EffU0 c κ sS sF ω mId j := hU0 _ _
          have hMR' : c1EffMR c κ (mkS v0 v1 v2) sF ω mId j t = c1EffMR c κ sS sF ω mId j t := rfl
          by_cases ht1 : t < mulCheckReps κ
          · simp only [ht1, ↓reduceDIte]
            cases hc1 : sS.chal1Data mId j with
            | some d =>
              rcases d with ⟨es, ys, as⟩
              change (as.getD t false ^^
                  (es.getD t false && c1EffU0 c κ (mkS v0 v1 v2) sF ω mId j)) =
                (as.getD t false ^^ (es.getD t false && c1EffU0 c κ sS sF ω mId j))
              rw [hU0']
            | none =>
              change (match c1OTDeliv (mkS v0 v1 v2) mId j with
                  | some (c', vs) =>
                    vs.getD (t + 1) false ^^ (c' && c1EffMR c κ (mkS v0 v1 v2) sF ω mId j t)
                  | none => _) =
                (match c1OTDeliv sS mId j with
                  | some (c', vs) => vs.getD (t + 1) false ^^ (c' && c1EffMR c κ sS sF ω mId j t)
                  | none => _)
              rw [hdelSelf, hdelOld, hMR']
              dsimp only
              rw [List.getD_cons_succ, List.getD_append _ _ _ _ (hl1.symm ▸ ht1), hv1 hc1,
                List.getD_ofFn_of_lt _ ht1 false]
              change ((((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.2.1 ⟨t, ht1⟩ ^^
                  (c' && c1EffMR c κ sS sF ω mId j t)) ^^
                (c' && c1EffMR c κ sS sF ω mId j t)) = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.2.1 ⟨t, ht1⟩
              cases ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.2.1 ⟨t, ht1⟩ <;>
                cases (c' && c1EffMR c κ sS sF ω mId j t) <;> rfl
          · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ
            · simp only [ht1, ht2, ↓reduceDIte]
              cases hc2 : sS.chal2Data mId j with
              | some d =>
                rcases d with ⟨es, ys, as⟩
                change (as.getD (t - mulCheckReps κ) false ^^
                    (es.getD (t - mulCheckReps κ) false && c1EffU0 c κ (mkS v0 v1 v2) sF ω mId j)) =
                  (as.getD (t - mulCheckReps κ) false ^^
                    (es.getD (t - mulCheckReps κ) false && c1EffU0 c κ sS sF ω mId j))
                rw [hU0']
              | none =>
                have hge : v1.length ≤ t := by omega
                have htk : mulCheckReps κ + (t - mulCheckReps κ) = t := by omega
                change (match c1OTDeliv (mkS v0 v1 v2) mId j with
                    | some (c', vs) =>
                      vs.getD (t + 1) false ^^ (c' && c1EffMR c κ (mkS v0 v1 v2) sF ω mId j t)
                    | none => _) =
                  (match c1OTDeliv sS mId j with
                    | some (c', vs) => vs.getD (t + 1) false ^^ (c' && c1EffMR c κ sS sF ω mId j t)
                    | none => _)
                rw [hdelSelf, hdelOld, hMR']
                dsimp only
                rw [List.getD_cons_succ, List.getD_append_right _ _ _ _ hge, hl1, hv2 hc2,
                  List.getD_ofFn_of_lt _ ht2 false, htk]
                change ((((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.2.2 ⟨t - mulCheckReps κ, ht2⟩ ^^
                    (c' && c1EffMR c κ sS sF ω mId j t)) ^^
                  (c' && c1EffMR c κ sS sF ω mId j t)) =
                  ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.2.2 ⟨t - mulCheckReps κ, ht2⟩
                cases ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.2.2 ⟨t - mulCheckReps κ, ht2⟩ <;>
                  cases (c' && c1EffMR c κ sS sF ω mId j t) <;> rfl
            · simp only [ht1, ht2, ↓reduceDIte]
        · dsimp only [c1Eff, c1EffMU]
          have hd' := hdelOth v0 v1 v2 m k hmk
          have hu' := hU0 m k
          have hm' := hMR m k t
          dsimp only [mkS] at hd' hu' hm'
          simp only [hd', hu', hm']
    · rfl
    · rfl
  · intro v0 v1 v2 ω
    have hgen : ∀ (ω' : C1CoinSpace c κ),
        (∀ m', (ω' m').1 = (ω m').1) →
        (∀ m' k', (m', k') ≠ (⟨mId, hm⟩, ⟨j, hj⟩) → (ω' m').2 k' = (ω m').2 k') →
        ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).2.1 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.1 →
        ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.1 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).2.2.1 →
        c1Eff c κ (mkS v0 v1 v2) sF ω' = c1Eff c κ (mkS v0 v1 v2) sF ω :=
      fun ω' hr hoth hr1 hr2 => by
        have hR : ∀ m, c1EffR c κ (mkS v0 v1 v2) sF ω' m = c1EffR c κ (mkS v0 v1 v2) sF ω m :=
          fun m => by simp only [c1EffR, hr]
        have hMR : ∀ m k t, c1EffMR c κ (mkS v0 v1 v2) sF ω' m k t =
            c1EffMR c κ (mkS v0 v1 v2) sF ω m k t := fun m k t => by
          dsimp only [c1EffMR, c1LensR1, c1LensR2, c1LensSub, StateLens.comp,
            StateLens.funUpdate, StateLens.fst, StateLens.snd]
          by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
            simp only [hm', hk', ↓reduceDIte, hR]
          by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin c), (⟨j, hj⟩ : Fin _))
          · cases hmk
            simp only [hr1, hr2]
          · simp only [hoth _ _ hmk]
        have hU0 : ∀ m k, c1EffU0 c κ (mkS v0 v1 v2) sF ω' m k =
            c1EffU0 c κ (mkS v0 v1 v2) sF ω m k := fun m k => by
          dsimp only [c1EffU0]
          by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
            simp only [hm', hk', ↓reduceDIte, hR]
          by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin c), (⟨j, hj⟩ : Fin _))
          · cases hmk
            simp only [hdelSelf]
          · simp only [hoth _ _ hmk]
        ext m k t
        · exact hR m
        · exact hMR m k t
        · cases t with
          | zero => exact hU0 m k
          | succ t =>
            dsimp only [c1Eff, c1EffMU, c1LensU1, c1LensU2, c1LensSub, StateLens.comp,
              StateLens.funUpdate, StateLens.fst, StateLens.snd]
            by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
              simp only [hm', hk', ↓reduceDIte, hU0, hMR]
            by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin c), (⟨j, hj⟩ : Fin _))
            · cases hmk
              simp only [hdelSelf]
            · simp only [hoth _ _ hmk]
        · rfl
        · rfl
    refine ⟨fun x => hgen _ ?_ ?_ ?_ ?_, fun x => hgen _ ?_ ?_ ?_ ?_, fun x => hgen _ ?_ ?_ ?_ ?_⟩
    all_goals
      try
        intro m' k' hne
        dsimp only [c1LensU0, c1LensU1, c1LensU2, c1LensSub, StateLens.comp,
          StateLens.funUpdate, StateLens.fst, StateLens.snd]
        by_cases h1 : m' = ⟨mId, hm⟩
        · subst h1
          have h2 : k' ≠ ⟨j, hj⟩ := fun he => hne (by rw [he])
          simp [h2]
        · simp [h1]
    all_goals
      try
        intro m'
        dsimp only [c1LensU0, c1LensU1, c1LensU2, c1LensSub, StateLens.comp,
          StateLens.funUpdate, StateLens.fst, StateLens.snd]
        by_cases h : m' = ⟨mId, hm⟩ <;> simp [h]
    all_goals
      simp [c1LensU0, c1LensU1, c1LensU2, c1LensSub, StateLens.comp, StateLens.funUpdate,
        StateLens.fst, StateLens.snd]

private theorem c1_real_sub1_back_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (e : MulEff)
    (bq : SubSessionBackdoor MulOTSID OTBackdoor) {r : OTBackdoorReply}
    {ot' : MulOTSID → FixedLenOTState}
    (hstep : multiOTStepBack bq (splitOT κ C sS.ot e) = (r, ot')) :
    Machine.closeEval (((hComMulRealEager cap κ C).handle
      (.inr (.inr (.sub 1 (.inr bq))))).run (mkRealState (cap κ) κ C sS sF e)) =
      PMF.pure (.inr (.inr ⟨1, .inr r⟩),
        (mkRealState (cap κ) κ C sS sF e).1,
        (mkRealState (cap κ) κ C sS sF e).2.1, ot') := by
  erw [hComMulReal_handle_sub1, Machine.closeEval_pure]
  have h1 := congrArg Prod.fst hstep
  have h2 := congrArg Prod.snd hstep
  dsimp only [multiOTStepBack] at h1 h2
  dsimp only [mkRealState]
  rw [h1, h2]
  rfl

private theorem c1_deliver_expose_opt {Ω α β : Type} [Fintype Ω] [Nonempty Ω] {K : ℕ}
    (opt : Option α) (der : α → List Bool) (L : StateLens Ω (Fin K → Bool))
    (mask : Ω → Fin K → Bool) (hmask : ∀ ω x, mask (L.set ω x) = mask ω)
    (G : List Bool → Ω → PMF β) (hG : ∀ v ω x, G v (L.set ω x) = G v ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => G (opt.elim
        (List.ofFn fun t => L.get ω t ^^ mask ω t) der) ω) =
      (opt.elim (uniformList K) fun d => PMF.pure (der d)).bind fun v =>
        (PMF.uniformOfFintype Ω).bind fun ω => G v ω := by
  cases opt with
  | some _ =>
    dsimp only [Option.elim]
    rw [PMF.pure_bind]
  | none => exact L.uniform_expose_xor_uniformList mask hmask G hG

private theorem c1_deliver_opt_mem_len {α : Type} {K : ℕ} {opt : Option α}
    {der : α → List Bool} (hder : ∀ d, (der d).length = K) {v : List Bool}
    (hv : v ∈ (opt.elim (uniformList K) fun d => PMF.pure (der d)).support) :
    v.length = K ∧ ∀ d, opt = some d → v = der d := by
  cases opt with
  | none => exact ⟨length_of_mem_support_uniformList hv, fun _ h => by cases h⟩
  | some d =>
    dsimp only [Option.elim] at hv
    rw [PMF.mem_support_pure_iff] at hv
    subst hv
    exact ⟨hder d, fun _ h => by
      cases h
      rfl⟩

private theorem c1_deliver_sim_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {sp : MulSpec} {mId j : ℕ} {c' : Bool}
    {sS : HComMulSimState} (sF : HComMulState)
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (hreq : sS.hyb.p0.req mId = some sp)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (habF : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c') :
    let K := mulCheckReps κ
    let d1 : Bool → List Bool × List Bool × List Bool → List Bool := fun v0 d =>
      List.ofFn fun t : Fin K =>
        ((d.2.2.getD t.val false ^^ (d.1.getD t.val false && v0)) ^^ (d.2.1.getD t.val false && c'))
    let mkS : Bool → List Bool → List Bool → HComMulSimState := fun v0 v1 v2 =>
      let vs := v0 :: (v1 ++ v2)
      let st := sS.ot ⟨sp, mId, j⟩
      { sS with
        ot := Function.update sS.ot ⟨sp, mId, j⟩
          { st with ot := { st.ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } } }
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩))))).run (sS, sF)) =
      unifBool.eval.bind fun v0 =>
        ((sS.chal1Data mId j).elim (uniformList K) fun d => PMF.pure (d1 v0 d)).bind fun v1 =>
          ((sS.chal2Data mId j).elim (uniformList K) fun d => PMF.pure (d1 v0 d)).bind fun v2 =>
            PMF.pure (.inr (.inr ⟨1, .inr .ack⟩), (mkS v0 v1 v2, sF)) := by
  dsimp only
  erw [closeEval_sim_sub1]
  simp only [hComMulSimSub1, h0, h1, hm, hj, hreq, hsm, hdelF, habF, hrc, not_false_eq_true,
    decide_true, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [simEval_sample_bind simSub1Tag]
  congr 1
  funext v0
  cases sS.chal1Data mId j with
  | some d =>
    rcases d with ⟨e1, y1, a1⟩
    simp only [Option.elim, pure_bind, PMF.pure_bind]
    cases sS.chal2Data mId j with
    | some d' =>
      rcases d' with ⟨e2, y2, a2⟩
      simp only [PMF.pure_bind, simEval_pure]
      rfl
    | none =>
      dsimp only [Option.elim]
      rw [simEval_sample_bind simSub1Tag, eval_uniformBits]
      congr 1
      funext v2
      simp only [simEval_pure]
      rfl
  | none =>
    dsimp only [Option.elim]
    rw [simEval_sample_bind simSub1Tag, eval_uniformBits]
    congr 1
    funext v1
    cases sS.chal2Data mId j with
    | some d' =>
      rcases d' with ⟨e2, y2, a2⟩
      simp only [pure_bind, PMF.pure_bind, simEval_pure]
      rfl
    | none =>
      dsimp only [Option.elim]
      rw [simEval_sample_bind simSub1Tag, eval_uniformBits]
      congr 1
      funext v2
      simp only [simEval_pure]
      rfl

private theorem c1_step_sub1_deliver_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sp : MulSpec) (mId j : ℕ) (c' : Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (hreq : sS.hyb.p0.req mId = some sp)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (habF : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c') :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩)))) (sS, sF) := by
  let K := mulCheckReps κ
  let mkS : Bool → List Bool → List Bool → HComMulSimState := fun v0 v1 v2 =>
    let vs := v0 :: (v1 ++ v2)
    let st := sS.ot ⟨sp, mId, j⟩
    { sS with
      ot := Function.update sS.ot ⟨sp, mId, j⟩
        { st with ot := { st.ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } } }
  let d1 : Bool → List Bool × List Bool × List Bool → List Bool := fun v0 d =>
    List.ofFn fun t : Fin K =>
      ((d.2.2.getD t.val false ^^ (d.1.getD t.val false && v0)) ^^ (d.2.1.getD t.val false && c'))
  obtain ⟨hmatch, hindep⟩ := c1_deliver_eff_props (sF := sF) hm hj hreq hdelF hrc
  let LU0 := c1LensU0 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  let LU1 := c1LensU1 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  let LU2 := c1LensU2 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  let F : Bool → List Bool → List Bool → C1CoinSpace (cap κ) κ →
      PMF (RoutedNetR HComMulOutput HComMulCompNetR × HComMulRealState) := fun v0 v1 v2 ω =>
    PMF.pure (.inr (.inr ⟨1, .inr .ack⟩),
      mkRealState (cap κ) κ C (mkS v0 v1 v2) sF (c1Eff (cap κ) κ (mkS v0 v1 v2) sF ω))
  let v1Of : Bool → C1CoinSpace (cap κ) κ → List Bool := fun v0 ω =>
    (sS.chal1Data mId j).elim
      (List.ofFn fun t : Fin K =>
        LU1.get ω t ^^ (c' && c1EffMR (cap κ) κ sS sF ω mId j t.val))
      (d1 v0)
  let v2Of : Bool → C1CoinSpace (cap κ) κ → List Bool := fun v0 ω =>
    (sS.chal2Data mId j).elim
      (List.ofFn fun t : Fin K =>
        LU2.get ω t ^^ (c' && c1EffMR (cap κ) κ sS sF ω mId j (K + t.val)))
      (d1 v0)
  have hsim := c1_deliver_sim_eq h0 h1 sF hm hj hreq hsm hdelF habF hrc
  dsimp only at hsim
  have hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C)
      (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩)))) (sS, sF) := by
    dsimp only [KernelStepEq, c1Kernel, mkKernel]
    erw [hsim, PMF.bind_map]
    have hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩))))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
        let v0 := LU0.get ω ^^ (c' && c1EffR (cap κ) κ sS sF ω mId)
        F v0 (v1Of v0 ω) (v2Of v0 ω) ω := fun ω => by
      set v0 := LU0.get ω ^^ (c' && c1EffR (cap κ) κ sS sF ω mId)
      set ef := c1Eff (cap κ) κ sS sF ω
      have hsd : multiOTStepBack ⟨⟨sp, mId, j⟩, .deliver⟩ (splitOT κ C sS.ot ef) =
          (.ack, splitOT κ C (mkS v0 (v1Of v0 ω) (v2Of v0 ω)).ot ef) := by
        rcases Option.isSome_iff_exists.mp hsm with ⟨msgs, hmsgs⟩
        dsimp only [multiOTStepBack, fotFixedLenBackdoor]
        have hc : ((splitOT κ C sS.ot ef ⟨sp, mId, j⟩).ot.senderMsgs.isSome &&
            (splitOT κ C sS.ot ef ⟨sp, mId, j⟩).ot.receiverChoice.isSome &&
            !(splitOT κ C sS.ot ef ⟨sp, mId, j⟩).ot.aborted) = true := by
          simp [splitOT, h0, h1, hmsgs, hrc, habF]
        simp only [hc, ↓reduceIte]
        exact Prod.ext rfl (funext fun s => by
          by_cases hs : s = ⟨sp, mId, j⟩
          · subst hs
            simp [splitOT, mkS, h0, h1, hmsgs]
          · simp [splitOT, mkS, hs])
      rw [c1_real_sub1_back_eq ef _ hsd]
      dsimp only [F, mkRealState]
      have hl1 : (v1Of v0 ω).length = K := by
        dsimp only [v1Of, d1]
        cases sS.chal1Data mId j <;> simp
      rw [hmatch ω (v1Of v0 ω) (v2Of v0 ω) hl1
        (fun h => by simp [v1Of, h, LU1, K]) (fun h => by simp [v2Of, h, LU2, K])]
    simp only [Function.comp_def, hreal]
    erw [uniform_expose_xor_unifBool LU0 (fun ω => c' && c1EffR (cap κ) κ sS sF ω mId)
      (fun ω x => by
        simp [c1EffR, hm, LU0, c1LensU0, c1LensSub, StateLens.comp, StateLens.funUpdate,
          StateLens.fst, StateLens.snd])
      (fun v0 ω => F v0 (v1Of v0 ω) (v2Of v0 ω) ω)
      (fun v0 ω x => by
        have h1e : v1Of v0 (LU0.set ω x) = v1Of v0 ω := by
          dsimp only [v1Of]
          cases sS.chal1Data mId j <;>
            simp [c1EffMR, c1EffR, hm, hj, LU0, LU1, c1LensU0, c1LensU1, c1LensR1, c1LensR2,
              c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.fst, StateLens.snd]
        have h2e : v2Of v0 (LU0.set ω x) = v2Of v0 ω := by
          dsimp only [v2Of]
          cases sS.chal2Data mId j <;>
            simp [c1EffMR, c1EffR, hm, hj, LU0, LU2, c1LensU0, c1LensU2, c1LensR1, c1LensR2,
              c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.fst, StateLens.snd]
        rw [h1e, h2e]
        dsimp only [F]
        rw [(hindep v0 _ _ ω).1 x])]
    erw [PMF.bind_bind unifBool.eval]
    congr 1
    funext v0
    erw [c1_deliver_expose_opt (sS.chal1Data mId j) (d1 v0) LU1
      (fun ω t => c' && c1EffMR (cap κ) κ sS sF ω mId j t.val)
      (fun ω x => funext fun t => by
        simp [c1EffMR, c1EffR, hm, hj, LU1, c1LensU1, c1LensR1, c1LensSub,
          StateLens.comp, StateLens.funUpdate, StateLens.fst, StateLens.snd])
      (fun v1 ω => F v0 v1 (v2Of v0 ω) ω)
      (fun v1 ω x => by
        have h2e : v2Of v0 (LU1.set ω x) = v2Of v0 ω := by
          dsimp only [v2Of]
          cases sS.chal2Data mId j <;>
            simp [c1EffMR, c1EffR, hm, hj, LU1, LU2, c1LensU1, c1LensU2, c1LensR1, c1LensR2,
              c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.fst, StateLens.snd]
        rw [h2e]
        dsimp only [F]
        rw [(hindep v0 v1 _ ω).2.1 x])]
    erw [PMF.bind_bind]
    congr 1
    funext v1
    erw [c1_deliver_expose_opt (sS.chal2Data mId j) (d1 v0) LU2
      (fun ω t => c' && c1EffMR (cap κ) κ sS sF ω mId j (K + t.val))
      (fun ω x => funext fun t => by
        simp [c1EffMR, c1EffR, hm, hj, LU2, c1LensU2, c1LensR1, c1LensR2, c1LensSub,
          StateLens.comp, StateLens.funUpdate, StateLens.fst, StateLens.snd])
      (fun v2 ω => F v0 v1 v2 ω)
      (fun v2 ω x => by
        dsimp only [F]
        rw [(hindep v0 v1 v2 ω).2.2 x])]
    erw [PMF.bind_bind]
    congr 1
    funext v2
    erw [PMF.pure_bind, PMF.map_comp]
    rfl
  refine c1Step_of_exact hex fun y hy => ?_
  erw [hsim, PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨v0, _, hy⟩
  erw [PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨v1, hv1, hy⟩
  erw [PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨v2, hv2, hy⟩
  erw [PMF.mem_support_pure_iff] at hy
  subst hy
  obtain ⟨hl1, hd1⟩ := c1_deliver_opt_mem_len (K := K) (opt := sS.chal1Data mId j)
    (der := d1 v0) (fun _ => List.length_ofFn) hv1
  obtain ⟨hl2, hd2⟩ := c1_deliver_opt_mem_len (K := K) (opt := sS.chal2Data mId j)
    (der := d1 v0) (fun _ => List.length_ofFn) hv2
  exact ⟨c1_deliver_state_inv hInv hreq hsm hdelF habF hrc hl1 hl2
    (fun es ys as hc => hd1 (es, ys, as) hc) (fun es ys as hc => hd2 (es, ys, as) hc), le_rfl⟩

private theorem c1_inv_ot_update {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (sid : MulOTSID) (st' : FixedLenOTState)
    (hdelEq : ∀ m k, c1OTDeliv { sS with ot := Function.update sS.ot sid st' } m k =
      c1OTDeliv sS m k)
    (hml : st'.msgLen = mulOTLen κ)
    (hsm : st'.ot.senderMsgs = (sS.ot sid).ot.senderMsgs)
    (hdel : st'.ot.delivered = true → st'.ot.aborted = false ∧
      st'.ot.receiverChoice.isSome = true ∧
      ∃ msgs, st'.ot.senderMsgs = some msgs ∧
        msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ) :
    C1Inv c κ C ({ sS with ot := Function.update sS.ot sid st' }, sF) := by
  refine ⟨hInv.corruptEq, hInv.hcom, ⟨fun s => ?_, fun s hs => ?_, fun s hd => ?_⟩,
    hInv.bank0Supp, fun m => (hInv.sess m).frame
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (hdelEq m)
      (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)⟩
  · by_cases h : s = sid
    · subst h
      simpa using hml
    · simpa [Function.update_of_ne h] using hInv.ot.msgLen s
  · by_cases h : s = sid
    · subst h
      simp only [Function.update_self, hsm] at hs
      exact hInv.ot.sendImp _ hs
    · simp only [Function.update_of_ne h] at hs
      exact hInv.ot.sendImp s hs
  · by_cases h : s = sid
    · subst h
      simp only [Function.update_self] at hd ⊢
      exact hdel hd
    · simp only [Function.update_of_ne h] at hd ⊢
      exact hInv.ot.delivImp s hd

private theorem c1_step_sub1_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool)))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inl (i, req))))) (sS, sF) := by
  have h01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases h01 with rfl | rfl
  · refine c1Step_noop (r := .inr (.inr ⟨1, .inl none⟩)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_sub1]
      simp only [hComMulSimSub1, h0, ↓reduceIte]
      exact simEval_pure simSub1Tag _ _
    · erw [hComMulReal_handle_sub1]
      simp only [h0, ↓reduceIte]
      exact Machine.closeEval_pure _
  · rcases req with ⟨sid, x⟩
    cases x with
    | send _ =>
      refine c1Step_noop (r := .inr (.inr ⟨1, .inl none⟩)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput,
          show (1 : Fin 2) ≠ 0 by decide, Function.update_eq_self]
        exact simEval_pure simSub1Tag _ _
      · erw [hComMulReal_handle_sub1]
        simp only [h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput,
          show (1 : Fin 2) ≠ 0 by decide, Function.update_eq_self]
        exact Machine.closeEval_pure _
    | choose b =>
      let ot' := (multiOTStepIn 1 ⟨sid, .choose b⟩ sS.ot).2
      have hdelEq : ∀ m k, c1OTDeliv { sS with ot := ot' } m k = c1OTDeliv sS m k := fun m k => by
        dsimp only [c1OTDeliv, ot', multiOTStepIn, fotFixedLenInput]
        cases sS.hyb.p0.req m with
        | none => rfl
        | some sp =>
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          cases hrc : (sS.ot sid).ot.receiverChoice with
          | some _ => simp [Function.update_eq_self]
          | none =>
            simp only [Option.isNone_none, ↓reduceIte]
            by_cases hs : (⟨sp, m, k⟩ : MulOTSID) = sid
            · subst hs
              simp only [Function.update_self]
              cases hd : (sS.ot ⟨sp, m, k⟩).ot.delivered
              · simp
              · have := (hInv.ot.delivImp _ hd).2.1
                dsimp only at this
                simp [hrc] at this
            · simp [Function.update_of_ne hs]
      refine c1Step_det (s' := ({ sS with ot := ot' }, sF))
        (r := .inr (.inr ⟨1, .inl none⟩)) ?_ (fun ω => ?_) ?_ le_rfl
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h1, ↓reduceIte]
        have hf : (multiOTStepIn 1 ⟨sid, .choose b⟩ sS.ot).1 = none := by
          simp only [multiOTStepIn, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          split_ifs <;> rfl
        rw [hf]
        exact simEval_pure simSub1Tag _ _
      · erw [hComMulReal_handle_sub1]
        simp only [h1, ↓reduceIte]
        erw [Machine.closeEval_pure]
        rw [hInv.eff_eq_of_same (sS' := { sS with ot := ot' }) (sF' := sF)
          rfl rfl rfl rfl hdelEq (OptExt.refl _) ω]
        dsimp only [mkRealState, ot', multiOTStepIn, fotFixedLenInput]
        have hnone : (splitOT κ C sS.ot (c1Eff (cap κ) κ sS sF ω) sid).ot.receiverChoice.isNone =
            (sS.ot sid).ot.receiverChoice.isNone := by simp [splitOT, h1]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hnone]
        by_cases hn : (sS.ot sid).ot.receiverChoice.isNone = true
        · simp only [hn, ↓reduceIte]
          refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))))
          by_cases hs : s = sid <;> simp [hs, splitOT, h1]
        · simp only [hn, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
          rfl
      · refine c1_inv_ot_update hInv sid (fotFixedLenInput 1 (.choose b) (sS.ot sid)).2
          hdelEq ?_ ?_ fun hd => ?_
        · dsimp only [fotFixedLenInput]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          split_ifs <;> exact hInv.ot.msgLen sid
        · dsimp only [fotFixedLenInput]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          split_ifs <;> rfl
        · dsimp only [fotFixedLenInput] at hd ⊢
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hd ⊢
          split_ifs at hd ⊢
          · obtain ⟨ha, _, hm⟩ := hInv.ot.delivImp sid hd
            exact ⟨ha, rfl, hm⟩
          · exact hInv.ot.delivImp sid hd
    | query =>
      refine c1Step_noop (r := .inr (.inr ⟨1, .inl (sS.ot sid).ot.receiverOutput⟩)) hInv ?_
        fun ω => ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput,
          show (1 : Fin 2) ≠ 0 by decide, Function.update_eq_self]
        exact simEval_pure simSub1Tag _ _
      · erw [hComMulReal_handle_sub1]
        simp only [h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput,
          show (1 : Fin 2) ≠ 0 by decide, Function.update_eq_self]
        erw [Machine.closeEval_pure]
        have hout : (splitOT κ C sS.ot (c1Eff (cap κ) κ sS sF ω) sid).ot.receiverOutput =
            (sS.ot sid).ot.receiverOutput := by
          dsimp only [OTState.receiverOutput, splitOT]
          simp only [h0, h1, ↓reduceIte]
          cases hab : (sS.ot sid).ot.aborted
          · cases hd : (sS.ot sid).ot.delivered
            · simp
            · obtain ⟨_, hrcS, msgs, hmsgs, hl0, hl1⟩ := hInv.ot.delivImp sid hd
              dsimp only at hrcS hmsgs
              rcases Option.isSome_iff_exists.mp hrcS with ⟨c', hrc⟩
              obtain ⟨hm, hj, hreq, _⟩ := hInv.ot.sendImp sid (by simp [hmsgs])
              dsimp only at hreq
              simp only [Bool.false_eq_true, ↓reduceIte, hmsgs, hrc, Option.map_some]
              have hdel : c1OTDeliv sS sid.mId sid.rep = some (c', msgs.select c') := by
                rcases sid with ⟨sp, m, j⟩
                simp only [c1OTDeliv, hreq, hd, ↓reduceIte, hrc, hmsgs]
              have hlen : (msgs.select c').length = mulOTLen κ := by
                cases c' <;> simp [OTMessages.select, hl0, hl1]
              have hs : C1SessInv (cap κ) κ sS sF sid.mId := hInv.sess sid.mId
              rw [c1_select_eq_vs hm hj hdel hlen
                (fun e y a hc => (hs.chal1Imp _ e y a hc).2 _ _ hdel)
                (fun e y a hc => (hs.chal2Imp _ e y a hc).2.2.2.1 _ _ hdel) ω]
          · simp
        dsimp only [mkRealState]
        rw [hout]
        rfl

theorem c1_step_sub1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 1 subQ))) (sS, sF) := by
  rcases subQ with ⟨i, req⟩ | ⟨⟨sp, mId, j⟩, cmd⟩
  · exact c1_step_sub1_inl h0 h1 i req hInv
  · cases cmd with
    | query =>
      refine c1Step_noop (r := .inr (.inr ⟨1, .inr (.status (sS.ot ⟨sp, mId, j⟩).ot.status)⟩))
        hInv ?_ fun ω => ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, multiOTStepBack, fotFixedLenBackdoor, Function.update_eq_self]
        exact simEval_pure simSub1Tag _ _
      · dsimp only
        erw [c1_real_sub1_back_eq _ _ (splitOT_backdoor κ C sS.ot _ _)]
        simp only [multiOTStepBack, fotFixedLenBackdoor, Function.update_eq_self]
        rfl
    | abort =>
      let ot' := (multiOTStepBack ⟨⟨sp, mId, j⟩, .abort⟩ sS.ot).2
      have hdelEq : ∀ m k, c1OTDeliv { sS with ot := ot' } m k = c1OTDeliv sS m k := fun m k => by
        dsimp only [c1OTDeliv, ot', multiOTStepBack, fotFixedLenBackdoor]
        cases sS.hyb.p0.req m with
        | none => rfl
        | some sp' =>
          split_ifs <;> by_cases hs : (⟨sp', m, k⟩ : MulOTSID) = ⟨sp, mId, j⟩ <;> simp [hs]
      have hf : (multiOTStepBack ⟨⟨sp, mId, j⟩, .abort⟩ sS.ot).1 = .ack := by
        simp only [multiOTStepBack, fotFixedLenBackdoor]
        split_ifs <;> rfl
      refine c1Step_det (s' := ({ sS with ot := ot' }, sF))
        (r := .inr (.inr ⟨1, .inr .ack⟩)) ?_ (fun ω => ?_) ?_ le_rfl
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, hf]
        exact simEval_pure simSub1Tag _ _
      · dsimp only
        erw [c1_real_sub1_back_eq _ _ (splitOT_backdoor κ C sS.ot _ _)]
        rw [hf, hInv.eff_eq_of_same (sS' := { sS with ot := ot' }) (sF' := sF)
          rfl rfl rfl rfl hdelEq (OptExt.refl _) ω]
        rfl
      · refine c1_inv_ot_update hInv ⟨sp, mId, j⟩ (fotFixedLenBackdoor .abort (sS.ot _)).2
          hdelEq ?_ ?_ fun hd => ?_
        · dsimp only [fotFixedLenBackdoor]
          split_ifs <;> exact hInv.ot.msgLen _
        · dsimp only [fotFixedLenBackdoor]
          split_ifs <;> rfl
        · dsimp only [fotFixedLenBackdoor] at hd ⊢
          split_ifs at hd ⊢ with hnd
          · dsimp only at hd
            simp [hd] at hnd
          · exact hInv.ot.delivImp _ hd
    | deliver =>
      by_cases hact : ((sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome &&
          !(sS.ot ⟨sp, mId, j⟩).ot.delivered && !(sS.ot ⟨sp, mId, j⟩).ot.aborted) = true
      · have ⟨⟨hsm, hdelF⟩, habF⟩ :
            ((sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true ∧
              (sS.ot ⟨sp, mId, j⟩).ot.delivered = false) ∧
              (sS.ot ⟨sp, mId, j⟩).ot.aborted = false := by
          simpa [Bool.and_eq_true] using hact
        obtain ⟨hm, hj, hreq, _⟩ := hInv.ot.sendImp ⟨sp, mId, j⟩ hsm
        dsimp only at hm hj hreq
        cases hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice with
        | some c' =>
          exact c1_step_sub1_deliver_active h0 h1 sp mId j c' hInv hm hj hreq hsm hdelF habF hrc
        | none =>
          refine c1Step_noop (r := .inr (.inr ⟨1, .inr .ack⟩)) hInv ?_ fun ω => ?_
          · erw [closeEval_sim_sub1]
            simp only [hComMulSimSub1, h0, h1, hm, hj, hreq, hsm, hdelF, habF, hrc,
              not_false_eq_true, decide_true, beq_self_eq_true, Bool.not_false, Bool.and_self,
              ↓reduceIte]
            exact simEval_pure simSub1Tag _ _
          · dsimp only
            erw [c1_real_sub1_back_eq _ _ (splitOT_backdoor κ C sS.ot _ _)]
            simp only [multiOTStepBack, fotFixedLenBackdoor, hrc, Option.isSome_none,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Function.update_eq_self]
            rfl
      · have hno : multiOTStepBack ⟨⟨sp, mId, j⟩, .deliver⟩ sS.ot = (.ack, sS.ot) := by
          dsimp only [multiOTStepBack, fotFixedLenBackdoor]
          by_cases hcond : ((sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome &&
              (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice.isSome &&
              !(sS.ot ⟨sp, mId, j⟩).ot.aborted) = true
          · have hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered = true := by
              cases hd : (sS.ot ⟨sp, mId, j⟩).ot.delivered with
              | true => rfl
              | false =>
                simp only [Bool.and_eq_true] at hcond hact
                exact absurd ⟨⟨hcond.1.1, by simp [hd]⟩, hcond.2⟩ hact
            simp only [hcond, ↓reduceIte, Prod.mk.injEq, true_and, Function.update_eq_self_iff]
            cases h : sS.ot ⟨sp, mId, j⟩ with | mk ml o =>
              cases o
              simp only [h] at hdel
              subst hdel
              rfl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
        have hgf : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C) &&
            decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
            (sS.hyb.p0.req mId == some sp) && (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome &&
            !(sS.ot ⟨sp, mId, j⟩).ot.delivered && !(sS.ot ⟨sp, mId, j⟩).ot.aborted) = false := by
          by_contra ht
          rw [Bool.not_eq_false] at ht
          simp only [Bool.and_eq_true] at ht hact
          exact hact ⟨⟨ht.1.1.2, ht.1.2⟩, ht.2⟩
        refine c1Step_noop (r := .inr (.inr ⟨1, .inr .ack⟩)) hInv ?_ fun ω => ?_
        · erw [closeEval_sim_sub1]
          simp only [hComMulSimSub1, hgf, Bool.false_eq_true, ↓reduceIte, hno]
          exact simEval_pure simSub1Tag _ _
        · dsimp only
          erw [c1_real_sub1_back_eq _ _ (splitOT_backdoor κ C sS.ot _ _)]
          rw [hno]
          rfl

end Cslib.Crypto.Protocols.UC
