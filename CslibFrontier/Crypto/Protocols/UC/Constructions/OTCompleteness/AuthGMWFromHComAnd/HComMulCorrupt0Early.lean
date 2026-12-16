/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt0State
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.UpdateSimp

/-!
# Corrupt-Party-`0` Step Drivers and Early Transitions (`hComMulProtocol`)

Proves the budgeted `C0Step` intertwining obligation for `0 ∈ C ∧ 1 ∉ C` on the universal ports
and honest party `1`'s early OT actions.

## Main definitions

* `C0Step`: single-step budgeted `CloseTo` obligation for the `0 ∈ C ∧ 1 ∉ C` kernel.

## Main results

* `c0Step_of_exact`, `c0Step_det`, `c0Step_noop`, `c0Step_uniformList_bad`: step constructors.
* `c0_step_sub0`, `c0_step_inl`, `c0_step_inr_inl`, `c0_step_sub1`, `c0_step_p0_corrupt`:
  universal port and corrupt party-`0` outer transitions.
* `c0_step_startOT1`, `c0_step_commitOT1`: honest party-`1` early OT transitions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### `C0Step` predicate and compact step constructors -/

/-- Single-step budgeted `CloseTo` obligation for the `0 ∈ C ∧ 1 ∉ C` kernel. -/
@[expose] def C0Step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComMulExecQ)
    (s : HComMulSimState × HComMulState) : Prop :=
  ∀ (k₁ : HComMulExecSpec q × HComMulRealState → PMF Bool)
    (k₂ : HComMulExecSpec q × (HComMulSimState × HComMulState) → PMF Bool),
    (∀ r s', C0Inv (cap κ) κ C s' →
      CloseTo ((c0Kernel (cap κ) κ C s').bind fun t => k₁ (r, t)) (k₂ (r, s'))
        (c0Budget (cap κ) κ s')) →
    CloseTo
      ((c0Kernel (cap κ) κ C s).bind fun t =>
        (Machine.closeEval (((hComMulRealEager cap κ C).handle q).run t)).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).bind k₂)
      (c0Budget (cap κ) κ s)

theorem c0Step_of_exact {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState}
    (hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C) q s)
    (hkeep : ∀ y ∈ (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).support,
      C0Inv (cap κ) κ C y.2 ∧ c0Budget (cap κ) κ y.2 ≤ c0Budget (cap κ) κ s) :
    C0Step cap κ C q s := fun _ _ hIH => by
  erw [← PMF.bind_bind, hex, PMF.bind_bind]
  refine CloseTo.bind_right _ fun y hy => ?_
  erw [PMF.bind_map]
  obtain ⟨hI, hB⟩ := hkeep y hy
  exact (hIH y.1 y.2 hI).mono hB

theorem c0Step_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s s' : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s'))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c0Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s'.1 s'.2 (c0Eff (cap κ) κ s'.1 s'.2 ω)))
    (hInv' : C0Inv (cap κ) κ C s') (hbud : c0Budget (cap κ) κ s' ≤ c0Budget (cap κ) κ s) :
    C0Step cap κ C q s :=
  c0Step_of_exact (mkKernel_step_det hsim hreal) fun y hy => by
    erw [hsim, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv', hbud⟩

theorem c0Step_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState} {r : HComMulExecSpec q} (hInv : C0Inv (cap κ) κ C s)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c0Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s.1 s.2 (c0Eff (cap κ) κ s.1 s.2 ω))) :
    C0Step cap κ C q s :=
  c0Step_det hsim hreal hInv le_rfl

theorem c0Step_uniformList_bad {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState}
    {rFn : List Bool → HComMulExecSpec q}
    {sFn : List Bool → HComMulSimState × HComMulState}
    (bad : List Bool) (δ : ℝ≥0∞)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        (uniformList (mulCheckReps κ)).bind fun ls => PMF.pure (rFn ls, sFn ls))
    (hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C) q s)
    (hbud : (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + δ ≤ c0Budget (cap κ) κ s)
    (hgood : ∀ ls, ls.length = mulCheckReps κ → ls ≠ bad →
      C0Inv (cap κ) κ C (sFn ls) ∧ c0Budget (cap κ) κ (sFn ls) ≤ δ) :
    C0Step cap κ C q s := fun k₁ k₂ hIH => by
  dsimp only [KernelStepEq] at hex
  erw [← PMF.bind_bind, hex, hsim]
  erw [PMF.bind_bind, PMF.bind_bind]
  change CloseTo
    ((uniformList (mulCheckReps κ)).bind fun ls =>
      (PMF.pure (rFn ls, sFn ls)).bind fun a =>
        ((c0Kernel (cap κ) κ C a.2).map fun t => (a.1, t)).bind k₁)
    (((uniformList (mulCheckReps κ)).bind fun ls => PMF.pure (rFn ls, sFn ls)).bind k₂)
    (c0Budget (cap κ) κ s)
  rw [PMF.bind_bind (uniformList (mulCheckReps κ)) (fun ls => PMF.pure (rFn ls, sFn ls)) k₂]
  refine closeTo_bind_uniformList_singleton bad hbud fun ls hls hne => ?_
  erw [PMF.pure_bind, PMF.pure_bind, PMF.bind_map]
  obtain ⟨hI, hB⟩ := hgood ls (length_of_mem_support_uniformList hls) hne
  exact (hIH (rFn ls) (sFn ls) hI).mono hB

/-- Congruence of `mkRealState` on `c` and `rV` for `0 ∈ C ∧ 1 ∉ C`. -/
private theorem c0_mkReal_congr {c κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {e₁ e₂ : MulEff}
    (hot : C0OTInv κ sS.hyb.p1 sS.ot) (hsupp : C0Bank1Supp c κ sS.hyb.p1 sS.hcom)
    (hrvCh : ∀ m j, (sS.hyb.p1.recvV m j).isSome = true → (sS.hyb.p1.choice m j).isSome = true)
    (hc : ∀ m j, (sS.hyb.p1.choice m j).isSome = true → e₁.c m j = e₂.c m j)
    (hv : ∀ m j t, (sS.hyb.p1.recvV m j).isSome = true → t < mulOTLen κ →
      e₁.rV m j t = e₂.rV m j t) :
    mkRealState c κ C sS sF e₁ = mkRealState c κ C sS sF e₂ := by
  dsimp only [mkRealState]
  simp only [h0, h1, ↓reduceIte]
  refine Prod.ext (congrArg (HComMulHybridState.mk sS.hyb.p0) ?_) (Prod.ext ?_ ?_)
  · dsimp only [mkP1]
    congr 1
    · funext m j
      cases hx : sS.hyb.p1.choice m j <;> simp [hc m j, hx]
    · funext m j
      cases hx : sS.hyb.p1.recvV m j with
      | none => rfl
      | some _ =>
        simp only [Option.map_some, Option.some.injEq, MulEff.vList]
        congr 1
        funext t
        exact hv m j t.val (by simp [hx]) t.isLt
  · refine splitHCom_congr_aux fun i hi id hge hs => ?_
    have hi1 : i = 1 := by
      fin_cases i
      · exact (hi h0).elim
      · rfl
    subst hi1
    rcases hsupp id hge hs with ⟨m, _, j, hj, hrv, rfl | ⟨t, ht, rfl⟩⟩
    · simp only [MulEff.aux, decodeAuxBit1_slotChoiceC c κ m hj]
      exact hc m j (hrvCh m j hrv)
    · simp only [MulEff.aux, decodeAuxBit1_slotRecvV c κ m hj ht]
      exact hv m j t hrv ht
  · funext sid
    dsimp only [splitOT]
    simp only [h0, h1, ↓reduceIte]
    cases hx : (sS.ot sid).ot.receiverChoice with
    | none => rfl
    | some _ => simp [hc sid.mId sid.rep (hot.recvImp sid (by simp [hx]))]

/-- Helper for `mkRealState` after updating `p1.aborted mId := true` and `sF.markAbort mId 1`. -/
theorem c0_mkReal_abort1 {c κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (sS : HComMulSimState) (sF : HComMulState) (mId : ℕ) (e : MulEff) :
    mkRealState c κ C
      { sS with hyb := { sS.hyb with p1 :=
          { sS.hyb.p1 with aborted := Function.update sS.hyb.p1.aborted mId true } } }
      (sF.markAbort mId 1) e =
      (⟨sS.hyb.p0, { mkP1 κ sS.hyb.p1 sF e with
          aborted := Function.update sS.hyb.p1.aborted mId true }⟩,
       (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e.aux c κ),
        splitOT κ C sS.ot e)) := by
  dsimp only [mkRealState, HComMulState.markAbort, HComMulState.setMul, mkP1]
  simp only [h0, h1, ↓reduceIte]
  have hreq : (fun m => (Function.update sF.mulSlots mId
      { sF.mulSlots mId with aborted := Function.update (sF.mulSlots mId).aborted 1 true } m).req 1)
      = fun m => (sF.mulSlots m).req 1 := funext fun m => by by_cases hm : m = mId <;> simp [hm]
  have hsh : ∀ m, (Function.update sF.mulSlots mId
      { sF.mulSlots mId with aborted := Function.update (sF.mulSlots mId).aborted 1 true } m).shares
      = (sF.mulSlots m).shares := fun m => by by_cases hm : m = mId <;> simp [hm]
  simp only [hreq, hsh]

theorem c0_eff_abort1 (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState) (mId : ℕ)
    (ω : C0CoinSpace c κ) :
    c0Eff c κ { sS with hyb := { sS.hyb with p1 :=
        { sS.hyb.p1 with aborted := Function.update sS.hyb.p1.aborted mId true } } }
      (sF.markAbort mId 1) ω = c0Eff c κ sS sF ω := rfl

/-! ### Universal ports: `sub0`, `inl`, `inr.inl`, `sub1`, and corrupt `P0` outer -/

theorem c0_step_sub0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.sub 0 subQ))) (sS, sF) := by
  have ⟨hH', hfr⟩ := splitHCom_sub0_inv hInv.hcom subQ
  have hEff : ∀ hS' hF', Sub0Frame C sS.hcom sF.hcomAnd hS' hF' →
      ∀ ω, c0Eff (cap κ) κ { sS with hcom := hS' } { sF with hcomAnd := hF' } ω =
        c0Eff (cap κ) κ sS sF ω := fun hS' hF' hf ω =>
    hInv.eff_eq_of_ext (sS' := { sS with hcom := hS' }) (sF' := { sF with hcomAnd := hF' })
      rfl rfl rfl rfl rfl (hf.bitsExtS 0) (hf.bitsExtF 1) (OptExt.refl _) ω
  refine c0Step_of_exact (mkKernel_step_sub0 subQ hInv.hcom hEff) fun y hy => ?_
  erw [closeEval_sim_sub0 cap κ C subQ sS sF (hInv.hcom.capF 0), PMF.mem_support_pure_iff] at hy
  subst hy
  refine ⟨⟨hInv.corruptEq, hH', hInv.ot, fun id hge hs => ?_, fun m => ?_⟩, le_rfl⟩
  · exact hInv.bank1Supp id hge ((hfr.honestBitsS 1 h1) ▸ hs)
  · exact (hInv.sess m).frame (C0SessInv.P1SameAt.refl _ _) rfl (hfr.bitsExtS 0) (hfr.bitsExtF 1)
      (OptExt.refl _) (fun _ _ => congrFun (hfr.honestBitsS 1 h1) _)
      (fun _ _ _ _ => congrFun (hfr.honestBitsS 1 h1) _)

theorem c0_step_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (i : Fin 2) (x : HComMulInput)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inl (i, x)) (sS, sF) := by
  have hEff : ∀ sF', InlFrame sF sF' → ∀ ω,
      c0Eff (cap κ) κ sS sF' ω = c0Eff (cap κ) κ sS sF ω := fun sF' hf ω =>
    hInv.eff_eq_of_ext (sS' := sS) (sF' := sF')
      rfl rfl rfl rfl rfl (OptExt.refl _) (hf.bitsExtF 1) (OptExt.refl _) ω
  refine c0Step_of_exact (mkKernel_step_inl i x hInv.hcom (hInv.toMulOutAgree h0) hEff)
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
    have ⟨hH', hfr, hq0⟩ := inl_step_inv hInv.hcom hi x
    have h0ne : (0 : Fin 2) ≠ i := fun he => hi (he ▸ h0)
    have hcap : sF.cap = cap κ := hInv.hcom.capF 0
    refine ⟨⟨hfr.corruptEq.trans hInv.corruptEq, hH', hInv.ot, hInv.bank1Supp, fun m => ?_⟩, le_rfl⟩
    have hs := hInv.sess m
    exact { hs with
      req1Bounds := fun sp hr => (hfr.reqOther m 1 sp hr).elim (hs.req1Bounds sp)
        (fun hb => hcap ▸ hb)
      reqSim := fun sp hr => hfr.reqExt m 1 sp (hs.reqSim sp hr)
      beaverEImp := fun e he => by
        obtain ⟨hc2, hhi, hb⟩ := hs.beaverEImp e he
        exact ⟨hc2, hhi, fun sp hr => (hfr.bitsExtF 1).isSome (hb sp hr)⟩
      beaverVNone := fun hv => by
        rw [hq0 m 0 h0ne, hfr.sharesEq m]
        exact hs.beaverVNone hv
      beaverVSome := fun hv => by
        rcases hs.beaverVSome hv with ⟨sp, e, a, u, v, hr, he, hr0, ha, hsh, hu, hbv, hoc⟩
        exact ⟨sp, e, a, u, v, hr, he, (hq0 m 0 h0ne).trans hr0, ha,
          (hfr.sharesEq m).trans hsh, hu, hfr.bitsExtF 1 _ _ hbv,
          (congrFun (hfr.outComEq m) 1).trans hoc⟩
      delivEq := by
        rw [hfr.delivEq m]
        exact hs.delivEq
      abortEq := by
        rw [hfr.abortEq m]
        exact hs.abortEq }

theorem c0_step_inr_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inl (i, x))) (sS, sF) := by
  obtain ⟨hex, hsim⟩ := mkKernel_step_inr_inl cap κ C (c0Eff (cap κ) κ) i x sS sF
  exact c0Step_of_exact hex fun y hy => by
    erw [hsim, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv, le_rfl⟩

private theorem c0OTInv_send0 {κ : ℕ} {p1 : MulP1State} {ot : MulOTSID → FixedLenOTState}
    (hot : C0OTInv κ p1 ot) (req : SubSessionInput MulOTSID (OTInput (List Bool))) :
    let ot' := (multiOTStepIn 0 req ot).2
    C0OTInv κ p1 ot' ∧ OptExt (fun s => (ot s).ot.senderMsgs) (fun s => (ot' s).ot.senderMsgs) := by
  rcases req with ⟨sid, x⟩
  cases x with
  | send msgs =>
    dsimp only [multiOTStepIn, fotFixedLenInput]
    simp only [↓reduceIte]
    cases hn : (ot sid).ot.senderMsgs with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      refine ⟨⟨fun s => ?_, fun s m hm => ?_, fun s hs => ?_⟩, fun s m hm => ?_⟩
      · by_cases h : s = sid
        · simp [h, hot.msgLen sid]
        · simp [h, hot.msgLen s]
      · by_cases h : s = sid
        · subst h
          simp only [Function.update_self, Option.some.injEq] at hm
          subst hm
          simp [hot.msgLen]
        · rw [Function.update_of_ne h] at hm
          exact hot.msgsLen s m hm
      · by_cases h : s = sid
        · subst h
          simp only [Function.update_self] at hs
          exact hot.recvImp _ hs
        · rw [Function.update_of_ne h] at hs
          exact hot.recvImp s hs
      · dsimp only at hm ⊢
        by_cases h : s = sid
        · subst h
          rw [hn] at hm
          cases hm
        · rw [Function.update_of_ne h]
          exact hm
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact ⟨hot, OptExt.refl _⟩
  | choose _ | query =>
    dsimp only [multiOTStepIn, fotFixedLenInput]
    simp only [↓reduceIte, Function.update_eq_self]
    exact ⟨hot, OptExt.refl _⟩

private theorem c0OTInv_back {κ : ℕ} {p1 : MulP1State} {ot : MulOTSID → FixedLenOTState}
    (hot : C0OTInv κ p1 ot) (bq : SubSessionBackdoor MulOTSID OTBackdoor) :
    let ot' := (multiOTStepBack bq ot).2
    C0OTInv κ p1 ot' ∧ (∀ s, (ot' s).ot.senderMsgs = (ot s).ot.senderMsgs) := by
  rcases bq with ⟨sid, cmd⟩
  dsimp only [multiOTStepBack, fotFixedLenBackdoor]
  cases cmd with
  | query =>
    have h : Function.update ot sid (ot sid) = ot := Function.update_eq_self _ _
    dsimp only
    rw [h]
    exact ⟨hot, fun _ => rfl⟩
  | deliver | abort =>
    have hupd : ∀ st' : FixedLenOTState,
        st'.msgLen = (ot sid).msgLen → st'.ot.senderMsgs = (ot sid).ot.senderMsgs →
        st'.ot.receiverChoice = (ot sid).ot.receiverChoice →
        C0OTInv κ p1 (Function.update ot sid st') ∧
          ∀ s, (Function.update ot sid st' s).ot.senderMsgs = (ot s).ot.senderMsgs :=
      fun st' hml hsm hrc =>
        ⟨⟨fun s => by
            by_cases h : s = sid
            · simp [h, hml, hot.msgLen]
            · simp [h, hot.msgLen],
          fun s m hm => by
            by_cases h : s = sid
            · subst h
              rw [Function.update_self, hsm] at hm
              exact hot.msgsLen _ m hm
            · rw [Function.update_of_ne h] at hm
              exact hot.msgsLen s m hm,
          fun s hs => by
            by_cases h : s = sid
            · subst h
              rw [Function.update_self, hrc] at hs
              exact hot.recvImp _ hs
            · rw [Function.update_of_ne h] at hs
              exact hot.recvImp s hs⟩,
         fun s => by by_cases h : s = sid <;> simp [h, hsm]⟩
    split_ifs <;> exact hupd _ rfl rfl rfl

theorem c0_step_sub1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.sub 1 subQ))) (sS, sF) := by
  rcases subQ with ⟨i, req⟩ | bq
  · have h01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases h01 with rfl | rfl
    · obtain ⟨hot', hext⟩ := c0OTInv_send0 hInv.ot req
      refine c0Step_det (s' := ({ sS with ot := (multiOTStepIn 0 req sS.ot).2 }, sF))
        (r := .inr (.inr ⟨1, .inl (multiOTStepIn 0 req sS.ot).1⟩)) ?_ (fun ω => ?_) ?_ le_rfl
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h0, ↓reduceIte]
        exact simEval_pure simSub1Tag _ _
      · erw [hComMulReal_handle_sub1]
        simp only [h0, ↓reduceIte]
        erw [Machine.closeEval_pure]
        dsimp only [mkRealState]
        rw [splitOT_input0_corrupt h0]
        have he := hInv.eff_eq_of_ext (sS' := { sS with ot := (multiOTStepIn 0 req sS.ot).2 })
          (sF' := sF) rfl rfl rfl rfl rfl (OptExt.refl _) (OptExt.refl _) hext ω
        rw [he]
        rfl
      · exact ⟨hInv.corruptEq, hInv.hcom, hot', hInv.bank1Supp, fun m =>
          (hInv.sess m).frame (C0SessInv.P1SameAt.refl _ _) rfl
            (OptExt.refl _) (OptExt.refl _) hext (fun _ _ => rfl) (fun _ _ _ _ => rfl)⟩
    · refine c0Step_noop (r := .inr (.inr ⟨1, .inl none⟩)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h1, ↓reduceIte]
        exact simEval_pure simSub1Tag _ _
      · erw [hComMulReal_handle_sub1]
        simp only [h1, ↓reduceIte]
        exact Machine.closeEval_pure _
  · obtain ⟨hot', hsm⟩ := c0OTInv_back hInv.ot bq
    have hext : OptExt (fun s => (sS.ot s).ot.senderMsgs)
        (fun s => ((multiOTStepBack bq sS.ot).2 s).ot.senderMsgs) :=
      fun s m hm => (hsm s).trans hm
    refine c0Step_det (s' := ({ sS with ot := (multiOTStepBack bq sS.ot).2 }, sF))
      (r := .inr (.inr ⟨1, .inr (multiOTStepBack bq sS.ot).1⟩)) ?_ (fun ω => ?_) ?_ le_rfl
    · erw [closeEval_sim_sub1]
      rcases bq with ⟨⟨sp, mId, j⟩, cmd⟩
      cases cmd <;>
        simp only [hComMulSimSub1, h0, not_true_eq_false, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] <;> exact simEval_pure simSub1Tag _ _
    · erw [hComMulReal_handle_sub1, Machine.closeEval_pure]
      dsimp only [mkRealState]
      have hsb := splitOT_backdoor κ C sS.ot (c0Eff (cap κ) κ sS sF ω) bq
      have hsb1 := congrArg Prod.fst hsb
      have hsb2 := congrArg Prod.snd hsb
      dsimp only [multiOTStepBack] at hsb1 hsb2
      have he := hInv.eff_eq_of_ext (sS' := { sS with ot := (multiOTStepBack bq sS.ot).2 })
        (sF' := sF) rfl rfl rfl rfl rfl (OptExt.refl _) (OptExt.refl _) hext ω
      rw [he, hsb1, hsb2]
      rfl
    · exact ⟨hInv.corruptEq, hInv.hcom, hot', hInv.bank1Supp, fun m =>
        (hInv.sess m).frame (C0SessInv.P1SameAt.refl _ _) rfl
          (OptExt.refl _) (OptExt.refl _) hext (fun _ _ => rfl) (fun _ _ _ _ => rfl)⟩

theorem c0_step_p0_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (q : MulNetQ) {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hq : match q with
      | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ | .sendChal2 _ _ | .verifyChal2 _ _
      | .openD _ | .commitU _ | .finish0 _ | .abortParty _ 0 => True
      | _ => False) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  let r : MulNetR := match q with | .sendChal2 _ _ => .challenge none | _ => .ack
  refine c0Step_noop (r := .inr (.inl r)) hInv ?_ fun ω => ?_
  · cases q <;> try (cases hq)
    all_goals
      try
        rename_i p
        fin_cases p
        swap
        cases hq
    all_goals
      erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP0, h0, ↓reduceIte, r]
      exact simEval_pure simOutTag _ _
  · cases q <;> try (cases hq)
    all_goals
      try
        rename_i p
        fin_cases p
        swap
        cases hq
    all_goals
      erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, h0, ↓reduceIte, r]
      exact realOuterEval_pure _ _ _

/-! ### Honest party-`1` action 1: `startOT1` -/

private theorem c0Sess_of_not_allReady {c κ m : ℕ} {sS sS' : HComMulSimState} {sF : HComMulState}
    (hs : C0SessInv c κ sS sF m)
    (hallF : allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = false)
    (hreqS : ∀ sp, sS'.hyb.p1.req m = some sp → (sF.mulSlots m).req 1 = some sp)
    (hch : ∀ j, (sS'.hyb.p1.choice m j).isSome = true →
      j < mulCheckReps κ ∧ (sS'.hyb.p1.req m).isSome = true)
    (hrv : ∀ j, (sS'.hyb.p1.recvV m j).isSome = true →
      (sS'.hyb.p1.choice m j).isSome = true ∧
      (∀ sp, sS'.hyb.p1.req m = some sp → (sS'.ot ⟨sp, m, j⟩).ot.senderMsgs.isSome = true) ∧
      ((sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true ∧
      ∀ t < mulOTLen κ, ((sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = true)
    (hready : ∀ j, sS'.hyb.p1.ready0 m j = true →
      (sS'.hyb.p1.recvV m j).isSome = true ∧
      ((sS'.hcom.hcom.bank 0).bits (slotR c κ m)).isSome = true ∧
      (∀ t < 2 * mulCheckReps κ,
        ((sS'.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome = true) ∧
      (∀ t < mulOTLen κ, ((sS'.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = true))
    (hrdEq : sS'.hyb.p1.ready0 m = sS.hyb.p1.ready0 m)
    (hc1Eq : sS'.hyb.p1.chal1 m = sS.hyb.p1.chal1 m)
    (hk1Eq : sS'.hyb.p1.check1Ok m = sS.hyb.p1.check1Ok m)
    (hk2Eq : sS'.hyb.p1.check2Ok m = sS.hyb.p1.check2Ok m)
    (hbeEq : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hbvEq : sS'.hyb.p1.beaverV m = sS.hyb.p1.beaverV m)
    (houtEq : sS'.hyb.p1.outShare m = sS.hyb.p1.outShare m)
    (habEq : sS'.hyb.p1.aborted m = sS.hyb.p1.aborted m) :
    C0SessInv c κ sS' sF m where
  req1Bounds := hs.req1Bounds
  reqSim := hreqS
  choiceImp := hch
  recvImp := hrv
  readyImp := hready
  barrierPop h := by
    rw [hrdEq, hallF] at h
    cases h
  chal1Imp k es h := by
    rw [hc1Eq] at h
    have := (hs.chal1Imp k es h).2.1
    rw [hallF] at this
    cases this
  check1Imp k h := by
    rw [hk1Eq] at h
    have := (hs.check1Imp k h).2.1
    rw [hallF] at this
    cases this
  check2Imp k h := by
    rw [hk2Eq] at h
    have := (hs.check1Imp k (hs.check2Imp k h).1).2.1
    rw [hallF] at this
    cases this
  beaverEImp e h := by
    rw [hbeEq, hs.beaverE_none_of_not_allReady hallF] at h
    cases h
  beaverVNone h := hs.beaverVNone (hbvEq ▸ h)
  beaverVSome h := by
    rcases hs.beaverVSome (hbvEq ▸ h) with ⟨_, _, _, _, _, _, he, _⟩
    rw [hs.beaverE_none_of_not_allReady hallF] at he
    cases he
  outImp h := hbvEq.symm ▸ hs.outImp (houtEq ▸ h)
  delivEq := houtEq.symm ▸ hs.delivEq
  abortEq := habEq.symm ▸ hs.abortEq

private theorem c0_startOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    (hInv : C0Inv c κ C (sS, sF)) (hj : j < mulCheckReps κ)
    (hchN : sS.hyb.p1.choice mId j = none) (hreqF : (sF.mulSlots mId).req 1 = some sp) :
    let ot' := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2
    let p1' := { sS.hyb.p1 with
      req := Function.update sS.hyb.p1.req mId (some sp)
      choice := Function.update sS.hyb.p1.choice mId
        (Function.update (sS.hyb.p1.choice mId) j (some false)) }
    C0Inv c κ C ({ sS with hyb := { sS.hyb with p1 := p1' }, ot := ot' }, sF) := by
  dsimp only
  set ot' := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2
  have hsmEq : ∀ s, (ot' s).ot.senderMsgs = (sS.ot s).ot.senderMsgs := fun s => by
    dsimp only [ot', multiOTStepIn, fotFixedLenInput]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    split_ifs <;> by_cases hs : s = ⟨sp, mId, j⟩ <;> simp [hs]
  have hs := hInv.sess mId
  have hreqOld : ∀ sp', sS.hyb.p1.req mId = some sp' → sp' = sp := fun sp' h' =>
    Option.some.inj ((hs.reqSim sp' h').symm.trans hreqF)
  have hrdF : sS.hyb.p1.ready0 mId j = false := by
    by_contra ht
    rw [Bool.not_eq_false] at ht
    have := (hs.recvImp j (hs.readyImp j ht).1).1
    simp [hchN] at this
  have hallF : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = false :=
    C0SessInv.not_allReady_of_ready_false hj hrdF
  refine ⟨hInv.corruptEq, hInv.hcom, ⟨fun s => ?_, fun s m hm => ?_, fun s hrc => ?_⟩,
    hInv.bank1Supp, fun m => ?_⟩
  · have hml : ∀ s, (sS.ot s).msgLen = mulOTLen κ := hInv.ot.msgLen
    dsimp only [ot', multiOTStepIn, fotFixedLenInput]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    split_ifs <;> by_cases h : s = ⟨sp, mId, j⟩ <;> simp [h, hml]
  · rw [hsmEq] at hm
    exact hInv.ot.msgsLen s m hm
  · dsimp only [ot', multiOTStepIn, fotFixedLenInput] at hrc
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hrc
    by_cases h : s = ⟨sp, mId, j⟩
    · subst h
      simp [Function.update_self]
    · have hrc0 : (sS.ot s).ot.receiverChoice.isSome = true := by
        simpa [Function.update_of_ne h] using hrc
      have hci := hInv.ot.recvImp s hrc0
      by_cases hm : s.mId = mId
      · simp only [hm, Function.update_self]
        by_cases hjj : s.rep = j <;> simp [hjj, hm ▸ hci]
      · simp [Function.update_of_ne hm, hci]
  · by_cases hm : m = mId
    · subst hm
      refine c0Sess_of_not_allReady hs hallF
        (fun sp' h' => by
          simp only [Function.update_self, Option.some.injEq] at h'
          exact h' ▸ hreqF)
        (fun k hk => by
          simp only [Function.update_self, Option.isSome_some, and_true] at hk ⊢
          by_cases hkj : k = j
          · exact hkj ▸ hj
          · rw [Function.update_of_ne hkj] at hk
            exact (hs.choiceImp k hk).1)
        (fun k hk => by
          obtain ⟨hc, hsm, hbC, hbV⟩ := hs.recvImp k hk
          refine ⟨by
            simp only [Function.update_self]
            by_cases hkj : k = j <;> simp [hkj, hc], fun sp' h' => ?_, hbC, hbV⟩
          simp only [Function.update_self, Option.some.injEq] at h'
          subst h'
          rcases Option.isSome_iff_exists.mp (hs.choiceImp k hc).2 with ⟨sp0, hsp0⟩
          rw [hsmEq, ← hreqOld sp0 hsp0]
          exact hsm sp0 hsp0)
        hs.readyImp
        rfl rfl rfl rfl rfl rfl rfl rfl
    · exact (hInv.sess m).frame
        ⟨Function.update_of_ne hm _ _, Function.update_of_ne hm _ _,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (OptExt.refl _) (OptExt.refl _) (fun s v hv => (hsmEq s).trans hv)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)

theorem c0_step_startOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.startOT1 mId j)))) (sS, sF) := by
  have hcap : sF.cap = cap κ := hInv.hcom.capF 0
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.choice mId j).isNone && !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hchN⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p1.choice mId j = none) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hreq : (sF.mulSlots mId).req 1 with
    | none =>
      refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, ↓reduceIte]
        rw [simEval_qIdealBack_bind simOutTag]
        simp only [HComMulState.stepBackdoor, hcap, hm, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_bind, hreq, simEval_pure]
        rfl
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreq]
        exact realOuterEval_pure _ _ _
    | some sp =>
      set sS' : HComMulSimState :=
        { sS with
          hyb := { sS.hyb with p1 := { sS.hyb.p1 with
            req := Function.update sS.hyb.p1.req mId (some sp)
            choice := Function.update sS.hyb.p1.choice mId
              (Function.update (sS.hyb.p1.choice mId) j (some false)) } }
          ot := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2 }
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.startOT1 mId j))))).run (sS, sF)) =
          PMF.pure (.inr (.inl .ack), (sS', sF)) := by
        erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, ↓reduceIte]
        rw [simEval_qIdealBack_bind simOutTag]
        simp only [HComMulState.stepBackdoor, hcap, hm, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_bind, hreq, simEval_pure, sS']
        rfl
      have hallF : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = false :=
        C0SessInv.not_allReady_of_ready_false hj (by
          by_contra ht
          rw [Bool.not_eq_false] at ht
          have := ((hInv.sess mId).recvImp j ((hInv.sess mId).readyImp j ht).1).1
          simp [hchN] at this)
      have hsmEq : ∀ s, (sS'.ot s).ot.senderMsgs = (sS.ot s).ot.senderMsgs := fun s => by
        dsimp only [sS', multiOTStepIn, fotFixedLenInput]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        split_ifs <;> by_cases hs : s = ⟨sp, mId, j⟩ <;> simp [hs]
      let L := c0LensChoice (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
      have hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C)
          (.inr (.inr (.outer (.startOT1 mId j)))) (sS, sF) := by
        refine mkKernel_step_resample_bool L hsim fun ω => ?_
        erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreq]
        rw [realOuterEval_sample_bind]
        congr 1
        funext ch
        set e' := c0Eff (cap κ) κ sS' sF (L.set ω ch)
        have heqC_self : e'.c mId j = ch := by
          simp only [e', c0Eff, c0EffC, hm, hj, ↓reduceDIte, sS', hallF, Bool.false_eq_true,
            ↓reduceIte]
          exact L.get_set ω ch
        have heqC_oth : ∀ m' j', (sS.hyb.p1.choice m' j').isSome = true →
            (c0Eff (cap κ) κ sS sF ω).c m' j' = e'.c m' j' := fun m' j' hcs => by
          by_cases hmm : m' = mId
          · subst hmm
            have hjj : j' ≠ j := fun he => by
              rw [he, hchN] at hcs
              cases hcs
            have hj' := ((hInv.sess m').choiceImp j' hcs).1
            simp only [e', c0Eff, c0EffC, hm, hj', ↓reduceDIte, sS', hallF, Bool.false_eq_true,
              ↓reduceIte, L, c0LensChoice, c0LensRow, StateLens.comp, StateLens.funUpdate]
            rw [Function.update_self]
            have hne : (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ ⟨j, hj⟩ := Fin.ne_of_val_ne hjj
            update_simp
          · have h1' := ((hInv.sess m').eff_eq_of_ext (sS' := sS') (sF' := sF)
              (Function.update_of_ne hmm _ _) (Function.update_of_ne hmm _ _) rfl rfl rfl
              (OptExt.refl _) (OptExt.refl _) (fun s v hv => (hsmEq s).trans hv) (L.set ω ch)).1 j'
            dsimp only [e', c0Eff] at ⊢
            rw [h1']
            dsimp only [c0EffC]
            by_cases hm' : m' < cap κ
            · have hω : (L.set ω ch) ⟨m', hm'⟩ = ω ⟨m', hm'⟩ :=
                Function.update_of_ne (fun he => hmm (congrArg Fin.val he)) _ _
              simp only [hm', ↓reduceDIte, hω]
            · simp only [hm', ↓reduceDIte]
        have heqV_oth : ∀ m' j' t, (sS.hyb.p1.recvV m' j').isSome = true → t < mulOTLen κ →
            (c0Eff (cap κ) κ sS sF ω).rV m' j' t = e'.rV m' j' t := fun m' j' t hrv _ => by
          have hcs := ((hInv.sess m').recvImp j' hrv).1
          have hc' : c0EffC (cap κ) κ sS sF ω m' j' = c0EffC (cap κ) κ sS' sF (L.set ω ch) m' j' :=
            heqC_oth m' j' hcs
          have hsm' : ∀ s, ((multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2 s).ot.senderMsgs
              = (sS.ot s).ot.senderMsgs := hsmEq
          simp only [e', c0Eff, c0EffV, sS', hrv, ↓reduceIte] at hc' ⊢
          by_cases hmm : m' = mId
          · subst hmm
            rcases Option.isSome_iff_exists.mp ((hInv.sess m').choiceImp j' hcs).2 with
              ⟨sp0, hsp0⟩
            dsimp only at hsp0
            have hspEq : sp0 = sp :=
              Option.some.inj (((hInv.sess m').reqSim sp0 hsp0).symm.trans hreq)
            simp only [hsp0, hspEq, Function.update_self, ← hc', c0OTOutput, hsm']
          · simp only [Function.update_of_ne hmm, ← hc', c0OTOutput, hsm']
        have hmk := c0_mkReal_congr (sF := sF) h0 h1 hInv.ot hInv.bank1Supp
          (fun m' j' h => ((hInv.sess m').recvImp j' h).1) heqC_oth heqV_oth
        dsimp only [mkRealState] at hmk
        simp only [h0, h1, ↓reduceIte] at hmk
        have hsub1 := congrArg (fun x => x.2.1) hmk
        have hsub2 := congrArg (fun x => x.2.2) hmk
        have hp1 := congrArg (fun x => x.1.p1) hmk
        dsimp only at hsub1 hsub2 hp1
        rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _), realOuterEval_pure]
        dsimp only [sS', mkRealState, mkP1]
        rw [hsub1, hsub2, ← heqC_self,
          splitOT_choose_honest h1 sS.ot e' sp mId j false]
        have hchEq : (fun m' j' => (sS.hyb.p1.choice m' j').map fun _ =>
            (c0Eff (cap κ) κ sS sF ω).c m' j') =
            fun m' j' => (sS.hyb.p1.choice m' j').map fun _ => e'.c m' j' :=
          congrArg MulP1State.choice hp1
        have hrvEq : (fun m' j' => (sS.hyb.p1.recvV m' j').map fun _ =>
            (c0Eff (cap κ) κ sS sF ω).vList κ m' j') =
            fun m' j' => (sS.hyb.p1.recvV m' j').map fun _ => e'.vList κ m' j' :=
          congrArg MulP1State.recvV hp1
        have hchM : (fun j' => (sS.hyb.p1.choice mId j').map fun _ =>
            (c0Eff (cap κ) κ sS sF ω).c mId j') =
            fun j' => (sS.hyb.p1.choice mId j').map fun _ => e'.c mId j' :=
          congrFun hchEq mId
        simp only [hchEq, hchM, hrvEq,
          update2_option_map sS.hyb.p1.choice e'.c mId j false]
      refine c0Step_of_exact hex fun y hy => ?_
      erw [hsim, PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨c0_startOT1_inv hInv hj hchN hreq, le_rfl⟩
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
        Option.isNone_map, hg, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Honest party-`1` action 2: `commitOT1` -/

private theorem c0_commitOT1_bank0 (c κ mId j : ℕ) (hS : HComAndState) :
    let zs := List.replicate (mulOTLen κ) false
    let hc1 := (hS.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
    let hc2 := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
    hc2.hcom.bank 0 = hS.hcom.bank 0 := by
  intro zs hc1 hc2
  have hOth := (commitListPure_frame 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1).2.2.1 0
    (by decide)
  refine hOth.trans ?_
  dsimp only [hc1]
  rw [stepInput_commit_eq]
  split_ifs
  · exact setBit_bank_other hS 1 _ _
  · rfl

private theorem c0_commitOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hreq : sS.hyb.p1.req mId = some sp) (hchS : (sS.hyb.p1.choice mId j).isSome = true)
    (hrvN : sS.hyb.p1.recvV mId j = none)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true) :
    let zs := List.replicate (mulOTLen κ) false
    let h1' := (sS.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
    let h2' := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) h1'
    let rv' := Function.update sS.hyb.p1.recvV mId
      (Function.update (sS.hyb.p1.recvV mId) j (some zs))
    C0Inv c κ C
      ({ sS with
          hyb := { sS.hyb with p1 := { sS.hyb.p1 with recvV := rv' } }
          hcom := h2' }, sF) := by
  dsimp only
  set zs := List.replicate (mulOTLen κ) false
  set hc1 := (sS.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
  set hc2 := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
  have hInv1 : SplitHComInv c (c + c * mulSlotStride κ) C hc1 sF.hcomAnd :=
    hInv.hcom.commitS_honest h1 _ _
  have hInv2 : SplitHComInv c (c + c * mulSlotStride κ) C hc2 sF.hcomAnd :=
    SplitHComInv.commitListS_honest h1 _ _ _ hInv1
  obtain ⟨_, _, _, h2Ne, h2Some⟩ :=
    commitListPure_frame 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
  have h2b0 : hc2.hcom.bank 0 = sS.hcom.hcom.bank 0 := c0_commitOT1_bank0 c κ mId j sS.hcom
  have h1Ne : ∀ k, k ≠ slotChoiceC c κ mId j →
      (hc1.hcom.bank 1).bits k = (sS.hcom.hcom.bank 1).bits k := fun k hk => by
    dsimp only [hc1]
    rw [stepInput_commit_eq]
    split_ifs
    · simp [setBit_bank_self, Function.update_of_ne hk]
    · rfl
  have h1C : ((hc1.hcom.bank 1).bits (slotChoiceC c κ mId j)).isSome = true := by
    dsimp only [hc1]
    rw [stepInput_commit_eq, hInv.hcom.capS 1]
    cases hb : (sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId j) <;>
      simp [slotChoiceC_lt hm hj, setBit_bank_self, hb]
  have h2C : ((hc2.hcom.bank 1).bits (slotChoiceC c κ mId j)).isSome = true := by
    rw [h2Ne _ (fun t ht => slotChoiceC_ne_slotRecvV hj hj ht)]
    exact h1C
  have h2V : ∀ t < mulOTLen κ,
      ((hc2.hcom.bank 1).bits (slotRecvV c κ mId j t)).isSome = true := fun t ht =>
    h2Some t ht (by
      rw [hInv1.capS 1]
      exact slotRecvV_lt hm hj ht)
  have h2Same : ∀ k, k ≠ slotChoiceC c κ mId j → (∀ t < mulOTLen κ, k ≠ slotRecvV c κ mId j t) →
      (hc2.hcom.bank 1).bits k = (sS.hcom.hcom.bank 1).bits k := fun k hkC hkV =>
    (h2Ne k hkV).trans (h1Ne k hkC)
  have hs := hInv.sess mId
  have hallF : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = false :=
    C0SessInv.not_allReady_of_ready_false hj (by
      by_contra ht
      rw [Bool.not_eq_false] at ht
      have := (hs.readyImp j ht).1
      simp [hrvN] at this)
  refine ⟨hInv.corruptEq, hInv2, ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩,
    fun id hge hid => ?_, fun m => ?_⟩
  · by_cases heC : id = slotChoiceC c κ mId j
    · exact ⟨mId, hm, j, hj, by simp, Or.inl heC⟩
    · by_cases heV : ∃ t < mulOTLen κ, id = slotRecvV c κ mId j t
      · exact ⟨mId, hm, j, hj, by simp, Or.inr heV⟩
      · push Not at heV
        rw [h2Same id heC heV] at hid
        rcases hInv.bank1Supp id hge hid with ⟨m', hm', j', hj', hrv', hform⟩
        refine ⟨m', hm', j', hj', ?_, hform⟩
        by_cases hmm : m' = mId
        · subst hmm
          by_cases hjj : j' = j <;> simp [hjj, hrv']
        · simp [Function.update_of_ne hmm, hrv']
  · by_cases hmm : m = mId
    · subst hmm
      refine c0Sess_of_not_allReady hs hallF hs.reqSim hs.choiceImp
        (fun k hk => by
          simp only [Function.update_self] at hk
          by_cases hkj : k = j
          · subst hkj
            exact ⟨hchS, fun sp' h' => by
              rw [hreq] at h'
              cases h'
              exact hsm, h2C, h2V⟩
          · rw [Function.update_of_ne hkj] at hk
            obtain ⟨hc, hsm', hbC, hbV⟩ := hs.recvImp k hk
            have hkl := (hs.choiceImp k hc).1
            refine ⟨hc, hsm', ?_, fun t ht => ?_⟩
            · rw [h2Same _ (fun he => hkj (slotChoiceC_inj hkl hj he).2)
                (fun t ht => slotChoiceC_ne_slotRecvV hkl hj ht)]
              exact hbC
            · rw [h2Same _ (slotChoiceC_ne_slotRecvV hj hkl ht).symm
                (fun t' ht' he => hkj (slotRecvV_inj hkl ht hj ht' he).2.1)]
              exact hbV t ht)
        (fun k hk => by
          obtain ⟨hrv, hR, hmR, hmU⟩ := hs.readyImp k hk
          refine ⟨by
            simp only [Function.update_self]
            by_cases hkj : k = j <;> simp [hkj, hrv],
            h2b0 ▸ hR,
            fun t ht => h2b0 ▸ hmR t ht,
            fun t ht => h2b0 ▸ hmU t ht⟩)
        rfl rfl rfl rfl rfl rfl rfl rfl
    · exact (hInv.sess m).frame
        ⟨rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (h2b0 ▸ OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
        (fun k hk => h2Same _ (fun he => hmm (slotChoiceC_inj hk hj he).1)
          (fun t ht => slotChoiceC_ne_slotRecvV hk hj ht))
        (fun k hk t ht => h2Same _ (slotChoiceC_ne_slotRecvV hj hk ht).symm
          (fun t' ht' he => hmm (slotRecvV_inj hk ht hj ht' he).1))

theorem c0_step_commitOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.commitOT1 mId j)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.recvV mId j).isNone && !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hrvN⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p1.recvV mId j = none) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hch : sS.hyb.p1.choice mId j with
    | none =>
      refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, hch, ↓reduceIte]
        cases sS.hyb.p1.req mId <;> exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hch, Option.map_none]
        cases (sF.mulSlots mId).req 1 <;> exact realOuterEval_pure _ _ _
    | some chSim =>
      rcases Option.isSome_iff_exists.mp ((hInv.sess mId).choiceImp j (by simp [hch])).2 with
        ⟨sp, hreqS⟩
      dsimp only at hreqS
      have hreqF : (sF.mulSlots mId).req 1 = some sp := (hInv.sess mId).reqSim sp hreqS
      have hqSim : (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩ sS.ot).1 =
          (sS.ot ⟨sp, mId, j⟩).ot.receiverOutput := by
        simp [multiOTStepIn, fotFixedLenInput]
      have hqReal : ∀ e, (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩ (splitOT κ C sS.ot e)).1 =
          (splitOT κ C sS.ot e ⟨sp, mId, j⟩).ot.receiverOutput := fun _ => by
        simp [multiOTStepIn, fotFixedLenInput]
      cases hab : (sS.ot ⟨sp, mId, j⟩).ot.aborted
      · cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered
        · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
          · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
            simp only [hComMulSimNetP1, h1, hg, hreqS, hch, hqSim, OTState.receiverOutput,
              hab, hdel, Bool.false_eq_true, ↓reduceIte]
            exact simEval_pure simOutTag _ _
          · erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
              Option.isNone_map, hg, hreqF, hch, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
            simp only [multiOTStepIn_query_snd, hqReal, splitOT, OTState.receiverOutput,
              hab, hdel, Bool.false_eq_true, ↓reduceIte]
            exact realOuterEval_pure _ _ _
        · cases hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs <;>
          cases hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice
          case some.some msgs bSim =>
            obtain ⟨hl0, hl1⟩ := hInv.ot.msgsLen _ _ hsm
            have hselLen : ∀ b, (msgs.select b).length = mulOTLen κ := fun b => by
              cases b <;> simp [OTMessages.select, hl0, hl1]
            let zs := List.replicate (mulOTLen κ) false
            let hc1 := (sS.hcom.stepInput 1 (.commit (slotChoiceC (cap κ) κ mId j) false)).2
            let hc2 := commitListPure 1 (slotRecvV (cap κ) κ mId j) zs (mulOTLen κ) hc1
            let sS' : HComMulSimState :=
              { sS with
                hyb := { sS.hyb with p1 := { sS.hyb.p1 with
                  recvV := Function.update sS.hyb.p1.recvV mId
                    (Function.update (sS.hyb.p1.recvV mId) j (some zs)) } }
                hcom := hc2 }
            have hInv' := c0_commitOT1_inv h1 hInv hm hj hreqS (by simp [hch]) hrvN (by simp [hsm])
            refine c0Step_det (s' := (sS', sF)) (r := .inr (.inl .ack))
              ?_ (fun ω => ?_) hInv' le_rfl
            · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
              simp only [hComMulSimNetP1, h1, hg, hreqS, hch, hqSim, OTState.receiverOutput,
                hab, hdel, hsm, hrc, hselLen bSim, Bool.false_eq_true, ↓reduceIte]
              exact simEval_pure simOutTag _ _
            · set e := c0Eff (cap κ) κ sS sF ω
              set e' := c0Eff (cap κ) κ sS' sF ω
              have h2b0 : hc2.hcom.bank 0 = sS.hcom.hcom.bank 0 :=
                c0_commitOT1_bank0 (cap κ) κ mId j sS.hcom
              have hcEq : e'.c = e.c := by
                funext m' j'
                simp only [e, e', c0Eff, c0EffC, sS', c0HonestIdx, c0SessHonest,
                  c0BranchOk, c0BaseOk, c0MaskOk, c0BitR, c0BitMaskR, c0BitMaskU, h2b0]
              have hvOth : ∀ m' j' t, (sS.hyb.p1.recvV m' j').isSome = true → t < mulOTLen κ →
                  e.rV m' j' t = e'.rV m' j' t := fun m' j' t hrv _ => by
                have hrv' : (sS'.hyb.p1.recvV m' j').isSome = true := by
                  dsimp only [sS']
                  by_cases hmm : m' = mId
                  · subst hmm
                    by_cases hjj : j' = j <;> simp [hjj, hrv]
                  · simp [Function.update_of_ne hmm, hrv]
                have hce : c0EffC (cap κ) κ sS' sF ω m' j' = c0EffC (cap κ) κ sS sF ω m' j' :=
                  congrFun (congrFun hcEq m') j'
                simp only [e, e', c0Eff, c0EffV, hrv, hrv', ↓reduceIte, hce, sS']
              have hmk := c0_mkReal_congr (sF := sF) h0 h1 hInv.ot hInv.bank1Supp
                (fun m' j' h => ((hInv.sess m').recvImp j' h).1)
                (fun m' j' _ => (congrFun (congrFun hcEq m') j').symm) hvOth
              erw [closeEval_real_outer]
              rw [hmk]
              simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
                Option.isNone_map, hg, hreqF, hch, Option.map_some]
              rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
              simp only [multiOTStepIn_query_snd, hqReal, splitOT, h0, h1, OTState.receiverOutput,
                hab, hdel, hsm, hrc, Option.map_some, hselLen, Bool.false_eq_true, ↓reduceIte]
              rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
                realOuterEval_bind_of_pure (runFrom_eager_commitList h1 _ _ _ _),
                realOuterEval_pure]
              have hauxC : e'.c mId j = e'.aux (cap κ) κ 1 (slotChoiceC (cap κ) κ mId j) :=
                (decodeAuxBit1_slotChoiceC (cap κ) κ mId hj e'.c e'.rV).symm
              have hvsEq : msgs.select (e'.c mId j) = e'.vList κ mId j := by
                have hvSelf : ∀ t < mulOTLen κ,
                    e'.rV mId j t = (msgs.select (e'.c mId j)).getD t false := fun t _ => by
                  simp only [e', c0Eff, c0EffV, sS', Function.update_self, Option.isSome_some,
                    ↓reduceIte, hreqS, c0OTOutput, hsm, OTMessages.select]
                rw [← List.ofFn_getD_eq_of_length false (hselLen (e'.c mId j))]
                simp only [MulEff.vList]
                congr 1
                funext t
                exact (hvSelf t.val t.isLt).symm
              dsimp only
              rw [hauxC, splitHCom_commit_aux (hInv.hcom.capS 1) (e'.aux (cap κ) κ) h1
                (c_le_slotChoiceC _ _ _ _) false, ← hauxC,
                splitHCom_commitList_aux (e'.aux (cap κ) κ) h1 (slotRecvV (cap κ) κ mId j)
                  (msgs.select (e'.c mId j)) zs (mulOTLen κ) hc1
                  ((hInv.hcom.commitS_honest h1 _ _).capS 1)
                  (fun t _ => c_le_slotRecvV _ _ _ _ t)
                  (fun t ht => by
                    rw [hvsEq, e'.vList_getD κ mId j ht]
                    exact (decodeAuxBit1_slotRecvV (cap κ) κ mId hj ht e'.c e'.rV).symm),
                hvsEq, update2_option_map sS.hyb.p1.recvV (e'.vList κ) mId j zs]
          all_goals
            refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
            · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
              simp only [hComMulSimNetP1, h1, hg, hreqS, hch, hqSim, OTState.receiverOutput,
                hab, hdel, hsm, hrc, Bool.false_eq_true, ↓reduceIte]
              exact simEval_pure simOutTag _ _
            · erw [closeEval_real_outer]
              simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
                Option.isNone_map, hg, hreqF, hch, Option.map_some]
              rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
              simp only [multiOTStepIn_query_snd, hqReal, splitOT, h0, h1, OTState.receiverOutput,
                hab, hdel, hsm, hrc, Option.map_none, Option.map_some, Bool.false_eq_true,
                ↓reduceIte]
              exact realOuterEval_pure _ _ _
      · have hdF := (hInv.sess mId).deliv_false_of_recv_none hj hrvN
        refine c0Step_det (r := .inr (.inl .ack))
          (s' := ({ sS with hyb := { sS.hyb with p1 :=
            { sS.hyb.p1 with aborted := Function.update sS.hyb.p1.aborted mId true } } },
            sF.markAbort mId 1)) ?_ (fun ω => ?_) (hInv.abort1 mId) le_rfl
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, hg, hreqS, hch, hqSim, OTState.receiverOutput, hab,
            ↓reduceIte]
          rw [simEval_qIdealBack_bind simOutTag,
            stepBackdoor_abortMul_eq (by
              have hc : sF.cap = cap κ := hInv.hcom.capF 0
              exact hc.symm ▸ hm) hdF]
          simp only [ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
          rfl
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
            Option.isNone_map, hg, hreqF, hch, Option.map_some]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
          simp only [multiOTStepIn_query_snd, hqReal, splitOT, OTState.receiverOutput, hab,
            ↓reduceIte]
          rw [realOuterEval_pure]
          have hab' := c0_mkReal_abort1 (c := cap κ) (κ := κ) h0 h1 sS sF mId
            (c0Eff (cap κ) κ sS sF ω)
          simp only [mkRealState, h0, h1, ↓reduceIte, mkP1] at hab'
          exact congrArg PMF.pure (Prod.ext rfl hab'.symm)
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
        Option.isNone_map, hg, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

end Cslib.Crypto.Protocols.UC
