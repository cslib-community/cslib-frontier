/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestState

/-!
# Both-Honest Outer-Step Drivers and Algebraic Helpers for `hComMulProtocol`

Splits the shared `commitOut` (`commitU`/`commitV`) and `finish` (`finish0`/`finish1`)
outer-step drivers and shared `linY1`/`linA1`/`linY2`/`linA2` commitment/XOR specifications out of
`HComMulBothHonestState.lean` so `HComMulBothHonestP0` and `HComMulBothHonestP1` remain decoupled.

## Main definitions

* `bhCommitOutS`, `bhDeliverS`: simulator state updates for `commitU`/`commitV` and
  `finish0`/`finish1`.

## Main results

* `bhStepOk_commitOut`: shared `computeMul` / `commitMulOut` driver for `commitU` and `commitV`.
* `bhStepOk_finish`, `bh_mkP_deliverF`: shared `deliverMul` driver for `finish0` and `finish1`.
* `bh_linYA1_spec`, `bh_linYA2_spec`, `bh_xor_u0_of_shares`, `bh_xor_c_of_beaverE`: shared
  Beaver-share and linear-check specifications.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Private `u0` coin lens and corruption-set emptiness helper -/

private def bhLensU0 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) Bool :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.u0, set := fun s f => { s with u0 := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private theorem bhLensU0_set_other {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensU0 m j).set ω b) m').rBit = (ω m').rBit ∧
    (((bhLensU0 m j).set ω b) m').choice = (ω m').choice ∧
    (((bhLensU0 m j).set ω b) m').r1 = (ω m').r1 ∧
    (((bhLensU0 m j).set ω b) m').r2 = (ω m').r2 ∧
    (((bhLensU0 m j).set ω b) m').u1 = (ω m').u1 ∧
    (((bhLensU0 m j).set ω b) m').u2 = (ω m').u2 := by
  dsimp only [bhLensU0, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensU0_set_u0 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensU0 m j).set ω b) m').u0 =
      if m' = m then Function.update (ω m).u0 j b else (ω m').u0 := by
  dsimp only [bhLensU0, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bh_corrupt_empty {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (h1 : (1 : Fin 2) ∉ C) : C = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-! ### Shared `computeMul` and Beaver-share algebraic helpers (used by `commitU` and `commitV`) -/

/-- Ideal state after setting `shares := some (u, v)` at session `mId`. -/
private def bhSetShares (sF : HComMulState) (mId : ℕ) (u v : Bool) : HComMulState :=
  sF.setMul mId { sF.mulSlots mId with shares := some (u, v) }

private theorem bh_xorRange_of_zero {κ : ℕ} (g : ℕ → Bool) (raw : Fin (mulCheckReps κ) → Bool)
    (target : Bool) (h0 : g 0 = (target ^^ xorOther ⟨0, Nat.succ_pos κ⟩ raw))
    (hne : ∀ k (hk : k < mulCheckReps κ), k ≠ 0 → g k = raw ⟨k, hk⟩) :
    xorRange g (mulCheckReps κ) = target := by
  let f : Fin (mulCheckReps κ) → Bool := fun j => g j.val
  have hcongr : xorRange g (mulCheckReps κ) =
      xorRange (fun k => if hk : k < κ + 1 then f ⟨k, hk⟩ else false) (κ + 1) :=
    xorRange_congr fun k (hk : k < κ + 1) => by
      split_ifs
      rfl
  have hoth : xorOther ⟨0, Nat.succ_pos κ⟩ f = xorOther ⟨0, Nat.succ_pos κ⟩ raw :=
    xorRange_congr fun k _ => by split_ifs with h <;> first | rfl | exact hne k h.1 h.2
  rw [hcongr, xorRange_eq_xor_xorOther ⟨0, Nat.succ_pos κ⟩ f,
    show f ⟨0, Nat.succ_pos κ⟩ = g 0 from rfl, h0, hoth]
  cases target <;> cases xorOther ⟨0, Nat.succ_pos κ⟩ raw <;> rfl

theorem bh_xor_u0_of_shares {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {uI vI d e : Bool} (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) =
      ((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) :=
  bh_xorRange_of_zero _ (ω ⟨mId, hm⟩).u0 _
    (by simp [bhEffU0, hm, hsh, hd, he, Nat.succ_pos κ, mulCheckReps])
    (fun k hk hne => by simp [bhEffU0, hm, hk, hne])

theorem bh_xor_c_of_beaverE {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {b e : Bool} (hq1 : sS.hyb.p1.req mId = some sp)
    (he : sS.hyb.p1.beaverE mId = some e) (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (ω : BHCoinSpace c κ) : xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) = (e ^^ b) :=
  bh_xorRange_of_zero _ (ω ⟨mId, hm⟩).choice _
    (by simp [bhEffC, hm, hq1, he, hb, Nat.succ_pos κ, mulCheckReps])
    (fun k hk hne => by simp [bhEffC, hm, hk, hne])

private theorem bh_eff_setShares_eq_set_u0 {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {d e uI vI : Bool} (hnone : (sF.mulSlots mId).shares = none)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    bhEff sS (bhSetShares sF mId uI vI) ω =
      bhEff sS sF ((bhLensU0 ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩).set ω
        (((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
          xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0)) := by
  set x := ((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
    xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0
  set ω' := (bhLensU0 ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩).set ω x
  have hf := bhLensU0_set_other ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩ ω x
  have hr : bhEffR sS (bhSetShares sF mId uI vI) ω = bhEffR sS sF ω' := by
    funext m'
    by_cases hm' : m' < c <;>
      simp [bhEffR, bhSetShares, HComMulState.setMul, hm', ω', fun h => (hf ⟨m', h⟩).1]
  have hc : bhEffC sS (bhSetShares sF mId uI vI) ω = bhEffC sS sF ω' := by
    funext m' j'
    by_cases hm' : m' < c <;>
      simp [bhEffC, bhSetShares, HComMulState.setMul, hm', ω', fun h => (hf ⟨m', h⟩).2.1]
  have hu0 : bhEffU0 sS (bhSetShares sF mId uI vI) ω = bhEffU0 sS sF ω' := by
    funext m' j'
    dsimp only [bhEffU0]
    split_ifs with hm' hj' hj0 <;> try rfl
    · rw [congrFun hr m', show bhEffR sS sF ω' m' = bhEffR sS sF ω m' by
        simp [bhEffR, hm', ω', (hf ⟨m', hm'⟩).1]]
      by_cases hme : m' = mId
      · subst hme hj0
        simp [bhSetShares, HComMulState.setMul, hd, he, hnone, ω', bhLensU0_set_u0, x]
      · simp [bhSetShares, HComMulState.setMul, hme, ω', bhLensU0_set_u0,
          show (⟨m', hm'⟩ : Fin c) ≠ ⟨mId, hm⟩ from fun h => hme (congrArg Fin.val h)]
    · by_cases hme : m' = mId
      · have hjne : (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ ⟨0, Nat.succ_pos κ⟩ :=
          fun h => hj0 (congrArg Fin.val h)
        simp [hme, ω', bhLensU0_set_u0, hjne]
      · have hmne : (⟨m', hm'⟩ : Fin c) ≠ ⟨mId, hm⟩ := fun h => hme (congrArg Fin.val h)
        simp [ω', bhLensU0_set_u0, hmne]
  exact bhEff_eq_of_base hr hc hu0 rfl rfl (fun m' => (hf m').2.2.1.symm)
    (fun m' => (hf m').2.2.2.1.symm) (fun m' => (hf m').2.2.2.2.1.symm)
    (fun m' => (hf m').2.2.2.2.2.symm)

/-- Exposing `u0[0]` when `computeMul` samples a fresh uniform share `uI` (shared by `commitU` and
`commitV`). -/
private theorem bh_computeMul_expose {c κ mId : ℕ} {β : Type} (hm : mId < c)
    {sS : HComMulSimState} {sF : HComMulState} {a b d e : Bool}
    (hnone : (sF.mulSlots mId).shares = none) (hd : sS.hyb.p0.beaverD mId = some d)
    (he : sS.hyb.p1.beaverE mId = some e) (g : Bool → MulEff → PMF β) :
    (PMF.uniformOfFintype (BHCoinSpace c κ)).bind (fun ω =>
        g ((xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^ (e && bhEffR sS sF ω mId)) ^^
            (d && e)) (bhEff sS sF ω)) =
      unifBool.eval.bind (fun uI =>
        (PMF.uniformOfFintype (BHCoinSpace c κ)).bind fun ω =>
          g uI (bhEff sS (bhSetShares sF mId uI (uI ^^ (a && b))) ω)) := by
  let L := bhLensU0 (c := c) (κ := κ) ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩
  let mask : BHCoinSpace c κ → Bool := fun ω =>
    (xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 ^^ (e && bhEffR sS sF ω mId)) ^^ (d && e)
  have hxInv : ∀ ω z, xorOther ⟨0, Nat.succ_pos κ⟩ ((L.set ω z) ⟨mId, hm⟩).u0 =
      xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 := fun ω z => by
    simp only [L, bhLensU0_set_u0, ↓reduceIte]
    exact xorOther_update_self ⟨0, Nat.succ_pos κ⟩ _ z
  have hrInv : ∀ ω z, bhEffR sS sF (L.set ω z) mId = bhEffR sS sF ω mId := fun ω z => by
    simp [bhEffR, hm, L, (bhLensU0_set_other ..).1]
  refine (congrArg (PMF.bind _) (funext fun ω => ?_)).trans
    (uniform_expose_xor_unifBool L mask (fun ω z => by
        dsimp only [mask]
        rw [hxInv, hrInv])
      (fun uI ω => g uI (bhEff sS (bhSetShares sF mId uI (uI ^^ (a && b))) ω)) (fun uI ω z => by
        rw [bh_eff_setShares_eq_set_u0 hm hnone hd he (L.set ω z),
          bh_eff_setShares_eq_set_u0 hm hnone hd he ω, hrInv, hxInv, L.set_set]))
  have hx : xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) =
      (L.get ω ^^ xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0) :=
    (xorRange_congr fun k (hk : k < κ + 1) => by
      by_cases hk0 : k = 0 <;> simp [bhEffU0, mulCheckReps, hm, hk, hk0, hnone]).trans
      (xorRange_eq_xor_xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0)
  rw [hx, bh_eff_setShares_eq_set_u0 hm hnone hd he ω]
  congr 1
  · dsimp only [mask]
    cases L.get ω <;> cases xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 <;>
      cases (e && bhEffR sS sF ω mId) <;> cases (d && e) <;> rfl
  · convert rfl using 2
    rw [show ((((L.get ω ^^ mask ω) ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
        xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0) = L.get ω by
      dsimp only [mask]
      cases L.get ω <;> cases xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 <;>
        cases (e && bhEffR sS sF ω mId) <;> cases (d && e) <;> rfl, L.set_get ω]

private theorem BHInv.setShares {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec} {a b d e : Bool}
    (hnone : (sF.mulSlots mId).shares = none)
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (uI : Bool) : BHInv c κ C sS (bhSetShares sF mId uI (uI ^^ (a && b))) := by
  refine ⟨h.corrupt, h.hcom, h.ot, fun m => ?_,
    h.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨_, bh_eff_setShares_eq_set_u0 hm hnone hd he ω⟩),
    h.openTag⟩
  by_cases hme : m = mId
  · subst hme
    have hs := h.sess m
    exact { hs with
      reqInB := fun i s' hq => hs.reqInB i s' (by simpa [bhSetShares, HComMulState.setMul] using hq)
      p0ReqSub := fun s' hq => by simpa [bhSetShares, HComMulState.setMul] using hs.p0ReqSub s' hq
      p1ReqSub := fun s' hq => by simpa [bhSetShares, HComMulState.setMul] using hs.p1ReqSub s' hq
      sharesImp := fun u v hv => by
        simp only [bhSetShares, HComMulState.setMul, Function.update_self,
          Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        exact ⟨sp, a, b, d, e, hq0, hq1, ha, hb, hd, he, rfl⟩
      beaverUImp := fun hu =>
        let ⟨_, _, _, _, hsh, _⟩ := hs.beaverUImp hu
        absurd (hsh.symm.trans hnone) (by simp)
      beaverVImp := fun hv =>
        let ⟨_, _, _, _, hsh, _⟩ := hs.beaverVImp hv
        absurd (hsh.symm.trans hnone) (by simp)
      out0 := by simp [bhSetShares, HComMulState.setMul, hs.out0.1]
      out1 := by simp [bhSetShares, HComMulState.setMul, hs.out1.1]
      ab0 := fun hm' hn => by simpa [bhSetShares, HComMulState.setMul] using hs.ab0 hm' hn
      ab1 := fun hm' hn => by simpa [bhSetShares, HComMulState.setMul] using hs.ab1 hm' hn }
  · exact (h.sess m).of_same_bits rfl rfl rfl
      (by simp [bhSetShares, HComMulState.setMul, hme]) (fun _ => rfl) (fun _ => OptExt.refl _)

private theorem bh_mkP_setShares {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF mId) (hsh : (sF.mulSlots mId).shares = none)
    (u v : Bool) (ef : MulEff) :
    mkP0 κ sS.hyb.p0 (bhSetShares sF mId u v) ef = mkP0 κ sS.hyb.p0 sF ef ∧
    mkP1 κ sS.hyb.p1 (bhSetShares sF mId u v) ef = mkP1 κ sS.hyb.p1 sF ef := by
  have hbu := Option.not_isSome_iff_eq_none.mp fun h =>
    let ⟨_, _, _, _, hsh', _⟩ := hs.beaverUImp h
    Option.some_ne_none _ (hsh'.symm.trans hsh)
  have hbv := Option.not_isSome_iff_eq_none.mp fun h =>
    let ⟨_, _, _, _, hsh', _⟩ := hs.beaverVImp h
    Option.some_ne_none _ (hsh'.symm.trans hsh)
  have hos0 := Option.not_isSome_iff_eq_none.mp fun h => by simpa [hsh] using hs.out0.2 h
  have hos1 := Option.not_isSome_iff_eq_none.mp fun h => by simpa [hsh] using hs.out1.2 h
  refine ⟨?_, ?_⟩ <;>
    · simp only [mkP0, mkP1, bhSetShares, HComMulState.setMul, MulP0State.mk.injEq,
        MulP1State.mk.injEq, true_and, and_true]
      refine ⟨funext fun m => ?_, funext fun m => ?_, funext fun m => ?_⟩ <;>
        (by_cases h : m = mId <;> simp [h, hbu, hbv, hos0, hos1])

private theorem BHSessInv.of_commitOut {c κ m : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF m) (i : Fin 2) (idOut : ℕ) (b : Bool)
    (hnone : (sF.hcomAnd.hcom.bank i).bits idOut = none) :
    BHSessInv c κ sS (sF.commitOutF m i idOut b) m := by
  have h1 := hs.of_same_bits (sF' := sF.setBankBit i idOut b)
    rfl rfl rfl rfl (fun _ => rfl) (setBit_optExt b hnone)
  have hoc : ∀ q : Fin 2, (sF.mulSlots m).outCommitted q = true →
      ((sF.commitOutF m i idOut b).mulSlots m).outCommitted q = true := fun q hq => by
    rw [commitOutF_outCommitted]
    split_ifs <;> simp [hq]
  have hreq := commitOutF_req sF m i idOut b m
  have hsh := commitOutF_shares sF m i idOut b m
  have hda := commitOutF_delivered_aborted sF m i idOut b m
  have hhcom := commitOutF_hcom sF m i idOut b
  exact { h1 with
    reqInB := fun q s' h => h1.reqInB q s' (hreq ▸ h)
    p0ReqSub := fun s' h => hreq.symm ▸ h1.p0ReqSub s' h
    p1ReqSub := fun s' h => hreq.symm ▸ h1.p1ReqSub s' h
    beaverDImp := fun d hd => let ⟨hr, hrv, sp, hq0, hq1, ha⟩ := h1.beaverDImp d hd
      ⟨hr, hrv, sp, hq0, hq1, hhcom ▸ ha⟩
    beaverEImp := fun e he => let ⟨hrv, sp, hq0, hq1, hb⟩ := h1.beaverEImp e he
      ⟨hrv, sp, hq0, hq1, hhcom ▸ hb⟩
    sharesImp := fun u v h =>
      let ⟨sp, a, b', d, e, hq0, hq1, ha, hb, hd, he, hve⟩ := h1.sharesImp u v (hsh ▸ h)
      ⟨sp, a, b', d, e, hq0, hq1, hhcom ▸ ha, hhcom ▸ hb, hd, he, hve⟩
    beaverUImp := fun h => let ⟨sp, u, v, hq, hs', hb, ho⟩ := h1.beaverUImp h
      ⟨sp, u, v, hq, hsh.symm ▸ hs', hhcom ▸ hb, hoc 0 ho⟩
    beaverVImp := fun h => let ⟨sp, u, v, hq, hs', hb, ho⟩ := h1.beaverVImp h
      ⟨sp, u, v, hq, hsh.symm ▸ hs', hhcom ▸ hb, hoc 1 ho⟩
    out0 := hda.1.symm ▸ hsh.symm ▸ h1.out0, out1 := hda.1.symm ▸ hsh.symm ▸ h1.out1
    ab0 := fun hm' hn => hda.2.symm ▸ h1.ab0 hm' hn
    ab1 := fun hm' hn => hda.2.symm ▸ h1.ab1 hm' hn }

/-- Simulator state after honest party `i` opens its `linCheckU`/`linCheckV` check and sets
`beaverU`/`beaverV`. -/
@[expose] def bhCommitOutS (sS : HComMulSimState) (mId : ℕ) (i : Fin 2) (ids : List ℕ)
    (openVal : Bool) : HComMulSimState :=
  { sS with
    hyb :=
      { p0 := { sS.hyb.p0 with
          beaverU := if i = 0 then Function.update sS.hyb.p0.beaverU mId (some false)
            else sS.hyb.p0.beaverU }
        p1 := { sS.hyb.p1 with
          beaverV := if i = 1 then Function.update sS.hyb.p1.beaverV mId (some false)
            else sS.hyb.p1.beaverV } }
    hcom := sS.hcom.setOpened i ids openVal }

/-- Shared invariant step for `commitU` (`i = 0`) and `commitV` (`i = 1`). -/
private theorem bh_commitOut_inv {c κ mId : ℕ} {C : Finset (Fin 2)} (i : Fin 2)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF1 : HComMulState} (hInv1 : BHInv c κ C sS sF1)
    {sp : MulSpec} (hq : if i = 0 then sS.hyb.p0.req mId = some sp else sS.hyb.p1.req mId = some sp)
    {uI vI : Bool} (hsh : (sF1.mulSlots mId).shares = some (uI, vI))
    (hnone : (sF1.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none)
    {ids : List ℕ} {openVal : Bool}
    (hspec : ∀ ω : BHCoinSpace c κ,
      let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom
        (sF1.hcomAnd.setBit i (if i = 0 then sp.idU else sp.idV) (if i = 0 then uI else vI))
        ((bhEff sS sF1 ω).aux c κ)).hcom.bank i
      b.allCommitted ids = true ∧ xorBits b.bits ids = openVal)
    (hTag : BHOpenTag c κ sS → BHOpenTag c κ (bhCommitOutS sS mId i ids openVal)) :
    let idOut := if i = 0 then sp.idU else sp.idV
    let outVal := if i = 0 then uI else vI
    (∀ ω : BHCoinSpace c κ,
      bhEff (bhCommitOutS sS mId i ids openVal) (sF1.commitOutF mId i idOut outVal) ω =
        bhEff sS sF1 ω) ∧
    BHInv c κ C (bhCommitOutS sS mId i ids openVal) (sF1.commitOutF mId i idOut outVal) := by
  intro idOut outVal
  dsimp only [idOut, outVal] at *
  have hi : i ∉ C := (Fin.forall_fin_two.mpr ⟨h0, h1⟩ : ∀ q : Fin 2, q ∉ C) i
  have hid : (if i = 0 then sp.idU else sp.idV) < c := by
    fin_cases i
    · exact (mulSpec_bounds
        ((hInv1.sess mId).reqInB 0 sp ((hInv1.sess mId).p0ReqSub sp hq)).2).2.2.1
    · exact (mulSpec_bounds
        ((hInv1.sess mId).reqInB 1 sp ((hInv1.sess mId).p1ReqSub sp hq)).2).2.2.2
  have hbF : ∀ q, OptExt (sF1.hcomAnd.hcom.bank q).bits
      ((sF1.commitOutF mId i (if i = 0 then sp.idU else sp.idV)
        (if i = 0 then uI else vI)).hcomAnd.hcom.bank q).bits := fun q =>
    (commitOutF_hcom sF1 mId i (if i = 0 then sp.idU else sp.idV)
      (if i = 0 then uI else vI)).symm ▸ setBit_optExt (if i = 0 then uI else vI) hnone q
  have hshF := commitOutF_shares sF1 mId i (if i = 0 then sp.idU else sp.idV)
    (if i = 0 then uI else vI)
  have heff : ∀ ω : BHCoinSpace c κ,
      bhEff (bhCommitOutS sS mId i ids openVal) (sF1.commitOutF mId i _ _) ω = bhEff sS sF1 ω :=
    fun ω => hInv1.eff_eq_of_bitsExt hbF hshF ω
  have hbitsS := setOpened_bits sS.hcom i ids openVal
  have hhcom' : SplitHComInv c (c + c * mulSlotStride κ) C (sS.hcom.setOpened i ids openVal)
      (sF1.commitOutF mId i (if i = 0 then sp.idU else sp.idV)
        (if i = 0 then uI else vI)).hcomAnd :=
    (commitOutF_hcom sF1 mId i (if i = 0 then sp.idU else sp.idV)
      (if i = 0 then uI else vI)).symm ▸
      (hInv1.hcom.setBitF_honest hi hid (if i = 0 then uI else vI)).setOpenedS_honest hi ids openVal
  refine ⟨heff, (commitOutF_corrupt sF1 mId i _ _).trans hInv1.corrupt, hhcom',
    hInv1.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, ?_, hTag hInv1.openTag⟩
  · by_cases hme : m = mId
    · subst hme
      have hs := ((hInv1.sess m).of_same_bits
        (sS' := { sS with hcom := sS.hcom.setOpened i ids openVal })
        rfl rfl rfl rfl hbitsS (fun _ => OptExt.refl _)).of_commitOut i
          (if i = 0 then sp.idU else sp.idV) (if i = 0 then uI else vI) hnone
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · exact { hs with beaverUImp := fun _ => ⟨sp, uI, vI, hq,
          (commitOutF_shares ..).trans hsh, by simp [commitOutF_hcom, HComAndState.setBit],
          by simp [commitOutF_outCommitted]⟩ }
      · exact { hs with beaverVImp := fun _ => ⟨sp, uI, vI, hq,
          (commitOutF_shares ..).trans hsh, by simp [commitOutF_hcom, HComAndState.setBit],
          by simp [commitOutF_outCommitted]⟩ }
    · have hslot := commitOutF_slot_ne (sF := sF1) i (if i = 0 then sp.idU else sp.idV)
        (if i = 0 then uI else vI) hme
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · exact (hInv1.sess m).frame
          { bu := Function.update_of_ne hme _ _, slot := hslot, bitsF := hbF,
            slot0 := fun _ => by simp [bhCommitOutS, hbitsS 0],
            slot1 := fun _ => by simp [bhCommitOutS, hbitsS 1] }
      · exact (hInv1.sess m).frame
          { bv := Function.update_of_ne hme _ _, slot := hslot, bitsF := hbF,
            slot0 := fun _ => by simp [bhCommitOutS, hbitsS 0],
            slot1 := fun _ => by simp [bhCommitOutS, hbitsS 1] }
  · refine (hInv1.openSound.mono (fun _ => rfl) hbF (fun _ => OptExt.refl _)
      (fun ω => ⟨ω, heff ω⟩)).setOpened i ids openVal fun ω => ?_
    dsimp only
    rw [heff ω, commitOutF_hcom]
    exact hspec ω

/-- Shared real-world step equality for `commitU` (`i = 0`) and `commitV` (`i = 1`). -/
private theorem bh_commitOut_real_eq {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (i : Fin 2) {sp : MulSpec} (hid : (if i = 0 then sp.idU else sp.idV) < c)
    (hnone : (sF.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none)
    {ids : List ℕ} {openVal : Bool} (hnu : ids.all (· < c) = false)
    {uI vI : Bool} (hsh : (sF.mulSlots mId).shares = some (uI, vI)) (ef : MulEff)
    (hsp :
      let idOut := if i = 0 then sp.idU else sp.idV
      let outVal := if i = 0 then uI else vI
      let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom
        (sF.hcomAnd.setBit i idOut outVal) (ef.aux c κ)).hcom.bank i
      b.allCommitted ids = true ∧ xorBits b.bits ids = openVal) :
    let idOut := if i = 0 then sp.idU else sp.idV
    let outVal := if i = 0 then uI else vI
    (⟨if i = 0 then { mkP0 κ sS.hyb.p0 sF ef with
          bits := Function.update (sF.hcomAnd.hcom.bank 0).bits idOut (some outVal)
          beaverU := Function.update (mkP0 κ sS.hyb.p0 sF ef).beaverU mId (some outVal) }
        else mkP0 κ sS.hyb.p0 sF ef,
      if i = 0 then mkP1 κ sS.hyb.p1 sF ef
      else { mkP1 κ sS.hyb.p1 sF ef with
        bits := Function.update (sF.hcomAnd.hcom.bank 1).bits idOut (some outVal)
        beaverV := Function.update (mkP1 κ sS.hyb.p1 sF ef).beaverV mId (some outVal) }⟩,
     (((splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).stepInput i
          (.commit idOut outVal)).2.stepInput i (.openLin ids)).2,
     splitOT κ C sS.ot ef) =
      mkRealState c κ C (bhCommitOutS sS mId i ids openVal)
        (sF.commitOutF mId i idOut outVal) ef := by
  intro idOut outVal
  dsimp only [idOut, outVal] at *
  have hi : i ∉ C := (Fin.forall_fin_two.mpr ⟨h0, h1⟩ : ∀ q : Fin 2, q ∉ C) i
  rw [splitHCom_commit_user_honest (Nat.le_add_right _ _) _ hi hid hnone _,
    stepInput_openLin_eq_setOpened hsp.1 hsp.2, splitHCom_setOpened_aux _ _ _ hnu]
  simp only [mkRealState, bhCommitOutS, h0, h1, ↓reduceIte, commitOutF_hcom]
  refine Prod.ext ?_ rfl
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · refine congrArg₂ HComMulHybridState.mk ?_ ?_
    · simp only [mkP0, commitOutF_req, commitOutF_shares, commitOutF_hcom, HComAndState.setBit,
        ↓reduceIte, MulP0State.mk.injEq, true_and, and_true]
      exact ⟨funext fun m' => by by_cases hme : m' = mId <;> simp [hme],
        funext fun m' => by by_cases hme : m' = mId <;> simp [hme, hsh]⟩
    · simp [mkP1, commitOutF_req, commitOutF_shares, commitOutF_hcom, HComAndState.setBit]
  · refine congrArg₂ HComMulHybridState.mk ?_ ?_
    · simp [mkP0, commitOutF_req, commitOutF_shares, commitOutF_hcom, HComAndState.setBit]
    · simp only [mkP1, commitOutF_req, commitOutF_shares, commitOutF_hcom, HComAndState.setBit,
        Fin.reduceEq, ↓reduceIte, MulP1State.mk.injEq, true_and, and_true]
      exact ⟨funext fun m' => by by_cases hme : m' = mId <;> simp [hme],
        funext fun m' => by by_cases hme : m' = mId <;> simp [hme, hsh]⟩

private theorem bh_commitOut_openTag {c κ mId : ℕ} (i : Fin 2) (sS : HComMulSimState)
    (ids : List ℕ) (openVal : Bool)
    (hidsHead : ids.head? =
      some (if i = 0 then slotMaskU c κ mId 0 0 else slotRecvV c κ mId 0 0)) :
    BHOpenTag c κ sS → BHOpenTag c κ (bhCommitOutS sS mId i ids openVal) := fun ht =>
  ht.of_setOpened i ids openVal rfl
    (fun m idA _ _ hi0 heq => by
      subst hi0
      have hh := congrArg List.head? heq
      rw [hidsHead, show (linD c κ m idA).head? = some (slotR c κ m) by simp [linD],
        Option.some.injEq] at hh
      exact False.elim (slotR_ne_slotMaskU (Nat.succ_pos κ) (Nat.succ_pos _) hh))
    (fun _ _ h => h)
    (fun m idB _ _ hi1 heq => by
      subst hi1
      have hh := congrArg List.head? heq
      rw [hidsHead, linE_head, Option.some.injEq] at hh
      exact False.elim
        (slotChoiceC_ne_slotRecvV (Nat.succ_pos κ) (Nat.succ_pos κ) (Nat.succ_pos _) hh))
    (fun _ _ h => h)
    (fun m idU' e' _ _ hi0 heq => by
      subst hi0
      obtain ⟨rfl, _⟩ := slotMaskU_inj (t₁ := 0) (t₂ := 0) (Nat.succ_pos κ) (Nat.succ_pos _)
        (Nat.succ_pos κ) (Nat.succ_pos _)
        (by simpa [hidsHead, linCheckU_head] using congrArg List.head? heq)
      simp [bhCommitOutS])
    (fun m h => by
      by_cases hme : m = mId <;> dsimp only [bhCommitOutS] <;> split_ifs <;> simp_all)
    (fun m idV' d' _ _ hi1 heq => by
      subst hi1
      obtain ⟨rfl, _⟩ := slotRecvV_inj (t₁ := 0) (t₂ := 0) (Nat.succ_pos κ) (Nat.succ_pos _)
        (Nat.succ_pos κ) (Nat.succ_pos _)
        (by simpa [hidsHead, linCheckV_head] using congrArg List.head? heq)
      simp [bhCommitOutS])
    (fun m h => by
      by_cases hme : m = mId <;> dsimp only [bhCommitOutS] <;> split_ifs <;> simp_all)

/-- Shared `computeMul` + `commitMulOut` step driver for `bh_step_commitU` and `bh_step_commitV`,
handling both already-sampled (`some`) and freshly-exposed (`none`) ideal shares, invariant and
real-state transport, and `BHOpenTag` updates. -/
theorem bhStepOk_commitOut {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} {mId : ℕ} {sp : MulSpec} {a b d e : Bool}
    (i : Fin 2) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (hInv : BHInv (cap κ) κ C sS sF)
    (hq0 : sS.hyb.p0.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hbd : sS.hyb.p0.beaverD mId = some d) (hbe : sS.hyb.p1.beaverE mId = some e)
    (hnone : (sF.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none)
    (ids : List ℕ) (openVal : Bool)
    (hidsHead : ids.head? =
      some (if i = 0 then slotMaskU (cap κ) κ mId 0 0 else slotRecvV (cap κ) κ mId 0 0))
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = simEval cap κ C simOutTag
      (do let _ ← qIdealBack (.computeMul mId false)
          let _ ← qIdealBack (.commitMulOut mId i)
          pure (.ack, bhCommitOutS sS mId i ids openVal)) sF)
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      let ef := bhEff sS sF ω
      let u := (xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^
        (e && bhEffR sS sF ω mId)) ^^ (d && e)
      let idOut := if i = 0 then sp.idU else sp.idV
      let outVal := if i = 0 then u else u ^^ (a && b)
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF ef).1)
        (mkRealState (cap κ) κ C sS sF ef).2 =
        PMF.pure (.inr (.inl .ack),
          (HComMulHybridState.mk
            (if i = 0 then { mkP0 κ sS.hyb.p0 sF ef with
                bits := Function.update (sF.hcomAnd.hcom.bank 0).bits idOut (some outVal)
                beaverU :=
                  Function.update (mkP0 κ sS.hyb.p0 sF ef).beaverU mId (some outVal) }
              else mkP0 κ sS.hyb.p0 sF ef)
            (if i = 0 then mkP1 κ sS.hyb.p1 sF ef
            else { mkP1 κ sS.hyb.p1 sF ef with
              bits := Function.update (sF.hcomAnd.hcom.bank 1).bits idOut (some outVal)
              beaverV :=
                Function.update (mkP1 κ sS.hyb.p1 sF ef).beaverV mId (some outVal) }),
           (((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
               (ef.aux (cap κ) κ)).stepInput i (.commit idOut outVal)).2.stepInput i
               (.openLin ids)).2,
           splitOT κ C sS.ot ef)))
    (hspec : ∀ (sF1 : HComMulState) (uI vI : Bool),
      BHInv (cap κ) κ C sS sF1 → sF1.hcomAnd = sF.hcomAnd →
      (sF1.mulSlots mId).shares = some (uI, vI) → vI = (uI ^^ (a && b)) →
      ∀ ω : BHCoinSpace (cap κ) κ,
        let b := (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom
          (sF1.hcomAnd.setBit i (if i = 0 then sp.idU else sp.idV)
            (if i = 0 then uI else vI))
          ((bhEff sS sF1 ω).aux (cap κ) κ)).hcom.bank i
        b.allCommitted ids = true ∧ xorBits b.bits ids = openVal) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
  have hbounds := mulSpec_bounds ((hInv.sess mId).reqInB 0 sp hqF0).2
  have hm := ((hInv.sess mId).reqInB 0 sp hqF0).1
  have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
  obtain ⟨_, _, sp', hq0', hq1', _⟩ := (hInv.sess mId).beaverDImp d hbd
  have hq1 : sS.hyb.p1.req mId = some sp := Option.some.inj (hq0'.symm.trans hq0) ▸ hq1'
  have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
  have hnu : ids.all (· < cap κ) = false := by
    cases ids with
    | nil => simp at hidsHead
    | cons x xs =>
      simp only [List.head?, Option.some.injEq] at hidsHead
      have hle : cap κ ≤ x := by
        rw [hidsHead]
        split_ifs <;> [exact c_le_slotMaskU ..; exact c_le_slotRecvV ..]
      simp [Nat.not_lt.mpr hle]
  let sS' := bhCommitOutS sS mId i ids openVal
  let g (u : Bool) (ef : MulEff) :
      PMF (RoutedNetR HComMulOutput HComMulCompNetR × HComMulRealState) :=
    let idOut := if i = 0 then sp.idU else sp.idV
    let outVal := if i = 0 then u else u ^^ (a && b)
    PMF.pure (.inr (.inl .ack),
      (HComMulHybridState.mk
        (if i = 0 then { mkP0 κ sS.hyb.p0 sF ef with
            bits := Function.update (sF.hcomAnd.hcom.bank 0).bits idOut (some outVal)
            beaverU := Function.update (mkP0 κ sS.hyb.p0 sF ef).beaverU mId (some outVal) }
          else mkP0 κ sS.hyb.p0 sF ef)
        (if i = 0 then mkP1 κ sS.hyb.p1 sF ef
        else { mkP1 κ sS.hyb.p1 sF ef with
          bits := Function.update (sF.hcomAnd.hcom.bank 1).bits idOut (some outVal)
          beaverV := Function.update (mkP1 κ sS.hyb.p1 sF ef).beaverV mId (some outVal) }),
       (((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
           (ef.aux (cap κ) κ)).stepInput i (.commit idOut outVal)).2.stepInput i
           (.openLin ids)).2,
       splitOT κ C sS.ot ef))
  have hstep : ∀ (sF1 : HComMulState) (uI vI : Bool),
      BHInv (cap κ) κ C sS sF1 → sF1.hcomAnd = sF.hcomAnd →
      (sF1.mulSlots mId).shares = some (uI, vI) → vI = (uI ^^ (a && b)) →
      (∀ ef, mkP0 κ sS.hyb.p0 sF1 ef = mkP0 κ sS.hyb.p0 sF ef ∧
        mkP1 κ sS.hyb.p1 sF1 ef = mkP1 κ sS.hyb.p1 sF ef) →
      let sF' := sF1.commitOutF mId i (if i = 0 then sp.idU else sp.idV)
        (if i = 0 then uI else vI)
      (∀ ω : BHCoinSpace (cap κ) κ, g uI (bhEff sS sF1 ω) =
        PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C sS' sF' (bhEff sS' sF' ω))) ∧
      BHInv (cap κ) κ C sS' sF' := by
    intro sF1 uI vI hInv1 hhcom hsh1 hvRel hmk
    have hqF : if i = 0 then sS.hyb.p0.req mId = some sp else sS.hyb.p1.req mId = some sp := by
      fin_cases i <;> [exact hq0; exact hq1]
    have hid : (if i = 0 then sp.idU else sp.idV) < cap κ := by
      fin_cases i <;> [exact hbounds.2.2.1; exact hbounds.2.2.2]
    have hsp := hspec sF1 uI vI hInv1 hhcom hsh1 hvRel
    have ⟨heff, hInv'⟩ := bh_commitOut_inv i h0 h1 hInv1 hqF hsh1 (hhcom ▸ hnone) hsp
      (bh_commitOut_openTag i sS ids openVal hidsHead)
    refine ⟨fun ω => ?_, hInv'⟩
    dsimp only [g]
    rw [← hvRel, ← hhcom, ← (hmk (bhEff sS sF1 ω)).1, ← (hmk (bhEff sS sF1 ω)).2, heff ω]
    exact congrArg (fun t => PMF.pure ((.inr (.inl .ack) :
        RoutedNetR HComMulOutput HComMulCompNetR), t))
      (bh_commitOut_real_eq h0 h1 i hid (hhcom ▸ hnone) hnu hsh1 (bhEff sS sF1 ω) (hsp ω))
  cases hsh : (sF.mulSlots mId).shares with
  | some uv =>
    rcases uv with ⟨uI, vI⟩
    obtain ⟨_, _, _, _, _, hq02, _, ha2, hb2, _, _, hvRel⟩ := (hInv.sess mId).sharesImp uI vI hsh
    cases Option.some.inj (hq02.symm.trans hq0)
    cases Option.some.inj (ha2.symm.trans ha)
    cases Option.some.inj (hb2.symm.trans hb)
    have ⟨hgEq, hInv'⟩ := hstep sF uI vI hInv rfl hsh hvRel (fun _ => ⟨rfl, rfl⟩)
    refine bh_outer_det (r := .ack) hq ?_ (fun ω => ?_) hInv'
    · rw [hsim, simEval_qIdealBack_bind, show sF.stepBackdoor (.computeMul mId false) =
          pure (.ack, sF) by simp [HComMulState.stepBackdoor, hmF, hsh],
        ProbComp.eval_pure, PMF.pure_bind, simEval_qIdealBack_bind,
        stepBackdoor_commitMulOut_eq hmF hqF0 hsh hnone, ProbComp.eval_pure, PMF.pure_bind,
        simEval_pure]
    · rw [hreal ω, bh_xor_u0_of_shares hm hsh hbd hbe ω, show ((((uI ^^ (d && e)) ^^
        (e && bhEffR sS sF ω mId)) ^^ (e && bhEffR sS sF ω mId)) ^^ (d && e)) = uI by
          cases uI <;> cases d <;> cases e <;> cases bhEffR sS sF ω mId <;> rfl]
      exact hgEq ω
  | none =>
    have hCemp : sF.corrupt = ∅ := hInv.corrupt.trans (bh_corrupt_empty h0 h1)
    have hU := fun uI => hstep (bhSetShares sF mId uI (uI ^^ (a && b))) uI (uI ^^ (a && b))
      (hInv.setShares hm hsh hq0 hq1 ha hb hbd hbe uI) rfl
      (by simp [bhSetShares, HComMulState.setMul]) rfl
      (bh_mkP_setShares (hInv.sess mId) hsh uI (uI ^^ (a && b)))
    refine bhStepOk_bind unifBool.eval (fun _ => .inr (.inl .ack)) (fun _ => sS')
      (fun uI => (bhSetShares sF mId uI (uI ^^ (a && b))).commitOutF
        mId i (if i = 0 then sp.idU else sp.idV) (if i = 0 then uI else uI ^^ (a && b)))
      ?_ ?_ (fun uI _ => (hU uI).2)
    · rw [closeEval_sim_outer _ _ _ _ _ _ hq, hsim, simEval_qIdealBack_bind]
      simp only [HComMulState.stepBackdoor, hmF, hsh, Option.isNone_none, hqF0, hqF1, ha, hb,
        hCemp, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind unifBool.eval) (funext fun uI => ?_)
      change simEval cap κ C simOutTag (qIdealBack (.commitMulOut mId i) >>= fun _ =>
        pure (.ack, sS')) (bhSetShares sF mId uI (uI ^^ (a && b))) = _
      rw [simEval_qIdealBack_bind,
        stepBackdoor_commitMulOut_eq (sF := bhSetShares sF mId uI (uI ^^ (a && b)))
          (u := uI) (v := uI ^^ (a && b)) (by exact hmF)
          (by simpa [bhSetShares, HComMulState.setMul] using hqF0)
          (by simp [bhSetShares, HComMulState.setMul]) hnone,
        ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
    · refine (congrArg (PMF.bind _) (funext fun ω =>
          (closeEval_real_outer ..).trans (hreal ω))).trans
        ((bh_computeMul_expose (κ := κ) (a := a) (b := b) hm hsh hbd hbe g).trans ?_)
      exact congrArg (PMF.bind unifBool.eval) (funext fun uI =>
        congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun ω => (hU uI).1 ω))

/-- Simulator state after honest party `i` records its delivered output share at `mId`. -/
@[expose] def bhDeliverS (sS : HComMulSimState) (mId : ℕ) (i : Fin 2) (outVal : Bool) :
    HComMulSimState :=
  { sS with
    hyb :=
      { p0 := { sS.hyb.p0 with
          outShare := if i = 0 then Function.update sS.hyb.p0.outShare mId (some outVal)
            else sS.hyb.p0.outShare }
        p1 := { sS.hyb.p1 with
          outShare := if i = 1 then Function.update sS.hyb.p1.outShare mId (some outVal)
            else sS.hyb.p1.outShare } } }

/-- `mkP0` and `mkP1` agree before and after `HComMulState.deliverF`, updating only the
delivered party's `outShare` at `mId`. -/
theorem bh_mkP_deliverF {κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    {uI vI : Bool} (i : Fin 2) (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (outVal : Bool) (ef : MulEff) :
    (HComMulHybridState.mk
      (if i = 0 then { mkP0 κ sS.hyb.p0 sF ef with
        outShare := Function.update (mkP0 κ sS.hyb.p0 sF ef).outShare mId (some uI) }
        else mkP0 κ sS.hyb.p0 sF ef)
      (if i = 0 then mkP1 κ sS.hyb.p1 sF ef
        else { mkP1 κ sS.hyb.p1 sF ef with
          outShare := Function.update (mkP1 κ sS.hyb.p1 sF ef).outShare mId (some vI) })) =
    HComMulHybridState.mk
      (mkP0 κ (bhDeliverS sS mId i outVal).hyb.p0 (sF.deliverF mId i) ef)
      (mkP1 κ (bhDeliverS sS mId i outVal).hyb.p1 (sF.deliverF mId i) ef) := by
  have ⟨_, hhcom, hreq, hshF, _, _⟩ := deliverF_fields sF mId i
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [bhDeliverS, mkP0, mkP1, hhcom, hreq, hshF, HComMulHybridState.mk.injEq,
      MulP0State.mk.injEq, Fin.reduceEq, ↓reduceIte, true_and, and_true]
    exact funext fun m => by by_cases h : m = mId <;> simp [h, hsh]
  · simp only [bhDeliverS, mkP0, mkP1, hhcom, hreq, hshF, HComMulHybridState.mk.injEq,
      MulP1State.mk.injEq, Fin.reduceEq, ↓reduceIte, true_and, and_true]
    exact funext fun m => by by_cases h : m = mId <;> simp [h, hsh]

private theorem bh_deliver_eff {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (i : Fin 2) (outVal : Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhDeliverS sS mId i outVal) (sF.deliverF mId i) ω = bhEff sS sF ω :=
  have ⟨_, hhcom, _, hshF, _, _⟩ := deliverF_fields sF mId i
  bhEff_eq_of_same_fields (sF := sF) (sF' := sF.deliverF mId i)
    rfl rfl rfl rfl rfl rfl (by rw [hhcom]) (by rw [hhcom]) hshF ω

/-- Shared `finish0` / `finish1` step driver preserving `bhEff`, `BHInv`, and `KernelStepEq`. -/
theorem bhStepOk_finish {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (i : Fin 2) (mId : ℕ) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) {uI vI : Bool}
    (hsh : (sF.mulSlots mId).shares = some (uI, vI)) (outVal : Bool)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF =
      PMF.pure (.inr (.inl .ack), (bhDeliverS sS mId i outVal, sF.deliverF mId i)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C (bhDeliverS sS mId i outVal) (sF.deliverF mId i)
            (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have ⟨hcor, hhcom, hreq, hshF, hoc, hab⟩ := deliverF_fields sF mId i
  have heff := bh_deliver_eff (c := cap κ) (κ := κ) (sS := sS) (sF := sF) (mId := mId) i outVal
  refine bh_outer_det hq hsim (fun ω => by rw [hreal ω, heff ω])
    ⟨hcor.trans hInv.corrupt, hhcom ▸ hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
      hInv.openSound.mono (fun _ => rfl) (fun _ => hhcom ▸ OptExt.refl _)
        (fun _ => OptExt.refl _) (fun ω => ⟨ω, heff ω⟩),
      hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  refine (hInv.sess m).of_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hreq m)
    (hshF m) (hoc m) (fun _ => hhcom ▸ OptExt.refl _)
    (fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (hInv.sess m).sessOkImp (hInv.sess m).check2OkImp ?_ ?_ ?_ ?_
  · by_cases hi : i = 0
    · subst hi
      by_cases hme : m = mId
      · subst hme
        exact ⟨by simp [bhDeliverS, deliverF_delivered], fun _ => by simp [hshF m, hsh]⟩
      · rw [hshF m]
        simpa [bhDeliverS, deliverF_delivered, hme] using (hInv.sess m).out0
    · rw [hshF m]
      simpa [bhDeliverS, deliverF_delivered, hi, Ne.symm hi] using (hInv.sess m).out0
  · by_cases hi : i = 1
    · subst hi
      by_cases hme : m = mId
      · subst hme
        exact ⟨by simp [bhDeliverS, deliverF_delivered], fun _ => by simp [hshF m, hsh]⟩
      · rw [hshF m]
        simpa [bhDeliverS, deliverF_delivered, hme] using (hInv.sess m).out1
    · rw [hshF m]
      simpa [bhDeliverS, deliverF_delivered, hi, Ne.symm hi] using (hInv.sess m).out1
  · intro hm' hn
    by_cases hi : i = 0
    · subst hi
      by_cases hme : m = mId
      · simp [bhDeliverS, hme] at hn
      · rw [hab m]
        simpa [bhDeliverS, hme] using (hInv.sess m).ab0 hm' (by simpa [bhDeliverS, hme] using hn)
    · rw [hab m]
      simpa [bhDeliverS, hi] using (hInv.sess m).ab0 hm' (by simpa [bhDeliverS, hi] using hn)
  · intro hm' hn
    by_cases hi : i = 1
    · subst hi
      by_cases hme : m = mId
      · simp [bhDeliverS, hme] at hn
      · rw [hab m]
        simpa [bhDeliverS, hme] using (hInv.sess m).ab1 hm' (by simpa [bhDeliverS, hme] using hn)
    · rw [hab m]
      simpa [bhDeliverS, hi] using (hInv.sess m).ab1 hm' (by simpa [bhDeliverS, hi] using hn)

/-! ### Shared `linY1`/`linA1`/`linY2`/`linA2` commitment and XOR specifications -/

private theorem bh_linYA_bits {c κ m j s : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (hlt : s < 2 * mulCheckReps κ) (hod : (sS.hyb.p0.otData m j).isSome = true) (ef : MulEff) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
    b.bits (slotR c κ m) = some (ef.r m) ∧ b.bits (slotMaskR c κ m j s) = some (ef.mR m j s) ∧
      b.bits (slotMaskU c κ m j 0) = some (ef.mU m j 0) ∧
      b.bits (slotMaskU c κ m j (s + 1)) = some (ef.mU m j (s + 1)) := by
  obtain ⟨hj, hrb⟩ := hs.otDataImp j hod
  obtain ⟨sp, hq⟩ := Option.isSome_iff_exists.mp (hs.rBitReq hrb)
  have hm : m < c := (hs.reqInB 0 sp (hs.p0ReqSub sp hq)).1
  exact ⟨(splitHCom_bits_aux_some h0 (c_le_slotR c κ m) ((hs.rBitSlot hm).trans hrb)).trans
      (congrArg some (decodeAuxBit0_slotR ..)),
    (splitHCom_bits_aux_some h0 (c_le_slotMaskR c κ m j s)
      ((hs.otDataSlotR hm j hj s hlt).trans hod)).trans
      (congrArg some (decodeAuxBit0_slotMaskR c κ m hj hlt ..)),
    (splitHCom_bits_aux_some h0 (c_le_slotMaskU c κ m j 0)
      ((hs.otDataSlotU hm j hj 0 (Nat.succ_pos _)).trans hod)).trans
      (congrArg some (decodeAuxBit0_slotMaskU c κ m hj (Nat.succ_pos _) ..)),
    (splitHCom_bits_aux_some h0 (c_le_slotMaskU c κ m j (s + 1))
      ((hs.otDataSlotU hm j hj (s + 1) (Nat.succ_lt_succ hlt)).trans hod)).trans
      (congrArg some (decodeAuxBit0_slotMaskU c κ m hj (Nat.succ_lt_succ hlt) ..))⟩

/-- Commitment and XOR specification for `linY1` / `linA1` in reconstructed bank `0`. -/
theorem bh_linYA1_spec {c κ m j t : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (ht : t < mulCheckReps κ) (hod : (sS.hyb.p0.otData m j).isSome = true)
    (ef : MulEff) (eb : Bool) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
    (b.allCommitted (linY1 c κ m j t eb) = true ∧
      xorBits b.bits (linY1 c κ m j t eb) = (ef.mR m j t ^^ (eb && ef.r m))) ∧
    (b.allCommitted (linA1 c κ m j t eb) = true ∧
      xorBits b.bits (linA1 c κ m j t eb) = (ef.mU m j (t + 1) ^^ (eb && ef.mU m j 0))) := by
  obtain ⟨hR, hMR, hU0, hUt⟩ := bh_linYA_bits (s := t) h0 hs (by omega) hod ef
  exact ⟨⟨by cases eb <;> simp [allCommitted_eq_true_iff, linY1, hMR, hR],
      by simp [xorBits_linY1, hMR, hR]⟩,
    ⟨by cases eb <;> simp [allCommitted_eq_true_iff, linA1, hUt, hU0],
      by simp [xorBits_linA1, hUt, hU0]⟩⟩

/-- Commitment and XOR specification for `linY2` / `linA2` in reconstructed bank `0`. -/
theorem bh_linYA2_spec {c κ m j t : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (ht : t < mulCheckReps κ) (hod : (sS.hyb.p0.otData m j).isSome = true)
    (ef : MulEff) (eb : Bool) :
    let K := mulCheckReps κ
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
    (b.allCommitted (linY2 c κ m j t eb) = true ∧
      xorBits b.bits (linY2 c κ m j t eb) = (ef.mR m j (K + t) ^^ (eb && ef.r m))) ∧
    (b.allCommitted (linA2 c κ m j t eb) = true ∧
      xorBits b.bits (linA2 c κ m j t eb) = (ef.mU m j (K + t + 1) ^^ (eb && ef.mU m j 0))) := by
  obtain ⟨hR, hMR, hU0, hUt⟩ := bh_linYA_bits (s := mulCheckReps κ + t) h0 hs (by omega) hod ef
  exact ⟨⟨by cases eb <;> simp [allCommitted_eq_true_iff, linY2, hMR, hR],
      by simp [xorBits_linY2, hMR, hR]⟩,
    ⟨by cases eb <;> simp [allCommitted_eq_true_iff, linA2, hUt, hU0],
      by simp [xorBits_linA2, hUt, hU0]⟩⟩

end Cslib.Crypto.Protocols.UC
