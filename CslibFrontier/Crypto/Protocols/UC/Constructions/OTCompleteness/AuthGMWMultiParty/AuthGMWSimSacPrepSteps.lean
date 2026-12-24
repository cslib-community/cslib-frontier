/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimFrame
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimLift

/-!
# Sacrificing-Preparation Step Discharges for `authGMWProtocol`

Discharges `StepOK` for the three preparation-phase sacrificing-check outer-network queries:
`sacStart` (absorbing the pivot's `CoinKey.sacMask` coin), `sacFinishProd`, and `sacCommitCoin`
(absorbing the pivot's `CoinKey.sacCoin` coin and establishing `SyncSacWF.sacCoinComInv` via
`Inv.sync_sound`).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacStart`: `sacStart` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacFinishProd`: `sacFinishProd` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacCommitCoin`: `sacCommitCoin` step discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

section SacPrep

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-! ### Shared `mhCommit`, invariant-frame, and `PivotStable` helpers -/

private theorem hmCommit_step_eq {hs : HComMulState} {role : Fin 2} {id : ℕ} (b : Bool)
    (hlt : id < (hs.hcomAnd.hcom.bank role).cap)
    (hnone : (hs.hcomAnd.hcom.bank role).bits id = none) :
    hmStep role (.commit id b) hs = hs.setBankBit role id b :=
  congrArg Prod.snd (HComMulState.stepInput_commit_eq hlt hnone)

private theorem hmReqMul_step_eq {hs : HComMulState} {role : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hlt : mId < hs.cap) (hib : sp.inBounds hs.cap = true)
    (hnone : (hs.mulSlots mId).req role = none) :
    hmStep role (.reqMul mId sp) hs =
      hs.setMul mId { hs.mulSlots mId with
        req := Function.update (hs.mulSlots mId).req role (some sp) } :=
  congrArg Prod.snd (HComMulState.stepInput_reqMul_eq hlt hib hnone)

/-- Occupancy and value tables of honest `i`'s `fMultiHCom` bank after committing `a` to its
fresh slot `sl` at wire `w`, when `p'` agrees with `i`'s old state on every other slot. -/
private theorem mhCommit_self {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {p' : AuthGMWPartyState n} {w : ℕ} {sl : AuthGMWMultiSlot n} {a : Bool} (hw : w < c)
    (hsl : sl.inBounds κ) (hfresh : honMHOcc i (s.st.party i) w sl = false)
    (hocc : honMHOcc i p' w sl = true) (hval : honMHVal i p' w sl = a)
    (hother : ∀ u sl', ¬ (u = w ∧ sl' = sl) →
      honMHOcc i p' u sl' = honMHOcc i (s.st.party i) u sl' ∧
        honMHVal i p' u sl' = honMHVal i (s.st.party i) u sl') :
    (∀ u sl', sl'.inBounds κ → (((mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a).bank i).bits
      (mpGMWMultiSlot n κ u sl')).isSome = honMHOcc i p' u sl') ∧
    (i ≠ pivot C hH → ∀ u sl', sl'.inBounds κ →
      (((mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a).bank i).bits
        (mpGMWMultiSlot n κ u sl')).isSome = true →
      ((mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a).bank i).bits
        (mpGMWMultiSlot n κ u sl') = some (honMHVal i p' u sl')) := by
  have hn : (s.mh.bank i).bits (mpGMWMultiSlot n κ w sl) = none :=
    Option.not_isSome_iff_eq_none.mp (by simp [hI.occ.mhOcc i hi w sl hsl, hfresh])
  rw [mhCommit, congrArg Prod.snd (MultiHComState.stepInput_commit_eq
    ((hI.mh.cap i).symm ▸ mpGMWMultiSlot_lt hw hsl) hn)]
  simp only [Function.update_self]
  refine ⟨fun u sl' hib => ?_, fun hi0 u sl' hib hso => ?_⟩
  · by_cases he : u = w ∧ sl' = sl
    · rcases he with ⟨rfl, rfl⟩
      simp [hocc]
    · rw [Function.update_of_ne (fun h => he (mpGMWMultiSlot_inj hib hsl h)),
        hI.occ.mhOcc i hi u sl' hib, (hother u sl' he).1]
  · by_cases he : u = w ∧ sl' = sl
    · rcases he with ⟨rfl, rfl⟩
      simp [hval]
    · rw [Function.update_of_ne (fun h => he (mpGMWMultiSlot_inj hib hsl h))] at hso ⊢
      rw [hI.np.mhVal i hi hi0 u sl' hib hso, (hother u sl' he).2]

/-- Reconstructed `fMultiHCom` after honest `i` commits `bSim` (real bit `bReal`) to slot `id`. -/
private theorem mkRealMH_commit {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω') {i : Fin n}
    {id : ℕ} {bSim bReal : Bool} (hmh : s'.mh = mhCommit s.mh i id bSim)
    (h0 : i = pivot C hH → realMHBit0 κ c C (pivot C hH) s' sF ω' id = bReal)
    (hne : i ≠ pivot C hH → bSim = bReal) :
    mkRealMH κ c C (pivot C hH) s' sF ω' =
      mhCommit (mkRealMH κ c C (pivot C hH) s sF ω) i id bReal := by
  dsimp only [mkRealMH]
  rw [hmh, liftMH_commit _ _ _ _ _ _ _ s.mh i id bSim bReal (fun hi0 _ _ => h0 hi0)
    (fun hi0 _ _ => hne hi0), hS.liftMH_base hI]
  rfl

private theorem sacPrep_occ_frame {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} (hi : i ∉ C) {p' : AuthGMWPartyState n}
    (hm : SubMono s s') (hst : s'.st = s.st.updParty i p')
    (hmhO : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hsc : p'.shareCommitted = (s.st.party i).shareCommitted)
    (hos : p'.openSent = (s.st.party i).openSent)
    (hsm : p'.syncMaskCommitted = (s.st.party i).syncMaskCommitted)
    (hmhSelf : ∀ w sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = honMHOcc i p' w sl)
    (hpzOther : ∀ e r, edgeParty e r ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hpzSelf : ∀ e r, edgeParty e r = i →
      (((s'.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero).isSome = p'.zeroCommitted)
    (hocOther : ∀ e r, edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).outCommitted r = ((s.hm e).mulSlots mId).outCommitted r)
    (hpSelf : ∀ e r, edgeParty e r = i → ∀ w sl, sl.inBounds κ →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome =
        honPairOcc κ i (edgeParty e (1 - r)) p' (s'.hm e) r w sl)
    (hmrOther : ∀ e r, edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).req r = ((s.hm e).mulSlots mId).req r)
    (hmrSelf : ∀ e r, edgeParty e r = i → ∀ w mid, mid.inBounds κ →
      ((s'.hm e).mulSlots (mpGMWMulId κ w mid)).req r =
        honMulReq κ i (edgeParty e (1 - r)) r p' w mid)
    (hsacD : ∀ w t, p'.sacProdCommitted (w, t) = true → ∀ j (hne : i ≠ j),
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacAY t))).delivered
          (pairRoleOf i j) = true ∧
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacYA t))).delivered
          (pairRoleOf i j) = true)
    (hhmOp : ∀ e r w rRole,
      ((s'.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) =
        ((s.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole)) :
    HonestOcc κ C (pivot C hH) s' :=
  hI.occ.of_updParty hm hst (fun j _ hj => hmhO j hj) (fun _ => hmhSelf)
    (fun e r _ => hpzOther e r) (fun _ => hpzSelf) (fun e r _ => hocOther e r) (fun _ => hpSelf)
    (fun e r _ => hmrOther e r) (fun _ => hmrSelf)
    (fun _ u h1 h2 j hne => hm.hmDeliv _ _ _ (hI.occ.inOwnerDeliv i hi u (hsc ▸ h1) (hwc ▸ h2) j
      hne))
    (fun _ u ow h1 h2 hne => hm.hmDeliv _ _ _ (hI.occ.inOtherDeliv i hi u ow (hsc ▸ h1) (hwc ▸ h2)
      hne))
    (fun _ u u₁ u₂ h1 h2 j hne => (hI.occ.andDeliv i hi u u₁ u₂ (hsc ▸ h1) (hwc ▸ h2) j hne).imp
      (hm.hmDeliv _ _ _) (hm.hmDeliv _ _ _))
    (fun _ => hsacD)
    (fun _ u r hne h1 => hm.hmDeliv _ _ _ (hI.occ.openSentDeliv i hi u r hne (hos ▸ h1)))
    (hI.occ.linOpenInv_of_same hst (fun _ => hos) hpO fun e r _ w rRole => hhmOp e r w rRole)
    (fun _ _ h => hsm ▸ h)

private theorem sacPrep_np_frame {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} (hi : i ∉ C) {p' : AuthGMWPartyState n}
    (hm : SubMono s s') (hst : s'.st = s.st.updParty i p')
    (hmhO : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hhmO : ∀ e r, edgeParty e r ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hzc : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hst' : p'.started = (s.st.party i).started)
    (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hsc : p'.shareCommitted = (s.st.party i).shareCommitted)
    (hsh : p'.share = (s.st.party i).share)
    (hloc : p'.locAnd = (s.st.party i).locAnd)
    (hmhSelf : i ≠ pivot C hH → ∀ w sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = true →
        (s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl) = some (honMHVal i p' w sl))
    (hpvSelf : i ≠ pivot C hH → ∀ e r, edgeParty e r = i → ∀ w sl, sl.inBounds κ → ∀ b,
      honPairDirectVal i (edgeParty e (1 - r)) p' w sl = some b →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome = true →
        ((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) = some b)
    (hsac : i ≠ pivot C hH → ∀ w w₁ w₂ t, p'.sacProdCommitted (w, t) = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) →
      p'.sacProd (w, t) = ((p'.sacMask (w, t) && p'.share w₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ w (.sacAY t)) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ w (.sacYA t))
        else false)) :
    NonPivotBits κ C (pivot C hH) s' :=
  NonPivotBits.of_updParty hI hm hst (fun j _ _ hj => hmhO j hj) (fun e r _ _ hr => hhmO e r hr)
    (fun _ e r hr hz => hm.hmBits e r mpGMWPairZero false
      (hI.np.pairZeroVal e r (hr.symm ▸ hi) (hr ▸ hzc ▸ hz)))
    (fun _ => hmhSelf) (fun _ => hpvSelf)
    (fun _ hi0 u h1 h2 => by
      rw [hsh]
      refine (hI.np.inOwnerShare i hi hi0 u (hsc ▸ h1) (hwc ▸ h2)).trans (xorPeers_congr ?_)
      intro k hk
      simp only [dite_eq_left hk.symm]
      exact (hm.pairMulShare_eq_of_deliv hI.hm hk.symm
        (hI.occ.inOwnerDeliv i hi u (hsc ▸ h1) (hwc ▸ h2) k hk.symm)).symm)
    (fun _ hi0 u u₁ u₂ h1 h2 => by
      simpa only [hloc, hsh] using hI.np.locAndEq i hi hi0 u u₁ u₂ (hst' ▸ h1) (hwc ▸ h2))
    (fun _ hi0 u u₁ u₂ h1 h2 => by
      rw [hsh]
      refine (hI.np.andShare i hi hi0 u u₁ u₂ (hsc ▸ h1) (hwc ▸ h2)).trans
        (congrArg _ (xorPeers_congr fun k hk => ?_))
      obtain ⟨d1, d2⟩ := hI.occ.andDeliv i hi u u₁ u₂ (hsc ▸ h1) (hwc ▸ h2) k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI.hm hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI.hm hk.symm d2])
    (fun _ => hsac)

/-- `PivotStable` for a pivot update `s'.st = s.st.updParty (pivot C hH) p'` that only advances
`sacStarted`/`sacCoinCommitted` (with their values) and keeps the coins of all active slots. -/
private theorem sacPrep_pivotStable {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} (hsub : SubMono s s') {p' : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty (pivot C hH) p') (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hpD : s'.pivotSacD = s.pivotSacD) (hwc : p'.wireCmd = (s.st.party (pivot C hH)).wireCmd)
    (hst0 : p'.started = (s.st.party (pivot C hH)).started)
    (hsc : p'.shareCommitted = (s.st.party (pivot C hH)).shareCommitted)
    (hrd : p'.ready = (s.st.party (pivot C hH)).ready)
    (hsp : p'.sacProdCommitted = (s.st.party (pivot C hH)).sacProdCommitted)
    (hos : p'.openSent = (s.st.party (pivot C hH)).openSent)
    (hsm : p'.syncMaskCommitted = (s.st.party (pivot C hH)).syncMaskCommitted)
    (hdo : p'.sacDOpened = (s.st.party (pivot C hH)).sacDOpened)
    (hcv : p'.sacCoinVal = (s.st.party (pivot C hH)).sacCoinVal)
    (hco : p'.sacCoinOpened = (s.st.party (pivot C hH)).sacCoinOpened)
    (hss : ∀ u t, (s.st.party (pivot C hH)).sacStarted (u, t) = true → p'.sacStarted (u, t) = true)
    (hcc : ∀ u t, (s.st.party (pivot C hH)).sacCoinCommitted (u, t) = true →
      p'.sacCoinCommitted (u, t) = true)
    (hcb : ∀ u t, (s.st.party (pivot C hH)).sacCoinOpened (u, t) = true →
      p'.sacCoinBit (u, t) = (s.st.party (pivot C hH)).sacCoinBit (u, t))
    (hωP : ∀ w r, ω' (.openPad w r) = ω (.openPad w r))
    (hωS : ∀ v k w r, ω' (.syncMask v k w r) = ω (.syncMask v k w r))
    (hωM : ∀ u t, (s.st.party (pivot C hH)).sacStarted (u, t) = true → ∀ hu ht,
      ω' (.sacMask ⟨u, hu⟩ ⟨t, ht⟩) = ω (.sacMask ⟨u, hu⟩ ⟨t, ht⟩))
    (hωC : ∀ u t, (s.st.party (pivot C hH)).sacCoinCommitted (u, t) = true → ∀ hu ht,
      ω' (.sacCoin ⟨u, hu⟩ ⟨t, ht⟩) = ω (.sacCoin ⟨u, hu⟩ ⟨t, ht⟩)) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω' := by
  have hp : s'.st.party (pivot C hH) = p' := by rw [hst, updParty_self]
  exact
    { sub := hsub
      wiresMono := fun _ _ h => h
      inVal0Mono := fun _ _ _ => rfl
      inShiftEq := inShift_eq_of_updParty_wcMono hI hst fun _ hne _ _ _ => absurd rfl hne
      wc0Mono := fun _ _ h => by rwa [hp, hwc]
      started0Mono := fun _ h => by rwa [hp, hst0]
      sc0Mono := fun _ h => by rwa [hp, hsc]
      ready0Mono := fun _ h => by rwa [hp, hrd]
      ready0Jump := fun w h0 h1 => by
        rw [hp, hrd, h0] at h1
        cases h1
      sacProd0Mono := fun _ _ h => by rwa [hp, hsp]
      sacMaskEq := fun u t hs => by
        simp only [realSacMask0, hp, hdo]
        by_cases hd : (s.st.party (pivot C hH)).sacDOpened (u, t) = true
        · rw [ite_eq_left hd, ite_eq_left hd]
          obtain ⟨hst1, _, u₁, _, hwu⟩ := hI.pwf0.sacStartedWF u t hs
          have hr1 := hI.pwf0.startedDeps u _ hst1 hwu u₁ (by simp [AuthGMWWireOp.deps])
          simp only [hwc, hcv, hwu, hpD, realReadyShare0_eq_of_mono hI hsub (fun _ _ h => h) hr1]
        · rw [ite_eq_right hd, ite_eq_right hd]
          by_cases hb : u < c ∧ t < κ + 1
          · rw [dite_eq_left ⟨hss u t hs, hb⟩, dite_eq_left ⟨hs, hb⟩, hωM u t hs]
          · rw [dite_eq_right (fun h => hb h.2), dite_eq_right (fun h => hb h.2)]
      padEq := fun u h _ _ _ => by
        simp only [realPad0, hp, hos, hpO]
        by_cases ho : (s.st.party (pivot C hH)).openSent (u, h) = true
        · rw [ite_eq_left ho, ite_eq_left ho]
          have hr := hI.pwf0.openStartedWF u h (hI.pwf0.openSentWF u h ho).1
          rw [realReadyShare0_eq_of_mono hI hsub (fun _ _ h => h) hr]
        · rw [ite_eq_right ho, ite_eq_right ho]
          by_cases hu : u < c
          · simp [hu, hωP]
          · simp [hu]
      sacCoinEq := fun u t hc => by
        simp only [realSacCoin0, hp, hco]
        by_cases ho : (s.st.party (pivot C hH)).sacCoinOpened (u, t) = true
        · rw [ite_eq_left ho, ite_eq_left ho, hcb u t ho]
        · rw [ite_eq_right ho, ite_eq_right ho]
          by_cases hb : u < c ∧ t < κ + 1
          · rw [dite_eq_left ⟨hcc u t hc, hb⟩, dite_eq_left ⟨hc, hb⟩, hωC u t hc]
          · rw [dite_eq_right (fun h => hb h.2), dite_eq_right (fun h => hb h.2)]
      syncMaskMatch := fun sk _ hloc => by
        have hpub : s'.st.pub = s.st.pub := by
          rw [hst]
          rfl
        simp only [realSyncMask0, hp, hsm, hpub, hloc]
        by_cases hb : (s.st.party (pivot C hH)).syncMaskCommitted sk = true ∧
            sk.wire < c ∧ sk.round < κ + 1 ∧ sk.kind.toNat < κ + 4
        · rw [dite_eq_left hb, dite_eq_left hb]
          cases s.st.pub.syncChallenge sk <;> cases s.st.pub.syncResponse sk
          · simp [hωS]
          · simp [hωS]
          · simp [hωS]
          · rfl
        · rw [dite_eq_right hb, dite_eq_right hb] }

private theorem sacPivot_base_eqs {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    (hst : (s'.st.party (pivot C hH)).started = (s.st.party (pivot C hH)).started)
    (hsc : (s'.st.party (pivot C hH)).shareCommitted =
      (s.st.party (pivot C hH)).shareCommitted)
    (hrd : (s'.st.party (pivot C hH)).ready = (s.st.party (pivot C hH)).ready)
    (hsm : (s'.st.party (pivot C hH)).syncMaskCommitted =
      (s.st.party (pivot C hH)).syncMaskCommitted) :
    realShare0 κ c C (pivot C hH) s' sF ω' = realShare0 κ c C (pivot C hH) s sF ω ∧
    realLocAnd0 κ (pivot C hH) s' sF = realLocAnd0 κ (pivot C hH) s sF ∧
    (fun wk : ℕ × Fin n => realCross0 κ c C (pivot C hH) s' sF ω' wk.1 wk.2) =
      (fun wk => realCross0 κ c C (pivot C hH) s sF ω wk.1 wk.2) ∧
    realSyncMask0 κ c C (pivot C hH) s' sF ω' = realSyncMask0 κ c C (pivot C hH) s sF ω :=
  ⟨hS.share0_fun_eq hI hsc fun _ h => hrd ▸ hI.pwf0.not_ready_of_not_sc h,
   hS.locAnd0_fun_eq hI hst, hS.cross0_fun_eq hI hsc, hS.syncMask0_fun_eq hI hsm⟩

private theorem step_sac_noop (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (hi : i ∉ C)
    {q : AuthGMWNetQ n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω))
    (hideal : simSac κ (cap κ) C q s = pure s) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_noop hI (rep := .ack)
    (fun ω => by rw [hqR, ite_eq_right hi, hreal ω, PMF.pure_map])
    (by rw [hqS, ite_eq_right hi, hideal, simRun_map_pure])

private theorem step_sac_absorb {i : Fin n} (hi0 : i = pivot C hH) {q : AuthGMWNetQ n}
    {s' : AuthGMWSimState n} (key : CoinKey n κ (cap κ))
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      unifBool.eval.map fun a =>
        mkRealSnap κ (cap κ) C (pivot C hH) s' sF (Function.update ω key a))
    (hideal : simSac κ (cap κ) C q s = pure s')
    (hInv' : Inv κ (cap κ) C hH s' sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_absorb (rep := .ack) key
    (fun ω => by
      rw [hqR, ite_eq_right (hi0 ▸ pivot_notMem hH), hreal ω, PMF.map_comp]
      rfl)
    (by rw [hqS, ite_eq_right (hi0 ▸ pivot_notMem hH), hideal, simRun_map_pure])
    hInv' hbud

private theorem step_sac_unif {i : Fin n} (hi : i ∉ C) {q : AuthGMWNetQ n}
    {s' : Bool → AuthGMWSimState n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      unifBool.eval.map fun b => mkRealSnap κ (cap κ) C (pivot C hH) (s' b) sF ω)
    (hideal : simSac κ (cap κ) C q s = (ProbOracleComp.sample unifBool >>= fun b => pure (s' b)))
    (hInv' : ∀ b, Inv κ (cap κ) C hH (s' b) sF)
    (hbud : ∀ b, totalBudget κ (cap κ) C (pivot C hH) (s' b, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_unif (rep := fun _ => .ack)
    (fun ω => by
      rw [hqR, ite_eq_right hi, hreal ω, PMF.map_comp]
      rfl)
    (by rw [hqS, ite_eq_right hi, hideal, simRun_map_sample_pure])
    hInv' hbud

private theorem step_sac_and_guard (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (w t : ℕ)
    {q : AuthGMWNetQ n} (g : AuthGMWPartyState n → Bool)
    (bodyR : RealSnap n → ℕ → ℕ → PMF (RealSnap n))
    (bodyS : ℕ → ℕ → ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n))
    (hgF : ∀ {ω}, RealPartyFlags κ (cap κ) C (pivot C hH) s sF ω i →
      g (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i) = g (s.st.party i))
    (hst : i ∉ C → w < cap κ → t < κ + 1 → (s.st.party i).aborted = false →
      g (s.st.party i) = true → (s.st.party i).started w = true)
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hbodyR : ∀ r, realSacStep κ (cap κ) q r =
      if decide (w < cap κ) && decide (t < κ + 1) && !(r.st.party i).aborted && g (r.st.party i)
        then match (r.st.party i).wireCmd w with
          | some (.gate (.and w₁ w₂)) => bodyR r w₁ w₂
          | _ => PMF.pure r
        else PMF.pure r)
    (hbodyS : simSac κ (cap κ) C q s =
      if decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party i).aborted && g (s.st.party i)
        then match (s.st.party i).wireCmd w with
          | some (.gate (.and w₁ w₂)) => bodyS w₁ w₂
          | _ => pure s
        else pure s)
    (hpass : i ∉ C → w < cap κ → t < κ + 1 → (s.st.party i).started w = true →
      g (s.st.party i) = true → ∀ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) →
      (∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
        bodyR (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) w₁ w₂) →
      simSac κ (cap κ) C q s = bodyS w₁ w₂ →
      StepOK cap κ C hH (.inr (.inr (.outer q))) s sF) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF := by
  by_cases hi : i ∈ C
  · exact step_net_noop hI (rep := .ack) (fun _ => by rw [hqR, ite_eq_left hi])
      (by rw [hqS, ite_eq_left hi, simRun_pure])
  · have hge : ∀ ω, (decide (w < cap κ) && decide (t < κ + 1) &&
          !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).aborted &&
          g (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i)) =
        (decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party i).aborted &&
          g (s.st.party i)) := fun ω => by
      have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
      rw [hf.aborted, hgF hf]
    by_cases hg : (decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party i).aborted &&
        g (s.st.party i)) = true
    · have hg0 := hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg0
      obtain ⟨⟨⟨hw, ht⟩, hab⟩, hg'⟩ := hg0
      rw [decide_eq_true_eq] at hw ht
      have hst' := hst hi hw ht hab hg'
      by_cases hand : ∃ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))
      · obtain ⟨w₁, w₂, hwc⟩ := hand
        exact hpass hi hw ht hst' hg' w₁ w₂ hwc
          (fun ω => by
            dsimp only [mkRealSnap]
            rw [hbodyR, ite_eq_left ((hge ω).trans hg),
              hI.ideal.mkRealParty_wireCmd_of_started hi ω hst', hwc])
          (by rw [hbodyS, ite_eq_left hg, hwc])
      · refine step_sac_noop hI hi hqR hqS
          (fun ω => by
            dsimp only [mkRealSnap]
            rw [hbodyR, ite_eq_left ((hge ω).trans hg),
              hI.ideal.mkRealParty_wireCmd_of_started hi ω hst']
            split
            · exact absurd ⟨_, _, ‹_›⟩ hand
            · rfl)
          (by
            rw [hbodyS, ite_eq_left hg]
            split
            · exact absurd ⟨_, _, ‹_›⟩ hand
            · rfl)
    · exact step_sac_noop hI hi hqR hqS
        (fun ω => by
          dsimp only [mkRealSnap]
          rw [hbodyR, ite_eq_right (by rwa [hge ω])])
        (by rw [hbodyS, ite_eq_right hg])

/-! ### `sacStart` -/

private def sacStartEdge (κ w w₂ t : ℕ) (a : Bool) (role : Fin 2) (_ : Fin n)
    (h : HComMulState) : HComMulState :=
  let h1 := hmStep role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h
  let h2 := hmStep role (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)) h1
  hmStep role (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t)) h2

private theorem sacStartEdge_unfold {c : ℕ} (hI : Inv κ c C hH s sF)
    {i : Fin n} (hi : i ∉ C) {e : Fin (pairCount n)} {role : Fin 2}
    (hri : edgeParty e role = i) {w w₂ t : ℕ}
    (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool) :
    let hs := s.hm e
    let h1 := hs.setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a
    let m1 := mpGMWMulId κ w (.sacAY t)
    let m2 := mpGMWMulId κ w (.sacYA t)
    let h2 := h1.setMul m1 { h1.mulSlots m1 with
      req := Function.update (h1.mulSlots m1).req role (some (mpGMWSpecSacAY κ w w₂ t)) }
    sacStartEdge κ w w₂ t a role (edgeParty e (1 - role)) hs =
      h2.setMul m2 { h2.mulSlots m2 with
        req := Function.update (h2.mulSlots m2).req role (some (mpGMWSpecSacYA κ w w₂ t)) } := by
  have hltP : mpGMWPairSlot κ w (.sacMask t) < ((s.hm e).hcomAnd.hcom.bank role).cap := by
    rw [hI.hm.cap e role]
    exact mpGMWPairSlot_lt hw ht
  have hnP : ((s.hm e).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ w (.sacMask t)) = none := by
    apply Option.not_isSome_iff_eq_none.mp
    rw [hI.occ.pairOcc e role (hri.symm ▸ hi) w (.sacMask t) ht, hri]
    simp [honPairOcc, hnss]
  have hcap1 : ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap =
      1 + mpGMWPairStride κ * c := by
    rw [HComMulState.cap, HComMulState.setBankBit_bank_cap, ← HComMulState.cap, hI.hm.edgeCap e]
  have hn1 : ((s.hm e).mulSlots (mpGMWMulId κ w (.sacAY t))).req role = none := by
    rw [hI.occ.mulReq e role (hri.symm ▸ hi) w (.sacAY t) ht, hri]
    simp [honMulReq, hnss]
  have hn2 : ((s.hm e).mulSlots (mpGMWMulId κ w (.sacYA t))).req role = none := by
    rw [hI.occ.mulReq e role (hri.symm ▸ hi) w (.sacYA t) ht, hri]
    simp [honMulReq, hnss]
  have hne12 : mpGMWMulId κ w (.sacYA t) ≠ mpGMWMulId κ w (.sacAY t) :=
    mpGMWMulId_ne_of ht ht (.inr (by simp))
  have hlt1 : mpGMWMulId κ w (.sacAY t) <
      ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap := by
    rw [hcap1]
    exact mpGMWMulId_lt hw ht
  have hib1 : (mpGMWSpecSacAY κ w w₂ t).inBounds
      ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap = true := by
    rw [hcap1]
    exact mpGMWSpecSacAY_inBounds hw hw2 ht
  dsimp only [sacStartEdge]
  rw [hmCommit_step_eq a hltP hnP, hmReqMul_step_eq hlt1 hib1 hn1,
    hmReqMul_step_eq
      (by
        change _ < ((s.hm e).setBankBit _ _ _).cap
        rw [hcap1]
        exact mpGMWMulId_lt hw ht)
      (by
        change (mpGMWSpecSacYA κ w w₂ t).inBounds
          ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap = true
        rw [hcap1]
        exact mpGMWSpecSacYA_inBounds hw hw2 ht)
      (by simp [HComMulState.setMul, Function.update_of_ne hne12, HComMulState.setBankBit, hn2])]

/-- `applyPairPeers i (sacStartEdge ...)` preserves `outCommitted`, `opened`, and non-`i`
`req` entries. -/
private theorem sacStartEdge_mul {i : Fin n} (κ w w₂ t : ℕ) (a : Bool) (hm : PairMap n)
    (e : Fin (pairCount n)) (m : ℕ) :
    ((applyPairPeers i (sacStartEdge κ w w₂ t a) hm e).mulSlots m).outCommitted =
        ((hm e).mulSlots m).outCommitted ∧
      (∀ r, edgeParty e r ≠ i →
        ((applyPairPeers i (sacStartEdge κ w w₂ t a) hm e).mulSlots m).req r =
          ((hm e).mulSlots m).req r) ∧
      (∀ r, ((applyPairPeers i (sacStartEdge κ w w₂ t a) hm e).hcomAnd.hcom.bank r).opened =
        ((hm e).hcomAnd.hcom.bank r).opened) := by
  have hq : ∀ (h : HComMulState) role mId sp r, r ≠ role →
      ((hmStep role (.reqMul mId sp) h).mulSlots m).req r = (h.mulSlots m).req r :=
    fun h role mId _ r hr => by
      dsimp only [hmStep, HComMulState.stepInput]
      split_ifs
      · by_cases hm' : m = mId
        · simp [HComMulState.setMul, hm', hr]
        · simp [HComMulState.setMul, hm']
      · rfl
  rcases applyPairPeers_cases i (sacStartEdge κ w w₂ t a) hm e with
    ⟨role, hri, heq⟩ | ⟨_, heq⟩ <;> rw [heq]
  · refine ⟨?_, fun r hr => ?_, fun r => ?_⟩
    · dsimp only [sacStartEdge]
      rw [(hmReqMul_mulMeta _ _ _ _ m).2.1, (hmReqMul_mulMeta _ _ _ _ m).2.1, hmCommit_mulSlots]
    · dsimp only [sacStartEdge]
      rw [hq _ role _ _ r (fun h => hr (h ▸ hri)), hq _ role _ _ r (fun h => hr (h ▸ hri)),
        hmCommit_mulSlots]
    · simp [sacStartEdge, hmReqMul_hcomAnd, hmCommit_opened]
  · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

private theorem sacStart_bank_of_ne {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r ≠ i) :
    ((simSacStartBody κ i w w₂ t a s).hm e).hcomAnd.hcom.bank r =
      (s.hm e).hcomAnd.hcom.bank r := by
  change (applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm e).hcomAnd.hcom.bank r = _
  rcases applyPairPeers_cases i (sacStartEdge κ w w₂ t a) s.hm e with
    ⟨role, hri, heq⟩ | ⟨_, heq⟩
  · rw [heq, sacStartEdge_unfold hI hi hri hw hw2 ht hnss a]
    refine HComMulState.setBankBit_bank_of_ne _ (fun h => hr ?_) _ _
    subst h
    exact hri
  · rw [heq]

private theorem sacStart_self_bits {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r = i) :
    (((simSacStartBody κ i w w₂ t a s).hm e).hcomAnd.hcom.bank r).bits =
      Function.update ((s.hm e).hcomAnd.hcom.bank r).bits
        (mpGMWPairSlot κ w (.sacMask t)) (some a) := by
  change ((applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm e).hcomAnd.hcom.bank r).bits = _
  rw [applyPairPeers_of_edgeParty hr, sacStartEdge_unfold hI hi hr hw hw2 ht hnss a]
  simp [HComMulState.setMul, HComMulState.setBankBit]

private theorem sacStart_pairOther {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r = i) {u : ℕ}
    {sl : AuthGMWPairSlot} (hib : sl.inBounds κ) (hne : ¬ (u = w ∧ sl = .sacMask t)) :
    let s' := simSacStartBody κ i w w₂ t a s
    let p' : AuthGMWPartyState n := { s.st.party i with
      sacStarted := Function.update (s.st.party i).sacStarted (w, t) true
      sacMask := Function.update (s.st.party i).sacMask (w, t) a }
    ((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ u sl) =
        ((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ u sl) ∧
      honPairOcc κ i (edgeParty e (1 - r)) p' (s'.hm e) r u sl =
        honPairOcc κ i (edgeParty e (1 - r)) (s.st.party i) (s.hm e) r u sl ∧
      honPairDirectVal i (edgeParty e (1 - r)) p' u sl =
        honPairDirectVal i (edgeParty e (1 - r)) (s.st.party i) u sl := by
  intro s' p'
  rw [sacStart_self_bits hI hi hw hw2 ht hnss a hr,
    Function.update_of_ne (fun h => hne (mpGMWPairSlot_inj hib ht h))]
  refine ⟨rfl, ?_⟩
  cases sl with
  | sacMask t' =>
    simp [p', honPairOcc, honPairDirectVal, Function.update_of_ne fun h =>
      hne ⟨(Prod.mk.inj h).1, congrArg AuthGMWPairSlot.sacMask (Prod.mk.inj h).2⟩]
  | inShare | mulAB | mulBA | pad _ | sacMulAY _ | sacMulYA _ =>
    exact ⟨congrFun (sacStartEdge_mul κ w w₂ t a s.hm e _).1 r, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

private theorem sacStart_occ {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))) (a : Bool)
    (hm : SubMono s (simSacStartBody κ i w w₂ t a s))
    (hmS : ∀ u sl', sl'.inBounds κ → (((simSacStartBody κ i w w₂ t a s).mh.bank i).bits
      (mpGMWMultiSlot n κ u sl')).isSome = honMHOcc i { s.st.party i with
        sacStarted := Function.update (s.st.party i).sacStarted (w, t) true
        sacMask := Function.update (s.st.party i).sacMask (w, t) a } u sl') :
    HonestOcc κ C (pivot C hH) (simSacStartBody κ i w w₂ t a s) := by
  let p' := { s.st.party i with
    sacStarted := Function.update (s.st.party i).sacStarted (w, t) true
    sacMask := Function.update (s.st.party i).sacMask (w, t) a }
  refine sacPrep_occ_frame hI hi (s' := simSacStartBody κ i w w₂ t a s) (p' := p') hm rfl
    (fun j hj => by simp [simSacStartBody, mhCommit_bank_of_ne _ hj]) rfl rfl rfl rfl rfl hmS
    (fun _ _ hr => congrArg HComState.bits (sacStart_bank_of_ne hI hi hw hw2 ht hnss a hr))
    (fun e r hr => by
      change (((applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm e).hcomAnd.hcom.bank r).bits
        mpGMWPairZero).isSome = _
      rw [applyPairPeers_of_edgeParty hr, sacStartEdge_unfold hI hi hr hw hw2 ht hnss a]
      simp [p', HComMulState.setMul, HComMulState.setBankBit,
        hI.occ.pairZeroOcc e r (hr.symm ▸ hi), hr])
    (fun e r _ m => congrFun (sacStartEdge_mul κ w w₂ t a s.hm e m).1 r)
    (fun e r hr u sl hib => ?_)
    (fun e r hr m => (sacStartEdge_mul κ w w₂ t a s.hm e m).2.1 r hr)
    (fun e r hr u mid hib => ?_)
    (fun u t' h j hne => (hI.occ.sacProdDeliv i hi u t' h j hne).imp
      (hm.hmDeliv _ _ _) (hm.hmDeliv _ _ _))
    (fun e r _ _ => congrFun ((sacStartEdge_mul κ w w₂ t a s.hm e 0).2.2 r) _)
  · by_cases he : u = w ∧ sl = .sacMask t
    · rcases he with ⟨rfl, rfl⟩
      rw [sacStart_self_bits hI hi hw hw2 ht hnss a hr]
      simp [p', honPairOcc]
    · obtain ⟨hb, ho, _⟩ := sacStart_pairOther hI hi hw hw2 ht hnss a hr hib he
      rw [hb, hI.occ.pairOcc e r (hr.symm ▸ hi) u sl hib, hr, ho]
  · change (((applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm e).mulSlots _).req r) = _
    rw [applyPairPeers_of_edgeParty hr, sacStartEdge_unfold hI hi hr hw hw2 ht hnss a]
    dsimp only [HComMulState.setMul, HComMulState.setBankBit]
    by_cases h2 : u = w ∧ mid = .sacYA t
    · rcases h2 with ⟨rfl, rfl⟩
      simp [p', honMulReq, hwc]
    · rw [Function.update_of_ne (fun h => h2 (mpGMWMulId_inj hib ht h))]
      by_cases h1 : u = w ∧ mid = .sacAY t
      · rcases h1 with ⟨rfl, rfl⟩
        simp [p', honMulReq, hwc]
      · rw [Function.update_of_ne (fun h => h1 (mpGMWMulId_inj hib ht h)),
          hI.occ.mulReq e r (hr.symm ▸ hi) u mid hib, hr]
        cases mid with
        | sacAY t' =>
          simp [p', honMulReq, Function.update_of_ne fun h =>
            h1 ⟨(Prod.mk.inj h).1, congrArg AuthGMWMulId.sacAY (Prod.mk.inj h).2⟩]
        | sacYA t' =>
          simp [p', honMulReq, Function.update_of_ne fun h =>
            h2 ⟨(Prod.mk.inj h).1, congrArg AuthGMWMulId.sacYA (Prod.mk.inj h).2⟩]
        | _ => rfl

private theorem sacStart_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hst : (s.st.party i).started w = true) (hnss : (s.st.party i).sacStarted (w, t) = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))) (a : Bool) :
    let s' := simSacStartBody κ i w w₂ t a s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s'
  let p' := { s.st.party i with
    sacStarted := Function.update (s.st.party i).sacStarted (w, t) true
    sacMask := Function.update (s.st.party i).sacMask (w, t) a }
  have hp : PartyWF κ c i (s.st.party i) := hI.pwf i hi
  have hw2 := hp.startedLt w₂ (hp.shareComStarted w₂ (hp.readyShareCom w₂
    (hp.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps]))))
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => mhCommit_bits_mono _ _ _ _ h)
    (hmEdgeMono_applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm fun role _ hs =>
      ((HMEdgeMono.commit hs role _ a).trans (.reqMul _ role _ _)).trans (.reqMul _ role _ _))
  have hmS := mhCommit_self (a := a) (sl := .sacMask t) hI hi (p' := p') hw ht hnss
    (by simp [p', honMHOcc]) (by simp [p', honMHVal]) fun u sl' he => by
      cases sl' with
      | sacMask t' => simp [p', honMHOcc, honMHVal, Function.update_of_ne fun h =>
          he ⟨(Prod.mk.inj h).1, congrArg AuthGMWMultiSlot.sacMask (Prod.mk.inj h).2⟩]
      | _ => exact ⟨rfl, rfl⟩
  have hssM : ∀ u t', (s.st.party i).sacStarted (u, t') = true → p'.sacStarted (u, t') = true :=
    fun u t' h => if he : (u, t') = (w, t) then by simp [p', he]
      else by simp [p', Function.update_of_ne he, h]
  have hnp := sacPrep_np_frame hI hi (s' := s') (p' := p') hsub rfl
    (fun j hj => by simp [s', simSacStartBody, mhCommit_bank_of_ne _ hj])
    (fun _ _ hr => congrArg HComState.bits (sacStart_bank_of_ne hI hi hw hw2 ht hnss a hr))
    rfl rfl rfl rfl rfl rfl hmS.2
    (fun hi0 e r hr u sl hib b hdv hso => by
      by_cases he : u = w ∧ sl = .sacMask t
      · rcases he with ⟨rfl, rfl⟩
        rw [sacStart_self_bits hI hi hw hw2 ht hnss a hr] at hso ⊢
        simpa [p', honPairDirectVal] using hdv
      · obtain ⟨hb, _, hv⟩ := sacStart_pairOther hI hi hw hw2 ht hnss a hr hib he
        rw [hb] at hso ⊢
        exact hI.np.pairVal e r (hr.symm ▸ hi) (hr.symm ▸ hi0) u sl hib b (hr ▸ hv ▸ hdv) hso)
    (fun hi0 u u₁ u₂ t' hsp hw' => by
      simp only [p', Function.update_of_ne (show (u, t') ≠ (w, t) from fun h =>
        Bool.noConfusion (hnss.symm.trans (h ▸ hp.sacProdWF u t' hsp)))]
      exact (hI.np.sacProdEq i hi hi0 u u₁ u₂ t' hsp hw').trans (congrArg _ (xorPeers_congr
        fun k hk => by
          obtain ⟨d1, d2⟩ := hI.occ.sacProdDeliv i hi u t' hsp k hk.symm
          simp only [dite_eq_left hk.symm, hsub.pairMulShare_eq_of_deliv hI.hm hk.symm d1,
            hsub.pairMulShare_eq_of_deliv hI.hm hk.symm d2])))
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_updParty hI hsub (i := i) (p' := p') rfl
    (fun k _ _ _ h => (mhCommit_opened s.mh i (mpGMWMultiSlot n κ w (.sacMask t)) a k).symm ▸ h)
    (fun e r _ _ _ h => ((sacStartEdge_mul κ w w₂ t a s.hm e 0).2.2 r).symm ▸ h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ h => h) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) rfl rfl
  refine ⟨hsub, ⟨hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl, hI.mh.commit i _ a,
    hI.hm.applyPairPeers i (sacStartEdge κ w w₂ t a) fun _ role _ he =>
      ((he.commit role _ a).reqMul role _ _).reqMul role _ _,
    pwf_updParty hI.pwf fun _ => { hp with
      sacStartedWF := fun u t' h => by
        by_cases he : (u, t') = (w, t)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact ⟨hst, ht, w₁, w₂, hwc⟩
        · exact hp.sacStartedWF u t' (by simpa [p', Function.update_of_ne he] using h)
      sacProdWF := fun u t' h => hssM u t' (hp.sacProdWF u t' h)
      syncMaskWF := fun sk h => ⟨(hp.syncMaskWF sk h).1, (hp.syncMaskWF sk h).2.1,
        syncSlotReady_mono (p := s.st.party i) (p' := p') (fun _ q => q) (fun _ q => q) hssM
          (fun _ _ q => q) (hp.syncMaskWF sk h).2.2⟩ },
    sacStart_occ hI hi hw hw2 ht hnss hwc a hsub hmS.1, hnp, hss⟩, hbud⟩

private theorem sacStart_snap_sub {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n}
    {w w₂ t : ℕ} (ht : t < κ + 1) {aSim aReal : Bool} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s (simSacStartBody κ i w w₂ t aSim s) sF sF ω ω')
    (h0 : i = pivot C hH →
      realSacMask0 κ c (pivot C hH) (simSacStartBody κ i w w₂ t aSim s) sF ω' w t = aReal)
    (hne : i ≠ pivot C hH → aSim = aReal) :
    let s' := simSacStartBody κ i w w₂ t aSim s
    mkRealMH κ c C (pivot C hH) s' sF ω' =
        mhCommit (mkRealMH κ c C (pivot C hH) s sF ω) i
          (mpGMWMultiSlot n κ w (.sacMask t)) aReal ∧
      mkRealHMEdge κ c C (pivot C hH) s' sF ω' =
        applyPairPeers i (sacStartEdge κ w w₂ t aReal)
          (mkRealHMEdge κ c C (pivot C hH) s sF ω) := by
  refine ⟨?_, ?_⟩
  · exact mkRealMH_commit hI hS rfl
      (fun h => by simp [realMHBit0, decodeMultiSlot_encode (sl := .sacMask t) ht, h0 h]) hne
  · refine hS.mkRealHM_applyPairPeers hI (gS := sacStartEdge κ w w₂ t aSim) rfl fun e role hri => ?_
    have he0 := (hmSound_iff_edge.mp hI.hm) e
    have he1 := he0.commit role (mpGMWPairSlot κ w (.sacMask t)) aSim
    have he2 := he1.reqMul role (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)
    dsimp only [sacStartEdge]
    rw [liftEdge_reqMul _ _ _ _ _ _ _ e _ role _ _ (fun _ _ _ => he2.shares_none_of_req_none),
      liftEdge_reqMul _ _ _ _ _ _ _ e _ role _ _ (fun _ _ _ => he1.shares_none_of_req_none),
      liftEdge_commit _ _ _ _ _ _ _ e _ role (mpGMWPairSlot κ w (.sacMask t)) aSim aReal
        (fun h _ _ => by
          rw [realPairBit0, decodePairSlot_encode (sl := .sacMask t) ht]
          exact h0 (hri.symm.trans h))
        (fun h _ _ => by
          split_ifs
          · simpa [realPeerPairBit_of_ne _ _ _ _ _ _ _ w (sl := .sacMask t) ht (by simp) (by simp)
              aSim] using hne (hri ▸ h)
          · exact hne (hri ▸ h)),
      hS.liftEdge_base hI e]

private theorem sacStart_pivot_party {c : ℕ} (hI : Inv κ c C hH s sF)
    {w w₂ t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hnss : (s.st.party (pivot C hH)).sacStarted (w, t) = false)
    (ω : Coins n κ c) (a : Bool)
    (hS : PivotStable κ c C (pivot C hH) s (simSacStartBody κ (pivot C hH) w w₂ t false s) sF sF ω
      (Function.update ω (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) a)) :
    let s' := simSacStartBody κ (pivot C hH) w w₂ t false s
    let ω' := Function.update ω (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) a
    mkRealParty κ c C (pivot C hH) s' sF ω' (pivot C hH) =
      { mkRealParty κ c C (pivot C hH) s sF ω (pivot C hH) with
        sacStarted :=
          Function.update (mkRealParty κ c C (pivot C hH) s sF ω (pivot C hH)).sacStarted
            (w, t) true
        sacMask :=
          Function.update (mkRealParty κ c C (pivot C hH) s sF ω (pivot C hH)).sacMask
            (w, t) a } := by
  dsimp only
  have hp0 : (simSacStartBody κ (pivot C hH) w w₂ t false s).st.party (pivot C hH) =
      { s.st.party (pivot C hH) with
        sacStarted := Function.update (s.st.party (pivot C hH)).sacStarted (w, t) true
        sacMask := Function.update (s.st.party (pivot C hH)).sacMask (w, t) false } :=
    updParty_self _ _ _
  obtain ⟨e1, e2, e3, e4⟩ := sacPivot_base_eqs hI hS (by simp [hp0]) (by simp [hp0]) (by simp [hp0])
    (by simp [hp0])
  have hmk : (fun wt : ℕ × ℕ => realSacMask0 κ c (pivot C hH)
        (simSacStartBody κ (pivot C hH) w w₂ t false s) sF
        (Function.update ω (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) a) wt.1 wt.2) =
      Function.update (fun wt => realSacMask0 κ c (pivot C hH) s sF ω wt.1 wt.2) (w, t) a :=
    Function.eq_update_iff.mpr ⟨by
      simp [realSacMask0, hp0, hI.pwf0.not_sacDOpen_of_not_ss hnss, hw, ht], fun ⟨u, t'⟩ he => by
        cases h : (s.st.party (pivot C hH)).sacStarted (u, t')
        · simp [realSacMask0, hp0, Function.update_of_ne he, h, hI.pwf0.not_sacDOpen_of_not_ss h]
        · exact hS.sacMaskEq u t' h⟩
  dsimp only [mkRealParty]
  simp only [pivot_notMem hH, ↓reduceIte, hp0, e1, e2, e3, e4, hmk,
    hS.sacProd0_fun_eq hI (by simp [hp0]),
    hS.sacCoin0_fun_eq hI (by simp [hp0])
      (fun _ _ h => by simpa [hp0] using hI.pwf0.not_sacCoinOpen_of_not_cc h)]

/-- Discharge `StepOK` for `.outer (.sacStart i w t)`. -/
theorem step_sacStart (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacStart i w t)))) s sF := by
  refine step_sac_and_guard hI w t (fun p => p.started w && !p.sacStarted (w, t))
    (fun r _ w₂ => unifBool.eval.map fun a => realSacStartBody κ i w w₂ t a r)
    (fun _ w₂ => if isPivot C i then pure (simSacStartBody κ i w w₂ t false s)
      else do
        let a ← ProbOracleComp.sample unifBool
        pure (simSacStartBody κ i w w₂ t a s))
    (fun hf => by rw [hf.started, hf.sacStarted])
    (fun _ _ _ _ h => (Bool.and_eq_true_iff.mp h).1)
    (fun _ => rfl) rfl
    (fun _ => by
      simp only [realSacStep, Bool.and_assoc]
      rfl)
    (by
      simp only [simSac, Bool.and_assoc]
      rfl)
    fun hi hw ht hst hg w₁ w₂ hwc hrealEq hidealEq => ?_
  have hnss : (s.st.party i).sacStarted (w, t) = false := by
    simpa [Bool.and_eq_true, Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hg).2
  have hinv := fun a => sacStart_inv hI hi hw ht hst hnss hwc a
  by_cases hi0 : i = pivot C hH
  · subst hi0
    obtain ⟨hsub, hInv', hbud⟩ := hinv false
    refine step_sac_absorb rfl (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) (fun _ => rfl) rfl (fun ω => ?_)
      (by simp only [hidealEq, isPivot_pivot hH, ite_true]) hInv' hbud
    rw [hrealEq ω]
    refine congrArg (PMF.map · unifBool.eval) (funext fun a => ?_)
    have hS := sacPrep_pivotStable hI hsub (ω := ω)
      (ω' := Function.update ω (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) a) rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun u t' h => by by_cases he : (u, t') = (w, t) <;> simp [he, h])
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
      (fun u t' hss _ _ => Function.update_of_ne (fun hk => by
        cases hk
        exact Bool.noConfusion (hnss.symm.trans hss)) _ _)
      (fun _ _ _ _ _ => by simp)
    have hval : realSacMask0 κ (cap κ) (pivot C hH)
        (simSacStartBody κ (pivot C hH) w w₂ t false s) sF
        (Function.update ω (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) a) w t = a := by
      simp [realSacMask0, simSacStartBody, updParty_self,
        hI.pwf0.not_sacDOpen_of_not_ss hnss, hw, ht]
    obtain ⟨hmh, hhm⟩ := sacStart_snap_sub hI ht hS (fun _ => hval) (fun h => absurd rfl h)
    exact RealSnap.ext (mkRealSt_updParty_pivot rfl
      (sacStart_pivot_party hI hw ht hnss ω a hS)).symm hmh.symm hhm.symm
  · refine step_sac_unif hi (fun _ => rfl) rfl (fun ω => ?_)
      (by simp only [hidealEq, ite_eq_right (mt (isPivot_eq_true_iff hH i).mp hi0)])
      (fun a => (hinv a).2.1) (fun a => (hinv a).2.2)
    rw [hrealEq ω]
    refine congrArg (PMF.map · unifBool.eval) (funext fun a => ?_)
    have hsub := (hinv a).1
    have hS := PivotStable.of_updParty_no_reveal hI hsub rfl rfl rfl
      (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ => rfl)
      (fun _ u t' h => by by_cases he : (u, t') = (w, t) <;> simp [he, h])
      (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ h => h) ω
    obtain ⟨hmh, hhm⟩ := sacStart_snap_sub hI ht hS (fun h => absurd h hi0) (fun _ => rfl)
    exact RealSnap.ext (hS.mkRealSt_updParty_other hI hi hi0 rfl
      (by simp [mkRealSnap, mkRealParty, hi, hi0])).symm hmh.symm hhm.symm

/-! ### `sacFinishProd` -/

private def sacFinishBody (κ : ℕ) (i : Fin n) (w t : ℕ) (cProd : Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  { s with
    st := s.st.updParty i { p with
      sacProdCommitted := Function.update p.sacProdCommitted (w, t) true
      sacProd := Function.update p.sacProd (w, t) cProd }
    mh := mhCommit s.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cProd }

private theorem collectPeerMulPairXor_peer {hm : PairMap n} {i : Fin n} {m1 m2 : ℕ} {cx : Bool}
    (hcx : collectPeerMulPairXor hm i m1 m2 = some cx) (j : Fin n) (hne : i ≠ j) :
    ((hm (findPair i j hne)).mulSlots m1).delivered (pairRoleOf i j) = true ∧
    ((hm (findPair i j hne)).mulSlots m2).delivered (pairRoleOf i j) = true ∧
    authGMWExtractMulShare (pairReply hm i j hne (.queryMul m1)) =
      some (pairMulShare hm i j hne m1) ∧
    authGMWExtractMulShare (pairReply hm i j hne (.queryMul m2)) =
      some (pairMulShare hm i j hne m2) := by
  have hj := ((foldOptXorPeers_eq_some_iff i _ cx).mp hcx).1 j hne
  cases h1 : authGMWExtractMulShare (pairReply hm i j hne (.queryMul m1)) <;>
    cases h2 : authGMWExtractMulShare (pairReply hm i j hne (.queryMul m2)) <;>
    simp [h1, h2] at hj
  obtain ⟨_, d1, uv1, huv1, r1⟩ := (extractMulShare_eq_some_iff hne).mp h1
  obtain ⟨_, d2, uv2, huv2, r2⟩ := (extractMulShare_eq_some_iff hne).mp h2
  exact ⟨d1, d2, by rw [pairMulShare_eq_of_shares hne huv1, r1],
    by rw [pairMulShare_eq_of_shares hne huv2, r2]⟩

private theorem sacCom_syncSac {c : ℕ} (hI : Inv κ c C hH s sF)
    {s' : AuthGMWSimState n} {i : Fin n} {spc sp : ℕ × ℕ → Bool}
    {scc scb : ℕ × ℕ → Bool} {w : ℕ} {sl : AuthGMWMultiSlot n} {a : Bool}
    (hst : s'.st = s.st.updParty i { s.st.party i with
      sacProdCommitted := spc, sacProd := sp, sacCoinCommitted := scc, sacCoinBit := scb })
    (hmh : s'.mh = mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a)
    (hhm : s'.hm = s.hm) (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV)
    (hcb : i = pivot C hH → ∀ u t', (s.st.party i).sacCoinOpened (u, t') = true →
      scb (u, t') = (s.st.party i).sacCoinBit (u, t'))
    (hscc : ∀ j ∉ C, ∀ u t', (s'.st.party j).sacCoinCommitted (u, t') = true →
      ∀ k ∈ C, ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u .share)).isSome = true ∧
        ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t'))).isSome = true ∧
        ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacProd t'))).isSome = true ∧
        ∀ hne : k ≠ j, ∃ b, (s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t')) = some b ∧
          pairBit s'.hm k j hne (mpGMWPairSlot κ u (.sacMask t')) = some b)
    (hm : SubMono s s') :
    SyncSacWF κ c C (pivot C hH) s' ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let h₀ := pivot C hH
  let p' : AuthGMWPartyState n := { s.st.party i with
    sacProdCommitted := spc, sacProd := sp, sacCoinCommitted := scc, sacCoinBit := scb }
  have hpub : s'.st.pub = s.st.pub := hst ▸ rfl
  have hpj : ∀ {α : Type} (f : AuthGMWPartyState n → α), f p' = f (s.st.party i) →
      f (s'.st.party h₀) = f (s.st.party h₀) := fun f hf => hst ▸ updParty_proj s.st i p' f hf h₀
  have hco := fun u t' => hpj (fun q => q.sacCoinOpened (u, t')) rfl
  have hcb0 : ∀ u t', (s.st.party h₀).sacCoinOpened (u, t') = true →
      (s'.st.party h₀).sacCoinBit (u, t') = (s.st.party h₀).sacCoinBit (u, t') := fun u t' ho =>
    if h0 : i = h₀ then by
      subst h0
      simpa [hst, updParty_self] using hcb rfl u t' ho
    else by rw [hst, updParty_of_ne _ (Ne.symm h0)]
  obtain ⟨hnbSync, hbSync⟩ := syncBudget_le_of_mono hI hm fun sk _ _ =>
    congrArg (fun p => p.syncChallenge sk) hpub
  obtain ⟨hnbSac, hbSac⟩ := sacBudget_le_of_mono hI hm
    (fun u op h => hpj (fun q => q.wireCmd u) rfl ▸ h) hco hcb0
  refine ⟨{
    syncChalCom := fun sk hsd hv hcs => by
      obtain ⟨hval, hne, h1, h2, h3, h4⟩ := hI.ss.syncChalCom sk hsd hv (hpub ▸ hcs)
      exact ⟨hval, hne, hm.mh_isSome h1, hm.mh_isSome h2, hhm ▸ h3, hhm ▸ h4⟩
    syncVerInv := fun sk hsd hv hvv => by
      rw [hst, updParty_proj s.st i p' AuthGMWPartyState.syncVerified rfl sk.verifier] at hvv
      obtain ⟨hval, ch, z, hc, hz, hne, hmO, hpO⟩ := hI.ss.syncVerInv sk hsd hv hvv
      exact ⟨hval, ch, z, hpub ▸ hc, hpub ▸ hz, hne,
        by rwa [hmh, mhCommit_opened], by rwa [hhm]⟩
    readySync := fun u hr j hj h hh hne => by
      obtain ⟨b, h1, h2⟩ := hI.ss.readySync u (hpj (fun q => q.ready u) rfl ▸ hr) j hj h hh hne
      exact ⟨b, hm.mhBits _ _ _ h1, hm.hmBits _ _ _ _ h2⟩
    sacCoinComInv := hscc
    sacCoinOpenInv := fun u t' ho k hk =>
      hm.mh_isSome (hI.ss.sacCoinOpenInv u t' (hco u t' ▸ ho) k hk)
    sacDOpenInv := fun u t' hd => by
      have ho0 := hI.pwf0.sacDOpenWF u t' (hpj (fun q => q.sacDOpened (u, t')) rfl ▸ hd)
      rw [hpj (fun q => q.sacCoinVal (u, t')) rfl,
        hm.sacCoinSum_eq (hI.sacRoundLocked_of_opened ho0).1 (hcb0 u t' ho0)]
      exact hI.ss.sacDOpenInv u t' (hpj (fun q => q.sacDOpened (u, t')) rfl ▸ hd)
    sacVOpenInv := fun u t' u₁ u₂ hv hwu => by
      have hv0 := hpj (fun q => q.sacVOpened (u, t')) rfl ▸ hv
      have hw0 := hpj (fun q => q.wireCmd u) rfl ▸ hwu
      obtain ⟨hde, hve⟩ := hI.ss.sacVOpenInv u t' u₁ u₂ hv0 hw0
      obtain ⟨hD, hV⟩ := hm.sacDV_eq hI (hI.pwf0.sacDOpenWF u t' (hI.pwf0.sacVOpenWF u t' hv0))
        hw0 ((s.st.party h₀).sacCoinVal (u, t')) ((s.st.party h₀).sacDVal (u, t'))
      rw [hpj (fun q => q.sacDVal (u, t')) rfl, hpj (fun q => q.sacCoinVal (u, t')) rfl,
        hpD, hpV, hV, hve, hde]
      exact ⟨congrArg _ (xorPeers_congr hD).symm, rfl⟩
    sacVerInv := fun u t' u₁ u₂ hvv hwu => by
      have hv0 := hpj (fun q => q.sacVerified (u, t')) rfl ▸ hvv
      have ho0 := hI.pwf0.sacDOpenWF u t' (hI.pwf0.sacVOpenWF u t' (hI.pwf0.sacVerWF u t' hv0))
      have hw0 := hpj (fun q => q.wireCmd u) rfl ▸ hwu
      have hl := (hI.sacRoundLocked_of_opened ho0).1
      rw [hm.sacDeltaC_eq hl hw0, hm.sacDeltaZ_eq hl.1 hw0, hm.sacCoinSum_eq hl (hcb0 u t' ho0)]
      exact hI.ss.sacVerInv u t' u₁ u₂ hv0 hw0
    noBadSync := hnbSync
    noBadSac := hnbSac }, add_le_add hbSync hbSac⟩

/-- `Inv` preservation for honest `i` committing `a` to its fresh `fMultiHCom` slot `sl` at wire
`w`, changing only its `sacProd`/`sacCoin` commitment fields (pairwise state untouched). -/
private theorem sacCom_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {s' : AuthGMWSimState n} {p' : AuthGMWPartyState n} {w : ℕ} {sl : AuthGMWMultiSlot n}
    {a : Bool} (hp' : p' = { s.st.party i with
      sacProdCommitted := p'.sacProdCommitted, sacProd := p'.sacProd,
      sacCoinCommitted := p'.sacCoinCommitted, sacCoinBit := p'.sacCoinBit })
    (hst : s'.st = s.st.updParty i p') (hmh : s'.mh = mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a)
    (hhm : s'.hm = s.hm) (hpO : s'.pivotOpenD = s.pivotOpenD) (hw : w < c) (hsl : sl.inBounds κ)
    (hfresh : honMHOcc i (s.st.party i) w sl = false) (hocc : honMHOcc i p' w sl = true)
    (hval : honMHVal i p' w sl = a)
    (hother : ∀ u sl', ¬ (u = w ∧ sl' = sl) →
      honMHOcc i p' u sl' = honMHOcc i (s.st.party i) u sl' ∧
        honMHVal i p' u sl' = honMHVal i (s.st.party i) u sl')
    (hpwf : PartyWF κ c i p')
    (hsacD : ∀ u t, p'.sacProdCommitted (u, t) = true → ∀ j (hne : i ≠ j),
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ u (.sacAY t))).delivered
          (pairRoleOf i j) = true ∧
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ u (.sacYA t))).delivered
          (pairRoleOf i j) = true)
    (hsac : i ≠ pivot C hH → ∀ u u₁ u₂ t, p'.sacProdCommitted (u, t) = true →
      p'.wireCmd u = some (.gate (.and u₁ u₂)) →
      p'.sacProd (u, t) = ((p'.sacMask (u, t) && p'.share u₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ u (.sacAY t)) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ u (.sacYA t))
        else false))
    (hss : SubMono s s' → SyncSacWF κ c C (pivot C hH) s' ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF)) :
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  obtain ⟨spc, sp, scc, scb, rfl⟩ : ∃ spc sp scc scb, p' = { s.st.party i with
      sacProdCommitted := spc, sacProd := sp, sacCoinCommitted := scc, sacCoinBit := scb } :=
    ⟨_, _, _, _, hp'⟩
  have hsub : SubMono s s' := ⟨fun _ _ _ h => hmh ▸ mhCommit_bits_mono _ _ _ _ h,
    fun _ _ _ _ h => by rwa [hhm], fun _ _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm],
    fun _ _ _ h => by rwa [hhm]⟩
  have hmhO : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits := fun j hj => by
    rw [hmh, mhCommit_bank_of_ne _ hj]
  obtain ⟨hmS, hmV⟩ := mhCommit_self (a := a) hI hi hw hsl hfresh hocc hval hother
  refine ⟨hsub, ⟨hI.ideal.of_updParty_same hst rfl rfl rfl rfl rfl rfl, hmh ▸ hI.mh.commit i _ a,
    hhm ▸ hI.hm, hst ▸ pwf_updParty hI.pwf (fun _ => hpwf), ?_, ?_, (hss hsub).1⟩, (hss hsub).2⟩
  · refine sacPrep_occ_frame hI hi hsub hst hmhO hpO rfl rfl rfl rfl (hmh ▸ hmS)
      (fun _ _ _ => by rw [hhm])
      (fun e r hr => by rw [hhm, hI.occ.pairZeroOcc e r (hr.symm ▸ hi), hr])
      (fun _ _ _ _ => by rw [hhm]) (fun e r hr u sl hib => by
        rw [hhm, hI.occ.pairOcc e r (hr.symm ▸ hi) u sl hib, hr]
        cases sl <;> rfl)
      (fun _ _ _ _ => by rw [hhm]) (fun e r hr u mid hib => by
        rw [hhm, hI.occ.mulReq e r (hr.symm ▸ hi) u mid hib, hr]
        cases mid <;> rfl)
      hsacD fun _ _ _ _ => by rw [hhm]
  · refine sacPrep_np_frame hI hi hsub hst hmhO (fun _ _ _ => by rw [hhm]) rfl rfl rfl rfl rfl rfl
      (hmh ▸ hmV) (fun hi0 e r hr u sl hib b hdv hso => by
        rw [hhm] at hso ⊢
        refine hI.np.pairVal e r (hr.symm ▸ hi) (hr.symm ▸ hi0) u sl hib b ?_ hso
        rw [hr]
        cases sl <;> exact hdv) hsac

private theorem sacFinish_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} {cx : Bool} (hw : w < c) (ht : t < κ + 1)
    (hss : (s.st.party i).sacStarted (w, t) = true)
    (hnsp : (s.st.party i).sacProdCommitted (w, t) = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hcx : collectPeerMulPairXor s.hm i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) = some cx) :
    let cProd := ((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^ cx
    let s' := sacFinishBody κ i w t cProd s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro cProd s'
  let p := s.st.party i
  let p' := { p with
    sacProdCommitted := Function.update p.sacProdCommitted (w, t) true
    sacProd := Function.update p.sacProd (w, t) cProd }
  obtain ⟨_, hcxEq⟩ := (foldOptXorPeers_eq_some_iff i _ cx).mp hcx
  have hp : PartyWF κ c i p := hI.pwf i hi
  refine sacCom_inv hI hi (s' := s') (p' := p') rfl rfl rfl rfl rfl hw ht hnsp
    (by simp [p', honMHOcc]) (by simp [p', honMHVal])
    (fun u sl' he => by
      cases sl' with
      | sacProd t' =>
        simp [p', p, honMHOcc, honMHVal, Function.update_of_ne fun h =>
          he ⟨(Prod.mk.inj h).1, congrArg AuthGMWMultiSlot.sacProd (Prod.mk.inj h).2⟩]
      | _ => exact ⟨rfl, rfl⟩)
    { hp with
      sacProdWF := fun u t' h => by
        by_cases he : (u, t') = (w, t)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact hss
        · exact hp.sacProdWF u t' (by simpa [p', Function.update_of_ne he] using h)
      sacCoinComWF := fun u t' h =>
        let ⟨a, b⟩ := hp.sacCoinComWF u t' h
        ⟨a, by by_cases he : (u, t') = (w, t) <;> simp [p', he, b]⟩
      syncMaskWF := fun sk h => ⟨(hp.syncMaskWF sk h).1, (hp.syncMaskWF sk h).2.1,
        syncSlotReady_mono (p := p) (p' := p') (fun _ q => q) (fun _ q => q) (fun _ _ q => q)
          (fun _ _ q => q) (hp.syncMaskWF sk h).2.2⟩ }
    (fun u t' h j hne => ?_) (fun hi0 u u₁ u₂ t' hsp hw' => ?_)
    (fun hsub => sacCom_syncSac hI (s' := s') rfl rfl rfl rfl rfl (fun _ _ _ _ => rfl)
      (fun j hj u t' hc k hk => by
        have hc0 : (s.st.party j).sacCoinCommitted (u, t') = true := by
          dsimp only [s', sacFinishBody] at hc
          rwa [updParty_proj s.st i p' (fun q => q.sacCoinCommitted (u, t')) rfl j] at hc
        obtain ⟨h1, h2, h3, h4⟩ := hI.ss.sacCoinComInv j hj u t' hc0 k hk
        exact ⟨hsub.mh_isSome h1, hsub.mh_isSome h2, hsub.mh_isSome h3, fun hne =>
          (h4 hne).imp fun _ ⟨a1, a2⟩ => ⟨hsub.mhBits _ _ _ a1, hsub.hmBits _ _ _ _ a2⟩⟩)
      hsub)
  · by_cases he : (u, t') = (w, t)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      exact ⟨(collectPeerMulPairXor_peer hcx j hne).1, (collectPeerMulPairXor_peer hcx j hne).2.1⟩
    · exact hI.occ.sacProdDeliv i hi u t' (by simpa [p', Function.update_of_ne he] using h) j hne
  · by_cases he : (u, t') = (w, t)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      obtain ⟨_, rfl⟩ := AuthGMWGateOp.and.inj (AuthGMWWireOp.gate.inj (Option.some.inj
        (hw'.symm.trans hwc)))
      simp only [p', p, Function.update_self, cProd, hcxEq]
      exact congrArg ((s.st.party i).sacMask (u, t') && (s.st.party i).share u₂ ^^ ·) <|
        xorPeers_congr fun k hk => by
          obtain ⟨_, _, h1, h2⟩ := collectPeerMulPairXor_peer hcx k hk.symm
          simp only [dite_eq_left hk.symm, h1, h2, Option.getD_some, show s'.hm = s.hm from rfl]
    · simp only [p', Function.update_of_ne he, show s'.hm = s.hm from rfl] at hsp ⊢
      exact hI.np.sacProdEq i hi hi0 u u₁ u₂ t' hsp hw'

/-- The per-peer `collectPeerMulPairXor` summand is defined iff both multiplication shares are. -/
private theorem isSome_xorMatch_congr {a a' b b' : Option Bool} (ha : a.isSome = a'.isSome)
    (hb : b.isSome = b'.isSome) :
    (match a, b with | some u1, some u2 => some (u1 ^^ u2) | _, _ => none).isSome =
      (match a', b' with | some u1, some u2 => some (u1 ^^ u2) | _, _ => none).isSome := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

private theorem collectPeerMulPairXor_mkReal_of_some {c : ℕ} (h₀ i : Fin n)
    (ω : Coins n κ c) (m1 m2 : ℕ) {cx : Bool}
    (hcx : collectPeerMulPairXor s.hm i m1 m2 = some cx) :
    collectPeerMulPairXor (mkRealHMEdge κ c C h₀ s sF ω) i m1 m2 =
      some (xorPeers i fun j => if h : i ≠ j then
        pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) i j h m1 ^^
          pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) i j h m2 else false) := by
  refine (foldOptXorPeers_eq_some_iff i _ _).mpr ⟨fun j h => ?_, ?_⟩
  · obtain ⟨_, _, h1, h2⟩ := collectPeerMulPairXor_peer hcx j h
    simp [extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω h h1,
      extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω h h2]
  · refine xorPeers_congr fun j hj => ?_
    obtain ⟨_, _, h1, h2⟩ := collectPeerMulPairXor_peer hcx j hj.symm
    simp [dite_eq_left hj.symm, extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω hj.symm h1,
      extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω hj.symm h2]

private theorem sacFinish_snap {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} {cx : Bool} (ht : t < κ + 1)
    (hss : (s.st.party i).sacStarted (w, t) = true)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hcx : collectPeerMulPairXor s.hm i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) = some cx)
    (hsub : SubMono s (sacFinishBody κ i w t
      (((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^ cx) s))
    (ω : Coins n κ c) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    let cSim := ((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^ cx
    let cxR := xorPeers i fun j => if h : i ≠ j then
      pairMulShare r.hm i j h (mpGMWMulId κ w (.sacAY t)) ^^
        pairMulShare r.hm i j h (mpGMWMulId κ w (.sacYA t)) else false
    let cR := ((r.st.party i).sacMask (w, t) && (r.st.party i).share w₂) ^^ cxR
    (⟨r.st.updParty i { r.st.party i with
        sacProdCommitted := Function.update (r.st.party i).sacProdCommitted (w, t) true
        sacProd := Function.update (r.st.party i).sacProd (w, t) cR },
      mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cR, r.hm⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH) (sacFinishBody κ i w t cSim s) sF ω := by
  intro r cSim cxR cR
  let s' := sacFinishBody κ i w t cSim s
  have hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω :=
    PivotStable.of_updParty_no_reveal hI hsub rfl rfl rfl (fun _ _ _ h => h) (fun _ _ h => h)
      (fun _ _ h => h) (fun _ => rfl) (fun _ _ _ h => h)
      (fun _ u t' h => by by_cases he : (u, t') = (w, t) <;> simp [he, h])
      (fun _ _ _ h => h) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ h => h) ω
  have hhm := (hS.mkRealHM_eq_of_eq hI rfl).symm
  by_cases hi0 : i = pivot C hH
  · subst hi0
    have hr2 := hI.pwf0.startedDeps w _ (hI.pwf0.sacStartedWF w t hss).1 hwc w₂
      (by simp [AuthGMWWireOp.deps])
    have hp0 : s'.st.party (pivot C hH) = { s.st.party (pivot C hH) with
        sacProdCommitted := Function.update (s.st.party (pivot C hH)).sacProdCommitted (w, t) true
        sacProd := Function.update (s.st.party (pivot C hH)).sacProd (w, t) cSim } :=
      updParty_self _ _ _
    have hcR : realSacProd0 κ c C (pivot C hH) s' sF ω w t = cR := by
      simp only [cR, r, cxR, realSacProd0, hp0, Function.update_self, ↓reduceIte, hwc,
        hS.sacMaskEq w t hss, hS.readyShare0_eq hI hr2, mkRealSnap, mkRealParty,
        pivot_notMem hH, realShare0, hr2]
      refine congrArg (_ ^^ ·) (xorPeers_congr fun j hj => ?_)
      obtain ⟨d1, d2, _, _⟩ := collectPeerMulPairXor_peer hcx j hj.symm
      simp only [dite_eq_left hj.symm, pairMulShare_mkRealHM_pivot,
        hS.mulShare0_eq_of_deliv hI hj.symm d1, hS.mulShare0_eq_of_deliv hI hj.symm d2]
    have hsp : (fun wt : ℕ × ℕ => realSacProd0 κ c C (pivot C hH) s' sF ω wt.1 wt.2) =
        Function.update (fun wt => realSacProd0 κ c C (pivot C hH) s sF ω wt.1 wt.2) (w, t) cR :=
      Function.eq_update_iff.mpr ⟨hcR, fun ⟨u, t'⟩ he =>
        if h : (s.st.party (pivot C hH)).sacProdCommitted (u, t') = true then hS.sacProd0_eq hI h
        else by simp [realSacProd0, hp0, Function.update_of_ne he, Bool.eq_false_iff.mpr h]⟩
    obtain ⟨e1, e2, e3, e4⟩ := sacPivot_base_eqs hI hS
      (by simp [hp0]) (by simp [hp0]) (by simp [hp0]) (by simp [hp0])
    refine RealSnap.ext (mkRealSt_updParty_pivot (s' := s') rfl ?_).symm (mkRealMH_commit hI hS
      (bReal := cR) rfl (fun _ => by
        simp [realMHBit0, decodeMultiSlot_encode (sl := .sacProd t) ht, hcR])
      (fun h => absurd rfl h)).symm hhm
    simp only [r, mkRealSnap, mkRealParty, pivot_notMem hH, ↓reduceIte, hp0, e1, e2, e3, e4,
      hS.sacMask0_fun_eq hI (by simp [hp0])
        (fun _ _ h => by simpa [hp0] using hI.pwf0.not_sacDOpen_of_not_ss h),
      hsp, hS.sacCoin0_fun_eq hI (by simp [hp0])
        (fun _ _ h => by simpa [hp0] using hI.pwf0.not_sacCoinOpen_of_not_cc h)]
  · have hcxR : cxR = cx := by
      rw [((foldOptXorPeers_eq_some_iff i _ cx).mp hcx).2]
      refine xorPeers_congr fun j hj => ?_
      obtain ⟨_, _, h1, h2⟩ := collectPeerMulPairXor_peer hcx j hj.symm
      have pe : ∀ mid, (mid = .sacAY t ∨ mid = .sacYA t) → mid.inBounds κ → pairMulShare
          (mkRealHMEdge κ c C (pivot C hH) s sF ω) i j hj.symm (mpGMWMulId κ w mid) =
            pairMulShare s.hm i j hj.symm (mpGMWMulId κ w mid) := fun mid hm hib => by
        by_cases hj0 : j = pivot C hH
        · subst hj0
          exact pairMulShare_mkRealHM_peer_eq κ c C s sF ω hj.symm _
            (.inr (by rcases hm with rfl | rfl <;> simp [decodeMulId_encode hib]))
        · exact pairMulShare_mkRealHM_of_ne_pivot κ c C s sF ω hj.symm hi0 hj0 _
      simp only [r, mkRealSnap, dite_eq_left hj.symm, h1, h2, Option.getD_some,
        pe _ (.inl rfl) ht, pe _ (.inr rfl) ht]
    have hcEq : cR = cSim := by simp [cR, r, mkRealSnap, hcxR, cSim, mkRealParty, hi, hi0]
    exact RealSnap.ext (hS.mkRealSt_updParty_other hI hi hi0 rfl
      (by simp [r, mkRealSnap, mkRealParty, hi, hi0, hcEq])).symm
      (mkRealMH_commit hI hS (bReal := cR) rfl (fun h => absurd h hi0)
        (fun _ => hcEq.symm)).symm hhm

/-- Discharge `StepOK` for `.outer (.sacFinishProd i w t)`. -/
theorem step_sacFinishProd (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacFinishProd i w t)))) s sF := by
  refine step_sac_and_guard hI w t (fun p => p.sacStarted (w, t) && !p.sacProdCommitted (w, t))
    (fun r _ w₂ => match collectPeerMulPairXor r.hm i
        (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
      | some crossXor =>
        let cProd := ((r.st.party i).sacMask (w, t) && (r.st.party i).share w₂) ^^ crossXor
        PMF.pure ⟨r.st.updParty i { r.st.party i with
            sacProdCommitted := Function.update (r.st.party i).sacProdCommitted (w, t) true
            sacProd := Function.update (r.st.party i).sacProd (w, t) cProd },
          mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cProd, r.hm⟩
      | none => PMF.pure r)
    (fun _ w₂ => match collectPeerMulPairXor s.hm i
        (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
      | some cx => pure (sacFinishBody κ i w t
          (((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^ cx) s)
      | none => pure s)
    (fun hf => by rw [hf.sacStarted, hf.sacProdCommitted])
    (fun hi _ _ _ h => ((hI.pwf i hi).sacStartedWF w t (Bool.and_eq_true_iff.mp h).1).1)
    (fun _ => rfl) rfl
    (fun _ => by
      simp only [realSacStep, Bool.and_assoc]
      rfl)
    (by
      simp only [simSac, Bool.and_assoc]
      rfl)
    fun hi hw ht _ hg w₁ w₂ hwc hrealEq hidealEq => ?_
  obtain ⟨hss, hnsp⟩ := Bool.and_eq_true_iff.mp hg
  rw [Bool.not_eq_true'] at hnsp
  cases hcx : collectPeerMulPairXor s.hm i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
  | none =>
    refine step_sac_noop hI hi (fun _ => rfl) rfl (fun ω => ?_) (by simp only [hidealEq, hcx])
    have hnoneR : collectPeerMulPairXor (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) i
        (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) = none :=
      Option.not_isSome_iff_eq_none.mp <| Bool.eq_false_iff.mp <|
        (foldOptXorPeers_isSome_congr i fun j h => isSome_xorMatch_congr
          (extractMulShare_mkRealHM_isSome κ (cap κ) C (pivot C hH) s sF ω h
            (mpGMWMulId κ w (.sacAY t)))
          (extractMulShare_mkRealHM_isSome κ (cap κ) C (pivot C hH) s sF ω h
            (mpGMWMulId κ w (.sacYA t)))).trans (congrArg Option.isSome hcx)
    rw [hrealEq ω]
    dsimp only [mkRealSnap]
    rw [hnoneR]
  | some cx =>
    obtain ⟨hsub, hInv', hbud⟩ := sacFinish_inv hI hi hw ht hss hnsp hwc hcx
    refine step_net_det (rep := .ack) (fun ω => ?_) ?_ hInv' hbud
    · rw [realNetStep, ite_eq_right hi, hrealEq ω]
      dsimp only [mkRealSnap]
      rw [collectPeerMulPairXor_mkReal_of_some (pivot C hH) i ω _ _ hcx, PMF.pure_map]
      exact congrArg (fun r => PMF.pure (AuthGMWNetR.ack, r))
        (sacFinish_snap hI hi ht hss hwc hcx hsub ω)
    · dsimp only [simNet]
      rw [ite_eq_right hi, hidealEq, hcx, simRun_map_pure]

/-! ### `sacCommitCoin` -/

private def sacCommitCoinBody (κ : ℕ) (i : Fin n) (w t : ℕ) (eBit : Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  { s with
    st := s.st.updParty i { p with
      sacCoinCommitted := Function.update p.sacCoinCommitted (w, t) true
      sacCoinBit := Function.update p.sacCoinBit (w, t) eBit }
    mh := mhCommit s.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit }

private theorem sacCommitCoin_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hsc : (s.st.party i).shareCommitted w = true)
    (hsp : (s.st.party i).sacProdCommitted (w, t) = true)
    (hncc : (s.st.party i).sacCoinCommitted (w, t) = false)
    (hok : sacCommitCoinOk κ w t i (s.st.party i) s.mh = true) (eBit : Bool) :
    let s' := sacCommitCoinBody κ i w t eBit s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s'
  let p := s.st.party i
  let p' := { p with
    sacCoinCommitted := Function.update p.sacCoinCommitted (w, t) true
    sacCoinBit := Function.update p.sacCoinBit (w, t) eBit }
  have hp : PartyWF κ c i p := hI.pwf i hi
  exact sacCom_inv hI hi (s' := s') (p' := p') rfl rfl rfl rfl rfl hw ht hncc
    (by simp [p', honMHOcc]) (by simp [p', honMHVal])
    (fun u sl' he => by
      cases sl' with
      | sacCoin t' =>
        simp [p', p, honMHOcc, honMHVal, Function.update_of_ne fun h =>
          he ⟨(Prod.mk.inj h).1, congrArg AuthGMWMultiSlot.sacCoin (Prod.mk.inj h).2⟩]
      | _ => exact ⟨rfl, rfl⟩)
    { hp with
      sacCoinComWF := fun u t' h => by
        by_cases he : (u, t') = (w, t)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact ⟨hsc, hsp⟩
        · simp only [p', Function.update_of_ne he] at h
          exact hp.sacCoinComWF u t' h
      sacCoinOpenWF := fun u t' h => by
        by_cases he : (u, t') = (w, t)
        · simp [p', he]
        · simp [p', Function.update_of_ne he, hp.sacCoinOpenWF u t' h]
      syncMaskWF := fun sk h => ⟨(hp.syncMaskWF sk h).1, (hp.syncMaskWF sk h).2.1,
        syncSlotReady_mono (p := p) (p' := p') (fun _ q => q) (fun _ q => q) (fun _ _ q => q)
          (fun _ _ q => q) (hp.syncMaskWF sk h).2.2⟩ }
    (hI.occ.sacProdDeliv i hi) (fun hi0 => hI.np.sacProdEq i hi hi0)
    (fun hsub => sacCom_syncSac hI (s' := s') rfl rfl rfl rfl rfl
      (fun h0 u t' ho => by
        subst h0
        exact Function.update_of_ne (fun h => Bool.noConfusion
          (hncc.symm.trans (h ▸ hI.pwf0.sacCoinOpenWF u t' ho))) _ _)
      (fun j hj u t' hc k hk => by
        by_cases hnew : j = i ∧ (u, t') = (w, t)
        · rcases hnew with ⟨rfl, he⟩
          rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          have hpk := (allPeers_eq_true_iff j _).mp hok k (fun h => hi (h ▸ hk))
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpk
          obtain ⟨⟨⟨hsync, hr1⟩, hr2⟩, hr3⟩ := hpk
          obtain ⟨_, b, hb1, hb2⟩ := hI.sync_sound hk hi hw (k := .sacMask t') ht hsync
          exact ⟨hsub.mh_isSome (hI.mh_isSome_of_queryCommit hr1),
            hsub.mh_isSome (hI.mh_isSome_of_queryCommit hr2),
            hsub.mh_isSome (hI.mh_isSome_of_queryCommit hr3),
            fun _ => ⟨b, hsub.mhBits _ _ _ hb1, hb2⟩⟩
        · have hc0 : (s.st.party j).sacCoinCommitted (u, t') = true := by
            by_cases hji : j = i
            · subst hji
              simpa [s', sacCommitCoinBody, updParty_self,
                Function.update_of_ne fun he => hnew ⟨rfl, he⟩] using hc
            · simpa [s', sacCommitCoinBody, updParty_of_ne _ hji] using hc
          obtain ⟨h1, h2, h3, h4⟩ := hI.ss.sacCoinComInv j hj u t' hc0 k hk
          exact ⟨hsub.mh_isSome h1, hsub.mh_isSome h2, hsub.mh_isSome h3, fun hne =>
            (h4 hne).imp fun _ ⟨a1, a2⟩ => ⟨hsub.mhBits _ _ _ a1, hsub.hmBits _ _ _ _ a2⟩⟩)
      hsub)

private theorem sacCommitCoin_pivot_snap {c : ℕ} (hI : Inv κ c C hH s sF)
    {w t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hncc : (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = false)
    (hsub : SubMono s (sacCommitCoinBody κ (pivot C hH) w t false s))
    (ω : Coins n κ c) (eBit : Bool) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    (⟨r.st.updParty (pivot C hH) { r.st.party (pivot C hH) with
        sacCoinCommitted :=
          Function.update (r.st.party (pivot C hH)).sacCoinCommitted (w, t) true
        sacCoinBit := Function.update (r.st.party (pivot C hH)).sacCoinBit (w, t) eBit },
      mhCommit r.mh (pivot C hH) (mpGMWMultiSlot n κ w (.sacCoin t)) eBit, r.hm⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH) (sacCommitCoinBody κ (pivot C hH) w t false s) sF
        (Function.update ω (.sacCoin ⟨w, hw⟩ ⟨t, ht⟩) eBit) := by
  intro r
  let key : CoinKey n κ c := .sacCoin ⟨w, hw⟩ ⟨t, ht⟩
  let s' := sacCommitCoinBody κ (pivot C hH) w t false s
  let ω' := Function.update ω key eBit
  have hp0 : s'.st.party (pivot C hH) = { s.st.party (pivot C hH) with
      sacCoinCommitted := Function.update (s.st.party (pivot C hH)).sacCoinCommitted (w, t) true
      sacCoinBit := Function.update (s.st.party (pivot C hH)).sacCoinBit (w, t) false } :=
    updParty_self _ _ _
  have hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω' :=
    sacPrep_pivotStable hI hsub rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ h => h) (fun u t' h => by by_cases he : (u, t') = (w, t) <;> simp [he, h])
      (fun u t' ho => Function.update_of_ne (fun h => Bool.noConfusion
        (hncc.symm.trans (h ▸ hI.pwf0.sacCoinOpenWF u t' ho))) _ _)
      (fun _ _ => by simp [ω', key]) (fun _ _ _ _ => by simp [ω', key])
      (fun _ _ _ _ _ => by simp [ω', key])
      (fun u t' hc _ _ => Function.update_of_ne (fun hk => by
        simp only [key] at hk
        cases hk
        exact Bool.noConfusion (hncc.symm.trans hc)) _ _)
  have hval : realSacCoin0 κ c (pivot C hH) s' ω' w t = eBit := by
    simp [realSacCoin0, hp0, hI.pwf0.not_sacCoinOpen_of_not_cc hncc, hw, ht, ω', key]
  have hmh := mkRealMH_commit hI hS (bReal := eBit) rfl
    (fun _ => by simp [realMHBit0, decodeMultiSlot_encode (sl := .sacCoin t) ht, hval])
    (fun h => absurd rfl h)
  have hsc : (fun wt : ℕ × ℕ => realSacCoin0 κ c (pivot C hH) s' ω' wt.1 wt.2) =
      Function.update (fun wt => realSacCoin0 κ c (pivot C hH) s ω wt.1 wt.2) (w, t) eBit :=
    Function.eq_update_iff.mpr ⟨hval, fun ⟨u, t'⟩ he => by
      cases h : (s.st.party (pivot C hH)).sacCoinCommitted (u, t')
      · simp [realSacCoin0, hp0, Function.update_of_ne he, h, hI.pwf0.not_sacCoinOpen_of_not_cc h]
      · exact hS.sacCoinEq u t' h⟩
  obtain ⟨e1, e2, e3, e4⟩ := sacPivot_base_eqs hI hS (by simp [hp0]) (by simp [hp0])
    (by simp [hp0]) (by simp [hp0])
  refine RealSnap.ext (mkRealSt_updParty_pivot (s' := s') (ω' := ω') rfl ?_).symm
    hmh.symm (hS.mkRealHM_eq_of_eq hI rfl).symm
  simp only [r, mkRealSnap, mkRealParty, pivot_notMem hH, ↓reduceIte, hp0, e1, e2, e3, e4,
    hS.sacMask0_fun_eq hI (by simp [hp0])
      (fun _ _ h => by simpa [hp0] using hI.pwf0.not_sacDOpen_of_not_ss h),
    hS.sacProd0_fun_eq hI (by simp [hp0]), hsc]

/-- Discharge `StepOK` for `.outer (.sacCommitCoin i w t)`. -/
theorem step_sacCommitCoin (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacCommitCoin i w t)))) s sF := by
  refine step_sac_and_guard hI w t
    (fun p => p.shareCommitted w && p.sacProdCommitted (w, t) && !p.sacCoinCommitted (w, t))
    (fun r _ _ => if sacCommitCoinOk κ w t i (r.st.party i) r.mh then
        unifBool.eval.map fun eBit =>
          ⟨r.st.updParty i { r.st.party i with
              sacCoinCommitted := Function.update (r.st.party i).sacCoinCommitted (w, t) true
              sacCoinBit := Function.update (r.st.party i).sacCoinBit (w, t) eBit },
            mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit, r.hm⟩
      else PMF.pure r)
    (fun _ _ => if sacCommitCoinOk κ w t i (s.st.party i) s.mh then
        if isPivot C i then pure (sacCommitCoinBody κ i w t false s)
        else do
          let eBit ← ProbOracleComp.sample unifBool
          pure (sacCommitCoinBody κ i w t eBit s)
      else pure s)
    (fun hf => by rw [hf.shareCommitted, hf.sacProdCommitted, hf.sacCoinCommitted])
    (fun hi _ _ _ h => (hI.pwf i hi).shareComStarted w (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1)
    (fun _ => rfl) rfl
    (fun _ => by
      simp only [realSacStep, Bool.and_assoc]
      rfl)
    (by
      simp only [simSac, Bool.and_assoc]
      rfl)
    fun hi hw ht _ hg _ _ _ hrealEq hidealEq => ?_
  rcases by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg with ⟨⟨hsc, hsp⟩, hncc⟩
  have hokEq : ∀ ω, sacCommitCoinOk κ w t i
      ((mkRealSnap κ (cap κ) C (pivot C hH) s sF ω).st.party i)
      (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω).mh =
      sacCommitCoinOk κ w t i (s.st.party i) s.mh := fun ω =>
    sacCommitCoinOk_mkRealMH _ _ _ _ s sF ω w t _
      (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi).syncVerified
  by_cases hok : sacCommitCoinOk κ w t i (s.st.party i) s.mh = true
  · have hinv := fun b => sacCommitCoin_inv hI hi hw ht hsc hsp hncc hok b
    by_cases hi0 : i = pivot C hH
    · subst hi0
      obtain ⟨hsub, hInv', hbud⟩ := hinv false
      refine step_sac_absorb rfl (.sacCoin ⟨w, hw⟩ ⟨t, ht⟩) (fun _ => rfl) rfl (fun ω => ?_)
        (by simp [hidealEq, hok, isPivot_pivot hH]) hInv' hbud
      rw [hrealEq ω, ite_eq_left ((hokEq ω).trans hok)]
      exact congrArg (PMF.map · unifBool.eval) (funext fun eBit =>
        sacCommitCoin_pivot_snap hI hw ht hncc hsub ω eBit)
    · refine step_sac_unif hi (fun _ => rfl) rfl (fun ω => ?_)
        (by simp [hidealEq, hok, ite_eq_right (mt (isPivot_eq_true_iff hH i).mp hi0)])
        (fun b => (hinv b).2.1) (fun b => (hinv b).2.2)
      rw [hrealEq ω, ite_eq_left ((hokEq ω).trans hok)]
      refine congrArg (PMF.map · unifBool.eval) (funext fun eBit => ?_)
      have hsub := (hinv eBit).1
      have hS := PivotStable.of_same_pivot hI hsub (updParty_of_ne s.st (Ne.symm hi0) _) rfl
        rfl rfl (fun _ _ h => h) (fun _ _ _ => rfl)
        (inShift_eq_of_updParty_wcMono (i := i) hI rfl (fun _ _ _ _ h => h)) ω
      have hmh := mkRealMH_commit hI hS (bReal := eBit) rfl (fun h => absurd h hi0) (fun _ => rfl)
      exact RealSnap.ext (hS.mkRealSt_updParty_other hI hi hi0 rfl
        (by simp [mkRealSnap, mkRealParty, hi, hi0])).symm
        hmh.symm (hS.mkRealHM_eq_of_eq hI rfl).symm
  · exact step_sac_noop hI hi (fun _ => rfl) rfl
      (fun ω => by rw [hrealEq ω, ite_eq_right (fun h => hok ((hokEq ω).symm.trans h))])
      (by simp only [hidealEq, ite_eq_right hok])

end SacPrep

private example (cap : ℕ → ℕ) (κ w t : ℕ) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 κ (cap κ) C
    let sF : AuthGMWState 2 := { cap := cap κ }
    StepOK cap κ C hH (.inr (.inr (.outer (.sacStart 0 w t)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sacFinishProd 0 w t)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sacCommitCoin 0 w t)))) s sF ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer (.sacStart 0 w t))))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } := by
  have h2 := Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩
  have h1 := Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩
  exact ⟨step_sacStart h2 0 w t, step_sacFinishProd h2 0 w t, step_sacCommitCoin h2 0 w t,
    step_sacStart h1 0 w t⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
