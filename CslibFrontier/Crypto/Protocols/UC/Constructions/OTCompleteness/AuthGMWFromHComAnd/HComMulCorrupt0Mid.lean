/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt0Early
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Corrupt-Party-`0` Barrier and Consistency-Check Steps (`hComMulProtocol`)

Proves `C0Step` for the four middle honest party-`1` actions when `0 ∈ C ∧ 1 ∉ C`.

## Main results

* `c0_step_check0Com`: the `2⁻ᴷ` barrier (partial row exposure keeping `j*` hidden when
  `c0HonestIdx` is `some j*`, or full row exposure excluding `c0BadChoices` when it is `none`).
* `c0_step_sendChal1`: excludes the unique `c0BadChal1` with probability `2⁻ᴷ` when
  `c0BaseOk = false`.
* `c0_step_verifyChal1`: soundness of Sub-check 1.
* `c0_step_respondChal2`: soundness and `openB2Pure` agreement for Sub-check 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Helper: `c0_step_check0Com` -/

private theorem c0_check0Com_pop_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} (cs : List Bool)
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hrvJ : (sS.hyb.p1.recvV mId j).isSome = true) (hrdF : sS.hyb.p1.ready0 mId j = false)
    (hreqS : sS.hyb.p1.req mId = some sp)
    (hR : ((sS.hcom.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hmR : ∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ mId j t)).isSome = true)
    (hmU : ∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ mId j t)).isSome = true)
    (hallNew : allNat (Function.update (sS.hyb.p1.ready0 mId) j true) (mulCheckReps κ) = true)
    (hbadOk : c0HonestIdx c κ sS mId = none →
      ∃ k < mulCheckReps κ, c0BranchOk c κ sS.hcom sS.ot sp mId k (cs.getD k false) = false) :
    let rd' := Function.update sS.hyb.p1.ready0 mId
      (Function.update (sS.hyb.p1.ready0 mId) j true)
    let p1a := { sS.hyb.p1 with ready0 := rd' }
    let r := populateP1Choices c κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
    C0Inv c κ C ({ sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 }, sF) := by
  dsimp only
  set rd' := Function.update sS.hyb.p1.ready0 mId (Function.update (sS.hyb.p1.ready0 mId) j true)
  set p1a := { sS.hyb.p1 with ready0 := rd' }
  set r := populateP1Choices c κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
  have hps := populateP1Choices_spec c κ mId sp cs sS.ot p1a sS.hcom (mulCheckReps κ) le_rfl
  have hs := hInv.sess mId
  have hallOld : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = false :=
    C0SessInv.not_allReady_of_ready_false hj hrdF
  have hrvAll : ∀ k < mulCheckReps κ, (sS.hyb.p1.recvV mId k).isSome = true := fun k hk => by
    have h := (allNat_eq_true_iff _ _).mp hallNew k hk
    by_cases hkj : k = j
    · exact hkj ▸ hrvJ
    · rw [Function.update_of_ne hkj] at h
      exact (hs.readyImp k h).1
  have hbitsAll : ∀ k < mulCheckReps κ,
      ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true ∧
      ∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ mId k t)).isSome = true :=
    fun k hk => ⟨(hs.recvImp k (hrvAll k hk)).2.2.1, (hs.recvImp k (hrvAll k hk)).2.2.2⟩
  have hH' := (populateP1Choices_splitHCom h1 sp cs sS.ot sF.hcomAnd (fun _ _ => false)
    p1a sS.hcom hInv.hcom (mulCheckReps κ) hbitsAll).1
  have hf := hps.p1Fields
  have hreq' : r.1.req = sS.hyb.p1.req := by rw [hf]
  have hrd' : r.1.ready0 = rd' := by rw [hf]
  have hc1' : r.1.chal1 = sS.hyb.p1.chal1 := by rw [hf]
  have hck1' : r.1.check1Ok = sS.hyb.p1.check1Ok := by rw [hf]
  have hck2' : r.1.check2Ok = sS.hyb.p1.check2Ok := by rw [hf]
  have hbe' : r.1.beaverE = sS.hyb.p1.beaverE := by rw [hf]
  have hbv' : r.1.beaverV = sS.hyb.p1.beaverV := by rw [hf]
  have hos' : r.1.outShare = sS.hyb.p1.outShare := by rw [hf]
  have hab' : r.1.aborted = sS.hyb.p1.aborted := by rw [hf]
  have hchSome : ∀ m k, (r.1.choice m k).isSome = (sS.hyb.p1.choice m k).isSome := fun m k => by
    by_cases hmm : m = mId
    · subst hmm
      by_cases hk : k < mulCheckReps κ
      · rw [hps.chSelfLt k hk, Option.isSome_some, (hs.recvImp k (hrvAll k hk)).1]
      · exact congrArg Option.isSome (hps.chSelfGe k (Nat.le_of_not_lt hk))
    · exact congrArg (fun f => (f k).isSome) (hps.chOtherM m hmm)
  have hrvSome : ∀ m k, (r.1.recvV m k).isSome = (sS.hyb.p1.recvV m k).isSome := fun m k => by
    by_cases hmm : m = mId
    · subst hmm
      by_cases hk : k < mulCheckReps κ
      · rw [hps.rvSelfLt k hk, Option.isSome_some, hrvAll k hk]
      · exact congrArg Option.isSome (hps.rvSelfGe k (Nat.le_of_not_lt hk))
    · exact congrArg (fun f => (f k).isSome) (hps.rvOtherM m hmm)
  refine ⟨hInv.corruptEq, hH',
    ⟨hInv.ot.msgLen, hInv.ot.msgsLen, fun s h => by
      rw [hchSome]
      exact hInv.ot.recvImp s h⟩,
    fun id hge hid => ?_, fun m => ?_⟩
  · by_cases hex : ∃ k < mulCheckReps κ, id = slotChoiceC c κ mId k ∨
        ∃ t < mulOTLen κ, id = slotRecvV c κ mId k t
    · rcases hex with ⟨k, hk, hform⟩
      exact ⟨mId, hm, k, hk, by
        rw [hrvSome]
        exact hrvAll k hk, hform⟩
    · have hid0 : ((sS.hcom.hcom.bank 1).bits id).isSome = true := by
        rw [← hps.bitOther id (fun k hk => ⟨fun he => hex ⟨k, hk, Or.inl he⟩,
          fun t ht he => hex ⟨k, hk, Or.inr ⟨t, ht, he⟩⟩⟩)]
        exact hid
      rcases hInv.bank1Supp id hge hid0 with ⟨m', hm', k, hk, hrv', hform⟩
      exact ⟨m', hm', k, hk, by
        rw [hrvSome]
        exact hrv', hform⟩
  · by_cases hmm : m = mId
    · subst hmm
      have hb0 : r.2.hcom.bank 0 = sS.hcom.hcom.bank 0 := hps.bank0Eq
      have hbrEq : ∀ k b, c0BranchOk c κ r.2 sS.ot sp m k b =
          c0BranchOk c κ sS.hcom sS.ot sp m k b := fun k b => by
        simp only [c0BranchOk, c0BaseOk, c0MaskOk, c0BitR, c0BitMaskR, c0BitMaskU, hb0]
      have hhiEq : c0HonestIdx c κ { sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 } m =
          c0HonestIdx c κ sS m := by
        simp only [c0HonestIdx, hreq', hreqS, c0SessHonest, hbrEq]
      refine
        { req1Bounds := hs.req1Bounds
          reqSim := fun sp' h => by
            rw [hreq'] at h
            exact hs.reqSim sp' h
          choiceImp := fun k h => by
            rw [hchSome] at h
            rw [hreq']
            exact hs.choiceImp k h
          recvImp := fun k h => by
            rw [hrvSome] at h
            obtain ⟨hc, hsm, _, _⟩ := hs.recvImp k h
            have hk := (hs.choiceImp k hc).1
            exact ⟨by
              rw [hchSome]
              exact hc,
              fun sp' hr => by
                rw [hreq'] at hr
                exact hsm sp' hr,
              by
                rw [hps.bitCLt k hk]
                rfl,
              fun t ht => by
                rw [hps.bitVLt k hk t ht]
                rfl⟩
          readyImp := fun k h => by
            simp only [hrd', rd', Function.update_self] at h
            by_cases hkj : k = j
            · subst hkj
              exact ⟨by
                rw [hrvSome]
                exact hrvJ,
                by
                  rw [hps.bank0Eq]
                  exact hR,
                fun t ht => by
                  rw [hps.bank0Eq]
                  exact hmR t ht,
                fun t ht => by
                  rw [hps.bank0Eq]
                  exact hmU t ht⟩
            · rw [Function.update_of_ne hkj] at h
              obtain ⟨hrv, hR', hmR', hmU'⟩ := hs.readyImp k h
              exact ⟨by
                rw [hrvSome]
                exact hrv,
                by
                  rw [hps.bank0Eq]
                  exact hR',
                fun t ht => by
                  rw [hps.bank0Eq]
                  exact hmR' t ht,
                fun t ht => by
                  rw [hps.bank0Eq]
                  exact hmU' t ht⟩
          barrierPop := fun _ => ⟨sp, by
            rw [hreq']
            exact hreqS, fun k hk =>
            ⟨cs.getD k false, hps.chSelfLt k hk, hps.rvSelfLt k hk, hps.bitCLt k hk,
              hps.bitVLt k hk⟩, fun hni => by
            rw [hhiEq] at hni
            obtain ⟨k, hk, hbf⟩ := hbadOk hni
            exact ⟨k, hk, by
              rw [hps.chSelfLt k hk, Option.getD_some, hbrEq]
              exact hbf⟩⟩
          chal1Imp := fun k es h => by
            rw [hc1'] at h
            have := (hs.chal1Imp k es h).2.1
            rw [hallOld] at this
            cases this
          check1Imp := fun k h => by
            rw [hck1'] at h
            have := (hs.check1Imp k h).2.1
            rw [hallOld] at this
            cases this
          check2Imp := fun k h => by
            rw [hck2'] at h
            have := (hs.check1Imp k (hs.check2Imp k h).1).2.1
            rw [hallOld] at this
            cases this
          beaverEImp := fun e h => by
            rw [hbe', hs.beaverE_none_of_not_allReady hallOld] at h
            cases h
          beaverVNone := fun h => by
            rw [hbv'] at h
            exact hs.beaverVNone h
          beaverVSome := fun h => by
            rw [hbv'] at h
            rcases hs.beaverVSome h with ⟨_, _, _, _, _, _, he, _⟩
            rw [hs.beaverE_none_of_not_allReady hallOld] at he
            cases he
          outImp := fun h => by
            rw [hos'] at h
            rw [hbv']
            exact hs.outImp h
          delivEq := by
            rw [hos']
            exact hs.delivEq
          abortEq := by
            rw [hab']
            exact hs.abortEq }
    · exact (hInv.sess m).frame
        ⟨congrFun hreq' m, hps.chOtherM m hmm, hps.rvOtherM m hmm,
          (congrFun hrd' m).trans (Function.update_of_ne hmm _ _),
          congrFun hc1' m, congrFun hck1' m, congrFun hck2' m, congrFun hbe' m,
          congrFun hbv' m, congrFun hos' m, congrFun hab' m⟩
        rfl (by
          rw [hps.bank0Eq]
          exact OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
        (fun k hk => hps.bitOther _ fun k' hk' =>
          ⟨fun he => hmm (slotChoiceC_inj hk hk' he).1,
           fun t ht => slotChoiceC_ne_slotRecvV hk hk' ht⟩)
        (fun k hk t ht => hps.bitOther _ fun k' hk' =>
          ⟨(slotChoiceC_ne_slotRecvV hk' hk ht).symm,
           fun t' ht' he => hmm (slotRecvV_inj hk ht hk' ht' he).1⟩)

private theorem c0_check0Com_pop_mkReal {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} (cs : List Bool)
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hrvAll : ∀ k < mulCheckReps κ, (sS.hyb.p1.recvV mId k).isSome = true)
    (hrdF : sS.hyb.p1.ready0 mId j = false)
    (hallNew : allNat (Function.update (sS.hyb.p1.ready0 mId) j true) (mulCheckReps κ) = true)
    (ω : C0CoinSpace c κ) :
    let rd' := Function.update sS.hyb.p1.ready0 mId
      (Function.update (sS.hyb.p1.ready0 mId) j true)
    let p1a := { sS.hyb.p1 with ready0 := rd' }
    let sSa := { sS with hyb := { sS.hyb with p1 := p1a } }
    let r := populateP1Choices c κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
    let sSb := { sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 }
    let row : Fin (mulCheckReps κ) → Bool := fun k =>
      match c0HonestIdx c κ sS mId with
      | some jStar => if k.val = jStar then ω ⟨mId, hm⟩ k else cs.getD k.val false
      | none => cs.getD k.val false
    mkRealState c κ C sSb sF (c0Eff c κ sSb sF ω) =
      mkRealState c κ C sSa sF
        (c0Eff c κ sS sF ((StateLens.funUpdate ⟨mId, hm⟩ :
          StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row)) := by
  dsimp only
  set rd' := Function.update sS.hyb.p1.ready0 mId (Function.update (sS.hyb.p1.ready0 mId) j true)
  set p1a := { sS.hyb.p1 with ready0 := rd' }
  set sSa := { sS with hyb := { sS.hyb with p1 := p1a } }
  set r := populateP1Choices c κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
  set sSb := { sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 }
  set row : Fin (mulCheckReps κ) → Bool := fun k =>
    match c0HonestIdx c κ sS mId with
    | some jStar => if k.val = jStar then ω ⟨mId, hm⟩ k else cs.getD k.val false
    | none => cs.getD k.val false
  have hps := populateP1Choices_spec c κ mId sp cs sS.ot p1a sS.hcom (mulCheckReps κ) le_rfl
  have hs := hInv.sess mId
  have hallOld : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = false :=
    C0SessInv.not_allReady_of_ready_false hj hrdF
  have hbeN : sS.hyb.p1.beaverE mId = none := hs.beaverE_none_of_not_allReady hallOld
  have hreq' : r.1.req = sS.hyb.p1.req := by rw [hps.p1Fields]
  have hrd' : r.1.ready0 = rd' := by rw [hps.p1Fields]
  have hbe' : r.1.beaverE = sS.hyb.p1.beaverE := by rw [hps.p1Fields]
  have hb0 : r.2.hcom.bank 0 = sS.hcom.hcom.bank 0 := hps.bank0Eq
  have hhiEq : c0HonestIdx c κ sSb mId = c0HonestIdx c κ sS mId := by
    simp only [c0HonestIdx, sSb, hreq', c0SessHonest, c0BranchOk, c0BaseOk, c0MaskOk,
      c0BitR, c0BitMaskR, c0BitMaskU, hb0]
  have heffC : ∀ m k, c0EffC c κ sSb sF ω m k =
      c0EffC c κ sS sF ((StateLens.funUpdate ⟨mId, hm⟩ :
        StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row) m k := fun m k => by
    by_cases hmm : m = mId
    · subst hmm
      dsimp only [c0EffC]
      by_cases hk : k < mulCheckReps κ
      · have hchk : r.1.choice m k = some (cs.getD k false) := hps.chSelfLt k hk
        simp only [hm, hk, ↓reduceDIte, sSb, hrd', rd', Function.update_self, hallNew, hallOld,
          Bool.false_eq_true, ↓reduceIte, hhiEq, hbe', hbeN, hchk, Option.getD_some,
          StateLens.funUpdate, row]
        cases c0HonestIdx c κ sS m with
        | none => rfl
        | some jStar => by_cases hkj : k = jStar <;> simp [hkj]
      · simp only [hm, hk, ↓reduceDIte]
    · have h1' := ((hInv.sess m).eff_eq_of_ext (sS' := sSb) (sF' := sF)
        (congrFun hreq' m) (hps.chOtherM m hmm) (hps.rvOtherM m hmm)
        ((congrFun hrd' m).trans (Function.update_of_ne hmm _ _)) (congrFun hbe' m)
        (by
          dsimp only [sSb]
          rw [hps.bank0Eq]
          exact OptExt.refl _)
        (OptExt.refl _) (OptExt.refl _) ω).1 k
      rw [h1']
      dsimp only [c0EffC]
      by_cases hm' : m < c
      · have hω : ((StateLens.funUpdate ⟨mId, hm⟩ :
            StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row) ⟨m, hm'⟩ =
            ω ⟨m, hm'⟩ :=
          Function.update_of_ne (fun he => hmm (congrArg Fin.val he)) _ _
        simp only [hm', ↓reduceDIte, hω]
      · simp only [hm', ↓reduceDIte]
  have hrvSome : ∀ m k, (r.1.recvV m k).isSome = (sS.hyb.p1.recvV m k).isSome := fun m k => by
    by_cases hmm : m = mId
    · subst hmm
      by_cases hk : k < mulCheckReps κ
      · rw [hps.rvSelfLt k hk, Option.isSome_some, hrvAll k hk]
      · exact congrArg Option.isSome (hps.rvSelfGe k (Nat.le_of_not_lt hk))
    · exact congrArg (fun f => (f k).isSome) (hps.rvOtherM m hmm)
  have heff : c0Eff c κ sSb sF ω =
      c0Eff c κ sS sF ((StateLens.funUpdate ⟨mId, hm⟩ :
        StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row) := by
    ext m k t
    · rfl
    · rfl
    · rfl
    · exact heffC m k
    · simp only [c0Eff, c0EffV, sSb, hrvSome m k, hreq', heffC m k]
  rw [heff]
  set e := c0Eff c κ sS sF ((StateLens.funUpdate ⟨mId, hm⟩ :
    StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row)
  have hbitsAll : ∀ k < mulCheckReps κ,
      ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true ∧
      ∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ mId k t)).isSome = true :=
    fun k hk => ⟨(hs.recvImp k (hrvAll k hk)).2.2.1, (hs.recvImp k (hrvAll k hk)).2.2.2⟩
  have hspEq := (populateP1Choices_splitHCom h1 sp cs sS.ot sF.hcomAnd (e.aux c κ)
    p1a sS.hcom hInv.hcom (mulCheckReps κ) hbitsAll).2.1
  dsimp only [mkRealState, sSb, sSa]
  simp only [h0, h1, ↓reduceIte]
  refine Prod.ext (congrArg (HComMulHybridState.mk sS.hyb.p0) ?_) (Prod.ext hspEq rfl)
  have hchMap : (fun m k => (r.1.choice m k).map fun _ => e.c m k) =
      fun m k => (p1a.choice m k).map fun _ => e.c m k := by
    funext m k
    by_cases hmm : m = mId
    · subst hmm
      by_cases hk : k < mulCheckReps κ
      · rcases Option.isSome_iff_exists.mp (hs.recvImp k (hrvAll k hk)).1 with ⟨v, hv⟩
        dsimp only [p1a] at hv ⊢
        rw [hps.chSelfLt k hk, hv]
        rfl
      · rw [hps.chSelfGe k (Nat.le_of_not_lt hk)]
    · rw [hps.chOtherM m hmm]
  have hrvMap : (fun m k => (r.1.recvV m k).map fun _ => e.vList κ m k) =
      fun m k => (p1a.recvV m k).map fun _ => e.vList κ m k := by
    funext m k
    by_cases hmm : m = mId
    · subst hmm
      by_cases hk : k < mulCheckReps κ
      · rcases Option.isSome_iff_exists.mp (hrvAll k hk) with ⟨v, hv⟩
        dsimp only [p1a]
        rw [hps.rvSelfLt k hk, hv]
        rfl
      · rw [hps.rvSelfGe k (Nat.le_of_not_lt hk)]
    · rw [hps.rvOtherM m hmm]
  dsimp only [mkP1]
  rw [hchMap, hrvMap, hps.p1Fields]

private theorem c0_check0Com_barrier {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) {mId j : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.recvV mId j).isSome && !sS.hyb.p1.ready0 mId j &&
      !sS.hyb.p1.aborted mId) = true)
    (hm : mId < cap κ) (hj : j < mulCheckReps κ)
    (hrvJ : (sS.hyb.p1.recvV mId j).isSome = true) (hrdF : sS.hyb.p1.ready0 mId j = false)
    (hok' : ((sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1 ==
      some (.committed (slotR (cap κ) κ mId)) &&
      pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom &&
      pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true)
    (hR : ((sS.hcom.hcom.bank 0).bits (slotR (cap κ) κ mId)).isSome = true)
    (hmR : ∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR (cap κ) κ mId j t)).isSome = true)
    (hmU : ∀ t < mulOTLen κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskU (cap κ) κ mId j t)).isSome = true)
    (hallNew : allNat (Function.update (sS.hyb.p1.ready0 mId) j true) (mulCheckReps κ) = true)
    (hrealOk : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.check0Com mId j))))).run
        (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
      PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C
        { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
            ready0 := Function.update sS.hyb.p1.ready0 mId
              (Function.update (sS.hyb.p1.ready0 mId) j true) } } }
        sF (c0Eff (cap κ) κ sS sF ω))) :
    C0Step cap κ C (.inr (.inr (.outer (.check0Com mId j)))) (sS, sF) := by
  let rd' := Function.update sS.hyb.p1.ready0 mId (Function.update (sS.hyb.p1.ready0 mId) j true)
  let p1a := { sS.hyb.p1 with ready0 := rd' }
  let sSa := { sS with hyb := { sS.hyb with p1 := p1a } }
  have hallOld : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = false :=
    C0SessInv.not_allReady_of_ready_false hj hrdF
  rcases Option.isSome_iff_exists.mp
      ((hInv.sess mId).choiceImp j ((hInv.sess mId).recvImp j hrvJ).1).2 with ⟨sp, hreqS⟩
  dsimp only at hreqS
  let sSb : List Bool → HComMulSimState := fun cs =>
    let r := populateP1Choices (cap κ) κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
    { sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 }
  have hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer (.check0Com mId j))))).run (sS, sF)) =
      (uniformList (mulCheckReps κ)).bind fun cs =>
        PMF.pure (.inr (.inl .ack), (sSb cs, sF)) := by
    erw [closeEval_sim_outer cap κ C _ sS sF rfl]
    simp only [hComMulSimNetP1, h1, hg, h0, decide_true, Bool.true_and, hok', ↓reduceIte,
      Function.update_self, hallNew, hreqS]
    rw [simEval_sample_bind simOutTag, eval_uniformBits]
    congr 1
    funext cs
    exact simEval_pure simOutTag _ _
  have hrvAll : ∀ k < mulCheckReps κ, (sS.hyb.p1.recvV mId k).isSome = true := fun k hk => by
    have h := (allNat_eq_true_iff _ _).mp hallNew k hk
    by_cases hkj : k = j
    · exact hkj ▸ hrvJ
    · rw [Function.update_of_ne hkj] at h
      exact ((hInv.sess mId).readyImp k h).1
  let L : StateLens (C0CoinSpace (cap κ) κ) (Fin (mulCheckReps κ) → Bool) :=
    StateLens.funUpdate ⟨mId, hm⟩
  let G : (Fin (mulCheckReps κ) → Bool) → C0CoinSpace (cap κ) κ →
      PMF (HComMulExecSpec (.inr (.inr (.outer (.check0Com mId j)))) × HComMulRealState) :=
    fun g ω => PMF.pure (.inr (.inl .ack),
      mkRealState (cap κ) κ C sSa sF (c0Eff (cap κ) κ sS sF (L.set ω g)))
  have hG : ∀ g ω x, G g (L.set ω x) = G g ω := fun g ω x => by
    dsimp only [G]
    rw [L.set_set]
  have hbudDrop : (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + c0Budget (cap κ) κ (sSa, sF) ≤
      c0Budget (cap κ) κ (sS, sF) :=
    c0Budget_barrier_drop hm hallOld (by simp [sSa, p1a, rd', hallNew])
      (fun m hmm => Function.update_of_ne hmm _ _) rfl
  have hbudEq : ∀ cs, c0Budget (cap κ) κ (sSb cs, sF) = c0Budget (cap κ) κ (sSa, sF) := fun cs => by
    have hps := populateP1Choices_spec (cap κ) κ mId sp cs sS.ot p1a sS.hcom
      (mulCheckReps κ) le_rfl
    exact c0Budget_congr (fun m _ => by
      dsimp only [sSb, sSa]
      rw [hps.p1Fields])
      (by
        dsimp only [sSb, sSa]
        rw [hps.p1Fields])
  cases hhi : c0HonestIdx (cap κ) κ sS mId with
  | some jStar =>
    have hjS : jStar < mulCheckReps κ := (c0HonestIdx_some_imp hreqS hhi).1
    have hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C)
        (.inr (.inr (.outer (.check0Com mId j)))) (sS, sF) := by
      dsimp only [KernelStepEq, c0Kernel, mkKernel]
      erw [hsim, PMF.bind_map, PMF.bind_bind (uniformList (mulCheckReps κ))]
      have hlhs : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
          (.inr (.inr (.outer (.check0Com mId j))))).run
          (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
          G (ω ⟨mId, hm⟩) ω := fun ω => by
        rw [hrealOk ω]
        dsimp only [G]
        erw [L.set_get]
      simp only [Function.comp_def, hlhs]
      erw [L.uniform_expose_row_except ⟨jStar, hjS⟩ G hG]
      congr 1
      funext cs
      erw [PMF.pure_bind, PMF.map_comp]
      change _ = (PMF.uniformOfFintype (C0CoinSpace (cap κ) κ)).bind fun ω =>
        PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
          mkRealState (cap κ) κ C (sSb cs) sF (c0Eff (cap κ) κ (sSb cs) sF ω))
      congr 1
      funext ω
      rw [c0_check0Com_pop_mkReal h0 h1 cs hInv hm hj hrvAll hrdF hallNew ω]
      dsimp only [G, L]
      simp only [hhi]
      congr 5
      funext k
      by_cases hkj : k = ⟨jStar, hjS⟩
      · subst hkj
        simp [StateLens.funUpdate]
      · have hne : k.val ≠ jStar := fun he => hkj (Fin.ext he)
        simp [Function.update_of_ne hkj, hne]
    refine c0Step_of_exact hex fun y hy => ?_
    erw [hsim, PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨cs, _, hy⟩
    erw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨c0_check0Com_pop_inv h1 cs hInv hm hj hrvJ hrdF hreqS hR hmR hmU hallNew
        (fun hn => by
          rw [hhi] at hn
          cases hn),
      (hbudEq cs).le.trans (le_trans le_add_self hbudDrop)⟩
  | none =>
    have hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C)
        (.inr (.inr (.outer (.check0Com mId j)))) (sS, sF) := by
      dsimp only [KernelStepEq, c0Kernel, mkKernel]
      erw [hsim, PMF.bind_map, PMF.bind_bind (uniformList (mulCheckReps κ))]
      have hlhs : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
          (.inr (.inr (.outer (.check0Com mId j))))).run
          (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
          G (fun k => (List.ofFn (L.get ω)).getD k.val false) ω := fun ω => by
        rw [hrealOk ω]
        have hg' : (fun k : Fin (mulCheckReps κ) =>
            (List.ofFn (L.get ω)).getD k.val false) = L.get ω :=
          funext fun k => List.getD_ofFn_of_lt _ k.isLt false
        rw [hg']
        dsimp only [G]
        rw [L.set_get]
      simp only [Function.comp_def, hlhs]
      erw [L.uniform_expose_uniformList L.get (fun ω => by
          simp only [L.get_set]
          exact Function.bijective_id)
        (fun cs ω => G (fun k => cs.getD k.val false) ω) (fun cs ω x => hG _ ω x)]
      congr 1
      funext cs
      erw [PMF.pure_bind, PMF.map_comp]
      change _ = (PMF.uniformOfFintype (C0CoinSpace (cap κ) κ)).bind fun ω =>
        PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
          mkRealState (cap κ) κ C (sSb cs) sF (c0Eff (cap κ) κ (sSb cs) sF ω))
      congr 1
      funext ω
      rw [c0_check0Com_pop_mkReal h0 h1 cs hInv hm hj hrvAll hrdF hallNew ω]
      dsimp only [G]
      simp only [hhi]
      rfl
    have hnone : ∀ k < mulCheckReps κ,
        c0SessHonest (cap κ) κ sS.hcom sS.ot sp mId k = false := fun k hk => by
      simp only [c0HonestIdx, hreqS] at hhi
      exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hhi k (List.mem_range.mpr hk))
    exact c0Step_uniformList_bad (c0BadChoices (cap κ) κ sS.hcom sS.ot sp mId)
      (c0Budget (cap κ) κ (sSa, sF)) hsim hex hbudDrop fun cs hlen hne =>
      ⟨c0_check0Com_pop_inv h1 cs hInv hm hj hrvJ hrdF hreqS hR hmR hmU hallNew
          (fun _ => c0BadChoices_ne_imp hlen hnone hne),
        (hbudEq cs).le⟩

theorem c0_step_check0Com {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.check0Com mId j)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.recvV mId j).isSome && !sS.hyb.p1.ready0 mId j &&
      !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨⟨hm, hj⟩, hrvJ⟩, hrdF⟩, _⟩ :
        (((mId < cap κ ∧ j < mulCheckReps κ) ∧ (sS.hyb.p1.recvV mId j).isSome = true) ∧
          sS.hyb.p1.ready0 mId j = false) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hg
    let oR := (sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1
    let okR := pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom
    let okU := pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom
    have hrealPoll : ∀ ω,
        Machine.closeEval (((hComMulRealEager cap κ C).handle
          (.inr (.inr (.outer (.check0Com mId j))))).run
          (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
        if (oR == some (.committed (slotR (cap κ) κ mId)) && okR && okU) = true then
          PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C
            { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
                ready0 := Function.update sS.hyb.p1.ready0 mId
                  (Function.update (sS.hyb.p1.ready0 mId) j true) } } }
            sF (c0Eff (cap κ) κ sS sF ω))
        else PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω)) := fun ω => by
      erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
        Option.isSome_map, hg]
      rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _)]
      simp only [(hcomAnd_stepInput_snd_query 1 _).1,
        splitHCom_queryCommit_aux hInv.hcom _ 1 (c_le_slotR _ _ _)]
      rw [realOuterEval_bind_of_pure (runFrom_eager_pollCommits h1 _ _ _),
        realOuterEval_bind_of_pure (runFrom_eager_pollCommits h1 _ _ _)]
      simp only [splitHCom_pollCommits_aux _ 1 _ _ (fun k _ => c_le_slotMaskR _ _ _ _ k),
        splitHCom_pollCommits_aux _ 1 _ _ (fun k _ => c_le_slotMaskU _ _ _ _ k)]
      by_cases hok : (oR == some (.committed (slotR (cap κ) κ mId)) && okR && okU) = true
      · simp only [oR, okR, okU] at hok
        simp only [hok, ↓reduceIte, oR, okR, okU]
        exact realOuterEval_pure _ _ _
      · simp only [oR, okR, okU] at hok
        simp only [hok, Bool.false_eq_true, ↓reduceIte, oR, okR, okU]
        exact realOuterEval_pure _ _ _
    by_cases hok : (oR == some (.committed (slotR (cap κ) κ mId)) && okR && okU) = true
    · have ⟨⟨hoR, hokR⟩, hokU⟩ :
          (oR = some (.committed (slotR (cap κ) κ mId)) ∧ okR = true) ∧ okU = true := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hok
      have hR : ((sS.hcom.hcom.bank 0).bits (slotR (cap κ) κ mId)).isSome = true :=
        hInv.hcom.comDelivS 0 _ (queryCommit_eq_committed_imp hoR)
      have hmR : ∀ t < 2 * mulCheckReps κ,
          ((sS.hcom.hcom.bank 0).bits (slotMaskR (cap κ) κ mId j t)).isSome = true := fun t ht =>
        hInv.hcom.comDelivS 0 _ (queryCommit_eq_committed_imp
          ((pollCommitsPure_eq_true_iff _ _ _ _).mp hokR t ht))
      have hmU : ∀ t < mulOTLen κ,
          ((sS.hcom.hcom.bank 0).bits (slotMaskU (cap κ) κ mId j t)).isSome = true := fun t ht =>
        hInv.hcom.comDelivS 0 _ (queryCommit_eq_committed_imp
          ((pollCommitsPure_eq_true_iff _ _ _ _).mp hokU t ht))
      let rd' := Function.update sS.hyb.p1.ready0 mId
        (Function.update (sS.hyb.p1.ready0 mId) j true)
      let p1a := { sS.hyb.p1 with ready0 := rd' }
      let sSa := { sS with hyb := { sS.hyb with p1 := p1a } }
      have hallOld : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = false :=
        C0SessInv.not_allReady_of_ready_false hj hrdF
      by_cases hallNew : allNat (Function.update (sS.hyb.p1.ready0 mId) j true)
          (mulCheckReps κ) = true
      · exact c0_check0Com_barrier h0 h1 hInv hg hm hj hrvJ hrdF hok hR hmR hmU hallNew
          (fun ω => by rw [hrealPoll ω, ite_eq_left hok])
      · have hallNewF : allNat (Function.update (sS.hyb.p1.ready0 mId) j true)
            (mulCheckReps κ) = false := Bool.eq_false_iff.mpr hallNew
        have heff : ∀ ω, c0Eff (cap κ) κ sSa sF ω = c0Eff (cap κ) κ sS sF ω := fun ω => by
          have hc : ∀ m k, c0EffC (cap κ) κ sSa sF ω m k = c0EffC (cap κ) κ sS sF ω m k :=
            fun m k => by
              by_cases hmm : m = mId
              · subst hmm
                simp [c0EffC, sSa, p1a, rd', hallNewF, hallOld]
              · simp [c0EffC, sSa, p1a, rd', Function.update_of_ne hmm, c0HonestIdx]
          ext m k t
          · rfl
          · rfl
          · rfl
          · exact hc m k
          · simp [c0Eff, c0EffV, sSa, p1a, hc m k]
        refine c0Step_det (s' := (sSa, sF)) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          have hok' : ((sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1 ==
              some (.committed (slotR (cap κ) κ mId)) &&
              pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom &&
              pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true := hok
          simp only [hComMulSimNetP1, h1, hg, hok', h0, decide_true, Bool.true_and,
            Function.update_self, hallNewF, Bool.false_eq_true, ↓reduceIte]
          exact simEval_pure simOutTag _ _
        · rw [hrealPoll ω, ite_eq_left hok, heff ω]
        · refine ⟨hInv.corruptEq, hInv.hcom, ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩,
            hInv.bank1Supp, fun m => ?_⟩
          by_cases hmm : m = mId
          · subst hmm
            have hs := hInv.sess m
            exact { hs with
              readyImp := fun k hk => by
                simp only [sSa, p1a, rd', Function.update_self] at hk
                by_cases hkj : k = j
                · subst hkj
                  exact ⟨hrvJ, hR, hmR, hmU⟩
                · rw [Function.update_of_ne hkj] at hk
                  exact hs.readyImp k hk
              barrierPop := fun h => by
                simp only [sSa, p1a, rd', Function.update_self, hallNewF] at h
                cases h
              chal1Imp := fun k es h => by
                have := (hs.chal1Imp k es h).2.1
                rw [hallOld] at this
                cases this
              check1Imp := fun k h => by
                have := (hs.check1Imp k h).2.1
                rw [hallOld] at this
                cases this }
          · exact (hInv.sess m).frame
              ⟨rfl, rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rfl (OptExt.refl _) (OptExt.refl _) (OptExt.refl _) (fun _ _ => rfl)
              (fun _ _ _ _ => rfl)
        · refine le_of_eq (c0Budget_congr (fun m _ => ?_) rfl)
          by_cases hmm : m = mId
          · subst hmm
            simp [sSa, p1a, rd', hallNewF, hallOld]
          · simp [sSa, p1a, rd', Function.update_of_ne hmm]
    · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        have hok' : ¬ ((sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1 ==
            some (.committed (slotR (cap κ) κ mId)) &&
            pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom &&
            pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true := hok
        simp only [hComMulSimNetP1, h1, hg, hok', Bool.false_eq_true, ↓reduceIte]
        exact simEval_pure simOutTag _ _
      · rw [hrealPoll ω, ite_eq_right hok]
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
        Option.isSome_map, hg, Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Honest party-`1` action 4: `sendChal1` -/

theorem c0_step_sendChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.sendChal1 mId j)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨hm, hj⟩, _⟩ : (mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hg
    cases hc1 : sS.hyb.p1.chal1 mId j with
    | some es =>
      refine c0Step_noop (r := .inr (.inl (.challenge (some es)))) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, hc1, ↓reduceIte]
        exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg, hc1]
        exact realOuterEval_pure _ _ _
    | none =>
      by_cases hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true
      · let sS' : List Bool → HComMulSimState := fun es =>
          { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
              chal1 := Function.update sS.hyb.p1.chal1 mId
                (Function.update (sS.hyb.p1.chal1 mId) j (some es)) } } }
        have hsim : Machine.closeEval
            (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
              (.inr (.inr (.outer (.sendChal1 mId j))))).run (sS, sF)) =
            (uniformList (mulCheckReps κ)).bind fun es =>
              PMF.pure (.inr (.inl (.challenge (some es))), (sS' es, sF)) := by
          erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, hg, hc1, hall, ↓reduceIte]
          rw [simEval_sample_bind simOutTag, eval_uniformBits]
          congr 1
          funext es
          exact simEval_pure simOutTag _ _
        have hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C)
            (.inr (.inr (.outer (.sendChal1 mId j)))) (sS, sF) := by
          dsimp only [KernelStepEq, c0Kernel, mkKernel]
          erw [hsim, PMF.bind_map, PMF.bind_bind]
          have hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
              (.inr (.inr (.outer (.sendChal1 mId j))))).run
              (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
              (uniformList (mulCheckReps κ)).bind fun es =>
                PMF.pure (.inr (.inl (.challenge (some es))),
                  mkRealState (cap κ) κ C (sS' es) sF (c0Eff (cap κ) κ (sS' es) sF ω)) :=
              fun ω => by
            erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
              hc1, hall]
            rw [realOuterEval_sample_bind, eval_uniformBits]
            congr 1
          simp only [Function.comp_def, hreal]
          pmf_swap
        rcases (hInv.sess mId).barrierPop hall with ⟨sp, hreqS, _, _⟩
        have hbudDrop : (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + c0Budget (cap κ) κ (sS' [], sF) ≤
            c0Budget (cap κ) κ (sS, sF) :=
          c0Budget_chal1_drop hm hj [] rfl hc1 rfl
        have hbudEq : ∀ es, c0Budget (cap κ) κ (sS' es, sF) = c0Budget (cap κ) κ (sS' [], sF) :=
          fun es => by
            dsimp only [c0Budget, c0BudgetCount, c0SessBudget, sS']
            congr 2
            refine Finset.sum_congr rfl fun m _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hmm : m.val = mId
            · subst hmm
              by_cases hkj : k.val = j <;> simp [hkj]
            · simp [Function.update_of_ne hmm]
        let bad := c0BadChal1 (cap κ) κ sS.hcom sS.ot sp mId j
          ((sS.hyb.p1.choice mId j).getD false)
        exact c0Step_uniformList_bad bad (c0Budget (cap κ) κ (sS' [], sF)) hsim hex hbudDrop
          fun es hlen hne => ⟨⟨hInv.corruptEq, hInv.hcom,
            ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩, hInv.bank1Supp, fun m => by
              by_cases hmm : m = mId
              · subst hmm
                have hs := hInv.sess m
                exact { hs with
                  chal1Imp := fun k es' hk => by
                    simp only [sS', Function.update_self] at hk
                    by_cases hkj : k = j
                    · subst hkj
                      simp only [Function.update_self, Option.some.injEq] at hk
                      subst hk
                      exact ⟨hj, hall, hlen, fun sp' hsp' _ => by
                        rw [hreqS] at hsp'
                        cases hsp'
                        exact hne⟩
                    · rw [Function.update_of_ne hkj] at hk
                      exact hs.chal1Imp k es' hk }
              · exact (hInv.sess m).frame
                  ⟨rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  rfl (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
                  (fun _ _ => rfl) (fun _ _ _ _ => rfl)⟩, (hbudEq es).le⟩
      · refine c0Step_noop (r := .inr (.inl (.challenge none))) hInv ?_ fun ω => ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, hg, hc1, hall, Bool.false_eq_true, ↓reduceIte]
          exact simEval_pure simOutTag _ _
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg, hc1,
            hall, Bool.false_eq_true]
          exact realOuterEval_pure _ _ _
  · refine c0Step_noop (r := .inr (.inl (.challenge none))) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg,
        Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Shared post-barrier check-equation agreement -/

/-- After the `check0Com` barrier, the real effective `(v, c)` and the simulator's stored
`(vs, ch)` produce the exact same linear-check value at every coordinate `t < 2K`. -/
private theorem c0_check_expect_eq {c κ mId j t : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {ch e : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < 2 * mulCheckReps κ) (hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    (hreq : sS.hyb.p1.req mId = some sp) (hch : sS.hyb.p1.choice mId j = some ch)
    (hrv : (sS.hyb.p1.recvV mId j).isSome = true) (ω : C0CoinSpace c κ) :
    let ef := c0Eff c κ sS sF ω
    let vs := c0OTOutput κ sS.ot sp mId j ch
    let y := c0BitMaskR c κ sS.hcom mId j t ^^ (e && c0BitR c κ sS.hcom mId)
    (((ef.vList κ mId j).getD (t + 1) false ^^ (e && (ef.vList κ mId j).getD 0 false)) ^^
        (y && ef.c mId j)) =
      ((vs.getD (t + 1) false ^^ (e && vs.getD 0 false)) ^^ (y && ch)) := by
  dsimp only
  have hvEq : (c0Eff c κ sS sF ω).vList κ mId j =
      c0OTOutput κ sS.ot sp mId j (c0EffC c κ sS sF ω mId j) := by
    rw [← List.ofFn_getD_eq_of_length false (hInv.ot.otOutput_length sp mId j _)]
    simp only [MulEff.vList, c0Eff, c0EffV, hrv, ↓reduceIte, hreq]
  have hv1 : ((c0Eff c κ sS sF ω).vList κ mId j).getD (t + 1) false =
      (c0OTOutput κ sS.ot sp mId j (c0EffC c κ sS sF ω mId j)).getD (t + 1) false := by rw [hvEq]
  have hv0 : ((c0Eff c κ sS sF ω).vList κ mId j).getD 0 false =
      (c0OTOutput κ sS.ot sp mId j (c0EffC c κ sS sF ω mId j)).getD 0 false := by rw [hvEq]
  rw [hv1, hv0]
  dsimp only [c0Eff]
  have hhon : ∀ b : Bool, c0BranchOk c κ sS.hcom sS.ot sp mId j b = true →
      (((c0OTOutput κ sS.ot sp mId j b).getD (t + 1) false ^^
          (e && (c0OTOutput κ sS.ot sp mId j b).getD 0 false)) ^^
        ((c0BitMaskR c κ sS.hcom mId j t ^^ (e && c0BitR c κ sS.hcom mId)) && b)) =
      (c0BitMaskU c κ sS.hcom mId j (t + 1) ^^ (e && c0BitMaskU c κ sS.hcom mId j 0)) := by
    intro b hb
    obtain ⟨hbase, hm1, hm2⟩ := c0BranchOk_parts hb
    have hmt : c0MaskOk c κ sS.hcom sS.ot sp mId j t b = true := by
      by_cases htl : t < mulCheckReps κ
      · exact hm1 t htl
      · have h := hm2 (t - mulCheckReps κ) (by omega)
        rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt htl)] at h
    exact ((mulCheck_error_iff (c0BitR c κ sS.hcom mId) (c0BitMaskR c κ sS.hcom mId j t)
      (c0BitMaskU c κ sS.hcom mId j 0) (c0BitMaskU c κ sS.hcom mId j (t + 1))
      ((c0OTOutput κ sS.ot sp mId j b).getD 0 false)
      ((c0OTOutput κ sS.ot sp mId j b).getD (t + 1) false) b e).mpr (by
        change (e && !c0BaseOk c κ sS.hcom sS.ot sp mId j b) =
          !c0MaskOk c κ sS.hcom sS.ot sp mId j t b
        simp [hbase, hmt])).symm
  cases hhi : c0HonestIdx c κ sS mId with
  | none =>
    have hc : c0EffC c κ sS sF ω mId j = ch := by
      simp [c0EffC, hm, hj, hall, hhi, hch]
    rw [hc]
  | some jStar =>
    by_cases hjj : j = jStar
    · subst hjj
      have hsh := (c0HonestIdx_some_imp hreq hhi).2
      exact (hhon _ (c0SessHonest_branch hsh _)).trans (hhon _ (c0SessHonest_branch hsh _)).symm
    · have hc : c0EffC c κ sS sF ω mId j = ch := by
        simp [c0EffC, hm, hj, hall, hhi, hjj, hch]
      rw [hc]

/-! ### Honest party-`1` action 5: `verifyChal1` -/

/-- Shared real-vs-simulated `checkRecvPure` agreement for Sub-check 1 and Sub-check 2. -/
private theorem c0_checkRecv_eq {c κ mId j vShift : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {ch : Bool} {es : List Bool}
    {linY linA : ℕ → Bool → List ℕ} (hInv : C0Inv c κ C (sS, sF))
    (hm : mId < c) (hj : j < mulCheckReps κ) (hshift : vShift ≤ mulCheckReps κ)
    (hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    (hreq : sS.hyb.p1.req mId = some sp) (hch : sS.hyb.p1.choice mId j = some ch)
    (hrv : (sS.hyb.p1.recvV mId j).isSome = true)
    (hnuY : ∀ t e, (linY t e).all (· < c) = false)
    (hnuA : ∀ t e, (linA t e).all (· < c) = false)
    (hxorY : ∀ t e, xorBits (sS.hcom.hcom.bank 0).bits (linY t e) =
      (c0BitMaskR c κ sS.hcom mId j (vShift + t) ^^ (e && c0BitR c κ sS.hcom mId)))
    (ω : C0CoinSpace c κ) :
    checkRecvPure linY linA vShift es
        ((c0Eff c κ sS sF ω).vList κ mId j) ((c0Eff c κ sS sF ω).c mId j)
        (mulCheckReps κ)
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((c0Eff c κ sS sF ω).aux c κ)) =
      checkRecvPure linY linA vShift es
        (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom := by
  rw [splitHCom_checkRecv_aux hInv.hcom _ _ _ _ _ _ _ _
    (fun k _ => hnuY k _) (fun k _ => hnuA k _)]
  refine checkRecvPure_congr_expect (mulCheckReps κ) fun t ht y hy => ?_
  have hy' := (hInv.hcom.corruptOpenSound 0 h0 _ _ hy).2
  rw [hxorY] at hy'
  rw [← hy']
  exact c0_check_expect_eq hInv hm hj (by omega) hall hreq hch hrv ω

/-- Shared per-coordinate error relation extracted from a passing `checkRecvPure` run. -/
private theorem c0_checkRecv_error_eq {c κ mId j vShift : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    {ch : Bool} {es ys : List Bool} {linY linA : ℕ → Bool → List ℕ}
    (hInv : C0Inv c κ C (sS, sF))
    (hxorY : ∀ t e, xorBits (sS.hcom.hcom.bank 0).bits (linY t e) =
      (c0BitMaskR c κ sS.hcom mId j (vShift + t) ^^ (e && c0BitR c κ sS.hcom mId)))
    (hxorA : ∀ t e, xorBits (sS.hcom.hcom.bank 0).bits (linA t e) =
      (c0BitMaskU c κ sS.hcom mId j (vShift + t + 1) ^^ (e && c0BitMaskU c κ sS.hcom mId j 0)))
    (hpass : checkRecvPure linY linA vShift es
      (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom = .passed ys)
    {t : ℕ} (ht : t < mulCheckReps κ) :
    (es.getD t false && !c0BaseOk c κ sS.hcom sS.ot sp mId j ch) =
      !c0MaskOk c κ sS.hcom sS.ot sp mId j (vShift + t) ch := by
  obtain ⟨_, hy, ha, hrel⟩ := (checkRecvPure_passed_imp hpass).2 t ht
  have hy' := (hInv.hcom.corruptOpenSound 0 h0 _ _ hy).2
  have ha' := (hInv.hcom.corruptOpenSound 0 h0 _ _ ha).2
  rw [hxorY] at hy'
  rw [hxorA] at ha'
  rw [← ha', ← hy'] at hrel
  exact (mulCheck_error_iff _ _ _ _ _ _ ch (es.getD t false)).mp hrel

private theorem c0_verifyChal1_sound {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {ch : Bool} {es ys : List Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hlen : es.length = mulCheckReps κ)
    (hne : c0BaseOk c κ sS.hcom sS.ot sp mId j ch = false →
      es ≠ c0BadChal1 c κ sS.hcom sS.ot sp mId j ch)
    (hpass : checkRecvPure (linY1 c κ mId j) (linA1 c κ mId j) 0 es
      (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom = .passed ys) :
    c0BaseOk c κ sS.hcom sS.ot sp mId j ch = true ∧
    allNat (fun t => c0MaskOk c κ sS.hcom sS.ot sp mId j t ch) (mulCheckReps κ) = true := by
  have heq : ∀ t < mulCheckReps κ,
      (es.getD t false && !c0BaseOk c κ sS.hcom sS.ot sp mId j ch) =
        !c0MaskOk c κ sS.hcom sS.ot sp mId j t ch := fun t ht => by
    simpa [Nat.zero_add] using c0_checkRecv_error_eq h0 hInv
      (fun t e => by
        rw [Nat.zero_add, xorBits_linY1]
        rfl)
      (fun t e => by
        rw [Nat.zero_add, xorBits_linA1]
        rfl)
      hpass ht
  have hbase : c0BaseOk c κ sS.hcom sS.ot sp mId j ch = true := by
    cases hb : c0BaseOk c κ sS.hcom sS.ot sp mId j ch with
    | true => rfl
    | false =>
      exfalso
      apply hne hb
      rw [← List.ofFn_getD_eq_of_length false hlen]
      simp only [c0BadChal1]
      congr 1
      funext t
      have h := heq t.val t.isLt
      simpa [hb] using h
  refine ⟨hbase, (allNat_eq_true_iff _ _).mpr fun t ht => ?_⟩
  have h := heq t ht
  simp only [hbase, Bool.not_true, Bool.and_false] at h
  cases hm : c0MaskOk c κ sS.hcom sS.ot sp mId j t ch <;> simp [hm] at h ⊢

/-- Shared abort-on-`failed` driver for consistency sub-checks 1 and 2 (`check1Ok`/`check2Ok`). -/
private theorem c0_checkRecv_failed_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ) (q : HComMulExecQ)
    (r : HComMulExecSpec q) {sS : HComMulSimState} {sF : HComMulState} (p1Mid : MulP1State)
    (hrd : p1Mid.ready0 = sS.hyb.p1.ready0) (hch1 : p1Mid.chal1 = sS.hyb.p1.chal1)
    (heff : ∀ ω, c0Eff (cap κ) κ { sS with hyb := { sS.hyb with p1 := { p1Mid with
      aborted := Function.update p1Mid.aborted mId true } } } (sF.markAbort mId 1) ω =
      c0Eff (cap κ) κ sS sF ω)
    (hsim : Machine.closeEval (((execMachine (fHComMul cap).toProtocol
        (hComMulSim cap) κ C).handle q).run (sS, sF)) =
      PMF.pure (r,
        ({ sS with hyb := { sS.hyb with p1 := { p1Mid with
          aborted := Function.update p1Mid.aborted mId true } } }, sF.markAbort mId 1)))
    (hrealMid : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
        (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
      PMF.pure (r,
        (⟨sS.hyb.p0, { mkP1 κ p1Mid sF (c0Eff (cap κ) κ sS sF ω) with
          aborted := Function.update p1Mid.aborted mId true }⟩,
         splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
           ((c0Eff (cap κ) κ sS sF ω).aux (cap κ) κ),
         splitOT κ C sS.ot (c0Eff (cap κ) κ sS sF ω))))
    (hInv' : C0Inv (cap κ) κ C
      ({ sS with hyb := { sS.hyb with p1 := { p1Mid with
          aborted := Function.update p1Mid.aborted mId true } } }, sF.markAbort mId 1)) :
    C0Step cap κ C q (sS, sF) := by
  let sS' := { sS with hyb := { sS.hyb with p1 := { p1Mid with
    aborted := Function.update p1Mid.aborted mId true } } }
  have hbud : c0Budget (cap κ) κ (sS', sF.markAbort mId 1) ≤ c0Budget (cap κ) κ (sS, sF) :=
    c0Budget_congr (fun m _ => congrArg (fun f => allNat (f m) (mulCheckReps κ)) hrd) hch1 |>.le
  refine c0Step_det (s' := (sS', sF.markAbort mId 1)) (r := r) hsim (fun ω => ?_) hInv' hbud
  rw [hrealMid ω, heff ω]
  have h := c0_mkReal_abort1 (c := cap κ) (κ := κ) h0 h1
    { sS with hyb := { sS.hyb with p1 := p1Mid } } sF mId (c0Eff (cap κ) κ sS sF ω)
  exact congrArg PMF.pure (Prod.ext rfl h.symm)

theorem c0_step_verifyChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.verifyChal1 mId j)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.check1Ok mId j).isNone && !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hckN⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p1.check1Ok mId j = none) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hc1 : sS.hyb.p1.chal1 mId j with
    | none =>
      refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, hg, hc1, ↓reduceIte]
        cases sS.hyb.p1.choice mId j <;> cases sS.hyb.p1.recvV mId j <;>
          exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg, hc1]
        cases sS.hyb.p1.choice mId j <;> cases sS.hyb.p1.recvV mId j <;>
          exact realOuterEval_pure _ _ _
    | some es =>
      obtain ⟨_, hall, hlen, hne⟩ := (hInv.sess mId).chal1Imp j es hc1
      obtain ⟨sp, hreqS, hpop, _⟩ := (hInv.sess mId).barrierPop hall
      obtain ⟨ch, hch, hrv, _, _⟩ := hpop j hj
      dsimp only at hreqS hch hrv
      have hcrEq := c0_checkRecv_eq (vShift := 0) (es := es) h0 hInv hm hj (Nat.zero_le _) hall
        hreqS hch (by simp [hrv]) (linY1_not_user (cap κ) κ mId j)
        (linA1_not_user (cap κ) κ mId j)
        (fun t e => by
          rw [Nat.zero_add, xorBits_linY1]
          rfl)
      cases hres : checkRecvPure (linY1 (cap κ) κ mId j) (linA1 (cap κ) κ mId j) 0 es
          (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom with
      | waiting =>
        refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hc1, hres, ↓reduceIte]
          exact simEval_pure simOutTag _ _
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
            hch, hrv, hc1, Option.map_some]
          rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
          dsimp only
          rw [hcrEq ω, hres]
          exact realOuterEval_pure _ _ _
      | passed ys =>
        have hok := c0_verifyChal1_sound h0 hInv hlen
          (by simpa [hch] using hne sp hreqS) hres
        let sS' := { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
          check1Ok := Function.update sS.hyb.p1.check1Ok mId
            (Function.update (sS.hyb.p1.check1Ok mId) j (some true)) } } }
        refine c0Step_det (s' := (sS', sF)) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ le_rfl
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hc1, hres, ↓reduceIte]
          exact simEval_pure simOutTag _ _
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
            hch, hrv, hc1, Option.map_some]
          rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
          dsimp only
          rw [hcrEq ω, hres, realOuterEval_pure]
          rfl
        · refine ⟨hInv.corruptEq, hInv.hcom, ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩,
            hInv.bank1Supp, fun m => ?_⟩
          by_cases hmm : m = mId
          · subst hmm
            have hs : C0SessInv (cap κ) κ sS sF m := hInv.sess m
            exact { hs with
              check1Imp := fun k hk => by
                simp only [sS', Function.update_self] at hk
                by_cases hkj : k = j
                · subst hkj
                  exact ⟨hj, hall, fun sp' h' => by
                    rw [hreqS] at h'
                    cases h'
                    simpa [sS', hch] using hok⟩
                · rw [Function.update_of_ne hkj] at hk
                  exact hs.check1Imp k hk
              check2Imp := fun k hk => by
                obtain ⟨h1', hbr⟩ := hs.check2Imp k hk
                refine ⟨by
                  simp only [sS', Function.update_self]
                  by_cases hkj : k = j <;>
                    simp [hkj, h1'], hbr⟩ }
          · exact (hInv.sess m).frame
              ⟨rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl⟩
              rfl (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
              (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      | failed =>
        have hdF := (hInv.sess mId).deliv_false_of_check1_none hj hckN
        let p1Mid := { sS.hyb.p1 with
          check1Ok := Function.update sS.hyb.p1.check1Ok mId
            (Function.update (sS.hyb.p1.check1Ok mId) j (some false)) }
        refine c0_checkRecv_failed_abort h0 h1 mId (.inr (.inr (.outer (.verifyChal1 mId j))))
          (.inr (.inl .ack)) p1Mid rfl rfl (fun _ => rfl) ?_ (fun ω => ?_) ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
          simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hc1, hres, ↓reduceIte]
          rw [simEval_qIdealBack_bind simOutTag,
            stepBackdoor_abortMul_eq (by
              have hc : sF.cap = cap κ := hInv.hcom.capF 0
              exact hc.symm ▸ hm) hdF]
          simp only [ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
          rfl
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
            hch, hrv, hc1, Option.map_some]
          rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
          dsimp only
          rw [hcrEq ω, hres, realOuterEval_pure]
          rfl
        · have hAb := hInv.abort1 mId
          refine ⟨hAb.corruptEq, hAb.hcom, ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩,
            hInv.bank1Supp, fun m => ?_⟩
          by_cases hmm : m = mId
          · subst hmm
            have hs := hAb.sess m
            exact { hs with
              check1Imp := fun k hk => by
                simp only [p1Mid, Function.update_self] at hk
                by_cases hkj : k = j
                · subst hkj
                  simp at hk
                · rw [Function.update_of_ne hkj] at hk
                  exact hs.check1Imp k hk
              check2Imp := fun k hk => by
                obtain ⟨h1', hbr⟩ := hs.check2Imp k hk
                dsimp only at h1'
                have hkj : k ≠ j := fun he => by
                  rw [he, hckN] at h1'
                  cases h1'
                exact ⟨by simp [p1Mid, Function.update_of_ne hkj, h1'], hbr⟩ }
          · exact (hAb.sess m).frame
              ⟨rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl⟩
              rfl (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
              (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg,
        Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

/-! ### Honest party-`1` action 6: `respondChal2` -/

private theorem c0_linB2_allCommitted {c κ mId j t : ℕ} {b : HComState} {e y : Bool}
    (ht : t < mulCheckReps κ)
    (hC : (b.bits (slotChoiceC c κ mId j)).isSome = true)
    (hV : ∀ k < mulOTLen κ, (b.bits (slotRecvV c κ mId j k)).isSome = true) :
    b.allCommitted (linB2 c κ mId j t e y) = true := by
  rw [allCommitted_eq_true_iff]
  intro id hid
  dsimp only [linB2] at hid
  cases e <;> cases y <;> simp only [↓reduceIte, Bool.false_eq_true, List.append_nil,
    List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hid
  all_goals rcases hid with rfl | hrest
  all_goals first
    | exact hV _ (by
        dsimp [mulOTLen]
        omega)
    | (rcases hrest with rfl | rfl <;> first | exact hV 0 (by simp [mulOTLen]) | exact hC)

/-- Shared invariant update for setting `p1.check2Ok mId j := some ok` (both `passed` and `failed`
branches of `c0_step_respondChal2`). -/
private theorem c0_setCheck2_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {hcom' : HComAndState} {ok : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hj : j < mulCheckReps κ)
    (hck2N : sS.hyb.p1.check2Ok mId j = none)
    (hH' : SplitHComInv c (c + c * mulSlotStride κ) C hcom' sF.hcomAnd)
    (hbitsEq : ∀ i, (hcom'.hcom.bank i).bits = (sS.hcom.hcom.bank i).bits)
    (hok : ok = true → sS.hyb.p1.check1Ok mId j = some true ∧
      ∀ sp, sS.hyb.p1.req mId = some sp →
        c0BranchOk c κ hcom' sS.ot sp mId j ((sS.hyb.p1.choice mId j).getD false) = true) :
    C0Inv c κ C ({ sS with
      hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        check2Ok := Function.update sS.hyb.p1.check2Ok mId
          (Function.update (sS.hyb.p1.check2Ok mId) j (some ok)) } }
      hcom := hcom' }, sF) := by
  have hb0 : OptExt (sS.hcom.hcom.bank 0).bits (hcom'.hcom.bank 0).bits := by
    rw [hbitsEq 0]
    exact OptExt.refl _
  refine ⟨hInv.corruptEq, hH', ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩,
    fun id hge hs => hInv.bank1Supp id hge ((hbitsEq 1) ▸ hs), fun m => ?_⟩
  by_cases hmm : m = mId
  · subst hmm
    have hfr := (hInv.sess m).frame (sS' := { sS with hcom := hcom' }) (sF' := sF)
      (C0SessInv.P1SameAt.refl _ _) rfl hb0 (OptExt.refl _) (OptExt.refl _)
      (fun _ _ => congrFun (hbitsEq 1) _) (fun _ _ _ _ => congrFun (hbitsEq 1) _)
    exact { hfr with
      check2Imp := fun k hk => by
        dsimp only at hk
        rw [Function.update_self] at hk
        by_cases hkj : k = j
        · subst hkj
          rw [Function.update_self, Option.some.injEq] at hk
          exact hok hk
        · rw [Function.update_of_ne hkj] at hk
          exact hfr.check2Imp k hk
      beaverEImp := fun e he => by
        have h := (allNat_eq_true_iff _ _).mp (hfr.beaverEImp e he).1 j hj
        simp [hck2N] at h }
  · exact (hInv.sess m).frame
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl⟩
      rfl hb0 (OptExt.refl _) (OptExt.refl _)
      (fun _ _ => congrFun (hbitsEq 1) _) (fun _ _ _ _ => congrFun (hbitsEq 1) _)

theorem c0_step_respondChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ) (es : List Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.respondChal2 mId j es)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.check1Ok mId j == some true) && (sS.hyb.p1.check2Ok mId j).isNone &&
      decide (es.length = mulCheckReps κ) && !sS.hyb.p1.aborted mId) = true
  · have ⟨⟨⟨⟨⟨hm, hj⟩, hck1⟩, hck2N⟩, _⟩, _⟩ :
        ((((mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p1.check1Ok mId j = some true) ∧
          sS.hyb.p1.check2Ok mId j = none) ∧ es.length = mulCheckReps κ) ∧
          sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] using hg
    obtain ⟨_, hall, hck1Ok⟩ := (hInv.sess mId).check1Imp j hck1
    obtain ⟨sp, hreqS, hpop, _⟩ := (hInv.sess mId).barrierPop hall
    obtain ⟨ch, hch, hrv, hbC, hbV⟩ := hpop j hj
    dsimp only at hreqS hch hrv hbC hbV
    obtain ⟨hbase, hm1⟩ := by simpa [hch] using hck1Ok sp hreqS
    have hcrEq := c0_checkRecv_eq (vShift := mulCheckReps κ) (es := es) h0 hInv hm hj le_rfl hall
      hreqS hch (by simp [hrv]) (linY2_not_user (cap κ) κ mId j) (linA2_not_user (cap κ) κ mId j)
      (xorBits_linY2 (sS.hcom.hcom.bank 0).bits (cap κ) κ mId j)
    cases hres : checkRecvPure (linY2 (cap κ) κ mId j) (linA2 (cap κ) κ mId j) (mulCheckReps κ) es
        (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom with
    | waiting =>
      refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hres, ↓reduceIte]
        exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
          hch, hrv, Option.map_some]
        rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
        dsimp only
        rw [hcrEq ω, hres]
        exact realOuterEval_pure _ _ _
    | passed ys =>
      let vs := c0OTOutput κ sS.ot sp mId j ch
      let as : List Bool := List.ofFn fun t : Fin (mulCheckReps κ) =>
        ((vs.getD (mulCheckReps κ + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
          (ys.getD t.val false && ch))
      have hopenSim : openB2Pure (cap κ) κ mId j es ys (mulCheckReps κ) sS.hcom =
          setOpenedB2Loop (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom :=
        openB2Pure_eq_setOpenedB2Loop
          (fun t ht => c0_linB2_allCommitted ht (by simp [hbC]) (fun k hk => by simp [hbV k hk]))
          (fun t ht => by
            rw [xorBits_linB2, hbC, hbV 0 (by simp [mulOTLen]),
              hbV (mulCheckReps κ + t + 1) (by
                dsimp [mulOTLen]
                omega),
              List.getD_ofFn_of_lt _ ht false]
            rfl)
      have hbrOk : c0BranchOk (cap κ) κ sS.hcom sS.ot sp mId j ch = true := by
        simp only [c0BranchOk, hbase, hm1, Bool.true_and, allNat_eq_true_iff]
        intro t ht
        have h := c0_checkRecv_error_eq h0 hInv
          (xorBits_linY2 (sS.hcom.hcom.bank 0).bits (cap κ) κ mId j)
          (xorBits_linA2 (sS.hcom.hcom.bank 0).bits (cap κ) κ mId j) hres ht
        simpa [hbase] using h
      let hcom' := setOpenedB2Loop (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom
      obtain ⟨hbitsEq, hb0Eq⟩ :=
        setOpenedB2Loop_bits_other (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom
      let sS' := { sS with
        hyb := { sS.hyb with p1 := { sS.hyb.p1 with
          check2Ok := Function.update sS.hyb.p1.check2Ok mId
            (Function.update (sS.hyb.p1.check2Ok mId) j (some true)) } }
        hcom := hcom' }
      have heff : ∀ ω, c0Eff (cap κ) κ sS' sF ω = c0Eff (cap κ) κ sS sF ω := fun ω =>
        hInv.eff_eq_of_ext (sS' := sS') (sF' := sF) rfl rfl rfl rfl rfl
          (by
            dsimp only [sS']
            rw [hb0Eq]
            exact OptExt.refl _) (OptExt.refl _) (OptExt.refl _) ω
      refine c0Step_det (s' := (sS', sF)) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ le_rfl
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hres, ↓reduceIte, hopenSim]
        exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
          hch, hrv, Option.map_some]
        rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
        dsimp only
        rw [hcrEq ω, hres]
        dsimp only
        rw [realOuterEval_bind_of_pure (runFrom_eager_openB2 h1 _ _ _ _ _ _ _ _),
          realOuterEval_pure]
        set ef := c0Eff (cap κ) κ sS sF ω
        have hopenReal : openB2Pure (cap κ) κ mId j es ys (mulCheckReps κ)
            (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
              (ef.aux (cap κ) κ)) =
            setOpenedB2Loop (cap κ) κ mId j es ys as (mulCheckReps κ)
              (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
                (ef.aux (cap κ) κ)) := by
          refine openB2Pure_eq_setOpenedB2Loop
            (fun t ht => c0_linB2_allCommitted ht ?_ fun k hk => ?_) (fun t ht => ?_)
          · rw [splitHCom_bits_aux_some h1 (c_le_slotChoiceC _ _ _ _) (by simp [hbC])]
            rfl
          · rw [splitHCom_bits_aux_some h1 (c_le_slotRecvV _ _ _ _ _) (by simp [hbV k hk])]
            rfl
          · have h0L : 0 < mulOTLen κ := by simp [mulOTLen]
            have htL : mulCheckReps κ + t + 1 < mulOTLen κ := by
              dsimp [mulOTLen]
              omega
            rw [xorBits_linB2,
              splitHCom_bits_aux_some h1 (c_le_slotChoiceC _ _ _ _) (by simp [hbC]),
              splitHCom_bits_aux_some h1 (c_le_slotRecvV _ _ _ _ 0) (by simp [hbV 0 h0L]),
              splitHCom_bits_aux_some h1 (c_le_slotRecvV _ _ _ _ _) (by simp [hbV _ htL])]
            simp only [Option.getD_some, MulEff.aux, decodeAuxBit1_slotChoiceC _ _ _ hj,
              decodeAuxBit1_slotRecvV _ _ _ hj h0L, decodeAuxBit1_slotRecvV _ _ _ hj htL]
            rw [← ef.vList_getD κ mId j h0L, ← ef.vList_getD κ mId j htL,
              List.getD_ofFn_of_lt _ ht false]
            obtain ⟨_, hy, _, _⟩ := (checkRecvPure_passed_imp hres).2 t ht
            have hy' := (hInv.hcom.corruptOpenSound 0 h0 _ _ hy).2
            rw [xorBits_linY2] at hy'
            rw [← hy']
            exact c0_check_expect_eq hInv hm hj (by omega) hall hreqS hch (by simp [hrv]) ω
        dsimp only
        rw [hopenReal, splitHCom_setOpenedB2Loop_aux sF.hcomAnd _, heff ω]
      · exact c0_setCheck2_inv hInv hj hck2N
          (SplitHComInv.setOpenedB2LoopS h1 κ mId j es ys as (mulCheckReps κ) hInv.hcom)
          hbitsEq fun _ => ⟨hck1, fun sp' h' => by
            rw [hreqS] at h'
            cases h'
            simpa [hcom', hch, c0BranchOk, c0BaseOk, c0MaskOk, c0BitR, c0BitMaskR, c0BitMaskU,
              hbitsEq 0] using hbrOk⟩
    | failed =>
      have hdF := (hInv.sess mId).deliv_false_of_check2_ne hj (by simp [hck2N])
      let p1Mid := { sS.hyb.p1 with
        check2Ok := Function.update sS.hyb.p1.check2Ok mId
          (Function.update (sS.hyb.p1.check2Ok mId) j (some false)) }
      refine c0_checkRecv_failed_abort h0 h1 mId (.inr (.inr (.outer (.respondChal2 mId j es))))
        (.inr (.inl .ack)) p1Mid rfl rfl (fun _ => rfl) ?_ (fun ω => ?_)
        (c0_setCheck2_inv (hInv.abort1 mId) hj hck2N (hInv.abort1 mId).hcom
          (fun _ => rfl) (fun h => by cases h))
      · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
        simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hres, ↓reduceIte]
        rw [simEval_qIdealBack_bind simOutTag,
          stepBackdoor_abortMul_eq (by
            have hc : sF.cap = cap κ := hInv.hcom.capF 0
            exact hc.symm ▸ hm) hdF]
        simp only [ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
        rfl
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
          hch, hrv, Option.map_some]
        rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
        dsimp only
        rw [hcrEq ω, hres, realOuterEval_pure]
        rfl
  · refine c0Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF rfl]
      simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg,
        Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

end Cslib.Crypto.Protocols.UC
