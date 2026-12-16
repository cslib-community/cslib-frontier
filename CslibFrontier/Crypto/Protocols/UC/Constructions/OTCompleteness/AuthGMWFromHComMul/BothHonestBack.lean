/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.BothHonestState
import CslibFrontier.Probability.Product

/-!
# Both-Honest `fHComMul` Backdoor Steps for `authGMW2Protocol`

Proves the single-step kernel-intertwining predicate `AuthGMW2BH.StepOK` for every direct
`fHComMul` backdoor query (`HComMulBackdoor`) when neither party is corrupted (`0 ∉ C ∧ 1 ∉ C`),
in this library's call-bounded, static-corruption, pull-based UC port model (adapting
[Canetti2020], Section 4). The full both-honest execution equality, single-corrupt regimes
(`C = {0}`, `{1}`), full `Realizes`, and honest-run completeness are not proved in the library yet
and are tracked by #1212.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.bind_coins_update`: single-coordinate resampling invariance
  for `PMF.uniformOfFintype (Coins c)`.
* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.step_backdoor`: single-step kernel intertwining and
  invariant preservation for all `HComMulBackdoor` queries when `0 ∉ C ∧ 1 ∉ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMW2BH

open Cslib.Probability

private theorem back_hcomAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (q : HComAndBackdoor) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.hcomAnd q))))) (sS, sF) := by
  have hbk := agmw_hcomAnd_stepBackdoor_bits sS.hm.hcomAnd q
  refine stepOK_back_det (fun ω => ?_) ?_
  · set f := coinAt ω
    set iv := sF.inputVal
    let hm' : HComMulState := { sS.hm with hcomAnd := (sS.hm.hcomAnd.stepBackdoor q).2 }
    obtain ⟨hmul, hsb⟩ := bhMul_slot_congr_hm (c := cap κ) (sS := sS) (hm' := hm') (iv := iv)
      (f := f) (fun s _ _ => congrFun (hbk s).2.2 _) (fun _ => rfl)
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor]
    congr 1
    change (_, _) = (_, mkHM (cap κ) { sS with hm := hm' } iv f)
    cases q with
    | hcom hq =>
      obtain ⟨hr, hbk'⟩ := ((mkHM_pubEq (cap κ) sS iv f).bank_eq hq.sender).stepBackdoor hq.cmd
      refine Prod.ext (by
        dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
        simp only [agmwBank] at hr
        rw [hr])
        (hm_ext rfl (fun k => ?_) rfl (fun m => by
          simp only [mkHM, hmul]
          rfl))
      by_cases hk : k = hq.sender
      · subst hk
        have hrb :
            ((agmwBank (mkHM (cap κ) sS iv f) hq.sender).stepBackdoor hq.cmd).2.bits =
              (agmwBank (mkHM (cap κ) sS iv f) hq.sender).bits := by
          simpa [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor] using
            (agmw_hcomAnd_stepBackdoor_bits (mkHM (cap κ) sS iv f).hcomAnd
              (.hcom ⟨hq.sender, hq.cmd⟩) hq.sender).1
        refine HComState.ext
          (by simpa [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor, mkHM, hm'] using
            hbk'.cap_eq) (funext fun id => ?_)
          (by simpa [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor, mkHM, hm'] using
            hbk'.comDeliv_eq)
          (by simpa [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor, mkHM, hm'] using
            hbk'.opened_eq)
          (by simpa [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor, mkHM, hm'] using
            hbk'.openDeliv_eq)
          (by simpa [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor, mkHM, hm'] using
            hbk'.aborted_eq)
        change (Function.update (mkHM (cap κ) sS iv f).hcomAnd.hcom.bank hq.sender
            ((agmwBank (mkHM (cap κ) sS iv f) hq.sender).stepBackdoor hq.cmd).2 hq.sender).bits id =
          (agmwBank (mkHM (cap κ) { sS with hm := hm' } iv f) hq.sender).bits id
        rw [Function.update_self, hrb, mkHM_bits, mkHM_bits,
          show (agmwBank hm' hq.sender).bits = (agmwBank sS.hm hq.sender).bits from
            (hbk hq.sender).1, hsb]
      · simp only [mkHM, hsb]
        simp only [agmwBank, hm', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          Function.update_of_ne hk]
        congr 1
    | queryAnd s d =>
      dsimp only [hm', HComAndState.stepBackdoor, mkHM, agmwBank]
      cases sS.hm.hcomAnd.andSlots s d <;> rfl
    | deliverAnd s d =>
      dsimp only [hm', HComAndState.stepBackdoor]
      have hab : ((mkHM (cap κ) sS iv f).hcomAnd.hcom.bank s).aborted =
          (sS.hm.hcomAnd.hcom.bank s).aborted := rfl
      have has : (mkHM (cap κ) sS iv f).hcomAnd.andSlots = sS.hm.hcomAnd.andSlots := rfl
      simp only [hab, has]
      by_cases ha : (!(sS.hm.hcomAnd.hcom.bank s).aborted) = true
      · simp only [ite_eq_left ha]
        cases sS.hm.hcomAnd.andSlots s d <;> rfl
      · simp only [ite_eq_right ha]
    | abortAnd s d =>
      dsimp only [hm', HComAndState.stepBackdoor]
      have has : (mkHM (cap κ) sS iv f).hcomAnd.andSlots = sS.hm.hcomAnd.andSlots := rfl
      simp only [has]
      cases sS.hm.hcomAnd.andSlots s d <;> rfl
  · exact { hI with
      hm_cap := fun k => (hbk k).2.1.trans (hI.hm_cap k)
      hm_bits_false := fun k id b hb => hI.hm_bits_false k id b ((hbk k).1 ▸ hb)
      p_openLin := fun k w r => by
        change (((sS.hm.hcomAnd.stepBackdoor q).2.hcom.bank k).opened _).isSome = _
        rw [(hbk k).2.2]
        exact hI.p_openLin k w r
      b_occ := fun k id => by
        change (((sS.hm.hcomAnd.stepBackdoor q).2.hcom.bank k).bits id).isSome = _
        rw [(hbk k).1]
        exact hI.b_occ k id }

private theorem back_commitMulOut {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (mId : ℕ) (i : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.commitMulOut mId i))))) (sS, sF) := by
  by_cases hlt : mId < sS.hm.cap
  · cases hr0 : (sS.hm.mulSlots mId).req 0 with
    | none =>
      exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hr0])
        (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_req, hlt, hr0])
    | some sp =>
      rcases hsh : (sS.hm.mulSlots mId).shares with _ | ⟨u, v⟩
      · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hr0, hsh])
          (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_req, mkHM_shares,
            hlt, hr0, hsh])
      · cases hI.hm_shares_false mId (u, v) hsh
        obtain ⟨hU, hV⟩ := mulReq_outSlot ((hI.m_req 0 mId).symm.trans hr0)
        have hid : (if i = 0 then sp.idU else sp.idV) = mulOutSlot mId := by
          split_ifs <;> assumption
        by_cases hnone : (agmwBank sS.hm i).bits (mulOutSlot mId) = none
        · let sl' := { sS.hm.mulSlots mId with
            outCommitted := Function.update (sS.hm.mulSlots mId).outCommitted i true }
          have hS : agmwSimStepBackdoor (.commitMulOut mId i) sS.hm =
              (.ack, (sS.hm.setMul mId sl').setBankBit i (mulOutSlot mId) false) := by
            dsimp only [agmwSimStepBackdoor, sl']
            simp only [hlt, hr0, hsh, hid, hnone, ↓reduceIte, ite_self]
          refine stepOK_back_det (fun ω => ?_) ?_
          · let c := cap κ
            set f := coinAt ω
            set iv := sF.inputVal
            have hM := mkHM_setMul_same_req c sS iv f mId sl' rfl
            have hsb := (bhMul_slot_congr_hm (c := c) (sS := sS) (hm' := sS.hm.setMul mId sl')
              (iv := iv) (f := f) (fun _ _ _ => rfl)
              (fun m => by by_cases hm : m = mId <;> simp [HComMulState.setMul, hm, sl'])).2
            have hbit' : bhSlotBit c { sS with hm := sS.hm.setMul mId sl' } iv f i
                (mulOutSlot mId) = agmwPickShare i (bhMulShares c sS iv f mId) := by
              rw [hsb, bhSlotBit_mulOut]
            rw [hS]
            simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_req, mkHM_shares, mkHM_out,
              mkHM_deliv, mkHM_abort, mkHM_bits_raw, hlt, hr0, hsh, Option.isSome_some, hid,
              hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            refine congrArg (fun x : HComMulState =>
              (pure (HComMulBackR.ack, x) : ProbComp _)) ?_
            have hM' : (mkHM c sS iv f).setMul mId
                { req := (sS.hm.mulSlots mId).req
                  shares := some (bhMulShares c sS iv f mId)
                  outCommitted := Function.update (sS.hm.mulSlots mId).outCommitted i true
                  delivered := (sS.hm.mulSlots mId).delivered
                  aborted := (sS.hm.mulSlots mId).aborted } =
                mkHM c { sS with hm := sS.hm.setMul mId sl' } iv f := by
              simpa [sl', hsh] using hM
            rw [hM']
            exact mkHM_setBankBit hbit'
          · rw [hS]
            dsimp only
            have hms : ∀ m, ((sS.hm.setMul mId sl').mulSlots m).req = (sS.hm.mulSlots m).req ∧
                ((sS.hm.setMul mId sl').mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
                ((sS.hm.setMul mId sl').mulSlots m).delivered = (sS.hm.mulSlots m).delivered :=
              fun m => by by_cases hm : m = mId <;> simp [HComMulState.setMul, hm, sl']
            exact { hI with
              hm_cap := fun k => (bank_cap_set ..).trans (hI.hm_cap k)
              hm_bits_false := bank_bits_false_set hI.hm_bits_false i _
              hm_shares_false := fun m uv hs => hI.hm_shares_false m uv ((hms m).2.1 ▸ hs)
              p_shCom_and := fun k w hs ha => by
                change ((sS.hm.setMul mId sl').mulSlots _).delivered k = true ∧
                  ((sS.hm.setMul mId sl').mulSlots _).delivered k = true
                rw [(hms _).2.2, (hms _).2.2]
                exact hI.p_shCom_and k w hs ha
              p_openSent := fun k w r ho => by
                obtain ⟨a, b, d⟩ := hI.p_openSent k w r ho
                exact ⟨a, b, (hms _).2.2.symm ▸ d⟩
              p_openLin := fun k w r => by
                rw [bank_opened_set]
                exact hI.p_openLin k w r
              b_occ := fun k id => by
                rw [bank_bits_set_isSome]
                change (if k = i ∧ id = mulOutSlot mId then true else
                  ((agmwBank sS.hm k).bits id).isSome) = _
                rw [hI.b_occ]
                rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
                · simp [(mulOutSlot_ne_zero mId).symm, slotOcc_zero]
                · simp [(mulOutSlot_ne_share mId w).symm, slotOcc_share]
                · simp [(mulOutSlot_ne_locAnd mId w).symm, slotOcc_locAnd]
                · simp only [mulOutSlot_inj, slotOcc_mulOut]
                  by_cases hm : m = mId <;> by_cases hk : k = i <;>
                    simp [HComMulState.setBankBit, HComMulState.setMul, sl', hm, hk]
              m_req := fun k m => by
                change ((sS.hm.setMul mId sl').mulSlots m).req k = _
                rw [(hms m).1]
                exact hI.m_req k m
              m_shares_req := fun m hs => by
                change ∃ sp, ((sS.hm.setMul mId sl').mulSlots m).req 0 = some sp ∧
                  ((sS.hm.setMul mId sl').mulSlots m).req 1 = some sp
                rw [(hms m).1]
                exact hI.m_shares_req m ((hms m).2.1 ▸ hs)
              m_out_shares := fun m k ho => by
                change ((sS.hm.setMul mId sl').mulSlots m).shares.isSome = true
                rw [(hms m).2.1]
                by_cases hm : m = mId
                · subst hm
                  simp [hsh]
                · exact hI.m_out_shares m k (by
                    simpa [HComMulState.setBankBit, HComMulState.setMul, hm] using ho)
              m_deliv_out := fun m k hd => by
                obtain ⟨o0, o1⟩ := hI.m_deliv_out m k ((hms m).2.2 ▸ hd)
                dsimp only at o0 o1
                by_cases hm : m = mId
                · subst hm
                  constructor
                  · by_cases hk : (0 : Fin 2) = i <;>
                      simp [HComMulState.setBankBit, HComMulState.setMul, sl', hk, o0]
                  · by_cases hk : (1 : Fin 2) = i <;>
                      simp [HComMulState.setBankBit, HComMulState.setMul, sl', hk, o1]
                · simpa [HComMulState.setBankBit, HComMulState.setMul, hm] using And.intro o0 o1 }
        · have his : ((agmwBank sS.hm i).bits (mulOutSlot mId)).isSome = true := by
            cases hb : (agmwBank sS.hm i).bits (mulOutSlot mId) <;> simp_all
          exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hr0, hsh, hid, hnone])
            (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_req, mkHM_shares,
              mkHM_bits_raw, hlt, hr0, hsh, hid, his])
  · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt])
      (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, hlt])

private theorem back_deliverMul {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (hcor : sS.hm.corrupt = ∅) (mId : ℕ) (i : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.deliverMul mId i))))) (sS, sF) := by
  by_cases hlt : mId < sS.hm.cap
  · by_cases had : (!(sS.hm.mulSlots mId).aborted i && !(sS.hm.mulSlots mId).delivered i) = true
    · cases hr0 : (sS.hm.mulSlots mId).req 0 with
      | none =>
        exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, had, hr0])
          (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_abort, mkHM_deliv,
            mkHM_req, hlt, had, hr0])
      | some sp =>
        rcases hsh : (sS.hm.mulSlots mId).shares with _ | ⟨u, v⟩
        · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, had, hr0, hsh])
            (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_abort, mkHM_deliv,
              mkHM_req, mkHM_shares, hlt, had, hr0, hsh])
        · cases hI.hm_shares_false mId (u, v) hsh
          obtain ⟨hU, hV⟩ := mulReq_outSlot ((hI.m_req 0 mId).symm.trans hr0)
          by_cases ho : (sS.hm.mulSlots mId).outCommitted 0 = true ∧
              (sS.hm.mulSlots mId).outCommitted 1 = true
          · obtain ⟨o0, o1⟩ := ho
            have i0 : ((agmwBank sS.hm 0).bits (mulOutSlot mId)).isSome = true :=
              (hI.b_mulOut 0 mId).trans o0
            have i1 : ((agmwBank sS.hm 1).bits (mulOutSlot mId)).isSome = true :=
              (hI.b_mulOut 1 mId).trans o1
            obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp i0
            obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp i1
            have hb0' : (agmwBank sS.hm 0).bits (mulOutSlot mId) = some false :=
              hI.hm_bits_false 0 _ b0 hb0 ▸ hb0
            have hb1' : (agmwBank sS.hm 1).bits (mulOutSlot mId) = some false :=
              hI.hm_bits_false 1 _ b1 hb1 ▸ hb1
            let sl' := { sS.hm.mulSlots mId with
              delivered := Function.update (sS.hm.mulSlots mId).delivered i true }
            have hS : agmwSimStepBackdoor (.deliverMul mId i) sS.hm =
                (.ack, sS.hm.setMul mId sl') := by
              dsimp only [agmwSimStepBackdoor, sl']
              simp only [hlt, had, hr0, hsh, hU, hV, o0, o1, hb0', hb1', or_true, and_self,
                ↓reduceIte]
            refine stepOK_back_det (fun ω => ?_) ?_
            · rw [hS]
              simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_corrupt, mkHM_abort, mkHM_deliv,
                mkHM_req, mkHM_shares, mkHM_out, mkHM_bits_raw, hlt, had, hr0, hsh,
                Option.isSome_some, hU, hV, o0, o1, i0, i1, bhSlotBit_mulOut, agmwPickShare,
                Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, or_true, and_self, ↓reduceIte]
              refine congrArg (fun x : HComMulState =>
                (pure (HComMulBackR.ack, x) : ProbComp _)) ?_
              simpa [sl', hsh] using
                mkHM_setMul_same_req (cap κ) sS sF.inputVal (coinAt ω) mId sl' rfl
            · rw [hS]
              exact hI.of_setMul mId sl' rfl rfl
                (fun k hk => by by_cases e : k = i <;> simp [sl', e, hk])
                (hI.hm_shares_false mId) (hI.m_shares_req mId) (hI.m_out_shares mId)
                (fun _ _ => ⟨o0, o1⟩)
          · exact stepOK_back_noop hI
              (by simp only [agmwSimStepBackdoor, hlt, had, hr0, hsh, hcor, Finset.notMem_empty,
                    false_or, ↓reduceIte]
                  rw [ite_eq_right fun ⟨a, b, _⟩ => ho ⟨a, b⟩])
              (fun _ => by
                simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_corrupt, mkHM_abort,
                  mkHM_deliv, mkHM_req, mkHM_shares, mkHM_out, hlt, had, hr0, hsh,
                  Option.isSome_some, hcor, Finset.notMem_empty, false_or, ↓reduceIte]
                rw [ite_eq_right fun ⟨a, b, _⟩ => ho ⟨a, b⟩])
    · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, had])
        (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_abort, mkHM_deliv, hlt, had])
  · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt])
      (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, hlt])

/-- Resampling a single coordinate of the uniform coin table preserves the law of any
continuation `F`. -/
theorem bind_coins_update {c : ℕ} {δ : Type} (i : Fin (6 * c + 1)) (F : Coins c → PMF δ) :
    ((PMF.uniformOfFintype (Coins c)).bind fun ω =>
      (PMF.uniformOfFintype Bool).bind fun u => F (Function.update ω i u)) =
      (PMF.uniformOfFintype (Coins c)).bind F :=
  (PMF.bind_comm _ _ _).trans
    (Cslib.Probability.PMF.bind_uniformOfFintype_update (ι := Fin (6 * c + 1)) (γ := Bool) i F).symm

private theorem back_computeMul_fire {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (hcor : sS.hm.corrupt = ∅) {mId : ℕ} (cs : Bool) {sp : MulSpec} {aS bS : Bool}
    (hlt : mId < sS.hm.cap) (hsh : (sS.hm.mulSlots mId).shares = none)
    (hr0 : (sS.hm.mulSlots mId).req 0 = some sp) (hr1 : (sS.hm.mulSlots mId).req 1 = some sp)
    (haS : (agmwBank sS.hm 0).bits sp.idA = some aS)
    (hbS : (agmwBank sS.hm 1).bits sp.idB = some bS) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.computeMul mId cs))))) (sS, sF) := by
  have hmLt : mId < 6 * cap κ + 1 := (hI.hm_cap 0) ▸ hlt
  let sl' := { sS.hm.mulSlots mId with shares := some (false, false) }
  let sS' : AGMWSimState := { sS with hm := sS.hm.setMul mId sl' }
  have hId : Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inr (.inr (.inr (.inr (.computeMul mId cs)))))).run (sS, sF)) =
      PMF.pure (.inr (.inr (.inr .ack)), (sS', sF)) :=
    (closeEval_authGMW2Ideal_subNet cap κ C (.inr (.computeMul mId cs)) sS sF).trans (by
      simp only [routedPure_inr, agmwSimStepBackdoor, hlt, hsh, Option.isNone_none, hr0, hr1,
        haS, hbS, hcor, ↓reduceIte, sS', sl']
      rfl)
  have hprod : ∀ f : ℕ → Bool, bhMulShares (cap κ) sS sF.inputVal f mId =
      (f mId, f mId ^^ (bhSlotBit (cap κ) sS sF.inputVal f 0 sp.idA &&
        bhSlotBit (cap κ) sS sF.inputVal f 1 sp.idB)) := fun f => by
    by_cases hcr : mId % 4 = 0 ∨ mId % 4 = 1
    · obtain ⟨a, b, ha, hb, hra, hrb⟩ := hI.req0_cross_deps hcr hr0
      rw [bhMulShares_cross (cap κ) sS sF.inputVal f hcr hr0 ha hb, ha, hb,
        bhSlotBit_share, bhSlotBit_share, hI.share_of_ready f 0 hra, hI.share_of_ready f 1 hrb]
      simp [agmwPickShare]
    · rcases mul_cases mId with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
      · exact (hcr (Or.inl (by
          dsimp only [agmwMulAB]
          omega))).elim
      · exact (hcr (Or.inr (by
          dsimp only [agmwMulBA]
          omega))).elim
      · have h0' := hI.m_req_pad 0 w r
        rw [hr0] at h0'
        split_ifs at h0'
        cases h0'
        have hnsent : (sS.party (1 - r)).openSent w r = false := by
          cases ho : (sS.party (1 - r)).openSent w r with
          | false => rfl
          | true =>
            have hd := (hI.p_openSent (1 - r) w r ho).2.2
            have hs := hI.m_out_shares _ 0 (hI.m_deliv_out _ _ hd).1
            rw [hsh] at hs
            cases hs
        rw [bhMulShares_pad]
        simp [agmwSpecPad, bhSlotBit_zero, bhPad, hnsent]
  refine ⟨?_, fun y hy => ?_⟩
  · refine (PMF.bind_map _ _ _).trans ?_
    have hR : ∀ ω : Coins (cap κ),
        Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
          (.inr (.inr (.inr (.inr (.computeMul mId cs)))))).run (mkReal (cap κ) (sS, sF) ω)) =
        (PMF.uniformOfFintype Bool).bind fun u =>
          PMF.pure ((.inr (.inr (.inr .ack)) : AGMWRealR),
            mkReal (cap κ) (sS', sF) (Function.update ω ⟨mId, hmLt⟩ u)) := fun ω => by
      refine (closeEval_authGMW2Real_subNet_inr cap κ C (.computeMul mId cs) _ _).trans ?_
      set f := coinAt ω
      set iv := sF.inputVal
      have hsb : (mkHM (cap κ) sS iv f).stepBackdoor (.computeMul mId cs) = (do
          let u ← unifBool
          pure (.ack, (mkHM (cap κ) sS iv f).setMul mId { (mkHM (cap κ) sS iv f).mulSlots mId with
            shares := some (u, u ^^ (bhSlotBit (cap κ) sS iv f 0 sp.idA &&
              bhSlotBit (cap κ) sS iv f 1 sp.idB)) })) := by
        simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, mkHM_req, mkHM_bits_raw,
          mkHM_corrupt, hlt, hsh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.isNone_none, hr0, hr1, haS, hbS, Option.isSome_some, hcor]
      rw [hsb, ProbComp.eval_bind, eval_unifBool, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun u => ?_)
      rw [ProbComp.eval_pure, PMF.pure_map]
      set f' := coinAt (Function.update ω ⟨mId, hmLt⟩ u)
      have hun := hI.mkReal_update_unused ω hmLt u hsh
      have hpt_eq : mkParty (cap κ) sS.party sF f' = mkParty (cap κ) sS.party sF f :=
        congrArg Prod.fst hun
      have hhm_eq : mkHM (cap κ) sS iv f' = mkHM (cap κ) sS iv f := congrArg Prod.snd hun
      have ha_eq : bhSlotBit (cap κ) sS iv f' 0 sp.idA = bhSlotBit (cap κ) sS iv f 0 sp.idA := by
        simpa [mkHM_bits, haS] using congrArg (fun x => (agmwBank x 0).bits sp.idA) hhm_eq
      have hb_eq : bhSlotBit (cap κ) sS iv f' 1 sp.idB = bhSlotBit (cap κ) sS iv f 1 sp.idB := by
        simpa [mkHM_bits, hbS] using congrArg (fun x => (agmwBank x 1).bits sp.idB) hhm_eq
      have hms_eq : bhMulShares (cap κ) sS iv f' mId =
          (u, u ^^ (bhSlotBit (cap κ) sS iv f 0 sp.idA &&
            bhSlotBit (cap κ) sS iv f 1 sp.idB)) := by
        rw [hprod f', ha_eq, hb_eq, show f' mId = u from coinAt_update_self ..]
      have hM : (mkHM (cap κ) sS iv f).setMul mId { (mkHM (cap κ) sS iv f).mulSlots mId with
          shares := some (u, u ^^ (bhSlotBit (cap κ) sS iv f 0 sp.idA &&
            bhSlotBit (cap κ) sS iv f 1 sp.idB)) } = mkHM (cap κ) sS' iv f' := by
        rw [← hhm_eq, ← hms_eq]
        exact mkHM_setMul_same_req (cap κ) sS iv f' mId sl' rfl
      change PMF.pure ((.inr (.inr (.inr .ack)) : AGMWRealR),
        (mkParty (cap κ) sS.party sF f, _)) = PMF.pure (_, (mkParty (cap κ) sS.party sF f', _))
      rw [← hpt_eq, hM]
    have hL := bind_coins_update (c := cap κ) ⟨mId, hmLt⟩
      (fun ω => PMF.pure ((.inr (.inr (.inr .ack)) : AGMWRealR), mkReal (cap κ) (sS', sF) ω))
    refine (congrArg (PMF.bind _) (funext hR)).trans (hL.trans ?_)
    have hId' := (congrFun (congrArg PMF.bind hId)
      (fun y => (kernel (cap κ) y.2).map (y.1, ·))).trans (PMF.pure_bind _ _)
    refine (hId'.trans ?_).symm
    dsimp only [kernel]
    exact (PMF.map_comp _ _ _).trans rfl
  · let y' : _ × AGMWIdealState := y
    have hy' : y' ∈ (PMF.pure ((.inr (.inr (.inr .ack)) : AGMWRealR), (sS', sF))).support :=
      hId ▸ hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy'
    exact (congrArg Prod.snd hy').symm ▸ hI.of_setMul mId sl' rfl rfl (fun _ h => h)
      (fun _ h => by simpa [sl'] using h.symm) (fun _ => ⟨sp, hr0, hr1⟩)
      (fun _ _ => rfl) (hI.m_deliv_out mId)

/-- Single-step kernel intertwining and invariant preservation for all direct `fHComMul` backdoor
queries when both parties are honest (`0 ∉ C ∧ 1 ∉ C`). -/
theorem step_backdoor {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (bq : HComMulBackdoor) :
    StepOK cap κ C (.inr (.inr (.inr (.inr bq)))) (sS, sF) := by
  have hcor : sS.hm.corrupt = ∅ := hI.hm_corrupt.trans
    (Finset.eq_empty_iff_forall_notMem.mpr fun k => by fin_cases k <;> assumption)
  cases bq with
  | hcomAnd q => exact back_hcomAnd hI q
  | queryMul mId =>
    refine stepOK_back_det (fun ω => ?_) (by
      dsimp only [agmwSimStepBackdoor]
      split <;> exact hI)
    have his := (mkHM_pubEq (cap κ) sS sF.inputVal (coinAt ω)).mul_isSome mId
    by_cases hlt : mId < sS.hm.cap <;>
      simp [HComMulState.stepBackdoor, agmwSimStepBackdoor, mkHM_cap, mkHM_req, mkHM_deliv,
        mkHM_abort, hlt, his]
  | abortMul mId i =>
    by_cases hlt : mId < sS.hm.cap
    · by_cases hd : (!(sS.hm.mulSlots mId).delivered i) = true
      · refine stepOK_back_det (fun ω => ?_) ?_
        · simp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, mkHM_cap, mkHM_deliv,
            hlt, hd, ↓reduceIte]
          refine congrArg (fun x : HComMulState =>
            (pure (HComMulBackR.ack, x) : ProbComp _)) ?_
          exact mkHM_setMul_same_req (cap κ) sS sF.inputVal (coinAt ω) mId
            { sS.hm.mulSlots mId with
              aborted := Function.update (sS.hm.mulSlots mId).aborted i true } rfl
        · simp only [agmwSimStepBackdoor, hlt, hd, ↓reduceIte]
          exact hI.of_setMul mId _ rfl rfl (fun _ h => h) (hI.hm_shares_false mId)
            (hI.m_shares_req mId) (hI.m_out_shares mId) (hI.m_deliv_out mId)
      · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hd])
          (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_deliv, hlt, hd])
    · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt])
        (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, hlt])
  | commitMulOut mId i => exact back_commitMulOut hI mId i
  | deliverMul mId i => exact back_deliverMul hI hcor mId i
  | computeMul mId cs =>
    by_cases hlt : mId < sS.hm.cap
    · cases hsh : (sS.hm.mulSlots mId).shares with
      | some _ =>
        exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hsh])
          (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, hlt, hsh])
      | none =>
        cases hr0 : (sS.hm.mulSlots mId).req 0 with
        | none =>
          exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hsh, hr0])
            (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, mkHM_req,
              hlt, hsh, hr0])
        | some sp0 =>
          cases hr1 : (sS.hm.mulSlots mId).req 1 with
          | none =>
            exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hsh, hr0, hr1])
              (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, mkHM_req,
                hlt, hsh, hr0, hr1])
          | some sp1 =>
            by_cases hsp : sp0 = sp1
            · subst hsp
              cases haS : (agmwBank sS.hm 0).bits sp0.idA with
              | none =>
                exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hsh, hr0, hr1, haS])
                  (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, mkHM_req,
                    mkHM_bits_raw, hlt, hsh, hr0, hr1, haS])
              | some _ =>
                cases hbS : (agmwBank sS.hm 1).bits sp0.idB with
                | none =>
                  exact stepOK_back_noop hI
                    (by simp [agmwSimStepBackdoor, hlt, hsh, hr0, hr1, haS, hbS])
                    (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, mkHM_req,
                      mkHM_bits_raw, hlt, hsh, hr0, hr1, haS, hbS])
                | some _ => exact back_computeMul_fire hI hcor cs hlt hsh hr0 hr1 haS hbS
            · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt, hsh, hr0, hr1, hsp])
                (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, mkHM_req,
                  hlt, hsh, hr0, hr1, hsp])
    · exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, hlt])
        (fun _ => by simp [HComMulState.stepBackdoor, mkHM_cap, hlt])

end Cslib.Crypto.Protocols.UC.AuthGMW2BH
