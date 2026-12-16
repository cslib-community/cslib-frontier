/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestDrivers
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Both-Honest Party-`0` Outer Network Steps for `hComMulProtocol`

Proves `BHStepOk` for every party-`0` outer network action when both parties are honest
(`0 ∉ C ∧ 1 ∉ C`).

## Main results

* `bh_step_initR`, `bh_step_startOT0`, `bh_step_respondChal1`, `bh_step_sendChal2`,
  `bh_step_verifyChal2`, `bh_step_openD`, `bh_step_commitU`, `bh_step_finish0`, `bh_step_abort0`:
  both-honest `BHStepOk` theorems for all nine party-`0` outer network actions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability

/-! ### Party-`0` coin lenses and coordinate-projection helpers -/

private def bhLensRBit {c κ : ℕ} (m : Fin c) : StateLens (BHCoinSpace c κ) Bool :=
  (StateLens.funUpdate m).comp
    { get := MulSessCoins.rBit, set := fun s b => { s with rBit := b }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }

private def bhLensR1 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.r1, set := fun s f => { s with r1 := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private def bhLensR2 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.r2, set := fun s f => { s with r2 := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private def bhLensU1 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.u1, set := fun s f => { s with u1 := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private def bhLensU2 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.u2, set := fun s f => { s with u2 := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private def bhLensR12 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (2 * mulCheckReps κ) → Bool) :=
  (StateLens.funUpdate m).comp
    { get := fun s t =>
        if ht : t.val < mulCheckReps κ then s.r1 j ⟨t.val, ht⟩
        else s.r2 j ⟨t.val - mulCheckReps κ, by omega⟩
      set := fun s f =>
        { s with
          r1 := Function.update s.r1 j fun t => f ⟨t.val, by omega⟩
          r2 := Function.update s.r2 j fun t => f ⟨mulCheckReps κ + t.val, by omega⟩ }
      set_get := fun s => by
        cases s
        simp only [MulSessCoins.mk.injEq, true_and, and_true]
        constructor <;>
          · funext j' t
            by_cases hj : j' = j <;> simp [hj]
      get_set := fun s f => by
        funext t
        by_cases ht : t.val < mulCheckReps κ <;>
          simp only [ht, ↓reduceDIte, Function.update_self]
        exact congrArg f (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt ht)))
      set_set := fun s f g => by simp [Function.update_idem] }

private def bhLensUAll {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulOTLen κ) → Bool) :=
  (StateLens.funUpdate m).comp
    { get := fun s t =>
        if t.val = 0 then s.u0 j
        else if ht1 : t.val - 1 < mulCheckReps κ then s.u1 j ⟨t.val - 1, ht1⟩
        else s.u2 j ⟨t.val - mulCheckReps κ - 1, by
          have hlt : t.val < 2 * mulCheckReps κ + 1 := t.isLt
          have hK : 0 < mulCheckReps κ := Nat.succ_pos κ
          omega⟩
      set := fun s f =>
        { s with
          u0 := Function.update s.u0 j (f ⟨0, Nat.succ_pos _⟩)
          u1 := Function.update s.u1 j fun t => f ⟨t.val + 1, Nat.succ_lt_succ (by omega)⟩
          u2 := Function.update s.u2 j fun t =>
            f ⟨mulCheckReps κ + t.val + 1, Nat.succ_lt_succ (by omega)⟩ }
      set_get := fun s => by
        cases s
        simp only [MulSessCoins.mk.injEq, true_and]
        refine ⟨by simp, funext fun j' => funext fun t => ?_, funext fun j' => funext fun t => ?_⟩
        · by_cases hj : j' = j <;> simp [hj]
        · by_cases hj : j' = j
          · subst hj
            simp only [Function.update_self, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte, add_tsub_cancel_right, add_lt_iff_neg_left, not_lt_zero,
              ↓reduceDIte]
            exact congrArg _ (Fin.ext <| by
              dsimp only
              omega)
          · simp [hj]
      get_set := fun s f => by
        funext t
        by_cases h0 : t.val = 0
        · simp only [h0, ↓reduceIte, Function.update_self]
          exact congrArg f (Fin.ext h0.symm)
        · by_cases ht1 : t.val - 1 < mulCheckReps κ <;>
            · simp only [h0, ↓reduceIte, ht1, ↓reduceDIte, Function.update_self]
              exact congrArg f (Fin.ext <| by
                dsimp only
                omega)
      set_set := fun s f g => by simp [Function.update_idem] }

private theorem bhLensRBit_set_other {c κ : ℕ} (m : Fin c) (ω : BHCoinSpace c κ) (b : Bool)
    (m' : Fin c) :
    (((bhLensRBit m).set ω b) m').choice = (ω m').choice ∧
    (((bhLensRBit m).set ω b) m').u0 = (ω m').u0 ∧
    (((bhLensRBit m).set ω b) m').r1 = (ω m').r1 ∧
    (((bhLensRBit m).set ω b) m').r2 = (ω m').r2 ∧
    (((bhLensRBit m).set ω b) m').u1 = (ω m').u1 ∧
    (((bhLensRBit m).set ω b) m').u2 = (ω m').u2 := by
  dsimp only [bhLensRBit, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensRBit_set_rBit {c κ : ℕ} (m : Fin c) (ω : BHCoinSpace c κ) (b : Bool)
    (m' : Fin c) : (((bhLensRBit m).set ω b) m').rBit = if m' = m then b else (ω m').rBit := by
  dsimp only [bhLensRBit, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensR12_set_other {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (f : Fin (2 * mulCheckReps κ) → Bool) (m' : Fin c) :
    (((bhLensR12 m j).set ω f) m').rBit = (ω m').rBit ∧
    (((bhLensR12 m j).set ω f) m').choice = (ω m').choice ∧
    (((bhLensR12 m j).set ω f) m').u0 = (ω m').u0 ∧
    (((bhLensR12 m j).set ω f) m').u1 = (ω m').u1 ∧
    (((bhLensR12 m j).set ω f) m').u2 = (ω m').u2 := by
  dsimp only [bhLensR12, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensUAll_set_other {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (f : Fin (mulOTLen κ) → Bool) (m' : Fin c) :
    (((bhLensUAll m j).set ω f) m').rBit = (ω m').rBit ∧
    (((bhLensUAll m j).set ω f) m').choice = (ω m').choice ∧
    (((bhLensUAll m j).set ω f) m').r1 = (ω m').r1 ∧
    (((bhLensUAll m j).set ω f) m').r2 = (ω m').r2 := by
  dsimp only [bhLensUAll, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private abbrev bhChalLensR (p2 : Bool) {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  match p2 with | false => bhLensR1 m j | true => bhLensR2 m j

private abbrev bhChalLensU (p2 : Bool) {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  match p2 with | false => bhLensU1 m j | true => bhLensU2 m j

private theorem bhChalLens_set_base (p2 : Bool) {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (x : Fin (mulCheckReps κ) → Bool) (m' : Fin c) :
    (((bhChalLensR p2 m j).set ω x) m').rBit = (ω m').rBit ∧
    (((bhChalLensR p2 m j).set ω x) m').choice = (ω m').choice ∧
    (((bhChalLensR p2 m j).set ω x) m').u0 = (ω m').u0 ∧
    (((bhChalLensU p2 m j).set ω x) m').rBit = (ω m').rBit ∧
    (((bhChalLensU p2 m j).set ω x) m').choice = (ω m').choice ∧
    (((bhChalLensU p2 m j).set ω x) m').u0 = (ω m').u0 ∧
    (bhChalLensU p2 m j).get ((bhChalLensR p2 m j).set ω x) = (bhChalLensU p2 m j).get ω := by
  cases p2 <;>
    · dsimp only [bhChalLensR, bhChalLensU, bhLensR1, bhLensR2, bhLensU1, bhLensU2,
        StateLens.comp, StateLens.funUpdate]
      by_cases h : m' = m <;> simp [h]

/-! ### Party-`0` slot-lookup and outer-step helpers -/

private theorem bh_bits_slotR {c κ m : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState} (e : MulEff)
    (h0 : (0 : Fin 2) ∉ C) (hs : ((hS.hcom.bank 0).bits (slotR c κ m)).isSome = true) :
    ((splitHCom c (c + c * mulSlotStride κ) C hS hF (e.aux c κ)).hcom.bank 0).bits
      (slotR c κ m) = some (e.r m) := by
  rw [splitHCom_bits_aux_some h0 (c_le_slotR c κ m) hs]
  exact congrArg some (decodeAuxBit0_slotR c κ m e.r e.mR e.mU)

private theorem bh_bits_slotMaskU {c κ m j t : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (e : MulEff) (h0 : (0 : Fin 2) ∉ C) (hj : j < mulCheckReps κ) (ht : t < mulOTLen κ)
    (hs : ((hS.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = true) :
    ((splitHCom c (c + c * mulSlotStride κ) C hS hF (e.aux c κ)).hcom.bank 0).bits
      (slotMaskU c κ m j t) = some (e.mU m j t) := by
  rw [splitHCom_bits_aux_some h0 (c_le_slotMaskU c κ m j t) hs]
  exact congrArg some (decodeAuxBit0_slotMaskU c κ m hj ht e.r e.mR e.mU)

private theorem BHSessInv.shares_eq_none_of_beaverD_none {c κ m : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hs : BHSessInv c κ sS sF m) (hd : sS.hyb.p0.beaverD m = none) :
    (sF.mulSlots m).shares = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun ⟨u, v⟩ hsh => by
    have ⟨_, _, _, _, _, _, _, _, _, hd', _, _⟩ := hs.sharesImp u v hsh
    simp [hd] at hd'

private theorem bh_p0_req_of_rBit {c κ m : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF m) (hrb : (sS.hyb.p0.rBit m).isSome = true) :
    ∃ sp, sS.hyb.p0.req m = some sp ∧ (sF.mulSlots m).req 0 = some sp ∧
      sp.inBounds c = true := by
  obtain ⟨sp, hq⟩ := Option.isSome_iff_exists.mp (hs.rBitReq hrb)
  exact ⟨sp, hq, hs.p0ReqSub sp hq, (hs.reqInB 0 sp (hs.p0ReqSub sp hq)).2⟩

private theorem bh_set_r_u_comm {c κ : ℕ} {m : Fin c} {j : Fin (mulCheckReps κ)}
    (ω : BHCoinSpace c κ) (fr fu : Fin (mulCheckReps κ) → Bool) (z : Fin (mulCheckReps κ) → Bool) :
    (bhLensU1 m j).set ((bhLensR1 m j).set ((bhLensU1 m j).set ω z) fr) fu =
      (bhLensU1 m j).set ((bhLensR1 m j).set ω fr) fu ∧
    (bhLensU2 m j).set ((bhLensR2 m j).set ((bhLensU2 m j).set ω z) fr) fu =
      (bhLensU2 m j).set ((bhLensR2 m j).set ω fr) fu := by
  constructor <;>
    simp [bhLensU1, bhLensR1, bhLensU2, bhLensR2, StateLens.comp, StateLens.funUpdate,
      Function.update_idem]

/-- Shared two-vector XOR exposure over `uniformList K × uniformList K` for `respondChal1` and
`sendChal2`. -/
private theorem bh_expose_pair {Ω β : Type} [Fintype Ω] [Nonempty Ω] {K : ℕ}
    (LR LU : StateLens Ω (Fin K → Bool))
    (mR mU : Ω → Fin K → Bool)
    (hmR : ∀ ω x, mR (LR.set ω x) = mR ω)
    (hmU_U : ∀ ω x, mU (LU.set ω x) = mU ω)
    (hmU_R : ∀ ω x, mU (LR.set ω x) = mU ω)
    (hgetU_R : ∀ ω x, LU.get (LR.set ω x) = LU.get ω)
    (k : List Bool → List Bool → Ω → PMF β)
    (hkR : ∀ ys as ω x, k ys as (LR.set ω x) = k ys as ω)
    (hkU : ∀ ys as ω x, k ys as (LU.set ω x) = k ys as ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
        k (List.ofFn fun t => LR.get ω t ^^ mR ω t)
          (List.ofFn fun t => LU.get ω t ^^ mU ω t) ω) =
      (uniformList K).bind fun ys => (uniformList K).bind fun as =>
        (PMF.uniformOfFintype Ω).bind fun ω => k ys as ω := by
  rw [LR.uniform_expose_xor_uniformList mR hmR
    (fun ys ω => k ys (List.ofFn fun t => LU.get ω t ^^ mU ω t) ω)
    (fun ys ω x => by simp only [hgetU_R, hmU_R, hkR])]
  exact congrArg _ (funext fun ys =>
    LU.uniform_expose_xor_uniformList mU hmU_U (k ys) (hkU ys))

private theorem bh_sampleOrDeriveA_honest {K vShift : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (otSt : FixedLenOTState) (es ys : List Bool) :
    sampleOrDeriveA K vShift C otSt es ys = ProbOracleComp.sample (uniformBits K) := by
  simp [sampleOrDeriveA, h1]

private theorem BHOpenSound.of_setOpenedPairLoop {c κ : ℕ} {C : Finset (Fin 2)} {hF : HComAndState}
    {eff : BHCoinSpace c κ → MulEff} (h0 : (0 : Fin 2) ∉ C)
    {linY linA : ℕ → Bool → List ℕ} {es ys as : List Bool} :
    ∀ (n : ℕ) {hS : HComAndState}, BHOpenSound c κ C hS hF eff →
      (∀ t < n, ∀ ω,
        let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank 0
        (b.allCommitted (linY t (es.getD t false)) = true ∧
          xorBits b.bits (linY t (es.getD t false)) = ys.getD t false) ∧
        (b.allCommitted (linA t (es.getD t false)) = true ∧
          xorBits b.bits (linA t (es.getD t false)) = as.getD t false)) →
      BHOpenSound c κ C (setOpenedPairLoop linY linA es ys as n hS) hF eff
  | 0, _, h, _ => h
  | k + 1, hS, h, hnew => by
    have hih := BHOpenSound.of_setOpenedPairLoop h0 k h (fun t ht => hnew t (Nat.lt_succ_of_lt ht))
    have hb0 := (setOpenedPairLoop_bits_other linY linA es ys as k hS).1 0
    have hY := hih.setOpened 0 (linY k (es.getD k false)) (ys.getD k false) fun ω => by
      have hk := (hnew k (Nat.lt_succ_self k) ω).1
      exact openSound_of_optExt (fun _ _ hw => by
        simpa [splitHCom, h0, splitBank, hb0] using hw) hk.1 hk.2
    exact hY.setOpened 0 (linA k (es.getD k false)) (as.getD k false) fun ω => by
      have hk := (hnew k (Nat.lt_succ_self k) ω).2
      exact openSound_of_optExt (fun _ _ hw => by
        simpa [splitHCom, h0, splitBank, setOpened_bits, hb0] using hw) hk.1 hk.2

private theorem bh_p0_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    (ok' : ℕ → ℕ → Option Bool)
    (hok : ∀ m j, ok' m j = some true → sS.hyb.p0.sessOk m j = some true)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = PMF.pure (.inr (.inl .ack),
      ({ sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          sessOk := ok', aborted := Function.update sS.hyb.p0.aborted mId true } } },
        sF.abortMulF mId 0)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      let e := bhEff sS sF ω
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF e).1) (mkRealState (cap κ) κ C sS sF e).2 =
        PMF.pure (.inr (.inl .ack),
          (⟨{ mkP0 κ sS.hyb.p0 sF e with
              sessOk := ok', aborted := Function.update sS.hyb.p0.aborted mId true },
            mkP1 κ sS.hyb.p1 sF e⟩,
           (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
              (e.aux (cap κ) κ), splitOT κ C sS.ot e)))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have hsEq : bhAbortS sS mId 0 ok' sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok =
      { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          sessOk := ok', aborted := Function.update sS.hyb.p0.aborted mId true } } } := by
    simp [bhAbortS]
  refine bh_outer_abort 0 hInv ok' sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok hok
    (fun _ _ h => h) hq (hsEq ▸ hsim) (fun ω => (hreal ω).trans ?_)
  simp [hsEq, mkRealState, mkP0, h0, h1]

/-! ### 1. `initR` -/

private theorem bh_initR_inv {c κ mId : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec}
    (hrb : sS.hyb.p0.rBit mId = none) (hreqF : (sF.mulSlots mId).req 0 = some sp)
    (hbd : sS.hyb.p0.beaverD mId = none) :
    let sS' : HComMulSimState :=
      { sS with
        hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          req := Function.update sS.hyb.p0.req mId (some sp)
          rBit := Function.update sS.hyb.p0.rBit mId (some false) } }
        hcom := (sS.hcom.stepInput 0 (.commit (slotR c κ mId) false)).2 }
    (∀ ω : BHCoinSpace c κ, bhEff sS' sF ω = bhEff sS sF ω) ∧ BHInv c κ C sS' sF := by
  intro sS'
  have hslotNone : ((sS.hcom.hcom.bank 0).bits (slotR c κ mId)).isNone = true := by
    have := (hInv.sess mId).rBitSlot hm
    rw [hrb, Option.isSome_none] at this
    exact Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp (by simp [this]))
  have hcomEq : sS'.hcom = sS.hcom.setBit 0 (slotR c κ mId) false := by
    dsimp only [sS']
    rw [stepInput_commit_eq, hInv.hcom.capS 0]
    simp [slotR_lt hm, hslotNone]
  have heff : ∀ ω : BHCoinSpace c κ, bhEff sS' sF ω = bhEff sS sF ω := fun ω => by
    have hr : bhEffR sS' sF ω = bhEffR sS sF ω := by
      funext m
      dsimp only [bhEffR, sS']
      split_ifs with hm' <;> try rfl
      by_cases hme : m = mId
      · subst hme
        simp [hbd]
      · simp [Function.update_of_ne hme]
    have hu0 : bhEffU0 sS' sF ω = bhEffU0 sS sF ω := by
      funext m j
      dsimp only [bhEffU0]
      rw [congrFun hr m]
    exact bhEff_eq_of_base hr rfl hu0 rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  have hqExt : OptExt sS.hyb.p0.req sS'.hyb.p0.req :=
    OptExt.update_of_eq fun sp' hsp => by
      have := (hInv.sess mId).p0ReqSub sp' hsp
      rw [hreqF] at this
      exact Option.some.inj this.symm
  refine ⟨heff, hInv.corrupt, hInv.hcom.commitS_honest h0 _ _,
    { hInv.ot with send := fun s m j h => let ⟨a, b, c', d⟩ := hInv.ot.send s m j h
        ⟨a, b, hqExt m s c', d⟩ },
    fun m => ?_,
    hInv.openSound.mono (commit_opened _ 0 _ _)
      (fun _ => OptExt.refl _) (commit_optExt _ 0 _ _) (fun ω => ⟨ω, heff ω⟩),
    hInv.openTag.of_same (commit_opened _ 0 _ _ 0) (commit_opened _ 0 _ _ 1)
      rfl rfl rfl rfl⟩
  have hs := hInv.sess m
  have hb1 : (sS'.hcom.hcom.bank 1).bits = (sS.hcom.hcom.bank 1).bits := by
    simp [hcomEq, HComAndState.setBit]
  have hmr : ∀ j < mulCheckReps κ, ∀ t < 2 * mulCheckReps κ,
      ((sS'.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome := fun j hj t ht => by
    simp [hcomEq, HComAndState.setBit,
      Function.update_of_ne (slotR_ne_slotMaskR (m₁ := mId) (m₂ := m) hj ht).symm]
  have hmu : ∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
      ((sS'.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome := fun j hj t ht => by
    simp [hcomEq, HComAndState.setBit,
      Function.update_of_ne (slotR_ne_slotMaskU (m₁ := mId) (m₂ := m) hj ht).symm]
  by_cases hme : m = mId
  · subst hme
    exact { hs with
      p0ReqSub := fun s' h =>
        (Option.some.inj (by simpa [sS'] using h) : sp = s') ▸ hreqF
      rBitReq := fun _ => by simp [sS']
      rBitSlot := fun _ => by
        rw [hcomEq]
        simp [sS', HComAndState.setBit]
      otDataImp := fun j h => ⟨(hs.otDataImp j h).1, by simp [sS']⟩
      otDataSlotR := fun hm' j hj t ht => (hmr j hj t ht).trans (hs.otDataSlotR hm' j hj t ht)
      otDataSlotU := fun hm' j hj t ht => (hmu j hj t ht).trans (hs.otDataSlotU hm' j hj t ht)
      recvVImp := fun j h =>
        let ⟨hc, ho, s', hq0, hq1⟩ := hs.recvVImp j h
        ⟨hc, ho, s', hqExt m s' hq0, hq1⟩
      recvVSlotC := fun hm' j hj => hb1 ▸ hs.recvVSlotC hm' j hj
      recvVSlotV := fun hm' j hj t ht => hb1 ▸ hs.recvVSlotV hm' j hj t ht
      beaverDImp := fun d hd => by simp [sS', hbd] at hd
      beaverEImp := fun e he =>
        let ⟨hrv, s', hq0, hq1, hb⟩ := hs.beaverEImp e he
        ⟨hrv, s', hqExt m s' hq0, hq1, hb⟩
      sharesImp := fun u v hv =>
        let ⟨_, _, _, d, _, _, _, _, _, hd, _, _⟩ := hs.sharesImp u v hv
        by simp [hbd] at hd
      beaverUImp := fun hu =>
        let ⟨s', u, v, hq0, hsh, hb⟩ := hs.beaverUImp hu
        ⟨s', u, v, hqExt m s' hq0, hsh, hb⟩ }
  · have hne : slotR c κ m ≠ slotR c κ mId := fun h => hme (slotR_inj h)
    exact hs.frame
      { req0 := by
          dsimp only [sS']
          update_simp
        rBit := by
          dsimp only [sS']
          update_simp
        slot0 := fun _ => ⟨by
          simp only [hcomEq, HComAndState.setBit]
          update_simp, hmr, hmu⟩
        slot1 := fun _ => by simp [hb1] }

theorem bh_step_initR {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.initR mId)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.rBit mId).isNone &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hrbN⟩, hab⟩ : (mId < cap κ ∧ (sS.hyb.p0.rBit mId).isNone = true) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hrb : sS.hyb.p0.rBit mId = none := Option.isNone_iff_eq_none.mp hrbN
    have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
    cases hreq : (sF.mulSlots mId).req 0 with
    | none =>
      refine bh_outer_noop hInv .ack rfl ?_ (fun ω => ?_)
      · dsimp only [hComMulSimNetP0]
        simp only [h0, ↓reduceIte, hg]
        rw [simEval_qIdealBack_bind]
        simp only [HComMulState.stepBackdoor, hmF, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
          hreq, simEval_pure]
      · dsimp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0]
        simp only [h0, h1, ↓reduceIte, hreq, Option.isSome_none, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, realOuterEval_pure]
    | some sp =>
      have hbd : sS.hyb.p0.beaverD mId = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun d hd => by
          simpa [hrb] using ((hInv.sess mId).beaverDImp d hd).1
      have ⟨heff, hInv'⟩ := bh_initR_inv h0 hInv hm hrb hreq hbd
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.initR mId))))).run (sS, sF)) = PMF.pure (.inr (.inl .ack),
          ({ sS with
              hyb := { sS.hyb with p0 := { sS.hyb.p0 with
                req := Function.update sS.hyb.p0.req mId (some sp)
                rBit := Function.update sS.hyb.p0.rBit mId (some false) } }
              hcom := (sS.hcom.stepInput 0 (.commit (slotR (cap κ) κ mId) false)).2 }, sF)) := by
        rw [closeEval_sim_outer _ _ _ _ _ _ rfl]
        dsimp only [hComMulSimNetP0]
        simp only [h0, ↓reduceIte, hg]
        rw [simEval_qIdealBack_bind]
        simp only [HComMulState.stepBackdoor, hmF, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
          hreq, simEval_pure]
        rfl
      refine bh_outer_resample_bool (bhLensRBit ⟨mId, hm⟩) hsim heff hInv' fun ω => ?_
      dsimp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0]
      simp only [h0, h1, ↓reduceIte, hm, decide_true, hreq, Option.isSome_some, hrb,
        Option.map_none, Option.isNone_none, hab, Bool.not_false, Bool.and_self]
      rw [realOuterEval_sample_bind]
      refine congrArg (PMF.bind unifBool.eval) (funext fun R => ?_)
      set ω' := (bhLensRBit ⟨mId, hm⟩).set ω R
      have hoth := bhLensRBit_set_other ⟨mId, hm⟩ ω R
      have hcong := bh_mkReal_congr_coins hInv (ω₂ := ω')
        (fun m hm' hs => by
          have hne : (⟨m, hm'⟩ : Fin (cap κ)) ≠ ⟨mId, hm⟩ := fun h => by cases h; simp [hrb] at hs
          dsimp only [ω']
          rw [bhLensRBit_set_rBit, ite_eq_right hne])
        (fun m hm' j hj _ => (congrFun (hoth ⟨m, hm'⟩).1 ⟨j, hj⟩).symm)
        (fun m hm' j hj _ => (congrFun (hoth ⟨m, hm'⟩).2.1 ⟨j, hj⟩).symm)
        (fun m hm' j hj _ =>
          ⟨(congrFun (hoth ⟨m, hm'⟩).2.2.1 ⟨j, hj⟩).symm,
           (congrFun (hoth ⟨m, hm'⟩).2.2.2.1 ⟨j, hj⟩).symm⟩)
        (fun m hm' j hj _ =>
          ⟨(congrFun (hoth ⟨m, hm'⟩).2.2.2.2.1 ⟨j, hj⟩).symm,
           (congrFun (hoth ⟨m, hm'⟩).2.2.2.2.2 ⟨j, hj⟩).symm⟩)
      obtain ⟨hhc, hot⟩ := Prod.mk.inj (by simpa only [mkRealState] using congrArg Prod.snd hcong)
      obtain ⟨hp0, hp1⟩ := HComMulHybridState.mk.inj
        (by simpa only [mkRealState, h0, h1, ↓reduceIte] using congrArg Prod.fst hcong)
      rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
      dsimp only
      rw [hhc, hot]
      have hRval' : (bhEff sS sF ω').r mId = R := by
        simp [bhEff, bhEffR, hm, hbd, ω', bhLensRBit_set_rBit]
      have hRval : (bhEff sS sF ω').aux (cap κ) κ 0 (slotR (cap κ) κ mId) = R :=
        (decodeAuxBit0_slotR ..).trans hRval'
      rw [← hRval, splitHCom_commit_aux (hInv.hcom.capS 0) _ h0 (c_le_slotR _ _ _) false]
      simp only [hRval, ← hp1]
      refine congrArg (fun p => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
        (HComMulHybridState.mk p _, _))) ?_
      dsimp only [mkP0] at hp0 ⊢
      have ⟨_, _, hrbEq, hodEq, _⟩ := MulP0State.mk.inj hp0
      simp only [MulP0State.mk.injEq, true_and, and_true, hrbEq, hodEq]
      rw [← hRval', ← update_option_map sS.hyb.p0.rBit (bhEff sS sF ω').r mId false]
  · refine bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun ω => ?_)
    dsimp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0]
    have hg' : (decide (mId < cap κ) && ((sF.mulSlots mId).req 0).isSome &&
        ((sS.hyb.p0.rBit mId).map fun _ => (bhEff sS sF ω).r mId).isNone &&
        !sS.hyb.p0.aborted mId) = false := by
      simp only [Option.isNone_map]
      cases ha' : decide (mId < cap κ) <;> cases hb' : (sS.hyb.p0.rBit mId).isNone <;>
        cases hc' : sS.hyb.p0.aborted mId <;> simp [ha', hb', hc'] at hg ⊢
    simp only [h0, h1, ↓reduceIte, hg', Bool.false_eq_true]

/-! ### 2. `startOT0` -/

private theorem bh_startOT0_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) (hj : j < mulCheckReps κ) {sp : MulSpec}
    (hq0 : sS.hyb.p0.req mId = some sp) (hrb : (sS.hyb.p0.rBit mId).isSome = true)
    (hod : sS.hyb.p0.otData mId j = none) :
    let K := mulCheckReps κ
    let L := mulOTLen κ
    let zsR := List.replicate (2 * K) false
    let zsU := List.replicate L false
    let h1' := commitListPure 0 (slotMaskR c κ mId j) zsR (2 * K) sS.hcom
    let h2' := commitListPure 0 (slotMaskU c κ mId j) zsU L h1'
    let ot' := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2
    let od' := Function.update sS.hyb.p0.otData mId
      (Function.update (sS.hyb.p0.otData mId) j (some (zsR, zsU)))
    BHInv c κ C
      { sS with
        hyb := { sS.hyb with p0 := { sS.hyb.p0 with otData := od' } }
        hcom := h2'
        ot := ot' } sF := by
  intro K L zsR zsU h1' h2' ot' od'
  have hf1 := commitListPure_frame 0 (slotMaskR c κ mId j) zsR (2 * K) sS.hcom
  have hf2 := commitListPure_frame 0 (slotMaskU c κ mId j) zsU L h1'
  have hcap1 : (h1'.hcom.bank 0).cap = c + c * mulSlotStride κ :=
    (hf1.1 0).trans (hInv.hcom.capS 0)
  have hopen : ∀ q, (h2'.hcom.bank q).opened = (sS.hcom.hcom.bank q).opened :=
    fun q => (hf2.2.1 q).trans (hf1.2.1 q)
  have hb1 : h2'.hcom.bank 1 = sS.hcom.hcom.bank 1 :=
    (hf2.2.2.1 1 (by decide)).trans (hf1.2.2.1 1 (by decide))
  have hodExt : ∀ m' j', (sS.hyb.p0.otData m' j').isSome = true → (od' m' j').isSome = true := by
    intro m' j' hs
    dsimp only [od']
    by_cases hme : m' = mId
    · subst hme
      by_cases hje : j' = j <;> simp [hje, hs]
    · simp [Function.update_of_ne hme, hs]
  refine ⟨hInv.corrupt,
    SplitHComInv.commitListS_honest h0 (slotMaskU c κ mId j) zsU L
      (SplitHComInv.commitListS_honest h0 (slotMaskR c κ mId j) zsR (2 * K) hInv.hcom),
    hInv.ot.send_honest hm hj rfl rfl rfl rfl hq0 (by simp [od']) hodExt,
    fun m => ?_,
    hInv.openSound.mono hopen (fun _ => OptExt.refl _)
      (fun q => (commitListPure_optExt 0 _ _ _ _ q).trans (commitListPure_optExt 0 _ _ _ _ q))
      (fun ω => ⟨ω, rfl⟩),
    hInv.openTag.of_same (hopen 0) (hopen 1) rfl rfl rfl rfl⟩
  have hs := hInv.sess m
  have hR : ((h2'.hcom.bank 0).bits (slotR c κ m)).isSome =
      ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome := by
    rw [hf2.2.2.2.1 _ fun t ht => slotR_ne_slotMaskU hj ht,
      hf1.2.2.2.1 _ fun t ht => slotR_ne_slotMaskR hj ht]
  by_cases hme : m = mId
  · subst hme
    exact { hs with
      rBitSlot := fun hm' => hR.trans (hs.rBitSlot hm')
      otDataImp := fun j' h => by
        dsimp only [od'] at h
        rw [Function.update_self] at h
        by_cases hje : j' = j
        · exact ⟨hje ▸ hj, hrb⟩
        · exact hs.otDataImp j' (by rwa [Function.update_of_ne hje] at h)
      otDataSlotR := fun hm' j' hj' t ht => by
        rw [hf2.2.2.2.1 _ fun t' ht' => slotMaskR_ne_slotMaskU hj' ht hj ht']
        by_cases hje : j' = j
        · subst hje
          simp only [od', Function.update_self, Option.isSome_some]
          exact hf1.2.2.2.2 t ht ((hInv.hcom.capS 0).symm ▸ slotMaskR_lt hm hj ht)
        · rw [hf1.2.2.2.1 _ fun t' ht' he => hje (slotMaskR_inj hj' ht hj ht' he).2.1]
          simp [od', Function.update_of_ne hje, hs.otDataSlotR hm' j' hj' t ht]
      otDataSlotU := fun hm' j' hj' t ht => by
        by_cases hje : j' = j
        · subst hje
          simp only [od', Function.update_self, Option.isSome_some]
          exact hf2.2.2.2.2 t ht (hcap1.symm ▸ slotMaskU_lt hm hj ht)
        · rw [hf2.2.2.2.1 _ fun t' ht' he => hje (slotMaskU_inj hj' ht hj ht' he).2.1,
            hf1.2.2.2.1 _ fun t' ht' => (slotMaskR_ne_slotMaskU hj ht' hj' ht).symm]
          simp [od', Function.update_of_ne hje, hs.otDataSlotU hm' j' hj' t ht]
      recvVImp := fun j' h =>
        let ⟨hc, ho, hq⟩ := hs.recvVImp j' h
        ⟨hc, hodExt m j' ho, hq⟩
      recvVSlotC := fun hm' j' hj' => hb1 ▸ hs.recvVSlotC hm' j' hj'
      recvVSlotV := fun hm' j' hj' t ht => hb1 ▸ hs.recvVSlotV hm' j' hj' t ht
      chal1Imp := fun j' es ys as h => let ⟨ho, hl⟩ := hs.chal1Imp j' es ys as h
        ⟨hodExt m j' ho, hl⟩
      chal2Imp := fun j' es ys as h => let ⟨ho, hl⟩ := hs.chal2Imp j' es ys as h
        ⟨hodExt m j' ho, hl⟩ }
  · exact hs.frame
      { otData := Function.update_of_ne hme _ _
        slot0 := fun _ => ⟨hR,
          fun j' hj' t ht => by
            rw [hf2.2.2.2.1 _ fun t' ht' => slotMaskR_ne_slotMaskU hj' ht hj ht',
              hf1.2.2.2.1 _ fun t' ht' he => hme (slotMaskR_inj hj' ht hj ht' he).1],
          fun j' hj' t ht => by
            rw [hf2.2.2.2.1 _ fun t' ht' he => hme (slotMaskU_inj hj' ht hj ht' he).1,
              hf1.2.2.2.1 _ fun t' ht' => (slotMaskR_ne_slotMaskU hj ht' hj' ht).symm]⟩
        slot1 := fun _ => by simp [hb1] }

private theorem bh_startOT0_coins {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv c κ C sS sF) (hm : mId < c)
    (hj : j < mulCheckReps κ) (hod : sS.hyb.p0.otData mId j = none) (ω : BHCoinSpace c κ)
    (fr : Fin (2 * mulCheckReps κ) → Bool) (fu : Fin (mulOTLen κ) → Bool) :
    let ω' := (bhLensUAll ⟨mId, hm⟩ ⟨j, hj⟩).set ((bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fr) fu
    mkRealState c κ C sS sF (bhEff sS sF ω) = mkRealState c κ C sS sF (bhEff sS sF ω') ∧
      (bhEff sS sF ω').r mId = (bhEff sS sF ω).r mId ∧
      (bhEff sS sF ω').rList κ mId j = List.ofFn fr ∧
      (bhEff sS sF ω').uList κ mId j = List.ofFn fu := by
  intro ω'
  have hc1N : sS.chal1Data mId j = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun p hx => by
      simpa [hod] using ((hInv.sess mId).chal1Imp j p.1 p.2.1 p.2.2 hx).1
  have hc2N : sS.chal2Data mId j = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun p hx => by
      simpa [hod] using ((hInv.sess mId).chal2Imp j p.1 p.2.1 p.2.2 hx).1
  have hothR := bhLensR12_set_other ⟨mId, hm⟩ ⟨j, hj⟩ ω fr
  have hothU := bhLensUAll_set_other ⟨mId, hm⟩ ⟨j, hj⟩ ((bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fr) fu
  have hneJ : ∀ {m j'} (hm' : m < c) (hj' : j' < mulCheckReps κ),
      (sS.hyb.p0.otData m j').isSome = true → (⟨m, hm'⟩ : Fin c) = ⟨mId, hm⟩ →
      (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ ⟨j, hj⟩ := fun _ _ hs hme hje => by
    cases hme
    cases hje
    simp [hod] at hs
  have hcong := bh_mkReal_congr_coins hInv
    (fun m hm' _ => ((hothU ⟨m, hm'⟩).1.trans (hothR ⟨m, hm'⟩).1).symm)
    (fun m hm' j' hj' _ =>
      (congrFun ((hothU ⟨m, hm'⟩).2.1.trans (hothR ⟨m, hm'⟩).2.1) ⟨j', hj'⟩).symm)
    (fun m hm' j' hj' hs => by
      dsimp only [ω', bhLensUAll, StateLens.comp, StateLens.funUpdate]
      by_cases hme : (⟨m, hm'⟩ : Fin c) = ⟨mId, hm⟩
      · simp [hme, hneJ hm' hj' hs hme, (hothR ⟨mId, hm⟩).2.2.1]
      · simp [hme, (hothR ⟨m, hm'⟩).2.2.1])
    (fun m hm' j' hj' hs => by
      simp only [(hothU ⟨m, hm'⟩).2.2.1, (hothU ⟨m, hm'⟩).2.2.2]
      dsimp only [bhLensR12, StateLens.comp, StateLens.funUpdate]
      by_cases hme : (⟨m, hm'⟩ : Fin c) = ⟨mId, hm⟩
      · simp [hme, hneJ hm' hj' hs hme]
      · simp [hme])
    (fun m hm' j' hj' hs => by
      dsimp only [ω', bhLensUAll, StateLens.comp, StateLens.funUpdate]
      by_cases hme : (⟨m, hm'⟩ : Fin c) = ⟨mId, hm⟩
      · simp [hme, hneJ hm' hj' hs hme, (hothR ⟨mId, hm⟩).2.2.2.1, (hothR ⟨mId, hm⟩).2.2.2.2]
      · simp [hme, (hothR ⟨m, hm'⟩).2.2.2.1, (hothR ⟨m, hm'⟩).2.2.2.2])
  have hRe : (bhEff sS sF ω').r mId = (bhEff sS sF ω).r mId := by
    cases sS.hyb.p0.beaverD mId <;>
      simp [bhEff, bhEffR, hm, ω', (hothU ⟨mId, hm⟩).1, (hothR ⟨mId, hm⟩).1]
  have hgr : (bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).get ω' = fr := by
    rw [show (bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).get ω' =
        (bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).get ((bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fr) from
      funext fun t => by
        change (if ht : t.val < mulCheckReps κ then (ω' ⟨mId, hm⟩).r1 ⟨j, hj⟩ ⟨t.val, ht⟩
            else (ω' ⟨mId, hm⟩).r2 ⟨j, hj⟩ ⟨t.val - mulCheckReps κ, by omega⟩) =
          (if ht : t.val < mulCheckReps κ
            then (((bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fr) ⟨mId, hm⟩).r1 ⟨j, hj⟩ ⟨t.val, ht⟩
            else (((bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fr) ⟨mId, hm⟩).r2 ⟨j, hj⟩
              ⟨t.val - mulCheckReps κ, by omega⟩)
        split_ifs
        · exact congrFun (congrFun (hothU ⟨mId, hm⟩).2.2.1 ⟨j, hj⟩) _
        · exact congrFun (congrFun (hothU ⟨mId, hm⟩).2.2.2 ⟨j, hj⟩) _]
    exact (bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).get_set _ fr
  have hgu : (bhLensUAll ⟨mId, hm⟩ ⟨j, hj⟩).get ω' = fu :=
    (bhLensUAll ⟨mId, hm⟩ ⟨j, hj⟩).get_set _ fu
  have hshN : (sF.mulSlots mId).shares = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun ⟨u, v⟩ hx => by
      obtain ⟨_, _, _, d, _, _, _, _, _, hd, _, _⟩ := (hInv.sess mId).sharesImp u v hx
      simpa [hod] using
        ((hInv.sess mId).recvVImp j (((hInv.sess mId).beaverDImp d hd).2.1 j hj)).2.1
  refine ⟨hcong, hRe, congrArg List.ofFn (funext fun t => ?_),
    congrArg List.ofFn (funext fun t => ?_)⟩
  · rw [← congrFun hgr t]
    dsimp only [bhEff, bhEffMaskR, bhLensR12, StateLens.comp, StateLens.funUpdate]
    simp only [hm, hj, ↓reduceDIte, hc1N, hc2N]
    by_cases ht1 : t.val < mulCheckReps κ
    · simp [ht1]
    · have ht2 : t.val - mulCheckReps κ < mulCheckReps κ := by
        have : t.val < 2 * mulCheckReps κ := t.isLt
        omega
      simp [ht1, ht2]
  · rw [← congrFun hgu t]
    dsimp only [bhEff, bhEffMaskU, bhEffU0, bhLensUAll, StateLens.comp, StateLens.funUpdate]
    simp only [hm, hj, ↓reduceDIte, hc1N, hc2N, hshN]
    by_cases ht0 : t.val = 0
    · simp [ht0]
    · by_cases ht1 : t.val - 1 < mulCheckReps κ
      · simp [ht0, ht1]
      · have ht2 : t.val - mulCheckReps κ - 1 < mulCheckReps κ := by
          have : t.val < 2 * mulCheckReps κ + 1 := t.isLt
          omega
        simp [ht0, ht1, ht2]

theorem bh_step_startOT0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.startOT0 mId j)))) sS sF := by
  let K := mulCheckReps κ
  let L := mulOTLen κ
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p0.otData mId j).isNone && !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hodN⟩, _⟩ :
        ((mId < cap κ ∧ j < mulCheckReps κ) ∧ (sS.hyb.p0.otData mId j).isNone = true) ∧
          sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hod : sS.hyb.p0.otData mId j = none := Option.isNone_iff_eq_none.mp hodN
    cases hrb : sS.hyb.p0.rBit mId with
    | none =>
      refine bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hrb]
            cases sS.hyb.p0.req mId <;> rfl)
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
            Option.isNone_map, hg, hrb, Option.map_none]
          cases (sF.mulSlots mId).req 0 <;> rfl)
    | some rb =>
      obtain ⟨sp, hq0, hqF, _⟩ := bh_p0_req_of_rBit (hInv.sess mId) (by simp [hrb])
      let zsR := List.replicate (2 * K) false
      let zsU := List.replicate L false
      let h1' := commitListPure 0 (slotMaskR (cap κ) κ mId j) zsR (2 * K) sS.hcom
      let od' := Function.update sS.hyb.p0.otData mId
        (Function.update (sS.hyb.p0.otData mId) j (some (zsR, zsU)))
      let sS' : HComMulSimState :=
        { sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with otData := od' } }
          hcom := commitListPure 0 (slotMaskU (cap κ) κ mId j) zsU L h1'
          ot := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2 }
      refine bhStepOk_bind (PMF.pure ()) (fun _ => .inr (.inl .ack)) (fun _ => sS')
        (fun _ => sF)
        (by rw [closeEval_sim_outer _ _ _ _ _ _ rfl]
            simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb]
            rw [simEval_pure, PMF.pure_bind])
        ?_ (fun _ _ => bh_startOT0_inv h0 hInv hm hj hq0 (by simp [hrb]) hod)
      rw [PMF.pure_bind]
      let g (ω : BHCoinSpace (cap κ) κ) := PMF.pure
        ((Sum.inr (Sum.inl MulNetR.ack) : RoutedNetR HComMulOutput HComMulCompNetR),
          mkRealState (cap κ) κ C sS' sF (bhEff sS' sF ω))
      have hstep : ∀ ω, Machine.closeEval
          (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer (.startOT0 mId j))))).run
            (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) =
          (uniformList (2 * K)).bind fun rM => (uniformList L).bind fun uM =>
            g ((bhLensUAll ⟨mId, hm⟩ ⟨j, hj⟩).set
              ((bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fun t => rM.getD t.val false)
              fun t => uM.getD t.val false) := fun ω => by
        rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
          Option.isNone_map, hg, hqF, hrb, Option.map_some, realOuterEval_sample_bind,
          eval_uniformBits]
        refine PMF.bind_congr_on_support _ _ _ fun rM hrM =>
          PMF.bind_congr_on_support _ _ _ fun uM huM => ?_
        obtain ⟨hcong, hRe, hRLe, hULe⟩ := bh_startOT0_coins hInv hm hj hod ω
          (fun t => rM.getD t.val false) (fun t => uM.getD t.val false)
        set ω' := (bhLensUAll ⟨mId, hm⟩ ⟨j, hj⟩).set
          ((bhLensR12 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fun t => rM.getD t.val false)
          fun t => uM.getD t.val false
        have hRL : (bhEff sS sF ω').rList κ mId j = rM :=
          hRLe.trans (List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList hrM))
        have hUL : (bhEff sS sF ω').uList κ mId j = uM :=
          hULe.trans (List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList huM))
        rw [realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
          realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
          realOuterEval_bind_of_pure (runFrom_eager_qOT h0 _ _ _), realOuterEval_pure]
        dsimp only [g, sS']
        obtain ⟨hhc, hot⟩ := Prod.mk.inj (by simpa only [mkRealState] using congrArg Prod.snd hcong)
        obtain ⟨hp0, hp1⟩ := HComMulHybridState.mk.inj
          (by simpa only [mkRealState, h0, h1, ↓reduceIte] using congrArg Prod.fst hcong)
        rw [hhc, hot,
          splitHCom_commitList_aux _ h0 _ rM zsR (2 * K) sS.hcom (hInv.hcom.capS 0)
            (fun k _ => c_le_slotMaskR _ _ _ _ _) (fun k hk => by rw [← hRL,
              MulEff.rList_getD _ _ _ _ hk, MulEff.aux, decodeAuxBit0_slotMaskR _ _ _ hj hk]),
          splitHCom_commitList_aux _ h0 _ uM zsU L h1'
            ((commitListPure_cap 0 _ _ _ _ 0).trans (hInv.hcom.capS 0))
            (fun k _ => c_le_slotMaskU _ _ _ _ _) (fun k hk => by rw [← hUL,
              MulEff.uList_getD _ _ _ _ hk, MulEff.aux, decodeAuxBit0_slotMaskU _ _ _ hj hk]),
          show List.zipWith (· ^^ ·) uM ((bhEff sS sF ω).r mId :: rM) =
            (bhEff sS sF ω').m1List κ mId j by simp [MulEff.m1List, hUL, hRL, hRe],
          ← hUL, splitOT_send_honest h0 sS.ot (bhEff sS sF ω') sp mId j
            (hInv.ot.len _) ⟨zsU, zsU⟩, hUL, show bhEff sS' sF ω' = bhEff sS sF ω' from rfl]
        simp only [mkRealState, h0, h1, ↓reduceIte, ← hp1]
        dsimp only [mkP0] at hp0 ⊢
        have ⟨_, _, hrbEq, hodEq, _⟩ := MulP0State.mk.inj hp0
        refine congrArg (fun p => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
          (HComMulHybridState.mk p _, _))) ?_
        simp only [MulP0State.mk.injEq, true_and, and_true, hrbEq, hodEq, ← hRL, ← hUL]
        rw [congrFun hodEq mId]
        exact update2_option_map sS.hyb.p0.otData
          (fun m' j' => ((bhEff sS sF ω').rList κ m' j', (bhEff sS sF ω').uList κ m' j'))
          mId j (zsR, zsU)
      simp only [hstep]
      exact ((bhLensR12 (c := cap κ) (κ := κ) ⟨mId, hm⟩ ⟨j, hj⟩).uniform_resample_uniformList
        fun ω => (uniformList (mulOTLen κ)).bind fun uM =>
          g ((bhLensUAll ⟨mId, hm⟩ ⟨j, hj⟩).set ω fun t => uM.getD t.val false)).trans
        ((bhLensUAll ⟨mId, hm⟩ ⟨j, hj⟩).uniform_resample_uniformList g)
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
        h0, h1, ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

/-! ### 3. `respondChal1` and 4. `sendChal2` -/

private def bhChalState (p2 : Bool) (c κ mId j : ℕ) (sS : HComMulSimState) (es ys as : List Bool) :
    HComMulSimState :=
  match p2 with
  | false =>
    { sS with
      hyb := { sS.hyb with p0 := { sS.hyb.p0 with
        chal1Done := Function.update sS.hyb.p0.chal1Done mId
          (Function.update (sS.hyb.p0.chal1Done mId) j true) } }
      hcom := setOpenedPairLoop (linY1 c κ mId j) (linA1 c κ mId j)
        es ys as (mulCheckReps κ) sS.hcom
      chal1Data := Function.update sS.chal1Data mId
        (Function.update (sS.chal1Data mId) j (some (es, ys, as))) }
  | true =>
    { sS with
      hyb := { sS.hyb with p0 := { sS.hyb.p0 with
        chal2 := Function.update sS.hyb.p0.chal2 mId
          (Function.update (sS.hyb.p0.chal2 mId) j (some es)) } }
      hcom := setOpenedPairLoop (linY2 c κ mId j) (linA2 c κ mId j)
        es ys as (mulCheckReps κ) sS.hcom
      chal2Data := Function.update sS.chal2Data mId
        (Function.update (sS.chal2Data mId) j (some (es, ys, as))) }

private theorem bh_chalData_match_eq {mId j m' j' : ℕ}
    {d : ℕ → ℕ → Option (List Bool × List Bool × List Bool)} (hcn : d mId j = none)
    (es ys as : List Bool) (f : List Bool → List Bool → List Bool → Bool) (raw rhs : Bool)
    (hhit : m' = mId → j' = j → f es ys as = rhs)
    (hmiss : (m' = mId → j' ≠ j) → rhs = raw) :
    (match Function.update d mId (Function.update (d mId) j (some (es, ys, as))) m' j' with
      | some (es', ys', as') => f es' ys' as' | none => raw) =
    (match d m' j' with | some (es', ys', as') => f es' ys' as' | none => rhs) := by
  by_cases hme : m' = mId
  · subst hme
    by_cases hje : j' = j
    · subst hje
      simp [hcn, hhit rfl rfl]
    · simp [hje, hmiss (fun _ => hje)]
  · simp [hme, hmiss (fun h => False.elim (hme h))]

private theorem bh_eff_chal_eq (p2 : Bool) {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} {sF : HComMulState}
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    (es ys as : List Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhChalState p2 c κ mId j sS es ys as) sF ω =
      bhEff sS sF ((bhChalLensU p2 ⟨mId, hm⟩ ⟨j, hj⟩).set
        ((bhChalLensR p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω
          fun t => ys.getD t.val false ^^ (es.getD t.val false && bhEffR sS sF ω mId))
        fun t => as.getD t.val false ^^ (es.getD t.val false && bhEffU0 sS sF ω mId j)) := by
  set sS' := bhChalState p2 c κ mId j sS es ys as
  set fR : Fin (mulCheckReps κ) → Bool :=
    fun t => ys.getD t.val false ^^ (es.getD t.val false && bhEffR sS sF ω mId)
  set fU : Fin (mulCheckReps κ) → Bool :=
    fun t => as.getD t.val false ^^ (es.getD t.val false && bhEffU0 sS sF ω mId j)
  set ω' := (bhChalLensU p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ((bhChalLensR p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fR) fU
  have hbase : ∀ m' : Fin c, (ω' m').rBit = (ω m').rBit ∧ (ω' m').choice = (ω m').choice ∧
      (ω' m').u0 = (ω m').u0 := fun m' => by
    have h1 := bhChalLens_set_base p2 ⟨mId, hm⟩ ⟨j, hj⟩ ω fR m'
    have h2 := bhChalLens_set_base p2 ⟨mId, hm⟩ ⟨j, hj⟩
      ((bhChalLensR p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fR) fU m'
    exact ⟨h2.2.2.2.1.trans h1.1, h2.2.2.2.2.1.trans h1.2.1, h2.2.2.2.2.2.1.trans h1.2.2.1⟩
  have hr : bhEffR sS' sF ω = bhEffR sS sF ω' := by
    funext m'
    dsimp only [bhEffR]
    split_ifs with hm'
    · cases p2 <;> simp only [sS', bhChalState, (hbase ⟨m', hm'⟩).1]
    · rfl
  have hc : bhEffC sS' sF ω = bhEffC sS sF ω' := by
    funext m' j'
    dsimp only [bhEffC]
    split_ifs with hm' hj' hj0 <;> try rfl
    all_goals cases p2 <;> simp only [sS', bhChalState, (hbase ⟨m', hm'⟩).2.1]
  have hu0 : bhEffU0 sS' sF ω = bhEffU0 sS sF ω' := by
    funext m' j'
    dsimp only [bhEffU0]
    rw [congrFun hr m']
    split_ifs with hm' hj' hj0 <;> try rfl
    all_goals cases p2 <;> simp only [sS', bhChalState, (hbase ⟨m', hm'⟩).2.2]
  have hr0 : ∀ m', bhEffR sS sF ω' m' = bhEffR sS sF ω m' := fun m' => by
    dsimp only [bhEffR]
    split_ifs with hm' <;> simp [hbase]
  have hu00 : ∀ m' j', bhEffU0 sS sF ω' m' j' = bhEffU0 sS sF ω m' j' := fun m' j' => by
    dsimp only [bhEffU0]
    rw [hr0 m']
    split_ifs with hm' hj' hj0 <;> simp [hbase]
  have hhitCoin (t : Fin (mulCheckReps κ)) :
      (if p2 then (ω' ⟨mId, hm⟩).r2 ⟨j, hj⟩ t else (ω' ⟨mId, hm⟩).r1 ⟨j, hj⟩ t) =
        (ys.getD t.val false ^^ (es.getD t.val false && bhEffR sS sF ω mId)) ∧
      (if p2 then (ω' ⟨mId, hm⟩).u2 ⟨j, hj⟩ t else (ω' ⟨mId, hm⟩).u1 ⟨j, hj⟩ t) =
        (as.getD t.val false ^^ (es.getD t.val false && bhEffU0 sS sF ω mId j)) := by
    dsimp only [ω', bhChalLensU, bhChalLensR, bhLensU1, bhLensR1, bhLensU2, bhLensR2,
      StateLens.comp, StateLens.funUpdate, fR, fU]
    cases p2 <;> simp
  have hmissCoin : ∀ (m' : Fin c) (j' : Fin (mulCheckReps κ)),
      (m'.val = mId → j'.val ≠ j) →
      (ω' m').r1 j' = (ω m').r1 j' ∧ (ω' m').r2 j' = (ω m').r2 j' ∧
      (ω' m').u1 j' = (ω m').u1 j' ∧ (ω' m').u2 j' = (ω m').u2 j' := fun m' j' h => by
    dsimp only [ω', bhChalLensU, bhChalLensR, bhLensU1, bhLensR1, bhLensU2, bhLensR2,
      StateLens.comp, StateLens.funUpdate]
    by_cases hme : m' = ⟨mId, hm⟩
    · have hjne : j' ≠ ⟨j, hj⟩ := fun hje => h (congrArg Fin.val hme) (congrArg Fin.val hje)
      cases p2 <;> simp [hme, hjne]
    · cases p2 <;> simp [hme]
  have hother : ∀ m' : Fin c,
      (p2 = false → (ω' m').r2 = (ω m').r2 ∧ (ω' m').u2 = (ω m').u2) ∧
      (p2 = true → (ω' m').r1 = (ω m').r1 ∧ (ω' m').u1 = (ω m').u1) := fun m' => by
    dsimp only [ω', bhChalLensU, bhChalLensR, bhLensU1, bhLensR1, bhLensU2, bhLensR2,
      StateLens.comp, StateLens.funUpdate]
    by_cases hme : m' = ⟨mId, hm⟩ <;> cases p2 <;> simp [hme]
  have hmR : bhEffMaskR sS' sF ω = bhEffMaskR sS sF ω' := by
    funext m' j' t
    dsimp only [bhEffMaskR]
    simp only [congrFun hr m', hr0 m']
    cases p2
    · dsimp only [sS', bhChalState] at hcn ⊢
      split_ifs with hm' hj' ht1 ht2 <;> try rfl
      · exact bh_chalData_match_eq hcn es ys as _ _ _
          (fun | rfl, rfl => (hhitCoin ⟨t, ht1⟩).1.symm)
          (fun h => congrFun (hmissCoin ⟨m', hm'⟩ ⟨j', hj'⟩ h).1 _)
      · cases sS.chal2Data m' j' <;> simp [(hother ⟨m', hm'⟩).1 rfl]
    · dsimp only [sS', bhChalState] at hcn ⊢
      split_ifs with hm' hj' ht1 ht2 <;> try rfl
      · cases sS.chal1Data m' j' <;> simp [(hother ⟨m', hm'⟩).2 rfl]
      · exact bh_chalData_match_eq hcn es ys as _ _ _
          (fun | rfl, rfl => (hhitCoin ⟨t - mulCheckReps κ, by omega⟩).1.symm)
          (fun h => congrFun (hmissCoin ⟨m', hm'⟩ ⟨j', hj'⟩ h).2.1 _)
  have hmU : bhEffMaskU sS' sF ω = bhEffMaskU sS sF ω' := by
    funext m' j' t
    dsimp only [bhEffMaskU]
    simp only [congrFun (congrFun hu0 m') j', hu00 m' j']
    cases p2
    · dsimp only [sS', bhChalState] at hcn ⊢
      split_ifs with hm' hj' ht0 ht1 ht2 <;> try rfl
      · exact bh_chalData_match_eq hcn es ys as _ _ _
          (fun | rfl, rfl => (hhitCoin ⟨t - 1, by omega⟩).2.symm)
          (fun h => congrFun (hmissCoin ⟨m', hm'⟩ ⟨j', hj'⟩ h).2.2.1 _)
      · cases sS.chal2Data m' j' <;> simp [(hother ⟨m', hm'⟩).1 rfl]
    · dsimp only [sS', bhChalState] at hcn ⊢
      split_ifs with hm' hj' ht0 ht1 ht2 <;> try rfl
      · cases sS.chal1Data m' j' <;> simp [(hother ⟨m', hm'⟩).2 rfl]
      · exact bh_chalData_match_eq hcn es ys as _ _ _
          (fun | rfl, rfl => (hhitCoin ⟨t - mulCheckReps κ - 1, by omega⟩).2.symm)
          (fun h => congrFun (hmissCoin ⟨m', hm'⟩ ⟨j', hj'⟩ h).2.2.2 _)
  exact MulEff.ext hr hmR hmU hc (by
    funext m' j' t
    simp only [bhEff, bhEffRecvV, hr, hc, hu0, hmR, hmU])

private theorem bh_eff_chal_self (p2 : Bool) {c κ mId j : ℕ} (hm : mId < c)
    (hj : j < mulCheckReps κ) {sS : HComMulSimState} {sF : HComMulState}
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    (es : List Bool) (ω : BHCoinSpace c κ) :
    let LR := bhChalLensR p2 ⟨mId, hm⟩ ⟨j, hj⟩
    let LU := bhChalLensU p2 ⟨mId, hm⟩ ⟨j, hj⟩
    let ys := List.ofFn fun t => LR.get ω t ^^ (es.getD t.val false && bhEffR sS sF ω mId)
    let as := List.ofFn fun t => LU.get ω t ^^ (es.getD t.val false && bhEffU0 sS sF ω mId j)
    bhEff (bhChalState p2 c κ mId j sS es ys as) sF ω = bhEff sS sF ω := by
  intro LR LU ys as
  rw [bh_eff_chal_eq p2 hm hj hcn es ys as ω]
  have h1' : (fun t : Fin (mulCheckReps κ) => ys.getD t.val false ^^
      (es.getD t.val false && bhEffR sS sF ω mId)) = LR.get ω := funext fun t => by
    simp only [ys, List.getD_ofFn_of_lt _ t.isLt false]
    cases LR.get ω t <;> cases (es.getD t.val false && bhEffR sS sF ω mId) <;> rfl
  have h2' : (fun t : Fin (mulCheckReps κ) => as.getD t.val false ^^
      (es.getD t.val false && bhEffU0 sS sF ω mId j)) = LU.get ω := funext fun t => by
    simp only [as, List.getD_ofFn_of_lt _ t.isLt false]
    cases LU.get ω t <;> cases (es.getD t.val false && bhEffU0 sS sF ω mId j) <;> rfl
  rw [h1', h2']
  exact congrArg (bhEff sS sF) (by rw [LR.set_get ω, LU.set_get ω])

private theorem bh_chal_bind_eq (p2 : Bool) {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (hm : mId < c) (hj : j < mulCheckReps κ) {sS : HComMulSimState} {sF : HComMulState}
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    (resp : MulNetR) (es : List Bool) :
    let LR := bhChalLensR p2 ⟨mId, hm⟩ ⟨j, hj⟩
    let LU := bhChalLensU p2 ⟨mId, hm⟩ ⟨j, hj⟩
    let k : List Bool → List Bool → BHCoinSpace c κ →
        PMF (RoutedNetR HComMulOutput HComMulCompNetR × HComMulRealState) := fun ys as ω =>
      PMF.pure (.inr (.inl resp),
        mkRealState c κ C (bhChalState p2 c κ mId j sS es ys as) sF
          (bhEff (bhChalState p2 c κ mId j sS es ys as) sF ω))
    (PMF.uniformOfFintype (BHCoinSpace c κ)).bind (fun ω =>
        k (List.ofFn fun t => LR.get ω t ^^ (es.getD t.val false && bhEffR sS sF ω mId))
          (List.ofFn fun t => LU.get ω t ^^ (es.getD t.val false && bhEffU0 sS sF ω mId j)) ω) =
      (uniformList (mulCheckReps κ)).bind fun ys =>
        (uniformList (mulCheckReps κ)).bind fun as =>
          (PMF.uniformOfFintype (BHCoinSpace c κ)).bind fun ω => k ys as ω := by
  intro LR LU k
  have hb := bhChalLens_set_base p2 ⟨mId, hm⟩ ⟨j, hj⟩
  have hR_inv : ∀ ω x, bhEffR sS sF (LR.set ω x) mId = bhEffR sS sF ω mId := fun ω x => by
    simp [bhEffR, hm, LR, (hb ω x ⟨mId, hm⟩).1]
  have hRU_inv : ∀ ω x, bhEffR sS sF (LU.set ω x) mId = bhEffR sS sF ω mId := fun ω x => by
    simp [bhEffR, hm, LU, (hb ω x ⟨mId, hm⟩).2.2.2.1]
  have hU_R : ∀ ω x, bhEffU0 sS sF (LR.set ω x) mId j = bhEffU0 sS sF ω mId j := fun ω x => by
    simp [bhEffU0, hm, hj, LR, hR_inv ω x, (hb ω x ⟨mId, hm⟩).2.2.1]
  have hU_U : ∀ ω x, bhEffU0 sS sF (LU.set ω x) mId j = bhEffU0 sS sF ω mId j := fun ω x => by
    simp [bhEffU0, hm, hj, LU, hRU_inv ω x, (hb ω x ⟨mId, hm⟩).2.2.2.2.2.1]
  exact bh_expose_pair LR LU
    (fun ω t => es.getD t.val false && bhEffR sS sF ω mId)
    (fun ω t => es.getD t.val false && bhEffU0 sS sF ω mId j)
    (fun ω x => funext fun t => by simp [hR_inv])
    (fun ω x => funext fun t => by simp [hU_U])
    (fun ω x => funext fun t => by simp [hU_R])
    (fun ω x => (hb ω x ⟨mId, hm⟩).2.2.2.2.2.2)
    k
    (fun ys as ω x => by
      dsimp only [k]
      rw [bh_eff_chal_eq p2 hm hj hcn es ys as (LR.set ω x),
        bh_eff_chal_eq p2 hm hj hcn es ys as ω, hR_inv, hU_R]
      simp only [LR, StateLens.set_set])
    (fun ys as ω x => by
      dsimp only [k]
      rw [bh_eff_chal_eq p2 hm hj hcn es ys as (LU.set ω x),
        bh_eff_chal_eq p2 hm hj hcn es ys as ω, hRU_inv, hU_U]
      cases p2
      · dsimp only [LU, bhChalLensU, bhChalLensR]
        rw [(bh_set_r_u_comm ω _ _ x).1]
      · dsimp only [LU, bhChalLensU, bhChalLensR]
        rw [(bh_set_r_u_comm ω _ _ x).2])

private theorem bh_chal_inv (p2 : Bool) {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hod : (sS.hyb.p0.otData mId j).isSome = true)
    (hrv : p2 = true → (sS.hyb.p1.recvV mId j).isSome = true)
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    {es ys as : List Bool} (hle : es.length = mulCheckReps κ)
    (hly : ys.length = mulCheckReps κ) (hla : as.length = mulCheckReps κ) :
    BHInv c κ C (bhChalState p2 c κ mId j sS es ys as) sF := by
  have hbits : ∀ q, ((bhChalState p2 c κ mId j sS es ys as).hcom.hcom.bank q).bits =
      (sS.hcom.hcom.bank q).bits := by
    cases p2 <;> exact (setOpenedPairLoop_bits_other _ _ es ys as (mulCheckReps κ) sS.hcom).1
  have hmono := hInv.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _)
    (fun _ => OptExt.refl _) (fun ω => ⟨_, bh_eff_chal_eq p2 hm hj hcn es ys as ω⟩)
  refine ⟨hInv.corrupt,
    by cases p2 <;> exact SplitHComInv.setOpenedPairLoopS h0 _ _ _ _ _ _ hInv.hcom,
    by cases p2 <;> exact hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, ?_, ?_⟩
  · by_cases hme : m = mId
    · subst hme
      have hs := (hInv.sess m).of_same_bits
        (sS' := { sS with hcom := (bhChalState p2 c κ m j sS es ys as).hcom })
        rfl rfl rfl rfl hbits (fun _ => OptExt.refl _)
      cases p2
      · exact { hs with
          chal1Iff := fun j' => by
            dsimp [bhChalState]
            by_cases hje : j' = j <;> simp [hje, hs.chal1Iff j']
          chal1Imp := fun j' e' y' a' h => by
            dsimp only [bhChalState] at h
            rw [Function.update_self] at h
            by_cases hje : j' = j
            · subst hje
              simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨hod, hle, hly, hla⟩
            · update_simp at h
              exact (hInv.sess m).chal1Imp j' e' y' a' h }
      · exact { hs with
          chal2Eq := fun j' => by
            dsimp only [bhChalState]
            by_cases hje : j' = j <;> simp [hje, (hInv.sess m).chal2Eq j']
          chal2Imp := fun j' e' y' a' h => by
            dsimp only [bhChalState] at h
            rw [Function.update_self] at h
            by_cases hje : j' = j
            · subst hje
              simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨hod, hrv rfl, hle, hly, hla⟩
            · update_simp at h
              exact (hInv.sess m).chal2Imp j' e' y' a' h }
    · cases p2
      · exact (hInv.sess m).frame
          { c1Done := by
              dsimp only [bhChalState]
              update_simp
            cd1 := by
              dsimp only [bhChalState]
              update_simp
            slot0 := fun _ => by simp [hbits 0], slot1 := fun _ => by simp [hbits 1] }
      · exact (hInv.sess m).frame
          { chal2 := by
              dsimp only [bhChalState]
              update_simp
            cd2 := by
              dsimp only [bhChalState]
              update_simp
            slot0 := fun _ => by simp [hbits 0], slot1 := fun _ => by simp [hbits 1] }
  · cases p2 <;> refine hmono.of_setOpenedPairLoop h0 (mulCheckReps κ) fun t ht ω => ?_
    · have hsp := bh_linYA1_spec h0 (hInv.sess mId) ht hod
        (bhEff (bhChalState false c κ mId j sS es ys as) sF ω) (es.getD t false)
      refine ⟨⟨hsp.1.1, hsp.1.2.trans ?_⟩, ⟨hsp.2.1, hsp.2.2.trans ?_⟩⟩
      · simp [bhEff, bhEffMaskR, hm, hj, ht, bhChalState]
      · simp [bhEff, bhEffMaskU, hm, hj, ht, bhChalState]
    · have hsp := bh_linYA2_spec h0 (hInv.sess mId) ht hod
        (bhEff (bhChalState true c κ mId j sS es ys as) sF ω) (es.getD t false)
      have hge : ¬(mulCheckReps κ + t < mulCheckReps κ) := by omega
      have hsub : mulCheckReps κ + t + 1 - mulCheckReps κ - 1 = t := by omega
      refine ⟨⟨hsp.1.1, hsp.1.2.trans ?_⟩, ⟨hsp.2.1, hsp.2.2.trans ?_⟩⟩
      · simp [bhEff, bhEffMaskR, hm, hj, hge, ht, bhChalState]
      · simp [bhEff, bhEffMaskU, hm, hj, hge, hsub, ht, bhChalState]
  · cases p2 <;> exact hInv.openTag.of_opened_has_user (fun i _ _ hx hlt =>
        setOpenedPairLoop_opened_of_has_user hx hlt
          (fun t e y hy => by
            cases e <;> simp only [linY1, linY2, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hy <;> rcases hy with rfl | rfl <;>
              first | exact c_le_slotMaskR .. | exact c_le_slotR ..)
          (fun t e y hy => by
            cases e <;> simp only [linA1, linA2, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hy <;> rcases hy with rfl | rfl <;>
              exact c_le_slotMaskU ..) (mulCheckReps κ) sS.hcom i) rfl rfl rfl rfl

private structure BHChalSample where
  e : List Bool
  ys : List Bool
  as : List Bool

private theorem bhStepOk_chal (p2 : Bool) {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {mId j : ℕ} (q : MulNetQ)
    (resp : List Bool → MulNetR) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) (hm : mId < cap κ) (hj : j < mulCheckReps κ)
    (hod : (sS.hyb.p0.otData mId j).isSome = true)
    (hrv : p2 = true → (sS.hyb.p1.recvV mId j).isSome = true)
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    (p_es : PMF (List Bool)) (hp_es : ∀ es ∈ p_es.support, es.length = mulCheckReps κ)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF =
      p_es.bind fun es => (uniformList (mulCheckReps κ)).bind fun ys =>
        (uniformList (mulCheckReps κ)).bind fun as =>
          PMF.pure (.inr (.inl (resp es)), (bhChalState p2 (cap κ) κ mId j sS es ys as, sF)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
      p_es.bind fun es =>
        let ys := List.ofFn fun t => (bhChalLensR p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && bhEffR sS sF ω mId)
        let as := List.ofFn fun t => (bhChalLensU p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && bhEffU0 sS sF ω mId j)
        PMF.pure (.inr (.inl (resp es)),
          mkRealState (cap κ) κ C (bhChalState p2 (cap κ) κ mId j sS es ys as) sF
            (bhEff (bhChalState p2 (cap κ) κ mId j sS es ys as) sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  let K := mulCheckReps κ
  let p : PMF BHChalSample := p_es.bind fun es => (uniformList K).bind fun ys =>
    (uniformList K).bind fun as => PMF.pure ⟨es, ys, as⟩
  refine bhStepOk_bind p (fun x => .inr (.inl (resp x.e)))
    (fun x => bhChalState p2 (cap κ) κ mId j sS x.e x.ys x.as) (fun _ => sF) ?_ ?_ ?_
  · rw [closeEval_sim_outer _ _ _ _ _ _ hq, hsim]
    dsimp only [p]
    pmf_swap
  · rw [show (fun ω => Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer q)))).run (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)))) =
          _ from funext fun ω => (closeEval_real_outer ..).trans (hreal ω)]
    dsimp only [p]
    pmf_swap with es
    exact (bh_chal_bind_eq p2 (C := C) hm hj hcn (resp es) es).trans (by pmf_swap)
  · intro x hx
    dsimp only [p] at hx
    supp_cases hx with ⟨es, hes, ys, hys, as, has, rfl⟩
    exact bh_chal_inv p2 h0 hInv hm hj hod hrv hcn (hp_es es hes)
      (length_of_mem_support_uniformList hys) (length_of_mem_support_uniformList has)

theorem bh_step_respondChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ) (es : List Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.respondChal1 mId j es)))) sS sF := by
  let K := mulCheckReps κ
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p0.otData mId j).isSome && !sS.hyb.p0.chal1Done mId j &&
      decide (es.length = mulCheckReps κ) && !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨⟨⟨⟨hm, hj⟩, hod⟩, hc1f⟩, hle⟩, _⟩ :
        ((((mId < cap κ ∧ j < mulCheckReps κ) ∧ (sS.hyb.p0.otData mId j).isSome = true) ∧
          sS.hyb.p0.chal1Done mId j = false) ∧ es.length = mulCheckReps κ) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hc1 : sS.chal1Data mId j = none := by
      have := (hInv.sess mId).chal1Iff j
      rw [hc1f] at this
      exact Option.not_isSome_iff_eq_none.mp (by simp [this])
    obtain ⟨sp, hq0, _, _⟩ := bh_p0_req_of_rBit (hInv.sess mId)
      ((hInv.sess mId).otDataImp j hod).2
    refine bhStepOk_chal false h0 (.respondChal1 mId j es) (fun _ => .ack) hInv hm hj hod
      (fun h => by cases h) hc1 (PMF.pure es)
      (fun e he => ((PMF.mem_support_pure_iff _ _).mp he) ▸ hle) rfl ?_ fun ω => ?_
    · rw [PMF.pure_bind]
      dsimp only [hComMulSimNetP0]
      simp only [h0, ↓reduceIte, hg, hq0]
      rw [simEval_sample_bind, eval_uniformBits]
      refine congrArg (PMF.bind _) (funext fun ys => ?_)
      rw [bh_sampleOrDeriveA_honest h1, simEval_sample_bind, eval_uniformBits]
      exact congrArg (PMF.bind _) (funext fun as => simEval_pure _ _ _)
    · rw [PMF.pure_bind]
      dsimp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0]
      simp only [h0, h1, ↓reduceIte, Option.isSome_map, hg]
      rw [realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _), realOuterEval_pure]
      have hsp := fun t (ht : t < K) =>
        bh_linYA1_spec h0 (hInv.sess mId) ht hod (bhEff sS sF ω) (es.getD t false)
      rw [openCheckPairPure_eq_setOpenedPairLoop
        (ys := List.ofFn fun t => (bhLensR1 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && bhEffR sS sF ω mId))
        (as := List.ofFn fun t => (bhLensU1 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && bhEffU0 sS sF ω mId j))
        (fun t ht => (hsp t ht).1.1) (fun t ht => (hsp t ht).2.1)
        (fun t ht => (hsp t ht).1.2.trans (by
          dsimp only [K] at ht
          rw [List.getD_ofFn_of_lt _ ht false]
          simp [bhEff, bhEffMaskR, hm, hj, ht, hc1, bhLensR1, StateLens.comp, StateLens.funUpdate]))
        (fun t ht => (hsp t ht).2.2.trans (by
          dsimp only [K] at ht
          rw [List.getD_ofFn_of_lt _ ht false]
          simp [bhEff, bhEffMaskU, hm, hj, ht, hc1, bhLensU1, StateLens.comp,
            StateLens.funUpdate])),
        splitHCom_setOpenedPairLoop_aux _ _ _ _ _ _ _ K _
          (fun t _ => linY1_not_user ..) (fun t _ => linA1_not_user ..),
        bh_eff_chal_self false hm hj hc1 es ω]
      dsimp only [mkRealState, bhChalState]
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
        h0, h1, ↓reduceIte, Option.isSome_map, hg, Bool.false_eq_true])

theorem bh_step_sendChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.sendChal2 mId j)))) sS sF := by
  let K := mulCheckReps κ
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hj⟩, _⟩ : (mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    cases hch2 : sS.hyb.p0.chal2 mId j with
    | some es =>
      exact bh_outer_pure_noop hInv (.challenge (some es)) rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hch2])
        (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
          h0, h1, ↓reduceIte, hg, hch2])
    | none =>
      have hc2 : sS.chal2Data mId j = none := by
        have := (hInv.sess mId).chal2Eq j
        rw [hch2] at this
        cases hx : sS.chal2Data mId j <;> simp [hx] at this ⊢
      by_cases hod : (sS.hyb.p0.otData mId j).isSome = true
      · obtain ⟨sp, hq0, _, _⟩ := bh_p0_req_of_rBit (hInv.sess mId)
          ((hInv.sess mId).otDataImp j hod).2
        let ok := ((sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
            some (.committed (slotChoiceC (cap κ) κ mId j))) &&
            pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom
        have hpoll : ∀ ω : BHCoinSpace (cap κ) κ,
            realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C (.sendChal2 mId j)
              (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
              (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
            if ok then realOuterEval cap κ C (do
                let es ← ProbOracleComp.sample (uniformBits K)
                openCheckPairLoop (linY2 (cap κ) κ mId j) (linA2 (cap κ) κ mId j) es K
                let p0' := mkP0 κ sS.hyb.p0 sF (bhEff sS sF ω)
                let c2' := Function.update p0'.chal2 mId
                  (Function.update (p0'.chal2 mId) j (some es))
                pure (.challenge (some es),
                  HComMulHybridState.mk { p0' with chal2 := c2' }
                    (mkP1 κ sS.hyb.p1 sF (bhEff sS sF ω))))
              (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2
            else PMF.pure (.inr (.inl (.challenge none)),
              mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)) := fun ω => by
          dsimp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0]
          simp only [h0, h1, ↓reduceIte, hg, hch2, Option.isSome_map, hod]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _),
            realOuterEval_bind_of_pure (runFrom_eager_pollCommits h0 _ _ _)]
          dsimp only
          rw [(hcomAnd_stepInput_snd_query 0 _).1,
            splitHCom_queryCommit_aux hInv.hcom _ 0 (c_le_slotChoiceC ..),
            splitHCom_pollCommits_aux _ 0 _ (mulOTLen κ) (fun t _ => c_le_slotRecvV ..)]
          dsimp only [ok]
          split_ifs
          · rfl
          · exact realOuterEval_pure _ _ _
        by_cases hok : ok = true
        · have hrv : (sS.hyb.p1.recvV mId j).isSome = true := by
            have hoc : (sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 =
                some (.committed (slotChoiceC (cap κ) κ mId j)) := by
              simpa [ok, beq_iff_eq] using ((Bool.and_eq_true _ _).mp hok).1
            rw [← (hInv.sess mId).recvVSlotC hm j hj]
            exact hInv.hcom.comDelivS 1 _ (queryCommit_eq_committed_imp hoc)
          refine bhStepOk_chal true h0 (.sendChal2 mId j) (fun es => .challenge (some es))
            hInv hm hj hod (fun _ => hrv) hc2 (uniformList K)
            (fun es hes => length_of_mem_support_uniformList hes) rfl ?_ fun ω => ?_
          · dsimp only [hComMulSimNetP0]
            simp only [h0, ↓reduceIte, hg, hch2, hod, hq0, show (((sS.hcom.stepInput 0
              (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
              some (.committed (slotChoiceC (cap κ) κ mId j))) &&
              pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true from hok]
            rw [simEval_sample_bind, eval_uniformBits]
            refine congrArg (PMF.bind _) (funext fun es => ?_)
            rw [simEval_sample_bind, eval_uniformBits]
            refine congrArg (PMF.bind _) (funext fun ys => ?_)
            rw [bh_sampleOrDeriveA_honest h1, simEval_sample_bind, eval_uniformBits]
            exact congrArg (PMF.bind _) (funext fun as => simEval_pure _ _ _)
          · rw [hpoll ω, ite_eq_left hok, realOuterEval_sample_bind, eval_uniformBits]
            refine congrArg (PMF.bind _) (funext fun es => ?_)
            rw [realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _),
              realOuterEval_pure]
            dsimp only [mkRealState]
            have hsp := fun t (ht : t < K) =>
              bh_linYA2_spec h0 (hInv.sess mId) ht hod (bhEff sS sF ω) (es.getD t false)
            rw [openCheckPairPure_eq_setOpenedPairLoop
              (ys := List.ofFn fun t => (bhLensR2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
                (es.getD t.val false && bhEffR sS sF ω mId))
              (as := List.ofFn fun t => (bhLensU2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
                (es.getD t.val false && bhEffU0 sS sF ω mId j))
              (fun t ht => (hsp t ht).1.1) (fun t ht => (hsp t ht).2.1)
              (fun t ht => (hsp t ht).1.2.trans (by
                dsimp only [K] at ht
                rw [List.getD_ofFn_of_lt _ ht false]
                simp [bhEff, bhEffMaskR, hm, hj, ht, hc2, bhLensR2, StateLens.comp,
                  StateLens.funUpdate, show ¬(mulCheckReps κ + t < mulCheckReps κ) by omega]))
              (fun t ht => (hsp t ht).2.2.trans (by
                dsimp only [K] at ht
                rw [List.getD_ofFn_of_lt _ ht false]
                have hs' : mulCheckReps κ + t + 1 - mulCheckReps κ - 1 = t := by omega
                simp [bhEff, bhEffMaskU, hm, hj, ht, hc2, bhLensU2, StateLens.comp,
                  StateLens.funUpdate, show ¬(mulCheckReps κ + t < mulCheckReps κ) by omega, hs'])),
              splitHCom_setOpenedPairLoop_aux _ _ _ _ _ _ _ K _
                (fun t _ => linY2_not_user ..) (fun t _ => linA2_not_user ..)]
            rw [bh_eff_chal_self true hm hj hc2 es ω]
            simp only [mkP0, bhChalState, bhChalLensR, bhChalLensU, h0, h1, ↓reduceIte, K]
        · refine bh_outer_noop hInv (.challenge none) rfl ?_
            (fun ω => (hpoll ω).trans (ite_eq_right hok))
          dsimp only [hComMulSimNetP0]
          simp only [h0, ↓reduceIte, hg, hch2, hod, hq0, show (((sS.hcom.stepInput 0
            (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
            some (.committed (slotChoiceC (cap κ) κ mId j))) &&
            pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = false from
            Bool.eq_false_iff.mpr hok, Bool.false_eq_true, simEval_pure]
      · exact bh_outer_pure_noop hInv (.challenge none) rfl
          (by dsimp only [hComMulSimNetP0]
              simp only [h0, ↓reduceIte, hg, hch2, hod, Bool.false_eq_true])
          (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
            h0, h1, ↓reduceIte, hg, hch2, Option.isSome_map, hod, Bool.false_eq_true])
  · exact bh_outer_pure_noop hInv (.challenge none) rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
        h0, h1, ↓reduceIte, hg, Bool.false_eq_true])

/-! ### 5. `verifyChal2` -/

theorem bh_step_verifyChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.verifyChal2 mId j)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p0.sessOk mId j).isNone && !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, _⟩, _⟩ :
        ((mId < cap κ ∧ j < mulCheckReps κ) ∧ (sS.hyb.p0.sessOk mId j).isNone = true) ∧
          sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    cases hc2 : sS.chal2Data mId j with
    | none =>
      have hch2 : sS.hyb.p0.chal2 mId j = none := by
        rw [(hInv.sess mId).chal2Eq j, hc2]
        rfl
      refine bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2])
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
            hg, hch2]
          cases sS.hyb.p0.rBit mId <;> cases sS.hyb.p0.otData mId j <;> rfl)
    | some p =>
      rcases p with ⟨es, ys, as⟩
      have hch2 : sS.hyb.p0.chal2 mId j = some es := by
        rw [(hInv.sess mId).chal2Eq j, hc2]
        rfl
      obtain ⟨hod, hrv, _, _, _⟩ := (hInv.sess mId).chal2Imp j es ys as hc2
      obtain ⟨od, hodE⟩ := Option.isSome_iff_exists.mp hod
      obtain ⟨rb, hrbE⟩ := Option.isSome_iff_exists.mp ((hInv.sess mId).otDataImp j hod).2
      have hvEq : ∀ ω : BHCoinSpace (cap κ) κ, verifyB2Pure (cap κ) κ mId j
            ((bhEff sS sF ω).r mId) ((bhEff sS sF ω).rList κ mId j) ((bhEff sS sF ω).uList κ mId j)
            es (mulCheckReps κ) (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom
              sF.hcomAnd ((bhEff sS sF ω).aux (cap κ) κ)) =
            verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom := fun ω => by
        rw [verifyB2Pure_eq_verifyB2SimPure (ys := ys) (as := as)
          (fun t ht => by
            rw [MulEff.rList_getD _ _ _ _ (by omega)]
            simp only [bhEff, bhEffMaskR, hm, hj, show ¬(mulCheckReps κ + t < mulCheckReps κ) by
              omega, Nat.add_sub_cancel_left, ht, ↓reduceDIte, hc2]
            cases ys.getD t false <;> cases (es.getD t false && bhEffR sS sF ω mId) <;> rfl)
          (fun t ht => by
            have hlt : mulCheckReps κ + t + 1 < mulOTLen κ := Nat.succ_lt_succ (by omega)
            rw [MulEff.uList_getD _ _ _ _ hlt, MulEff.uList_getD _ _ _ _ (Nat.succ_pos _)]
            simp only [bhEff, bhEffMaskU, hm, hj, Nat.add_one_ne_zero, ↓reduceIte,
              Nat.add_sub_cancel, show ¬(mulCheckReps κ + t < mulCheckReps κ) by omega,
              show mulCheckReps κ + t + 1 - mulCheckReps κ - 1 = t by omega, ht, ↓reduceDIte, hc2]
            cases as.getD t false <;> cases (es.getD t false && bhEffU0 sS sF ω mId j) <;> rfl)]
        exact splitHCom_verifyB2Sim_aux hInv.hcom _ κ mId j es ys as (mulCheckReps κ)
      let ok' := Function.update sS.hyb.p0.sessOk mId
        (Function.update (sS.hyb.p0.sessOk mId) j (some true))
      let sPass : HComMulSimState :=
        { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with sessOk := ok' } } }
      let failOk := Function.update sS.hyb.p0.sessOk mId
        (Function.update (sS.hyb.p0.sessOk mId) j (some false))
      have hverPre : ∀ ω : BHCoinSpace (cap κ) κ,
          realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C (.verifyChal2 mId j)
            (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
            (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
          PMF.pure (.inr (.inl .ack),
            match verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom with
            | .waiting => mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)
            | .passed _ => mkRealState (cap κ) κ C sPass sF (bhEff sS sF ω)
            | .failed => mkRealState (cap κ) κ C
                (bhAbortS sS mId 0 failOk sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok) sF
                (bhEff sS sF ω)) :=
        fun ω => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
            hg, hrbE, hodE, hch2, Option.map_some]
          rw [realOuterEval_bind_of_pure (runFrom_eager_verifyB2 h0 _ _ _ _ _ _ _ _ _ _), hvEq ω]
          cases verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom <;>
            simp only [realOuterEval_pure]
          · dsimp only [sPass, ok', mkRealState, mkP0]
          · dsimp only [bhAbortS, failOk, mkRealState, mkP0, mkP1]
            simp only [Fin.reduceEq, ↓reduceIte]
      cases hv : verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom with
      | waiting =>
        refine bh_outer_noop hInv .ack rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2, hv, simEval_pure])
          (fun ω => by rw [hverPre ω, hv])
      | passed _ =>
        refine bh_outer_det (r := .ack) (sS' := sPass) (sF' := sF) rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2, hv, simEval_pure, sPass, ok'])
          (fun ω => by
            rw [hverPre ω, hv]
            rfl)
          ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl, fun m =>
            { hInv.sess m with
              sessOkImp := fun j' h => by
                dsimp only [sPass, ok'] at h
                by_cases hme : m = mId
                · subst hme
                  rw [Function.update_self] at h
                  by_cases hje : j' = j
                  · exact hje ▸ hrv
                  · exact (hInv.sess m).sessOkImp j' (by rwa [Function.update_of_ne hje] at h)
                · exact (hInv.sess m).sessOkImp j' (by rwa [Function.update_of_ne hme] at h) },
            hInv.openSound, hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
      | failed =>
        refine bh_p0_abort (mId := mId) h0 h1 hInv failOk
          (fun m j' h => by
            dsimp only [failOk] at h
            by_cases hme : m = mId <;> by_cases hje : j' = j <;> simp_all) rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2, hv]
              exact simEval_abortMul (hInv.capF_eq.symm ▸ hm) 0 _)
          (fun ω => by
            dsimp only
            rw [hverPre ω, hv]
            dsimp only [bhAbortS, mkRealState, mkP0]
            simp only [h0, h1, Fin.reduceEq, ↓reduceIte])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
        h0, h1, ↓reduceIte, hg, Bool.false_eq_true])

/-! ### 6. `openD` -/

private def bhOpenDState (c κ mId idA : ℕ) (sS : HComMulSimState) (d : Bool) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      beaverD := Function.update sS.hyb.p0.beaverD mId (some d) } }
    hcom := sS.hcom.setOpened 0 (linD c κ mId idA) d }

private theorem bh_eff_openD_eq {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {a : Bool} (hbd : sS.hyb.p0.beaverD mId = none)
    (hsh : (sF.mulSlots mId).shares = none) (hq0 : sS.hyb.p0.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a) (d : Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhOpenDState c κ mId sp.idA sS d) sF ω =
      bhEff sS sF ((bhLensRBit ⟨mId, hm⟩).set ω (a ^^ d)) := by
  set sS' := bhOpenDState c κ mId sp.idA sS d
  set ω' := (bhLensRBit ⟨mId, hm⟩).set ω (a ^^ d)
  have hf : ∀ m', (ω' m').choice = (ω m').choice ∧ (ω' m').u0 = (ω m').u0 ∧
      (ω' m').r1 = (ω m').r1 ∧ (ω' m').r2 = (ω m').r2 ∧
      (ω' m').u1 = (ω m').u1 ∧ (ω' m').u2 = (ω m').u2 :=
    bhLensRBit_set_other ⟨mId, hm⟩ ω (a ^^ d)
  have hr : bhEffR sS' sF ω = bhEffR sS sF ω' := by
    funext m'
    dsimp only [bhEffR, sS', bhOpenDState]
    split_ifs with hm' <;> try rfl
    by_cases hme : m' = mId
    · subst hme
      simp [hq0, ha, hbd, ω', bhLensRBit_set_rBit]
    · have hne : (⟨m', hm'⟩ : Fin c) ≠ ⟨mId, hm⟩ := fun h => hme (congrArg Fin.val h)
      simp [Function.update_of_ne hme, ω', bhLensRBit_set_rBit, hne]
  have hc : bhEffC sS' sF ω = bhEffC sS sF ω' := by
    funext m' j'
    dsimp only [bhEffC, sS', bhOpenDState]
    split_ifs with hm' hj' hj0 <;> try rfl
    all_goals simp only [(hf ⟨m', hm'⟩).1]
  have hu0 := bhEffU0_eq_of_eq_r hsh hr
    (fun _ hne => Function.update_of_ne hne _ _) (fun _ _ => rfl) (fun m' => (hf m').2.1)
  exact bhEff_eq_of_base hr hc hu0 rfl rfl (fun m' => (hf m').2.2.1.symm)
    (fun m' => (hf m').2.2.2.1.symm) (fun m' => (hf m').2.2.2.2.1.symm)
    (fun m' => (hf m').2.2.2.2.2.symm)

private theorem bh_openD_inv {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec} {a : Bool}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (hidA : sp.idA < c) (hrb : (sS.hyb.p0.rBit mId).isSome = true)
    (hbd : sS.hyb.p0.beaverD mId = none) (hsh : (sF.mulSlots mId).shares = none)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true) (d : Bool) :
    BHInv c κ C (bhOpenDState c κ mId sp.idA sS d) sF := by
  have hbits := setOpened_bits sS.hcom 0 (linD c κ mId sp.idA) d
  refine ⟨hInv.corrupt, hInv.hcom.setOpenedS_honest h0 _ _,
    hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, ?_, ?_⟩
  · by_cases hme : m = mId
    · subst hme
      have hs := (hInv.sess m).of_same_bits
        (sS' := { sS with hcom := sS.hcom.setOpened 0 (linD c κ m sp.idA) d })
        rfl rfl rfl rfl hbits (fun _ => OptExt.refl _)
      exact { hs with
        beaverDImp := fun d' _ => ⟨hrb, hrvAll, sp, hq0, hq1, by simp [ha]⟩
        sharesImp := fun u v hv => by simp [hsh] at hv }
    · exact (hInv.sess m).frame
        { bd := Function.update_of_ne hme _ _
          slot0 := fun _ => by simp [bhOpenDState, hbits 0]
          slot1 := fun _ => by simp [bhOpenDState, hbits 1] }
  · have hmono := hInv.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨_, bh_eff_openD_eq hm hbd hsh hq0 ha d ω⟩)
    refine hmono.setOpened 0 (linD c κ mId sp.idA) d fun ω => ?_
    have hR := bh_bits_slotR (hF := sF.hcomAnd)
      (bhEff (bhOpenDState c κ mId sp.idA sS d) sF ω) h0 (((hInv.sess mId).rBitSlot hm).trans hrb)
    have hA : ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
        ((bhEff (bhOpenDState c κ mId sp.idA sS d) sF ω).aux c κ)).hcom.bank 0).bits sp.idA =
        some a := by rw [splitHCom_bits_user_honest h0 hidA, ha]
    refine ⟨by simp [allCommitted_eq_true_iff, linD, hR, hA], ?_⟩
    rw [xorBits_linD, hR, hA]
    simp only [Option.getD_some, bhEff, bhEffR, hm, ↓reduceDIte,
      bhOpenDState, Function.update_self, hq0, ha]
    cases a <;> cases d <;> rfl
  · refine hInv.openTag.of_setOpened 0 (linD c κ mId sp.idA) d rfl
      (fun m idA' _ _ _ heq => by
        have hme : m = mId := slotR_inj (by simpa [linD] using congrArg List.head? heq)
        subst hme
        simp [bhOpenDState])
      (fun m d' hd' => by
        by_cases hme : m = mId
        · subst hme
          simp [hbd] at hd'
        · simp [bhOpenDState, Function.update_of_ne hme, hd'])
      (fun _ _ _ _ h1 _ => absurd h1 (by decide)) (fun _ _ h => h)
      (fun m idU e _ _ _ heq => False.elim (linD_ne_linCheckU c κ mId sp.idA m idU e heq.symm))
      (fun _ h => h) (fun _ _ _ _ _ h1 _ => absurd h1 (by decide)) (fun _ h => h)

theorem bh_step_openD {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.openD mId)))) sS sF := by
  let K := mulCheckReps κ
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.beaverD mId).isNone &&
      !sS.hyb.p0.aborted mId &&
      allNat (fun j => sS.hyb.p0.sessOk mId j == some true) (mulCheckReps κ)) = true
  · have ⟨⟨⟨hm, hbdN⟩, _⟩, hall⟩ :
        ((mId < cap κ ∧ (sS.hyb.p0.beaverD mId).isNone = true) ∧ sS.hyb.p0.aborted mId = false) ∧
        allNat (fun j => sS.hyb.p0.sessOk mId j == some true) (mulCheckReps κ) = true := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hbd : sS.hyb.p0.beaverD mId = none := Option.isNone_iff_eq_none.mp hbdN
    have hrvAll : ∀ j < K, (sS.hyb.p1.recvV mId j).isSome = true := fun j hj =>
      (hInv.sess mId).sessOkImp j (beq_iff_eq.mp ((allNat_eq_true_iff _ K).mp hall j hj))
    obtain ⟨_, hod0, sp, hq0, hq1⟩ := (hInv.sess mId).recvVImp 0 (hrvAll 0 (Nat.succ_pos κ))
    have hrbS := ((hInv.sess mId).otDataImp 0 hod0).2
    obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp hrbS
    have hqF := (hInv.sess mId).p0ReqSub sp hq0
    have hidA := (mulSpec_bounds ((hInv.sess mId).reqInB 0 sp hqF).2).1
    have hsh := (hInv.sess mId).shares_eq_none_of_beaverD_none hbd
    cases ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA with
    | none =>
      refine bh_outer_noop hInv .ack rfl ?_ (fun ω => ?_)
      · simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, simEval_queryCommit,
          backdoor_queryCommit_beq_isSome, ha, Option.isSome_none, Bool.false_eq_true, simEval_pure]
      · simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte, hg, hqF,
          hrb, Option.map_some, ha, realOuterEval_pure]
    | some a =>
      let L := bhLensRBit (c := cap κ) (κ := κ) ⟨mId, hm⟩
      refine bhStepOk_unifBool (r := .ack) L (fun _ => a) (fun _ _ => rfl)
        (fun d => bhOpenDState (cap κ) κ mId sp.idA sS d) ?_ (fun ω => ?_)
        (fun d ω z => by
          rw [bh_eff_openD_eq hm hbd hsh hq0 ha d (L.set ω z),
            bh_eff_openD_eq hm hbd hsh hq0 ha d ω]
          dsimp only [L]
          rw [(bhLensRBit ⟨mId, hm⟩).set_set])
        (bh_openD_inv h0 hInv hm hq0 hq1 hidA hrbS hbd hsh ha hrvAll)
      · rw [closeEval_sim_outer _ _ _ _ _ _ rfl]
        simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, simEval_queryCommit,
          backdoor_queryCommit_beq_isSome, ha, Option.isSome_some, simEval_sample_bind]
        exact congrArg (PMF.bind unifBool.eval) (funext fun d => simEval_pure _ _ _)
      · rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte, hg, hqF,
          hrb, Option.map_some, ha]
        rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
        have hRbit := bh_bits_slotR (hF := sF.hcomAnd) (bhEff sS sF ω) h0
          (((hInv.sess mId).rBitSlot hm).trans hrbS)
        have hAbit : ((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
            ((bhEff sS sF ω).aux (cap κ) κ)).hcom.bank 0).bits sp.idA = some a := by
          rw [splitHCom_bits_user_honest h0 hidA, ha]
        have hRval : (bhEff sS sF ω).r mId = L.get ω := by
          simp [bhEff, bhEffR, hm, hbd, L, bhLensRBit, StateLens.comp, StateLens.funUpdate]
        dsimp only
        rw [stepInput_openLin_eq_setOpened (val := L.get ω ^^ a)
            (by simp [allCommitted_eq_true_iff, linD, hRbit, hAbit])
            (by simp [xorBits_linD, hRbit, hAbit, hRval]),
          splitHCom_setOpened_aux _ _ _ (linD_not_user ..), hRval, Bool.xor_comm a (L.get ω)]
        have heff : bhEff (bhOpenDState (cap κ) κ mId sp.idA sS (L.get ω ^^ a)) sF ω =
            bhEff sS sF ω := by
          rw [bh_eff_openD_eq hm hbd hsh hq0 ha (L.get ω ^^ a) ω,
            show (a ^^ (L.get ω ^^ a)) = L.get ω by cases a <;> cases L.get ω <;> rfl]
          exact congrArg (bhEff sS sF) (L.set_get ω)
        rw [heff]
        dsimp only [bhOpenDState]
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
        h0, h1, ↓reduceIte, hg, Bool.false_eq_true])

/-! ### 7. `commitU` -/

private theorem bh_linCheckU_spec {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF mId)
    (hm : mId < c) {sp : MulSpec} (hidU : sp.idU < c) {d e uI : Bool}
    (hrb : (sS.hyb.p0.rBit mId).isSome = true)
    (hodAll : ∀ j < mulCheckReps κ, (sS.hyb.p0.otData mId j).isSome = true)
    (ef : MulEff)
    (hu : uI = ((xorRange (fun j => ef.mU mId j 0) (mulCheckReps κ) ^^ (e && ef.r mId)) ^^
      (d && e))) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 0 sp.idU uI)
      (ef.aux c κ)).hcom.bank 0
    b.allCommitted (linCheckU c κ mId sp.idU e) = true ∧
      xorBits b.bits (linCheckU c κ mId sp.idU e) = (d && e) := by
  have hR := bh_bits_slotR (hF := sF.hcomAnd.setBit 0 sp.idU uI) ef h0 ((hs.rBitSlot hm).trans hrb)
  have hU0 : ∀ j < mulCheckReps κ,
      ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 0 sp.idU uI)
        (ef.aux c κ)).hcom.bank 0).bits (slotMaskU c κ mId j 0) = some (ef.mU mId j 0) :=
    fun j hj => bh_bits_slotMaskU ef h0 hj (Nat.succ_pos _)
      ((hs.otDataSlotU hm j hj 0 (Nat.succ_pos _)).trans (hodAll j hj))
  have hIdU : ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 0 sp.idU uI)
      (ef.aux c κ)).hcom.bank 0).bits sp.idU = some uI := by
    rw [splitHCom_bits_user_honest h0 hidU]
    simp [HComAndState.setBit]
  refine ⟨?_, ?_⟩
  · rw [allCommitted_eq_true_iff]
    intro x hx
    simp only [linCheckU, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hx
    rcases hx with (⟨j, hj, rfl⟩ | hx) | rfl
    · simp [hU0 j hj]
    · cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
        List.mem_singleton] at hx
      subst hx
      simp [hR]
    · simp [hIdU]
  · rw [xorBits_linCheckU, hR, hIdU]
    have hx : xorRange (fun j => (((splitHCom c (c + c * mulSlotStride κ) C sS.hcom
          (sF.hcomAnd.setBit 0 sp.idU uI) (ef.aux c κ)).hcom.bank 0).bits
            (slotMaskU c κ mId j 0)).getD false) (mulCheckReps κ) =
        xorRange (fun j => ef.mU mId j 0) (mulCheckReps κ) :=
      xorRange_congr fun j hj => by simp [hU0 j hj]
    rw [hx, Option.getD_some, Option.getD_some, hu]
    cases xorRange (fun j => ef.mU mId j 0) (mulCheckReps κ) <;>
      cases (e && ef.r mId) <;> cases (d && e) <;> rfl

private theorem bh_u_eq_of_shares {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    {d e uI vI : Bool} (hm : mId < c) (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    ((xorRange (fun j => (bhEff sS sF ω).mU mId j 0) (mulCheckReps κ) ^^
      (e && (bhEff sS sF ω).r mId)) ^^ (d && e)) = uI := by
  have hx : xorRange (fun j => (bhEff sS sF ω).mU mId j 0) (mulCheckReps κ) =
      xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) :=
    xorRange_congr fun j hj => bhEff_mU_zero sS sF ω
  rw [hx, bh_xor_u0_of_shares hm hsh hd he ω]
  dsimp only [bhEff]
  cases uI <;> cases (d && e) <;> cases (e && bhEffR sS sF ω mId) <;> rfl

theorem bh_step_commitU {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.commitU mId)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.beaverU mId).isNone &&
      !sS.hyb.p0.aborted mId) = true
  · have hm : mId < cap κ :=
      (by simpa [Bool.and_eq_true] using hg : (mId < cap κ ∧ _) ∧ _).1.1
    cases hbd : sS.hyb.p0.beaverD mId with
    | none =>
      refine bh_outer_pure_noop hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hbd]
            cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.rBit mId <;> rfl)
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
            Option.isNone_map, hg, hbd]
          cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.rBit mId <;> rfl)
    | some d =>
      obtain ⟨hrbS, hrvAll, sp, hq0, hq1, haS⟩ := (hInv.sess mId).beaverDImp d hbd
      obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp hrbS
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp haS
      have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
      have ⟨_, hidB, hidU, _⟩ := mulSpec_bounds ((hInv.sess mId).reqInB 0 sp hqF0).2
      have hodAll : ∀ j < mulCheckReps κ, (sS.hyb.p0.otData mId j).isSome = true :=
        fun j hj => ((hInv.sess mId).recvVImp j (hrvAll j hj)).2.1
      have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
      cases hu : (sF.hcomAnd.hcom.bank 0).bits sp.idU with
      | some _ =>
        refine bh_outer_noop hInv .ack rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd, simEval_queryCommit,
                bne, backdoor_queryCommit_beq_isSome, hu, Option.isSome_some, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, simEval_pure])
          (fun _ => by
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF0, hrb, Option.map_some, hbd, hu, Option.isNone_some,
              Bool.false_eq_true, realOuterEval_pure])
      | none =>
        rcases queryOpen_cases sS.hcom 0 (linE (cap κ) κ mId sp.idB) with hoe | hoe | ⟨e, hoe⟩
        · refine bh_outer_noop hInv .ack rfl
            (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd,
                  simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hu,
                  Option.isSome_none, Bool.not_false, ↓reduceIte, hoe, simEval_pure])
            (fun _ => by
              simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
                Option.isNone_map, hg, hqF0, hrb, Option.map_some, hbd, hu, Option.isNone_none]
              rw [realOuterEval_queryOpen_aux h0 hInv.hcom (linE_not_user ..), hoe,
                realOuterEval_pure])
        · refine bh_p0_abort (mId := mId) h0 h1 hInv sS.hyb.p0.sessOk (fun _ _ h => h) rfl
            (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd,
                  simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hu,
                  Option.isSome_none, Bool.not_false, ↓reduceIte, hoe]
                exact simEval_abortMul hmF 0 _)
            (fun _ => by
              simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
                Option.isNone_map, hg, hqF0, hrb, Option.map_some, hbd, hu, Option.isNone_none]
              rw [realOuterEval_queryOpen_aux h0 hInv.hcom (linE_not_user ..), hoe,
                realOuterEval_pure])
        · have hbe : sS.hyb.p1.beaverE mId = some e :=
            hInv.openTag.openE mId sp.idB e hm hidB (queryOpen_eq_openedLin_imp hoe)
          obtain ⟨_, sp', _, hq1', hbS⟩ := (hInv.sess mId).beaverEImp e hbe
          cases Option.some.inj (hq1'.symm.trans hq1)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbS
          let ids := linCheckU (cap κ) κ mId sp.idU e
          let g (u : Bool) (ef : MulEff) := PMF.pure
            ((Sum.inr (Sum.inl MulNetR.ack) : RoutedNetR HComMulOutput HComMulCompNetR),
              (HComMulHybridState.mk { mkP0 κ sS.hyb.p0 sF ef with
                bits := Function.update (sF.hcomAnd.hcom.bank 0).bits sp.idU (some u)
                beaverU := Function.update (mkP0 κ sS.hyb.p0 sF ef).beaverU mId (some u) }
                (mkP1 κ sS.hyb.p1 sF ef), (((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C
                  sS.hcom sF.hcomAnd (ef.aux (cap κ) κ)).stepInput 0 (.commit sp.idU u)).2.stepInput
                  0 (.openLin ids)).2, splitOT κ C sS.ot ef))
          refine bhStepOk_commitOut (sS' := bhCommitOutS sS mId 0 ids (d && e))
            0 h0 h1 hInv hq0 hq1 ha hb hbd hbe (by simpa using hu) rfl
            (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd,
                  simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hu,
                  Option.isSome_none, Bool.not_false, ↓reduceIte, hoe, h1, bhCommitOutS,
                  Fin.reduceEq, ids])
            g (fun ω => ?_) (fun sF1 uI vI hInv1 hhcom hsh1 _ hmk => ?_)
          · have hpx : p0XorU (mkP0 κ sS.hyb.p0 sF (bhEff sS sF ω)) mId (mulCheckReps κ) =
                xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) := xorRange_congr fun j hj => by
              obtain ⟨od, hodE⟩ := Option.isSome_iff_exists.mp (hodAll j hj)
              simp only [mkP0, hodE, Option.map_some, Option.getD_some]
              exact (MulEff.uList_getD _ κ mId j (Nat.succ_pos _)).trans (bhEff_mU_zero sS sF ω)
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF0, hrb, Option.map_some, hbd, hu, Option.isNone_none]
            rw [realOuterEval_queryOpen_aux h0 hInv.hcom (linE_not_user ..), hoe,
              realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _),
              realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
            dsimp only [mkP0] at hpx ⊢
            simp only [hpx]
            rfl
          · have hTag : BHOpenTag (cap κ) κ sS → BHOpenTag (cap κ) κ
                (bhCommitOutS sS mId 0 ids (d && e)) := fun ht =>
              ht.of_setOpened 0 ids (d && e) rfl
                (fun _ _ _ _ _ heq => False.elim (linD_ne_linCheckU _ _ _ _ _ _ _ heq))
                (fun _ _ h => h) (fun _ _ _ _ h1 _ => absurd h1 (by decide)) (fun _ _ h => h)
                (fun m idU' e' _ _ _ heq => by
                  have hme : m = mId := (slotMaskU_inj (t₁ := 0) (t₂ := 0) (Nat.succ_pos κ)
                    (Nat.succ_pos _) (Nat.succ_pos κ) (Nat.succ_pos _)
                    (by simpa [ids, linCheckU_head] using congrArg List.head? heq)).1
                  subst hme
                  simp [bhCommitOutS])
                (fun m h => by by_cases hme : m = mId <;> simp [bhCommitOutS, hme, h])
                (fun _ _ _ _ _ h1 _ => absurd h1 (by decide)) (fun _ h => h)
            have hspec : ∀ ω : BHCoinSpace (cap κ) κ,
                let b := (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom
                  (sF1.hcomAnd.setBit 0 sp.idU uI)
                  ((bhEff sS sF1 ω).aux (cap κ) κ)).hcom.bank 0
                b.allCommitted ids = true ∧ xorBits b.bits ids = (d && e) := fun ω =>
              bh_linCheckU_spec h0 (hInv1.sess mId) hm hidU hrbS hodAll (bhEff sS sF1 ω)
                (bh_u_eq_of_shares hm hsh1 hbd hbe ω).symm
            have ⟨heff, hInv'⟩ := bh_commitOut_inv 0 h0 hInv1 hidU hq0 hsh1 (hhcom ▸ hu)
              hspec hTag
            refine ⟨fun ω => ?_, hInv'⟩
            dsimp only [g]
            rw [← hhcom, ← (hmk (bhEff sS sF1 ω)).1, ← (hmk (bhEff sS sF1 ω)).2, heff ω]
            simpa only [↓reduceIte] using
              congrArg (fun t => PMF.pure (Sum.inr (Sum.inl MulNetR.ack), t))
                (bh_commitOut_real_eq h0 h1 0 h0 hidU (hhcom ▸ hu) (linCheckU_not_user ..) hsh1
                  (bhEff sS sF1 ω) (hspec ω))
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
        Option.isNone_map, hg, Bool.false_eq_true])

/-! ### 8. `finish0` and 9. `abortParty _ 0` -/

theorem bh_step_finish0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.finish0 mId)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.outShare mId).isNone &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hosN⟩, hab⟩ : (mId < cap κ ∧ (sS.hyb.p0.outShare mId).isNone = true) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
    have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
    cases hbu : sS.hyb.p0.beaverU mId with
    | none =>
      refine bh_outer_pure_noop hInv .ack rfl
        (by dsimp only [hComMulSimNetP0]
            simp only [h0, ↓reduceIte, hg, hbu]
            cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.beaverD mId <;> rfl)
        (fun _ => by
          dsimp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0]
          simp only [h0, h1, ↓reduceIte, Option.isNone_map, hg, hbu, Option.map_none]
          cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.beaverD mId <;> rfl)
    | some uSim =>
      obtain ⟨sp, uI, vI, hq0, hsh, hbitU, hocU⟩ := (hInv.sess mId).beaverUImp (by simp [hbu])
      obtain ⟨sp', _, _, d, _, hq0', hq1, _, _, hbd, _, _⟩ := (hInv.sess mId).sharesImp uI vI hsh
      cases Option.some.inj (hq0'.symm.trans hq0)
      have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
      have hidV := (mulSpec_bounds ((hInv.sess mId).reqInB 0 sp hqF0).2).2.2.2
      have hdel0 : (sF.mulSlots mId).delivered 0 = false := by
        rw [← (hInv.sess mId).out0.1, Option.isNone_iff_eq_none.mp hosN]
        rfl
      have habF : (sF.mulSlots mId).aborted 0 = false :=
        ((hInv.sess mId).ab0 hm hosN).symm.trans hab
      match hov : (sS.hcom.stepInput 0 (.queryOpen (linCheckV (cap κ) κ mId sp.idV d))).1 with
      | some (.openedLin _ false) =>
        have hbvS := hInv.openTag.openCheckV mId sp.idV d false hm hidV
          (queryOpen_eq_openedLin_imp hov)
        obtain ⟨sp2, u2, v2, hq1', hsh2, hbitV, hocV⟩ := (hInv.sess mId).beaverVImp hbvS
        cases Option.some.inj (hq1'.symm.trans hq1)
        rcases Prod.mk.inj (Option.some.inj (hsh2.symm.trans hsh)) with ⟨rfl, rfl⟩
        refine bhStepOk_finish 0 mId hInv hsh uSim rfl ?_ fun ω => ?_
        · simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hbd, hbu, hov]
          rw [simEval_qIdealBack_bind, stepBackdoor_deliverMul_eq hmF habF hdel0 hqF0 hsh
            (Or.inr hocU) (Or.inr hocV) hbitU hbitV, ProbComp.eval_pure, PMF.pure_bind,
            simEval_pure]
          rfl
        · simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
            Option.isNone_map, hg, hqF0, hbd, hbu, hsh, Option.map_some, Option.getD_some]
          rw [realOuterEval_queryOpen_aux h0 hInv.hcom (linCheckV_not_user ..), hov,
            realOuterEval_pure]
          have ⟨_, hhcom, _, _, _, _⟩ := deliverF_fields sF mId 0
          have hP := bh_mkP_deliverF (κ := κ) (sS := sS) 0 hsh uSim (bhEff sS sF ω)
          simp only [mkP0, ↓reduceIte] at hP
          exact congrArg (fun p => PMF.pure (Sum.inr (Sum.inl MulNetR.ack), p))
            (Prod.ext hP (by simp [bhDeliverS, hhcom]))
      | some (.openedLin _ true) | some .aborted =>
        refine bh_p0_abort (mId := mId) h0 h1 hInv sS.hyb.p0.sessOk (fun _ _ h => h) rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hbd, hbu, hov]
              exact simEval_abortMul hmF 0 _)
          (fun _ => by
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF0, hbd, hbu, Option.map_some]
            rw [realOuterEval_queryOpen_aux h0 hInv.hcom (linCheckV_not_user ..), hov,
              realOuterEval_pure])
      | some (.committed _) | some (.andVerified _ _ _ _) | none =>
        refine bh_outer_noop hInv .ack rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hbd, hbu, hov, simEval_pure])
          (fun _ => by
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
              Option.isNone_map, hg, hqF0, hbd, hbu, Option.map_some]
            rw [realOuterEval_queryOpen_aux h0 hInv.hcom (linCheckV_not_user ..), hov,
              realOuterEval_pure])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
        h0, h1, ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

theorem bh_step_abort0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.abortParty mId 0)))) sS sF := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.outShare mId).isNone) = true
  · have hm : mId < cap κ := by
      simpa [Bool.and_eq_true] using (Bool.and_eq_true _ _).mp hg |>.1
    refine bh_p0_abort (mId := mId) h0 h1 hInv sS.hyb.p0.sessOk (fun _ _ h => h) rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg]
          exact simEval_abortMul (hInv.capF_eq.symm ▸ hm) 0 _)
      (fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, h1, ↓reduceIte,
          Option.isNone_map, hg, realOuterEval_pure])
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
        h0, h1, ↓reduceIte, Option.isNone_map, hg, Bool.false_eq_true])

end Cslib.Crypto.Protocols.UC
