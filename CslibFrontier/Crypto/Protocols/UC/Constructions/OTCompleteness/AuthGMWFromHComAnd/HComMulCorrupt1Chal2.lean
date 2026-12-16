/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Mid
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Probability.StatisticalDistance.BindBad

/-!
# Corrupt-Party-`1` `sendChal2` Soundness Step (`hComMulProtocol`)

Proves `c1_step_sendChal2` for `0 ∉ C ∧ 1 ∈ C`, handling the three mutually exclusive `2⁻ᴷ` bad
events on `(es, ys, as)`:
1. OT not yet delivered: unique bad `as` given `(es, ys)`.
2. OT delivered with `c' ≠ c_com`: unique bad `ys` given `es`.
3. OT delivered with `c' = c_com` and `vs[0] ≠ v_com[0]`: unique bad `es`.

## Main results

* `Cslib.Crypto.Protocols.UC.c1_step_sendChal2`: `C1Step` for `sendChal2` consuming at most one
  `2⁻ᴷ` unit of `c1Budget`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

private theorem c1_bad_y_unique {vt v0 vt' v0' c' cCom e y : Bool} (hc : c' ≠ cCom)
    (heq : ((vt ^^ (e && v0)) ^^ (y && c')) = ((vt' ^^ (e && v0')) ^^ (y && cCom))) :
    y = ((vt ^^ vt') ^^ (e && (v0 ^^ v0'))) := by
  revert vt v0 vt' v0' c' cCom e y
  decide

private theorem c1_bad_e_unique {vt v0 vt' v0' c e y : Bool} (hv : v0 ≠ v0')
    (heq : ((vt ^^ (e && v0)) ^^ (y && c)) = ((vt' ^^ (e && v0')) ^^ (y && c))) :
    e = (vt ^^ vt') := by
  revert vt v0 vt' v0' c e y
  decide

private def c1Chal2NextState (c κ mId j : ℕ) (sS : HComMulSimState)
    (es ys as : List Bool) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      chal2 := Function.update sS.hyb.p0.chal2 mId
        (Function.update (sS.hyb.p0.chal2 mId) j (some es)) } }
    hcom := setOpenedPairLoop (linY2 c κ mId j) (linA2 c κ mId j) es ys as (mulCheckReps κ) sS.hcom
    chal2Data := Function.update sS.chal2Data mId
      (Function.update (sS.chal2Data mId) j (some (es, ys, as))) }

private theorem c1_sendChal2_real_eq {cap : ℕ → ℕ} {κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (habF : sS.hyb.p0.aborted mId = false)
    (hc2N : sS.hyb.p0.chal2 mId j = none) (hodS : (sS.hyb.p0.otData mId j).isSome = true)
    (hoc : (sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 =
      some (.committed (slotChoiceC (cap κ) κ mId j)))
    (hov : pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom = true)
    (ω : C1CoinSpace (cap κ) κ) :
    let K := mulCheckReps κ
    let ysOf := fun es : List Bool => List.ofFn fun t : Fin K =>
      c1EffMR (cap κ) κ sS sF ω mId j (K + t.val) ^^
        (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
    let asOf := fun es : List Bool => List.ofFn fun t : Fin K =>
      c1EffMU (cap κ) κ sS sF ω mId j (K + t.val + 1) ^^
        (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j)
    Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.sendChal2 mId j))))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
      (uniformList K).bind fun es =>
        let s' := c1Chal2NextState (cap κ) κ mId j sS es (ysOf es) (asOf es)
        PMF.pure (.inr (.inl (.challenge (some es))),
          mkRealState (cap κ) κ C s' sF (c1Eff (cap κ) κ s' sF ω)) := by
  dsimp only
  have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
  obtain ⟨_, hrbS, hmRS, hmUS⟩ := hs.otDataImp j hodS
  obtain ⟨_, _, hRS⟩ := hs.rBitImp hrbS
  erw [closeEval_real_outer]
  simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
    hm, hj, habF, decide_true, Bool.not_false, Bool.and_self, hc2N, Option.isSome_map, hodS]
  rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _)]
  simp only [(hcomAnd_stepInput_snd_query 0 _).1,
    splitHCom_queryCommit_aux hInv.hcom _ 0 (c_le_slotChoiceC _ _ _ _), hoc]
  rw [realOuterEval_bind_of_pure (runFrom_eager_pollCommits h0 _ _ _)]
  simp only [splitHCom_pollCommits_aux _ 0 _ _ (fun t _ => c_le_slotRecvV _ _ _ _ t),
    hov, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [realOuterEval_sample_bind, eval_uniformBits]
  congr 1
  funext es
  rw [realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _), realOuterEval_pure]
  dsimp only [c1Chal2NextState]
  let ys : List Bool := List.ofFn fun t : Fin (mulCheckReps κ) =>
    c1EffMR (cap κ) κ sS sF ω mId j (mulCheckReps κ + t.val) ^^
      (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
  let as : List Bool := List.ofFn fun t : Fin (mulCheckReps κ) =>
    c1EffMU (cap κ) κ sS sF ω mId j (mulCheckReps κ + t.val + 1) ^^
      (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j)
  have hmatch := c1_eff_chal_match (sS := sS)
    (sS' := c1Chal2NextState (cap κ) κ mId j sS es ys as)
    true hm hj sF es ys as ω rfl rfl rfl rfl rfl
    (fun t ht => by simp only [ys, List.getD_ofFn_of_lt _ ht false, ↓reduceIte])
    (fun t ht => by simp only [as, List.getD_ofFn_of_lt _ ht false, ↓reduceIte])
  dsimp only [c1Chal2NextState, ys, as] at hmatch
  rw [c1_openCheckPair_splitHCom h0 hj sF.hcomAnd (c1Eff (cap κ) κ sS sF ω)
    (mulCheckReps κ + ·) (fun t ht => by omega) (linY2 (cap κ) κ mId j) (linA2 (cap κ) κ mId j)
    es ys as hRS hmRS hmUS
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => by rw [xorBits_linY2]) (fun _ _ _ => by rw [xorBits_linA2])
    (fun t _ => linY2_not_user _ _ _ _ t _) (fun t _ => linA2_not_user _ _ _ _ t _)
    (fun t ht => List.getD_ofFn_of_lt _ ht false)
    (fun t ht => List.getD_ofFn_of_lt _ ht false), hmatch]

private theorem c1_sendChal2_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (hodS : (sS.hyb.p0.otData mId j).isSome = true)
    (hbC : ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId j)).isSome = true)
    (hbV : ∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ mId j t)).isSome = true)
    (es ys as : List Bool)
    (hcons : ∀ c' vs, c1OTDeliv sS mId j = some (c', vs) →
      c1ChalConsist (mulCheckReps κ) (mulCheckReps κ) c' vs es ys as)
    (hgood : c1Chal2Good c κ mId j sS es ys as) :
    C1Inv c κ C (c1Chal2NextState c κ mId j sS es ys as, sF) := by
  have hs : C1SessInv c κ sS sF mId := hInv.sess mId
  exact c1_inv_setOpenedPairLoop h0 hInv (linY2 c κ mId j) (linA2 c κ mId j)
    es ys as (mulCheckReps κ) rfl rfl rfl rfl rfl
    (fun _ hmm =>
      { chal2 := Function.update_of_ne hmm _ _, cd2 := Function.update_of_ne hmm _ _ })
    (fun hb1 hfr => { hfr with
      chal2Eq := fun k => by
        simp only [c1Chal2NextState, Function.update_self]
        by_cases hkj : k = j
        · simp [hkj]
        · simpa [Function.update_of_ne hkj] using hs.chal2Eq k
      chal2Imp := fun k e' y' a' hc => by
        simp only [c1Chal2NextState, Function.update_self] at hc
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          refine ⟨hodS, hb1 ▸ hbC, fun t ht => hb1 ▸ hbV t ht, hcons, ?_⟩
          dsimp only [c1Chal2Good, c1BitC, c1BitV]
          rw [hb1]
          exact hgood
        · rw [Function.update_of_ne hkj] at hc
          exact hfr.chal2Imp k e' y' a' hc
      sessOkImp := fun k hk => by
        obtain ⟨hcd, hrest⟩ := hfr.sessOkImp k hk
        exact ⟨by
            simp only [c1Chal2NextState, Function.update_self]
            by_cases hkj : k = j <;> simp [hkj, hcd],
          hrest⟩ })

private theorem c1_sendChal2_deliv_bound {c κ mId j : ℕ} {sS : HComMulSimState}
    {c' : Bool} {vs : List Bool} {δ ε : ℝ≥0∞}
    (hdelS : c1OTDeliv sS mId j = some (c', vs))
    (hbudDrop : (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + δ ≤ ε)
    {f g : List Bool → List Bool → PMF Bool}
    (hstep : ∀ es ys, c1Chal2Good c κ mId j sS es ys
        (List.ofFn fun t : Fin (mulCheckReps κ) =>
          ((vs.getD (mulCheckReps κ + t.val + 1) false ^^
              (es.getD t.val false && vs.getD 0 false)) ^^
            (ys.getD t.val false && c'))) →
      CloseTo (f es ys) (g es ys) δ) :
    CloseTo ((uniformList (mulCheckReps κ)).bind fun es =>
        (uniformList (mulCheckReps κ)).bind fun ys => f es ys)
      ((uniformList (mulCheckReps κ)).bind fun es =>
        (uniformList (mulCheckReps κ)).bind fun ys => g es ys) ε := by
  let K := mulCheckReps κ
  let cCom := c1BitC c κ sS.hcom mId j
  let vCom := fun t => c1BitV c κ sS.hcom mId j t
  by_cases hcEq : c' = cCom
  · by_cases hvEq : vs.getD 0 false = vCom 0
    · -- Case 4: honest commitment, 0 additional error
      refine CloseTo.bind_right _ fun es _ => CloseTo.bind_right _ fun ys _ => ?_
      exact (hstep es ys (Or.inr ⟨c', vs, hdelS, hcEq, hvEq⟩)).mono
        (le_trans le_add_self hbudDrop)
    · -- Case 3: c' = cCom, vs[0] ≠ vCom 0 — unique bad `es`
      let badE : List Bool := List.ofFn fun t : Fin K =>
        vs.getD (K + t.val + 1) false ^^ vCom (K + t.val + 1)
      refine closeTo_bind_uniformList_singleton badE hbudDrop fun es hes hne =>
        CloseTo.bind_right _ fun ys _ => hstep es ys (Or.inl ?_)
      by_contra hall
      push Not at hall
      apply hne
      rw [← List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList hes)]
      dsimp only [badE]
      congr 1
      funext t
      have ht := hall t.val t.isLt
      simp only [List.getD_ofFn_of_lt _ t.isLt false, hcEq] at ht
      exact c1_bad_e_unique hvEq ht
  · -- Case 2: c' ≠ cCom — unique bad `ys` given `es`
    refine CloseTo.bind_right _ fun es _ => ?_
    let badY : List Bool := List.ofFn fun t : Fin K =>
      (vs.getD (K + t.val + 1) false ^^ vCom (K + t.val + 1)) ^^
        (es.getD t.val false && (vs.getD 0 false ^^ vCom 0))
    refine closeTo_bind_uniformList_singleton badY hbudDrop fun ys hys hne =>
      hstep es ys (Or.inl ?_)
    by_contra hall
    push Not at hall
    apply hne
    rw [← List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList hys)]
    dsimp only [badY]
    congr 1
    funext t
    have ht := hall t.val t.isLt
    simp only [List.getD_ofFn_of_lt _ t.isLt false] at ht
    exact c1_bad_y_unique hcEq ht

private theorem c1_sendChal2_budget_eq (c κ mId j : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (es ys as : List Bool) :
    c1Budget c κ (c1Chal2NextState c κ mId j sS es ys as, sF) =
      c1Budget c κ (c1Chal2NextState c κ mId j sS [] [] [], sF) := by
  dsimp only [c1Budget, c1BudgetCount, c1Chal2NextState]
  congr 2
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hmm : m.val = mId
  · simp only [hmm, Function.update_self]
    by_cases hkj : k.val = j <;> simp [hkj]
  · simp [Function.update_of_ne hmm]

private theorem c1_sendChal2_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ) (sp : MulSpec)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (habF : sS.hyb.p0.aborted mId = false)
    (hc2N : sS.hyb.p0.chal2 mId j = none) (hodS : (sS.hyb.p0.otData mId j).isSome = true)
    (hreqS : sS.hyb.p0.req mId = some sp)
    (hoc : (sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 =
      some (.committed (slotChoiceC (cap κ) κ mId j)))
    (hov : pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom = true) :
    C1Step cap κ C (.inr (.inr (.outer (.sendChal2 mId j)))) (sS, sF) := by
  let K := mulCheckReps κ
  have hcd2N : sS.chal2Data mId j = none := by
    have h := (hInv.sess mId).chal2Eq j
    dsimp only at h
    rw [hc2N] at h
    cases hd : sS.chal2Data mId j with | none => rfl | some _ => simp [hd] at h
  have hbC : ((sS.hcom.hcom.bank 1).bits (slotChoiceC (cap κ) κ mId j)).isSome = true :=
    hInv.hcom.comDelivS 1 _ (queryCommit_eq_committed_imp hoc)
  have hbV : ∀ t < mulOTLen κ,
      ((sS.hcom.hcom.bank 1).bits (slotRecvV (cap κ) κ mId j t)).isSome = true := fun t ht =>
    hInv.hcom.comDelivS 1 _ (queryCommit_eq_committed_imp
      ((pollCommitsPure_eq_true_iff _ _ _ _).mp hov t ht))
  let mkS := c1Chal2NextState (cap κ) κ mId j sS
  let LR2 := c1LensR2 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  let ysOf : List Bool → C1CoinSpace (cap κ) κ → List Bool := fun es ω =>
    List.ofFn fun t : Fin K =>
      c1EffMR (cap κ) κ sS sF ω mId j (K + t.val) ^^
        (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
  let asOf : List Bool → C1CoinSpace (cap κ) κ → List Bool := fun es ω =>
    List.ofFn fun t : Fin K =>
      c1EffMU (cap κ) κ sS sF ω mId j (K + t.val + 1) ^^
        (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j)
  have hindep : ∀ es ys as ω x,
      c1Eff (cap κ) κ (mkS es ys as) sF (LR2.set ω x) = c1Eff (cap κ) κ (mkS es ys as) sF ω ∧
      c1Eff (cap κ) κ (mkS es ys as) sF
        ((c1LensU2 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
        c1Eff (cap κ) κ (mkS es ys as) sF ω := fun es ys as ω x =>
    c1_eff_set_chal_eq true hm hj (mkS es ys as) sF (by simp [mkS, c1Chal2NextState]) ω x
  let δ := c1Budget (cap κ) κ (mkS [] [] [], sF)
  have hbudDrop : (2 : ℝ≥0∞)⁻¹ ^ K + δ ≤ c1Budget (cap κ) κ (sS, sF) :=
    (c1Budget_chal2_drop (s' := (mkS [] [] [], sF)) hm hj [] hc2N rfl).le
  have hysForm : ∀ es ω, ysOf es ω = List.ofFn fun t : Fin K =>
      LR2.get ω t ^^ (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId) := fun es ω =>
    congrArg List.ofFn (funext fun t => by
      simp [c1EffMR, hm, hj, show ¬ K + t.val < K by omega, hcd2N, LR2, K])
  intro k₁ k₂ hIH
  have hrealK : ∀ ω, (Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.sendChal2 mId j))))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)))).bind k₁ =
      (uniformList K).bind fun es => k₁ (Sum.inr (Sum.inl (MulNetR.challenge (some es))),
        mkRealState (cap κ) κ C (mkS es (ysOf es ω) (asOf es ω)) sF
          (c1Eff (cap κ) κ (mkS es (ysOf es ω) (asOf es ω)) sF ω)) := fun ω => by
    erw [c1_sendChal2_real_eq h0 h1 hInv hm hj habF hc2N hodS hoc hov ω,
      PMF.bind_bind (uniformList K)]
    congr 1
    funext es
    erw [PMF.pure_bind]
  cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered
  · -- Case 1: OT not yet delivered — unique bad `as` given `(es, ys)`
    have hdelN : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreqS, hdel]
    have hsim : Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.outer (.sendChal2 mId j))))).run (sS, sF)) =
        (uniformList K).bind fun es => (uniformList K).bind fun ys =>
          (uniformList K).bind fun as =>
            PMF.pure (.inr (.inl (.challenge (some es))), (mkS es ys as, sF)) := by
      erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP0, h0, hm, hj, habF, decide_true, Bool.not_false, Bool.and_self,
        ↓reduceIte, hc2N, hodS, hreqS, hoc, hov, beq_self_eq_true, sampleOrDeriveA, hdel,
        Bool.and_false, Bool.false_eq_true]
      rw [simEval_sample_bind simOutTag, eval_uniformBits]
      congr 1
      funext es
      rw [simEval_sample_bind simOutTag, eval_uniformBits]
      congr 1
      funext ys
      rw [simEval_sample_bind simOutTag, eval_uniformBits]
      congr 1
      funext as
      exact simEval_pure simOutTag _ _
    have hasForm : ∀ es ω, asOf es ω = List.ofFn fun t : Fin K =>
        (c1LensU2 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j) := fun es ω =>
      congrArg List.ofFn (funext fun t => by
        simp [c1EffMU, hm, hj, show ¬ K + t.val < K by omega, hcd2N, hdelN, K])
    have hL : (c1Kernel (cap κ) κ C (sS, sF)).bind (fun t =>
          (Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer (.sendChal2 mId j))))).run t)).bind k₁) =
        (uniformList K).bind fun es => (uniformList K).bind fun ys =>
          (uniformList K).bind fun as =>
            (c1Kernel (cap κ) κ C (mkS es ys as, sF)).bind fun t =>
              k₁ (.inr (.inl (.challenge (some es))), t) := by
      dsimp only [c1Kernel, mkKernel]
      erw [PMF.bind_map]
      simp only [Function.comp_def, hrealK, hysForm, hasForm]
      erw [PMF.bind_comm]
      congr 1
      funext es
      erw [c1_chal_expose_undeliv true hm hj sS sF es hdelN
        (fun ys as ω => k₁ (Sum.inr (Sum.inl (MulNetR.challenge (some es))),
          mkRealState (cap κ) κ C (mkS es ys as) sF (c1Eff (cap κ) κ (mkS es ys as) sF ω)))
        (fun ys as ω x => by
          simp only [↓reduceIte]
          rw [(hindep es ys as ω x).1])
        (fun ys as ω x => by
          simp only [↓reduceIte]
          rw [(hindep es ys as ω x).2])]
      congr 1
      funext ys
      congr 1
      funext as
      erw [PMF.bind_map]
      rfl
    erw [hL, hsim, PMF.bind_bind (uniformList K)]
    refine CloseTo.bind_right _ fun es _ => ?_
    erw [PMF.bind_bind (uniformList K)]
    refine CloseTo.bind_right _ fun ys _ => ?_
    erw [PMF.bind_bind (uniformList K)]
    let badA : List Bool := List.ofFn fun t : Fin K =>
      ((c1BitV (cap κ) κ sS.hcom mId j (K + t.val + 1) ^^
          (es.getD t.val false && c1BitV (cap κ) κ sS.hcom mId j 0)) ^^
        (ys.getD t.val false && c1BitC (cap κ) κ sS.hcom mId j))
    refine closeTo_bind_uniformList_singleton badA hbudDrop fun as has hne => ?_
    erw [PMF.pure_bind]
    have hgood : c1Chal2Good (cap κ) κ mId j sS es ys as := by
      left
      by_contra hall
      push Not at hall
      apply hne
      rw [← List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList has)]
      exact congrArg List.ofFn (funext fun t => hall t.val t.isLt)
    exact (hIH _ _ (c1_sendChal2_inv h0 hInv hodS hbC hbV es ys as
      (fun _ _ hd => by
        rw [hdelN] at hd
        cases hd) hgood)).mono
      (c1_sendChal2_budget_eq _ _ _ _ _ _ es ys as).le
  · -- Cases 2, 3, 4: OT already delivered with `(c', vs)`
    obtain ⟨habOT, hrcS, msgs, hmsgs, _, _⟩ := hInv.ot.delivImp ⟨sp, mId, j⟩ hdel
    dsimp only at habOT hrcS hmsgs
    rcases Option.isSome_iff_exists.mp hrcS with ⟨c', hrc⟩
    let vs := msgs.select c'
    let derA : List Bool → List Bool → List Bool := fun es ys =>
      List.ofFn fun t : Fin K =>
        ((vs.getD (K + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
          (ys.getD t.val false && c'))
    have hdelS : c1OTDeliv sS mId j = some (c', vs) := by
      simp [c1OTDeliv, hreqS, hdel, hrc, hmsgs, vs]
    have hsim : Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.outer (.sendChal2 mId j))))).run (sS, sF)) =
        (uniformList K).bind fun es => (uniformList K).bind fun ys =>
          PMF.pure (.inr (.inl (.challenge (some es))), (mkS es ys (derA es ys), sF)) := by
      erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP0, h0, hm, hj, habF, decide_true, Bool.not_false, Bool.and_self,
        ↓reduceIte, hc2N, hodS, hreqS, hoc, hov, beq_self_eq_true, sampleOrDeriveA, h1, hdel,
        hrc, OTState.receiverOutput, habOT, Bool.false_eq_true, hmsgs]
      rw [simEval_sample_bind simOutTag, eval_uniformBits]
      congr 1
      funext es
      rw [simEval_sample_bind simOutTag, eval_uniformBits]
      congr 1
      funext ys
      simp only [pure_bind]
      exact simEval_pure simOutTag _ _
    have hasDer : ∀ es ω, asOf es ω = derA es (ysOf es ω) := fun es ω =>
      congrArg List.ofFn (funext fun t => by
        simpa [ysOf, List.getD_ofFn_of_lt _ t.isLt false, K] using
          c1_chal_as_der_eq true hm hj sF es hcd2N hdelS ω t)
    have hL : (c1Kernel (cap κ) κ C (sS, sF)).bind (fun t =>
          (Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer (.sendChal2 mId j))))).run t)).bind k₁) =
        (uniformList K).bind fun es => (uniformList K).bind fun ys =>
          (c1Kernel (cap κ) κ C (mkS es ys (derA es ys), sF)).bind fun t =>
            k₁ (.inr (.inl (.challenge (some es))), t) := by
      dsimp only [c1Kernel, mkKernel]
      erw [PMF.bind_map]
      simp only [Function.comp_def, hrealK, hasDer, hysForm]
      erw [PMF.bind_comm]
      congr 1
      funext es
      erw [LR2.uniform_expose_xor_uniformList
        (fun ω t => es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
        (fun ω x => funext fun t => by
          simp [c1EffR, hm, LR2, c1LensR, c1LensR2, c1LensSub, C1SubCoins.r2Lens,
            StateLens.comp, StateLens.funUpdate, StateLens.fst, StateLens.snd])
        (fun ys ω => k₁ (Sum.inr (Sum.inl (MulNetR.challenge (some es))),
          mkRealState (cap κ) κ C (mkS es ys (derA es ys)) sF
            (c1Eff (cap κ) κ (mkS es ys (derA es ys)) sF ω)))
        (fun ys ω x => by rw [(hindep es ys (derA es ys) ω x).1])]
      congr 1
      funext ys
      erw [PMF.bind_map]
      rfl
    have hR : (Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.sendChal2 mId j))))).run (sS, sF))).bind k₂ =
        (uniformList K).bind fun es => (uniformList K).bind fun ys =>
          k₂ (.inr (.inl (.challenge (some es))), (mkS es ys (derA es ys), sF)) := by
      erw [hsim, PMF.bind_bind (uniformList K)]
      exact congrArg _ (funext fun es => (PMF.bind_bind _ _ _).trans
        (congrArg _ (funext fun ys => PMF.pure_bind _ _)))
    erw [hL, hR]
    exact c1_sendChal2_deliv_bound hdelS hbudDrop fun es ys hgood =>
      (hIH _ _ (c1_sendChal2_inv h0 hInv hodS hbC hbV es ys (derA es ys)
        (fun _ _ hd t ht => by
          rw [hdelS] at hd
          cases hd
          simp only [derA, List.getD_ofFn_of_lt _ ht false, K])
        hgood)).mono (c1_sendChal2_budget_eq _ _ _ _ _ _ es ys (derA es ys)).le

theorem c1_step_sendChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.sendChal2 mId j)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hj⟩, habF⟩ : (mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hg
    cases hc2 : sS.hyb.p0.chal2 mId j with
    | some es =>
      refine c1Step_noop (r := .inr (.inl (.challenge (some es)))) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, hc2, ↓reduceIte]
        exact simEval_pure simOutTag _ _
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg, hc2]
        exact realOuterEval_pure _ _ _
    | none =>
      by_cases hod : (sS.hyb.p0.otData mId j).isSome = true
      · have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
        rcases Option.isSome_iff_exists.mp (hs.rBitImp (hs.otDataImp j hod).2.1).2.1 with
          ⟨sp, hreqS⟩
        by_cases hok : ((sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
            some (.committed (slotChoiceC (cap κ) κ mId j)) &&
            pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact c1_sendChal2_active h0 h1 mId j sp hInv hm hj habF hc2 hod hreqS hok.1 hok.2
        · refine c1Step_noop (r := .inr (.inl (.challenge none))) hInv ?_ fun ω => ?_
          · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
            simp only [hComMulSimNetP0, h0, hg, hc2, hod, hreqS, hok, Bool.false_eq_true,
              ↓reduceIte]
            exact simEval_pure simOutTag _ _
          · erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
              hg, hc2, Option.isSome_map, hod]
            rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _)]
            simp only [(hcomAnd_stepInput_snd_query 0 _).1,
              splitHCom_queryCommit_aux hInv.hcom _ 0 (c_le_slotChoiceC _ _ _ _)]
            rw [realOuterEval_bind_of_pure (runFrom_eager_pollCommits h0 _ _ _)]
            simp only [splitHCom_pollCommits_aux _ 0 _ _
                (fun t _ => c_le_slotRecvV _ _ _ _ t), hok, Bool.false_eq_true, ↓reduceIte]
            exact realOuterEval_pure _ _ _
      · refine c1Step_noop (r := .inr (.inl (.challenge none))) hInv ?_ fun ω => ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
          simp only [hComMulSimNetP0, h0, hg, hc2, hod, Bool.false_eq_true, ↓reduceIte]
          exact simEval_pure simOutTag _ _
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg, hc2,
            Option.isSome_map, hod, Bool.false_eq_true]
          exact realOuterEval_pure _ _ _
  · refine c1Step_noop (r := .inr (.inl (.challenge none))) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte]
      exact simEval_pure simOutTag _ _
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg,
        Bool.false_eq_true]
      exact realOuterEval_pure _ _ _

end Cslib.Crypto.Protocols.UC
