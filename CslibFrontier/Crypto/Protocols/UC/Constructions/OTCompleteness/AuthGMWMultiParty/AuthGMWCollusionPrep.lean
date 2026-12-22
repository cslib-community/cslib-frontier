/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionBase

/-!
# Sacrifice-Round Preparation Steps for the `C = {1, 2}` Collusion Witness

Steps the mask/request/sync (`envCollusionSacPrep1`) and multiplication/product
(`envCollusionSacPrep2`) sub-phases of sacrifice round `t` of `authGMW3CollusionEnv` against
`authGMWProtocol 3 cap`, starting from `CollusionInv t t` and ending in `SacPrep2Inv`.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envCollusionSacPrep1`: `CollusionInv t t` to `SacPrep1Inv`.
* `Cslib.Crypto.Protocols.UC.runs_envCollusionSacPrep2`: `SacPrep1Inv` to `SacPrep2Inv`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-- Weakening the postcondition of `AuthGMWRunsUnit`. -/
private theorem runsUnit_mono {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {prog : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P Q : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (h : AuthGMWRunsUnit cap κ C st sub prog P) (hPQ : ∀ st' sub', P st' sub' → Q st' sub') :
    AuthGMWRunsUnit cap κ C st sub prog Q := fun k p hk =>
  h k p fun st' sub' hP => hk st' sub' (hPQ st' sub' hP)

/-- Pure-return law for `AuthGMWRunsUnit` exposing the final state as named variables. -/
private theorem runsUnit_pure_of_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (h : ∀ st' sub', st' = st → sub' = sub → P st' sub') :
    AuthGMWRunsUnit cap κ C st sub (pure ()) P :=
  AuthGMWRunsUnit.pure (h st sub rfl rfl)

private theorem pairUpdate_req_both {α : Type} (v : α) :
    Function.update (Function.update (fun _ : Fin 2 => none) 0 (some v)) 1 (some v) =
      fun _ => some v :=
  funext fun r => by fin_cases r <;> rfl

/-- Colluding party `p`'s sacrifice-round `t` mask commits and multiplication requests on `e`. -/
private def sacCorruptProg (κ t : ℕ) (p : Fin 3) (e : Fin (pairCount 3)) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHIn p (.commit (mpGMWMultiSlot 3 κ 2 (.sacMask t)) false)
  let _ ← authGMWEnvPairIn e p (.commit (mpGMWPairSlot κ 2 (.sacMask t)) false)
  let _ ← authGMWEnvPairIn e p
    (.reqMul (mpGMWMulId κ 2 (.sacAY t)) (mpGMWSpecSacAY κ 2 1 t))
  let _ ← authGMWEnvPairIn e p
    (.reqMul (mpGMWMulId κ 2 (.sacYA t)) (mpGMWSpecSacYA κ 2 1 t))
  pure ()

/-- Frame left by one colluding party `p` (local role `1` on edge `e`) running `sacCorruptProg`. -/
private structure SacPrepFrame (cap : ℕ → ℕ) (κ t : ℕ) (p : Fin 3) (e : Fin (pairCount 3))
    (sub sub' : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub'
  other : ∀ j : Fin (pairCount 3 + 1), j ≠ 0 → j ≠ e.succ → sub' j = sub j
  mhBits : ∀ (i : Fin 3) (sl : ℕ), (i ≠ p ∨ sl ≠ mpGMWMultiSlot 3 κ 2 (.sacMask t)) →
    ((sub' 0).bank i).bits sl = ((sub 0).bank i).bits sl
  mhMask : ((sub' 0).bank p).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false
  mhOpen : ∀ i : Fin 3, ((sub' 0).bank i).opened = ((sub 0).bank i).opened ∧
    ((sub' 0).bank i).openDelivered = ((sub 0).bank i).openDelivered
  pBits : ∀ (r : Fin 2) (sl : ℕ), (r ≠ 1 ∨ sl ≠ mpGMWPairSlot κ 2 (.sacMask t)) →
    ((sub' e.succ).hcomAnd.hcom.bank r).bits sl = ((sub e.succ).hcomAnd.hcom.bank r).bits sl
  pMask : ((sub' e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some false
  pAnd : (sub' e.succ).hcomAnd.andSlots = (sub e.succ).hcomAnd.andSlots
  pOpen : ((sub' e.succ).hcomAnd.hcom.bank 1).opened = ((sub e.succ).hcomAnd.hcom.bank 1).opened ∧
    ((sub' e.succ).hcomAnd.hcom.bank 1).openDelivered =
      ((sub e.succ).hcomAnd.hcom.bank 1).openDelivered
  pMul : ∀ mId, mId ≠ mpGMWMulId κ 2 (.sacAY t) → mId ≠ mpGMWMulId κ 2 (.sacYA t) →
    (sub' e.succ).mulSlots mId = (sub e.succ).mulSlots mId
  pAY : (sub' e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
    { (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) with
      req := Function.update ((sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).req 1
        (some (mpGMWSpecSacAY κ 2 1 t)) }
  pYA : (sub' e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
    { (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) with
      req := Function.update ((sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).req 1
        (some (mpGMWSpecSacYA κ 2 1 t)) }

/-- Colluding party `p` (local role `1` on edge `e`) commits its sacrifice-round mask `false` in
`fMultiHCom` and `fHComMul(e)` and requests `sacAY t`/`sacYA t`. -/
private theorem runs_sacPrepCorrupt {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    (p : Fin 3) (hp : p ∈ C12) (e : Fin (pairCount 3))
    (hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) p = some 1)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hwf : AuthGMWSubWF cap κ C12 sub)
    (hmM : ((sub 0).bank p).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = none)
    (hpM : ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.sacMask t)) = none)
    (hAY : ((sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).req 1 = none)
    (hYA : ((sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).req 1 = none) :
    AuthGMWRunsUnit cap κ C12 st sub (sacCorruptProg κ t p e) fun st' sub' =>
      st' = st ∧ SacPrepFrame cap κ t p e sub sub' := by
  have hw2 : 2 < cap κ := by omega
  have hw1 : 1 < cap κ := by omega
  have hneYA : mpGMWMulId κ 2 (.sacYA t) ≠ mpGMWMulId κ 2 (.sacAY t) :=
    mulId_ne ht ht (.inr (by simp))
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt hp _ _ _) ?_
  rw [mh_stepInput_commit _ p _ false
    (by
      simpa [hwf.mhCap, authGMWMultiCap] using
        mpGMWMultiSlot_lt (n := 3) (sl := .sacMask t) hw2 ht) hmM]
  dsimp only
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hp hidx _ _ _) ?_
  rw [authGMWUpdSub0_succ, hm_stepInput_commit _ 1 _ false
    (by simpa [hwf.pairCap, authGMWPairCap] using mpGMWPairSlot_lt (sl := .sacMask t) hw2 ht) hpM]
  dsimp only
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hp hidx _ _ _) ?_
  rw [authGMWUpdSubPair_self, hm_stepInput_reqMul _ 1 _ _
    (by simpa [hmUpdBank, HComMulState.cap, hwf.pairCap, authGMWPairCap]
      using mpGMWMulId_lt (mid := .sacAY t) hw2 ht)
    (by simpa [hmUpdBank, HComMulState.cap, hwf.pairCap, authGMWPairCap]
      using mpGMWSpecSacAY_inBounds hw2 hw1 ht)
    (by simpa [hmUpdBank] using hAY)]
  dsimp only
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hp hidx _ _ _) ?_
  rw [authGMWUpdSubPair_self, hm_stepInput_reqMul _ 1 _ _
    (by simpa [hmUpdBank, HComMulState.setMul, HComMulState.cap, hwf.pairCap, authGMWPairCap]
      using mpGMWMulId_lt (mid := .sacYA t) hw2 ht)
    (by simpa [hmUpdBank, HComMulState.setMul, HComMulState.cap, hwf.pairCap, authGMWPairCap]
      using mpGMWSpecSacYA_inBounds hw2 hw1 ht)
    (by simpa [hmUpdBank, HComMulState.setMul, hneYA] using hYA)]
  dsimp only
  refine runsUnit_pure_of_eq fun st' sub' hst' hsub' => ⟨hst', ?_⟩
  simp only [authGMWUpdSubPair_idem] at hsub'
  subst hsub'
  refine ⟨authGMWSubWF_updPair (authGMWSubWF_upd0 hwf (fun i => ?_) (fun i => ?_)) e (fun r => ?_)
    (fun r => ?_) (hwf.pairCor e), fun j h0 he => ?_, fun i sl h => ?_,
    by simp [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank], fun i => ?_,
    fun r sl h => ?_, by simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul],
    by simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul],
    by simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul], fun mId h1 h2 => ?_,
    by simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, hneYA.symm],
    by simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, hneYA]⟩
  · by_cases h : i = p <;> simp [mhUpdBank, h, hwf.mhCap]
  · by_cases h : i = p <;> simp [mhUpdBank, h, hwf.mhNab]
  · fin_cases r <;> simp [hmUpdBank, HComMulState.setMul, hwf.pairCap]
  · fin_cases r <;> simp [hmUpdBank, HComMulState.setMul, hwf.pairNab]
  · obtain ⟨e', rfl⟩ := Fin.exists_succ_eq.mpr h0
    rw [authGMWUpdSubPair_ne _ (fun h => he (congrArg Fin.succ h)), authGMWUpdSub0_succ]
  · by_cases hi : i = p
    · subst hi
      simp [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank,
        h.resolve_left (not_not_intro rfl)]
    · simp [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank, hi]
  · by_cases h : i = p <;> simp [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank, h]
  · fin_cases r
    · simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul]
    · simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, h.resolve_left (by decide)]
  · simp [authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, h1, h2]

/-- Combined pre-sync invariant after `sacStart` and both `sacCorruptProg` blocks. -/
private structure SacPrepPreInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (t : ℕ) (a0 : Bool)
    (st1 : AuthGMWHybridState 3) (sub1 : AuthGMWSubState 3 cap κ C12) : Prop where
  base : CollusionInv cap κ a b t (t + 1) st1 sub1
  p0Sac : (st1.party 0).sacStarted (2, t) = true ∧ (st1.party 0).sacMask (2, t) = a0 ∧
    (st1.party 0).sacProdCommitted (2, t) = false ∧ (st1.party 0).sacCoinCommitted (2, t) = false ∧
    (st1.party 0).sacCoinOpened (2, t) = false ∧ (st1.party 0).sacDOpened (2, t) = false ∧
    (st1.party 0).sacVOpened (2, t) = false ∧ (st1.party 0).sacVerified (2, t) = false
  syncF : ∀ s : Fin 3, s ≠ 0 → ∀ r < κ + 1,
    (st1.party 0).syncVerified ⟨s, 0, .sacMask t, 2, r⟩ = false ∧
    st1.pub.syncChallenge ⟨s, 0, .sacMask t, 2, r⟩ = none ∧
    st1.pub.syncResponse ⟨s, 0, .sacMask t, 2, r⟩ = none ∧
    ((sub1 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (.mask 0 (.sacMask t) r)) = none
  mhMask : ((sub1 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some a0 ∧
    ((sub1 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false ∧
    ((sub1 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false
  mhFr : ∀ i : Fin 3, ((sub1 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
    ((sub1 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  pairT : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
    ((sub1 e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some a0 ∧
    ((sub1 e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some false ∧
    (∀ r < κ + 1,
      ((sub1 e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.mask (.sacMask t) r)) = none) ∧
    (∀ r : Fin 2,
      ((sub1 e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) = none ∧
      ((sub1 e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none) ∧
    (sub1 e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
      { req := fun _ => some (mpGMWSpecSacAY κ 2 1 t) } ∧
    (sub1 e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
      { req := fun _ => some (mpGMWSpecSacYA κ 2 1 t) }

/-- Step `envCollusionSacPrep1` up to the two corrupt-sender sync calls. -/
private theorem runs_envCollusionSacPrep1_pre {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ)
    (ht : t < κ + 1) (a b : Bool) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t t st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (do
      let _ ← authGMWEnvN (.sacStart 0 2 t)
      let _ ← sacCorruptProg κ t 1 authGMWE01
      sacCorruptProg κ t 2 authGMWE02) fun st2 sub2 =>
      ∃ a0 : Bool, SacPrepPreInv cap κ a b t a0 st2 sub2 := by
  have hw2 : 2 < cap κ := by omega
  have hw1 : 1 < cap κ := by omega
  have hsf := hinv.p0SacFresh t (le_refl t) ht
  have hp1 := hinv.pairSacFresh authGMWE01 (by decide) t (le_refl t) ht
  have hp2 := hinv.pairSacFresh authGMWE02 (by decide) t (le_refl t) ht
  have hneYA : mpGMWMulId κ 2 (.sacYA t) ≠ mpGMWMulId κ 2 (.sacAY t) :=
    mulId_ne ht ht (.inr (by simp))
  have hne12 : authGMWE01.succ ≠ authGMWE02.succ := Fin.succ_injective _ |>.ne e01_ne_e02
  have hS := closeEval_sacStart (0 : Fin 3) 2 0 1 t hinv.wf zero_notMem_C12 hw2 hw1 ht
    hinv.p0Ab hinv.p0St2 hsf.1 hinv.p0Cmd2 (hinv.mhSacFresh 0 t (le_refl t) ht).1
    ⟨(hp1.1 0).1, by rw [findPair_0_peerA3, pairRoleOf_0_peerA3, hp1.2.2.1],
      by rw [findPair_0_peerA3, pairRoleOf_0_peerA3, hp1.2.2.2]⟩
    ⟨(hp2.1 0).1, by rw [findPair_0_peerB3, pairRoleOf_0_peerB3, hp2.2.2.1],
      by rw [findPair_0_peerB3, pairRoleOf_0_peerB3, hp2.2.2.2]⟩
  dsimp only at hS
  rw [findPair_0_peerA3, findPair_0_peerB3, pairRoleOf_0_peerA3, pairRoleOf_0_peerB3] at hS
  refine AuthGMWRunsUnit.step_unifBool hS fun a0 => ?_
  let updHM (hm : HComMulState) : HComMulState :=
    let hm1 := hmUpdBank hm 0 fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWPairSlot κ 2 (.sacMask t)) (some a0) }
    let hm2 := hm1.setMul (mpGMWMulId κ 2 (.sacAY t))
      { hm1.mulSlots (mpGMWMulId κ 2 (.sacAY t)) with
        req := Function.update (hm1.mulSlots (mpGMWMulId κ 2 (.sacAY t))).req 0
          (some (mpGMWSpecSacAY κ 2 1 t)) }
    hm2.setMul (mpGMWMulId κ 2 (.sacYA t))
      { hm2.mulSlots (mpGMWMulId κ 2 (.sacYA t)) with
        req := Function.update (hm2.mulSlots (mpGMWMulId κ 2 (.sacYA t))).req 0
          (some (mpGMWSpecSacYA κ 2 1 t)) }
  set st0 := st.updParty 0 { st.party 0 with
    sacStarted := Function.update (st.party 0).sacStarted (2, t) true
    sacMask := Function.update (st.party 0).sacMask (2, t) a0 }
  set sub0 := Function.update (Function.update (Function.update sub 0
    (mhUpdBank (sub 0) 0 fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) (some a0) }))
    authGMWE01.succ (updHM (sub authGMWE01.succ))) authGMWE02.succ (updHM (sub authGMWE02.succ))
  have hsub0_wf : AuthGMWSubWF cap κ C12 sub0 :=
    authGMWSubWF_updPair (hm := updHM (sub authGMWE02.succ))
      (authGMWSubWF_updPair (hm := updHM (sub authGMWE01.succ))
        (authGMWSubWF_upd0 (mh := mhUpdBank (sub 0) 0 fun bk =>
          { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) (some a0) })
          hinv.wf
          (fun i => by by_cases h : i = 0 <;> simp [mhUpdBank, h, hinv.wf.mhCap])
          (fun i => by by_cases h : i = 0 <;> simp [mhUpdBank, h, hinv.wf.mhNab])) authGMWE01
        (fun r => by fin_cases r <;> simp [updHM, hmUpdBank, HComMulState.setMul, hinv.wf.pairCap])
        (fun r => by fin_cases r <;> simp [updHM, hmUpdBank, HComMulState.setMul, hinv.wf.pairNab])
        (hinv.wf.pairCor authGMWE01)) authGMWE02
      (fun r => by fin_cases r <;> simp [updHM, hmUpdBank, HComMulState.setMul, hinv.wf.pairCap])
      (fun r => by fin_cases r <;> simp [updHM, hmUpdBank, HComMulState.setMul, hinv.wf.pairNab])
      (hinv.wf.pairCor authGMWE02)
  refine AuthGMWRunsUnit.bind (runs_sacPrepCorrupt hcap ht 1 one_mem_C12 authGMWE01 pairIndex_e01_1
    hsub0_wf
    (by simp [sub0, authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank,
      (hinv.mhSacFresh 1 t (le_refl t) ht).1])
    (by simp [sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02, authGMWUpdSubPair_self, hmUpdBank,
      HComMulState.setMul, (hp1.1 1).1])
    (by simp [sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02, authGMWUpdSubPair_self, hmUpdBank,
      HComMulState.setMul, hneYA.symm, hp1.2.2.1])
    (by simp [sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02, authGMWUpdSubPair_self, hmUpdBank,
      HComMulState.setMul, hneYA, hp1.2.2.2])) fun st1 sub1 ⟨hst1, f1⟩ => ?_
  subst hst1
  have hf1_e02 : sub1 authGMWE02.succ = sub0 authGMWE02.succ :=
    f1.other _ (Fin.succ_ne_zero _) hne12.symm
  refine runsUnit_mono (runs_sacPrepCorrupt hcap ht 2 two_mem_C12 authGMWE02 pairIndex_e02_2 f1.wf
    ((f1.mhBits 2 _ (.inl (by decide))).trans (by simp [sub0, authGMWUpdSubPair_zero,
      authGMWUpdSub0_zero, mhUpdBank, (hinv.mhSacFresh 2 t (le_refl t) ht).1]))
    (by simp [hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul,
      (hp2.1 1).1])
    (by simp [hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul,
      hneYA.symm, hp2.2.2.1])
    (by simp [hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, hneYA,
      hp2.2.2.2])) fun st2 sub2 ⟨hst2, f2⟩ => ⟨a0, ?_⟩
  subst hst2
  have hmhEq : ∀ (i : Fin 3) (w : ℕ) (sl : AuthGMWMultiSlot 3), sl.inBounds κ →
      (w ≠ 2 ∨ sl ≠ .sacMask t) →
      ((sub2 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) =
        ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) := fun i w sl hsl hne => by
    have h' := mhSlot_ne (s₂ := .sacMask t) hsl ht hne
    rw [f2.mhBits i _ (.inr h'), f1.mhBits i _ (.inr h')]
    fin_cases i <;> simp [sub0, authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank, h']
  have hmhOp : ∀ i : Fin 3, ((sub2 0).bank i).opened = ((sub 0).bank i).opened ∧
      ((sub2 0).bank i).openDelivered = ((sub 0).bank i).openDelivered := fun i => by
    rw [(f2.mhOpen i).1, (f2.mhOpen i).2, (f1.mhOpen i).1, (f1.mhOpen i).2]
    fin_cases i <;> simp [sub0, authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank]
  have hf2_e01 : sub2 authGMWE01.succ = sub1 authGMWE01.succ :=
    f2.other _ (Fin.succ_ne_zero _) hne12
  have hpEq : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
      (∀ (r : Fin 2) (w : ℕ) (sl : AuthGMWPairSlot), sl.inBounds κ → (w ≠ 2 ∨ sl ≠ .sacMask t) →
        ((sub2 e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) =
          ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)) ∧
      (sub2 e.succ).hcomAnd.andSlots = (sub e.succ).hcomAnd.andSlots ∧
      ((sub2 e.succ).hcomAnd.hcom.bank 1).opened = ((sub e.succ).hcomAnd.hcom.bank 1).opened ∧
      ((sub2 e.succ).hcomAnd.hcom.bank 1).openDelivered =
        ((sub e.succ).hcomAnd.hcom.bank 1).openDelivered ∧
      (∀ m : AuthGMWMulId, m.inBounds κ → m ≠ .sacAY t → m ≠ .sacYA t →
        (sub2 e.succ).mulSlots (mpGMWMulId κ 2 m) = (sub e.succ).mulSlots (mpGMWMulId κ 2 m)) ∧
      ((sub2 e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some a0 ∧
      ((sub2 e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some false ∧
      (sub2 e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
        { req := fun _ => some (mpGMWSpecSacAY κ 2 1 t) } ∧
      (sub2 e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
        { req := fun _ => some (mpGMWSpecSacYA κ 2 1 t) } := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · refine ⟨fun r w sl hsl hne => by
          have h' := pairSlot_ne (s₂ := .sacMask t) hsl ht hne
          rw [hf2_e01, f1.pBits r _ (.inr h')]
          fin_cases r <;> simp [sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02,
            authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, h'],
        by simp [hf2_e01, f1.pAnd, sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02,
          authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul],
        by simp [hf2_e01, f1.pOpen.1, sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02,
          authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul],
        by simp [hf2_e01, f1.pOpen.2, sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02,
          authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul],
        fun m hm h1 h2 => by
          have h1' := mulId_ne (m₂ := .sacAY t) hm ht (w₁ := 2) (w₂ := 2) (.inr h1)
          have h2' := mulId_ne (m₂ := .sacYA t) hm ht (w₁ := 2) (w₂ := 2) (.inr h2)
          rw [hf2_e01, f1.pMul _ h1' h2']
          simp [sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02, authGMWUpdSubPair_self, hmUpdBank,
            HComMulState.setMul, h1', h2'],
        by simp [hf2_e01, f1.pBits 0 _ (.inl (by decide)), sub0, updHM,
          authGMWUpdSubPair_ne _ e01_ne_e02, authGMWUpdSubPair_self, hmUpdBank,
          HComMulState.setMul],
        hf2_e01 ▸ f1.pMask,
        by simp [hf2_e01, f1.pAY, sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02,
          authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, hneYA.symm, hp1.2.2.1,
          pairUpdate_req_both],
        by simp [hf2_e01, f1.pYA, sub0, updHM, authGMWUpdSubPair_ne _ e01_ne_e02,
          authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, hneYA, hp1.2.2.2,
          pairUpdate_req_both]⟩
    · refine ⟨fun r w sl hsl hne => by
          have h' := pairSlot_ne (s₂ := .sacMask t) hsl ht hne
          rw [f2.pBits r _ (.inr h'), hf1_e02]
          fin_cases r <;> simp [sub0, updHM, authGMWUpdSubPair_self, hmUpdBank,
            HComMulState.setMul, h'],
        by simp [f2.pAnd, hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank,
          HComMulState.setMul],
        by simp [f2.pOpen.1, hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank,
          HComMulState.setMul],
        by simp [f2.pOpen.2, hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank,
          HComMulState.setMul],
        fun m hm h1 h2 => by
          have h1' := mulId_ne (m₂ := .sacAY t) hm ht (w₁ := 2) (w₂ := 2) (.inr h1)
          have h2' := mulId_ne (m₂ := .sacYA t) hm ht (w₁ := 2) (w₂ := 2) (.inr h2)
          rw [f2.pMul _ h1' h2', hf1_e02]
          simp [sub0, updHM, authGMWUpdSubPair_self, hmUpdBank, HComMulState.setMul, h1', h2'],
        by simp [f2.pBits 0 _ (.inl (by decide)), hf1_e02, sub0, updHM, authGMWUpdSubPair_self,
          hmUpdBank, HComMulState.setMul],
        f2.pMask,
        by simp [f2.pAY, hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank,
          HComMulState.setMul, hneYA.symm, hp2.2.2.1, pairUpdate_req_both],
        by simp [f2.pYA, hf1_e02, sub0, updHM, authGMWUpdSubPair_self, hmUpdBank,
          HComMulState.setMul, hneYA, hp2.2.2.2, pairUpdate_req_both]⟩
  have he01 := hpEq authGMWE01 (by decide)
  have he02 := hpEq authGMWE02 (by decide)
  refine ⟨⟨f2.wf, by simp [st0, AuthGMWHybridState.updParty, hinv.p0Ab],
    by simp [st0, AuthGMWHybridState.updParty, hinv.p0Rdy2],
    by simp [st0, AuthGMWHybridState.updParty, hinv.p0Cmd2],
    by simp [st0, AuthGMWHybridState.updParty, hinv.p0St2],
    by simp [st0, AuthGMWHybridState.updParty, hinv.p0ShC2],
    by simp [st0, AuthGMWHybridState.updParty, hinv.p0Sh0],
    by simp [st0, AuthGMWHybridState.updParty, hinv.p0Sh1],
    by simp [st0, AuthGMWHybridState.updParty, hinv.p0Sh2],
    fun t' ht' => by simp [st0, AuthGMWHybridState.updParty, hinv.p0SacDone t' ht'],
    fun t' ht' htk => by
      have hne : (2, t') ≠ (2, t) := fun h => absurd (Prod.mk.inj h).2 (by omega)
      simpa [st0, AuthGMWHybridState.updParty, hne] using hinv.p0SacFresh t' (by omega) htk,
    by simpa [st0, AuthGMWHybridState.updParty] using hinv.p0SyncWire2,
    fun s hs t' ht' => by
      simpa [st0, AuthGMWHybridState.updParty] using hinv.p0SyncSacFresh s hs t' (by omega),
    fun s hs t' ht' => hinv.pubSyncFresh s hs t' (by omega),
    ⟨(hmhEq 0 0 .share trivial (.inl (by decide))).trans hinv.mhSh0.1,
      (hmhEq 0 1 .share trivial (.inl (by decide))).trans hinv.mhSh0.2.1,
      (hmhEq 0 2 .share trivial (.inr (by simp))).trans hinv.mhSh0.2.2⟩,
    ⟨(hmhEq 1 0 .share trivial (.inl (by decide))).trans hinv.mhSh1.1,
      (hmhEq 1 1 .share trivial (.inl (by decide))).trans hinv.mhSh1.2.1,
      (hmhEq 1 2 .share trivial (.inr (by simp))).trans hinv.mhSh1.2.2⟩,
    ⟨(hmhEq 2 0 .share trivial (.inl (by decide))).trans hinv.mhSh2.1,
      (hmhEq 2 1 .share trivial (.inl (by decide))).trans hinv.mhSh2.2.1,
      (hmhEq 2 2 .share trivial (.inr (by simp))).trans hinv.mhSh2.2.2⟩,
    by simpa [(hmhOp 1).1, (hmhOp 1).2] using hinv.mhLin1,
    by simpa [(hmhOp 2).1, (hmhOp 2).2] using hinv.mhLin2,
    fun i t' ht' htk =>
      ⟨(hmhEq i 2 (.sacMask t') htk (.inr (by simp [show t' ≠ t by omega]))).trans
          (hinv.mhSacFresh i t' (by omega) htk).1,
        (hmhEq i 2 (.sacProd t') htk (.inr (by simp))).trans
          (hinv.mhSacFresh i t' (by omega) htk).2.1,
        (hmhEq i 2 (.sacCoin t') htk (.inr (by simp))).trans
          (hinv.mhSacFresh i t' (by omega) htk).2.2⟩,
    fun s hs t' ht' htk r hr =>
      (hmhEq s 2 (.mask 0 (.sacMask t') r) ⟨htk, hr⟩ (.inr (by simp))).trans
        (hinv.mhMaskFresh s hs t' (by omega) htk r hr),
    ⟨(he01.1 0 1 .share trivial (.inl (by decide))).trans hinv.e01State.1,
      (he01.1 1 1 .share trivial (.inl (by decide))).trans hinv.e01State.2.1,
      he01.2.1 ▸ hinv.e01State.2.2.1, he01.2.2.1 ▸ hinv.e01State.2.2.2.1,
      he01.2.2.2.1 ▸ hinv.e01State.2.2.2.2⟩,
    ⟨(he02.1 0 1 .share trivial (.inl (by decide))).trans hinv.e02State.1,
      (he02.1 1 1 .share trivial (.inl (by decide))).trans hinv.e02State.2.1,
      he02.2.1 ▸ hinv.e02State.2.2.1, he02.2.2.1 ▸ hinv.e02State.2.2.2.1,
      he02.2.2.2.1 ▸ hinv.e02State.2.2.2.2⟩,
    fun e he t' ht' htk =>
      let hpe := hpEq e he
      let hpf := hinv.pairSacFresh e he t' (by omega) htk
      ⟨fun r =>
        ⟨(hpe.1 r 2 (.sacMask t') htk (.inr (by simp [show t' ≠ t by omega]))).trans (hpf.1 r).1,
          (hpe.1 r 2 (.sacMulAY t') htk (.inr (by simp))).trans (hpf.1 r).2.1,
          (hpe.1 r 2 (.sacMulYA t') htk (.inr (by simp))).trans (hpf.1 r).2.2⟩,
        fun r hr =>
          (hpe.1 1 2 (.mask (.sacMask t') r) ⟨htk, hr⟩ (.inr (by simp))).trans (hpf.2.1 r hr),
        (hpe.2.2.2.2.1 (.sacAY t') htk (by simp [show t' ≠ t by omega]) (by simp)).trans hpf.2.2.1,
        (hpe.2.2.2.2.1 (.sacYA t') htk (by simp) (by simp [show t' ≠ t by omega])).trans
          hpf.2.2.2⟩⟩,
    by simp [st0, AuthGMWHybridState.updParty, hsf.2],
    fun s hs r hr => ⟨by simp [st0, AuthGMWHybridState.updParty,
        hinv.p0SyncSacFresh s hs t (le_refl t) ht r hr],
      (hinv.pubSyncFresh s hs t (le_refl t) ht r hr).1,
      (hinv.pubSyncFresh s hs t (le_refl t) ht r hr).2,
      (hmhEq s 2 (.mask 0 (.sacMask t) r) ⟨ht, hr⟩ (.inr (by simp))).trans
        (hinv.mhMaskFresh s hs t (le_refl t) ht r hr)⟩,
    ⟨(f2.mhBits 0 _ (.inl (by decide))).trans ((f1.mhBits 0 _ (.inl (by decide))).trans
        (by simp [sub0, authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank])),
      (f2.mhBits 1 _ (.inl (by decide))).trans f1.mhMask, f2.mhMask⟩,
    fun i => ⟨(hmhEq i 2 (.sacProd t) ht (.inr (by simp))).trans
        (hinv.mhSacFresh i t (le_refl t) ht).2.1,
      (hmhEq i 2 (.sacCoin t) ht (.inr (by simp))).trans
        (hinv.mhSacFresh i t (le_refl t) ht).2.2⟩,
    fun e he =>
      let hpe := hpEq e he
      let hpf := hinv.pairSacFresh e he t (le_refl t) ht
      ⟨hpe.2.2.2.2.2.1, hpe.2.2.2.2.2.2.1,
        fun r hr =>
          (hpe.1 1 2 (.mask (.sacMask t) r) ⟨ht, hr⟩ (.inr (by simp))).trans (hpf.2.1 r hr),
        fun r => ⟨(hpe.1 r 2 (.sacMulAY t) ht (.inr (by simp))).trans (hpf.1 r).2.1,
          (hpe.1 r 2 (.sacMulYA t) ht (.inr (by simp))).trans (hpf.1 r).2.2⟩,
        hpe.2.2.2.2.2.2.2.1, hpe.2.2.2.2.2.2.2.2⟩⟩

theorem runs_envCollusionSacPrep1 {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ)
    (ht : t < κ + 1) (a b : Bool) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t t st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envCollusionSacPrep1 κ t) fun st' sub' =>
      ∃ a0 : Bool, SacPrep1Inv cap κ a b t a0 st' sub' := by
  have hw2 : 2 < cap κ := by omega
  have hre : envCollusionSacPrep1 κ t = ((do
      let _ ← authGMWEnvN (.sacStart 0 2 t)
      let _ ← sacCorruptProg κ t 1 authGMWE01
      sacCorruptProg κ t 2 authGMWE02) >>= fun _ => do
      let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) (.sacMask t) 2 false
      let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) (.sacMask t) 2 false
      pure ()) := by
    unfold envCollusionSacPrep1 sacCorruptProg
    simp only [bind_assoc, pure_bind]
  rw [hre]
  refine AuthGMWRunsUnit.bind (runs_envCollusionSacPrep1_pre hcap ht a b hinv)
    fun st1 sub1 ⟨a0, hpre⟩ => ?_
  have hb1 := hpre.base
  have hsyncF := hpre.syncF
  have hp1 := hpre.pairT authGMWE01 (by decide)
  have hp2 := hpre.pairT authGMWE02 (by decide)
  refine AuthGMWRunsUnit.bind (runs_authGMWSyncCorruptAll 1 0 (by decide) (.sacMask t) 2 false
    hb1.wf one_mem_C12 zero_notMem_C12 hw2 ht
    (fun r hr => (hsyncF 1 (by decide) r hr).2.1) (fun r hr => (hsyncF 1 (by decide) r hr).2.2.1)
    (fun r hr => (hsyncF 1 (by decide) r hr).1) hpre.mhMask.2.1
    (by
      rw [findPair_1_0, pairRoleOf_1_0]
      exact hp1.2.1)
    (fun r hr => (hsyncF 1 (by decide) r hr).2.2.2)
    (fun r hr => by
      rw [findPair_1_0, pairRoleOf_1_0]
      exact hp1.2.2.1 r hr))
    fun st2 sub2 ⟨hp2', hpub2, hfr2⟩ => ?_
  have hb2 := hb1.of_syncAll ht 1 (by decide) hp2' hpub2 hfr2
  have hsub2_e02 : sub2 authGMWE02.succ = sub1 authGMWE02.succ :=
    hfr2.otherSess authGMWE02.succ (Fin.succ_ne_zero _)
      (by simp [findPair_1_0, e01_ne_e02.symm])
  refine AuthGMWRunsUnit.bind (runs_authGMWSyncCorruptAll 2 0 (by decide) (.sacMask t) 2 false
    hb2.wf two_mem_C12 zero_notMem_C12 hw2 ht
    (fun r hr => (hpub2 ⟨2, 0, .sacMask t, 2, r⟩ (by simp)).1.trans (hsyncF 2 (by decide) r hr).2.1)
    (fun r hr => (hpub2 ⟨2, 0, .sacMask t, 2, r⟩ (by simp)).2.trans
      (hsyncF 2 (by decide) r hr).2.2.1)
    (fun r hr => by simp [hp2', (hsyncF 2 (by decide) r hr).1])
    ((hfr2.otherMHBank 2 (by decide)).symm ▸ hpre.mhMask.2.2)
    (by
      rw [findPair_2_0, pairRoleOf_2_0, hsub2_e02]
      exact hp2.2.1)
    (fun r hr => (hfr2.otherMHBank 2 (by decide)).symm ▸ (hsyncF 2 (by decide) r hr).2.2.2)
    (fun r hr => by
      rw [findPair_2_0, pairRoleOf_2_0, hsub2_e02]
      exact hp2.2.2.1 r hr))
    fun st3 sub3 ⟨hp3', hpub3, hfr3⟩ => AuthGMWRunsUnit.pure ⟨a0, ?_⟩
  have hb3 := hb2.of_syncAll ht 2 (by decide) hp3' hpub3 hfr3
  have hp0 : st3.party 0 = { st1.party 0 with syncVerified := (st3.party 0).syncVerified } := by
    simp only [hp3', hp2', Function.update_self]
  have hsub3_e01 : sub3 authGMWE01.succ = sub2 authGMWE01.succ :=
    hfr3.otherSess authGMWE01.succ (Fin.succ_ne_zero _) (by simp [findPair_2_0, e01_ne_e02])
  have hmb0 : (sub3 0).bank 0 = (sub1 0).bank 0 :=
    (congrArg (fun x => x) (hfr3.otherMHBank 0 (by decide))).trans (hfr2.otherMHBank 0 (by decide))
  have hmb1 : ∀ sl : AuthGMWMultiSlot 3, sl.inBounds κ → (∀ r, sl ≠ .mask 0 (.sacMask t) r) →
      ((sub3 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 sl) =
        ((sub1 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 sl) := fun sl hsl hne => by
    rw [hfr3.otherMHBank 1 (by decide)]
    exact hfr2.mhBitsOther _ fun r hr => mhSlot_ne hsl ⟨ht, hr⟩ (.inr (hne r))
  have hmb2 : ∀ sl : AuthGMWMultiSlot 3, sl.inBounds κ → (∀ r, sl ≠ .mask 0 (.sacMask t) r) →
      ((sub3 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 sl) =
        ((sub1 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 sl) := fun sl hsl hne => by
    rw [hfr3.mhBitsOther _ fun r hr => mhSlot_ne hsl ⟨ht, hr⟩ (.inr (hne r)),
      hfr2.otherMHBank 2 (by decide)]
  have hpb0 : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
      (sub3 e.succ).hcomAnd.hcom.bank 0 = (sub1 e.succ).hcomAnd.hcom.bank 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have h := hfr2.otherPairBank 0 (by simp [pairRoleOf_1_0])
      rw [findPair_1_0] at h
      exact (congrArg (fun x => x.hcomAnd.hcom.bank 0) hsub3_e01).trans h
    · have h := hfr3.otherPairBank 0 (by simp [pairRoleOf_2_0])
      rw [findPair_2_0] at h
      exact h.trans (congrArg (fun x => x.hcomAnd.hcom.bank 0) hsub2_e02)
  have hpb1 : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
      ∀ sl : AuthGMWPairSlot, sl.inBounds κ → (∀ r, sl ≠ .mask (.sacMask t) r) →
      ((sub3 e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 sl) =
        ((sub1 e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 sl) := by
    intro e he sl hsl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have h := hfr2.pairBitsOther (mpGMWPairSlot κ 2 sl) fun r hr =>
        pairSlot_ne hsl ⟨ht, hr⟩ (.inr (hne r))
      rw [findPair_1_0, pairRoleOf_1_0] at h
      rw [hsub3_e01, h]
    · have h := hfr3.pairBitsOther (mpGMWPairSlot κ 2 sl) fun r hr =>
        pairSlot_ne hsl ⟨ht, hr⟩ (.inr (hne r))
      rw [findPair_2_0, pairRoleOf_2_0] at h
      rw [h, hsub2_e02]
  have hpm : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
      (sub3 e.succ).mulSlots = (sub1 e.succ).mulSlots := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have h := hfr2.pairMulEq
      rw [findPair_1_0] at h
      exact (congrArg HComMulState.mulSlots hsub3_e01).trans h
    · have h := hfr3.pairMulEq
      rw [findPair_2_0] at h
      exact h.trans (congrArg HComMulState.mulSlots hsub2_e02)
  refine ⟨hb3, hp0.symm ▸ hpre.p0Sac, fun s hs r hr => ?_,
    ⟨hmb0.symm ▸ hpre.mhMask.1,
      (hmb1 (.sacMask t) ht (fun r => by simp)).trans hpre.mhMask.2.1,
      (hmb2 (.sacMask t) ht (fun r => by simp)).trans hpre.mhMask.2.2⟩,
    fun i => ?_, fun e he => ?_⟩
  · fin_cases s
    · exact absurd rfl hs
    · simp [hp3', hp2', show r ≤ κ by omega]
    · simp [hp3', show r ≤ κ by omega]
  · fin_cases i
    · exact hmb0.symm ▸ hpre.mhFr 0
    · exact ⟨(hmb1 (.sacProd t) ht (fun r => by simp)).trans (hpre.mhFr 1).1,
        (hmb1 (.sacCoin t) ht (fun r => by simp)).trans (hpre.mhFr 1).2⟩
    · exact ⟨(hmb2 (.sacProd t) ht (fun r => by simp)).trans (hpre.mhFr 2).1,
        (hmb2 (.sacCoin t) ht (fun r => by simp)).trans (hpre.mhFr 2).2⟩
  · have hp := hpre.pairT e he
    refine ⟨hpb0 e he |>.symm ▸ hp.1,
      (hpb1 e he (.sacMask t) ht (fun r => by simp)).trans hp.2.1, fun r => ?_,
      hpm e he |>.symm ▸ hp.2.2.2.2.1, hpm e he |>.symm ▸ hp.2.2.2.2.2⟩
    fin_cases r
    · exact hpb0 e he |>.symm ▸ hp.2.2.2.1 0
    · exact ⟨(hpb1 e he (.sacMulAY t) ht (fun r => by simp)).trans (hp.2.2.2.1 1).1,
        (hpb1 e he (.sacMulYA t) ht (fun r => by simp)).trans (hp.2.2.2.1 1).2⟩

/-- One sacrifice-round `fHComMul` multiplication on edge `e ∈ {e01, e02}` at round `t`: the
colluding party holds role `1`, so the honest party-`0` share is `vA && vB` and the corrupt one is
`false`; `CollusionInv t (t + 1)` is preserved and only slot `sp.idU = sp.idV` and session
`mpGMWMulId κ 2 m` of edge `e` change. -/
private theorem runs_sacMul {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b : Bool} (e : Fin (pairCount 3))
    (he : e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))))
    (m : AuthGMWMulId) (sp : MulSpec)
    (hm : (m = .sacAY t ∧ sp = mpGMWSpecSacAY κ 2 1 t) ∨
      (m = .sacYA t ∧ sp = mpGMWSpecSacYA κ 2 1 t))
    (vA vB : Bool) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t (t + 1) st sub)
    (hslot : (sub e.succ).mulSlots (mpGMWMulId κ 2 m) = { req := fun _ => some sp })
    (hA : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idA = some vA)
    (hB : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idB = some vB)
    (hU : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idU = none)
    (hV : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idV = none) :
    AuthGMWRunsUnit cap κ C12 st sub (authGMWEnvRunMul e (mpGMWMulId κ 2 m)) fun st' sub' =>
      st' = st ∧ CollusionInv cap κ a b t (t + 1) st sub' ∧
      (∀ j : Fin (pairCount 3 + 1), j ≠ e.succ → sub' j = sub j) ∧
      (∀ (r : Fin 2) (sl : ℕ), sl ≠ sp.idU → sl ≠ sp.idV →
        ((sub' e.succ).hcomAnd.hcom.bank r).bits sl =
          ((sub e.succ).hcomAnd.hcom.bank r).bits sl) ∧
      (∀ mId, mId ≠ mpGMWMulId κ 2 m → (sub' e.succ).mulSlots mId = (sub e.succ).mulSlots mId) ∧
      ((sub' e.succ).mulSlots (mpGMWMulId κ 2 m)).delivered 0 = true ∧
      ((sub' e.succ).mulSlots (mpGMWMulId κ 2 m)).shares = some (vA && vB, false) := by
  have hw2 : 2 < cap κ := by omega
  have hmB : m.inBounds κ := by
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ht
    · exact ht
  have hcor : (sub e.succ).corrupt = {1} := by
    rw [hinv.wf.pairCor]
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact pairCorrupt_e01_C12
    · exact pairCorrupt_e02_C12
  intro k p hk
  refine runs_authGMWRunMul e _ sp vA vB hinv.wf
    (by simpa [authGMWPairCap] using mpGMWMulId_lt (mid := m) hw2 hmB)
    (by rw [hslot]) (by rw [hslot]) (by rw [hslot]) (by rw [hslot]) (by rw [hslot])
    (by rw [hslot]) (by rw [hslot]) hA hB hU hV k p ?_
  rintro st' sub' ⟨rfl, hwf', hoth, u, v, -, hcu, heq⟩
  obtain ⟨rfl, rfl⟩ := hcu hcor
  refine hk st' sub' ⟨rfl, hinv.of_pairMul ht e m sp _ _ hm hwf' hoth heq, hoth, ?_, ?_, ?_, ?_⟩
  · intro r sl hU' hV'
    rw [heq]
    fin_cases r <;> simp [HComMulState.setBankBit, HComMulState.setMul, hU', hV']
  · intro mId hne
    rw [heq]
    simp [HComMulState.setBankBit, HComMulState.setMul, hne]
  · rw [heq]
    simp [HComMulState.setBankBit, HComMulState.setMul]
  · rw [heq]
    simp [HComMulState.setBankBit, HComMulState.setMul]

/-- The two sacrifice-round `fHComMul` multiplications (`sacAY t`, then `sacYA t`) on one edge
`e ∈ {e01, e02}` whose colluding endpoint holds role `1`. -/
private theorem runs_sacMulPair {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b : Bool} (e : Fin (pairCount 3))
    (he : e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3)))) (vA vB : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t (t + 1) st sub)
    (hAY : (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
      { req := fun _ => some (mpGMWSpecSacAY κ 2 1 t) })
    (hYA : (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
      { req := fun _ => some (mpGMWSpecSacYA κ 2 1 t) })
    (hM0 : ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some vA)
    (hS1 : ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some vB)
    (hS0 : ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false)
    (hM1 : ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some false)
    (hF : ∀ r : Fin 2,
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none) :
    AuthGMWRunsUnit cap κ C12 st sub (do
      let _ ← authGMWEnvRunMul e (mpGMWMulId κ 2 (.sacAY t))
      authGMWEnvRunMul e (mpGMWMulId κ 2 (.sacYA t))) fun st' sub' =>
      st' = st ∧ CollusionInv cap κ a b t (t + 1) st sub' ∧
      (∀ j : Fin (pairCount 3 + 1), j ≠ e.succ → sub' j = sub j) ∧
      ((sub' e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).delivered 0 = true ∧
      ((sub' e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).shares = some (vA && vB, false) ∧
      ((sub' e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).delivered 0 = true ∧
      ((sub' e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).shares = some (false, false) := by
  have hneYA : mpGMWMulId κ 2 (.sacYA t) ≠ mpGMWMulId κ 2 (.sacAY t) :=
    mulId_ne ht ht (.inr (by simp))
  have hneUV : mpGMWPairSlot κ 2 (.sacMulYA t) ≠ mpGMWPairSlot κ 2 (.sacMulAY t) :=
    pairSlot_ne ht ht (.inr (by simp))
  have hneM : mpGMWPairSlot κ 1 .share ≠ mpGMWPairSlot κ 2 (.sacMulAY t) :=
    pairSlot_ne trivial ht (.inl (by decide))
  have hneMk : mpGMWPairSlot κ 2 (.sacMask t) ≠ mpGMWPairSlot κ 2 (.sacMulAY t) :=
    pairSlot_ne ht ht (.inr (by simp))
  refine AuthGMWRunsUnit.bind (runs_sacMul hcap ht e he (.sacAY t) _ (.inl ⟨rfl, rfl⟩) vA vB
    hinv hAY hM0 hS1 (hF 0).1 (hF 1).1)
    fun st1 sub1 ⟨hst1, hb1, hoth1, hbit1, hmul1, hd1, hs1⟩ => ?_
  subst hst1
  refine runsUnit_mono (runs_sacMul hcap ht e he (.sacYA t) _ (.inr ⟨rfl, rfl⟩) false false
    hb1 (by rw [hmul1 _ hneYA]; exact hYA)
    (by rw [hbit1 0 (mpGMWSpecSacYA κ 2 1 t).idA hneM hneM]; exact hS0)
    (by rw [hbit1 1 (mpGMWSpecSacYA κ 2 1 t).idB hneMk hneMk]; exact hM1)
    (by rw [hbit1 0 (mpGMWSpecSacYA κ 2 1 t).idU hneUV hneUV]; exact (hF 0).2)
    (by rw [hbit1 1 (mpGMWSpecSacYA κ 2 1 t).idV hneUV hneUV]; exact (hF 1).2))
    fun st2 sub2 ⟨hst2, hb2, hoth2, _, hmul2, hd2, hs2⟩ => ?_
  subst hst2
  refine ⟨rfl, hb2, fun j hj => (hoth2 j hj).trans (hoth1 j hj), ?_, ?_, hd2, by simpa using hs2⟩
  · rw [hmul2 _ hneYA.symm]
    exact hd1
  · rw [hmul2 _ hneYA.symm]
    exact hs1

/-- The four sacrifice-round `fHComMul` multiplications of `envCollusionSacPrep2`. -/
private theorem runs_envCollusionSacMuls {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ)
    (ht : t < κ + 1) {a b a0 : Bool} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hinv : SacPrep1Inv cap κ a b t a0 st sub) :
    AuthGMWRunsUnit cap κ C12 st sub ((do
      let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacAY t))
      authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacYA t))) >>= fun _ => do
      let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacAY t))
      authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacYA t))) fun st' sub' =>
      st' = st ∧ CollusionInv cap κ a b t (t + 1) st sub' ∧ sub' 0 = sub 0 ∧
      ((sub' authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).delivered 0 = true ∧
      ((sub' authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).shares =
        some (a0 && b, false) ∧
      ((sub' authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).delivered 0 = true ∧
      ((sub' authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).shares =
        some (false, false) ∧
      ((sub' authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).delivered 0 = true ∧
      ((sub' authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).shares =
        some (a0 && false, false) ∧
      ((sub' authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).delivered 0 = true ∧
      ((sub' authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).shares =
        some (false, false) := by
  have h1 := hinv.pairT authGMWE01 (by decide)
  have h2 := hinv.pairT authGMWE02 (by decide)
  have hne12 : authGMWE01.succ ≠ authGMWE02.succ := Fin.succ_injective _ |>.ne e01_ne_e02
  refine AuthGMWRunsUnit.bind (runs_sacMulPair hcap ht authGMWE01 (by decide) a0 b hinv.base
    h1.2.2.2.1 h1.2.2.2.2 h1.1 hinv.base.e01State.2.1 hinv.base.e01State.1 h1.2.1 h1.2.2.1)
    fun st1 sub1 ⟨hst1, hb1, hoth1, hd1, hs1, hd2, hs2⟩ => ?_
  subst hst1
  have hs1e02 : sub1 authGMWE02.succ = sub authGMWE02.succ := hoth1 _ hne12.symm
  refine runsUnit_mono (runs_sacMulPair hcap ht authGMWE02 (by decide) a0 false hb1
    (by rw [hs1e02]; exact h2.2.2.2.1) (by rw [hs1e02]; exact h2.2.2.2.2)
    (by rw [hs1e02]; exact h2.1) (by rw [hs1e02]; exact hinv.base.e02State.2.1)
    (by rw [hs1e02]; exact hinv.base.e02State.1) (by rw [hs1e02]; exact h2.2.1)
    (by rw [hs1e02]; exact h2.2.2.1))
    fun st2 sub2 ⟨hst2, hb2, hoth2, hd3, hs3, hd4, hs4⟩ => ?_
  subst hst2
  have hs2e01 : sub2 authGMWE01.succ = sub1 authGMWE01.succ := hoth2 _ hne12
  refine ⟨rfl, hb2, ?_, ?_, ?_, ?_, ?_, hd3, hs3, hd4, hs4⟩
  · rw [hoth2 0 (Fin.succ_ne_zero _).symm, hoth1 0 (Fin.succ_ne_zero _).symm]
  · rw [hs2e01]
    exact hd1
  · rw [hs2e01]
    exact hs1
  · rw [hs2e01]
    exact hd2
  · rw [hs2e01]
    exact hs2

/-- Deliver one `fMultiHCom` commitment slot from sender `s ≠ 0` to verifier `0`. -/
private theorem step_deliverSac {cap : ℕ → ℕ} {κ : ℕ} {s : Fin 3} (hs : s ≠ 0) {id : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} {M : MultiHComState 3}
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hnab : (M.bank s).aborted = false) (hbit : ((M.bank s).bits id).isSome = true)
    (h : ∀ r, AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 (mhUpdBank M s fun bk =>
      { bk with comDelivered := Function.update bk.comDelivered (id, 0) true })) (f r) P) :
    AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 M)
      (authGMWEnvMHBack (.deliverCommit s id 0) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ _ _) ?_
  rw [authGMWUpdSub0_zero, mh_stepBackdoor_deliverCommit M s 0 id hs.symm hnab hbit,
    authGMWUpdSub0_idem]
  exact h _

/-- Sacrifice-round product commit and `fMultiHCom` delivery tail of `envCollusionSacPrep2`. -/
private theorem runs_envCollusionSacProd {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ)
    (ht : t < κ + 1) {a b a0 : Bool} (cCor : Bool) {st : AuthGMWHybridState 3}
    {sub0 sub : AuthGMWSubState 3 cap κ C12} (hinv : SacPrep1Inv cap κ a b t a0 st sub0)
    (hb : CollusionInv cap κ a b t (t + 1) st sub) (h0 : sub 0 = sub0 0)
    (hAY1 : ((sub authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).delivered 0 = true ∧
      ((sub authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).shares =
        some (a0 && b, false))
    (hYA1 : ((sub authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).delivered 0 = true ∧
      ((sub authGMWE01.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).shares = some (false, false))
    (hAY2 : ((sub authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).delivered 0 = true ∧
      ((sub authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).shares =
        some (a0 && false, false))
    (hYA2 : ((sub authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).delivered 0 = true ∧
      ((sub authGMWE02.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).shares =
        some (false, false)) :
    AuthGMWRunsUnit cap κ C12 st sub (do
      let _ ← authGMWEnvN (.sacFinishProd 0 2 t)
      let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.sacProd t)) cCor)
      let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.sacProd t)) false)
      let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 .share) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacMask t)) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacProd t)) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 .share) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacMask t)) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacProd t)) 0)
      pure ()) fun st' sub' => SacPrep2Inv cap κ a b t a0 cCor st' sub' := by
  have hw2 : 2 < cap κ := by omega
  have hMP : mpGMWMultiSlot 3 κ 2 (.sacMask t) ≠ mpGMWMultiSlot 3 κ 2 (.sacProd t) :=
    mhSlot_ne ht ht (.inr (by simp))
  have hShP : mpGMWMultiSlot 3 κ 2 .share ≠ mpGMWMultiSlot 3 κ 2 (.sacProd t) :=
    mhSlot_ne trivial ht (.inr (by simp))
  have hShM : mpGMWMultiSlot 3 κ 2 .share ≠ mpGMWMultiSlot 3 κ 2 (.sacMask t) :=
    mhSlot_ne trivial ht (.inr (by simp))
  have hmM : ∀ i : Fin 3, ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) =
      ((sub0 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) := fun i => by rw [h0]
  have hmF : ∀ i : Fin 3, ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
      ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none := fun i => by
    rw [h0]
    exact hinv.mhFreshT i
  have hlt : mpGMWMultiSlot 3 κ 2 (.sacProd t) < authGMWMultiCap 3 cap κ := by
    simpa [authGMWMultiCap] using mpGMWMultiSlot_lt (n := 3) (sl := .sacProd t) hw2 ht
  have hS := closeEval_sacFinishProd (0 : Fin 3) 2 0 1 t (a0 && b) false false false (a0 && false)
    false false false hb.wf zero_notMem_C12 hw2 ht hb.p0Ab hinv.p0Sac.1 hinv.p0Sac.2.2.1 hb.p0Cmd2
    (hmF 0).1
    (by
      dsimp only
      rw [findPair_0_peerA3, pairRoleOf_0_peerA3]
      exact ⟨hAY1.1, hAY1.2, hYA1.1, hYA1.2⟩)
    (by
      dsimp only
      rw [findPair_0_peerB3, pairRoleOf_0_peerB3]
      exact ⟨hAY2.1, hAY2.2, hYA2.1, hYA2.2⟩)
  dsimp only at hS
  refine AuthGMWRunsUnit.step_pure hS ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt one_mem_C12 _ _ _) ?_
  rw [authGMWUpdSub0_zero, mh_stepInput_commit _ 1 _ cCor
    (by simpa [mhUpdBank, hb.wf.mhCap] using hlt) (by simp [mhUpdBank, (hmF 1).1])]
  dsimp only
  rw [authGMWUpdSub0_idem]
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt two_mem_C12 _ _ _) ?_
  rw [authGMWUpdSub0_zero, mh_stepInput_commit _ 2 _ false
    (by simpa [mhUpdBank, hb.wf.mhCap] using hlt) (by simp [mhUpdBank, (hmF 2).1])]
  dsimp only
  rw [authGMWUpdSub0_idem]
  refine step_deliverSac (by decide : (1 : Fin 3) ≠ 0) (by simp [mhUpdBank, hb.wf.mhNab])
    (by simp [mhUpdBank, hShP, hb.mhSh1.2.2]) fun _ => ?_
  refine step_deliverSac (by decide : (1 : Fin 3) ≠ 0) (by simp [mhUpdBank, hb.wf.mhNab])
    (by simp [mhUpdBank, hMP, hmM, hinv.mhMask.2.1]) fun _ => ?_
  refine step_deliverSac (by decide : (1 : Fin 3) ≠ 0) (by simp [mhUpdBank, hb.wf.mhNab])
    (by simp [mhUpdBank]) fun _ => ?_
  refine step_deliverSac (by decide : (2 : Fin 3) ≠ 0) (by simp [mhUpdBank, hb.wf.mhNab])
    (by simp [mhUpdBank, hShP, hb.mhSh2.2.2]) fun _ => ?_
  refine step_deliverSac (by decide : (2 : Fin 3) ≠ 0) (by simp [mhUpdBank, hb.wf.mhNab])
    (by simp [mhUpdBank, hMP, hmM, hinv.mhMask.2.2]) fun _ => ?_
  refine step_deliverSac (by decide : (2 : Fin 3) ≠ 0) (by simp [mhUpdBank, hb.wf.mhNab])
    (by simp [mhUpdBank]) fun _ => ?_
  refine runsUnit_pure_of_eq fun st1 sub1 hst1 hsub1 => ?_
  have hCP : mpGMWMultiSlot 3 κ 2 (.sacCoin t) ≠ mpGMWMultiSlot 3 κ 2 (.sacProd t) :=
    mhSlot_ne ht ht (.inr (by simp))
  have hwf1 : AuthGMWSubWF cap κ C12 sub1 := by
    rw [hsub1]
    refine authGMWSubWF_upd0 hb.wf (fun i => ?_) (fun i => ?_)
    · fin_cases i <;> simp [mhUpdBank, hb.wf.mhCap]
    · fin_cases i <;> simp [mhUpdBank, hb.wf.mhNab]
  have hbits : ∀ (i : Fin 3) (w : ℕ) (sl : AuthGMWMultiSlot 3), sl.inBounds κ →
      (w ≠ 2 ∨ (sl ≠ .sacMask t ∧ sl ≠ .sacProd t ∧ sl ≠ .sacCoin t)) →
      ((sub1 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) =
        ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) := fun i w sl hsl hne => by
    have hne' := mhSlot_ne (s₂ := .sacProd t) hsl ht (hne.imp id fun h => h.2.1)
    rw [hsub1, authGMWUpdSub0_zero]
    fin_cases i <;> simp [mhUpdBank, hne']
  refine ⟨hb.of_mhRoundT hwf1 (fun e => by rw [hsub1, authGMWUpdSub0_succ]) ?_ ?_ hbits ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hst1]
    refine ⟨by simp [AuthGMWHybridState.updParty], by simp [AuthGMWHybridState.updParty],
      by simp [AuthGMWHybridState.updParty], by simp [AuthGMWHybridState.updParty],
      by simp [AuthGMWHybridState.updParty], by simp [AuthGMWHybridState.updParty],
      by simp [AuthGMWHybridState.updParty], fun t' ht' => ?_⟩
    have hne : (2, t') ≠ (2, t) := fun h => ht' (Prod.mk.inj h).2
    simp [AuthGMWHybridState.updParty, Function.update_of_ne hne]
  · rw [hst1]
    rfl
  · intro j _
    rw [hsub1, authGMWUpdSub0_zero]
    fin_cases j <;> simp [mhUpdBank]
  · rw [hst1]
    simp [AuthGMWHybridState.updParty, hinv.p0Sac.1, hinv.p0Sac.2.1, hinv.p0Sac.2.2.2.1,
      hinv.p0Sac.2.2.2.2.1, hinv.p0Sac.2.2.2.2.2.1, hinv.p0Sac.2.2.2.2.2.2.1,
      hinv.p0Sac.2.2.2.2.2.2.2, hb.p0Sh1, pairRoleOf_0_peerA3, pairRoleOf_0_peerB3]
  · intro s hs r hr
    rw [hst1]
    simpa [AuthGMWHybridState.updParty] using hinv.p0SyncSac s hs r hr
  · rw [hsub1, authGMWUpdSub0_zero]
    refine ⟨by simp [mhUpdBank, hMP, hmM, hinv.mhMask.1],
      by simp [mhUpdBank, hMP, hmM, hinv.mhMask.2.1],
      by simp [mhUpdBank, hMP, hmM, hinv.mhMask.2.2],
      by simp [mhUpdBank, hinv.p0Sac.2.1, hb.p0Sh1, pairRoleOf_0_peerA3, pairRoleOf_0_peerB3],
      by simp [mhUpdBank], by simp [mhUpdBank], fun i => ?_⟩
    fin_cases i <;> simp [mhUpdBank, hCP, (hmF 0).2, (hmF 1).2, (hmF 2).2]
  · intro s hs
    rw [hsub1, authGMWUpdSub0_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp [mhUpdBank, hMP, hShP, hShM]
    · simp [mhUpdBank, hMP, hShP, hShM]

/-- `envCollusionSacPrep2 κ t cCor` drives `SacPrep1Inv` into `SacPrep2Inv`. -/
theorem runs_envCollusionSacPrep2 {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ)
    (ht : t < κ + 1) {a b a0 : Bool} (cCor : Bool) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hinv : SacPrep1Inv cap κ a b t a0 st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envCollusionSacPrep2 κ t cCor) fun st' sub' =>
      SacPrep2Inv cap κ a b t a0 cCor st' sub' := by
  have hre : envCollusionSacPrep2 κ t cCor = (((do
      let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacAY t))
      authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacYA t))) >>= fun _ => do
      let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacAY t))
      authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacYA t))) >>= fun _ => do
      let _ ← authGMWEnvN (.sacFinishProd 0 2 t)
      let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.sacProd t)) cCor)
      let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.sacProd t)) false)
      let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 .share) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacMask t)) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacProd t)) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 .share) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacMask t)) 0)
      let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacProd t)) 0)
      pure ()) := by
    unfold envCollusionSacPrep2
    simp only [bind_assoc]
  rw [hre]
  refine AuthGMWRunsUnit.bind (runs_envCollusionSacMuls hcap ht hinv)
    fun st' sub' ⟨hst, hb, h0, hd1, hs1, hd2, hs2, hd3, hs3, hd4, hs4⟩ => ?_
  subst hst
  exact runs_envCollusionSacProd hcap ht cCor hinv hb h0 ⟨hd1, hs1⟩ ⟨hd2, hs2⟩ ⟨hd3, hs3⟩
    ⟨hd4, hs4⟩

end Cslib.Crypto.Protocols.UC

end
