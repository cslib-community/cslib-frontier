/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Machine

import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.DCLSerialize
import Mathlib.Tactic.Ring

/-!
# Multi-tape TM simulation and tape cleanup (`UniformAC0Converse`)

This module verifies Phase 4b and the full Phase 4 contract of `ac0Machine` (`dcl_run`,
`dcl_run_bnd`): simulating the deterministic linear-time multi-tape TM deciding
`ac0DirectConnectionLanguage C` while bracketing visited work-tape cells on `tVis`, then cleaning
`tIn`, `tBnd`, and all `tWork`/`tVis` tapes back to blank while dispatching `ac0ReturnCont`.
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Complexity.RandomAccessAltMachine Cslib.Encoding
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean.UniformAC0Converse

/-! ### Phase 4b: Multi-tape TM simulation and work/input tape cleanup -/

private def visInterval (L R : ℤ) (z : ℤ) : Option Bool :=
  if L ≤ z ∧ z ≤ R then some (if z = 0 then false else true) else none

private theorem visInterval_extend {L R p : ℤ} (hL : L ≤ 0) (hR : 0 ≤ R)
    (hp1 : L - 1 ≤ p) (hp2 : p ≤ R + 1) :
    (if ((visInterval L R) p).isSome then visInterval L R
     else Function.update (visInterval L R) p (some true)) =
      visInterval (min L p) (max R p) := by
  by_cases hp : L ≤ p ∧ p ≤ R
  · simp only [visInterval, hp, and_self, ↓reduceIte, Option.isSome_some,
      min_eq_left hp.1, max_eq_left hp.2]
  · have hnone : (visInterval L R p).isSome = false := by
      simp only [visInterval, hp, ↓reduceIte, Option.isSome_none]
    have hpne0 : p ≠ 0 := by omega
    rw [hnone]
    funext z
    by_cases hz : z = p
    · subst hz
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, visInterval,
        show min L z ≤ z ∧ z ≤ max R z by omega, and_self, hpne0]
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hz, visInterval]
      split_ifs with h1 h2 <;> first | rfl | omega

private def OpenVisTape (L R : ℤ) (tW tV : ℤ → Option Bool) (pW pV : ℤ) : Prop :=
  L ≤ 0 ∧ 0 ≤ R ∧ pV = pW ∧ L - 1 ≤ pW ∧ pW ≤ R + 1 ∧
  tV = visInterval L R ∧ ∀ z, ¬ (L ≤ z ∧ z ≤ R) → tW z = none

private def ClosedVisTape (L R : ℤ) (tW tV : ℤ → Option Bool) (pW pV : ℤ) : Prop :=
  L ≤ 0 ∧ 0 ≤ R ∧ pV = pW ∧ L ≤ pW ∧ pW ≤ R ∧
  tV = visInterval L R ∧ ∀ z, ¬ (L ≤ z ∧ z ≤ R) → tW z = none

private theorem getLastD_snoc {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l generalizing d with
  | nil => rfl
  | cons a t ih =>
    rw [List.cons_append, List.getLastD_cons]
    exact ih a

private def SimInv {kTM : ℕ} {StateTM : Type} {enc : List Bool}
    (cfg : Turing.Cfg kTM Bool StateTM enc) (out : Bool) (B : ℤ) (ts : TapeState kTM) : Prop :=
  ts.tIn = wordTape enc ∧ ts.pIn = (cfg.inputPos.val : ℤ) ∧
  ts.tBnd = simTapeBnd enc.length ∧ ts.pBnd = (cfg.inputPos.val : ℤ) ∧
  out = cfg.output.getLastD false ∧
  ∀ i : Fin kTM, ∃ L R : ℤ, -B ≤ L ∧ R ≤ B ∧
    ts.tWork i = cfg.workTapes i ∧ ts.pWork i = cfg.workTapePos i ∧
    OpenVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)

private def simTapeState {kTM : ℕ} (ts0 : TapeState kTM) (pIn : ℤ)
    (tWork : Fin kTM → ℤ → Option Bool) (pWork : Fin kTM → ℤ)
    (tVis : Fin kTM → ℤ → Option Bool) (pVis : Fin kTM → ℤ) : TapeState kTM :=
  { ts0 with pIn := pIn, pBnd := pIn, tWork := tWork, pWork := pWork, tVis := tVis, pVis := pVis }

private theorem simTapeState_apply {kTM : ℕ} {State : Type} (ts0 : TapeState kTM)
    (pIn : ℤ) (tWork : Fin kTM → ℤ → Option Bool) (pWork : Fin kTM → ℤ)
    (tVis : Fin kTM → ℤ → Option Bool) (pVis : Fin kTM → ℤ)
    (qNext : State) (iDir : SignType)
    (wW : Fin kTM → Option (Option Bool)) (dW : Fin kTM → SignType)
    (wV : Fin kTM → Option (Option Bool)) (dV : Fin kTM → SignType) :
    (simTapeState ts0 pIn tWork pWork tVis pVis).applyAct
      { next := qNext, dIn := iDir, dBnd := iDir,
        wWork := wW, dWork := dW, wVis := wV, dVis := dV } =
      simTapeState ts0 (pIn + (iDir : ℤ))
        (fun i => updTape (tWork i) (pWork i) (wW i)) (fun i => pWork i + (dW i : ℤ))
        (fun i => updTape (tVis i) (pVis i) (wV i)) (fun i => pVis i + (dV i : ℤ)) := by
  simp only [simTapeState, TapeState.applyAct, updTape, SignType.coe_zero, add_zero]

private theorem simInv_wordTape_eq_inputSymbol {kTM : ℕ} {StateTM : Type} {enc : List Bool}
    (cfg : Turing.Cfg kTM Bool StateTM enc) :
    wordTape enc (cfg.inputPos.val : ℤ) = cfg.inputSymbol := by
  by_cases h0 : cfg.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), h0, wordTape_none (by omega)]
  · by_cases h1 : cfg.inputPos.val = enc.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr h1), h1, wordTape_none (by omega)]
    · have hlt : cfg.inputPos.val - 1 < enc.length := by
        have := cfg.inputPos.isLt
        omega
      have hpos : cfg.inputPos.val = 1 + (cfg.inputPos.val - 1) := by omega
      have hposZ : (cfg.inputPos.val : ℤ) = 1 + ((cfg.inputPos.val - 1 : ℕ) : ℤ) := by omega
      rw [inputSymbolInner (cfg.inputPos.val - 1) hpos hlt]
      have hw := wordTape_at (w := enc) hlt
      rwa [← hposZ] at hw

private theorem simInv_iDir_eq {n : ℕ} (pos : Fin (n + 2)) (m : SignType) :
    ((if simTapeBnd n (pos.val : ℤ) = some false ∧ m = -1 then (0 : SignType)
      else if simTapeBnd n (pos.val : ℤ) = some true ∧ m = 1 then 0
      else m : SignType) : ℤ) =
      ((moveInputPos pos m).val : ℤ) - (pos.val : ℤ) := by
  rw [val_moveInputPos_eq]
  have hlt := pos.isLt
  have hcz : (SignType.zero : ℤ) = 0 := rfl
  have hcp : (SignType.pos : ℤ) = 1 := rfl
  have hcn : (SignType.neg : ℤ) = -1 := rfl
  cases m with
  | zero =>
    simp only [show (SignType.zero = -1) ↔ False by decide,
      show (SignType.zero = 1) ↔ False by decide, and_false, ↓reduceIte, hcz]
    omega
  | pos =>
    simp only [show (SignType.pos = -1) ↔ False by decide,
      show (SignType.pos = 1) ↔ True by decide, and_false, and_true, ↓reduceIte]
    by_cases h1 : pos.val = n + 1
    · have hsb : simTapeBnd n (pos.val : ℤ) = some true := by
        have hne : (n : ℤ) + 1 ≠ 0 := by omega
        have h1Z : (pos.val : ℤ) = (n : ℤ) + 1 := by omega
        simp only [simTapeBnd, hne, h1Z, ↓reduceIte]
      simp only [hsb, ↓reduceIte, SignType.coe_zero]
      omega
    · have hsb : simTapeBnd n (pos.val : ℤ) ≠ some true := by
        have h1Z : (pos.val : ℤ) ≠ (n : ℤ) + 1 := by omega
        by_cases h0 : (pos.val : ℤ) = 0
        · simp [simTapeBnd, h0]
        · simp [simTapeBnd, h1Z]
      simp only [hsb, ↓reduceIte, hcp]
      omega
  | neg =>
    simp only [show (SignType.neg = -1) ↔ True by decide,
      show (SignType.neg = 1) ↔ False by decide, and_true, and_false, ↓reduceIte]
    by_cases h0 : pos.val = 0
    · have hsb : simTapeBnd n (pos.val : ℤ) = some false := by simp [simTapeBnd, h0]
      simp only [hsb, ↓reduceIte, SignType.coe_zero]
      omega
    · have hsb : simTapeBnd n (pos.val : ℤ) ≠ some false := by
        have h0Z : (pos.val : ℤ) ≠ 0 := by omega
        by_cases h1 : (pos.val : ℤ) = (n : ℤ) + 1
        · have hne : (n : ℤ) + 1 ≠ 0 := by omega
          simp only [simTapeBnd, h1, hne, ↓reduceIte]
          decide
        · simp only [simTapeBnd, h0Z, h1, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
      simp only [hsb, ↓reduceIte, hcn]
      omega

private theorem dcl_sim_step_tape {kTM : ℕ} {StateTM : Type} {Kw Cw d : ℕ} {enc : List Bool}
    (act : Turing.Action kTM Bool StateTM) (cfg : Turing.Cfg kTM Bool StateTM enc)
    (B : ℤ) (ts : TapeState kTM) (a : TapeAct kTM (AC0State Kw Cw d kTM StateTM))
    (i : Fin kTM) (haW : a.wWork i = (act.workTapes i).1) (haDW : a.dWork i = (act.workTapes i).2)
    (haV : a.wVis i = if (ts.tVis i (ts.pVis i)).isSome then none else some (some true))
    (haDV : a.dVis i = (act.workTapes i).2)
    (hi : ∃ L R : ℤ, -B ≤ L ∧ R ≤ B ∧
      ts.tWork i = cfg.workTapes i ∧ ts.pWork i = cfg.workTapePos i ∧
      OpenVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)) :
    ∃ L R : ℤ, -(B + 1) ≤ L ∧ R ≤ B + 1 ∧
      (ts.applyAct a).tWork i = (act.apply cfg).workTapes i ∧
      (ts.applyAct a).pWork i = (act.apply cfg).workTapePos i ∧
      OpenVisTape L R ((ts.applyAct a).tWork i) ((ts.applyAct a).tVis i)
        ((ts.applyAct a).pWork i) ((ts.applyAct a).pVis i) := by
  obtain ⟨L, R, hLB, hRB, htw, hpw, hL0, h0R, hpv, hL1, hR1, htv, hnone⟩ := hi
  let p := ts.pWork i
  have hdm : -1 ≤ ((act.workTapes i).2 : ℤ) ∧ ((act.workTapes i).2 : ℤ) ≤ 1 := by
    rcases (act.workTapes i).2 with _ | _ | _ <;> decide
  have hp_next : (ts.applyAct a).pVis i = ts.pVis i + ((act.workTapes i).2 : ℤ) := by
    simp only [TapeState.applyAct, haDV]
  have hpW_next : (ts.applyAct a).pWork i = p + ((act.workTapes i).2 : ℤ) := by
    simp only [TapeState.applyAct, haDW, p]
  refine ⟨min L p, max R p, by omega, by omega, ?_, ?_, by omega, by omega, by omega,
    by omega, by omega, ?_, ?_⟩
  · funext z
    simp only [TapeState.applyAct, updTape, haW, Action.apply_workTapes_eq_ite, htw, hpw]
    rcases (act.workTapes i).1 with _ | s <;> split_ifs with hz <;> simp [hz]
  · simp only [TapeState.applyAct, Action.apply_workTapePos, haDW, hpw]
  · simp only [TapeState.applyAct, haV]
    rw [← visInterval_extend hL0 h0R hL1 hR1, htv, hpv]
    cases (visInterval L R p).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, updTape]
    · simp only [↓reduceIte, updTape]
  · intro z hz
    simp only [TapeState.applyAct, updTape, haW]
    rcases (act.workTapes i).1 with _ | s
    · exact hnone z fun ⟨h1, h2⟩ =>
        hz ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
    · dsimp only
      rw [Function.update_of_ne (fun hzp => hz ⟨le_trans (min_le_right _ _) hzp.ge,
        le_trans hzp.le (le_max_right _ _)⟩)]
      exact hnone z fun ⟨h1, h2⟩ =>
        hz ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩

private theorem dcl_sim_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} {enc : List Bool} (call : DCLCall d)
    (cfg : Turing.Cfg kTM Bool StateTM enc) (q : StateTM) (hq : cfg.state = some q)
    (out : Bool) (B : ℤ) (ts0 : TapeState kTM) (pIn : ℤ)
    (tWork : Fin kTM → ℤ → Option Bool) (pWork : Fin kTM → ℤ)
    (tVis : Fin kTM → ℤ → Option Bool) (pVis : Fin kTM → ℤ)
    (hinv : SimInv cfg out B (simTapeState ts0 pIn tWork pWork tVis pVis)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let ts := simTapeState ts0 pIn tWork pWork tVis pVis
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    let out' := act.output.getD out
    let nextPh := match act.state with | some q' => DCLPhase.sim q' out' | none => .markLast out'
    let iDir : SignType :=
      if ts.tBnd ts.pBnd = some false ∧ act.inputTape = -1 then 0
      else if ts.tBnd ts.pBnd = some true ∧ act.inputTape = 1 then 0
      else act.inputTape
    let ts' := simTapeState ts0 (pIn + (iDir : ℤ))
      (fun i => updTape (tWork i) (pWork i) (act.workTapes i).1)
      (fun i => pWork i + ((act.workTapes i).2 : ℤ))
      (fun i => updTape (tVis i) (pVis i)
        (if (tVis i (pVis i)).isSome then none else some (some true)))
      (fun i => pVis i + ((act.workTapes i).2 : ℤ))
    (∀ b, M.next w b (ts.toCfg (.inr (.inr (.inr (call, .sim q out)))) st0) =
      ts'.toCfg (.inr (.inr (.inr (call, nextPh)))) (st0 + 1)) ∧
    SimInv (tm.step cfg) out' (B + 1) ts' := by
  intro M ts act out' nextPh iDir ts'
  obtain ⟨htIn, hpIn, htBnd, hpBnd, hout, hwork⟩ := hinv
  let a : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
    { next := .inr (.inr (.inr (call, nextPh))), dIn := iDir, dBnd := iDir,
      wWork := fun i => (act.workTapes i).1, dWork := fun i => (act.workTapes i).2,
      wVis := fun i => if (tVis i (pVis i)).isSome then none else some (some true),
      dVis := fun i => (act.workTapes i).2 }
  have hts' : ts.applyAct a = ts' :=
    simTapeState_apply ts0 pIn tWork pWork tVis pVis _ iDir _ _ _ _
  refine ⟨fun b => ?_, ?_⟩
  · have hstep := dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b ts call (.sim q out) st0 a
      (by
        have hinp : ts.tIn ts.pIn = cfg.inputSymbol :=
          htIn ▸ hpIn ▸ simInv_wordTape_eq_inputSymbol cfg
        have hws : (fun i => ts.tWork i (ts.pWork i)) = cfg.workTapeSymbols := by
          funext i
          obtain ⟨_, _, _, _, htw, hpw, _⟩ := hwork i
          rw [htw, hpw]
          rfl
        rw [dclFieldAct_sim]
        simp only [mkWork_tIn, mkWork_tBnd, mkWork_tWork, mkWork_tVis, hinp, hws]
        rfl)
    rwa [hts'] at hstep
  · rw [← hts', step_of_state hq]
    have hpos : (ts.pIn + (iDir : ℤ)) = ((moveInputPos cfg.inputPos act.inputTape).val : ℤ) := by
      have hid := simInv_iDir_eq cfg.inputPos act.inputTape
      dsimp only [iDir]
      rw [htBnd, hpBnd, hpIn]
      omega
    refine ⟨htIn, ?_, htBnd, ?_, ?_, fun i =>
      dcl_sim_step_tape act cfg B ts a i rfl rfl rfl rfl (hwork i)⟩
    · simp only [TapeState.applyAct, Action.apply_inputPos, a]
      exact hpos
    · dsimp only [act] at hpos
      simp only [TapeState.applyAct, Action.apply_inputPos, a]
      rw [hpBnd, ← hpIn]
      exact hpos
    · simp only [out', Action.apply_output, hout]
      cases act.output with
      | none => simp
      | some v => exact (getLastD_snoc cfg.output v false).symm

private theorem dcl_sim_upto {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} {enc : List Bool} (call : DCLCall d) (k : ℕ) (ts0 : TapeState kTM)
    (htIn : ts0.tIn = wordTape enc) (hpIn : ts0.pIn = 1)
    (htBnd : ts0.tBnd = simTapeBnd enc.length) (hpBnd : ts0.pBnd = 1)
    (htWork : ∀ i, ts0.tWork i = fun _ => none) (hpWork : ∀ i, ts0.pWork i = 0)
    (htVis : ∀ i, ts0.tVis i = visInterval 0 0) (hpVis : ∀ i, ts0.pVis i = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (∃ τ ≤ k, ∃ out pIn' tW' pW' tV' pV',
      let ts' := simTapeState ts0 pIn' tW' pW' tV' pV'
      (tm.runFrom (tm.initCfg enc) τ).state = none ∧
      DetRun call.isUniv M w τ
        (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .markLast out)))) (st0 + τ)) ∧
      SimInv (tm.runFrom (tm.initCfg enc) τ) out τ ts') ∨
    (∃ q out pIn' tW' pW' tV' pV',
      let ts' := simTapeState ts0 pIn' tW' pW' tV' pV'
      (tm.runFrom (tm.initCfg enc) k).state = some q ∧
      DetRun call.isUniv M w k
        (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .sim q out)))) (st0 + k)) ∧
      SimInv (tm.runFrom (tm.initCfg enc) k) out k ts') := by
  intro M
  have hts0 : simTapeState ts0 1 ts0.tWork ts0.pWork ts0.tVis ts0.pVis = ts0 := by
    apply TapeState.ext <;> simp only [simTapeState, hpIn, hpBnd]
  induction k with
  | zero =>
    refine Or.inr ⟨tm.q₀, false, 1, ts0.tWork, ts0.pWork, ts0.tVis, ts0.pVis, rfl, ?_, ?_⟩
    · rw [hts0]
      exact DetRun.rfl call.isUniv M w _
    · rw [hts0]
      refine ⟨htIn, by simp [MultiTapeTM.runFrom, hpIn], htBnd,
        by simp [MultiTapeTM.runFrom, hpBnd], rfl, fun i => ?_⟩
      have hpwi := hpWork i
      exact ⟨0, 0, by omega, by omega, htWork i, hpwi, by omega, by omega,
        by rw [hpVis i, hpwi], by omega, by omega, htVis i, fun z _ => by rw [htWork i]⟩
  | succ k ih =>
    rcases ih with ⟨τ, hτ, out, pIn', tW', pW', tV', pV', hhalt, hrun, hinv⟩ |
        ⟨q, out, pIn', tW', pW', tV', pV', hq, hrun, hinv⟩
    · exact Or.inl ⟨τ, Nat.le_succ_of_le hτ, out, pIn', tW', pW', tV', pV', hhalt, hrun, hinv⟩
    · obtain ⟨hstep, hinv'⟩ := dcl_sim_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos
        (st0 := st0 + k) call _ q hq out k ts0 pIn' tW' pW' tV' pV' hinv
      have hrun' := hrun.trans (DetRun.single call.isUniv M w rfl hstep) rfl
      have hstep_cfg : tm.step (tm.runFrom (tm.initCfg enc) k) =
          tm.runFrom (tm.initCfg enc) (k + 1) := by
        simp only [MultiTapeTM.runFrom, ← Nat.succ_eq_add_one, Function.iterate_succ_apply']
      rw [hstep_cfg] at hinv'
      have hst' : (tm.runFrom (tm.initCfg enc) (k + 1)).state =
          (tm.tr q (tm.runFrom (tm.initCfg enc) k).inputSymbol
            (tm.runFrom (tm.initCfg enc) k).workTapeSymbols).state := by
        rw [← hstep_cfg, step_of_state hq, Action.apply_state]
      cases hns : (tm.tr q (tm.runFrom (tm.initCfg enc) k).inputSymbol
          (tm.runFrom (tm.initCfg enc) k).workTapeSymbols).state with
      | none =>
        simp only [hns] at hst' hrun'
        exact Or.inl ⟨k + 1, le_rfl, _, _, _, _, _, _, hst', hrun',
          by simpa only [Nat.cast_add, Nat.cast_one] using hinv'⟩
      | some q' =>
        simp only [hns] at hst' hrun'
        exact Or.inr ⟨q', _, _, _, _, _, _, hst', hrun',
          by simpa only [Nat.cast_add, Nat.cast_one] using hinv'⟩

private theorem dcl_vis_init :
    Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some false) = visInterval 0 0 := by
  funext z
  by_cases hz : z = 0
  · simp [visInterval, hz]
  · rw [Function.update_of_ne hz, visInterval]
    symm
    rw [ite_eq_right_iff]
    intro h
    omega

private def ClosedVisInv {kTM : ℕ} (ts : TapeState kTM) (B : ℕ) : Prop :=
  ∀ i : Fin kTM, ∃ L R : ℤ, -(B : ℤ) ≤ L ∧ R ≤ B ∧
    ClosedVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)

private theorem dcl_sim_markLast_vis {kTM : ℕ} {State : Type} (ts1 : TapeState kTM) (τ : ℕ)
    (nextQ : State)
    (hinv : ∀ i : Fin kTM, ∃ L R : ℤ, -(τ : ℤ) ≤ L ∧ R ≤ τ ∧
      OpenVisTape L R (ts1.tWork i) (ts1.tVis i) (ts1.pWork i) (ts1.pVis i)) :
    ClosedVisInv (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) })
      (τ + 1) := by
  intro i
  obtain ⟨L, R, hLB, hRB, hL0, h0R, hpv, hL1, hR1, htv, hnone⟩ := hinv i
  have hpW_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).pWork i =
      ts1.pWork i := by
    simp only [TapeState.applyAct, SignType.coe_zero, add_zero]
  have hpV_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).pVis i =
      ts1.pVis i := by
    simp only [TapeState.applyAct, SignType.coe_zero, add_zero]
  have htW_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).tWork i =
      ts1.tWork i := by
    simp only [TapeState.applyAct, updTape]
  refine ⟨min L (ts1.pWork i), max R (ts1.pWork i), by omega, by omega, by omega, by omega,
    hpV_eq ▸ hpW_eq ▸ hpv, hpW_eq ▸ min_le_right L (ts1.pWork i),
    hpW_eq ▸ le_max_right R (ts1.pWork i), ?_, ?_⟩
  · dsimp only [TapeState.applyAct]
    rw [← visInterval_extend hL0 h0R hL1 hR1, htv, hpv]
    cases (visInterval L R (ts1.pWork i)).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, updTape]
    · simp only [↓reduceIte, updTape]
  · intro z hz
    rw [htW_eq]
    exact hnone z fun ⟨h1, h2⟩ =>
      hz ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩

private theorem dcl_sim_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} {enc : List Bool} (call : DCLCall d)
    {out : Bool} {T Ssp : ℕ} (hcomp : tm.ComputesInTimeAndSpace enc [out] T Ssp)
    (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape enc) (hpIn : ts.pIn = 1)
    (htBnd : ts.tBnd = simTapeBnd enc.length) (hpBnd : ts.pBnd = 1)
    (htWork : ∀ i, ts.tWork i = fun _ => none) (hpWork : ∀ i, ts.pWork i = 0)
    (htVis : ∀ i, ts.tVis i = fun _ => none) (hpVis : ∀ i, ts.pVis i = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    ∃ τ ≤ T, ∃ pIn0 ≤ enc.length + 1, ∃ tW' pW' tV' pV',
      let ts' := simTapeState ts (pIn0 : ℤ) tW' pW' tV' pV'
      DetRun call.isUniv M w (τ + 2)
        (ts.toCfg (.inr (.inr (.inr (call, .startTM)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .cleanInR out)))) (st0 + (τ + 2))) ∧
      ClosedVisInv ts' (τ + 1) := by
  intro M
  let ts0 := ({ ts with tVis := fun _ => visInterval 0 0 } : TapeState kTM)
  have hstart : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .startTM)))) st0)
      (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) (st0 + 1)) := by
    refine DetRun.single call.isUniv M w rfl fun b => ?_
    rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b ts call .startTM st0
      { next := .inr (.inr (.inr (call, .sim tm.q₀ false))), wVis := fun _ => some (some false) }
      (dclFieldAct_startTM _ _ _)]
    simp only [ts0, TapeState.applyAct, updTape, htVis, hpVis, dcl_vis_init, SignType.coe_zero,
      add_zero]
    rw [show (fun _ : Fin kTM => (0 : ℤ)) = ts.pVis from funext fun i => (hpVis i).symm]
  have hup := dcl_sim_upto tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1) call T ts0
    htIn hpIn htBnd hpBnd htWork hpWork (fun _ => rfl) hpVis
  have hhaltT : (tm.runFrom (tm.initCfg enc) T).Halted := (hcomp.runFrom_of_le le_rfl).1
  rcases hup with ⟨τ, hτ, out', pIn', tW', pW', tV', pV', hhaltτ, hrun, hinv⟩ |
      ⟨q, _, _, _, _, _, _, hq, _⟩
  · have hout_eq : out' = out := by
      have hcfg := tm.runFrom_eq_of_halt (tm.initCfg enc) hτ hhaltτ
      rw [hinv.2.2.2.2.1, ← hcfg, (hcomp.runFrom_of_le le_rfl).2]
      rfl
    subst hout_eq
    let ts1 := simTapeState ts0 pIn' tW' pW' tV' pV'
    let aFin : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
      { next := .inr (.inr (.inr (call, .cleanInR out'))),
        wVis := fun i => if (tV' i (pV' i)).isSome then none else some (some true) }
    have hfin := DetRun.single call.isUniv M w rfl fun b =>
      dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b ts1 call (.markLast out') (st0 + 1 + τ)
        aFin (by
          rw [dclFieldAct_markLast]
          simp only [mkWork_tVis]
          rfl)
    have hpin_eq : pIn' = ((tm.runFrom (tm.initCfg enc) τ).inputPos.val : ℤ) := hinv.2.1
    have hts_end : ts1.applyAct aFin =
        simTapeState ts ((tm.runFrom (tm.initCfg enc) τ).inputPos.val : ℤ) tW' pW'
          (fun i => updTape (tV' i) (pV' i) (aFin.wVis i)) pV' := by
      apply TapeState.ext <;>
        simp only [ts1, ts0, simTapeState, TapeState.applyAct, aFin, updTape, SignType.coe_zero,
          add_zero, hpin_eq]
    have hvis := dcl_sim_markLast_vis ts1 τ
      (Sum.inr (Sum.inr (Sum.inr (call, DCLPhase.cleanInR out'))) : AC0State Kw Cw d kTM StateTM)
      (fun i =>
        let ⟨L, R, hL, hR, _, _, ho⟩ := hinv.2.2.2.2.2 i
        ⟨L, R, hL, hR, ho⟩)
    change ClosedVisInv (ts1.applyAct aFin) (τ + 1) at hvis
    rw [hts_end] at hfin hvis
    have hchain := (hstart.trans hrun rfl).trans hfin rfl
    refine ⟨τ, hτ, (tm.runFrom (tm.initCfg enc) τ).inputPos.val,
      Nat.lt_succ_iff.mp (tm.runFrom (tm.initCfg enc) τ).inputPos.isLt,
      tW', pW', (fun i => updTape (tV' i) (pV' i) (aFin.wVis i)), pV',
      by simpa only [Nat.add_assoc, show 1 + τ + 1 = τ + 2 by omega] using hchain, hvis⟩
  · exfalso
    change (tm.runFrom (tm.initCfg enc) T).state = none at hhaltT
    rw [hq] at hhaltT
    cases hhaltT

private theorem dcl_cleanInR_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (out : Bool)
    {p0 : ℕ} (hp0 : p0 ≤ enc.length + 1) (ts : TapeState kTM)
    (hpIn : ts.pIn = (p0 : ℤ))
    (htBnd : ts.tBnd = simTapeBnd enc.length) (hpBnd : ts.pBnd = (p0 : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let S := enc.length + 1 - p0 + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanInR out)))) st0)
      (({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanInL out)))) (st0 + S)) := by
  intro M S
  have hR0 : ({ ts with pIn := (p0 : ℤ) + (0 : ℕ), pBnd := (p0 : ℤ) + (0 : ℕ) } :
      TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [Nat.cast_zero, add_zero, hpIn, hpBnd]
  have hR := dcl_fwd_up tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.cleanInR out)
    (.inr (.inr (.inr (call, .cleanInL out))))
    (fun z => { ts with pIn := (p0 : ℤ) + z, pBnd := (p0 : ℤ) + z })
    (fun _ => .cleanInR out)
    ({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) })
    (enc.length + 1 - p0) st0 rfl
    (fun k hk b => by
      have hne : simTapeBnd enc.length ((p0 : ℤ) + k) ≠ some true := by
        by_cases hz : (p0 : ℤ) + k = 0 <;> simp [simTapeBnd, hz]
        omega
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanInR out))), dIn := 1, dBnd := 1 } (by
          rw [dclFieldAct_cleanInR]
          simp only [mkWork_tBnd, htBnd, hne, ↓reduceIte])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanInL out))),
          wBnd := some none, dIn := -1, dBnd := -1 } (by
          rw [dclFieldAct_cleanInR]
          simp only [mkWork_tBnd, htBnd,
            show (p0 : ℤ) + ((enc.length + 1 - p0 : ℕ) : ℤ) = (enc.length : ℤ) + 1 by omega,
            simTapeBnd, show (enc.length : ℤ) + 1 ≠ 0 by omega, ↓reduceIte])]
      have htBnd' : Function.update (simTapeBnd enc.length) (enc.length + 1 : ℤ) none =
          bndTape := by
        funext z
        by_cases hz : z = (enc.length : ℤ) + 1
        · simp [bndTape, hz, show (enc.length : ℤ) + 1 ≠ 0 by omega]
        · simp [bndTape, simTapeBnd, hz]
      have hpe : (p0 : ℤ) + ((enc.length + 1 - p0 : ℕ) : ℤ) = (enc.length + 1 : ℤ) := by omega
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        htBnd, hpe, htBnd', show (enc.length : ℤ) + 1 + -1 = (enc.length : ℤ) by omega,
        Nat.add_assoc])
  rwa [hR0] at hR

private theorem dcl_cleanInL_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (out : Bool) (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape enc) (hpIn : ts.pIn = (enc.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = (enc.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hk : 0 < kTM then .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩)))
      else ac0ReturnCont out call.cont
    DetRun call.isUniv M w (enc.length + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .cleanInL out)))) st0)
      (({ ts with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 } :
        TapeState kTM).toCfg nextQ (st0 + (enc.length + 1))) := by
  intro M nextQ
  have hstart : ({ ts with
      tIn := wordTape (enc.take (((enc.length : ℤ) - 1 + 1).toNat)),
      pIn := ((enc.length : ℤ) - 1) + 1, tBnd := bndTape, pBnd := ((enc.length : ℤ) - 1) + 1 } :
      TapeState kTM) = ts := by
    apply TapeState.ext <;>
      simp only [htIn, hpIn, htBnd, hpBnd, sub_add_cancel, Int.toNat_natCast, List.take_length]
  have hL := dcl_rew_down tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.cleanInL out) nextQ
    (fun p =>
      ({ ts with
          tIn := wordTape (enc.take (p + 1).toNat), pIn := p + 1,
          tBnd := bndTape, pBnd := p + 1 } : TapeState kTM))
    ({ ts with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 })
    enc.length st0
    (fun k hk b => by
      have hb : bndTape ((k : ℤ) + 1) = none := by
        simp only [bndTape, ite_eq_right_iff, reduceCtorEq, imp_false]
        omega
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanInL out))),
          wIn := some none, dIn := -1, dBnd := -1 } (by
          rw [dclFieldAct_cleanInL]
          simp only [mkWork_tBnd, hb, reduceCtorEq, ↓reduceIte])]
      have hkp : ((k : ℤ) - 1 + 1) = (k : ℤ) := by omega
      have hk_nat : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have hwt : Function.update (wordTape (enc.take (k + 1))) ((k : ℤ) + 1) none =
          wordTape (enc.take k) := by
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
        exact wordTape_take_erase enc
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk_nat, hwt, hkp, Int.toNat_natCast, add_neg_cancel_right]
      congr 1
      omega)
    (fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := nextQ, wBnd := some none } (by
          rw [dclFieldAct_cleanInL]
          simp only [mkWork_tBnd, neg_add_cancel, bndTape, ↓reduceIte]
          by_cases hk0 : 0 < kTM <;> simp [nextQ, hk0])]
      have hbnd' : Function.update bndTape 0 none = fun _ => none := by
        funext z
        by_cases hz : z = 0 <;> simp [bndTape, hz]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, neg_add_cancel,
        Int.toNat_zero, List.take_zero, hbnd', wordTape_nil (Symbol := Bool), Nat.add_assoc])
  rwa [hstart] at hL

private theorem dcl_cleanIn_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (out : Bool)
    {p0 : ℕ} (hp0 : p0 ≤ enc.length + 1) (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape enc) (hpIn : ts.pIn = (p0 : ℤ))
    (htBnd : ts.tBnd = simTapeBnd enc.length) (hpBnd : ts.pBnd = (p0 : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hk : 0 < kTM then .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩)))
      else ac0ReturnCont out call.cont
    ∃ S ≤ 2 * enc.length + 3,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanInR out)))) st0)
        (({ ts with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 } :
          TapeState kTM).toCfg nextQ (st0 + S)) := by
  intro M nextQ
  have hR := dcl_cleanInR_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    enc call out hp0 ts hpIn htBnd hpBnd
  have hL := dcl_cleanInL_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + (enc.length + 1 - p0 + 1)) enc call out
    ({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) })
    htIn rfl rfl rfl
  refine ⟨(enc.length + 1 - p0 + 1) + (enc.length + 1), by omega, ?_⟩
  simpa only [Nat.add_assoc] using hR.trans hL rfl

private def WorkCleanFrom {kTM : ℕ} (ts : TapeState kTM) (B : ℕ) (j : ℕ) : Prop :=
  ∀ i : Fin kTM,
    if i.val < j then
      ts.tWork i = (fun _ => none) ∧ ts.pWork i = 0 ∧
        ts.tVis i = (fun _ => none) ∧ ts.pVis i = 0
    else ∃ L R : ℤ, -(B : ℤ) ≤ L ∧ R ≤ B ∧
      ClosedVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)

private theorem update_add_sign {kTM : ℕ} (p : Fin kTM → ℤ) (i : Fin kTM) (x : ℤ) (d : SignType) :
    (fun j => Function.update p i x j + (Function.update (fun _ => (0 : SignType)) i d j : ℤ)) =
      Function.update p i (x + (d : ℤ)) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

private theorem update_write_opt {kTM : ℕ} (t : Fin kTM → ℤ → Option Bool) (i : Fin kTM)
    (f : ℤ → Option Bool) (p : Fin kTM → ℤ) (x : ℤ) (v : Option Bool) :
    (fun j => updTape (Function.update t i f j) (Function.update p i x j)
      (Function.update (fun _ => (none : Option (Option Bool))) i (some v) j)) =
      Function.update t i (Function.update f x v) := by
  funext j
  by_cases hj : j = i <;> simp [hj, updTape]

private theorem dcl_cleanW1_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L R p : ℤ) (_hL0 : L ≤ 0) (_h0R : 0 ≤ R) (hp1 : L ≤ p) (hp2 : p ≤ R) (ts : TapeState kTM)
    (hpW : ts.pWork i = p) (htV : ts.tVis i = visInterval L R) (hpV : ts.pVis i = p) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let S := (R - p).toNat + 2
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
      (({ ts with pWork := Function.update ts.pWork i R, pVis := Function.update ts.pVis i R } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanW2 out i)))) (st0 + S)) := by
  intro M S
  have hpw0 : Function.update ts.pWork i (p + (0 : ℕ)) = ts.pWork := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpW]
  have hpv0 : Function.update ts.pVis i (p + (0 : ℕ)) = ts.pVis := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpV]
  have h0 : ({ ts with
      pWork := Function.update ts.pWork i (p + (0 : ℕ)),
      pVis := Function.update ts.pVis i (p + (0 : ℕ)) } : TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [hpw0, hpv0]
  have hrun := dcl_fwd_up tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.cleanW1 out i)
    (.inr (.inr (.inr (call, .cleanW2 out i))))
    (fun z =>
      ({ ts with
          pWork := Function.update ts.pWork i (p + z),
          pVis := Function.update ts.pVis i (p + z) } : TapeState kTM))
    (fun _ => .cleanW1 out i)
    ({ ts with pWork := Function.update ts.pWork i R, pVis := Function.update ts.pVis i R })
    ((R - p).toNat + 1) st0 rfl
    (fun k hk b => by
      have hne : visInterval L R (p + k) ≠ none := by
        simp only [visInterval, show L ≤ p + k ∧ p + k ≤ R by omega, and_self, ↓reduceIte,
          ne_eq, reduceCtorEq, not_false_eq_true]
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanW1 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (by
          rw [dclFieldAct_cleanW1]
          simp only [mkWork_tVis, htV, Function.update_self]
          cases hv : visInterval L R (p + k) with
          | none => exact absurd hv hne
          | some _ => rfl)]
      simp only [TapeState.applyAct, updTape, update_add_sign, SignType.coe_one, SignType.coe_zero,
        add_zero, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      have hnone : visInterval L R (p + (((R - p).toNat + 1 : ℕ) : ℤ)) = none := by
        simp only [visInterval, ite_eq_right_iff, reduceCtorEq, imp_false]
        omega
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanW2 out i))),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (by
          rw [dclFieldAct_cleanW1]
          simp only [mkWork_tVis, htV, Function.update_self, hnone])]
      simp only [TapeState.applyAct, updTape, update_add_sign, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, show p + (((R - p).toNat + 1 : ℕ) : ℤ) + -1 = R by omega,
        Nat.add_assoc])
  rwa [h0] at hrun

private theorem mkTv_erase (L : ℤ) (k : ℕ) :
    Function.update (visInterval L ((k + 1 : ℕ) : ℤ)) ((k : ℤ) + 1) none =
      visInterval L (k : ℤ) := by
  funext z
  by_cases hz : z = (k : ℤ) + 1
  · simp only [hz, Function.update_self, visInterval]
    symm
    rw [ite_eq_right_iff]
    intro h
    omega
  · simp only [Function.update_of_ne hz, visInterval, Nat.cast_add, Nat.cast_one]
    by_cases h1 : L ≤ z ∧ z ≤ (k : ℤ)
    · have h2 : L ≤ z ∧ z ≤ (k : ℤ) + 1 := ⟨h1.1, by omega⟩
      simp only [h1, h2, and_self, ↓reduceIte]
    · have h2 : ¬ (L ≤ z ∧ z ≤ (k : ℤ) + 1) := by omega
      simp only [h1, h2, ↓reduceIte]

private theorem dcl_cleanW2_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (w : List Bool) (call : DCLCall d) (out : Bool) (i : Fin kTM) (L : ℤ) (hL : L ≤ 0)
    (ts : TapeState kTM) (st0 k : ℕ) (b : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let mkTw (m : ℕ) : ℤ → Option Bool := fun z => if (m : ℤ) < z then none else ts.tWork i z
    let mkTv (m : ℕ) : ℤ → Option Bool := visInterval L (m : ℤ)
    M.next w b
        (({ ts with
            tWork := Function.update ts.tWork i (mkTw (k + 1)),
            pWork := Function.update ts.pWork i ((k : ℤ) + 1),
            tVis := Function.update ts.tVis i (mkTv (k + 1)),
            pVis := Function.update ts.pVis i ((k : ℤ) + 1) } : TapeState kTM).toCfg
          (.inr (.inr (.inr (call, .cleanW2 out i)))) st0) =
      ({ ts with
          tWork := Function.update ts.tWork i (mkTw k),
          pWork := Function.update ts.pWork i (k : ℤ),
          tVis := Function.update ts.tVis i (mkTv k),
          pVis := Function.update ts.pVis i (k : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .cleanW2 out i)))) (st0 + 1) := by
  intro M mkTw mkTv
  have hv : mkTv (k + 1) ((k : ℤ) + 1) = some true := by
    have hne : (k : ℤ) + 1 ≠ 0 := by omega
    have hin : L ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ ((k + 1 : ℕ) : ℤ) := by omega
    simp only [mkTv, visInterval, hin, and_self, ↓reduceIte, hne]
  rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
    { next := .inr (.inr (.inr (call, .cleanW2 out i))),
      wWork := Function.update (fun _ => none) i (some none),
      wVis := Function.update (fun _ => none) i (some none),
      dWork := Function.update (fun _ => 0) i (-1),
      dVis := Function.update (fun _ => 0) i (-1) }
    (by
      rw [dclFieldAct_cleanW2]
      simp only [mkWork_tVis, Function.update_self, hv])]
  simp only [TapeState.applyAct, update_write_opt, update_add_sign, SignType.coe_neg_one,
    SignType.coe_zero, add_zero]
  simp only [updTape]
  have htw : Function.update (mkTw (k + 1)) ((k : ℤ) + 1) none = mkTw k := by
    funext z
    by_cases hz : z = (k : ℤ) + 1
    · simp only [hz, Function.update_self, mkTw]
      symm
      rw [ite_eq_left_iff]
      intro h
      omega
    · simp only [Function.update_of_ne hz, mkTw]
      by_cases h1 : (k : ℤ) < z
      · have h2 : (k : ℤ) + 1 < z := by omega
        simp only [h1, h2, Nat.cast_add, Nat.cast_one, ↓reduceIte]
      · have h2 : ¬ ((k : ℤ) + 1 < z) := by omega
        simp only [h1, h2, Nat.cast_add, Nat.cast_one, ↓reduceIte]
  rw [htw, show (k : ℤ) + 1 + -1 = (k : ℤ) by omega,
    show mkTv (k + 1) = visInterval L ((k + 1 : ℕ) : ℤ) from rfl, mkTv_erase L k]

private theorem cleanW2_update_zero (f : ℤ → Option Bool) :
    Function.update (fun z => if (0 : ℤ) < z then none else f z) 0 none =
      fun z => if 0 ≤ z then none else f z := by
  funext z
  by_cases hz : z = 0
  · simp only [hz, Function.update_self, le_refl, ↓reduceIte]
  · simp only [Function.update_of_ne hz]
    split_ifs <;> first | rfl | omega

private theorem cleanW2_start {kTM : ℕ} (ts : TapeState kTM) (i : Fin kTM) (L R : ℤ) (h0R : 0 ≤ R)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ R) → ts.tWork i z = none)
    (hpW : ts.pWork i = R) (htV : ts.tVis i = visInterval L R) (hpV : ts.pVis i = R) :
    ({ ts with
        tWork := Function.update ts.tWork i
          (fun z => if (((R.toNat : ℤ) - 1 + 1).toNat : ℤ) < z then none else ts.tWork i z),
        pWork := Function.update ts.pWork i ((R.toNat : ℤ) - 1 + 1),
        tVis := Function.update ts.tVis i (visInterval L (((R.toNat : ℤ) - 1 + 1).toNat : ℤ)),
        pVis := Function.update ts.pVis i ((R.toNat : ℤ) - 1 + 1) } : TapeState kTM) = ts := by
  rw [show ((R.toNat : ℤ) - 1 + 1) = R by omega]
  have htw_eq : (fun z => if (R.toNat : ℤ) < z then none else ts.tWork i z) = ts.tWork i :=
    funext fun z => by
      by_cases hrz : R < z
      · simp only [Int.toNat_of_nonneg h0R, hrz, ↓reduceIte]
        exact (htW_none z (by omega)).symm
      · simp only [Int.toNat_of_nonneg h0R, hrz, ↓reduceIte]
  have htv_eq : visInterval L (R.toNat : ℤ) = ts.tVis i := by rw [htV, Int.toNat_of_nonneg h0R]
  have hpw : Function.update ts.pWork i R = ts.pWork := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpW]
  have hpv : Function.update ts.pVis i R = ts.pVis := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpV]
  rw [htw_eq, htv_eq, hpw, hpv, Function.update_eq_self, Function.update_eq_self]

private theorem dcl_cleanW2_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L R : ℤ) (hL0 : L ≤ 0) (h0R : 0 ≤ R) (ts : TapeState kTM)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ R) → ts.tWork i z = none)
    (hpW : ts.pWork i = R) (htV : ts.tVis i = visInterval L R) (hpV : ts.pVis i = R) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let tW' : ℤ → Option Bool := fun z => if 0 ≤ z then none else ts.tWork i z
    let S := R.toNat + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW2 out i)))) st0)
      (({ ts with
            tWork := Function.update ts.tWork i tW', pWork := Function.update ts.pWork i (-1),
            tVis := Function.update ts.tVis i (visInterval L 0),
            pVis := Function.update ts.pVis i (-1) } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanW3 out i)))) (st0 + S)) := by
  intro M tW' S
  let mkTw (k : ℕ) : ℤ → Option Bool := fun z => if (k : ℤ) < z then none else ts.tWork i z
  let mkTv (k : ℕ) : ℤ → Option Bool := visInterval L (k : ℤ)
  have hrun := dcl_rew_down tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.cleanW2 out i)
    (.inr (.inr (.inr (call, .cleanW3 out i))))
    (fun p =>
      ({ ts with
          tWork := Function.update ts.tWork i (mkTw (p + 1).toNat),
          pWork := Function.update ts.pWork i (p + 1),
          tVis := Function.update ts.tVis i (mkTv (p + 1).toNat),
          pVis := Function.update ts.pVis i (p + 1) } : TapeState kTM))
    ({ ts with
        tWork := Function.update ts.tWork i tW', pWork := Function.update ts.pWork i (-1),
        tVis := Function.update ts.tVis i (visInterval L 0),
        pVis := Function.update ts.pVis i (-1) })
    R.toNat st0
    (fun k hk b => by
      have hk1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have hs := dcl_cleanW2_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call out i L hL0 ts
        (st0 + (R.toNat - (k + 1))) k b
      simp only [hk1, show (k : ℤ) - 1 + 1 = k by omega, Int.toNat_natCast]
      rw [hs]
      congr 1
      omega)
    (fun b => by
      have hv : mkTv 0 0 = some false := by
        simp only [mkTv, visInterval, hL0, Nat.cast_zero, le_refl, and_self, ↓reduceIte]
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (by
          rw [dclFieldAct_cleanW2]
          simp only [mkWork_tVis, Function.update_self, neg_add_cancel, Int.toNat_zero, hv])]
      simp only [TapeState.applyAct, update_write_opt, update_add_sign,
        SignType.coe_neg_one, SignType.coe_zero, add_zero, zero_add, neg_add_cancel,
        Int.toNat_zero]
      simp only [updTape, show mkTv 0 = visInterval L 0 from rfl,
        show Function.update (mkTw 0) 0 none = tW' from cleanW2_update_zero (ts.tWork i),
        Nat.add_assoc])
  rwa [cleanW2_start ts i L R h0R htW_none hpW htV hpV] at hrun

private theorem cleanW3_update_step (f : ℤ → Option Bool) (L k : ℤ) :
    Function.update (fun z => if L + k < z then none else f z) (L + k) none =
      fun z => if L + (k - 1) < z then none else f z := by
  funext z
  by_cases hz : z = L + k
  · simp only [hz, Function.update_self]
    symm
    rw [ite_eq_left_iff]
    intro h
    omega
  · simp only [Function.update_of_ne hz]
    split_ifs <;> first | rfl | omega

private theorem cleanW3_start {kTM : ℕ} (ts : TapeState kTM) (i : Fin kTM) (L : ℤ) (hL0 : L ≤ 0)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ -1) → ts.tWork i z = none)
    (hpW : ts.pWork i = -1) (hpV : ts.pVis i = -1) :
    ({ ts with
        tWork := Function.update ts.tWork i
          (fun z => if L + (((-L).toNat : ℤ) - 1) < z then none else ts.tWork i z),
        pWork := Function.update ts.pWork i (L + (((-L).toNat : ℤ) - 1)),
        pVis := Function.update ts.pVis i (L + (((-L).toNat : ℤ) - 1)) } : TapeState kTM) = ts := by
  have hL1 : L + (((-L).toNat : ℤ) - 1) = -1 := by omega
  have htw_eq : (fun z => if L + (((-L).toNat : ℤ) - 1) < z then none else ts.tWork i z) =
      ts.tWork i := by
    funext z
    rw [hL1]
    by_cases h1 : -1 < z
    · simp only [h1, ↓reduceIte]
      exact (htW_none z (by omega)).symm
    · simp only [h1, ↓reduceIte]
  have hpw : Function.update ts.pWork i (-1) = ts.pWork := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpW]
  have hpv : Function.update ts.pVis i (-1) = ts.pVis := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpV]
  rw [htw_eq, hL1, hpw, hpv, Function.update_eq_self]

private theorem dcl_cleanW3_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L : ℤ) (hL0 : L ≤ 0) (ts : TapeState kTM)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ -1) → ts.tWork i z = none)
    (hpW : ts.pWork i = -1) (htV : ts.tVis i = visInterval L 0) (hpV : ts.pVis i = -1) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let S := (-L).toNat + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW3 out i)))) st0)
      (({ ts with
            tWork := Function.update ts.tWork i (fun _ => none),
            pWork := Function.update ts.pWork i L, pVis := Function.update ts.pVis i L } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanW4 out i)))) (st0 + S)) := by
  intro M S
  let mkTw (p : ℤ) : ℤ → Option Bool := fun z => if L + p < z then none else ts.tWork i z
  have hrun := dcl_rew_down tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.cleanW3 out i)
    (.inr (.inr (.inr (call, .cleanW4 out i))))
    (fun p =>
      ({ ts with
          tWork := Function.update ts.tWork i (mkTw p),
          pWork := Function.update ts.pWork i (L + p),
          pVis := Function.update ts.pVis i (L + p) } : TapeState kTM))
    ({ ts with
        tWork := Function.update ts.tWork i (fun _ => none),
        pWork := Function.update ts.pWork i L, pVis := Function.update ts.pVis i L })
    (-L).toNat st0
    (fun k hk b => by
      have hv : visInterval L 0 (L + (k : ℤ)) = some true := by
        have hne : L + (k : ℤ) ≠ 0 := by omega
        have hin : L ≤ L + (k : ℤ) ∧ L + (k : ℤ) ≤ 0 := by omega
        simp only [visInterval, hin, and_self, ↓reduceIte, hne]
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (by
          rw [dclFieldAct_cleanW3]
          simp only [mkWork_tVis, Function.update_self, htV, hv])]
      simp only [mkTw, TapeState.applyAct, update_write_opt, update_add_sign,
        SignType.coe_neg_one, SignType.coe_zero, add_zero, cleanW3_update_step (ts.tWork i) L k,
        show L + (k : ℤ) + -1 = L + ((k : ℤ) - 1) by omega]
      congr 1
      omega)
    (fun b => by
      have hv : visInterval L 0 (L + (-1 : ℤ)) = none := by
        simp only [visInterval, ite_eq_right_iff, reduceCtorEq, imp_false]
        omega
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (by
          rw [dclFieldAct_cleanW3]
          simp only [mkWork_tVis, Function.update_self, htV, hv])]
      simp only [TapeState.applyAct, updTape, update_add_sign, SignType.coe_one, SignType.coe_zero,
        add_zero, show L + (-1 : ℤ) + 1 = L by omega, Nat.add_assoc]
      rw [show mkTw (-1) = fun _ => none from funext fun z => by
        by_cases hz : L + (-1 : ℤ) < z
        · simp only [mkTw, hz, ↓reduceIte]
        · simp only [mkTw, hz, ↓reduceIte]
          exact htW_none z (by omega)])
  rwa [cleanW3_start ts i L hL0 htW_none hpW hpV] at hrun

private theorem cleanW4_update_step (L k : ℤ) :
    Function.update (fun z => if z < L + k then none else visInterval L 0 z) (L + k) none =
      fun z => if z < L + (k + 1) then none else visInterval L 0 z := by
  funext z
  by_cases hz : z = L + k
  · simp only [hz, Function.update_self]
    symm
    rw [ite_eq_left_iff]
    intro h
    omega
  · simp only [Function.update_of_ne hz]
    split_ifs <;> first | rfl | omega

private theorem cleanW4_update_zero (L : ℤ) :
    Function.update (fun z => if z < (0 : ℤ) then none else visInterval L 0 z) 0 none =
      fun _ => none := by
  funext z
  by_cases hz : z = 0
  · subst hz
    rw [Function.update_self]
  · rw [Function.update_of_ne hz]
    split_ifs with h1
    · rfl
    · simp only [visInterval]
      split_ifs with h2
      · omega
      · rfl

private theorem cleanW4_start {kTM : ℕ} (ts : TapeState kTM) (i : Fin kTM) (L : ℤ)
    (hpW : ts.pWork i = L) (htV : ts.tVis i = visInterval L 0) (hpV : ts.pVis i = L) :
    ({ ts with
        pWork := Function.update ts.pWork i (L + (0 : ℕ)),
        tVis := Function.update ts.tVis i
          (fun z => if z < L + (0 : ℕ) then none else visInterval L 0 z),
        pVis := Function.update ts.pVis i (L + (0 : ℕ)) } : TapeState kTM) = ts := by
  have htv0 : (fun z => if z < L then none else visInterval L 0 z) = ts.tVis i := by
    rw [htV]
    funext z
    by_cases hz : z < L
    · simp only [hz, ↓reduceIte, visInterval]
      split_ifs with h1
      · omega
      · rfl
    · simp only [hz, ↓reduceIte]
  have hpw : Function.update ts.pWork i L = ts.pWork := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpW]
  have hpv : Function.update ts.pVis i L = ts.pVis := by
    funext j
    by_cases hj : j = i <;> simp [hj, hpV]
  simp only [Nat.cast_zero, add_zero, htv0, hpw, hpv, Function.update_eq_self]

private theorem dcl_cleanW4_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L : ℤ) (hL0 : L ≤ 0) (ts : TapeState kTM)
    (hpW : ts.pWork i = L) (htV : ts.tVis i = visInterval L 0) (hpV : ts.pVis i = L) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hi : i.val + 1 < kTM then
      .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩)))
      else ac0ReturnCont out call.cont
    let S := (-L).toNat + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW4 out i)))) st0)
      (({ ts with
            pWork := Function.update ts.pWork i 0,
            tVis := Function.update ts.tVis i (fun _ => none),
            pVis := Function.update ts.pVis i 0 } :
        TapeState kTM).toCfg nextQ (st0 + S)) := by
  intro M nextQ S
  let mkTv (z0 : ℤ) : ℤ → Option Bool := fun z => if z < z0 then none else visInterval L 0 z
  have hrun := dcl_fwd_up tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.cleanW4 out i) nextQ
    (fun z =>
      ({ ts with
          pWork := Function.update ts.pWork i (L + z),
          tVis := Function.update ts.tVis i (mkTv (L + z)),
          pVis := Function.update ts.pVis i (L + z) } : TapeState kTM))
    (fun _ => .cleanW4 out i)
    ({ ts with
        pWork := Function.update ts.pWork i 0,
        tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 })
    (-L).toNat st0 rfl
    (fun k hk b => by
      have hv : mkTv (L + k) (L + k) = some true := by
        have hne : L + (k : ℤ) ≠ 0 := by omega
        have hin : L ≤ L + (k : ℤ) ∧ L + (k : ℤ) ≤ 0 := by omega
        simp only [mkTv, lt_self_iff_false, ↓reduceIte, visInterval, hin, and_self, hne]
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          wVis := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (by
          rw [dclFieldAct_cleanW4]
          simp only [mkWork_tVis, Function.update_self, hv])]
      simp only [mkTv, TapeState.applyAct, update_write_opt, update_add_sign,
        SignType.coe_one, SignType.coe_zero, add_zero]
      simp only [updTape, Nat.cast_add, Nat.cast_one, add_assoc, cleanW4_update_step L k])
    (fun b => by
      have hLn : L + ((-L).toNat : ℤ) = 0 := by omega
      have hv : mkTv (L + ((-L).toNat : ℤ)) (L + ((-L).toNat : ℤ)) = some false := by
        simp only [hLn, mkTv, lt_self_iff_false, ↓reduceIte, visInterval, hL0, le_refl, and_self]
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call
        (.cleanW4 out i) (st0 + (-L).toNat)
        { next := nextQ, wVis := Function.update (fun _ => none) i (some none) }
        (by
          rw [dclFieldAct_cleanW4]
          simp only [mkWork_tVis, Function.update_self, hv]
          by_cases hni : i.val + 1 < kTM <;> simp [nextQ, hni])]
      simp only [TapeState.applyAct, update_write_opt, SignType.coe_zero, add_zero, hLn]
      simp only [updTape, Nat.add_assoc, show Function.update (mkTv 0) 0 none = fun _ => none from
        cleanW4_update_zero L])
  rwa [cleanW4_start ts i L hpW htV hpV] at hrun

private theorem cleanW_tape_workCleanFrom {kTM : ℕ} {ts : TapeState kTM} {B : ℕ} {i : Fin kTM}
    (hcw : WorkCleanFrom ts B i.val) :
    WorkCleanFrom ({ ts with
        tWork := Function.update ts.tWork i (fun _ => none), pWork := Function.update ts.pWork i 0,
        tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 } :
      TapeState kTM) B (i.val + 1) := by
  intro j
  by_cases hj_lt : j.val < i.val
  · have hj := hcw j
    have hne : j ≠ i := fun h => by
      subst h
      omega
    simpa only [show j.val < i.val + 1 by omega, hj_lt, ↓reduceIte,
      Function.update_of_ne hne] using hj
  · by_cases hji : j = i
    · subst hji
      simp only [Nat.lt_succ_self, ↓reduceIte]
      exact ⟨Function.update_self j _ _, Function.update_self j _ _,
        Function.update_self j _ _, Function.update_self j _ _⟩
    · have hj := hcw j
      have hgt : ¬ (j.val < i.val + 1) := fun h => hji (Fin.ext (by omega))
      simpa only [hgt, hj_lt, ↓reduceIte, Function.update_of_ne hji] using hj

private theorem dcl_cleanW_tape_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (B : ℕ) (i : Fin kTM)
    (ts : TapeState kTM) (hcw : WorkCleanFrom ts B i.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hi : i.val + 1 < kTM then
      .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩)))
      else ac0ReturnCont out call.cont
    let ts' : TapeState kTM :=
      { ts with
        tWork := Function.update ts.tWork i (fun _ => none),
        pWork := Function.update ts.pWork i 0,
        tVis := Function.update ts.tVis i (fun _ => none),
        pVis := Function.update ts.pVis i 0 }
    ∃ S ≤ 5 * B + 5,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
        (ts'.toCfg nextQ (st0 + S)) ∧
      WorkCleanFrom ts' B (i.val + 1) := by
  intro M nextQ ts'
  have hci := hcw i
  simp only [lt_self_iff_false, ↓reduceIte] at hci
  obtain ⟨L, R, hLB, hRB, hL0, h0R, hpV, hLp, hpR, htV, htW_none⟩ := hci
  let ts1 : TapeState kTM :=
    { ts with pWork := Function.update ts.pWork i R, pVis := Function.update ts.pVis i R }
  let ts2 : TapeState kTM :=
    { ts1 with
      tWork := Function.update ts1.tWork i (fun z => if 0 ≤ z then none else ts1.tWork i z),
      pWork := Function.update ts1.pWork i (-1),
      tVis := Function.update ts1.tVis i (visInterval L 0),
      pVis := Function.update ts1.pVis i (-1) }
  let ts3 : TapeState kTM :=
    { ts2 with
      tWork := Function.update ts2.tWork i (fun _ => none),
      pWork := Function.update ts2.pWork i L,
      pVis := Function.update ts2.pVis i L }
  have h1 := dcl_cleanW1_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0) call out i L R
    (ts.pWork i) hL0 h0R hLp hpR ts rfl htV hpV
  have h2 := dcl_cleanW2_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + ((R - ts.pWork i).toNat + 2)) call out i L R hL0 h0R ts1 htW_none
    (by simp only [ts1, Function.update_self]) htV
    (by simp only [ts1, Function.update_self])
  have h3 := dcl_cleanW3_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + ((R - ts.pWork i).toNat + 2) + (R.toNat + 1)) call out i L hL0 ts2
    (fun z hz => by
      dsimp only [ts2, ts1]
      rw [Function.update_self]
      split_ifs with h0
      · rfl
      · exact htW_none z (fun ⟨h1z, _⟩ => hz ⟨h1z, by omega⟩))
    (by simp only [ts2, Function.update_self])
    (by simp only [ts2, Function.update_self])
    (by simp only [ts2, Function.update_self])
  have h4 := dcl_cleanW4_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + ((R - ts.pWork i).toNat + 2) + (R.toNat + 1) + ((-L).toNat + 1)) call out i L
    hL0 ts3
    (by simp only [ts3, Function.update_self])
    (by simp only [ts3, ts2, Function.update_self])
    (by simp only [ts3, Function.update_self])
  have hchain := (((h1.trans h2 rfl).trans h3 rfl).trans h4 rfl)
  exact ⟨((R - ts.pWork i).toNat + 2) + (R.toNat + 1) + ((-L).toNat + 1) + ((-L).toNat + 1),
    by omega,
    by simpa only [ts1, ts2, ts3, ts', Function.update_idem, Nat.add_assoc] using hchain,
    cleanW_tape_workCleanFrom hcw⟩

private theorem dcl_cleanW_loop {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (B : ℕ) :
    ∀ (rem : ℕ) (i : Fin kTM) (_ : i.val + 1 + rem = kTM) (ts : TapeState kTM),
    WorkCleanFrom ts B i.val →
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    ∃ S ≤ (rem + 1) * (5 * B + 5),
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
        (({ ts with
            tWork := fun _ _ => none, pWork := fun _ => 0,
            tVis := fun _ _ => none, pVis := fun _ => 0 } : TapeState kTM).toCfg
          (ac0ReturnCont out call.cont) (st0 + S)) := by
  intro rem
  induction rem generalizing st0 with
  | zero =>
    intro i hi ts hcw
    obtain ⟨S, hS, hrun, _⟩ :=
      dcl_cleanW_tape_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) call out B i ts hcw
    have hni : ¬ (i.val + 1 < kTM) := by omega
    simp only [hni, ↓reduceDIte] at hrun
    have hts : ({ ts with
        tWork := Function.update ts.tWork i (fun _ => none), pWork := Function.update ts.pWork i 0,
        tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 } :
        TapeState kTM) =
        { ts with
          tWork := fun _ _ => none, pWork := fun _ => 0,
          tVis := fun _ _ => none, pVis := fun _ => 0 } := by
      apply TapeState.ext
      all_goals first
        | rfl
        | (funext j
           by_cases hji : j = i
           · subst hji
             simp only [Function.update_self]
           · have hj := hcw j
             have hlt : j.val < i.val := by omega
             simp only [hlt, ↓reduceIte] at hj
             simp only [Function.update_of_ne hji, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2])
    rw [hts] at hrun
    exact ⟨S, by omega, hrun⟩
  | succ rem ih =>
    intro i hi ts hcw
    obtain ⟨S1, hS1, hrun1, hcw1⟩ :=
      dcl_cleanW_tape_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) call out B i ts hcw
    have hhi : i.val + 1 < kTM := by omega
    simp only [hhi, ↓reduceDIte] at hrun1
    obtain ⟨S2, hS2, hrun2⟩ :=
      ih ⟨i.val + 1, hhi⟩ (by
        dsimp only
        omega) _ hcw1
    have hmul : (rem + 1 + 1) * (5 * B + 5) = (rem + 1) * (5 * B + 5) + (5 * B + 5) := by
      rw [Nat.succ_mul]
    refine ⟨S1 + S2, by omega, ?_⟩
    simpa only [Nat.add_assoc] using hrun1.trans hrun2 rfl

/-- Full Phase 4 DCL serialization, TM simulation, and tape-reset specification. -/
theorem dcl_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W)
    (call : DCLCall d)
    {out : Bool} {T Ssp : ℕ}
    (htm : tm.ComputesInTimeAndSpace
      (encTC0DCLQuery ⟨call.tag.val, n, call.a0.eval n u g j u',
        call.a1.eval n u g j u', call.a2.eval n u g j u'⟩) [out] T Ssp)
    (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = fun _ => none) (hpIn : ts.pIn = 0)
    (htBnd : ts.tBnd = fun _ => none) (hpBnd : ts.pBnd = 0)
    (htWork : ∀ i, ts.tWork i = fun _ => none) (hpWork : ∀ i, ts.pWork i = 0)
    (htVis : ∀ i, ts.tVis i = fun _ => none) (hpVis : ∀ i, ts.pVis i = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (ha0 : match call.a0.constFin with
      | some _ => True | none => ts.HasSrc call.a0 W (call.a0.eval n u g j u'))
    (ha1 : match call.a1.constFin with
      | some _ => True | none => ts.HasSrc call.a1 W (call.a1.eval n u g j u'))
    (ha2 : match call.a2.constFin with
      | some _ => True | none => ts.HasSrc call.a2 W (call.a2.eval n u g j u')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let enc := encTC0DCLQuery ⟨call.tag.val, n, call.a0.eval n u g j u',
      call.a1.eval n u g j u', call.a2.eval n u g j u'⟩
    ∃ S ≤ 32 * W + 41 + (T + 2) + (2 * enc.length + 3) + kTM * (5 * (T + 1) + 5),
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
        (ts.toCfg (ac0ReturnCont out call.cont) (st0 + S)) := by
  intro M enc
  obtain ⟨S_in, hS_in, dr_in⟩ := dcl_buildInput_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (w := w) (st0 := st0) hW hn hu hg hj hu' call ts htW hpW htSc hpSc htIn hpIn htBnd hpBnd
    htN hpN ha0 ha1 ha2
  let tsPre : TapeState kTM := { ts with tIn := wordTape enc, tBnd := simTapeBnd enc.length }
  obtain ⟨τ, hτ, p0, hp0, tW', pW', tV', pV', dr_sim, hvis1⟩ :=
    dcl_sim_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + S_in) call htm
      ({ tsPre with pIn := 1, pBnd := 1 } : TapeState kTM)
      rfl rfl rfl rfl htWork hpWork htVis hpVis
  let tsSim := simTapeState ({ tsPre with pIn := 1, pBnd := 1 } : TapeState kTM)
    (p0 : ℤ) tW' pW' tV' pV'
  obtain ⟨S_cl, hS_cl, dr_cl⟩ := dcl_cleanIn_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (w := w) (st0 := st0 + S_in + (τ + 2)) enc call out hp0 tsSim rfl rfl rfl rfl
  let tsIn : TapeState kTM :=
    { tsSim with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 }
  by_cases hk0 : 0 < kTM
  · simp only [hk0, ↓reduceDIte] at dr_cl
    obtain ⟨S_w, hS_w, dr_w⟩ := dcl_cleanW_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
      (st0 := st0 + S_in + (τ + 2) + S_cl) call out (τ + 1) (kTM - 1) ⟨0, hk0⟩
      (by
        dsimp only
        omega) tsIn (fun i => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact hvis1 i)
    have hts_eq : ({ tsIn with
        tWork := fun _ _ => none, pWork := fun _ => 0,
        tVis := fun _ _ => none, pVis := fun _ => 0 } : TapeState kTM) = ts := by
      apply TapeState.ext
      all_goals first
        | rfl
        | exact htIn.symm
        | exact hpIn.symm
        | exact htBnd.symm
        | exact hpBnd.symm
        | exact funext fun i => (htWork i).symm
        | exact funext fun i => (hpWork i).symm
        | exact funext fun i => (htVis i).symm
        | exact funext fun i => (hpVis i).symm
    have hS_w_bnd : S_w ≤ kTM * (5 * (T + 1) + 5) := by
      have : (kTM - 1 + 1) * (5 * (τ + 1) + 5) ≤ kTM * (5 * (T + 1) + 5) := by
        rw [Nat.sub_add_cancel hk0]
        exact Nat.mul_le_mul_left kTM (by omega)
      omega
    refine ⟨S_in + (τ + 2) + S_cl + S_w, by omega, ?_⟩
    have hchain := ((dr_in.trans dr_sim rfl).trans dr_cl rfl).trans dr_w rfl
    rw [hts_eq] at hchain
    simpa only [Nat.add_assoc] using hchain
  · simp only [hk0, ↓reduceDIte] at dr_cl
    have hts_eq : tsIn = ts := by
      apply TapeState.ext
      all_goals first
        | rfl
        | exact htIn.symm
        | exact hpIn.symm
        | exact htBnd.symm
        | exact hpBnd.symm
        | exact funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0
    change DetRun call.isUniv M w S_cl _ (tsIn.toCfg _ _) at dr_cl
    rw [hts_eq] at dr_cl
    refine ⟨S_in + (τ + 2) + S_cl, by omega, ?_⟩
    simpa only [Nat.add_assoc] using (dr_in.trans dr_sim rfl).trans dr_cl rfl

/-- Linear-time bounded DCL invocation specification matching `c₁ * |encTC0DCLQuery q| + c₂`. -/
theorem dcl_run_bnd {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W)
    (call : DCLCall d) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = fun _ => none) (hpIn : ts.pIn = 0)
    (htBnd : ts.tBnd = fun _ => none) (hpBnd : ts.pBnd = 0)
    (htWork : ∀ i, ts.tWork i = fun _ => none) (hpWork : ∀ i, ts.pWork i = 0)
    (htVis : ∀ i, ts.tVis i = fun _ => none) (hpVis : ∀ i, ts.pVis i = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (ha0 : match call.a0.constFin with
      | some _ => True | none => ts.HasSrc call.a0 W (call.a0.eval n u g j u'))
    (ha1 : match call.a1.constFin with
      | some _ => True | none => ts.HasSrc call.a1 W (call.a1.eval n u g j u'))
    (ha2 : match call.a2.constFin with
      | some _ => True | none => ts.HasSrc call.a2 W (call.a2.eval n u g j u')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let q : TC0DCLQuery := ⟨call.tag.val, n, call.a0.eval n u g j u',
      call.a1.eval n u g j u', call.a2.eval n u g j u'⟩
    ∃ S ≤ Ddcl, DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
      (ts.toCfg (ac0ReturnCont (MultiTapeTM.indicator
        (ac0DirectConnectionLanguage C) q) call.cont) (st0 + S)) := by
  intro M Ddcl q
  obtain ⟨S, hS, hdr⟩ := dcl_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) hW hn hu hg hj hu'
    call (htm q) ts htW hpW htSc hpSc htIn hpIn htBnd hpBnd htWork hpWork htVis hpVis htN hpN
    ha0 ha1 ha2
  have hval : ∀ s : ArgSrc, s.eval n u g j u' < 2 ^ W :=
    fun s => argSrc_eval_lt s hW hn hu hg hj hu'
  have hlen := (length_encTC0DCLQuery_bounds (q := q) call.tag.isLt hn
    (hval call.a0) (hval call.a1) (hval call.a2)).2
  have h1 : c₁ * (encTC0DCLQuery q).length ≤ c₁ * (7 * W + 8) := Nat.mul_le_mul_left c₁ hlen
  have h2 : kTM * (5 * (c₁ * (encTC0DCLQuery q).length + c₂ + 1) + 5) ≤
      kTM * (35 * c₁ * W + (40 * c₁ + 5 * c₂ + 10)) := by
    refine Nat.mul_le_mul_left kTM ?_
    calc 5 * (c₁ * (encTC0DCLQuery q).length + c₂ + 1) + 5
        ≤ 5 * (c₁ * (7 * W + 8) + c₂ + 1) + 5 := by omega
      _ = 35 * c₁ * W + (40 * c₁ + 5 * c₂ + 10) := by ring
  refine ⟨S, ?_, hdr⟩
  calc S ≤ 32 * W + 41 + (c₁ * (encTC0DCLQuery q).length + c₂ + 2) +
      (2 * (encTC0DCLQuery q).length + 3) +
      kTM * (5 * (c₁ * (encTC0DCLQuery q).length + c₂ + 1) + 5) := hS
    _ ≤ 32 * W + 41 + (c₁ * (7 * W + 8) + c₂ + 2) + (2 * (7 * W + 8) + 3) +
      kTM * (35 * c₁ * W + (40 * c₁ + 5 * c₂ + 10)) := by omega
    _ = Ddcl := by
      dsimp only [Ddcl]
      ring

end Cslib.Circuits.Boolean.UniformAC0Converse
