/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.WordTape

/-!
# Alternating `AC⁰` simulation machine and tape-bank infrastructure

This module defines the `9 + 2 * kTM` work-tape `RandomAccessAltMachine` (`ac0Machine`) used in
the converse `DLOGTIMEUniformAC0 ⊆ Complexity.LH encBits` (`UniformAC0Converse`), together with its
named tape-bank accessors (`TapeState`, `TapeAct`), machine state types (`AC0State` and `Finite`
instances), `FindMaxSpec` bridge (`ac0Machine_findMaxSpec`), and single-step equation lemmas
(`dclFieldAct_*`) inside `Cslib.Circuits.Boolean.UniformAC0Converse`. `Turing.wordTape`,
`FindMaxSt`, `findMaxAction`, `tapeBits`, `foldCmp`, `subAcc`, `incAcc`, `DetRun`, and `GuessRun`
are shared from `WordTape` and `AlternatingLogTime`.
-/

public section

open Cslib Cslib.BitString Cslib.Complexity Cslib.Complexity.RandomAccessAltMachine
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean.UniformAC0Converse

/-! ### Named tape-bank infrastructure -/

/-- Work-tape index holding the input length `n` in little-endian binary. -/
@[expose] def tN (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨0, by omega⟩
/-- Work-tape index holding the `W`-bit all-zero ruler. -/
@[expose] def tW (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨1, by omega⟩
/-- Work-tape index holding the current wire index `u`. -/
@[expose] def tU (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨2, by omega⟩
/-- Work-tape index holding the current gate index `g = u - n`. -/
@[expose] def tG (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨3, by omega⟩
/-- Work-tape index holding the guessed child edge index `j`. -/
@[expose] def tJ (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨4, by omega⟩
/-- Work-tape index holding the guessed child wire `u'`. -/
@[expose] def tU' (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨5, by omega⟩
/-- Work-tape index holding the scratch tape. -/
@[expose] def tSc (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨6, by omega⟩
/-- Work-tape index holding the serialized DCL query input tape. -/
@[expose] def tIn (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨7, by omega⟩
/-- Work-tape index holding the end-marker boundary tape for the DCL simulation. -/
@[expose] def tBnd (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨8, by omega⟩
/-- Work-tape index for simulated multi-tape TM work tape `i`. -/
@[expose] def tWork {kTM : ℕ} (i : Fin kTM) : Fin (9 + 2 * kTM) := ⟨i.val + 9, by omega⟩
/-- Work-tape index for the origin-bracketed visited-cell marker tape `i`. -/
@[expose] def tVis {kTM : ℕ} (i : Fin kTM) : Fin (9 + 2 * kTM) := ⟨(kTM + i.val) + 9, by omega⟩

/-- Construct a `9 + 2 * kTM`-indexed tape function from named components. -/
@[expose] def mkWork {kTM : ℕ} {α : Type*} (xN xW xU xG xJ xU' xSc xIn xBnd : α)
    (xWork xVis : Fin kTM → α) (j : Fin (9 + 2 * kTM)) : α :=
  match hj : j.val with
  | 0 => xN
  | 1 => xW
  | 2 => xU
  | 3 => xG
  | 4 => xJ
  | 5 => xU'
  | 6 => xSc
  | 7 => xIn
  | 8 => xBnd
  | v + 9 =>
    if h : v < kTM then xWork ⟨v, h⟩
    else xVis ⟨v - kTM, by
      have hlt := j.isLt
      omega⟩

/-- Projection of `mkWork` at `tN`. -/
@[simp] theorem mkWork_tN {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tN kTM) = xN := rfl

/-- Projection of `mkWork` at `tW`. -/
@[simp] theorem mkWork_tW {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tW kTM) = xW := rfl

/-- Projection of `mkWork` at `tU`. -/
@[simp] theorem mkWork_tU {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tU kTM) = xU := rfl

/-- Projection of `mkWork` at `tG`. -/
@[simp] theorem mkWork_tG {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tG kTM) = xG := rfl

/-- Projection of `mkWork` at `tJ`. -/
@[simp] theorem mkWork_tJ {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tJ kTM) = xJ := rfl

/-- Projection of `mkWork` at `tU'`. -/
@[simp] theorem mkWork_tU' {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tU' kTM) = xU' := rfl

/-- Projection of `mkWork` at `tSc`. -/
@[simp] theorem mkWork_tSc {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tSc kTM) = xSc := rfl

/-- Projection of `mkWork` at `tIn`. -/
@[simp] theorem mkWork_tIn {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tIn kTM) = xIn := rfl

/-- Projection of `mkWork` at `tBnd`. -/
@[simp] theorem mkWork_tBnd {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tBnd kTM) = xBnd := rfl

/-- Projection of `mkWork` at `tWork i`. -/
@[simp] theorem mkWork_tWork {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) (i : Fin kTM) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tWork i) = xWork i := by
  simp only [mkWork, tWork, i.isLt, ↓reduceDIte, Fin.eta]

/-- Projection of `mkWork` at `tVis i`. -/
@[simp] theorem mkWork_tVis {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) (i : Fin kTM) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tVis i) = xVis i := by
  simp only [mkWork, tVis, show ¬ (kTM + i.val < kTM) by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left, Fin.eta]

/-- Constant `mkWork` collapses to a constant function. -/
theorem mkWork_const {kTM : ℕ} {α : Type*} (a : α) :
    mkWork a a a a a a a a a (fun _ : Fin kTM => a) (fun _ : Fin kTM => a) =
      fun _ : Fin (9 + 2 * kTM) => a := by
  funext j
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;> simp only [mkWork]
  by_cases h : v < kTM <;> simp only [h, ↓reduceDIte]

private theorem mkWork_comp₂ {kTM : ℕ} {α β γ : Type*} (F : α → β → γ)
    (aN aW aU aG aJ aU' aSc aIn aBnd : α) (aWork aVis : Fin kTM → α)
    (bN bW bU bG bJ bU' bSc bIn bBnd : β) (bWork bVis : Fin kTM → β) :
    (fun j => F (mkWork aN aW aU aG aJ aU' aSc aIn aBnd aWork aVis j)
        (mkWork bN bW bU bG bJ bU' bSc bIn bBnd bWork bVis j)) =
      mkWork (F aN bN) (F aW bW) (F aU bU) (F aG bG) (F aJ bJ) (F aU' bU') (F aSc bSc)
        (F aIn bIn) (F aBnd bBnd) (fun i => F (aWork i) (bWork i))
        (fun i => F (aVis i) (bVis i)) := by
  funext j
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;> simp only [mkWork]
  by_cases h : v < kTM <;> simp only [h, ↓reduceDIte]

private theorem mkWork_comp₃ {kTM : ℕ} {α β γ δ : Type*} (F : α → β → γ → δ)
    (aN aW aU aG aJ aU' aSc aIn aBnd : α) (aWork aVis : Fin kTM → α)
    (bN bW bU bG bJ bU' bSc bIn bBnd : β) (bWork bVis : Fin kTM → β)
    (cN cW cU cG cJ cU' cSc cIn cBnd : γ) (cWork cVis : Fin kTM → γ) :
    (fun j => F (mkWork aN aW aU aG aJ aU' aSc aIn aBnd aWork aVis j)
        (mkWork bN bW bU bG bJ bU' bSc bIn bBnd bWork bVis j)
        (mkWork cN cW cU cG cJ cU' cSc cIn cBnd cWork cVis j)) =
      mkWork (F aN bN cN) (F aW bW cW) (F aU bU cU) (F aG bG cG) (F aJ bJ cJ) (F aU' bU' cU')
        (F aSc bSc cSc) (F aIn bIn cIn) (F aBnd bBnd cBnd)
        (fun i => F (aWork i) (bWork i) (cWork i))
        (fun i => F (aVis i) (bVis i) (cVis i)) := by
  funext j
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;> simp only [mkWork]
  by_cases h : v < kTM <;> simp only [h, ↓reduceDIte]

/-- Structured view of the `1 + 9 + 2 * kTM` tapes and head positions of `ac0Machine`. -/
@[ext]
structure TapeState (kTM : ℕ) where
  /-- Random-access index tape contents. -/
  idxT : ℤ → Option Bool := fun _ => none
  /-- Random-access index tape head position. -/
  idxP : ℤ := 0
  /-- Work tape `tN` holding the input length `n`. -/
  tN : ℤ → Option Bool := fun _ => none
  /-- Head position on `tN`. -/
  pN : ℤ := 0
  /-- Work tape `tW` holding the `W`-bit all-zero ruler. -/
  tW : ℤ → Option Bool := fun _ => none
  /-- Head position on `tW`. -/
  pW : ℤ := 0
  /-- Work tape `tU` holding the current wire index `u`. -/
  tU : ℤ → Option Bool := fun _ => none
  /-- Head position on `tU`. -/
  pU : ℤ := 0
  /-- Work tape `tG` holding the current gate index `g = u - n`. -/
  tG : ℤ → Option Bool := fun _ => none
  /-- Head position on `tG`. -/
  pG : ℤ := 0
  /-- Work tape `tJ` holding the guessed edge index `j`. -/
  tJ : ℤ → Option Bool := fun _ => none
  /-- Head position on `tJ`. -/
  pJ : ℤ := 0
  /-- Work tape `tU'` holding the guessed child wire `u'`. -/
  tU' : ℤ → Option Bool := fun _ => none
  /-- Head position on `tU'`. -/
  pU' : ℤ := 0
  /-- Scratch work tape `tSc`. -/
  tSc : ℤ → Option Bool := fun _ => none
  /-- Head position on `tSc`. -/
  pSc : ℤ := 0
  /-- Serialized DCL query input tape `tIn`. -/
  tIn : ℤ → Option Bool := fun _ => none
  /-- Head position on `tIn`. -/
  pIn : ℤ := 0
  /-- DCL input-tape endpoint boundary marker tape `tBnd`. -/
  tBnd : ℤ → Option Bool := fun _ => none
  /-- Head position on `tBnd`. -/
  pBnd : ℤ := 0
  /-- Simulated multi-tape TM work tapes `tWork i`. -/
  tWork : Fin kTM → ℤ → Option Bool := fun _ _ => none
  /-- Head positions on `tWork i`. -/
  pWork : Fin kTM → ℤ := fun _ => 0
  /-- Origin-bracketed visited-cell marker tapes `tVis i`. -/
  tVis : Fin kTM → ℤ → Option Bool := fun _ _ => none
  /-- Head positions on `tVis i`. -/
  pVis : Fin kTM → ℤ := fun _ => 0

/-- Embed a `TapeState` into a `RandomAccessAltCfg (9 + 2 * kTM) State`. -/
@[expose] def TapeState.toCfg {kTM : ℕ} {State : Type} (ts : TapeState kTM) (q : State)
    (st : ℕ) : RandomAccessAltCfg (9 + 2 * kTM) State where
  state := q
  indexTape := ts.idxT
  indexPos := ts.idxP
  workTapes := mkWork ts.tN ts.tW ts.tU ts.tG ts.tJ ts.tU' ts.tSc ts.tIn ts.tBnd ts.tWork ts.tVis
  workTapePos := mkWork ts.pN ts.pW ts.pU ts.pG ts.pJ ts.pU' ts.pSc ts.pIn ts.pBnd ts.pWork ts.pVis
  steps := st

/-- Structured single-step tape write and head-movement action for `ac0Machine`. -/
structure TapeAct (kTM : ℕ) (State : Type) where
  /-- Next machine state. -/
  next : State
  /-- Optional write on the random-access index tape (`none` leaves unchanged). -/
  iWrite : Option (Option Bool) := none
  /-- Head direction on the random-access index tape. -/
  iDir : SignType := 0
  /-- Optional write on `tN`. -/
  wN : Option (Option Bool) := none
  /-- Head direction on `tN`. -/
  dN : SignType := 0
  /-- Optional write on `tW`. -/
  wW : Option (Option Bool) := none
  /-- Head direction on `tW`. -/
  dW : SignType := 0
  /-- Optional write on `tU`. -/
  wU : Option (Option Bool) := none
  /-- Head direction on `tU`. -/
  dU : SignType := 0
  /-- Optional write on `tG`. -/
  wG : Option (Option Bool) := none
  /-- Head direction on `tG`. -/
  dG : SignType := 0
  /-- Optional write on `tJ`. -/
  wJ : Option (Option Bool) := none
  /-- Head direction on `tJ`. -/
  dJ : SignType := 0
  /-- Optional write on `tU'`. -/
  wU' : Option (Option Bool) := none
  /-- Head direction on `tU'`. -/
  dU' : SignType := 0
  /-- Optional write on `tSc`. -/
  wSc : Option (Option Bool) := none
  /-- Head direction on `tSc`. -/
  dSc : SignType := 0
  /-- Optional write on `tIn`. -/
  wIn : Option (Option Bool) := none
  /-- Head direction on `tIn`. -/
  dIn : SignType := 0
  /-- Optional write on `tBnd`. -/
  wBnd : Option (Option Bool) := none
  /-- Head direction on `tBnd`. -/
  dBnd : SignType := 0
  /-- Per-tape optional writes on `tWork`. -/
  wWork : Fin kTM → Option (Option Bool) := fun _ => none
  /-- Per-tape head directions on `tWork`. -/
  dWork : Fin kTM → SignType := fun _ => 0
  /-- Per-tape optional writes on `tVis`. -/
  wVis : Fin kTM → Option (Option Bool) := fun _ => none
  /-- Per-tape head directions on `tVis`. -/
  dVis : Fin kTM → SignType := fun _ => 0

/-- Convert a `TapeAct` into a `RandomAccessAltAction`. -/
@[expose] def TapeAct.toAction {kTM : ℕ} {State : Type} (a : TapeAct kTM State)
    (is : Option Bool) (ws : Fin (9 + 2 * kTM) → Option Bool) :
    RandomAccessAltAction (9 + 2 * kTM) State where
  nextState := a.next
  indexWrite := a.iWrite.getD is
  indexDir := a.iDir
  workWrite j :=
    let opt := mkWork a.wN a.wW a.wU a.wG a.wJ a.wU' a.wSc a.wIn a.wBnd a.wWork a.wVis j
    opt.getD (ws j)
  workDir := mkWork a.dN a.dW a.dU a.dG a.dJ a.dU' a.dSc a.dIn a.dBnd a.dWork a.dVis

/-- Optional tape cell update at head position `p`. -/
@[expose] def updTape (t : ℤ → Option Bool) (p : ℤ) (w : Option (Option Bool)) :
    ℤ → Option Bool :=
  match w with
  | none => t
  | some v => Function.update t p v

private theorem updTape_eq_update {t : ℤ → Option Bool} {p : ℤ} (w : Option (Option Bool)) :
    Function.update t p (w.getD (t p)) = updTape t p w := by
  cases w with
  | none => exact Function.update_eq_self p t
  | some v => rfl

/-- Apply a `TapeAct` functionally to a `TapeState`. -/
@[expose] def TapeState.applyAct {kTM : ℕ} {State : Type} (ts : TapeState kTM)
    (a : TapeAct kTM State) : TapeState kTM where
  idxT := updTape ts.idxT ts.idxP a.iWrite
  idxP := ts.idxP + (a.iDir : ℤ)
  tN := updTape ts.tN ts.pN a.wN
  pN := ts.pN + (a.dN : ℤ)
  tW := updTape ts.tW ts.pW a.wW
  pW := ts.pW + (a.dW : ℤ)
  tU := updTape ts.tU ts.pU a.wU
  pU := ts.pU + (a.dU : ℤ)
  tG := updTape ts.tG ts.pG a.wG
  pG := ts.pG + (a.dG : ℤ)
  tJ := updTape ts.tJ ts.pJ a.wJ
  pJ := ts.pJ + (a.dJ : ℤ)
  tU' := updTape ts.tU' ts.pU' a.wU'
  pU' := ts.pU' + (a.dU' : ℤ)
  tSc := updTape ts.tSc ts.pSc a.wSc
  pSc := ts.pSc + (a.dSc : ℤ)
  tIn := updTape ts.tIn ts.pIn a.wIn
  pIn := ts.pIn + (a.dIn : ℤ)
  tBnd := updTape ts.tBnd ts.pBnd a.wBnd
  pBnd := ts.pBnd + (a.dBnd : ℤ)
  tWork i := updTape (ts.tWork i) (ts.pWork i) (a.wWork i)
  pWork i := ts.pWork i + (a.dWork i : ℤ)
  tVis i := updTape (ts.tVis i) (ts.pVis i) (a.wVis i)
  pVis i := ts.pVis i + (a.dVis i : ℤ)

/-- One-step `RandomAccessAltMachine.next` evaluation on `TapeState.toCfg`. -/
theorem next_toCfg_of_action {kTM : ℕ} {State : Type}
    (M : RandomAccessAltMachine (9 + 2 * kTM) State) (input : List Bool) (b : Bool)
    (ts : TapeState kTM) (q : State) (st : ℕ) (a : TapeAct kTM State)
    (hk : M.kind q = .existential ∨ M.kind q = .universal)
    (htr : M.tr q (input[(ts.toCfg q st).indexAddr]?) (ts.idxT ts.idxP)
      (mkWork (ts.tN ts.pN) (ts.tW ts.pW) (ts.tU ts.pU) (ts.tG ts.pG) (ts.tJ ts.pJ)
        (ts.tU' ts.pU') (ts.tSc ts.pSc) (ts.tIn ts.pIn) (ts.tBnd ts.pBnd)
        (fun i => ts.tWork i (ts.pWork i)) (fun i => ts.tVis i (ts.pVis i))) b =
      a.toAction (ts.idxT ts.idxP)
        (mkWork (ts.tN ts.pN) (ts.tW ts.pW) (ts.tU ts.pU) (ts.tG ts.pG) (ts.tJ ts.pJ)
          (ts.tU' ts.pU') (ts.tSc ts.pSc) (ts.tIn ts.pIn) (ts.tBnd ts.pBnd)
          (fun i => ts.tWork i (ts.pWork i)) (fun i => ts.tVis i (ts.pVis i)))) :
    M.next input b (ts.toCfg q st) = (ts.applyAct a).toCfg a.next (st + 1) := by
  have hws : (fun j => (ts.toCfg q st).workTapes j ((ts.toCfg q st).workTapePos j)) =
      mkWork (ts.tN ts.pN) (ts.tW ts.pW) (ts.tU ts.pU) (ts.tG ts.pG) (ts.tJ ts.pJ)
        (ts.tU' ts.pU') (ts.tSc ts.pSc) (ts.tIn ts.pIn) (ts.tBnd ts.pBnd)
        (fun i => ts.tWork i (ts.pWork i)) (fun i => ts.tVis i (ts.pVis i)) :=
    mkWork_comp₂ (fun (f : ℤ → Option Bool) (p : ℤ) => f p) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _
  have hupd_w : ∀ t p w, updTape t p w = Function.update t p (w.getD (t p)) :=
    fun _ _ w => (updTape_eq_update w).symm
  dsimp only [TapeState.toCfg] at hws htr
  unfold RandomAccessAltMachine.next
  rcases hk with hk | hk <;> simp only [TapeState.toCfg, hk] <;>
    · rw [show (fun j => (mkWork ts.tN ts.tW ts.tU ts.tG ts.tJ ts.tU' ts.tSc ts.tIn ts.tBnd
          ts.tWork ts.tVis j) (mkWork ts.pN ts.pW ts.pU ts.pG ts.pJ ts.pU' ts.pSc ts.pIn ts.pBnd
          ts.pWork ts.pVis j)) = _ from hws, htr]
      simp only [TapeAct.toAction, TapeState.applyAct, updTape_eq_update]
      congr 1
      · rw [← hws, mkWork_comp₃ (fun t p w => Function.update t p (Option.getD w (t p)))]
        simp only [hupd_w]
      · exact mkWork_comp₂ (fun p (d : SignType) => p + (d : ℤ)) _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _

/-- Forward `K + 1`-step sweep from head `0` to `K` followed by turnaround. -/
theorem detRun_fwd_up {kTM : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine (9 + 2 * kTM) State) (w : List Bool)
    (q qNext : State) (tsOf : ℕ → TapeState kTM) (qAt : ℕ → State)
    (tsMid : TapeState kTM) (K st0 : ℕ)
    (hq0 : qAt 0 = q)
    (hkq : ∀ k ≤ K, M.kind (qAt k) = if isUniv then .universal else .existential)
    (hstep : ∀ k < K, ∀ b, M.next w b ((tsOf k).toCfg (qAt k) (st0 + k)) =
      (tsOf (k + 1)).toCfg (qAt (k + 1)) (st0 + (k + 1)))
    (hsw : ∀ b, M.next w b ((tsOf K).toCfg (qAt K) (st0 + K)) =
      tsMid.toCfg qNext (st0 + (K + 1))) :
    DetRun isUniv M w (K + 1) ((tsOf 0).toCfg q st0) (tsMid.toCfg qNext (st0 + (K + 1))) := by
  have hfwd := DetRun.iterate isUniv M w 1
    (fun k => (tsOf k).toCfg (qAt k) (st0 + k)) K
    (fun k hk => hkq k (Nat.le_of_lt hk))
    (fun k hk => DetRun.single isUniv M w (hkq k (Nat.le_of_lt hk)) (hstep k hk))
  have hfwd' : DetRun isUniv M w K ((tsOf 0).toCfg q st0)
      ((tsOf K).toCfg (qAt K) (st0 + K)) := by
    simpa only [Nat.one_mul, hq0, add_zero] using hfwd
  exact hfwd'.trans (DetRun.single isUniv M w (hkq K le_rfl) hsw) (hkq K le_rfl)

/-- Backward `K + 1`-step rewind sweep from head `K - 1` down to `-1` and turnaround. -/
theorem detRun_rew_down {kTM : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine (9 + 2 * kTM) State) (w : List Bool)
    (q qNext : State) (tsOf : ℤ → TapeState kTM) (tsEnd : TapeState kTM)
    (K st0 : ℕ)
    (hkq : M.kind q = if isUniv then .universal else .existential)
    (hstep : ∀ k < K, ∀ b, M.next w b ((tsOf (k : ℤ)).toCfg q (st0 + (K - (k + 1)))) =
      (tsOf ((k : ℤ) - 1)).toCfg q (st0 + (K - k)))
    (hend : ∀ b, M.next w b ((tsOf (-1)).toCfg q (st0 + K)) =
      tsEnd.toCfg qNext (st0 + (K + 1))) :
    DetRun isUniv M w (K + 1)
      ((tsOf ((K : ℤ) - 1)).toCfg q st0) (tsEnd.toCfg qNext (st0 + (K + 1))) := by
  have hrew := DetRun.iterate_down isUniv M w 1
    (fun k => (tsOf ((k : ℤ) - 1)).toCfg q (st0 + (K - k))) K
    (fun _ _ => hkq) fun k hk => DetRun.single isUniv M w hkq fun b => by
      have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by
        push_cast
        omega
      rw [hcast]
      exact hstep k hk b
  have hrew' : DetRun isUniv M w K
      ((tsOf ((K : ℤ) - 1)).toCfg q st0) ((tsOf (-1)).toCfg q (st0 + K)) := by
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero]
      using hrew
  exact hrew'.trans (DetRun.single isUniv M w hkq hend) hkq

/-! ### Boundary tape helpers -/

/-- Left-end boundary marker at `z = 0` during DCL serialization. -/
@[expose] def bndTape (z : ℤ) : Option Bool :=
  if z = 0 then some false else none

/-- Both-end boundary markers (`z = 0` and `z = len + 1`) during TM simulation. -/
@[expose] def simTapeBnd (len : ℕ) (z : ℤ) : Option Bool :=
  if z = 0 then some false else if z = (len + 1 : ℤ) then some true else none

/-- `simTapeBnd len` holds `some false` at `0`. -/
theorem simTapeBnd_zero (len : ℕ) : simTapeBnd len 0 = some false := by
  simp only [simTapeBnd, ↓reduceIte]

/-- `simTapeBnd len` is blank on `[1, len]`. -/
theorem simTapeBnd_inner {len : ℕ} {z : ℤ} (h1 : 1 ≤ z) (h2 : z ≤ len) :
    simTapeBnd len z = none := by
  simp only [simTapeBnd, show z ≠ 0 by omega, show z ≠ (len + 1 : ℤ) by omega, ↓reduceIte]

/-! ### Machine state definitions and transition table -/

/-- Source selector for an argument of a `DCLCall`. -/
inductive ArgSrc where
  | const0
  | const1
  | const2
  | tapeN
  | tapeU
  | tapeG
  | tapeJ
  | tapeU'
  deriving DecidableEq

instance : Finite ArgSrc :=
  Finite.of_equiv (Fin 8)
    { toFun := ![.const0, .const1, .const2, .tapeN, .tapeU, .tapeG, .tapeJ, .tapeU']
      invFun
        | .const0 => 0
        | .const1 => 1
        | .const2 => 2
        | .tapeN => 3
        | .tapeU => 4
        | .tapeG => 5
        | .tapeJ => 6
        | .tapeU' => 7
      left_inv := by
        intro x
        fin_cases x <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

/-- Evaluate an `ArgSrc` selector against concrete register values `n`, `u`, `g`, `j`, `u'`. -/
@[expose] def ArgSrc.eval : ArgSrc → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .const0, _, _, _, _, _ => 0
  | .const1, _, _, _, _, _ => 1
  | .const2, _, _, _, _, _ => 2
  | .tapeN, n, _, _, _, _ => n
  | .tapeU, _, u, _, _, _ => u
  | .tapeG, _, _, g, _, _ => g
  | .tapeJ, _, _, _, j, _ => j
  | .tapeU', _, _, _, _, u' => u'

/-- Extract small constant `0..2` from an `ArgSrc`, or `none` for register sources. -/
@[expose] def ArgSrc.constFin : ArgSrc → Option (Fin 3)
  | .const0 => some 0
  | .const1 => some 1
  | .const2 => some 2
  | _ => none

/-- Tape agreement invariant: the backing tape of `src` holds `tapeBits W v` at head `0`. -/
@[expose] def TapeState.HasSrc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (W v : ℕ) : Prop :=
  match src with
  | .tapeN => ts.tN = tapeBits W v ∧ ts.pN = 0
  | .tapeU => ts.tU = tapeBits W v ∧ ts.pU = 0
  | .tapeG => ts.tG = tapeBits W v ∧ ts.pG = 0
  | .tapeJ => ts.tJ = tapeBits W v ∧ ts.pJ = 0
  | .tapeU' => ts.tU' = tapeBits W v ∧ ts.pU' = 0
  | _ => True

/-- Continuation tag specifying where control resumes after a DCL query. -/
inductive DCLCont (d : ℕ) where
  | afterOutput
  | afterKind (r' : Fin d) (neg : Bool) (kind : Fin 3)
  | afterEdge (isUniv : Bool) (r' : Fin d) (neg : Bool)

instance (d : ℕ) : Finite (DCLCont d) :=
  Finite.of_equiv (Unit ⊕ (Fin d × Bool × Fin 3) ⊕ (Bool × Fin d × Bool))
    { toFun
        | .inl () => .afterOutput
        | .inr (.inl ⟨r', neg, k⟩) => .afterKind r' neg k
        | .inr (.inr ⟨u, r', neg⟩) => .afterEdge u r' neg
      invFun
        | .afterOutput => .inl ()
        | .afterKind r' neg k => .inr (.inl ⟨r', neg, k⟩)
        | .afterEdge u r' neg => .inr (.inr ⟨u, r', neg⟩)
      left_inv := by rintro (_ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

/-- Packaged binary DCL query call and continuation for `ac0Machine`. -/
structure DCLCall (d : ℕ) where
  /-- Whether states in this DCL call run in universal (`true`) or existential (`false`) mode. -/
  isUniv : Bool
  /-- Query selector (`0` = output wire, `1` = gate kind, `2` = edge). -/
  tag : Fin 3
  /-- Source for query argument `0`. -/
  a0 : ArgSrc
  /-- Source for query argument `1`. -/
  a1 : ArgSrc
  /-- Source for query argument `2`. -/
  a2 : ArgSrc
  /-- Continuation tag dispatched after the DCL TM halts. -/
  cont : DCLCont d

instance (d : ℕ) : Finite (DCLCall d) :=
  Finite.of_equiv (Bool × Fin 3 × ArgSrc × ArgSrc × ArgSrc × DCLCont d)
    { toFun := fun ⟨u, t, a0, a1, a2, c⟩ => ⟨u, t, a0, a1, a2, c⟩
      invFun := fun ⟨u, t, a0, a1, a2, c⟩ => ⟨u, t, a0, a1, a2, c⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Control states for Phase 2 width-ruler and `tN` construction. -/
inductive InitWNSt (Kw Cw : ℕ) where
  | mul (r : Fin Kw)
  | const (c : Fin Cw)
  | rewSc0
  | rewSc
  | rewW0
  | rewW
  | copyN
  | padN
  | eraseSc0
  | eraseSc
  | rewNW
  | incN (carry : Bool)
  | rewEnd

instance (Kw Cw : ℕ) : Finite (InitWNSt Kw Cw) :=
  Finite.of_equiv (Fin Kw ⊕ Fin Cw ⊕ Bool ⊕ Fin 10)
    { toFun
        | .inl r => .mul r
        | .inr (.inl c) => .const c
        | .inr (.inr (.inl b)) => .incN b
        | .inr (.inr (.inr 0)) => .rewSc0
        | .inr (.inr (.inr 1)) => .rewSc
        | .inr (.inr (.inr 2)) => .rewW0
        | .inr (.inr (.inr 3)) => .rewW
        | .inr (.inr (.inr 4)) => .copyN
        | .inr (.inr (.inr 5)) => .padN
        | .inr (.inr (.inr 6)) => .eraseSc0
        | .inr (.inr (.inr 7)) => .eraseSc
        | .inr (.inr (.inr 8)) => .rewNW
        | .inr (.inr (.inr 9)) => .rewEnd
      invFun
        | .mul r => .inl r
        | .const c => .inr (.inl c)
        | .incN b => .inr (.inr (.inl b))
        | .rewSc0 => .inr (.inr (.inr 0))
        | .rewSc => .inr (.inr (.inr 1))
        | .rewW0 => .inr (.inr (.inr 2))
        | .rewW => .inr (.inr (.inr 3))
        | .copyN => .inr (.inr (.inr 4))
        | .padN => .inr (.inr (.inr 5))
        | .eraseSc0 => .inr (.inr (.inr 6))
        | .eraseSc => .inr (.inr (.inr 7))
        | .rewNW => .inr (.inr (.inr 8))
        | .rewEnd => .inr (.inr (.inr 9))
      left_inv := by
        rintro (r | c | b | x)
        · rfl
        · rfl
        · rfl
        · fin_cases x <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

/-- Control states for Phase 5 alternating depth-bounded circuit evaluation. -/
inductive EvalSt (d : ℕ) where
  | guessOutFwd
  | guessOutRew
  | checkInput (r : Fin (d + 1)) (neg : Bool)
  | cmpFwd (r : Fin (d + 1)) (neg : Bool) (cmp : Ordering)
  | cmpRew (r : Fin (d + 1)) (neg : Bool) (cmp : Ordering)
  | copyIdx (r : Fin (d + 1)) (neg : Bool)
  | readIdx (neg : Bool)
  | subFwd (r' : Fin d) (neg : Bool) (borrow : Bool)
  | subRew (r' : Fin d) (neg : Bool)
  | guessNotFwd (r' : Fin d) (neg : Bool)
  | guessNotRew (r' : Fin d) (neg : Bool)
  | moveU'ToUFwd (r : Fin (d + 1)) (neg : Bool)
  | moveU'ToURew (r : Fin (d + 1)) (neg : Bool)
  | guessJFwd (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | guessJRew (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | guessU'Fwd (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | guessU'Rew (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | eraseGJ1Fwd (r' : Fin d) (neg : Bool)
  | eraseGJ1Rew (r' : Fin d) (neg : Bool)
  | eraseGJ2Fwd (r' : Fin d) (neg : Bool)
  | eraseGJ2Rew (r' : Fin d) (neg : Bool)
  | acc
  | rej

instance (d : ℕ) : Finite (EvalSt d) :=
  let key : EvalSt d → Fin 23 × Option (Fin (d + 1)) × Option (Fin d) × Bool × Bool × Ordering :=
    fun
      | .guessOutFwd => (0, none, none, false, false, .eq)
      | .guessOutRew => (1, none, none, false, false, .eq)
      | .checkInput r neg => (2, some r, none, neg, false, .eq)
      | .cmpFwd r neg c => (3, some r, none, neg, false, c)
      | .cmpRew r neg c => (4, some r, none, neg, false, c)
      | .copyIdx r neg => (5, some r, none, neg, false, .eq)
      | .readIdx neg => (6, none, none, neg, false, .eq)
      | .subFwd r' neg b => (7, none, some r', neg, b, .eq)
      | .subRew r' neg => (8, none, some r', neg, false, .eq)
      | .guessNotFwd r' neg => (9, none, some r', neg, false, .eq)
      | .guessNotRew r' neg => (10, none, some r', neg, false, .eq)
      | .moveU'ToUFwd r neg => (11, some r, none, neg, false, .eq)
      | .moveU'ToURew r neg => (12, some r, none, neg, false, .eq)
      | .guessJFwd u r' neg => (13, none, some r', neg, u, .eq)
      | .guessJRew u r' neg => (14, none, some r', neg, u, .eq)
      | .guessU'Fwd u r' neg => (15, none, some r', neg, u, .eq)
      | .guessU'Rew u r' neg => (16, none, some r', neg, u, .eq)
      | .eraseGJ1Fwd r' neg => (17, none, some r', neg, false, .eq)
      | .eraseGJ1Rew r' neg => (18, none, some r', neg, false, .eq)
      | .eraseGJ2Fwd r' neg => (19, none, some r', neg, false, .eq)
      | .eraseGJ2Rew r' neg => (20, none, some r', neg, false, .eq)
      | .acc => (21, none, none, false, false, .eq)
      | .rej => (22, none, none, false, false, .eq)
  Finite.of_injective key fun a b h => by cases a <;> cases b <;> simp_all [key]

/-- Control states for Phase 4 DCL serialization, TM simulation, and cleanup. -/
inductive DCLPhase (kTM : ℕ) (StateTM : Type) where
  | initBnd
  | fieldStart (idx : Fin 5)
  | emitConst (idx : Fin 5) (val : Fin 3) (pos : Fin 6)
  | copyToSc (idx : Fin 5) (src : ArgSrc)
  | stripSc (idx : Fin 5) (src : ArgSrc)
  | rewSc (idx : Fin 5) (src : ArgSrc)
  | emitSc (idx : Fin 5)
  | emitScBit (idx : Fin 5) (b : Bool)
  | eraseSc (idx : Fin 5)
  | finishIn
  | rewIn
  | startTM
  | sim (q : StateTM) (out : Bool)
  | markLast (out : Bool)
  | cleanInR (out : Bool)
  | cleanInL (out : Bool)
  | cleanW1 (out : Bool) (i : Fin kTM)
  | cleanW2 (out : Bool) (i : Fin kTM)
  | cleanW3 (out : Bool) (i : Fin kTM)
  | cleanW4 (out : Bool) (i : Fin kTM)

instance (kTM : ℕ) (StateTM : Type) [Finite StateTM] :
    Finite (DCLPhase kTM StateTM) :=
  let key : DCLPhase kTM StateTM →
      Fin 20 × Fin 5 × Fin 3 × Fin 6 × ArgSrc × Bool × Option StateTM × Option (Fin kTM) :=
    fun
      | .initBnd => (0, 0, 0, 0, .const0, false, none, none)
      | .fieldStart i => (1, i, 0, 0, .const0, false, none, none)
      | .emitConst i v p => (2, i, v, p, .const0, false, none, none)
      | .copyToSc i s => (3, i, 0, 0, s, false, none, none)
      | .stripSc i s => (4, i, 0, 0, s, false, none, none)
      | .rewSc i s => (5, i, 0, 0, s, false, none, none)
      | .emitSc i => (6, i, 0, 0, .const0, false, none, none)
      | .emitScBit i b => (7, i, 0, 0, .const0, b, none, none)
      | .eraseSc i => (8, i, 0, 0, .const0, false, none, none)
      | .finishIn => (9, 0, 0, 0, .const0, false, none, none)
      | .rewIn => (10, 0, 0, 0, .const0, false, none, none)
      | .startTM => (11, 0, 0, 0, .const0, false, none, none)
      | .sim q o => (12, 0, 0, 0, .const0, o, some q, none)
      | .markLast o => (13, 0, 0, 0, .const0, o, none, none)
      | .cleanInR o => (14, 0, 0, 0, .const0, o, none, none)
      | .cleanInL o => (15, 0, 0, 0, .const0, o, none, none)
      | .cleanW1 o i => (16, 0, 0, 0, .const0, o, none, some i)
      | .cleanW2 o i => (17, 0, 0, 0, .const0, o, none, some i)
      | .cleanW3 o i => (18, 0, 0, 0, .const0, o, none, some i)
      | .cleanW4 o i => (19, 0, 0, 0, .const0, o, none, some i)
  Finite.of_injective key fun a b h => by cases a <;> cases b <;> simp_all [key]

/-- Total control state type of `ac0Machine`. -/
abbrev AC0State (Kw Cw d kTM : ℕ) (StateTM : Type) : Type :=
  FindMaxSt ⊕ InitWNSt Kw Cw ⊕ EvalSt d ⊕ (DCLCall d × DCLPhase kTM StateTM)

/-- Bit emission table for small constants `0..2` (optionally delimited). -/
@[expose] def constEmitList (delim : Bool) (v : Fin 3) : List Bool :=
  match delim, v with
  | false, 0 => []
  | false, 1 => [true]
  | false, 2 => [false, true]
  | true, 0 => [false]
  | true, 1 => [true, true, false]
  | true, 2 => [true, false, true, true, false]

/-- `constEmitList delim v` has length at most `5`. -/
theorem length_constEmitList_le (delim : Bool) (v : Fin 3) :
    (constEmitList delim v).length ≤ 5 := by
  fin_cases v <;> cases delim <;> decide

/-- Select the `idx`-th field source of a `DCLCall`. -/
@[expose] def callFieldSrc {d : ℕ} (call : DCLCall d) (idx : Fin 5) : ArgSrc :=
  match idx with
  | 0 => match call.tag with | 0 => .const0 | 1 => .const1 | 2 => .const2
  | 1 => .tapeN
  | 2 => call.a0
  | 3 => call.a1
  | 4 => call.a2

/-- Alternation state kind assignment for `AC0State`. -/
@[expose] def ac0Kind {Kw Cw d kTM : ℕ} {StateTM : Type} :
    AC0State Kw Cw d kTM StateTM → AltStateKind
  | .inl _ => .existential
  | .inr (.inl _) => .existential
  | .inr (.inr (.inl .acc)) => .accept
  | .inr (.inr (.inl .rej)) => .reject
  | .inr (.inr (.inl (.guessJFwd true _ _))) => .universal
  | .inr (.inr (.inl (.guessJRew true _ _))) => .universal
  | .inr (.inr (.inl (.guessU'Fwd true _ _))) => .universal
  | .inr (.inr (.inl (.guessU'Rew true _ _))) => .universal
  | .inr (.inr (.inl _)) => .existential
  | .inr (.inr (.inr (call, _))) => if call.isUniv then .universal else .existential

/-- Dispatch the next `AC0State` from a `DCLCont` and Boolean TM output `out`. -/
@[expose] def ac0ReturnCont {Kw Cw d kTM : ℕ} {StateTM : Type} (out : Bool) :
    DCLCont d → AC0State Kw Cw d kTM StateTM
  | .afterOutput =>
    if out then .inr (.inr (.inl (.moveU'ToUFwd ⟨d, Nat.lt_succ_self d⟩ false)))
    else .inr (.inr (.inl .rej))
  | .afterKind r' neg 0 =>
    if out then .inr (.inr (.inl (.guessNotFwd r' neg)))
    else .inr (.inr (.inr (⟨false, 1, .tapeG, .const1, .const0, .afterKind r' neg 1⟩, .initBnd)))
  | .afterKind r' neg 1 =>
    if out then .inr (.inr (.inl (.guessJFwd (!neg) r' neg)))
    else .inr (.inr (.inr (⟨false, 1, .tapeG, .const2, .const0, .afterKind r' neg 2⟩, .initBnd)))
  | .afterKind r' neg 2 =>
    if out then .inr (.inr (.inl (.guessJFwd neg r' neg)))
    else .inr (.inr (.inl .rej))
  | .afterEdge isUniv r' neg =>
    if out then .inr (.inr (.inl (.eraseGJ1Fwd r' neg)))
    else if isUniv then .inr (.inr (.inl .acc)) else .inr (.inr (.inl .rej))

/-- Phase 2 single-step `TapeAct` transition table. -/
@[expose] def initWNAct {Kw Cw d kTM : ℕ} {StateTM : Type} (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (q : InitWNSt Kw Cw) (wW wN wSc : Option Bool) :
    TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
  match q with
  | .mul r =>
    match wSc with
    | some _ =>
      if hr : r.val + 1 < Kw then
        { next := .inr (.inl (.mul ⟨r.val + 1, hr⟩)), wW := some (some false), dW := 1 }
      else
        { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), wW := some (some false), dW := 1, dSc := 1 }
    | none => { next := .inr (.inl (.const ⟨0, Cwpos⟩)) }
  | .const c =>
    if hc : c.val + 1 < Cw then
      { next := .inr (.inl (.const ⟨c.val + 1, hc⟩)), wW := some (some false), dW := 1 }
    else
      { next := .inr (.inl .rewSc0), wW := some (some false), dW := 1 }
  | .rewSc0 => { next := .inr (.inl .rewSc), dSc := -1 }
  | .rewSc =>
    match wSc with
    | some _ => { next := .inr (.inl .rewSc), dSc := -1 }
    | none => { next := .inr (.inl .rewW0), dSc := 1 }
  | .rewW0 => { next := .inr (.inl .rewW), dW := -1 }
  | .rewW =>
    match wW with
    | some _ => { next := .inr (.inl .rewW), dW := -1 }
    | none => { next := .inr (.inl .copyN), dW := 1 }
  | .copyN =>
    match wSc with
    | some bit => { next := .inr (.inl .copyN), wN := some (some bit), dN := 1, dW := 1, dSc := 1 }
    | none => { next := .inr (.inl .padN) }
  | .padN =>
    match wW with
    | some _ => { next := .inr (.inl .padN), wN := some (some false), dN := 1, dW := 1 }
    | none => { next := .inr (.inl .eraseSc0), dN := -1, dW := -1, dSc := -1 }
  | .eraseSc0 => { next := .inr (.inl .eraseSc) }
  | .eraseSc =>
    match wSc with
    | some _ => { next := .inr (.inl .eraseSc), wSc := some none, dSc := -1 }
    | none => { next := .inr (.inl .rewNW), dSc := 1 }
  | .rewNW =>
    match wW with
    | some _ => { next := .inr (.inl .rewNW), dN := -1, dW := -1 }
    | none => { next := .inr (.inl (.incN true)), dN := 1, dW := 1 }
  | .incN carry =>
    match wW with
    | some _ =>
      let bit := wN.getD false
      { next := .inr (.inl (.incN (bit && carry))),
        wN := some (some (bit ^^ carry)), dN := 1, dW := 1 }
    | none => { next := .inr (.inl .rewEnd), dN := -1, dW := -1 }
  | .rewEnd =>
    match wW with
    | some _ => { next := .inr (.inl .rewEnd), dN := -1, dW := -1 }
    | none => { next := .inr (.inr (.inl .guessOutFwd)), dN := 1, dW := 1 }

/-- Phase 5 single-step `TapeAct` transition table. -/
@[expose] def evalAct {Kw Cw d kTM : ℕ} {StateTM : Type} (q : EvalSt d) (ib : Option Bool)
    (wN wW wU wU' : Option Bool) (b : Bool) : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
  match q with
  | .guessOutFwd =>
    match wW with
    | some _ => { next := .inr (.inr (.inl .guessOutFwd)), wU' := some (some b), dW := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl .guessOutRew)), dW := -1, dU' := -1 }
  | .guessOutRew =>
    match wW with
    | some _ => { next := .inr (.inr (.inl .guessOutRew)), dW := -1, dU' := -1 }
    | none =>
      { next := .inr (.inr (.inr (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))),
        dW := 1, dU' := 1 }
  | .checkInput r neg => { next := .inr (.inr (.inl (.cmpFwd r neg .eq))) }
  | .cmpFwd r neg cmp =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.cmpFwd r neg (updateCmp cmp (wU.getD false) (wN.getD false))))),
        dW := 1, dU := 1, dN := 1 }
    | none => { next := .inr (.inr (.inl (.cmpRew r neg cmp))), dW := -1, dU := -1, dN := -1 }
  | .cmpRew r neg cmp =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.cmpRew r neg cmp))), dW := -1, dU := -1, dN := -1 }
    | none =>
      if cmp = .lt then
        { next := .inr (.inr (.inl (.copyIdx r neg))), dW := 1, dU := 1, dN := 1 }
      else if hr : r.val = 0 then
        { next := .inr (.inr (.inl .rej)), dW := 1, dU := 1, dN := 1 }
      else
        { next := .inr (.inr (.inl (.subFwd ⟨r.val - 1, by omega⟩ neg false))),
          dW := 1, dU := 1, dN := 1 }
  | .copyIdx r neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.copyIdx r neg))),
        iWrite := some wU, iDir := 1, dW := 1, dU := 1 }
    | none => { next := .inr (.inr (.inl (.readIdx neg))) }
  | .readIdx neg =>
    match ib with
    | some bit => { next := .inr (.inr (.inl (if bit == !neg then .acc else .rej))) }
    | none => { next := .inr (.inr (.inl .rej)) }
  | .subFwd r' neg bw =>
    match wW with
    | some _ =>
      let bu := wU.getD false
      let bn := wN.getD false
      { next := .inr (.inr (.inl (.subFwd r' neg (subBorrow bu bn bw)))),
        wG := some (some (subBit bu bn bw)), dW := 1, dU := 1, dN := 1, dG := 1 }
    | none =>
      { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
  | .subRew r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
    | none =>
      { next := .inr (.inr (.inr
          (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))),
        dW := 1, dU := 1, dN := 1, dG := 1 }
  | .guessNotFwd r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.guessNotFwd r' neg))),
        wU' := some (some b), dW := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl (.guessNotRew r' neg))), dW := -1, dU' := -1 }
  | .guessNotRew r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.guessNotRew r' neg))), dW := -1, dU' := -1 }
    | none =>
      { next := .inr (.inr (.inr (⟨false, 2, .tapeG, .const0, .tapeU', .afterEdge false r' (!neg)⟩,
          .initBnd))),
        dW := 1, dU' := 1 }
  | .moveU'ToUFwd r neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.moveU'ToUFwd r neg))),
        wU := some wU', wU' := some none, dW := 1, dU := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
  | .moveU'ToURew r neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
    | none => { next := .inr (.inr (.inl (.checkInput r neg))), dW := 1, dU := 1, dU' := 1 }
  | .guessJFwd isUniv r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.guessJFwd isUniv r' neg))),
        wJ := some (some b), dW := 1, dJ := 1 }
    | none => { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
  | .guessJRew isUniv r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
    | none => { next := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg))), dW := 1, dJ := 1 }
  | .guessU'Fwd isUniv r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg))),
        wU' := some (some b), dW := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl (.guessU'Rew isUniv r' neg))), dW := -1, dU' := -1 }
  | .guessU'Rew isUniv r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.guessU'Rew isUniv r' neg))), dW := -1, dU' := -1 }
    | none =>
      { next := .inr (.inr (.inr (⟨isUniv, 2, .tapeG, .tapeJ, .tapeU', .afterEdge isUniv r' neg⟩,
          .initBnd))),
        dW := 1, dU' := 1 }
  | .eraseGJ1Fwd r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.eraseGJ1Fwd r' neg))), wG := some none, dW := 1, dG := 1 }
    | none => { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 }
  | .eraseGJ1Rew r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 }
    | none => { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), dW := 1, dG := 1 }
  | .eraseGJ2Fwd r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), wJ := some none, dW := 1, dJ := 1 }
    | none => { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 }
  | .eraseGJ2Rew r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 }
    | none => { next := .inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg))), dW := 1, dJ := 1 }
  | .acc => { next := .inr (.inr (.inl .acc)) }
  | .rej => { next := .inr (.inr (.inl .rej)) }

/-- Read the current bit of work-tape source `src`. -/
@[expose] def readArgSrc {kTM : ℕ} (ws : Fin (9 + 2 * kTM) → Option Bool) : ArgSrc → Option Bool
  | .tapeN => ws (tN kTM)
  | .tapeU => ws (tU kTM)
  | .tapeG => ws (tG kTM)
  | .tapeJ => ws (tJ kTM)
  | .tapeU' => ws (tU' kTM)
  | _ => none

/-- Override the head-direction field of `a` corresponding to `src`. -/
@[expose] def dirArgSrc {kTM : ℕ} {State : Type} (src : ArgSrc) (d : SignType)
    (a : TapeAct kTM State) : TapeAct kTM State :=
  match src with
  | .tapeN => { a with dN := d }
  | .tapeU => { a with dU := d }
  | .tapeG => { a with dG := d }
  | .tapeJ => { a with dJ := d }
  | .tapeU' => { a with dU' := d }
  | _ => a

/-- `dirArgSrc` preserves `next`. -/
@[simp]
theorem dirArgSrc_next {kTM : ℕ} {State : Type} (src : ArgSrc) (d : SignType)
    (a : TapeAct kTM State) : (dirArgSrc src d a).next = a.next := by
  cases src <;> rfl

private theorem constEmitList_lt_of_getElem?_eq_some (delim : Bool) (val : Fin 3)
    {pos : ℕ} {bit : Bool} (hget : (constEmitList delim val)[pos]? = some bit) :
    pos + 1 < 6 := by
  have hlen := length_constEmitList_le delim val
  have hlt : pos < (constEmitList delim val).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  omega

/-- Advance to the next DCL query field or `finishIn`. -/
@[expose] def dclNextField {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) (idx : Fin 5) :
    AC0State Kw Cw d kTM StateTM :=
  if h : idx.val + 1 < 5 then .inr (.inr (.inr (call, .fieldStart ⟨idx.val + 1, h⟩)))
  else .inr (.inr (.inr (call, .finishIn)))

/-- `dclNextField` at field `0` advances to field `1`. -/
theorem dclNextField_0 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 0 =
      .inr (.inr (.inr (call, .fieldStart 1))) := rfl

/-- `dclNextField` at field `1` advances to field `2`. -/
theorem dclNextField_1 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 1 =
      .inr (.inr (.inr (call, .fieldStart 2))) := rfl

/-- `dclNextField` at field `2` advances to field `3`. -/
theorem dclNextField_2 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 2 =
      .inr (.inr (.inr (call, .fieldStart 3))) := rfl

/-- `dclNextField` at field `3` advances to field `4`. -/
theorem dclNextField_3 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 3 =
      .inr (.inr (.inr (call, .fieldStart 4))) := rfl

/-- `dclNextField` at field `4` advances to `finishIn`. -/
theorem dclNextField_4 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 4 =
      .inr (.inr (.inr (call, .finishIn))) := rfl

/-- Phase 4 single-step `TapeAct` transition table for DCL calls. -/
noncomputable def dclFieldAct {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (ph : DCLPhase kTM StateTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
  match ph with
  | .initBnd =>
    { next := .inr (.inr (.inr (call, .fieldStart 0))),
      wBnd := some (some false), dIn := 1, dBnd := 1 }
  | .fieldStart idx =>
    match callFieldSrc call idx with
    | .const0 => { next := .inr (.inr (.inr (call, .emitConst idx 0 0))) }
    | .const1 => { next := .inr (.inr (.inr (call, .emitConst idx 1 0))) }
    | .const2 => { next := .inr (.inr (.inr (call, .emitConst idx 2 0))) }
    | src => { next := .inr (.inr (.inr (call, .copyToSc idx src))) }
  | .emitConst idx val pos =>
    match hget : (constEmitList (decide (idx.val < 4)) val)[pos.val]? with
    | some bit =>
      { next := .inr (.inr (.inr (call, .emitConst idx val
          ⟨pos.val + 1, constEmitList_lt_of_getElem?_eq_some (decide (idx.val < 4)) val hget⟩))),
        wIn := some (some bit), dIn := 1, dBnd := 1 }
    | none => { next := dclNextField call idx }
  | .copyToSc idx src =>
    match ws (tW kTM) with
    | some _ =>
      dirArgSrc src 1
        { next := .inr (.inr (.inr (call, .copyToSc idx src))),
          wSc := some (readArgSrc ws src), dW := 1, dSc := 1 }
    | none =>
      dirArgSrc src (-1)
        { next := .inr (.inr (.inr (call, .stripSc idx src))), dW := -1, dSc := -1 }
  | .stripSc idx src =>
    match ws (tW kTM), ws (tSc kTM) with
    | some _, some false =>
      dirArgSrc src (-1)
        { next := .inr (.inr (.inr (call, .stripSc idx src))),
          wSc := some none, dW := -1, dSc := -1 }
    | _, _ => { next := .inr (.inr (.inr (call, .rewSc idx src))) }
  | .rewSc idx src =>
    match ws (tW kTM) with
    | some _ =>
      dirArgSrc src (-1) { next := .inr (.inr (.inr (call, .rewSc idx src))), dW := -1, dSc := -1 }
    | none => dirArgSrc src 1 { next := .inr (.inr (.inr (call, .emitSc idx))), dW := 1, dSc := 1 }
  | .emitSc idx =>
    match ws (tSc kTM) with
    | some bit =>
      if idx.val < 4 then
        { next := .inr (.inr (.inr (call, .emitScBit idx bit))),
          wIn := some (some true), dIn := 1, dBnd := 1 }
      else
        { next := .inr (.inr (.inr (call, .emitSc idx))),
          wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
    | none =>
      if idx.val < 4 then
        { next := .inr (.inr (.inr (call, .eraseSc idx))),
          wIn := some (some false), dIn := 1, dBnd := 1, dW := -1, dSc := -1 }
      else
        { next := .inr (.inr (.inr (call, .eraseSc idx))), dW := -1, dSc := -1 }
  | .emitScBit idx bit =>
    { next := .inr (.inr (.inr (call, .emitSc idx))),
      wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
  | .eraseSc idx =>
    match ws (tW kTM) with
    | some _ =>
      { next := .inr (.inr (.inr (call, .eraseSc idx))), wSc := some none, dW := -1, dSc := -1 }
    | none => { next := dclNextField call idx, dW := 1, dSc := 1 }
  | .finishIn =>
    { next := .inr (.inr (.inr (call, .rewIn))), wBnd := some (some true), dIn := -1, dBnd := -1 }
  | .rewIn =>
    if ws (tBnd kTM) = some false then
      { next := .inr (.inr (.inr (call, .startTM))), dIn := 1, dBnd := 1 }
    else
      { next := .inr (.inr (.inr (call, .rewIn))), dIn := -1, dBnd := -1 }
  | .startTM =>
    { next := .inr (.inr (.inr (call, .sim tm.q₀ false))), wVis := fun _ => some (some false) }
  | .sim q out =>
    let act := tm.tr q (ws (tIn kTM)) (fun i => ws (tWork i))
    let iDir : SignType :=
      if ws (tBnd kTM) = some false ∧ act.inputTape = -1 then 0
      else if ws (tBnd kTM) = some true ∧ act.inputTape = 1 then 0
      else act.inputTape
    let out' := act.output.getD out
    let nextPh : DCLPhase kTM StateTM :=
      match act.state with
      | some q' => .sim q' out'
      | none => .markLast out'
    { next := .inr (.inr (.inr (call, nextPh))),
      dIn := iDir,
      dBnd := iDir,
      wWork := fun i => (act.workTapes i).1,
      dWork := fun i => (act.workTapes i).2,
      wVis := fun i => if (ws (tVis i)).isSome then none else some (some true),
      dVis := fun i => (act.workTapes i).2 }
  | .markLast out =>
    { next := .inr (.inr (.inr (call, .cleanInR out))),
      wVis := fun i => if (ws (tVis i)).isSome then none else some (some true) }
  | .cleanInR out =>
    if ws (tBnd kTM) = some true then
      { next := .inr (.inr (.inr (call, .cleanInL out))), wBnd := some none, dIn := -1, dBnd := -1 }
    else
      { next := .inr (.inr (.inr (call, .cleanInR out))), dIn := 1, dBnd := 1 }
  | .cleanInL out =>
    if ws (tBnd kTM) = some false then
      if hk : 0 < kTM then
        { next := .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩))), wBnd := some none }
      else
        { next := ac0ReturnCont out call.cont, wBnd := some none }
    else
      { next := .inr (.inr (.inr (call, .cleanInL out))), wIn := some none, dIn := -1, dBnd := -1 }
  | .cleanW1 out i =>
    match ws (tVis i) with
    | some _ =>
      { next := .inr (.inr (.inr (call, .cleanW1 out i))),
        dWork := Function.update (fun _ => 0) i 1,
        dVis := Function.update (fun _ => 0) i 1 }
    | none =>
      { next := .inr (.inr (.inr (call, .cleanW2 out i))),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
  | .cleanW2 out i =>
    match ws (tVis i) with
    | some true =>
      { next := .inr (.inr (.inr (call, .cleanW2 out i))),
        wWork := Function.update (fun _ => none) i (some none),
        wVis := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
    | _ =>
      { next := .inr (.inr (.inr (call, .cleanW3 out i))),
        wWork := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
  | .cleanW3 out i =>
    match ws (tVis i) with
    | some true =>
      { next := .inr (.inr (.inr (call, .cleanW3 out i))),
        wWork := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
    | _ =>
      { next := .inr (.inr (.inr (call, .cleanW4 out i))),
        dWork := Function.update (fun _ => 0) i 1,
        dVis := Function.update (fun _ => 0) i 1 }
  | .cleanW4 out i =>
    match ws (tVis i) with
    | some true =>
      { next := .inr (.inr (.inr (call, .cleanW4 out i))),
        wVis := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i 1,
        dVis := Function.update (fun _ => 0) i 1 }
    | _ =>
      if hi : i.val + 1 < kTM then
        { next := .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩))),
          wVis := Function.update (fun _ => none) i (some none) }
      else
        { next := ac0ReturnCont out call.cont,
          wVis := Function.update (fun _ => none) i (some none) }

/-- The alternating random-access Turing machine simulating a `DLOGTIME`-uniform `AC⁰` circuit. -/
@[expose] noncomputable def ac0Machine {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) :
    RandomAccessAltMachine (9 + 2 * kTM) (AC0State Kw Cw d kTM StateTM) where
  q₀ := .inl .checkZero
  kind := ac0Kind
  tr q ib is ws b :=
    match q with
    | .inl q' =>
      findMaxAction b0 b10 b11 (tSc kTM) Sum.inl (.inr (.inr (.inl .acc)))
        (.inr (.inr (.inl .rej))) (.inr (.inl (.mul ⟨0, Kwpos⟩))) q' ib is ws
    | .inr (.inl q') =>
      (initWNAct Kwpos Cwpos q' (ws (tW kTM)) (ws (tN kTM)) (ws (tSc kTM))).toAction is ws
    | .inr (.inr (.inl q')) =>
      (evalAct q' ib (ws (tN kTM)) (ws (tW kTM)) (ws (tU kTM)) (ws (tU' kTM)) b).toAction is ws
    | .inr (.inr (.inr (call, ph))) => (dclFieldAct tm call ph ws).toAction is ws

/-- `FindMaxSpec` witness for `ac0Machine`, discharging the `FindMax` length-discovery phase
via the shared `AlternatingLogTime` prefix. -/
theorem ac0Machine_findMaxSpec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) :
    FindMaxSpec (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) b0 b10 b11 (tSc kTM)
      Sum.inl (.inr (.inr (.inl .acc))) (.inr (.inr (.inl .rej)))
      (.inr (.inl (.mul ⟨0, Kwpos⟩))) where
  q₀_eq := rfl
  kind_embed _ := rfl
  kind_acc := rfl
  kind_rej := rfl
  tr_embed _ _ _ _ _ := rfl

/-- Identify `findMaxExitCfg` targeting `tSc kTM` with its `TapeState.toCfg` image. -/
theorem findMaxExitCfg_eq_tapeState {kTM Kw Cw d : ℕ} {StateTM : Type}
    (Kwpos : 0 < Kw) (L n st : ℕ) :
    findMaxExitCfg (k := 9 + 2 * kTM)
      (.inr (.inl (.mul ⟨0, Kwpos⟩)) : AC0State Kw Cw d kTM StateTM) (tSc kTM) L n st =
    ({ tSc := tapeBits L (n - 1) } : TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) st := by
  dsimp only [findMaxExitCfg, TapeState.toCfg]
  congr 1
  · funext j
    rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;>
      simp only [mkWork, tSc, Fin.ext_iff, Nat.reduceEqDiff, ↓reduceIte]
    split_ifs <;> rfl
  · exact (mkWork_const 0).symm

/-- State kind of any `DCLPhase` state in `ac0Machine`. -/
theorem dcl_kind_eq {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (call : DCLCall d) (ph : DCLPhase kTM StateTM) :
    (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := rfl

/-- Single-step `next` evaluation on a `DCLPhase` state via `dclFieldAct`. -/
theorem dcl_next_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (w : List Bool) (b : Bool) (ts : TapeState kTM) (call : DCLCall d)
    (ph : DCLPhase kTM StateTM) (st : ℕ) (a : TapeAct kTM (AC0State Kw Cw d kTM StateTM))
    (htr : dclFieldAct tm call ph (mkWork (ts.tN ts.pN) (ts.tW ts.pW) (ts.tU ts.pU)
      (ts.tG ts.pG) (ts.tJ ts.pJ) (ts.tU' ts.pU') (ts.tSc ts.pSc) (ts.tIn ts.pIn)
      (ts.tBnd ts.pBnd) (fun i => ts.tWork i (ts.pWork i))
      (fun i => ts.tVis i (ts.pVis i))) = a) :
    (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).next w b
      (ts.toCfg (.inr (.inr (.inr (call, ph)))) st) = (ts.applyAct a).toCfg a.next (st + 1) :=
  next_toCfg_of_action (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w b ts _ st a
    (alt_or_of_eq (dcl_kind_eq tm b0 b10 b11 Kw Cw d Kwpos Cwpos call ph)) (by
      change (dclFieldAct tm call ph _).toAction _ _ = _
      rw [htr])

/-- Forward `K + 1`-step sweep inside a `DCLCall`. -/
theorem dcl_fwd_up {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) (w : List Bool)
    (call : DCLCall d) (ph : DCLPhase kTM StateTM) (qNext : AC0State Kw Cw d kTM StateTM)
    (tsOf : ℕ → TapeState kTM) (phAt : ℕ → DCLPhase kTM StateTM) (tsMid : TapeState kTM)
    (K st0 : ℕ) (hq0 : phAt 0 = ph)
    (hstep : ∀ k < K, ∀ b, (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).next w b
        ((tsOf k).toCfg (.inr (.inr (.inr (call, phAt k)))) (st0 + k)) =
      (tsOf (k + 1)).toCfg (.inr (.inr (.inr (call, phAt (k + 1))))) (st0 + (k + 1)))
    (hsw : ∀ b, (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).next w b
        ((tsOf K).toCfg (.inr (.inr (.inr (call, phAt K)))) (st0 + K)) =
      tsMid.toCfg qNext (st0 + (K + 1))) :
    DetRun call.isUniv (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w (K + 1)
      ((tsOf 0).toCfg (.inr (.inr (.inr (call, ph)))) st0)
      (tsMid.toCfg qNext (st0 + (K + 1))) :=
  detRun_fwd_up call.isUniv _ w (.inr (.inr (.inr (call, ph)))) qNext tsOf
    (fun k => .inr (.inr (.inr (call, phAt k)))) tsMid K st0
    (congrArg (fun p : DCLPhase kTM StateTM =>
      (Sum.inr (.inr (.inr (call, p))) : AC0State Kw Cw d kTM StateTM)) hq0)
    (fun _ _ => rfl) hstep hsw

/-- Backward `K + 1`-step rewind sweep inside a `DCLCall`. -/
theorem dcl_rew_down {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) (w : List Bool)
    (call : DCLCall d) (ph : DCLPhase kTM StateTM) (qNext : AC0State Kw Cw d kTM StateTM)
    (tsOf : ℤ → TapeState kTM) (tsEnd : TapeState kTM) (K st0 : ℕ)
    (hstep : ∀ k < K, ∀ b, (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).next w b
        ((tsOf (k : ℤ)).toCfg (.inr (.inr (.inr (call, ph)))) (st0 + (K - (k + 1)))) =
      (tsOf ((k : ℤ) - 1)).toCfg (.inr (.inr (.inr (call, ph)))) (st0 + (K - k)))
    (hend : ∀ b, (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).next w b
        ((tsOf (-1)).toCfg (.inr (.inr (.inr (call, ph)))) (st0 + K)) =
      tsEnd.toCfg qNext (st0 + (K + 1))) :
    DetRun call.isUniv (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w (K + 1)
      ((tsOf ((K : ℤ) - 1)).toCfg (.inr (.inr (.inr (call, ph)))) st0)
      (tsEnd.toCfg qNext (st0 + (K + 1))) :=
  detRun_rew_down call.isUniv _ w (.inr (.inr (.inr (call, ph)))) qNext tsOf tsEnd K st0 rfl
    hstep hend

/-- Unfold `ac0Machine.tr` on any `DCLPhase` state via `dclFieldAct`. -/
theorem ac0Machine_tr_dcl {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (call : DCLCall d) (ph : DCLPhase kTM StateTM) (ib is : Option Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) (b : Bool) :
    (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).tr (.inr (.inr (.inr (call, ph)))) ib is ws b =
      (dclFieldAct tm call ph ws).toAction is ws := rfl

/-- Equation lemma for `dclFieldAct` on `.initBnd`. -/
theorem dclFieldAct_initBnd {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .initBnd ws =
      { next := .inr (.inr (.inr (call, .fieldStart 0))),
        wBnd := some (some false), dIn := 1, dBnd := 1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.fieldStart`. -/
theorem dclFieldAct_fieldStart {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.fieldStart idx) ws =
      match callFieldSrc call idx with
      | .const0 => { next := .inr (.inr (.inr (call, .emitConst idx 0 0))) }
      | .const1 => { next := .inr (.inr (.inr (call, .emitConst idx 1 0))) }
      | .const2 => { next := .inr (.inr (.inr (call, .emitConst idx 2 0))) }
      | src => { next := .inr (.inr (.inr (call, .copyToSc idx src))) } := by
  dsimp only [dclFieldAct]
  rfl

/-- Equation lemma for `dclFieldAct` on `.emitConst` when a bit remains. -/
theorem dclFieldAct_emitConst_some {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (val : Fin 3)
    (pos : Fin 6) (ws : Fin (9 + 2 * kTM) → Option Bool) {bit : Bool}
    (hget : (constEmitList (decide (idx.val < 4)) val)[pos.val]? = some bit)
    (hpos : pos.val + 1 < 6) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitConst idx val pos) ws =
      { next := .inr (.inr (.inr (call, .emitConst idx val ⟨pos.val + 1, hpos⟩))),
        wIn := some (some bit), dIn := 1, dBnd := 1 } := by
  dsimp only [dclFieldAct]
  split
  · rename_i bit' heq
    rw [hget] at heq
    cases heq
    rfl
  · rename_i heq
    rw [hget] at heq
    cases heq

/-- Equation lemma for `dclFieldAct` on `.emitConst` when finished. -/
theorem dclFieldAct_emitConst_none {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (val : Fin 3)
    (pos : Fin 6) (ws : Fin (9 + 2 * kTM) → Option Bool)
    (hget : (constEmitList (decide (idx.val < 4)) val)[pos.val]? = none) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitConst idx val pos) ws =
      { next := dclNextField call idx } := by
  dsimp only [dclFieldAct]
  split
  · rename_i bit' heq
    rw [hget] at heq
    cases heq
  · rfl

/-- Equation lemma for `dclFieldAct` on `.copyToSc`. -/
theorem dclFieldAct_copyToSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.copyToSc idx src) ws =
      match ws (tW kTM) with
      | some _ =>
        dirArgSrc src 1
          { next := .inr (.inr (.inr (call, .copyToSc idx src))),
            wSc := some (readArgSrc ws src), dW := 1, dSc := 1 }
      | none =>
        dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))), dW := -1, dSc := -1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.stripSc`. -/
theorem dclFieldAct_stripSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.stripSc idx src) ws =
      match ws (tW kTM), ws (tSc kTM) with
      | some _, some false =>
        dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))),
            wSc := some none, dW := -1, dSc := -1 }
      | _, _ => { next := .inr (.inr (.inr (call, .rewSc idx src))) } := by
  dsimp only [dclFieldAct]
  rfl

/-- Equation lemma for `dclFieldAct` on `.rewSc`. -/
theorem dclFieldAct_rewSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.rewSc idx src) ws =
      match ws (tW kTM) with
      | some _ =>
        dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .rewSc idx src))), dW := -1, dSc := -1 }
      | none =>
        dirArgSrc src 1 { next := .inr (.inr (.inr (call, .emitSc idx))), dW := 1, dSc := 1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.emitSc`. -/
theorem dclFieldAct_emitSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitSc idx) ws =
      match ws (tSc kTM) with
      | some bit =>
        if idx.val < 4 then
          { next := .inr (.inr (.inr (call, .emitScBit idx bit))),
            wIn := some (some true), dIn := 1, dBnd := 1 }
        else
          { next := .inr (.inr (.inr (call, .emitSc idx))),
            wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
      | none =>
        if idx.val < 4 then
          { next := .inr (.inr (.inr (call, .eraseSc idx))),
            wIn := some (some false), dIn := 1, dBnd := 1, dW := -1, dSc := -1 }
        else
          { next := .inr (.inr (.inr (call, .eraseSc idx))), dW := -1, dSc := -1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.emitScBit`. -/
theorem dclFieldAct_emitScBit {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (bit : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitScBit idx bit) ws =
      { next := .inr (.inr (.inr (call, .emitSc idx))),
        wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.eraseSc`. -/
theorem dclFieldAct_eraseSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.eraseSc idx) ws =
      match ws (tW kTM) with
      | some _ =>
        { next := .inr (.inr (.inr (call, .eraseSc idx))), wSc := some none, dW := -1, dSc := -1 }
      | none => { next := dclNextField call idx, dW := 1, dSc := 1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.finishIn`. -/
theorem dclFieldAct_finishIn {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .finishIn ws =
      { next := .inr (.inr (.inr (call, .rewIn))), wBnd := some (some true),
        dIn := -1, dBnd := -1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.rewIn`. -/
theorem dclFieldAct_rewIn {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .rewIn ws =
      if ws (tBnd kTM) = some false then
        { next := .inr (.inr (.inr (call, .startTM))), dIn := 1, dBnd := 1 }
      else
        { next := .inr (.inr (.inr (call, .rewIn))), dIn := -1, dBnd := -1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.startTM`. -/
theorem dclFieldAct_startTM {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .startTM ws =
      { next := .inr (.inr (.inr (call, .sim tm.q₀ false))),
        wVis := fun _ => some (some false) } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.sim`. -/
theorem dclFieldAct_sim {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (q : StateTM) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.sim q out) ws =
      let act := tm.tr q (ws (tIn kTM)) (fun i => ws (tWork i))
      let iDir : SignType :=
        if ws (tBnd kTM) = some false ∧ act.inputTape = -1 then 0
        else if ws (tBnd kTM) = some true ∧ act.inputTape = 1 then 0
        else act.inputTape
      let out' := act.output.getD out
      let nextPh : DCLPhase kTM StateTM :=
        match act.state with | some q' => .sim q' out' | none => .markLast out'
      { next := .inr (.inr (.inr (call, nextPh))), dIn := iDir, dBnd := iDir,
        wWork := fun i => (act.workTapes i).1, dWork := fun i => (act.workTapes i).2,
        wVis := fun i => if (ws (tVis i)).isSome then none else some (some true),
        dVis := fun i => (act.workTapes i).2 } := by
  dsimp only [dclFieldAct]
  rfl

/-- Equation lemma for `dclFieldAct` on `.markLast`. -/
theorem dclFieldAct_markLast {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.markLast out) ws =
      { next := .inr (.inr (.inr (call, .cleanInR out))),
        wVis := fun i => if (ws (tVis i)).isSome then none else some (some true) } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.cleanInR`. -/
theorem dclFieldAct_cleanInR {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanInR out) ws =
      if ws (tBnd kTM) = some true then
        { next := .inr (.inr (.inr (call, .cleanInL out))), wBnd := some none,
          dIn := -1, dBnd := -1 }
      else
        { next := .inr (.inr (.inr (call, .cleanInR out))), dIn := 1, dBnd := 1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.cleanInL`. -/
theorem dclFieldAct_cleanInL {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanInL out) ws =
      if ws (tBnd kTM) = some false then
        if hk : 0 < kTM then
          { next := .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩))), wBnd := some none }
        else
          { next := ac0ReturnCont out call.cont, wBnd := some none }
      else
        { next := .inr (.inr (.inr (call, .cleanInL out))), wIn := some none,
          dIn := -1, dBnd := -1 } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.cleanW1`. -/
theorem dclFieldAct_cleanW1 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW1 out i) ws =
      match ws (tVis i) with
      | some _ =>
        { next := .inr (.inr (.inr (call, .cleanW1 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
      | none =>
        { next := .inr (.inr (.inr (call, .cleanW2 out i))),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) } := by
  dsimp only [dclFieldAct]

/-- Equation lemma for `dclFieldAct` on `.cleanW2`. -/
theorem dclFieldAct_cleanW2 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW2 out i) ws =
      match ws (tVis i) with
      | some true =>
        { next := .inr (.inr (.inr (call, .cleanW2 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          wVis := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
      | _ =>
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) } := by
  dsimp only [dclFieldAct]
  rfl

/-- Equation lemma for `dclFieldAct` on `.cleanW3`. -/
theorem dclFieldAct_cleanW3 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW3 out i) ws =
      match ws (tVis i) with
      | some true =>
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
      | _ =>
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          dWork := Function.update (fun _ => 0) i 1,
          dVis := Function.update (fun _ => 0) i 1 } := by
  dsimp only [dclFieldAct]
  rfl

/-- Equation lemma for `dclFieldAct` on `.cleanW4`. -/
theorem dclFieldAct_cleanW4 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW4 out i) ws =
      match ws (tVis i) with
      | some true =>
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          wVis := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
      | _ =>
        if hi : i.val + 1 < kTM then
          { next := .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩))),
            wVis := Function.update (fun _ => none) i (some none) }
        else
          { next := ac0ReturnCont out call.cont,
            wVis := Function.update (fun _ => none) i (some none) } := by
  dsimp only [dclFieldAct]
  rfl

end Cslib.Circuits.Boolean.UniformAC0Converse
