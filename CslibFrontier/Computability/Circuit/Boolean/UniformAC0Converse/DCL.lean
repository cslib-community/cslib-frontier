/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Machine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary DCL serialization, TM simulation, and tape cleanup (`UniformAC0Converse`)

This module verifies Phase 4 / 4b of `ac0Machine`: serializing a 5-field `TC0DCLQuery` onto `tIn`,
simulating the deterministic linear-time multi-tape TM deciding `ac0DirectConnectionLanguage C`
step-by-step while bracketing visited work-tape cells on `tVis`, and cleaning `tIn`, `tBnd`, and all
`tWork`/`tVis` tapes back to blank while dispatching the continuation `ac0ReturnCont`
(`dcl_run`, `dcl_run_bnd`).
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Complexity.RandomAccessAltMachine Cslib.Encoding
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean

/-! ### Bit-encoding helpers for DCL serialization -/

private theorem testBit_top_of_pos {v : ℕ} (hv : 0 < v) :
    v.testBit (v.bits.length - 1) = true := by
  rw [Nat.size_eq_bits_len]
  have hpos : 0 < Nat.size v := Nat.size_pos.mpr hv
  have hlt : v < 2 ^ Nat.size v := Nat.lt_size_self v
  have hmod : v = v % 2 ^ (Nat.size v - 1) +
      (v.testBit (Nat.size v - 1)).toNat * 2 ^ (Nat.size v - 1) := by
    have heq := @Nat.mod_pow_succ v 2 (Nat.size v - 1)
    rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hlt, ← Nat.toNat_testBit,
      Nat.mul_comm (2 ^ (Nat.size v - 1))] at heq
    exact heq
  by_contra hf
  have hf' : v.testBit (Nat.size v - 1) = false := Bool.eq_false_iff.mpr hf
  rw [hf', Bool.toNat_false, zero_mul, add_zero] at hmod
  have hlt' : v < 2 ^ (Nat.size v - 1) := by
    conv_lhs => rw [hmod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hle : Nat.size v ≤ Nat.size v - 1 := Nat.size_le.mpr hlt'
  omega

private theorem testBit_ge_bits_length {v i : ℕ} (hi : v.bits.length ≤ i) :
    v.testBit i = false := by
  rw [Nat.size_eq_bits_len] at hi
  have hlt : v < 2 ^ i := (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_lt_two_pow hlt

private theorem constEmitList_eq (delim : Bool) (v : Fin 3) :
    constEmitList delim v = if delim then delimit v.val.bits else v.val.bits := by
  fin_cases v <;> cases delim <;> rfl

/-! ### Phase 4: Binary DCL serialization, TM simulation, and cleanup -/

private theorem testBit_eq_getElem_bits {v k : ℕ} (hk : k < v.bits.length) :
    v.testBit k = v.bits[k] := by
  calc
    v.testBit k = (lsbValue v.bits).testBit k := by rw [lsbValue_bits]
    _ = v.bits.getD k false := testBit_lsbValue v.bits k
    _ = v.bits[k] := List.getD_eq_getElem _ _ hk

private theorem bits_length_le_of_lt {v W : ℕ} (hv : v < 2 ^ W) : v.bits.length ≤ W := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr hv

private theorem encTC0DCLQuery_eq (q : TC0DCLQuery) :
    encTC0DCLQuery q =
      delimit q.tag.bits ++ delimit q.inputLen.bits ++ delimit q.arg0.bits ++
        delimit q.arg1.bits ++ q.arg2.bits := by
  simp only [encTC0DCLQuery_apply, encTC0DCLQueryFields, Encoding.encProd_apply,
    Encoding.encNat_apply, List.append_assoc]

private theorem length_encTC0DCLQuery_bounds {q : TC0DCLQuery} {W : ℕ}
    (htag : q.tag < 3) (hn : q.inputLen < 2 ^ W) (ha0 : q.arg0 < 2 ^ W)
    (ha1 : q.arg1 < 2 ^ W) (ha2 : q.arg2 < 2 ^ W) :
    4 ≤ (encTC0DCLQuery q).length ∧ (encTC0DCLQuery q).length ≤ 7 * W + 8 := by
  have h0 : q.tag.bits.length ≤ 2 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (by omega)
  have h1 := bits_length_le_of_lt hn
  have h2 := bits_length_le_of_lt ha0
  have h3 := bits_length_le_of_lt ha1
  have h4 := bits_length_le_of_lt ha2
  rw [encTC0DCLQuery_eq]
  simp only [List.length_append, length_delimit]
  omega

/-- Evaluate an `ArgSrc` selector against concrete register values `n`, `u`, `g`, `j`, `u'`. -/
abbrev ArgSrc.eval : ArgSrc → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .const0, _, _, _, _, _ => 0
  | .const1, _, _, _, _, _ => 1
  | .const2, _, _, _, _, _ => 2
  | .tapeN, n, _, _, _, _ => n
  | .tapeU, _, u, _, _, _ => u
  | .tapeG, _, _, g, _, _ => g
  | .tapeJ, _, _, _, j, _ => j
  | .tapeU', _, _, _, _, u' => u'

/-- Extract small constant `0..2` from an `ArgSrc`, or `none` for register sources. -/
abbrev ArgSrc.constFin : ArgSrc → Option (Fin 3)
  | .const0 => some 0
  | .const1 => some 1
  | .const2 => some 2
  | _ => none

private theorem dclFieldAct_fieldStart_const {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) {idx : Fin 5} {c : Fin 3}
    (hc : (callFieldSrc call idx).constFin = some c) (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.fieldStart idx) ws =
      { next := .inr (.inr (.inr (call, .emitConst idx c 0))) } := by
  rw [dclFieldAct_fieldStart]
  cases h : callFieldSrc call idx <;> simp_all [ArgSrc.constFin]

private theorem dclFieldAct_fieldStart_nonconst {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) {idx : Fin 5}
    (hc : (callFieldSrc call idx).constFin = none) (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.fieldStart idx) ws =
      { next := .inr (.inr (.inr (call, .copyToSc idx (callFieldSrc call idx)))) } := by
  rw [dclFieldAct_fieldStart]
  cases h : callFieldSrc call idx <;> simp_all [ArgSrc.constFin]

private def TapeState.shiftSrc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    TapeState kTM :=
  match src with
  | .tapeN => { ts with pN := ts.pN + d }
  | .tapeU => { ts with pU := ts.pU + d }
  | .tapeG => { ts with pG := ts.pG + d }
  | .tapeJ => { ts with pJ := ts.pJ + d }
  | .tapeU' => { ts with pU' := ts.pU' + d }
  | _ => ts

private theorem TapeState.shiftSrc_zero {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) :
    ts.shiftSrc src 0 = ts := by
  cases src <;> simp only [TapeState.shiftSrc, add_zero]

@[simp]
private theorem TapeState.shiftSrc_tW {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).tW = ts.tW := by cases src <;> rfl

@[simp]
private theorem TapeState.shiftSrc_pW {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).pW = ts.pW := by cases src <;> rfl

@[simp]
private theorem TapeState.shiftSrc_tSc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).tSc = ts.tSc := by cases src <;> rfl

@[simp]
private theorem TapeState.shiftSrc_pSc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).pSc = ts.pSc := by cases src <;> rfl

private theorem TapeState.applyAct_shiftSrc_dirArgSrc {kTM : ℕ} {State : Type}
    (ts : TapeState kTM) (src : ArgSrc) (d₀ : ℤ) (d : SignType) (a : TapeAct kTM State)
    (hwN : a.wN = none) (hwU : a.wU = none) (hwG : a.wG = none) (hwJ : a.wJ = none)
    (hwU' : a.wU' = none) (hdN : a.dN = 0) (hdU : a.dU = 0) (hdG : a.dG = 0)
    (hdJ : a.dJ = 0) (hdU' : a.dU' = 0) :
    (ts.shiftSrc src d₀).applyAct (dirArgSrc src d a) =
      (ts.applyAct a).shiftSrc src (d₀ + (d : ℤ)) := by
  cases src <;>
    simp only [dirArgSrc, TapeState.applyAct, TapeState.shiftSrc, updTape,
      hwN, hwU, hwG, hwJ, hwU', hdN, hdU, hdG, hdJ, hdU',
      SignType.coe_zero, add_zero, add_assoc]

/-- Tape agreement invariant: the backing tape of `src` holds `tapeBits W v` at head `0`. -/
abbrev TapeState.HasSrc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (W v : ℕ) : Prop :=
  match src with
  | .tapeN => ts.tN = tapeBits W v ∧ ts.pN = 0
  | .tapeU => ts.tU = tapeBits W v ∧ ts.pU = 0
  | .tapeG => ts.tG = tapeBits W v ∧ ts.pG = 0
  | .tapeJ => ts.tJ = tapeBits W v ∧ ts.pJ = 0
  | .tapeU' => ts.tU' = tapeBits W v ∧ ts.pU' = 0
  | _ => True

private theorem readArgSrc_shiftSrc_at {kTM : ℕ} {ts : TapeState kTM} {src : ArgSrc}
    {W v k : ℕ} (hconst : src.constFin = none) (hsrc : ts.HasSrc src W v) (hk : k < W) :
    let ts' := ts.shiftSrc src (k : ℤ)
    readArgSrc (mkWork (ts'.tN ts'.pN) (ts'.tW ts'.pW) (ts'.tU ts'.pU) (ts'.tG ts'.pG)
      (ts'.tJ ts'.pJ) (ts'.tU' ts'.pU') (ts'.tSc ts'.pSc) (ts'.tIn ts'.pIn) (ts'.tBnd ts'.pBnd)
      (fun i => ts'.tWork i (ts'.pWork i)) (fun i => ts'.tVis i (ts'.pVis i))) src =
      some (v.testBit k) := by
  cases src with
  | const0 | const1 | const2 => simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  | tapeN =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tN, ht, hp, zero_add, tapeBits_at hk]
  | tapeU =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tU, ht, hp, zero_add, tapeBits_at hk]
  | tapeG =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tG, ht, hp, zero_add, tapeBits_at hk]
  | tapeJ =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tJ, ht, hp, zero_add, tapeBits_at hk]
  | tapeU' =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tU', ht, hp, zero_add, tapeBits_at hk]

private theorem readArgSrc_shiftSrc_mkWork {kTM : ℕ} (ts : TapeState kTM)
    {src : ArgSrc} {W v k : ℕ} (hconst : src.constFin = none)
    (hsrc : ts.HasSrc src W v) (hk : k < W)
    (xW xSc xIn xBnd : Option Bool) (xWork xVis : Fin kTM → Option Bool) :
    let ts' := ts.shiftSrc src (k : ℤ)
    readArgSrc (mkWork (ts'.tN ts'.pN) xW (ts'.tU ts'.pU) (ts'.tG ts'.pG)
      (ts'.tJ ts'.pJ) (ts'.tU' ts'.pU') xSc xIn xBnd xWork xVis) src =
      some (v.testBit k) := by
  have h := readArgSrc_shiftSrc_at hconst hsrc hk
  dsimp only at h
  cases src
  · simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  · simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  · simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  · simp only [readArgSrc, mkWork_tN] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tU] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tG] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tJ] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tU'] at h ⊢
    exact h

private theorem dcl_emitConst_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (idx : Fin 5) (val : Fin 3)
    (pre : List Bool) (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := constEmitList (decide (idx.val < 4)) val
    DetRun call.isUniv M w (L.length + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .emitConst idx val 0)))) st0)
      (({ ts with
            tIn := wordTape (pre ++ L), pIn := 1 + ((pre ++ L).length : ℤ),
            pBnd := 1 + ((pre ++ L).length : ℤ) } : TapeState kTM).toCfg
        (dclNextField call idx) (st0 + (L.length + 1))) := by
  intro M L
  have hkind : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hkind ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hL : L.length ≤ 5 := length_constEmitList_le _ _
  have hts0 : ({ ts with
      tIn := wordTape (pre ++ L.take 0),
      pIn := 1 + ((pre ++ L.take 0).length : ℤ),
      pBnd := 1 + ((pre ++ L.take 0).length : ℤ) } : TapeState kTM) = ts := by
    cases ts
    dsimp only at htIn hpIn hpBnd
    simp [htIn, hpIn, hpBnd]
  have hfwd := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .emitConst idx val 0))))
    (dclNextField call idx)
    (fun k =>
      ({ ts with
          tIn := wordTape (pre ++ L.take k),
          pIn := 1 + ((pre ++ L.take k).length : ℤ),
          pBnd := 1 + ((pre ++ L.take k).length : ℤ) } : TapeState kTM))
    (fun k => .inr (.inr (.inr (call, .emitConst idx val ⟨min k 5, by omega⟩))))
    ({ ts with
        tIn := wordTape (pre ++ L), pIn := 1 + ((pre ++ L).length : ℤ),
        pBnd := 1 + ((pre ++ L).length : ℤ) })
    L.length st0 rfl (fun k hk => hkind _)
    (fun k hk b => by
      have hk5 : min k 5 = k := Nat.min_eq_left (by omega)
      have hget : L[k]? = some L[k] := List.getElem?_eq_getElem hk
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inr (call, .emitConst idx val ⟨k + 1, by omega⟩))),
          wIn := some (some L[k]), dIn := 1, dBnd := 1 } (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_emitConst_some (bit := L[k]) _ _ _ _ _ _
            (by simpa only [L, hk5] using hget) (by
              dsimp only
              omega)]
          simp only [hk5])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [wordTape_update_append]
      simp only [← List.append_assoc, List.take_succ_eq_append_getElem hk,
        Nat.min_eq_left (by omega : k + 1 ≤ 5),
        List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      have hk5 : min L.length 5 = L.length := Nat.min_eq_left hL
      have hget : L[L.length]? = none := List.getElem?_eq_none le_rfl
      rw [next_toCfg_of_action M w b _ _ (st0 + L.length) { next := dclNextField call idx }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_emitConst_none _ _ _ _ _ _
            (by simpa only [L, hk5] using hget)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, List.take_length,
        Nat.add_assoc])
  rw [hts0] at hfwd
  exact hfwd

private theorem dcl_copyToSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (hconst : src.constFin = none) (ts : TapeState kTM)
    (hsrc : ts.HasSrc src W v) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun call.isUniv M w (W + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .copyToSc idx src)))) st0)
      ((({ ts with pW := (W : ℤ) - 1, tSc := tapeBits W v, pSc := (W : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((W : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + (W + 1))) := by
  intro M
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [M, ac0Kind, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hts0 : (({ ts with pW := (0 : ℤ), tSc := tapeBits 0 v, pSc := (0 : ℤ) } :
      TapeState kTM).shiftSrc src (0 : ℤ)) = ts := by
    rw [TapeState.shiftSrc_zero]
    cases ts
    dsimp only at hpW htSc hpSc
    simp [hpW, htSc, hpSc, tapeBits_zero]
  have hfwd := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .copyToSc idx src))))
    (.inr (.inr (.inr (call, .stripSc idx src))))
    (fun k => ({ ts with pW := (k : ℤ), tSc := tapeBits k v, pSc := (k : ℤ) } :
      TapeState kTM).shiftSrc src (k : ℤ))
    (fun _ => .inr (.inr (.inr (call, .copyToSc idx src))))
    (({ ts with pW := (W : ℤ) - 1, tSc := tapeBits W v, pSc := (W : ℤ) - 1 } :
      TapeState kTM).shiftSrc src ((W : ℤ) - 1))
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      have hsrcK : ({ ts with pW := (k : ℤ), tSc := tapeBits k v, pSc := (k : ℤ) } :
          TapeState kTM).HasSrc src W v := by
        cases src <;> exact hsrc
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        (dirArgSrc src 1
          { next := .inr (.inr (.inr (call, .copyToSc idx src))),
            wSc := some (some (v.testBit k)), dW := 1, dSc := 1 }) (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_copyToSc,
            readArgSrc_shiftSrc_mkWork _ hconst hsrcK hk]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW, tapeBits_at hk])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (k : ℤ) 1 _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_one, SignType.coe_zero,
        add_zero, tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))), dW := -1, dSc := -1 })
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_copyToSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (W : ℤ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, sub_eq_add_neg, Nat.add_assoc])
  rw [Nat.cast_zero, hts0] at hfwd
  exact hfwd

private theorem dcl_stripSc_end {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hlen : v.bits.length ≤ W) (call : DCLCall d) (idx : Fin 5)
    (src : ArgSrc) (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w 1
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + (W - len)))
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .rewSc idx src)))) (st0 + (W - len) + 1)) := by
  intro M len
  exact DetRun.single call.isUniv M w rfl fun b => by
    rw [next_toCfg_of_action M w b
      (({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1))
      (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + (W - len))
      { next := .inr (.inr (.inr (call, .rewSc idx src))) } (alt_or_of_eq rfl) (by
        rw [ac0Machine_tr_dcl, dclFieldAct_stripSc]
        simp only [mkWork_tW, mkWork_tSc, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW,
          TapeState.shiftSrc_tSc, TapeState.shiftSrc_pSc, htW]
        by_cases hlen0 : len = 0
        · simp only [hlen0, Nat.cast_zero, zero_sub,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))]
        · have hvpos : 0 < v := Nat.pos_of_ne_zero fun hv0 => hlen0 (by simp [len, hv0])
          have htop : v.testBit (len - 1) = true := testBit_top_of_pos hvpos
          rw [show (len : ℤ) - 1 = (len - 1 : ℕ) by omega]
          simp only [tapeBits_at (by omega : len - 1 < W), tapeBits_at (by omega : len - 1 < len),
            htop])]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]

private theorem dcl_stripSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (W - len + 1)
      ((({ ts with pW := (W : ℤ) - 1, tSc := tapeBits W v, pSc := (W : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((W : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .stripSc idx src)))) st0)
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .rewSc idx src)))) (st0 + (W - len + 1))) := by
  intro M len
  have hlen : len ≤ W := bits_length_le_of_lt hv
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hloop := DetRun.iterate_down call.isUniv M w 1
    (fun r => (({ ts with
        pW := ((len + r : ℕ) : ℤ) - 1, tSc := tapeBits (len + r) v,
        pSc := ((len + r : ℕ) : ℤ) - 1 } : TapeState kTM).shiftSrc src
        (((len + r : ℕ) : ℤ) - 1)).toCfg
      (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + ((W - len) - r)))
    (W - len) (fun _ _ => hk_eq _) fun r hr => DetRun.single call.isUniv M w (hk_eq _) fun b => by
      have hkW : len + r < W := by omega
      have hbit : v.testBit (len + r) = false := testBit_ge_bits_length (Nat.le_add_right len r)
      have hcast : (((len + (r + 1) : ℕ) : ℤ) - 1) = (len + r : ℕ) := by
        push_cast
        omega
      rw [hcast, ← Nat.add_assoc, next_toCfg_of_action M w b _ _ _
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))),
            wSc := some none, dW := -1, dSc := -1 }) (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_stripSc]
          simp only [mkWork_tW, mkWork_tSc, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW,
            TapeState.shiftSrc_tSc, TapeState.shiftSrc_pSc, htW,
            tapeBits_at hkW, tapeBits_at (Nat.lt_succ_self (len + r)), hbit])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (len + r : ℕ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, tapeBits_update_none, sub_eq_add_neg]
      congr 1
      omega
  rw [show len + (W - len) = W by omega, Nat.sub_self, Nat.sub_zero, Nat.one_mul,
    Nat.add_zero, add_zero] at hloop
  exact hloop.trans
    (dcl_stripSc_end tm b0 b10 b11 Kw Cw d Kwpos Cwpos hlen call idx src ts htW) (hk_eq _)

private theorem dcl_rewSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (len + 1)
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .rewSc idx src)))) st0)
      ((({ ts with pW := 0, tSc := tapeBits len v, pSc := 0 } : TapeState kTM).shiftSrc src 0).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + (len + 1))) := by
  intro M len
  have hlen : len ≤ W := bits_length_le_of_lt hv
  have hk_eq : M.kind (.inr (.inr (.inr (call, .rewSc idx src)))) =
      if call.isUniv then .universal else .existential := rfl
  have hk_or : M.kind (.inr (.inr (.inr (call, .rewSc idx src)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, .rewSc idx src)))) = .universal := by
    cases h : call.isUniv
    · simp only [hk_eq, h, Bool.false_eq_true, ↓reduceIte, true_or]
    · simp only [hk_eq, h, ↓reduceIte, or_true]
  exact DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .rewSc idx src))))
    (.inr (.inr (.inr (call, .emitSc idx))))
    (fun p => ({ ts with pW := p, tSc := tapeBits len v, pSc := p } : TapeState kTM).shiftSrc src p)
    (({ ts with pW := 0, tSc := tapeBits len v, pSc := 0 } : TapeState kTM).shiftSrc src 0)
    len st0 hk_eq
    (fun k hk b => by
      have hkW : k < W := lt_of_lt_of_le hk hlen
      rw [next_toCfg_of_action M w b _ _ _
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .rewSc idx src))), dW := -1, dSc := -1 })
        hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW,
            htW, tapeBits_at hkW])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (k : ℤ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + len)
        (dirArgSrc src 1 { next := .inr (.inr (.inr (call, .emitSc idx))), dW := 1, dSc := 1 })
        hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (-1 : ℤ) 1 _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_one, SignType.coe_zero,
        add_zero, neg_add_cancel, Nat.add_assoc])

private theorem flatMap_delimit_take_succ (l : List Bool) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).flatMap (fun b => [true, b]) =
      (l.take k).flatMap (fun b => [true, b]) ++ [true, l[k]] := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  rfl

private theorem dcl_emitSc_delim_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (hidx : idx.val < 4)
    (pre : List Bool) (ts : TapeState kTM) (htSc : ts.tSc = tapeBits v.bits.length v)
    (k : ℕ) (hk : k < v.bits.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let curPre (m : ℕ) := pre ++ (v.bits.take m).flatMap (fun b => [true, b])
    let mkS (p : ℕ) (pre' : List Bool) : TapeState kTM :=
      { ts with
        pW := (p : ℤ), pSc := (p : ℤ), tIn := wordTape pre',
        pIn := 1 + (pre'.length : ℤ), pBnd := 1 + (pre'.length : ℤ) }
    DetRun call.isUniv M w 2
      ((mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
      ((mkS (k + 1) (curPre (k + 1))).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * (k + 1))) := by
  intro M curPre mkS
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hs1 : DetRun call.isUniv M w 1
      ((mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
      ((mkS k (curPre k ++ [true])).toCfg
        (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1)) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b (mkS k (curPre k)) (.inr (.inr (.inr (call, .emitSc idx))))
      (st0 + 2 * k)
      { next := .inr (.inr (.inr (call, .emitScBit idx (v.testBit k)))),
        wIn := some (some true), dIn := 1, dBnd := 1 }
      (alt_or_of_eq (hk_eq _)) (by
        rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
        simp only [mkS, mkWork_tSc, htSc, tapeBits_at hk, hidx, ↓reduceIte])]
    simp only [mkS, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
    rw [wordTape_update_append]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc]
  have hs2 : DetRun call.isUniv M w 1
      ((mkS k (curPre k ++ [true])).toCfg
        (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1))
      ((mkS (k + 1) (curPre (k + 1))).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * (k + 1))) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b (mkS k (curPre k ++ [true]))
      (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1)
      { next := .inr (.inr (.inr (call, .emitSc idx))), wIn := some (some (v.testBit k)),
        dIn := 1, dBnd := 1, dW := 1, dSc := 1 } (alt_or_of_eq (hk_eq _))
      (by rw [ac0Machine_tr_dcl, dclFieldAct_emitScBit])]
    have hpIn_eq : 1 + ((curPre k ++ [true]).length : ℤ) + 1 =
        1 + ((curPre (k + 1)).length : ℤ) := by
      simp only [curPre, flatMap_delimit_take_succ v.bits hk, List.length_append,
        List.length_cons, List.length_nil]
      push_cast
      omega
    simp only [mkS, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
    rw [wordTape_update_append, hpIn_eq, show st0 + 2 * k + 1 + 1 = st0 + 2 * (k + 1) by omega]
    simp only [curPre, testBit_eq_getElem_bits hk, flatMap_delimit_take_succ v.bits hk,
      List.append_assoc, List.cons_append, List.nil_append, Nat.cast_add, Nat.cast_one]
  exact hs1.trans hs2 (hk_eq _)

private theorem dcl_emitSc_delim_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (_hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5)
    (hidx : idx.val < 4) (pre : List Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = tapeBits v.bits.length v) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (2 * len + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .emitSc idx)))) st0)
      (({ ts with
            pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1,
            tIn := wordTape (pre ++ delimit v.bits),
            pIn := 1 + ((pre ++ delimit v.bits).length : ℤ),
            pBnd := 1 + ((pre ++ delimit v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (2 * len + 1))) := by
  intro M len
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let curPre (k : ℕ) := pre ++ (v.bits.take k).flatMap (fun b => [true, b])
  let mkS (p : ℕ) (pre' : List Bool) : TapeState kTM :=
    { ts with
      pW := (p : ℤ), pSc := (p : ℤ), tIn := wordTape pre',
      pIn := 1 + (pre'.length : ℤ), pBnd := 1 + (pre'.length : ℤ) }
  have hts0 : mkS 0 (curPre 0) = ts := by
    cases ts
    simp_all [mkS, curPre]
  have hloop := DetRun.iterate call.isUniv M w 2
    (fun k => (mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
    len (fun _ _ => hk_eq _) fun k hk =>
      dcl_emitSc_delim_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos call idx hidx pre ts htSc k hk
  rw [hts0, mul_zero, add_zero] at hloop
  have hend : DetRun call.isUniv M w 1
      ((mkS len (curPre len)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * len))
      (({ ts with
            pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1,
            tIn := wordTape (pre ++ delimit v.bits),
            pIn := 1 + ((pre ++ delimit v.bits).length : ℤ),
            pBnd := 1 + ((pre ++ delimit v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (2 * len + 1))) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b (mkS len (curPre len))
      (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * len)
      { next := .inr (.inr (.inr (call, .eraseSc idx))), wIn := some (some false),
        dIn := 1, dBnd := 1, dW := -1, dSc := -1 } (alt_or_of_eq (hk_eq _)) (by
        rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
        have hnone : ts.tSc (len : ℤ) = none := by
          rw [htSc]
          exact tapeBits_none (by omega : ¬ (0 ≤ (len : ℤ) ∧ (len : ℤ) < v.bits.length))
        simp only [mkS, mkWork_tSc, hnone, hidx, ↓reduceIte])]
    have hdel : curPre len ++ [false] = pre ++ delimit v.bits := by
      simp [curPre, len, delimit, List.append_assoc]
    have hpEnd : 1 + ((curPre len).length : ℤ) + 1 =
        1 + ((pre ++ delimit v.bits).length : ℤ) := by
      simp only [← hdel, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      omega
    simp only [mkS, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_neg_one,
      SignType.coe_zero, add_zero]
    rw [wordTape_update_append, hdel, hpEnd]
    simp only [len, sub_eq_add_neg, Nat.add_assoc]
  exact hloop.trans hend (hk_eq _)

private theorem dcl_emitSc_raw_last {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (hidx : ¬ idx.val < 4)
    (pre : List Bool) (ts : TapeState kTM) (htSc : ts.tSc = tapeBits v.bits.length v) (b : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    M.next w b
      (({ ts with
          pW := (len : ℤ), pSc := (len : ℤ), tIn := wordTape (pre ++ v.bits.take len),
          pIn := 1 + ((pre ++ v.bits.take len).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits.take len).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + len)) =
      (({ ts with
          pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1, tIn := wordTape (pre ++ v.bits),
          pIn := 1 + ((pre ++ v.bits).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (len + 1))) := by
  intro M len
  rw [next_toCfg_of_action M w b
    ({ ts with
        pW := (len : ℤ), pSc := (len : ℤ), tIn := wordTape (pre ++ v.bits.take len),
        pIn := 1 + ((pre ++ v.bits.take len).length : ℤ),
        pBnd := 1 + ((pre ++ v.bits.take len).length : ℤ) } : TapeState kTM)
    (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + len)
    { next := .inr (.inr (.inr (call, .eraseSc idx))), dW := -1, dSc := -1 } (alt_or_of_eq rfl)
    (by
      rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
      have hnone : ts.tSc (len : ℤ) = none := by
        rw [htSc]
        exact tapeBits_none (by omega : ¬ (0 ≤ (len : ℤ) ∧ (len : ℤ) < v.bits.length))
      simp only [mkWork_tSc, hnone, hidx, ↓reduceIte])]
  simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
    len, List.take_length, sub_eq_add_neg, Nat.add_assoc]

private theorem dcl_emitSc_raw_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (hidx : ¬ idx.val < 4)
    (pre : List Bool) (ts : TapeState kTM)
    (hpW : ts.pW = 0) (htSc : ts.tSc = tapeBits v.bits.length v) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (len + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .emitSc idx)))) st0)
      (({ ts with
            pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1,
            tIn := wordTape (pre ++ v.bits),
            pIn := 1 + ((pre ++ v.bits).length : ℤ),
            pBnd := 1 + ((pre ++ v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (len + 1))) := by
  intro M len
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hts0 : ({ ts with
      pW := (0 : ℤ), pSc := (0 : ℤ), tIn := wordTape (pre ++ v.bits.take 0),
      pIn := 1 + ((pre ++ v.bits.take 0).length : ℤ),
      pBnd := 1 + ((pre ++ v.bits.take 0).length : ℤ) } : TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW hpSc htIn hpIn hpBnd
    simp [hpW, hpSc, htIn, hpIn, hpBnd]
  have hfwd := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .emitSc idx))))
    (.inr (.inr (.inr (call, .eraseSc idx))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), pSc := (k : ℤ), tIn := wordTape (pre ++ v.bits.take k),
          pIn := 1 + ((pre ++ v.bits.take k).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits.take k).length : ℤ) } : TapeState kTM))
    (fun _ => .inr (.inr (.inr (call, .emitSc idx))))
    ({ ts with
        pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1, tIn := wordTape (pre ++ v.bits),
        pIn := 1 + ((pre ++ v.bits).length : ℤ), pBnd := 1 + ((pre ++ v.bits).length : ℤ) })
    len st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b
        ({ ts with
            pW := (k : ℤ), pSc := (k : ℤ), tIn := wordTape (pre ++ v.bits.take k),
            pIn := 1 + ((pre ++ v.bits.take k).length : ℤ),
            pBnd := 1 + ((pre ++ v.bits.take k).length : ℤ) } : TapeState kTM)
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + k)
        { next := .inr (.inr (.inr (call, .emitSc idx))), wIn := some (some (v.testBit k)),
          dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
          have hk' : k < v.bits.length := hk
          simp only [mkWork_tSc, htSc, tapeBits_at hk', hidx, ↓reduceIte])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [wordTape_update_append]
      simp only [testBit_eq_getElem_bits hk, ← List.append_assoc,
        List.take_succ_eq_append_getElem hk, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => dcl_emitSc_raw_last tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
      (v := v) call idx hidx pre ts htSc b)
  rw [Nat.cast_zero, hts0] at hfwd
  exact hfwd

private theorem dcl_eraseSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (len + 1)
      (({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .eraseSc idx)))) st0)
      (ts.toCfg (dclNextField call idx) (st0 + (len + 1))) := by
  intro M len
  have hlen : len ≤ W := bits_length_le_of_lt hv
  have hk_eq : M.kind (.inr (.inr (.inr (call, .eraseSc idx)))) =
      if call.isUniv then .universal else .existential := rfl
  have hk_or : M.kind (.inr (.inr (.inr (call, .eraseSc idx)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, .eraseSc idx)))) = .universal := by
    cases h : call.isUniv
    · simp only [hk_eq, h, Bool.false_eq_true, ↓reduceIte, true_or]
    · simp only [hk_eq, h, ↓reduceIte, or_true]
  have hts1 : ({ ts with pW := 0, tSc := fun _ => none, pSc := 0 } : TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW htSc hpSc
    simp [hpW, htSc, hpSc]
  have hrew := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .eraseSc idx))))
    (dclNextField call idx)
    (fun p => { ts with pW := p, tSc := tapeBits (p + 1).toNat v, pSc := p })
    ts len st0 hk_eq
    (fun k hk b => by
      have hkW : k < W := lt_of_lt_of_le hk hlen
      have hk1 : (((k : ℤ) + 1).toNat) = k + 1 := by omega
      have hk0 : ((((k : ℤ) - 1) + 1).toNat) = k := by omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .eraseSc idx))), wSc := some none, dW := -1, dSc := -1 }
        hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_eraseSc]
          simp only [mkWork_tW, htW, tapeBits_at hkW])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk1, hk0, tapeBits_update_none]
      simp only [sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + len)
        { next := dclNextField call idx, dW := 1, dSc := 1 } hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_eraseSc]
          simp only [mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Int.toNat_zero, tapeBits_zero, hts1, Nat.add_assoc])
  simpa only [show (((len : ℤ) - 1) + 1).toNat = len by omega] using hrew

private theorem dcl_buildField_nonconst_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W)
    (call : DCLCall d) (idx : Fin 5) (pre : List Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ))
    (hcf : (callFieldSrc call idx).constFin = none)
    (hsrc : ts.HasSrc (callFieldSrc call idx) W v) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let chunk := if idx.val < 4 then delimit v.bits else v.bits
    ∃ S ≤ 5 * W + 6,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
        (({ ts with
              tIn := wordTape (pre ++ chunk), pIn := 1 + ((pre ++ chunk).length : ℤ),
              pBnd := 1 + ((pre ++ chunk).length : ℤ) } : TapeState kTM).toCfg
          (dclNextField call idx) (st0 + S)) := by
  intro M chunk
  have hk_next : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let src := callFieldSrc call idx
  have h1 : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
      (ts.toCfg (.inr (.inr (.inr (call, .copyToSc idx src)))) (st0 + 1)) := by
    refine DetRun.single call.isUniv M w (hk_next _) fun b => ?_
    rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .fieldStart idx)))) st0
      { next := .inr (.inr (.inr (call, .copyToSc idx src))) } (alt_or_of_eq (hk_next _))
      (by rw [ac0Machine_tr_dcl, dclFieldAct_fieldStart_nonconst _ _ hcf])]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have h2 := dcl_copyToSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1)
    call idx src hcf ts hsrc htW hpW htSc hpSc
  have h3 := dcl_stripSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + (W + 1)) hv call idx src ts htW
  have h4 := dcl_rewSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1)) hv call idx src ts htW
  dsimp only at h4
  rw [TapeState.shiftSrc_zero] at h4
  have h14 := ((h1.trans h2 (hk_next _)).trans h3 (hk_next _)).trans h4 (hk_next _)
  have hlen : v.bits.length ≤ W := bits_length_le_of_lt hv
  by_cases hidx : idx.val < 4
  · have h5 := dcl_emitSc_delim_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hv call idx hidx
      pre ({ ts with pW := 0, tSc := tapeBits v.bits.length v, pSc := 0 })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1))
      htW rfl rfl rfl htIn hpIn htBnd hpBnd
    have h6 := dcl_eraseSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hv call idx
      ({ ts with
          tIn := wordTape (pre ++ delimit v.bits), pIn := 1 + ((pre ++ delimit v.bits).length : ℤ),
          pBnd := 1 + ((pre ++ delimit v.bits).length : ℤ) })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (2 * v.bits.length + 1)) htW hpW htSc hpSc
    refine ⟨1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (2 * v.bits.length + 1) + (v.bits.length + 1), by omega, ?_⟩
    simpa only [show chunk = delimit v.bits by simp [chunk, hidx], Nat.add_assoc] using
      (h14.trans h5 (hk_next _)).trans h6 (hk_next _)
  · have h5 := dcl_emitSc_raw_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (v := v)
      call idx hidx pre ({ ts with pW := 0, tSc := tapeBits v.bits.length v, pSc := 0 })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1))
      rfl rfl rfl htIn hpIn hpBnd
    have h6 := dcl_eraseSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hv call idx
      ({ ts with
          tIn := wordTape (pre ++ v.bits), pIn := 1 + ((pre ++ v.bits).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits).length : ℤ) })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (v.bits.length + 1)) htW hpW htSc hpSc
    refine ⟨1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (v.bits.length + 1) + (v.bits.length + 1), by omega, ?_⟩
    simpa only [show chunk = v.bits by simp [chunk, hidx], Nat.add_assoc] using
      (h14.trans h5 (hk_next _)).trans h6 (hk_next _)

private theorem dcl_buildField_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (hW : 1 ≤ W)
    (call : DCLCall d) (idx : Fin 5) (pre : List Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ))
    (hsrc : match (callFieldSrc call idx).constFin with
      | some c => v = c.val
      | none => ts.HasSrc (callFieldSrc call idx) W v) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let chunk := if idx.val < 4 then delimit v.bits else v.bits
    ∃ S ≤ 5 * W + 6,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
        (({ ts with
              tIn := wordTape (pre ++ chunk), pIn := 1 + ((pre ++ chunk).length : ℤ),
              pBnd := 1 + ((pre ++ chunk).length : ℤ) } : TapeState kTM).toCfg
          (dclNextField call idx) (st0 + S)) := by
  intro M chunk
  have hk_next : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  cases hcf : (callFieldSrc call idx).constFin with
  | some c =>
    rw [hcf] at hsrc
    subst hsrc
    have h1 : DetRun call.isUniv M w 1
        (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
        (ts.toCfg (.inr (.inr (.inr (call, .emitConst idx c 0)))) (st0 + 1)) := by
      refine DetRun.single call.isUniv M w (hk_next _) fun b => ?_
      rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .fieldStart idx)))) st0
        { next := .inr (.inr (.inr (call, .emitConst idx c 0))) } (alt_or_of_eq (hk_next _))
        (by rw [ac0Machine_tr_dcl, dclFieldAct_fieldStart_const _ _ hcf])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
    have h2 := dcl_emitConst_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1)
      call idx c pre ts htIn hpIn htBnd hpBnd
    have hchunk : constEmitList (decide (idx.val < 4)) c = chunk := by
      rw [constEmitList_eq]
      cases h : decide (idx.val < 4) <;> simp_all [chunk]
    refine ⟨1 + (chunk.length + 1), ?_, ?_⟩
    · have hlen := length_constEmitList_le (decide (idx.val < 4)) c
      rw [hchunk] at hlen
      omega
    · dsimp only at h2
      rw [hchunk] at h2
      simpa only [Nat.add_assoc] using h1.trans h2 (hk_next _)
  | none =>
    rw [hcf] at hsrc
    exact dcl_buildField_nonconst_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos hv call idx pre ts
      htW hpW htSc hpSc htIn hpIn htBnd hpBnd hcf hsrc

private theorem hasSrc_eval_arg {kTM : ℕ} {ts : TapeState kTM} {W n u g j u' : ℕ}
    (s : ArgSrc)
    (h : match s.constFin with
      | some _ => True | none => ts.HasSrc s W (s.eval n u g j u')) :
    match s.constFin with
    | some c => s.eval n u g j u' = c.val
    | none => ts.HasSrc s W (s.eval n u g j u') := by
  cases s with
  | const0 | const1 | const2 => rfl
  | tapeN | tapeU | tapeG | tapeJ | tapeU' => exact h

private theorem bndTape_zero_update :
    Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some false) = bndTape := by
  funext z
  by_cases hz : z = 0 <;> simp [bndTape, hz]

private theorem bndTape_hi_update (n : ℕ) :
    Function.update bndTape (n + 1 : ℤ) (some true) = simTapeBnd n := by
  funext z
  by_cases hz : z = (n + 1 : ℤ)
  · simp [simTapeBnd, hz, show (n : ℤ) + 1 ≠ 0 by omega]
  · simp [bndTape, simTapeBnd, hz]

private theorem dcl_rewIn_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (ts : TapeState kTM)
    (htBnd : ts.tBnd = simTapeBnd enc.length)
    (hk_eq : (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind
        (.inr (.inr (.inr (call, .rewIn)))) =
      if call.isUniv then .universal else .existential)
    (hk_or : (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind
        (.inr (.inr (.inr (call, .rewIn)))) = .existential ∨
      (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind
        (.inr (.inr (.inr (call, .rewIn)))) = .universal) :
    DetRun call.isUniv (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w (enc.length + 1)
      (({ ts with pIn := (enc.length : ℤ), pBnd := (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .rewIn)))) st0)
      (({ ts with pIn := 1, pBnd := 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .startTM)))) (st0 + (enc.length + 1))) := by
  let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
  simpa only [show ((enc.length : ℤ) - 1) + 1 = enc.length by omega] using
    DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .rewIn))))
      (.inr (.inr (.inr (call, .startTM))))
      (fun p => { ts with pIn := p + 1, pBnd := p + 1 }) ({ ts with pIn := 1, pBnd := 1 })
      enc.length st0 hk_eq
      (fun k hk b => by
        rw [next_toCfg_of_action M w b
          ({ ts with pIn := (k : ℤ) + 1, pBnd := (k : ℤ) + 1 } : TapeState kTM)
          (.inr (.inr (.inr (call, .rewIn)))) (st0 + (enc.length - (k + 1)))
          { next := .inr (.inr (.inr (call, .rewIn))), dIn := -1, dBnd := -1 } hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewIn]
          simp only [mkWork_tBnd, htBnd,
            simTapeBnd_inner (by omega : 1 ≤ (k : ℤ) + 1) (by omega : (k : ℤ) + 1 ≤ enc.length),
            reduceCtorEq, ↓reduceIte])]
        simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
          add_neg_cancel_right, show ((k : ℤ) - 1) + 1 = (k : ℤ) by omega]
        congr 1
        omega)
      (fun b => by
        rw [next_toCfg_of_action M w b
          ({ ts with pIn := (-1 : ℤ) + 1, pBnd := (-1 : ℤ) + 1 } : TapeState kTM)
          (.inr (.inr (.inr (call, .rewIn)))) (st0 + enc.length)
          { next := .inr (.inr (.inr (call, .startTM))), dIn := 1, dBnd := 1 } hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewIn]
          simp only [mkWork_tBnd, htBnd, neg_add_cancel, simTapeBnd_zero, ↓reduceIte])]
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
          neg_add_cancel, zero_add]
        rfl)

private theorem dcl_buildInput_tag_hasSrc {kTM : ℕ} (ts : TapeState kTM) (W : ℕ) (tag : Fin 3) :
    match (match tag with | 0 => ArgSrc.const0 | 1 => .const1 | 2 => .const2).constFin with
    | some c => tag.val = c.val
    | none => ts.HasSrc (match tag with | 0 => ArgSrc.const0 | 1 => .const1 | 2 => .const2) W
        tag.val := by
  rcases tag with ⟨_ | _ | _ | _, hk⟩
  · rfl
  · rfl
  · rfl
  · omega

private theorem argSrc_eval_lt (s : ArgSrc) {W n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W) :
    s.eval n u g j u' < 2 ^ W := by
  cases s <;> simp only [ArgSrc.eval] <;>
    first | exact hn | exact hu | exact hg | exact hj | exact hu' |
      exact Nat.two_pow_pos W |
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW) |
      exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)

private theorem dcl_buildInput_finish {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (ts : TapeState kTM) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun call.isUniv M w (1 + (enc.length + 1))
      (({ ts with
          tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
          tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .finishIn)))) st0)
      (({ ts with tIn := wordTape enc, pIn := 1, tBnd := simTapeBnd enc.length, pBnd := 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .startTM))))
        (st0 + (1 + (enc.length + 1)))) := by
  intro M
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hfin : DetRun call.isUniv M w 1
      (({ ts with
          tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
          tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .finishIn)))) st0)
      (({ ts with
          tIn := wordTape enc, pIn := (enc.length : ℤ),
          tBnd := simTapeBnd enc.length, pBnd := (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .rewIn)))) (st0 + 1)) :=
    DetRun.single call.isUniv M w (hk_eq _) fun b => by
      rw [next_toCfg_of_action M w b
        ({ ts with
            tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
            tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM)
        (.inr (.inr (.inr (call, .finishIn)))) st0
        { next := .inr (.inr (.inr (call, .rewIn))),
          wBnd := some (some true), dIn := -1, dBnd := -1 }
        (alt_or_of_eq (hk_eq _)) (by rw [ac0Machine_tr_dcl, dclFieldAct_finishIn])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        show 1 + (enc.length : ℤ) = (enc.length + 1 : ℤ) by omega,
        bndTape_hi_update, add_neg_cancel_right]
  have hrew := dcl_rewIn_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1) enc call ({ ts with tIn := wordTape enc, tBnd := simTapeBnd enc.length })
    rfl (hk_eq _) (alt_or_of_eq (hk_eq _))
  simpa only [Nat.add_assoc] using hfin.trans hrew (hk_eq _)

private theorem dcl_buildInput_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W)
    (call : DCLCall d) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = fun _ => none) (hpIn : ts.pIn = 0)
    (htBnd : ts.tBnd = fun _ => none) (hpBnd : ts.pBnd = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (ha0 : match call.a0.constFin with
      | some _ => True | none => ts.HasSrc call.a0 W (call.a0.eval n u g j u'))
    (ha1 : match call.a1.constFin with
      | some _ => True | none => ts.HasSrc call.a1 W (call.a1.eval n u g j u'))
    (ha2 : match call.a2.constFin with
      | some _ => True | none => ts.HasSrc call.a2 W (call.a2.eval n u g j u')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let q : TC0DCLQuery := ⟨call.tag.val, n, call.a0.eval n u g j u',
      call.a1.eval n u g j u', call.a2.eval n u g j u'⟩
    let enc := encTC0DCLQuery q
    ∃ S ≤ 32 * W + 41,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
        (({ ts with tIn := wordTape enc, pIn := 1, tBnd := simTapeBnd enc.length, pBnd := 1 } :
          TapeState kTM).toCfg (.inr (.inr (.inr (call, .startTM)))) (st0 + S)) := by
  intro M q enc
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hval_lt : ∀ s : ArgSrc, s.eval n u g j u' < 2 ^ W :=
    fun s => argSrc_eval_lt s hW hn hu hg hj hu'
  let f1 := delimit q.tag.bits
  let f2 := f1 ++ delimit q.inputLen.bits
  let f3 := f2 ++ delimit q.arg0.bits
  let f4 := f3 ++ delimit q.arg1.bits
  let mkPre (l : List Bool) : TapeState kTM :=
    { ts with
      tIn := wordTape l, pIn := 1 + (l.length : ℤ),
      tBnd := bndTape, pBnd := 1 + (l.length : ℤ) }
  have hinit : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
      ((mkPre []).toCfg (.inr (.inr (.inr (call, .fieldStart 0)))) (st0 + 1)) :=
    DetRun.single call.isUniv M w (hk_eq _) fun b => by
      rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .initBnd)))) st0
        { next := .inr (.inr (.inr (call, .fieldStart 0))),
          wBnd := some (some false), dIn := 1, dBnd := 1 }
        (alt_or_of_eq (hk_eq _)) (by rw [ac0Machine_tr_dcl, dclFieldAct_initBnd])]
      have htIn' : ts.tIn = wordTape [] := htIn.trans wordTape_nil.symm
      simp only [mkPre, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        htIn', htBnd, hpIn, hpBnd, zero_add, List.length_nil, Nat.cast_zero, bndTape_zero_update]
  obtain ⟨S0, hS0, d0⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (lt_of_lt_of_le (lt_of_lt_of_le call.tag.isLt (by decide : 3 ≤ 2 ^ 2))
      (Nat.pow_le_pow_right (by decide) hW))
    (by omega) call 0 [] (mkPre []) (st0 := st0 + 1) htW hpW htSc hpSc rfl rfl rfl rfl
    (dcl_buildInput_tag_hasSrc (mkPre []) W call.tag)
  obtain ⟨S1, hS1, d1⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hn
    (by omega) call 1 f1 (mkPre f1) (st0 := st0 + 1 + S0) htW hpW htSc hpSc rfl rfl rfl rfl
    ⟨htN, hpN⟩
  obtain ⟨S2, hS2, d2⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (hval_lt call.a0) (by omega) call 2 f2 (mkPre f2) (st0 := st0 + 1 + S0 + S1) htW hpW htSc
    hpSc rfl rfl rfl rfl (hasSrc_eval_arg call.a0 ha0)
  obtain ⟨S3, hS3, d3⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (hval_lt call.a1) (by omega) call 3 f3 (mkPre f3) (st0 := st0 + 1 + S0 + S1 + S2) htW hpW
    htSc hpSc rfl rfl rfl rfl (hasSrc_eval_arg call.a1 ha1)
  obtain ⟨S4, hS4, d4⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (hval_lt call.a2) (by omega) call 4 f4 (mkPre f4) (st0 := st0 + 1 + S0 + S1 + S2 + S3) htW hpW
    htSc hpSc rfl rfl rfl rfl (hasSrc_eval_arg call.a2 ha2)
  have henc_eq : f4 ++ q.arg2.bits = enc := (encTC0DCLQuery_eq q).symm
  have hlen_bnd := length_encTC0DCLQuery_bounds (q := q) call.tag.isLt hn
    (hval_lt call.a0) (hval_lt call.a1) (hval_lt call.a2)
  rw [dclNextField_0, List.nil_append] at d0
  rw [dclNextField_1] at d1
  rw [dclNextField_2] at d2
  rw [dclNextField_3] at d3
  simp only [show ((4 : Fin 5).val < 4) = False from by decide, ↓reduceIte] at d4
  rw [dclNextField_4, show f4 ++ (call.a2.eval n u g j u').bits = enc from henc_eq] at d4
  have hfin := dcl_buildInput_finish tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + S0 + S1 + S2 + S3 + S4) enc call ts
  have hchain := (((((hinit.trans d0 (hk_eq _)).trans d1 (hk_eq _)).trans d2 (hk_eq _)).trans
    d3 (hk_eq _)).trans d4 (hk_eq _)).trans hfin (hk_eq _)
  exact ⟨1 + S0 + S1 + S2 + S3 + S4 + (1 + (enc.length + 1)), by dsimp only [enc] at *; omega,
    by simpa only [Nat.add_assoc] using hchain⟩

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
    simp only [haDV]
  have hpW_next : (ts.applyAct a).pWork i = p + ((act.workTapes i).2 : ℤ) := by
    simp only [haDW, p]
  refine ⟨min L p, max R p, by omega, by omega, ?_, ?_, by omega, by omega, by omega,
    by omega, by omega, ?_, ?_⟩
  · funext z
    simp only [updTape, haW, Action.apply_workTapes_eq_ite, htw, hpw]
    rcases (act.workTapes i).1 with _ | s <;> split_ifs with hz <;> simp [hz]
  · simp only [Action.apply_workTapePos, haDW, hpw]
  · simp only [haV]
    rw [← visInterval_extend hL0 h0R hL1 hR1, htv, hpv]
    cases (visInterval L R p).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, updTape]
    · simp only [↓reduceIte, updTape]
  · intro z hz
    simp only [updTape, haW]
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
    (out : Bool) (B : ℤ) (ts : TapeState kTM) (hinv : SimInv cfg out B ts) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    let out' := act.output.getD out
    let nextPh := match act.state with | some q' => DCLPhase.sim q' out' | none => .markLast out'
    ∃ ts' : TapeState kTM,
      (∀ b, M.next w b (ts.toCfg (.inr (.inr (.inr (call, .sim q out)))) st0) =
        ts'.toCfg (.inr (.inr (.inr (call, nextPh)))) (st0 + 1)) ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧
      ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP ∧
      SimInv (tm.step cfg) out' (B + 1) ts' := by
  intro M act out' nextPh
  obtain ⟨htIn, hpIn, htBnd, hpBnd, hout, hwork⟩ := hinv
  let iDir : SignType :=
    if ts.tBnd ts.pBnd = some false ∧ act.inputTape = -1 then 0
    else if ts.tBnd ts.pBnd = some true ∧ act.inputTape = 1 then 0
    else act.inputTape
  let a : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
    { next := .inr (.inr (.inr (call, nextPh))), dIn := iDir, dBnd := iDir,
      wWork := fun i => (act.workTapes i).1, dWork := fun i => (act.workTapes i).2,
      wVis := fun i => if (ts.tVis i (ts.pVis i)).isSome then none else some (some true),
      dVis := fun i => (act.workTapes i).2 }
  refine ⟨ts.applyAct a, fun b => ?_, rfl, Int.add_zero _, rfl, Int.add_zero _, rfl, Int.add_zero _,
    rfl, Int.add_zero _, rfl, Int.add_zero _, rfl, Int.add_zero _, rfl, Int.add_zero _,
    rfl, Int.add_zero _, ?_⟩
  · have hk_or : M.kind (.inr (.inr (.inr (call, .sim q out)))) = .existential ∨
        M.kind (.inr (.inr (.inr (call, .sim q out)))) = .universal := by
      cases h : call.isUniv
      · simp only [M, ac0Kind, h, Bool.false_eq_true, ↓reduceIte, true_or]
      · simp only [M, ac0Kind, h, ↓reduceIte, or_true]
    refine next_toCfg_of_action M w b ts _ st0 a hk_or ?_
    have hinp : ts.tIn ts.pIn = cfg.inputSymbol :=
      htIn ▸ hpIn ▸ simInv_wordTape_eq_inputSymbol cfg
    have hws : (fun i => ts.tWork i (ts.pWork i)) = cfg.workTapeSymbols := by
      funext i
      obtain ⟨_, _, _, _, htw, hpw, _⟩ := hwork i
      rw [htw, hpw]
      rfl
    rw [ac0Machine_tr_dcl, dclFieldAct_sim]
    simp only [mkWork_tIn, mkWork_tBnd, mkWork_tWork, mkWork_tVis, hinp, hws]
    dsimp only [a, nextPh, iDir, act]
    rfl
  · rw [step_of_state hq]
    have hpos : (ts.pIn + (iDir : ℤ)) = ((moveInputPos cfg.inputPos act.inputTape).val : ℤ) := by
      have hid := simInv_iDir_eq cfg.inputPos act.inputTape
      dsimp only [iDir]
      rw [htBnd, hpBnd, hpIn]
      omega
    refine ⟨htIn, ?_, htBnd, ?_, ?_, fun i =>
      dcl_sim_step_tape act cfg B ts a i rfl rfl rfl rfl (hwork i)⟩
    · simp only [Action.apply_inputPos, a]
      exact hpos
    · dsimp only [act] at hpos
      simp only [Action.apply_inputPos, a]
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
    (∃ τ ≤ k, ∃ out ts', (tm.runFrom (tm.initCfg enc) τ).state = none ∧
      DetRun call.isUniv M w τ
        (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .markLast out)))) (st0 + τ)) ∧
      SimInv (tm.runFrom (tm.initCfg enc) τ) out τ ts' ∧
      ts'.tW = ts0.tW ∧ ts'.pW = ts0.pW ∧ ts'.tSc = ts0.tSc ∧ ts'.pSc = ts0.pSc ∧
      ts'.tN = ts0.tN ∧ ts'.pN = ts0.pN ∧ ts'.tU = ts0.tU ∧ ts'.pU = ts0.pU ∧
      ts'.tG = ts0.tG ∧ ts'.pG = ts0.pG ∧ ts'.tJ = ts0.tJ ∧ ts'.pJ = ts0.pJ ∧
      ts'.tU' = ts0.tU' ∧ ts'.pU' = ts0.pU' ∧ ts'.idxT = ts0.idxT ∧ ts'.idxP = ts0.idxP) ∨
    (∃ q out ts', (tm.runFrom (tm.initCfg enc) k).state = some q ∧
      DetRun call.isUniv M w k
        (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .sim q out)))) (st0 + k)) ∧
      SimInv (tm.runFrom (tm.initCfg enc) k) out k ts' ∧
      ts'.tW = ts0.tW ∧ ts'.pW = ts0.pW ∧ ts'.tSc = ts0.tSc ∧ ts'.pSc = ts0.pSc ∧
      ts'.tN = ts0.tN ∧ ts'.pN = ts0.pN ∧ ts'.tU = ts0.tU ∧ ts'.pU = ts0.pU ∧
      ts'.tG = ts0.tG ∧ ts'.pG = ts0.pG ∧ ts'.tJ = ts0.tJ ∧ ts'.pJ = ts0.pJ ∧
      ts'.tU' = ts0.tU' ∧ ts'.pU' = ts0.pU' ∧ ts'.idxT = ts0.idxT ∧ ts'.idxP = ts0.idxP) := by
  intro M
  induction k with
  | zero =>
    refine Or.inr ⟨tm.q₀, false, ts0, rfl, DetRun.rfl call.isUniv M w _, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨htIn, by simp [MultiTapeTM.runFrom, hpIn], htBnd,
      by simp [MultiTapeTM.runFrom, hpBnd], rfl, fun i => ?_⟩
    have hpwi := hpWork i
    exact ⟨0, 0, by omega, by omega, htWork i, hpwi, by omega, by omega,
      by rw [hpVis i, hpwi], by omega, by omega, htVis i, fun z _ => by rw [htWork i]⟩
  | succ k ih =>
    rcases ih with ⟨τ, hτ, out, ts', hhalt, hrun, hinv, hrest⟩ |
        ⟨q, out, ts', hq, hrun, hinv, hrest⟩
    · exact Or.inl ⟨τ, Nat.le_succ_of_le hτ, out, ts', hhalt, hrun, hinv, hrest⟩
    · obtain ⟨ts'', hstep, hrest', hinv'⟩ :=
        dcl_sim_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0 + k) call _ q hq out k ts' hinv
      have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
          if call.isUniv then .universal else .existential := fun _ => rfl
      have hrun' := hrun.trans (DetRun.single call.isUniv M w (hk_eq _) hstep) (hk_eq _)
      have hstep_cfg : tm.step (tm.runFrom (tm.initCfg enc) k) =
          tm.runFrom (tm.initCfg enc) (k + 1) := by
        simp only [MultiTapeTM.runFrom, ← Nat.succ_eq_add_one, Function.iterate_succ_apply']
      rw [hstep_cfg] at hinv'
      obtain ⟨hpW', htSc', hpSc', htN', hpN', htU', hpU', htG', hpG',
        htJ', hpJ', htU'', hpU'', hidxT', hidxP', hinv_sim⟩ := hinv'
      have hst' : (tm.runFrom (tm.initCfg enc) (k + 1)).state =
          (tm.tr q (tm.runFrom (tm.initCfg enc) k).inputSymbol
            (tm.runFrom (tm.initCfg enc) k).workTapeSymbols).state := by
        rw [← hstep_cfg, step_of_state hq, Action.apply_state]
      cases hns : (tm.tr q (tm.runFrom (tm.initCfg enc) k).inputSymbol
          (tm.runFrom (tm.initCfg enc) k).workTapeSymbols).state with
      | none =>
        simp only [hns] at hst' hrun'
        exact Or.inl ⟨k + 1, le_rfl, _, ts'', hst', hrun',
          by simpa only [Nat.cast_add, Nat.cast_one] using hinv_sim, by grind only⟩
      | some q' =>
        simp only [hns] at hst' hrun'
        exact Or.inr ⟨q', _, ts'', hst', hrun',
          by simpa only [Nat.cast_add, Nat.cast_one] using hinv_sim, by grind only⟩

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
    simp only [SignType.coe_zero, add_zero]
  have hpV_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).pVis i =
      ts1.pVis i := by
    simp only [SignType.coe_zero, add_zero]
  have htW_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).tWork i =
      ts1.tWork i :=
    rfl
  refine ⟨min L (ts1.pWork i), max R (ts1.pWork i), by omega, by omega, by omega, by omega,
    by rw [hpV_eq, hpW_eq]; exact hpv,
    by rw [hpW_eq]; exact min_le_right L (ts1.pWork i),
    by rw [hpW_eq]; exact le_max_right R (ts1.pWork i), ?_, ?_⟩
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
    ∃ τ ≤ T, ∃ pIn0 : ℕ, pIn0 ≤ enc.length + 1 ∧ ∃ ts',
      DetRun call.isUniv M w (τ + 2)
        (ts.toCfg (.inr (.inr (.inr (call, .startTM)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .cleanInR out)))) (st0 + (τ + 2))) ∧
      ts'.tIn = wordTape enc ∧ ts'.pIn = (pIn0 : ℤ) ∧
      ts'.tBnd = simTapeBnd enc.length ∧ ts'.pBnd = (pIn0 : ℤ) ∧
      ClosedVisInv ts' (τ + 1) ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧ ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP := by
  intro M
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let ts0 := ({ ts with tVis := fun _ => visInterval 0 0 } : TapeState kTM)
  have hstart : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .startTM)))) st0)
      (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) (st0 + 1)) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .startTM)))) st0
      { next := .inr (.inr (.inr (call, .sim tm.q₀ false))), wVis := fun _ => some (some false) }
      (alt_or_of_eq (hk_eq _)) (by rw [ac0Machine_tr_dcl, dclFieldAct_startTM])]
    simp only [ts0, TapeState.applyAct, updTape, htVis, hpVis, dcl_vis_init, SignType.coe_zero,
      add_zero]
    rw [show (fun _ : Fin kTM => (0 : ℤ)) = ts.pVis from funext fun i => (hpVis i).symm]
  have hup := dcl_sim_upto tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1) call T ts0
    htIn hpIn htBnd hpBnd htWork hpWork (fun _ => rfl) hpVis
  have hhaltT : (tm.runFrom (tm.initCfg enc) T).Halted := (hcomp.runFrom_of_le le_rfl).1
  rcases hup with ⟨τ, hτ, out', ts1, hhaltτ, hrun, hinv, hrest⟩ | ⟨q, _, _, hq, _⟩
  · have hout_eq : out' = out := by
      have hcfg := tm.runFrom_eq_of_halt (tm.initCfg enc) hτ hhaltτ
      rw [hinv.2.2.2.2.1, ← hcfg, (hcomp.runFrom_of_le le_rfl).2]
      rfl
    subst hout_eq
    let aFin : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
      { next := .inr (.inr (.inr (call, .cleanInR out'))),
        wVis := fun i => if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }
    have hfin := DetRun.single call.isUniv M w (hk_eq _) fun b =>
      next_toCfg_of_action M w b ts1 (.inr (.inr (.inr (call, .markLast out')))) (st0 + 1 + τ)
        aFin (alt_or_of_eq (hk_eq _))
        (by rw [ac0Machine_tr_dcl, dclFieldAct_markLast]; simp only [mkWork_tVis]; rfl)
    refine ⟨τ, hτ, (tm.runFrom (tm.initCfg enc) τ).inputPos.val,
      Nat.lt_succ_iff.mp (tm.runFrom (tm.initCfg enc) τ).inputPos.isLt, ts1.applyAct aFin, ?_,
      by simpa only [TapeState.applyAct, updTape, aFin] using hinv.1,
      by simpa only [TapeState.applyAct, updTape, aFin, SignType.coe_zero, add_zero] using hinv.2.1,
      by simpa only [TapeState.applyAct, updTape, aFin] using hinv.2.2.1,
      by simpa only [TapeState.applyAct, updTape, aFin, SignType.coe_zero, add_zero] using
        hinv.2.2.2.1,
      dcl_sim_markLast_vis ts1 τ _
        (fun i => let ⟨L, R, hL, hR, _, _, ho⟩ := hinv.2.2.2.2.2 i; ⟨L, R, hL, hR, ho⟩), ?_⟩
    · have hchain := (hstart.trans hrun (hk_eq _)).trans hfin (hk_eq _)
      simpa only [Nat.add_assoc, show 1 + τ + 1 = τ + 2 by omega] using hchain
    · dsimp only [ts0] at hrest
      simpa only [TapeState.applyAct, updTape, aFin, SignType.coe_zero, add_zero] using hrest
  · exfalso
    change (tm.runFrom (tm.initCfg enc) T).state = none at hhaltT
    rw [hq] at hhaltT
    cases hhaltT

private theorem wordTape_take_erase (enc : List Bool) {k : ℕ} (hk : k < enc.length) :
    Function.update (wordTape (enc.take (k + 1))) ((k + 1 : ℕ) : ℤ) none =
      wordTape (enc.take k) := by
  funext z
  by_cases hz : z = ((k + 1 : ℕ) : ℤ)
  · subst hz
    rw [Function.update_self, wordTape_none]
    simp only [List.length_take]
    omega
  · rw [Function.update_of_ne hz]
    by_cases h1 : 1 ≤ z ∧ z ≤ (k : ℤ)
    · have hlt1 : (z - 1).toNat < (enc.take k).length := by
        simp only [List.length_take]
        omega
      have hlt2 : (z - 1).toNat < (enc.take (k + 1)).length := by
        simp only [List.length_take]
        omega
      have h1z : z = 1 + ((z - 1).toNat : ℤ) := by omega
      rw [h1z, wordTape_at hlt1, wordTape_at hlt2, List.getElem_take, List.getElem_take]
    · have hlen1 : ¬ (1 ≤ z ∧ z ≤ ((enc.take (k + 1)).length : ℤ)) := by
        simp only [List.length_take]
        omega
      have hlen2 : ¬ (1 ≤ z ∧ z ≤ ((enc.take k).length : ℤ)) := by
        simp only [List.length_take]
        omega
      rw [wordTape_none hlen1, wordTape_none hlen2]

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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hk_eq ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hR := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .cleanInR out))))
    (.inr (.inr (.inr (call, .cleanInL out))))
    (fun z => { ts with pIn := (p0 : ℤ) + z, pBnd := (p0 : ℤ) + z })
    (fun _ => .inr (.inr (.inr (call, .cleanInR out))))
    ({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) })
    (enc.length + 1 - p0) st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      have hne : simTapeBnd enc.length ((p0 : ℤ) + k) ≠ some true := by
        by_cases hz : (p0 : ℤ) + k = 0 <;> simp [simTapeBnd, hz]
        omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanInR out))), dIn := 1, dBnd := 1 }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInR]
          simp only [mkWork_tBnd, htBnd, hne, ↓reduceIte])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanInL out))),
          wBnd := some none, dIn := -1, dBnd := -1 }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInR]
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
  have hR0 : ({ ts with pIn := (p0 : ℤ) + (0 : ℕ), pBnd := (p0 : ℤ) + (0 : ℕ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at hpIn hpBnd
    simp [hpIn, hpBnd]
  rw [Nat.cast_zero, add_zero] at hR hR0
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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hk_eq ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hL := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .cleanInL out)))) nextQ
    (fun p =>
      ({ ts with
          tIn := wordTape (enc.take (p + 1).toNat), pIn := p + 1,
          tBnd := bndTape, pBnd := p + 1 } : TapeState kTM))
    ({ ts with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 })
    enc.length st0 (hk_eq _)
    (fun k hk b => by
      have hb : bndTape ((k : ℤ) + 1) = none := by
        simp only [bndTape, ite_eq_right_iff, reduceCtorEq, imp_false]
        omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanInL out))),
          wIn := some none, dIn := -1, dBnd := -1 }
        (hk_or _)
        (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInL]
          simp only [mkWork_tBnd, hb, reduceCtorEq, ↓reduceIte])]
      have hkp : ((k : ℤ) - 1 + 1) = (k : ℤ) := by omega
      have hk_nat : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have hwt : Function.update (wordTape (enc.take (k + 1))) ((k : ℤ) + 1) none =
          wordTape (enc.take k) := by
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
        exact wordTape_take_erase enc hk
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk_nat, hwt, hkp, Int.toNat_natCast, add_neg_cancel_right]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ _ { next := nextQ, wBnd := some none }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInL]
          simp only [mkWork_tBnd, neg_add_cancel, bndTape, ↓reduceIte]
          by_cases hk0 : 0 < kTM <;> simp [nextQ, hk0])]
      have hbnd' : Function.update bndTape 0 none = fun _ => none := by
        funext z
        by_cases hz : z = 0 <;> simp [bndTape, hz]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, neg_add_cancel,
        Int.toNat_zero, List.take_zero, hbnd', wordTape_nil, Nat.add_assoc])
  have hstart : ({ ts with
      tIn := wordTape (enc.take (((enc.length : ℤ) - 1 + 1).toNat)),
      pIn := ((enc.length : ℤ) - 1) + 1, tBnd := bndTape, pBnd := ((enc.length : ℤ) - 1) + 1 } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at htIn hpIn htBnd hpBnd
    simp [htIn, hpIn, htBnd, hpBnd]
  rw [hstart] at hL
  exact hL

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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hR := dcl_cleanInR_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    enc call out hp0 ts hpIn htBnd hpBnd
  have hL := dcl_cleanInL_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + (enc.length + 1 - p0 + 1)) enc call out
    ({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) })
    htIn rfl rfl rfl
  refine ⟨(enc.length + 1 - p0 + 1) + (enc.length + 1), by omega, ?_⟩
  simpa only [Nat.add_assoc] using hR.trans hL (hk_eq _)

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

private theorem tapeState_eq_of_clean {kTM : ℕ} (a b : TapeState kTM)
    (h1 : a.idxT = b.idxT) (h2 : a.idxP = b.idxP) (h3 : a.tN = b.tN) (h4 : a.pN = b.pN)
    (h5 : a.tW = b.tW) (h6 : a.pW = b.pW) (h7 : a.tU = b.tU) (h8 : a.pU = b.pU)
    (h9 : a.tG = b.tG) (h10 : a.pG = b.pG) (h11 : a.tJ = b.tJ) (h12 : a.pJ = b.pJ)
    (h13 : a.tU' = b.tU') (h14 : a.pU' = b.pU') (h15 : a.tSc = b.tSc) (h16 : a.pSc = b.pSc)
    (h17 : a.tIn = b.tIn) (h18 : a.pIn = b.pIn) (h19 : a.tBnd = b.tBnd) (h20 : a.pBnd = b.pBnd)
    (h21 : a.tWork = b.tWork) (h22 : a.pWork = b.pWork)
    (h23 : a.tVis = b.tVis) (h24 : a.pVis = b.pVis) :
    a = b := by
  cases a
  cases b
  dsimp only at *
  subst_vars
  rfl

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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hk_eq ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hrun := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .cleanW1 out i))))
    (.inr (.inr (.inr (call, .cleanW2 out i))))
    (fun z =>
      ({ ts with
          pWork := Function.update ts.pWork i (p + z),
          pVis := Function.update ts.pVis i (p + z) } : TapeState kTM))
    (fun _ => .inr (.inr (.inr (call, .cleanW1 out i))))
    ({ ts with pWork := Function.update ts.pWork i R, pVis := Function.update ts.pVis i R })
    ((R - p).toNat + 1) st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      have hne : visInterval L R (p + k) ≠ none := by
        simp only [visInterval, show L ≤ p + k ∧ p + k ≤ R by omega, and_self, ↓reduceIte,
          ne_eq, reduceCtorEq, not_false_eq_true]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW1 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW1]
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
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW2 out i))),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW1]
          simp only [mkWork_tVis, htV, Function.update_self, hnone])]
      simp only [TapeState.applyAct, updTape, update_add_sign, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, show p + (((R - p).toNat + 1 : ℕ) : ℤ) + -1 = R by omega,
        Nat.add_assoc])
  have h0 : ({ ts with
      pWork := Function.update ts.pWork i (p + (0 : ℕ)),
      pVis := Function.update ts.pVis i (p + (0 : ℕ)) } : TapeState kTM) = ts := by
    congr 1
    · funext j
      by_cases hj : j = i <;> simp [hj, hpW]
    · funext j
      by_cases hj : j = i <;> simp [hj, hpV]
  rw [h0] at hrun
  exact hrun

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
  have hk_or : M.kind (.inr (.inr (.inr (call, .cleanW2 out i)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, .cleanW2 out i)))) = .universal := by
    cases h : call.isUniv
    · simp only [M, ac0Kind, h, Bool.false_eq_true, ↓reduceIte, true_or]
    · simp only [M, ac0Kind, h, ↓reduceIte, or_true]
  have hv : mkTv (k + 1) ((k : ℤ) + 1) = some true := by
    have hne : (k : ℤ) + 1 ≠ 0 := by omega
    have hin : L ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ ((k + 1 : ℕ) : ℤ) := by omega
    simp only [mkTv, visInterval, hin, and_self, ↓reduceIte, hne]
  rw [next_toCfg_of_action M w b _ _ _
    { next := .inr (.inr (.inr (call, .cleanW2 out i))),
      wWork := Function.update (fun _ => none) i (some none),
      wVis := Function.update (fun _ => none) i (some none),
      dWork := Function.update (fun _ => 0) i (-1),
      dVis := Function.update (fun _ => 0) i (-1) }
    hk_or (by
      rw [ac0Machine_tr_dcl, dclFieldAct_cleanW2]
      simp only [mkWork_tVis, Function.update_self, hv])]
  simp only [TapeState.applyAct, update_write_opt, update_add_sign, SignType.coe_neg_one,
    SignType.coe_zero, add_zero]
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
  simp only [show (fun z => if (R.toNat : ℤ) < z then none else ts.tWork i z) = ts.tWork i from
    funext fun z => by
      by_cases hrz : R < z
      · simp only [Int.toNat_of_nonneg h0R, hrz, ↓reduceIte]
        exact (htW_none z (by omega)).symm
      · simp only [Int.toNat_of_nonneg h0R, hrz, ↓reduceIte]]
  simp only [show visInterval L (R.toNat : ℤ) = ts.tVis i by rw [htV, Int.toNat_of_nonneg h0R]]
  have htw1 : Function.update ts.tWork i (ts.tWork i) = ts.tWork := Function.update_eq_self i _
  have htv1 : Function.update ts.tVis i (ts.tVis i) = ts.tVis := Function.update_eq_self i _
  have hp1 : Function.update ts.pWork i R = ts.pWork := by
    rw [← hpW]
    exact Function.update_eq_self i _
  have hp2 : Function.update ts.pVis i R = ts.pVis := by
    rw [← hpV]
    exact Function.update_eq_self i _
  rw [htw1, htv1, hp1, hp2]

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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let mkTw (k : ℕ) : ℤ → Option Bool := fun z => if (k : ℤ) < z then none else ts.tWork i z
  let mkTv (k : ℕ) : ℤ → Option Bool := visInterval L (k : ℤ)
  have hrun := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .cleanW2 out i))))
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
    R.toNat st0 (hk_eq _)
    (fun k hk b => by
      have hk1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have hs := dcl_cleanW2_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call out i L hL0 ts
        (st0 + (R.toNat - (k + 1))) k b
      simp only [hk1, show (k : ℤ) - 1 + 1 = k by omega, Int.toNat_natCast]
      dsimp only [M]
      rw [hs]
      congr 1
      omega)
    (fun b => by
      have hv : mkTv 0 0 = some false := by
        simp only [mkTv, visInterval, hL0, Nat.cast_zero, le_refl, and_self, ↓reduceIte]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW2]
          simp only [mkWork_tVis, Function.update_self, neg_add_cancel, Int.toNat_zero, hv])]
      simp only [TapeState.applyAct, update_write_opt, update_add_sign,
        SignType.coe_neg_one, SignType.coe_zero, add_zero, zero_add, neg_add_cancel,
        Int.toNat_zero, show mkTv 0 = visInterval L 0 from rfl,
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
  rw [htw_eq, hL1]
  have htw1 : Function.update ts.tWork i (ts.tWork i) = ts.tWork := Function.update_eq_self i _
  have hp1 : Function.update ts.pWork i (-1) = ts.pWork := by
    rw [← hpW]
    exact Function.update_eq_self i _
  have hp2 : Function.update ts.pVis i (-1) = ts.pVis := by
    rw [← hpV]
    exact Function.update_eq_self i _
  rw [htw1, hp1, hp2]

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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let mkTw (p : ℤ) : ℤ → Option Bool := fun z => if L + p < z then none else ts.tWork i z
  have hrun := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .cleanW3 out i))))
    (.inr (.inr (.inr (call, .cleanW4 out i))))
    (fun p =>
      ({ ts with
          tWork := Function.update ts.tWork i (mkTw p),
          pWork := Function.update ts.pWork i (L + p),
          pVis := Function.update ts.pVis i (L + p) } : TapeState kTM))
    ({ ts with
        tWork := Function.update ts.tWork i (fun _ => none),
        pWork := Function.update ts.pWork i L, pVis := Function.update ts.pVis i L })
    (-L).toNat st0 (hk_eq _)
    (fun k hk b => by
      have hv : visInterval L 0 (L + (k : ℤ)) = some true := by
        have hne : L + (k : ℤ) ≠ 0 := by omega
        have hin : L ≤ L + (k : ℤ) ∧ L + (k : ℤ) ≤ 0 := by omega
        simp only [visInterval, hin, and_self, ↓reduceIte, hne]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW3]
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
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW3]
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
  simp only [Nat.cast_zero, add_zero, htv0]
  have htv1 : Function.update ts.tVis i (ts.tVis i) = ts.tVis := Function.update_eq_self i _
  have hp1 : Function.update ts.pWork i L = ts.pWork := by
    rw [← hpW]
    exact Function.update_eq_self i _
  have hp2 : Function.update ts.pVis i L = ts.pVis := by
    rw [← hpV]
    exact Function.update_eq_self i _
  rw [htv1, hp1, hp2]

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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let mkTv (z0 : ℤ) : ℤ → Option Bool := fun z => if z < z0 then none else visInterval L 0 z
  have hrun := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .cleanW4 out i)))) nextQ
    (fun z =>
      ({ ts with
          pWork := Function.update ts.pWork i (L + z),
          tVis := Function.update ts.tVis i (mkTv (L + z)),
          pVis := Function.update ts.pVis i (L + z) } : TapeState kTM))
    (fun _ => .inr (.inr (.inr (call, .cleanW4 out i))))
    ({ ts with
        pWork := Function.update ts.pWork i 0,
        tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 })
    (-L).toNat st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      have hv : mkTv (L + k) (L + k) = some true := by
        have hne : L + (k : ℤ) ≠ 0 := by omega
        have hin : L ≤ L + (k : ℤ) ∧ L + (k : ℤ) ≤ 0 := by omega
        simp only [mkTv, lt_self_iff_false, ↓reduceIte, visInterval, hin, and_self, hne]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          wVis := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW4]
          simp only [mkWork_tVis, Function.update_self, hv])]
      simp only [mkTv, TapeState.applyAct, update_write_opt, update_add_sign,
        SignType.coe_one, SignType.coe_zero, add_zero, Nat.cast_add, Nat.cast_one, add_assoc,
        cleanW4_update_step L k])
    (fun b => by
      have hLn : L + ((-L).toNat : ℤ) = 0 := by omega
      have hv : mkTv (L + ((-L).toNat : ℤ)) (L + ((-L).toNat : ℤ)) = some false := by
        simp only [hLn, mkTv, lt_self_iff_false, ↓reduceIte, visInterval, hL0, le_refl, and_self]
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inr (call, .cleanW4 out i))))
        (st0 + (-L).toNat)
        { next := nextQ, wVis := Function.update (fun _ => none) i (some none) }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW4]
          simp only [mkWork_tVis, Function.update_self, hv]
          by_cases hni : i.val + 1 < kTM <;> simp [nextQ, hni])]
      simp only [TapeState.applyAct, update_write_opt, SignType.coe_zero, add_zero, hLn,
        Nat.add_assoc, show Function.update (mkTv 0) 0 none = fun _ => none from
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
    ∃ S ≤ 5 * B + 5, ∃ ts' : TapeState kTM,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
        (ts'.toCfg nextQ (st0 + S)) ∧
      WorkCleanFrom ts' B (i.val + 1) ∧
      ts'.tIn = ts.tIn ∧ ts'.pIn = ts.pIn ∧ ts'.tBnd = ts.tBnd ∧ ts'.pBnd = ts.pBnd ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧ ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP := by
  intro M nextQ
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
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
  let ts4 : TapeState kTM :=
    { ts with
      tWork := Function.update ts.tWork i (fun _ => none), pWork := Function.update ts.pWork i 0,
      tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 }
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
  have hchain := (((h1.trans h2 (hk_eq _)).trans h3 (hk_eq _)).trans h4 (hk_eq _))
  exact ⟨((R - ts.pWork i).toNat + 2) + (R.toNat + 1) + ((-L).toNat + 1) + ((-L).toNat + 1),
    by omega, ts4,
    by simpa only [ts1, ts2, ts3, ts4, Function.update_idem, Nat.add_assoc] using hchain,
    cleanW_tape_workCleanFrom hcw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dcl_cleanW_loop {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (B : ℕ) :
    ∀ (rem : ℕ) (i : Fin kTM) (_ : i.val + 1 + rem = kTM) (ts : TapeState kTM),
    WorkCleanFrom ts B i.val →
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    ∃ S ≤ (rem + 1) * (5 * B + 5), ∃ ts' : TapeState kTM,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
        (ts'.toCfg (ac0ReturnCont out call.cont) (st0 + S)) ∧
      (∀ j : Fin kTM, ts'.tWork j = (fun _ => none) ∧ ts'.pWork j = 0 ∧
        ts'.tVis j = (fun _ => none) ∧ ts'.pVis j = 0) ∧
      ts'.tIn = ts.tIn ∧ ts'.pIn = ts.pIn ∧ ts'.tBnd = ts.tBnd ∧ ts'.pBnd = ts.pBnd ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧ ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP := by
  intro rem
  induction rem generalizing st0 with
  | zero =>
    intro i hi ts hcw
    obtain ⟨S, hS, ts', hrun, hcw', hrest⟩ :=
      dcl_cleanW_tape_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) call out B i ts hcw
    have hni : ¬ (i.val + 1 < kTM) := by omega
    simp only [hni, ↓reduceDIte] at hrun
    refine ⟨S, by omega, ts', hrun, fun j => ?_, hrest⟩
    have hj := hcw' j
    simpa only [show j.val < i.val + 1 by omega, ↓reduceIte] using hj
  | succ rem ih =>
    intro i hi ts hcw
    have hk_eq : ∀ ph,
        (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind (.inr (.inr (.inr (call, ph)))) =
        if call.isUniv then .universal else .existential := fun _ => rfl
    obtain ⟨S1, hS1, ts1, hrun1, hcw1, hrest1⟩ :=
      dcl_cleanW_tape_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) call out B i ts hcw
    have hhi : i.val + 1 < kTM := by omega
    simp only [hhi, ↓reduceDIte] at hrun1
    obtain ⟨S2, hS2, ts2, hrun2, hclean2, hrest2⟩ :=
      ih ⟨i.val + 1, hhi⟩ (by dsimp only; omega) ts1 hcw1
    refine ⟨S1 + S2, by nlinarith, ts2,
      by simpa only [Nat.add_assoc] using hrun1.trans hrun2 (hk_eq _), hclean2, by grind only⟩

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
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  obtain ⟨S_in, hS_in, dr_in⟩ := dcl_buildInput_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (w := w) (st0 := st0) hW hn hu hg hj hu' call ts htW hpW htSc hpSc htIn hpIn htBnd hpBnd
    htN hpN ha0 ha1 ha2
  obtain ⟨τ, hτ, p0, hp0, ts_sim, dr_sim, hIn1, hpIn1, hBnd1, hpBnd1, hvis1, hrest1⟩ :=
    dcl_sim_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + S_in) call htm
      ({ ts with tIn := wordTape enc, pIn := 1, tBnd := simTapeBnd enc.length, pBnd := 1 } :
        TapeState kTM)
      rfl rfl rfl rfl htWork hpWork htVis hpVis
  obtain ⟨S_cl, hS_cl, dr_cl⟩ := dcl_cleanIn_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (w := w) (st0 := st0 + S_in + (τ + 2)) enc call out hp0 ts_sim hIn1 hpIn1 hBnd1 hpBnd1
  let ts_in :=
    ({ ts_sim with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 } :
      TapeState kTM)
  rcases hrest1 with ⟨hW1, hpW1, hSc1, hpSc1, hN1, hpN1, hU1, hpU1,
    hG1, hpG1, hJ1, hpJ1, hU'1, hpU'1, hidxT1, hidxP1⟩
  by_cases hk0 : 0 < kTM
  · simp only [hk0, ↓reduceDIte] at dr_cl
    obtain ⟨S_w, hS_w, ts_end, dr_w, hclean_w, hrest_w⟩ :=
      dcl_cleanW_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
        (st0 := st0 + S_in + (τ + 2) + S_cl) call out (τ + 1) (kTM - 1) ⟨0, hk0⟩
        (by dsimp only; omega) ts_in (fun i => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact hvis1 i)
    rcases hrest_w with ⟨wIn, wpIn, wBnd, wpBnd, wW, wpW, wSc, wpSc, wN, wpN,
      wU, wpU, wG, wpG, wJ, wpJ, wU', wpU', widxT, widxP⟩
    have hts_eq : ts_end = ts := tapeState_eq_of_clean ts_end ts
      (widxT.trans hidxT1) (widxP.trans hidxP1) (wN.trans hN1) (wpN.trans hpN1)
      (wW.trans hW1) (wpW.trans hpW1) (wU.trans hU1) (wpU.trans hpU1)
      (wG.trans hG1) (wpG.trans hpG1) (wJ.trans hJ1) (wpJ.trans hpJ1)
      (wU'.trans hU'1) (wpU'.trans hpU'1) (wSc.trans hSc1) (wpSc.trans hpSc1)
      (wIn.trans htIn.symm) (wpIn.trans hpIn.symm)
      (wBnd.trans htBnd.symm) (wpBnd.trans hpBnd.symm)
      (funext fun i => (hclean_w i).1.trans (htWork i).symm)
      (funext fun i => (hclean_w i).2.1.trans (hpWork i).symm)
      (funext fun i => (hclean_w i).2.2.1.trans (htVis i).symm)
      (funext fun i => (hclean_w i).2.2.2.trans (hpVis i).symm)
    have hS_w_bnd : S_w ≤ kTM * (5 * (T + 1) + 5) := by
      have : (kTM - 1 + 1) * (5 * (τ + 1) + 5) ≤ kTM * (5 * (T + 1) + 5) := by
        rw [Nat.sub_add_cancel hk0]
        exact Nat.mul_le_mul_left kTM (by omega)
      omega
    refine ⟨S_in + (τ + 2) + S_cl + S_w, by omega, ?_⟩
    have hchain := ((dr_in.trans dr_sim (hk_eq _)).trans dr_cl (hk_eq _)).trans dr_w (hk_eq _)
    rw [hts_eq] at hchain
    simpa only [Nat.add_assoc] using hchain
  · simp only [hk0, ↓reduceDIte] at dr_cl
    have hts_eq : ts_in = ts := tapeState_eq_of_clean ts_in ts
      hidxT1 hidxP1 hN1 hpN1 hW1 hpW1 hU1 hpU1 hG1 hpG1 hJ1 hpJ1 hU'1 hpU'1 hSc1 hpSc1
      htIn.symm hpIn.symm htBnd.symm hpBnd.symm
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
    change DetRun call.isUniv M w S_cl _ (ts_in.toCfg _ _) at dr_cl
    rw [hts_eq] at dr_cl
    refine ⟨S_in + (τ + 2) + S_cl, by omega, ?_⟩
    simpa only [Nat.add_assoc] using (dr_in.trans dr_sim (hk_eq _)).trans dr_cl (hk_eq _)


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
  have hval : ∀ s : ArgSrc, s.eval n u g j u' < 2 ^ W := fun s => by
    cases s <;> simp only [ArgSrc.eval] <;>
      first | exact hn | exact hu | exact hg | exact hj | exact hu' |
        exact Nat.two_pow_pos W |
        exact lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW) |
        exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)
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

end Cslib.Circuits.Boolean
