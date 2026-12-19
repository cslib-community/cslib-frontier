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

/-!
# Binary DCL serialization (`UniformAC0Converse`)

This module verifies Phase 4a of `ac0Machine`: serializing a 5-field `TC0DCLQuery` onto `tIn`
and bracketing `tBnd` (`dcl_buildInput_run`).
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Complexity.RandomAccessAltMachine Cslib.Encoding
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean.UniformAC0Converse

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

/-- Bit-length bounds (`4 ≤ |enc| ≤ 7 * W + 8`) for bounded 5-field `TC0DCLQuery` inputs. -/
theorem length_encTC0DCLQuery_bounds {q : TC0DCLQuery} {W : ℕ}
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

/-! ### Phase 4a: Binary DCL field serialization onto `tIn` -/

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
    (_htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := constEmitList (decide (idx.val < 4)) val
    DetRun call.isUniv M w (L.length + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .emitConst idx val 0)))) st0)
      (({ ts with
            tIn := wordTape (pre ++ L), pIn := 1 + ((pre ++ L).length : ℤ),
            pBnd := 1 + ((pre ++ L).length : ℤ) } : TapeState kTM).toCfg
        (dclNextField call idx) (st0 + (L.length + 1))) := by
  intro M L
  have hL : L.length ≤ 5 := length_constEmitList_le _ _
  have hts0 : ({ ts with
      tIn := wordTape (pre ++ L.take 0),
      pIn := 1 + ((pre ++ L.take 0).length : ℤ),
      pBnd := 1 + ((pre ++ L.take 0).length : ℤ) } : TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [htIn, hpIn, hpBnd, List.take_zero, List.append_nil]
  have hfwd := dcl_fwd_up tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.emitConst idx val 0)
    (dclNextField call idx)
    (fun k =>
      ({ ts with
          tIn := wordTape (pre ++ L.take k),
          pIn := 1 + ((pre ++ L.take k).length : ℤ),
          pBnd := 1 + ((pre ++ L.take k).length : ℤ) } : TapeState kTM))
    (fun k => .emitConst idx val ⟨min k 5, by omega⟩)
    ({ ts with
        tIn := wordTape (pre ++ L), pIn := 1 + ((pre ++ L).length : ℤ),
        pBnd := 1 + ((pre ++ L).length : ℤ) })
    L.length st0 rfl
    (fun k hk b => by
      have hk5 : min k 5 = k := Nat.min_eq_left (by omega)
      have hget : L[k]? = some L[k] := List.getElem?_eq_getElem hk
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + k)
        { next := .inr (.inr (.inr (call, .emitConst idx val ⟨k + 1, by omega⟩))),
          wIn := some (some L[k]), dIn := 1, dBnd := 1 } (by
          rw [dclFieldAct_emitConst_some (bit := L[k]) _ _ _ _ _ _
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
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + L.length)
        { next := dclNextField call idx } (by
          rw [dclFieldAct_emitConst_none _ _ _ _ _ _ (by simpa only [L, hk5] using hget)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, List.take_length,
        Nat.add_assoc])
  rwa [hts0] at hfwd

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
  have hts0 : (({ ts with pW := (0 : ℤ), tSc := tapeBits 0 v, pSc := (0 : ℤ) } :
      TapeState kTM).shiftSrc src (0 : ℤ)) = ts := by
    rw [TapeState.shiftSrc_zero]
    apply TapeState.ext <;> simp only [hpW, htSc, hpSc, tapeBits_zero]
  have hfwd := dcl_fwd_up tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.copyToSc idx src)
    (.inr (.inr (.inr (call, .stripSc idx src))))
    (fun k => ({ ts with pW := (k : ℤ), tSc := tapeBits k v, pSc := (k : ℤ) } :
      TapeState kTM).shiftSrc src (k : ℤ))
    (fun _ => .copyToSc idx src)
    (({ ts with pW := (W : ℤ) - 1, tSc := tapeBits W v, pSc := (W : ℤ) - 1 } :
      TapeState kTM).shiftSrc src ((W : ℤ) - 1))
    W st0 rfl
    (fun k hk b => by
      have hsrcK : ({ ts with pW := (k : ℤ), tSc := tapeBits k v, pSc := (k : ℤ) } :
          TapeState kTM).HasSrc src W v := by
        cases src <;> exact hsrc
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + k)
        (dirArgSrc src 1
          { next := .inr (.inr (.inr (call, .copyToSc idx src))),
            wSc := some (some (v.testBit k)), dW := 1, dSc := 1 }) (by
          rw [dclFieldAct_copyToSc, readArgSrc_shiftSrc_mkWork _ hconst hsrcK hk]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW, tapeBits_at hk])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (k : ℤ) 1 _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_one, SignType.coe_zero,
        add_zero, tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + W)
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))), dW := -1, dSc := -1 }) (by
          rw [dclFieldAct_copyToSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (W : ℤ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, sub_eq_add_neg, Nat.add_assoc])
  rwa [Nat.cast_zero, hts0] at hfwd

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
    rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b
      (({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1))
      call (.stripSc idx src) (st0 + (W - len))
      { next := .inr (.inr (.inr (call, .rewSc idx src))) } (by
        rw [dclFieldAct_stripSc]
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
  have hloop := DetRun.iterate_down call.isUniv M w 1
    (fun r => (({ ts with
        pW := ((len + r : ℕ) : ℤ) - 1, tSc := tapeBits (len + r) v,
        pSc := ((len + r : ℕ) : ℤ) - 1 } : TapeState kTM).shiftSrc src
        (((len + r : ℕ) : ℤ) - 1)).toCfg
      (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + ((W - len) - r)))
    (W - len) (fun _ _ => rfl) fun r hr => DetRun.single call.isUniv M w rfl fun b => by
      have hkW : len + r < W := by omega
      have hbit : v.testBit (len + r) = false := testBit_ge_bits_length (Nat.le_add_right len r)
      have hcast : (((len + (r + 1) : ℕ) : ℤ) - 1) = (len + r : ℕ) := by
        push_cast
        omega
      rw [hcast, ← Nat.add_assoc, dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))),
            wSc := some none, dW := -1, dSc := -1 }) (by
          rw [dclFieldAct_stripSc]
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
    (dcl_stripSc_end tm b0 b10 b11 Kw Cw d Kwpos Cwpos hlen call idx src ts htW) rfl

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
  exact dcl_rew_down tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.rewSc idx src)
    (.inr (.inr (.inr (call, .emitSc idx))))
    (fun p => ({ ts with pW := p, tSc := tapeBits len v, pSc := p } : TapeState kTM).shiftSrc src p)
    (({ ts with pW := 0, tSc := tapeBits len v, pSc := 0 } : TapeState kTM).shiftSrc src 0)
    len st0
    (fun k hk b => by
      have hkW : k < W := lt_of_lt_of_le hk hlen
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .rewSc idx src))), dW := -1, dSc := -1 }) (by
          rw [dclFieldAct_rewSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW,
            tapeBits_at hkW])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (k : ℤ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + len)
        (dirArgSrc src 1 { next := .inr (.inr (.inr (call, .emitSc idx))), dW := 1, dSc := 1 })
        (by
          rw [dclFieldAct_rewSc]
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
  have hs1 : DetRun call.isUniv M w 1
      ((mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
      ((mkS k (curPre k ++ [true])).toCfg
        (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1)) := by
    refine DetRun.single call.isUniv M w rfl fun b => ?_
    rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b (mkS k (curPre k)) call
      (.emitSc idx) (st0 + 2 * k)
      { next := .inr (.inr (.inr (call, .emitScBit idx (v.testBit k)))),
        wIn := some (some true), dIn := 1, dBnd := 1 }
      (by
        rw [dclFieldAct_emitSc]
        simp only [mkS, mkWork_tSc, htSc, tapeBits_at hk, hidx, ↓reduceIte])]
    simp only [mkS, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
    rw [wordTape_update_append]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc]
  have hs2 : DetRun call.isUniv M w 1
      ((mkS k (curPre k ++ [true])).toCfg
        (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1))
      ((mkS (k + 1) (curPre (k + 1))).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * (k + 1))) := by
    refine DetRun.single call.isUniv M w rfl fun b => ?_
    rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b (mkS k (curPre k ++ [true])) call
      (.emitScBit idx (v.testBit k)) (st0 + 2 * k + 1)
      { next := .inr (.inr (.inr (call, .emitSc idx))), wIn := some (some (v.testBit k)),
        dIn := 1, dBnd := 1, dW := 1, dSc := 1 } (by rw [dclFieldAct_emitScBit])]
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
  exact hs1.trans hs2 rfl

private theorem dcl_emitSc_delim_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (_hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5)
    (hidx : idx.val < 4) (pre : List Bool) (ts : TapeState kTM)
    (_htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = tapeBits v.bits.length v) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (_htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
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
  let curPre (k : ℕ) := pre ++ (v.bits.take k).flatMap (fun b => [true, b])
  let mkS (p : ℕ) (pre' : List Bool) : TapeState kTM :=
    { ts with
      pW := (p : ℤ), pSc := (p : ℤ), tIn := wordTape pre',
      pIn := 1 + (pre'.length : ℤ), pBnd := 1 + (pre'.length : ℤ) }
  have hts0 : mkS 0 (curPre 0) = ts := by
    apply TapeState.ext <;>
      simp only [mkS, curPre, Nat.cast_zero, List.take_zero, List.flatMap_nil, List.append_nil,
        hpW, hpSc, htIn, hpIn, hpBnd]
  have hloop := DetRun.iterate call.isUniv M w 2
    (fun k => (mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
    len (fun _ _ => rfl) fun k hk =>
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
    refine DetRun.single call.isUniv M w rfl fun b => ?_
    rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b (mkS len (curPre len)) call
      (.emitSc idx) (st0 + 2 * len)
      { next := .inr (.inr (.inr (call, .eraseSc idx))), wIn := some (some false),
        dIn := 1, dBnd := 1, dW := -1, dSc := -1 } (by
        rw [dclFieldAct_emitSc]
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
  exact hloop.trans hend rfl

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
  have hts0 : ({ ts with
      pW := (0 : ℤ), pSc := (0 : ℤ), tIn := wordTape (pre ++ v.bits.take 0),
      pIn := 1 + ((pre ++ v.bits.take 0).length : ℤ),
      pBnd := 1 + ((pre ++ v.bits.take 0).length : ℤ) } : TapeState kTM) = ts := by
    apply TapeState.ext <;>
      simp only [hpW, hpSc, htIn, hpIn, hpBnd, List.take_zero, List.append_nil]
  have hfwd := dcl_fwd_up tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.emitSc idx)
    (.inr (.inr (.inr (call, .eraseSc idx))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), pSc := (k : ℤ), tIn := wordTape (pre ++ v.bits.take k),
          pIn := 1 + ((pre ++ v.bits.take k).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits.take k).length : ℤ) } : TapeState kTM))
    (fun _ => .emitSc idx)
    ({ ts with
        pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1, tIn := wordTape (pre ++ v.bits),
        pIn := 1 + ((pre ++ v.bits).length : ℤ), pBnd := 1 + ((pre ++ v.bits).length : ℤ) })
    len st0 rfl
    (fun k hk b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + k)
        { next := .inr (.inr (.inr (call, .emitSc idx))), wIn := some (some (v.testBit k)),
          dIn := 1, dBnd := 1, dW := 1, dSc := 1 } (by
          rw [dclFieldAct_emitSc]
          have hk' : k < v.bits.length := hk
          simp only [mkWork_tSc, htSc, tapeBits_at hk', hidx, ↓reduceIte])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [wordTape_update_append]
      simp only [testBit_eq_getElem_bits hk, ← List.append_assoc,
        List.take_succ_eq_append_getElem hk, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + len)
        { next := .inr (.inr (.inr (call, .eraseSc idx))), dW := -1, dSc := -1 } (by
          rw [dclFieldAct_emitSc]
          have hnone : ts.tSc (len : ℤ) = none := by
            rw [htSc]
            exact tapeBits_none (by omega : ¬ (0 ≤ (len : ℤ) ∧ (len : ℤ) < v.bits.length))
          simp only [mkWork_tSc, hnone, hidx, ↓reduceIte])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        len, List.take_length, sub_eq_add_neg, Nat.add_assoc])
  rwa [Nat.cast_zero, hts0] at hfwd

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
  have hts1 : ({ ts with pW := 0, tSc := fun _ => none, pSc := 0 } : TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [hpW, htSc, hpSc]
  have hrew := dcl_rew_down tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call (.eraseSc idx)
    (dclNextField call idx)
    (fun p => { ts with pW := p, tSc := tapeBits (p + 1).toNat v, pSc := p })
    ts len st0
    (fun k hk b => by
      have hkW : k < W := lt_of_lt_of_le hk hlen
      have hk1 : (((k : ℤ) + 1).toNat) = k + 1 := by omega
      have hk0 : ((((k : ℤ) - 1) + 1).toNat) = k := by omega
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ _
        { next := .inr (.inr (.inr (call, .eraseSc idx))), wSc := some none, dW := -1, dSc := -1 }
        (by
          rw [dclFieldAct_eraseSc]
          simp only [mkWork_tW, htW, tapeBits_at hkW])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk1, hk0, tapeBits_update_none]
      simp only [sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b _ call _ (st0 + len)
        { next := dclNextField call idx, dW := 1, dSc := 1 } (by
          rw [dclFieldAct_eraseSc]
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
  let src := callFieldSrc call idx
  have h1 : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
      (ts.toCfg (.inr (.inr (.inr (call, .copyToSc idx src)))) (st0 + 1)) := by
    refine DetRun.single call.isUniv M w rfl fun b => ?_
    rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b ts call (.fieldStart idx) st0
      { next := .inr (.inr (.inr (call, .copyToSc idx src))) }
      (dclFieldAct_fieldStart_nonconst _ _ hcf _)]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have h2 := dcl_copyToSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1)
    call idx src hcf ts hsrc htW hpW htSc hpSc
  have h3 := dcl_stripSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + (W + 1)) hv call idx src ts htW
  have h4 := dcl_rewSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1)) hv call idx src ts htW
  dsimp only at h4
  rw [TapeState.shiftSrc_zero] at h4
  have h14 := ((h1.trans h2 rfl).trans h3 rfl).trans h4 rfl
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
      (h14.trans h5 rfl).trans h6 rfl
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
      (h14.trans h5 rfl).trans h6 rfl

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
  cases hcf : (callFieldSrc call idx).constFin with
  | some c =>
    rw [hcf] at hsrc
    subst hsrc
    have h1 : DetRun call.isUniv M w 1
        (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
        (ts.toCfg (.inr (.inr (.inr (call, .emitConst idx c 0)))) (st0 + 1)) := by
      refine DetRun.single call.isUniv M w rfl fun b => ?_
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b ts call (.fieldStart idx) st0
        { next := .inr (.inr (.inr (call, .emitConst idx c 0))) }
        (dclFieldAct_fieldStart_const _ _ hcf _)]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
    have h2 := dcl_emitConst_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1)
      call idx c pre ts htIn hpIn htBnd hpBnd
    have hchunk : constEmitList (decide (idx.val < 4)) c = chunk := by
      rw [constEmitList_eq]
      by_cases h : idx.val < 4
      · simp only [chunk, h, decide_true, ↓reduceIte]
      · simp only [chunk, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨1 + (chunk.length + 1), ?_, ?_⟩
    · have hlen := length_constEmitList_le (decide (idx.val < 4)) c
      rw [hchunk] at hlen
      omega
    · dsimp only at h2
      rw [hchunk] at h2
      simpa only [Nat.add_assoc] using h1.trans h2 rfl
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
    (htBnd : ts.tBnd = simTapeBnd enc.length) :
    DetRun call.isUniv (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w (enc.length + 1)
      (({ ts with pIn := (enc.length : ℤ), pBnd := (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .rewIn)))) st0)
      (({ ts with pIn := 1, pBnd := 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .startTM)))) (st0 + (enc.length + 1))) := by
  simpa only [show ((enc.length : ℤ) - 1) + 1 = enc.length by omega] using
    dcl_rew_down tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call .rewIn
      (.inr (.inr (.inr (call, .startTM))))
      (fun p => { ts with pIn := p + 1, pBnd := p + 1 }) ({ ts with pIn := 1, pBnd := 1 })
      enc.length st0
      (fun k hk b => by
        rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b
          ({ ts with pIn := (k : ℤ) + 1, pBnd := (k : ℤ) + 1 } : TapeState kTM)
          call .rewIn (st0 + (enc.length - (k + 1)))
          { next := .inr (.inr (.inr (call, .rewIn))), dIn := -1, dBnd := -1 } (by
          rw [dclFieldAct_rewIn]
          simp only [mkWork_tBnd, htBnd,
            simTapeBnd_inner (by omega : 1 ≤ (k : ℤ) + 1) (by omega : (k : ℤ) + 1 ≤ enc.length),
            reduceCtorEq, ↓reduceIte])]
        simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
          add_neg_cancel_right, show ((k : ℤ) - 1) + 1 = (k : ℤ) by omega]
        congr 1
        omega)
      (fun b => by
        rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b
          ({ ts with pIn := (-1 : ℤ) + 1, pBnd := (-1 : ℤ) + 1 } : TapeState kTM)
          call .rewIn (st0 + enc.length)
          { next := .inr (.inr (.inr (call, .startTM))), dIn := 1, dBnd := 1 } (by
          rw [dclFieldAct_rewIn]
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

/-- Any `ArgSrc` selector evaluates below `2 ^ W` when all backing registers do (`2 ≤ W`). -/
theorem argSrc_eval_lt (s : ArgSrc) {W n u g j u' : ℕ} (hW : 2 ≤ W)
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
  have hfin : DetRun call.isUniv M w 1
      (({ ts with
          tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
          tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .finishIn)))) st0)
      (({ ts with
          tIn := wordTape enc, pIn := (enc.length : ℤ),
          tBnd := simTapeBnd enc.length, pBnd := (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .rewIn)))) (st0 + 1)) :=
    DetRun.single call.isUniv M w rfl fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b
        ({ ts with
            tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
            tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM)
        call .finishIn st0
        { next := .inr (.inr (.inr (call, .rewIn))),
          wBnd := some (some true), dIn := -1, dBnd := -1 } (dclFieldAct_finishIn _ _ _)]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        show 1 + (enc.length : ℤ) = (enc.length + 1 : ℤ) by omega,
        bndTape_hi_update, add_neg_cancel_right]
  have hrew := dcl_rewIn_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1) enc call ({ ts with tIn := wordTape enc, tBnd := simTapeBnd enc.length }) rfl
  simpa only [Nat.add_assoc] using hfin.trans hrew rfl

/-- Phase 4a serialization of a 5-field `TC0DCLQuery` onto `tIn` and setup of `tBnd`. -/
theorem dcl_buildInput_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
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
    DetRun.single call.isUniv M w rfl fun b => by
      rw [dcl_next_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w b ts call (.initBnd) st0
        { next := .inr (.inr (.inr (call, .fieldStart 0))),
          wBnd := some (some false), dIn := 1, dBnd := 1 } (dclFieldAct_initBnd _ _ _)]
      have htIn' : ts.tIn = wordTape ([] : List Bool) :=
        htIn.trans (wordTape_nil (Symbol := Bool)).symm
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
  have hchain := (((((hinit.trans d0 rfl).trans d1 rfl).trans d2 rfl).trans d3 rfl).trans
    d4 rfl).trans hfin rfl
  have henc_len : enc.length = (encTC0DCLQuery q).length := rfl
  refine ⟨1 + S0 + S1 + S2 + S3 + S4 + (1 + (enc.length + 1)), ?_, ?_⟩
  · omega
  · simpa only [Nat.add_assoc] using hchain

end Cslib.Circuits.Boolean.UniformAC0Converse
