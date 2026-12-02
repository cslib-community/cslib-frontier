/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Catalytic.PrefixSemimeasureCoding
public import CslibFrontier.Foundations.Data.BitString.Binary

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Functional Arithmetic Encoding and Decoding for Prefix Semimeasures

Functional models and loop-invariant correctness proofs for constant-buffer arithmetic coding
of binary strings with respect to a prefix semimeasure:

* `reverseEncode` and `reverseEncode_correct`: right-to-left functional arithmetic encoder whose
  loop invariant bounds the stored lookahead buffer to at most `5` bits on inputs satisfying a
  final compression record (`HasFCR`).
* `decodeNextBit`, `decodeNextBit_correct`, `reverseDecode`, and `reverseDecode_correct`:
  left-to-right functional decoder recovering the original string with a `≤ 4`-bit stored buffer
  bound at loop boundaries (`readCodeSuffix` builds a list of the remaining code and
  `decodeNextBit` concatenates it with the resolved prefix).
* `fullEncodePayload`, `fullEncode`, `fullDecode`, and `fullEncode_decode_correct`: functional
  correctness and payload-length part of Theorem 1.7 of Marcussen, Pyne, and Rubinfeld
  [MarcussenPyneRubinfeld2026], using a fixed-width little-endian split-index header
  (`fullEncodePayload` constructs a fresh list from `arithCode` and the suffix rather than calling
  `reverseEncode`). Compared with the paper's prose, the Lean model fixes rounded widths
  (`w = Nat.clog 2 t`, `headerWidth t = 2 * w`, `freedBits C t = C * Nat.log 2 t`), little-endian
  header fields (`Cslib.BitString.lowBits`), and the `0`-based header index `t' - 1`. Realizing
  these functional models within a concrete catalytic machine-space bound and true in-place
  mutation remains an open objective.

## References

* Marcussen, Pyne, and Rubinfeld [MarcussenPyneRubinfeld2026], *Graph Spectral Sparsification is in
  Catalytic Logspace*, arXiv:2608.21594v1, Theorem 1.7 and §5 (Algorithms 1–2 for the reverse
  loops; §5.2 Algorithms 3–4 for the first prefix crossing `(C + 3) log₂ t` and the
  header/code/raw-suffix/padding layout).
-/

public section

namespace Cslib.Catalytic

open Finset

/-! ### 1. In-Place Reverse Encoder and Decoder Models -/

/-- State of the in-place reverse encoder: primary tape of length `t`, buffer `buf` of length
at most `5`, total emitted bits `w`, and current resolving bit `σCur`. -/
@[ext]
structure ReverseEncodeState where
  /-- Current primary tape contents (length `t`). -/
  tape : List Bool
  /-- Leftmost `≤ 5` bits of the code block. -/
  buf : List Bool
  /-- Total number of emitted code bits so far. -/
  emitted : ℕ
  /-- Resolving bit of `U_{\le i}`. -/
  sigma : Bool

/-- Prepend a single bit `b` to the `(buf, on-tape)` code block of total length `w`
right-aligned in `tape`. -/
@[expose] def prependCodeBit (st : ReverseEncodeState) (b : Bool) : ReverseEncodeState :=
  let newBuf := b :: st.buf
  if newBuf.length ≤ 5 then
    { st with buf := newBuf, emitted := st.emitted + 1 }
  else
    let spill := newBuf.getLast (by simp [newBuf])
    let pos := st.tape.length - (st.emitted + 1 - 5)
    { tape := st.tape.set pos spill
      buf := newBuf.take 5
      emitted := st.emitted + 1
      sigma := st.sigma }

/-- Prepend a string `bits` right-to-left so `bits` becomes the new leftmost prefix of the code. -/
@[expose] def prependCodeBits (st : ReverseEncodeState) (bits : List Bool) : ReverseEncodeState :=
  bits.foldr (fun b acc => prependCodeBit acc b) st

/-- Flush the buffer `buf` onto `tape` immediately left of the on-tape code block and zero-pad
the leading `t - w` positions. -/
@[expose] def flushReverseEncode (st : ReverseEncodeState) : List Bool :=
  let t := st.tape.length
  let g := t - st.emitted
  List.replicate g false ++ st.buf ++ st.tape.drop (g + st.buf.length)

/-- Helper: representation of `(buf, on-tape)` code block for `ReverseEncode`. -/
@[expose] def ReverseEncodeInv (f : List Bool → ℝ) (x : List Bool) (i : ℕ)
    (st : ReverseEncodeState) : Prop :=
  st.tape.length = x.length ∧
  st.tape.take i = x.take i ∧
  st.emitted = (codeSuffix f x i).length ∧
  st.buf = (codeSuffix f x i).take 5 ∧
  st.tape.drop (x.length - (st.emitted - st.buf.length)) = (codeSuffix f x i).drop 5 ∧
  st.sigma = resolvingBit f x i

private theorem prependCodeBit_preserves {x : List Bool} {i : ℕ} {st : ReverseEncodeState}
    {code : List Bool} (b : Bool)
    (hlen : st.tape.length = x.length)
    (hpref : st.tape.take i = x.take i)
    (hem : st.emitted = code.length)
    (hbuf : st.buf = code.take 5)
    (hdrop : st.tape.drop (x.length - (st.emitted - st.buf.length)) = code.drop 5)
    (hfit : code.length + 1 ≤ x.length - i + 5) (hi : i ≤ x.length) :
    let st' := prependCodeBit st b
    st'.tape.length = x.length ∧
    st'.tape.take i = x.take i ∧
    st'.emitted = (b :: code).length ∧
    st'.buf = (b :: code).take 5 ∧
    st'.tape.drop (x.length - (st'.emitted - st'.buf.length)) = (b :: code).drop 5 := by
  dsimp only [prependCodeBit]
  by_cases h5 : (b :: st.buf).length ≤ 5
  · simp only [h5, ↓reduceIte]
    have hclen : code.length ≤ 4 := by
      simp only [List.length_cons, hbuf, List.length_take] at h5
      omega
    have hbufl : st.buf.length = code.length := by
      rw [hbuf, List.length_take]; omega
    refine ⟨hlen, hpref, by simp [hem], ?_, ?_⟩
    · rw [hbuf, List.take_succ_cons, List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]
    · have h1 : (b :: code).drop 5 = [] := List.drop_eq_nil_of_le (by simp; omega)
      have h2 : st.emitted + 1 - (b :: st.buf).length = 0 := by
        simp only [hem, List.length_cons, hbufl]; omega
      rw [h1, h2, Nat.sub_zero, ← hlen, List.drop_length]
  · simp only [h5, ↓reduceIte]
    have hclen : 5 ≤ code.length := by
      simp only [List.length_cons, hbuf, List.length_take] at h5
      omega
    have hbufl : st.buf.length = 5 := by
      rw [hbuf, List.length_take]; omega
    have hnewbufl : ((b :: st.buf).take 5).length = 5 := by
      simp [List.length_take, hbufl]
    set pos := st.tape.length - (st.emitted + 1 - 5)
    have hpos_ge : i ≤ pos := by
      simp only [pos, hlen, hem]; omega
    have hpos_lt : pos < st.tape.length := by
      simp only [pos, hlen, hem]; omega
    have hlast_eq : (b :: st.buf).getLast (by simp) = code[4]'(by omega) := by
      have hbl : st.buf = code.take 5 := hbuf
      have h1 : (b :: st.buf).getLast (by simp) =
          (b :: st.buf)[5]'(by simp [hbufl]) := by
        rw [List.getLast_eq_getElem]
        simp [hbufl]
      rw [h1]
      simp [hbl]
    refine ⟨by simp [hlen], ?_, by simp [hem], ?_, ?_⟩
    · rw [List.take_set_of_le hpos_ge, hpref]
    · rw [hbuf, List.take_succ_cons, List.take_succ_cons, List.take_take]
      simp
    · have hdrop_pos : x.length - (st.emitted + 1 - ((b :: st.buf).take 5).length) = pos := by
        rw [hnewbufl]; simp [pos, hlen]
      rw [hdrop_pos]
      have hsplit : (st.tape.set pos ((b :: st.buf).getLast (by simp))).drop pos =
          (b :: st.buf).getLast (by simp) :: st.tape.drop (pos + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hpos_lt]),
          List.getElem_set_self (by simp [hpos_lt])]
        congr 1
        rw [List.drop_set_of_lt (by omega)]
      rw [hsplit, hlast_eq]
      have hpos1 : pos + 1 = x.length - (st.emitted - st.buf.length) := by
        simp only [pos, hlen, hem, hbufl]; omega
      rw [hpos1, hdrop]
      simp only [List.drop_succ_cons]
      exact (List.drop_eq_getElem_cons (by omega)).symm

/-- One outer iteration of the in-place reverse encoder at index `i` (`1 ≤ i ≤ t`). -/
@[expose] noncomputable def reverseEncodeStep (f : List Bool → ℝ) (i : ℕ)
    (st : ReverseEncodeState) : ReverseEncodeState :=
  let pref := st.tape.take i
  let p_i := prefixCode f pref i
  let S_i := prefixDepth f pref i
  let p_prev := prefixCode f pref (i - 1)
  let S_prev := prefixDepth f pref (i - 1)
  let σ_prev :=
    if p_i ≠ p_prev then p_i.getD p_prev.length false
    else st.sigma
  let A_i_full := if S_i = 0 then p_i else p_i ++ [st.sigma] ++ List.replicate (S_i - 1) (!st.sigma)
  let A_prev_len := p_prev.length + S_prev
  let A_i := A_i_full.drop A_prev_len
  let st' := prependCodeBits st A_i
  { st' with sigma := σ_prev }

/-- Full execution of the in-place reverse encoder on an input string `x`. -/
@[expose] noncomputable def reverseEncode (f : List Bool → ℝ) (x : List Bool) : List Bool :=
  let F := finalEmit f x
  let st0 : ReverseEncodeState :=
    { tape := x, buf := F, emitted := 2, sigma := finalBit f x }
  let stFinal := (List.range x.length).foldr (fun k st => reverseEncodeStep f (k + 1) st) st0
  flushReverseEncode stFinal

private theorem prefixCode_zero {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    prefixCode f x 0 = [] := by
  apply maxDyadicPrefix_eq_of_spec (by simp [intervalLeft_nil])
    (by simp [intervalLeft_nil, hf.2.1]) (by simp [intervalLeft_nil, hf.2.1])
  · intro y hy
    simp only [Set.mem_Ico, List.take_zero, intervalLeft_nil, hf.2.1, zero_add] at hy
    simpa [dyadicInterval, dyadicLeft, dyadicLen] using hy
  · norm_num [intervalLeft_nil, dyadicMid, dyadicLeft]
  · norm_num [intervalLeft_nil, hf.2.1, dyadicMid, dyadicLeft]

private theorem prefixDepth_zero {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    prefixDepth f x 0 = 0 := by
  have hp0 : prefixCode f x 0 = [] := prefixCode_zero hf x
  have hspec := centerDepth_spec (a := intervalLeft f (x.take 0))
    (b := intervalLeft f (x.take 0) + f (x.take 0))
    (intervalLeft_nonneg hf _) (by simp [hf.2.1]) (by simp [intervalLeft_nil, hf.2.1])
  have hM : max (dyadicMid (prefixCode f x 0) - intervalLeft f (x.take 0))
      (intervalLeft f (x.take 0) + f (x.take 0) - dyadicMid (prefixCode f x 0)) = 1 / 2 := by
    simp [hp0, dyadicMid, dyadicLeft, intervalLeft_nil, hf.2.1]
    norm_num
  have hle : max (dyadicMid (prefixCode f x 0) - intervalLeft f (x.take 0))
      (intervalLeft f (x.take 0) + f (x.take 0) - dyadicMid (prefixCode f x 0)) ≤
      ((2 : ℝ)⁻¹) ^ ((prefixCode f x 0).length + prefixDepth f x 0 + 1) := hspec.2
  rw [hM, hp0, List.length_nil, zero_add] at hle
  by_contra hne
  have hge1 : 1 ≤ prefixDepth f x 0 := Nat.pos_of_ne_zero hne
  have hpow : ((2 : ℝ)⁻¹) ^ (prefixDepth f x 0 + 1) ≤ (1 / 4 : ℝ) := by
    calc ((2 : ℝ)⁻¹) ^ (prefixDepth f x 0 + 1) ≤ ((2 : ℝ)⁻¹) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  linarith

/-- `p_j` only reads the first `j` bits, so it is unchanged by truncating `x` to `i ≥ j` bits. -/
private theorem prefixCode_take (f : List Bool → ℝ) (x : List Bool) {i j : ℕ} (h : j ≤ i) :
    prefixCode f (x.take i) j = prefixCode f x j := by
  simp [prefixCode, List.take_take, Nat.min_eq_left h]

private theorem prefixDepth_take (f : List Bool → ℝ) (x : List Bool) {i j : ℕ} (h : j ≤ i) :
    prefixDepth f (x.take i) j = prefixDepth f x j := by
  simp [prefixDepth, List.take_take, Nat.min_eq_left h]

/-- Functional correctness of the in-place reverse encoder: if `x` has an FCR, `f(x) > 0`,
and `|A(x)| ≤ |x|`, then `ReverseEncode` produces `0^{|x| - |A(x)|} || A(x)` while keeping the
buffer length `≤ 5` and never overwriting unread prefix bits `x_{\le i-1}`. -/
theorem reverseEncode_correct {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) (hfcr : HasFCR f x)
    (hcomp : (arithCode f x).length ≤ x.length) :
    reverseEncode f x =
      List.replicate (x.length - (arithCode f x).length) false ++ arithCode f x := by
  have hinv_init : ReverseEncodeInv f x x.length
      { tape := x, buf := finalEmit f x, emitted := 2, sigma := finalBit f x } := by
    have hres : resolvingBit f x x.length = finalBit f x := resolvingBit_length f x
    have hfl : (finalEmit f x).length = 2 := finalEmit_length f x
    refine ⟨rfl, rfl, hfl.symm, ?_, ?_, hres.symm⟩
    · change finalEmit f x = (finalEmit f x).take 5
      exact (List.take_of_length_le (by omega)).symm
    · have hsub0 : 2 - (finalEmit f x).length = 0 := by omega
      rw [hsub0, Nat.sub_zero, List.drop_length]
      change [] = (finalEmit f x).drop 5
      exact (List.drop_eq_nil_of_le (by omega)).symm
  have hstep : ∀ i, 1 ≤ i → i ≤ x.length → ∀ st, ReverseEncodeInv f x i st →
      ReverseEncodeInv f x (i - 1) (reverseEncodeStep f i st) := by
    intro i hi1 hit st ⟨hlen, hpref, hem, hbuf, hdrop, hsig⟩
    have hσ_prev :
        (if prefixCode f x i ≠ prefixCode f x (i - 1) then
          (prefixCode f x i).getD (prefixCode f x (i - 1)).length false
        else st.sigma) = resolvingBit f x (i - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      split_ifs with hne
      · exact (resolvingBit_eq_getD_of_prefixCode_ne (by omega) hne).symm
      · rw [hsig, resolvingBit_eq_of_prefixCode_eq (not_not.mp hne)]
    have hA_i_eq :
        (if prefixDepth f x i = 0 then prefixCode f x i
          else prefixCode f x i ++ [st.sigma] ++
            List.replicate (prefixDepth f x i - 1) (!st.sigma)).drop
          ((prefixCode f x (i - 1)).length + prefixDepth f x (i - 1)) =
        blockEmit f x i := by
      rw [hsig]
      unfold blockEmit
      rw [resolvedPrefix_length]
      simp [resolvedPrefix]
    have hfold : ∀ (bits : List Bool) (code : List Bool) (st0 : ReverseEncodeState),
        st0.tape.length = x.length →
        st0.tape.take (i - 1) = x.take (i - 1) →
        st0.emitted = code.length →
        st0.buf = code.take 5 →
        st0.tape.drop (x.length - (st0.emitted - st0.buf.length)) = code.drop 5 →
        (bits ++ code).length ≤ x.length - (i - 1) + 5 →
        let st1 := prependCodeBits st0 bits
        st1.tape.length = x.length ∧
        st1.tape.take (i - 1) = x.take (i - 1) ∧
        st1.emitted = (bits ++ code).length ∧
        st1.buf = (bits ++ code).take 5 ∧
        st1.tape.drop (x.length - (st1.emitted - st1.buf.length)) = (bits ++ code).drop 5 := by
      intro bits
      induction bits with
      | nil =>
        intro code st0 h1 h2 h3 h4 h5 _
        exact ⟨h1, h2, h3, h4, h5⟩
      | cons b bs ih =>
        intro code st0 h1 h2 h3 h4 h5 hfit
        simp only [prependCodeBits, List.foldr_cons]
        have hfit_bs : (bs ++ code).length ≤ x.length - (i - 1) + 5 := by
          simp only [List.cons_append, List.length_cons] at hfit; omega
        obtain ⟨k1, k2, k3, k4, k5⟩ := ih code st0 h1 h2 h3 h4 h5 hfit_bs
        exact prependCodeBit_preserves b k1 k2 k3 k4 k5 (by simpa using hfit) (by omega)
    have hpref_prev : st.tape.take (i - 1) = x.take (i - 1) := by
      have := congrArg (List.take (i - 1)) hpref
      simpa [List.take_take, Nat.min_eq_left (Nat.sub_le i 1)] using this
    have hfit : (blockEmit f x i ++ codeSuffix f x i).length ≤ x.length - (i - 1) + 5 := by
      rw [blockEmit_append_codeSuffix hf hpos hi1 hit]
      exact (suffix_length_le_of_hasFCR hf hpos hfcr (by omega)).trans (by omega)
    have hres_fold := hfold (blockEmit f x i) (codeSuffix f x i) st hlen hpref_prev hem hbuf hdrop
      hfit
    rw [blockEmit_append_codeSuffix hf hpos hi1 hit] at hres_fold
    unfold reverseEncodeStep
    dsimp only
    rw [hpref, prefixCode_take _ _ le_rfl, prefixDepth_take _ _ le_rfl,
      prefixCode_take _ _ (Nat.sub_le i 1), prefixDepth_take _ _ (Nat.sub_le i 1), hσ_prev, hA_i_eq]
    exact ⟨hres_fold.1, hres_fold.2.1, hres_fold.2.2.1, hres_fold.2.2.2.1, hres_fold.2.2.2.2, rfl⟩
  -- The steps `a + 1, …, a + n` (run right to left) take the invariant from `a + n` down to `a`
  have hloop : ∀ n a, a + n = x.length →
      ReverseEncodeInv f x a ((List.range' a n).foldr (fun k st => reverseEncodeStep f (k + 1) st)
        { tape := x, buf := finalEmit f x, emitted := 2, sigma := finalBit f x }) := by
    intro n
    induction n with
    | zero => intro a ha; simpa [← ha] using hinv_init
    | succ n ih =>
      intro a ha
      simpa [List.range'_succ] using hstep (a + 1) (by omega) (by omega) _ (ih (a + 1) (by omega))
  obtain ⟨hlen, _, hem, hbuf, hdrop, _⟩ := List.range_eq_range' ▸ hloop x.length 0 (by omega)
  have hsuf0 : codeSuffix f x 0 = arithCode f x := by
    have hA0 : resolvedPrefix f x 0 = [] := by
      simp [resolvedPrefix, prefixCode_zero hf x, prefixDepth_zero hf x]
    simp [codeSuffix, hA0]
  rw [hsuf0] at hem hbuf hdrop
  unfold reverseEncode flushReverseEncode
  dsimp only
  rw [hlen, hem, hbuf]
  have hidx : x.length - (arithCode f x).length + ((arithCode f x).take 5).length =
      x.length - ((arithCode f x).length - ((arithCode f x).take 5).length) := by
    have : ((arithCode f x).take 5).length ≤ (arithCode f x).length := by
      simp [List.length_take]
    omega
  rw [hidx, ← hbuf, ← hem, hdrop, List.append_assoc, hbuf, List.take_append_drop]

/-- Next-bit decoder: given `x_{<i}`, the resolving bit `σ` of the pending block, and
the suffix `A_{i..t} || A_f`, the next bit `x_i` is uniquely recovered by checking which child
interval `I_{x_{<i} || b}` contains `D_{A(x)}`. -/
@[expose] noncomputable def decodeNextBit (f : List Bool → ℝ) (xPref : List Bool)
    (σ : Bool) (suffix : List Bool) : Bool :=
  let i := xPref.length
  let p := prefixCode f xPref i
  let S := prefixDepth f xPref i
  let A_pref := if S = 0 then p else p ++ [σ] ++ List.replicate (S - 1) (!σ)
  let fullCode := A_pref ++ suffix
  decide (intervalLeft f (xPref ++ [true]) ≤ dyadicLeft fullCode)

theorem decodeNextBit_correct {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi : i < x.length) :
    decodeNextBit f (x.take i) (resolvingBit f x i) (codeSuffix f x i) = x[i] := by
  have hfull := resolvedPrefix_append_codeSuffix hf hpos hi.le
  unfold resolvedPrefix at hfull
  unfold decodeNextBit
  dsimp only at hfull ⊢
  rw [List.length_take_of_le hi.le, prefixCode_take _ _ le_rfl, prefixDepth_take _ _ le_rfl, hfull]
  have hD_sub : dyadicInterval (arithCode f x) ⊆ semiInterval f (x.take (i + 1)) :=
    (finalBlock_spec hf hpos).1.trans (semiInterval_prefix_subset hf (List.take_prefix (i + 1) x))
  have htake_succ : x.take (i + 1) = x.take i ++ [x[i]] := List.take_succ_eq_append_getElem hi
  rw [htake_succ] at hD_sub
  have hmem : dyadicLeft (arithCode f x) ∈ semiInterval f (x.take i ++ [x[i]]) :=
    hD_sub ⟨le_rfl, by linarith [dyadicLen_pos (arithCode f x)]⟩
  cases hxi : x[i] with
  | false =>
    rw [hxi] at hmem
    simp only [semiInterval, Set.mem_Ico, intervalLeft_append_singleton,
      Bool.false_eq_true, ↓reduceIte, add_zero] at hmem
    rw [decide_eq_false_iff_not]
    simp only [intervalLeft_append_singleton, ↓reduceIte]
    linarith [hmem.2]
  | true =>
    rw [hxi] at hmem
    simp only [semiInterval, Set.mem_Ico, intervalLeft_append_singleton, ↓reduceIte] at hmem
    exact decide_eq_true (by simpa [intervalLeft_append_singleton] using hmem.1)

/-- State of the in-place reverse decoder: primary tape of length `t`, live code buffer
`buf` storing pairs `(codeIdx, bit)` with `codeIdx ≥ 1` (0-indexed: `j : ℕ` for bit `j` of
`A(x)`), and current resolving bit `sigma`. -/
@[ext]
structure ReverseDecodeState where
  /-- Current primary tape contents (length `t`). -/
  tape : List Bool
  /-- Buffered live code bits as `(codeIndex, bit)` pairs (at most 5 entries). -/
  buf : List (ℕ × Bool)
  /-- Current resolving bit (unused if `S(i) = 0`). -/
  sigma : Bool

/-- Read bit `j` of `A(x)` (0-indexed) from either `buf` or `tape[g + j]`. -/
@[expose] def readCodeBit (g : ℕ) (st : ReverseDecodeState) (j : ℕ) : Bool :=
  match st.buf.find? (fun p => decide (p.1 = j)) with
  | some p => p.2
  | none => st.tape.getD (g + j) false

/-- Reconstruct the suffix `A(x).drop start` of length `codeLen - start` from `(tape, buf)`. -/
@[expose] def readCodeSuffix (g codeLen : ℕ) (st : ReverseDecodeState) (start : ℕ) : List Bool :=
  (List.range (codeLen - start)).map fun off => readCodeBit g st (start + off)

/-- One iteration of the in-place reverse decoder at 0-indexed position `i < t`. -/
@[expose] noncomputable def reverseDecodeStep (f : List Bool → ℝ) (g codeLen i : ℕ)
    (st : ReverseDecodeState) : ReverseDecodeState :=
  let xPrev := st.tape.take i
  let prevLen := (prefixCode f xPrev i).length + prefixDepth f xPrev i
  let suf := readCodeSuffix g codeLen st prevLen
  let xi := decodeNextBit f xPrev st.sigma suf
  -- Line 4: move any still-live code bit at tape position `i` into `buf` before writing `xi`
  let buf1 :=
    if g ≤ i ∧ i - g < codeLen ∧ prevLen ≤ i - g then
      st.buf ++ [(i - g, st.tape.getD i false)]
    else st.buf
  let tape1 := st.tape.set i xi
  let xCur := tape1.take (i + 1)
  let p_i := prefixCode f xCur (i + 1)
  let S_i := prefixDepth f xCur (i + 1)
  let p_prev := prefixCode f xCur i
  let S_prev := prefixDepth f xCur i
  let stMid : ReverseDecodeState := { tape := tape1, buf := buf1, sigma := st.sigma }
  -- Lines 6–10: update `sigma`
  let sigma1 :=
    if 1 ≤ S_i ∧ (p_i ≠ p_prev ∨ S_prev = 0) then
      readCodeBit g stMid p_i.length
    else if S_i = 0 then false
    else st.sigma
  -- Line 11: discard buffered bits with code index `< |A_{\le i+1}|`
  let curLen := p_i.length + S_i
  let buf2 := buf1.filter fun p => decide (curLen ≤ p.1)
  { tape := tape1, buf := buf2, sigma := sigma1 }

/-- Full execution of the in-place reverse decoder starting from `0^g || A(x)`. -/
@[expose] noncomputable def reverseDecode (f : List Bool → ℝ) (g codeLen : ℕ) (tape0 : List Bool) :
    List Bool :=
  let st0 : ReverseDecodeState := { tape := tape0, buf := [], sigma := false }
  let stFinal := (List.range tape0.length).foldl
    (fun st i => reverseDecodeStep f g codeLen i st) st0
  stFinal.tape

/-- Loop invariant for the in-place reverse decoder before iteration `i` (`0 ≤ i ≤ t`). -/
@[expose] def ReverseDecodeInv (f : List Bool → ℝ) (x : List Bool) (g i : ℕ)
    (st : ReverseDecodeState) : Prop :=
  let code := arithCode f x
  let prefLen := (resolvedPrefix f x i).length
  st.tape.length = x.length ∧
  st.tape.take i = x.take i ∧
  (∀ j, i ≤ g + j → (hj : j < code.length) → st.tape.getD (g + j) false = code[j]'hj) ∧
  (∀ j, prefLen ≤ j → (hj : j < code.length) → readCodeBit g st j = code[j]'hj) ∧
  (∀ p ∈ st.buf, prefLen ≤ p.1 ∧ g + p.1 < i ∧ p.1 < code.length ∧ p.2 = code.getD p.1 false) ∧
  (st.buf.map Prod.fst).Nodup ∧
  st.buf.length ≤ 4 ∧
  (1 ≤ prefixDepth f x i → st.sigma = resolvingBit f x i)

/-- `readCodeBit` returns the buffered bit for `j` when one is buffered and the tape bit
otherwise. -/
private theorem readCodeBit_eq_of {g j : ℕ} {st : ReverseDecodeState} {c : Bool}
    (hbuf : ∀ p ∈ st.buf, p.1 = j → p.2 = c)
    (htape : (∀ p ∈ st.buf, p.1 ≠ j) → st.tape.getD (g + j) false = c) :
    readCodeBit g st j = c := by
  unfold readCodeBit
  split
  next p hp => exact hbuf p (List.mem_of_find?_eq_some hp) (by simpa using List.find?_some hp)
  next hp => exact htape fun p hp' => by simpa using List.find?_eq_none.mp hp p hp'

private theorem readCodeBit_of_forall_ne {g j : ℕ} {st : ReverseDecodeState}
    (h : ∀ p ∈ st.buf, p.1 ≠ j) : readCodeBit g st j = st.tape.getD (g + j) false :=
  readCodeBit_eq_of (fun p hp hpj => absurd hpj (h p hp)) fun _ => rfl

/-- Functional correctness and constant buffer bound (`≤ 4`) for the in-place reverse decoder:
started on `0^g || A(x)` (where `g = |x| - |A(x)|`, `x` has an FCR, `f(x) > 0`, and
`|A(x)| ≤ |x|`), `ReverseDecode` restores `x` while keeping `|Buf| ≤ 4` at every iteration. -/
theorem reverseDecode_correct {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) (hfcr : HasFCR f x)
    (hcomp : (arithCode f x).length ≤ x.length) :
    let g := x.length - (arithCode f x).length
    reverseDecode f g (arithCode f x).length (List.replicate g false ++ arithCode f x) = x := by
  dsimp only
  set code := arithCode f x with hcode
  set g := x.length - code.length
  set tape0 := List.replicate g false ++ code
  have htape0_len : tape0.length = x.length := by
    simp only [tape0, List.length_append, List.length_replicate]; omega
  have htape0_get : ∀ j, (hj : j < code.length) → tape0.getD (g + j) false = code[j]'hj := by
    intro j hj
    simp [tape0, List.getD_eq_getElem?_getD, hj]
  have hinv0 : ReverseDecodeInv f x g 0 { tape := tape0, buf := [], sigma := false } :=
    ⟨htape0_len, by simp, fun j _ => htape0_get j,
      fun j _ hj => by simpa [readCodeBit] using htape0_get j hj, by simp, by simp, by simp,
      fun h => by simp [prefixDepth_zero hf x] at h⟩
  have hstep : ∀ i < x.length, ∀ st, ReverseDecodeInv f x g i st →
      ReverseDecodeInv f x g (i + 1) (reverseDecodeStep f g code.length i st) := by
    intro i hi st ⟨hlen, hpref, htape_live, hread, hbuf_mem, hbuf_nd, _hbuf_len, hsig⟩
    simp only [← hcode] at htape_live hread hbuf_mem
    set prefLen := (resolvedPrefix f x i).length
    set curLen := (resolvedPrefix f x (i + 1)).length
    have hpref_le_cur : prefLen ≤ curLen := (resolvedPrefix_prefix_succ hf hi hpos).length_le
    have hcur_le : curLen ≤ code.length :=
      (resolvedPrefix_prefix_arithCode hf hpos (by omega : i + 1 ≤ x.length)).length_le
    have hpos_i1 : 0 < f (x.take (i + 1)) :=
      lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix (i + 1) x))
    -- Decode `x[i]` from the stored suffix `A(x).drop |A_{≤ i}|`
    have hsuf_eq : readCodeSuffix g code.length st prefLen = codeSuffix f x i := by
      refine List.ext_getElem (by simp [readCodeSuffix, codeSuffix, code, prefLen])
        fun k hk _ => ?_
      simp only [readCodeSuffix, List.length_map, List.length_range] at hk
      simp only [readCodeSuffix, List.getElem_map, List.getElem_range, codeSuffix,
        List.getElem_drop]
      exact hread _ (by omega) (by omega)
    have hxi : decodeNextBit f (st.tape.take i) st.sigma
        (readCodeSuffix g code.length st prefLen) = x[i] := by
      rw [hsuf_eq, hpref, ← decodeNextBit_correct hf hpos hi]
      by_cases hS0 : prefixDepth f x i = 0
      · simp [decodeNextBit, List.length_take_of_le hi.le, prefixDepth_take, hS0]
      · rw [hsig (Nat.pos_of_ne_zero hS0)]
    -- Write `x[i]`, first moving a live code bit at tape position `i` into the buffer
    have htape1_take : (st.tape.set i x[i]).take (i + 1) = x.take (i + 1) := by
      rw [List.take_set, List.take_succ_eq_append_getElem (by omega), hpref,
        List.set_append_right _ _ (by simp), List.take_succ_eq_append_getElem hi]
      simp [hi.le]
    have htape1_getD : ∀ k ≠ i, (st.tape.set i x[i]).getD k false = st.tape.getD k false :=
      fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]
    set buf1 :=
      if g ≤ i ∧ i - g < code.length ∧ prefLen ≤ i - g then
        st.buf ++ [(i - g, st.tape.getD i false)]
      else st.buf
    have hbuf1_sub : ∀ p ∈ st.buf, p ∈ buf1 := fun p hp => by
      dsimp only [buf1]; split_ifs <;> simp [hp]
    have hbuf1_cases : ∀ p ∈ buf1, p ∈ st.buf ∨
        (g ≤ i ∧ i - g < code.length ∧ prefLen ≤ i - g) ∧ p = (i - g, st.tape.getD i false) := by
      intro p hp
      dsimp only [buf1] at hp
      split_ifs at hp with hc
      · simpa [hc] using hp
      · exact .inl hp
    have hbuf1_mem : ∀ p ∈ buf1,
        prefLen ≤ p.1 ∧ g + p.1 < i + 1 ∧ p.1 < code.length ∧ p.2 = code.getD p.1 false := by
      intro p hp
      rcases hbuf1_cases p hp with hp | ⟨hc, rfl⟩
      · have := hbuf_mem p hp
        exact ⟨this.1, by omega, this.2.2⟩
      · have hti := htape_live (i - g) (by omega) hc.2.1
        rw [Nat.add_sub_cancel' hc.1] at hti
        exact ⟨hc.2.2, by omega, hc.2.1, by rw [hti]; simp [hc.2.1]⟩
    have hbuf1_nd : (buf1.map Prod.fst).Nodup := by
      dsimp only [buf1]
      split_ifs
      · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, hbuf_nd,
          List.nodup_singleton, List.mem_singleton, List.mem_map, true_and]
        rintro _ ⟨p, hp, rfl⟩ _ rfl
        have := (hbuf_mem p hp).2.1
        omega
      · exact hbuf_nd
    set stMid : ReverseDecodeState :=
      { tape := st.tape.set i x[i], buf := buf1, sigma := st.sigma }
    have hreadMid : ∀ j, prefLen ≤ j → (hj : j < code.length) →
        readCodeBit g stMid j = code[j]'hj := by
      intro j hj1 hj2
      refine readCodeBit_eq_of (fun p hp hpj => by simp [(hbuf1_mem p hp).2.2.2, hpj, hj2])
        fun hnot => ?_
      have hgj : g + j ≠ i := fun hgj =>
        hnot (i - g, st.tape.getD i false)
          (by simp [stMid, buf1, show g ≤ i ∧ i - g < code.length ∧ prefLen ≤ i - g by omega])
          (by dsimp only; omega)
      exact (htape1_getD _ hgj).trans ((readCodeBit_of_forall_ne fun p hp =>
        hnot p (hbuf1_sub p hp)).symm.trans (hread j hj1 hj2))
    -- Update `sigma`: a fresh resolving bit is read from the code at index `|p_{i+1}|`
    have hsig_next : 1 ≤ prefixDepth f x (i + 1) →
        (if 1 ≤ prefixDepth f x (i + 1) ∧
            (prefixCode f x (i + 1) ≠ prefixCode f x i ∨ prefixDepth f x i = 0) then
          readCodeBit g stMid (prefixCode f x (i + 1)).length
        else if prefixDepth f x (i + 1) = 0 then false
        else st.sigma) = resolvingBit f x (i + 1) := by
      intro hS1
      by_cases hcond : prefixCode f x (i + 1) ≠ prefixCode f x i ∨ prefixDepth f x i = 0
      · rw [ite_eq_left ⟨hS1, hcond⟩]
        have hidx_ge : prefLen ≤ (prefixCode f x (i + 1)).length := by
          simp only [prefLen, resolvedPrefix_length]
          rcases prefix_extend_dichotomy hf hpos_i1 with heq | ⟨σ, ⟨_, hch⟩, _⟩
          · rcases hcond with hne | hS0
            · exact absurd heq hne
            · simp [heq, hS0]
          · have := hch.length_le
            simp only [List.length_append, List.length_singleton, List.length_replicate] at this
            omega
        have hidx_lt : (prefixCode f x (i + 1)).length < code.length := by
          have := hcur_le
          simp only [curLen, resolvedPrefix_length] at this
          omega
        rw [hreadMid _ hidx_ge hidx_lt]
        have hA : resolvedPrefix f x (i + 1) ++ codeSuffix f x (i + 1) = code :=
          resolvedPrefix_append_codeSuffix hf hpos (by omega)
        have := congrArg (·[(prefixCode f x (i + 1)).length]?) hA
        simp only [resolvedPrefix, show prefixDepth f x (i + 1) ≠ 0 by omega, ↓reduceIte,
          List.append_assoc, List.cons_append, List.nil_append, List.length_append,
          List.length_cons,
          List.length_replicate, lt_add_iff_pos_right, Order.lt_add_one_iff, zero_le, getElem?_pos,
          Std.le_refl, List.getElem_append_right, tsub_self, List.getElem_cons_zero] at this
        simpa [List.getElem?_eq_getElem hidx_lt] using this.symm
      · push Not at hcond
        rw [ite_eq_right (by tauto), ite_eq_right (by omega), hsig (by omega),
          resolvingBit_eq_of_prefixCode_eq hcond.1]
    -- Discard buffered bits below `|A_{≤ i+1}|`; at most `4` remain by the FCR
    set buf2 := buf1.filter fun p => decide (curLen ≤ p.1)
    have hbuf2_mem : ∀ p ∈ buf2,
        curLen ≤ p.1 ∧ g + p.1 < i + 1 ∧ p.1 < code.length ∧ p.2 = code.getD p.1 false := by
      intro p hp
      rw [List.mem_filter, decide_eq_true_eq] at hp
      exact ⟨hp.2, (hbuf1_mem p hp.1).2⟩
    have hbuf2_nd : (buf2.map Prod.fst).Nodup := hbuf1_nd.sublist (List.filter_sublist.map _)
    have hbuf2_len : buf2.length ≤ 4 := by
      have hsub := (hbuf2_nd.subperm (l₂ := List.range' curLen (i + 1 - g - curLen))
        fun j hj => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
          have := hbuf2_mem p hp
          rw [List.mem_range'_1]
          omega).length_le
      have hsuf := suffix_length_le_of_hasFCR hf hpos hfcr (show i + 1 ≤ x.length by omega)
      have hsuf_eq : (codeSuffix f x (i + 1)).length = code.length - curLen := List.length_drop
      simp only [List.length_map, List.length_range'] at hsub
      omega
    have hread2 : ∀ (σ' : Bool) (j : ℕ), curLen ≤ j → (hj : j < code.length) →
        readCodeBit g { tape := st.tape.set i x[i], buf := buf2, sigma := σ' } j = code[j]'hj := by
      intro σ' j hj1 hj2
      refine readCodeBit_eq_of (fun p hp hpj => by simp [(hbuf2_mem p hp).2.2.2, hpj, hj2])
        fun hnot => (Eq.trans ?_ (hreadMid j (hpref_le_cur.trans hj1) hj2))
      exact (readCodeBit_of_forall_ne (st := stMid) fun p hp hpj =>
        hnot p (List.mem_filter.mpr ⟨hp, by simpa [hpj] using hj1⟩) hpj).symm
    -- Assemble the step postcondition
    have hprevLen : (prefixCode f (st.tape.take i) i).length +
        prefixDepth f (st.tape.take i) i = prefLen := by
      rw [hpref, prefixCode_take _ _ le_rfl, prefixDepth_take _ _ le_rfl, ← resolvedPrefix_length]
    dsimp only [reverseDecodeStep]
    rw [hprevLen, hxi]
    simp only [htape1_take, prefixCode_take _ _ le_rfl, prefixDepth_take _ _ le_rfl,
      prefixCode_take _ _ (Nat.le_succ i), prefixDepth_take _ _ (Nat.le_succ i),
      ← resolvedPrefix_length]
    exact ⟨by simp [hlen], htape1_take,
      fun j hj1 hj2 => (htape1_getD _ (by omega)).trans (htape_live j (by omega) hj2),
      hread2 _, hbuf2_mem, hbuf2_nd, hbuf2_len, hsig_next⟩
  have hloop : ∀ m ≤ x.length,
      ReverseDecodeInv f x g m
        ((List.range m).foldl (fun st i => reverseDecodeStep f g code.length i st)
          { tape := tape0, buf := [], sigma := false }) := by
    intro m hm
    induction m with
    | zero => exact hinv0
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep m (by omega) _ (ih (by omega))
  obtain ⟨hlenF, htakeF, -⟩ := hloop x.length le_rfl
  unfold reverseDecode
  dsimp only
  rw [htape0_len]
  rwa [List.take_of_length_le hlenF.le, List.take_length] at htakeF

/-! ### 2. Functional Split-Index Header Encoder and Decoder -/

/-- Least prefix index `t' ≤ |x|` achieving `s(t') ≥ (C + 3) * log₂ |x|`. -/
@[expose] noncomputable def fcrSplitIndex (f : List Bool → ℝ) (C : ℕ) (x : List Bool) : ℕ :=
  (((List.range (x.length + 1)).filter fun i =>
    decide (((C + 3 : ℕ) : ℝ) * Real.logb 2 x.length ≤ savings f x i)).head?).getD x.length

/-- Header width `h = 2 * Nat.clog 2 t` storing `(t' - 1, ℓ)` in `Nat.clog 2 t` bits each. -/
@[expose] def headerWidth (t : ℕ) : ℕ := 2 * Nat.clog 2 t

/-- Number of freed trailing zero bits `C * Nat.log 2 t`. -/
@[expose] def freedBits (C t : ℕ) : ℕ := C * Nat.log 2 t

/-- Compressed payload of length `t - C * Nat.log 2 t`. -/
@[expose] noncomputable def fullEncodePayload (f : List Bool → ℝ) (C : ℕ) (x : List Bool) :
    List Bool :=
  let t := x.length
  let t' := fcrSplitIndex f C x
  let xPref := x.take t'
  let code := arithCode f xPref
  let l := code.length
  let w := Nat.clog 2 t
  let h := headerWidth t
  let pad := t' - l - h - freedBits C t
  Cslib.BitString.lowBits w (t' - 1) ++ Cslib.BitString.lowBits w l ++ code ++ x.drop t' ++
    List.replicate pad false

/-- Functional encoder appending `C * Nat.log 2 t` trailing zero bits to `fullEncodePayload`. -/
@[expose] noncomputable def fullEncode (f : List Bool → ℝ) (C : ℕ) (x : List Bool) : List Bool :=
  fullEncodePayload f C x ++ List.replicate (freedBits C x.length) false

/-- Functional decoder inverting `fullEncode`. -/
@[expose] noncomputable def fullDecode (f : List Bool → ℝ) (y : List Bool) : List Bool :=
  let t := y.length
  let w := Nat.clog 2 t
  let h := headerWidth t
  let t' := Cslib.BitString.lsbValue (y.take w) + 1
  let l := Cslib.BitString.lsbValue ((y.drop w).take w)
  let code := (y.drop h).take l
  let rawSuffix := (y.drop (h + l)).take (t - t')
  let g' := t' - l
  reverseDecode f g' l (List.replicate g' false ++ code) ++ rawSuffix

private theorem sixteen_le_of_six_mul_logb_lt {t : ℕ}
    (ht : 6 * Real.logb 2 t < (t : ℝ)) (ht2 : 2 ≤ t) : 16 ≤ t := by
  by_contra hlt
  push Not at hlt
  have hlog_ge : ∀ m : ℕ, 2 ≤ m → m ≤ 15 → (m : ℝ) ≤ 6 * Real.logb 2 m := by
    intro m hm2 hm15
    have hpow : (2 : ℝ) ^ (m : ℝ) ≤ (m : ℝ) ^ (6 : ℕ) := by
      rw [Real.rpow_natCast]
      have hnat : 2 ^ m ≤ m ^ 6 := by
        interval_cases m <;> norm_num
      exact_mod_cast hnat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hlog
    push_cast at hlog
    linarith
  linarith [hlog_ge t ht2 (by omega)]

/-- Functional correctness and prefix-FCR invertibility of full in-place arithmetic coding:
for `C ≥ 3`, semimeasure `f`, and `x ∈ {0,1}^t` (`t ≥ 2`) with
`-log₂ f(x) < t - 2C log₂ t`,
1. `t' = fcrSplitIndex f C x` satisfies `1 ≤ t' ≤ t` and `HasFCR f (x.take t')`;
2. `fullEncodePayload f C x` has length `t - C * Nat.log 2 t`;
3. `fullEncode f C x = fullEncodePayload f C x ++ 0^{C * Nat.log 2 t}` has length `t`;
4. `fullDecode f (fullEncode f C x) = x`. -/
theorem fullEncode_decode_correct {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {C : ℕ} (hC : 3 ≤ C) {x : List Bool} (ht2 : 2 ≤ x.length)
    (hpos : 0 < f x)
    (hcomp : -Real.logb 2 (f x) < (x.length : ℝ) - 2 * (C : ℝ) * Real.logb 2 x.length) :
    let t := x.length
    let t' := fcrSplitIndex f C x
    1 ≤ t' ∧ t' ≤ t ∧ HasFCR f (x.take t') ∧
    (fullEncodePayload f C x).length = t - freedBits C t ∧
    (fullEncode f C x).length = t ∧
    fullDecode f (fullEncode f C x) = x := by
  dsimp only
  set t := x.length
  have hf_le1 : f x ≤ 1 := (hf.1 x).2
  have hlog_nonpos : Real.logb 2 (f x) ≤ 0 :=
    Real.logb_nonpos (by norm_num) hpos.le hf_le1
  have h6log : 6 * Real.logb 2 t < (t : ℝ) := by
    have hC3 : (3 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hlt0 : 0 ≤ Real.logb 2 t :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ t))
    nlinarith
  have ht16 : 16 ≤ t := sixteen_le_of_six_mul_logb_lt h6log ht2
  have hlogt_ge4 : (4 : ℝ) ≤ Real.logb 2 t := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (t : ℝ) := by norm_num; exact_mod_cast ht16
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    norm_num at h2
    linarith
  -- Existence and properties of `t' = fcrSplitIndex f C x`
  have hsav_t : ((C + 3 : ℕ) : ℝ) * Real.logb 2 t ≤ savings f x t := by
    simp only [savings, infoLen]
    have htl : x.take t = x := List.take_length
    rw [htl]
    push_cast
    have hC3 : (3 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    nlinarith
  set filt := (List.range (t + 1)).filter fun i =>
    decide (((C + 3 : ℕ) : ℝ) * Real.logb 2 t ≤ savings f x i)
  have ht_mem : t ∈ filt := by
    simp only [filt, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hsav_t⟩
  obtain ⟨t', rest, hfilt_eq⟩ : ∃ t' rest, filt = t' :: rest := by
    cases h : filt with
    | nil => rw [h] at ht_mem; simp at ht_mem
    | cons a as => exact ⟨a, as, rfl⟩
  have ht'_eq : fcrSplitIndex f C x = t' := by
    unfold fcrSplitIndex
    change (filt.head?).getD t = t'
    rw [hfilt_eq]
    rfl
  have ht'_mem : t' ∈ filt := by rw [hfilt_eq]; simp
  have ht'_le : t' ≤ t := by
    simp only [filt, List.mem_filter, List.mem_range] at ht'_mem; omega
  have hsav_t' : ((C + 3 : ℕ) : ℝ) * Real.logb 2 t ≤ savings f x t' := by
    simp only [filt, List.mem_filter, decide_eq_true_eq] at ht'_mem
    exact ht'_mem.2
  have ht'_pos : 1 ≤ t' := by
    by_contra h0
    have hz : t' = 0 := by omega
    subst hz
    simp only [savings, infoLen, Nat.cast_zero, List.take_zero, hf.2.1, Real.logb_one, neg_zero,
      sub_zero] at hsav_t'
    have : (0 : ℝ) < ((C + 3 : ℕ) : ℝ) * Real.logb 2 t := by positivity
    linarith
  have hFCR : HasFCR f (x.take t') := by
    intro i hi
    have hi_le : i ≤ t' := by rwa [List.length_take_of_le ht'_le] at hi
    have hsav_eq : ∀ j ≤ t', savings f (x.take t') j = savings f x j := by
      intro j hj
      simp only [savings, infoLen, List.take_take, Nat.min_eq_left hj]
    rw [List.length_take_of_le ht'_le, hsav_eq i hi_le, hsav_eq t' le_rfl]
    by_cases hilt : i < t'
    · have hnot : i ∉ filt := by
        intro hmem
        have hsorted : filt.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
        rw [hfilt_eq, List.pairwise_cons] at hsorted
        rw [hfilt_eq, List.mem_cons] at hmem
        rcases hmem with rfl | hm'
        · omega
        · have := hsorted.1 i hm'; omega
      simp only [filt, List.mem_filter, List.mem_range, decide_eq_true_eq, not_and] at hnot
      have hlt' : savings f x i < ((C + 3 : ℕ) : ℝ) * Real.logb 2 t :=
        lt_of_not_ge (hnot (by omega))
      linarith
    · have : i = t' := by omega
      subst this; exact le_rfl
  -- Budget arithmetic: `t' - l ≥ h + freedBits C t`
  have hpos_t' : 0 < f (x.take t') :=
    lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix t' x))
  set code := arithCode f (x.take t')
  set l := code.length
  set w := Nat.clog 2 t
  set h := 2 * w
  have hw_pos : 1 ≤ w := by
    have h1 := Nat.clog_mono_right 2 ht16
    have h4 : Nat.clog 2 16 = 4 := by decide
    omega
  have hw_le : (w : ℝ) ≤ Real.logb 2 t + 1 := by
    have hpow : 2 ^ (w - 1) < t := by
      by_contra hge
      push Not at hge
      have hle : Nat.clog 2 t ≤ w - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
      omega
    have hpow_r : (2 : ℝ) ^ (w - 1 : ℕ) < (t : ℝ) := by exact_mod_cast hpow
    have hlg := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlg
    have hw1 : (w - 1 : ℕ) + 1 = w := Nat.sub_add_cancel hw_pos
    have hw_r : ((w - 1 : ℕ) : ℝ) + 1 = (w : ℝ) := by exact_mod_cast hw1
    linarith
  have hfreed_le : (freedBits C t : ℝ) ≤ (C : ℝ) * Real.logb 2 t := by
    simp only [freedBits, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C)
    have hpow : (2 : ℝ) ^ (Nat.log 2 t) ≤ (t : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlg
  have hl_le : (l : ℝ) ≤ infoLen f x t' + 2 := by
    have h1 := (finalBlock_spec hf hpos_t').2
    have h2 := (pendingLength_mem_Ioc hf (x.take t').length (by rwa [List.take_length])).2
    have htl : (x.take t').length = t' := List.length_take_of_le ht'_le
    have hinfo : infoLen f (x.take t') (x.take t').length = infoLen f x t' := by
      simp [infoLen, htl, List.take_take]
    rw [hinfo] at h2
    have hl_eq : (l : ℝ) = ((prefixCode f (x.take t') (x.take t').length).length +
        prefixDepth f (x.take t') (x.take t').length : ℝ) + 2 := by
      exact_mod_cast h1
    linarith
  have hbudget_r : (h : ℝ) + (freedBits C t : ℝ) ≤ (t' : ℝ) - (l : ℝ) := by
    have hsav_def : savings f x t' = (t' : ℝ) - infoLen f x t' := rfl
    have hh_r : (h : ℝ) = 2 * (w : ℝ) := by simp [h]
    push_cast at hsav_t'
    linarith
  have hl_le_t' : l ≤ t' := by
    have : (l : ℝ) ≤ (t' : ℝ) := by
      have : (0 : ℝ) ≤ (h : ℝ) + (freedBits C t : ℝ) := by positivity
      linarith
    exact_mod_cast this
  have hbudget : h + freedBits C t ≤ t' - l := by
    have : ((h + freedBits C t : ℕ) : ℝ) ≤ ((t' - l : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hl_le_t']
      exact hbudget_r
    exact_mod_cast this
  have hfreed_le_t : freedBits C t ≤ t := by omega
  have hh_eq : h = 2 * w := rfl
  -- Payload and encoded lengths
  have hpayload_len : (fullEncodePayload f C x).length = t - freedBits C t := by
    unfold fullEncodePayload
    dsimp only
    rw [ht'_eq]
    simp only [List.length_append, Cslib.BitString.length_lowBits, List.length_drop,
      List.length_replicate, headerWidth]
    change w + w + l + (t - t') + (t' - l - (2 * w) - freedBits C t) = t - freedBits C t
    omega
  have henc_len : (fullEncode f C x).length = t := by
    simp only [fullEncode, List.length_append, hpayload_len, List.length_replicate]
    change t - freedBits C t + freedBits C t = t
    omega
  -- Round-trip decoding
  have ht_le_pow : t ≤ 2 ^ w := Nat.le_pow_clog (by norm_num : 1 < 2) t
  have ht'_lt : t' - 1 < 2 ^ w := by omega
  have hl_lt : l < 2 ^ w := by omega
  have hdec : fullDecode f (fullEncode f C x) = x := by
    unfold fullDecode
    dsimp only
    rw [henc_len]
    set B1 := Cslib.BitString.lowBits w (t' - 1)
    set B2 := Cslib.BitString.lowBits w l
    set B4 := x.drop t'
    set pad := t' - l - h - freedBits C t
    set B5 := List.replicate pad false ++ List.replicate (freedBits C t) false
    have hy_eq : fullEncode f C x = B1 ++ B2 ++ code ++ B4 ++ B5 := by
      simp [fullEncode, fullEncodePayload, headerWidth, ht'_eq, B1, B2, code, l, w, h, B4, pad,
        B5, t, List.append_assoc]
    have hB1 : B1.length = w := Cslib.BitString.length_lowBits w (t' - 1)
    have hB2 : B2.length = w := Cslib.BitString.length_lowBits w l
    have hB4 : B4.length = t - t' := List.length_drop
    have htake1 : (fullEncode f C x).take w = B1 := by
      rw [hy_eq, List.append_assoc, List.append_assoc, List.append_assoc, ← hB1]
      exact List.take_left
    have htake2 : ((fullEncode f C x).drop w).take w = B2 := by
      rw [hy_eq, List.append_assoc, List.append_assoc, List.append_assoc,
        ← hB1, List.drop_left, hB1, ← hB2]
      exact List.take_left
    have ht'_rec : Cslib.BitString.lsbValue ((fullEncode f C x).take w) + 1 = t' := by
      rw [htake1, Cslib.BitString.lsbValue_lowBits ht'_lt]; omega
    have hl_rec : Cslib.BitString.lsbValue (((fullEncode f C x).drop w).take w) = l := by
      rw [htake2, Cslib.BitString.lsbValue_lowBits hl_lt]
    have hcode_rec : ((fullEncode f C x).drop (headerWidth t)).take l = code := by
      have h12 : (B1 ++ B2).length = headerWidth t := by simp [hB1, hB2, headerWidth, w]; omega
      rw [hy_eq, List.append_assoc (B1 ++ B2), List.append_assoc (B1 ++ B2),
        ← h12, List.drop_left, List.append_assoc code]
      exact List.take_left (l₁ := code)
    have hsuf_rec : ((fullEncode f C x).drop (headerWidth t + l)).take (t - t') = B4 := by
      have h123 : (B1 ++ B2 ++ code).length = headerWidth t + l := by
        simp [hB1, hB2, headerWidth, w, l]; omega
      rw [hy_eq, List.append_assoc (B1 ++ B2 ++ code),
        ← h123, List.drop_left, ← hB4]
      exact List.take_left
    rw [ht'_rec, hl_rec]
    change reverseDecode f (t' - l) l
      (List.replicate (t' - l) false ++ ((fullEncode f C x).drop (headerWidth t)).take l) ++
      ((fullEncode f C x).drop (headerWidth t + l)).take (t - t') = x
    rw [hcode_rec, hsuf_rec]
    have hrev := reverseDecode_correct hf hpos_t' hFCR
      (by simpa [List.length_take_of_le ht'_le] using hl_le_t')
    simp only [List.length_take_of_le ht'_le] at hrev
    rw [hrev]
    exact List.take_append_drop t' x
  exact ⟨by rwa [ht'_eq], by rwa [ht'_eq], by rwa [ht'_eq], hpayload_len, henc_len, hdec⟩

end Cslib.Catalytic
