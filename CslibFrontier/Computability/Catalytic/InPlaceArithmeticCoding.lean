/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.PrefixSemimeasureCoding
public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Functional Arithmetic Encoding and Decoding for Prefix Semimeasures

Functional models and loop-invariant correctness proofs for constant-buffer arithmetic coding
of binary strings with respect to a prefix semimeasure:

* `reverseEncode`, `reverseEncodeStep_preserves_inv`, and `reverseEncode_correct`: right-to-left
  functional arithmetic encoder whose loop invariant bounds the stored lookahead buffer to at most
  `5` bits on inputs satisfying a final compression record (`HasFCR`).
* `decodeNextBit`, `decodeNextBit_correct`, `readCodeSuffix_eq_codeSuffix`, `reverseDecode`,
  `reverseDecodeStep_preserves_inv`, and `reverseDecode_correct`: left-to-right functional decoder
  recovering the original string with a `≤ 4`-bit stored buffer bound at loop boundaries
  (`readCodeSuffix` builds a list of the remaining code and `decodeNextBit` concatenates it with
  the resolved prefix).
* `fcrSplitIndex`, `fcrSplitIndex_spec`, `fullEncodePayload`, `fullEncode`, `fullDecode`, and
  `fullEncode_decode_correct`: functional correctness and payload-length part of Theorem 1.7 of
  Marcussen, Pyne, and Rubinfeld [MarcussenPyneRubinfeld2026], using a fixed-width little-endian
  split-index header (`fullEncodePayload` constructs a fresh list from `arithCode` and the suffix
  rather than calling `reverseEncode`). Compared with the paper's prose, the Lean model fixes
  rounded widths (`w = Nat.clog 2 t`, `headerWidth t = 2 * w`, `freedBits C t = C * Nat.log 2 t`),
  little-endian header fields (`Cslib.BitString.lowBits`), and the `0`-based header index `t' - 1`.
  Realizing these functional models within a concrete catalytic machine-space bound and true
  in-place mutation remains an open objective.

## References

* Marcussen, Pyne, and Rubinfeld [MarcussenPyneRubinfeld2026], *Graph Spectral Sparsification is in
  Catalytic Logspace*, arXiv:2608.21594v1, Theorem 1.7 and §5 (Algorithms 1–2 for the reverse
  loops; §5.2 Algorithms 3–4 for the first prefix crossing `(C + 3) log₂ t` and the
  header/code/raw-suffix/padding layout).
-/

public section

namespace Cslib.Catalytic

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

/-- Tape/buffer representation of a right-aligned code block `code` preserving `x.take i`. -/
private abbrev CodeBlockInv (x : List Bool) (i : ℕ) (code : List Bool)
    (st : ReverseEncodeState) : Prop :=
  st.tape.length = x.length ∧
  st.tape.take i = x.take i ∧
  st.emitted = code.length ∧
  st.buf = code.take 5 ∧
  st.tape.drop (x.length - (st.emitted - st.buf.length)) = code.drop 5

private theorem prependCodeBit_preserves {x : List Bool} {i : ℕ} {st : ReverseEncodeState}
    {code : List Bool} (b : Bool) (hinv : CodeBlockInv x i code st)
    (hfit : code.length + 1 ≤ x.length - i + 5) (hi : i ≤ x.length) :
    CodeBlockInv x i (b :: code) (prependCodeBit st b) := by
  obtain ⟨hlen, hpref, hem, hbuf, hdrop⟩ := hinv
  have hbl : st.buf.length = min 5 code.length := by simp [hbuf]
  dsimp only [prependCodeBit]
  by_cases h5 : (b :: st.buf).length ≤ 5
  · simp only [h5, ↓reduceIte]
    simp only [List.length_cons, hbl] at h5
    refine ⟨hlen, hpref, by simp [hem], ?_, ?_⟩
    · rw [hbuf, List.take_succ_cons, List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]
    · rw [show x.length - (st.emitted + 1 - (b :: st.buf).length) = st.tape.length by
            simp only [List.length_cons, hlen, hem, hbl]; omega,
        List.drop_length, List.drop_eq_nil_of_le (by simp; omega)]
  · simp only [h5, ↓reduceIte]
    simp only [List.length_cons, hbl] at h5
    have hmin : min 5 code.length = 5 := by omega
    set pos := st.tape.length - (st.emitted + 1 - 5)
    have hpos_ge : i ≤ pos := by
      simp only [pos, hlen, hem]
      omega
    have hpos_lt : pos < st.tape.length := by
      simp only [pos, hlen, hem]
      omega
    have hlast : (b :: st.buf).getLast (by simp) = code[4]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp [hbuf, hmin]
    refine ⟨by simp [hlen], by rw [List.take_set_of_le hpos_ge, hpref], by simp [hem],
      by simp [hbuf, List.take_succ_cons, List.take_take], ?_⟩
    rw [show x.length - (st.emitted + 1 - ((b :: st.buf).take 5).length) = pos by
          simp [pos, hlen, hbl, hmin],
      List.drop_eq_getElem_cons (by simp [hpos_lt]),
      List.getElem_set_self (by simp [hpos_lt]),
      List.drop_set_of_lt (by omega), hlast,
      show pos + 1 = x.length - (st.emitted - st.buf.length) by
        simp only [pos, hlen, hem, hbl]; omega,
      hdrop, List.drop_succ_cons]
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
  let A_i_full := pendingBlock p_i S_i st.sigma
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

/-- Step-invariant preservation for `reverseEncodeStep`: given `ReverseEncodeInv f x (k + 1) st`,
one step produces a state satisfying `ReverseEncodeInv f x k` (in particular keeping
`st'.buf.length ≤ 5` and preserving the unread prefix `x.take k`). -/
theorem reverseEncodeStep_preserves_inv {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) (hfcr : HasFCR f x) {k : ℕ} (hk : k < x.length)
    {st : ReverseEncodeState} (hinv : ReverseEncodeInv f x (k + 1) st) :
    ReverseEncodeInv f x k (reverseEncodeStep f (k + 1) st) := by
  obtain ⟨hlen, hpref, hem, hbuf, hdrop, hsig⟩ := hinv
  have hfold : ∀ (bits code : List Bool) (st0 : ReverseEncodeState),
      CodeBlockInv x k code st0 → (bits ++ code).length ≤ x.length - k + 5 →
      CodeBlockInv x k (bits ++ code) (prependCodeBits st0 bits) := by
    intro bits
    induction bits with
    | nil =>
      intro _ _ h _
      exact h
    | cons b bs ih =>
      intro code st0 h hfit
      exact prependCodeBit_preserves b
        (ih code st0 h (by simp only [List.cons_append, List.length_cons] at hfit; omega))
        (by simpa using hfit) hk.le
  have hpref_prev : st.tape.take k = x.take k := by
    simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k)] using congrArg (List.take k) hpref
  have hblock := blockEmit_append_codeSuffix hf hpos (by omega : 1 ≤ k + 1) (by omega)
  have hfit : (blockEmit f x (k + 1) ++ codeSuffix f x (k + 1)).length ≤ x.length - k + 5 := by
    rw [hblock, Nat.add_sub_cancel]
    exact (suffix_length_le_of_hasFCR hf hpos hfcr hk.le).trans (by omega)
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    hfold (blockEmit f x (k + 1)) (codeSuffix f x (k + 1)) st
      ⟨hlen, hpref_prev, hem, hbuf, hdrop⟩ hfit
  rw [hblock, Nat.add_sub_cancel] at h3 h4 h5
  dsimp only [reverseEncodeStep]
  rw [hpref, Nat.add_sub_cancel, prefixCode_take _ _ le_rfl, prefixDepth_take _ _ le_rfl,
    prefixCode_take _ _ (Nat.le_succ k), prefixDepth_take _ _ (Nat.le_succ k),
    show (pendingBlock (prefixCode f x (k + 1)) (prefixDepth f x (k + 1)) st.sigma).drop
        ((prefixCode f x k).length + prefixDepth f x k) = blockEmit f x (k + 1) by
      rw [hsig, blockEmit, Nat.add_sub_cancel, resolvedPrefix_length, resolvedPrefix]]
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  split_ifs with hne
  · exact (resolvingBit_eq_getD_of_prefixCode_ne hk hne).symm
  · rw [hsig, resolvingBit_eq_of_prefixCode_eq (not_not.mp hne)]

/-- Functional correctness of the in-place reverse encoder: if `x` has an FCR, `f(x) > 0`,
and `|A(x)| ≤ |x|`, then `ReverseEncode` produces `0^{|x| - |A(x)|} || A(x)` while keeping the
buffer length `≤ 5` and never overwriting unread prefix bits `x_{\le i-1}` (step invariant in
`reverseEncodeStep_preserves_inv`). -/
theorem reverseEncode_correct {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) (hfcr : HasFCR f x)
    (hcomp : (arithCode f x).length ≤ x.length) :
    reverseEncode f x =
      List.replicate (x.length - (arithCode f x).length) false ++ arithCode f x := by
  have hinv_init : ReverseEncodeInv f x x.length
      { tape := x, buf := finalEmit f x, emitted := 2, sigma := finalBit f x } := by
    have hfl : (codeSuffix f x x.length).length = 2 := finalEmit_length f x
    refine ⟨rfl, rfl, hfl.symm, (List.take_of_length_le (by dsimp [finalEmit]; omega)).symm, ?_,
      (resolvingBit_length f x).symm⟩
    rw [show 2 - (finalEmit f x).length = 0 by dsimp [finalEmit]; omega, Nat.sub_zero,
      List.drop_length]
    exact (List.drop_eq_nil_of_le (by omega)).symm
  have hloop : ∀ n a, a + n = x.length →
      ReverseEncodeInv f x a ((List.range' a n).foldr (fun k st => reverseEncodeStep f (k + 1) st)
        { tape := x, buf := finalEmit f x, emitted := 2, sigma := finalBit f x }) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      simpa [← ha] using hinv_init
    | succ n ih =>
      intro a ha
      simpa [List.range'_succ] using
        reverseEncodeStep_preserves_inv hf hpos hfcr (by omega) (ih (a + 1) (by omega))
  obtain ⟨hlen, _, hem, hbuf, hdrop, _⟩ := List.range_eq_range' ▸ hloop x.length 0 (by omega)
  have hsuf0 : codeSuffix f x 0 = arithCode f x := by
    simp [codeSuffix, resolvedPrefix, pendingBlock, prefixCode_zero hf x, prefixDepth_zero hf x]
  rw [hsuf0] at hem hbuf hdrop
  dsimp only [reverseEncode, flushReverseEncode]
  have hidx : x.length - (arithCode f x).length + ((arithCode f x).take 5).length =
      x.length - ((arithCode f x).length - ((arithCode f x).take 5).length) := by
    have : ((arithCode f x).take 5).length ≤ (arithCode f x).length := by simp
    omega
  rw [hlen, hem, hbuf, hidx, ← hbuf, ← hem, hdrop, List.append_assoc, hbuf, List.take_append_drop]

/-- Next-bit decoder: given `x_{<i}`, the resolving bit `σ` of the pending block, and
the suffix `A_{i..t} || A_f`, the next bit `x_i` is uniquely recovered by checking which child
interval `I_{x_{<i} || b}` contains `D_{A(x)}`. -/
@[expose] noncomputable def decodeNextBit (f : List Bool → ℝ) (xPref : List Bool)
    (σ : Bool) (suffix : List Bool) : Bool :=
  let i := xPref.length
  let p := prefixCode f xPref i
  let S := prefixDepth f xPref i
  let A_pref := pendingBlock p S σ
  let fullCode := A_pref ++ suffix
  decide (intervalLeft f (xPref ++ [true]) ≤ dyadicLeft fullCode)

theorem decodeNextBit_correct {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi : i < x.length) :
    decodeNextBit f (x.take i) (resolvingBit f x i) (codeSuffix f x i) = x[i] := by
  have hfull : pendingBlock (prefixCode f x i) (prefixDepth f x i) (resolvingBit f x i) ++
      codeSuffix f x i = arithCode f x := resolvedPrefix_append_codeSuffix hf hpos hi.le
  simp only [decodeNextBit, List.length_take_of_le hi.le, prefixCode_take _ _ le_rfl,
    prefixDepth_take _ _ le_rfl, hfull]
  have hmem : dyadicLeft (arithCode f x) ∈ semiInterval f (x.take i ++ [x[i]]) := by
    rw [← List.take_succ_eq_append_getElem hi]
    exact (finalBlock_spec hf hpos).1.trans
      (semiInterval_prefix_subset hf (List.take_prefix (i + 1) x))
      ⟨le_rfl, by linarith [dyadicLen_pos (arithCode f x)]⟩
  cases hxi : x[i] <;>
    simp only [hxi, semiInterval, Set.mem_Ico, intervalLeft_append_singleton,
      Bool.false_eq_true, ↓reduceIte, add_zero] at hmem ⊢
  · exact decide_eq_false (by linarith [hmem.2])
  · exact decide_eq_true hmem.1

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

/-- Under `ReverseDecodeInv`, `readCodeSuffix` reconstructs `codeSuffix f x i` verbatim. -/
theorem readCodeSuffix_eq_codeSuffix {f : List Bool → ℝ} {x : List Bool} {g i : ℕ}
    {st : ReverseDecodeState} (hinv : ReverseDecodeInv f x g i st) :
    readCodeSuffix g (arithCode f x).length st (resolvedPrefix f x i).length =
      codeSuffix f x i := by
  have hread := hinv.2.2.2.1
  refine List.ext_getElem (by simp [readCodeSuffix, codeSuffix]) fun k hk _ => ?_
  simp only [readCodeSuffix, List.length_map, List.length_range] at hk
  simpa [readCodeSuffix, codeSuffix] using hread _ (by omega) (by omega)

private theorem reverseDecodeStep_buf_inv {code : List Bool} {g i prefLen curLen : ℕ}
    {st : ReverseDecodeState} (xi : Bool)
    (htape_live : ∀ j, i ≤ g + j → (hj : j < code.length) → st.tape.getD (g + j) false = code[j]'hj)
    (hread : ∀ j, prefLen ≤ j → (hj : j < code.length) → readCodeBit g st j = code[j]'hj)
    (hbuf_mem : ∀ p ∈ st.buf, prefLen ≤ p.1 ∧ g + p.1 < i ∧ p.1 < code.length ∧
      p.2 = code.getD p.1 false)
    (hbuf_nd : (st.buf.map Prod.fst).Nodup) :
    let buf1 := if g ≤ i ∧ i - g < code.length ∧ prefLen ≤ i - g then
        st.buf ++ [(i - g, st.tape.getD i false)] else st.buf
    let stMid : ReverseDecodeState := { tape := st.tape.set i xi, buf := buf1, sigma := st.sigma }
    let buf2 := buf1.filter fun p => decide (curLen ≤ p.1)
    (∀ j, prefLen ≤ j → (hj : j < code.length) → readCodeBit g stMid j = code[j]'hj) ∧
    (∀ p ∈ buf2, curLen ≤ p.1 ∧ g + p.1 < i + 1 ∧ p.1 < code.length ∧ p.2 = code.getD p.1 false) ∧
    (buf2.map Prod.fst).Nodup := by
  dsimp only
  have hgetD : ∀ k ≠ i, (st.tape.set i xi).getD k false = st.tape.getD k false :=
    fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]
  refine ⟨fun j hj1 hj2 => ?_, fun p hp => ?_, ?_⟩
  · rw [← hread j hj1 hj2]
    simp only [readCodeBit]
    cases hfind : st.buf.find? (fun p => decide (p.1 = j)) with
    | some p => split_ifs <;> simp [List.find?_append, hfind]
    | none =>
      split_ifs with hc
      · by_cases hgj : g + j = i
        · simp [List.find?_append, hfind, show i - g = j by omega, hgj]
        · rw [← hgetD _ hgj]
          simp [List.find?_append, hfind, show i - g ≠ j by omega]
      · rw [hfind]
        exact hgetD (g + j) (by omega)
  · obtain ⟨hp1, hcur⟩ := by simpa using hp
    by_cases hmem : p ∈ st.buf
    · exact ⟨hcur, by have := hbuf_mem p hmem; omega, (hbuf_mem p hmem).2.2⟩
    · split_ifs at hp1 with hc
      · obtain rfl : p = (i - g, st.tape.getD i false) := by simpa [hmem] using hp1
        have hti := htape_live (i - g) (by omega) hc.2.1
        exact ⟨hcur, by omega, hc.2.1, by simpa [Nat.add_sub_cancel' hc.1, hc.2.1] using hti⟩
      · exact absurd hp1 hmem
  · refine List.Nodup.sublist (List.filter_sublist.map _) ?_
    split_ifs
    · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, hbuf_nd,
        List.nodup_singleton, List.mem_singleton, List.mem_map, true_and]
      rintro _ ⟨p, hp, rfl⟩ _ rfl
      have := (hbuf_mem p hp).2.1
      omega
    · exact hbuf_nd

/-- Step-invariant preservation for `reverseDecodeStep`: advances `ReverseDecodeInv` from `i` to
`i + 1`, preserving the `≤ 4`-bit buffer invariant while writing `x[i]` onto the tape. -/
theorem reverseDecodeStep_preserves_inv {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) (hfcr : HasFCR f x) {i : ℕ} (hi : i < x.length)
    {st : ReverseDecodeState}
    (hinv : ReverseDecodeInv f x (x.length - (arithCode f x).length) i st) :
    ReverseDecodeInv f x (x.length - (arithCode f x).length) (i + 1)
      (reverseDecodeStep f (x.length - (arithCode f x).length) (arithCode f x).length i st) := by
  have hsuf_eq := readCodeSuffix_eq_codeSuffix hinv
  set code := arithCode f x with hcode
  set g := x.length - code.length
  obtain ⟨hlen, hpref, htape_live, hread, hbuf_mem, hbuf_nd, _, hsig⟩ := hinv
  simp only [← hcode] at htape_live hread hbuf_mem hsuf_eq
  set prefLen := (resolvedPrefix f x i).length
  set curLen := (resolvedPrefix f x (i + 1)).length
  have hpref_le_cur : prefLen ≤ curLen := (resolvedPrefix_prefix_succ hf hi hpos).length_le
  have hxi : decodeNextBit f (x.take i) st.sigma
      (readCodeSuffix g code.length st prefLen) = x[i] := by
    rw [hsuf_eq, ← decodeNextBit_correct hf hpos hi]
    by_cases hS0 : prefixDepth f x i = 0
    · simp [decodeNextBit, pendingBlock, List.length_take_of_le hi.le, prefixDepth_take, hS0]
    · rw [hsig (Nat.pos_of_ne_zero hS0)]
  have htape1_take : (st.tape.set i x[i]).take (i + 1) = x.take (i + 1) := by
    rw [List.take_set, List.take_succ_eq_append_getElem (by omega), hpref,
      List.set_append_right _ _ (by simp), List.take_succ_eq_append_getElem hi]
    simp [hi.le]
  dsimp only [reverseDecodeStep]
  rw [show (prefixCode f (st.tape.take i) i).length + prefixDepth f (st.tape.take i) i = prefLen by
    rw [hpref, prefixCode_take _ _ le_rfl, prefixDepth_take _ _ le_rfl, ← resolvedPrefix_length],
    hpref, hxi]
  simp only [htape1_take, prefixCode_take _ _ le_rfl, prefixDepth_take _ _ le_rfl,
    prefixCode_take _ _ (Nat.le_succ i), prefixDepth_take _ _ (Nat.le_succ i),
    ← resolvedPrefix_length]
  obtain ⟨hreadMid, hbuf2_mem, hbuf2_nd⟩ :=
    reverseDecodeStep_buf_inv x[i] htape_live hread hbuf_mem hbuf_nd
  refine ⟨by simp [hlen], htape1_take, fun j hj1 hj2 => ?_, ?_, hbuf2_mem, hbuf2_nd, ?_, ?_⟩
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : i ≠ g + j)] using
      htape_live j (by omega) hj2
  · intro j hj1 hj2
    rw [← hreadMid j (hpref_le_cur.trans hj1) hj2]
    simp only [readCodeBit, List.find?_filter]
    congr 2
    ext p
    by_cases h : p.1 = j <;> simp [h, hj1]
  · dsimp only
    have hsub := (hbuf2_nd.subperm (l₂ := List.range' curLen (i + 1 - g - curLen)) fun j hj => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
      have := hbuf2_mem p hp
      exact List.mem_range'_1.mpr (by omega)).length_le
    have hsuf := suffix_length_le_of_hasFCR hf hpos hfcr (show i + 1 ≤ x.length by omega)
    simp only [List.length_map, List.length_range', codeSuffix, List.length_drop,
      ← hcode] at hsub hsuf
    have hsuf' : code.length - curLen ≤ x.length - (i + 1) + 4 := hsuf
    omega
  · intro hS1
    dsimp only
    by_cases hcond : 1 ≤ prefixDepth f x (i + 1) ∧
        (prefixCode f x (i + 1) ≠ prefixCode f x i ∨ prefixDepth f x i = 0)
    · simp only [hcond]
      have hidx_ge : prefLen ≤ (prefixCode f x (i + 1)).length := by
        simp only [prefLen, resolvedPrefix_length]
        rcases prefix_extend_dichotomy hf
            (lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix (i + 1) x))) with
          heq | ⟨_, ⟨_, hch⟩, _⟩
        · simp [heq, hcond.2.resolve_left (not_not.mpr heq)]
        · have := hch.length_le
          simp only [List.length_append, List.length_singleton, List.length_replicate] at this
          omega
      have hcur_le : (prefixCode f x (i + 1)).length + prefixDepth f x (i + 1) ≤ code.length :=
        resolvedPrefix_length f x (i + 1) ▸
          (resolvedPrefix_prefix_arithCode hf hpos (by omega : i + 1 ≤ x.length)).length_le
      rw [hreadMid _ hidx_ge (by omega),
        List.getElem_of_eq (resolvedPrefix_append_codeSuffix hf hpos (i := i + 1) (by omega)).symm]
      simp [resolvedPrefix, pendingBlock, show prefixDepth f x (i + 1) ≠ 0 by omega,
        List.append_assoc]
    · simp only [hcond, show prefixDepth f x (i + 1) ≠ 0 by omega, ↓reduceIte]
      have ⟨heq, hS0⟩ := not_or.mp fun h => hcond ⟨hS1, h⟩
      rw [hsig (Nat.pos_of_ne_zero hS0), resolvingBit_eq_of_prefixCode_eq (not_not.mp heq)]

/-- Functional correctness and constant buffer bound (`≤ 4`) for the in-place reverse decoder:
started on `0^g || A(x)` (where `g = |x| - |A(x)|`, `x` has an FCR, `f(x) > 0`, and
`|A(x)| ≤ |x|`), `ReverseDecode` restores `x` while keeping `|Buf| ≤ 4` at every iteration
(step invariant in `reverseDecodeStep_preserves_inv`). -/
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
    simp [tape0, g]
    omega
  have htape0_get : ∀ j (hj : j < code.length), tape0.getD (g + j) false = code[j]'hj :=
    fun j hj => by simp [tape0, List.getD_eq_getElem?_getD, hj]
  have hloop : ∀ m ≤ x.length,
      ReverseDecodeInv f x g m
        ((List.range m).foldl (fun st i => reverseDecodeStep f g code.length i st)
          { tape := tape0, buf := [], sigma := false }) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨htape0_len, by simp, fun j _ => htape0_get j,
        fun j _ hj => by simpa [readCodeBit] using htape0_get j hj, by simp, by simp, by simp,
        fun h => by simp [prefixDepth_zero hf x] at h⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact reverseDecodeStep_preserves_inv hf hpos hfcr (by omega) (ih (by omega))
  obtain ⟨hlenF, htakeF, -⟩ := hloop x.length le_rfl
  dsimp only [reverseDecode]
  rw [htape0_len]
  rwa [List.take_of_length_le hlenF.le, List.take_length] at htakeF

/-! ### 2. Functional Split-Index Header Encoder and Decoder -/

/-- Least prefix index `t' ≤ |x|` achieving `s(t') ≥ (C + 3) * log₂ |x|`. -/
@[expose] noncomputable def fcrSplitIndex (f : List Bool → ℝ) (C : ℕ) (x : List Bool) : ℕ :=
  ((List.range (x.length + 1)).find? fun i =>
    decide (((C + 3 : ℕ) : ℝ) * Real.logb 2 x.length ≤ savings f x i)).getD x.length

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
  have hnat : 2 ^ t ≤ t ^ 6 :=
    (by decide : ∀ m : Fin 16, 2 ≤ m.val → 2 ^ m.val ≤ m.val ^ 6) ⟨t, by omega⟩ ht2
  have hlog : (t : ℝ) ≤ Real.logb 2 ((t : ℝ) ^ (6 : ℕ)) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2
      (by rw [Real.rpow_natCast]; exact_mod_cast hnat)
  rw [Real.logb_pow] at hlog
  cast_linarith

private theorem logb_ge_four_of_comp {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {C : ℕ} (hC : 3 ≤ C) {x : List Bool} (ht2 : 2 ≤ x.length) (hpos : 0 < f x)
    (hcomp : -Real.logb 2 (f x) < (x.length : ℝ) - 2 * (C : ℝ) * Real.logb 2 x.length) :
    (4 : ℝ) ≤ Real.logb 2 x.length := by
  have hlog_nonpos : Real.logb 2 (f x) ≤ 0 := Real.logb_nonpos (by norm_num) hpos.le (hf.1 x).2
  have hlogt_nonneg : 0 ≤ Real.logb 2 x.length :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ x.length))
  have ht16 : 16 ≤ x.length := sixteen_le_of_six_mul_logb_lt (by cast_nlinarith) ht2
  exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2
    (by norm_num; exact_mod_cast ht16)

/-- Specification of `fcrSplitIndex`: under `C ≥ 3`, `|x| ≥ 2`, `f(x) > 0`, and
`-log₂ f(x) < |x| - 2C log₂ |x|`, `t' = fcrSplitIndex f C x` satisfies `1 ≤ t' ≤ |x|`,
`savings f x t' ≥ (C + 3) log₂ |x|`, and `HasFCR f (x.take t')`. -/
theorem fcrSplitIndex_spec {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {C : ℕ} (hC : 3 ≤ C) {x : List Bool} (ht2 : 2 ≤ x.length)
    (hpos : 0 < f x)
    (hcomp : -Real.logb 2 (f x) < (x.length : ℝ) - 2 * (C : ℝ) * Real.logb 2 x.length) :
    let t' := fcrSplitIndex f C x
    1 ≤ t' ∧ t' ≤ x.length ∧
      ((C + 3 : ℕ) : ℝ) * Real.logb 2 x.length ≤ savings f x t' ∧
      HasFCR f (x.take t') := by
  dsimp only
  set t := x.length
  have hlogt_ge4 : (4 : ℝ) ≤ Real.logb 2 t := logb_ge_four_of_comp hf hC ht2 hpos hcomp
  set p : ℕ → Bool := fun i => decide (((C + 3 : ℕ) : ℝ) * Real.logb 2 t ≤ savings f x i)
  obtain ⟨m, hm⟩ : ∃ m, (List.range (t + 1)).find? p = some m :=
    Option.isSome_iff_exists.mp <| List.find?_isSome.mpr ⟨t, List.mem_range.mpr (by omega), by
      simp only [p, decide_eq_true_eq, savings, infoLen, show x.take t = x from List.take_length]
      cast_nlinarith⟩
  set t' := fcrSplitIndex f C x
  have hfind : (List.range (t + 1)).find? p = some t' := by
    have ht'_eq : t' = m := by
      change ((List.range (t + 1)).find? p).getD t = m
      rw [hm]
      rfl
    rwa [ht'_eq]
  obtain ⟨hpt', k, hk, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hfind
  simp only [List.length_range, List.getElem_range] at hk hget hmin
  subst hget
  have hsav_t' : ((C + 3 : ℕ) : ℝ) * Real.logb 2 t ≤ savings f x t' := by simpa [p] using hpt'
  have ht'_le : t' ≤ t := Nat.lt_succ_iff.mp hk
  have ht'_pos : 1 ≤ t' := by
    by_contra h0
    simp only [show t' = 0 by omega, savings, infoLen, Nat.cast_zero, List.take_zero, hf.2.1,
      Real.logb_one, neg_zero, sub_zero] at hsav_t'
    have : (0 : ℝ) < ((C + 3 : ℕ) : ℝ) * Real.logb 2 t := by positivity
    linarith
  refine ⟨ht'_pos, ht'_le, hsav_t', fun i hi => ?_⟩
  rw [List.length_take_of_le ht'_le] at hi ⊢
  simp only [savings, infoLen, List.take_take, Nat.min_eq_left hi, Nat.min_self]
  rcases hi.eq_or_lt with rfl | hilt
  · exact le_rfl
  · have hi_lt : savings f x i < ((C + 3 : ℕ) : ℝ) * Real.logb 2 t := by
      simpa [p] using hmin i hilt
    simp only [savings, infoLen] at hsav_t' hi_lt
    linarith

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
  obtain ⟨ht'_pos, ht'_le, hsav_t', hFCR⟩ := fcrSplitIndex_spec hf hC ht2 hpos hcomp
  set t := x.length
  set t' := fcrSplitIndex f C x
  have hlogt_ge4 : (4 : ℝ) ≤ Real.logb 2 t := logb_ge_four_of_comp hf hC ht2 hpos hcomp
  have hpos_t' : 0 < f (x.take t') :=
    lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix t' x))
  set code := arithCode f (x.take t') with hcode
  set l := code.length with hl
  set w := Nat.clog 2 t with hw
  set h := 2 * w
  have hw_le : (w : ℝ) < Real.logb 2 t + 1 := by
    simpa [w, ← Real.natCeil_logb_natCast] using
      Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.logb 2 t)
  have hfreed_le : (freedBits C t : ℝ) ≤ (C : ℝ) * Real.logb 2 t := by
    simpa [freedBits] using mul_le_mul_of_nonneg_left (Real.natLog_le_logb t 2) (Nat.cast_nonneg C)
  have hl_le : (l : ℝ) ≤ infoLen f x t' + 2 := by
    have h1 : (l : ℝ) = ((prefixCode f (x.take t') (x.take t').length).length +
        prefixDepth f (x.take t') (x.take t').length : ℝ) + 2 := by
      exact_mod_cast (finalBlock_spec hf hpos_t').2
    have h2 := (pendingLength_mem_Ioc hf (x.take t').length (by rwa [List.take_length])).2
    simp only [infoLen, List.length_take_of_le ht'_le, List.take_take, Nat.min_self] at h1 h2 ⊢
    linarith
  have hbudget : h + freedBits C t + l ≤ t' := Nat.cast_le (α := ℝ).mp <| by
    simp only [savings] at hsav_t'
    dsimp only [h] at hsav_t' ⊢
    cast_linarith
  have hpayload_len : (fullEncodePayload f C x).length = t - freedBits C t := by
    simp only [fullEncodePayload, headerWidth, List.length_append, Cslib.BitString.length_lowBits,
      List.length_drop, List.length_replicate]
    change w + w + l + (t - t') + (t' - l - (2 * w) - freedBits C t) = t - freedBits C t
    omega
  have henc_len : (fullEncode f C x).length = t := by
    simp only [fullEncode, List.length_append, hpayload_len, List.length_replicate]
    change t - freedBits C t + freedBits C t = t
    omega
  have hdec : fullDecode f (fullEncode f C x) = x := by
    have hw_pos : 1 ≤ w := Nat.clog_pos (by decide) (by omega)
    have ht_pow : t ≤ 2 ^ w := Nat.le_pow_clog (by norm_num) t
    have hB1 := Cslib.BitString.length_lowBits w (t' - 1)
    have hB2 := Cslib.BitString.length_lowBits w l
    have hy : fullEncode f C x = Cslib.BitString.lowBits w (t' - 1) ++
        (Cslib.BitString.lowBits w l ++ (code ++ (x.drop t' ++
          (List.replicate (t' - l - h - freedBits C t) false ++
            List.replicate (freedBits C t) false)))) := by
      simp only [fullEncode, fullEncodePayload, headerWidth, code, l, w, h, t, t',
        List.append_assoc]
    have ht1 := (congrArg (List.take w) hy).trans (List.take_left' hB1)
    have hd1 := (congrArg (List.drop w) hy).trans (List.drop_left' hB1)
    have hd2 := (List.drop_drop (l := fullEncode f C x)).symm.trans
      ((congrArg (List.drop w) hd1).trans (List.drop_left' hB2))
    have hd3 := (List.drop_drop (l := fullEncode f C x)).symm.trans
      ((congrArg (List.drop l) hd2).trans (List.drop_left' (show code.length = l from rfl)))
    have hrev := reverseDecode_correct hf hpos_t' hFCR
      (by simp only [List.length_take_of_le ht'_le, ← hcode]; omega)
    simp only [fullDecode, headerWidth, two_mul, henc_len, ← hw, ht1, hd1, List.take_left' hB2,
      Cslib.BitString.lsbValue_lowBits (by omega : t' - 1 < 2 ^ w),
      Cslib.BitString.lsbValue_lowBits (by omega : l < 2 ^ w),
      show t' - 1 + 1 = t' by omega, hd2, hd3,
      List.take_left' (show code.length = l from rfl),
      List.take_left' (show (x.drop t').length = t - t' from List.length_drop)]
    simpa [List.length_take_of_le ht'_le, hcode, hl] using
      (congrArg (· ++ x.drop t') hrev).trans (List.take_append_drop t' x)
  exact ⟨ht'_pos, ht'_le, hFCR, hpayload_len, henc_len, hdec⟩

end Cslib.Catalytic
