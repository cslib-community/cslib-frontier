/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.WordCount

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.List.GetD

/-!
# Zeyong Li's GGM `Histree` succinct description and deterministic symmetric selector

This module formalizes the succinct `Histree` description (`Cslib.Complexity.HistreeDesc`), its
GGM evaluation (`Cslib.Complexity.ggmEval`, `Cslib.Complexity.evalDesc`), canonical post-order
construction (`Cslib.Complexity.canonicalHistreeDesc`), and deterministic symmetric selector
(`Cslib.Complexity.selectDesc`) from Zeyong Li [Li2024].

Given any length-doubling map `C : {0, 1}^N → {0, 1}^{2N}` and any target leaf table
`f : {0, 1}^d → {0, 1}^N`, `canonicalHistreeDesc C N d f` either compresses all `2 ^ d` leaves into
a single `N`-bit GGM root seed or stops at the post-order-first internal node `u` (`|u| < d`) whose
children's labels `vL ++ vR` lie outside `Range(C)`. Whenever a leaf resolver determines `f j` from
strictly earlier leaves `j' <_{lex} j`, `selectDesc` deterministically selects the honest
description `D*` against any adversarial challenger `D'`, in polynomial time.

## Main definitions

* `Cslib.Complexity.HistreeDesc`, `Cslib.Complexity.encHistreeDesc`: succinct description of
  `Histree(C, f)` and its structured encoding.
* `Cslib.Complexity.descBitLen`, `Cslib.Complexity.encodeDesc`, `Cslib.Complexity.decodeDesc`:
  fixed-width bit-string encoding and decoding of `HistreeDesc`.
* `Cslib.Complexity.ggmEval`, `Cslib.Complexity.postOrderLt`, `Cslib.Complexity.evalDesc`,
  `Cslib.Complexity.selectDesc`: GGM evaluation, post-order comparison, and symmetric selector.
* `Cslib.Complexity.canonicalHistreeDesc`: canonical post-order `Histree` description.

## Main results

* `Cslib.Complexity.binaryValue_lt_of_prefix_false_true`: lexicographic bit-difference comparison.
* `Cslib.Complexity.decodeDesc_encodeDesc_append`: round-trip decoding of fixed-width descriptions.
* `Cslib.Complexity.canonicalHistreeDesc_wellFormed`,
  `Cslib.Complexity.canonicalHistreeDesc_failed_not_in_range`,
  `Cslib.Complexity.canonicalHistreeDesc_inRange_eval`: canonical description invariants.
* `Cslib.Complexity.selectDesc_honest`: deterministic symmetric selection always picks `D*`.
* `Cslib.Complexity.computableInPolyTime_decodeDesc`,
  `Cslib.Complexity.computableInPolyTime_ggmEval`,
  `Cslib.Complexity.computableInPolyTime_evalDesc`,
  `Cslib.Complexity.computableInPolyTime_selectDesc`: polynomial-time certificates.

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### Lexicographic and binary-value helpers -/

/-- Concatenating two bit strings shifts the left value by `2 ^ v.length`. -/
theorem binaryValue_append (u v : List Bool) :
    BitString.binaryValue (u ++ v) =
      BitString.binaryValue u * 2 ^ v.length + BitString.binaryValue v := by
  induction v using List.reverseRecOn with
  | nil => simp [BitString.binaryValue]
  | append_singleton v b ih =>
    rw [← List.append_assoc, BitString.binaryValue_snoc, ih, BitString.binaryValue_snoc,
      List.length_append, List.length_singleton, pow_succ]
    ring

/-- Equal-length bit strings differing first at `i` (`u[i] = false`, `v[i] = true`) satisfy
`binaryValue u < binaryValue v`. -/
theorem binaryValue_lt_of_prefix_false_true {u v : List Bool} (hlen : u.length = v.length)
    {i : ℕ} (hi : i < u.length)
    (hpref : ∀ j < i, u.getD j false = v.getD j false)
    (hu : u.getD i false = false) (hv : v.getD i false = true) :
    BitString.binaryValue u < BitString.binaryValue v := by
  have hi' : i < v.length := hlen ▸ hi
  have htake : u.take i = v.take i := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hi.le, Nat.min_eq_left hi'.le])
    intro j hj₁ hj₂
    have hj : j < i := by simpa [Nat.min_eq_left hi.le] using hj₁
    have h := hpref j hj
    simpa only [List.getElem_take, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hj.trans hi), List.getElem?_eq_getElem (hj.trans hi'),
      Option.getD_some] using h
  have hu_eq : u = u.take i ++ false :: u.drop (i + 1) := by
    have hdrop : u.drop i = u[i] :: u.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : u[i] = false := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some] using hu
    conv_lhs => rw [← List.take_append_drop i u, hdrop, hget]
  have hv_eq : v = v.take i ++ true :: v.drop (i + 1) := by
    have hdrop : v.drop i = v[i] :: v.drop (i + 1) := List.drop_eq_getElem_cons hi'
    have hget : v[i] = true := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        Option.getD_some] using hv
    conv_lhs => rw [← List.take_append_drop i v, hdrop, hget]
  rw [hu_eq, hv_eq, htake]
  have hsu : (false :: u.drop (i + 1)) = [false] ++ u.drop (i + 1) := rfl
  have hsv : (true :: v.drop (i + 1)) = [true] ++ v.drop (i + 1) := rfl
  rw [hsu, hsv, ← List.append_assoc, ← List.append_assoc,
    binaryValue_append (v.take i ++ [false]), binaryValue_append (v.take i ++ [true]),
    BitString.binaryValue_snoc, BitString.binaryValue_snoc, Bool.toNat_false, Bool.toNat_true]
  have hdl : (u.drop (i + 1)).length = (v.drop (i + 1)).length := by
    simp only [List.length_drop, hlen]
  rw [hdl]
  have hlt := BitString.binaryValue_lt_two_pow (u.drop (i + 1))
  rw [hdl] at hlt
  have hpos : 0 < 2 ^ (v.drop (i + 1)).length := Nat.two_pow_pos _
  nlinarith

/-- On equal-length words, `BitString.wordLt` agrees with `<` on `BitString.binaryValue`. -/
theorem wordLt_iff_binaryValue_lt {u v : List Bool} (hlen : u.length = v.length) :
    BitString.wordLt u v = true ↔ BitString.binaryValue u < BitString.binaryValue v := by
  constructor
  · intro h
    simp only [BitString.wordLt, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨i, hi, hpref, hu, hv⟩ := h
    exact binaryValue_lt_of_prefix_false_true hlen hi hpref hu hv
  · intro hlt
    have hne : u ≠ v := fun heq => Nat.lt_irrefl _ (heq ▸ hlt)
    have hex : ∃ i, i < u.length ∧ u.getD i false ≠ v.getD i false := by
      by_contra hall
      push Not at hall
      apply hne
      apply List.ext_getElem hlen
      intro i hi₁ hi₂
      have h := hall i hi₁
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some] using h
    classical
    let i := Nat.find hex
    obtain ⟨hi, hdiff⟩ := Nat.find_spec hex
    have hpref : ∀ j < i, u.getD j false = v.getD j false := fun j hj => by
      have hnot := Nat.find_min hex hj
      push Not at hnot
      exact hnot (hj.trans hi)
    cases hu : u.getD i false <;> cases hv : v.getD i false
    · exact absurd (hu.trans hv.symm) hdiff
    · simp only [BitString.wordLt, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
      exact ⟨i, hi, hpref, hu, hv⟩
    · have hgt := binaryValue_lt_of_prefix_false_true hlen.symm (hlen ▸ hi)
        (fun j hj => (hpref j hj).symm) hv hu
      omega
    · exact absurd (hu.trans hv.symm) hdiff

/-! ### `HistreeDesc` and fixed-width bit-string encoding -/

/-- Succinct description of `Histree(C, f)` on a perfect binary tree of height `d` with `N`-bit
labels [Li2024]:
- when `isFailed = false`, full post-order traversal reached the root `[]` with `N`-bit label
  `rootSeed`;
- when `isFailed = true`, `uPath` (`|uPath| < d`) is the post-order-first node whose children's
  labels `vL ++ vR` lie outside `Range(C)`, and `leftSeeds` stores the `N`-bit labels of the
  proper left siblings `{uPath.take k ++ [false] | uPath[k] = true}` in order of increasing `k`. -/
structure HistreeDesc where
  /-- Whether the post-order traversal halted at an out-of-range node. -/
  isFailed : Bool
  /-- Root seed when `isFailed = false` (empty when `isFailed = true`). -/
  rootSeed : List Bool
  /-- Post-order-first failing internal node path when `isFailed = true`. -/
  uPath : List Bool
  /-- Labels of proper left siblings along `uPath`. -/
  leftSeeds : List (List Bool)
  /-- Label of left child `uPath ++ [false]`. -/
  vL : List Bool
  /-- Label of right child `uPath ++ [true]`. -/
  vR : List Bool
  deriving DecidableEq

/-- Framed structured encoding of `HistreeDesc`. -/
enc_structure encHistreeDesc : HistreeDesc where
  isFailed : encBool,
  rootSeed : encBits,
  uPath : encBits,
  leftSeeds : (encList encBits),
  vL : encBits,
  vR : encBits

namespace HistreeDesc

/-- Canonical constructor for an `.inRange` description with root seed `r`. -/
@[expose] def inRange (r : List Bool) : HistreeDesc := ⟨false, r, [], [], [], []⟩

/-- Canonical constructor for a `.failed` description at node `u`. -/
@[expose] def failed (u : List Bool) (ls : List (List Bool)) (vL vR : List Bool) : HistreeDesc :=
  ⟨true, [], u, ls, vL, vR⟩

/-- Well-formedness check for a `HistreeDesc` of label width `N` and tree height `d`. -/
@[expose] def wellFormed (N d : ℕ) (D : HistreeDesc) : Bool :=
  if !D.isFailed then
    decide (D.rootSeed.length = N) && D.uPath.isEmpty && D.leftSeeds.isEmpty &&
      D.vL.isEmpty && D.vR.isEmpty
  else
    D.rootSeed.isEmpty && decide (D.uPath.length < d) &&
      decide (D.leftSeeds.length = D.uPath.count true) &&
      D.leftSeeds.all (fun s => decide (s.length = N)) &&
      decide (D.vL.length = N) && decide (D.vR.length = N)

end HistreeDesc

/-- Fixed bit-string length for encoding a `HistreeDesc` of label width `N` and height `d`:
1 tag bit, `N` root-seed bits, `d` unary `uPath`-length bits, `d` path bits, `d * N` left-seed
bits, `N` left-child bits, and `N` right-child bits. -/
@[expose] def descBitLen (N d : ℕ) : ℕ :=
  1 + N + d + d + d * N + N + N

/-- Fixed-width bit-string encoding of a well-formed `HistreeDesc` for parameters `(N, d)`. -/
def encodeDesc (N d : ℕ) (D : HistreeDesc) : List Bool :=
  let tag := [D.isFailed]
  let rootBlk := D.rootSeed ++ List.replicate (N - D.rootSeed.length) false
  let uLenBlk := List.replicate D.uPath.length true ++ List.replicate (d - D.uPath.length) false
  let uPathBlk := D.uPath ++ List.replicate (d - D.uPath.length) false
  let lsFlat := D.leftSeeds.flatten
  let lsBlk := lsFlat ++ List.replicate (d * N - lsFlat.length) false
  let vLBlk := D.vL ++ List.replicate (N - D.vL.length) false
  let vRBlk := D.vR ++ List.replicate (N - D.vR.length) false
  tag ++ rootBlk ++ uLenBlk ++ uPathBlk ++ lsBlk ++ vLBlk ++ vRBlk

/-- Total decoder reading a `HistreeDesc` for parameters `(N, d)` from any bit string. -/
def decodeDesc (N d : ℕ) (w : List Bool) : HistreeDesc :=
  let isFailed := w.getD 0 false
  if !isFailed then
    HistreeDesc.inRange ((w.drop 1).take N)
  else
    let uLen := ((w.drop (1 + N)).take d).count true
    let uPath := ((w.drop (1 + N + d)).take d).take uLen
    let leftSeeds := BitString.listRows (uPath.count true) N (w.drop (1 + N + d + d))
    let vL := (w.drop (1 + N + d + d + d * N)).take N
    let vR := (w.drop (1 + N + d + d + d * N + N)).take N
    HistreeDesc.failed uPath leftSeeds vL vR

private theorem length_flatten_eq_of_all {N : ℕ} {ls : List (List Bool)}
    (h : ls.all (fun s => decide (s.length = N)) = true) :
    ls.flatten.length = ls.length * N := by
  induction ls with
  | nil => simp
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.flatten_cons, List.length_append, List.length_cons, h.1, ih h.2]
    ring

/-- Every well-formed `HistreeDesc` encodes to `descBitLen N d` bits. -/
theorem length_encodeDesc {N d : ℕ} {D : HistreeDesc} (hD : D.wellFormed N d = true) :
    (encodeDesc N d D).length = descBitLen N d := by
  unfold HistreeDesc.wellFormed at hD
  unfold encodeDesc descBitLen
  by_cases hf : D.isFailed = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff] at hD
    obtain ⟨⟨⟨⟨⟨hr, hu⟩, hls_len⟩, hls_all⟩, hvL⟩, hvR⟩ := hD
    have hflat : D.leftSeeds.flatten.length = D.leftSeeds.length * N :=
      length_flatten_eq_of_all hls_all
    have hcnt : D.uPath.count true ≤ D.uPath.length := List.count_le_length
    have hflat_le : D.leftSeeds.flatten.length ≤ d * N := by
      rw [hflat, hls_len]
      exact Nat.mul_le_mul_right N (hcnt.trans hu.le)
    simp only [hr, hvL, hvR, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Nat.sub_self, Nat.sub_zero]
    omega
  · have hff : D.isFailed = false := Bool.eq_false_iff.2 hf
    simp only [hff, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hD
    obtain ⟨⟨⟨⟨hr, hu⟩, hls⟩, hvL⟩, hvR⟩ := hD
    simp only [hu, hls, hvL, hvR, hr, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, List.flatten_nil, Nat.sub_self, Nat.sub_zero]
    omega

private theorem listRows_flatten_append {N : ℕ} {ls : List (List Bool)}
    (hall : ls.all (fun s => decide (s.length = N)) = true) (tail : List Bool) :
    BitString.listRows ls.length N (ls.flatten ++ tail) = ls := by
  have hflat : ls.flatten.length = ls.length * N := length_flatten_eq_of_all hall
  have hall_mem : ∀ s ∈ ls, s.length = N := fun s hs => by
    rw [List.all_eq_true] at hall
    exact of_decide_eq_true (hall s hs)
  apply List.ext_getElem (by simp)
  intro j hj₁ hj₂
  simp only [BitString.listRows, List.getElem_map, List.getElem_range]
  have hrow_eq : BitString.listRow N j (ls.flatten ++ tail) = BitString.listRow N j ls.flatten := by
    apply List.ext_getElem (by simp)
    intro i hi₁ _
    simp only [BitString.length_listRow] at hi₁
    rw [BitString.getElem_listRow hi₁, BitString.getElem_listRow hi₁]
    have hlt : j * N + i < ls.flatten.length := by
      rw [hflat]
      have h1 : (j + 1) * N ≤ ls.length * N := Nat.mul_le_mul_right N hj₂
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [List.getD_append _ _ _ _ hlt]
  rw [hrow_eq]
  exact (BitString.listRow_flatten hall_mem hj₂).trans (List.getD_eq_getElem _ _ hj₂)

/-- Round-trip decoding: `decodeDesc N d` recovers any well-formed `D` from
`encodeDesc N d D ++ extra`. -/
theorem decodeDesc_encodeDesc_append {N d : ℕ} {D : HistreeDesc}
    (hD : D.wellFormed N d = true) (extra : List Bool) :
    decodeDesc N d (encodeDesc N d D ++ extra) = D := by
  unfold HistreeDesc.wellFormed at hD
  cases D with
  | mk isFailed rootSeed uPath leftSeeds vL vR =>
    by_cases hf : isFailed = true
    · subst hf
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, List.isEmpty_iff] at hD
      obtain ⟨⟨⟨⟨⟨rfl, hu⟩, hls_len⟩, hls_all⟩, hvL⟩, hvR⟩ := hD
      have hflat : leftSeeds.flatten.length = leftSeeds.length * N :=
        length_flatten_eq_of_all hls_all
      have hcnt : uPath.count true ≤ uPath.length := List.count_le_length
      have hflat_le : leftSeeds.flatten.length ≤ d * N := by
        rw [hflat, hls_len]
        exact Nat.mul_le_mul_right N (hcnt.trans hu.le)
      unfold decodeDesc encodeDesc
      set b1 : List Bool := [] ++ List.replicate (N - ([] : List Bool).length) false
      set b2 : List Bool := List.replicate uPath.length true ++
        List.replicate (d - uPath.length) false
      set b3 : List Bool := uPath ++ List.replicate (d - uPath.length) false
      set b4 : List Bool := leftSeeds.flatten ++
        List.replicate (d * N - leftSeeds.flatten.length) false
      set b5 : List Bool := vL ++ List.replicate (N - vL.length) false
      set b6 : List Bool := vR ++ List.replicate (N - vR.length) false
      have hb1 : b1.length = N := by simp [b1]
      have hb2 : b2.length = d := by
        simp only [b2, List.length_append, List.length_replicate]
        omega
      have hb3 : b3.length = d := by
        simp only [b3, List.length_append, List.length_replicate]
        omega
      have hb4 : b4.length = d * N := by
        simp only [b4, List.length_append, List.length_replicate]
        omega
      have hb5 : b5.length = N := by simp [b5, hvL]
      have hb6 : b6.length = N := by simp [b6, hvR]
      have hdrop1 : (([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop (1 + N) =
          b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ extra := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [← List.drop_drop, List.drop_succ_cons, List.drop_zero, List.drop_left' hb1]
      have huLen : (((([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop (1 + N)).take
          d).count true = uPath.length := by
        rw [hdrop1, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
          List.take_left' hb2]
        simp [b2, List.count_replicate]
      have hdrop2 : (([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop (1 + N + d) =
          b3 ++ b4 ++ b5 ++ b6 ++ extra := by
        rw [← List.drop_drop, hdrop1]
        simp only [List.append_assoc]
        rw [List.drop_left' hb2]
      have huPath : ((((([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop
          (1 + N + d)).take d).take uPath.length) = uPath := by
        rw [hdrop2, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' hb3]
        simp [b3]
      have hdrop3 : (([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop (1 + N + d + d) =
          b4 ++ b5 ++ b6 ++ extra := by
        rw [← List.drop_drop, hdrop2]
        simp only [List.append_assoc]
        rw [List.drop_left' hb3]
      have hls : BitString.listRows (uPath.count true) N
          ((([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop (1 + N + d + d)) =
          leftSeeds := by
        rw [hdrop3, ← hls_len]
        simpa only [b4, List.append_assoc] using listRows_flatten_append hls_all
          (List.replicate (d * N - leftSeeds.flatten.length) false ++ (b5 ++ (b6 ++ extra)))
      have hdrop4 : (([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop
          (1 + N + d + d + d * N) = b5 ++ b6 ++ extra := by
        rw [← List.drop_drop, hdrop3]
        simp only [List.append_assoc]
        rw [List.drop_left' hb4]
      have hvL_eq : (((([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop
          (1 + N + d + d + d * N)).take N) = vL := by
        rw [hdrop4, List.append_assoc, List.take_left' hb5]
        simp [b5, hvL]
      have hdrop5 : (([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop
          (1 + N + d + d + d * N + N) = b6 ++ extra := by
        rw [← List.drop_drop, hdrop4, List.append_assoc, List.drop_left' hb5]
      have hvR_eq : (((([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).drop
          (1 + N + d + d + d * N + N)).take N) = vR := by
        rw [hdrop5, List.take_left' hb6]
        simp [b6, hvR]
      have hget0 : (([true] ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) ++ extra).getD 0 false = true := by
        simp [List.append_assoc]
      dsimp only
      rw [hget0, Bool.not_true, ite_eq_right_iff.2 (fun h => Bool.noConfusion h),
        huLen, huPath, hls, hvL_eq, hvR_eq]
      rfl
    · have hff : isFailed = false := Bool.eq_false_iff.2 hf
      subst hff
      simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.isEmpty_iff] at hD
      obtain ⟨⟨⟨⟨hr, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hD
      unfold decodeDesc encodeDesc
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
        Bool.not_false, ↓reduceIte, List.drop_succ_cons, List.drop_zero, hr, Nat.sub_self,
        List.replicate_zero, List.take_left' hr, HistreeDesc.inRange]

/-- `decodeDesc N d` reads at most the first `descBitLen N d` bits of its input word. -/
theorem decodeDesc_append_of_le {N d : ℕ} {u : List Bool}
    (hu : descBitLen N d ≤ u.length) (extra : List Bool) :
    decodeDesc N d (u ++ extra) = decodeDesc N d u := by
  unfold descBitLen at hu
  unfold decodeDesc
  have h0 : (u ++ extra).getD 0 false = u.getD 0 false := List.getD_append _ _ _ _ (by omega)
  have htake_drop (a b : ℕ) (hab : a + b ≤ u.length) :
      ((u ++ extra).drop a).take b = (u.drop a).take b := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  dsimp only
  rw [h0]
  split_ifs
  · rw [htake_drop 1 N (by omega)]
  · rw [htake_drop (1 + N) d (by omega),
      htake_drop (1 + N + d) d (by omega),
      htake_drop (1 + N + d + d + d * N) N (by omega),
      htake_drop (1 + N + d + d + d * N + N) N (by omega)]
    congr 1
    set uPath := ((u.drop (1 + N + d)).take d).take (((u.drop (1 + N)).take d).count true)
    have hcnt_le : uPath.count true ≤ d := by
      have h1 : uPath.count true ≤ uPath.length := List.count_le_length
      have h2 : uPath.length ≤ d := by simp only [uPath, List.length_take]; omega
      exact h1.trans h2
    apply List.ext_getElem (by simp)
    intro j hj₁ _
    simp only [BitString.listRows, List.length_map, List.length_range] at hj₁
    simp only [BitString.listRows, List.getElem_map, List.getElem_range]
    apply List.ext_getElem (by simp)
    intro i hi₁ _
    simp only [BitString.length_listRow] at hi₁
    rw [BitString.getElem_listRow hi₁, BitString.getElem_listRow hi₁]
    rw [List.drop_append_of_le_length (by omega)]
    have hlt : j * N + i < (u.drop (1 + N + d + d)).length := by
      simp only [List.length_drop]
      have hmul : (j + 1) * N ≤ d * N := Nat.mul_le_mul_right N (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    exact List.getD_append _ _ _ _ hlt

/-! ### Clamped map, GGM evaluation, post-order, and `evalDesc` -/

/-- Clamping an arbitrary map `C : List Bool → List Bool` to output exactly `2 * N` bits. -/
@[expose] def clampOut (C : List Bool → List Bool) (N : ℕ) (v : List Bool) : List Bool :=
  (C v ++ List.replicate (2 * N) false).take (2 * N)

@[simp] theorem length_clampOut (C : List Bool → List Bool) (N : ℕ) (v : List Bool) :
    (clampOut C N v).length = 2 * N := by
  simp only [clampOut, List.length_take, List.length_append, List.length_replicate]
  omega

theorem clampOut_eq {C : List Bool → List Bool} {N : ℕ} {v : List Bool}
    (h : (C v).length = 2 * N) : clampOut C N v = C v := by
  unfold clampOut
  exact List.take_left' h

/-- One GGM step from an `N`-bit seed `v` along child bit `b` (`false` = left half, `true` =
right half). -/
@[expose] def ggmStep (C : List Bool → List Bool) (N : ℕ) (v : List Bool) (b : Bool) : List Bool :=
  let y := clampOut C N v
  if b then y.drop N else y.take N

@[simp] theorem length_ggmStep (C : List Bool → List Bool) (N : ℕ) (v : List Bool) (b : Bool) :
    (ggmStep C N v b).length = N := by
  unfold ggmStep
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop,
    length_clampOut] <;> omega

/-- Evaluate the GGM tree rooted at `seed` along relative path `path`. -/
@[expose] def ggmEval (C : List Bool → List Bool) (N : ℕ) (seed path : List Bool) : List Bool :=
  path.foldl (ggmStep C N) seed

theorem ggmEval_nil (C : List Bool → List Bool) (N : ℕ) (seed : List Bool) :
    ggmEval C N seed [] = seed := rfl

theorem ggmEval_append (C : List Bool → List Bool) (N : ℕ) (seed p₁ p₂ : List Bool) :
    ggmEval C N seed (p₁ ++ p₂) = ggmEval C N (ggmEval C N seed p₁) p₂ :=
  List.foldl_append

theorem length_ggmEval {C : List Bool → List Bool} {N : ℕ} {seed : List Bool}
    (hs : seed.length = N) (path : List Bool) : (ggmEval C N seed path).length = N := by
  induction path generalizing seed with
  | nil => exact hs
  | cons b rest ih => exact ih (length_ggmStep C N seed b)

/-- Strict post-order comparison of binary-tree node paths [Li2024]:
descendants precede ancestors, and at the first differing bit `false` precedes `true`. -/
@[expose] def postOrderLt (p₁ p₂ : List Bool) : Bool :=
  let m := min p₁.length p₂.length
  ((List.range m).any fun i =>
    ((List.range i).all fun j => p₁.getD j false == p₂.getD j false) &&
      (!p₁.getD i false && p₂.getD i false)) ||
  (((List.range m).all fun j => p₁.getD j false == p₂.getD j false) &&
    decide (p₂.length < p₁.length))

/-- Structural recursion for `postOrderLt`. -/
private def postOrderLtRec : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs => if a = b then postOrderLtRec as bs else !a && b

private theorem postOrderLt_eq_rec (p₁ p₂ : List Bool) :
    postOrderLt p₁ p₂ = postOrderLtRec p₁ p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ <;> simp [postOrderLt, postOrderLtRec]
  | cons a as ih =>
    cases p₂ with
    | nil => simp [postOrderLt, postOrderLtRec]
    | cons b bs =>
      have hmin : min (a :: as).length (b :: bs).length = min as.length bs.length + 1 := by
        simp only [List.length_cons]; omega
      by_cases hab : a = b
      · subst hab
        rw [postOrderLtRec, ite_eq_left_iff.2 (fun h => absurd rfl h), ← ih bs]
        unfold postOrderLt
        rw [hmin]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          List.all_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, List.length_cons,
          Nat.add_lt_add_iff_right]
        constructor
        · rintro (⟨i, hi, hpref, ha, hb⟩ | ⟨hall, hlen⟩)
          · cases i with
            | zero =>
              simp only [List.getD_cons_zero] at ha hb
              rw [ha] at hb; exact Bool.noConfusion hb
            | succ i =>
              left
              refine ⟨i, by omega, fun j hj => ?_, ha, hb⟩
              simpa only [List.getD_cons_succ] using hpref (j + 1) (by omega)
          · right
            refine ⟨fun j hj => ?_, hlen⟩
            simpa only [List.getD_cons_succ] using hall (j + 1) (by omega)
        · rintro (⟨i, hi, hpref, ha, hb⟩ | ⟨hall, hlen⟩)
          · left
            refine ⟨i + 1, by omega, fun j hj => ?_, ha, hb⟩
            cases j with
            | zero => rfl
            | succ j => exact hpref j (by omega)
          · right
            refine ⟨fun j hj => ?_, hlen⟩
            cases j with
            | zero => rfl
            | succ j => exact hall j (by omega)
      · rw [postOrderLtRec, ite_eq_right_iff.2 (fun h => absurd h hab)]
        unfold postOrderLt
        rw [hmin]
        cases a <;> cases b
        · exact absurd rfl hab
        · apply Bool.eq_iff_iff.2
          simp only [Bool.not_false, Bool.and_true, iff_true, Bool.or_eq_true, List.any_eq_true,
            List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
          left
          exact ⟨0, by omega, fun j hj => by omega, rfl, rfl⟩
        · apply Bool.eq_iff_iff.2
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, iff_false, Bool.or_eq_true,
            List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
            Bool.not_eq_true', decide_eq_true_eq, not_or, not_exists, not_and]
          refine ⟨fun i _ hpref ha _ => ?_, fun hall _ => ?_⟩
          · cases i with
            | zero => simp at ha
            | succ i =>
              have h0 := hpref 0 (by omega)
              simp at h0
          · have h0 := hall 0 (by omega)
            simp at h0
        · exact absurd rfl hab

theorem postOrderLt_irrefl (p : List Bool) : postOrderLt p p = false := by
  rw [postOrderLt_eq_rec]
  induction p with
  | nil => rfl
  | cons a as ih => simp [postOrderLtRec, ih]

theorem postOrderLt_asymm {p₁ p₂ : List Bool} (h : postOrderLt p₁ p₂ = true) :
    postOrderLt p₂ p₁ = false := by
  rw [postOrderLt_eq_rec] at h ⊢
  induction p₁ generalizing p₂ with
  | nil => cases p₂ <;> simp [postOrderLtRec] at h
  | cons a as ih =>
    cases p₂ with
    | nil => rfl
    | cons b bs =>
      simp only [postOrderLtRec] at h ⊢
      split_ifs at h with hab
      · subst hab; rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]; exact ih h
      · rw [ite_eq_right_iff.2 (fun h => absurd h (Ne.symm hab))]
        cases a <;> cases b <;> simp_all

theorem postOrderLt_trans {p₁ p₂ p₃ : List Bool}
    (h₁₂ : postOrderLt p₁ p₂ = true) (h₂₃ : postOrderLt p₂ p₃ = true) :
    postOrderLt p₁ p₃ = true := by
  rw [postOrderLt_eq_rec] at h₁₂ h₂₃ ⊢
  induction p₁ generalizing p₂ p₃ with
  | nil => cases p₂ <;> simp [postOrderLtRec] at h₁₂
  | cons a as ih =>
    cases p₂ with
    | nil => cases p₃ <;> simp [postOrderLtRec] at h₂₃
    | cons b bs =>
      cases p₃ with
      | nil => rfl
      | cons c cs =>
        simp only [postOrderLtRec] at h₁₂ h₂₃ ⊢
        cases a <;> cases b <;> cases c <;>
          simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_and,
            Bool.and_false, Bool.false_eq_true] at h₁₂ h₂₃ ⊢
        all_goals first | exact ih h₁₂ h₂₃ | contradiction

theorem postOrderLt_trichotomy (p₁ p₂ : List Bool) :
    p₁ = p₂ ∨ postOrderLt p₁ p₂ = true ∨ postOrderLt p₂ p₁ = true := by
  rw [postOrderLt_eq_rec, postOrderLt_eq_rec]
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil =>
      left
      rfl
    | cons b bs =>
      right
      right
      rfl
  | cons a as ih =>
    cases p₂ with
    | nil =>
      right
      left
      rfl
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        rcases ih bs with rfl | h1 | h2
        · left
          rfl
        · right
          left
          simpa [postOrderLtRec] using h1
        · right
          right
          simpa [postOrderLtRec] using h2
      · cases a <;> cases b
        · exact absurd rfl hab
        · right
          left
          simp [postOrderLtRec]
        · right
          right
          simp [postOrderLtRec]
        · exact absurd rfl hab

/-- Stopping-point comparison: `.failed u₁` precedes `.failed u₂` iff `postOrderLt u₁ u₂`, and
every `.failed` precedes every `.inRange`. -/
@[expose] def descStopLt (D₁ D₂ : HistreeDesc) : Bool :=
  D₁.isFailed && (!D₂.isFailed || postOrderLt D₁.uPath D₂.uPath)

/-- State for scanning left-sibling roots of a failed `HistreeDesc`. -/
private structure EvalScanState where
  step : ℕ
  found : Option (List Bool)

private enc_structure encEvalScanState : EvalScanState where
  step : encUnary, found : (encOption encBits)

/-- One step of `evalLeftSiblings`: if `uPath[k] = true` and `uPath.take k ++ [false] <+: node`,
evaluate GGM from `leftSeeds[(uPath.take k).count true]`. -/
private def evalLeftStep (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) (st : EvalScanState) : EvalScanState :=
  let k := st.step
  if st.found.isSome then ⟨k + 1, st.found⟩
  else if D.uPath.getD k false && decide (D.uPath.take k ++ [false] = node.take (k + 1)) then
    ⟨k + 1, some (ggmEval C N (D.leftSeeds.getD ((D.uPath.take k).count true) [])
      (node.drop (k + 1)))⟩
  else
    ⟨k + 1, none⟩

/-- Succinct evaluator `Eval(C, D, node)` on a `HistreeDesc` [Li2024]. -/
def evalDesc (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) : Option (List Bool) :=
  if !D.isFailed then
    some (ggmEval C N D.rootSeed node)
  else
    let res := ((evalLeftStep C N D node)^[D.uPath.length] ⟨0, none⟩).found
    if res.isSome then res
    else if decide (D.uPath ++ [false] = node.take (D.uPath.length + 1)) then
      some (ggmEval C N D.vL (node.drop (D.uPath.length + 1)))
    else if decide (D.uPath ++ [true] = node.take (D.uPath.length + 1)) then
      some (ggmEval C N D.vR (node.drop (D.uPath.length + 1)))
    else
      none

/-- Exact step counter of `evalLeftStep`. -/
private theorem evalLeftStep_iterate_step (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) (m : ℕ) (st : EvalScanState) :
    ((evalLeftStep C N D node)^[m] st).step = st.step + m := by
  induction m generalizing st with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (evalLeftStep C N D node st).step = st.step + 1 := by
      unfold evalLeftStep
      dsimp only
      split_ifs <;> rfl
    rw [ih, h1]; omega

/-- Characterization of `evalLeftStep` loop: returns `some (ggmEval ...)` iff some `k < m`
matches `uPath[k] = true ∧ uPath.take k ++ [false] <+: node` (and such `k` is unique!). -/
private theorem evalLeftStep_iterate_spec (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) (m : ℕ) (hm : m ≤ D.uPath.length) :
    (((evalLeftStep C N D node)^[m] ⟨0, none⟩).found = none ∧
      ∀ k < m, ¬(D.uPath.getD k false = true ∧ D.uPath.take k ++ [false] = node.take (k + 1))) ∨
    (∃ k < m, D.uPath.getD k false = true ∧ D.uPath.take k ++ [false] = node.take (k + 1) ∧
      ((evalLeftStep C N D node)^[m] ⟨0, none⟩).found =
        some (ggmEval C N (D.leftSeeds.getD ((D.uPath.take k).count true) [])
          (node.drop (k + 1)))) := by
  induction m with
  | zero => left; exact ⟨rfl, fun _ hk => by omega⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨hnone, hno⟩ | ⟨k, hk, hget, htake, hsome⟩
    · rw [Function.iterate_succ_apply']
      have hst := evalLeftStep_iterate_step C N D node m ⟨0, none⟩
      set st := (evalLeftStep C N D node)^[m] ⟨0, none⟩
      have hst_eq : st = ⟨m, none⟩ := by
        cases hmk : st with
        | mk s f =>
          rw [hmk] at hst hnone
          simp only at hst hnone
          rw [hst, Nat.zero_add, hnone]
      rw [hst_eq]
      unfold evalLeftStep
      dsimp only
      by_cases hcond : D.uPath.getD m false = true ∧ D.uPath.take m ++ [false] = node.take (m + 1)
      · have htrue : (D.uPath.getD m false &&
            decide (D.uPath.take m ++ [false] = node.take (m + 1))) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq]; exact hcond
        right
        refine ⟨m, Nat.lt_succ_self m, hcond.1, hcond.2, ?_⟩
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, htrue]
      · have hfalse : (D.uPath.getD m false &&
            decide (D.uPath.take m ++ [false] = node.take (m + 1))) = false :=
          Bool.eq_false_iff.2 fun h => hcond (by rwa [Bool.and_eq_true, decide_eq_true_eq] at h)
        left
        refine ⟨?_, fun j hj => ?_⟩
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfalse]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
          · exact hno j hlt
          · exact hcond
    · rw [Function.iterate_succ_apply']
      set st := (evalLeftStep C N D node)^[m] ⟨0, none⟩
      have hfound : (evalLeftStep C N D node st).found = some
          (ggmEval C N (D.leftSeeds.getD ((D.uPath.take k).count true) [])
            (node.drop (k + 1))) := by
        unfold evalLeftStep
        dsimp only
        rw [hsome]
        rfl
      right
      exact ⟨k, Nat.lt_succ_of_lt hk, hget, htake, hfound⟩

/-- Helper: if `u.take k ++ [false] = node.take (k + 1)` with `k < u.length` and `u[k] = true`,
then `u` and `node` agree on `< k` and differ at `k` (`node[k] = false`, `u[k] = true`). -/
private theorem prefix_leftSibling_unique {u node : List Bool} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < u.length) (hk₂ : k₂ < u.length)
    (hg₁ : u.getD k₁ false = true) (hg₂ : u.getD k₂ false = true)
    (ht₁ : u.take k₁ ++ [false] = node.take (k₁ + 1))
    (ht₂ : u.take k₂ ++ [false] = node.take (k₂ + 1)) : k₁ = k₂ := by
  have get_eq (k : ℕ) (hk : k < u.length) (ht : u.take k ++ [false] = node.take (k + 1)) :
      k < node.length ∧ node.getD k false = false ∧
        ∀ j < k, node.getD j false = u.getD j false := by
    have hlen : (u.take k ++ [false]).length = (node.take (k + 1)).length := congrArg List.length ht
    simp only [List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left hk.le] at hlen
    have hkn : k < node.length := by omega
    have hgetk : node.getD k false = false := by
      have h := congrArg (fun l => l.getD k false) ht
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.min_eq_left hk.le])] at h
      simp only [List.length_take, Nat.min_eq_left hk.le, Nat.sub_self, List.getD_cons_zero] at h
      have hnt : (node.take (k + 1)).getD k false = node.getD k false := by
        simp [List.getD_eq_getElem?_getD, hkn]
      exact hnt.symm.trans h.symm
    refine ⟨hkn, hgetk, fun j hj => ?_⟩
    have h := congrArg (fun l => l.getD j false) ht
    have hjl : j < (u.take k).length := by simp [Nat.min_eq_left hk.le, hj]
    rw [List.getD_append _ _ _ _ hjl] at h
    have hut : (u.take k).getD j false = u.getD j false := by
      simp [List.getD_eq_getElem?_getD, hj, hj.trans hk]
    have hnt : (node.take (k + 1)).getD j false = node.getD j false := by
      simp [List.getD_eq_getElem?_getD, show j < k + 1 by omega, hj.trans hkn]
    exact hnt.symm.trans (h.symm.trans hut)
  obtain ⟨_, hnk₁, hpre₁⟩ := get_eq k₁ hk₁ ht₁
  obtain ⟨_, hnk₂, hpre₂⟩ := get_eq k₂ hk₂ ht₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := hpre₂ k₁ hlt
    rw [hnk₁, hg₁] at h; exact Bool.noConfusion h
  · have h := hpre₁ k₂ hgt
    rw [hnk₂, hg₂] at h; exact Bool.noConfusion h

/-- Prefix-extension property of `evalDesc`: if `evalDesc C N D q = some v`, then for every
suffix `π`, `evalDesc C N D (q ++ π) = some (ggmEval C N v π)`. -/
theorem evalDesc_append {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {q v : List Bool} (hq : evalDesc C N D q = some v) (π : List Bool) :
    evalDesc C N D (q ++ π) = some (ggmEval C N v π) := by
  unfold evalDesc at hq ⊢
  by_cases hf : (!D.isFailed) = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hq ⊢
    rw [← hq, ggmEval_append]
  · have hff : (!D.isFailed) = false := Bool.eq_false_iff.2 hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at hq ⊢
    have htake_ext (k : ℕ) (p : List Bool) (hp : p.length = k) (h : p = q.take k) :
        p = (q ++ π).take k := by
      have hlen : k ≤ q.length := by
        have := congrArg List.length h
        simp only [hp, List.length_take] at this; omega
      rw [List.take_append_of_le_length hlen, ← h]
    have hdrop_ext (k : ℕ) (p : List Bool) (hp : p.length = k) (h : p = q.take k) :
        (q ++ π).drop k = q.drop k ++ π := by
      have hlen : k ≤ q.length := by
        have := congrArg List.length h
        simp only [hp, List.length_take] at this; omega
      exact List.drop_append_of_le_length hlen
    rcases evalLeftStep_iterate_spec C N D q D.uPath.length le_rfl with
      ⟨hnone, hno⟩ | ⟨k, hk, hget, htake, hsome⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
      have hlen_u : (D.uPath ++ [false]).length = D.uPath.length + 1 := by simp
      have hlen_u' : (D.uPath ++ [true]).length = D.uPath.length + 1 := by simp
      have hsplit : (D.uPath ++ [false] = q.take (D.uPath.length + 1) ∧
          v = ggmEval C N D.vL (q.drop (D.uPath.length + 1))) ∨
        (D.uPath ++ [true] = q.take (D.uPath.length + 1) ∧
          v = ggmEval C N D.vR (q.drop (D.uPath.length + 1))) := by
        split_ifs at hq with h1 h2
        · left; exact ⟨of_decide_eq_true h1, (Option.some.inj hq).symm⟩
        · right; exact ⟨of_decide_eq_true h2, (Option.some.inj hq).symm⟩
      have hno' : ∀ k < D.uPath.length,
          ¬(D.uPath.getD k false = true ∧
            D.uPath.take k ++ [false] = (q ++ π).take (k + 1)) := by
        intro k hk ⟨hgk, htk⟩
        have hqlen : D.uPath.length + 1 ≤ q.length := by
          rcases hsplit with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
          · have := congrArg List.length heq; simp only [List.length_append, List.length_singleton,
              List.length_take] at this; omega
        rw [List.take_append_of_le_length (by omega)] at htk
        exact hno k hk ⟨hgk, htk⟩
      have hnone' : ((evalLeftStep C N D (q ++ π))^[D.uPath.length] ⟨0, none⟩).found = none := by
        rcases evalLeftStep_iterate_spec C N D (q ++ π) D.uPath.length le_rfl with
          ⟨hn, _⟩ | ⟨k, hk, hgk, htk, _⟩
        · exact hn
        · exact absurd ⟨hgk, htk⟩ (hno' k hk)
      simp only [hnone', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rcases hsplit with ⟨heq, rfl⟩ | ⟨heq, rfl⟩
      · have h1 := htake_ext (D.uPath.length + 1) _ hlen_u heq
        have h2 := hdrop_ext (D.uPath.length + 1) _ hlen_u heq
        simp only [decide_eq_true h1, ↓reduceIte, h2, ggmEval_append]
      · have h1 := htake_ext (D.uPath.length + 1) _ hlen_u' heq
        have h2 := hdrop_ext (D.uPath.length + 1) _ hlen_u' heq
        have hne : ¬(D.uPath ++ [false] = (q ++ π).take (D.uPath.length + 1)) := by
          intro hbad
          have hlast := congrArg (fun l => l.getD D.uPath.length false) (hbad.trans h1.symm)
          rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ le_rfl] at hlast
          simp at hlast
        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true h1, h2,
          ggmEval_append]
    · simp only [hsome, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hq
      have hlen_k : (D.uPath.take k ++ [false]).length = k + 1 := by
        simp [Nat.min_eq_left hk.le]
      have htk' := htake_ext (k + 1) _ hlen_k htake
      have hdk' := hdrop_ext (k + 1) _ hlen_k htake
      rcases evalLeftStep_iterate_spec C N D (q ++ π) D.uPath.length le_rfl with
        ⟨_, hno'⟩ | ⟨k', hk', hgk', htk'', hsome'⟩
      · exact absurd ⟨hget, htk'⟩ (hno' k hk)
      · obtain rfl : k' = k := prefix_leftSibling_unique hk' hk hgk' hget htk'' htk'
        simp only [hsome', Option.isSome_some, ↓reduceIte, hdk', ggmEval_append, hq]

/-- Prefix characterization of `postOrderLt node u = true`: either `node` branches left from
some `true` bit of `u`, or `node` properly extends `u` via `u ++ [false]` or `u ++ [true]`. -/
private theorem postOrderLt_iff_prefix_cases (node u : List Bool) :
    ((∃ k < u.length, u.getD k false = true ∧ u.take k ++ [false] = node.take (k + 1)) ∨
      (u ++ [false] = node.take (u.length + 1)) ∨
      (u ++ [true] = node.take (u.length + 1))) ↔
    postOrderLt node u = true := by
  unfold postOrderLt
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq]
  have hchild_of (b : Bool) (h : u ++ [b] = node.take (u.length + 1)) :
      (∀ j < min node.length u.length, node.getD j false = u.getD j false) ∧
      u.length < node.length := by
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_singleton, List.length_take] at hlen
    have hlt : u.length < node.length := by omega
    refine ⟨fun j hj => ?_, hlt⟩
    have hj' : j < u.length := by omega
    have hget := congrArg (fun l => l.getD j false) h
    rw [List.getD_append _ _ _ _ hj'] at hget
    have hnt : (node.take (u.length + 1)).getD j false = node.getD j false := by
      simp [List.getD_eq_getElem?_getD, show j < u.length + 1 by omega, hj'.trans hlt]
    exact hnt.symm.trans hget.symm
  have hpref_child (hall : ∀ j < min node.length u.length, node.getD j false = u.getD j false)
      (hlt : u.length < node.length) (b : Bool) (hb : node.getD u.length false = b) :
      u ++ [b] = node.take (u.length + 1) := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hlt])
    intro j hj₁ hj₂
    simp only [List.length_append, List.length_singleton] at hj₁
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj₁ with hlt' | rfl
    · rw [List.getElem_append_left hlt', List.getElem_take]
      have h := hall j (by omega)
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt'.trans hlt),
        List.getElem?_eq_getElem hlt', Option.getD_some] using h.symm
    · rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_take]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some] using hb.symm
  constructor
  · rintro (⟨k, hk, hgk, htk⟩ | hL | hR)
    · left
      have hlen := congrArg List.length htk
      simp only [List.length_append, List.length_take, List.length_singleton,
        Nat.min_eq_left hk.le] at hlen
      have hkn : k < node.length := by omega
      refine ⟨k, Nat.lt_min.2 ⟨hkn, hk⟩, fun j hj => ?_, ?_, hgk⟩
      · have h := congrArg (fun l => l.getD j false) htk
        have hjl : j < (u.take k).length := by simp [Nat.min_eq_left hk.le, hj]
        rw [List.getD_append _ _ _ _ hjl] at h
        have hut : (u.take k).getD j false = u.getD j false := by
          simp [List.getD_eq_getElem?_getD, hj, hj.trans hk]
        have hnt : (node.take (k + 1)).getD j false = node.getD j false := by
          simp [List.getD_eq_getElem?_getD, show j < k + 1 by omega, hj.trans hkn]
        exact hnt.symm.trans (h.symm.trans hut)
      · have h := congrArg (fun l => l.getD k false) htk
        rw [List.getD_append_right _ _ _ _ (by simp [Nat.min_eq_left hk.le])] at h
        simp only [List.length_take, Nat.min_eq_left hk.le, Nat.sub_self,
          List.getD_cons_zero] at h
        have hnt : (node.take (k + 1)).getD k false = node.getD k false := by
          simp [List.getD_eq_getElem?_getD, hkn]
        exact hnt.symm.trans h.symm
    · exact Or.inr (hchild_of false hL)
    · exact Or.inr (hchild_of true hR)
  · rintro (⟨k, hk, hpref, hnk, huk⟩ | ⟨hall, hlt⟩)
    · left
      have hkn : k < node.length := (Nat.lt_min.1 hk).1
      have hku : k < u.length := (Nat.lt_min.1 hk).2
      refine ⟨k, hku, huk, ?_⟩
      apply List.ext_getElem (by simp [Nat.min_eq_left hku.le, Nat.min_eq_left hkn])
      intro j hj₁ hj₂
      simp only [List.length_append, List.length_take, List.length_singleton,
        Nat.min_eq_left hku.le] at hj₁
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj₁ with hlt' | rfl
      · rw [List.getElem_append_left (by simp [Nat.min_eq_left hku.le, hlt']),
          List.getElem_take, List.getElem_take]
        have h := hpref j hlt'
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt'.trans hkn),
          List.getElem?_eq_getElem (hlt'.trans hku), Option.getD_some] using h.symm
      · rw [List.getElem_append_right (by simp [Nat.min_eq_left hku.le])]
        simp only [List.length_take, Nat.min_eq_left hku.le, Nat.sub_self,
          List.getElem_cons_zero, List.getElem_take]
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn,
          Option.getD_some] using hnk.symm
    · right
      cases hb : node.getD u.length false
      · exact Or.inl (hpref_child hall hlt false hb)
      · exact Or.inr (hpref_child hall hlt true hb)

/-- Exact domain of `evalDesc`: `evalDesc C N D node` is `some _` iff `D.isFailed = false ∨
postOrderLt node D.uPath = true`. -/
theorem isSome_evalDesc_iff {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (node : List Bool) :
    (evalDesc C N D node).isSome = true ↔
      (D.isFailed = false ∨ postOrderLt node D.uPath = true) := by
  unfold evalDesc
  by_cases hf : D.isFailed = true
  · rw [hf]
    simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_or]
    rw [← postOrderLt_iff_prefix_cases]
    rcases evalLeftStep_iterate_spec C N D node D.uPath.length le_rfl with
      ⟨hnone, hno⟩ | ⟨k, hk, hgk, htk, hsome⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hL hR
      · simp only [Option.isSome_some, true_iff]
        exact Or.inr (Or.inl (of_decide_eq_true hL))
      · simp only [Option.isSome_some, true_iff]
        exact Or.inr (Or.inr (of_decide_eq_true hR))
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
        exact ⟨fun k hk hgk htk => hno k hk ⟨hgk, htk⟩,
          fun h => hL (decide_eq_true h), fun h => hR (decide_eq_true h)⟩
    · simp only [hsome, Option.isSome_some, ↓reduceIte, true_iff]
      exact Or.inl ⟨k, hk, hgk, htk⟩
  · have hff : D.isFailed = false := Bool.eq_false_iff.2 hf
    simp [hff]

/-- Every value returned by `evalDesc` on a well-formed description has length `N`. -/
theorem length_of_evalDesc_eq_some {C : List Bool → List Bool} {N d : ℕ} {D : HistreeDesc}
    (hD : D.wellFormed N d = true) {node v : List Bool} (hv : evalDesc C N D node = some v) :
    v.length = N := by
  unfold HistreeDesc.wellFormed at hD
  unfold evalDesc at hv
  by_cases hf : D.isFailed = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff] at hD hv
    rcases evalLeftStep_iterate_spec C N D node D.uPath.length le_rfl with
      ⟨hnone, _⟩ | ⟨k, hk, hgk, _, hsome⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
      split_ifs at hv
      · rw [← Option.some.inj hv]; exact length_ggmEval hD.1.2 _
      · rw [← Option.some.inj hv]; exact length_ggmEval hD.2 _
    · simp only [hsome, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hv
      rw [← hv]
      have hcnt : (D.uPath.take k).count true < D.uPath.count true := by
        have hsplit : D.uPath = D.uPath.take k ++ D.uPath[k] :: D.uPath.drop (k + 1) := by
          rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
        have hget : D.uPath[k] = true := by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
            Option.getD_some] using hgk
        conv_rhs => rw [hsplit]
        rw [List.count_append, List.count_cons, hget]
        simp
      have hidx_lt : (D.uPath.take k).count true < D.leftSeeds.length := hD.1.1.1.2 ▸ hcnt
      have hmem : D.leftSeeds[(D.uPath.take k).count true]'hidx_lt ∈ D.leftSeeds :=
        List.getElem_mem hidx_lt
      have hlen_s : (D.leftSeeds.getD ((D.uPath.take k).count true) []).length = N := by
        rw [List.getD_eq_getElem _ _ hidx_lt]
        have hall := List.all_eq_true.1 hD.1.1.2
        exact of_decide_eq_true (hall _ hmem)
      exact length_ggmEval hlen_s _
  · have hff : D.isFailed = false := Bool.eq_false_iff.2 hf
    simp only [hff, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hD hv
    rw [← Option.some.inj hv]
    exact length_ggmEval hD.1.1.1.1 node

/-- On an in-range description (`D.isFailed = false`), `evalDesc` evaluates GGM directly from
`D.rootSeed`. -/
theorem evalDesc_of_isFailed_false {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = false) (node : List Bool) :
    evalDesc C N D node = some (ggmEval C N D.rootSeed node) := by
  simp [evalDesc, hf]

/-- On a failed description (`D.isFailed = true`), evaluating a proper left sibling
`D.uPath.take k ++ [false]` where `D.uPath[k] = true` returns the stored seed in `D.leftSeeds`. -/
theorem evalDesc_failed_leftSibling {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = true) {k : ℕ} (hk : k < D.uPath.length)
    (hgk : D.uPath.getD k false = true) :
    evalDesc C N D (D.uPath.take k ++ [false]) =
      some (D.leftSeeds.getD ((D.uPath.take k).count true) []) := by
  unfold evalDesc
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hlen_self : (D.uPath.take k ++ [false]).length = k + 1 := by
    simp only [List.length_append, List.length_take, List.length_singleton, Nat.min_eq_left hk.le]
  have htake_self : D.uPath.take k ++ [false] = (D.uPath.take k ++ [false]).take (k + 1) :=
    (List.take_of_length_le hlen_self.le).symm
  rcases evalLeftStep_iterate_spec C N D (D.uPath.take k ++ [false]) D.uPath.length le_rfl with
    ⟨_, hno⟩ | ⟨k', hk', hgk', htk', hsome'⟩
  · exact absurd ⟨hgk, htake_self⟩ (hno k hk)
  · have hkeq : k' = k := prefix_leftSibling_unique hk' hk hgk' hgk htk' htake_self
    subst hkeq
    simp only [hsome', Option.isSome_some, ↓reduceIte, Option.some.injEq]
    have hdrop : (D.uPath.take k' ++ [false]).drop (k' + 1) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hdrop, ggmEval_nil]

/-- On a failed description (`D.isFailed = true`), evaluating the left or right child of the
failing node `D.uPath` returns `D.vL` or `D.vR`. -/
theorem evalDesc_failed_child {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = true) (b : Bool) :
    evalDesc C N D (D.uPath ++ [b]) = some (if b then D.vR else D.vL) := by
  unfold evalDesc
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hno_left : ∀ k < D.uPath.length,
      ¬(D.uPath.getD k false = true ∧ D.uPath.take k ++ [false] =
        (D.uPath ++ [b]).take (k + 1)) := by
    intro k hk ⟨hgk, htk⟩
    have h := congrArg (fun l => l.getD k false) htk
    rw [List.getD_append_right _ _ _ _ (by simp [Nat.min_eq_left hk.le])] at h
    simp only [List.length_take, Nat.min_eq_left hk.le, Nat.sub_self, List.getD_cons_zero] at h
    have h2 : ((D.uPath ++ [b]).take (k + 1)).getD k false = D.uPath.getD k false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self k),
        List.getElem?_append_left hk]
    rw [h2, hgk] at h; exact Bool.noConfusion h
  rcases evalLeftStep_iterate_spec C N D (D.uPath ++ [b]) D.uPath.length le_rfl with
    ⟨hnone, _⟩ | ⟨k, hk, hgk, htk, _⟩
  · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have htk : (D.uPath ++ [b]).take (D.uPath.length + 1) = D.uPath ++ [b] :=
      List.take_of_length_le (by simp)
    have hdp : (D.uPath ++ [b]).drop (D.uPath.length + 1) = [] := by
      rw [List.drop_eq_nil_iff]; simp
    cases b <;> simp [htk, hdp, ggmEval_nil]
  · exact absurd ⟨hgk, htk⟩ (hno_left k hk)

/-- Any node where `evalDesc` returns `some _` either lies under the root of an in-range
description or extends a left-sibling root or child of `D.uPath` in a failed description. -/
theorem evalDesc_isSome_root_prefix {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {u : List Bool} (hs : (evalDesc C N D u).isSome = true) :
    (D.isFailed = false ∧ [] <+: u) ∨
    (D.isFailed = true ∧
      ((∃ k < D.uPath.length, D.uPath.getD k false = true ∧
          (D.uPath.take k ++ [false]) <+: u) ∨
       (D.uPath ++ [false]) <+: u ∨
       (D.uPath ++ [true]) <+: u)) := by
  by_cases hf : D.isFailed = true
  · right; refine ⟨hf, ?_⟩
    unfold evalDesc at hs
    simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    rcases evalLeftStep_iterate_spec C N D u D.uPath.length le_rfl with
      ⟨hnone, _⟩ | ⟨k, hk, hgk, htk, _⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs
      split_ifs at hs with hL hR
      · right; left
        exact ⟨u.drop (D.uPath.length + 1), by rw [of_decide_eq_true hL, List.take_append_drop]⟩
      · right; right
        exact ⟨u.drop (D.uPath.length + 1), by rw [of_decide_eq_true hR, List.take_append_drop]⟩
      · simp at hs
    · left; exact ⟨k, hk, hgk, ⟨u.drop (k + 1), by rw [htk, List.take_append_drop]⟩⟩
  · left; exact ⟨Bool.eq_false_iff.2 hf, List.nil_prefix⟩

private theorem length_getD_leftSeeds_le_encHistreeDesc (D : HistreeDesc) (i : ℕ) :
    (D.leftSeeds.getD i []).length ≤ (encHistreeDesc D).length := by
  have h1 : (D.leftSeeds.getD i []).length ≤ (encList encBits D.leftSeeds).length := by
    by_cases hidx : i < D.leftSeeds.length
    · rw [List.getD_eq_getElem _ _ hidx]
      exact SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
        D.leftSeeds _ (List.getElem_mem hidx)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]
      simp
  have h2 : (encList encBits D.leftSeeds).length ≤ (encHistreeDesc D).length := by
    simp only [encHistreeDesc_apply, length_encProd]
    omega
  exact h1.trans h2

/-- Unconditional output-length bound for `evalDesc`: any returned value has length at most
`N + (encHistreeDesc D).length` (even without `wellFormed`). -/
theorem length_of_evalDesc_eq_some_le {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {node v : List Bool} (hv : evalDesc C N D node = some v) :
    v.length ≤ N + (encHistreeDesc D).length := by
  have hggm_le (seed path : List Bool) : (ggmEval C N seed path).length ≤ N + seed.length := by
    cases path using List.reverseRecOn with
    | nil => simp [ggmEval_nil]
    | append_singleton p b =>
      rw [ggmEval_append]
      simp [ggmEval, length_ggmStep]
  unfold evalDesc at hv
  dsimp only at hv
  by_cases h_nf : (!D.isFailed) = true
  · rw [ite_eq_left h_nf] at hv
    obtain ⟨rfl⟩ := Option.some.inj hv
    have h1 := hggm_le D.rootSeed node
    have h2 : D.rootSeed.length ≤ (encHistreeDesc D).length := by
      simp only [encHistreeDesc_apply, length_encProd, encBits_apply]
      omega
    omega
  · rw [ite_eq_right h_nf] at hv
    rcases evalLeftStep_iterate_spec C N D node D.uPath.length le_rfl with
      ⟨hnone, _⟩ | ⟨k', _, _, _, hsome⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
      split_ifs at hv
      · obtain ⟨rfl⟩ := Option.some.inj hv
        have h1 := hggm_le D.vL (node.drop (D.uPath.length + 1))
        have h2 : D.vL.length ≤ (encHistreeDesc D).length := by
          simp only [encHistreeDesc_apply, length_encProd, encBits_apply]
          omega
        omega
      · obtain ⟨rfl⟩ := Option.some.inj hv
        have h1 := hggm_le D.vR (node.drop (D.uPath.length + 1))
        have h2 : D.vR.length ≤ (encHistreeDesc D).length := by
          simp only [encHistreeDesc_apply, length_encProd, encBits_apply]
          omega
        omega
    · simp only [hsome, Option.isSome_some, ↓reduceIte] at hv
      obtain ⟨rfl⟩ := Option.some.inj hv
      have h1 := hggm_le (D.leftSeeds.getD ((D.uPath.take k').count true) []) (node.drop (k' + 1))
      have h2 := length_getD_leftSeeds_le_encHistreeDesc D ((D.uPath.take k').count true)
      omega

/-! ### Canonical post-order `Histree` builder -/

open Classical in
/-- Classical lex-min preimage finder for `C` on `N`-bit inputs. -/
private noncomputable def lexMinPreimage (C : List Bool → List Bool) (N : ℕ)
    (target : List Bool) : Option (List Bool) :=
  if h : ∃ x : List Bool, x.length = N ∧ C x = target then
    let hex : ∃ v : ℕ, ∃ x : List Bool, x.length = N ∧ C x = target ∧
        BitString.binaryValue x = v :=
      let ⟨x, hx, hCx⟩ := h
      ⟨_, x, hx, hCx, rfl⟩
    some (BitString.binaryWord N (Nat.find hex))
  else none

private theorem lexMinPreimage_eq_none_iff {C : List Bool → List Bool} {N : ℕ}
    {target : List Bool} :
    lexMinPreimage C N target = none ↔ ∀ x : List Bool, x.length = N → C x ≠ target := by
  unfold lexMinPreimage
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨x, hx, hCx⟩ := h
    exact ⟨x, hx, hCx⟩
  · push Not at h
    exact ⟨fun _ => h, fun _ => rfl⟩

private theorem lexMinPreimage_eq_some_spec {C : List Bool → List Bool} {N : ℕ}
    {target x : List Bool} (h : lexMinPreimage C N target = some x) :
    x.length = N ∧ C x = target ∧
      ∀ x' : List Bool, x'.length = N → C x' = target →
        BitString.binaryValue x ≤ BitString.binaryValue x' := by
  unfold lexMinPreimage at h
  split_ifs at h with hex
  obtain ⟨rfl⟩ := Option.some.inj h
  classical
  let hex' : ∃ v : ℕ, ∃ y : List Bool, y.length = N ∧ C y = target ∧
      BitString.binaryValue y = v :=
    let ⟨y, hy, hCy⟩ := hex; ⟨_, y, hy, hCy, rfl⟩
  obtain ⟨y, hy, hCy, hbv⟩ := Nat.find_spec hex'
  have hlt : Nat.find hex' < 2 ^ N := hbv ▸ hy ▸ BitString.binaryValue_lt_two_pow y
  have hword : BitString.binaryWord N (Nat.find hex') = y :=
    BitString.binaryValue_injective_of_length_eq
      ((BitString.length_binaryWord hlt).trans hy.symm)
      ((BitString.binaryValue_binaryWord N _).trans hbv.symm)
  refine ⟨BitString.length_binaryWord hlt, hword ▸ hCy, fun x' hx' hCx' => ?_⟩
  rw [BitString.binaryValue_binaryWord]
  exact Nat.find_min' hex' ⟨x', hx', hCx', rfl⟩

/-- Structural recursion building the canonical post-order `Histree` on the subtree of height `h`
rooted at `pref`: returns `.inl seed` if the subtree compresses, or `.inr (relU, relLS, vL, vR)`
if it fails at `pref ++ relU`. -/
private noncomputable def buildSubtree (C : List Bool → List Bool) (N : ℕ)
    (f : List Bool → List Bool) (pref : List Bool) : ℕ →
    Sum (List Bool) (List Bool × List (List Bool) × List Bool × List Bool)
  | 0 => .inl (f pref)
  | h + 1 =>
    match buildSubtree C N f (pref ++ [false]) h with
    | .inr (u, ls, vL, vR) => .inr (false :: u, ls, vL, vR)
    | .inl vL =>
      match buildSubtree C N f (pref ++ [true]) h with
      | .inr (u, ls, vL', vR') => .inr (true :: u, vL :: ls, vL', vR')
      | .inl vR =>
        match lexMinPreimage C N (vL ++ vR) with
        | some seed => .inl seed
        | none => .inr ([], [], vL, vR)

/-- Canonical succinct description `D*` of `Histree(C, f)` of height `d` [Li2024]. -/
noncomputable def canonicalHistreeDesc (C : List Bool → List Bool) (N d : ℕ)
    (f : List Bool → List Bool) : HistreeDesc :=
  match buildSubtree C N f [] d with
  | .inl r => HistreeDesc.inRange r
  | .inr (u, ls, vL, vR) => HistreeDesc.failed u ls vL vR

/-- Well-formedness and range-avoidance invariants of `buildSubtree`. -/
private theorem buildSubtree_invariants {C : List Bool → List Bool} {N : ℕ}
    {f : List Bool → List Bool} {d : ℕ}
    (hf : ∀ j, j.length = d → (f j).length = N) :
    ∀ (h : ℕ) (pref : List Bool), pref.length + h = d →
      match buildSubtree C N f pref h with
      | .inl r => r.length = N
      | .inr (u, ls, vL, vR) =>
        u.length < h ∧ ls.length = u.count true ∧
          (∀ s ∈ ls, s.length = N) ∧ vL.length = N ∧ vR.length = N ∧
          ∀ x : List Bool, x.length = N → C x ≠ vL ++ vR := by
  intro h
  induction h with
  | zero =>
    intro pref hp
    simpa [buildSubtree] using hf pref (by omega)
  | succ h ih =>
    intro pref hp
    have ihL := ih (pref ++ [false]) (by simp; omega)
    have ihR := ih (pref ++ [true]) (by simp; omega)
    unfold buildSubtree
    cases hL : buildSubtree C N f (pref ++ [false]) h with
    | inr p =>
      rcases p with ⟨u, ls, vL, vR⟩
      rw [hL] at ihL
      refine ⟨Nat.succ_lt_succ ihL.1, ?_, ihL.2.2.1, ihL.2.2.2.1, ihL.2.2.2.2.1, ihL.2.2.2.2.2⟩
      simp [ihL.2.1]
    | inl vL =>
      rw [hL] at ihL
      cases hR : buildSubtree C N f (pref ++ [true]) h with
      | inr p =>
        rcases p with ⟨u, ls, vL', vR'⟩
        rw [hR] at ihR
        refine ⟨Nat.succ_lt_succ ihR.1, ?_, ?_, ihR.2.2.2.1, ihR.2.2.2.2.1, ihR.2.2.2.2.2⟩
        · simp only [List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte, ihR.2.1]
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs'
          · exact ihL
          · exact ihR.2.2.1 s hs'
      | inl vR =>
        rw [hR] at ihR
        dsimp only
        cases hpre : lexMinPreimage C N (vL ++ vR) with
        | some seed => exact (lexMinPreimage_eq_some_spec hpre).1
        | none =>
          exact ⟨Nat.succ_pos h, rfl, (fun _ h => nomatch h), ihL, ihR,
            lexMinPreimage_eq_none_iff.1 hpre⟩

/-- Every `.inl r` returned by `buildSubtree` computes the exact subtree labels via `ggmEval`
and uses lex-min preimages at every internal node. -/
private theorem buildSubtree_inl_ggm {C : List Bool → List Bool} {N : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} {d : ℕ}
    (hf : ∀ j, j.length = d → (f j).length = N) :
    ∀ (h : ℕ) (pref : List Bool), pref.length + h = d →
      ∀ r, buildSubtree C N f pref h = .inl r →
        ∀ π : List Bool, π.length ≤ h →
          buildSubtree C N f (pref ++ π) (h - π.length) = .inl (ggmEval C N r π) ∧
          (π.length < h → ∀ v' : List Bool, v'.length = N →
            C v' = C (ggmEval C N r π) →
            BitString.binaryValue (ggmEval C N r π) ≤ BitString.binaryValue v') := by
  intro h
  induction h with
  | zero =>
    intro pref hp r hr π hπ
    obtain rfl : π = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hπ)
    exact ⟨by simpa [ggmEval_nil] using hr, fun h => by omega⟩
  | succ h ih =>
    intro pref hp r hr π hπ
    have hinv := buildSubtree_invariants (C := C) hf (h + 1) pref hp
    rw [hr] at hinv
    unfold buildSubtree at hr
    cases hL : buildSubtree C N f (pref ++ [false]) h with
    | inr p =>
      rw [hL] at hr
      cases hr
    | inl vL =>
      rw [hL] at hr
      dsimp only at hr
      cases hR : buildSubtree C N f (pref ++ [true]) h with
      | inr p =>
        rw [hR] at hr
        cases hr
      | inl vR =>
        rw [hR] at hr
        dsimp only at hr
        cases hpre : lexMinPreimage C N (vL ++ vR) with
        | none =>
          rw [hpre] at hr
          cases hr
        | some seed =>
          rw [hpre] at hr
          dsimp only at hr
          have hr_eq : seed = r := Sum.inl.inj hr
          subst hr_eq
          obtain ⟨hr_len, hCr, hmin⟩ := lexMinPreimage_eq_some_spec hpre
          have hvL_len : vL.length = N := by
            have := buildSubtree_invariants (C := C) hf h (pref ++ [false]) (by simp; omega)
            rwa [hL] at this
          have hvR_len : vR.length = N := by
            have := buildSubtree_invariants (C := C) hf h (pref ++ [true]) (by simp; omega)
            rwa [hR] at this
          cases π with
          | nil =>
            refine ⟨?_, fun _ => by simpa only [ggmEval_nil, hCr] using hmin⟩
            simp only [List.append_nil, List.length_nil, Nat.sub_zero, ggmEval_nil]
            unfold buildSubtree
            rw [hL]
            dsimp only
            rw [hR]
            dsimp only
            rw [hpre]
          | cons b rest =>
            simp only [List.length_cons] at hπ
            have hstep : ggmStep C N seed b = if b then vR else vL := by
              unfold ggmStep
              rw [clampOut_eq (hC seed hr_len), hCr]
              cases b
              · simp [List.take_left' hvL_len]
              · simp [List.drop_left' hvL_len]
            have hcons : ggmEval C N seed (b :: rest) =
                ggmEval C N (if b then vR else vL) rest := by
              simp only [ggmEval, List.foldl_cons, hstep]
            have happ : pref ++ (b :: rest) = (pref ++ [b]) ++ rest := by simp
            rw [happ, List.length_cons, Nat.succ_sub_succ, hcons]
            cases b
            · have := ih (pref ++ [false]) (by simp; omega) vL hL rest (by omega)
              exact ⟨this.1, fun hlt => this.2 (by omega)⟩
            · have := ih (pref ++ [true]) (by simp; omega) vR hR rest (by omega)
              exact ⟨this.1, fun hlt => this.2 (by omega)⟩

/-- Prepending the same leading bit `b` to a failed description's path (with left seed `sL` when
`b = true`) and to the query path leaves `evalDesc` unchanged. -/
private theorem evalDesc_failed_cons (C : List Bool → List Bool) (N : ℕ) (b : Bool)
    (u : List Bool) (ls : List (List Bool)) (vL vR rest sL : List Bool) :
    evalDesc C N (HistreeDesc.failed (b :: u) (if b then sL :: ls else ls) vL vR) (b :: rest) =
      evalDesc C N (HistreeDesc.failed u ls vL vR) rest := by
  set D1 := HistreeDesc.failed (b :: u) (if b then sL :: ls else ls) vL vR
  set D2 := HistreeDesc.failed u ls vL vR
  have hleft : ((evalLeftStep C N D1 (b :: rest))^[D1.uPath.length] ⟨0, none⟩).found =
      ((evalLeftStep C N D2 rest)^[D2.uPath.length] ⟨0, none⟩).found := by
    have hD1len : D1.uPath.length = u.length + 1 := rfl
    have hD2len : D2.uPath.length = u.length := rfl
    rw [hD1len, hD2len]
    rcases evalLeftStep_iterate_spec C N D2 rest u.length le_rfl with
      ⟨hnone, hno⟩ | ⟨k, hk, hgk, htk, hsome⟩
    · rw [hnone]
      rcases evalLeftStep_iterate_spec C N D1 (b :: rest) (u.length + 1) le_rfl with
        ⟨hn', _⟩ | ⟨k, hk, hgk, htk, _⟩
      · exact hn'
      · cases k with
        | zero =>
          cases b <;> simp [D1, HistreeDesc.failed] at hgk htk
        | succ k =>
          exact absurd ⟨hgk, by simpa [D1, D2, HistreeDesc.failed] using htk⟩ (hno k (by omega))
    · rw [hsome]
      rcases evalLeftStep_iterate_spec C N D1 (b :: rest) (u.length + 1) le_rfl with
        ⟨_, hno'⟩ | ⟨k', hk', hgk', htk', hsome'⟩
      · exact absurd ⟨hgk, by simpa [D1, D2, HistreeDesc.failed] using htk⟩
          (hno' (k + 1) (by omega))
      · cases k' with
        | zero =>
          cases b <;> simp [D1, HistreeDesc.failed] at hgk' htk'
        | succ k' =>
          obtain rfl : k' = k := prefix_leftSibling_unique (by omega) hk hgk' hgk
            (by simpa [D1, D2, HistreeDesc.failed] using htk') htk
          cases b <;> simpa [D1, D2, HistreeDesc.failed, List.count_cons] using hsome'
  unfold evalDesc
  have h1f : (!D1.isFailed) = false := rfl
  have h2f : (!D2.isFailed) = false := rfl
  simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
  rw [hleft]
  cases ((evalLeftStep C N D2 rest)^[D2.uPath.length] ⟨0, none⟩).found with
  | some v => simp only [Option.isSome_some, ↓reduceIte]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hi1 : (D1.uPath ++ [false] = (b :: rest).take (D1.uPath.length + 1)) ↔
        (D2.uPath ++ [false] = rest.take (D2.uPath.length + 1)) := by
      simp [D1, D2, HistreeDesc.failed, List.take_succ_cons]
    have hi2 : (D1.uPath ++ [true] = (b :: rest).take (D1.uPath.length + 1)) ↔
        (D2.uPath ++ [true] = rest.take (D2.uPath.length + 1)) := by
      simp [D1, D2, HistreeDesc.failed, List.take_succ_cons]
    by_cases h1 : D2.uPath ++ [false] = rest.take (D2.uPath.length + 1)
    · simp only [decide_eq_true (hi1.2 h1), decide_eq_true h1, ↓reduceIte]
      rfl
    · simp only [decide_eq_false (mt hi1.1 h1), decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : D2.uPath ++ [true] = rest.take (D2.uPath.length + 1)
      · simp only [decide_eq_true (hi2.2 h2), decide_eq_true h2, ↓reduceIte]
        rfl
      · simp only [decide_eq_false (mt hi2.1 h2), decide_eq_false h2, Bool.false_eq_true,
          ↓reduceIte]

/-- Evaluating `false :: rest` on a failed description whose failing path starts with `true`
descends directly from the first left-sibling seed `sL`. -/
private theorem evalDesc_failed_true_head_false (C : List Bool → List Bool) (N : ℕ)
    (u : List Bool) (ls : List (List Bool)) (vL vR sL rest : List Bool) :
    evalDesc C N (HistreeDesc.failed (true :: u) (sL :: ls) vL vR) (false :: rest) =
      some (ggmEval C N sL rest) := by
  have hhead :
      evalDesc C N (HistreeDesc.failed (true :: u) (sL :: ls) vL vR) [false] = some sL := by
    simpa [HistreeDesc.failed] using evalDesc_failed_leftSibling (C := C) (N := N)
      (D := HistreeDesc.failed (true :: u) (sL :: ls) vL vR) rfl (k := 0) (Nat.succ_pos _) rfl
  simpa using evalDesc_append hhead rest

/-- Every node evaluated by `evalDesc` on `canonicalHistreeDesc` agrees with `buildSubtree`. -/
private theorem evalDesc_canonical_eq_inl {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N) :
    ∀ (h : ℕ) (pref : List Bool), pref.length + h = d →
      ∀ (D : HistreeDesc),
        (match buildSubtree C N f pref h with
          | .inl r => D = HistreeDesc.inRange r
          | .inr (u, ls, vL, vR) => D = HistreeDesc.failed u ls vL vR) →
        ∀ (π v : List Bool), π.length ≤ h → evalDesc C N D π = some v →
          buildSubtree C N f (pref ++ π) (h - π.length) = .inl v ∧
          (π.length < h → ∀ v' : List Bool, v'.length = N → C v' = C v →
            BitString.binaryValue v ≤ BitString.binaryValue v') := by
  intro h
  induction h with
  | zero =>
    intro pref hp D hD π v hπ hv
    obtain rfl : π = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hπ)
    dsimp only [buildSubtree] at hD
    subst hD
    simp only [evalDesc, HistreeDesc.inRange, Bool.not_false, ↓reduceIte, ggmEval_nil,
      Option.some.injEq] at hv
    subst hv
    exact ⟨by simp [buildSubtree], fun hlt => by omega⟩
  | succ h ih =>
    intro pref hp D hD π v hπ hv
    cases hsub : buildSubtree C N f pref (h + 1) with
    | inl r =>
      rw [hsub] at hD
      subst hD
      simp only [evalDesc, HistreeDesc.inRange, Bool.not_false, ↓reduceIte,
        Option.some.injEq] at hv
      subst hv
      exact buildSubtree_inl_ggm hC hf (h + 1) pref hp r hsub π hπ
    | inr p =>
      rcases p with ⟨u, ls, vL, vR⟩
      rw [hsub] at hD
      subst hD
      cases π with
      | nil =>
        have hdom := (isSome_evalDesc_iff (C := C) (N := N)
          (D := HistreeDesc.failed u ls vL vR) []).1 (by simp [hv])
        cases u <;> simp [HistreeDesc.failed, postOrderLt_eq_rec, postOrderLtRec] at hdom
      | cons b rest =>
        rw [show pref ++ (b :: rest) = (pref ++ [b]) ++ rest by simp, List.length_cons,
          Nat.succ_sub_succ]
        unfold buildSubtree at hsub
        cases hL : buildSubtree C N f (pref ++ [false]) h with
        | inr pL =>
          rcases pL with ⟨uL, lsL, vLL, vRL⟩
          rw [hL] at hsub
          obtain ⟨rfl, rfl, rfl, rfl⟩ : false :: uL = u ∧ lsL = ls ∧ vLL = vL ∧ vRL = vR := by
            simpa using hsub
          cases b
          · have hcons := evalDesc_failed_cons C N false uL lsL vLL vRL rest []
            simp only [Bool.false_eq_true, ↓reduceIte] at hcons
            rw [hcons] at hv
            have hres := ih (pref ++ [false]) (by simp; omega)
              (HistreeDesc.failed uL lsL vLL vRL) (by rw [hL]) rest v (by simp at hπ; omega) hv
            exact ⟨hres.1, fun hlt => hres.2 (by omega)⟩
          · have hdom := (isSome_evalDesc_iff (C := C) (N := N)
              (D := HistreeDesc.failed (false :: uL) lsL vLL vRL) (true :: rest)).1 (by simp [hv])
            simp [HistreeDesc.failed, postOrderLt_eq_rec, postOrderLtRec] at hdom
        | inl sL =>
          rw [hL] at hsub
          cases hR : buildSubtree C N f (pref ++ [true]) h with
          | inr pR =>
            rcases pR with ⟨uR, lsR, vLR, vRR⟩
            rw [hR] at hsub
            obtain ⟨rfl, rfl, rfl, rfl⟩ :
                true :: uR = u ∧ sL :: lsR = ls ∧ vLR = vL ∧ vRR = vR := by
              simpa using hsub
            cases b
            · rw [evalDesc_failed_true_head_false, Option.some.injEq] at hv
              subst hv
              exact (buildSubtree_inl_ggm hC hf h (pref ++ [false]) (by simp; omega)
                sL hL rest (by simp at hπ; omega)).imp id fun h2 hlt => h2 (by omega)
            · have hcons := evalDesc_failed_cons C N true uR lsR vLR vRR rest sL
              simp only [↓reduceIte] at hcons
              rw [hcons] at hv
              exact (ih (pref ++ [true]) (by simp; omega) (HistreeDesc.failed uR lsR vLR vRR)
                (by rw [hR]) rest v (by simp at hπ; omega) hv).imp id fun h2 hlt => h2 (by omega)
          | inl sR =>
            rw [hR] at hsub
            cases hpre : lexMinPreimage C N (sL ++ sR) with
            | some _ => simp [hpre] at hsub
            | none =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ : [] = u ∧ [] = ls ∧ sL = vL ∧ sR = vR := by
                simpa [hpre] using hsub
              have hval : evalDesc C N (HistreeDesc.failed [] [] sL sR) (b :: rest) =
                  some (ggmEval C N (if b then sR else sL) rest) := by
                simpa [HistreeDesc.failed] using evalDesc_append
                  (evalDesc_failed_child (C := C) (N := N)
                    (D := HistreeDesc.failed [] [] sL sR) rfl b) rest
              rw [hval, Option.some.injEq] at hv
              subst hv
              cases b
              · exact (buildSubtree_inl_ggm hC hf h (pref ++ [false]) (by simp; omega)
                  sL hL rest (by simp at hπ; omega)).imp id fun h2 hlt => h2 (by omega)
              · exact (buildSubtree_inl_ggm hC hf h (pref ++ [true]) (by simp; omega)
                  sR hR rest (by simp at hπ; omega)).imp id fun h2 hlt => h2 (by omega)

private theorem canonicalHistreeDesc_evalDesc_spec {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {π v : List Bool} (hπ : π.length ≤ d)
    (hv : evalDesc C N (canonicalHistreeDesc C N d f) π = some v) :
    buildSubtree C N f π (d - π.length) = .inl v ∧
    (π.length < d → ∀ v' : List Bool, v'.length = N → C v' = C v →
      BitString.binaryValue v ≤ BitString.binaryValue v') := by
  have h := evalDesc_canonical_eq_inl hC hf d [] (by simp) (canonicalHistreeDesc C N d f) (by
    unfold canonicalHistreeDesc
    cases buildSubtree C N f [] d <;> rfl) π v hπ hv
  simpa only [List.nil_append] using h

/-- `canonicalHistreeDesc` is always well-formed. -/
theorem canonicalHistreeDesc_wellFormed {C : List Bool → List Bool} {N d : ℕ}
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N) :
    (canonicalHistreeDesc C N d f).wellFormed N d = true := by
  have hinv := buildSubtree_invariants (C := C) hf d [] (by simp)
  unfold canonicalHistreeDesc
  cases hsub : buildSubtree C N f [] d with
  | inl r =>
    rw [hsub] at hinv
    simp [HistreeDesc.wellFormed, HistreeDesc.inRange, hinv]
  | inr p =>
    rcases p with ⟨u, ls, vL, vR⟩
    rw [hsub] at hinv
    simp only [HistreeDesc.wellFormed, HistreeDesc.failed, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    exact ⟨⟨⟨⟨decide_eq_true hinv.1, decide_eq_true hinv.2.1⟩,
      fun s hs => hinv.2.2.1 s hs⟩,
      decide_eq_true hinv.2.2.2.1⟩, decide_eq_true hinv.2.2.2.2.1⟩

/-- If `canonicalHistreeDesc` fails, its children's concatenated labels `vL ++ vR` lie outside
`Range(C)` [Li2024]. -/
theorem canonicalHistreeDesc_failed_not_in_range {C : List Bool → List Bool} {N d : ℕ}
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    (hfail : (canonicalHistreeDesc C N d f).isFailed = true) :
    ∀ x : List Bool, x.length = N →
      C x ≠ (canonicalHistreeDesc C N d f).vL ++ (canonicalHistreeDesc C N d f).vR := by
  have hinv := buildSubtree_invariants (C := C) hf d [] (by simp)
  unfold canonicalHistreeDesc at hfail ⊢
  cases hsub : buildSubtree C N f [] d with
  | inl r => rw [hsub] at hfail; simp [HistreeDesc.inRange] at hfail
  | inr p =>
    rcases p with ⟨u, ls, vL, vR⟩
    rw [hsub] at hinv
    exact hinv.2.2.2.2.2

/-- If `canonicalHistreeDesc` succeeds (`isFailed = false`), its GGM tree computes `f` at every
`d`-bit leaf [Li2024]. -/
theorem canonicalHistreeDesc_inRange_eval {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    (hok : (canonicalHistreeDesc C N d f).isFailed = false) :
    ∀ j : List Bool, j.length = d →
      ggmEval C N (canonicalHistreeDesc C N d f).rootSeed j = f j := by
  unfold canonicalHistreeDesc at hok ⊢
  cases hsub : buildSubtree C N f [] d with
  | inr p => rw [hsub] at hok; simp [HistreeDesc.failed] at hok
  | inl r =>
    intro j hj
    have h := (buildSubtree_inl_ggm hC hf d [] (by simp) r hsub j hj.le).1
    simp only [List.nil_append, hj, Nat.sub_self, buildSubtree, Sum.inl.injEq] at h
    exact h.symm

/-! ### Deterministic symmetric selector `selectDesc` -/

/-- State for scanning maximal roots of `De` for the first disagreement with `Dl`. -/
private structure RootDiffState where
  step : ℕ
  found : Bool
  rp : List Bool
  ae : List Bool
  al : List Bool

private enc_structure encRootDiffState : RootDiffState where
  step : encUnary, found : encBool, rp : encBits, ae : encBits, al : encBits

private def rootDiffStep (C : List Bool → List Bool) (N : ℕ) (De Dl : HistreeDesc)
    (st : RootDiffState) : RootDiffState :=
  let k := st.step
  if st.found then { st with step := k + 1 }
  else if De.uPath.getD k false then
    let rp := De.uPath.take k ++ [false]
    let ae := De.leftSeeds.getD ((De.uPath.take k).count true) []
    let al := (evalDesc C N Dl rp).getD []
    if ae != al then ⟨k + 1, true, rp, ae, al⟩
    else { st with step := k + 1 }
  else { st with step := k + 1 }

/-- Find the left-most maximal root of `De` where `De` and `Dl` disagree. -/
private def findFirstDiff (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) : RootDiffState :=
  if !De.isFailed then
    let ae := De.rootSeed
    let al := (evalDesc C N Dl []).getD []
    if ae != al then ⟨0, true, [], ae, al⟩ else ⟨0, false, [], [], []⟩
  else
    let st := (rootDiffStep C N De Dl)^[De.uPath.length] ⟨0, false, [], [], []⟩
    if st.found then st
    else
      let rpL := De.uPath ++ [false]
      let alL := (evalDesc C N Dl rpL).getD []
      if De.vL != alL then ⟨De.uPath.length, true, rpL, De.vL, alL⟩
      else
        let rpR := De.uPath ++ [true]
        let alR := (evalDesc C N Dl rpR).getD []
        if De.vR != alR then ⟨De.uPath.length, true, rpR, De.vR, alR⟩
        else ⟨De.uPath.length, false, [], [], []⟩

/-- State for descending from a disagreeing node to either a colliding preimage or the lex-first
disagreeing leaf. -/
private structure DescentState where
  done : Bool
  pickEarly : Bool
  cur : List Bool
  ve : List Bool
  vl : List Bool

private enc_structure encDescentState : DescentState where
  done : encBool, pickEarly : encBool, cur : encBits, ve : encBits, vl : encBits

private def descentStep (C : List Bool → List Bool) (N d : ℕ)
    (st : DescentState) : DescentState :=
  if st.done || decide (d ≤ st.cur.length) then st
  else
    let ye := clampOut C N st.ve
    let yl := clampOut C N st.vl
    if ye == yl then
      { st with done := true, pickEarly := BitString.wordLt st.ve st.vl }
    else if ye.take N != yl.take N then
      { st with cur := st.cur ++ [false], ve := ye.take N, vl := yl.take N }
    else
      { st with cur := st.cur ++ [true], ve := ye.drop N, vl := yl.drop N }

/-- **Zeyong Li's deterministic symmetric selector** `Select(C, D₁, D₂)` [Li2024].
`resolveLeaf j a₁ a₂ De` returns `true` to pick `a₁` (i.e. `De`) and `false` to pick `a₂` (`Dl`),
using `evalDesc C N De` to inspect strictly earlier agreed leaves `j' <_{lex} j`. -/
def selectDesc (C : List Bool → List Bool) (N d : ℕ)
    (resolveLeaf : List Bool → List Bool → List Bool → HistreeDesc → Bool)
    (D₁ D₂ : HistreeDesc) : HistreeDesc :=
  if !D₁.wellFormed N d then D₂
  else if !D₂.wellFormed N d then D₁
  else if D₁ == D₂ then D₁
  else
    let swapped := descStopLt D₂ D₁
    let De := if swapped then D₂ else D₁
    let Dl := if swapped then D₁ else D₂
    let diff := findFirstDiff C N De Dl
    let pickEarly : Bool :=
      if !diff.found then false
      else
        let final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
        if final.done then final.pickEarly
        else resolveLeaf final.cur final.ve final.vl De
    if pickEarly then De else Dl

/-! ### Correctness of `selectDesc` -/

private theorem rootDiffStep_iterate_step (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ) (st : RootDiffState) :
    ((rootDiffStep C N De Dl)^[m] st).step = st.step + m := by
  induction m generalizing st with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (rootDiffStep C N De Dl st).step = st.step + 1 := by
      unfold rootDiffStep; dsimp only; split_ifs <;> rfl
    rw [ih, h1]; omega

private theorem rootDiffStep_iterate_spec (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ) :
    let st := (rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
    (st.found = false ∧
      ∀ k < m, De.uPath.getD k false = true →
        De.leftSeeds.getD ((De.uPath.take k).count true) [] =
          (evalDesc C N Dl (De.uPath.take k ++ [false])).getD []) ∨
    (st.found = true ∧ ∃ k < m, De.uPath.getD k false = true ∧
      st.rp = De.uPath.take k ++ [false] ∧
      st.ae = De.leftSeeds.getD ((De.uPath.take k).count true) [] ∧
      st.al = (evalDesc C N Dl st.rp).getD [] ∧
      st.ae ≠ st.al ∧
      ∀ k' < k, De.uPath.getD k' false = true →
        De.leftSeeds.getD ((De.uPath.take k').count true) [] =
          (evalDesc C N Dl (De.uPath.take k' ++ [false])).getD []) := by
  induction m with
  | zero =>
    left
    exact ⟨rfl, fun _ hk => by omega⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hf, hall⟩ | ⟨hf, k, hk, hgk, hrp, hae, hal, hne, hprev⟩
    · rw [Function.iterate_succ_apply']
      set st := (rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
      have hstep : st.step = m := by
        simpa using rootDiffStep_iterate_step C N De Dl m ⟨0, false, [], [], []⟩
      unfold rootDiffStep
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hstep]
      by_cases hgm : De.uPath.getD m false = true
      · simp only [hgm, ↓reduceIte]
        by_cases hneq : De.leftSeeds.getD ((De.uPath.take m).count true) [] ≠
            (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []
        · have hbt : (De.leftSeeds.getD ((De.uPath.take m).count true) [] !=
              (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []) = true :=
            bne_iff_ne.2 hneq
          right
          refine ⟨?_, m, Nat.lt_succ_self m, hgm, ?_, ?_, ?_, ?_, hall⟩
          · simp only [hbt, ↓reduceIte]
          · simp only [hbt, ↓reduceIte]
          · simp only [hbt, ↓reduceIte]
          · simp only [hbt, ↓reduceIte]
          · simp only [hbt, ↓reduceIte]
            exact hneq
        · push Not at hneq
          have hbf : (De.leftSeeds.getD ((De.uPath.take m).count true) [] !=
              (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []) = false := by
            rw [hneq, bne_self_eq_false]
          left
          refine ⟨?_, fun j hj hgj => ?_⟩
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
            · exact hall j hlt hgj
            · exact hneq
      · have hgmf : De.uPath.getD m false = false := Bool.eq_false_iff.2 hgm
        left
        refine ⟨?_, fun j hj hgj => ?_⟩
        · simp only [hgmf, Bool.false_eq_true, ↓reduceIte]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
          · exact hall j hlt hgj
          · exact absurd hgj hgm
    · rw [Function.iterate_succ_apply']
      set st := (rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
      have hst : rootDiffStep C N De Dl st = { st with step := st.step + 1 } := by
        unfold rootDiffStep
        simp only [hf, ↓reduceIte]
      right
      refine ⟨?_, k, Nat.lt_succ_of_lt hk, hgk, ?_, ?_, ?_, ?_, hprev⟩
      · rw [hst]
        exact hf
      · rw [hst]
        exact hrp
      · rw [hst]
        exact hae
      · rw [hst]
        exact hal
      · rw [hst]
        exact hne

/-- If `descStopLt Dl De = false`, every node in the domain of `evalDesc C N De` is also in the
domain of `evalDesc C N Dl`. -/
theorem isSome_evalDesc_of_descStopLt_false {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) {q : List Bool}
    (hq : (evalDesc C N De q).isSome = true) :
    (evalDesc C N Dl q).isSome = true := by
  rw [isSome_evalDesc_iff] at hq ⊢
  unfold descStopLt at hle
  cases hfl : Dl.isFailed
  · left; rfl
  · right
    cases hfe : De.isFailed
    · simp [hfl, hfe] at hle
    · simp only [hfl, hfe, Bool.not_true, Bool.false_or, Bool.true_and] at hle hq
      rcases hq with hbad | hlt
      · exact Bool.noConfusion hbad
      · rcases postOrderLt_trichotomy De.uPath Dl.uPath with heq | hlt' | hgt'
        · exact heq ▸ hlt
        · exact postOrderLt_trans hlt hlt'
        · rw [hgt'] at hle; exact Bool.noConfusion hle

/-- Every index `i < u.count true` corresponds to a position `k < u.length` where `u` has `true`
with exactly `i` preceding `true` entries. -/
theorem exists_index_count_true_eq (u : List Bool) (i : ℕ) (hi : i < u.count true) :
    ∃ k < u.length, u.getD k false = true ∧ (u.take k).count true = i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases b
    · simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
      obtain ⟨k, hk, hgk, hcnt⟩ := ih i hi
      exact ⟨k + 1, Nat.succ_lt_succ hk, hgk, by simpa using hcnt⟩
    · cases i with
      | zero => exact ⟨0, Nat.succ_pos _, rfl, rfl⟩
      | succ i =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hi
        obtain ⟨k, hk, hgk, hcnt⟩ := ih i (by omega)
        exact ⟨k + 1, Nat.succ_lt_succ hk, hgk, by simpa [List.count_cons] using hcnt⟩

/-- Two well-formed failed `HistreeDesc`s with the same failing path `uPath` and agreeing on all
left siblings and both children of `uPath` are equal. -/
private theorem histreeDesc_eq_of_failed_roots_eq {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hfe : De.isFailed = true) (hfl : Dl.isFailed = true) (heq : De.uPath = Dl.uPath)
    (hvL : De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD [])
    (hvR : De.vR = (evalDesc C N Dl (De.uPath ++ [true])).getD [])
    (hls : ∀ k < De.uPath.length, De.uPath.getD k false = true →
      De.leftSeeds.getD ((De.uPath.take k).count true) [] =
        (evalDesc C N Dl (De.uPath.take k ++ [false])).getD []) :
    De = Dl := by
  unfold HistreeDesc.wellFormed at hDe hDl
  simp only [hfe, hfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at hDe hDl
  have hvL_eq : De.vL = Dl.vL := by
    rw [hvL, heq, evalDesc_failed_child hfl false]
    rfl
  have hvR_eq : De.vR = Dl.vR := by
    rw [hvR, heq, evalDesc_failed_child hfl true]
    rfl
  have hls_eq_all : De.leftSeeds = Dl.leftSeeds := by
    apply List.ext_getElem (by rw [hDe.1.1.1.2, hDl.1.1.1.2, heq])
    intro i hi₁ hi₂
    obtain ⟨k, hk, hgk, hcnt⟩ := exists_index_count_true_eq De.uPath i (hDe.1.1.1.2 ▸ hi₁)
    have hev_k : evalDesc C N Dl (De.uPath.take k ++ [false]) = some (Dl.leftSeeds.getD i []) := by
      rw [heq] at hk hgk hcnt ⊢
      rw [evalDesc_failed_leftSibling hfl hk hgk, hcnt]
    have heq_i := hls k hk hgk
    rw [hcnt, hev_k, Option.getD_some, List.getD_eq_getElem _ _ hi₁,
      List.getD_eq_getElem _ _ hi₂] at heq_i
    exact heq_i
  cases De
  cases Dl
  simp only at hfe hfl heq hvL_eq hvR_eq hls_eq_all hDe hDl
  subst hfe hfl heq hvL_eq hvR_eq hls_eq_all
  obtain ⟨⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩, _⟩ := hDe
  obtain ⟨⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩, _⟩ := hDl
  rfl

/-- If `De, Dl` are well-formed, `De ≠ Dl`, `¬ descStopLt Dl De`, and all maximal roots of `De`
agree with `Dl`, then `De.isFailed = true` and `Dl` gives a preimage of `De.vL ++ De.vR`. -/
private theorem exists_preimage_of_no_diff {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hne : De ≠ Dl) (hle : descStopLt Dl De = false)
    (hnodiff : (findFirstDiff C N De Dl).found = false) :
    De.isFailed = true ∧ ∃ b : List Bool, b.length = N ∧ C b = De.vL ++ De.vR := by
  unfold findFirstDiff at hnodiff
  cases hfe : De.isFailed
  · simp only [hfe, Bool.not_false, ↓reduceIte] at hnodiff
    have hfl : Dl.isFailed = false := by
      cases h : Dl.isFailed
      · rfl
      · simp [descStopLt, h, hfe] at hle
    have hreq : De.rootSeed = Dl.rootSeed := by
      have hev : (evalDesc C N Dl []).getD [] = Dl.rootSeed := by
        simp [evalDesc, hfl, ggmEval_nil]
      rw [hev] at hnodiff
      by_contra hne_r
      simp [bne_iff_ne.2 hne_r] at hnodiff
    exfalso
    apply hne
    unfold HistreeDesc.wellFormed at hDe hDl
    simp only [hfe, hfl, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hDe hDl
    cases De
    cases Dl
    simp only at hfe hfl hreq hDe hDl
    subst hfe hfl hreq
    obtain ⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hDe
    obtain ⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hDl
    rfl
  · simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnodiff
    set st := (rootDiffStep C N De Dl)^[De.uPath.length] ⟨0, false, [], [], []⟩
    have hstf : st.found = false := by
      cases h : st.found
      · rfl
      · simp [h] at hnodiff
    simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hnodiff
    have hvL : De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD [] := by
      by_contra hne_l
      simp [bne_iff_ne.2 hne_l] at hnodiff
    have hvLf : (De.vL != (evalDesc C N Dl (De.uPath ++ [false])).getD []) = false := by
      rw [hvL, bne_self_eq_false]
    simp only [hvLf, Bool.false_eq_true, ↓reduceIte] at hnodiff
    have hvR : De.vR = (evalDesc C N Dl (De.uPath ++ [true])).getD [] := by
      by_contra hne_r
      simp [bne_iff_ne.2 hne_r] at hnodiff
    have hls_eq : ∀ k < De.uPath.length, De.uPath.getD k false = true →
        De.leftSeeds.getD ((De.uPath.take k).count true) [] =
          (evalDesc C N Dl (De.uPath.take k ++ [false])).getD [] := by
      rcases rootDiffStep_iterate_spec C N De Dl De.uPath.length with ⟨_, hall⟩ | ⟨hbad, _⟩
      · exact hall
      · rw [hstf] at hbad
        exact Bool.noConfusion hbad
    have hstrict : Dl.isFailed = false ∨ postOrderLt De.uPath Dl.uPath = true := by
      cases hfl : Dl.isFailed
      · left
        rfl
      · right
        simp only [descStopLt, hfl, hfe, Bool.not_true, Bool.false_or, Bool.true_and] at hle
        rcases postOrderLt_trichotomy De.uPath Dl.uPath with heq | hlt | hgt
        · exact absurd (histreeDesc_eq_of_failed_roots_eq hDe hDl hfe hfl heq hvL hvR hls_eq) hne
        · exact hlt
        · rw [hgt] at hle
          exact Bool.noConfusion hle
    have hsome_u : (evalDesc C N Dl De.uPath).isSome = true :=
      (isSome_evalDesc_iff De.uPath).2 hstrict
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome_u
    have hb_len : b.length = N := length_of_evalDesc_eq_some hDl hb
    have hbL : evalDesc C N Dl (De.uPath ++ [false]) = some (ggmStep C N b false) := by
      simpa [ggmEval] using evalDesc_append hb [false]
    have hbR : evalDesc C N Dl (De.uPath ++ [true]) = some (ggmStep C N b true) := by
      simpa [ggmEval] using evalDesc_append hb [true]
    rw [hbL, Option.getD_some] at hvL
    rw [hbR, Option.getD_some] at hvR
    refine ⟨rfl, b, hb_len, ?_⟩
    rw [hvL, hvR]
    unfold ggmStep
    rw [clampOut_eq (hC b hb_len)]
    simp [List.take_append_drop]

/-- If `|j'| = d` and `binaryValue j' < binaryValue (rp ++ 0^{d - |rp|})`, then there is an index
`i < |rp|` with `rp[i] = true` and `rp.take i ++ [false] = j'.take (i + 1)`. -/
private theorem first_diff_bit_of_lt_pad {d : ℕ} {rp j' : List Bool}
    (hrp_le : rp.length ≤ d) (hj' : j'.length = d)
    (hlt : BitString.binaryValue j' <
      BitString.binaryValue (rp ++ List.replicate (d - rp.length) false)) :
    ∃ i < rp.length, rp.getD i false = true ∧ rp.take i ++ [false] = j'.take (i + 1) := by
  set target := rp ++ List.replicate (d - rp.length) false
  have htlen : target.length = d := by
    simp only [target, List.length_append, List.length_replicate]
    omega
  have hwlt : BitString.wordLt j' target = true :=
    (wordLt_iff_binaryValue_lt (hj'.trans htlen.symm)).2 hlt
  simp only [BitString.wordLt, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at hwlt
  obtain ⟨i, hi, hpref, hji, hti⟩ := hwlt
  have hi_rp : i < rp.length := by
    by_contra hge
    have hzero : target.getD i false = false := by
      simp only [target]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [List.getD_eq_getElem?_getD]
    rw [hzero] at hti
    exact Bool.noConfusion hti
  have hri : rp.getD i false = true := by
    simpa only [target, List.getD_append _ _ _ _ hi_rp] using hti
  refine ⟨i, hi_rp, hri, ?_⟩
  apply List.ext_getElem
    (by simp [Nat.min_eq_left hi_rp.le, Nat.min_eq_left (by omega : i + 1 ≤ j'.length)])
  intro m hm₁ hm₂
  simp only [List.length_append, List.length_take, List.length_singleton,
    Nat.min_eq_left hi_rp.le] at hm₁
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm₁ with hlt' | rfl
  · rw [List.getElem_append_left (by simp [Nat.min_eq_left hi_rp.le, hlt']),
      List.getElem_take, List.getElem_take]
    have hp := hpref m hlt'
    have htm : target.getD m false = rp.getD m false := by
      dsimp only [target]
      exact List.getD_append _ _ _ _ (hlt'.trans hi_rp)
    rw [htm] at hp
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt'.trans hi),
      List.getElem?_eq_getElem (hlt'.trans hi_rp), Option.getD_some] using hp.symm
  · rw [List.getElem_append_right (by simp [Nat.min_eq_left hi_rp.le])]
    simp only [List.length_take, Nat.min_eq_left hi_rp.le, Nat.sub_self,
      List.getElem_cons_zero, List.getElem_take]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using hji.symm

/-- Every leaf `j'` (`|j'| = d`) strictly lex-before `rp ++ replicate (d - rp.length) false` at a
first disagreeing maximal root `rp` of `De` agrees between `De` and `Dl`. -/
private theorem evalDesc_eq_left_of_first_diff {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false)
    (hdiff : (findFirstDiff C N De Dl).found = true) :
    let diff := findFirstDiff C N De Dl
    evalDesc C N De diff.rp = some diff.ae ∧
    evalDesc C N Dl diff.rp = some diff.al ∧
    diff.ae ≠ diff.al ∧
    diff.rp.length ≤ d →
    ∀ j' : List Bool, j'.length = d →
      BitString.binaryValue j' <
        BitString.binaryValue (diff.rp ++ List.replicate (d - diff.rp.length) false) →
      evalDesc C N De j' = evalDesc C N Dl j' ∧ (evalDesc C N De j').isSome = true := by
  intro diff ⟨_, _, _, hrp_le⟩ j' hj' hlt
  obtain ⟨i, hi_rp, hri, htake_j⟩ := first_diff_bit_of_lt_pad hrp_le hj' hlt
  have hfe : De.isFailed = true := by
    cases h : De.isFailed
    · exfalso
      have hrp0 : diff.rp = [] := by
        dsimp only [diff]
        unfold findFirstDiff
        simp only [h, Bool.not_false, ↓reduceIte]
        split_ifs <;> rfl
      rw [hrp0] at hi_rp
      simp at hi_rp
    · rfl
  have hev_dl (p s : List Bool) (he : evalDesc C N De p = some s)
      (hget : s = (evalDesc C N Dl p).getD []) : evalDesc C N Dl p = some s := by
    have hsome := isSome_evalDesc_of_descStopLt_false hle (by rw [he]; rfl)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hsome
    rw [hs', Option.getD_some] at hget
    exact hget ▸ hs'
  have hpref_agree : ∃ (p : List Bool) (s : List Bool),
      p = j'.take (i + 1) ∧ evalDesc C N De p = some s ∧ evalDesc C N Dl p = some s := by
    dsimp only [diff] at hi_rp hri htake_j
    unfold findFirstDiff at hdiff hi_rp hri htake_j
    simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff hi_rp hri htake_j
    rcases rootDiffStep_iterate_spec C N De Dl De.uPath.length with
      ⟨hstf, hall_ls⟩ | ⟨hstf, k, hk, _, hrp, _, _, _, hprev⟩
    · simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hdiff hi_rp hri htake_j
      have hfrom_u (b : Bool) (hi_u : i < De.uPath.length)
          (hri' : (De.uPath ++ [b]).getD i false = true)
          (htk' : (De.uPath ++ [b]).take i ++ [false] = j'.take (i + 1)) :
          ∃ p s, p = j'.take (i + 1) ∧ evalDesc C N De p = some s ∧ evalDesc C N Dl p = some s := by
        have hgui : De.uPath.getD i false = true := by rwa [List.getD_append _ _ _ _ hi_u] at hri'
        have htake_u : De.uPath.take i ++ [false] = j'.take (i + 1) := by
          rwa [List.take_append_of_le_length hi_u.le] at htk'
        have he := evalDesc_failed_leftSibling (C := C) (N := N) hfe hi_u hgui
        exact ⟨_, _, htake_u, he, hev_dl _ _ he (hall_ls i hi_u hgui)⟩
      by_cases hvL : De.vL ≠ (evalDesc C N Dl (De.uPath ++ [false])).getD []
      · simp only [bne_iff_ne.2 hvL, ↓reduceIte] at hi_rp hri htake_j
        have hi_u : i < De.uPath.length := by
          simp only [List.length_append, List.length_singleton] at hi_rp
          by_contra hge
          obtain rfl : i = De.uPath.length := by omega
          rw [List.getD_append_right _ _ _ _ le_rfl] at hri
          simp at hri
        exact hfrom_u false hi_u hri htake_j
      · push Not at hvL
        have hbf : (De.vL != (evalDesc C N Dl (De.uPath ++ [false])).getD []) = false := by
          rw [hvL, bne_self_eq_false]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hdiff hi_rp hri htake_j
        by_cases hvR : De.vR ≠ (evalDesc C N Dl (De.uPath ++ [true])).getD []
        · simp only [bne_iff_ne.2 hvR, ↓reduceIte] at hi_rp hri htake_j
          simp only [List.length_append, List.length_singleton] at hi_rp
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi_rp with hi_u | rfl
          · exact hfrom_u true hi_u hri htake_j
          · have he := evalDesc_failed_child (C := C) (N := N) hfe false
            exact ⟨De.uPath ++ [false], De.vL, by simpa using htake_j, he, hev_dl _ _ he hvL⟩
        · push Not at hvR
          have hbf' : (De.vR != (evalDesc C N Dl (De.uPath ++ [true])).getD []) = false := by
            rw [hvR, bne_self_eq_false]
          simp [hbf'] at hdiff
    · simp only [hstf, ↓reduceIte, hrp] at hi_rp hri htake_j
      have hi_k : i < k := by
        simp only [List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left hk.le] at hi_rp
        by_contra hge
        obtain rfl : i = k := by omega
        rw [List.getD_append_right _ _ _ _ (by simp [Nat.min_eq_left hk.le])] at hri
        simp [Nat.min_eq_left hk.le] at hri
      have hi_u : i < De.uPath.length := hi_k.trans hk
      have hgui : De.uPath.getD i false = true := by
        have hlen_tk : i < (De.uPath.take k).length := by simp [Nat.min_eq_left hk.le, hi_k]
        rw [List.getD_append _ _ _ _ hlen_tk] at hri
        simpa [List.getD_eq_getElem?_getD, hi_k, hi_u] using hri
      have htake_u : De.uPath.take i ++ [false] = j'.take (i + 1) := by
        have h1 : (De.uPath.take k ++ [false]).take i = De.uPath.take i := by
          rw [List.take_append_of_le_length (by simp [Nat.min_eq_left hk.le, hi_k.le]),
            List.take_take, Nat.min_eq_left hi_k.le]
        rwa [h1] at htake_j
      have he := evalDesc_failed_leftSibling (C := C) (N := N) hfe hi_u hgui
      exact ⟨De.uPath.take i ++ [false], De.leftSeeds.getD ((De.uPath.take i).count true) [],
        htake_u, he, hev_dl _ _ he (hprev i hi_k hgui)⟩
  obtain ⟨p, s, hpeq, he, hl⟩ := hpref_agree
  have hj_eq : j' = p ++ j'.drop (i + 1) := by rw [hpeq, List.take_append_drop]
  rw [hj_eq, evalDesc_append he, evalDesc_append hl]
  exact ⟨rfl, rfl⟩

/-- When `findFirstDiff` reports a disagreement, its reported root `diff.rp` has length at most `d`
and evaluates to distinct labels `diff.ae ≠ diff.al` under `De` and `Dl`. -/
private theorem findFirstDiff_found_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true)
    (hle : descStopLt Dl De = false) (hfound : (findFirstDiff C N De Dl).found = true) :
    let diff := findFirstDiff C N De Dl
    evalDesc C N De diff.rp = some diff.ae ∧
    evalDesc C N Dl diff.rp = some diff.al ∧
    diff.ae ≠ diff.al ∧ diff.rp.length ≤ d := by
  have hdom_l (p : List Bool) (he : (evalDesc C N De p).isSome = true) :
      ∃ al, evalDesc C N Dl p = some al :=
    Option.isSome_iff_exists.1 (isSome_evalDesc_of_descStopLt_false hle he)
  dsimp only
  unfold findFirstDiff at hfound ⊢
  cases hfe : De.isFailed
  · simp only [hfe, Bool.not_false, ↓reduceIte] at hfound ⊢
    have hneq : (De.rootSeed != (evalDesc C N Dl []).getD []) = true := by
      by_contra h
      have hf' : (De.rootSeed != (evalDesc C N Dl []).getD []) = false := Bool.eq_false_iff.2 h
      simp [hf'] at hfound
    have he : evalDesc C N De [] = some De.rootSeed := by simp [evalDesc, hfe, ggmEval_nil]
    obtain ⟨al, hal⟩ := hdom_l [] (by rw [he]; rfl)
    simp only [hneq, ↓reduceIte]
    exact ⟨he, by simp [hal], by simpa using hneq, Nat.zero_le d⟩
  · simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
    have hu_lt : De.uPath.length < d := by
      unfold HistreeDesc.wellFormed at hDe
      simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hDe
      exact hDe.1.1.1.1.2
    rcases rootDiffStep_iterate_spec C N De Dl De.uPath.length with
      ⟨hstf, _⟩ | ⟨hstf, k, hk, hgk, hrp, hae, hal, hne', _⟩
    · simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
      have hev_L : evalDesc C N De (De.uPath ++ [false]) = some De.vL :=
        evalDesc_failed_child hfe false
      have hev_R : evalDesc C N De (De.uPath ++ [true]) = some De.vR :=
        evalDesc_failed_child hfe true
      by_cases h1 : (De.vL != (evalDesc C N Dl (De.uPath ++ [false])).getD []) = true
      · simp only [h1, ↓reduceIte]
        obtain ⟨al, hal⟩ := hdom_l _ (by rw [hev_L]; rfl)
        exact ⟨hev_L, by rw [hal, Option.getD_some], by simpa using h1, by simp; omega⟩
      · have h1f : (De.vL != (evalDesc C N Dl (De.uPath ++ [false])).getD []) = false :=
          Bool.eq_false_iff.2 h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
        have h2 : (De.vR != (evalDesc C N Dl (De.uPath ++ [true])).getD []) = true := by
          by_contra h
          have h2f : (De.vR != (evalDesc C N Dl (De.uPath ++ [true])).getD []) = false :=
            Bool.eq_false_iff.2 h
          simp [h2f] at hfound
        simp only [h2, ↓reduceIte]
        obtain ⟨al, hal⟩ := hdom_l _ (by rw [hev_R]; rfl)
        exact ⟨hev_R, by rw [hal, Option.getD_some], by simpa using h2, by simp; omega⟩
    · simp only [hstf, ↓reduceIte]
      have hev_k := evalDesc_failed_leftSibling (C := C) (N := N) hfe hk hgk
      obtain ⟨al, hal_ev⟩ := hdom_l (De.uPath.take k ++ [false]) (by rw [hev_k]; rfl)
      rw [hrp, hae, hal, hrp, hal_ev, Option.getD_some]
      refine ⟨hev_k, rfl, ?_, by simp [Nat.min_eq_left hk.le]; omega⟩
      simpa only [hrp, hae, hal, hal_ev, Option.getD_some] using hne'

/-- Any `d`-bit word `j'` whose binary value lies between `p ++ 0...0` and `(p ++ [true]) ++ 0...0`
starts with `p ++ [false]`. -/
private theorem take_succ_eq_append_false_of_binaryValue_between {d : ℕ} {p j' : List Bool}
    (hp : p.length < d) (hj' : j'.length = d)
    (hge : ¬(BitString.binaryValue j' <
      BitString.binaryValue (p ++ List.replicate (d - p.length) false)))
    (hlt : BitString.binaryValue j' <
      BitString.binaryValue ((p ++ [true]) ++ List.replicate (d - (p ++ [true]).length) false)) :
    j'.take (p.length + 1) = p ++ [false] := by
  have hdl : (j'.drop p.length).length = d - p.length := by simp [hj']
  have hbv_j : BitString.binaryValue j' =
      BitString.binaryValue (j'.take p.length) * 2 ^ (d - p.length) +
      BitString.binaryValue (j'.drop p.length) := by
    conv_lhs => rw [← List.take_append_drop p.length j']
    rw [binaryValue_append, hdl]
  have hbv_0 : BitString.binaryValue (p ++ List.replicate (d - p.length) false) =
      BitString.binaryValue p * 2 ^ (d - p.length) := by
    rw [binaryValue_append, List.length_replicate]
    have hrz : BitString.binaryValue (List.replicate (d - p.length) false) = 0 := by
      simpa [BitString.binaryValue] using
        BitString.binaryValue_replicate_false_append (d - p.length) []
    rw [hrz, Nat.add_zero]
  have hbv_1 : BitString.binaryValue
      ((p ++ [true]) ++ List.replicate (d - (p ++ [true]).length) false) =
      BitString.binaryValue p * 2 ^ (d - p.length) + 2 ^ (d - (p.length + 1)) := by
    rw [binaryValue_append, BitString.binaryValue_snoc, Bool.toNat_true,
      List.length_append, List.length_singleton, List.length_replicate]
    have hrz : BitString.binaryValue (List.replicate (d - (p.length + 1)) false) = 0 := by
      simpa [BitString.binaryValue] using
        BitString.binaryValue_replicate_false_append (d - (p.length + 1)) []
    rw [hrz, Nat.add_zero, Nat.add_mul, Nat.one_mul,
      show d - p.length = (d - (p.length + 1)) + 1 by omega, pow_succ]
    ring
  have hdt_lt := BitString.binaryValue_lt_two_pow (j'.drop p.length)
  rw [hdl] at hdt_lt
  have htk_eq_val : BitString.binaryValue (j'.take p.length) = BitString.binaryValue p := by
    have hpos : 0 < 2 ^ (d - p.length) := Nat.two_pow_pos _
    have h1 : BitString.binaryValue p * 2 ^ (d - p.length) ≤
        BitString.binaryValue (j'.take p.length) * 2 ^ (d - p.length) +
        BitString.binaryValue (j'.drop p.length) := by omega
    have h2 : BitString.binaryValue (j'.take p.length) * 2 ^ (d - p.length) +
        BitString.binaryValue (j'.drop p.length) <
        (BitString.binaryValue p + 1) * 2 ^ (d - p.length) := by
      have hpow : 2 ^ (d - (p.length + 1)) ≤ 2 ^ (d - p.length) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hbv_1] at hlt
      nlinarith
    nlinarith
  have htk_eq : j'.take p.length = p :=
    BitString.binaryValue_injective_of_length_eq (by simp [hj', hp.le]) htk_eq_val
  have hbit_f : j'[p.length]'(by omega) = false := by
    have hdcons : j'.drop p.length = j'[p.length]'(by omega) :: j'.drop (p.length + 1) :=
      List.drop_eq_getElem_cons (by omega)
    cases hb : j'[p.length]'(by omega)
    · rfl
    · exfalso
      rw [hb] at hdcons
      have hval_d : 2 ^ (d - (p.length + 1)) ≤ BitString.binaryValue (j'.drop p.length) := by
        have hlen' : (j'.drop (p.length + 1)).length = d - (p.length + 1) := by simp [hj']
        have hcons_app : (true :: j'.drop (p.length + 1)) = [true] ++ j'.drop (p.length + 1) := rfl
        rw [hdcons, hcons_app, binaryValue_append, hlen']
        simp [BitString.binaryValue]
      rw [hbv_j, htk_eq_val, hbv_1] at hlt
      omega
  rw [List.take_add_one, htk_eq, List.getElem?_eq_getElem (by omega), hbit_f]
  rfl

/-- Descent-loop invariant for `selectDesc`: after `m` steps starting from a disagreeing root `rp`,
either a colliding preimage was found (with `pickEarly = decide (De = D*)`), or the cursor has
advanced to depth `min d (rp.length + m)` maintaining distinct labels and exact agreement with `f`
on all strictly earlier leaves. -/
private theorem descentStep_iterate_honest {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hne : De ≠ Dl)
    (hor : De = canonicalHistreeDesc C N d f ∨ Dl = canonicalHistreeDesc C N d f)
    {rp ae al : List Bool} (hrp : rp.length ≤ d)
    (he0 : evalDesc C N De rp = some ae) (hl0 : evalDesc C N Dl rp = some al) (hne0 : ae ≠ al)
    (hleft0 : ∀ j' : List Bool, j'.length = d →
      BitString.binaryValue j' <
        BitString.binaryValue (rp ++ List.replicate (d - rp.length) false) →
      (evalDesc C N De j').getD [] = f j') (m : ℕ) :
    let st := (descentStep C N d)^[m] ⟨false, false, rp, ae, al⟩
    (st.done = true → st.pickEarly = decide (De = canonicalHistreeDesc C N d f)) ∧
    (st.done = false →
      st.cur.length = min d (rp.length + m) ∧
      evalDesc C N De st.cur = some st.ve ∧
      evalDesc C N Dl st.cur = some st.vl ∧
      st.ve ≠ st.vl ∧
      ∀ j' : List Bool, j'.length = d →
        BitString.binaryValue j' <
          BitString.binaryValue (st.cur ++ List.replicate (d - st.cur.length) false) →
        (evalDesc C N De j').getD [] = f j') := by
  set Dstar := canonicalHistreeDesc C N d f
  induction m with
  | zero =>
    refine ⟨fun h => Bool.noConfusion h, fun _ =>
      ⟨by simp [Nat.min_eq_right hrp], he0, hl0, hne0, hleft0⟩⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set st := (descentStep C N d)^[m] ⟨false, false, rp, ae, al⟩
    unfold descentStep
    cases hdone : st.done
    · obtain ⟨hclen, he, hl, hvne, hleft⟩ := ih.2 hdone
      by_cases hle_d : d ≤ st.cur.length
      · simp only [hle_d, decide_true, Bool.false_or, ↓reduceIte]
        exact ⟨fun h => Bool.noConfusion (hdone.symm.trans h),
          fun _ => ⟨by omega, he, hl, hvne, hleft⟩⟩
      · simp only [hle_d, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have hclt : st.cur.length < d := by omega
        have hve_len : st.ve.length = N := length_of_evalDesc_eq_some hDe he
        have hvl_len : st.vl.length = N := length_of_evalDesc_eq_some hDl hl
        by_cases hy_eq : clampOut C N st.ve = clampOut C N st.vl
        · simp only [hy_eq, beq_self_eq_true, ↓reduceIte]
          refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
          rw [clampOut_eq (hC st.ve hve_len), clampOut_eq (hC st.vl hvl_len)] at hy_eq
          have hbv_ne : BitString.binaryValue st.ve ≠ BitString.binaryValue st.vl := fun h =>
            hvne (BitString.binaryValue_injective_of_length_eq (hve_len.trans hvl_len.symm) h)
          rcases hor with rfl | rfl
          · have hmin := (canonicalHistreeDesc_evalDesc_spec hC hf hclt.le he).2 hclt
              st.vl hvl_len hy_eq.symm
            rw [decide_eq_true rfl,
              (wordLt_iff_binaryValue_lt (hve_len.trans hvl_len.symm)).2 (by omega)]
          · have hmin := (canonicalHistreeDesc_evalDesc_spec hC hf hclt.le hl).2 hclt
              st.ve hve_len hy_eq
            rw [decide_eq_false hne]
            exact Bool.eq_false_iff.2 fun hw =>
              (by omega : ¬BitString.binaryValue st.ve < BitString.binaryValue st.vl)
                ((wordLt_iff_binaryValue_lt (hve_len.trans hvl_len.symm)).1 hw)
        · simp only [beq_eq_false_iff_ne.2 hy_eq, Bool.false_eq_true, ↓reduceIte]
          have heL : evalDesc C N De (st.cur ++ [false]) = some ((clampOut C N st.ve).take N) := by
            simpa [ggmEval, ggmStep] using evalDesc_append he [false]
          have hlL : evalDesc C N Dl (st.cur ++ [false]) = some ((clampOut C N st.vl).take N) := by
            simpa [ggmEval, ggmStep] using evalDesc_append hl [false]
          by_cases hLne : (clampOut C N st.ve).take N ≠ (clampOut C N st.vl).take N
          · simp only [bne_iff_ne.2 hLne, ↓reduceIte]
            refine ⟨fun h => Bool.noConfusion h, fun _ =>
              ⟨by simp; omega, heL, hlL, hLne, fun j' hj' hlt => ?_⟩⟩
            apply hleft j' hj'
            have heq_pad : (st.cur ++ [false]) ++
                List.replicate (d - (st.cur ++ [false]).length) false =
                st.cur ++ List.replicate (d - st.cur.length) false := by
              simp only [List.length_append, List.length_singleton, List.append_assoc,
                List.singleton_append]
              congr 1
              rw [show d - st.cur.length = (d - (st.cur.length + 1)) + 1 by omega,
                List.replicate_succ]
            rwa [heq_pad] at hlt
          · push Not at hLne
            have hbf : ((clampOut C N st.ve).take N != (clampOut C N st.vl).take N) = false := by
              rw [hLne, bne_self_eq_false]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have hRne : (clampOut C N st.ve).drop N ≠ (clampOut C N st.vl).drop N := fun hR =>
              hy_eq (by rw [← List.take_append_drop N (clampOut C N st.ve),
                ← List.take_append_drop N (clampOut C N st.vl), hLne, hR])
            refine ⟨False.elim, fun _ =>
              ⟨by simp; omega, by simpa [ggmEval, ggmStep] using evalDesc_append he [true],
                by simpa [ggmEval, ggmStep] using evalDesc_append hl [true], hRne,
                fun j' hj' hlt => ?_⟩⟩
            by_cases hlt0 : BitString.binaryValue j' <
                BitString.binaryValue (st.cur ++ List.replicate (d - st.cur.length) false)
            · exact hleft j' hj' hlt0
            · have hpref_L := take_succ_eq_append_false_of_binaryValue_between hclt hj' hlt0 hlt
              have hj_eq : j' = (st.cur ++ [false]) ++ j'.drop (st.cur.length + 1) := by
                rw [← hpref_L, List.take_append_drop]
              have hej : evalDesc C N De j' =
                  some (ggmEval C N ((clampOut C N st.ve).take N)
                    (j'.drop (st.cur.length + 1))) := by
                conv_lhs => rw [hj_eq]
                exact evalDesc_append heL _
              have hlj : evalDesc C N Dl j' =
                  some (ggmEval C N ((clampOut C N st.ve).take N)
                    (j'.drop (st.cur.length + 1))) := by
                conv_lhs => rw [hj_eq]
                rw [evalDesc_append hlL, hLne]
              have hstar : evalDesc C N Dstar j' =
                  some (ggmEval C N ((clampOut C N st.ve).take N) (j'.drop (st.cur.length + 1))) :=
                hor.elim (fun h => h ▸ hej) (fun h => h ▸ hlj)
              have hcan := (canonicalHistreeDesc_evalDesc_spec hC hf hj'.le hstar).1
              simp only [hj', Nat.sub_self, buildSubtree, Sum.inl.injEq] at hcan
              rw [hej, Option.getD_some, hcan]
    · simp only [Bool.true_or, ↓reduceIte]
      exact ⟨ih.1, fun h => Bool.noConfusion (hdone.symm.trans h)⟩

private theorem selectDesc_inner_honest {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {resolveLeaf : List Bool → List Bool → List Bool → HistreeDesc → Bool}
    (hres : ∀ (j a₁ a₂ : List Bool) (De : HistreeDesc),
      j.length = d → a₁.length = N → a₂.length = N → a₁ ≠ a₂ → (a₁ = f j ∨ a₂ = f j) →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        (evalDesc C N De j').getD [] = f j') →
      resolveLeaf j a₁ a₂ De = decide (a₁ = f j))
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hne : De ≠ Dl) (hle : descStopLt Dl De = false)
    (hor : De = canonicalHistreeDesc C N d f ∨ Dl = canonicalHistreeDesc C N d f) :
    (let diff := findFirstDiff C N De Dl
      let pickEarly : Bool :=
        if !diff.found then false
        else
          let final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
          if final.done then final.pickEarly
          else resolveLeaf final.cur final.ve final.vl De
      if pickEarly then De else Dl) = canonicalHistreeDesc C N d f := by
  set Dstar := canonicalHistreeDesc C N d f
  have hleaf_star (j v : List Bool) (hj : j.length = d) (hv : evalDesc C N Dstar j = some v) :
      v = f j := by
    have h := (canonicalHistreeDesc_evalDesc_spec hC hf hj.le hv).1
    simp only [hj, Nat.sub_self, buildSubtree, Sum.inl.injEq] at h
    exact h.symm
  dsimp only
  set diff := findFirstDiff C N De Dl
  cases hfound : diff.found
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hfe, b, hblen, hCb⟩ := exists_preimage_of_no_diff hC hDe hDl hne hle hfound
    rcases hor with rfl | rfl
    · exact absurd hCb (canonicalHistreeDesc_failed_not_in_range hf hfe b hblen)
    · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hdiff_props := findFirstDiff_found_spec (C := C) (N := N) hDe hle hfound
    have hleft_init : ∀ j' : List Bool, j'.length = d →
        BitString.binaryValue j' <
          BitString.binaryValue (diff.rp ++ List.replicate (d - diff.rp.length) false) →
        (evalDesc C N De j').getD [] = f j' := by
      intro j' hj' hlt
      obtain ⟨heq, hsome⟩ := evalDesc_eq_left_of_first_diff hle hfound hdiff_props j' hj' hlt
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      have hv_star : evalDesc C N Dstar j' = some v :=
        hor.elim (fun h => h ▸ hv) (fun h => h ▸ heq.symm.trans hv)
      rw [hv, Option.getD_some, hleaf_star j' v hj' hv_star]
    set final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
    obtain ⟨hdone_true, hdone_false⟩ := descentStep_iterate_honest hC hf hDe hDl hne hor
      hdiff_props.2.2.2 hdiff_props.1 hdiff_props.2.1 hdiff_props.2.2.1 hleft_init d
    cases hfd : final.done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hclen, he, hl, hvne, hleft⟩ := hdone_false hfd
      have hcd : final.cur.length = d := by
        dsimp only [final] at hclen ⊢
        rw [hclen, Nat.min_eq_left (Nat.le_add_left d diff.rp.length)]
      have hv_eq_f : final.ve = f final.cur ∨ final.vl = f final.cur :=
        hor.elim (fun h => Or.inl (hleaf_star _ _ hcd (h ▸ he)))
          (fun h => Or.inr (hleaf_star _ _ hcd (h ▸ hl)))
      have hleft' : ∀ j' : List Bool, j'.length = d →
          BitString.binaryValue j' < BitString.binaryValue final.cur →
          (evalDesc C N De j').getD [] = f j' := fun j' hj' hlt => by
        apply hleft j' hj'
        have hsub0 : d - final.cur.length = 0 := by omega
        change BitString.binaryValue j' <
          BitString.binaryValue (final.cur ++ List.replicate (d - final.cur.length) false)
        rw [hsub0, List.replicate_zero, List.append_nil]
        exact hlt
      rw [hres final.cur final.ve final.vl De hcd (length_of_evalDesc_eq_some hDe he)
        (length_of_evalDesc_eq_some hDl hl) hvne hv_eq_f hleft']
      rcases hor with hDe_star | hDl_star
      · have he_star : evalDesc C N Dstar final.cur = some final.ve := by
          rw [← hDe_star]
          exact he
        have hve_f : final.ve = f final.cur := hleaf_star _ _ hcd he_star
        simp only [hve_f, decide_true, ↓reduceIte, hDe_star]
      · have hl_star : evalDesc C N Dstar final.cur = some final.vl := by
          rw [← hDl_star]
          exact hl
        have hve_ne_f : final.ve ≠ f final.cur := (hleaf_star _ _ hcd hl_star) ▸ hvne
        simp only [hve_ne_f, decide_false, Bool.false_eq_true, ↓reduceIte, hDl_star]
    · simp only [↓reduceIte]
      rw [hdone_true hfd]
      change (if decide (De = Dstar) then De else Dl) = Dstar
      rcases hor with hDe_star | hDl_star
      · simp only [hDe_star, decide_true, ↓reduceIte]
      · have hne' : De ≠ Dstar := hDl_star ▸ hne
        simp only [decide_eq_false hne', Bool.false_eq_true, ↓reduceIte, hDl_star]

/-- **Master soundness of `selectDesc`** [Li2024]: if `resolveLeaf` identifies the
honest value `f j` whenever `evalDesc C N De` agrees with `f` on all strictly lex-earlier leaves,
then `selectDesc` selects `D* := canonicalHistreeDesc C N d f` against every challenger `D'`. -/
theorem selectDesc_honest {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {resolveLeaf : List Bool → List Bool → List Bool → HistreeDesc → Bool}
    (hres : ∀ (j a₁ a₂ : List Bool) (De : HistreeDesc),
      j.length = d → a₁.length = N → a₂.length = N → a₁ ≠ a₂ → (a₁ = f j ∨ a₂ = f j) →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        (evalDesc C N De j').getD [] = f j') →
      resolveLeaf j a₁ a₂ De = decide (a₁ = f j))
    (D' : HistreeDesc) :
    let Dstar := canonicalHistreeDesc C N d f
    selectDesc C N d resolveLeaf Dstar D' = Dstar ∧
    selectDesc C N d resolveLeaf D' Dstar = Dstar := by
  intro Dstar
  have hwfStar : Dstar.wellFormed N d = true := canonicalHistreeDesc_wellFormed hf
  have hsym (D₁ D₂ : HistreeDesc) (hor : D₁ = Dstar ∨ D₂ = Dstar) :
      selectDesc C N d resolveLeaf D₁ D₂ = Dstar := by
    unfold selectDesc
    by_cases hw1 : D₁.wellFormed N d = true
    · simp only [hw1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hw2 : D₂.wellFormed N d = true
      · simp only [hw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : D₁ = D₂
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          rcases hor with rfl | rfl <;> rfl
        · simp only [beq_eq_false_iff_ne.2 heq, Bool.false_eq_true, ↓reduceIte]
          by_cases hsw : descStopLt D₂ D₁ = true
          · simp only [hsw, ↓reduceIte]
            have hle : descStopLt D₁ D₂ = false := by
              unfold descStopLt at hsw ⊢
              cases h1 : D₁.isFailed <;> cases h2 : D₂.isFailed <;>
                simp only [h1, h2, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
                  Bool.true_or, Bool.false_or, Bool.false_eq_true] at hsw ⊢
              exact postOrderLt_asymm hsw
            exact selectDesc_inner_honest hC hf hres hw2 hw1 (Ne.symm heq) hle hor.symm
          · have hle : descStopLt D₂ D₁ = false := Bool.eq_false_iff.2 hsw
            simp only [hle, Bool.false_eq_true, ↓reduceIte]
            exact selectDesc_inner_honest hC hf hres hw1 hw2 heq hle hor
      · have hw2f : D₂.wellFormed N d = false := Bool.eq_false_iff.2 hw2
        simp only [hw2f, Bool.not_false, ↓reduceIte]
        rcases hor with rfl | rfl
        · rfl
        · exact absurd hwfStar hw2
    · have hw1f : D₁.wellFormed N d = false := Bool.eq_false_iff.2 hw1
      simp only [hw1f, Bool.not_false, ↓reduceIte]
      rcases hor with rfl | rfl
      · exact absurd hwfStar hw1
      · rfl
  exact ⟨hsym Dstar D' (Or.inl rfl), hsym D' Dstar (Or.inr rfl)⟩

/-! ### Polynomial-time certificates for `decodeDesc`, `ggmEval`, `evalDesc`, and `selectDesc` -/


private theorem computableInPolyTime_wellFormed {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ} {D : γ → HistreeDesc}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD : ComputableInPolyTime D encIn encHistreeDesc) :
    ComputableInPolyTime (fun a => (D a).wellFormed (N a) (d a)) encIn encBool := by
  unfold HistreeDesc.wellFormed
  fun_prop

/-- `decodeDesc N d w` is computable in polynomial time (with `N, d` in unary). -/
@[fun_prop]
theorem computableInPolyTime_decodeDesc {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ} {w : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeDesc (N a) (d a) (w a)) encIn encHistreeDesc := by
  unfold decodeDesc HistreeDesc.inRange HistreeDesc.failed
  fun_prop

/-- `clampOut` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_clampOut {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {N : γ → ℕ} {v : γ → List Bool} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hv : ComputableInPolyTime v encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => clampOut (C (par a)) (N a) (v a)) encIn encBits := by
  unfold clampOut
  have hCv : ComputableInPolyTime (fun a => C (par a) (v a)) encIn encBits :=
    hC.comp (hpar.prod hv)
  fun_prop

/-- `ggmEval` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_ggmEval {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {N : γ → ℕ} {seed path : γ → List Bool} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits)
    (hpath : ComputableInPolyTime path encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => ggmEval (C (par a)) (N a) (seed a) (path a)) encIn encBits := by
  unfold ggmEval
  have hstep : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × Bool => ggmStep (C p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encP encUnary) encBits) encBool) encBits := by
    let encS := encProd (encProd (encProd encP encUnary) encBits) encBool
    unfold ggmStep
    have hcl := computableInPolyTime_clampOut (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × List Bool) × Bool => p.1.1.1)
      (N := fun p => p.1.1.2) (v := fun p => p.1.2) (by fun_prop) (by fun_prop) (by fun_prop) hC
    fun_prop
  have hB : PolyBounded (fun a => (encIn a).length) (fun a => (seed a).length + N a) := by
    have h1 := hseed.polyBounded_length
    have h2 := hN.polyBounded
    exact h1.add h2
  refine ComputableInPolyTime.foldlWith (encA := encBool) (encL := encBits)
    (encP := encProd encP encUnary) (par := fun a => (par a, N a))
    (list := path) (init := seed) (step := fun q v b => ggmStep (C q.1) q.2 v b)
    (hpar.prod hN) hpath hseed hstep hB fun a i _ => ?_
  rw [encBits_apply]
  induction ((path a).take i) using List.reverseRecOn with
  | nil => simp
  | append_singleton pref b _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [length_ggmStep]
    omega

/-- `postOrderLt` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_postOrderLt {γ : Type} {encIn : γ ↪ List Bool}
    {p₁ p₂ : γ → List Bool}
    (hp₁ : ComputableInPolyTime p₁ encIn encBits)
    (hp₂ : ComputableInPolyTime p₂ encIn encBits) :
    ComputableInPolyTime (fun a => postOrderLt (p₁ a) (p₂ a)) encIn encBool := by
  unfold postOrderLt
  fun_prop

/-- `evalDesc` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_evalDesc {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {N : γ → ℕ} {D : γ → HistreeDesc} {node : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hD : ComputableInPolyTime D encIn encHistreeDesc)
    (hnode : ComputableInPolyTime node encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => evalDesc (C (par a)) (N a) (D a) (node a))
      encIn (encOption encBits) := by
  have hggm_root := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).rootSeed) encIn encBits) hnode hC
  have hggm_vL := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).vL) encIn encBits)
    (by fun_prop : ComputableInPolyTime (fun a => (node a).drop ((D a).uPath.length + 1))
      encIn encBits) hC
  have hggm_vR := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).vR) encIn encBits)
    (by fun_prop : ComputableInPolyTime (fun a => (node a).drop ((D a).uPath.length + 1))
      encIn encBits) hC
  -- `evalLeftStep` loop via `iterateWith`
  let encPar := encProd (encProd encP encUnary) (encProd encHistreeDesc encBits)
  have hstep : ComputableInPolyTime
      (fun p : ((π × ℕ) × (HistreeDesc × List Bool)) × EvalScanState =>
        evalLeftStep (C p.1.1.1) p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd encPar encEvalScanState) encEvalScanState := by
    let encS := encProd encPar encEvalScanState
    unfold evalLeftStep
    have hggm_k := computableInPolyTime_ggmEval (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × (HistreeDesc × List Bool)) × EvalScanState => p.1.1.1)
      (N := fun p => p.1.1.2)
      (seed := fun p => p.1.2.1.leftSeeds.getD ((p.1.2.1.uPath.take p.2.step).count true) [])
      (path := fun p => p.1.2.2.drop (p.2.step + 1))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    have hfound : ComputableInPolyTime
        (fun p : ((π × ℕ) × (HistreeDesc × List Bool)) × EvalScanState => p.2.found)
        encS (encOption encBits) := by fun_prop
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))
  have hloop : ComputableInPolyTime
      (fun a => (evalLeftStep (C (par a)) (N a) (D a) (node a))^[((D a).uPath.length)] ⟨0, none⟩)
      encIn encEvalScanState := by
    let B : γ → ℕ := fun a =>
      2 * (D a).uPath.length + 1 + (1 + (encHistreeDesc (D a)).length + N a + 2)
    have hB : PolyBounded (fun a => (encIn a).length) B := by
      have h1 : PolyBounded (fun a => (encIn a).length) (fun a => (D a).uPath.length) :=
        (by fun_prop : ComputableInPolyTime (fun a => (D a).uPath.length)
          encIn encUnary).polyBounded
      have h2 := hD.polyBounded_length
      have h3 := hN.polyBounded
      dsimp only [B]
      exact (((PolyBounded.const 2).mul h1).add (PolyBounded.const 1)).add
        ((((PolyBounded.const 1).add h2).add h3).add (PolyBounded.const 2))
    refine ComputableInPolyTime.iterateWith (encPar := encPar) (encState := encEvalScanState)
      (par := fun a => ((par a, N a), (D a, node a)))
      (count := fun a => (D a).uPath.length) (init := fun _ => ⟨0, none⟩)
      (step := fun q st => evalLeftStep (C q.1.1) q.1.2 q.2.1 q.2.2 st)
      ((hpar.prod hN).prod (hD.prod hnode)) (by fun_prop) (by fun_prop) hstep hB fun a i hi => ?_
    have hst_step := evalLeftStep_iterate_step (C (par a)) (N a) (D a) (node a) i ⟨0, none⟩
    have hfound_len : ∀ v, ((evalLeftStep (C (par a)) (N a) (D a) (node a))^[i]
        ⟨0, none⟩).found = some v → v.length ≤ (encHistreeDesc (D a)).length + N a := by
      intro v hv
      rcases evalLeftStep_iterate_spec (C (par a)) (N a) (D a) (node a) i hi with
        ⟨hnone, _⟩ | ⟨k, _, _, _, hsome⟩
      · rw [hnone] at hv; cases hv
      · rw [hsome, Option.some.injEq] at hv
        rw [← hv]
        induction ((node a).drop (k + 1)) using List.reverseRecOn with
        | nil =>
          rw [ggmEval_nil]
          have hget_le := length_getD_leftSeeds_le_encHistreeDesc (D a)
            (((D a).uPath.take k).count true)
          omega
        | append_singleton pref last _ =>
          rw [ggmEval, List.foldl_append, List.foldl_cons, List.foldl_nil, length_ggmStep]
          omega
    simp only [encEvalScanState_apply, length_encProd, encUnary_apply,
      List.length_replicate, B]
    have hst_step' : ((fun st => evalLeftStep (C (par a)) (N a) (D a) (node a) st)^[i]
        ⟨0, none⟩).step = i := by simpa using hst_step
    rw [hst_step']
    cases hf : ((fun st => evalLeftStep (C (par a)) (N a) (D a) (node a) st)^[i]
        ⟨0, none⟩).found with
    | none =>
      simp only [encOption_none, List.length_nil]
      omega
    | some v =>
      have hv := hfound_len v hf
      simp only [encOption_some, List.length_cons, encBits_apply]
      omega
  unfold evalDesc
  have hlf : ComputableInPolyTime
      (fun a => ((evalLeftStep (C (par a)) (N a) (D a) (node a))^[((D a).uPath.length)]
        ⟨0, none⟩).found) encIn (encOption encBits) := by fun_prop
  exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite' (by fun_prop) hlf (by fun_prop))

private theorem rootDiffStep_iterate_found_false (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ)
    (hf : ((rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).found = false) :
    ((rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).rp = [] ∧
    ((rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).ae = [] ∧
    ((rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).al = [] := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ihm =>
    rw [Function.iterate_succ_apply'] at hf ⊢
    set st := (rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
    unfold rootDiffStep at hf ⊢
    dsimp only at hf ⊢
    by_cases h1 : st.found = true
    · simp only [h1, ↓reduceIte] at hf
      exact Bool.noConfusion hf
    · have h1f : st.found = false := Bool.eq_false_iff.2 h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      by_cases h2 : De.uPath.getD st.step false = true
      · simp only [h2, ↓reduceIte] at hf ⊢
        by_cases h3 : (De.leftSeeds.getD ((De.uPath.take st.step).count true) [] !=
            (evalDesc C N Dl (De.uPath.take st.step ++ [false])).getD []) = true
        · simp only [h3, ↓reduceIte] at hf
          exact Bool.noConfusion hf
        · have h3f : (De.leftSeeds.getD ((De.uPath.take st.step).count true) [] !=
              (evalDesc C N Dl (De.uPath.take st.step ++ [false])).getD []) = false :=
            Bool.eq_false_iff.2 h3
          simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          exact ihm h1f
      · have h2f : De.uPath.getD st.step false = false := Bool.eq_false_iff.2 h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact ihm h1f

private theorem computableInPolyTime_findFirstDiff {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {De Dl : γ → HistreeDesc}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hDe : ComputableInPolyTime De encIn encHistreeDesc)
    (hDl : ComputableInPolyTime Dl encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => findFirstDiff (C (par a)) (N a) (De a) (Dl a))
      encIn encRootDiffState := by
  let encParDiff := encProd (encProd encP encUnary) (encProd encHistreeDesc encHistreeDesc)
  have hdiff_step : ComputableInPolyTime
      (fun p : ((π × ℕ) × (HistreeDesc × HistreeDesc)) × RootDiffState =>
        rootDiffStep (C p.1.1.1) p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd encParDiff encRootDiffState) encRootDiffState := by
    let encS := encProd encParDiff encRootDiffState
    unfold rootDiffStep
    have hev := computableInPolyTime_evalDesc (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × (HistreeDesc × HistreeDesc)) × RootDiffState => p.1.1.1)
      (N := fun p => p.1.1.2) (D := fun p => p.1.2.2)
      (node := fun p => p.1.2.1.uPath.take p.2.step ++ [false])
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))
        (by fun_prop))
  have hdiff_loop : ComputableInPolyTime
      (fun a => (rootDiffStep (C (par a)) (N a) (De a) (Dl a))^[(De a).uPath.length]
        ⟨0, false, [], [], []⟩) encIn encRootDiffState := by
    let B : γ → ℕ := fun a =>
      16 * ((De a).uPath.length + (encHistreeDesc (De a)).length +
        (encHistreeDesc (Dl a)).length + N a + 4)
    have hB : PolyBounded (fun a => (encIn a).length) B := by
      have h1 := (by fun_prop : ComputableInPolyTime (fun a => (De a).uPath.length)
        encIn encUnary).polyBounded
      exact (PolyBounded.const 16).mul
        ((((h1.add hDe.polyBounded_length).add hDl.polyBounded_length).add hN.polyBounded).add
          (PolyBounded.const 4))
    refine ComputableInPolyTime.iterateWith (encPar := encParDiff) (encState := encRootDiffState)
      (par := fun a => ((par a, N a), (De a, Dl a)))
      (count := fun a => (De a).uPath.length) (init := fun _ => ⟨0, false, [], [], []⟩)
      (step := fun q st => rootDiffStep (C q.1.1) q.1.2 q.2.1 q.2.2 st)
      ((hpar.prod hN).prod (hDe.prod hDl)) (by fun_prop) (by fun_prop) hdiff_step hB
      fun a i hi => ?_
    have hst_step : ((fun st => rootDiffStep (C (par a)) (N a) (De a) (Dl a) st)^[i]
        ⟨0, false, [], [], []⟩).step = i := by
      simpa using rootDiffStep_iterate_step (C (par a)) (N a) (De a) (Dl a) i ⟨0, false, [], [], []⟩
    have hlen_eval (node : List Bool) :
        ((evalDesc (C (par a)) (N a) (Dl a) node).getD []).length ≤
          N a + (encHistreeDesc (Dl a)).length := by
      cases hv : evalDesc (C (par a)) (N a) (Dl a) node with
      | none => simp
      | some v =>
        rw [Option.getD_some]
        exact length_of_evalDesc_eq_some_le hv
    have hfields :
        let st := (fun st => rootDiffStep (C (par a)) (N a) (De a) (Dl a) st)^[i]
          ⟨0, false, [], [], []⟩
        st.rp.length ≤ (De a).uPath.length + 1 ∧
        st.ae.length ≤ (encHistreeDesc (De a)).length ∧
        st.al.length ≤ N a + (encHistreeDesc (Dl a)).length := by
      rcases rootDiffStep_iterate_spec (C (par a)) (N a) (De a) (Dl a) i with
        ⟨hf, _⟩ | ⟨_, k, _, _, hrp, hae, hal, _, _⟩
      · obtain ⟨h1, h2, h3⟩ := rootDiffStep_iterate_found_false (C (par a)) (N a) (De a) (Dl a) i hf
        change _ ∧ _ ∧ _
        rw [h1, h2, h3]
        simp
      · change _ ∧ _ ∧ _
        exact ⟨by rw [hrp]; simp,
          hae ▸ length_getD_leftSeeds_le_encHistreeDesc (De a) (((De a).uPath.take k).count true),
          by rw [hal]; exact hlen_eval _⟩
    dsimp only at hfields
    obtain ⟨hrp_le, hae_le, hal_le⟩ := hfields
    simp only [encRootDiffState_apply, length_encProd, encUnary_apply, encBool_apply,
      encBits_apply, List.length_replicate, List.length_singleton, hst_step, B]
    omega
  unfold findFirstDiff
  have hev0 := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (ComputableInPolyTime.const []) hC
  have hevL := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (De a).uPath ++ [false]) encIn encBits) hC
  have hevR := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (De a).uPath ++ [true]) encIn encBits) hC
  exact ComputableInPolyTime.ite' (by fun_prop)
    (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))
    (ComputableInPolyTime.ite' (by fun_prop) hdiff_loop
      (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))))

private theorem computableInPolyTime_descentIterate {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N d : γ → ℕ} {diffFn : γ → RootDiffState}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hdiff : ComputableInPolyTime diffFn encIn encRootDiffState)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime
      (fun a => (descentStep (C (par a)) (N a) (d a))^[d a]
        ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩)
      encIn encDescentState := by
  let encParDesc := encProd encP (encProd encUnary encUnary)
  have hdesc_step : ComputableInPolyTime
      (fun p : (π × (ℕ × ℕ)) × DescentState => descentStep (C p.1.1) p.1.2.1 p.1.2.2 p.2)
      (encProd encParDesc encDescentState) encDescentState := by
    let encS := encProd encParDesc encDescentState
    unfold descentStep
    have hcl_e := computableInPolyTime_clampOut (encIn := encS) (encP := encP) (C := C)
      (par := fun p : (π × (ℕ × ℕ)) × DescentState => p.1.1)
      (N := fun p => p.1.2.1) (v := fun p => p.2.ve) (by fun_prop) (by fun_prop) (by fun_prop) hC
    have hcl_l := computableInPolyTime_clampOut (encIn := encS) (encP := encP) (C := C)
      (par := fun p : (π × (ℕ × ℕ)) × DescentState => p.1.1)
      (N := fun p => p.1.2.1) (v := fun p => p.2.vl) (by fun_prop) (by fun_prop) (by fun_prop) hC
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)))
  let B : γ → ℕ := fun a => 16 * ((encRootDiffState (diffFn a)).length + d a + N a + 4)
  have hB : PolyBounded (fun a => (encIn a).length) B :=
    (PolyBounded.const 16).mul
      (((hdiff.polyBounded_length.add hd.polyBounded).add hN.polyBounded).add (PolyBounded.const 4))
  refine ComputableInPolyTime.iterateWith (encPar := encParDesc) (encState := encDescentState)
    (par := fun a => (par a, (N a, d a))) (count := d)
    (init := fun a => ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩)
    (step := fun q st => descentStep (C q.1) q.2.1 q.2.2 st)
    (hpar.prod (hN.prod hd)) hd (by fun_prop) hdesc_step hB fun a i hi => ?_
  set diff := diffFn a
  have hbounds : ∀ m,
      let st := (fun st => descentStep (C (par a)) (N a) (d a) st)^[m]
        ⟨false, false, diff.rp, diff.ae, diff.al⟩
      st.cur.length ≤ diff.rp.length + m ∧
      st.ve.length ≤ max diff.ae.length (N a) ∧
      st.vl.length ≤ max diff.al.length (N a) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      dsimp only at ihm ⊢
      rw [Function.iterate_succ_apply']
      set st := (fun st => descentStep (C (par a)) (N a) (d a) st)^[m]
        ⟨false, false, diff.rp, diff.ae, diff.al⟩
      unfold descentStep
      dsimp only
      split_ifs
      · exact ⟨by omega, ihm.2.1, ihm.2.2⟩
      · exact ⟨by dsimp only; omega, ihm.2.1, ihm.2.2⟩
      · refine ⟨by simp; omega, ?_, ?_⟩
        · simp only [List.length_take, length_clampOut]
          omega
        · simp only [List.length_take, length_clampOut]
          omega
      · refine ⟨by simp; omega, ?_, ?_⟩
        · simp only [List.length_drop, length_clampOut]
          omega
        · simp only [List.length_drop, length_clampOut]
          omega
  obtain ⟨hcur_le, hve_le, hvl_le⟩ := hbounds i
  have hrd : diff.rp.length + diff.ae.length + diff.al.length ≤
      (encRootDiffState (diffFn a)).length := by
    dsimp only [diff]
    simp only [encRootDiffState_apply, length_encProd, encBits_apply]
    omega
  simp only [encDescentState_apply, length_encProd, encBool_apply, encBits_apply,
    List.length_singleton, B]
  omega

/-- `selectDesc` is computable in polynomial time when `C` and `resolveLeaf` are. -/
theorem computableInPolyTime_selectDesc {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N d : γ → ℕ} {D₁ D₂ : γ → HistreeDesc}
    {C : π → List Bool → List Bool}
    {resolveLeaf : π → List Bool → List Bool → List Bool → HistreeDesc → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD₁ : ComputableInPolyTime D₁ encIn encHistreeDesc)
    (hD₂ : ComputableInPolyTime D₂ encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits)
    (hres : ComputableInPolyTime
      (fun p : π × (List Bool × (List Bool × (List Bool × HistreeDesc))) =>
        resolveLeaf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encP (encProd encBits (encProd encBits (encProd encBits encHistreeDesc)))) encBool) :
    ComputableInPolyTime (fun a => selectDesc (C (par a)) (N a) (d a)
      (resolveLeaf (par a)) (D₁ a) (D₂ a)) encIn encHistreeDesc := by
  have hwf₁ := computableInPolyTime_wellFormed hN hd hD₁
  have hwf₂ := computableInPolyTime_wellFormed hN hd hD₂
  have hsw : ComputableInPolyTime (fun a => descStopLt (D₂ a) (D₁ a)) encIn encBool := by
    unfold descStopLt
    fun_prop
  let De : γ → HistreeDesc := fun a => if descStopLt (D₂ a) (D₁ a) then D₂ a else D₁ a
  let Dl : γ → HistreeDesc := fun a => if descStopLt (D₂ a) (D₁ a) then D₁ a else D₂ a
  have hDe : ComputableInPolyTime De encIn encHistreeDesc := by
    dsimp only [De]
    fun_prop
  have hDl : ComputableInPolyTime Dl encIn encHistreeDesc := by
    dsimp only [Dl]
    fun_prop
  let diffFn : γ → RootDiffState := fun a => findFirstDiff (C (par a)) (N a) (De a) (Dl a)
  have hdiff : ComputableInPolyTime diffFn encIn encRootDiffState :=
    computableInPolyTime_findFirstDiff hpar hN hDe hDl hC
  let finalFn : γ → DescentState := fun a =>
    (descentStep (C (par a)) (N a) (d a))^[d a]
      ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩
  have hdesc_loop : ComputableInPolyTime finalFn encIn encDescentState :=
    computableInPolyTime_descentIterate hpar hN hd hdiff hC
  have hres_app : ComputableInPolyTime
      (fun a => resolveLeaf (par a) (finalFn a).cur (finalFn a).ve (finalFn a).vl (De a))
      encIn encBool :=
    hres.comp (hpar.prod ((by fun_prop : ComputableInPolyTime (fun a => (finalFn a).cur)
      encIn encBits).prod ((by fun_prop : ComputableInPolyTime (fun a => (finalFn a).ve)
      encIn encBits).prod ((by fun_prop : ComputableInPolyTime (fun a => (finalFn a).vl)
      encIn encBits).prod hDe))))
  have hpick : ComputableInPolyTime
      (fun a => if !(diffFn a).found then false
        else if (finalFn a).done then (finalFn a).pickEarly
        else resolveLeaf (par a) (finalFn a).cur (finalFn a).ve (finalFn a).vl (De a))
      encIn encBool :=
    ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) hres_app)
  exact ComputableInPolyTime.ite' (by fun_prop) hD₂
    (ComputableInPolyTime.ite' (by fun_prop) hD₁
      (ComputableInPolyTime.ite' (by fun_prop) hD₁
        (ComputableInPolyTime.ite' hpick hDe hDl)))

end Cslib.Complexity
