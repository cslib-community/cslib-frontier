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
public import CslibFrontier.Foundations.Data.BitString.WordCount

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Tactic.PolyTime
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
* `Cslib.Complexity.computableInPolyTime_histreeDesc_wellFormed`,
  `Cslib.Complexity.computableInPolyTime_descBitLen`,
  `Cslib.Complexity.computableInPolyTime_decodeDesc`,
  `Cslib.Complexity.computableInPolyTime_descStopLt`,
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

/-- Equal-length bit strings differing first at `i` (`u[i] = false`, `v[i] = true`) satisfy
`binaryValue u < binaryValue v`. -/
theorem binaryValue_lt_of_prefix_false_true {u v : List Bool} (hlen : u.length = v.length)
    {i : ℕ} (hi : i < u.length)
    (hpref : ∀ j < i, u.getD j false = v.getD j false)
    (hu : u.getD i false = false) (hv : v.getD i false = true) :
    BitString.binaryValue u < BitString.binaryValue v := by
  induction i generalizing u v with
  | zero =>
    rcases u with _ | ⟨a, us⟩
    · simp at hi
    rcases v with _ | ⟨b, vs⟩
    · simp at hlen
    simp only [List.getD_cons_zero] at hu hv
    subst hu hv
    have hls : us.length = vs.length := by simpa using hlen
    have hlt : BitString.binaryValue us < 2 ^ vs.length := hls ▸ BitString.binaryValue_lt_two_pow us
    rw [BitString.binaryValue_cons, BitString.binaryValue_cons, hls]
    simp only [Bool.toNat_false, Bool.toNat_true]
    omega
  | succ i ih =>
    rcases u with _ | ⟨a, us⟩
    · simp at hi
    rcases v with _ | ⟨b, vs⟩
    · simp at hlen
    have hab : a = b := hpref 0 (Nat.succ_pos i)
    subst hab
    have hls : us.length = vs.length := by simpa using hlen
    rw [BitString.binaryValue_cons, BitString.binaryValue_cons, hls]
    exact Nat.add_lt_add_left
      (ih hls (by simpa using hi) (fun j hj => hpref (j + 1) (Nat.succ_lt_succ hj)) hu hv) _

/-- On equal-length words, `BitString.wordLt` agrees with `<` on `BitString.binaryValue`. -/
theorem wordLt_iff_binaryValue_lt {u v : List Bool} (hlen : u.length = v.length) :
    BitString.wordLt u v = true ↔ BitString.binaryValue u < BitString.binaryValue v := by
  simp only [BitString.wordLt, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
  refine ⟨fun ⟨i, hi, hpref, hu, hv⟩ => binaryValue_lt_of_prefix_false_true hlen hi hpref hu hv,
    fun hlt => ?_⟩
  have hex : ∃ i, i < u.length ∧ u.getD i false ≠ v.getD i false := by
    by_contra hall
    push Not at hall
    have heq : u = v := List.ext_getElem hlen fun i hi₁ hi₂ => by
      simpa only [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] using hall i hi₁
    exact Nat.lt_irrefl _ (heq ▸ hlt)
  classical
  let i := Nat.find hex
  obtain ⟨hi, hdiff⟩ := Nat.find_spec hex
  have hpref : ∀ j < i, u.getD j false = v.getD j false := fun j hj =>
    of_not_not fun h => Nat.find_min hex hj ⟨hj.trans hi, h⟩
  cases hu : u.getD i false <;> cases hv : v.getD i false
  · exact absurd (hu.trans hv.symm) hdiff
  · exact ⟨i, hi, hpref, hu, hv⟩
  · have := binaryValue_lt_of_prefix_false_true hlen.symm (hlen ▸ hi)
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
  have hmap : ls.map List.length = List.replicate ls.length N :=
    List.eq_replicate_iff.2 ⟨by simp, fun _ hm => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
      exact of_decide_eq_true (List.all_eq_true.1 h s hs)⟩
  rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul]

/-- Every well-formed `HistreeDesc` encodes to `descBitLen N d` bits. -/
theorem length_encodeDesc {N d : ℕ} {D : HistreeDesc} (hD : D.wellFormed N d = true) :
    (encodeDesc N d D).length = descBitLen N d := by
  unfold HistreeDesc.wellFormed at hD
  unfold encodeDesc descBitLen
  cases hf : D.isFailed <;>
    simp only [hf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hD
  · obtain ⟨⟨⟨⟨hr, hu⟩, hls⟩, hvL⟩, hvR⟩ := hD
    simp only [hu, hls, hvL, hvR, hr, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, List.flatten_nil, Nat.sub_self, Nat.sub_zero]
    omega
  · obtain ⟨⟨⟨⟨⟨hr, hu⟩, hls_len⟩, hls_all⟩, hvL⟩, hvR⟩ := hD
    have hflat_le : D.leftSeeds.flatten.length ≤ d * N := by
      rw [length_flatten_eq_of_all hls_all, hls_len]
      exact Nat.mul_le_mul_right N (List.count_le_length.trans hu.le)
    simp only [hr, hvL, hvR, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Nat.sub_self, Nat.sub_zero]
    omega

/-- Round-trip decoding: `decodeDesc N d` recovers any well-formed `D` from
`encodeDesc N d D ++ extra`. -/
theorem decodeDesc_encodeDesc_append {N d : ℕ} {D : HistreeDesc}
    (hD : D.wellFormed N d = true) (extra : List Bool) :
    decodeDesc N d (encodeDesc N d D ++ extra) = D := by
  unfold HistreeDesc.wellFormed at hD
  cases D with
  | mk isFailed rootSeed uPath leftSeeds vL vR =>
    cases isFailed
    · simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.isEmpty_iff] at hD
      obtain ⟨⟨⟨⟨hr, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hD
      unfold decodeDesc encodeDesc
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
        Bool.not_false, ↓reduceIte, List.drop_succ_cons, List.drop_zero, hr, Nat.sub_self,
        List.replicate_zero, List.take_left' hr, HistreeDesc.inRange]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, List.isEmpty_iff] at hD
      obtain ⟨⟨⟨⟨⟨rfl, hu⟩, hls_len⟩, hls_all⟩, hvL⟩, hvR⟩ := hD
      have hflat : leftSeeds.flatten.length = leftSeeds.length * N :=
        length_flatten_eq_of_all hls_all
      have hflat_le : leftSeeds.flatten.length ≤ d * N := by
        rw [hflat, hls_len]
        exact Nat.mul_le_mul_right N (List.count_le_length.trans hu.le)
      unfold decodeDesc encodeDesc
      simp only [List.length_nil, Nat.sub_zero, List.nil_append, hvL, hvR, Nat.sub_self,
        List.replicate_zero, List.append_nil]
      set b2 : List Bool := List.replicate uPath.length true ++
        List.replicate (d - uPath.length) false
      set b3 : List Bool := uPath ++ List.replicate (d - uPath.length) false
      set b4 : List Bool := leftSeeds.flatten ++
        List.replicate (d * N - leftSeeds.flatten.length) false
      have hb2 : b2.length = d := by
        simp only [b2, List.length_append, List.length_replicate]
        omega
      have hb3 : b3.length = d := by
        simp only [b3, List.length_append, List.length_replicate]
        omega
      have hb4 : b4.length = d * N := by
        simp only [b4, List.length_append, List.length_replicate]
        omega
      set w := [true] ++ List.replicate N false ++ b2 ++ b3 ++ b4 ++ vL ++ vR ++ extra
      have hw :
          w = true :: (List.replicate N false ++
            (b2 ++ (b3 ++ (b4 ++ (vL ++ (vR ++ extra)))))) := by
        simp [w, List.append_assoc]
      have hd1 : w.drop (1 + N) = b2 ++ (b3 ++ (b4 ++ (vL ++ (vR ++ extra)))) := by
        rw [hw, ← List.drop_drop, List.drop_succ_cons, List.drop_zero,
          List.drop_left' (List.length_replicate (n := N) (a := false))]
      have hd2 : w.drop (1 + N + d) = b3 ++ (b4 ++ (vL ++ (vR ++ extra))) := by
        rw [← List.drop_drop, hd1, List.drop_left' hb2]
      have hd3 : w.drop (1 + N + d + d) = b4 ++ (vL ++ (vR ++ extra)) := by
        rw [← List.drop_drop, hd2, List.drop_left' hb3]
      have hd4 : w.drop (1 + N + d + d + d * N) = vL ++ (vR ++ extra) := by
        rw [← List.drop_drop, hd3, List.drop_left' hb4]
      have hd5 : w.drop (1 + N + d + d + d * N + N) = vR ++ extra := by
        rw [← List.drop_drop, hd4, List.drop_left' hvL]
      have huLen : ((w.drop (1 + N)).take d).count true = uPath.length := by
        rw [hd1, List.take_left' hb2]
        simp [b2, List.count_replicate]
      have huPath : ((w.drop (1 + N + d)).take d).take uPath.length = uPath := by
        rw [hd2, List.take_left' hb3]
        simp [b3]
      have hls : BitString.listRows (uPath.count true) N (w.drop (1 + N + d + d)) = leftSeeds := by
        rw [hd3, ← hls_len, ← BitString.listRows_take]
        simp only [b4, List.append_assoc]
        rw [List.take_left' hflat]
        exact BitString.listRows_flatten leftSeeds fun s hs =>
          of_decide_eq_true (List.all_eq_true.1 hls_all s hs)
      rw [show w.getD 0 false = true by rw [hw]; rfl, Bool.not_true,
        ite_eq_right Bool.false_ne_true, huLen, huPath, hls, hd4, List.take_left' hvL,
        hd5, List.take_left' hvR]
      rfl

/-- `decodeDesc N d` reads at most the first `descBitLen N d` bits of its input word. -/
theorem decodeDesc_append_of_le {N d : ℕ} {u : List Bool}
    (hu : descBitLen N d ≤ u.length) (extra : List Bool) :
    decodeDesc N d (u ++ extra) = decodeDesc N d u := by
  unfold descBitLen at hu
  unfold decodeDesc
  have htake_drop (a b : ℕ) (hab : a + b ≤ u.length) :
      ((u ++ extra).drop a).take b = (u.drop a).take b := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  dsimp only
  rw [List.getD_append _ _ _ _ (by omega : 0 < u.length)]
  split_ifs
  · rw [htake_drop 1 N (by omega)]
  · rw [htake_drop (1 + N) d (by omega),
      htake_drop (1 + N + d) d (by omega),
      htake_drop (1 + N + d + d + d * N) N (by omega),
      htake_drop (1 + N + d + d + d * N + N) N (by omega)]
    congr 1
    set uPath := ((u.drop (1 + N + d)).take d).take (((u.drop (1 + N)).take d).count true)
    have hmul : uPath.count true * N ≤ d * N :=
      Nat.mul_le_mul_right N (List.count_le_length.trans (by simp [uPath] : uPath.length ≤ d))
    rw [← BitString.listRows_take, ← BitString.listRows_take (word := u.drop _),
      htake_drop (1 + N + d + d) (uPath.count true * N) (by omega)]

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
  | nil => cases p₂ <;> simp [postOrderLt, postOrderLtRec]
  | cons a as ih =>
    cases p₂ with
    | nil => simp [postOrderLt, postOrderLtRec]
    | cons b bs =>
      have hmin : min (a :: as).length (b :: bs).length = min as.length bs.length + 1 := by
        simp only [List.length_cons]
        omega
      by_cases hab : a = b
      · subst hab
        rw [postOrderLtRec, ite_eq_left rfl, ← ih bs]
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
              exact Bool.noConfusion (ha.symm.trans hb)
            | succ i => exact Or.inl ⟨i, by omega, fun j hj => hpref (j + 1) (by omega), ha, hb⟩
          · exact Or.inr ⟨fun j hj => hall (j + 1) (by omega), hlen⟩
        · rintro (⟨i, hi, hpref, ha, hb⟩ | ⟨hall, hlen⟩)
          · exact Or.inl ⟨i + 1, by omega, fun j hj => by cases j with
              | zero => rfl
              | succ j => exact hpref j (by omega), ha, hb⟩
          · exact Or.inr ⟨fun j hj => by cases j with
              | zero => rfl
              | succ j => exact hall j (by omega), hlen⟩
      · rw [postOrderLtRec, ite_eq_right hab]
        unfold postOrderLt
        rw [hmin]
        apply Bool.eq_iff_iff.2
        cases a <;> cases b
        · exact absurd rfl hab
        · simp only [Bool.not_false, Bool.and_true, iff_true, Bool.or_eq_true, List.any_eq_true,
            List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
          exact Or.inl ⟨0, by omega, fun _ hj => by omega, rfl, rfl⟩
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, iff_false, Bool.or_eq_true,
            List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
            Bool.not_eq_true', decide_eq_true_eq, not_or, not_exists, not_and]
          refine ⟨fun i _ hpref ha _ => ?_, fun hall _ => by simpa using hall 0 (by omega)⟩
          cases i with
          | zero => simp at ha
          | succ _ => simpa using hpref 0 (by omega)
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
  | nil => cases p₂ <;> simp [postOrderLtRec]
  | cons a as ih =>
    cases p₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        rcases ih bs with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa [postOrderLtRec] using h1))
        · exact Or.inr (Or.inr (by simpa [postOrderLtRec] using h2))
      · cases a <;> cases b <;> simp [postOrderLtRec] at hab ⊢

/-- Stopping-point comparison: `.failed u₁` precedes `.failed u₂` iff `postOrderLt u₁ u₂`, and
every `.failed` precedes every `.inRange`. -/
@[expose] def descStopLt (D₁ D₂ : HistreeDesc) : Bool :=
  D₁.isFailed && (!D₂.isFailed || postOrderLt D₁.uPath D₂.uPath)

/-- `descStopLt` is asymmetric: if `descStopLt D₁ D₂ = true`, then `descStopLt D₂ D₁ = false`. -/
theorem descStopLt_asymm {D₁ D₂ : HistreeDesc} (h : descStopLt D₁ D₂ = true) :
    descStopLt D₂ D₁ = false := by
  unfold descStopLt at h ⊢
  cases h1 : D₁.isFailed <;> cases h2 : D₂.isFailed <;>
    simp only [h1, h2, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.false_or, Bool.false_eq_true] at h ⊢
  exact postOrderLt_asymm h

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
  | zero => exact Or.inl ⟨rfl, fun _ hk => by omega⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih (by omega) with ⟨hnone, hno⟩ | ⟨k, hk, hget, htake, hsome⟩
    · have hst : ((evalLeftStep C N D node)^[m] ⟨0, none⟩).step = m := by
        simpa using evalLeftStep_iterate_step C N D node m ⟨0, none⟩
      by_cases hcond : D.uPath.getD m false = true ∧ D.uPath.take m ++ [false] = node.take (m + 1)
      · exact Or.inr ⟨m, Nat.lt_succ_self m, hcond.1, hcond.2, by
          simp only [List.getD_eq_getElem?_getD] at hcond
          simp [evalLeftStep, hnone, hst, hcond]⟩
      · refine Or.inl ⟨by
          simp only [List.getD_eq_getElem?_getD] at hcond
          simp [evalLeftStep, hnone, hst, hcond], fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact hno j hlt
        · exact hcond
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hget, htake, by simp [evalLeftStep, hsome]⟩

private theorem append_singleton_eq_take_iff {p q : List Bool} {k : ℕ}
    (hp : p.length = k) {b : Bool} :
    p ++ [b] = q.take (k + 1) ↔
      k < q.length ∧ q.getD k false = b ∧ ∀ j < k, q.getD j false = p.getD j false := by
  subst hp
  constructor
  · intro h
    have hlen : p.length < q.length := by
      have := congrArg List.length h
      simp only [List.length_append, List.length_singleton, List.length_take] at this
      omega
    refine ⟨hlen, ?_, fun j hj => ?_⟩
    · have hget := congrArg (fun l => l.getD p.length false) h
      have h1 : p.length < (q.take (p.length + 1)).length := by simp; omega
      simpa only [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
        List.getD_eq_getElem _ _ h1, List.getElem_take,
        List.getD_eq_getElem _ _ hlen] using hget.symm
    · have hget := congrArg (fun l => l.getD j false) h
      have h1 : j < (q.take (p.length + 1)).length := by simp; omega
      simpa only [List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ h1, List.getElem_take,
        List.getD_eq_getElem _ _ (hj.trans hlen)] using hget.symm
  · rintro ⟨hlt, hb, hpref⟩
    refine List.ext_getElem (by simp [Nat.min_eq_left hlt]) fun j hj₁ hj₂ => ?_
    simp only [List.length_append, List.length_singleton] at hj₁
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj₁ with hj | rfl
    · rw [List.getElem_append_left hj, List.getElem_take, ← List.getD_eq_getElem _ false hj,
        ← List.getD_eq_getElem _ false (hj.trans hlt)]
      exact (hpref j hj).symm
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.getElem_take]
      rw [← List.getD_eq_getElem _ false hlt]
      exact hb.symm

/-- Helper: if `u.take k ++ [false] = node.take (k + 1)` with `k < u.length` and `u[k] = true`,
then `u` and `node` agree on `< k` and differ at `k` (`node[k] = false`, `u[k] = true`). -/
private theorem prefix_leftSibling_unique {u node : List Bool} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < u.length) (hk₂ : k₂ < u.length)
    (hg₁ : u.getD k₁ false = true) (hg₂ : u.getD k₂ false = true)
    (ht₁ : u.take k₁ ++ [false] = node.take (k₁ + 1))
    (ht₂ : u.take k₂ ++ [false] = node.take (k₂ + 1)) : k₁ = k₂ := by
  have extract (k : ℕ) (hk : k < u.length) (ht : u.take k ++ [false] = node.take (k + 1)) :
      node.getD k false = false ∧ ∀ j < k, node.getD j false = u.getD j false := by
    obtain ⟨_, hnk, hpre⟩ := (append_singleton_eq_take_iff (List.length_take_of_le hk.le)).1 ht
    refine ⟨hnk, fun j hj => (hpre j hj).trans ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
      List.getD_eq_getElem _ _ (hj.trans hk)]
  obtain ⟨hnk₁, hpre₁⟩ := extract k₁ hk₁ ht₁
  obtain ⟨hnk₂, hpre₂⟩ := extract k₂ hk₂ ht₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.noConfusion ((hnk₁.symm.trans (hpre₂ k₁ hlt)).trans hg₁)
  · exact Bool.noConfusion ((hnk₂.symm.trans (hpre₁ k₂ hgt)).trans hg₂)

/-- Prefix-extension property of `evalDesc`: if `evalDesc C N D q = some v`, then for every
suffix `π`, `evalDesc C N D (q ++ π) = some (ggmEval C N v π)`. -/
theorem evalDesc_append {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {q v : List Bool} (hq : evalDesc C N D q = some v) (π : List Bool) :
    evalDesc C N D (q ++ π) = some (ggmEval C N v π) := by
  unfold evalDesc at hq ⊢
  cases hf : D.isFailed
  · simp only [hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hq ⊢
    rw [← hq, ggmEval_append]
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq ⊢
    have hlen_of {k : ℕ} {p : List Bool} (hp : p.length = k) (h : p = q.take k) : k ≤ q.length := by
      have := congrArg List.length h
      simp only [hp, List.length_take] at this
      omega
    rcases evalLeftStep_iterate_spec C N D q D.uPath.length le_rfl with
      ⟨hnone, hno⟩ | ⟨k, hk, hget, htake, hsome⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
      have hsplit : (D.uPath ++ [false] = q.take (D.uPath.length + 1) ∧
          v = ggmEval C N D.vL (q.drop (D.uPath.length + 1))) ∨
        (D.uPath ++ [true] = q.take (D.uPath.length + 1) ∧
          v = ggmEval C N D.vR (q.drop (D.uPath.length + 1))) := by
        split_ifs at hq with h1 h2
        · exact Or.inl ⟨of_decide_eq_true h1, (Option.some.inj hq).symm⟩
        · exact Or.inr ⟨of_decide_eq_true h2, (Option.some.inj hq).symm⟩
      have hqlen : D.uPath.length + 1 ≤ q.length :=
        hsplit.elim (fun h => hlen_of (by simp) h.1) (fun h => hlen_of (by simp) h.1)
      have hnone' : ((evalLeftStep C N D (q ++ π))^[D.uPath.length] ⟨0, none⟩).found = none := by
        rcases evalLeftStep_iterate_spec C N D (q ++ π) D.uPath.length le_rfl with
          ⟨hn, _⟩ | ⟨k, hk, hgk, htk, _⟩
        · exact hn
        · rw [List.take_append_of_le_length (by omega)] at htk
          exact absurd ⟨hgk, htk⟩ (hno k hk)
      simp only [hnone', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.take_append_of_le_length hqlen, List.drop_append_of_le_length hqlen]
      rcases hsplit with ⟨heq, rfl⟩ | ⟨heq, rfl⟩
      · simp only [decide_eq_true heq, ↓reduceIte, ggmEval_append]
      · have hne : ¬(D.uPath ++ [false] = q.take (D.uPath.length + 1)) := fun hbad => by
          have := ((append_singleton_eq_take_iff rfl).1 hbad).2.1.symm.trans
            ((append_singleton_eq_take_iff rfl).1 heq).2.1
          exact Bool.noConfusion this
        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true heq,
          ggmEval_append]
    · simp only [hsome, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hq
      have hkq : k + 1 ≤ q.length := hlen_of (by simp [Nat.min_eq_left hk.le]) htake
      have htk' : D.uPath.take k ++ [false] = (q ++ π).take (k + 1) := by
        rwa [List.take_append_of_le_length hkq]
      rcases evalLeftStep_iterate_spec C N D (q ++ π) D.uPath.length le_rfl with
        ⟨_, hno'⟩ | ⟨k', hk', hgk', htk'', hsome'⟩
      · exact absurd ⟨hget, htk'⟩ (hno' k hk)
      · obtain rfl : k' = k := prefix_leftSibling_unique hk' hk hgk' hget htk'' htk'
        simp only [hsome', Option.isSome_some, ↓reduceIte, List.drop_append_of_le_length hkq,
          ggmEval_append, hq]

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
  have htake_getD {k j : ℕ} (hjk : j < k) (hk : k < u.length) :
      (u.take k).getD j false = u.getD j false := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
      List.getD_eq_getElem _ _ (hjk.trans hk)]
  constructor
  · rintro (⟨k, hk, hgk, htk⟩ | hL | hR)
    · obtain ⟨hkn, hnk, hpre⟩ := (append_singleton_eq_take_iff (List.length_take_of_le hk.le)).1 htk
      exact Or.inl ⟨k, Nat.lt_min.2 ⟨hkn, hk⟩,
        fun j hj => (hpre j hj).trans (htake_getD hj hk), hnk, hgk⟩
    · obtain ⟨hlt, _, hpre⟩ := (append_singleton_eq_take_iff rfl).1 hL
      exact Or.inr ⟨fun j hj => hpre j (by omega), hlt⟩
    · obtain ⟨hlt, _, hpre⟩ := (append_singleton_eq_take_iff rfl).1 hR
      exact Or.inr ⟨fun j hj => hpre j (by omega), hlt⟩
  · rintro (⟨k, hk, hpref, hnk, huk⟩ | ⟨hall, hlt⟩)
    · obtain ⟨hkn, hku⟩ := Nat.lt_min.1 hk
      refine Or.inl ⟨k, hku, huk, (append_singleton_eq_take_iff (List.length_take_of_le hku.le)).2
        ⟨hkn, hnk, fun j hj => (hpref j hj).trans (htake_getD hj hku).symm⟩⟩
    · cases hb : node.getD u.length false
      · exact Or.inr (Or.inl ((append_singleton_eq_take_iff rfl).2
          ⟨hlt, hb, fun j hj => hall j (by omega)⟩))
      · exact Or.inr (Or.inr ((append_singleton_eq_take_iff rfl).2
          ⟨hlt, hb, fun j hj => hall j (by omega)⟩))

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
  cases hf : D.isFailed
  · simp only [hf, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff, Option.some.injEq] at hD hv
    exact hv ▸ length_ggmEval hD.1.1.1.1 node
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff] at hD hv
    rcases evalLeftStep_iterate_spec C N D node D.uPath.length le_rfl with
      ⟨hnone, _⟩ | ⟨k, hk, hgk, _, hsome⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
      split_ifs at hv <;> rw [← Option.some.inj hv]
      · exact length_ggmEval hD.1.2 _
      · exact length_ggmEval hD.2 _
    · simp only [hsome, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hv
      have hcnt : (D.uPath.take k).count true < D.uPath.count true := by
        have hsplit : D.uPath = D.uPath.take k ++ D.uPath[k] :: D.uPath.drop (k + 1) := by
          rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
        conv_rhs => rw [hsplit]
        rw [List.count_append, List.count_cons, ← List.getD_eq_getElem _ false hk, hgk]
        simp
      have hidx_lt : (D.uPath.take k).count true < D.leftSeeds.length := hD.1.1.1.2 ▸ hcnt
      have hlen_s : (D.leftSeeds.getD ((D.uPath.take k).count true) []).length = N := by
        rw [List.getD_eq_getElem _ _ hidx_lt]
        exact of_decide_eq_true (List.all_eq_true.1 hD.1.1.2 _ (List.getElem_mem hidx_lt))
      exact hv ▸ length_ggmEval hlen_s _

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
  rcases evalLeftStep_iterate_spec C N D (D.uPath ++ [b]) D.uPath.length le_rfl with
    ⟨hnone, _⟩ | ⟨k, hk, hgk, htk, _⟩
  · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have htk : (D.uPath ++ [b]).take (D.uPath.length + 1) = D.uPath ++ [b] :=
      List.take_of_length_le (by simp)
    have hdp : (D.uPath ++ [b]).drop (D.uPath.length + 1) = [] := by
      rw [List.drop_eq_nil_iff]
      simp
    cases b <;> simp [htk, hdp, ggmEval_nil]
  · have hget := ((append_singleton_eq_take_iff (List.length_take_of_le hk.le)).1 htk).2.1
    rw [List.getD_append _ _ _ _ hk, hgk] at hget
    exact Bool.noConfusion hget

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
  exact h1.trans (encHistreeDesc_leftSeeds_length_le D)

private theorem length_ggmEval_le (C : List Bool → List Bool) (N : ℕ) (seed path : List Bool) :
    (ggmEval C N seed path).length ≤ N + seed.length := by
  cases path using List.reverseRecOn with
  | nil => simp [ggmEval_nil]
  | append_singleton p b =>
    rw [ggmEval_append]
    simp [ggmEval, length_ggmStep]

/-- Unconditional output-length bound for `evalDesc`: any returned value has length at most
`N + (encHistreeDesc D).length` (even without `wellFormed`). -/
theorem length_of_evalDesc_eq_some_le {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {node v : List Bool} (hv : evalDesc C N D node = some v) :
    v.length ≤ N + (encHistreeDesc D).length := by
  unfold evalDesc at hv
  cases hf : D.isFailed
  · simp only [hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hv
    subst hv
    have h1 := length_ggmEval_le C N D.rootSeed node
    have h2 := encHistreeDesc_rootSeed_length_le D
    simp only [encBits_apply] at h2
    omega
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    rcases evalLeftStep_iterate_spec C N D node D.uPath.length le_rfl with
      ⟨hnone, _⟩ | ⟨k', _, _, _, hsome⟩
    · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hv
      split_ifs at hv <;> obtain ⟨rfl⟩ := Option.some.inj hv
      · have h1 := length_ggmEval_le C N D.vL (node.drop (D.uPath.length + 1))
        have h2 := encHistreeDesc_vL_length_le D
        simp only [encBits_apply] at h2
        omega
      · have h1 := length_ggmEval_le C N D.vR (node.drop (D.uPath.length + 1))
        have h2 := encHistreeDesc_vR_length_le D
        simp only [encBits_apply] at h2
        omega
    · simp only [hsome, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      have h1 := length_ggmEval_le C N
        (D.leftSeeds.getD ((D.uPath.take k').count true) []) (node.drop (k' + 1))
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
    have hr' := hr
    unfold buildSubtree at hr'
    cases hL : buildSubtree C N f (pref ++ [false]) h with
    | inr _ => simp [hL] at hr'
    | inl vL =>
      cases hR : buildSubtree C N f (pref ++ [true]) h with
      | inr _ => simp [hL, hR] at hr'
      | inl vR =>
        cases hpre : lexMinPreimage C N (vL ++ vR) with
        | none => simp [hL, hR, hpre] at hr'
        | some seed =>
          obtain rfl : seed = r := by simpa [hL, hR, hpre] using hr'
          obtain ⟨hr_len, hCr, hmin⟩ := lexMinPreimage_eq_some_spec hpre
          have hvL_len : vL.length = N := by
            have := buildSubtree_invariants (C := C) hf h (pref ++ [false]) (by simp; omega)
            rwa [hL] at this
          cases π with
          | nil =>
            exact ⟨by simpa [ggmEval_nil] using hr,
              fun _ => by simpa only [ggmEval_nil, hCr] using hmin⟩
          | cons b rest =>
            simp only [List.length_cons] at hπ
            rw [show pref ++ (b :: rest) = (pref ++ [b]) ++ rest by simp, List.length_cons,
              Nat.succ_sub_succ]
            cases b
            · have hstep : ggmStep C N seed false = vL := by
                simp [ggmStep, clampOut_eq (hC seed hr_len), hCr, List.take_left' hvL_len]
              simpa only [ggmEval, List.foldl_cons, hstep] using
                (ih (pref ++ [false]) (by simp; omega) vL hL rest (by omega)).imp id
                  fun h2 hlt => h2 (by omega)
            · have hstep : ggmStep C N seed true = vR := by
                simp [ggmStep, clampOut_eq (hC seed hr_len), hCr, List.drop_left' hvL_len]
              simpa only [ggmEval, List.foldl_cons, hstep] using
                (ih (pref ++ [true]) (by simp; omega) vR hR rest (by omega)).imp id
                  fun h2 hlt => h2 (by omega)

/-- Prepending the same leading bit `b` to a failed description's path (with left seed `sL` when
`b = true`) and to the query path leaves `evalDesc` unchanged. -/
private theorem evalDesc_failed_cons (C : List Bool → List Bool) (N : ℕ) (b : Bool)
    (u : List Bool) (ls : List (List Bool)) (vL vR rest sL : List Bool) :
    evalDesc C N (HistreeDesc.failed (b :: u) (cond b (sL :: ls) ls) vL vR) (b :: rest) =
      evalDesc C N (HistreeDesc.failed u ls vL vR) rest := by
  set D1 := HistreeDesc.failed (b :: u) (cond b (sL :: ls) ls) vL vR
  set D2 := HistreeDesc.failed u ls vL vR
  have hleft : ((evalLeftStep C N D1 (b :: rest))^[D1.uPath.length] ⟨0, none⟩).found =
      ((evalLeftStep C N D2 rest)^[D2.uPath.length] ⟨0, none⟩).found := by
    change ((evalLeftStep C N D1 (b :: rest))^[u.length + 1] ⟨0, none⟩).found =
      ((evalLeftStep C N D2 rest)^[u.length] ⟨0, none⟩).found
    rcases evalLeftStep_iterate_spec C N D2 rest u.length le_rfl with
      ⟨hnone, hno⟩ | ⟨k, hk, hgk, htk, hsome⟩
    · rw [hnone]
      rcases evalLeftStep_iterate_spec C N D1 (b :: rest) (u.length + 1) le_rfl with
        ⟨hn', _⟩ | ⟨k, hk, hgk, htk, _⟩
      · exact hn'
      · cases k with
        | zero => cases b <;> simp [D1, HistreeDesc.failed] at hgk htk
        | succ k =>
          exact absurd ⟨hgk, by simpa [D1, D2, HistreeDesc.failed] using htk⟩ (hno k (by omega))
    · rw [hsome]
      rcases evalLeftStep_iterate_spec C N D1 (b :: rest) (u.length + 1) le_rfl with
        ⟨_, hno'⟩ | ⟨k', hk', hgk', htk', hsome'⟩
      · exact absurd ⟨hgk, by simpa [D1, D2, HistreeDesc.failed] using htk⟩
          (hno' (k + 1) (by omega))
      · cases k' with
        | zero => cases b <;> simp [D1, HistreeDesc.failed] at hgk' htk'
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
  | some _ => simp only [Option.isSome_some, ↓reduceIte]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, D1, D2, HistreeDesc.failed,
      List.length_cons, List.take_succ_cons, List.cons_append, List.cons.injEq, true_and,
      List.drop_succ_cons]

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
      exact hv ▸ buildSubtree_inl_ggm hC hf (h + 1) pref hp r hsub π hπ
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
          Nat.succ_sub_succ, Nat.succ_lt_succ_iff]
        have hp' (bit : Bool) : (pref ++ [bit]).length + h = d := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hrest : rest.length ≤ h := by
          simp only [List.length_cons] at hπ
          omega
        unfold buildSubtree at hsub
        cases hL : buildSubtree C N f (pref ++ [false]) h with
        | inr pL =>
          rcases pL with ⟨uL, lsL, vLL, vRL⟩
          obtain ⟨rfl, rfl, rfl, rfl⟩ : false :: uL = u ∧ lsL = ls ∧ vLL = vL ∧ vRL = vR := by
            simpa [hL] using hsub
          cases b
          · exact ih (pref ++ [false]) (hp' false) (HistreeDesc.failed uL lsL vLL vRL)
              (by rw [hL]) rest v hrest
              ((evalDesc_failed_cons C N false uL lsL vLL vRL rest []).symm.trans hv)
          · have hdom := (isSome_evalDesc_iff (C := C) (N := N)
              (D := HistreeDesc.failed (false :: uL) lsL vLL vRL) (true :: rest)).1 (by simp [hv])
            simp [HistreeDesc.failed, postOrderLt_eq_rec, postOrderLtRec] at hdom
        | inl sL =>
          cases hR : buildSubtree C N f (pref ++ [true]) h with
          | inr pR =>
            rcases pR with ⟨uR, lsR, vLR, vRR⟩
            obtain ⟨rfl, rfl, rfl, rfl⟩ :
                true :: uR = u ∧ sL :: lsR = ls ∧ vLR = vL ∧ vRR = vR := by
              simpa [hL, hR] using hsub
            cases b
            · rw [evalDesc_failed_true_head_false, Option.some.injEq] at hv
              exact hv ▸ buildSubtree_inl_ggm hC hf h _ (hp' false) sL hL rest hrest
            · exact ih (pref ++ [true]) (hp' true) (HistreeDesc.failed uR lsR vLR vRR)
                (by rw [hR]) rest v hrest
                ((evalDesc_failed_cons C N true uR lsR vLR vRR rest sL).symm.trans hv)
          | inl sR =>
            cases hpre : lexMinPreimage C N (sL ++ sR) with
            | some _ => simp [hL, hR, hpre] at hsub
            | none =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ : [] = u ∧ [] = ls ∧ sL = vL ∧ sR = vR := by
                simpa [hL, hR, hpre] using hsub
              have hval : evalDesc C N (HistreeDesc.failed [] [] sL sR) (b :: rest) =
                  some (ggmEval C N (if b then sR else sL) rest) := by
                simpa [HistreeDesc.failed] using evalDesc_append
                  (evalDesc_failed_child (C := C) (N := N)
                    (D := HistreeDesc.failed [] [] sL sR) rfl b) rest
              rw [hval, Option.some.injEq] at hv
              cases b
              · exact hv ▸ buildSubtree_inl_ggm hC hf h _ (hp' false) sL hL rest hrest
              · exact hv ▸ buildSubtree_inl_ggm hC hf h _ (hp' true) sR hR rest hrest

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
structure RootDiffState where
  /-- Current position along `De.uPath`. -/
  step : ℕ
  /-- Whether a disagreeing maximal root has been found. -/
  found : Bool
  /-- Path of the first disagreeing maximal root (when `found = true`). -/
  rp : List Bool
  /-- Label assigned to `rp` by `De`. -/
  ae : List Bool
  /-- Label assigned to `rp` by `Dl`. -/
  al : List Bool

/-- Framed structured encoding of `RootDiffState`. -/
enc_structure encRootDiffState : RootDiffState where
  step : encUnary, found : encBool, rp : encBits, ae : encBits, al : encBits

/-- Single scan step checking the left sibling at `st.step` along `De.uPath`. -/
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
def findFirstDiff (C : List Bool → List Bool) (N : ℕ)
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
structure DescentState where
  /-- Whether a colliding internal preimage has been reached. -/
  done : Bool
  /-- Tie-break verdict (`wordLt ve vl`) recorded when `done = true`. -/
  pickEarly : Bool
  /-- Current tree path during descent. -/
  cur : List Bool
  /-- Label assigned to `cur` by `De`. -/
  ve : List Bool
  /-- Label assigned to `cur` by `Dl`. -/
  vl : List Bool

/-- Framed structured encoding of `DescentState`. -/
enc_structure encDescentState : DescentState where
  done : encBool, pickEarly : encBool, cur : encBits, ve : encBits, vl : encBits

/-- Single descent step from a disagreeing node toward a colliding preimage or lex-first
disagreeing leaf. -/
def descentStep (C : List Bool → List Bool) (N d : ℕ)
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

/-- Iterating `rootDiffStep` `m` times advances the step counter by `m`. -/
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

/-- Loop invariant for `m` iterations of `rootDiffStep` from the initial scan state. -/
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
  | zero => exact Or.inl ⟨rfl, fun _ hk => by omega⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set st := (rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
    rcases ih with ⟨hf, hall⟩ | ⟨hf, k, hk, hgk, hrp, hae, hal, hne, hprev⟩
    · have hstep : st.step = m := by
        simpa using rootDiffStep_iterate_step C N De Dl m ⟨0, false, [], [], []⟩
      unfold rootDiffStep
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hstep]
      cases hgm : De.uPath.getD m false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Or.inl ⟨trivial, fun j hj hgj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact hall j hlt hgj
        · exact absurd (hgm.symm.trans hgj) Bool.noConfusion
      · simp only [↓reduceIte]
        by_cases hneq : De.leftSeeds.getD ((De.uPath.take m).count true) [] ≠
            (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []
        · simp only [bne_iff_ne.2 hneq, ↓reduceIte]
          exact Or.inr ⟨trivial, m, Nat.lt_succ_self m, hgm, rfl, rfl, trivial, hneq, hall⟩
        · push Not at hneq
          simp only [hneq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Or.inl ⟨trivial, fun j hj hgj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
          · exact hall j hlt hgj
          · exact hneq
    · have hst : rootDiffStep C N De Dl st = { st with step := st.step + 1 } := by
        simp [rootDiffStep, hf]
      rw [hst]
      exact Or.inr ⟨hf, k, Nat.lt_succ_of_lt hk, hgk, hrp, hae, hal, hne, hprev⟩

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

private theorem evalDesc_append_eq_of_getD {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) {p v : List Bool}
    (he : evalDesc C N De p = some v) (hget : v = (evalDesc C N Dl p).getD []) (π : List Bool) :
    evalDesc C N De (p ++ π) = evalDesc C N Dl (p ++ π) := by
  obtain ⟨al, hal⟩ := Option.isSome_iff_exists.1
    (isSome_evalDesc_of_descStopLt_false hle (by rw [he]; rfl))
  rw [hal, Option.getD_some] at hget
  rw [evalDesc_append he π, evalDesc_append hal π, hget]

/-- When `findFirstDiff` finds no disagreeing maximal root of `De` against a distinct `Dl`
with `descStopLt Dl De = false`, `De` must fail at `De.uPath`, `De` and `Dl` agree on every node
in `De`'s domain, and `Dl` assigns a label at `De.uPath`. -/
theorem findFirstDiff_not_found_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hne : De ≠ Dl) (hle : descStopLt Dl De = false)
    (hfound : (findFirstDiff C N De Dl).found = false) :
    De.isFailed = true ∧ De.uPath.length < d ∧
    (∀ u : List Bool, (evalDesc C N De u).isSome = true →
      evalDesc C N De u = evalDesc C N Dl u) ∧
    ∃ vl, evalDesc C N Dl De.uPath = some vl := by
  unfold findFirstDiff at hfound
  cases hfe : De.isFailed
  · simp only [hfe, Bool.not_false, ↓reduceIte] at hfound
    have hfl : Dl.isFailed = false := by
      cases h : Dl.isFailed
      · rfl
      · simp [descStopLt, h, hfe] at hle
    have hreq : De.rootSeed = Dl.rootSeed := by
      by_contra hne_r
      simp [evalDesc, hfl, ggmEval_nil, bne_iff_ne.2 hne_r] at hfound
    exfalso
    apply hne
    unfold HistreeDesc.wellFormed at hDe hDl
    cases De
    cases Dl
    simp_all
  · simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound
    have hu_lt_d : De.uPath.length < d := by
      unfold HistreeDesc.wellFormed at hDe
      simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hDe
      exact hDe.1.1.1.1.2
    rcases rootDiffStep_iterate_spec C N De Dl De.uPath.length with
      ⟨hno_l, hls_eq⟩ | ⟨hfound_l, _⟩
    · simp only [hno_l, Bool.false_eq_true, ↓reduceIte] at hfound
      have hvL : De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD [] := by
        by_contra hne_l
        simp [bne_iff_ne.2 hne_l] at hfound
      simp only [hvL, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hfound
      have hvR : De.vR = (evalDesc C N Dl (De.uPath ++ [true])).getD [] := by
        by_contra hne_r
        simp [bne_iff_ne.2 hne_r] at hfound
      have hagree : ∀ u : List Bool, (evalDesc C N De u).isSome = true →
          evalDesc C N De u = evalDesc C N Dl u := by
        intro u hs
        rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
        · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
        · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | ⟨π, rfl⟩
          · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_leftSibling hfe hk hgk)
              (hls_eq k hk hgk) π
          · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_child hfe false) hvL π
          · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_child hfe true) hvR π
      have hstrict : Dl.isFailed = false ∨ postOrderLt De.uPath Dl.uPath = true := by
        cases hfl : Dl.isFailed
        · exact Or.inl rfl
        · right
          simp only [descStopLt, hfl, hfe, Bool.not_true, Bool.false_or, Bool.true_and] at hle
          rcases postOrderLt_trichotomy De.uPath Dl.uPath with heq | hlt | hgt
          · exact absurd
              (histreeDesc_eq_of_failed_roots_eq hDe hDl hfe hfl heq hvL hvR hls_eq) hne
          · exact hlt
          · exact absurd (hgt.symm.trans hle) Bool.noConfusion
      exact ⟨rfl, hu_lt_d, hagree,
        Option.isSome_iff_exists.1 ((isSome_evalDesc_iff De.uPath).2 hstrict)⟩
    · simp [hfound_l] at hfound

private theorem postOrderLt_append_false_true (p π₁ π₂ : List Bool) :
    postOrderLt (p ++ false :: π₁) (p ++ true :: π₂) = true := by
  rw [postOrderLt_eq_rec]
  induction p with
  | nil => rfl
  | cons a ps ih => simpa [postOrderLtRec] using ih

/-- Helper for `findFirstDiff_found_spec`: when the first disagreement occurs at left sibling
`De.uPath.take k ++ [false]`, every node in `De`'s domain strictly post-order before it and not
under it agrees between `De` and `Dl`. -/
private theorem evalDesc_eq_before_leftSibling {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) (hfe : De.isFailed = true)
    {k : ℕ} (hk : k < De.uPath.length) (hgk : De.uPath.getD k false = true)
    (hprev_k : ∀ k' < k, De.uPath.getD k' false = true →
      De.leftSeeds.getD ((De.uPath.take k').count true) [] =
        (evalDesc C N Dl (De.uPath.take k' ++ [false])).getD [])
    {u : List Bool} (hs : (evalDesc C N De u).isSome = true)
    (hnp : ¬((De.uPath.take k ++ [false]) <+: u))
    (hlt : postOrderLt u (De.uPath.take k ++ [false]) = true) :
    evalDesc C N De u = evalDesc C N Dl u := by
  have htake_succ : De.uPath.take (k + 1) = De.uPath.take k ++ [true] := by
    rw [List.take_succ_eq_append_getElem hk, ← List.getD_eq_getElem _ false hk, hgk]
  have huPath_pre : (De.uPath.take k ++ [true]) <+: De.uPath :=
    htake_succ ▸ List.take_prefix (k + 1) De.uPath
  have hcontra_right {r : List Bool} (hr : (De.uPath.take k ++ [true]) <+: r)
      (hru : postOrderLt r (De.uPath.take k ++ [false]) = true) : False := by
    obtain ⟨π, rfl⟩ := hr
    have hlt' : postOrderLt (De.uPath.take k ++ [false]) ((De.uPath.take k ++ [true]) ++ π) =
        true := by
      simpa [List.append_assoc] using postOrderLt_append_false_true (De.uPath.take k) [] π
    exact Bool.noConfusion ((postOrderLt_asymm hlt').symm.trans hru)
  rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
  · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
  · rcases hroot with ⟨k', hk', hgk', ⟨π, rfl⟩⟩ | hpreL | hpreR
    · by_cases hlt' : k' < k
      · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_leftSibling hfe hk' hgk')
          (hprev_k k' hlt' hgk') π
      · by_cases heqk : k' = k
        · exact absurd (heqk ▸ List.prefix_append _ π) hnp
        · have h1 : De.uPath.take k ++ [true] <+: De.uPath.take k' := by
            rw [← htake_succ, List.prefix_iff_eq_take, List.take_take,
              List.length_take_of_le (by omega), Nat.min_eq_left (by omega : k + 1 ≤ k')]
          exact False.elim <| hcontra_right
            (h1.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))) hlt
    · exact False.elim <| hcontra_right
        (huPath_pre.trans ((List.prefix_append _ _).trans hpreL)) hlt
    · exact False.elim <| hcontra_right
        (huPath_pre.trans ((List.prefix_append _ _).trans hpreR)) hlt

/-- When `findFirstDiff` reports a disagreement `diff`, `diff.rp` has length at most `d`,
evaluates to `diff.ae ≠ diff.al` under `De` and `Dl`, and `De`/`Dl` agree on every earlier node
outside `diff.rp`'s subtree. -/
theorem findFirstDiff_found_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true)
    (hle : descStopLt Dl De = false) (hfound : (findFirstDiff C N De Dl).found = true) :
    let diff := findFirstDiff C N De Dl
    diff.rp.length ≤ d ∧
    evalDesc C N De diff.rp = some diff.ae ∧
    evalDesc C N Dl diff.rp = some diff.al ∧
    diff.ae ≠ diff.al ∧
    ∀ u : List Bool, (evalDesc C N De u).isSome = true →
      ¬(diff.rp <+: u) → postOrderLt u diff.rp = true →
      evalDesc C N De u = evalDesc C N Dl u := by
  have hdom_l {u ae : List Bool} (he : evalDesc C N De u = some ae) :
      ∃ al, evalDesc C N Dl u = some al :=
    Option.isSome_iff_exists.1 (isSome_evalDesc_of_descStopLt_false hle (by rw [he]; rfl))
  dsimp only
  unfold findFirstDiff at hfound ⊢
  cases hfe : De.isFailed
  · simp only [hfe, Bool.not_false, ↓reduceIte] at hfound ⊢
    have hne_r : De.rootSeed ≠ (evalDesc C N Dl []).getD [] := fun h => by simp [h] at hfound
    simp only [bne_iff_ne.2 hne_r, ↓reduceIte]
    have he0 : evalDesc C N De [] = some De.rootSeed := by
      rw [evalDesc_of_isFailed_false hfe, ggmEval_nil]
    obtain ⟨al0, hal0⟩ := hdom_l he0
    exact ⟨Nat.zero_le d, he0, by simp [hal0], by simpa [hal0] using hne_r,
      fun _ _ hnp _ => absurd List.nil_prefix hnp⟩
  · simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
    have hu_lt_d : De.uPath.length < d := by
      unfold HistreeDesc.wellFormed at hDe
      simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hDe
      exact hDe.1.1.1.1.2
    rcases rootDiffStep_iterate_spec C N De Dl De.uPath.length with
      ⟨hno_l, hall_l⟩ | ⟨hfound_l, k, hk, hgk, hrp, hae, hal, hne_a, hprev_k⟩
    · simp only [hno_l, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
      by_cases hvL : De.vL ≠ (evalDesc C N Dl (De.uPath ++ [false])).getD []
      · simp only [bne_iff_ne.2 hvL, ↓reduceIte]
        have he0 := evalDesc_failed_child (C := C) (N := N) hfe false
        obtain ⟨al0, hal0⟩ := hdom_l he0
        refine ⟨by simp; omega, by simpa using he0, by simp [hal0], by simpa [hal0] using hvL,
          fun u hs hnp hlt => ?_⟩
        rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
        · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
        · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | hpreL | ⟨π, rfl⟩
          · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_leftSibling hfe hk hgk)
              (hall_l k hk hgk) π
          · exact absurd hpreL hnp
          · have hlt' : postOrderLt (De.uPath ++ [false]) ((De.uPath ++ [true]) ++ π) = true := by
              simpa [List.append_assoc] using postOrderLt_append_false_true De.uPath [] π
            exact absurd ((postOrderLt_asymm hlt').symm.trans hlt) Bool.noConfusion
      · push Not at hvL
        simp only [hvL, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
        have hvR : De.vR ≠ (evalDesc C N Dl (De.uPath ++ [true])).getD [] := fun h => by
          simp [h] at hfound
        simp only [bne_iff_ne.2 hvR, ↓reduceIte]
        have he0 := evalDesc_failed_child (C := C) (N := N) hfe true
        obtain ⟨al0, hal0⟩ := hdom_l he0
        refine ⟨by simp; omega, by simpa using he0, by simp [hal0], by simpa [hal0] using hvR,
          fun u hs hnp _ => ?_⟩
        rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
        · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
        · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | hpreR
          · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_leftSibling hfe hk hgk)
              (hall_l k hk hgk) π
          · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_child hfe false) hvL π
          · exact absurd hpreR hnp
    · simp only [hfound_l, ↓reduceIte]
      have he0 := evalDesc_failed_leftSibling (C := C) (N := N) hfe hk hgk
      obtain ⟨al0, hal0⟩ := hdom_l he0
      refine ⟨by rw [hrp]; simp; omega, by rw [hrp, hae]; exact he0,
        by rw [hrp, hal, hrp, hal0]; rfl, hne_a, fun u hs hnp hlt => ?_⟩
      rw [hrp] at hnp hlt
      exact evalDesc_eq_before_leftSibling hle hfe hk hgk hprev_k hs hnp hlt

/-- Step invariant for `descentStep` iterated `m` times from a disagreeing node `rp`. -/
private theorem descentStep_iterate_inv {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} {rp ae al : List Bool} (hrp_len : rp.length ≤ d)
    (he_rp : evalDesc C N De rp = some ae) (hl_rp : evalDesc C N Dl rp = some al)
    (hne_rp : ae ≠ al) (m : ℕ) :
    let st := (descentStep C N d)^[m] ⟨false, false, rp, ae, al⟩
    rp <+: st.cur ∧ st.cur.length ≤ d ∧
    (st.done = false → st.cur.length = min d (rp.length + m)) ∧
    evalDesc C N De st.cur = some st.ve ∧
    evalDesc C N Dl st.cur = some st.vl ∧
    st.ve ≠ st.vl ∧
    (∀ u : List Bool, rp <+: u →
      (∃ k, rp.length ≤ k ∧ k < st.cur.length ∧
        st.cur.getD k false = true ∧ (st.cur.take k ++ [false]) <+: u) →
      evalDesc C N De u = evalDesc C N Dl u) ∧
    (st.done = true →
      st.cur.length < d ∧ clampOut C N st.ve = clampOut C N st.vl ∧
      st.pickEarly = BitString.wordLt st.ve st.vl) := by
  induction m with
  | zero =>
    exact ⟨List.prefix_rfl, hrp_len, fun _ => by simp [Nat.min_eq_right hrp_len], he_rp, hl_rp,
      hne_rp,
      fun _ _ ⟨_, hge, hlt, _⟩ => by simp only [Function.iterate_zero, id_eq] at hlt; omega,
      fun h => Bool.noConfusion h⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set st := (descentStep C N d)^[m] ⟨false, false, rp, ae, al⟩
    obtain ⟨hpre, hlen, hprog, he, hl, hne, hleft, hdone⟩ := ih
    unfold descentStep
    by_cases hstop : st.done = true ∨ d ≤ st.cur.length
    · have hbt : (st.done || decide (d ≤ st.cur.length)) = true :=
        hstop.elim (fun h1 => by simp [h1]) (fun h2 => by simp [h2])
      simp only [hbt, ↓reduceIte]
      refine ⟨hpre, hlen, fun hnd => ?_, he, hl, hne, hleft, hdone⟩
      rcases hstop with h1 | h2
      · exact absurd (h1.symm.trans hnd) Bool.noConfusion
      · have := hprog hnd; omega
    · push Not at hstop
      have hnd : st.done = false := Bool.eq_false_iff.2 hstop.1
      have hlt_d : st.cur.length < d := hstop.2
      simp only [hnd, Bool.false_or, decide_eq_false (Nat.not_le_of_lt hlt_d),
        Bool.false_eq_true, ↓reduceIte]
      set ye := clampOut C N st.ve
      set yl := clampOut C N st.vl
      by_cases hye : ye = yl
      · simp only [beq_iff_eq.2 hye, ↓reduceIte]
        exact ⟨hpre, hlen, fun h => Bool.noConfusion h, he, hl, hne, hleft,
          fun _ => ⟨hlt_d, hye, trivial⟩⟩
      · simp only [beq_eq_false_iff_ne.2 hye, Bool.false_eq_true, ↓reduceIte]
        have hprog_next (b : Bool) : (st.cur ++ [b]).length = min d (rp.length + (m + 1)) := by
          have := hprog hnd
          simp
          omega
        have heL : evalDesc C N De (st.cur ++ [false]) = some (ye.take N) :=
          evalDesc_append he [false]
        have hlL : evalDesc C N Dl (st.cur ++ [false]) = some (yl.take N) :=
          evalDesc_append hl [false]
        have hleft_lt {b : Bool} {u : List Bool} {k : ℕ} (hu : rp <+: u) (hge : rp.length ≤ k)
            (hkl' : k < st.cur.length) (hbit : (st.cur ++ [b]).getD k false = true)
            (hpre_u : ((st.cur ++ [b]).take k ++ [false]) <+: u) :
            evalDesc C N De u = evalDesc C N Dl u :=
          hleft u hu ⟨k, hge, hkl', by rwa [List.getD_append _ _ _ _ hkl'] at hbit,
            by rwa [List.take_append_of_le_length hkl'.le] at hpre_u⟩
        by_cases htk : ye.take N ≠ yl.take N
        · simp only [bne_iff_ne.2 htk, ↓reduceIte]
          refine ⟨hpre.trans (List.prefix_append st.cur [false]), by simp; omega,
            fun _ => hprog_next false, heL, hlL, htk,
            fun u hu ⟨k, hge, hkl, hbit, hpre_u⟩ => ?_,
            fun h => Bool.noConfusion h⟩
          simp only [List.length_append, List.length_singleton] at hkl
          rcases Nat.lt_succ_iff_lt_or_eq.1 hkl with hkl' | rfl
          · exact hleft_lt hu hge hkl' hbit hpre_u
          · simp at hbit
        · push Not at htk
          simp only [htk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hdp_ne : ye.drop N ≠ yl.drop N := fun hdp => hye (by
            rw [← List.take_append_drop N ye, ← List.take_append_drop N yl, htk, hdp])
          refine ⟨hpre.trans (List.prefix_append st.cur [true]), by simp; omega,
            fun _ => hprog_next true, evalDesc_append he [true], evalDesc_append hl [true],
            hdp_ne, fun u hu ⟨k, hge, hkl, hbit, hpre_u⟩ => ?_,
            False.elim⟩
          simp only [List.length_append, List.length_singleton] at hkl
          rcases Nat.lt_succ_iff_lt_or_eq.1 hkl with hkl' | rfl
          · exact hleft_lt hu hge hkl' hbit hpre_u
          · rw [List.take_left] at hpre_u
            obtain ⟨π, rfl⟩ := hpre_u
            rw [evalDesc_append heL π, evalDesc_append hlL π, htk]

/-- Terminal specification of `d` iterations of `descentStep` from a root disagreement `rp`:
the final node `final.cur` has length at most `d` and disagrees between `De` and `Dl`, every
post-order-earlier node of length at most `d` is in `De`'s domain and agrees between `De` and `Dl`,
and `final.done` characterizes whether descent stopped early at an internal collision or reached a
depth-`d` leaf. -/
theorem descentStep_final_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} {rp ae al : List Bool} (hrp_len : rp.length ≤ d)
    (he_rp : evalDesc C N De rp = some ae) (hl_rp : evalDesc C N Dl rp = some al)
    (hne_rp : ae ≠ al)
    (hbefore_rp : ∀ u : List Bool, (evalDesc C N De u).isSome = true →
      ¬(rp <+: u) → postOrderLt u rp = true → evalDesc C N De u = evalDesc C N Dl u) :
    let final := (descentStep C N d)^[d] ⟨false, false, rp, ae, al⟩
    final.cur.length ≤ d ∧
    evalDesc C N De final.cur = some final.ve ∧
    evalDesc C N Dl final.cur = some final.vl ∧
    final.ve ≠ final.vl ∧
    (∀ u : List Bool, u.length ≤ d → postOrderLt u final.cur = true →
      (evalDesc C N De u).isSome = true ∧ evalDesc C N De u = evalDesc C N Dl u) ∧
    (final.done = true →
      final.cur.length < d ∧ clampOut C N final.ve = clampOut C N final.vl ∧
      final.pickEarly = BitString.wordLt final.ve final.vl) ∧
    (final.done = false → final.cur.length = d) := by
  dsimp only
  obtain ⟨hpre, hlen, hprog, he, hl, hne, hleft, hdone⟩ :=
    descentStep_iterate_inv hrp_len he_rp hl_rp hne_rp d
  set final := (descentStep C N d)^[d] ⟨false, false, rp, ae, al⟩
  have hnd_eq : final.done = false → final.cur.length = d := fun hnd => by
    simpa [Nat.min_eq_left (Nat.le_add_left d rp.length)] using hprog hnd
  refine ⟨hlen, he, hl, hne, fun u hu_len hlt => ?_, hdone, hnd_eq⟩
  have hs_e : (evalDesc C N De u).isSome = true :=
    (isSome_evalDesc_iff u).2
      (((isSome_evalDesc_iff final.cur).1 (Option.isSome_iff_exists.2 ⟨_, he⟩)).imp_right
        (postOrderLt_trans hlt))
  refine ⟨hs_e, ?_⟩
  by_cases hu_pre : rp <+: u
  · have hchild (b : Bool) (hb : final.cur ++ [b] = u.take (final.cur.length + 1)) :
        evalDesc C N De u = evalDesc C N Dl u := by
      have hlt_len : final.cur.length < u.length := ((append_singleton_eq_take_iff rfl).1 hb).1
      have hdone_t : final.done = true := by
        cases hd : final.done
        · have := hnd_eq hd
          omega
        · rfl
      have hstep_eq : ggmStep C N final.ve b = ggmStep C N final.vl b := by
        simp [ggmStep, (hdone hdone_t).2.1]
      have hu_eq : u = (final.cur ++ [b]) ++ u.drop (final.cur.length + 1) := by
        rw [hb, List.take_append_drop]
      rw [hu_eq, evalDesc_append (evalDesc_append he [b]),
        evalDesc_append (evalDesc_append hl [b])]
      simpa [ggmEval] using congrArg (fun v => some (ggmEval C N v _)) hstep_eq
    rcases (postOrderLt_iff_prefix_cases u final.cur).2 hlt with ⟨k, hkf, hfk, htk⟩ | hL | hR
    · have hge_rp : rp.length ≤ k := by
        by_contra hlt_rp
        push Not at hlt_rp
        have huk := ((append_singleton_eq_take_iff (List.length_take_of_le hkf.le)).1 htk).2.1
        obtain ⟨_, rfl⟩ := hu_pre
        obtain ⟨_, hfeq⟩ := hpre
        rw [List.getD_append _ _ _ _ hlt_rp] at huk
        rw [← hfeq, List.getD_append _ _ _ _ hlt_rp] at hfk
        exact Bool.noConfusion (huk.symm.trans hfk)
      exact hleft u hu_pre ⟨k, hge_rp, hkf, hfk,
        ⟨u.drop (k + 1), by rw [htk, List.take_append_drop]⟩⟩
    · exact hchild false hL
    · exact hchild true hR
  · refine hbefore_rp u hs_e hu_pre ?_
    obtain ⟨suf, hsuf⟩ := hpre
    cases suf with
    | nil =>
      rw [List.append_nil] at hsuf
      exact hsuf ▸ hlt
    | cons b rest =>
      refine postOrderLt_trans hlt ((postOrderLt_iff_prefix_cases final.cur rp).1 ?_)
      have htk : rp ++ [b] = final.cur.take (rp.length + 1) := by
        rw [← hsuf, show rp ++ b :: rest = (rp ++ [b]) ++ rest by simp,
          List.take_left' (by simp)]
      cases b
      · exact Or.inr (Or.inl htk)
      · exact Or.inr (Or.inr htk)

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
    obtain ⟨hfe, _, hagree, b, hb⟩ := findFirstDiff_not_found_spec hDe hDl hne hle hfound
    have hb_len : b.length = N := length_of_evalDesc_eq_some hDl hb
    have hchild (bit : Bool) : (if bit then De.vR else De.vL) = ggmStep C N b bit := by
      have he := evalDesc_failed_child (C := C) (N := N) hfe bit
      have := (he.symm.trans (hagree _ (Option.isSome_iff_exists.2 ⟨_, he⟩))).trans
        (by simpa [ggmEval] using evalDesc_append hb [bit])
      exact Option.some.inj this
    have hCb : C b = De.vL ++ De.vR := by
      have hL : De.vL = ggmStep C N b false := by simpa using hchild false
      have hR : De.vR = ggmStep C N b true := by simpa using hchild true
      rw [hL, hR]
      simp [ggmStep, clampOut_eq (hC b hb_len), List.take_append_drop]
    rcases hor with rfl | rfl
    · exact absurd hCb (canonicalHistreeDesc_failed_not_in_range hf hfe b hb_len)
    · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hrp_le, he_rp, hl_rp, hne_rp, hbefore_rp⟩ :=
      findFirstDiff_found_spec (C := C) (N := N) hDe hle hfound
    obtain ⟨_, he, hl, hvne, hbefore_f, hdone, hnd⟩ :=
      descentStep_final_spec hrp_le he_rp hl_rp hne_rp hbefore_rp
    set final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
    cases hfd : final.done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcd : final.cur.length = d := hnd hfd
      have hv_eq_f : final.ve = f final.cur ∨ final.vl = f final.cur :=
        hor.elim (fun h => Or.inl (hleaf_star _ _ hcd (h ▸ he)))
          (fun h => Or.inr (hleaf_star _ _ hcd (h ▸ hl)))
      have hleft' : ∀ j' : List Bool, j'.length = d →
          BitString.binaryValue j' < BitString.binaryValue final.cur →
          (evalDesc C N De j').getD [] = f j' := by
        intro j' hj' hlt
        have hpo : postOrderLt j' final.cur = true := by
          have hw := (wordLt_iff_binaryValue_lt (hj'.trans hcd.symm)).2 hlt
          unfold postOrderLt
          unfold BitString.wordLt at hw
          simpa [hj', hcd] using hw
        obtain ⟨hsome, heq⟩ := hbefore_f j' hj'.le hpo
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
        rw [hv, Option.getD_some,
          hleaf_star j' v hj' (hor.elim (fun h => h ▸ hv) (fun h => h ▸ heq.symm.trans hv))]
      rw [hres final.cur final.ve final.vl De hcd (length_of_evalDesc_eq_some hDe he)
        (length_of_evalDesc_eq_some hDl hl) hvne hv_eq_f hleft']
      rcases hor with rfl | rfl
      · simp [hleaf_star _ _ hcd he]
      · simp [show final.ve ≠ f final.cur from (hleaf_star _ _ hcd hl) ▸ hvne]
    · simp only [↓reduceIte]
      obtain ⟨hlt_d, hclamp, hpick⟩ := hdone hfd
      have hve_len : final.ve.length = N := length_of_evalDesc_eq_some hDe he
      have hvl_len : final.vl.length = N := length_of_evalDesc_eq_some hDl hl
      rw [clampOut_eq (hC final.ve hve_len), clampOut_eq (hC final.vl hvl_len)] at hclamp
      have hbv_ne : BitString.binaryValue final.ve ≠ BitString.binaryValue final.vl := fun h =>
        hvne (BitString.binaryValue_injective_of_length_eq (hve_len.trans hvl_len.symm) h)
      rw [hpick]
      rcases hor with rfl | rfl
      · have hmin := (canonicalHistreeDesc_evalDesc_spec hC hf hlt_d.le he).2
          hlt_d final.vl hvl_len hclamp.symm
        rw [(wordLt_iff_binaryValue_lt (hve_len.trans hvl_len.symm)).2 (by omega), ite_eq_left rfl]
      · have hmin := (canonicalHistreeDesc_evalDesc_spec hC hf hlt_d.le hl).2
          hlt_d final.ve hve_len hclamp
        have hw : BitString.wordLt final.ve final.vl = false :=
          Bool.eq_false_iff.2 fun hw =>
            (by omega : ¬BitString.binaryValue final.ve < BitString.binaryValue final.vl)
              ((wordLt_iff_binaryValue_lt (hve_len.trans hvl_len.symm)).1 hw)
        rw [hw, ite_eq_right Bool.false_ne_true]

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
    cases hw1 : D₁.wellFormed N d
    · simp only [Bool.not_false, ↓reduceIte]
      rcases hor with rfl | rfl <;> [exact absurd (hwfStar.symm.trans hw1) Bool.noConfusion; rfl]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hw2 : D₂.wellFormed N d
      · simp only [Bool.not_false, ↓reduceIte]
        rcases hor with rfl | rfl <;> [rfl; exact absurd (hwfStar.symm.trans hw2) Bool.noConfusion]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : D₁ = D₂
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          rcases hor with rfl | rfl <;> rfl
        · simp only [beq_eq_false_iff_ne.2 heq, Bool.false_eq_true, ↓reduceIte]
          cases hsw : descStopLt D₂ D₁
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact selectDesc_inner_honest hC hf hres hw1 hw2 heq hsw hor
          · simp only [↓reduceIte]
            exact selectDesc_inner_honest hC hf hres hw2 hw1 (Ne.symm heq)
              (descStopLt_asymm hsw) hor.symm
  exact ⟨hsym Dstar D' (Or.inl rfl), hsym D' Dstar (Or.inr rfl)⟩

/-! ### Polynomial-time certificates for `decodeDesc`, `ggmEval`, `evalDesc`, and `selectDesc` -/

/-- `HistreeDesc.wellFormed N d D` is computable in polynomial time (with `N, d` in unary). -/
@[fun_prop]
theorem computableInPolyTime_histreeDesc_wellFormed {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ} {D : γ → HistreeDesc}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD : ComputableInPolyTime D encIn encHistreeDesc) :
    ComputableInPolyTime (fun a => (D a).wellFormed (N a) (d a)) encIn encBool := by
  unfold HistreeDesc.wellFormed
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

/-- `descBitLen N d` is computable in polynomial time (with `N, d` in unary). -/
@[fun_prop]
theorem computableInPolyTime_descBitLen {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => descBitLen (N a) (d a)) encIn encUnary := by
  unfold descBitLen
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
  have _ : ComputableInPolyTime (fun a => C (par a) (v a)) encIn encBits :=
    hC.comp (hpar.prod hv)
  polytime [clampOut]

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
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encBool) (encL := encBits)
    hseed ⟨hpath, ?_, inferInstance, inferInstance⟩ (growth := N) ⟨hN.polyBounded, ?_⟩
  · have _ := computableInPolyTime_clampOut (encIn := encProd (encProd encIn encBits) encBool)
      (C := C) (par := fun p : (γ × List Bool) × Bool => par p.1.1)
      (N := fun p => N p.1.1) (v := fun p => p.1.2) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold ggmStep
    fun_prop
  · intro a state b _
    simp only [encBits_apply, length_ggmStep]
    omega

/-- `postOrderLt` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_postOrderLt {γ : Type} {encIn : γ ↪ List Bool}
    {p₁ p₂ : γ → List Bool}
    (hp₁ : ComputableInPolyTime p₁ encIn encBits)
    (hp₂ : ComputableInPolyTime p₂ encIn encBits) :
    ComputableInPolyTime (fun a => postOrderLt (p₁ a) (p₂ a)) encIn encBool := by
  polytime [postOrderLt]

/-- `descStopLt D₁ D₂` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descStopLt {γ : Type} {encIn : γ ↪ List Bool}
    {D₁ D₂ : γ → HistreeDesc}
    (hD₁ : ComputableInPolyTime D₁ encIn encHistreeDesc)
    (hD₂ : ComputableInPolyTime D₂ encIn encHistreeDesc) :
    ComputableInPolyTime (fun a => descStopLt (D₁ a) (D₂ a)) encIn encBool := by
  unfold descStopLt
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
  have _ := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).rootSeed) encIn encBits) hnode hC
  have _ := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).vL) encIn encBits)
    (by fun_prop : ComputableInPolyTime (fun a => (node a).drop ((D a).uPath.length + 1))
      encIn encBits) hC
  have _ := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).vR) encIn encBits)
    (by fun_prop : ComputableInPolyTime (fun a => (node a).drop ((D a).uPath.length + 1))
      encIn encBits) hC
  have hstep : ComputableInPolyTime
      (fun p : γ × EvalScanState => evalLeftStep (C (par p.1)) (N p.1) (D p.1) (node p.1) p.2)
      (encProd encIn encEvalScanState) encEvalScanState := by
    have _ := computableInPolyTime_ggmEval (encIn := encProd encIn encEvalScanState) (C := C)
      (par := fun p : γ × EvalScanState => par p.1) (N := fun p => N p.1)
      (seed := fun p => (D p.1).leftSeeds.getD (((D p.1).uPath.take p.2.step).count true) [])
      (path := fun p => (node p.1).drop (p.2.step + 1))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold evalLeftStep
    exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))
  have _ : ComputableInPolyTime
      (fun a => (evalLeftStep (C (par a)) (N a) (D a) (node a))^[(D a).uPath.length] ⟨0, none⟩)
      encIn encEvalScanState := by
    refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
      (by fun_prop) (by fun_prop) hstep
      (growth := fun a => N a + (encHistreeDesc (D a)).length + 3)
      ⟨by growth_poly, fun a st => ?_⟩
    unfold evalLeftStep
    dsimp only
    split_ifs <;>
      simp only [encEvalScanState_apply, length_encProd, encUnary_apply, encOption_some,
        encOption_none, encBits_apply, List.length_replicate, List.length_cons, List.length_nil]
    · omega
    · have h1 := length_ggmEval_le (C (par a)) (N a)
        ((D a).leftSeeds.getD (((D a).uPath.take st.step).count true) [])
        ((node a).drop (st.step + 1))
      have h2 := length_getD_leftSeeds_le_encHistreeDesc (D a)
        (((D a).uPath.take st.step).count true)
      omega
    · omega
  unfold evalDesc
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))))

/-- `findFirstDiff` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_findFirstDiff {γ π : Type} {encIn : γ ↪ List Bool}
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
  have hstep : ComputableInPolyTime
      (fun p : γ × RootDiffState => rootDiffStep (C (par p.1)) (N p.1) (De p.1) (Dl p.1) p.2)
      (encProd encIn encRootDiffState) encRootDiffState := by
    have _ := computableInPolyTime_evalDesc (encIn := encProd encIn encRootDiffState) (C := C)
      (par := fun p : γ × RootDiffState => par p.1) (N := fun p => N p.1)
      (D := fun p => Dl p.1) (node := fun p => (De p.1).uPath.take p.2.step ++ [false])
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold rootDiffStep
    exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop)
        (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))
        (by fun_prop))
  have _ : ComputableInPolyTime
      (fun a => (rootDiffStep (C (par a)) (N a) (De a) (Dl a))^[(De a).uPath.length]
        ⟨0, false, [], [], []⟩) encIn encRootDiffState := by
    refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
      (by fun_prop) (by fun_prop) hstep
      (growth := fun a =>
        2 * (De a).uPath.length + 2 * (encHistreeDesc (De a)).length +
          (encHistreeDesc (Dl a)).length + N a + 10)
      ⟨by growth_poly, fun a st => ?_⟩
    unfold rootDiffStep
    dsimp only
    split_ifs <;>
      simp only [encRootDiffState_apply, length_encProd, encUnary_apply, encBool_apply,
        encBits_apply, List.length_replicate, List.length_singleton, List.length_append,
        List.length_take]
    · omega
    · have h1 := length_getD_leftSeeds_le_encHistreeDesc (De a)
        (((De a).uPath.take st.step).count true)
      have h2 : ((evalDesc (C (par a)) (N a) (Dl a) ((De a).uPath.take st.step ++ [false])).getD
          []).length ≤ N a + (encHistreeDesc (Dl a)).length := by
        cases hv : evalDesc (C (par a)) (N a) (Dl a) ((De a).uPath.take st.step ++ [false]) with
        | none => simp
        | some v => exact length_of_evalDesc_eq_some_le hv
      omega
    · omega
    · omega
  have _ := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (ComputableInPolyTime.const []) hC
  have _ := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (De a).uPath ++ [false]) encIn encBits) hC
  have _ := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (De a).uPath ++ [true]) encIn encBits) hC
  unfold findFirstDiff
  exact ComputableInPolyTime.ite (by fun_prop)
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))))

/-- Iterating `descentStep` `d` times from a `RootDiffState` is computable in polynomial time when
`C` and the initial difference state are. -/
theorem computableInPolyTime_descentIterate {γ π : Type} {encIn : γ ↪ List Bool}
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
  have hstep : ComputableInPolyTime
      (fun p : γ × DescentState => descentStep (C (par p.1)) (N p.1) (d p.1) p.2)
      (encProd encIn encDescentState) encDescentState := by
    have _ := computableInPolyTime_clampOut (encIn := encProd encIn encDescentState) (C := C)
      (par := fun p : γ × DescentState => par p.1) (N := fun p => N p.1)
      (v := fun p => p.2.ve) (by fun_prop) (by fun_prop) (by fun_prop) hC
    have _ := computableInPolyTime_clampOut (encIn := encProd encIn encDescentState) (C := C)
      (par := fun p : γ × DescentState => par p.1) (N := fun p => N p.1)
      (v := fun p => p.2.vl) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold descentStep
    exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)))
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
    hd (by fun_prop) hstep (growth := fun a => 3 * N a + 2)
    ⟨by growth_poly, fun a st => ?_⟩
  unfold descentStep
  dsimp only
  split_ifs <;>
    simp only [encDescentState_apply, length_encProd, encBool_apply, encBits_apply,
      List.length_singleton, List.length_append, List.length_take, List.length_drop,
      length_clampOut] <;>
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
  let De : γ → HistreeDesc := fun a => if descStopLt (D₂ a) (D₁ a) then D₂ a else D₁ a
  let Dl : γ → HistreeDesc := fun a => if descStopLt (D₂ a) (D₁ a) then D₁ a else D₂ a
  have hDe : ComputableInPolyTime De encIn encHistreeDesc :=
    ComputableInPolyTime.ite (by fun_prop) hD₂ hD₁
  have hDl : ComputableInPolyTime Dl encIn encHistreeDesc :=
    ComputableInPolyTime.ite (by fun_prop) hD₁ hD₂
  have hdiff := computableInPolyTime_findFirstDiff hpar hN hDe hDl hC
  let finalFn : γ → DescentState := fun a =>
    (descentStep (C (par a)) (N a) (d a))^[d a]
      ⟨false, false, (findFirstDiff (C (par a)) (N a) (De a) (Dl a)).rp,
        (findFirstDiff (C (par a)) (N a) (De a) (Dl a)).ae,
        (findFirstDiff (C (par a)) (N a) (De a) (Dl a)).al⟩
  have hfinal : ComputableInPolyTime finalFn encIn encDescentState :=
    computableInPolyTime_descentIterate hpar hN hd hdiff hC
  have hres_app : ComputableInPolyTime
      (fun a => resolveLeaf (par a) (finalFn a).cur (finalFn a).ve (finalFn a).vl (De a))
      encIn encBool :=
    hres.comp (by fun_prop : ComputableInPolyTime
      (fun a => (par a, (finalFn a).cur, (finalFn a).ve, (finalFn a).vl, De a)) encIn _)
  have hpick : ComputableInPolyTime
      (fun a => if !(findFirstDiff (C (par a)) (N a) (De a) (Dl a)).found then false
        else if (finalFn a).done then (finalFn a).pickEarly
        else resolveLeaf (par a) (finalFn a).cur (finalFn a).ve (finalFn a).vl (De a))
      encIn encBool :=
    ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) hres_app)
  unfold selectDesc
  exact ComputableInPolyTime.ite (by fun_prop) hD₂
    (ComputableInPolyTime.ite (by fun_prop) hD₁
      (ComputableInPolyTime.ite (by fun_prop) hD₁
        (ComputableInPolyTime.ite hpick hDe hDl)))

end Cslib.Complexity
