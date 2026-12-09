/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Cook–Levin-free two-tree Range Avoidance in single-valued `FS₂P`

This module implements Zeyong Li's deterministic range-avoidance selector (`avoidSelect`,
`avoidSelectBits`) via two stacked height-`4 * N` GGM `HistreeDesc` selectors without invoking
Cook–Levin, CNF formulas, or randomness [Li2024]:

1. **Tree 1 (`validLeaf1`, `leafBit1`, `inRangeViaG1`):** self-reduces membership `y ∈ Range(C)`
   in reverse unary prefix order (`r = 0, …, N`). If Tree 1 fails, its failing node immediately
   yields a non-image `vL ++ vR ∉ Range(C)`. If Tree 1 compresses to `r₁`, then
   `inRangeViaG1 C N r₁` decides `y ∈ Range(C)` deterministically in polynomial time.
2. **Tree 2 (`validLeaf2`, `leafBit2`, `lexFirstNonImage`):** parameterized by `r₁`, self-reduces
   the outer existential predicate `∃ suf, q ++ suf ∉ Range(C)` (tested via
   `inRangeViaG1 C N r₁`). If Tree 2 fails, its failing node yields a non-image; if Tree 2
   compresses to `r₂`, `lexFirstNonImage` deterministically recovers the lexicographically first
   non-image of `C`.

## Main definitions

* `Cslib.Complexity.avoidWitnessLen`: fixed witness length `2 * descBitLen N (4 * N)`.
* `Cslib.Complexity.avoidSelect`, `Cslib.Complexity.avoidSelectBits`: two-tree range-avoidance
  selector on `HistreeDesc` pairs and on raw bit strings.
* `Cslib.Complexity.avoidCircuitSelector`: single-valued `FS₂P` selector for De Morgan circuits
  mapping `N` inputs to `2 * N` outputs.

## Main results

* `Cslib.Complexity.avoidSelectBits_spec`: for every `1 ≤ N` and every length-doubling map
  `C : {0, 1}^N → {0, 1}^{2N}`, there exist a canonical witness `w*` and non-image `y*` selected
  symmetrically against every challenger `w'`.
* `Cslib.Complexity.computableInPolyTime_avoidSelectBits`: polynomial-time computability of
  `avoidSelectBits` parametric in any polynomial-time map `C`.
* `Cslib.Complexity.rangeAvoidance_sv_FS2P`: single-valued `FS₂P` range avoidance for multi-output
  De Morgan circuits [Li2024].

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-! ### Unary reverse-prefix ordering helper -/

/-- Flipping the leading `true` of a reverse-unary block `0^(K - r) 1^r` (`1 ≤ r ≤ K`) to `false`
strictly decreases `binaryValue` regardless of trailing bits. -/
theorem binaryValue_unary_step_lt {K r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K)
    {head tail₁ tail₂ : List Bool} (ht : tail₁.length = tail₂.length) :
    let u := List.replicate (K - r) false ++ List.replicate r true
    let u' := List.replicate (K - (r - 1)) false ++ List.replicate (r - 1) true
    BitString.binaryValue (head ++ u' ++ tail₁) < BitString.binaryValue (head ++ u ++ tail₂) := by
  intro u u'
  have hu_len : u.length = K := by simp only [u, List.length_append, List.length_replicate]; omega
  have hu'_len : u'.length = K := by
    simp only [u', List.length_append, List.length_replicate]; omega
  have hlen : (head ++ u' ++ tail₁).length = (head ++ u ++ tail₂).length := by
    simp only [List.length_append, hu_len, hu'_len, ht]
  let idx := head.length + (K - r)
  have hidx : idx < (head ++ u' ++ tail₁).length := by
    simp only [List.length_append, hu'_len, idx]; omega
  refine binaryValue_lt_of_prefix_false_true hlen hidx ?_ ?_ ?_
  · intro j hj
    by_cases hjh : j < head.length
    · rw [List.append_assoc head u' tail₁, List.append_assoc head u tail₂,
        List.getD_append _ _ _ _ hjh, List.getD_append _ _ _ _ hjh]
    · have hhl : head.length ≤ j := by omega
      rw [List.append_assoc head u' tail₁, List.append_assoc head u tail₂,
        List.getD_append_right head (u' ++ tail₁) false j hhl,
        List.getD_append_right head (u ++ tail₂) false j hhl]
      have hjk : j - head.length < K - r := by omega
      have h1 : j - head.length < u'.length := by omega
      have h2 : j - head.length < u.length := by omega
      rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h2]
      have h1' : j - head.length < (List.replicate (K - (r - 1)) false).length := by
        simp only [List.length_replicate]; omega
      have h2' : j - head.length < (List.replicate (K - r) false).length := by
        simp only [List.length_replicate]; omega
      dsimp only [u', u]
      rw [List.getD_append _ _ _ _ h1', List.getD_append _ _ _ _ h2']
      rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2',
        List.getElem_replicate, List.getElem_replicate]
  · rw [List.append_assoc head u' tail₁, List.getD_append_right _ _ _ _ (by omega)]
    have hsub : idx - head.length = K - r := by omega
    rw [hsub, List.getD_append _ _ _ _ (by omega : K - r < u'.length)]
    have h1' : K - r < (List.replicate (K - (r - 1)) false).length := by
      simp only [List.length_replicate]; omega
    dsimp only [u']
    rw [List.getD_append _ _ _ _ h1', List.getD_eq_getElem _ _ h1', List.getElem_replicate]
  · rw [List.append_assoc head u tail₂, List.getD_append_right _ _ _ _ (by omega)]
    have hsub : idx - head.length = K - r := by omega
    rw [hsub, List.getD_append _ _ _ _ (by omega : K - r < u.length)]
    dsimp only [u]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate, Nat.sub_self]
    have h0 : 0 < (List.replicate r true).length := by simp only [List.length_replicate]; omega
    rw [List.getD_eq_getElem _ _ h0, List.getElem_replicate]

/-- Counting `true` bits in `0^(K - r) 1^r` recovers `r` when `r ≤ K`. -/
private theorem count_true_unary {K r : ℕ} :
    (List.replicate (K - r) false ++ List.replicate r true).count true = r := by
  simp [List.count_append, List.count_replicate]

private theorem exists_cons_iff_or {r : ℕ} (hr1 : 1 ≤ r) (P : List Bool → Prop) :
    ((∃ suf : List Bool, suf.length = r - 1 ∧ P (false :: suf)) ∨
      (∃ suf : List Bool, suf.length = r - 1 ∧ P (true :: suf))) ↔
    ∃ suf : List Bool, suf.length = r ∧ P suf := by
  constructor
  · rintro (⟨suf, hsuf, hP⟩ | ⟨suf, hsuf, hP⟩)
    · exact ⟨false :: suf, by simp [hsuf]; omega, hP⟩
    · exact ⟨true :: suf, by simp [hsuf]; omega, hP⟩
  · rintro ⟨suf, hsuf, hP⟩
    cases suf with
    | nil =>
      simp at hsuf
      omega
    | cons b rest =>
      cases b
      · exact Or.inl ⟨rest, by simp at hsuf; omega, hP⟩
      · exact Or.inr ⟨rest, by simp at hsuf; omega, hP⟩

/-- Shared bit-leaf resolver comparing two `N`-bit labels against a single expected head bit
(requiring trailing `N - 1` zeros). -/
private def resolveBitLeaf (N : ℕ) (targetBit : Bool) (a₁ a₂ : List Bool) : Bool :=
  if a₁.drop 1 != List.replicate (N - 1) false then false
  else if a₂.drop 1 != List.replicate (N - 1) false then true
  else decide (a₁.getD 0 false = targetBit)

private theorem resolveBitLeaf_correct {N : ℕ} (hN : 1 ≤ N) {targetBit : Bool}
    {fVal a₁ a₂ : List Bool} (hf_len : fVal.length = N)
    (hf_drop : fVal.drop 1 = List.replicate (N - 1) false)
    (hbit : targetBit = fVal.getD 0 false)
    (ha₁ : a₁.length = N) (hor : a₁ = fVal ∨ a₂ = fVal) :
    resolveBitLeaf N targetBit a₁ a₂ = decide (a₁ = fVal) := by
  unfold resolveBitLeaf
  by_cases hd₁ : a₁.drop 1 ≠ List.replicate (N - 1) false
  · simp only [bne_iff_ne.2 hd₁, ↓reduceIte]
    have hne1 : a₁ ≠ fVal := fun h => hd₁ (h ▸ hf_drop)
    simp [hne1]
  · push Not at hd₁
    have hbf : (a₁.drop 1 != List.replicate (N - 1) false) = false := by
      rw [hd₁, bne_self_eq_false]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hd₂ : a₂.drop 1 ≠ List.replicate (N - 1) false
    · simp only [bne_iff_ne.2 hd₂, ↓reduceIte]
      have hne2 : a₂ ≠ fVal := fun h => hd₂ (h ▸ hf_drop)
      rcases hor with rfl | hbad
      · simp
      · exact absurd hbad hne2
    · push Not at hd₂
      have hbf2 : (a₂.drop 1 != List.replicate (N - 1) false) = false := by
        rw [hd₂, bne_self_eq_false]
      simp only [hbf2, Bool.false_eq_true, ↓reduceIte]
      have hdecomp (a : List Bool) (ha : a.length = N)
          (hd : a.drop 1 = List.replicate (N - 1) false) :
          a = a.getD 0 false :: List.replicate (N - 1) false := by
        cases a with
        | nil =>
          simp at ha
          omega
        | cons b rest =>
          simp only [List.drop_succ_cons, List.drop_zero] at hd
          simp [hd]
      have hiff_eq : a₁ = fVal ↔ a₁.getD 0 false = fVal.getD 0 false := by
        constructor
        · intro h
          rw [h]
        · intro h
          rw [hdecomp a₁ ha₁ hd₁, hdecomp fVal hf_len hf_drop, h]
      rw [hbit]
      exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq, hiff_eq])

/-- Correctness of `resolveBitLeaf` for any canonical bit-padded leaf function `f` matching
`valid`/`target`. -/
private theorem resolveBitLeaf_of_pad {N : ℕ} (hN : 1 ≤ N)
    {valid target : List Bool → Bool} {f : List Bool → List Bool} {lbit : Bool}
    (hf : ∀ j, f j = if valid j then (target j :: List.replicate (N - 1) false).take N
      else List.replicate N false)
    {j a₁ a₂ : List Bool} (ha₁ : a₁.length = N) (hor : a₁ = f j ∨ a₂ = f j)
    (hlbit : lbit = if valid j then target j else false) :
    resolveBitLeaf N lbit a₁ a₂ = decide (a₁ = f j) := by
  have hhead (b : Bool) : (b :: List.replicate (N - 1) false).take N =
      b :: List.replicate (N - 1) false := List.take_of_length_le (by simp; omega)
  have hf_len : (f j).length = N := by
    rw [hf j]
    split_ifs
    · rw [hhead]
      simp
      omega
    · exact List.length_replicate
  have hf_drop : (f j).drop 1 = List.replicate (N - 1) false := by
    rw [hf j]
    split_ifs
    · rw [hhead]
      rfl
    · rw [show N = (N - 1) + 1 by omega, List.replicate_succ]
      rfl
  have htb : lbit = (f j).getD 0 false := by
    rw [hlbit, hf j]
    by_cases hv : valid j = true
    · simp only [hv, ↓reduceIte, hhead, List.getD_cons_zero]
    · have hvf : valid j = false := Bool.eq_false_iff.2 hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      rw [show N = (N - 1) + 1 by omega, List.replicate_succ]
      rfl
  exact resolveBitLeaf_correct hN hf_len hf_drop htb ha₁ hor

/-! ### Tree 1: Self-reducing `y ∈ Range(C)` -/

/-- Well-formedness of a height-`4 * N` Tree-1 leaf `j = y ++ u ++ p`. -/
@[expose] def validLeaf1 (N : ℕ) (j : List Bool) : Bool :=
  let u := (j.drop (2 * N)).take N
  let p := j.drop (3 * N)
  let r := u.count true
  decide (j.length = 4 * N) &&
    decide (u = List.replicate (N - r) false ++ List.replicate r true) &&
    decide (p.drop (N - r) = List.replicate r false)

open Classical in
/-- Canonical Tree-1 leaf function `f₁(y, r, p) = [∃ suf, C(p.take(N-r) ++ suf) = y] ++ 0^(N-1)`. -/
private noncomputable def f1 (C : List Bool → List Bool) (N : ℕ) (j : List Bool) : List Bool :=
  if validLeaf1 N j then
    let y := j.take (2 * N)
    let u := (j.drop (2 * N)).take N
    let p := j.drop (3 * N)
    let r := u.count true
    let b : Bool := decide (∃ suf : List Bool, suf.length = r ∧ C (p.take (N - r) ++ suf) = y)
    (b :: List.replicate (N - 1) false).take N
  else List.replicate N false

private theorem length_f1 (C : List Bool → List Bool) (N : ℕ) (j : List Bool) :
    (f1 C N j).length = N := by
  unfold f1
  split_ifs
  · simp only [List.length_take, List.length_cons, List.length_replicate]; omega
  · exact List.length_replicate

/-- Tree-1 local target leaf bit computed from strictly lex-earlier leaves via `evalDesc`. -/
@[expose] def leafBit1 (C : List Bool → List Bool) (N : ℕ) (j : List Bool)
    (De : HistreeDesc) : Bool :=
  if !validLeaf1 N j then false
  else
    let y := j.take (2 * N)
    let u := (j.drop (2 * N)).take N
    let p := j.drop (3 * N)
    let r := u.count true
    if r == 0 then decide (clampOut C N p = y)
    else
      let u' := List.replicate (N - (r - 1)) false ++ List.replicate (r - 1) true
      let pref := p.take (N - r)
      let j₀ := y ++ u' ++ pref ++ [false] ++ List.replicate (r - 1) false
      let j₁ := y ++ u' ++ pref ++ [true] ++ List.replicate (r - 1) false
      ((evalDesc C N De j₀).getD []).getD 0 false ||
        ((evalDesc C N De j₁).getD []).getD 0 false

/-- Structural invariants of a Tree-1 child leaf `j_b = y ++ u' ++ p.take (N - r) ++ [b] ++ 0^(r-1)`
built from a valid Tree-1 leaf `j` with `r = ((j.drop (2 * N)).take N).count true ≥ 1`. -/
private theorem validLeaf1_child_spec {N : ℕ} {j : List Bool} (hj : j.length = 4 * N)
    (hval : validLeaf1 N j = true)
    (hr1 : 1 ≤ ((j.drop (2 * N)).take N).count true) (b : Bool) :
    let y := j.take (2 * N)
    let p := j.drop (3 * N)
    let r := ((j.drop (2 * N)).take N).count true
    let u' := List.replicate (N - (r - 1)) false ++ List.replicate (r - 1) true
    let pref := p.take (N - r)
    let j_b := y ++ u' ++ pref ++ [b] ++ List.replicate (r - 1) false
    j_b.length = 4 * N ∧
    validLeaf1 N j_b = true ∧
    BitString.binaryValue j_b < BitString.binaryValue j ∧
    j_b.take (2 * N) = y ∧
    ((j_b.drop (2 * N)).take N).count true = r - 1 ∧
    (j_b.drop (3 * N)).take (N - (r - 1)) = pref ++ [b] := by
  intro y p r u' pref j_b
  change 1 ≤ r at hr1
  set u := (j.drop (2 * N)).take N
  have hy_len : y.length = 2 * N := by
    simp only [y, List.length_take, hj]
    omega
  have hu_len : u.length = N := by
    simp only [u, List.length_take, List.length_drop, hj]
    omega
  have hp_len : p.length = N := by
    simp only [p, List.length_drop, hj]
    omega
  have hr_le : r ≤ N := hu_len ▸ List.count_le_length
  have hu_eq : u = List.replicate (N - r) false ++ List.replicate r true := by
    unfold validLeaf1 at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    exact hval.1.2
  have hpref_len : pref.length = N - r := by simp [pref, hp_len]
  have hu'_len : u'.length = N := by
    simp [u']
    omega
  have hj_split : j = y ++ u ++ p := by
    have h1 : j = j.take (2 * N) ++ j.drop (2 * N) := (List.take_append_drop (2 * N) j).symm
    have h2 : j.drop (2 * N) = (j.drop (2 * N)).take N ++ (j.drop (2 * N)).drop N :=
      (List.take_append_drop N _).symm
    have h3 : (j.drop (2 * N)).drop N = j.drop (3 * N) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [h1, h2, h3, List.append_assoc]
  have hjb_len : j_b.length = 4 * N := by
    simp only [j_b, List.length_append, List.length_singleton, List.length_replicate,
      hy_len, hu'_len, hpref_len]
    omega
  have htail_len : (pref ++ [b] ++ List.replicate (r - 1) false).length = p.length := by
    simp only [List.length_append, List.length_singleton, List.length_replicate,
      hpref_len, hp_len]
    omega
  have hlt : BitString.binaryValue j_b < BitString.binaryValue j := by
    have h1 : j_b = y ++ u' ++ (pref ++ [b] ++ List.replicate (r - 1) false) := by
      simp only [j_b, List.append_assoc]
    rw [h1, hj_split, hu_eq]
    exact binaryValue_unary_step_lt hr1 hr_le htail_len
  have hjb_y : j_b.take (2 * N) = y := by
    have h1 : j_b = y ++ (u' ++ pref ++ [b] ++ List.replicate (r - 1) false) := by
      simp only [j_b, List.append_assoc]
    rw [h1, List.take_left' hy_len]
  have hjb_u : (j_b.drop (2 * N)).take N = u' := by
    have h1 : j_b = y ++ (u' ++ (pref ++ [b] ++ List.replicate (r - 1) false)) := by
      simp only [j_b, List.append_assoc]
    rw [h1, List.drop_left' hy_len, List.take_left' hu'_len]
  have hjb_p : j_b.drop (3 * N) = pref ++ [b] ++ List.replicate (r - 1) false := by
    have h1 : j_b = (y ++ u') ++ (pref ++ [b] ++ List.replicate (r - 1) false) := by
      simp only [j_b, List.append_assoc]
    have hlen3 : (y ++ u').length = 3 * N := by
      simp only [List.length_append, hy_len, hu'_len]
      omega
    rw [h1, List.drop_left' hlen3]
  have hjb_r : ((j_b.drop (2 * N)).take N).count true = r - 1 := by
    rw [hjb_u]
    exact count_true_unary
  have hlen_pb : (pref ++ [b]).length = N - (r - 1) := by
    simp only [List.length_append, List.length_singleton, hpref_len]
    omega
  have hjb_valid : validLeaf1 N j_b = true := by
    unfold validLeaf1
    dsimp only
    rw [hjb_u, hjb_p, hjb_len, show u'.count true = r - 1 from count_true_unary]
    simp only [List.drop_left' hlen_pb, decide_true, Bool.true_and, u']
  refine ⟨hjb_len, hjb_valid, hlt, hjb_y, hjb_r, ?_⟩
  rw [hjb_p]
  exact List.take_left' hlen_pb

/-- Self-reduction correctness of `leafBit1`: if `evalDesc C N De` returns the true Tree-1
existential bit at index `0` on every strictly lex-earlier valid `4 * N`-bit leaf, then
`leafBit1 C N j De` equals the true Tree-1 existential bit on `j` (and `false` when
`validLeaf1 N j = false`). -/
theorem leafBit1_eq {C : List Bool → List Bool} {N : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {j : List Bool} {De : HistreeDesc} (hj : j.length = 4 * N)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N → validLeaf1 N j' = true →
      BitString.binaryValue j' < BitString.binaryValue j →
      ((evalDesc C N De j').getD []).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = ((j'.drop (2 * N)).take N).count true ∧
          C ((j'.drop (3 * N)).take (N - ((j'.drop (2 * N)).take N).count true) ++ suf) =
            j'.take (2 * N)) (Classical.propDecidable _)) :
    leafBit1 C N j De =
      if validLeaf1 N j then
        @decide (∃ suf : List Bool, suf.length = ((j.drop (2 * N)).take N).count true ∧
          C ((j.drop (3 * N)).take (N - ((j.drop (2 * N)).take N).count true) ++ suf) =
            j.take (2 * N)) (Classical.propDecidable _)
      else false := by
  unfold leafBit1
  by_cases hval : validLeaf1 N j = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set y := j.take (2 * N)
    set p := j.drop (3 * N)
    set r := ((j.drop (2 * N)).take N).count true
    have hp_len : p.length = N := by
      simp only [p, List.length_drop, hj]
      omega
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.2
      rw [hr0]
      simp only [decide_eq_true_eq, Nat.sub_zero, List.take_of_length_le hp_len.le,
        clampOut_eq (hC p hp_len)]
      constructor
      · intro h
        exact ⟨[], rfl, by simpa using h⟩
      · rintro ⟨suf, hsuf, hCs⟩
        obtain rfl : suf = [] := List.eq_nil_of_length_eq_zero hsuf
        simpa using hCs
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hr1 : 1 ≤ r := by omega
      have hchild (b : Bool) :
          let u' := List.replicate (N - (r - 1)) false ++ List.replicate (r - 1) true
          let j_b := y ++ u' ++ p.take (N - r) ++ [b] ++ List.replicate (r - 1) false
          ((evalDesc C N De j_b).getD []).getD 0 false =
            @decide (∃ suf : List Bool, suf.length = r - 1 ∧
              C (p.take (N - r) ++ [b] ++ suf) = y) (Classical.propDecidable _) := by
        intro u' j_b
        obtain ⟨hjb_len, hjb_valid, hlt, hjb_y, hjb_r, hjb_tp⟩ :=
          validLeaf1_child_spec hj hval hr1 b
        change j_b.length = 4 * N at hjb_len
        change validLeaf1 N j_b = true at hjb_valid
        change BitString.binaryValue j_b < BitString.binaryValue j at hlt
        change j_b.take (2 * N) = y at hjb_y
        change ((j_b.drop (2 * N)).take N).count true = r - 1 at hjb_r
        change (j_b.drop (3 * N)).take (N - (r - 1)) = p.take (N - r) ++ [b] at hjb_tp
        rw [hprev j_b hjb_len hjb_valid hlt]
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq, hjb_y, hjb_r, hjb_tp]
      rw [hchild false, hchild true]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.append_assoc, List.singleton_append]
      exact exists_cons_iff_or hr1 fun suf => C (p.take (N - r) ++ suf) = y
  · have hvalf : validLeaf1 N j = false := Bool.eq_false_iff.2 hval
    simp only [hvalf, Bool.not_false, ↓reduceIte, Bool.false_eq_true]

/-- Oracle-free deterministic leaf resolver for Tree 1. -/
private def res1 (C : List Bool → List Bool) (N : ℕ)
    (j a₁ a₂ : List Bool) (De : HistreeDesc) : Bool :=
  resolveBitLeaf N (leafBit1 C N j De) a₁ a₂

private theorem res1_correct {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    (j a₁ a₂ : List Bool) (De : HistreeDesc)
    (hj : j.length = 4 * N) (ha₁ : a₁.length = N)
    (hor : a₁ = f1 C N j ∨ a₂ = f1 C N j)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N →
      BitString.binaryValue j' < BitString.binaryValue j →
      (evalDesc C N De j').getD [] = f1 C N j') :
    res1 C N j a₁ a₂ De = decide (a₁ = f1 C N j) := by
  have hhead (b : Bool) : (b :: List.replicate (N - 1) false).take N =
      b :: List.replicate (N - 1) false := List.take_of_length_le (by simp; omega)
  exact resolveBitLeaf_of_pad hN (valid := validLeaf1 N) (f := f1 C N) (fun _ => rfl) ha₁ hor <|
    leafBit1_eq hC hj fun j' hj' hv' hlt' => by
      rw [hprev j' hj' hlt']
      unfold f1
      simp only [hv', ↓reduceIte, hhead, List.getD_cons_zero]

/-- One prefix-search step of `inRangeViaG1`: append `false` if GGM Tree 1 predicts a solution
starting with `p ++ [false]`, else append `true`. -/
private def inRangeStep (C : List Bool → List Bool) (N : ℕ) (r₁ y p : List Bool) : List Bool :=
  let t := p.length
  let r_next := N - 1 - t
  let u_next := List.replicate (t + 1) false ++ List.replicate r_next true
  let p_try := p ++ [false] ++ List.replicate r_next false
  let b := (ggmEval C N r₁ (y ++ u_next ++ p_try)).getD 0 false
  p ++ [!b]

/-- Deterministic `y ∈ Range(C)` decider powered by a compressed Tree-1 root seed `r₁`, verifying
its final candidate preimage `p` directly against `C` [Li2024]. -/
def inRangeViaG1 (C : List Bool → List Bool) (N : ℕ) (r₁ y : List Bool) : Bool :=
  let p := (inRangeStep C N r₁ y)^[N] []
  decide (clampOut C N p = y)

private theorem length_inRangeStep_iterate (C : List Bool → List Bool) (N : ℕ)
    (r₁ y : List Bool) (t : ℕ) : ((inRangeStep C N r₁ y)^[t] []).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp [inRangeStep, ih]

/-- Soundness of `inRangeViaG1` (unconditional, for ANY `r₁`!). -/
theorem inRangeViaG1_sound {C : List Bool → List Bool} {N : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) (r₁ y : List Bool)
    (h : inRangeViaG1 C N r₁ y = true) :
    ∃ x : List Bool, x.length = N ∧ C x = y := by
  unfold inRangeViaG1 at h
  dsimp only at h
  have hlen : ((inRangeStep C N r₁ y)^[N] []).length = N := length_inRangeStep_iterate C N r₁ y N
  rw [clampOut_eq (hC _ hlen), decide_eq_true_eq] at h
  exact ⟨_, hlen, h⟩

/-- Exact completeness of `inRangeViaG1` whenever `ggmEval C N r₁` outputs the Tree-1 bit on every
valid leaf `j` of length `4 * N`. -/
theorem inRangeViaG1_iff_of_validLeaf1 {C : List Bool → List Bool} {N : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ : List Bool}
    (hr₁ : ∀ j : List Bool, j.length = 4 * N → validLeaf1 N j = true →
      (ggmEval C N r₁ j).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = ((j.drop (2 * N)).take N).count true ∧
          C ((j.drop (3 * N)).take (N - ((j.drop (2 * N)).take N).count true) ++ suf) =
            j.take (2 * N)) (Classical.propDecidable _))
    {y : List Bool} (hy : y.length = 2 * N) :
    inRangeViaG1 C N r₁ y = true ↔ ∃ x : List Bool, x.length = N ∧ C x = y := by
  classical
  refine ⟨inRangeViaG1_sound hC r₁ y, fun ⟨x, hx, hCx⟩ => ?_⟩
  have hinv (t : ℕ) (ht : t ≤ N) :
      ∃ suf : List Bool, suf.length = N - t ∧ C ((inRangeStep C N r₁ y)^[t] [] ++ suf) = y := by
    induction t with
    | zero => exact ⟨x, by omega, by simpa using hCx⟩
    | succ t ih =>
      obtain ⟨suf, hsuf, hCs⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set p := (inRangeStep C N r₁ y)^[t] []
      have hp_len : p.length = t := length_inRangeStep_iterate C N r₁ y t
      unfold inRangeStep
      dsimp only
      rw [hp_len]
      set r_next := N - 1 - t
      set u_next := List.replicate (t + 1) false ++ List.replicate r_next true
      set p_try := p ++ [false] ++ List.replicate r_next false
      have hu_len : u_next.length = N := by simp [u_next, r_next]; omega
      have hp_try_len : p_try.length = N := by simp [p_try, hp_len, r_next]; omega
      have hleaf_len : (y ++ u_next ++ p_try).length = 4 * N := by
        simp only [List.length_append, hy, hu_len, hp_try_len]; omega
      have hcnt : u_next.count true = r_next := by
        simp [u_next, List.count_append, List.count_replicate]
      have hy' : (y ++ u_next ++ p_try).take (2 * N) = y := by
        rw [List.append_assoc, List.take_left' hy]
      have hu' : ((y ++ u_next ++ p_try).drop (2 * N)).take N = u_next := by
        rw [List.append_assoc, List.drop_left' hy, List.take_left' hu_len]
      have hp' : (y ++ u_next ++ p_try).drop (3 * N) = p_try := by
        have h3 : (y ++ u_next).length = 3 * N := by simp [hy, hu_len]; omega
        rw [List.drop_left' h3]
      have hsub : N - r_next = t + 1 := by omega
      have hlen_p0 : (p ++ [false]).length = t + 1 := by simp [hp_len]
      have hleaf_val : validLeaf1 N (y ++ u_next ++ p_try) = true := by
        unfold validLeaf1
        dsimp only
        rw [hleaf_len, hu', hp', hcnt, hsub, List.drop_left' hlen_p0]
        simp [u_next]
      have hggm := hr₁ (y ++ u_next ++ p_try) hleaf_len hleaf_val
      rw [hy', hu', hp', hcnt, hsub, List.take_left' hlen_p0] at hggm
      rw [hggm]
      by_cases hex0 : ∃ s : List Bool, s.length = r_next ∧ C (p ++ [false] ++ s) = y
      · rw [decide_eq_true hex0, Bool.not_true]
        obtain ⟨s, hs, hC0⟩ := hex0
        exact ⟨s, by omega, hC0⟩
      · rw [decide_eq_false hex0, Bool.not_false]
        cases suf with
        | nil => simp at hsuf; omega
        | cons b rest =>
          cases b
          · exact absurd ⟨rest, by simp at hsuf; omega, by simpa [List.append_assoc] using hCs⟩ hex0
          · exact ⟨rest, by simp at hsuf; omega, by simpa [List.append_assoc] using hCs⟩
  obtain ⟨suf, hsuf, hCs⟩ := hinv N le_rfl
  obtain rfl : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
  unfold inRangeViaG1
  dsimp only
  rw [clampOut_eq (hC _ (length_inRangeStep_iterate C N r₁ y N)), decide_eq_true_eq]
  simpa using hCs

/-- Exact completeness of `inRangeViaG1` when `r₁` computes `f1 C N`. -/
private theorem inRangeViaG1_iff_of_ggm_eq_f1 {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ : List Bool}
    (hr₁ : ∀ j : List Bool, j.length = 4 * N → ggmEval C N r₁ j = f1 C N j)
    {y : List Bool} (hy : y.length = 2 * N) :
    inRangeViaG1 C N r₁ y = true ↔ ∃ x : List Bool, x.length = N ∧ C x = y := by
  refine inRangeViaG1_iff_of_validLeaf1 hC (fun j hj hval => ?_) hy
  rw [hr₁ j hj]
  unfold f1
  simp only [hval, ↓reduceIte]
  have htake_N : ∀ b : Bool, (b :: List.replicate (N - 1) false).take N =
      b :: List.replicate (N - 1) false := fun _ => List.take_of_length_le (by simp; omega)
  rw [htake_N, List.getD_cons_zero]

/-! ### Tree 2: Self-reducing `∃ suf, q ++ suf ∉ Range(C)` -/

/-- Well-formedness of a height-`4 * N` Tree-2 leaf `j = u ++ q`. -/
@[expose] def validLeaf2 (N : ℕ) (j : List Bool) : Bool :=
  let u := j.take (2 * N)
  let q := j.drop (2 * N)
  let r := u.count true
  decide (j.length = 4 * N) &&
    decide (u = List.replicate (2 * N - r) false ++ List.replicate r true) &&
    decide (q.drop (2 * N - r) = List.replicate r false)

open Classical in
/-- Canonical Tree-2 leaf function `f₂(r, q)` deciding whether some `r`-bit suffix extends
`q.take (2N - r)` outside `inRangeViaG1`. -/
private noncomputable def f2 (C : List Bool → List Bool) (N : ℕ) (r₁ j : List Bool) :
    List Bool :=
  if validLeaf2 N j then
    let u := j.take (2 * N)
    let q := j.drop (2 * N)
    let r := u.count true
    let b : Bool := decide (∃ suf : List Bool, suf.length = r ∧
      inRangeViaG1 C N r₁ (q.take (2 * N - r) ++ suf) = false)
    (b :: List.replicate (N - 1) false).take N
  else List.replicate N false

private theorem length_f2 (C : List Bool → List Bool) (N : ℕ) (r₁ j : List Bool) :
    (f2 C N r₁ j).length = N := by
  unfold f2
  split_ifs
  · simp only [List.length_take, List.length_cons, List.length_replicate]; omega
  · exact List.length_replicate

/-- Tree-2 local target leaf bit computed from strictly lex-earlier leaves via `evalDesc`. -/
@[expose] def leafBit2 (C : List Bool → List Bool) (N : ℕ) (r₁ : List Bool) (j : List Bool)
    (De : HistreeDesc) : Bool :=
  if !validLeaf2 N j then false
  else
    let u := j.take (2 * N)
    let q := j.drop (2 * N)
    let r := u.count true
    if r == 0 then !inRangeViaG1 C N r₁ q
    else
      let u' := List.replicate (2 * N - (r - 1)) false ++ List.replicate (r - 1) true
      let pref := q.take (2 * N - r)
      let j₀ := u' ++ pref ++ [false] ++ List.replicate (r - 1) false
      let j₁ := u' ++ pref ++ [true] ++ List.replicate (r - 1) false
      ((evalDesc C N De j₀).getD []).getD 0 false ||
        ((evalDesc C N De j₁).getD []).getD 0 false

/-- Self-reduction correctness of `leafBit2`: if `evalDesc C N De` returns the true Tree-2
existential bit at index `0` on every strictly lex-earlier valid `4 * N`-bit leaf, then
`leafBit2 C N r₁ j De` equals the true Tree-2 existential bit on `j` (and `false` when
`validLeaf2 N j = false`). -/
theorem leafBit2_eq {C : List Bool → List Bool} {N : ℕ} (r₁ : List Bool)
    {j : List Bool} {De : HistreeDesc} (hj : j.length = 4 * N)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N → validLeaf2 N j' = true →
      BitString.binaryValue j' < BitString.binaryValue j →
      ((evalDesc C N De j').getD []).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = (j'.take (2 * N)).count true ∧
          inRangeViaG1 C N r₁
            ((j'.drop (2 * N)).take (2 * N - (j'.take (2 * N)).count true) ++ suf) =
            false) (Classical.propDecidable _)) :
    leafBit2 C N r₁ j De =
      if validLeaf2 N j then
        @decide (∃ suf : List Bool, suf.length = (j.take (2 * N)).count true ∧
          inRangeViaG1 C N r₁
            ((j.drop (2 * N)).take (2 * N - (j.take (2 * N)).count true) ++ suf) =
            false) (Classical.propDecidable _)
      else false := by
  unfold leafBit2
  by_cases hval : validLeaf2 N j = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set u := j.take (2 * N)
    set q := j.drop (2 * N)
    set r := u.count true
    have hu_len : u.length = 2 * N := by simp only [u, List.length_take, hj]; omega
    have hq_len : q.length = 2 * N := by simp only [q, List.length_drop, hj]; omega
    have hr_le : r ≤ 2 * N := hu_len ▸ List.count_le_length
    have hval' := hval
    unfold validLeaf2 at hval'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval'
    obtain ⟨⟨_, hu_eq⟩, _⟩ := hval'
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.2
      rw [hr0]
      simp only [Bool.not_eq_true', decide_eq_true_eq, Nat.sub_zero,
        List.take_of_length_le hq_len.le]
      constructor
      · intro h; exact ⟨[], rfl, by simpa using h⟩
      · rintro ⟨suf, hsuf, hCs⟩
        obtain rfl : suf = [] := List.eq_nil_of_length_eq_zero hsuf
        simpa using hCs
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hr1 : 1 ≤ r := by omega
      set u' := List.replicate (2 * N - (r - 1)) false ++ List.replicate (r - 1) true
      set pref := q.take (2 * N - r)
      have hpref_len : pref.length = 2 * N - r := by simp [pref, hq_len]
      have hu'_len : u'.length = 2 * N := by simp [u']; omega
      have hj_split : j = u ++ q := (List.take_append_drop (2 * N) j).symm
      have hchild (b : Bool) :
          let j_b := u' ++ pref ++ [b] ++ List.replicate (r - 1) false
          ((evalDesc C N De j_b).getD []).getD 0 false =
            @decide (∃ suf : List Bool, suf.length = r - 1 ∧
              inRangeViaG1 C N r₁ (pref ++ [b] ++ suf) = false)
              (Classical.propDecidable _) := by
        intro j_b
        have hjb_len : j_b.length = 4 * N := by
          simp only [j_b, List.length_append, List.length_singleton, List.length_replicate,
            hu'_len, hpref_len]; omega
        have htail_len : (pref ++ [b] ++ List.replicate (r - 1) false).length = q.length := by
          simp only [List.length_append, List.length_singleton, List.length_replicate,
            hpref_len, hq_len]; omega
        have hlt : BitString.binaryValue j_b < BitString.binaryValue j := by
          have h1 : j_b = [] ++ u' ++ (pref ++ [b] ++ List.replicate (r - 1) false) := by
            simp only [j_b, List.nil_append, List.append_assoc]
          have h2 : j = [] ++ u ++ q := by simpa only [List.nil_append] using hj_split
          have hu_eq' : u = List.replicate (2 * N - r) false ++ List.replicate r true := hu_eq
          rw [h1, h2, hu_eq']
          exact binaryValue_unary_step_lt hr1 hr_le htail_len
        have hjb_u : j_b.take (2 * N) = u' := by
          have h1 : j_b = u' ++ (pref ++ [b] ++ List.replicate (r - 1) false) := by
            simp only [j_b, List.append_assoc]
          rw [h1, List.take_left' hu'_len]
        have hjb_q : j_b.drop (2 * N) = pref ++ [b] ++ List.replicate (r - 1) false := by
          have h1 : j_b = u' ++ (pref ++ [b] ++ List.replicate (r - 1) false) := by
            simp only [j_b, List.append_assoc]
          rw [h1, List.drop_left' hu'_len]
        have hjb_r : (j_b.take (2 * N)).count true = r - 1 := by
          rw [hjb_u]; exact count_true_unary
        have hlen_pb : (pref ++ [b]).length = 2 * N - (r - 1) := by
          simp only [List.length_append, List.length_singleton, hpref_len]; omega
        have hjb_valid : validLeaf2 N j_b = true := by
          unfold validLeaf2
          dsimp only
          rw [hjb_u, hjb_q, hjb_len]
          have hcr : u'.count true = r - 1 := count_true_unary
          rw [hcr]
          simp only [List.drop_left' hlen_pb, decide_true, Bool.true_and, u']
        rw [hprev j_b hjb_len hjb_valid hlt]
        have htake_pb : (pref ++ [b] ++ List.replicate (r - 1) false).take
            (2 * N - (r - 1)) = pref ++ [b] := List.take_left' hlen_pb
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq, hjb_q, hjb_r, htake_pb]
      rw [hchild false, hchild true]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.append_assoc, List.singleton_append]
      exact exists_cons_iff_or hr1 fun suf => inRangeViaG1 C N r₁ (pref ++ suf) = false
  · have hvalf : validLeaf2 N j = false := Bool.eq_false_iff.2 hval
    simp only [hvalf, Bool.not_false, ↓reduceIte, Bool.false_eq_true]

/-- Oracle-free deterministic leaf resolver for Tree 2. -/
private def res2 (C : List Bool → List Bool) (N : ℕ) (r₁ : List Bool)
    (j a₁ a₂ : List Bool) (De : HistreeDesc) : Bool :=
  resolveBitLeaf N (leafBit2 C N r₁ j De) a₁ a₂

private theorem res2_correct {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N) (r₁ : List Bool)
    (j a₁ a₂ : List Bool) (De : HistreeDesc)
    (hj : j.length = 4 * N) (ha₁ : a₁.length = N)
    (hor : a₁ = f2 C N r₁ j ∨ a₂ = f2 C N r₁ j)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N →
      BitString.binaryValue j' < BitString.binaryValue j →
      (evalDesc C N De j').getD [] = f2 C N r₁ j') :
    res2 C N r₁ j a₁ a₂ De = decide (a₁ = f2 C N r₁ j) := by
  have hhead (b : Bool) : (b :: List.replicate (N - 1) false).take N =
      b :: List.replicate (N - 1) false := List.take_of_length_le (by simp; omega)
  exact resolveBitLeaf_of_pad hN (valid := validLeaf2 N) (f := f2 C N r₁) (fun _ => rfl) ha₁ hor <|
    leafBit2_eq r₁ hj fun j' hj' hv' hlt' => by
      rw [hprev j' hj' hlt']
      unfold f2
      simp only [hv', ↓reduceIte, hhead, List.getD_cons_zero]

/-- One prefix-search step of `lexFirstNonImage`. -/
private def lexFirstStep (C : List Bool → List Bool) (N : ℕ) (r₂ q : List Bool) : List Bool :=
  let t := q.length
  let r_next := 2 * N - 1 - t
  let u_next := List.replicate (t + 1) false ++ List.replicate r_next true
  let q_try := q ++ [false] ++ List.replicate r_next false
  let b := (ggmEval C N r₂ (u_next ++ q_try)).getD 0 false
  q ++ [!b]

/-- Recover the lexicographically first non-image of `C` from compressed Tree-2 root seed `r₂`. -/
def lexFirstNonImage (C : List Bool → List Bool) (N : ℕ) (r₂ : List Bool) : List Bool :=
  (lexFirstStep C N r₂)^[2 * N] []

private theorem length_lexFirstStep_iterate (C : List Bool → List Bool) (N : ℕ)
    (r₂ : List Bool) (t : ℕ) : ((lexFirstStep C N r₂)^[t] []).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp [lexFirstStep, ih]

/-- Pigeonhole principle: for `1 ≤ N`, any map `C : {0, 1}^N → {0, 1}^{2N}` misses some `2N`-bit
string. -/
private theorem exists_nonImage {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N) :
    ∃ y : List Bool, y.length = 2 * N ∧ ∀ x : List Bool, x.length = N → C x ≠ y := by
  classical
  let g : BitString N → BitString (2 * N) := fun x => BitString.ofList (2 * N) (C (List.ofFn x))
  have hcard : Fintype.card (BitString N) < Fintype.card (BitString (2 * N)) := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hns : ¬Function.Surjective g := fun h =>
    not_lt_of_ge (Fintype.card_le_of_surjective g h) hcard
  rw [Function.Surjective] at hns
  push Not at hns
  obtain ⟨y, hy⟩ := hns
  refine ⟨List.ofFn y, List.length_ofFn, fun x hx hCx => ?_⟩
  apply hy (fun i => x[i.val]'(hx ▸ i.isLt))
  have hof : List.ofFn (fun i : Fin N => x[i.val]'(hx ▸ i.isLt)) = x := by
    apply List.ext_getElem (by simp [hx])
    intro i hi₁ _; simp
  ext i
  simp only [g, hof, hCx, BitString.ofList, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [i.isLt] : i.val < (List.ofFn y).length),
    Option.getD_some, List.getElem_ofFn]

/-- Whenever `inRangeViaG1 C N r₁` decides membership in `Range(C)` on `2 * N`-bit strings and
`ggmEval C N r₂` outputs the Tree-2 bit on every valid leaf `j` of length `4 * N`,
`lexFirstNonImage C N r₂` outputs a `2 * N`-bit non-image of `C`. -/
theorem lexFirstNonImage_spec_of_validLeaf2 {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ r₂ : List Bool}
    (hr₁ : ∀ y : List Bool, y.length = 2 * N →
      (inRangeViaG1 C N r₁ y = true ↔ ∃ x : List Bool, x.length = N ∧ C x = y))
    (hr₂ : ∀ j : List Bool, j.length = 4 * N → validLeaf2 N j = true →
      (ggmEval C N r₂ j).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = (j.take (2 * N)).count true ∧
          inRangeViaG1 C N r₁ ((j.drop (2 * N)).take (2 * N - (j.take (2 * N)).count true) ++
            suf) = false) (Classical.propDecidable _)) :
    (lexFirstNonImage C N r₂).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ lexFirstNonImage C N r₂ := by
  classical
  obtain ⟨y₀, hy₀, hny₀⟩ := exists_nonImage (C := C) hN
  have hbase : inRangeViaG1 C N r₁ y₀ = false :=
    Bool.eq_false_iff.2 fun h => let ⟨x, hx, hCx⟩ := inRangeViaG1_sound hC r₁ y₀ h; hny₀ x hx hCx
  have hinv (t : ℕ) (ht : t ≤ 2 * N) :
      ∃ suf : List Bool, suf.length = 2 * N - t ∧
        inRangeViaG1 C N r₁ ((lexFirstStep C N r₂)^[t] [] ++ suf) = false := by
    induction t with
    | zero => exact ⟨y₀, by omega, by simpa using hbase⟩
    | succ t ih =>
      obtain ⟨suf, hsuf, hCs⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set q := (lexFirstStep C N r₂)^[t] []
      have hq_len : q.length = t := length_lexFirstStep_iterate C N r₂ t
      unfold lexFirstStep
      dsimp only
      rw [hq_len]
      set r_next := 2 * N - 1 - t
      set u_next := List.replicate (t + 1) false ++ List.replicate r_next true
      set q_try := q ++ [false] ++ List.replicate r_next false
      have hu_len : u_next.length = 2 * N := by simp [u_next, r_next]; omega
      have hq_try_len : q_try.length = 2 * N := by simp [q_try, hq_len, r_next]; omega
      have hleaf_len : (u_next ++ q_try).length = 4 * N := by
        simp only [List.length_append, hu_len, hq_try_len]; omega
      have hcnt : u_next.count true = r_next := by
        simp [u_next, List.count_append, List.count_replicate]
      have hsub : 2 * N - r_next = t + 1 := by omega
      have hlen_q0 : (q ++ [false]).length = t + 1 := by simp [hq_len]
      have hleaf_val : validLeaf2 N (u_next ++ q_try) = true := by
        unfold validLeaf2
        dsimp only
        rw [hleaf_len, List.take_left' hu_len, List.drop_left' hu_len, hcnt, hsub,
          List.drop_left' hlen_q0]
        simp [u_next]
      have hggm := hr₂ (u_next ++ q_try) hleaf_len hleaf_val
      rw [List.take_left' hu_len, List.drop_left' hu_len, hcnt, hsub,
        List.take_left' hlen_q0] at hggm
      rw [hggm]
      by_cases hex0 : ∃ s : List Bool, s.length = r_next ∧
          inRangeViaG1 C N r₁ (q ++ [false] ++ s) = false
      · rw [decide_eq_true hex0, Bool.not_true]
        obtain ⟨s, hs, hC0⟩ := hex0
        exact ⟨s, by omega, hC0⟩
      · rw [decide_eq_false hex0, Bool.not_false]
        cases suf with
        | nil => simp at hsuf; omega
        | cons b rest =>
          cases b
          · exact absurd ⟨rest, by simp at hsuf; omega, by simpa [List.append_assoc] using hCs⟩ hex0
          · exact ⟨rest, by simp at hsuf; omega, by simpa [List.append_assoc] using hCs⟩
  obtain ⟨suf, hsuf, hfalse⟩ := hinv (2 * N) le_rfl
  obtain rfl : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hlen : (lexFirstNonImage C N r₂).length = 2 * N := by
    unfold lexFirstNonImage; exact length_lexFirstStep_iterate C N r₂ (2 * N)
  refine ⟨hlen, fun x hx hCx => ?_⟩
  have htrue : inRangeViaG1 C N r₁ (lexFirstNonImage C N r₂) = true :=
    (hr₁ _ hlen).2 ⟨x, hx, hCx⟩
  simp only [List.append_nil] at hfalse
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- When `r₁` computes `f1` and `r₂` computes `f2 r₁`, `lexFirstNonImage` outputs a `2 * N`-bit
non-image of `C`. -/
private theorem lexFirstNonImage_spec {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ r₂ : List Bool}
    (hr₁ : ∀ j : List Bool, j.length = 4 * N → ggmEval C N r₁ j = f1 C N j)
    (hr₂ : ∀ j : List Bool, j.length = 4 * N → ggmEval C N r₂ j = f2 C N r₁ j) :
    (lexFirstNonImage C N r₂).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ lexFirstNonImage C N r₂ := by
  refine lexFirstNonImage_spec_of_validLeaf2 hN hC
    (fun y hy => inRangeViaG1_iff_of_ggm_eq_f1 hN hC hr₁ hy) (fun j hj hval => ?_)
  rw [hr₂ j hj]
  unfold f2
  simp only [hval, ↓reduceIte]
  have htake_N : ∀ b : Bool, (b :: List.replicate (N - 1) false).take N =
      b :: List.replicate (N - 1) false := fun _ => List.take_of_length_le (by simp; omega)
  rw [htake_N, List.getD_cons_zero]

/-! ### Two-tree `avoidSelect` and `avoidSelectBits` -/

/-- Fixed witness bit-length for the two-tree `Histree` range-avoidance selector at width `N`. -/
@[expose] def avoidWitnessLen (N : ℕ) : ℕ := 2 * descBitLen N (4 * N)

/-- Two-tree deterministic range-avoidance selector on pairs of `HistreeDesc`s [Li2024]. -/
def avoidSelect (C : List Bool → List Bool) (N : ℕ)
    (D_Y D_N : HistreeDesc × HistreeDesc) : List Bool :=
  let D₁ := selectDesc C N (4 * N) (res1 C N) D_Y.1 D_N.1
  if D₁.isFailed then D₁.vL ++ D₁.vR
  else
    let D₂ := selectDesc C N (4 * N) (res2 C N D₁.rootSeed) D_Y.2 D_N.2
    if D₂.isFailed then D₂.vL ++ D₂.vR
    else lexFirstNonImage C N D₂.rootSeed

/-- Two-tree deterministic range-avoidance selector operating directly on raw bit strings. -/
def avoidSelectBits (C : List Bool → List Bool) (N : ℕ) (wY wN : List Bool) : List Bool :=
  let L := descBitLen N (4 * N)
  let D_Y := (decodeDesc N (4 * N) (wY.take L), decodeDesc N (4 * N) (wY.drop L))
  let D_N := (decodeDesc N (4 * N) (wN.take L), decodeDesc N (4 * N) (wN.drop L))
  avoidSelect C N D_Y D_N

/-- **Master Range-Avoidance Specification (`Avoid ∈ sv-FS₂P`)** [Li2024]:
for every `1 ≤ N` and every length-doubling map `C : {0, 1}^N → {0, 1}^{2N}`, there exist a
canonical witness `w*` (`|w*| = avoidWitnessLen N`) and a canonical `2 * N`-bit string
`y* ∉ Range(C)` such that `avoidSelectBits C N w* w' = avoidSelectBits C N w' w* = y*` for EVERY
`w' : List Bool`. -/
theorem avoidSelectBits_spec {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) :
    ∃ (wstar ystar : List Bool),
      wstar.length = avoidWitnessLen N ∧
      ystar.length = 2 * N ∧
      (∀ x : List Bool, x.length = N → C x ≠ ystar) ∧
      ∀ w' : List Bool,
        avoidSelectBits C N wstar w' = ystar ∧ avoidSelectBits C N w' wstar = ystar := by
  let D1star := canonicalHistreeDesc C N (4 * N) (f1 C N)
  have hwf1 : D1star.wellFormed N (4 * N) = true :=
    canonicalHistreeDesc_wellFormed (fun j _ => length_f1 C N j)
  let r₁ := D1star.rootSeed
  let D2star := canonicalHistreeDesc C N (4 * N) (f2 C N r₁)
  have hwf2 : D2star.wellFormed N (4 * N) = true :=
    canonicalHistreeDesc_wellFormed (fun j _ => length_f2 C N r₁ j)
  let L := descBitLen N (4 * N)
  let wstar := encodeDesc N (4 * N) D1star ++ encodeDesc N (4 * N) D2star
  have hl1 : (encodeDesc N (4 * N) D1star).length = L := length_encodeDesc hwf1
  have hl2 : (encodeDesc N (4 * N) D2star).length = L := length_encodeDesc hwf2
  have hwstar_len : wstar.length = avoidWitnessLen N := by
    simp only [wstar, avoidWitnessLen, List.length_append, hl1, hl2, L]; omega
  have hdec1 : decodeDesc N (4 * N) (wstar.take L) = D1star := by
    dsimp only [wstar]
    rw [List.take_left' hl1]
    simpa only [List.append_nil] using decodeDesc_encodeDesc_append hwf1 []
  have hdec2 : decodeDesc N (4 * N) (wstar.drop L) = D2star := by
    dsimp only [wstar]
    rw [List.drop_left' hl1]
    simpa only [List.append_nil] using decodeDesc_encodeDesc_append hwf2 []
  let ystar : List Bool :=
    if D1star.isFailed then D1star.vL ++ D1star.vR
    else if D2star.isFailed then D2star.vL ++ D2star.vR
    else lexFirstNonImage C N D2star.rootSeed
  have hsel1 (D' : HistreeDesc) :
      selectDesc C N (4 * N) (res1 C N) D1star D' = D1star ∧
      selectDesc C N (4 * N) (res1 C N) D' D1star = D1star :=
    selectDesc_honest hC (fun j _ => length_f1 C N j)
      (fun j a₁ a₂ De hj ha₁ _ _ hor hprev =>
        res1_correct hN hC j a₁ a₂ De hj ha₁ hor hprev) D'
  have hsel2 (D' : HistreeDesc) :
      selectDesc C N (4 * N) (res2 C N r₁) D2star D' = D2star ∧
      selectDesc C N (4 * N) (res2 C N r₁) D' D2star = D2star :=
    selectDesc_honest hC (fun j _ => length_f2 C N r₁ j)
      (fun j a₁ a₂ De hj ha₁ _ _ hor hprev =>
        res2_correct hN r₁ j a₁ a₂ De hj ha₁ hor hprev) D'
  have hystar : ystar.length = 2 * N ∧ ∀ x : List Bool, x.length = N → C x ≠ ystar := by
    dsimp only [ystar]
    cases hf1 : D1star.isFailed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr₁_eval := canonicalHistreeDesc_inRange_eval hC (fun j _ => length_f1 C N j) hf1
      cases hf2 : D2star.isFailed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr₂_eval := canonicalHistreeDesc_inRange_eval hC (fun j _ => length_f2 C N r₁ j) hf2
        exact lexFirstNonImage_spec hN hC hr₁_eval hr₂_eval
      · simp only [↓reduceIte]
        have hwf2' := hwf2
        unfold HistreeDesc.wellFormed at hwf2'
        simp only [hf2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hwf2'
        refine ⟨by simp [hwf2'.1.2, hwf2'.2]; omega,
          canonicalHistreeDesc_failed_not_in_range (fun j _ => length_f2 C N r₁ j) hf2⟩
    · simp only [↓reduceIte]
      have hwf1' := hwf1
      unfold HistreeDesc.wellFormed at hwf1'
      simp only [hf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hwf1'
      refine ⟨by simp [hwf1'.1.2, hwf1'.2]; omega,
        canonicalHistreeDesc_failed_not_in_range (fun j _ => length_f1 C N j) hf1⟩
  refine ⟨wstar, ystar, hwstar_len, hystar.1, hystar.2, fun w' => ?_⟩
  constructor
  · unfold avoidSelectBits avoidSelect
    dsimp only
    rw [hdec1, hdec2, (hsel1 _).1]
    cases hf1 : D1star.isFailed
    · simp only [hf1, Bool.false_eq_true, ↓reduceIte, ystar]
      rw [(hsel2 _).1]
    · simp [ystar, hf1]
  · unfold avoidSelectBits avoidSelect
    dsimp only
    rw [hdec1, hdec2, (hsel1 _).2]
    cases hf1 : D1star.isFailed
    · simp only [hf1, Bool.false_eq_true, ↓reduceIte, ystar]
      rw [(hsel2 _).2]
    · simp [ystar, hf1]

/-! ### Polynomial-time computability of `avoidSelectBits` and `rangeAvoidance_sv_FS2P` -/

/-- Polynomial-time computability of `inRangeViaG1`, parametric in any polynomial-time map `C`. -/
theorem computableInPolyTime_inRangeViaG1 {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {r₁ y : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hr₁ : ComputableInPolyTime r₁ encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => inRangeViaG1 (C (par a)) (N a) (r₁ a) (y a)) encIn encBool := by
  let encPar := encProd (encProd encP encUnary) (encProd encBits encBits)
  have hstep : ComputableInPolyTime
      (fun p : ((π × ℕ) × (List Bool × List Bool)) × List Bool =>
        inRangeStep (C p.1.1.1) p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd encPar encBits) encBits := by
    let encS := encProd encPar encBits
    unfold inRangeStep
    have hggm := computableInPolyTime_ggmEval (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × (List Bool × List Bool)) × List Bool => p.1.1.1)
      (N := fun p => p.1.1.2) (seed := fun p => p.1.2.1)
      (path := fun p => p.1.2.2 ++ (List.replicate (p.2.length + 1) false ++
        List.replicate (p.1.1.2 - 1 - p.2.length) true) ++
        (p.2 ++ [false] ++ List.replicate (p.1.1.2 - 1 - p.2.length) false))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    have hbit : ComputableInPolyTime
        (fun p : ((π × ℕ) × (List Bool × List Bool)) × List Bool =>
          (ggmEval (C p.1.1.1) p.1.1.2 p.1.2.1
            (p.1.2.2 ++ (List.replicate (p.2.length + 1) false ++
              List.replicate (p.1.1.2 - 1 - p.2.length) true) ++
              (p.2 ++ [false] ++ List.replicate (p.1.1.2 - 1 - p.2.length) false))).getD 0 false)
        encS encBool := by fun_prop
    have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact ComputableInPolyTime.bitsAppend (by fun_prop) (hsingle.comp (by fun_prop))
  have hloop : ComputableInPolyTime
      (fun a => (inRangeStep (C (par a)) (N a) (r₁ a) (y a))^[N a] []) encIn encBits := by
    refine ComputableInPolyTime.iterateWith (encPar := encPar) (encState := encBits)
      (par := fun a => ((par a, N a), (r₁ a, y a))) (count := N) (init := fun _ => [])
      (step := fun q p => inRangeStep (C q.1.1) q.1.2 q.2.1 q.2.2 p)
      ((hpar.prod hN).prod (hr₁.prod hy)) hN (by fun_prop) hstep hN.polyBounded fun a i hi => ?_
    rw [encBits_apply, length_inRangeStep_iterate]
    exact hi
  unfold inRangeViaG1
  have hcl := computableInPolyTime_clampOut (encIn := encIn) hpar hN hloop hC
  exact hcl.decide_eq' hy

/-- Polynomial-time computability of `lexFirstNonImage`, parametric in any polynomial-time map `C`.
-/
theorem computableInPolyTime_lexFirstNonImage {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {r₂ : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hr₂ : ComputableInPolyTime r₂ encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => lexFirstNonImage (C (par a)) (N a) (r₂ a)) encIn encBits := by
  let encPar := encProd (encProd encP encUnary) encBits
  have hstep : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × List Bool =>
        lexFirstStep (C p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd encPar encBits) encBits := by
    let encS := encProd encPar encBits
    unfold lexFirstStep
    have hggm := computableInPolyTime_ggmEval (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × List Bool) × List Bool => p.1.1.1)
      (N := fun p => p.1.1.2) (seed := fun p => p.1.2)
      (path := fun p => (List.replicate (p.2.length + 1) false ++
        List.replicate (2 * p.1.1.2 - 1 - p.2.length) true) ++
        (p.2 ++ [false] ++ List.replicate (2 * p.1.1.2 - 1 - p.2.length) false))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    have hbit : ComputableInPolyTime
        (fun p : ((π × ℕ) × List Bool) × List Bool =>
          (ggmEval (C p.1.1.1) p.1.1.2 p.1.2
            ((List.replicate (p.2.length + 1) false ++
              List.replicate (2 * p.1.1.2 - 1 - p.2.length) true) ++
              (p.2 ++ [false] ++ List.replicate (2 * p.1.1.2 - 1 - p.2.length) false))).getD 0
            false) encS encBool := by fun_prop
    have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact ComputableInPolyTime.bitsAppend (by fun_prop) (hsingle.comp (by fun_prop))
  unfold lexFirstNonImage
  refine ComputableInPolyTime.iterateWith (encPar := encPar) (encState := encBits)
    (par := fun a => ((par a, N a), r₂ a)) (count := fun a => 2 * N a) (init := fun _ => [])
    (step := fun q acc => lexFirstStep (C q.1.1) q.1.2 q.2 acc)
    ((hpar.prod hN).prod hr₂) (by fun_prop) (by fun_prop) hstep
    ((PolyBounded.const 2).mul hN.polyBounded) fun a i hi => ?_
  rw [encBits_apply, length_lexFirstStep_iterate]
  exact hi

/-- Polynomial-time computability of `leafBit1`, parametric in any polynomial-time map `C`. -/
theorem computableInPolyTime_leafBit1 {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {j : γ → List Bool}
    {De : γ → HistreeDesc} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hj : ComputableInPolyTime j encIn encBits)
    (hDe : ComputableInPolyTime De encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => leafBit1 (C (par a)) (N a) (j a) (De a)) encIn encBool := by
  have hcl := computableInPolyTime_clampOut (encIn := encIn) (encP := encP) (C := C)
    hpar hN (by fun_prop : ComputableInPolyTime (fun a => (j a).drop (3 * N a)) encIn encBits) hC
  have hev0 := computableInPolyTime_evalDesc (encIn := encIn) (encP := encP) (C := C)
    hpar hN hDe
    (node := fun a =>
      let r := (((j a).drop (2 * N a)).take (N a)).count true
      (j a).take (2 * N a) ++
        (List.replicate (N a - (r - 1)) false ++ List.replicate (r - 1) true) ++
        ((j a).drop (3 * N a)).take (N a - r) ++ [false] ++ List.replicate (r - 1) false)
    (by fun_prop) hC
  have hev1 := computableInPolyTime_evalDesc (encIn := encIn) (encP := encP) (C := C)
    hpar hN hDe
    (node := fun a =>
      let r := (((j a).drop (2 * N a)).take (N a)).count true
      (j a).take (2 * N a) ++
        (List.replicate (N a - (r - 1)) false ++ List.replicate (r - 1) true) ++
        ((j a).drop (3 * N a)).take (N a - r) ++ [true] ++ List.replicate (r - 1) false)
    (by fun_prop) hC
  have hb0 := ((ComputableInPolyTime.optionGetD encBits).comp
    (hev0.prod (ComputableInPolyTime.const []))).bitsGetDWithInput (ComputableInPolyTime.const 0)
    false
  have hb1 := ((ComputableInPolyTime.optionGetD encBits).comp
    (hev1.prod (ComputableInPolyTime.const []))).bitsGetDWithInput (ComputableInPolyTime.const 0)
    false
  have hval : ComputableInPolyTime (fun a => !validLeaf1 (N a) (j a)) encIn encBool := by
    unfold validLeaf1; fun_prop
  unfold leafBit1
  exact ComputableInPolyTime.ite' hval (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' (by fun_prop) (hcl.decide_eq' (by fun_prop)) (hb0.bool_or' hb1))

/-- Polynomial-time computability of `leafBit2`, parametric in any polynomial-time map `C`. -/
theorem computableInPolyTime_leafBit2 {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {r₁ j : γ → List Bool}
    {De : γ → HistreeDesc} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hr₁ : ComputableInPolyTime r₁ encIn encBits)
    (hj : ComputableInPolyTime j encIn encBits)
    (hDe : ComputableInPolyTime De encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime
      (fun a => leafBit2 (C (par a)) (N a) (r₁ a) (j a) (De a)) encIn encBool := by
  have hinR := computableInPolyTime_inRangeViaG1 (encIn := encIn) (encP := encP) (C := C)
    hpar hN hr₁ (by fun_prop : ComputableInPolyTime (fun a => (j a).drop (2 * N a)) encIn encBits)
    hC
  have hev0 := computableInPolyTime_evalDesc (encIn := encIn) (encP := encP) (C := C)
    hpar hN hDe
    (node := fun a =>
      let r := ((j a).take (2 * N a)).count true
      (List.replicate (2 * N a - (r - 1)) false ++ List.replicate (r - 1) true) ++
        ((j a).drop (2 * N a)).take (2 * N a - r) ++ [false] ++ List.replicate (r - 1) false)
    (by fun_prop) hC
  have hev1 := computableInPolyTime_evalDesc (encIn := encIn) (encP := encP) (C := C)
    hpar hN hDe
    (node := fun a =>
      let r := ((j a).take (2 * N a)).count true
      (List.replicate (2 * N a - (r - 1)) false ++ List.replicate (r - 1) true) ++
        ((j a).drop (2 * N a)).take (2 * N a - r) ++ [true] ++ List.replicate (r - 1) false)
    (by fun_prop) hC
  have hb0 := ((ComputableInPolyTime.optionGetD encBits).comp
    (hev0.prod (ComputableInPolyTime.const []))).bitsGetDWithInput (ComputableInPolyTime.const 0)
    false
  have hb1 := ((ComputableInPolyTime.optionGetD encBits).comp
    (hev1.prod (ComputableInPolyTime.const []))).bitsGetDWithInput (ComputableInPolyTime.const 0)
    false
  have hval : ComputableInPolyTime (fun a => !validLeaf2 (N a) (j a)) encIn encBool := by
    unfold validLeaf2; fun_prop
  unfold leafBit2
  exact ComputableInPolyTime.ite' hval (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.bool_not.comp hinR)
      (hb0.bool_or' hb1))

/-- **Polynomial-time computability of `avoidSelectBits`**, parametric in any polynomial-time
map `C : π → List Bool → List Bool`. -/
theorem computableInPolyTime_avoidSelectBits {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {wY wN : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hwY : ComputableInPolyTime wY encIn encBits)
    (hwN : ComputableInPolyTime wN encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => avoidSelectBits (C (par a)) (N a) (wY a) (wN a))
      encIn encBits := by
  have hL : ComputableInPolyTime (fun a => descBitLen (N a) (4 * N a)) encIn encUnary := by
    unfold descBitLen; fun_prop
  have hDY1 : ComputableInPolyTime
      (fun a => decodeDesc (N a) (4 * N a) ((wY a).take (descBitLen (N a) (4 * N a))))
      encIn encHistreeDesc := by fun_prop
  have hDY2 : ComputableInPolyTime
      (fun a => decodeDesc (N a) (4 * N a) ((wY a).drop (descBitLen (N a) (4 * N a))))
      encIn encHistreeDesc := by fun_prop
  have hDN1 : ComputableInPolyTime
      (fun a => decodeDesc (N a) (4 * N a) ((wN a).take (descBitLen (N a) (4 * N a))))
      encIn encHistreeDesc := by fun_prop
  have hDN2 : ComputableInPolyTime
      (fun a => decodeDesc (N a) (4 * N a) ((wN a).drop (descBitLen (N a) (4 * N a))))
      encIn encHistreeDesc := by fun_prop
  have hC1 : ComputableInPolyTime (fun p : (π × ℕ) × List Bool => C p.1.1 p.2)
      (encProd (encProd encP encUnary) encBits) encBits :=
    hC.comp ((by fun_prop : ComputableInPolyTime (fun p : (π × ℕ) × List Bool => p.1.1)
      (encProd (encProd encP encUnary) encBits) encP).prod (by fun_prop))
  have hres1 : ComputableInPolyTime
      (fun p : (π × ℕ) × (List Bool × (List Bool × (List Bool × HistreeDesc))) =>
        res1 (C p.1.1) p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encProd encP encUnary)
        (encProd encBits (encProd encBits (encProd encBits encHistreeDesc)))) encBool := by
    let encR1 := encProd (encProd encP encUnary)
      (encProd encBits (encProd encBits (encProd encBits encHistreeDesc)))
    have htb := computableInPolyTime_leafBit1 (encIn := encR1) (encP := encP) (C := C)
      (par := fun p : (π × ℕ) × (List Bool × (List Bool × (List Bool × HistreeDesc))) => p.1.1)
      (N := fun p => p.1.2) (j := fun p => p.2.1) (De := fun p => p.2.2.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold res1 resolveBitLeaf
    exact ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const true) (by fun_prop))
  let D1Fn : γ → HistreeDesc := fun a =>
    selectDesc (C (par a)) (N a) (4 * N a) (res1 (C (par a)) (N a))
      (decodeDesc (N a) (4 * N a) ((wY a).take (descBitLen (N a) (4 * N a))))
      (decodeDesc (N a) (4 * N a) ((wN a).take (descBitLen (N a) (4 * N a))))
  have hD1 : ComputableInPolyTime D1Fn encIn encHistreeDesc :=
    computableInPolyTime_selectDesc (encIn := encIn) (C := fun (q : π × ℕ) => C q.1)
      (resolveLeaf := fun (q : π × ℕ) => res1 (C q.1) q.2)
      (hpar.prod hN) hN (by fun_prop) hDY1 hDN1 hC1 hres1
  have hC2 : ComputableInPolyTime (fun p : ((π × ℕ) × List Bool) × List Bool => C p.1.1.1 p.2)
      (encProd (encProd (encProd encP encUnary) encBits) encBits) encBits :=
    hC.comp ((by fun_prop : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × List Bool => p.1.1.1)
      (encProd (encProd (encProd encP encUnary) encBits) encBits) encP).prod (by fun_prop))
  have hres2 : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × (List Bool × (List Bool × (List Bool × HistreeDesc))) =>
        res2 (C p.1.1.1) p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encProd (encProd encP encUnary) encBits)
        (encProd encBits (encProd encBits (encProd encBits encHistreeDesc)))) encBool := by
    let encR2 := encProd (encProd (encProd encP encUnary) encBits)
      (encProd encBits (encProd encBits (encProd encBits encHistreeDesc)))
    have htb := computableInPolyTime_leafBit2 (encIn := encR2) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × List Bool) ×
          (List Bool × (List Bool × (List Bool × HistreeDesc))) => p.1.1.1)
      (N := fun p => p.1.1.2) (r₁ := fun p => p.1.2) (j := fun p => p.2.1)
      (De := fun p => p.2.2.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold res2 resolveBitLeaf
    exact ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const true) (by fun_prop))
  let D2Fn : γ → HistreeDesc := fun a =>
    selectDesc (C (par a)) (N a) (4 * N a) (res2 (C (par a)) (N a) (D1Fn a).rootSeed)
      (decodeDesc (N a) (4 * N a) ((wY a).drop (descBitLen (N a) (4 * N a))))
      (decodeDesc (N a) (4 * N a) ((wN a).drop (descBitLen (N a) (4 * N a))))
  have hD2 : ComputableInPolyTime D2Fn encIn encHistreeDesc :=
    computableInPolyTime_selectDesc (encIn := encIn)
      (C := fun (q : (π × ℕ) × List Bool) => C q.1.1)
      (resolveLeaf := fun (q : (π × ℕ) × List Bool) => res2 (C q.1.1) q.1.2 q.2)
      ((hpar.prod hN).prod (by fun_prop)) hN (by fun_prop) hDY2 hDN2 hC2 hres2
  have hlex : ComputableInPolyTime
      (fun a => lexFirstNonImage (C (par a)) (N a) (D2Fn a).rootSeed) encIn encBits :=
    computableInPolyTime_lexFirstNonImage (encIn := encIn) hpar hN (by fun_prop) hC
  exact ComputableInPolyTime.ite' (by fun_prop : ComputableInPolyTime
      (fun a => (D1Fn a).isFailed) encIn encBool)
    (by fun_prop : ComputableInPolyTime (fun a => (D1Fn a).vL ++ (D1Fn a).vR) encIn encBits)
    (ComputableInPolyTime.ite' (by fun_prop : ComputableInPolyTime
        (fun a => (D2Fn a).isFailed) encIn encBool)
      (by fun_prop : ComputableInPolyTime (fun a => (D2Fn a).vL ++ (D2Fn a).vR) encIn encBits)
      hlex)

/-- Single-valued `FS₂P` Range-Avoidance selector for multi-output De Morgan circuits
(`CircuitCode` with `2 * N` output wires) [Li2024]. -/
def avoidCircuitSelector : CircuitCode × (List Bool × List Bool) → List Bool
  | (code, (wY, wN)) => avoidSelectBits (evalCircuitOutputs code) (code.2.length / 2) wY wN

/-- **Single-valued `FS₂P` Range Avoidance for De Morgan circuits** (`Avoid ∈ sv-FS₂P`) [Li2024]:
`avoidCircuitSelector` runs in polynomial time, and for every `1 ≤ N` and every De Morgan circuit
`c : Circuit signature N (2 * N)`, there exist a canonical witness `w*` of polynomial length and a
canonical non-image `y* ∉ Range(c)` selected symmetrically against every challenger `w'`. -/
theorem rangeAvoidance_sv_FS2P :
    ComputableInPolyTime avoidCircuitSelector (encProd encCode (encProd encBits encBits)) encBits ∧
    ∃ p : Polynomial ℕ, ∀ {N : ℕ}, 1 ≤ N → ∀ c : Circuit signature N (2 * N),
      ∃ (wstar ystar : List Bool),
        wstar.length = p.eval (encCode c.code).length ∧
        ystar.length = 2 * N ∧
        (∀ x : Fin N → Bool, List.ofFn (c.eval interpretation x) ≠ ystar) ∧
        ∀ w' : List Bool, w'.length = p.eval (encCode c.code).length →
          avoidCircuitSelector (c.code, (wstar, w')) = ystar ∧
          avoidCircuitSelector (c.code, (w', wstar)) = ystar := by
  have hcomp : ComputableInPolyTime avoidCircuitSelector
      (encProd encCode (encProd encBits encBits)) encBits := by
    have heq : avoidCircuitSelector = fun p : CircuitCode × (List Bool × List Bool) =>
        avoidSelectBits (evalCircuitOutputs p.1) (p.1.2.length / 2) p.2.1 p.2.2 := by
      funext ⟨code, wY, wN⟩
      rfl
    rw [heq]
    have hpar : ComputableInPolyTime (fun p : CircuitCode × (List Bool × List Bool) => p.1)
        (encProd encCode (encProd encBits encBits)) encCode := by fun_prop
    have hN : ComputableInPolyTime
        (fun p : CircuitCode × (List Bool × List Bool) => p.1.2.length / 2)
        (encProd encCode (encProd encBits encBits)) encUnary := by fun_prop
    have hC : ComputableInPolyTime (fun q : CircuitCode × List Bool => evalCircuitOutputs q.1 q.2)
        (encProd encCode encBits) encBits := by fun_prop
    exact computableInPolyTime_avoidSelectBits hpar hN (by fun_prop) (by fun_prop) hC
  have hlen_poly : ComputableInPolyTime
      (fun code : CircuitCode => avoidWitnessLen (code.2.length / 2)) encCode encUnary := by
    unfold avoidWitnessLen descBitLen
    fun_prop
  obtain ⟨p, hp⟩ := hlen_poly.polyBounded.exists_polynomial
  refine ⟨hcomp, p, fun {N} hN c => ?_⟩
  have hN_eq : c.code.2.length / 2 = N := by
    simp only [Circuit.code, List.length_ofFn]
    omega
  have hC_len : ∀ x : List Bool, x.length = N → (evalCircuitOutputs c.code x).length = 2 * N := by
    intro x hx
    have hof : x = List.ofFn (fun i : Fin N => x[i.val]'(hx ▸ i.isLt)) := by
      apply List.ext_getElem (by simp [hx])
      intro i hi₁ _
      simp
    rw [hof, evalCircuitOutputs_code, List.length_ofFn]
  obtain ⟨wstar₀, ystar, hw₀, hystar_len, hnon, hsel⟩ :=
    avoidSelectBits_spec (C := evalCircuitOutputs c.code) hN hC_len
  have hle_p : avoidWitnessLen N ≤ p.eval (encCode c.code).length := by
    have := hp c.code
    rwa [hN_eq] at this
  let wstar := wstar₀ ++ List.replicate (p.eval (encCode c.code).length - avoidWitnessLen N) false
  have hwstar_len : wstar.length = p.eval (encCode c.code).length := by
    simp only [wstar, List.length_append, hw₀, List.length_replicate]
    exact Nat.add_sub_of_le hle_p
  have havoid_ext (w₁ w₂ : List Bool) :
      avoidSelectBits (evalCircuitOutputs c.code) N wstar w₂ =
        avoidSelectBits (evalCircuitOutputs c.code) N wstar₀ w₂ ∧
      avoidSelectBits (evalCircuitOutputs c.code) N w₁ wstar =
        avoidSelectBits (evalCircuitOutputs c.code) N w₁ wstar₀ := by
    have hL_le : descBitLen N (4 * N) ≤ wstar₀.length := by
      rw [hw₀, avoidWitnessLen]
      omega
    have htake : wstar.take (descBitLen N (4 * N)) = wstar₀.take (descBitLen N (4 * N)) :=
      List.take_append_of_le_length hL_le
    have hdrop : wstar.drop (descBitLen N (4 * N)) =
        wstar₀.drop (descBitLen N (4 * N)) ++
          List.replicate (p.eval (encCode c.code).length - avoidWitnessLen N) false :=
      List.drop_append_of_le_length hL_le
    have hdrop_len : descBitLen N (4 * N) ≤ (wstar₀.drop (descBitLen N (4 * N))).length := by
      simp only [List.length_drop, hw₀, avoidWitnessLen]
      omega
    have hdec_drop : decodeDesc N (4 * N) (wstar.drop (descBitLen N (4 * N))) =
        decodeDesc N (4 * N) (wstar₀.drop (descBitLen N (4 * N))) := by
      rw [hdrop]
      exact decodeDesc_append_of_le hdrop_len _
    constructor
    · unfold avoidSelectBits
      dsimp only
      rw [htake, hdec_drop]
    · unfold avoidSelectBits
      dsimp only
      rw [htake, hdec_drop]
  refine ⟨wstar, ystar, hwstar_len, hystar_len, fun x hx => ?_, fun w' _ => ?_⟩
  · exact hnon (List.ofFn x) List.length_ofFn ((evalCircuitOutputs_code c x).trans hx)
  · unfold avoidCircuitSelector
    dsimp only
    rw [hN_eq, (havoid_ext w' w').1, (havoid_ext w' w').2]
    exact hsel w'

end Cslib.Complexity
