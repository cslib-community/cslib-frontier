/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Trace.Basic
public import Mathlib.Order.Minimal

/-!
# Dependence graph and dependence order of a Mazurkiewicz trace

Because every letter `a` depends on itself (`¬ I.Adj a a`), all occurrences of `a` in equivalent
words appear in the same relative order. Thus every trace `t : Trace I` has a canonical finite set
of letter occurrences `Trace.Occ t`, whose elements are pairs `(a, k)` with `k < t.count a`.

In any word `w` representing `t`, position `i : Fin w.length` denotes the occurrence
`wordOcc w i = ⟨w[i.val], (w.take i.val).count w[i.val]⟩`. Direct dependence between occurrences—
dependent letters (`¬ I.Adj e₁.letter e₂.letter`) with `e₁` occurring strictly before `e₂`—is
invariant under adjacent swaps of independent letters (`wordDepEdge_of_adjSwap`) and descends to
a relation `Trace.depEdge t` on `Occurrence α`. Its reflexive-transitive closure equips
`Trace.Occ t` with a canonical `PartialOrder`, the **dependence order** (or **dependence poset**)
of `t` (Diekert and Métivier, *Handbook of Formal Languages*, Vol. 3, Ch. 8
[DiekertMetivier1997]).

## Main definitions

* `Cslib.Language.Trace.Occurrence`: a letter paired with its zero-based occurrence index.
* `Cslib.Language.Trace.Occ`: the finite set of occurrences belonging to a trace `t`, equipped
  with its canonical `PartialOrder` (the dependence order).
* `Cslib.Language.Trace.depEdge`: direct dependence relation between occurrences of a trace.
* `Cslib.Language.Trace.HasDepChain`: existence of a strictly increasing chain of length `n` in
  the dependence order ending at a given occurrence.
* `Cslib.Language.Trace.depHeight`: the zero-based height (longest strict chain length ending at
  the occurrence) in the dependence order.

## Main results

* `Cslib.Language.Trace.eq_iff_depEdge`: two traces are equal iff they have the same letter
  multiplicities and the same direct dependence relation on occurrences.
* `Cslib.Language.Trace.Occ.isMin_iff_index_zero_and_of_dvd`: minimal elements of the dependence
  order are precisely the first (`index = 0`) occurrences of letters that left-divide the trace.
* `Cslib.Language.Trace.depHeight_eq_zero_iff_isMin`: height `0` characterizes minimal occurrences.
* `Cslib.Language.Trace.depHeight_lt_of_lt`: strict dependence order strictly increases height.
* `Cslib.Language.Trace.exists_depEdge_depHeight_eq`: every occurrence of height `k + 1` has a
  direct predecessor of height `k`.

## References

* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
-/

public section

universe u

namespace Cslib.Language.Trace

variable {α : Type u} {I : SimpleGraph α}

/-- A letter occurrence: `(letter, index)` denotes the `index`-th (0-based) copy of `letter`. -/
@[ext]
structure Occurrence (α : Type u) where
  /-- The letter at this occurrence. -/
  letter : α
  /-- Zero-based occurrence index among copies of `letter`. -/
  index : ℕ

/-- The canonical occurrence at position `i` of a word `w`. -/
@[expose] def wordOcc [DecidableEq α] (w : List α) (i : Fin w.length) : Occurrence α :=
  ⟨w[i.val], (w.take i.val).count w[i.val]⟩

theorem wordOcc_append_left [DecidableEq α] (u v : List α) (i : Fin u.length) :
    wordOcc (u ++ v)
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (List.length_append ▸ Nat.le_add_right _ _)⟩ =
      wordOcc u i := by
  ext
  · simp only [wordOcc, List.getElem_append_left i.isLt]
  · simp only [wordOcc, List.getElem_append_left i.isLt,
      List.take_append_of_le_length (Nat.le_of_lt i.isLt)]

theorem wordOcc_append_right [DecidableEq α] (u v : List α) (j : Fin v.length) :
    wordOcc (u ++ v) ⟨u.length + j.val, by
      rw [List.length_append]
      exact Nat.add_lt_add_left j.isLt _⟩ =
      ⟨v[j.val], u.count v[j.val] + (v.take j.val).count v[j.val]⟩ := by
  have hlt : u.length + j.val < (u ++ v).length := by
    rw [List.length_append]
    exact Nat.add_lt_add_left j.isLt _
  have hget : (u ++ v)[u.length + j.val]'hlt = v[j.val] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  have htake : (u ++ v).take (u.length + j.val) = u ++ v.take j.val := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  ext
  · dsimp only [wordOcc]
    exact hget
  · dsimp only [wordOcc]
    rw [hget, htake, List.count_append]

/-- Shift an occurrence's index up by `1` when prepending a single letter `c`. -/
private def shiftCons [DecidableEq α] (c : α) (e : Occurrence α) : Occurrence α :=
  ⟨e.letter, if e.letter = c then e.index + 1 else e.index⟩

private theorem shiftCons_injective [DecidableEq α] (c : α) :
    Function.Injective (shiftCons c) := by
  intro e₁ e₂ h
  have hl : e₁.letter = e₂.letter := by
    simpa only [shiftCons] using congrArg Occurrence.letter h
  have hi : (if e₁.letter = c then e₁.index + 1 else e₁.index) =
      (if e₂.letter = c then e₂.index + 1 else e₂.index) := by
    simpa only [shiftCons] using congrArg Occurrence.index h
  rw [hl] at hi
  ext
  · exact hl
  · by_cases hc : e₂.letter = c
    · simp only [hc, ↓reduceIte] at hi
      omega
    · simpa only [hc, ↓reduceIte] using hi

private theorem shiftCons_ne_zero [DecidableEq α] (c : α) (e : Occurrence α) :
    shiftCons c e ≠ ⟨c, 0⟩ := by
  intro h
  have hl : e.letter = c := by
    simpa only [shiftCons] using congrArg Occurrence.letter h
  have hi : (if e.letter = c then e.index + 1 else e.index) = 0 := by
    simpa only [shiftCons] using congrArg Occurrence.index h
  simp only [hl, ↓reduceIte] at hi
  exact Nat.succ_ne_zero _ hi

private theorem wordOcc_cons_succ [DecidableEq α] (c : α) (ws : List α) (i : Fin ws.length) :
    wordOcc (c :: ws) i.succ = shiftCons c (wordOcc ws i) := by
  ext
  · simp only [wordOcc, shiftCons, Fin.val_succ, List.getElem_cons_succ]
  · simp only [wordOcc, shiftCons, Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ]
    by_cases h : ws[i.val] = c
    · simp only [h, ↓reduceIte, List.count_cons_self]
    · simp only [h, ↓reduceIte, List.count_cons_of_ne (Ne.symm h)]

private theorem exists_shiftCons_of_ne_zero [DecidableEq α] (c : α) {e : Occurrence α}
    (hne : e ≠ ⟨c, 0⟩) : ∃ e', shiftCons c e' = e := by
  by_cases hl : e.letter = c
  · have hpos : 0 < e.index := by
      by_contra h0
      have hz : e.index = 0 := by omega
      apply hne
      ext
      · exact hl
      · exact hz
    refine ⟨⟨e.letter, e.index - 1⟩, ?_⟩
    ext
    · rfl
    · simp only [shiftCons, hl, ↓reduceIte]
      omega
  · exact ⟨e, by ext <;> simp only [shiftCons, hl, ↓reduceIte]⟩

theorem wordOcc_index_lt [DecidableEq α] (w : List α) (i : Fin w.length) :
    (wordOcc w i).index < w.count (wordOcc w i).letter := by
  have hsplit : w = w.take i.val ++ w[i.val] :: w.drop (i.val + 1) := by
    have h1 := List.take_append_drop i.val w
    rw [List.drop_eq_getElem_cons i.isLt] at h1
    exact h1.symm
  have hc := congrArg (List.count w[i.val]) hsplit
  simp only [List.count_append, List.count_cons_self] at hc
  change (w.take i.val).count w[i.val] < w.count w[i.val]
  omega

theorem wordOcc_index_lt_of_lt [DecidableEq α] {w : List α} {i j : Fin w.length}
    (hij : i < j) (heq : w[i.val] = w[j.val]) : (wordOcc w i).index < (wordOcc w j).index := by
  have hi' : i.val < (w.take j.val).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨hij, i.isLt⟩
  have h := wordOcc_index_lt (w.take j.val) ⟨i.val, hi'⟩
  have hget : (w.take j.val)[i.val]'hi' = w[i.val] := List.getElem_take
  have htake : (w.take j.val).take i.val = w.take i.val := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
  change (w.take i.val).count w[i.val] < (w.take j.val).count w[j.val]
  simpa only [wordOcc, hget, htake, heq] using h

theorem wordOcc_injective [DecidableEq α] (w : List α) : Function.Injective (wordOcc w) := by
  intro i j h
  have hletter : w[i.val] = w[j.val] := congrArg Occurrence.letter h
  have hidx : (wordOcc w i).index = (wordOcc w j).index := congrArg Occurrence.index h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (Nat.ne_of_lt (wordOcc_index_lt_of_lt hij hletter) hidx).elim
  · rfl
  · exact (Nat.ne_of_gt (wordOcc_index_lt_of_lt hji hletter.symm) hidx).elim

theorem exists_wordOcc_eq [DecidableEq α] {w : List α} {a : α} {k : ℕ} (hk : k < w.count a) :
    ∃ i : Fin w.length, wordOcc w i = ⟨a, k⟩ := by
  induction w generalizing k with
  | nil => simp only [List.count_nil, Nat.not_lt_zero] at hk
  | cons b bs ih =>
    by_cases hba : b = a
    · subst hba
      cases k with
      | zero => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      | succ k' =>
        rw [List.count_cons_self] at hk
        obtain ⟨i', hi'⟩ := ih (Nat.lt_of_succ_lt_succ hk)
        refine ⟨i'.succ, ?_⟩
        rw [wordOcc_cons_succ, hi']
        simp only [shiftCons, ↓reduceIte]
    · rw [List.count_cons_of_ne hba] at hk
      obtain ⟨i', hi'⟩ := ih hk
      refine ⟨i'.succ, ?_⟩
      rw [wordOcc_cons_succ, hi']
      simp only [shiftCons, Ne.symm hba, ↓reduceIte]

/-- Occurrence `e₁` strictly precedes `e₂` in a word `w`. -/
@[expose] def wordPrecedes [DecidableEq α] (w : List α) (e₁ e₂ : Occurrence α) : Prop :=
  ∃ i j : Fin w.length, i < j ∧ wordOcc w i = e₁ ∧ wordOcc w j = e₂

private theorem not_wordPrecedes_cons_zero [DecidableEq α] (c : α) (ws : List α)
    (e₁ : Occurrence α) : ¬ wordPrecedes (c :: ws) e₁ ⟨c, 0⟩ := by
  rintro ⟨i, j, hij, _, hj⟩
  have hj0 : j = ⟨0, Nat.zero_lt_succ _⟩ := wordOcc_injective (c :: ws) hj
  rw [hj0] at hij
  exact Nat.not_lt_zero _ hij

private theorem wordPrecedes_cons_shiftCons [DecidableEq α] (c : α) (ws : List α)
    (e₁ e₂ : Occurrence α) :
    wordPrecedes (c :: ws) (shiftCons c e₁) (shiftCons c e₂) ↔ wordPrecedes ws e₁ e₂ := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    cases i using Fin.cases with
    | zero => exact (shiftCons_ne_zero c e₁ hi.symm).elim
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hij).elim
      | succ j' =>
        rw [wordOcc_cons_succ] at hi hj
        exact ⟨i', j', Fin.succ_lt_succ_iff.mp hij,
          shiftCons_injective c hi, shiftCons_injective c hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨i.succ, j.succ, Fin.succ_lt_succ_iff.mpr hij, ?_, ?_⟩
    · rw [wordOcc_cons_succ, hi]
    · rw [wordOcc_cons_succ, hj]

private theorem wordPrecedes_cons_zero_shiftCons [DecidableEq α] (c : α) (ws : List α)
    (e₂ : Occurrence α) :
    wordPrecedes (c :: ws) ⟨c, 0⟩ (shiftCons c e₂) ↔ e₂.index < ws.count e₂.letter := by
  constructor
  · rintro ⟨_, j, _, _, hj⟩
    cases j using Fin.cases with
    | zero => exact (shiftCons_ne_zero c e₂ hj.symm).elim
    | succ j' =>
      rw [wordOcc_cons_succ] at hj
      have heq := shiftCons_injective c hj
      rw [← heq]
      exact wordOcc_index_lt ws j'
  · intro hlt
    obtain ⟨j, hj⟩ := exists_wordOcc_eq hlt
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, j.succ, Nat.zero_lt_succ _, rfl, ?_⟩
    rw [wordOcc_cons_succ, hj]

/-- Direct dependence between two occurrences in a word `w`: their letters are dependent and `e₁`
strictly precedes `e₂` in `w`. -/
@[expose] def wordDepEdge [DecidableEq α] (I : SimpleGraph α) (w : List α)
    (e₁ e₂ : Occurrence α) : Prop :=
  ¬ I.Adj e₁.letter e₂.letter ∧ wordPrecedes w e₁ e₂

/-- Index transposition swapping `k` and `k + 1`. -/
private def swapIdx (k n : ℕ) : ℕ :=
  if n = k then k + 1 else if n = k + 1 then k else n

private theorem swapIdx_lt {k m n : ℕ} (hk : k + 2 ≤ m) (hn : n < m) : swapIdx k n < m := by
  unfold swapIdx
  split_ifs <;> omega

/-- Swapping two adjacent distinct letters preserves `wordOcc` under `swapIdx p.length`. -/
private theorem wordOcc_swap [DecidableEq α] {p s : List α} {x y : α} (hxy : x ≠ y)
    (i : Fin (p ++ x :: y :: s).length)
    (hj_lt : swapIdx p.length i.val < (p ++ y :: x :: s).length) :
    wordOcc (p ++ y :: x :: s) ⟨swapIdx p.length i.val, hj_lt⟩ =
      wordOcc (p ++ x :: y :: s) i := by
  by_cases h1 : i.val = p.length
  · have hj : swapIdx p.length i.val = p.length + 1 := by simp only [swapIdx, h1, ↓reduceIte]
    have hL := wordOcc_append_right p (y :: x :: s) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    have hR := wordOcc_append_right p (x :: y :: s) ⟨0, Nat.zero_lt_succ _⟩
    have eL : (⟨swapIdx p.length i.val, hj_lt⟩ : Fin (p ++ y :: x :: s).length) =
        ⟨p.length + 1, List.length_append ▸
          Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ _)) _⟩ := Fin.ext hj
    have eR : i = ⟨p.length + 0, List.length_append ▸
        Nat.add_lt_add_left (Nat.zero_lt_succ _) _⟩ := Fin.ext h1
    rw [eL, eR, hL, hR]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons, List.take_zero,
      List.count_cons_of_ne hxy.symm, List.count_nil, Nat.add_zero]
  · by_cases h2 : i.val = p.length + 1
    · have hj : swapIdx p.length i.val = p.length := by
        simp only [swapIdx, h2, Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte]
      have hL := wordOcc_append_right p (y :: x :: s) ⟨0, Nat.zero_lt_succ _⟩
      have hR := wordOcc_append_right p (x :: y :: s) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
      have eL : (⟨swapIdx p.length i.val, hj_lt⟩ : Fin (p ++ y :: x :: s).length) =
          ⟨p.length + 0, List.length_append ▸
            Nat.add_lt_add_left (Nat.zero_lt_succ _) _⟩ := Fin.ext hj
      have eR : i = ⟨p.length + 1, List.length_append ▸
          Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ _)) _⟩ := Fin.ext h2
      rw [eL, eR, hL, hR]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, List.count_cons_of_ne hxy, List.count_nil, Nat.add_zero]
    · have hj : swapIdx p.length i.val = i.val := by simp only [swapIdx, h1, h2, ↓reduceIte]
      by_cases hlt : i.val < p.length
      · have eL : (⟨swapIdx p.length i.val, hj_lt⟩ : Fin (p ++ y :: x :: s).length) =
            ⟨i.val, Nat.lt_of_lt_of_le hlt (List.length_append ▸ Nat.le_add_right _ _)⟩ :=
          Fin.ext hj
        rw [eL, wordOcc_append_left p (y :: x :: s) ⟨i.val, hlt⟩]
        exact (wordOcc_append_left p (x :: y :: s) ⟨i.val, hlt⟩).symm
      · set k := i.val - p.length - 2
        have hk_s : k < s.length := by
          have hi := i.isLt
          simp only [List.length_append, List.length_cons] at hi
          omega
        have hk : p.length + (k + 2) = i.val := by omega
        have hk2 : k + 2 < (y :: x :: s).length := Nat.succ_lt_succ (Nat.succ_lt_succ hk_s)
        have hL := wordOcc_append_right p (y :: x :: s) ⟨k + 2, hk2⟩
        have hR := wordOcc_append_right p (x :: y :: s) ⟨k + 2, hk2⟩
        have eL : (⟨swapIdx p.length i.val, hj_lt⟩ : Fin (p ++ y :: x :: s).length) =
            ⟨p.length + (k + 2), List.length_append ▸ Nat.add_lt_add_left hk2 _⟩ :=
          Fin.ext (hj.trans hk.symm)
        have eR : i =
            ⟨p.length + (k + 2), List.length_append ▸ Nat.add_lt_add_left hk2 _⟩ :=
          Fin.ext hk.symm
        rw [eL, eR, hL, hR]
        simp only [List.getElem_cons_succ, List.take_succ_cons]
        congr 2
        exact (List.Perm.swap x y (s.take k)).count_eq _

private theorem wordDepEdge_imp_of_adjSwap [DecidableEq α] {u v : List α}
    (hswap : AdjSwap I u v) {e₁ e₂ : Occurrence α} (h : wordDepEdge I u e₁ e₂) :
    wordDepEdge I v e₁ e₂ := by
  rcases hswap with ⟨p, x, y, s, hxy, rfl, rfl⟩
  have hu_eq : p ++ [x, y] ++ s = p ++ x :: y :: s := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hv_eq : p ++ [y, x] ++ s = p ++ y :: x :: s := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hu_eq] at h
  rw [hv_eq]
  rcases h with ⟨hdep, i₁, i₂, hlt, he₁, he₂⟩
  have hlt_val : i₁.val < i₂.val := hlt
  have hlen_lt : ∀ i : Fin (p ++ x :: y :: s).length,
      swapIdx p.length i.val < (p ++ y :: x :: s).length := fun i =>
    swapIdx_lt
      (by
        simp only [List.length_append, List.length_cons]
        omega)
      (by
        have hi := i.isLt
        simp only [List.length_append, List.length_cons] at hi ⊢
        omega)
  refine ⟨hdep, ⟨swapIdx p.length i₁.val, hlen_lt i₁⟩, ⟨swapIdx p.length i₂.val, hlen_lt i₂⟩,
    ?_, (wordOcc_swap hxy.ne i₁ (hlen_lt i₁)).trans he₁,
    (wordOcc_swap hxy.ne i₂ (hlen_lt i₂)).trans he₂⟩
  change swapIdx p.length i₁.val < swapIdx p.length i₂.val
  by_cases hpair : i₁.val = p.length ∧ i₂.val = p.length + 1
  · exfalso
    rcases hpair with ⟨h1, h2⟩
    have hgu1 : (p ++ x :: y :: s)[i₁.val] = x := by
      rw [List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero]
    have hgu2 : (p ++ x :: y :: s)[i₂.val] = y := by
      rw [List.getElem_append_right (by omega)]
      simp only [h2, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
    have hl1 : e₁.letter = x := by
      rw [← he₁]
      exact hgu1
    have hl2 : e₂.letter = y := by
      rw [← he₂]
      exact hgu2
    exact hdep (hl1 ▸ hl2 ▸ hxy)
  · unfold swapIdx
    split_ifs <;> omega

/-- Adjacent swaps of independent letters preserve the direct dependence relation. -/
theorem wordDepEdge_of_adjSwap [DecidableEq α] {u v : List α} (hswap : AdjSwap I u v) :
    wordDepEdge I u = wordDepEdge I v := by
  funext e₁ e₂
  exact propext ⟨wordDepEdge_imp_of_adjSwap hswap, wordDepEdge_imp_of_adjSwap hswap.symm⟩

/-- Direct dependence relation between letter occurrences in a trace `t`. -/
def depEdge [DecidableEq α] (t : Trace I) (e₁ e₂ : Occurrence α) : Prop :=
  Trace.liftOn I (fun w => wordDepEdge I w e₁ e₂)
    (fun _ _ h => congrFun (congrFun (wordDepEdge_of_adjSwap h) e₁) e₂) t

@[simp] theorem depEdge_ofList [DecidableEq α] (w : List α) (e₁ e₂ : Occurrence α) :
    (Trace.ofList I w).depEdge e₁ e₂ ↔ wordDepEdge I w e₁ e₂ := by
  rw [depEdge, liftOn_ofList]

theorem depEdge_not_adj [DecidableEq α] {t : Trace I} {e₁ e₂ : Occurrence α}
    (h : t.depEdge e₁ e₂) : ¬ I.Adj e₁.letter e₂.letter := by
  induction t using Trace.induction_on with
  | h w => exact (depEdge_ofList w e₁ e₂).mp h |>.1

theorem depEdge_index_lt_left [DecidableEq α] {t : Trace I} {e₁ e₂ : Occurrence α}
    (h : t.depEdge e₁ e₂) : e₁.index < t.count e₁.letter := by
  induction t using Trace.induction_on with
  | h w =>
    rcases (depEdge_ofList w e₁ e₂).mp h with ⟨_, i, _, _, rfl, _⟩
    simpa only [count_ofList] using wordOcc_index_lt w i

theorem depEdge_index_lt_right [DecidableEq α] {t : Trace I} {e₁ e₂ : Occurrence α}
    (h : t.depEdge e₁ e₂) : e₂.index < t.count e₂.letter := by
  induction t using Trace.induction_on with
  | h w =>
    rcases (depEdge_ofList w e₁ e₂).mp h with ⟨_, _, j, _, _, rfl⟩
    simpa only [count_ofList] using wordOcc_index_lt w j

/-- Filtering to `P` preserves `wordPrecedes` for occurrences whose letters satisfy `P`. -/
private theorem wordPrecedes_filter_iff [DecidableEq α] (P : α → Prop) [DecidablePred P]
    {w : List α} {e₁ e₂ : Occurrence α} (h₁ : P e₁.letter) (h₂ : P e₂.letter) :
    wordPrecedes (w.filter (fun x => decide (P x))) e₁ e₂ ↔ wordPrecedes w e₁ e₂ := by
  induction w generalizing e₁ e₂ with
  | nil =>
    simp only [List.filter_nil, wordPrecedes]
    exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | cons c ws ih =>
    rw [List.filter_cons]
    by_cases hc : P c
    · simp only [hc, decide_true, ↓reduceIte]
      by_cases h2 : e₂ = ⟨c, 0⟩
      · subst h2
        simp only [not_wordPrecedes_cons_zero]
      · obtain ⟨e₂', rfl⟩ := exists_shiftCons_of_ne_zero c h2
        have h₂' : P e₂'.letter := h₂
        by_cases h1 : e₁ = ⟨c, 0⟩
        · subst h1
          rw [wordPrecedes_cons_zero_shiftCons, wordPrecedes_cons_zero_shiftCons,
            List.count_filter]
          simp only [h₂', decide_true]
        · obtain ⟨e₁', rfl⟩ := exists_shiftCons_of_ne_zero c h1
          rw [wordPrecedes_cons_shiftCons, wordPrecedes_cons_shiftCons]
          exact ih h₁ h₂'
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hs1 : shiftCons c e₁ = e₁ := by
        ext
        · rfl
        · simp only [shiftCons, show e₁.letter ≠ c from fun h => hc (h ▸ h₁), ↓reduceIte]
      have hs2 : shiftCons c e₂ = e₂ := by
        ext
        · rfl
        · simp only [shiftCons, show e₂.letter ≠ c from fun h => hc (h ▸ h₂), ↓reduceIte]
      rw [ih h₁ h₂, ← wordPrecedes_cons_shiftCons c ws e₁ e₂, hs1, hs2]

/-- Two words over `{a, b}` with equal counts and identical occurrence precedence are equal. -/
private theorem binary_list_eq_of_precedes [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {l₁ l₂ : List α},
      (∀ x ∈ l₁, x = a ∨ x = b) → (∀ x ∈ l₂, x = a ∨ x = b) →
      l₁.count a = l₂.count a → l₁.count b = l₂.count b →
      (∀ j k, wordPrecedes l₁ ⟨a, j⟩ ⟨b, k⟩ ↔ wordPrecedes l₂ ⟨a, j⟩ ⟨b, k⟩) →
      l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [], y :: _, _, hy, hca, hcb, _ => by
    exfalso
    rcases hy y List.mem_cons_self with rfl | rfl <;>
      simp only [List.count_nil, List.count_cons_self] at hca hcb <;> omega
  | x :: _, [], hx, _, hca, hcb, _ => by
    exfalso
    rcases hx x List.mem_cons_self with rfl | rfl <;>
      simp only [List.count_nil, List.count_cons_self] at hca hcb <;> omega
  | x :: xs, y :: ys, hx, hy, hca, hcb, hprec => by
    have hcontra : ∀ (c d : α) (cs ds : List α), c ≠ d →
        (c :: cs).count d = (d :: ds).count d →
        (wordPrecedes (c :: cs) ⟨c, 0⟩ ⟨d, 0⟩ → wordPrecedes (d :: ds) ⟨c, 0⟩ ⟨d, 0⟩) → False := by
      intro c d cs ds hcd hcnt hmp
      have hpos : 0 < cs.count d := by
        rw [List.count_cons_of_ne hcd, List.count_cons_self] at hcnt
        omega
      have hs : shiftCons c ⟨d, 0⟩ = ⟨d, 0⟩ := by simp only [shiftCons, hcd.symm, ↓reduceIte]
      have hp : wordPrecedes (c :: cs) ⟨c, 0⟩ ⟨d, 0⟩ := by
        rw [← hs, wordPrecedes_cons_zero_shiftCons]
        exact hpos
      exact not_wordPrecedes_cons_zero d ds ⟨c, 0⟩ (hmp hp)
    have hxy : x = y := by
      rcases hx x List.mem_cons_self with rfl | rfl <;>
        rcases hy y List.mem_cons_self with rfl | rfl
      · rfl
      · exact (hcontra x y xs ys hab hcb (hprec 0 0).mp).elim
      · exact (hcontra y x ys xs hab hcb.symm (hprec 0 0).mpr).elim
      · rfl
    subst hxy
    congr 1
    apply binary_list_eq_of_precedes hab
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    · by_cases hxa : x = a
      · subst hxa
        simp only [List.count_cons_self] at hca
        omega
      · simpa only [List.count_cons_of_ne hxa] using hca
    · by_cases hxb : x = b
      · subst hxb
        simp only [List.count_cons_self] at hcb
        omega
      · simpa only [List.count_cons_of_ne hxb] using hcb
    · intro j k
      rcases hx x List.mem_cons_self with rfl | rfl
      · have h1 : shiftCons x ⟨x, j⟩ = ⟨x, j + 1⟩ := by simp only [shiftCons, ↓reduceIte]
        have h2 : shiftCons x ⟨b, k⟩ = ⟨b, k⟩ := by simp only [shiftCons, hab.symm, ↓reduceIte]
        rw [← wordPrecedes_cons_shiftCons x xs, ← wordPrecedes_cons_shiftCons x ys, h1, h2]
        exact hprec (j + 1) k
      · have h1 : shiftCons x ⟨a, j⟩ = ⟨a, j⟩ := by simp only [shiftCons, hab, ↓reduceIte]
        have h2 : shiftCons x ⟨x, k⟩ = ⟨x, k + 1⟩ := by simp only [shiftCons, ↓reduceIte]
        rw [← wordPrecedes_cons_shiftCons x xs, ← wordPrecedes_cons_shiftCons x ys, h1, h2]
        exact hprec j (k + 1)

/-- **Dependence-graph characterization of traces** [DiekertMetivier1997]: two traces are
equal if and only if they have the same letter multiplicities and the same direct dependence
relation on occurrences. -/
theorem eq_iff_depEdge [DecidableEq α] {t₁ t₂ : Trace I} :
    t₁ = t₂ ↔ (∀ a, t₁.count a = t₂.count a) ∧ t₁.depEdge = t₂.depEdge := by
  refine ⟨fun h => h ▸ ⟨fun _ => rfl, rfl⟩, fun ⟨hcount, hedge⟩ => ?_⟩
  induction t₁ using Trace.induction_on with
  | h u =>
    induction t₂ using Trace.induction_on with
    | h v =>
      rw [ofList_eq_iff_filter_pair]
      intro a b hab
      by_cases heq : a = b
      · subst heq
        have hc : u.count a = v.count a := by simpa only [count_ofList] using hcount a
        have hrep : ∀ w : List α,
            w.filter (fun x => decide (x = a ∨ x = a)) = List.replicate (w.count a) a := by
          intro w
          induction w with
          | nil => rfl
          | cons c cs ih =>
            rw [List.filter_cons]
            by_cases hca : c = a
            · subst hca
              have hdec : decide (c = c ∨ c = c) = true := decide_eq_true (Or.inl rfl)
              rw [hdec]
              simp only [↓reduceIte, List.count_cons_self, List.replicate_succ, ih]
            · have hdec : decide (c = a ∨ c = a) = false :=
                decide_eq_false (not_or.mpr ⟨hca, hca⟩)
              rw [hdec]
              simp only [Bool.false_eq_true, ↓reduceIte, List.count_cons_of_ne hca, ih]
        rw [hrep u, hrep v, hc]
      · apply binary_list_eq_of_precedes heq
        · intro x hx
          exact of_decide_eq_true (List.mem_filter.mp hx).2
        · intro x hx
          exact of_decide_eq_true (List.mem_filter.mp hx).2
        · rw [List.count_filter (p := fun x => decide (x = a ∨ x = b))
              (decide_eq_true (Or.inl rfl)),
            List.count_filter (p := fun x => decide (x = a ∨ x = b))
              (decide_eq_true (Or.inl rfl))]
          simpa only [count_ofList] using hcount a
        · rw [List.count_filter (p := fun x => decide (x = a ∨ x = b))
              (decide_eq_true (Or.inr rfl)),
            List.count_filter (p := fun x => decide (x = a ∨ x = b))
              (decide_eq_true (Or.inr rfl))]
          simpa only [count_ofList] using hcount b
        · intro j k
          rw [wordPrecedes_filter_iff (fun x => x = a ∨ x = b) (Or.inl rfl) (Or.inr rfl),
            wordPrecedes_filter_iff (fun x => x = a ∨ x = b) (Or.inl rfl) (Or.inr rfl)]
          have he := congrFun (congrFun hedge ⟨a, j⟩) ⟨b, k⟩
          simp only [depEdge_ofList, wordDepEdge] at he
          constructor
          · intro hp
            exact ((eq_iff_iff.mp he).mp ⟨hab, hp⟩).2
          · intro hp
            exact ((eq_iff_iff.mp he).mpr ⟨hab, hp⟩).2

/-! ### The dependence poset `Occ t` -/

/-- The canonical finite set of letter occurrences of a trace `t`, equipped with the dependence
partial order. -/
@[ext]
structure Occ [DecidableEq α] (t : Trace I) where
  /-- The letter at this occurrence. -/
  letter : α
  /-- Zero-based index among copies of `letter` in `t`. -/
  index : ℕ
  /-- The index is strictly less than the multiplicity of `letter` in `t`. -/
  index_lt : index < t.count letter

namespace Occ

/-- Forget the trace bound to obtain the underlying `Occurrence α`. -/
@[expose] def toOccurrence [DecidableEq α] {t : Trace I} (e : Occ t) : Occurrence α :=
  ⟨e.letter, e.index⟩

theorem toOccurrence_injective [DecidableEq α] {t : Trace I} :
    Function.Injective (toOccurrence (t := t)) := by
  intro e₁ e₂ h
  ext
  · exact congrArg Occurrence.letter h
  · exact congrArg Occurrence.index h

/-- The unique position of an occurrence `e : Occ (ofList I w)` inside `w`. -/
private theorem exists_pos [DecidableEq α] {w : List α} (e : Occ (Trace.ofList I w)) :
    ∃ i : Fin w.length, wordOcc w i = e.toOccurrence :=
  exists_wordOcc_eq (by simpa only [count_ofList] using e.index_lt)

/-- Direct dependence lifted to `Occ t`. -/
@[expose] def Edge [DecidableEq α] {t : Trace I} (e₁ e₂ : Occ t) : Prop :=
  t.depEdge e₁.toOccurrence e₂.toOccurrence

/-- The dependence order on `Occ t`: reflexive-transitive closure of direct dependence. -/
instance [DecidableEq α] (t : Trace I) : PartialOrder (Occ t) where
  le e₁ e₂ := Relation.ReflTransGen Edge e₁ e₂
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm e₁ e₂ h₁₂ h₂₁ := by
    induction t using Trace.induction_on with
    | h w =>
      have hpos : ∀ {x y : Occ (Trace.ofList I w)},
          Relation.ReflTransGen Edge x y →
          ∀ {i j : Fin w.length}, wordOcc w i = x.toOccurrence → wordOcc w j = y.toOccurrence →
            i ≤ j := by
        intro x y hxy
        induction hxy with
        | refl =>
          intro i j hi hj
          exact le_of_eq (wordOcc_injective w (hi.trans hj.symm))
        | tail _ hstep ih =>
          intro i k hi hk
          rcases (depEdge_ofList w _ _).mp hstep with ⟨_, i', k', hlt, hi', hk'⟩
          have hk_eq : k' = k := wordOcc_injective w (hk'.trans hk.symm)
          exact le_trans (ih hi hi') (le_of_lt (hk_eq ▸ hlt))
      obtain ⟨i₁, hi₁⟩ := exists_pos e₁
      obtain ⟨i₂, hi₂⟩ := exists_pos e₂
      have hij : i₁ = i₂ := le_antisymm (hpos h₁₂ hi₁ hi₂) (hpos h₂₁ hi₂ hi₁)
      exact toOccurrence_injective (hi₁.symm.trans ((congrArg (wordOcc w) hij).trans hi₂))

theorem le_iff_reflTransGen [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} :
    e₁ ≤ e₂ ↔ Relation.ReflTransGen Edge e₁ e₂ := Iff.rfl

theorem lt_of_edge [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} (h : Edge e₁ e₂) : e₁ < e₂ := by
  refine lt_of_le_of_ne (Relation.ReflTransGen.single h) ?_
  rintro rfl
  induction t using Trace.induction_on with
  | h w =>
    rcases (depEdge_ofList w _ _).mp h with ⟨_, i, j, hij, hi, hj⟩
    exact ne_of_lt hij (wordOcc_injective w (hi.trans hj.symm))

theorem lt_iff_transGen [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} :
    e₁ < e₂ ↔ Relation.TransGen Edge e₁ e₂ := by
  constructor
  · intro hlt
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hlt.le with rfl | htg
    · exact (lt_irrefl _ hlt).elim
    · exact htg
  · intro htg
    induction htg with
    | single h => exact lt_of_edge h
    | tail _ hstep ih => exact lt_trans ih (lt_of_edge hstep)

/-- Position monotonicity in any representative word along `<` in `Occ (ofList I w)`. -/
theorem pos_lt_of_lt [DecidableEq α] {w : List α} {e₁ e₂ : Occ (Trace.ofList I w)}
    (hlt : e₁ < e₂) {i₁ i₂ : Fin w.length}
    (h₁ : wordOcc w i₁ = e₁.toOccurrence) (h₂ : wordOcc w i₂ = e₂.toOccurrence) : i₁ < i₂ := by
  have htg := lt_iff_transGen.mp hlt
  clear hlt
  induction htg generalizing i₂ with
  | single hedge =>
    rcases (depEdge_ofList w _ _).mp hedge with ⟨_, j₁, j₂, hjlt, hj₁, hj₂⟩
    have e1 : i₁ = j₁ := wordOcc_injective w (h₁.trans hj₁.symm)
    have e2 : i₂ = j₂ := wordOcc_injective w (h₂.trans hj₂.symm)
    exact e1 ▸ e2 ▸ hjlt
  | tail _ hstep ih =>
    rcases (depEdge_ofList w _ _).mp hstep with ⟨_, j₁, j₂, hjlt, hj₁, hj₂⟩
    have e2 : i₂ = j₂ := wordOcc_injective w (h₂.trans hj₂.symm)
    exact lt_trans (ih hj₁) (e2 ▸ hjlt)

/-- Every strict inequality `e₁ < e₂` in `Occ t` factors through a direct dependence edge into
`e₂`. -/
private theorem exists_edge_of_lt [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} (hlt : e₁ < e₂) :
    ∃ e' : Occ t, e₁ ≤ e' ∧ Edge e' e₂ := by
  cases lt_iff_transGen.mp hlt with
  | single hedge => exact ⟨e₁, le_rfl, hedge⟩
  | tail htg hedge => exact ⟨_, Relation.TransGen.to_reflTransGen htg, hedge⟩

/-- Minimal elements of the dependence order `Occ t` are precisely the first (`index = 0`)
occurrences of letters that left-divide `t`. -/
theorem isMin_iff_index_zero_and_of_dvd [DecidableEq α] {t : Trace I} {e : Occ t} :
    IsMin e ↔ e.index = 0 ∧ Trace.of I e.letter ∣ t := by
  induction t using Trace.induction_on with
  | h w =>
    obtain ⟨i, hi⟩ := exists_pos e
    have hletter : w[i.val] = e.letter := congrArg Occurrence.letter hi
    have hidx : (w.take i.val).count e.letter = e.index := by
      simpa only [wordOcc, toOccurrence, hletter] using congrArg Occurrence.index hi
    constructor
    · intro hmin
      have hindep_take : ∀ b ∈ w.take i.val, I.Adj b e.letter := by
        intro b hb
        obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hb
        have hki : k < i.val := (Nat.lt_min.mp (List.length_take ▸ hk_lt)).1
        rw [List.getElem_take (h := hk_lt)]
        by_contra hdep
        let j : Fin w.length := ⟨k, Nat.lt_trans hki i.isLt⟩
        let e' : Occ (Trace.ofList I w) :=
          ⟨w[j.val], (wordOcc w j).index, by
            simpa only [count_ofList, wordOcc] using wordOcc_index_lt w j⟩
        have hlt : e' < e := lt_of_edge ((depEdge_ofList w _ _).mpr ⟨hdep, j, i, hki, rfl, hi⟩)
        exact not_lt_of_ge (hmin hlt.le) hlt
      have hnot_mem : e.letter ∉ w.take i.val := fun hm =>
        I.loopless.irrefl e.letter (hindep_take e.letter hm)
      refine ⟨by rw [← hidx, List.count_eq_zero.mpr hnot_mem], of_dvd_ofList_iff.mpr ?_⟩
      have hsplit : w = w.take i.val ++ e.letter :: w.drop (i.val + 1) := by
        have h1 := List.take_append_drop i.val w
        rw [List.drop_eq_getElem_cons i.isLt, hletter] at h1
        exact h1.symm
      exact ⟨w.take i.val, w.drop (i.val + 1), hsplit, hindep_take⟩
    · rintro ⟨hzero, hdvd⟩
      rcases of_dvd_ofList_iff.mp hdvd with ⟨w₁, w₂, hw, hindep⟩
      have hnot_w₁ : e.letter ∉ w₁ := fun hm => I.loopless.irrefl e.letter (hindep e.letter hm)
      have hpos_w₁ : w₁.length < w.length := by
        simp only [hw, List.length_append, List.length_cons]
        omega
      have hocc_w₁ : wordOcc w ⟨w₁.length, hpos_w₁⟩ = e.toOccurrence := by
        have hget : w[w₁.length]'hpos_w₁ = e.letter := by
          simp only [hw, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        have htake : w.take w₁.length = w₁ := by simp only [hw, List.take_left]
        ext
        · exact hget
        · simp only [wordOcc, hget, htake, List.count_eq_zero.mpr hnot_w₁, toOccurrence, hzero]
      have hi_eq : i.val = w₁.length :=
        congrArg Fin.val (wordOcc_injective w (hi.trans hocc_w₁.symm))
      intro e' hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · rcases exists_edge_of_lt hlt with ⟨e'', _, hedge⟩
        rcases (depEdge_ofList w _ _).mp hedge with ⟨hdep, j₁, j₂, hjlt, hj₁, hj₂⟩
        have hj1_lt : j₁.val < w₁.length := by
          rw [← hi_eq, ← wordOcc_injective w (hj₂.trans hi.symm)]
          exact hjlt
        have hmem : w[j₁.val] ∈ w₁ := by
          have hget : w[j₁.val] = w₁[j₁.val]'hj1_lt := by
            simp only [hw, List.getElem_append_left hj1_lt]
          exact hget ▸ List.getElem_mem hj1_lt
        exact (hdep ((congrArg Occurrence.letter hj₁).symm ▸ hindep w[j₁.val] hmem)).elim

end Occ

/-! ### Chains and dependence height -/

/-- `HasDepChain n e` holds when there is a strictly increasing chain of `n` steps
`e₀ < e₁ < ⋯ < eₙ = e` in the dependence order `Occ t`. -/
inductive HasDepChain [DecidableEq α] {t : Trace I} : ℕ → Occ t → Prop
  /-- A trivial chain of `0` steps ending at `e`. -/
  | zero (e : Occ t) : HasDepChain 0 e
  /-- Extending a chain of `n` steps ending at `e₁` by one strict order step `e₁ < e₂`. -/
  | succ {n : ℕ} {e₁ e₂ : Occ t} : HasDepChain n e₁ → e₁ < e₂ → HasDepChain (n + 1) e₂

theorem HasDepChain.lt_length [DecidableEq α] {t : Trace I} {n : ℕ} {e : Occ t}
    (hc : HasDepChain n e) : n < t.length := by
  induction t using Trace.induction_on with
  | h w =>
    suffices ∀ {m : ℕ} {x : Occ (Trace.ofList I w)}, HasDepChain m x →
        ∀ i : Fin w.length, wordOcc w i = x.toOccurrence → m ≤ i.val by
      obtain ⟨i, hi⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e.index_lt)
      rw [length_ofList]
      exact Nat.lt_of_le_of_lt (this hc i hi) i.isLt
    intro m x hm
    induction hm with
    | zero _ =>
      intro _ _
      exact Nat.zero_le _
    | @succ k e₁ e₂ _ hlt ih =>
      intro i₂ hi₂
      obtain ⟨i₁, hi₁⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e₁.index_lt)
      have h1 : k ≤ i₁.val := ih i₁ hi₁
      have h2 : i₁ < i₂ := Occ.pos_lt_of_lt hlt hi₁ hi₂
      omega

open Classical in
/-- The zero-based height of an occurrence `e : Occ t` in the dependence order: the maximum `n`
for which a strictly increasing chain of `n` steps ends at `e`. -/
noncomputable def depHeight [DecidableEq α] {t : Trace I} (e : Occ t) : ℕ :=
  Nat.findGreatest (fun n => HasDepChain n e) t.length

theorem hasDepChain_depHeight [DecidableEq α] {t : Trace I} (e : Occ t) :
    HasDepChain (depHeight e) e := by
  classical
  unfold depHeight
  exact Nat.findGreatest_spec (P := fun n => HasDepChain n e) (m := 0) (Nat.zero_le _)
    (HasDepChain.zero e)

theorem le_depHeight_of_hasDepChain [DecidableEq α] {t : Trace I} {n : ℕ} {e : Occ t}
    (h : HasDepChain n e) : n ≤ depHeight e := by
  classical
  unfold depHeight
  exact Nat.le_findGreatest (P := fun n => HasDepChain n e) (Nat.le_of_lt h.lt_length) h

theorem depHeight_eq_iff [DecidableEq α] {t : Trace I} {e : Occ t} {k : ℕ} :
    depHeight e = k ↔ HasDepChain k e ∧ ∀ n, HasDepChain n e → n ≤ k := by
  constructor
  · rintro rfl
    exact ⟨hasDepChain_depHeight e, fun _ h => le_depHeight_of_hasDepChain h⟩
  · rintro ⟨hk, hmax⟩
    exact le_antisymm (hmax _ (hasDepChain_depHeight e)) (le_depHeight_of_hasDepChain hk)

/-- Strict inequality in the dependence order strictly increases `depHeight`. -/
theorem depHeight_lt_of_lt [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} (h : e₁ < e₂) :
    depHeight e₁ < depHeight e₂ :=
  Nat.lt_of_succ_le (le_depHeight_of_hasDepChain ((hasDepChain_depHeight e₁).succ h))

/-- An occurrence has dependence height `0` if and only if it is minimal in the dependence order. -/
theorem depHeight_eq_zero_iff_isMin [DecidableEq α] {t : Trace I} {e : Occ t} :
    depHeight e = 0 ↔ IsMin e := by
  constructor
  · intro h0 e' hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hlt' := depHeight_lt_of_lt hlt
      omega
  · intro hmin
    rw [depHeight_eq_iff]
    refine ⟨HasDepChain.zero e, fun n hn => ?_⟩
    cases hn with
    | zero => exact Nat.le_refl 0
    | succ _ hlt => exact (not_lt_of_ge (hmin hlt.le) hlt).elim

/-- Every occurrence of dependence height `k + 1` has a direct dependence predecessor of height
`k`. -/
theorem exists_depEdge_depHeight_eq [DecidableEq α] {t : Trace I} {e : Occ t} {k : ℕ}
    (h : depHeight e = k + 1) : ∃ e' : Occ t, Occ.Edge e' e ∧ depHeight e' = k := by
  have hc : HasDepChain (k + 1) e := h ▸ hasDepChain_depHeight e
  cases hc with
  | @succ _ e₁ _ hc₁ hlt =>
    rcases Occ.exists_edge_of_lt hlt with ⟨e', hle, hedge⟩
    refine ⟨e', hedge, ?_⟩
    have hge : k ≤ depHeight e' := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_depHeight_of_hasDepChain hc₁
      · exact le_trans (le_depHeight_of_hasDepChain hc₁) (le_of_lt (depHeight_lt_of_lt hlt'))
    have hlt'' : depHeight e' < k + 1 := h ▸ depHeight_lt_of_lt (Occ.lt_of_edge hedge)
    omega

end Cslib.Language.Trace
