/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.EditDistance.Unit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Isometric Embedding of Hamming Space into Edit-Distance Space

This module constructs an explicit zero-distortion isometric embedding of any fixed-length
Hamming cube `(Σ^d, Δ)` into the unit-cost Levenshtein edit-distance space `(Σ^{d(d+1)}, ED)`,
using the unit-cost metric axioms imported from
`CslibFrontier.Algorithms.Lean.EditDistance.Unit`.

Given any alphabet `α` with a distinguished separator symbol `sep : α`, padding each symbol
of a length-`d` word `x` with `d` trailing copies of `sep` produces a word of length
`d * (d + 1)` whose active positions `i * (d + 1)` are spaced `d + 1` apart. Any edit script
of cost at most `d` shifts coordinates by at most `d` positions, preventing any non-separator
symbol at active position `i * (d + 1)` from matching a different active position
`j * (d + 1)`. Every mismatching coordinate `x_i ≠ y_i` therefore incurs its own distinct
unit-cost operation, yielding the exact identity `ED(f(x), f(y)) = Δ(x, y)`.

## Main definitions

* `Cslib.Algorithms.Lean.EditDistance.listHammingDist`: Hamming distance between
  equal-length lists over `α`.
* `Cslib.Algorithms.Lean.EditDistance.padEditEmbed`: separator-padded embedding
  `List α → List α` of output length `d * (d + 1)` for inputs of length `d`.
* `Cslib.Algorithms.Lean.EditDistance.padEditEmbedFin`: typed `Fin d → α` specialization
  of `padEditEmbed`.

## Main results

* `Cslib.Algorithms.Lean.EditDistance.editDist_padEditEmbed_eq`: exact isometry
  `editDist Costs.unit (padEditEmbed sep x) (padEditEmbed sep y) = listHammingDist x y` for all
  lists `x, y : List α` with `x.length = y.length`.
* `Cslib.Algorithms.Lean.EditDistance.editDist_padEditEmbedFin_eq_hammingDist`: exact
  isometry from `hammingDist` on `Fin d → α` into unit-cost edit distance on `List α`.
* `Cslib.Algorithms.Lean.EditDistance.padEditEmbed_injective`: injectivity of
  `padEditEmbed sep` on lists.
* `Cslib.Algorithms.Lean.EditDistance.computableInPolyTime_padEditEmbed_bool`: multi-tape
  Turing machine polynomial-time computability of `padEditEmbed false` on bitstrings.
-/

public section

namespace Cslib.Algorithms.Lean.EditDistance

open Cslib.Algorithms.Lean.EditDistance
open Turing.MultiTapeTM

section Metric

variable {α : Type*} [DecidableEq α]

/-- Common-prefix mismatch count between two lists: counts positions `i < min x.length y.length`
where `x[i] ≠ y[i]`, ignoring any unmatched suffix (so e.g. `listHammingDist [] [true] = 0`).
Agrees with standard Hamming distance on equal-length lists, which is the domain of the
isometry theorems below. -/
@[expose] def listHammingDist : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a = b then 0 else 1) + listHammingDist xs ys

/-- Hamming distance with the empty list on the left is zero. -/
@[simp]
theorem listHammingDist_nil_left (y : List α) : listHammingDist [] y = 0 := rfl

/-- Hamming distance with the empty list on the right is zero. -/
@[simp]
theorem listHammingDist_nil_right (x : List α) : listHammingDist x [] = 0 := by
  cases x <;> rfl

/-- Single-step recurrence for `listHammingDist` on non-empty lists. -/
@[simp]
theorem listHammingDist_cons_cons (a b : α) (xs ys : List α) :
    listHammingDist (a :: xs) (b :: ys) = (if a = b then 0 else 1) + listHammingDist xs ys :=
  rfl

/-- `listHammingDist` on `List.ofFn` agrees identically with Mathlib's `hammingDist`. -/
theorem listHammingDist_ofFn {d : ℕ} (x y : Fin d → α) :
    listHammingDist (List.ofFn x) (List.ofFn y) = hammingDist x y := by
  induction d with
  | zero => simp [hammingDist]
  | succ d ih =>
    rw [List.ofFn_succ, List.ofFn_succ, listHammingDist_cons_cons, ih]
    have huniv : (Finset.univ : Finset (Fin (d + 1))) =
        insert 0 (Finset.univ.map (Fin.succEmb d)) := by
      ext i; cases i using Fin.cases <;> simp
    have hrhs : hammingDist x y =
        ((insert (0 : Fin (d + 1)) (Finset.univ.map (Fin.succEmb d))).filter
          fun i ↦ x i ≠ y i).card := by
      change (Finset.univ.filter _).card = _; rw [huniv]
    rw [hrhs, Finset.filter_insert]
    have htail : ((Finset.univ.map (Fin.succEmb d)).filter fun i ↦ x i ≠ y i).card =
        hammingDist (fun i : Fin d ↦ x i.succ) (fun i : Fin d ↦ y i.succ) := by
      rw [Finset.filter_map, Finset.card_map]; rfl
    by_cases h : x 0 = y 0
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, zero_add, htail]
    · have hnot : (0 : Fin (d + 1)) ∉ (Finset.univ.map (Fin.succEmb d)).filter
          (fun i ↦ x i ≠ y i) := by simp
      simp only [h, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [Finset.card_insert_of_notMem hnot, htail, Nat.add_comm]

/-- Equal-length lists have `listHammingDist` equal to the cardinality of mismatching indices. -/
theorem listHammingDist_eq_card_filter {d : ℕ} {x y : List α}
    (hx : x.length = d) (hy : y.length = d) :
    listHammingDist x y =
      ((Finset.univ : Finset (Fin d)).filter fun i ↦
        x[i.val]'(hx ▸ i.isLt) ≠ y[i.val]'(hy ▸ i.isLt)).card := by
  let fx : Fin d → α := fun i ↦ x[i.val]'(hx ▸ i.isLt)
  let fy : Fin d → α := fun i ↦ y[i.val]'(hy ▸ i.isLt)
  have hox : List.ofFn fx = x := List.ext_getElem (by simp [hx]) fun i _ _ ↦ by simp [fx]
  have hoy : List.ofFn fy = y := List.ext_getElem (by simp [hy]) fun i _ _ ↦ by simp [fy]
  calc
    listHammingDist x y = listHammingDist (List.ofFn fx) (List.ofFn fy) := by rw [hox, hoy]
    _ = hammingDist fx fy := listHammingDist_ofFn fx fy
    _ = _ := rfl

/-- Unit-cost edit distance is always at most `listHammingDist` on equal-length lists. -/
theorem editDist_unit_le_listHammingDist {x y : List α} (h : x.length = y.length) :
    editDist Costs.unit x y ≤ listHammingDist x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      calc
        editDist Costs.unit (a :: xs) (b :: ys) ≤
            (Costs.unit : Costs α).sub a b + editDist Costs.unit xs ys :=
          editDist_cons_cons_le Costs.unit a b xs ys
        _ ≤ (if a = b then 0 else 1) + listHammingDist xs ys :=
          Nat.add_le_add (by simp [Costs.unit_sub]) (ih h)

/-- `listHammingDist x y` is bounded by `x.length`. -/
theorem listHammingDist_le_length (x y : List α) : listHammingDist x y ≤ x.length := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      simp only [listHammingDist_cons_cons, List.length_cons]
      have := ih ys
      split_ifs <;> omega

/-- `listHammingDist` on equal-length lists vanishes iff the lists are equal. -/
theorem listHammingDist_eq_zero_iff {x y : List α} (h : x.length = y.length) :
    listHammingDist x y = 0 ↔ x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [listHammingDist_cons_cons, Nat.add_eq_zero_iff, ih h, List.cons.injEq]
      split_ifs with hab <;> simp [hab]

end Metric

section Embedding

/-- Separator-padded block `a :: sep^k` for a single symbol `a` and stride `k`. -/
private def padWithStride {α : Type*} (sep : α) (k : ℕ) (x : List α) : List α :=
  x.flatMap fun a ↦ a :: List.replicate k sep

/-- Separator-padded embedding of a length-`d` word `x : List α` into a word of length
`d * (d + 1)`, inserting `d` copies of `sep` after each character of `x`. -/
def padEditEmbed {α : Type*} (sep : α) (x : List α) : List α :=
  padWithStride sep x.length x

/-- Typed `Fin d → α` version of `padEditEmbed`. -/
def padEditEmbedFin {α : Type*} (sep : α) {d : ℕ} (x : Fin d → α) : List α :=
  padEditEmbed sep (List.ofFn x)

private lemma length_padWithStride {α : Type*} (sep : α) (k : ℕ) (x : List α) :
    (padWithStride sep k x).length = x.length * (k + 1) := by
  induction x with
  | nil => simp [padWithStride]
  | cons a xs ih =>
    simp only [padWithStride, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate] at ih ⊢
    rw [ih]
    ring

/-- The padded word `padEditEmbed sep x` has length `x.length * (x.length + 1)`. -/
@[simp]
theorem length_padEditEmbed {α : Type*} (sep : α) (x : List α) :
    (padEditEmbed sep x).length = x.length * (x.length + 1) :=
  length_padWithStride sep x.length x

/-- The padded word `padEditEmbedFin sep x` has length `d * (d + 1)`. -/
@[simp]
theorem length_padEditEmbedFin {α : Type*} (sep : α) {d : ℕ} (x : Fin d → α) :
    (padEditEmbedFin sep x).length = d * (d + 1) := by
  simp [padEditEmbedFin]

private lemma getElem_padWithStride {α : Type*} (sep : α) (k : ℕ) (x : List α)
    {p : ℕ} (hp : p < (padWithStride sep k x).length) :
    (padWithStride sep k x)[p] =
      if p % (k + 1) = 0 then
        x[p / (k + 1)]'(by
          rw [length_padWithStride] at hp
          exact Nat.div_lt_of_lt_mul (by linarith))
      else sep := by
  induction x generalizing p with
  | nil => simp [padWithStride] at hp
  | cons a xs ih =>
    simp only [padWithStride, List.flatMap_cons] at hp ⊢
    have hhead : (a :: List.replicate k sep).length = k + 1 := by simp
    rcases lt_or_ge p (k + 1) with hlt | hge
    · rw [List.getElem_append_left (by omega)]
      have hdiv : p / (k + 1) = 0 := Nat.div_eq_of_lt hlt
      have hmod : p % (k + 1) = p := Nat.mod_eq_of_lt hlt
      rcases p with _ | p'
      · simp
      · simp [hmod]
    · rw [List.getElem_append_right (by omega)]
      simp only [hhead]
      have hp' : p - (k + 1) < (padWithStride sep k xs).length := by
        rw [List.length_append, hhead] at hp
        change p - (k + 1) < (xs.flatMap _).length
        omega
      have hrec := ih hp'
      simp only [padWithStride] at hrec
      rw [hrec]
      have hpeq : p = (p - (k + 1)) + (k + 1) := by omega
      have hmod : (p - (k + 1)) % (k + 1) = p % (k + 1) := by
        conv_rhs => rw [hpeq, Nat.add_mod_right]
      have hdiv : p / (k + 1) = (p - (k + 1)) / (k + 1) + 1 := by
        conv_lhs => rw [hpeq]
        exact Nat.add_div_right (p - (k + 1)) (Nat.succ_pos k)
      simp only [hmod]
      split_ifs with hm
      · simp [hdiv]
      · rfl

/-- At active index `i * (x.length + 1)`, `padEditEmbed sep x` recovers `x[i]`. -/
theorem getElem_padEditEmbed_mul {α : Type*} (sep : α) (x : List α) {i : ℕ}
    (hi : i < x.length) :
    (padEditEmbed sep x)[i * (x.length + 1)]'(by
      rw [length_padEditEmbed]
      exact Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _)) = x[i] := by
  have hp : i * (x.length + 1) < (padWithStride sep x.length x).length := by
    rw [length_padWithStride]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _)
  have h := getElem_padWithStride sep x.length x hp
  simp only [Nat.mul_mod_left, ↓reduceIte,
    Nat.mul_div_cancel i (Nat.succ_pos x.length)] at h
  exact h

/-- Off the active multiples of `x.length + 1`, `padEditEmbed sep x` equals `sep`. -/
theorem getElem_padEditEmbed_of_mod_ne_zero {α : Type*} (sep : α) (x : List α) {p : ℕ}
    (hp : p < x.length * (x.length + 1)) (hm : p % (x.length + 1) ≠ 0) :
    (padEditEmbed sep x)[p]'(by rwa [length_padEditEmbed]) = sep := by
  have hp' : p < (padWithStride sep x.length x).length := by rwa [length_padWithStride]
  have h := getElem_padWithStride sep x.length x hp'
  simp only [hm, ↓reduceIte] at h
  exact h

/-- `padEditEmbed sep` is injective on all lists over `α`. -/
theorem padEditEmbed_injective {α : Type*} (sep : α) :
    Function.Injective (padEditEmbed sep : List α → List α) := by
  intro x y hxy
  have hlen_prod : x.length * (x.length + 1) = y.length * (y.length + 1) := by
    simpa only [length_padEditEmbed] using congrArg List.length hxy
  have hlen : x.length = y.length := by
    rcases lt_trichotomy x.length y.length with hlt | heq | hgt
    · exfalso; nlinarith
    · exact heq
    · exfalso; nlinarith
  refine List.ext_getElem hlen fun i hix hiy ↦ ?_
  have h1 := getElem_padEditEmbed_mul sep x hix
  have h2 := getElem_padEditEmbed_mul sep y hiy
  rw [← h1, ← h2]
  simp [hxy, hlen]

/-- `padEditEmbedFin sep` is injective on `Fin d → α`. -/
theorem padEditEmbedFin_injective {α : Type*} (sep : α) (d : ℕ) :
    Function.Injective (padEditEmbedFin sep : (Fin d → α) → List α) := by
  intro x y hxy
  have hlist := padEditEmbed_injective sep hxy
  funext i
  have := congrArg (fun l : List α ↦ l[i.val]?) hlist
  simpa using this

section LowerBound

variable {α : Type*} [DecidableEq α]

/-- Cumulative source length consumed before step `t` of an edit script. -/
private def srcPos (s : EditScript α) (t : ℕ) : ℕ :=
  (EditScript.src (s.take t)).length

/-- Cumulative target length produced before step `t` of an edit script. -/
private def tgtPos (s : EditScript α) (t : ℕ) : ℕ :=
  (EditScript.tgt (s.take t)).length

private lemma op_drift_le_cost (o : EditOp α) :
    |((o.src.length : ℤ) - (o.tgt.length : ℤ))| ≤ (o.cost Costs.unit : ℤ) := by
  cases o with
  | del _ => simp [EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_del]
  | ins _ => simp [EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_ins]
  | sub a b =>
    simp only [EditOp.src, EditOp.tgt, List.length_singleton, sub_self, abs_zero]
    exact Nat.cast_nonneg _

/-- The source-to-target index drift before any step `t` is bounded by the total unit cost of
the edit script. -/
private lemma abs_srcPos_sub_tgtPos_le (s : EditScript α) (t : ℕ) :
    |((srcPos s t : ℤ) - (tgtPos s t : ℤ))| ≤ (EditScript.cost Costs.unit s : ℤ) := by
  have hpre : ∀ u : EditScript α,
      |(((EditScript.src u).length : ℤ) - ((EditScript.tgt u).length : ℤ))| ≤
        (EditScript.cost Costs.unit u : ℤ) := by
    intro u
    induction u with
    | nil => simp
    | cons o u ih =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
        List.length_append, Nat.cast_add]
      have ho := op_drift_le_cost o
      have hsplit : (o.src.length : ℤ) + (EditScript.src u).length -
          (o.tgt.length + (EditScript.tgt u).length) =
          (o.src.length - o.tgt.length) +
            ((EditScript.src u).length - (EditScript.tgt u).length) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add ho ih)
  have htake_cost : EditScript.cost Costs.unit (s.take t) ≤ EditScript.cost Costs.unit s := by
    conv_rhs => rw [← List.take_append_drop t s, EditScript.cost_append]
    omega
  exact (hpre (s.take t)).trans (by exact_mod_cast htake_cost)

/-- Each index in the flattened word is reached at a step when each operation contributes
at most one letter. The same argument applies to both projections of an edit script. -/
private lemma exists_flatMap_step {σ β : Type*} (f : σ → List β)
    (hf : ∀ a, (f a).length ≤ 1) (s : List σ) {p : ℕ} (hp : p < (s.flatMap f).length) :
    ∃ t : Fin s.length, ((s.take t.val).flatMap f).length = p := by
  induction s generalizing p with
  | nil => simp at hp
  | cons a s ih =>
    simp only [List.flatMap_cons, List.length_append] at hp
    by_cases h : p < (f a).length
    · have hzero : p = 0 := by
        have := hf a
        omega
      subst p
      exact ⟨⟨0, by simp⟩, rfl⟩
    · obtain ⟨t, ht⟩ := ih (p := p - (f a).length) (by omega)
      refine ⟨t.succ, ?_⟩
      change (((a :: s).take (t.val + 1)).flatMap f).length = p
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, ht]
      omega

/-- The one letter contributed at a step occurs immediately after the flattened prefix. -/
private lemma getElem?_flatMap_step {σ β : Type*} (f : σ → List β) (s : List σ)
    (t : Fin s.length) {a : β} (h : f s[t.val] = [a]) :
    (s.flatMap f)[((s.take t.val).flatMap f).length]? = some a := by
  have hs : s.flatMap f = (s.take t.val).flatMap f ++
      a :: (s.drop (t.val + 1)).flatMap f := by
    conv_lhs => rw [← List.take_append_drop t.val s]
    simp only [List.flatMap_append, List.drop_eq_getElem_cons t.isLt, List.flatMap_cons,
      h, List.singleton_append]
  rw [hs, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]

private lemma script_cost_eq_sum (s : EditScript α) :
    EditScript.cost Costs.unit s = ∑ t : Fin s.length, s[t.val].cost Costs.unit := by
  induction s with
  | nil => simp
  | cons o s ih =>
    rw [EditScript.cost_cons, ih]
    simpa using (Fin.sum_univ_succ fun t : Fin (o :: s).length ↦
      (o :: s)[t.val].cost Costs.unit).symm

/-- Exact isometry theorem on lists: padding each character of equal-length words `x, y` with
`x.length` copies of any separator symbol `sep` makes their unit-cost Levenshtein edit distance
identically equal to their Hamming distance. -/
theorem editDist_padEditEmbed_eq (sep : α) {x y : List α} (hlen : x.length = y.length) :
    editDist Costs.unit (padEditEmbed sep x) (padEditEmbed sep y) = listHammingDist x y := by
  -- Step 1: Upper bound `ED(pad x, pad y) ≤ Δ(x, y) ≤ x.length` by coordinatewise substitution.
  have hub : editDist Costs.unit (padEditEmbed sep x) (padEditEmbed sep y) ≤
      listHammingDist x y := by
    have hham_pad : listHammingDist (padEditEmbed sep x) (padEditEmbed sep y) =
        listHammingDist x y := by
      have haux : ∀ (k : ℕ) (u v : List α), u.length = v.length →
          listHammingDist (padWithStride sep k u) (padWithStride sep k v) =
            listHammingDist u v := by
        intro k u
        induction u with
        | nil => intro v hv; cases v <;> simp [padWithStride] at hv ⊢
        | cons a us ih =>
          intro v hv
          cases v with
          | nil => simp at hv
          | cons b vs =>
            simp only [List.length_cons, Nat.succ.injEq] at hv
            have hrep : ∀ (m : ℕ) (r₁ r₂ : List α),
                listHammingDist (List.replicate m sep ++ r₁) (List.replicate m sep ++ r₂) =
                  listHammingDist r₁ r₂ := by
              intro m r₁ r₂
              induction m with
              | zero => simp
              | succ m ihm => simp [List.replicate_succ, ihm]
            simp only [padWithStride, List.flatMap_cons, List.cons_append,
              listHammingDist_cons_cons, hrep k]
            exact congrArg _ (ih vs hv)
      simpa only [padEditEmbed, hlen] using haux y.length x y hlen
    calc
      editDist Costs.unit (padEditEmbed sep x) (padEditEmbed sep y) ≤
          listHammingDist (padEditEmbed sep x) (padEditEmbed sep y) :=
        editDist_unit_le_listHammingDist (by simp [hlen])
      _ = listHammingDist x y := hham_pad
  refine le_antisymm hub ?_
  -- Step 2: Lower bound via index-drift localization on an optimal edit script `s`.
  let d := x.length
  have hxlen : x.length = d := rfl
  have hylen : y.length = d := hlen.symm
  let s := optScript Costs.unit (padEditEmbed sep x) (padEditEmbed sep y)
  have hsrc : EditScript.src s = padEditEmbed sep x := src_optScript Costs.unit _ _
  have htgt : EditScript.tgt s = padEditEmbed sep y := tgt_optScript Costs.unit _ _
  have hcost : EditScript.cost Costs.unit s =
      editDist Costs.unit (padEditEmbed sep x) (padEditEmbed sep y) :=
    cost_optScript Costs.unit _ _
  have hcost_le_d : EditScript.cost Costs.unit s ≤ d :=
    hcost ▸ hub.trans (listHammingDist_le_length x y)
  have hyi : ∀ j : Fin d, j.val < y.length := fun j ↦ by omega
  have hprojections (steps : EditScript α) :
      steps.src = steps.flatMap EditOp.src ∧ steps.tgt = steps.flatMap EditOp.tgt := by
    induction steps with
    | nil => simp
    | cons o steps ih =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, List.flatMap_cons, ih.1, ih.2, and_self]
  have hpadded (z : List α) (hz : z.length = d) (i : Fin d) :
      (padEditEmbed sep z)[i.val * (d + 1)]? = some (z[i.val]'(by omega)) := by
    have hi : i.val < z.length := by omega
    have hj : i.val * (z.length + 1) < (padEditEmbed sep z).length := by
      rw [length_padEditEmbed]
      exact Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _)
    have h := (List.getElem?_eq_getElem hj).trans
      (congrArg some (getElem_padEditEmbed_mul sep z hi))
    simpa only [hz] using h
  have hactive (z : List α) (hz : z.length = d) (q : ℕ) (a : α)
      (hq : (padEditEmbed sep z)[q]? = some a) (ha : a ≠ sep) :
      ∃ j : Fin d, q = j.val * (d + 1) ∧ a = z[j.val]'(by omega) := by
    obtain ⟨hqlen, hletter⟩ := List.getElem?_eq_some_iff.mp hq
    have hbound : q < z.length * (z.length + 1) := by
      simpa only [length_padEditEmbed] using hqlen
    have hmod : q % (z.length + 1) = 0 := by
      by_contra hm
      exact ha (hletter.symm.trans (getElem_padEditEmbed_of_mod_ne_zero sep z hbound hm))
    rw [hz] at hbound
    rw [hz] at hmod
    let j : Fin d := ⟨q / (d + 1), Nat.div_lt_of_lt_mul (by linarith)⟩
    have hqj : q = j.val * (d + 1) := by
      have h := Nat.div_add_mod q (d + 1)
      rw [hmod, add_zero, mul_comm] at h
      exact h.symm
    rw [hqj, hpadded z hz j] at hq
    exact ⟨j, hqj, (Option.some.inj hq).symm⟩
  have hsame_idx : ∀ (i j : Fin d) (t : Fin s.length),
      srcPos s t.val = i.val * (d + 1) → tgtPos s t.val = j.val * (d + 1) → i = j := by
    intro i j t hsp htp
    have hdrift := abs_srcPos_sub_tgtPos_le s t.val
    rw [hsp, htp] at hdrift
    have hle : |((i.val : ℤ) - (j.val : ℤ)) * ((d : ℤ) + 1)| ≤ (d : ℤ) := by
      have heq : ((i.val * (d + 1) : ℕ) : ℤ) - ((j.val * (d + 1) : ℕ) : ℤ) =
          ((i.val : ℤ) - (j.val : ℤ)) * ((d : ℤ) + 1) := by push_cast; ring
      rw [← heq]
      exact hdrift.trans (by exact_mod_cast hcost_le_d)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ) + 1)] at hle
    by_contra hij
    have hne : (i.val : ℤ) ≠ (j.val : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
    have h1 : (1 : ℤ) ≤ |(i.val : ℤ) - (j.val : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    nlinarith
  -- Step 3: Assign to each mismatching coordinate `i ∈ M` a distinct unit-cost step of `s`.
  let M : Finset (Fin d) := Finset.univ.filter fun i ↦ x[i.val]'i.isLt ≠ y[i.val]'(hyi i)
  have hex_step : ∀ i ∈ M, ∃ t : Fin s.length,
      1 ≤ s[t.val].cost Costs.unit ∧
        (srcPos s t.val = i.val * (d + 1) ∨ tgtPos s t.val = i.val * (d + 1)) := by
    intro i hiM
    have hxy_ne : x[i.val]'i.isLt ≠ y[i.val]'(hyi i) := (Finset.mem_filter.mp hiM).2
    have hs := hpadded x hxlen i
    have ht := hpadded y hylen i
    rw [← hsrc] at hs
    rw [← htgt] at ht
    have hex : ∃ t : Fin s.length,
        (srcPos s t.val = i.val * (d + 1) ∧ x[i.val]'i.isLt ≠ sep) ∨
        (tgtPos s t.val = i.val * (d + 1) ∧ y[i.val]'(hyi i) ≠ sep) := by
      by_cases hxs : x[i.val]'i.isLt = sep
      · have hys : y[i.val]'(hyi i) ≠ sep := fun h => hxy_ne (hxs.trans h.symm)
        rw [(hprojections s).2] at ht
        obtain ⟨t, ht⟩ := exists_flatMap_step EditOp.tgt
          (fun o => by cases o <;> simp [EditOp.tgt]) s (List.getElem?_eq_some_iff.mp ht).1
        refine ⟨t, Or.inr ⟨?_, hys⟩⟩
        simpa only [tgtPos, (hprojections (s.take t.val)).2] using ht
      · rw [(hprojections s).1] at hs
        obtain ⟨t, hs⟩ := exists_flatMap_step EditOp.src
          (fun o => by cases o <;> simp [EditOp.src]) s (List.getElem?_eq_some_iff.mp hs).1
        refine ⟨t, Or.inl ⟨?_, hxs⟩⟩
        simpa only [srcPos, (hprojections (s.take t.val)).1] using hs
    obtain ⟨t, hpos⟩ := hex
    refine ⟨t, ?_, hpos.imp And.left And.left⟩
    by_contra hcost
    have hz : s[t.val].cost Costs.unit = 0 := by omega
    have hself (o : EditOp α) (h : o.cost Costs.unit = 0) : ∃ a, o = .sub a a := by
      cases o with
      | del _ => simp [EditOp.cost] at h
      | ins _ => simp [EditOp.cost] at h
      | sub a b =>
        by_cases hab : a = b
        · subst b
          exact ⟨a, rfl⟩
        · simp [EditOp.cost, hab] at h
    obtain ⟨a, ha⟩ := hself s[t.val] hz
    have hsa : s.src[srcPos s t.val]? = some a := by
      simpa only [srcPos, (hprojections s).1, (hprojections (s.take t.val)).1] using
        getElem?_flatMap_step EditOp.src s t (a := a) (by simp only [ha, EditOp.src])
    have hta : s.tgt[tgtPos s t.val]? = some a := by
      simpa only [tgtPos, (hprojections s).2, (hprojections (s.take t.val)).2] using
        getElem?_flatMap_step EditOp.tgt s t (a := a) (by simp only [ha, EditOp.tgt])
    rcases hpos with ⟨hsp, hxs⟩ | ⟨htp, hys⟩
    · rw [hsp, hs] at hsa
      have hxa := Option.some.inj hsa
      rw [htgt] at hta
      obtain ⟨j, htj, hay⟩ := hactive y hylen _ a hta (hxa ▸ hxs)
      have hij := hsame_idx i j t hsp htj
      subst j
      exact hxy_ne (hxa.trans hay)
    · rw [htp, ht] at hta
      have hya := Option.some.inj hta
      rw [hsrc] at hsa
      obtain ⟨j, hsj, hax⟩ := hactive x hxlen _ a hsa (hya ▸ hys)
      have hji := hsame_idx j i t hsj htp
      subst j
      exact hxy_ne (hax.symm.trans hya.symm)
  classical
  let pick : {i // i ∈ M} → Fin s.length := fun i ↦ (hex_step i.val i.property).choose
  have hpick_spec (i : {i // i ∈ M}) :
      1 ≤ s[(pick i).val].cost Costs.unit ∧
        (srcPos s (pick i).val = i.val.val * (d + 1) ∨
          tgtPos s (pick i).val = i.val.val * (d + 1)) :=
    (hex_step i.val i.property).choose_spec
  have hpick_inj : Function.Injective pick := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Subtype.ext
    have hi_pos := (hpick_spec ⟨i, hi⟩).2
    have hj_pos := (hpick_spec ⟨j, hj⟩).2
    rw [← heq] at hj_pos
    rcases hi_pos with hi_src | hi_tgt <;> rcases hj_pos with hj_src | hj_tgt
    · exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (hi_src.symm.trans hj_src))
    · exact hsame_idx i j _ hi_src hj_tgt
    · exact (hsame_idx j i _ hj_src hi_tgt).symm
    · exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (hi_tgt.symm.trans hj_tgt))
  -- Sum the unit costs over the injective image of `M`.
  let emb : {i // i ∈ M} ↪ Fin s.length := ⟨pick, hpick_inj⟩
  rw [← hcost, script_cost_eq_sum, listHammingDist_eq_card_filter hxlen hylen]
  calc
    M.card = ∑ _i : {i // i ∈ M}, 1 := by simp
    _ ≤ ∑ i : {i // i ∈ M}, s[(emb i).val].cost Costs.unit :=
      Finset.sum_le_sum fun i _ ↦ (hpick_spec i).1
    _ = ∑ t ∈ Finset.univ.map emb, s[t.val].cost Costs.unit :=
      (Finset.sum_map Finset.univ emb fun t : Fin s.length ↦ s[t.val].cost Costs.unit).symm
    _ ≤ ∑ t : Fin s.length, s[t.val].cost Costs.unit :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Exact isometry theorem on `Fin d → α`: `padEditEmbedFin sep` embeds `(Fin d → α, hammingDist)`
isometrically into `(List α, editDist Costs.unit)` with output length `d * (d + 1)`. -/
theorem editDist_padEditEmbedFin_eq_hammingDist (sep : α) {d : ℕ} (x y : Fin d → α) :
    editDist Costs.unit (padEditEmbedFin sep x) (padEditEmbedFin sep y) = hammingDist x y := by
  rw [padEditEmbedFin, padEditEmbedFin, editDist_padEditEmbed_eq sep (by simp),
    listHammingDist_ofFn]

end LowerBound

open ComputableInPolyTime in
/-- The binary separator-padded isometric embedding `padEditEmbed false : List Bool → List Bool`
is computable in polynomial time on a deterministic multi-tape Turing machine. -/
theorem computableInPolyTime_padEditEmbed_bool :
    ComputableInPolyTime (padEditEmbed false) encBits encBits := by
  obtain ⟨toL, fromL⟩ := bits_encList_polyTime encBool
  refine fromL.comp (flatMapWithInput (encA := encBool) (encB := encBool) toL ?_)
  exact (cons encBool).comp ((snd encBits encBool).prod
    (replicate (encA := encBool) (length_bits.comp (fst encBits encBool)) (const false)))

-- Non-vacuity witness on non-degenerate 4-bit strings with Hamming distance 2.
example :
    let x : Fin 4 → Bool := ![true, false, true, false]
    let y : Fin 4 → Bool := ![true, true, false, false]
    (padEditEmbedFin false x).length = 20 ∧
      editDist Costs.unit (padEditEmbedFin false x) (padEditEmbedFin false y) = 2 ∧
      hammingDist x y = 2 := by
  refine ⟨by simp, ?_, by decide⟩
  rw [editDist_padEditEmbedFin_eq_hammingDist]
  decide

end Embedding

end Cslib.Algorithms.Lean.EditDistance
