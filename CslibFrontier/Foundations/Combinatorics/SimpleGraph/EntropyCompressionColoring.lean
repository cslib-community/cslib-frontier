/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.SquareFree
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy-Compression Thue Choice (`≤ 4`) and Rosenfeld Graph List Coloring (`2 Δ² + 2`)

Strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization in `Foundations` of:

1. **Grytczuk–Kozik–Micek Entropy-Compression Thue Choice Theorem** ([Thue1906];
   [GrytczukKozikMicek2013], Theorem 1): explicit retraction loop `gkmRun`, Catalan Dyck-word
   failure bound `card_gkmRun_fail_le` (reusing Mathlib's `DyckWord` and `catalan`), Thue choice
   upper bound `π_ℓ(P_n) ≤ 4` for all paths (`exists_nonrepetitive_path_listColoring`, reusing
   `Cslib.Word.IsSquareFree`), and `P_4` `2`-color impossibility
   (`not_exists_nonrepetitive_bool_fin_four`).
2. **Non-Repetitive Graph List Coloring via Rosenfeld's Counting Method**
   ([AlonGrytczukHaluszczakRiordan2002]; [DujmovicJoretKozikWood2016]; [Rosenfeld2020]):
   `exists_nonrepetitive_graph_listColoring` proves `π_ℓ(G) ≤ 2 Δ² + 2` for every finite simple
   graph of maximum degree `≤ Δ`. Choosing the rational growth factor `β = 2 (Δ - 1)²` in
   Rosenfeld's inductive counting recurrence collapses the path-counting series to
   `∑ (r + 1) (1 / 2) ^ r ≤ 4` over `ℚ`, keeping the entire development zero-`Real` (whereas the
   asymptotically tighter `(1 + o(1)) Δ²` leading constant of [DujmovicJoretKozikWood2016] and
   [Rosenfeld2020] optimizes `β` using real cube roots).

## Main definitions

* `Cslib.Combinatorics.SimpleGraph.shortestSquareSuffix`: half-length of the shortest nonempty
  square suffix of a list (`0` if none exists).
* `Cslib.Combinatorics.SimpleGraph.gkmRun`: Grytczuk–Kozik–Micek entropy-compression loop
  returning the partial coloring and retraction-length log.
* `Cslib.Combinatorics.SimpleGraph.IsNonrepetitiveGraphColoring`: predicate asserting that no
  simple path on `2 * k` (`k ≥ 1`) vertices forms a color square.

## Main results

* `Cslib.Combinatorics.SimpleGraph.card_gkmRun_fail_le`: Catalan Dyck-word upper bound on the
  number of failing length-`M` input sequences for `gkmRun` ([GrytczukKozikMicek2013], Theorem 1).
* `Cslib.Combinatorics.SimpleGraph.exists_nonrepetitive_path_listColoring`: Grytczuk–Kozik–Micek
  Thue choice theorem (`π_ℓ(P_n) ≤ 4` for all `n`; [GrytczukKozikMicek2013], Theorem 1).
* `Cslib.Combinatorics.SimpleGraph.not_exists_nonrepetitive_bool_fin_four`: `P_4` `2`-color
  impossibility showing no `Bool` coloring of `Fin 4` is square-free ([Thue1906]).
* `Cslib.Combinatorics.SimpleGraph.exists_nonrepetitive_graph_listColoring`: `O(Δ²)`
  non-repetitive graph list coloring (`π_ℓ(G) ≤ 2 * Δ ^ 2 + 2`) on every finite simple graph of
  maximum degree `≤ Δ`, proved via Rosenfeld's counting method ([Rosenfeld2020]; cf.
  [AlonGrytczukHaluszczakRiordan2002], [DujmovicJoretKozikWood2016]).

## References

* [A. Thue, *Über unendliche Zeichenreihen*, 1906][Thue1906].
* [N. Alon, J. Grytczuk, M. Hałuszczak, and O. Riordan, *Non-repetitive colorings of graphs*,
  *Random Structures & Algorithms* 21(3–4):336–346, 2002][AlonGrytczukHaluszczakRiordan2002].
* [J. Grytczuk, J. Kozik, and P. Micek, *New approach to nonrepetitive sequences*,
  *Random Structures & Algorithms* 42(2):214–225, 2013][GrytczukKozikMicek2013].
* [V. Dujmović, G. Joret, J. Kozik, and D. R. Wood, *Nonrepetitive colouring via entropy
  compression*, *Combinatorica* 36(6):661–686, 2016][DujmovicJoretKozikWood2016].
* [M. Rosenfeld, *Another approach to non-repetitive colorings of graphs of bounded degree*,
  *Electron. J. Combin.* 27(3):P3.43, 2020][Rosenfeld2020].
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph

open Cslib.Word

public section

/-- Shortest nonempty square-suffix half-length of `s` (`0` if `s` has no nonempty square
suffix). -/
@[expose] def shortestSquareSuffix {α : Type*} [DecidableEq α] (s : List α) : ℕ :=
  match (List.range (s.length / 2)).find? fun idx =>
    let k := idx + 1
    decide ((s.drop (s.length - 2 * k)).take k = s.drop (s.length - k)) with
  | some idx => idx + 1
  | none => 0

/-- Grytczuk–Kozik–Micek entropy-compression loop on `Fin n` with `4`-element color lists,
returning `(partialColoring, retractionHistory)`. -/
@[expose] def gkmRun {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (inputs : List (Fin 4)) : List α × List ℕ :=
  inputs.foldl (fun st u =>
    if h : st.1.length < n then
      let s' := st.1 ++ [L ⟨st.1.length, h⟩ u]
      let k := shortestSquareSuffix s'
      (s'.take (s'.length - k), st.2 ++ [k])
    else st) ([], [])

/-- Non-repetitive graph coloring: no simple path on `2 * k` (`k ≥ 1`) vertices forms a square. -/
@[expose] def IsNonrepetitiveGraphColoring {V α : Type*} (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ p : Fin (2 * k) → V, Function.Injective p →
    (∀ t : Fin (2 * k - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) →
    ∃ j : Fin k, c (p ⟨j.val, by omega⟩) ≠ c (p ⟨k + j.val, by omega⟩)

end

/-! ### Part 1: GKM Entropy-Compression Thue Choice (`π_ℓ(P_n) ≤ 4`) -/

private theorem shortestSquareSuffix_spec {α : Type*} [DecidableEq α] (s : List α)
    (hpos : 0 < shortestSquareSuffix s) :
    2 * shortestSquareSuffix s ≤ s.length ∧
      (s.drop (s.length - 2 * shortestSquareSuffix s)).take (shortestSquareSuffix s) =
        s.drop (s.length - shortestSquareSuffix s) := by
  unfold shortestSquareSuffix at hpos ⊢
  cases hfind : (List.range (s.length / 2)).find? (fun idx =>
      let k := idx + 1
      decide ((s.drop (s.length - 2 * k)).take k = s.drop (s.length - k))) with
  | none =>
    simp only [hfind] at hpos
    omega
  | some idx =>
    dsimp only
    have hmem : idx ∈ List.range (s.length / 2) := List.mem_of_find?_eq_some hfind
    have hsat := List.find?_some hfind
    rw [List.mem_range] at hmem
    refine ⟨by omega, ?_⟩
    simpa only [decide_eq_true_eq] using hsat

private theorem shortestSquareSuffix_le_half {α : Type*} [DecidableEq α] (s : List α) :
    2 * shortestSquareSuffix s ≤ s.length := by
  by_cases h0 : shortestSquareSuffix s = 0
  · simp only [h0, mul_zero, Nat.zero_le]
  · exact (shortestSquareSuffix_spec s (Nat.pos_of_ne_zero h0)).1

private theorem shortestSquareSuffix_eq_zero_imp {α : Type*} [DecidableEq α] {s : List α}
    (h0 : shortestSquareSuffix s = 0) {k : ℕ} (hk : 0 < k) (hlen : 2 * k ≤ s.length) :
    (s.drop (s.length - 2 * k)).take k ≠ s.drop (s.length - k) := by
  unfold shortestSquareSuffix at h0
  cases hfind : (List.range (s.length / 2)).find? (fun idx =>
      let m := idx + 1
      decide ((s.drop (s.length - 2 * m)).take m = s.drop (s.length - m))) with
  | some idx =>
    simp only [hfind] at h0
    omega
  | none =>
    have hnone := List.find?_eq_none.mp hfind (k - 1) (List.mem_range.mpr (by omega))
    have hk' : k - 1 + 1 = k := by omega
    simp only [hk', decide_eq_true_eq] at hnone
    exact hnone

private theorem shortestSquareSuffix_recover {α : Type*} [DecidableEq α] (s : List α) :
    let k := shortestSquareSuffix s
    let t := s.take (s.length - k)
    s = if k = 0 then t else t ++ t.drop (t.length - k) := by
  intro k t
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, t, Nat.sub_zero, List.take_length]
  · simp only [hk, ↓reduceIte]
    have hspec := shortestSquareSuffix_spec s (Nat.pos_of_ne_zero hk)
    have htlen : t.length = s.length - k := by
      simp only [t, List.length_take]
      omega
    have hdrop : t.drop (t.length - k) = s.drop (s.length - k) := by
      rw [htlen]
      change (s.take (s.length - k)).drop (s.length - k - k) = s.drop (s.length - k)
      rw [List.drop_take]
      have hsub1 : s.length - k - k = s.length - 2 * k := by omega
      have hsub2 : s.length - k - (s.length - 2 * k) = k := by omega
      rw [hsub1, hsub2]
      exact hspec.2
    rw [hdrop]
    exact (List.take_append_drop (s.length - k) s).symm

private theorem isSquareFree_iff_take_drop_ne {α : Type*} {s : List α} :
    IsSquareFree s ↔
      ∀ (i k : ℕ), 0 < k → i + 2 * k ≤ s.length →
        (s.drop i).take k ≠ (s.drop (i + k)).take k := by
  rw [isSquareFree_iff_forall_slice]
  constructor
  · intro h i k hk hik heq
    obtain ⟨j, hj, hne⟩ := h i k hk hik
    have h1 := congrArg (fun l => l[j]?) heq
    have hj1 : j < ((s.drop i).take k).length := by
      simp only [List.length_take, List.length_drop]
      omega
    have hj2 : j < ((s.drop (i + k)).take k).length := by
      simp only [List.length_take, List.length_drop]
      omega
    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
      List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop] at h1
    exact hne (Option.some.inj h1)
  · intro h i k hk hik
    by_contra! hall
    apply h i k hk hik
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]
      omega
    · intro j hj1 hj2
      have hjk : j < k := by
        simp only [List.length_take, List.length_drop] at hj1
        omega
      simp only [List.getElem_take, List.getElem_drop]
      exact hall j hjk

private theorem isSquareFree_append_singleton_of_zero {α : Type*} [DecidableEq α]
    {s : List α} (hs : IsSquareFree s) (x : α)
    (h0 : shortestSquareSuffix (s ++ [x]) = 0) : IsSquareFree (s ++ [x]) := by
  rw [isSquareFree_iff_take_drop_ne] at hs ⊢
  intro i k hk hlen
  have hlen' : i + 2 * k ≤ s.length + 1 := by
    simpa only [List.length_append, List.length_cons, List.length_nil] using hlen
  by_cases hlt : i + 2 * k ≤ s.length
  · have h1 : ((s ++ [x]).drop i).take k = (s.drop i).take k := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
      rw [List.length_drop]
      omega
    have h2 : ((s ++ [x]).drop (i + k)).take k = (s.drop (i + k)).take k := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
      rw [List.length_drop]
      omega
    rw [h1, h2]
    exact hs i k hk hlt
  · have heq : i + 2 * k = (s ++ [x]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hi : i = (s ++ [x]).length - 2 * k := by omega
    have hik : i + k = (s ++ [x]).length - k := by omega
    rw [hik, hi]
    have htake : ((s ++ [x]).drop ((s ++ [x]).length - k)).take k =
        (s ++ [x]).drop ((s ++ [x]).length - k) := by
      apply List.take_of_length_le
      rw [List.length_drop]
      omega
    rw [htake]
    exact shortestSquareSuffix_eq_zero_imp h0 hk (by omega)

private def gkmStep {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (st : List α × List ℕ) (u : Fin 4) : List α × List ℕ :=
  if h : st.1.length < n then
    let s' := st.1 ++ [L ⟨st.1.length, h⟩ u]
    let k := shortestSquareSuffix s'
    (s'.take (s'.length - k), st.2 ++ [k])
  else st

private theorem gkmRun_eq_foldl {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (inputs : List (Fin 4)) :
    gkmRun L inputs = inputs.foldl (gkmStep L) ([], []) := rfl

private theorem gkmRun_nil {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α) :
    gkmRun L [] = ([], []) := rfl

private theorem gkmRun_append_singleton {n : ℕ} {α : Type*} [DecidableEq α]
    (L : Fin n → Fin 4 → α) (xs : List (Fin 4)) (u : Fin 4) :
    gkmRun L (xs ++ [u]) = gkmStep L (gkmRun L xs) u := by
  simp only [gkmRun_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil]

private abbrev HasNonnegBalance (w : List DyckStep) : Prop :=
  ∀ i : ℕ, (w.take i).count DyckStep.D ≤ (w.take i).count DyckStep.U

private def dyckRaw (ks : List ℕ) : List DyckStep :=
  ks.flatMap fun k => DyckStep.U :: List.replicate k DyckStep.D

private def dyckList (ks : List ℕ) (r : ℕ) : List DyckStep :=
  dyckRaw ks ++ List.replicate r DyckStep.D

private theorem dyckRaw_nil : dyckRaw [] = [] := rfl

private theorem dyckRaw_cons (k : ℕ) (ks : List ℕ) :
    dyckRaw (k :: ks) = DyckStep.U :: (List.replicate k DyckStep.D ++ dyckRaw ks) := by
  simp only [dyckRaw, List.flatMap_cons, List.cons_append]

private theorem dyckRaw_append_singleton (ks : List ℕ) (k : ℕ) :
    dyckRaw (ks ++ [k]) = dyckRaw ks ++ (DyckStep.U :: List.replicate k DyckStep.D) := by
  simp only [dyckRaw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem dyckRaw_count_U (ks : List ℕ) :
    (dyckRaw ks).count DyckStep.U = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [dyckRaw_cons, List.count_cons_self, List.count_append, List.count_replicate, ih,
      List.length_cons]
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, zero_add]

private theorem dyckRaw_count_D (ks : List ℕ) :
    (dyckRaw ks).count DyckStep.D = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [dyckRaw_cons, List.count_cons_of_ne (by decide), List.count_append, List.count_replicate,
      ih, List.sum_cons]
    simp only [beq_self_eq_true, ↓reduceIte]

private theorem hasNonnegBalance_append_step {w : List DyckStep} (hw : HasNonnegBalance w) {k : ℕ}
    (hk : w.count DyckStep.D + k ≤ w.count DyckStep.U + 1) :
    HasNonnegBalance (w ++ (DyckStep.U :: List.replicate k DyckStep.D)) := by
  intro i
  by_cases hi : i ≤ w.length
  · rw [List.take_append_of_le_length hi]
    exact hw i
  · rw [List.take_append, List.take_of_length_le (by omega), List.count_append, List.count_append]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show i - w.length ≠ 0 by omega)
    rw [hr, List.take_succ_cons, List.take_replicate, List.count_cons_of_ne (by decide),
      List.count_cons_self, List.count_replicate, List.count_replicate]
    simp only [beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte, zero_add]
    have hmin : min r k ≤ k := Nat.min_le_right r k
    omega

private theorem hasNonnegBalance_append_replicate_D {w : List DyckStep} (hw : HasNonnegBalance w)
    {r : ℕ} (hbal : w.count DyckStep.D + r = w.count DyckStep.U) :
    HasNonnegBalance (w ++ List.replicate r DyckStep.D) := by
  intro i
  by_cases hi : i ≤ w.length
  · rw [List.take_append_of_le_length hi]
    exact hw i
  · rw [List.take_append, List.take_of_length_le (by omega), List.take_replicate,
      List.count_append, List.count_append, List.count_replicate, List.count_replicate]
    simp only [beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero]
    have hmin : min (i - w.length) r ≤ r := Nat.min_le_right _ _
    omega

private theorem dyckRaw_head?_ne_D (ks : List ℕ) : (dyckRaw ks).head? ≠ some DyckStep.D := by
  cases ks with
  | nil => simp only [dyckRaw_nil, List.head?_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  | cons k ks =>
    rw [dyckRaw_cons]
    simp only [List.head?_cons, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true]

private theorem replicate_D_append_dyckRaw_inj {k₁ k₂ : ℕ} {ks₁ ks₂ : List ℕ}
    (h : List.replicate k₁ DyckStep.D ++ dyckRaw ks₁ =
      List.replicate k₂ DyckStep.D ++ dyckRaw ks₂) :
    k₁ = k₂ ∧ dyckRaw ks₁ = dyckRaw ks₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => exact ⟨rfl, by simpa only [List.replicate_zero, List.nil_append] using h⟩
    | succ k₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      exact absurd (by rw [h]; rfl) (dyckRaw_head?_ne_D ks₁)
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      exact absurd (by rw [← h]; rfl) (dyckRaw_head?_ne_D ks₂)
    | succ k₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hk, hraw⟩ := ih h
      exact ⟨congrArg Nat.succ hk, hraw⟩

private theorem dyckRaw_inj : Function.Injective dyckRaw := by
  intro ks₁ ks₂ h
  induction ks₁ generalizing ks₂ with
  | nil =>
    cases ks₂ with
    | nil => rfl
    | cons k₂ ks₂ =>
      rw [dyckRaw_nil, dyckRaw_cons] at h
      exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  | cons k₁ ks₁ ih =>
    cases ks₂ with
    | nil =>
      rw [dyckRaw_nil, dyckRaw_cons] at h
      exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
    | cons k₂ ks₂ =>
      rw [dyckRaw_cons, dyckRaw_cons, List.cons.injEq] at h
      obtain ⟨hk, hraw⟩ := replicate_D_append_dyckRaw_inj h.2
      rw [hk, ih hraw]

private theorem dyckList_inj_left {r : ℕ} {ks₁ ks₂ : List ℕ}
    (h : dyckList ks₁ r = dyckList ks₂ r) : ks₁ = ks₂ :=
  dyckRaw_inj (List.append_cancel_right h)

private theorem gkmStep_invariants {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    {st : List α × List ℕ} {m : ℕ} (u : Fin 4) (hlt : st.1.length < n)
    (hnr : IsSquareFree st.1)
    (hmem : ∀ (i : ℕ) (hi : i < st.1.length) (hn : i < n), ∃ c : Fin 4, st.1[i] = L ⟨i, hn⟩ c)
    (hks_len : st.2.length = m) (hks_sum : st.1.length + st.2.sum = m)
    (hpref : HasNonnegBalance (dyckRaw st.2)) :
    let st' := gkmStep L st u
    st'.1.length ≤ n ∧
    IsSquareFree st'.1 ∧
    (∀ (i : ℕ) (hi : i < st'.1.length) (hn : i < n), ∃ c : Fin 4, st'.1[i] = L ⟨i, hn⟩ c) ∧
    (st'.2.length = m + 1 ∧ st'.1.length + st'.2.sum = m + 1 ∧
      HasNonnegBalance (dyckRaw st'.2)) := by
  intro st'
  dsimp only [st', gkmStep]
  rw [dite_eq_left hlt]
  dsimp only
  set s' := st.1 ++ [L ⟨st.1.length, hlt⟩ u]
  set k := shortestSquareSuffix s'
  have hs'len : s'.length = st.1.length + 1 := by
    simp only [s', List.length_append, List.length_cons, List.length_nil]
  have hk_half : 2 * k ≤ s'.length := shortestSquareSuffix_le_half s'
  have hnewlen : (s'.take (s'.length - k)).length = st.1.length + 1 - k := by
    rw [List.length_take, hs'len]
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hk0 : k = 0
    · rw [hk0, Nat.sub_zero, List.take_length]
      exact isSquareFree_append_singleton_of_zero hnr _ hk0
    · have htake : s'.take (s'.length - k) = st.1.take (s'.length - k) :=
        List.take_append_of_le_length (by omega)
      rw [htake]
      exact hnr.take _
  · intro i hi hn
    rw [List.getElem_take]
    by_cases hix : i < st.1.length
    · rw [show s'[i]'(by omega) = st.1[i]'hix from List.getElem_append_left hix]
      exact hmem i hix hn
    · have hieq : i = st.1.length := by omega
      refine ⟨u, ?_⟩
      have hget : s'[i]'(by omega) = L ⟨st.1.length, hlt⟩ u := by
        simp only [s', hieq, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]
      rw [hget]
      exact congrArg (fun j => L j u) (Fin.ext hieq.symm)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [hnewlen, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    omega
  · rw [dyckRaw_append_singleton]
    apply hasNonnegBalance_append_step hpref
    rw [dyckRaw_count_D, dyckRaw_count_U]
    omega

private theorem gkmRun_invariants {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (inputs : List (Fin 4)) :
    let st := gkmRun L inputs
    st.1.length ≤ n ∧
    IsSquareFree st.1 ∧
    (∀ (i : ℕ) (hi : i < st.1.length) (hn : i < n), ∃ c : Fin 4, st.1[i] = L ⟨i, hn⟩ c) ∧
    (st.1.length < n →
      st.2.length = inputs.length ∧
      st.1.length + st.2.sum = inputs.length ∧
      HasNonnegBalance (dyckRaw st.2)) := by
  induction inputs using List.reverseRecOn with
  | nil =>
    refine ⟨Nat.zero_le n, isSquareFree_nil, fun i hi _ => by
      simp only [gkmRun_nil, List.length_nil] at hi
      omega, fun _ => ⟨rfl, rfl, fun i => by simp [gkmRun_nil, dyckRaw_nil]⟩⟩
  | append_singleton xs u ih =>
    obtain ⟨hlen, hnr, hmem, hfail⟩ := ih
    rw [gkmRun_append_singleton]
    by_cases hlt : (gkmRun L xs).1.length < n
    · obtain ⟨hks_len, hks_sum, hpref⟩ := hfail hlt
      obtain ⟨h1, h2, h3, h4a, h4b, h4c⟩ :=
        gkmStep_invariants L u hlt hnr hmem hks_len hks_sum hpref
      refine ⟨h1, h2, h3, fun _ => ⟨?_, ?_, h4c⟩⟩
      · simpa only [List.length_append, List.length_cons, List.length_nil] using h4a
      · simpa only [List.length_append, List.length_cons, List.length_nil] using h4b
    · dsimp only [gkmStep]
      simp only [hlt, ↓reduceDIte]
      exact ⟨hlen, hnr, hmem, fun hlt' => False.elim hlt'⟩

private theorem gkmStep_inj_of_lt {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) {st₁ st₂ : List α × List ℕ} {u v : Fin 4}
    (h1lt : st₁.1.length < n) (h2lt : st₂.1.length < n)
    (heq : gkmStep L st₁ u = gkmStep L st₂ v) : st₁ = st₂ ∧ u = v := by
  dsimp only [gkmStep] at heq
  simp only [h1lt, h2lt, ↓reduceDIte] at heq
  set s₁' := st₁.1 ++ [L ⟨st₁.1.length, h1lt⟩ u]
  set s₂' := st₂.1 ++ [L ⟨st₂.1.length, h2lt⟩ v]
  have h1 : s₁'.take (s₁'.length - shortestSquareSuffix s₁') =
      s₂'.take (s₂'.length - shortestSquareSuffix s₂') := congrArg Prod.fst heq
  have h2 : st₁.2 ++ [shortestSquareSuffix s₁'] = st₂.2 ++ [shortestSquareSuffix s₂'] :=
    congrArg Prod.snd heq
  have h2_len : st₁.2.length = st₂.2.length := by
    have := congrArg List.length h2
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  obtain ⟨h2_eq, hk_eq⟩ := List.append_inj h2 h2_len
  simp only [List.cons.injEq, and_true] at hk_eq
  have hs'_eq : s₁' = s₂' := by
    have hr1 := shortestSquareSuffix_recover s₁'
    have hr2 := shortestSquareSuffix_recover s₂'
    dsimp only at hr1 hr2
    rw [hr1, hr2, h1, hk_eq]
  have hs_len : st₁.1.length = st₂.1.length := by
    have := congrArg List.length hs'_eq
    simp only [s₁', s₂', List.length_append, List.length_cons, List.length_nil] at this
    omega
  obtain ⟨hs_eq, huv_eq⟩ := List.append_inj hs'_eq hs_len
  simp only [List.cons.injEq, and_true] at huv_eq
  have hidx : (⟨st₁.1.length, h1lt⟩ : Fin n) = ⟨st₂.1.length, h2lt⟩ := Fin.ext hs_len
  rw [hidx] at huv_eq
  exact ⟨Prod.ext hs_eq h2_eq, hinj _ huv_eq⟩

private theorem gkmRun_inj_of_lt {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) {xs ys : List (Fin 4)}
    (hx : (gkmRun L xs).1.length < n) (heq : gkmRun L xs = gkmRun L ys) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    have hy : (gkmRun L ys).1.length < n := by rwa [← heq]
    have hylen := ((gkmRun_invariants L ys).2.2.2 hy).1
    rw [← heq, gkmRun_nil] at hylen
    exact (List.eq_nil_of_length_eq_zero hylen.symm).symm
  | append_singleton p u ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      exfalso
      have hxlen := ((gkmRun_invariants L (p ++ [u])).2.2.2 hx).1
      rw [heq, gkmRun_nil, List.length_nil, List.length_append, List.length_cons,
        List.length_nil] at hxlen
      omega
    | append_singleton q v =>
      rw [gkmRun_append_singleton, gkmRun_append_singleton] at heq
      rw [gkmRun_append_singleton] at hx
      have hp_lt : (gkmRun L p).1.length < n := by
        by_contra hge
        dsimp only [gkmStep] at hx
        simp only [hge, ↓reduceDIte] at hx
      have hq_lt : (gkmRun L q).1.length < n := by
        by_contra hge
        have hlen := congrArg (fun z => z.1.length) heq
        dsimp only [gkmStep] at hlen hx
        simp only [hp_lt, hge, ↓reduceDIte] at hlen hx
        omega
      obtain ⟨hst_eq, huv⟩ := gkmStep_inj_of_lt L hinj hp_lt hq_lt heq
      rw [ih hp_lt hst_eq, huv]

private def findColor {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (i : Fin n) (a : α) : Fin 4 :=
  ((List.finRange 4).find? fun c => decide (L i c = a)).getD 0

private theorem findColor_apply {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) (i : Fin n) (c : Fin 4) :
    findColor L i (L i c) = c := by
  unfold findColor
  cases hfind : (List.finRange 4).find? (fun d => decide (L i d = L i c)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind c (List.mem_finRange c)
    simp only [decide_eq_true_eq, not_true_eq_false] at hnone
  | some d =>
    have hsat := List.find?_some hfind
    simp only [decide_eq_true_eq] at hsat
    exact hinj i hsat

private abbrev Fin4Seq (n : ℕ) := Σ r : Fin n, (Fin r.val → Fin 4)

private theorem sum_range_four_pow_le (n : ℕ) :
    ∑ r ∈ Finset.range n, 4 ^ r ≤ 4 ^ n - 1 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.sub_self, le_refl]
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    omega

private theorem card_fin4Seq_le (n : ℕ) : Fintype.card (Fin4Seq n) ≤ 4 ^ n - 1 := by
  rw [Fintype.card_sigma]
  have hsum : (∑ r : Fin n, Fintype.card (Fin r.val → Fin 4)) = ∑ r ∈ Finset.range n, 4 ^ r := by
    have h1 : ∀ r : Fin n, Fintype.card (Fin r.val → Fin 4) = 4 ^ r.val := fun r => by
      simp only [Fintype.card_fun, Fintype.card_fin]
    simp only [h1, Fin.sum_univ_eq_sum_range]
  rw [hsum]
  exact sum_range_four_pow_le n

private def gkmFailDyckWord {n M : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (u : Fin M → Fin 4) (hu : (gkmRun L (List.ofFn u)).1.length < n) :
    { p : DyckWord // p.semilength = M } :=
  let st := gkmRun L (List.ofFn u)
  have hinv := (gkmRun_invariants L (List.ofFn u)).2.2.2 hu
  have hks_len : st.2.length = M := by simpa only [List.length_ofFn] using hinv.1
  have hks_sum : st.1.length + st.2.sum = M := by simpa only [List.length_ofFn] using hinv.2.1
  have hcntU : (dyckList st.2 st.1.length).count DyckStep.U = M := by
    simp only [dyckList, List.count_append, dyckRaw_count_U, List.count_replicate,
      beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero, hks_len]
  have hcntD : (dyckList st.2 st.1.length).count DyckStep.D = M := by
    simp only [dyckList, List.count_append, dyckRaw_count_D, List.count_replicate,
      beq_self_eq_true, ↓reduceIte]
    omega
  ⟨⟨dyckList st.2 st.1.length, hcntU.trans hcntD.symm,
    hasNonnegBalance_append_replicate_D hinv.2.2 (by
      rw [dyckRaw_count_D, dyckRaw_count_U]
      dsimp only [st] at hks_len hks_sum ⊢
      omega)⟩, hcntU⟩

private theorem gkmFail_enc_inj {n M : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i))
    {u₁ u₂ : Fin M → Fin 4}
    (hu₁ : (gkmRun L (List.ofFn u₁)).1.length < n)
    (hu₂ : (gkmRun L (List.ofFn u₂)).1.length < n)
    (hd : gkmFailDyckWord L u₁ hu₁ = gkmFailDyckWord L u₂ hu₂)
    (hf : (⟨⟨(gkmRun L (List.ofFn u₁)).1.length, hu₁⟩, fun i =>
        findColor L ⟨i.val, by omega⟩ ((gkmRun L (List.ofFn u₁)).1[i.val]'i.isLt)⟩ : Fin4Seq n) =
      ⟨⟨(gkmRun L (List.ofFn u₂)).1.length, hu₂⟩, fun i =>
        findColor L ⟨i.val, by omega⟩ ((gkmRun L (List.ofFn u₂)).1[i.val]'i.isLt)⟩) :
    u₁ = u₂ := by
  have hlen_eq : (gkmRun L (List.ofFn u₁)).1.length = (gkmRun L (List.ofFn u₂)).1.length :=
    congrArg (fun z : Fin4Seq n => z.1.val) hf
  have hs_eq : (gkmRun L (List.ofFn u₁)).1 = (gkmRun L (List.ofFn u₂)).1 := by
    apply List.ext_getElem hlen_eq
    intro i hi₁ hi₂
    obtain ⟨c₁, hc₁⟩ := (gkmRun_invariants L (List.ofFn u₁)).2.2.1 i hi₁ (by omega)
    obtain ⟨c₂, hc₂⟩ := (gkmRun_invariants L (List.ofFn u₂)).2.2.1 i hi₂ (by omega)
    have hf_i : findColor L ⟨i, by omega⟩ ((gkmRun L (List.ofFn u₁)).1[i]'hi₁) =
        findColor L ⟨i, by omega⟩ ((gkmRun L (List.ofFn u₂)).1[i]'hi₂) := by
      have hdep := congrArg (fun (z : Fin4Seq n) =>
        if h : i < z.1.val then z.2 ⟨i, h⟩ else 0) hf
      simp only [hi₁, hi₂, ↓reduceDIte] at hdep
      exact hdep
    rw [hc₁, hc₂, findColor_apply L hinj, findColor_apply L hinj] at hf_i
    rw [hc₁, hc₂, hf_i]
  have hdl_eq :
      dyckList (gkmRun L (List.ofFn u₁)).2 (gkmRun L (List.ofFn u₁)).1.length =
        dyckList (gkmRun L (List.ofFn u₂)).2 (gkmRun L (List.ofFn u₂)).1.length :=
    congrArg (fun z : { p : DyckWord // p.semilength = M } => z.val.toList) hd
  rw [← hlen_eq] at hdl_eq
  have hst_eq : gkmRun L (List.ofFn u₁) = gkmRun L (List.ofFn u₂) :=
    Prod.ext hs_eq (dyckList_inj_left hdl_eq)
  exact List.ofFn_injective (gkmRun_inj_of_lt L hinj hu₁ hst_eq)

private theorem exists_injective_fin4_mem {α : Type*} {S : Finset α} (hS : 4 ≤ S.card) :
    ∃ f : Fin 4 → α, Function.Injective f ∧ ∀ j, f j ∈ S := by
  let e := S.equivFin
  refine ⟨fun j => (e.symm (Fin.castLE hS j)).val, ?_, fun j => (e.symm _).property⟩
  intro j₁ j₂ h
  have hcast : Fin.castLE hS j₁ = Fin.castLE hS j₂ := e.symm.injective (Subtype.ext h)
  exact Fin.ext (congrArg (fun x : Fin S.card => x.val) hcast)

private theorem choose_two_mul_le_four_pow (M : ℕ) : Nat.choose (2 * M) M ≤ 4 ^ M := by
  have hle : Nat.choose (2 * M) M ≤ ∑ k ∈ Finset.range (2 * M + 1), Nat.choose (2 * M) k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hpow : 2 ^ (2 * M) = 4 ^ M := by
    rw [pow_mul]
    norm_num
  rw [Nat.sum_range_choose, hpow] at hle
  exact hle

public section

/-- **GKM Entropy-Compression Catalan Tail Bound** ([GrytczukKozikMicek2013], Theorem 1): the
number of length-`M` input sequences on which `gkmRun L` fails to reach length `n` satisfies
`|fail| * (M + 1) ≤ Nat.choose (2 * M) M * (4 ^ n - 1)`. -/
theorem card_gkmRun_fail_le {n M : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) :
    ((Finset.univ : Finset (Fin M → Fin 4)).filter fun u =>
      (gkmRun L (List.ofFn u)).1.length < n).card * (M + 1) ≤
        Nat.choose (2 * M) M * (4 ^ n - 1) := by
  set fail := (Finset.univ : Finset (Fin M → Fin 4)).filter fun u =>
    (gkmRun L (List.ofFn u)).1.length < n
  let enc : { u : Fin M → Fin 4 // u ∈ fail } →
      { p : DyckWord // p.semilength = M } × Fin4Seq n := fun u =>
    have hu : (gkmRun L (List.ofFn u.val)).1.length < n := (Finset.mem_filter.mp u.property).2
    (gkmFailDyckWord L u.val hu,
      ⟨⟨(gkmRun L (List.ofFn u.val)).1.length, hu⟩, fun i =>
        findColor L ⟨i.val, by omega⟩ ((gkmRun L (List.ofFn u.val)).1[i.val]'i.isLt)⟩)
  have henc_inj : Function.Injective enc := fun u₁ u₂ heq =>
    Subtype.ext (gkmFail_enc_inj L hinj (Finset.mem_filter.mp u₁.property).2
      (Finset.mem_filter.mp u₂.property).2 (congrArg Prod.fst heq) (congrArg Prod.snd heq))
  have hfail_le : fail.card ≤ catalan M * Fintype.card (Fin4Seq n) := by
    have hcard := Fintype.card_le_of_injective enc henc_inj
    rwa [Fintype.card_coe, Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan] at hcard
  calc fail.card * (M + 1)
      ≤ catalan M * Fintype.card (Fin4Seq n) * (M + 1) := Nat.mul_le_mul_right (M + 1) hfail_le
    _ = ((M + 1) * catalan M) * Fintype.card (Fin4Seq n) := by ring
    _ = Nat.choose (2 * M) M * Fintype.card (Fin4Seq n) := by
        rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    _ ≤ Nat.choose (2 * M) M * (4 ^ n - 1) := Nat.mul_le_mul_left _ (card_fin4Seq_le n)

/-- **Grytczuk–Kozik–Micek Thue Choice Theorem** ([GrytczukKozikMicek2013], Theorem 1):
every path `P_n` has Thue choice number `π_ℓ(P_n) ≤ 4`, i.e., for any assignment of color lists
`L : Fin n → Finset α` of size at least `4`, there exists a square-free list coloring. -/
theorem exists_nonrepetitive_path_listColoring {n : ℕ} {α : Type*}
    (L : Fin n → Finset α) (hL : ∀ i, 4 ≤ (L i).card) :
    ∃ c : Fin n → α, (∀ i, c i ∈ L i) ∧ IsSquareFree (List.ofFn c) := by
  classical
  have hex : ∀ i : Fin n, ∃ f : Fin 4 → α, Function.Injective f ∧ ∀ j, f j ∈ L i := fun i =>
    exists_injective_fin4_mem (hL i)
  choose f hfinj hfmem using hex
  let M : ℕ := 4 ^ n
  set fail := (Finset.univ : Finset (Fin M → Fin 4)).filter fun u =>
    (gkmRun f (List.ofFn u)).1.length < n
  have hfail_lt : fail.card < (Finset.univ : Finset (Fin M → Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hbound := card_gkmRun_fail_le (M := M) f hfinj
    have hM_gt : 4 ^ n - 1 < M + 1 := by
      have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
      change 4 ^ n - 1 < 4 ^ n + 1
      omega
    have hlt_mul : fail.card * (M + 1) < 4 ^ M * (M + 1) :=
      lt_of_le_of_lt
        (le_trans hbound (Nat.mul_le_mul_right (4 ^ n - 1) (choose_two_mul_le_four_pow M)))
        (Nat.mul_lt_mul_of_pos_left hM_gt (pow_pos (by omega) M))
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hfail_lt
  have hge : ¬ (gkmRun f (List.ofFn u)).1.length < n := fun hlt =>
    hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
  have hinv := gkmRun_invariants f (List.ofFn u)
  have hlen : (gkmRun f (List.ofFn u)).1.length = n := by omega
  let c : Fin n → α := fun i => (gkmRun f (List.ofFn u)).1[i.val]'(by omega)
  refine ⟨c, fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hinv.2.2.1 i.val (by omega) i.isLt
    dsimp only [c]
    rw [hj]
    exact hfmem i j
  · have hof : List.ofFn c = (gkmRun f (List.ofFn u)).1 := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hlen]
      · intro i _ _
        rw [List.getElem_ofFn]
    rw [hof]
    exact hinv.2.1

/-- Thue `P_4` lower bound ([Thue1906]): no `2`-coloring of `Fin 4` is square-free. -/
theorem not_exists_nonrepetitive_bool_fin_four :
    ¬ ∃ c : Fin 4 → Bool, IsSquareFree (List.ofFn c) := by
  rintro ⟨c, hc⟩
  have h01 : c 0 ≠ c 1 := by
    have h := hc.getElem_ne_succ (i := 0) (by
      rw [List.length_ofFn]
      decide)
    rw [List.getElem_ofFn, List.getElem_ofFn] at h
    exact h
  have h12 : c 1 ≠ c 2 := by
    have h := hc.getElem_ne_succ (i := 1) (by
      rw [List.length_ofFn]
      decide)
    rw [List.getElem_ofFn, List.getElem_ofFn] at h
    exact h
  have h23 : c 2 ≠ c 3 := by
    have h := hc.getElem_ne_succ (i := 2) (by
      rw [List.length_ofFn]
      decide)
    rw [List.getElem_ofFn, List.getElem_ofFn] at h
    exact h
  have h02 : c 0 = c 2 := by cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> simp_all
  have h13 : c 1 = c 3 := by cases h1 : c 1 <;> cases h2 : c 2 <;> cases h3 : c 3 <;> simp_all
  obtain ⟨j, hj, hne⟩ :=
    (isSquareFree_iff_forall_slice.mp hc) 0 2 (by decide) (by rw [List.length_ofFn])
  rw [List.getElem_ofFn, List.getElem_ofFn] at hne
  match j, hj with
  | 0, _ => exact hne h02
  | 1, _ => exact hne h13
  | j + 2, hj => omega

end

/-! ### Part 2: Non-Repetitive Graph List Coloring via Rosenfeld's Counting Method (`2 Δ² + 2`) -/

private def nbWalks {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → Option V → Finset (List V)
  | 0, v, _ => {[v]}
  | L + 1, v, forb =>
    ((G.neighborFinset v).filter fun u => some u ≠ forb).biUnion fun u =>
      (nbWalks G L u (some v)).image (v :: ·)

private theorem nbWalks_card_some_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) :
    ∀ (L : ℕ) (v w : V), w ∈ G.neighborFinset v →
      (nbWalks G L v (some w)).card ≤ (Δ - 1) ^ L
  | 0, v, _, _ => by
    simp only [nbWalks, Finset.card_singleton, pow_zero, le_refl]
  | L + 1, v, w, hw => by
    simp only [nbWalks]
    have hfilt : ((G.neighborFinset v).filter fun u => some u ≠ some w) =
        (G.neighborFinset v).erase w := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Option.some.injEq, and_comm]
    rw [hfilt]
    calc (((G.neighborFinset v).erase w).biUnion fun u =>
            (nbWalks G L u (some v)).image (v :: ·)).card
        ≤ ∑ u ∈ (G.neighborFinset v).erase w,
            ((nbWalks G L u (some v)).image (v :: ·)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (G.neighborFinset v).erase w, (Δ - 1) ^ L := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu' : u ∈ G.neighborFinset v := Finset.mem_of_mem_erase hu
          have hv' : v ∈ G.neighborFinset u := by
            rw [G.mem_neighborFinset] at hu' ⊢
            exact hu'.symm
          exact le_trans Finset.card_image_le (nbWalks_card_some_le G hdeg L u v hv')
      _ = ((G.neighborFinset v).erase w).card * (Δ - 1) ^ L := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ - 1) * (Δ - 1) ^ L := by
          rw [Finset.card_erase_of_mem hw, G.card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hdeg v) 1)
      _ = (Δ - 1) ^ (L + 1) := by rw [pow_succ']

private theorem nbWalks_card_none_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (L : ℕ) (v : V) :
    (nbWalks G (L + 1) v none).card ≤ Δ * (Δ - 1) ^ L := by
  simp only [nbWalks]
  have hfilt : ((G.neighborFinset v).filter fun u => some u ≠ none) = G.neighborFinset v := by
    ext u
    simp only [Finset.mem_filter, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
  rw [hfilt]
  calc ((G.neighborFinset v).biUnion fun u => (nbWalks G L u (some v)).image (v :: ·)).card
      ≤ ∑ u ∈ G.neighborFinset v, ((nbWalks G L u (some v)).image (v :: ·)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset v, (Δ - 1) ^ L := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hv' : v ∈ G.neighborFinset u := by
          rw [G.mem_neighborFinset] at hu ⊢
          exact hu.symm
        exact le_trans Finset.card_image_le (nbWalks_card_some_le G hdeg L u v hv')
    _ = (G.neighborFinset v).card * (Δ - 1) ^ L := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Δ * (Δ - 1) ^ L := by
        rw [G.card_neighborFinset_eq_degree]
        exact Nat.mul_le_mul_right _ (hdeg v)

private theorem nbWalks_mem_snd_neighbor {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (v : V) (w : List V)
    (hw : w ∈ nbWalks G (L + 1) v none) :
    ∃ u ∈ G.neighborFinset v, w[1]? = some u := by
  simp only [nbWalks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hw
  obtain ⟨u, ⟨hu, _⟩, w', hw', rfl⟩ := hw
  refine ⟨u, hu, ?_⟩
  cases L with
  | zero =>
    simp only [nbWalks, Finset.mem_singleton] at hw'
    rw [hw']
    rfl
  | succ L' =>
    simp only [nbWalks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hw'
    obtain ⟨_, _, _, _, rfl⟩ := hw'
    rfl

private theorem mem_nbWalks {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (L : ℕ) (v : V) (forb : Option V) (w : List V),
      w.length = L + 1 →
      w[0]? = some v →
      (∀ (i : ℕ) (hi : i + 1 < w.length), G.Adj (w[i]'(by omega)) (w[i + 1]'hi)) →
      (∀ (i : ℕ) (hi : i + 2 < w.length), w[i]'(by omega) ≠ w[i + 2]'hi) →
      (w[1]? ≠ forb) →
      w ∈ nbWalks G L v forb
  | 0, v, _, w, hlen, h0, _, _, _ => by
    cases w with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        simp only [nbWalks, Finset.mem_singleton, h0]
      | cons _ _ =>
        simp only [List.length_cons] at hlen
        omega
  | L + 1, v, forb, w, hlen, h0, hadj, hnb, hforb => by
    cases w with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlen
        omega
      | cons y ys =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        simp only [nbWalks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        have hxy : G.Adj x y := hadj 0 (by simp only [List.length_cons]; omega)
        refine ⟨y, ⟨(G.mem_neighborFinset x y).mpr hxy, ?_⟩, y :: ys, ?_, rfl⟩
        · simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero] using hforb
        · apply mem_nbWalks G L y (some x) (y :: ys)
          · simp only [List.length_cons] at hlen ⊢
            omega
          · rfl
          · intro i hi
            exact hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          · intro i hi
            exact hnb (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          · cases ys with
            | nil =>
              simp only [List.getElem?_cons_succ, List.getElem?_nil, ne_eq, reduceCtorEq,
                not_false_eq_true]
            | cons z zs =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
              exact Ne.symm (hnb 0 (by simp only [List.length_cons]; omega))

private theorem mem_nbWalks_ofFn {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} {v : V} {forb : Option V}
    (f : Fin (L + 1) → V) (h0 : f ⟨0, Nat.succ_pos L⟩ = v)
    (hadj : ∀ i : Fin L, G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hinj : Function.Injective f) (hforb : (List.ofFn f)[1]? ≠ forb) :
    List.ofFn f ∈ nbWalks G L v forb := by
  apply mem_nbWalks G L v forb (List.ofFn f)
  · rw [List.length_ofFn]
  · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn, h0]
  · intro i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hadj ⟨i, by omega⟩
  · intro i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    intro heq
    have := congrArg Fin.val (hinj heq)
    dsimp only at this
    omega
  · exact hforb

private def pathAt {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k) (j₀ : Fin k) (v : V) :
    Finset (Fin (2 * k) → V) :=
  Finset.univ.filter fun p =>
    Function.Injective p ∧
    p ⟨j₀.val, by omega⟩ = v ∧
    ∀ t : Fin (2 * k - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)

private theorem card_pathAt_zero_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    {k : ℕ} (hk : 0 < k) {j₀ : Fin k} (hj0 : j₀.val = 0) (v : V) :
    (pathAt G k hk j₀ v).card ≤ Δ * (Δ - 1) ^ (2 * k - 2) := by
  have hcard : (pathAt G k hk j₀ v).card ≤ (nbWalks G (2 * k - 1) v none).card := by
    refine Finset.card_le_card_of_injOn List.ofFn (fun p hp => ?_) (fun _ _ _ _ h =>
      List.ofFn_injective h)
    rw [Finset.mem_coe, pathAt, Finset.mem_filter] at hp
    obtain ⟨hinj, hpv, hadj⟩ := hp.2
    rw [Finset.mem_coe]
    apply mem_nbWalks G (2 * k - 1) v none (List.ofFn p)
    · rw [List.length_ofFn]
      omega
    · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
      congr 1
      have hfin : (⟨0, by omega⟩ : Fin (2 * k)) = ⟨j₀.val, by omega⟩ := Fin.ext hj0.symm
      rw [hfin, hpv]
    · intro i hi
      rw [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact hadj ⟨i, by omega⟩
    · intro i hi
      rw [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      intro heq
      have := congrArg Fin.val (hinj heq)
      dsimp only at this
      omega
    · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)]
      exact Option.some_ne_none _
  rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega] at hcard
  exact le_trans hcard (nbWalks_card_none_le G hdeg (2 * k - 2) v)

private theorem pathAt_split_mem_pairs {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) {j₀ : Fin k}
    (hj0 : j₀.val ≠ 0) (v : V) {p : Fin (2 * k) → V} (hp : p ∈ pathAt G k hk j₀ v) :
    (⟨List.ofFn (fun i : Fin (j₀.val + 1) => p ⟨j₀.val - i.val, by omega⟩),
      List.ofFn (fun i : Fin (2 * k - 1 - j₀.val + 1) => p ⟨j₀.val + i.val, by omega⟩)⟩ :
      Σ _ : List V, List V) ∈
      (nbWalks G j₀.val v none).sigma fun wL => nbWalks G (2 * k - 1 - j₀.val) v (wL[1]?) := by
  rw [pathAt, Finset.mem_filter] at hp
  obtain ⟨hinj, hpv, hadj⟩ := hp.2
  rw [Finset.mem_sigma]
  refine ⟨?_, ?_⟩
  · apply mem_nbWalks_ofFn G _ hpv
    · intro i
      have hstep := hadj ⟨j₀.val - (i.val + 1), by omega⟩
      have h1 : (⟨j₀.val - (i.val + 1) + 1, by omega⟩ : Fin (2 * k)) =
          ⟨j₀.val - i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1] at hstep
      exact hstep.symm
    · intro i₁ i₂ heq
      have := congrArg Fin.val (hinj heq)
      dsimp only at this
      exact Fin.ext (by omega)
    · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)]
      exact Option.some_ne_none _
  · apply mem_nbWalks_ofFn G _ hpv
    · intro i
      exact hadj ⟨j₀.val + i.val, by omega⟩
    · intro i₁ i₂ heq
      have := congrArg Fin.val (hinj heq)
      dsimp only at this
      exact Fin.ext (by omega)
    · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
        List.getElem_ofFn, List.getElem_ofFn]
      intro heq
      have hfin := congrArg Fin.val (hinj (Option.some.inj heq))
      dsimp only at hfin
      omega

private theorem pathAt_split_inj {V : Type*} {k : ℕ} {j₀ : Fin k}
    {p₁ p₂ : Fin (2 * k) → V}
    (hL : List.ofFn (fun i : Fin (j₀.val + 1) => p₁ ⟨j₀.val - i.val, by omega⟩) =
      List.ofFn (fun i : Fin (j₀.val + 1) => p₂ ⟨j₀.val - i.val, by omega⟩))
    (hR : List.ofFn (fun i : Fin (2 * k - 1 - j₀.val + 1) => p₁ ⟨j₀.val + i.val, by omega⟩) =
      List.ofFn (fun i : Fin (2 * k - 1 - j₀.val + 1) => p₂ ⟨j₀.val + i.val, by omega⟩)) :
    p₁ = p₂ := by
  funext i
  by_cases hi : i.val ≤ j₀.val
  · have hget := congrArg (fun l : List V => l[j₀.val - i.val]?) hL
    simp only [List.getElem?_ofFn, show j₀.val - i.val < j₀.val + 1 by omega, ↓reduceDIte,
      Option.some.injEq] at hget
    have hfin : (⟨j₀.val - (j₀.val - i.val), by omega⟩ : Fin (2 * k)) = i :=
      Fin.ext (by dsimp only; omega)
    rwa [hfin] at hget
  · have hget := congrArg (fun l : List V => l[i.val - j₀.val]?) hR
    simp only [List.getElem?_ofFn, show i.val - j₀.val < 2 * k - 1 - j₀.val + 1 by omega,
      ↓reduceDIte, Option.some.injEq] at hget
    have hfin : (⟨j₀.val + (i.val - j₀.val), by omega⟩ : Fin (2 * k)) = i :=
      Fin.ext (by dsimp only; omega)
    rwa [hfin] at hget

private theorem card_pathAt_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    {k : ℕ} (hk : 0 < k) (j₀ : Fin k) (v : V) :
    (pathAt G k hk j₀ v).card ≤ Δ * (Δ - 1) ^ (2 * k - 2) := by
  by_cases hj0 : j₀.val = 0
  · exact card_pathAt_zero_le G hdeg hk hj0 v
  · set a := j₀.val
    set b := 2 * k - 1 - j₀.val
    let pairs : Finset (Σ _ : List V, List V) :=
      (nbWalks G a v none).sigma fun wL => nbWalks G b v (wL[1]?)
    have hle_pairs : (pathAt G k hk j₀ v).card ≤ pairs.card := by
      refine Finset.card_le_card_of_injOn
        (fun p => ⟨List.ofFn (fun i : Fin (a + 1) => p ⟨a - i.val, by omega⟩),
          List.ofFn (fun i : Fin (b + 1) => p ⟨a + i.val, by omega⟩)⟩)
        (fun p hp => pathAt_split_mem_pairs G hk hj0 v hp)
        (fun _ _ _ _ henc => pathAt_split_inj (congrArg Sigma.fst henc) (by
          simpa only [eq_rec_constant] using congrArg Sigma.snd henc))
    have ha' : a = (a - 1) + 1 := by omega
    have hpairs_le : pairs.card ≤ Δ * (Δ - 1) ^ (2 * k - 2) := by
      rw [Finset.card_sigma]
      calc ∑ wL ∈ nbWalks G a v none, (nbWalks G b v (wL[1]?)).card
          ≤ ∑ _wL ∈ nbWalks G a v none, (Δ - 1) ^ b := by
            refine Finset.sum_le_sum fun wL hwL => ?_
            rw [ha'] at hwL
            obtain ⟨u, hu, hu1⟩ := nbWalks_mem_snd_neighbor G (a - 1) v wL hwL
            rw [hu1]
            exact nbWalks_card_some_le G hdeg b v u hu
        _ = (nbWalks G a v none).card * (Δ - 1) ^ b := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Δ * (Δ - 1) ^ (a - 1)) * (Δ - 1) ^ b := by
            rw [ha']
            exact Nat.mul_le_mul_right _ (nbWalks_card_none_le G hdeg (a - 1) v)
        _ = Δ * (Δ - 1) ^ (2 * k - 2) := by
            rw [mul_assoc, ← pow_add, show a - 1 + b = 2 * k - 2 by omega]
    exact le_trans hle_pairs hpairs_le

private theorem sum_succ_mul_half_pow_eq (N : ℕ) :
    (∑ m ∈ Finset.range N, ((m : ℚ) + 1) * (1 / 2 : ℚ) ^ m) +
      (2 * (N : ℚ) + 4) * (1 / 2 : ℚ) ^ N = 4 := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_add, pow_zero,
      mul_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ, Nat.cast_succ]
    linarith

private theorem sum_succ_mul_half_pow_le (N : ℕ) :
    (∑ m ∈ Finset.range N, ((m : ℚ) + 1) * (1 / 2 : ℚ) ^ m) ≤ 4 := by
  have heq := sum_succ_mul_half_pow_eq N
  have hnonneg : (0 : ℚ) ≤ (2 * (N : ℚ) + 4) * (1 / 2 : ℚ) ^ N := by positivity
  linarith

private abbrev IsNonrepOn {V α : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (c : V → α) : Prop :=
  ∀ k : Fin (Fintype.card V + 1), 0 < k.val →
    ∀ p : Fin (2 * k.val) → V, (∀ a b, p a = p b → a = b) →
      (∀ i, p i ∈ S) →
      (∀ t : Fin (2 * k.val - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) →
      ∃ j : Fin k.val, c (p ⟨j.val, by omega⟩) ≠ c (p ⟨k.val + j.val, by omega⟩)

private def validColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) : Finset (V → α) :=
  (Fintype.piFinset fun v => if v ∈ S then L v else {d v}).filter (IsNonrepOn G S)

private theorem mem_validColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (c : V → α) :
    c ∈ validColorings G L d S ↔
      (∀ v ∈ S, c v ∈ L v) ∧ (∀ v ∉ S, c v = d v) ∧ IsNonrepOn G S c := by
  simp only [validColorings, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hpi, hnr⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_, hnr⟩
    · simpa only [hv, ↓reduceIte] using hpi v
    · simpa only [hv, ↓reduceIte, Finset.mem_singleton] using hpi v
  · rintro ⟨hmem, hout, hnr⟩
    refine ⟨fun v => ?_, hnr⟩
    by_cases hv : v ∈ S
    · simpa only [hv, ↓reduceIte] using hmem v hv
    · simpa only [hv, ↓reduceIte, Finset.mem_singleton] using hout v hv

private theorem card_validColorings_empty {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α) :
    (validColorings G L d ∅).card = 1 := by
  have heq : validColorings G L d ∅ = {d} := by
    ext c
    rw [mem_validColorings, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hout, _⟩
      funext v
      exact hout v (Finset.notMem_empty v)
    · rintro rfl
      refine ⟨fun _ hv => False.elim (Finset.notMem_empty _ hv), fun _ _ => rfl, ?_⟩
      intro k hk p _ hp _
      exact False.elim (Finset.notMem_empty _ (hp ⟨0, by omega⟩))
  rw [heq, Finset.card_singleton]

private theorem exists_properListColoring_deg_le_one {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : Δ ≤ 1)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α) (hL : ∀ v, 2 ≤ (L v).card) :
    ∀ S : Finset V, ∃ c : V → α, (∀ v ∈ S, c v ∈ L v) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hex : ∀ v : V, ∃ a : α, a ∈ L v := fun v =>
      Finset.card_pos.mp (by have := hL v; omega)
    choose d _ using hex
    exact ⟨d, fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert w S hw ih =>
    obtain ⟨c, hmem, hprop⟩ := ih
    let used : Finset α := (G.neighborFinset w ∩ S).image c
    have hused_lt : used.card < (L w).card := by
      have h1 : used.card ≤ 1 := calc
        used.card ≤ (G.neighborFinset w ∩ S).card := Finset.card_image_le
        _ ≤ (G.neighborFinset w).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree w := G.card_neighborFinset_eq_degree w
        _ ≤ 1 := le_trans (hdeg w) hΔ
      have := hL w
      omega
    obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    refine ⟨Function.update c w a, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hvS
      · simpa only [Function.update_self] using haL
      · rw [Function.update_of_ne (show v ≠ w from fun h => hw (h ▸ hvS))]
        exact hmem v hvS
    · rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact False.elim (G.irrefl hadj)
      · rw [Function.update_self, Function.update_of_ne (G.ne_of_adj hadj).symm]
        exact fun heq => haNot (Finset.mem_image.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hvS⟩, heq.symm⟩)
      · rw [Function.update_self, Function.update_of_ne (G.ne_of_adj hadj)]
        exact fun heq => haNot (Finset.mem_image.mpr
          ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj.symm, huS⟩, heq⟩)
      · rw [Function.update_of_ne (show u ≠ w from fun h => hw (h ▸ huS)),
          Function.update_of_ne (show v ≠ w from fun h => hw (h ▸ hvS))]
        exact hprop u huS v hvS hadj

private theorem exists_nonrep_deg_le_one {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : Δ ≤ 1)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α) (hL : ∀ v, 2 * Δ ^ 2 + 2 ≤ (L v).card) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  classical
  obtain ⟨c, hmem, hprop⟩ :=
    exists_properListColoring_deg_le_one G hΔ hdeg L (fun v => by have := hL v; omega) Finset.univ
  refine ⟨c, fun v => hmem v (Finset.mem_univ v), fun k hk p hinj hadj => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨⟨0, by omega⟩, hprop _ (Finset.mem_univ _) _ (Finset.mem_univ _) (hadj ⟨0, by omega⟩)⟩
  · exfalso
    have h01 : G.Adj (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) := hadj ⟨0, by omega⟩
    have h12 : G.Adj (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) := hadj ⟨1, by omega⟩
    have hsub : ({p ⟨0, by omega⟩, p ⟨2, by omega⟩} : Finset V) ⊆
        G.neighborFinset (p ⟨1, by omega⟩) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact (G.mem_neighborFinset _ _).mpr h01.symm
      · rw [Finset.mem_singleton.mp hx2]
        exact (G.mem_neighborFinset _ _).mpr h12
    have hne : p ⟨0, by omega⟩ ≠ p ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (hinj h)
      dsimp only at this
      omega
    have hcard : 2 ≤ G.degree (p ⟨1, by omega⟩) := calc
      2 = ({p ⟨0, by omega⟩, p ⟨2, by omega⟩} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (G.neighborFinset (p ⟨1, by omega⟩)).card := Finset.card_le_card hsub
      _ = G.degree (p ⟨1, by omega⟩) := G.card_neighborFinset_eq_degree _
    have := hdeg (p ⟨1, by omega⟩)
    omega

private theorem rosenfeld_subset_step {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α) (β : ℕ)
    {S₀ : Finset V}
    (hIH : ∀ S' : Finset V, S'.card ≤ S₀.card → ∀ w ∈ S',
      β * (validColorings G L d (S'.erase w)).card ≤ (validColorings G L d S').card) :
    ∀ T : Finset V, ∀ S' : Finset V, S' ⊆ S₀ → T ⊆ S' →
      β ^ T.card * (validColorings G L d (S' \ T)).card ≤ (validColorings G L d S').card := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro S' _ _
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty, le_refl]
  | @insert w T hw ih =>
    intro S' hS' hT
    have hwS' : w ∈ S' := hT (Finset.mem_insert_self w T)
    have hT' : T ⊆ S'.erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hw (h ▸ hx), hT (Finset.mem_insert_of_mem hx)⟩
    have hrec := ih (S'.erase w) (Finset.Subset.trans (Finset.erase_subset w S') hS') hT'
    have hsdiff : S' \ insert w T = (S'.erase w) \ T := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    rw [Finset.card_insert_of_notMem hw, hsdiff, pow_succ']
    calc β * β ^ T.card * (validColorings G L d (S'.erase w \ T)).card
        = β * (β ^ T.card * (validColorings G L d (S'.erase w \ T)).card) := by ring
      _ ≤ β * (validColorings G L d (S'.erase w)).card := Nat.mul_le_mul_left β hrec
      _ ≤ (validColorings G L d S').card := hIH S' (Finset.card_le_card hS') w hwS'

private def extColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) : Finset (V → α) :=
  (validColorings G L d (S.erase v) ×ˢ L v).image fun p => Function.update p.1 v p.2

private theorem card_extColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) :
    (extColorings G L d S v).card = (validColorings G L d (S.erase v)).card * (L v).card := by
  rw [extColorings, Finset.card_image_of_injOn, Finset.card_product]
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
  have h1out : p₁.1 v = d v :=
    ((mem_validColorings G L d (S.erase v) p₁.1).mp hp₁.1).2.1 v (Finset.notMem_erase v S)
  have h2out : p₂.1 v = d v :=
    ((mem_validColorings G L d (S.erase v) p₂.1).mp hp₂.1).2.1 v (Finset.notMem_erase v S)
  have ha : p₁.2 = p₂.2 := by simpa only [Function.update_self] using congrFun heq v
  have hc : p₁.1 = p₂.1 := by
    funext x
    by_cases hx : x = v
    · subst hx
      rw [h1out, h2out]
    · simpa only [Function.update_of_ne hx] using congrFun heq x
  exact Prod.ext hc ha

private def badForPath {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) (k : ℕ) (p : Fin (2 * k) → V) : Finset (V → α) :=
  (extColorings G L d S v).filter fun c =>
    ∀ j : Fin k, c (p ⟨j.val, by omega⟩) = c (p ⟨k + j.val, by omega⟩)

private theorem erase_mem_validColorings_of_ext {V α : Type*} [DecidableEq V] [DecidableEq α]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S T' : Finset V) (v : V) {c : V → α} (hc : c ∈ extColorings G L d S v) :
    (fun x => if x ∈ T' ∨ x = v then d x else c x) ∈ validColorings G L d ((S.erase v) \ T') := by
  rw [extColorings, Finset.mem_image] at hc
  obtain ⟨⟨c₀, a⟩, hc₀a, rfl⟩ := hc
  rw [Finset.mem_product] at hc₀a
  have hc₀_val := (mem_validColorings G L d (S.erase v) c₀).mp hc₀a.1
  rw [mem_validColorings]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_erase] at hx
    have hnot : ¬ (x ∈ T' ∨ x = v) := by tauto
    simp only [hnot, ↓reduceIte, Function.update_of_ne hx.1.1]
    exact hc₀_val.1 x (Finset.mem_erase.mpr hx.1)
  · intro x hx
    by_cases hcond : x ∈ T' ∨ x = v
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
      have hxv : x ≠ v := fun h => hcond (Or.inr h)
      have hxnot : x ∉ S.erase v :=
        fun h => hx (Finset.mem_sdiff.mpr ⟨h, fun ht => hcond (Or.inl ht)⟩)
      rw [Function.update_of_ne hxv]
      exact hc₀_val.2.1 x hxnot
  · intro k' hk' q hqinj hqS hqadj
    obtain ⟨j, hj⟩ := hc₀_val.2.2 k' hk' q hqinj (fun i => (Finset.mem_sdiff.mp (hqS i)).1) hqadj
    refine ⟨j, ?_⟩
    have h1 := Finset.mem_sdiff.mp (hqS ⟨j.val, by omega⟩)
    have h2 := Finset.mem_sdiff.mp (hqS ⟨k'.val + j.val, by omega⟩)
    have h1v : q ⟨j.val, by omega⟩ ≠ v := (Finset.mem_erase.mp h1.1).1
    have h2v : q ⟨k'.val + j.val, by omega⟩ ≠ v := (Finset.mem_erase.mp h2.1).1
    have h1n : ¬ (q ⟨j.val, by omega⟩ ∈ T' ∨ q ⟨j.val, by omega⟩ = v) := not_or.mpr ⟨h1.2, h1v⟩
    have h2n : ¬ (q ⟨k'.val + j.val, by omega⟩ ∈ T' ∨ q ⟨k'.val + j.val, by omega⟩ = v) :=
      not_or.mpr ⟨h2.2, h2v⟩
    simp only [h1n, h2n, ↓reduceIte, Function.update_of_ne h1v, Function.update_of_ne h2v]
    exact hj

private theorem badForPath_erase_injOn {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) {k : ℕ} (hk : 0 < k) (j₀ : Fin k) {p : Fin (2 * k) → V}
    (hinj : Function.Injective p) (hpv : p ⟨j₀.val, by omega⟩ = v) :
    let T' : Finset V := (Finset.univ.erase j₀).image fun j : Fin k => p ⟨k + j.val, by omega⟩
    Set.InjOn (fun (c : V → α) x => if x ∈ T' ∨ x = v then d x else c x)
      (badForPath G L d S v k p : Set (V → α)) := by
  intro T' c₁ hc₁ c₂ hc₂ heq
  rw [Finset.mem_coe, badForPath, Finset.mem_filter] at hc₁ hc₂
  have hagree : ∀ x, x ∉ T' → x ≠ v → c₁ x = c₂ x := fun x hxT hxv => by
    have hn : ¬ (x ∈ T' ∨ x = v) := not_or.mpr ⟨hxT, hxv⟩
    simpa only [hn, ↓reduceIte] using congrFun heq x
  have hpkj0_notT : p ⟨k + j₀.val, by omega⟩ ∉ T' := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, hpeq⟩
    have hjeq : j = j₀ := Fin.ext (by
      have := congrArg Fin.val (hinj hpeq)
      dsimp only at this
      omega)
    exact (Finset.mem_erase.mp hj).1 hjeq
  have hpkj0_nev : p ⟨k + j₀.val, by omega⟩ ≠ v := by
    rw [← hpv]
    intro h
    have := congrArg Fin.val (hinj h)
    dsimp only at this
    omega
  funext x
  by_cases hxv : x = v
  · subst hxv
    rw [← hpv, hc₁.2 j₀, hc₂.2 j₀]
    exact hagree _ hpkj0_notT hpkj0_nev
  · by_cases hxT : x ∈ T'
    · rw [Finset.mem_image] at hxT
      obtain ⟨j, hj, rfl⟩ := hxT
      have hpj_notT : p ⟨j.val, by omega⟩ ∉ T' := by
        rw [Finset.mem_image]
        rintro ⟨j', _, hpeq⟩
        have := congrArg Fin.val (hinj hpeq)
        dsimp only at this
        omega
      have hpj_nev : p ⟨j.val, by omega⟩ ≠ v := by
        rw [← hpv]
        intro h
        have hjeq : j = j₀ := Fin.ext (by
          have := congrArg Fin.val (hinj h)
          dsimp only at this
          omega)
        exact (Finset.mem_erase.mp hj).1 hjeq
      rw [← hc₁.2 j, ← hc₂.2 j]
      exact hagree _ hpj_notT hpj_nev
    · exact hagree x hxT hxv

private theorem card_badForPath_le {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α) (β : ℕ)
    (S : Finset V) (v : V)
    (hsub_bound : ∀ T : Finset V, T ⊆ S.erase v →
      β ^ T.card * (validColorings G L d ((S.erase v) \ T)).card ≤
        (validColorings G L d (S.erase v)).card)
    {k : ℕ} (hk : 0 < k) (j₀ : Fin k) {p : Fin (2 * k) → V}
    (hp : p ∈ pathAt G k hk j₀ v) (hpS : ∀ i, p i ∈ S) :
    β ^ (k - 1) * (badForPath G L d S v k p).card ≤ (validColorings G L d (S.erase v)).card := by
  rw [pathAt, Finset.mem_filter] at hp
  obtain ⟨hinj, hpv, _⟩ := hp.2
  let T' : Finset V := (Finset.univ.erase j₀).image fun j : Fin k => p ⟨k + j.val, by omega⟩
  have hT'_sub : T' ⊆ S.erase v := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_erase.mpr ⟨fun heq => ?_, hpS _⟩
    rw [← hpv] at heq
    have := congrArg Fin.val (hinj heq)
    dsimp only at this
    omega
  have hT'_card : T'.card = k - 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    · intro j₁ j₂ h
      have := congrArg Fin.val (hinj h)
      dsimp only at this
      exact Fin.ext (by omega)
  have hbad_le : (badForPath G L d S v k p).card ≤
      (validColorings G L d ((S.erase v) \ T')).card :=
    Finset.card_le_card_of_injOn _
      (fun _ hc => erase_mem_validColorings_of_ext G L d S T' v (Finset.mem_filter.mp hc).1)
      (badForPath_erase_injOn G L d S v hk j₀ hinj hpv)
  calc β ^ (k - 1) * (badForPath G L d S v k p).card
      ≤ β ^ T'.card * (validColorings G L d ((S.erase v) \ T')).card := by
        rw [hT'_card]
        exact Nat.mul_le_mul_left _ hbad_le
    _ ≤ (validColorings G L d (S.erase v)).card := hsub_bound T' hT'_sub

private theorem exists_firstHalf_square_through {V α : Type*} (G : SimpleGraph V) (S : Finset V)
    (c : V → α) (v : V) {k : ℕ} {p : Fin (2 * k) → V}
    (hpinj : Function.Injective p) (hpS : ∀ i, p i ∈ S)
    (hpadj : ∀ t : Fin (2 * k - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩))
    (hpsq : ∀ j : Fin k, c (p ⟨j.val, by omega⟩) = c (p ⟨k + j.val, by omega⟩))
    {i₀ : Fin (2 * k)} (hi₀ : p i₀ = v) :
    ∃ (j₀ : Fin k) (q : Fin (2 * k) → V),
      Function.Injective q ∧ q ⟨j₀.val, by omega⟩ = v ∧ (∀ i, q i ∈ S) ∧
      (∀ t : Fin (2 * k - 1), G.Adj (q ⟨t.val, by omega⟩) (q ⟨t.val + 1, by omega⟩)) ∧
      (∀ j : Fin k, c (q ⟨j.val, by omega⟩) = c (q ⟨k + j.val, by omega⟩)) := by
  by_cases hlt : i₀.val < k
  · exact ⟨⟨i₀.val, hlt⟩, p, hpinj, hi₀, hpS, hpadj, hpsq⟩
  · let q : Fin (2 * k) → V := fun i => p ⟨2 * k - 1 - i.val, by omega⟩
    refine ⟨⟨2 * k - 1 - i₀.val, by omega⟩, q, ?_, ?_, fun i => hpS _, ?_, ?_⟩
    · intro a₁ a₂ h
      have := congrArg Fin.val (hpinj h)
      dsimp only at this
      exact Fin.ext (by omega)
    · dsimp only [q]
      have hfin : (⟨2 * k - 1 - (2 * k - 1 - i₀.val), by omega⟩ : Fin (2 * k)) = i₀ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin, hi₀]
    · intro t
      dsimp only [q]
      have hstep := hpadj ⟨2 * k - 2 - t.val, by omega⟩
      have h1 : (⟨2 * k - 2 - t.val + 1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 1 - t.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 * k - 2 - t.val, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 1 - (t.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, h2] at hstep
      exact hstep.symm
    · intro j
      dsimp only [q]
      have hsq := hpsq ⟨k - 1 - j.val, by omega⟩
      have h1 : (⟨k + (k - 1 - j.val), by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 1 - j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨k - 1 - j.val, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 1 - (k + j.val), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, h2] at hsq
      exact hsq.symm

private theorem badExtColorings_subset_biUnion {V α : Type*} [DecidableEq V] [DecidableEq α]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    extColorings G L d S v \ validColorings G L d S ⊆
      (Finset.range (Fintype.card V)).biUnion fun r =>
        (Finset.univ : Finset (Fin (r + 1))).biUnion fun j₀ =>
          ((pathAt G (r + 1) (Nat.succ_pos r) j₀ v).filter fun p => ∀ i, p i ∈ S).biUnion
            fun p => badForPath G L d S v (r + 1) p := by
  intro c hc
  obtain ⟨hcext, hcnot⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨⟨c₀, a⟩, hc₀a, rfl⟩ := Finset.mem_image.mp hcext
  rw [Finset.mem_product] at hc₀a
  have hc₀_val := (mem_validColorings G L d (S.erase v) c₀).mp hc₀a.1
  have hnot_nr : ¬ IsNonrepOn G S (Function.update c₀ v a) := fun hnr =>
    hcnot <| (mem_validColorings G L d S _).mpr ⟨fun x hx => by
      by_cases hxv : x = v
      · subst hxv
        simpa only [Function.update_self] using hc₀a.2
      · rw [Function.update_of_ne hxv]
        exact hc₀_val.1 x (Finset.mem_erase.mpr ⟨hxv, hx⟩),
      fun x hx => by
        rw [Function.update_of_ne (show x ≠ v from fun h => hx (h ▸ hv))]
        exact hc₀_val.2.1 x (fun h => hx (Finset.mem_of_mem_erase h)), hnr⟩
  unfold IsNonrepOn at hnot_nr
  simp only [not_forall, not_exists, not_ne_iff] at hnot_nr
  obtain ⟨k, hkpos, p, hpinj, hpS, hpadj, hpsq⟩ := hnot_nr
  have h2k_le : 2 * k.val ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective p hpinj
  have hv_on : ∃ i : Fin (2 * k.val), p i = v := by
    by_contra hnone
    have hpS0 : ∀ i, p i ∈ S.erase v := fun i =>
      Finset.mem_erase.mpr ⟨fun h => hnone ⟨i, h⟩, hpS i⟩
    obtain ⟨j, hj⟩ := hc₀_val.2.2 k hkpos p hpinj hpS0 hpadj
    have heq := hpsq j
    rw [Function.update_of_ne (Finset.mem_erase.mp (hpS0 _)).1,
      Function.update_of_ne (Finset.mem_erase.mp (hpS0 _)).1] at heq
    exact hj heq
  obtain ⟨i₀, hi₀⟩ := hv_on
  obtain ⟨j₀, q, hqinj, hqv, hqS, hqadj, hqsq⟩ :=
    exists_firstHalf_square_through G S (Function.update c₀ v a) v hpinj hpS hpadj hpsq hi₀
  refine Finset.mem_biUnion.mpr ⟨k.val - 1, Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨⟨j₀.val, by omega⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨fun i => q ⟨i.val, by omega⟩, ?_, ?_⟩⟩⟩
  · rw [Finset.mem_filter, pathAt, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _,
      fun _ _ h => Fin.ext (congrArg (fun x : Fin (2 * k.val) => x.val) (hqinj h)), hqv,
      fun t => hqadj ⟨t.val, by omega⟩⟩, fun i => hqS _⟩
  · refine Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(c₀, a), Finset.mem_product.mpr hc₀a, rfl⟩, fun j => ?_⟩
    have hfin : (⟨k.val - 1 + 1 + j.val, by omega⟩ : Fin (2 * k.val)) =
        ⟨k.val + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    simpa only [hfin] using hqsq ⟨j.val, by omega⟩

private theorem card_badExtColorings_rat_le {V α : Type*} [DecidableEq V] [DecidableEq α]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α) (d : V → α) (S : Finset V) {v : V}
    (hv : v ∈ S)
    (hbadForPath_le : ∀ (k : ℕ) (hk : 0 < k) (j₀ : Fin k) (p : Fin (2 * k) → V),
      p ∈ pathAt G k hk j₀ v → (∀ i, p i ∈ S) →
      (2 * (Δ - 1) ^ 2) ^ (k - 1) * (badForPath G L d S v k p).card ≤
        (validColorings G L d (S.erase v)).card) :
    ((extColorings G L d S v \ validColorings G L d S).card : ℚ) ≤
      4 * (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) := by
  set β : ℕ := 2 * (Δ - 1) ^ 2
  have hsub : ((Δ - 1 : ℕ) : ℚ) = (Δ : ℚ) - 1 := Nat.cast_sub (by omega)
  have hβ_rat : (β : ℚ) = 2 * ((Δ : ℚ) - 1) ^ 2 := by
    simp only [β, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hsub]
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by omega : 0 < Δ - 1) 2)
  have hcast : ((extColorings G L d S v \ validColorings G L d S).card : ℚ) ≤
      ∑ r ∈ Finset.range (Fintype.card V), ∑ j₀ : Fin (r + 1),
        ∑ p ∈ (pathAt G (r + 1) (Nat.succ_pos r) j₀ v).filter (fun p => ∀ i, p i ∈ S),
          ((badForPath G L d S v (r + 1) p).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card (badExtColorings_subset_biUnion G L d S hv)).trans <|
      Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun r _ =>
        Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun j₀ _ => Finset.card_biUnion_le
  have hinner : ∀ (r : ℕ) (j₀ : Fin (r + 1)),
      (∑ p ∈ (pathAt G (r + 1) (Nat.succ_pos r) j₀ v).filter (fun p => ∀ i, p i ∈ S),
        ((badForPath G L d S v (r + 1) p).card : ℚ)) ≤
      ((Δ : ℚ) * ((Δ : ℚ) - 1) ^ (2 * r)) *
        (((validColorings G L d (S.erase v)).card : ℚ) / (β : ℚ) ^ r) := fun r j₀ => by
    have hterm : ∀ p ∈ (pathAt G (r + 1) (Nat.succ_pos r) j₀ v).filter (fun p => ∀ i, p i ∈ S),
        ((badForPath G L d S v (r + 1) p).card : ℚ) ≤
          ((validColorings G L d (S.erase v)).card : ℚ) / (β : ℚ) ^ r := fun p hp => by
      rw [Finset.mem_filter] at hp
      have hnat := hbadForPath_le (r + 1) (Nat.succ_pos r) j₀ p hp.1 hp.2
      rw [Nat.add_sub_cancel] at hnat
      exact (le_div_iff₀ (pow_pos hβ_pos r)).mpr (by rw [mul_comm]; exact_mod_cast hnat)
    have hcard_q : (((pathAt G (r + 1) (Nat.succ_pos r) j₀ v).filter
        (fun p => ∀ i, p i ∈ S)).card : ℚ) ≤ (Δ : ℚ) * ((Δ : ℚ) - 1) ^ (2 * r) := by
      rw [← hsub]
      exact_mod_cast (Finset.card_filter_le _ _).trans <| by
        simpa only [show 2 * (r + 1) - 2 = 2 * r by omega] using
          card_pathAt_le G hdeg (Nat.succ_pos r) j₀ v
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_q (by positivity)
  have hΔ1 : (Δ : ℚ) - 1 ≠ 0 := by
    rw [← hsub]
    exact_mod_cast (show Δ - 1 ≠ 0 by omega)
  calc ((extColorings G L d S v \ validColorings G L d S).card : ℚ)
      ≤ ∑ r ∈ Finset.range (Fintype.card V), ∑ _j₀ : Fin (r + 1),
          ((Δ : ℚ) * ((Δ : ℚ) - 1) ^ (2 * r)) *
            (((validColorings G L d (S.erase v)).card : ℚ) / (β : ℚ) ^ r) :=
        hcast.trans (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j₀ _ => hinner r j₀)
    _ = (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) *
          ∑ r ∈ Finset.range (Fintype.card V), ((r : ℚ) + 1) * (1 / 2 : ℚ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hβ_rat, mul_pow,
          pow_mul, one_div, inv_pow]
        push_cast
        have hpow_ne : (((Δ : ℚ) - 1) ^ 2) ^ r ≠ 0 := pow_ne_zero r (pow_ne_zero 2 hΔ1)
        have h2_ne : (2 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
        field_simp [hpow_ne, h2_ne]
    _ ≤ (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) * 4 :=
        mul_le_mul_of_nonneg_left (sum_succ_mul_half_pow_le _) (by positivity)
    _ = 4 * (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) := by ring

private theorem rosenfeld_induction {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α)
    (hL : ∀ v, 2 * Δ ^ 2 + 2 ≤ (L v).card) (d : V → α) :
    ∀ (m : ℕ) (S : Finset V), S.card = m → ∀ v ∈ S,
      (2 * (Δ - 1) ^ 2) * (validColorings G L d (S.erase v)).card ≤
        (validColorings G L d S).card := by
  set β : ℕ := 2 * (Δ - 1) ^ 2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hScard v hv
    have hS0_card : (S.erase v).card < m := by
      rw [Finset.card_erase_of_mem hv, hScard]
      have : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    have hIH_S0 : ∀ S' : Finset V, S'.card ≤ (S.erase v).card → ∀ w ∈ S',
        β * (validColorings G L d (S'.erase w)).card ≤ (validColorings G L d S').card :=
      fun S' hle w hw => ih S'.card (lt_of_le_of_lt hle hS0_card) S' rfl w hw
    have hsub_bound : ∀ T : Finset V, T ⊆ S.erase v →
        β ^ T.card * (validColorings G L d ((S.erase v) \ T)).card ≤
          (validColorings G L d (S.erase v)).card := fun T hT =>
      rosenfeld_subset_step G L d β hIH_S0 T (S.erase v) Finset.Subset.rfl hT
    have hbad_rat := card_badExtColorings_rat_le G hΔ hdeg L d S hv fun k hk j₀ p hp hpS =>
      card_badForPath_le G L d β S v hsub_bound hk j₀ hp hpS
    have hlow_nat : (2 * Δ ^ 2 + 2) * (validColorings G L d (S.erase v)).card ≤
        (validColorings G L d S).card +
          (extColorings G L d S v \ validColorings G L d S).card := by
      have hext_low : (2 * Δ ^ 2 + 2) * (validColorings G L d (S.erase v)).card ≤
          (extColorings G L d S v).card := by
        rw [card_extColorings, mul_comm (2 * Δ ^ 2 + 2)]
        exact Nat.mul_le_mul_left _ (hL v)
      have hext_le := Finset.card_le_card_sdiff_add_card
        (s := extColorings G L d S v) (t := validColorings G L d S)
      omega
    have hlow_q : (2 * (Δ : ℚ) ^ 2 + 2) * ((validColorings G L d (S.erase v)).card : ℚ) ≤
        ((validColorings G L d S).card : ℚ) +
          ((extColorings G L d S v \ validColorings G L d S).card : ℚ) := by
      exact_mod_cast hlow_nat
    have hβ_rat : (β : ℚ) = 2 * ((Δ : ℚ) - 1) ^ 2 := by
      simp only [β, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Δ),
        Nat.cast_one]
    have hgoal_q : (β : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) ≤
        ((validColorings G L d S).card : ℚ) := by
      rw [hβ_rat]
      linarith
    exact_mod_cast hgoal_q

public section

/-- **Non-Repetitive Graph List Coloring Theorem** (`π_ℓ(G) ≤ 2 * Δ ^ 2 + 2`), proved via
Rosenfeld's inductive counting method ([Rosenfeld2020]; cf. [AlonGrytczukHaluszczakRiordan2002],
[DujmovicJoretKozikWood2016]): lists of size `2 * Δ ^ 2 + 2` suffice on every finite simple graph
of maximum degree `≤ Δ`. -/
theorem exists_nonrepetitive_graph_listColoring {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α)
    (hL : ∀ v, 2 * Δ ^ 2 + 2 ≤ (L v).card) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq α := Classical.decEq α
  by_cases hΔ : Δ ≤ 1
  · exact exists_nonrep_deg_le_one G hΔ hdeg L hL
  · have hΔ2 : 2 ≤ Δ := by omega
    have hex : ∀ v : V, ∃ a : α, a ∈ L v := fun v =>
      Finset.card_pos.mp (by have := hL v; omega)
    choose d _ using hex
    have hpos : ∀ S : Finset V, 0 < (validColorings G L d S).card := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [card_validColorings_empty]
        exact Nat.one_pos
      | @insert v S hv ih =>
        have hstep := rosenfeld_induction G hΔ2 hdeg L hL d (insert v S).card (insert v S) rfl v
          (Finset.mem_insert_self v S)
        rw [Finset.erase_insert hv] at hstep
        have hβ_pos : 0 < 2 * (Δ - 1) ^ 2 := by
          have : 1 ≤ (Δ - 1) ^ 2 := one_le_pow₀ (by omega)
          omega
        exact lt_of_lt_of_le (Nat.mul_pos hβ_pos ih) hstep
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (hpos Finset.univ)
    rw [mem_validColorings] at hc
    refine ⟨c, fun v => hc.1 v (Finset.mem_univ v), ?_⟩
    intro k hk p hinj hadj
    have h2k_le : 2 * k ≤ Fintype.card V := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective p hinj
    exact hc.2.2 ⟨k, by omega⟩ hk p hinj (fun _ => Finset.mem_univ _) hadj

end

end Cslib.Combinatorics.SimpleGraph
