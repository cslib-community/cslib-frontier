/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.InitialTree
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotAccounting
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotGridStep
import Mathlib.Tactic.Linarith

/-!
# Linear bounds for pattern-avoiding weakly visible grids and Greedy BST

This module connects list-level permutation pattern avoidance (`ContainsListPattern` /
`AvoidsListPattern`) to `PermutationPattern.ContainsPermutation` on `initialGrid X`, closes the
multiscale profile recurrence via `exists_card_le_mul_length_of_rightward_grid_step`, and
establishes:

1. `weaklyVisible_linear_of_additive` and `weaklyVisible_linear`: linear bounds `G.card ≤ C * n`
   for weakly visible grids on pattern-avoiding access sequences.
2. `exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation` and
   `exists_greedy_linear_cost_of_avoidsPermutation`: uniform `O_s(n)` bounds for ordinary
   Geometric Greedy on pattern-avoiding sequences of length `n` (allowing repeated keys), from
   either `emptyHeights n` or `initialHeights t` for any `t : BinaryTree (Fin n)`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.ContainsListPattern`,
  `Cslib.DataStructure.SplayTree.Geometry.AvoidsListPattern`: list-indexed permutation pattern
  containment and avoidance.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.containsPermutation_initialGrid_iff`,
  `Cslib.DataStructure.SplayTree.Geometry.avoidsPermutation_initialGrid_iff`: equivalence between
  grid and list pattern avoidance.
* `exists_card_le_mul_length_of_mul_profile_budget_of_length_eq`:
  weakly visible linear bound under a multiplicative width-one profile budget.
* `Cslib.DataStructure.SplayTree.Geometry.weaklyVisible_linear_of_additive`,
  `Cslib.DataStructure.SplayTree.Geometry.weaklyVisible_linear`: weakly visible grid linear bounds.
* `exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation`,
  `Cslib.DataStructure.SplayTree.Geometry.exists_greedy_linear_cost_of_avoidsPermutation`:
  ordinary Geometric Greedy linear bounds.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### List-level pattern containment and avoidance -/

/-- Pattern `π` occurs in list `X` at strictly increasing indices `time` whose entries form an
order-isomorphic realization of `π`. -/
@[expose] def ContainsListPattern {α : Type*} [Preorder α] {s : ℕ} (π : Equiv.Perm (Fin s))
    (X : List α) : Prop :=
  ∃ (time : Fin s → ℕ) (key : Fin s → α),
    StrictMono time ∧ StrictMono key ∧ ∀ i, X[time i]? = some (key (π i))

/-- List `X` avoids permutation pattern `π`. -/
@[expose] def AvoidsListPattern {α : Type*} [Preorder α] {s : ℕ} (π : Equiv.Perm (Fin s))
    (X : List α) : Prop :=
  ¬ ContainsListPattern π X

/-- Grid pattern containment on `initialGrid X` coincides with list pattern containment on `X`. -/
theorem containsPermutation_initialGrid_iff {s n : ℕ} (π : Equiv.Perm (Fin s))
    (X : List (Fin n)) :
    ContainsPermutation π (initialGrid X) ↔ ContainsListPattern π X := by
  constructor
  · rintro ⟨r, c, hr, hc, hmem⟩
    have key : ∀ i, ∃ idx, ∃ hidx : idx < X.length,
        c (π i) = X[idx]'hidx ∧ r i = ((idx + 1 : ℕ) : ℤ) := fun i => by
      obtain ⟨idx, hidx, he⟩ := mem_initialGrid_iff.mp (hmem i)
      exact ⟨idx, hidx, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
    refine ⟨fun i => (r i - 1).toNat, c, ?_, hc, fun i => ?_⟩
    · intro i j hij
      obtain ⟨a, _, _, ha⟩ := key i
      obtain ⟨b, _, _, hb⟩ := key j
      have := hr hij
      simp only
      omega
    · obtain ⟨idx, hidx, hci, hri⟩ := key i
      have hidx' : (r i - 1).toNat = idx := by omega
      simp only [hidx', List.getElem?_eq_getElem hidx, hci]
  · rintro ⟨time, key, htime, hkey, hmem⟩
    refine ⟨fun i => ((time i + 1 : ℕ) : ℤ), key, ?_, hkey, fun i => ?_⟩
    · intro i j hij
      exact Int.ofNat_lt.mpr (Nat.succ_lt_succ (htime hij))
    · obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp (hmem i)
      exact mem_initialGrid_iff.mpr ⟨time i, hi, Prod.ext hval.symm rfl⟩

/-- Grid pattern avoidance on `initialGrid X` coincides with list pattern avoidance on `X`. -/
theorem avoidsPermutation_initialGrid_iff {s n : ℕ} (π : Equiv.Perm (Fin s)) (X : List (Fin n)) :
    AvoidsPermutation π (initialGrid X) ↔ AvoidsListPattern π X :=
  (containsPermutation_initialGrid_iff π X).not

/-! ### Weakly visible grid linear bounds -/

/-- A pattern-avoiding weakly visible grid with initial accounting `N ≤ B * (X.length + F 1)`
has a linear point bound with constant depending only on `(s, B)`. Requests in `X` may repeat. -/
theorem exists_card_le_mul_length_of_mul_profile_budget_of_length_eq (s B : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → WeaklyVisible X G → AvoidsPermutation π (initialGrid X) →
      G.card ≤ B * (X.length + twoDirectionProfile X 1 G) →
      G.card ≤ C * X.length :=
  exists_card_le_mul_length_of_rightward_grid_step s B (gridStepConstant s) (s * 7 - 1)
    fun _ hlen hweak havoid => exists_rightward_grid_step hweak hlen _ havoid

/-- Every weakly visible grid `G` on a pattern-avoiding access list `X` of length `n` with
`G.card ≤ b * (X.length + (strictlyVisible X G).card)` has size at most `C * n`. -/
theorem weaklyVisible_linear_of_additive (s b : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → AvoidsPermutation π (initialGrid X) → WeaklyVisible X G →
      G.card ≤ b * (X.length + (strictlyVisible X G).card) → G.card ≤ C * n := by
  obtain ⟨C, hC⟩ :=
    exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s (2 * b + 1)
  refine ⟨C, fun π n X G hlen havoid hv hG => ?_⟩
  have hu := card_representatives_le_length_add_twoDirectionProfile_one X G
  have hnat : G.card ≤ (2 * b + 1) * (X.length + twoDirectionProfile X 1 G) := by
    have h1 : G.card ≤ b * (X.length + (X.length + twoDirectionProfile X 1 G)) :=
      hG.trans (Nat.mul_le_mul_left b (Nat.add_le_add_left hu _))
    nlinarith
  have := hC π n X G hlen hv havoid hnat
  rwa [hlen] at this

/-- Every weakly visible grid `G` on a pattern-avoiding access list `X` of length `n` with
`G.card ≤ b * (strictlyVisible X G).card` has size at most `C * n`. -/
theorem weaklyVisible_linear (s b : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → AvoidsPermutation π (initialGrid X) → WeaklyVisible X G →
      G.card ≤ b * (strictlyVisible X G).card → G.card ≤ C * n := by
  obtain ⟨C, hC⟩ := weaklyVisible_linear_of_additive s b
  exact ⟨C, fun π n X G hlen havoid hv hG =>
    hC π n X G hlen havoid hv (hG.trans (Nat.mul_le_mul_left b (Nat.le_add_left _ _)))⟩

/-! ### Ordinary Greedy positive-row grid and pattern-avoiding linear bound -/

private theorem prior_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ accumulatedHistoryFrom P h t X) (hlt : p.2 < (t : ℤ)) : p ∈ P := by
  rcases (mem_historyFromTrace P t (runFrom h t X).trace p).mp hp with hpP | ⟨_, _, _, hrow⟩
  · exact hpP
  · omega

private theorem mem_touchSet_of_mem_accumulatedHistoryFrom_first_row {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {a x : Fin n} {X : List (Fin n)}
    (below : HistoryBelow P t) (hx : (x, (t : ℤ)) ∈ accumulatedHistoryFrom P h t (a :: X)) :
    x ∈ touchSet h a := by
  rw [accumulatedHistoryFrom_cons] at hx
  have hadded := prior_mem_accumulatedHistoryFrom hx (show (t : ℤ) < ((t + 1 : ℕ) : ℤ) by omega)
  rcases mem_addRow.mp hadded with hxP | hxrow
  · exact False.elim (lt_irrefl (t : ℤ) (below _ hxP))
  · exact hxrow.1

private theorem greedy_previous_date_le_of_record {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {a x z : Fin n} {X : List (Fin n)}
    (rep : Represents P h) (below : HistoryBelow P t) (hrecord : recordVisible h a x)
    (hz : keyBetween a x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t (a :: X)).filter fun p => 0 < p.2
    colHeightBelow G z (t : ℤ) ≤ colHeightBelow G x (t : ℤ) ∧
      (0 < colHeightBelow G x (t : ℤ) →
        colHeightBelow G z (t : ℤ) < colHeightBelow G x (t : ℤ)) := by
  let G := (accumulatedHistoryFrom P h t (a :: X)).filter fun p => 0 < p.2
  obtain ⟨u, huP, hu⟩ := rep.2 x hrecord.2.1
  have col_le {y : Fin n} (v : ℤ) (hv : ∀ r ∈ colRowsBelow G y (t : ℤ), r ≤ v) :
      colHeightBelow G y (t : ℤ) ≤ max 0 v := by
    unfold colHeightBelow
    rw [Finset.fold_max_le]
    exact ⟨le_max_left _ _, fun r hr => (hv r hr).trans (le_max_right _ _)⟩
  have hxdate : colHeightBelow G x (t : ℤ) = max 0 u := by
    refine le_antisymm (col_le u fun r hr => ?_) (max_le (colHeightBelow_nonneg _ _ _) ?_)
    · obtain ⟨hm, hrt⟩ := mem_colRowsBelow.mp hr
      have hP := prior_mem_accumulatedHistoryFrom (Finset.mem_filter.mp hm).1 hrt
      simpa only [Prod.fst, Prod.snd, hu, WithBot.coe_le_coe] using rep.1 (x, r) hP
    · by_cases hup : 0 < u
      · exact le_colHeightBelow_of_mem
          (Finset.mem_filter.mpr ⟨subset_accumulatedHistoryFrom P h t (a :: X) huP, hup⟩)
          (below _ huP)
      · exact (le_of_not_gt hup).trans (colHeightBelow_nonneg _ _ _)
  have hzprev : ∀ r ∈ colRowsBelow G z (t : ℤ), r < u := fun r hr => by
    obtain ⟨hm, hrt⟩ := mem_colRowsBelow.mp hr
    have hP := prior_mem_accumulatedHistoryFrom (Finset.mem_filter.mp hm).1 hrt
    have hlt := (rep.1 (z, r) hP).trans_lt (hrecord.2.2 z hz hzx)
    simpa only [Prod.fst, Prod.snd, hu, WithBot.coe_lt_coe] using hlt
  refine ⟨?_, fun hpos => ?_⟩
  · rw [hxdate]
    exact col_le u fun r hr => (hzprev r hr).le
  · have hu0 : 0 ≤ u := by rw [hxdate] at hpos; omega
    rw [hxdate, max_eq_right hu0] at hpos ⊢
    unfold colHeightBelow
    rw [Finset.fold_max_lt]
    exact ⟨hpos, hzprev⟩

private theorem greedy_previous_date_le_of_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)}
    {k : ℕ} {x z : Fin n} (rep : Represents P h) (below : HistoryBelow P t)
    (hk : k < X.length) (hx : (x, ((t + k : ℕ) : ℤ)) ∈ accumulatedHistoryFrom P h t X)
    (hne : x ≠ X[k]) (hz : keyBetween X[k] x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t X).filter fun p => 0 < p.2
    colHeightBelow G z ((t + k : ℕ) : ℤ) ≤ colHeightBelow G x ((t + k : ℕ) : ℤ) ∧
      (0 < colHeightBelow G x ((t + k : ℕ) : ℤ) →
        colHeightBelow G z ((t + k : ℕ) : ℤ) < colHeightBelow G x ((t + k : ℕ) : ℤ)) := by
  induction X generalizing P h t k with
  | nil => simp at hk
  | cons a X ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hx hne hz ⊢
      have ht := mem_touchSet_of_mem_accumulatedHistoryFrom_first_row below hx
      exact greedy_previous_date_le_of_record rep below
        ((mem_touchSet.mp ht).resolve_left hne) hz hzx
    | succ k =>
      rw [accumulatedHistoryFrom_cons] at hx ⊢
      simp only [List.getElem_cons_succ] at hne hz
      have hk' : k < X.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk
      have ht : t + k.succ = t + 1 + k := by omega
      rw [ht] at hx ⊢
      exact ih (rep.addRow_updateHeights (rep.freshAt below))
        (addRow_historyBelow_succ below) hk' hx hne hz

/-- The positive-row history touched by an ordinary Greedy run from `initial` and `heights`. -/
private def greedyPositiveGridFrom {n : ℕ} (initial : History n) (heights : HeightState n)
    (X : List (Fin n)) : History n :=
  (accumulatedHistoryFrom initial heights 1 X).filter fun p => 0 < p.2

/-- When `initial` represents `heights` below row `1`, `greedyPositiveGridFrom` is
`WeaklyVisible X`. -/
private theorem weaklyVisible_greedyPositiveGridFrom {n : ℕ} {initial : History n}
    {heights : HeightState n} (rep : Represents initial heights)
    (below : HistoryBelow initial 1) (X : List (Fin n)) :
    WeaklyVisible X (greedyPositiveGridFrom initial heights X) := by
  intro p hp
  obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hp
  have hlt := accumulatedHistoryFrom_historyBelow X below p hmem
  let k := (p.2 - 1).toNat
  have hk : k < X.length := by dsimp [k]; omega
  have hrow : p.2 = ((k + 1 : ℕ) : ℤ) := by dsimp [k]; omega
  refine ⟨k, hk, hrow, fun hneq z hz => ?_⟩
  by_cases hzx : z = p.1
  · exact hzx ▸ le_rfl
  · have hr := greedy_previous_date_le_of_mem_accumulatedHistoryFrom (k := k)
      rep below hk (by simpa only [Nat.add_comm 1 k, ← hrow] using hmem)
      hneq hz hzx
    simpa only [greedyPositiveGridFrom, Nat.add_comm 1 k, ← hrow] using hr.1

/-- A nonraw ordinary Greedy touch with a positive source is a strict previous-date record. -/
private theorem strictPreviousRecord_of_mem_greedyPositiveGridFrom {n : ℕ}
    {initial : History n} {heights : HeightState n}
    (rep : Represents initial heights) (below : HistoryBelow initial 1) {X : List (Fin n)}
    {p : Point n} (hp : p ∈ greedyPositiveGridFrom initial heights X)
    (hneq : p.1 ≠ accessColAt X p)
    (hpos : 0 < colHeightBelow (greedyPositiveGridFrom initial heights X) p.1 p.2) :
    StrictPreviousRecord (greedyPositiveGridFrom initial heights X) (accessColAt X p) p.1 p.2 := by
  obtain ⟨hlo, hhi⟩ := (weaklyVisible_greedyPositiveGridFrom rep below X).row_bounds hp
  let k := (p.2 - 1).toNat
  have hk : k < X.length := by dsimp [k]; omega
  have hrow : p.2 = ((k + 1 : ℕ) : ℤ) := by dsimp [k]; omega
  have hraw := accessColAt_eq_getElem X hk hrow
  have hmem := (Finset.mem_filter.mp hp).1
  refine ⟨hneq, hpos, fun z hz hzx => ?_⟩
  have hr := greedy_previous_date_le_of_mem_accumulatedHistoryFrom (k := k)
    rep below hk (by simpa only [Nat.add_comm 1 k, ← hrow] using hmem)
    (by simpa only [hraw] using hneq) (by simpa only [hraw] using hz) hzx
  simpa only [greedyPositiveGridFrom, Nat.add_comm 1 k, ← hrow] using
    hr.2 (by simpa only [greedyPositiveGridFrom, Nat.add_comm 1 k, ← hrow] using hpos)

/-- Strictly visible points of `greedyPositiveGridFrom` are precisely the positive-row nonoriginal
touches with a positive previous contact at the same key. -/
private theorem mem_strictlyVisible_greedyPositiveGridFrom_iff {n : ℕ}
    {initial : History n} {heights : HeightState n}
    (rep : Represents initial heights) (below : HistoryBelow initial 1)
    (X : List (Fin n)) {p : Point n} :
    let G := greedyPositiveGridFrom initial heights X
    p ∈ strictlyVisible X G ↔ p ∈ G ∧ p ∉ initialGrid X ∧ 0 < colHeightBelow G p.1 p.2 := by
  intro G
  rw [mem_strictlyVisible, IsStrictlyVisible]
  constructor
  · rintro ⟨hp, i, hi, hrow, hrec⟩
    refine ⟨hp, ?_, hrec.2.1⟩
    intro hinit
    obtain ⟨j, _, heq⟩ := mem_initialGrid_iff.mp hinit
    have hij : i = j := by
      have hrow' : p.2 = ((j + 1 : ℕ) : ℤ) := congrArg Prod.snd heq
      omega
    subst hij
    exact hrec.1 (congrArg Prod.fst heq)
  · rintro ⟨hp, hp0, hpos⟩
    obtain ⟨hlo, hhi⟩ := (weaklyVisible_greedyPositiveGridFrom rep below X).row_bounds hp
    let k := (p.2 - 1).toNat
    have hk : k < X.length := by dsimp [k]; omega
    have hrow : p.2 = ((k + 1 : ℕ) : ℤ) := by dsimp [k]; omega
    have hneq : p.1 ≠ X[k]'hk := by
      intro heq
      apply hp0
      exact mem_initialGrid_iff.mpr ⟨k, hk, Prod.ext heq hrow⟩
    have hrec := strictPreviousRecord_of_mem_greedyPositiveGridFrom rep below hp
      (by simpa only [accessColAt_eq_getElem X hk hrow] using hneq) hpos
    rw [accessColAt_eq_getElem X hk hrow] at hrec
    exact ⟨hp, k, hk, hrow, hrec⟩

private theorem card_greedyPositiveGridFrom {n : ℕ} (initial : History n) (heights : HeightState n)
    (below : HistoryBelow initial 1) (X : List (Fin n)) :
    (greedyPositiveGridFrom initial heights X).card = positiveRowCostFrom heights X :=
  card_positive_accumulatedHistoryFrom_one (heights := heights) X below

private theorem greedyPositiveGridFrom_card_le {n : ℕ} (initial : History n)
    (heights : HeightState n) (rep : Represents initial heights) (below : HistoryBelow initial 1)
    (X : List (Fin n)) (hlen : X.length = n) :
    (greedyPositiveGridFrom initial heights X).card ≤
      3 * X.length + twoDirectionProfile X 1 (greedyPositiveGridFrom initial heights X) := by
  have hgrid := card_grid_le_twice_length_add_representatives
    (weaklyVisible_greedyPositiveGridFrom rep below X) hlen fun p hp hp0 hpos =>
      (mem_strictlyVisible.mp
        ((mem_strictlyVisible_greedyPositiveGridFrom_iff rep below X).mpr ⟨hp, hp0, hpos⟩)).2
  have hrep := card_representatives_le_length_add_twoDirectionProfile_one X
    (greedyPositiveGridFrom initial heights X)
  omega

/-- Uniform linear bound on `positiveRowCostFrom` for pattern-avoiding access lists of length `n`
(allowing repeated keys) and any initial history represented below row `1`. -/
theorem exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (initial : History n) (heights : HeightState n),
      Represents initial heights → HistoryBelow initial 1 → ∀ (X : List (Fin n)),
      X.length = n → AvoidsPermutation π (initialGrid X) →
        positiveRowCostFrom heights X ≤ C * X.length := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 3
  refine ⟨C, fun π n initial heights rep below X hlen havoid => ?_⟩
  let G := greedyPositiveGridFrom initial heights X
  have hunit : G.card ≤ 3 * (X.length + twoDirectionProfile X 1 G) := by
    have h1 : G.card ≤ 3 * X.length + twoDirectionProfile X 1 G :=
      greedyPositiveGridFrom_card_le initial heights rep below X hlen
    omega
  have h := hC π n X G hlen (weaklyVisible_greedyPositiveGridFrom rep below X) havoid hunit
  simpa only [G, card_greedyPositiveGridFrom initial heights below X] using h

/-- Uniform linear bound for both empty-grid and initial-tree ordinary Geometric Greedy on
pattern-avoiding access lists of length `n`, with constant depending only on `s`. -/
theorem exists_greedy_linear_cost_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)),
      (∀ (n : ℕ) (X : List (Fin n)), X.length = n →
        AvoidsPermutation π (initialGrid X) → positiveRowCost X ≤ C * X.length) ∧
      (∀ (n : ℕ) (t : BinaryTree (Fin n)) (X : List (Fin n)), X.length = n →
        AvoidsPermutation π (initialGrid X) →
          positiveRowCostFrom (initialHeights t) X ≤ C * X.length) := by
  obtain ⟨C, hC⟩ := exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation s
  refine ⟨C, fun π => ⟨fun n X => hC π n ∅ (emptyHeights n)
    (represents_emptyHeights n) (historyBelow_empty n 1) X,
    fun n t X => hC π n (initialStack t) (initialHeights t)
      (represents_initialStack t) (initialStack_historyBelow_one t) X⟩⟩

end Cslib.DataStructure.SplayTree.Geometry
