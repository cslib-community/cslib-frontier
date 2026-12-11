/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Earley.Basic
public import CslibFrontier.Algorithms.Lean.CYK.Basic

/-!
# Terminating finite chart implementation of Earley recognition

A computable least-fixpoint chart implementation of canonical Earley recognition
(`Cslib.Algorithms.Lean.Earley.Derives`, [Sikkel and Nijholt, Schema 3.11, p. 72]
[SikkelNijholt1997]) for context-free grammars presented by a rule list
`rules : List (ContextFreeRule T N)` and start symbol `initial : N`.

Starting from the deduplicated initial chart `initChart rules initial`, each closure round
(`stepChart`) adds all items producible in one Predict, Scan, or Complete step while preserving
duplicate-freeness. Because every generated item lies in the finite universe of dotted
productions over spans `0 ≤ i ≤ j ≤ |w|`, whose size is bounded by
`itemBound rules w = (∑ r ∈ rules, (|r.output| + 1)) * (|w| + 1) * (|w| + 2) / 2`,
strictly increasing rounds cannot exceed `itemBound rules w`. Thus `closeChartAux` always hits
its early-exit fixpoint within `itemBound rules w` closure rounds (`closeChartAux_eq_chart_of_le`),
producing a duplicate-free chart (`nodup_chart`, `length_chart_le`) containing
exactly the items derivable in the canonical Earley schema (`mem_chart_iff`).

The bound `itemBound rules w` is an item-space and closure-round bound for this executable
chart closure; no Word-RAM or Turing-machine running-time claim is made here.

## Main definitions

* `Cslib.Algorithms.Lean.Earley.itemBound`: explicit upper bound on the finite item universe.
* `Cslib.Algorithms.Lean.Earley.initChart`, `Cslib.Algorithms.Lean.Earley.stepChart`,
  `Cslib.Algorithms.Lean.Earley.closeChartAux`: initial chart, one Predict/Scan/Complete closure
  round, and early-exiting bounded fixpoint iteration.
* `Cslib.Algorithms.Lean.Earley.chart`: computed canonical Earley chart.
* `Cslib.Algorithms.Lean.Earley.recognize`: computable Boolean recognition test.
* `Cslib.Algorithms.Lean.Earley.decidableMemLanguage`: computable decidability of membership in
  `g.language` given a matching rule list.

## Main results

* `Cslib.Algorithms.Lean.Earley.nodup_chart`,
  `Cslib.Algorithms.Lean.Earley.length_chart_le`: duplicate-freeness and chart size bound.
* `Cslib.Algorithms.Lean.Earley.closeChartAux_eq_chart_of_le`: termination at a true
  fixpoint within `itemBound rules w` closure rounds (fuel-independence above `itemBound`).
* `Cslib.Algorithms.Lean.Earley.mem_chart_iff`: exact equivalence between the finite chart
  implementation and the canonical Earley schema `Derives`.
* `Cslib.Algorithms.Lean.Earley.recognize_eq_true_iff`: soundness and completeness of
  `recognize` against Mathlib's `ContextFreeGrammar.language`.
* `Cslib.Algorithms.Lean.Earley.recognize_cnf_eq_cyk`: compatibility with
  `Cslib.Algorithms.Lean.CYK.cyk` on Chomsky normal form grammars.

## References

* [J. Earley, *An Efficient Context-Free Parsing Algorithm*][Earley1970]
* [K. Sikkel and A. Nijholt, *Parsing of Context-Free Languages*][SikkelNijholt1997]
-/

public section

namespace Cslib.Algorithms.Lean.Earley

section Implementation

variable {T N : Type*}

/-- Upper bound on the number of distinct well-formed Earley items for `rules` and input word `w`:
each rule `r` has `|r.output| + 1` dot positions, and there are `(|w| + 1) * (|w| + 2) / 2` spans
`0 ≤ i ≤ j ≤ |w|`. -/
@[expose] def itemBound (rules : List (ContextFreeRule T N)) (w : List T) : ℕ :=
  (rules.map fun r => r.output.length + 1).sum * ((w.length + 1) * (w.length + 2) / 2)

/-- All items producible in one Predict step from `chart` using `rules`. -/
@[expose] def predictStep [DecidableEq N] (rules : List (ContextFreeRule T N))
    (ch : List (Item T N)) : List (Item T N) :=
  ch.flatMap fun it =>
    match it.rest with
    | .nonterminal B :: _ =>
      rules.filterMap fun r =>
        if r.input = B then some ⟨B, [], r.output, it.finish, it.finish⟩ else none
    | _ => []

/-- All items producible in one Scan step from `chart` on input word `w`. -/
@[expose] def scanStep [DecidableEq T] (w : List T) (ch : List (Item T N)) : List (Item T N) :=
  ch.filterMap fun it =>
    match it.rest with
    | .terminal a :: β =>
      if w[it.finish]? = some a then
        some ⟨it.lhs, it.seen ++ [.terminal a], β, it.start, it.finish + 1⟩
      else
        none
    | _ => none

/-- All items producible in one Complete step from pairs of items in `chart`. -/
@[expose] def completeStep [DecidableEq N] (ch : List (Item T N)) : List (Item T N) :=
  ch.flatMap fun it₁ =>
    match it₁.rest with
    | .nonterminal B :: β =>
      ch.filterMap fun it₂ =>
        if it₂.lhs = B ∧ it₂.rest = [] ∧ it₂.start = it₁.finish then
          some ⟨it₁.lhs, it₁.seen ++ [.nonterminal B], β, it₁.start, it₂.finish⟩
        else
          none
    | _ => []

variable [DecidableEq T] [DecidableEq N]

/-- Initial chart containing `[initial → • γ, 0, 0]` for every start production `⟨initial, γ⟩` in
`rules`, without duplicates. -/
@[expose] def initChart (rules : List (ContextFreeRule T N)) (initial : N) : List (Item T N) :=
  (rules.filterMap fun r =>
    if r.input = initial then some ⟨initial, [], r.output, 0, 0⟩ else none).foldl
      (fun acc x => if x ∈ acc then acc else x :: acc) []

/-- One synchronous closure round adding all Predict, Scan, and Complete consequences of `ch`
without introducing duplicates. -/
@[expose] def stepChart (rules : List (ContextFreeRule T N)) (w : List T)
    (ch : List (Item T N)) : List (Item T N) :=
  (predictStep rules ch ++ scanStep w ch ++ completeStep ch).foldl
    (fun acc x => if x ∈ acc then acc else x :: acc) ch

/-- Iterate `stepChart` for at most `fuel` rounds, exiting early as soon as no new item is added.
-/
@[expose] def closeChartAux (rules : List (ContextFreeRule T N)) (w : List T) :
    ℕ → List (Item T N) → List (Item T N)
  | 0, ch => ch
  | fuel + 1, ch =>
    let next := stepChart rules w ch
    if ch.length < next.length then
      closeChartAux rules w fuel next
    else
      ch

/-- Compute the canonical Earley chart for `(rules, initial, w)` by running `closeChartAux` from
`initChart` with round budget `itemBound rules w`. -/
@[expose] def chart (rules : List (ContextFreeRule T N)) (initial : N) (w : List T) :
    List (Item T N) :=
  closeChartAux rules w (itemBound rules w) (initChart rules initial)

/-- Computable Earley membership test: returns `true` iff `chart` contains a canonical goal
item `[initial → γ •, 0, |w|]`. -/
@[expose] def recognize (rules : List (ContextFreeRule T N)) (initial : N) (w : List T) :
    Bool :=
  (chart rules initial w).any fun it =>
    decide (it.lhs = initial ∧ it.rest = [] ∧ it.start = 0 ∧ it.finish = w.length)

end Implementation

/-! ### Finite item universe and closure invariants -/

section Verification

variable {T N : Type*}

private theorem mem_insertFold {α : Type*} [DecidableEq α] (xs acc : List α) (y : α) :
    y ∈ xs.foldl (fun s x => if x ∈ s then s else x :: s) acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases hx : x ∈ acc
    · simp only [hx, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hx
        · exact Or.inr h
    · simp only [hx, ↓reduceIte, List.mem_cons]
      tauto

private theorem nodup_insertFold {α : Type*} [DecidableEq α] (xs : List α) {acc : List α}
    (h : acc.Nodup) :
    (xs.foldl (fun s x => if x ∈ s then s else x :: s) acc).Nodup := by
  refine xs.foldlRecOn (motive := List.Nodup) _ h fun s hs x _ => ?_
  split_ifs with hx
  · exact hs
  · exact List.nodup_cons.mpr ⟨hx, hs⟩

private def allItems (rules : List (ContextFreeRule T N)) (w : List T) : List (Item T N) :=
  rules.flatMap fun r =>
    (List.range (r.output.length + 1)).flatMap fun d =>
      (List.range (w.length + 1)).flatMap fun j =>
        (List.range (j + 1)).map fun i =>
          ⟨r.input, r.output.take d, r.output.drop d, i, j⟩

private theorem sum_range_succ (n : ℕ) :
    ((List.range (n + 1)).map fun j => j + 1).sum = (n + 1) * (n + 2) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih]
    have hdiv : ((n + 1) * (n + 2) + 2 * (n + 2)) / 2 = (n + 1) * (n + 2) / 2 + (n + 2) :=
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)
    rw [← hdiv]
    congr 1
    rw [← Nat.add_mul, Nat.mul_comm]

private theorem sum_replicate_nat (k c : ℕ) : (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_map_mul_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.add_mul]

private theorem length_allItems (rules : List (ContextFreeRule T N)) (w : List T) :
    (allItems rules w).length = itemBound rules w := by
  unfold allItems itemBound
  rw [List.length_flatMap]
  have hrule (r : ContextFreeRule T N) :
      ((List.range (r.output.length + 1)).flatMap fun d =>
        (List.range (w.length + 1)).flatMap fun j =>
          (List.range (j + 1)).map fun i =>
            (⟨r.input, r.output.take d, r.output.drop d, i, j⟩ : Item T N)).length =
        (r.output.length + 1) * ((w.length + 1) * (w.length + 2) / 2) := by
    rw [List.length_flatMap]
    have hinner (d : ℕ) :
        ((List.range (w.length + 1)).flatMap fun j =>
          (List.range (j + 1)).map fun i =>
            (⟨r.input, r.output.take d, r.output.drop d, i, j⟩ : Item T N)).length =
          (w.length + 1) * (w.length + 2) / 2 := by
      rw [List.length_flatMap]
      simpa [Function.comp_def, List.length_map, List.length_range] using sum_range_succ w.length
    simp only [hinner, List.map_const', List.length_range]
    exact sum_replicate_nat _ _
  simp only [hrule]
  exact sum_map_mul_const rules (fun r => r.output.length + 1) _

private theorem mem_allItems_iff {rules : List (ContextFreeRule T N)} {w : List T}
    {it : Item T N} :
    it ∈ allItems rules w ↔
      it.rule ∈ rules ∧ it.start ≤ it.finish ∧ it.finish ≤ w.length := by
  unfold allItems
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨r, hr, d, -, j, hj, i, hi, rfl⟩
    exact ⟨by simpa [Item.rule] using hr, Nat.le_of_lt_succ hi, Nat.le_of_lt_succ hj⟩
  · rcases it with ⟨A, α, β, i, j⟩
    rintro ⟨hr, hij, hj⟩
    refine ⟨⟨A, α ++ β⟩, hr, α.length, Nat.lt_succ_of_le (by simp), j, Nat.lt_succ_of_le hj, i,
      Nat.lt_succ_of_le hij, ?_⟩
    simp

private theorem nodup_length_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  calc
    l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card fun x hx =>
      List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    _ ≤ l₂.length := List.toFinset_card_le l₂

private theorem subset_of_nodup_length_le {α : Type*} {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂)
    (hlen : l₂.length ≤ l₁.length) : ∀ x ∈ l₂, x ∈ l₁ := by
  classical
  have hfs : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard : l₂.toFinset.card ≤ l₁.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hnd₁, List.toFinset_card_of_nodup hnd₂]
  have hEq := Finset.eq_of_subset_of_card_le hfs hcard
  intro x hx
  exact List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr hx)

private theorem mem_predictStep_iff [DecidableEq N] {rules : List (ContextFreeRule T N)}
    {ch : List (Item T N)} {it : Item T N} :
    it ∈ predictStep rules ch ↔
      ∃ A B α β γ i j,
        ⟨A, α, .nonterminal B :: β, i, j⟩ ∈ ch ∧ ⟨B, γ⟩ ∈ rules ∧
          it = ⟨B, [], γ, j, j⟩ := by
  unfold predictStep
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨A, α, rest, i, j⟩, hmem, h⟩
    cases rest with
    | nil => simp at h
    | cons sym β =>
      cases sym with
      | terminal a => simp at h
      | nonterminal B =>
        simp only [List.mem_filterMap] at h
        obtain ⟨⟨B', γ⟩, hr, hif⟩ := h
        dsimp only at hif
        split_ifs at hif with hB
        subst hB
        exact ⟨A, B', α, β, γ, i, j, hmem, hr, (Option.some.inj hif).symm⟩
  · rintro ⟨A, B, α, β, γ, i, j, hmem, hr, rfl⟩
    refine ⟨⟨A, α, .nonterminal B :: β, i, j⟩, hmem, ?_⟩
    simp only [List.mem_filterMap]
    exact ⟨⟨B, γ⟩, hr, by simp⟩

private theorem mem_scanStep_iff [DecidableEq T] {w : List T} {ch : List (Item T N)}
    {it : Item T N} :
    it ∈ scanStep w ch ↔
      ∃ A α β a i j,
        ⟨A, α, .terminal a :: β, i, j⟩ ∈ ch ∧ w[j]? = some a ∧
          it = ⟨A, α ++ [.terminal a], β, i, j + 1⟩ := by
  unfold scanStep
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨A, α, rest, i, j⟩, hmem, h⟩
    cases rest with
    | nil => simp at h
    | cons sym β =>
      cases sym with
      | nonterminal B => simp at h
      | terminal a =>
        dsimp only at h
        split_ifs at h with hw
        exact ⟨A, α, β, a, i, j, hmem, hw, (Option.some.inj h).symm⟩
  · rintro ⟨A, α, β, a, i, j, hmem, hw, rfl⟩
    exact ⟨⟨A, α, .terminal a :: β, i, j⟩, hmem, by simp [hw]⟩

private theorem mem_completeStep_iff [DecidableEq N] {ch : List (Item T N)} {it : Item T N} :
    it ∈ completeStep ch ↔
      ∃ A B α β γ i k j,
        ⟨A, α, .nonterminal B :: β, i, k⟩ ∈ ch ∧ ⟨B, γ, [], k, j⟩ ∈ ch ∧
          it = ⟨A, α ++ [.nonterminal B], β, i, j⟩ := by
  unfold completeStep
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨A, α, rest, i, k⟩, hmem₁, h⟩
    cases rest with
    | nil => simp at h
    | cons sym β =>
      cases sym with
      | terminal a => simp at h
      | nonterminal B =>
        simp only [List.mem_filterMap] at h
        obtain ⟨⟨B', γ, rest₂, k', j⟩, hmem₂, hif⟩ := h
        dsimp only at hif
        split_ifs at hif with hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        exact ⟨A, B', α, β, γ, i, k', j, hmem₁, hmem₂, (Option.some.inj hif).symm⟩
  · rintro ⟨A, B, α, β, γ, i, k, j, hmem₁, hmem₂, rfl⟩
    refine ⟨⟨A, α, .nonterminal B :: β, i, k⟩, hmem₁, ?_⟩
    simp only [List.mem_filterMap]
    exact ⟨⟨B, γ, [], k, j⟩, hmem₂, by simp⟩

variable [DecidableEq T] [DecidableEq N]

private theorem nodup_initChart (rules : List (ContextFreeRule T N)) (initial : N) :
    (initChart rules initial).Nodup :=
  nodup_insertFold _ List.nodup_nil

private theorem mem_initChart_iff {rules : List (ContextFreeRule T N)} {initial : N}
    {it : Item T N} :
    it ∈ initChart rules initial ↔
      ∃ γ, ⟨initial, γ⟩ ∈ rules ∧ it = ⟨initial, [], γ, 0, 0⟩ := by
  unfold initChart
  rw [mem_insertFold]
  simp only [List.not_mem_nil, false_or, List.mem_filterMap]
  constructor
  · rintro ⟨⟨A, γ⟩, hr, h⟩
    dsimp only at h
    split_ifs at h with hA
    subst hA
    exact ⟨γ, hr, (Option.some.inj h).symm⟩
  · rintro ⟨γ, hr, rfl⟩
    exact ⟨⟨initial, γ⟩, hr, by simp⟩

private theorem initChart_subset_allItems (rules : List (ContextFreeRule T N)) (initial : N)
    (w : List T) :
    ∀ it ∈ initChart rules initial, it ∈ allItems rules w := by
  intro it hit
  obtain ⟨γ, hr, rfl⟩ := mem_initChart_iff.mp hit
  exact mem_allItems_iff.mpr ⟨by simpa [Item.rule] using hr, le_rfl, Nat.zero_le _⟩

private theorem nodup_stepChart (rules : List (ContextFreeRule T N)) (w : List T)
    {ch : List (Item T N)} (hnd : ch.Nodup) :
    (stepChart rules w ch).Nodup :=
  nodup_insertFold _ hnd

private theorem mem_stepChart_iff {rules : List (ContextFreeRule T N)} {w : List T}
    {ch : List (Item T N)} {it : Item T N} :
    it ∈ stepChart rules w ch ↔
      it ∈ ch ∨ it ∈ predictStep rules ch ∨ it ∈ scanStep w ch ∨ it ∈ completeStep ch := by
  unfold stepChart
  rw [mem_insertFold]
  simp only [List.mem_append, or_assoc]

private theorem subset_stepChart (rules : List (ContextFreeRule T N)) (w : List T)
    (ch : List (Item T N)) :
    ∀ it ∈ ch, it ∈ stepChart rules w ch :=
  fun _ hit => mem_stepChart_iff.mpr (Or.inl hit)

private theorem stepChart_subset_allItems {rules : List (ContextFreeRule T N)} {w : List T}
    {ch : List (Item T N)} (hwf : ∀ it ∈ ch, it ∈ allItems rules w) :
    ∀ it ∈ stepChart rules w ch, it ∈ allItems rules w := by
  intro it hit
  rcases mem_stepChart_iff.mp hit with h | h | h | h
  · exact hwf it h
  · obtain ⟨A, B, α, β, γ, i, j, hmem, hr, rfl⟩ := mem_predictStep_iff.mp h
    obtain ⟨-, -, hj⟩ := mem_allItems_iff.mp (hwf _ hmem)
    exact mem_allItems_iff.mpr ⟨by simpa [Item.rule] using hr, le_rfl, hj⟩
  · obtain ⟨A, α, β, a, i, j, hmem, hw, rfl⟩ := mem_scanStep_iff.mp h
    obtain ⟨hr, hij, -⟩ := mem_allItems_iff.mp (hwf _ hmem)
    have hj : j < w.length := by
      by_contra hlt
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hw
      cases hw
    exact mem_allItems_iff.mpr
      ⟨by simpa [Item.rule, List.append_assoc] using hr, Nat.le_succ_of_le hij, hj⟩
  · obtain ⟨A, B, α, β, γ, i, k, j, hmem₁, hmem₂, rfl⟩ := mem_completeStep_iff.mp h
    obtain ⟨hr₁, hik, -⟩ := mem_allItems_iff.mp (hwf _ hmem₁)
    obtain ⟨-, hkj, hj⟩ := mem_allItems_iff.mp (hwf _ hmem₂)
    exact mem_allItems_iff.mpr
      ⟨by simpa [Item.rule, List.append_assoc] using hr₁, hik.trans hkj, hj⟩

private theorem closeChartAux_invariants {rules : List (ContextFreeRule T N)} {w : List T} :
    ∀ fuel : ℕ, ∀ {ch : List (Item T N)},
      ch.Nodup → (∀ it ∈ ch, it ∈ allItems rules w) →
      itemBound rules w - ch.length ≤ fuel →
      let res := closeChartAux rules w fuel ch
      res.Nodup ∧ (∀ it ∈ ch, it ∈ res) ∧ (∀ it ∈ res, it ∈ allItems rules w) ∧
        (∀ it ∈ stepChart rules w res, it ∈ res) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ch hnd hwf hfuel
    have hle : itemBound rules w ≤ ch.length := by omega
    have hnext_nd := nodup_stepChart rules w hnd
    have hnext_wf := stepChart_subset_allItems hwf
    have hnext_len : (stepChart rules w ch).length ≤ ch.length := by
      have h1 := nodup_length_le_of_subset hnext_nd hnext_wf
      rw [length_allItems] at h1
      exact h1.trans hle
    refine ⟨hnd, fun _ h => h, hwf, ?_⟩
    exact subset_of_nodup_length_le hnd hnext_nd (subset_stepChart rules w ch) hnext_len
  | succ fuel ih =>
    intro ch hnd hwf hfuel
    dsimp only [closeChartAux]
    split_ifs with hlt
    · have hnext_nd := nodup_stepChart rules w hnd
      have hnext_wf := stepChart_subset_allItems hwf
      obtain ⟨hnd', hsub', hwf', hcl'⟩ := ih hnext_nd hnext_wf (by omega)
      exact ⟨hnd', fun it hit => hsub' it (subset_stepChart rules w ch it hit), hwf', hcl'⟩
    · have hnext_nd := nodup_stepChart rules w hnd
      refine ⟨hnd, fun _ h => h, hwf, ?_⟩
      exact subset_of_nodup_length_le hnd hnext_nd (subset_stepChart rules w ch)
        (Nat.le_of_not_lt hlt)

private theorem closeChartAux_fuel_indep {rules : List (ContextFreeRule T N)} {w : List T} :
    ∀ fuel₁ fuel₂ : ℕ, ∀ {ch : List (Item T N)},
      ch.Nodup → (∀ it ∈ ch, it ∈ allItems rules w) →
      itemBound rules w - ch.length ≤ fuel₁ →
      itemBound rules w - ch.length ≤ fuel₂ →
      closeChartAux rules w fuel₁ ch = closeChartAux rules w fuel₂ ch := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ ch hnd hwf h₁ h₂
    have hnext_nd := nodup_stepChart rules w hnd
    have hnext_wf := stepChart_subset_allItems hwf
    have hnext_len : (stepChart rules w ch).length ≤ ch.length := by
      have h1 := nodup_length_le_of_subset hnext_nd hnext_wf
      rw [length_allItems] at h1
      omega
    cases fuel₂ with
    | zero => rfl
    | succ f₂ =>
      simp only [closeChartAux, Nat.not_lt.mpr hnext_len, ↓reduceIte]
  | succ f₁ ih =>
    intro fuel₂ ch hnd hwf h₁ h₂
    by_cases hlt : ch.length < (stepChart rules w ch).length
    · have hnext_nd := nodup_stepChart rules w hnd
      have hnext_wf := stepChart_subset_allItems hwf
      have hnext_le : (stepChart rules w ch).length ≤ itemBound rules w := by
        rw [← length_allItems rules w]
        exact nodup_length_le_of_subset hnext_nd hnext_wf
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        simp only [closeChartAux, hlt, ↓reduceIte]
        exact ih f₂ hnext_nd hnext_wf (by omega) (by omega)
    · cases fuel₂ with
      | zero =>
        simp only [closeChartAux, hlt, ↓reduceIte]
      | succ f₂ =>
        simp only [closeChartAux, hlt, ↓reduceIte]

/-- The computed Earley chart has no duplicate items. -/
theorem nodup_chart (rules : List (ContextFreeRule T N)) (initial : N) (w : List T) :
    (chart rules initial w).Nodup :=
  (closeChartAux_invariants (itemBound rules w) (nodup_initChart rules initial)
    (initChart_subset_allItems rules initial w) (Nat.sub_le _ _)).1

/-- Every item in `chart` lies in the finite item universe, so the chart has at most
`itemBound rules w` distinct items. -/
theorem length_chart_le (rules : List (ContextFreeRule T N)) (initial : N) (w : List T) :
    (chart rules initial w).length ≤ itemBound rules w := by
  obtain ⟨hnd, -, hwf, -⟩ := closeChartAux_invariants (itemBound rules w)
    (nodup_initChart rules initial) (initChart_subset_allItems rules initial w) (Nat.sub_le _ _)
  rw [← length_allItems rules w]
  exact nodup_length_le_of_subset hnd hwf

/-- **Termination and fuel-independence of finite chart closure**: `closeChartAux` reaches a true
closure fixpoint within `itemBound rules w` rounds, so supplying any larger round budget produces
the exact same chart. -/
theorem closeChartAux_eq_chart_of_le (rules : List (ContextFreeRule T N)) (initial : N)
    (w : List T) {fuel : ℕ} (hfuel : itemBound rules w ≤ fuel) :
    closeChartAux rules w fuel (initChart rules initial) = chart rules initial w :=
  closeChartAux_fuel_indep fuel (itemBound rules w) (nodup_initChart rules initial)
    (initChart_subset_allItems rules initial w) ((Nat.sub_le _ _).trans hfuel) (Nat.sub_le _ _)

/-! ### Exact equivalence with the canonical Earley schema -/

private theorem stepChart_sound {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules)
    {w : List T} {ch : List (Item T g.NT)} (hchart : ∀ it ∈ ch, Derives g w it) :
    ∀ it ∈ stepChart rules w ch, Derives g w it := by
  intro it hit
  rcases mem_stepChart_iff.mp hit with h | h | h | h
  · exact hchart it h
  · obtain ⟨A, B, α, β, γ, i, j, hmem, hr, rfl⟩ := mem_predictStep_iff.mp h
    exact .predict (hchart _ hmem) ((hrules _).mp hr)
  · obtain ⟨A, α, β, a, i, j, hmem, hw, rfl⟩ := mem_scanStep_iff.mp h
    exact .scan (hchart _ hmem) hw
  · obtain ⟨A, B, α, β, γ, i, k, j, hmem₁, hmem₂, rfl⟩ := mem_completeStep_iff.mp h
    exact .complete (hchart _ hmem₁) (hchart _ hmem₂)

private theorem closeChartAux_sound {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules)
    {w : List T} :
    ∀ fuel : ℕ, ∀ {ch : List (Item T g.NT)},
      (∀ it ∈ ch, Derives g w it) →
      ∀ it ∈ closeChartAux rules w fuel ch, Derives g w it := by
  intro fuel
  induction fuel with
  | zero => exact fun hchart => hchart
  | succ fuel ih =>
    intro ch hchart
    dsimp only [closeChartAux]
    split_ifs
    · exact ih (stepChart_sound hrules hchart)
    · exact hchart

/-- **Exact schema–implementation correspondence**: for any context-free grammar `g` presented by
a rule list `rules`, an item belongs to `chart rules g.initial w` iff it is derivable in the
canonical Earley schema `Derives g w`. -/
theorem mem_chart_iff {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules)
    {w : List T} {it : Item T g.NT} :
    it ∈ chart rules g.initial w ↔ Derives g w it := by
  constructor
  · intro hit
    refine closeChartAux_sound hrules (itemBound rules w) ?_ it hit
    intro it₀ hit₀
    obtain ⟨γ, hr, rfl⟩ := mem_initChart_iff.mp hit₀
    exact .init ((hrules _).mp hr)
  · intro h
    obtain ⟨-, hinit_sub, -, hclosed⟩ := closeChartAux_invariants (itemBound rules w)
      (nodup_initChart rules g.initial) (initChart_subset_allItems rules g.initial w)
      (Nat.sub_le _ _)
    induction h with
    | init hr =>
      exact hinit_sub _ (mem_initChart_iff.mpr ⟨_, (hrules _).mpr hr, rfl⟩)
    | @predict A B α β γ i j _ hr ih =>
      exact hclosed _ (mem_stepChart_iff.mpr (Or.inr (Or.inl
        (mem_predictStep_iff.mpr ⟨A, B, α, β, γ, i, j, ih, (hrules _).mpr hr, rfl⟩))))
    | @scan A α β a i j _ hw ih =>
      exact hclosed _ (mem_stepChart_iff.mpr (Or.inr (Or.inr (Or.inl
        (mem_scanStep_iff.mpr ⟨A, α, β, a, i, j, ih, hw, rfl⟩)))))
    | @complete A B α β γ i k j _ _ ih₁ ih₂ =>
      exact hclosed _ (mem_stepChart_iff.mpr (Or.inr (Or.inr (Or.inr
        (mem_completeStep_iff.mpr ⟨A, B, α, β, γ, i, k, j, ih₁, ih₂, rfl⟩)))))

/-- **Soundness and completeness of the executable Earley recognizer**: `recognize` accepts
`w` iff `w ∈ g.language`, for any context-free grammar `g` presented by `rules`. -/
theorem recognize_eq_true_iff {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules)
    (w : List T) :
    recognize rules g.initial w = true ↔ w ∈ g.language := by
  rw [recognize, List.any_eq_true, ← derives_recognizes_iff]
  refine exists_congr fun it => ?_
  simp only [mem_chart_iff hrules, IsGoalItem, decide_eq_true_eq]

/-- Computable decidability of membership in `g.language`, given a rule list matching `g.rules`. -/
@[instance_reducible] def decidableMemLanguage {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (rules : List (ContextFreeRule T g.NT)) (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules) :
    DecidablePred (· ∈ g.language) :=
  fun w => decidable_of_iff _ (recognize_eq_true_iff hrules w)

/-- Compatibility with `Cslib.Algorithms.Lean.CYK.cyk`: on any Chomsky normal form grammar `G`,
translating `G`'s rules to context-free rules and running `recognize` agrees with CYK on
every input word `w`. -/
theorem recognize_cnf_eq_cyk (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (w : List T) :
    recognize
        (G.rules.map ChomskyNormalFormRule.toContextFreeRule ++
          if G.nilRule then [⟨G.initial, []⟩] else [])
        G.initial w =
      CYK.cyk G w := by
  have hrules : ∀ r, r ∈ G.rules.map ChomskyNormalFormRule.toContextFreeRule ++
      (if G.nilRule then [⟨G.initial, []⟩] else []) ↔ r ∈ G.toCFG.rules := by
    intro r
    rw [ChomskyNormalFormGrammar.mem_toCFG_rules, List.mem_append, List.mem_map]
    split_ifs with h <;> simp [h]
  rw [Bool.eq_iff_iff, recognize_eq_true_iff hrules, CYK.cyk_eq_true_iff]

end Verification

/-! ### Checked nullable, left-recursive, and boundary witnesses -/

section Examples

/-- Nullable (`ε`-production) grammar `S → ε | true S false` (`aⁿ bⁿ`): executable recognition
of empty, balanced, and unbalanced words. -/
private example :
    let rules : List (ContextFreeRule Bool Unit) :=
      [⟨(), []⟩, ⟨(), [.terminal true, .nonterminal (), .terminal false]⟩]
    recognize rules () [] = true ∧
      recognize rules () [true, false] = true ∧
      recognize rules () [true, true, false, false] = true ∧
      recognize rules () [true, false, false] = false := by
  decide

/-- Direct left-recursive and nullable grammar `S → S true | A`, `A → ε | false`
(generating `b? a*`): exercises both left recursion and nullable productions together. -/
private example :
    let rules : List (ContextFreeRule Bool Bool) :=
      [ ⟨true, [.nonterminal true, .terminal true]⟩,
        ⟨true, [.nonterminal false]⟩,
        ⟨false, []⟩,
        ⟨false, [.terminal false]⟩ ]
    recognize rules true [] = true ∧
      recognize rules true [true, true] = true ∧
      recognize rules true [false, true, true] = true ∧
      recognize rules true [false, false] = false := by
  decide

/-- Mutual left-recursion with a unit cycle and nullable branch (`S → A true | false`,
`A → S | ε`): verifies termination and exact recognition on both accepted and rejected words. -/
private example :
    let rules : List (ContextFreeRule Bool Bool) :=
      [ ⟨true, [.nonterminal false, .terminal true]⟩,
        ⟨true, [.terminal false]⟩,
        ⟨false, [.nonterminal true]⟩,
        ⟨false, []⟩ ]
    recognize rules true [true] = true ∧
      recognize rules true [false, true, true] = true ∧
      recognize rules true [] = false := by
  decide

/-- Boundary witness: a grammar with no rules rejects even the empty word. -/
private example :
    recognize ([] : List (ContextFreeRule Bool Unit)) () [] = false := by
  decide

end Examples

end Cslib.Algorithms.Lean.Earley
