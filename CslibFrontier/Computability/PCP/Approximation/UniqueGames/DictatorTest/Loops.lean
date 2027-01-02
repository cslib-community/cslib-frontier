/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.DictatorTest.Soundness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Self-loop preprocessing and explicit low-value Unique Games

Supports [O'Donnell, Theorem 7.40, p. 192][ODonnell2014] under the library's
`Cslib.Complexity.UniqueGamesConjecture` (whose graphs may contain self-loops):

1. **Explicit loopless low-value Unique Game (`bipartiteCyclicUG`):** a 2-vertex graph on alphabet
   `Fin q₀` with all `q₀` cyclic shifts `i ↦ i + k` from `0` to `1`. Every labeling satisfies at
   most one edge (`one_sub_unsatVal_bipartiteCyclicUG_le`), providing a concrete low-value CSP
   no-instance under `ugReduce` for the `L = 0` and high-unsatisfiable-loop branches.
2. **Exact self-loop preprocessing (`loopEdges`, `nonLoopEdges`, `optLoopCount`, `looplessPart`):**
   computes the exact maximum number of simultaneously satisfiable self-loop edges in a Unique Game
   and bounds the value of `looplessPart g` when at most half the edges are self-loops
   (`optLoopCount_div_le_one_sub_unsatVal`, `loopUnsat_div_le_unsatVal`,
   `unsatVal_looplessPart_bounds`).

## Main definitions

* `Cslib.Complexity.UniqueGames.bipartiteCyclicUG`: loopless 2-vertex cyclic-shift Unique Game.
* `Cslib.Complexity.UniqueGames.loopEdges`, `Cslib.Complexity.UniqueGames.nonLoopEdges`,
  `Cslib.Complexity.UniqueGames.loopVerts`, `Cslib.Complexity.UniqueGames.optLoopCountAt`,
  `Cslib.Complexity.UniqueGames.optLoopCount`, `Cslib.Complexity.UniqueGames.looplessPart`:
  executable self-loop partition and exact self-loop optimum count.

## Main results

* `Cslib.Complexity.UniqueGames.one_sub_unsatVal_bipartiteCyclicUG_le`: `bipartiteCyclicUG q₀`
  has value at most `1 / q₀`.
* `Cslib.Complexity.UniqueGames.optLoopCount_div_le_one_sub_unsatVal`,
  `Cslib.Complexity.UniqueGames.loopUnsat_div_le_unsatVal`: exact loop-count bounds on graph value.
* `Cslib.Complexity.UniqueGames.unsatVal_looplessPart_bounds`: dropping self-loops when at most
  half of edges are self-loops loses at most a factor of `2` in both `unsatVal` and `1 - unsatVal`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.4 Theorem 7.40 (p. 192)][ODonnell2014]
* [S. Khot, *On the power of unique 2-prover 1-round games*][Khot2002]
-/

public section

namespace Cslib.Complexity.UniqueGames

open Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity

/-! ### Explicit loopless low-value Unique Game -/

/-- Explicit loopless 2-vertex Unique Game on alphabet `Fin q₀` whose `q₀` parallel edges carry all
cyclic shifts `i ↦ i + k` from vertex `0` to vertex `1`. Every labeling satisfies at most 1 edge,
so its value is at most `1 / q₀`. -/
@[expose] def bipartiteCyclicUG (q₀ : ℕ) : Graph (Fin q₀ → Fin q₀) :=
  { vertices := 2
    edges := (List.finRange q₀).map fun k => ⟨0, 1, fun i => i + k⟩ }

private theorem fin_add_eq_iff {q₀ : ℕ} (a k b : Fin q₀) : a + k = b ↔ k = b - a := by
  have : NeZero q₀ := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)⟩
  constructor
  · intro h
    have h1 := congrArg (fun x => x - a) h
    simpa [add_comm, add_sub_cancel_right] using h1
  · intro h
    rw [h, add_comm, sub_add_cancel]

/-- `bipartiteCyclicUG q₀` is a Unique Game. -/
theorem isUniqueGame_bipartiteCyclicUG (q₀ : ℕ) : IsUniqueGame (bipartiteCyclicUG q₀) := by
  intro e he
  simp only [bipartiteCyclicUG, List.mem_map] at he
  rcases he with ⟨k, _, rfl⟩
  have : NeZero q₀ := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)⟩
  exact (Equiv.addRight k).bijective

/-- `bipartiteCyclicUG q₀` is loopless. -/
theorem loopless_bipartiteCyclicUG (q₀ : ℕ) :
    ∀ e ∈ (bipartiteCyclicUG q₀).edges, e.src ≠ e.dst := by
  intro e he
  simp only [bipartiteCyclicUG, List.mem_map] at he
  rcases he with ⟨_, _, rfl⟩
  simp

/-- For `0 < q₀`, `bipartiteCyclicUG q₀` has nonempty edge list. -/
theorem edges_ne_nil_bipartiteCyclicUG {q₀ : ℕ} (hq₀ : 0 < q₀) :
    (bipartiteCyclicUG q₀).edges ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [bipartiteCyclicUG] at this
  omega

private theorem countP_add_countP_not {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  simpa [Bool.not_eq_true'] using (List.length_eq_countP_add_countP (l := l) p).symm

/-- Every labeling of `bipartiteCyclicUG q₀` satisfies at most a `1 / q₀` fraction of edges. -/
theorem one_sub_unsatVal_bipartiteCyclicUG_le {q₀ : ℕ} (hq₀ : 0 < q₀) :
    1 - ((bipartiteCyclicUG q₀).toGraph permutationEval).unsatVal ≤ 1 / (q₀ : ℝ) := by
  have : Nonempty (Fin q₀) := ⟨⟨0, hq₀⟩⟩
  obtain ⟨σ, hσ⟩ := ((bipartiteCyclicUG q₀).toGraph permutationEval).exists_unsatFrac_eq_unsatVal
  rw [← hσ, unsatFrac_eq_countP_div σ]
  have hlen : (bipartiteCyclicUG q₀).edges.length = q₀ := by simp [bipartiteCyclicUG]
  have hcomp := countP_add_countP_not (bipartiteCyclicUG q₀).edges
    (fun e => decide (e.constraint (σ e.src) = σ e.dst))
  have hsat_le : (bipartiteCyclicUG q₀).edges.countP
      (fun e => decide (e.constraint (σ e.src) = σ e.dst)) ≤ 1 := by
    rw [bipartiteCyclicUG, List.countP_map]
    have hpred : (fun e : Edge (Fin q₀ → Fin q₀) => decide (e.constraint (σ e.src) = σ e.dst)) ∘
        (fun k : Fin q₀ => Edge.mk 0 1 fun i => i + k) =
        fun k : Fin q₀ => k == σ 1 - σ 0 := by
      funext k
      simp only [Function.comp_def]
      by_cases h : σ 0 + k = σ 1
      · have hk : k = σ 1 - σ 0 := (fin_add_eq_iff (σ 0) k (σ 1)).1 h
        rw [decide_eq_true h, beq_iff_eq.2 hk]
      · have hk : k ≠ σ 1 - σ 0 := fun hk => h ((fin_add_eq_iff (σ 0) k (σ 1)).2 hk)
        rw [decide_eq_false h, beq_eq_false_iff_ne.2 hk]
    rw [hpred, ← List.count_eq_countP']
    exact List.nodup_iff_count_le_one.1 (List.nodup_finRange q₀) (σ 1 - σ 0)
  have hqpos : (0 : ℝ) < q₀ := Nat.cast_pos.2 hq₀
  have hsatR : ((bipartiteCyclicUG q₀).edges.countP
      (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) ≤ 1 := by exact_mod_cast hsat_le
  have hcompR : ((bipartiteCyclicUG q₀).edges.countP
      (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) +
      ((bipartiteCyclicUG q₀).edges.countP
        (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) = q₀ := by
    exact_mod_cast (hlen ▸ hcomp)
  rw [hlen]
  have h1 : 1 - ((bipartiteCyclicUG q₀).edges.countP
      (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) / q₀ =
      ((bipartiteCyclicUG q₀).edges.countP
        (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) / q₀ := by
    field_simp [hqpos.ne']; linarith
  rw [h1]
  exact div_le_div_of_nonneg_right hsatR hqpos.le

/-! ### Self-loop preprocessing -/

/-- Self-loop edges of `g`. -/
@[expose] def loopEdges {q : ℕ} (g : Graph (Fin q → Fin q)) : List (Edge (Fin q → Fin q)) :=
  g.edges.filter fun e => decide (e.src = e.dst)

/-- Non-self-loop edges of `g`. -/
@[expose] def nonLoopEdges {q : ℕ} (g : Graph (Fin q → Fin q)) : List (Edge (Fin q → Fin q)) :=
  g.edges.filter fun e => !decide (e.src = e.dst)

/-- Deduplicated vertices that carry at least one self-loop. -/
@[expose] def loopVerts {q : ℕ} (g : Graph (Fin q → Fin q)) : List ℕ :=
  ((loopEdges g).map Edge.src).dedup

/-- Exact maximum number of self-loop edges simultaneously satisfiable at vertex `u`. -/
@[expose] def optLoopCountAt {q : ℕ} (g : Graph (Fin q → Fin q)) (u : ℕ) : ℕ :=
  ((List.finRange q).map fun a =>
    (loopEdges g).countP fun e => decide (e.src = u ∧ e.constraint a = a)).foldr max 0

/-- Exact maximum number of self-loop edges simultaneously satisfiable across `g`. -/
@[expose] def optLoopCount {q : ℕ} (g : Graph (Fin q → Fin q)) : ℕ :=
  ((loopVerts g).map (optLoopCountAt g)).sum

/-- Subgraph of `g` obtained by dropping all self-loop edges. -/
@[expose] def looplessPart {q : ℕ} (g : Graph (Fin q → Fin q)) : Graph (Fin q → Fin q) :=
  ⟨g.vertices, nonLoopEdges g⟩

/-- `looplessPart g` preserves `IsUniqueGame`. -/
theorem isUniqueGame_looplessPart {q : ℕ} {g : Graph (Fin q → Fin q)} (hg : IsUniqueGame g) :
    IsUniqueGame (looplessPart g) := fun e he => hg e (List.mem_filter.1 he).1

/-- `looplessPart g` has no self-loops. -/
theorem loopless_looplessPart {q : ℕ} (g : Graph (Fin q → Fin q)) :
    ∀ e ∈ (looplessPart g).edges, e.src ≠ e.dst := fun e he => by
  have h := (List.mem_filter.1 he).2
  simpa using h

/-- The self-loop and non-loop edge counts partition `g.edges.length`. -/
theorem length_loopEdges_add_nonLoopEdges {q : ℕ} (g : Graph (Fin q → Fin q)) :
    (loopEdges g).length + (nonLoopEdges g).length = g.edges.length := by
  simp only [loopEdges, nonLoopEdges, ← List.countP_eq_length_filter]
  exact countP_add_countP_not g.edges (fun e => decide (e.src = e.dst))

private theorem le_foldr_max_zero (l : List ℕ) {n : ℕ} (hn : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hn
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hn with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem exists_mem_eq_foldr_max_zero {l : List ℕ} (hl : l ≠ []) :
    ∃ n ∈ l, n = l.foldr max 0 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, by simp⟩
    | cons b bs =>
      obtain ⟨m, hm, hmeq⟩ := ih (List.cons_ne_nil b bs)
      by_cases h : a ≤ (b :: bs).foldr max 0
      · exact ⟨m, List.mem_cons_of_mem a hm, by rw [List.foldr_cons, hmeq, max_eq_right h]⟩
      · exact ⟨a, List.mem_cons_self, by rw [List.foldr_cons, max_eq_left (le_of_not_ge h)]⟩

/-- `optLoopCount g ≤ (loopEdges g).length`. -/
theorem optLoopCount_le_length_loopEdges {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q)) :
    optLoopCount g ≤ (loopEdges g).length := by
  have hle : ∀ u ∈ loopVerts g,
      optLoopCountAt g u ≤ ((loopEdges g).filter fun e => decide (e.src = u)).length := by
    intro u _
    have hne : ((List.finRange q).map fun a =>
        (loopEdges g).countP fun e => decide (e.src = u ∧ e.constraint a = a)) ≠ [] := by
      simp [List.finRange_eq_nil_iff, hq.ne']
    obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_foldr_max_zero hne
    rw [optLoopCountAt, ← hmeq]
    rcases List.mem_map.1 hm with ⟨a, _, rfl⟩
    rw [← List.countP_eq_length_filter]
    exact List.countP_mono_left fun e _ he => by simpa using (of_decide_eq_true he).1
  have hsum_le : optLoopCount g ≤
      ((loopVerts g).map fun u => ((loopEdges g).filter fun e => decide (e.src = u)).length).sum :=
    List.sum_le_sum hle
  have hpart := sum_filter_partition (f := fun _ => (1 : ℕ)) (loopVerts g) (loopEdges g)
    (List.nodup_dedup _) fun e he => List.mem_dedup.2 (List.mem_map.2 ⟨e, he, rfl⟩)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hpart
  exact hsum_le.trans_eq hpart

/-- Some labeling satisfies at least `optLoopCount g` edges of `g`. -/
theorem optLoopCount_div_le_one_sub_unsatVal {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hem : g.edges ≠ []) :
    (optLoopCount g : ℝ) / g.edges.length ≤ 1 - (g.toGraph permutationEval).unsatVal := by
  classical
  have hpick : ∀ u : ℕ, ∃ a : Fin q,
      (loopEdges g).countP (fun e => decide (e.src = u ∧ e.constraint a = a)) =
        optLoopCountAt g u := by
    intro u
    have hne : ((List.finRange q).map fun a =>
        (loopEdges g).countP fun e => decide (e.src = u ∧ e.constraint a = a)) ≠ [] := by
      simp [List.finRange_eq_nil_iff, hq.ne']
    obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_foldr_max_zero hne
    rcases List.mem_map.1 hm with ⟨a, _, rfl⟩
    exact ⟨a, hmeq⟩
  let σ : ℕ → Fin q := fun u => (hpick u).choose
  have hσ_loop : optLoopCount g ≤
      (loopEdges g).countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) := by
    have hpart := sum_filter_partition
      (f := fun e => if e.constraint (σ e.src) = σ e.dst then (1 : ℕ) else 0)
      (loopVerts g) (loopEdges g) (List.nodup_dedup _)
      fun e he => List.mem_dedup.2 (List.mem_map.2 ⟨e, he, rfl⟩)
    have hcount_sum : ∀ l : List (Edge (Fin q → Fin q)),
        (l.map fun e => if e.constraint (σ e.src) = σ e.dst then (1 : ℕ) else 0).sum =
        l.countP fun e => decide (e.constraint (σ e.src) = σ e.dst) := by
      intro l; induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        by_cases h : e.constraint (σ e.src) = σ e.dst <;> simp [h, add_comm]
    rw [← hcount_sum, ← hpart]
    refine List.sum_le_sum fun u _ => ?_
    rw [← (hpick u).choose_spec, hcount_sum, List.countP_filter]
    refine List.countP_mono_left fun e he hcond => ?_
    have hloop : e.src = e.dst := by simpa using (List.mem_filter.1 he).2
    have ⟨hsrc, hfix⟩ := of_decide_eq_true hcond
    simp [hsrc, ← hloop, hfix, σ]
  have hsat_ge : optLoopCount g ≤
      g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) := by
    refine hσ_loop.trans ?_
    rw [loopEdges, List.countP_filter]
    exact List.countP_mono_left fun e _ he => (Bool.and_eq_true_iff.1 he).1
  have hpos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hem)
  have hcompR : (g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) +
      (g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) =
      g.edges.length := by
    exact_mod_cast countP_add_countP_not g.edges
      (fun e => decide (e.constraint (σ e.src) = σ e.dst))
  have hfrac : (optLoopCount g : ℝ) / g.edges.length ≤
      1 - (g.toGraph permutationEval).unsatFrac σ := by
    rw [unsatFrac_eq_countP_div σ]
    have hsatR : (optLoopCount g : ℝ) ≤
        (g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) := by
      exact_mod_cast hsat_ge
    have h1 : 1 - (g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) /
        g.edges.length =
        (g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) /
          g.edges.length := by
      field_simp [hpos.ne']; linarith
    rw [h1]
    exact div_le_div_of_nonneg_right hsatR hpos.le
  linarith [ConstraintGraph.unsatVal_le (g.toGraph permutationEval) σ]

/-- Every labeling violates at least `(loopEdges g).length - optLoopCount g` edges of `g`. -/
theorem loopUnsat_div_le_unsatVal {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hem : g.edges ≠ []) :
    (((loopEdges g).length - optLoopCount g : ℕ) : ℝ) / g.edges.length ≤
      (g.toGraph permutationEval).unsatVal := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨σ, hσ⟩ := (g.toGraph permutationEval).exists_unsatFrac_eq_unsatVal
  rw [← hσ, unsatFrac_eq_countP_div σ]
  have hloop_sat : (loopEdges g).countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) ≤
      optLoopCount g := by
    have hpart := sum_filter_partition
      (f := fun e => if e.constraint (σ e.src) = σ e.dst then (1 : ℕ) else 0)
      (loopVerts g) (loopEdges g) (List.nodup_dedup _)
      fun e he => List.mem_dedup.2 (List.mem_map.2 ⟨e, he, rfl⟩)
    have hcount_sum : ∀ l : List (Edge (Fin q → Fin q)),
        (l.map fun e => if e.constraint (σ e.src) = σ e.dst then (1 : ℕ) else 0).sum =
        l.countP fun e => decide (e.constraint (σ e.src) = σ e.dst) := by
      intro l; induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        by_cases h : e.constraint (σ e.src) = σ e.dst <;> simp [h, add_comm]
    rw [← hcount_sum, ← hpart]
    refine List.sum_le_sum fun u _ => ?_
    rw [hcount_sum, List.countP_filter]
    refine le_trans ?_ (le_foldr_max_zero _ (List.mem_map.2 ⟨σ u, List.mem_finRange (σ u), rfl⟩))
    refine List.countP_mono_left fun e he hcond => ?_
    have hloop : e.src = e.dst := by simpa using (List.mem_filter.1 he).2
    rcases Bool.and_eq_true_iff.1 hcond with ⟨hsat, hsrc⟩
    have hsrc' : e.src = u := of_decide_eq_true hsrc
    have hsat' : e.constraint (σ e.src) = σ e.dst := of_decide_eq_true hsat
    rw [← hloop, hsrc'] at hsat'
    simp [hsrc', hsat']
  have hcomp := countP_add_countP_not (loopEdges g)
    (fun e => decide (e.constraint (σ e.src) = σ e.dst))
  have hunsat_ge : (loopEdges g).length - optLoopCount g ≤
      g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) := by
    have hsub : (loopEdges g).countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) ≤
        g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) := by
      rw [loopEdges, List.countP_filter]
      exact List.countP_mono_left fun e _ he => (Bool.and_eq_true_iff.1 he).1
    omega
  have hpos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hem)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hunsat_ge) hpos.le

/-- When at most half the edges of `g` are self-loops, `looplessPart g` has nonempty edges,
`unsatVal(looplessPart g) ≤ 2 * unsatVal(g)`, and
`1 - unsatVal(looplessPart g) ≤ 2 * (1 - unsatVal(g))`. -/
theorem unsatVal_looplessPart_bounds {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hem : g.edges ≠ []) (hhalf : 2 * (loopEdges g).length ≤ g.edges.length) :
    (looplessPart g).edges ≠ [] ∧
      ((looplessPart g).toGraph permutationEval).unsatVal ≤
        2 * (g.toGraph permutationEval).unsatVal ∧
      1 - ((looplessPart g).toGraph permutationEval).unsatVal ≤
        2 * (1 - (g.toGraph permutationEval).unsatVal) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hpart := length_loopEdges_add_nonLoopEdges g
  have hmpos : 0 < g.edges.length := List.length_pos_of_ne_nil hem
  have hN_ge : g.edges.length ≤ 2 * (nonLoopEdges g).length := by omega
  have hN_ne : (looplessPart g).edges ≠ [] := by
    intro hnil
    have h0 : (nonLoopEdges g).length = 0 := by simpa [looplessPart] using congrArg List.length hnil
    omega
  have hNpos : (0 : ℝ) < (nonLoopEdges g).length := Nat.cast_pos.2 (by omega)
  have hmposR : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 hmpos
  have hN_geR : (g.edges.length : ℝ) ≤ 2 * (nonLoopEdges g).length := by exact_mod_cast hN_ge
  refine ⟨hN_ne, ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := (g.toGraph permutationEval).exists_unsatFrac_eq_unsatVal
    refine (ConstraintGraph.unsatVal_le _ σ).trans ?_
    rw [← hσ, unsatFrac_eq_countP_div σ, unsatFrac_eq_countP_div σ]
    have hsub : (nonLoopEdges g).countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) ≤
        g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) := by
      rw [nonLoopEdges, List.countP_filter]
      exact List.countP_mono_left fun e _ he => (Bool.and_eq_true_iff.1 he).1
    have hsubR : ((nonLoopEdges g).countP
        (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) ≤
        (g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) := by
      exact_mod_cast hsub
    simp only [looplessPart]
    rw [mul_div_assoc', div_le_div_iff₀ hNpos hmposR]
    nlinarith [Nat.cast_nonneg (α := ℝ)
      ((nonLoopEdges g).countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)))]
  · obtain ⟨σ, hσ⟩ := ((looplessPart g).toGraph permutationEval).exists_unsatFrac_eq_unsatVal
    have hle := ConstraintGraph.unsatVal_le (g.toGraph permutationEval) σ
    rw [← hσ, unsatFrac_eq_countP_div σ]
    have hsat_sub : (nonLoopEdges g).countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) ≤
        g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) := by
      rw [nonLoopEdges, List.countP_filter]
      exact List.countP_mono_left fun e _ he => (Bool.and_eq_true_iff.1 he).1
    have hcompN : ((nonLoopEdges g).countP
        (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) +
        ((nonLoopEdges g).countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) =
        (nonLoopEdges g).length := by
      exact_mod_cast countP_add_countP_not (nonLoopEdges g)
        (fun e => decide (e.constraint (σ e.src) = σ e.dst))
    have hcompG : (g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) +
        (g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) =
        g.edges.length := by
      exact_mod_cast countP_add_countP_not g.edges
        (fun e => decide (e.constraint (σ e.src) = σ e.dst))
    have h1N : 1 - ((nonLoopEdges g).countP
        (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) / (nonLoopEdges g).length =
        ((nonLoopEdges g).countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) /
          (nonLoopEdges g).length := by field_simp [hNpos.ne']; linarith
    have h1G : 1 - (g.toGraph permutationEval).unsatFrac σ =
        (g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) /
          g.edges.length := by
      rw [unsatFrac_eq_countP_div σ]; field_simp [hmposR.ne']; linarith
    have hsatR : ((nonLoopEdges g).countP
        (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) ≤
        (g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) := by
      exact_mod_cast hsat_sub
    simp only [looplessPart]
    rw [h1N]
    have hstep : ((nonLoopEdges g).countP
        (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) / (nonLoopEdges g).length ≤
        2 * (1 - (g.toGraph permutationEval).unsatFrac σ) := by
      rw [h1G, mul_div_assoc', div_le_div_iff₀ hNpos hmposR]
      nlinarith [Nat.cast_nonneg (α := ℝ)
        ((nonLoopEdges g).countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)))]
    linarith

end Cslib.Complexity.UniqueGames
