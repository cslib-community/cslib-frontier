/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame

/-!
# Kruskal's Minimum Spanning Forest Algorithm on the Word RAM

This module implements Kruskal's greedy minimum spanning forest and minimum spanning tree algorithm
([Kruskal1956]; [CLRS2009], Section 23.2, `MST-KRUSKAL`) as a deterministic program on
`Cslib.WordRAM.Basis.standard`, charging every memory load, store, address calculation, edge-weight
comparison, parent-pointer traversal, union-by-rank update, loop test, and final `halt`.

Given a weighted undirected multigraph `es : List (WeightedEdge n ℕ)` (`m = es.length`) encoded in
standard Word-RAM input layout `State.init (encode es)` (`[n, m, u₀, v₀, w₀, …]`):

1. **Stable edge sort.** The program copies the `m` edge weights into a key array and runs the
   stable key-indexed merge sort `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`, producing an
   index permutation `perm` with `perm.filterMap (es[·]?) = sortEdges es`
   (`Cslib.Algorithms.WordRAM.MergeSort.filterMap_getElem?_eq_mergeSort`). The edge triples are not
   moved: the scan reads edge `perm[s]` at step `s`.
2. **Union-by-rank disjoint-set forest.** The program initializes `parent[0..n)` and `rank[0..n)`
   and scans the edges in sorted order. Each `findRoot` follows at most `⌊log₂ n⌋` parent
   pointers, because ranks strictly increase along parent pointers and `2 ^ rank[r]` is at most the
   size of the class of a root `r` ([CLRS2009], Lemma 21.4 for union by rank). An edge whose
   endpoints have distinct roots is appended to the output and its roots are linked by rank.

Consequently `kruskalProgram` outputs `encodeEdges (kruskalEdges es)` via
`Cslib.WordRAM.ExecutesList` within
`52 * m * ⌈log₂ m⌉ + 16 * m * ⌊log₂ n⌋ + 69 * m + 7 * n + 34` instructions at any word width `w`
satisfying `Fits w (9 * m + 2 * n + 4)` (note that `InputFits w (encode es)` for `Data.Bounded w` /
`Runs.bounded_init` additionally requires `∀ e ∈ es, Fits w e.weight`, as witnessed by
`inputFits_encode`), so the pure spanning-forest, minimum-spanning-tree, and `SimpleGraph`
theorems of `CslibFrontier.Algorithms.Lean.Kruskal.Basic` and
`CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph` apply to its output.

## Main definitions

* `Cslib.Algorithms.WordRAM.Kruskal.encodeEdges`: flat stride-3 `[u₀, v₀, w₀, …]` encoding of an
  edge list `List (WeightedEdge n ℕ)`.
* `Cslib.Algorithms.WordRAM.Kruskal.encode`: Word-RAM input encoding
  `n :: es.length :: encodeEdges es`.
* `Cslib.Algorithms.WordRAM.Kruskal.Reg.out`: output register of the 26-register program.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalCode`, `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram`:
  structured and compiled Word-RAM Kruskal programs.

## Main results

* `Cslib.Algorithms.WordRAM.Kruskal.encodeEdges_injective`: `encodeEdges` is injective for every
  `n`.
* `Cslib.Algorithms.WordRAM.Kruskal.inputFits_encode`: sufficient word-width condition for
  `InputFits w (encode es)`.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalCode_exec`: structured specification, including
  preservation of the input words.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram_spec`: Word-RAM `ExecutesList` specification and
  `O(m log m + m log n + n)` instruction bound computing `encodeEdges (kruskalEdges es)`, a
  minimum-weight spanning forest.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram_graphEdges_spec`: `SimpleGraph (Fin n)`
  specialization computing `encodeEdges (kruskalGraph G wt)` in terms of `|E| = G.edgeFinset.card`.

## References

* [J. B. Kruskal, Jr., *On the Shortest Spanning Subtree of a Graph and the Traveling Salesman
  Problem*][Kruskal1956]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapters 21 and 23][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.Kruskal

open Cslib.WordRAM
open Cslib.DataStructure.DisjointSet
open Cslib.Algorithms.Lean.Kruskal

/-! ## Edge-List Encoding and Injectivity -/

/-- Flat stride-3 word encoding `[u₀, v₀, w₀, …]` of a weighted edge list on `Fin n`. -/
@[expose] def encodeEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) : List ℕ :=
  es.flatMap fun e => [e.u.val, e.v.val, e.weight]

/-- Word-RAM input encoding `[n, es.length, u₀, v₀, w₀, …]` of a weighted multigraph on `Fin n`. -/
@[expose] def encode {n : ℕ} (es : List (WeightedEdge n ℕ)) : List ℕ :=
  n :: es.length :: encodeEdges es

@[simp]
theorem encodeEdges_nil {n : ℕ} : encodeEdges ([] : List (WeightedEdge n ℕ)) = [] := rfl

@[simp]
theorem encodeEdges_cons {n : ℕ} (e : WeightedEdge n ℕ) (es : List (WeightedEdge n ℕ)) :
    encodeEdges (e :: es) = e.u.val :: e.v.val :: e.weight :: encodeEdges es := rfl

@[simp]
theorem encodeEdges_append {n : ℕ} (es₁ es₂ : List (WeightedEdge n ℕ)) :
    encodeEdges (es₁ ++ es₂) = encodeEdges es₁ ++ encodeEdges es₂ := by
  simp [encodeEdges, List.flatMap_append]

@[simp]
theorem length_encodeEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    (encodeEdges es).length = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons _ es ih => simp only [encodeEdges_cons, List.length_cons, ih]; omega

@[simp]
theorem length_encode {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    (encode es).length = 3 * es.length + 2 := by
  simp only [encode, List.length_cons, length_encodeEdges]

/-- `encodeEdges` is injective for every vertex count `n`. -/
theorem encodeEdges_injective (n : ℕ) : Function.Injective (encodeEdges (n := n)) := by
  intro es₁ es₂ h
  induction es₁ generalizing es₂ with
  | nil => cases es₂ <;> simp_all
  | cons e₁ tl₁ ih =>
    rcases es₂ with _ | ⟨⟨_, _, _⟩, tl₂⟩
    · simp at h
    · rcases e₁ with ⟨_, _, _⟩
      simp only [encodeEdges_cons, List.cons.injEq, Fin.val_inj] at h
      obtain ⟨rfl, rfl, rfl, htl⟩ := h
      exact congrArg _ (ih htl)

/-- Word-width admissibility for `encode es`: when workspace addresses and edge weights fit in `w`
bits, every word of `encode es` (and its total length) fits in `w` bits. -/
theorem inputFits_encode {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hmem : Fits w (9 * es.length + 2 * n + 4))
    (hw : ∀ e ∈ es, Fits w e.weight) :
    InputFits w (encode es) := by
  refine ⟨hmem.of_le (by simp only [length_encode]; omega), fun x hx => ?_⟩
  simp only [encode, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · exact hmem.of_le (by omega)
  · exact hmem.of_le (by omega)
  · simp only [encodeEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨e, he, rfl | rfl | rfl⟩
    · exact hmem.of_le (by have := e.u.isLt; omega)
    · exact hmem.of_le (by have := e.v.isLt; omega)
    · exact hw e he

/-! ## Stride-3 Edge Memory -/

/-- Memory `mem` stores `es` in stride-3 `(u, v, weight)` layout starting at `base`. -/
@[expose] def HoldsEdges {n : ℕ} (base : ℕ) (es : List (WeightedEdge n ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < es.length) →
    mem (base + 3 * i) = es[i].u.val ∧
    mem (base + 3 * i + 1) = es[i].v.val ∧
    mem (base + 3 * i + 2) = es[i].weight

/-- Decode a stride-3 `HoldsEdges` layout from a flat `Block.HoldsList (encodeEdges es)`
layout. -/
theorem holdsEdges_of_holdsList {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {mem : ℕ → ℕ} (h : Block.HoldsList base (encodeEdges es) mem) :
    HoldsEdges base es mem := by
  induction es generalizing base with
  | nil => intro i hi; simp at hi
  | cons e tl ih =>
    rw [encodeEdges_cons] at h
    have htl : Block.HoldsList (base + 3) (encodeEdges tl) mem := fun j => by
      have hj := h.get (j.val + 1 + 1 + 1) (by simp only [List.length_cons]; omega)
      change mem (base + 3 + j.val) = (encodeEdges tl)[j.val]
      have hidx : base + 3 + j.val = base + (j.val + 1 + 1 + 1) := by omega
      exact hidx ▸ hj
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      exact ⟨by simpa using h.get 0 (by simp), by simpa using h.get 1 (by simp),
        by simpa using h.get 2 (by simp)⟩
    | succ k =>
      obtain ⟨hu, hv, hw⟩ := ih htl k (by simp only [List.length_cons] at hi; omega)
      simp only [List.getElem_cons_succ]
      exact ⟨by rwa [show base + 3 * (k + 1) = base + 3 + 3 * k by omega],
        by rwa [show base + 3 * (k + 1) + 1 = base + 3 + 3 * k + 1 by omega],
        by rwa [show base + 3 * (k + 1) + 2 = base + 3 + 3 * k + 2 by omega]⟩

/-- Convert a stride-3 `HoldsEdges` layout into a flat `Block.HoldsList (encodeEdges es)`
layout. -/
theorem holdsList_of_holdsEdges {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {mem : ℕ → ℕ} (h : HoldsEdges base es mem) :
    Block.HoldsList base (encodeEdges es) mem := by
  induction es generalizing base with
  | nil => exact Block.holdsList_nil _ _
  | cons e tl ih =>
    obtain ⟨hu, hv, hw⟩ := h 0 (by simp)
    have htl : HoldsEdges (base + 3) tl mem := fun k hk => by
      obtain ⟨u_k, v_k, w_k⟩ := h (k + 1) (by simp only [List.length_cons]; omega)
      exact ⟨by rwa [show base + 3 + 3 * k = base + 3 * (k + 1) by omega],
        by rwa [show base + 3 + 3 * k + 1 = base + 3 * (k + 1) + 1 by omega],
        by rwa [show base + 3 + 3 * k + 2 = base + 3 * (k + 1) + 2 by omega]⟩
    have ih_tl := ih htl
    intro j
    change mem (base + j.val) = (encodeEdges (e :: tl))[j.val]
    rcases j with ⟨_ | _ | _ | k, hj⟩
    · simpa using hu
    · simpa using hv
    · simpa using hw
    · have hk : k < (encodeEdges tl).length := by
        simp only [encodeEdges_cons, List.length_cons] at hj; omega
      have hget := ih_tl.get k hk
      rw [show base + (k + 3) = base + 3 + k by omega]
      simpa [encodeEdges_cons] using hget

/-- Framing lemma for `HoldsEdges` over `[base, base + 3 * es.length)`. -/
theorem holdsEdges_frame {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {m₀ m₁ : ℕ → ℕ} (h : HoldsEdges base es m₀)
    (heq : ∀ a, base ≤ a → a < base + 3 * es.length → m₁ a = m₀ a) :
    HoldsEdges base es m₁ := fun i hi => by
  obtain ⟨hu, hv, hw⟩ := h i hi
  exact ⟨(heq _ (by omega) (by omega)).trans hu,
    (heq _ (by omega) (by omega)).trans hv,
    (heq _ (by omega) (by omega)).trans hw⟩

/-- `Data.init (encode es)` stores `es` in stride-3 `HoldsEdges` layout starting at address
`3`. -/
theorem holdsEdges_init {r n : ℕ} (es : List (WeightedEdge n ℕ)) :
    HoldsEdges 3 es (Data.init (r := r) (encode es)).mem := by
  have hall : Block.HoldsList 1 (encode es) (Data.init (r := r) (encode es)).mem :=
    (outputList_eq_iff.mp (outputList_init (encode es))).2
  refine holdsEdges_of_holdsList fun j => ?_
  have hj := hall.get (j.val + 1 + 1) (by
    have := j.isLt
    simp only [length_encode, length_encodeEdges] at this ⊢
    omega)
  change (Data.init (r := r) (encode es)).mem (3 + j.val) = (encodeEdges es)[j.val]
  have hidx : 3 + j.val = 1 + (j.val + 1 + 1) := by omega
  exact hidx ▸ hj

private theorem holdsEdges_append_singleton {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {e : WeightedEdge n ℕ} {m : ℕ → ℕ} (h : HoldsEdges base es m)
    (hu : m (base + 3 * es.length) = e.u.val)
    (hv : m (base + 3 * es.length + 1) = e.v.val)
    (hw : m (base + 3 * es.length + 2) = e.weight) :
    HoldsEdges base (es ++ [e]) m := fun j hj => by
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hjeq : j = es.length
  · subst hjeq
    simp [hu, hv, hw]
  · have hj_lt : j < es.length := by omega
    simpa [List.getElem_append_left hj_lt] using h j hj_lt

/-! ## Private Union-by-Rank Forest Invariant -/

private structure UFValid {n : ℕ} (p : Partition n)
    (par : Fin n → Fin n) (rnk : Fin n → ℕ) (repOf : Fin n → Fin n) : Prop where
  par_rep : ∀ x, par (repOf x) = repOf x
  rep_of_root : ∀ r, par r = r → repOf r = r
  rep_par : ∀ x, repOf (par x) = repOf x
  rnk_strict : ∀ x, par x ≠ x → rnk x < rnk (par x)
  rnk_le_rep : ∀ x, rnk x ≤ rnk (repOf x)
  two_pow_rnk : ∀ r, par r = r →
    2 ^ rnk r ≤ (Finset.univ.filter fun z : Fin n => repOf z = r).card
  rel_eq : ∀ x y : Fin n, p.rel x y = decide (repOf x = repOf y)

private theorem ufValid_discrete (n : ℕ) :
    UFValid (Partition.discrete n) id (fun _ => 0) id := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun x h => False.elim (h rfl),
    fun _ => le_rfl, fun r _ => ?_, fun x y => ?_⟩
  · have hmem : r ∈ Finset.univ.filter (fun z : Fin n => z = r) := by simp
    exact Finset.card_pos.mpr ⟨r, hmem⟩
  · exact Bool.eq_iff_iff.mpr (by simp [Partition.rel_discrete])

private theorem ufValid_rnk_le_log {n : ℕ} {p : Partition n}
    {par : Fin n → Fin n} {rnk : Fin n → ℕ} {repOf : Fin n → Fin n}
    (h : UFValid p par rnk repOf) (x : Fin n) :
    rnk x ≤ Nat.log 2 n :=
  (h.rnk_le_rep x).trans (Nat.le_log_of_pow_le Nat.one_lt_two
    ((h.two_pow_rnk (repOf x) (h.par_rep x)).trans ((Finset.card_filter_le _ _).trans (by simp))))

/-- Linking the root of `u` below the root of `v` keeps the forest fields of `UFValid`. -/
private theorem ufValid_link_forest {n : ℕ} {p : Partition n}
    {par : Fin n → Fin n} {rnk : Fin n → ℕ} {repOf : Fin n → Fin n}
    (h : UFValid p par rnk repOf) {u v : Fin n} (hneq : repOf u ≠ repOf v) :
    (∀ x, Function.update par (repOf u) (repOf v)
        (if repOf x = repOf u then repOf v else repOf x) =
      if repOf x = repOf u then repOf v else repOf x) ∧
    (∀ r, Function.update par (repOf u) (repOf v) r = r →
      (if repOf r = repOf u then repOf v else repOf r) = r) ∧
    (∀ x, (if repOf (Function.update par (repOf u) (repOf v) x) = repOf u then repOf v
        else repOf (Function.update par (repOf u) (repOf v) x)) =
      if repOf x = repOf u then repOf v else repOf x) ∧
    (∀ a b, (p.merge u v).rel a b =
      decide ((if repOf a = repOf u then repOf v else repOf a) =
        if repOf b = repOf u then repOf v else repOf b)) := by
  have hru_rep : repOf (repOf u) = repOf u := h.rep_of_root _ (h.par_rep u)
  have hrv_rep : repOf (repOf v) = repOf v := h.rep_of_root _ (h.par_rep v)
  refine ⟨fun x => ?_, fun r hr => ?_, fun x => ?_, fun a b => ?_⟩
  · by_cases hx : repOf x = repOf u
    · simp only [hx, ↓reduceIte, Function.update_of_ne hneq.symm, h.par_rep v]
    · simp only [hx, ↓reduceIte, Function.update_of_ne hx, h.par_rep x]
  · by_cases hr_u : r = repOf u
    · subst hr_u; simp only [Function.update_self] at hr; exact absurd hr.symm hneq
    · rw [Function.update_of_ne hr_u] at hr
      simp [h.rep_of_root r hr, hr_u]
  · by_cases hx : x = repOf u
    · subst hx; simp [hru_rep, hrv_rep]
    · simp only [Function.update_of_ne hx, h.rep_par x]
  · rw [Bool.eq_iff_iff, Partition.rel_merge_eq_true]
    simp only [h.rel_eq, decide_eq_true_eq]
    split_ifs <;> grind

private theorem ufValid_link_lt {n : ℕ} {p : Partition n}
    {par : Fin n → Fin n} {rnk : Fin n → ℕ} {repOf : Fin n → Fin n}
    (h : UFValid p par rnk repOf) {u v : Fin n}
    (hneq : repOf u ≠ repOf v) (hrnk : rnk (repOf u) < rnk (repOf v)) :
    UFValid (p.merge u v)
      (Function.update par (repOf u) (repOf v)) rnk
      (fun z => if repOf z = repOf u then repOf v else repOf z) := by
  obtain ⟨h1, h2, h3, h4⟩ := ufValid_link_forest h hneq
  refine ⟨h1, h2, h3, fun x hx => ?_, fun x => ?_, fun r hr => ?_, h4⟩
  · by_cases hxu : x = repOf u
    · subst hxu; simp only [Function.update_self]; exact hrnk
    · rw [Function.update_of_ne hxu] at hx ⊢
      exact h.rnk_strict x hx
  · have hle := h.rnk_le_rep x
    by_cases hx : repOf x = repOf u
    · simp only [hx, ↓reduceIte]; rw [hx] at hle; omega
    · simp only [hx, ↓reduceIte]; exact hle
  · by_cases hr_u : r = repOf u
    · subst hr_u; simp only [Function.update_self] at hr; exact absurd hr.symm hneq
    · rw [Function.update_of_ne hr_u] at hr
      refine (h.two_pow_rnk r hr).trans (Finset.card_le_card fun z hz => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simp [hz, hr_u]

private theorem ufValid_link_eq {n : ℕ} {p : Partition n}
    {par : Fin n → Fin n} {rnk : Fin n → ℕ} {repOf : Fin n → Fin n}
    (h : UFValid p par rnk repOf) {u v : Fin n}
    (hneq : repOf u ≠ repOf v) (hrnk : rnk (repOf u) = rnk (repOf v)) :
    UFValid (p.merge u v)
      (Function.update par (repOf v) (repOf u))
      (Function.update rnk (repOf u) (rnk (repOf u) + 1))
      (fun z => if repOf z = repOf v then repOf u else repOf z) := by
  let rnk' := Function.update rnk (repOf u) (rnk (repOf u) + 1)
  have hrnk_le (z : Fin n) : rnk z ≤ rnk' z := by
    by_cases hz : z = repOf u <;> simp [rnk', hz]
  have hru_par : par (repOf u) = repOf u := h.par_rep u
  obtain ⟨h1, h2, h3, h4⟩ := ufValid_link_forest h hneq.symm
  refine ⟨h1, h2, h3, fun x hx => ?_, fun x => ?_, fun r hr => ?_,
    fun a b => Partition.merge_comm p u v ▸ h4 a b⟩
  · by_cases hx_v : x = repOf v
    · subst hx_v
      simp only [Function.update_self, Function.update_of_ne hneq.symm]
      omega
    · rw [Function.update_of_ne hx_v] at hx ⊢
      have hx_ne_u : x ≠ repOf u := fun hxu => hx (hxu ▸ hru_par)
      rw [Function.update_of_ne hx_ne_u]
      exact (h.rnk_strict x hx).trans_le (hrnk_le (par x))
  · by_cases hx_u : x = repOf u
    · subst hx_u
      simp [h.rep_of_root _ hru_par, hneq]
    · rw [Function.update_of_ne hx_u]
      have hle := h.rnk_le_rep x
      by_cases hrep_v : repOf x = repOf v
      · simp only [hrep_v, ↓reduceIte, Function.update_self]
        rw [hrep_v] at hle
        omega
      · simp only [hrep_v, ↓reduceIte]
        exact hle.trans (hrnk_le (repOf x))
  · by_cases hr_v : r = repOf v
    · subst hr_v
      simp only [Function.update_self] at hr
      exact absurd hr hneq
    · rw [Function.update_of_ne hr_v] at hr
      by_cases hr_u : r = repOf u
      · subst hr_u
        rw [Function.update_self, Nat.pow_succ]
        have hcu := h.two_pow_rnk (repOf u) hru_par
        have hcv := hrnk ▸ h.two_pow_rnk (repOf v) (h.par_rep v)
        have hunion :
            (Finset.univ.filter fun z : Fin n =>
                (if repOf z = repOf v then repOf u else repOf z) = repOf u) =
              (Finset.univ.filter fun z : Fin n => repOf z = repOf u) ∪
                (Finset.univ.filter fun z : Fin n => repOf z = repOf v) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs <;> grind
        have hdisj : Disjoint
            (Finset.univ.filter fun z : Fin n => repOf z = repOf u)
            (Finset.univ.filter fun z : Fin n => repOf z = repOf v) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => hneq (h1.symm.trans h2)
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        omega
      · rw [Function.update_of_ne hr_u]
        refine (h.two_pow_rnk r hr).trans (Finset.card_le_card fun z hz => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simp [hz, hr_v]

/-! ## Register File (`Fin 26`) and Structured Sub-Programs -/

namespace Reg

private abbrev zero : Fin 26 := 0
private abbrev one : Fin 26 := 1
private abbrev three : Fin 26 := 2
private abbrev nVerts : Fin 26 := 3
private abbrev mEdges : Fin 26 := 4
private abbrev edgeBase : Fin 26 := 5
private abbrev keyBase : Fin 26 := 6
private abbrev permBase : Fin 26 := 7
private abbrev bufBase : Fin 26 := 8
private abbrev parBase : Fin 26 := 9
private abbrev rnkBase : Fin 26 := 10
/-- Output register holding the base address of the length-prefixed output edge list. -/
abbrev out : Fin 26 := 11
private abbrev ctr : Fin 26 := 12
private abbrev outWords : Fin 26 := 13
private abbrev uReg : Fin 26 := 14
private abbrev vReg : Fin 26 := 15
private abbrev wtReg : Fin 26 := 16
private abbrev ruReg : Fin 26 := 17
private abbrev rvReg : Fin 26 := 18
private abbrev flag : Fin 26 := 19
private abbrev addr : Fin 26 := 20
private abbrev tmp1 : Fin 26 := 21
private abbrev tmp2 : Fin 26 := 22

end Reg

open Reg

/-- Register bank of `MergeSort.mergeSortPerm`: its four parameter registers are `mEdges`,
`keyBase`, `permBase` and `bufBase`; its scratch registers are `ctr` through `25`. -/
private def sortMap (r : Fin 18) : Fin 26 :=
  if r.val = 0 then mEdges
  else if r.val = 1 then keyBase
  else if r.val = 2 then permBase
  else if r.val = 3 then bufBase
  else ⟨r.val + 8, by omega⟩

private theorem sortMap_injective : Function.Injective sortMap := by decide

private def kruskalSetup : Code .standard 26 := ram[
  zero ← #0;
  one ← #1;
  three ← #3;
  nVerts ← *one;
  tmp1 ← #2;
  mEdges ← *tmp1;
  edgeBase ← #3;
  tmp1 ← mEdges + mEdges;
  tmp1 ← tmp1 + mEdges;
  keyBase ← edgeBase + tmp1;
  permBase ← keyBase + mEdges;
  bufBase ← permBase + mEdges;
  parBase ← bufBase + mEdges;
  rnkBase ← parBase + nVerts;
  out ← rnkBase + nVerts ]

private def keyBody : Code .standard 26 := ram[
  tmp1 ← ctr + ctr;
  tmp1 ← tmp1 + ctr;
  addr ← edgeBase + tmp1;
  addr ← addr + one;
  addr ← addr + one;
  tmp2 ← *addr;
  addr ← keyBase + ctr;
  *addr ← tmp2;
  ctr ← ctr + one ]

private def keysCode : Code .standard 26 := ram[
  ctr ← #0;
  while ctr < mEdges do [ ⟪keyBody⟫ ] ]

private def ufInitBody : Code .standard 26 := ram[
  addr ← parBase + ctr;
  *addr ← ctr;
  addr ← rnkBase + ctr;
  *addr ← zero;
  ctr ← ctr + one ]

private def ufInitCode : Code .standard 26 := ram[
  ctr ← #0;
  while ctr < nVerts do [ ⟪ufInitBody⟫ ] ]

private def findStepBody (dst : Fin 26) : Code .standard 26 := ram[
  dst ← tmp1;
  addr ← parBase + dst;
  tmp1 ← *addr;
  if dst = tmp1 then [ flag ← #0 ] else [ flag ← #1 ] ]

private def findRoot (src dst : Fin 26) : Code .standard 26 := ram[
  dst ← src;
  addr ← parBase + dst;
  tmp1 ← *addr;
  if dst = tmp1 then [ flag ← #0 ] else [ flag ← #1 ];
  while zero < flag do [ ⟪findStepBody dst⟫ ] ]

private def emitAndUnionCode : Code .standard 26 := ram[
  if ruReg = rvReg then [
    flag ← #0
  ] else [
    addr ← out + one;
    addr ← addr + outWords;
    *addr ← uReg;
    addr ← addr + one;
    *addr ← vReg;
    addr ← addr + one;
    *addr ← wtReg;
    outWords ← outWords + three;
    addr ← rnkBase + ruReg;
    tmp1 ← *addr;
    addr ← rnkBase + rvReg;
    tmp2 ← *addr;
    if tmp1 < tmp2 then [
      addr ← parBase + ruReg;
      *addr ← rvReg
    ] else [
      addr ← parBase + rvReg;
      *addr ← ruReg;
      if tmp1 = tmp2 then [
        tmp1 ← tmp1 + one;
        addr ← rnkBase + ruReg;
        *addr ← tmp1
      ] else [
        flag ← #0
      ]
    ]
  ] ]

private def loadScanEdge : Code .standard 26 := ram[
  addr ← permBase + ctr;
  tmp1 ← *addr;
  tmp2 ← tmp1 + tmp1;
  tmp2 ← tmp2 + tmp1;
  addr ← edgeBase + tmp2;
  uReg ← *addr;
  addr ← addr + one;
  vReg ← *addr;
  addr ← addr + one;
  wtReg ← *addr ]

private def kruskalScanBody : Code .standard 26 :=
  .seq loadScanEdge
    (.seq (findRoot uReg ruReg)
      (.seq (findRoot vReg rvReg)
        (.seq emitAndUnionCode (ram[ ctr ← ctr + one ]))))

private def kruskalScanCode : Code .standard 26 := ram[
  outWords ← #0;
  ctr ← #0;
  while ctr < mEdges do [ ⟪kruskalScanBody⟫ ];
  *out ← outWords ]

/-- Structured deterministic Word-RAM Kruskal program over `Basis.standard`: setup, weight-key
extraction, stable index merge sort (`MergeSort.mergeSortPerm`), union-find initialization, and the
Kruskal scan. -/
def kruskalCode : Code .standard 26 :=
  .seq kruskalSetup
    (.seq keysCode
      (.seq (MergeSort.mergeSortPerm.rename sortMap) (.seq ufInitCode kruskalScanCode)))

/-- Compiled Word-RAM Kruskal program returning `encodeEdges (kruskalEdges es)` via
`ExecutesList`. -/
def kruskalProgram : Program .standard 26 := kruskalCode.program Reg.out

/-! ## Setup, Key Extraction, and Stable Index Sort -/

private structure KruskalRegs (n m : ℕ) (x : Data 26) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  three_eq : x.regs three = 3
  nVerts_eq : x.regs nVerts = n
  mEdges_eq : x.regs mEdges = m
  edgeBase_eq : x.regs edgeBase = 3
  keyBase_eq : x.regs keyBase = 3 + 3 * m
  permBase_eq : x.regs permBase = 3 + 4 * m
  bufBase_eq : x.regs bufBase = 3 + 5 * m
  parBase_eq : x.regs parBase = 3 + 6 * m
  rnkBase_eq : x.regs rnkBase = 3 + 6 * m + n
  out_eq : x.regs out = 3 + 6 * m + 2 * n

private theorem kruskalSetup_exec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hfit : Fits w (9 * es.length + 2 * n + 4)) :
    ∃ x₁ : Data 26, ExecWithin w kruskalSetup (Data.init (encode es)) x₁ 15 ∧
      x₁.mem = (Data.init (encode es) : Data 26).mem ∧
      KruskalRegs n es.length x₁ := by
  have hm1 : (Data.init (encode es) : Data 26).mem 1 = n := by simp [encode]
  have hm2 : (Data.init (encode es) : Data 26).mem 2 = es.length := by simp [encode]
  refine WP.exists_execWithin ?_
  wram_exec [kruskalSetup, Data.init_regs, hm1, hm2]
  refine ⟨rfl, ?_⟩
  constructor <;> wram_simp <;> omega

private theorem keys_exec {w n : ℕ} (es : List (WeightedEdge n ℕ)) (x : Data 26)
    (hregs : KruskalRegs n es.length x) (hes : HoldsEdges 3 es x.mem)
    (hfit : Fits w (3 + 4 * es.length)) :
    ∃ y : Data 26, ExecWithin w keysCode x y (11 * es.length + 3) ∧
      Modifies (Block.mk (3 + 3 * es.length) es.length).footprint x.mem y.mem ∧
      Block.HoldsList (3 + 3 * es.length) (es.map WeightedEdge.weight) y.mem := by
  let I (s : ℕ) (v : Data 26) : Prop :=
    Modifies (Block.mk (3 + 3 * es.length) es.length).footprint x.mem v.mem ∧
    ∀ j, j < s → (hj : j < es.length) → v.mem (3 + 3 * es.length + j) = es[j].weight
  refine WP.exists_execWithin ?_
  wram_exec * [keysCode]
  refine WP.loop_count (N := es.length) (T := 9) I (by decide) (by regs_frame)
    (by wram_simp [Nat.zero_le])
    ⟨Modifies.refl _ _, fun _ hj => by wram_simp at hj⟩ ?_ ?_
  · intro s hs v m hidx ⟨hmod, hkeys⟩
    wram_simp [I, Data.havoc_mem] at hidx hmod hkeys
    have hread : m (3 + (s + s + s) + 1 + 1) = es[s].weight := by
      have h3 : 3 + (s + s + s) + 1 + 1 = 3 + 3 * s + 2 := by omega
      rw [h3]
      exact (Modifies.block_iff.mp hmod _ (by dsimp only; omega)).trans (hes s hs).2.2
    wram_exec * [keyBody, hidx, hread]
    refine ⟨by wram_simp, by mem_frame, fun j hj hj' => ?_⟩
    wram_simp [Data.write_mem]
    by_cases hjeq : j = s
    · subst hjeq
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hkeys j (by omega) hj'
  · intro v m _ ⟨hmod, hkeys⟩
    wram_simp [Data.havoc_mem] at hmod hkeys ⊢
    refine ⟨by omega, hmod, fun j => ?_⟩
    have hj : j.val < es.length := by simpa using j.isLt
    change m (3 + 3 * es.length + j.val) = (es.map WeightedEdge.weight)[j.val]
    rw [List.getElem_map]
    exact hkeys j.val hj hj

private theorem getElem?_filterMap_getElem? {α : Type*} (xs : List α) :
    ∀ {perm : List ℕ} (hb : ∀ i ∈ perm, i < xs.length) {s : ℕ} (hs : s < perm.length),
      (perm.filterMap (xs[·]?))[s]? = some (xs[perm[s]]'(hb _ (List.getElem_mem hs)))
  | [], _, _, hs => absurd hs (by simp)
  | a :: as, hb, s, hs => by
    rw [List.filterMap_cons_some (List.getElem?_eq_getElem (hb a List.mem_cons_self))]
    cases s with
    | zero => rfl
    | succ k =>
      simpa using getElem?_filterMap_getElem? xs (fun i hi => hb i (List.mem_cons_of_mem a hi))
        (s := k) (by simpa using hs)

/-! ## Union-Find Initialization and `findRoot` -/

private theorem ufInit_exec {w n m : ℕ} (x : Data 26)
    (hregs : KruskalRegs n m x) (hfit : Fits w (3 + 6 * m + 2 * n + 1)) :
    ∃ y : Data 26, ExecWithin w ufInitCode x y (7 * n + 3) ∧
      Modifies (Block.mk (3 + 6 * m) (2 * n)).footprint x.mem y.mem ∧
      (∀ i : ℕ, i < n → y.mem (3 + 6 * m + i) = i) ∧
      (∀ i : ℕ, i < n → y.mem (3 + 6 * m + n + i) = 0) := by
  let I (s : ℕ) (v : Data 26) : Prop :=
    Modifies (Block.mk (3 + 6 * m) (2 * n)).footprint x.mem v.mem ∧
    (∀ i, i < s → v.mem (3 + 6 * m + i) = i) ∧
    (∀ i, i < s → v.mem (3 + 6 * m + n + i) = 0)
  refine WP.exists_execWithin ?_
  wram_exec * [ufInitCode]
  refine WP.loop_count (N := n) (T := 5) I (by decide) (by regs_frame)
    (by wram_simp [Nat.zero_le])
    ⟨Modifies.refl _ _, fun _ hi => by wram_simp at hi, fun _ hi => by wram_simp at hi⟩ ?_ ?_
  · intro s hs v m' hidx ⟨hmod, hpar, hrnk⟩
    wram_simp [I, Data.havoc_mem] at hidx hmod hpar hrnk
    wram_exec * [ufInitBody, hidx]
    refine ⟨by wram_simp, by mem_frame, fun i hi => ?_, fun i hi => ?_⟩
    · wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      by_cases hieq : i = s
      · subst hieq
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)]
        exact hpar i (by omega)
    · wram_simp [Data.write_mem]
      by_cases hieq : i = s
      · subst hieq
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hrnk i (by omega)
  · intro v m' _ hI
    wram_simp [I, Data.havoc_mem] at hI ⊢
    exact ⟨by omega, hI⟩

private structure FindInv {n : ℕ} (dst : Fin 26)
    (par repOf : Fin n → Fin n) (u : Fin n) (x_mem : ℕ → ℕ) (v : Data 26) : Prop where
  mem_eq : v.mem = x_mem
  cur_state :
    ∃ cur : Fin n,
      v.regs dst = cur.val ∧
      v.regs tmp1 = (par cur).val ∧
      repOf cur = repOf u ∧
      v.regs flag = (if cur = par cur then 0 else 1)

private theorem findRoot_exec {w n pb : ℕ} {p : Partition n}
    {par : Fin n → Fin n} {rnk : Fin n → ℕ} {repOf : Fin n → Fin n}
    (huf : UFValid p par rnk repOf)
    (src dst : Fin 26)
    (hd : dst ≠ zero ∧ dst ≠ parBase ∧ dst ≠ addr ∧ dst ≠ tmp1 ∧ dst ≠ flag)
    (u : Fin n) (x : Data 26)
    (hz : x.regs zero = 0) (hpb : x.regs parBase = pb)
    (hsrc : x.regs src = u.val)
    (hpar_mem : ∀ z : Fin n, x.mem (pb + z.val) = (par z).val)
    (hfit : Fits w (pb + n)) :
    ∃ y : Data 26, ExecWithin w (findRoot src dst) x y (8 * Nat.log 2 n + 8) ∧
      y.mem = x.mem ∧ y.regs dst = (repOf u).val := by
  obtain ⟨hd_z, hd_pb, hd_addr, hd_tmp1, hd_flag⟩ := hd
  let rnkVal : ℕ → ℕ := fun k => if hk : k < n then rnk ⟨k, hk⟩ else 0
  have hrv (z : Fin n) : rnkVal z.val = rnk z := by simp [rnkVal]
  have hpres_z : (findStepBody dst).Preserves zero := by
    simp only [findStepBody, Code.Preserves, Op.dest, Op.bin, Option.some.injEq, ne_eq, hd_z,
      not_false_eq_true, true_and, and_self]
    decide
  have hpres_pb : (findStepBody dst).Preserves parBase := by
    simp only [findStepBody, Code.Preserves, Op.dest, Op.bin, Option.some.injEq, ne_eq, hd_pb,
      not_false_eq_true, true_and, and_self]
    decide
  have hloop (x₀ : Data 26) (h0z : x₀.regs zero = 0) (h0pb : x₀.regs parBase = pb)
      (h0 : FindInv dst par repOf u x.mem x₀) :
      WP w (.loop (.lt zero flag) (findStepBody dst)) x₀ fun y t =>
        t ≤ 8 * Nat.log 2 n + 2 ∧ y.mem = x.mem ∧ y.regs dst = (repOf u).val := by
    refine WP.loop_invariant (T := 6) (FindInv dst par repOf u x.mem)
      (fun v => Nat.log 2 n - rnkVal (v.regs dst)) h0 ?_ ?_
    · intro v m hv hc
      set x_v := x₀.havoc (findStepBody dst) v m
      obtain ⟨hmem_v, cur, hdst_v, htmp1_v, hrep_v, hflag_v⟩ := hv
      have hvz : x_v.regs zero = 0 := by rw [Data.havoc_regs_of_preserves hpres_z, h0z]
      have hvpb : x_v.regs parBase = pb := by rw [Data.havoc_regs_of_preserves hpres_pb, h0pb]
      have hcur_ne : cur ≠ par cur := fun heq => by
        simp only [Cond.holds_lt, hvz, hflag_v, ite_eq_left heq] at hc
        omega
      set nxt := par cur
      have hrnk_lt : rnk cur < rnk nxt := huf.rnk_strict cur hcur_ne.symm
      have hrnk_le : rnk nxt ≤ Nat.log 2 n := ufValid_rnk_le_log huf nxt
      have hread_nxt : x_v.mem (pb + nxt.val) = (par nxt).val := hmem_v.symm ▸ hpar_mem nxt
      have := nxt.isLt
      wram_exec * [findStepBody, hvpb, htmp1_v, hread_nxt, hd_pb, hd_pb.symm, hd_addr, hd_tmp1,
        hd_flag]
      all_goals
        refine ⟨⟨hmem_v, nxt, by wram_simp [hd_addr, hd_tmp1, hd_flag],
          by wram_simp, (huf.rep_par cur).trans hrep_v, ?_⟩, ?_⟩
        · wram_simp
          simp [Fin.ext_iff, *]
        · wram_simp [hd_addr, hd_tmp1, hd_flag, hdst_v, hrv]
          omega
    · intro v m hv hstop
      obtain ⟨hmem_v, cur, hdst_v, _, hrep_v, hflag_v⟩ := hv
      have hvz : (x₀.havoc (findStepBody dst) v m).regs zero = 0 := by
        rw [Data.havoc_regs_of_preserves hpres_z, h0z]
      simp only [Cond.holds_lt, hvz] at hstop
      have hcur_root : cur = par cur := by
        by_contra hne
        rw [ite_eq_right hne] at hflag_v
        omega
      exact ⟨by omega, hmem_v, by rw [hdst_v, ← hrep_v, huf.rep_of_root cur hcur_root.symm]⟩
  have hread_u : x.mem (pb + u.val) = (par u).val := hpar_mem u
  have := u.isLt
  refine WP.exists_execWithin ?_
  wram_exec * [findRoot, hread_u, hd_pb, hd_pb.symm, hd_addr, hd_tmp1, hd_flag]
  all_goals
    refine (hloop _ ?_ ?_ ?_).mono fun _ _ ⟨ht, hm, hd⟩ => ⟨by omega, hm, hd⟩
    · wram_simp [hz, hd_z.symm]
    · wram_simp [hpb, hd_pb.symm]
    · exact ⟨rfl, u, by wram_simp [hd_addr, hd_tmp1, hd_flag], by wram_simp, rfl, by
        wram_simp
        simp [Fin.ext_iff, *]⟩

/-! ## Kruskal Scan -/

private structure UFMem {n : ℕ} (m : ℕ) (p : Partition n)
    (par : Fin n → Fin n) (rnk : Fin n → ℕ) (repOf : Fin n → Fin n)
    (acc : List (WeightedEdge n ℕ)) (mem : ℕ → ℕ) : Prop where
  uf : UFValid p par rnk repOf
  par_mem : ∀ z : Fin n, mem (3 + 6 * m + z.val) = (par z).val
  rnk_mem : ∀ z : Fin n, mem (3 + 6 * m + n + z.val) = rnk z
  acc_mem : HoldsEdges (3 + 6 * m + 2 * n + 1) acc mem

private structure ScanInv {n : ℕ} (sorted : List (WeightedEdge n ℕ)) (m : ℕ)
    (x_mem : ℕ → ℕ) (s : ℕ) (y : Data 26) : Prop where
  mod : Modifies (Block.mk (3 + 6 * m) (2 * n + 1 + 3 * m)).footprint x_mem y.mem
  state :
    ∃ p par rnk repOf acc,
      UFMem m p par rnk repOf acc y.mem ∧
      y.regs outWords = 3 * acc.length ∧
      acc.length ≤ s ∧
      acc ++ kruskalScan p (sorted.drop s) = kruskalScan (Partition.discrete n) sorted

private theorem emitAndUnion_exec {w n m s : ℕ}
    {p : Partition n} {par : Fin n → Fin n} {rnk : Fin n → ℕ} {repOf : Fin n → Fin n}
    (e : WeightedEdge n ℕ) (acc : List (WeightedEdge n ℕ))
    (x_mem : ℕ → ℕ) (y : Data 26)
    (hs_lt : s < m) (hacc_le : acc.length ≤ s)
    (hfit : Fits w (9 * m + 2 * n + 4))
    (hregs : KruskalRegs n m y)
    (hyow : y.regs outWords = 3 * acc.length)
    (hyu : y.regs uReg = e.u.val) (hyv : y.regs vReg = e.v.val) (hyw : y.regs wtReg = e.weight)
    (hyru : y.regs ruReg = (repOf e.u).val) (hyrv : y.regs rvReg = (repOf e.v).val)
    (hmod : Modifies (Block.mk (3 + 6 * m) (2 * n + 1 + 3 * m)).footprint x_mem y.mem)
    (hufm : UFMem m p par rnk repOf acc y.mem) :
    ∃ z : Data 26, ExecWithin w emitAndUnionCode y z 24 ∧
      Modifies (Block.mk (3 + 6 * m) (2 * n + 1 + 3 * m)).footprint x_mem z.mem ∧
      ∃ p' par' rnk' repOf' acc',
        UFMem m p' par' rnk' repOf' acc' z.mem ∧
        z.regs outWords = 3 * acc'.length ∧
        (if !p.rel e.u e.v then
          p' = p.merge e.u e.v ∧ acc' = acc ++ [e]
        else
          p' = p ∧ acc' = acc) := by
  set ru := repOf e.u
  set rv := repOf e.v
  have hru_lt := ru.isLt
  have hrv_lt := rv.isLt
  refine WP.exists_execWithin ?_
  by_cases hsame : ru.val = rv.val
  · have hrel_t : p.rel e.u e.v = true := by
      rw [hufm.uf.rel_eq]
      simp [ru, rv, Fin.ext hsame]
    wram_exec * [emitAndUnionCode, hsame]
    exact ⟨hmod, p, par, rnk, repOf, acc, hufm, by wram_simp *, by simp [hrel_t]⟩
  · have hneq : ru ≠ rv := fun h => hsame (congrArg Fin.val h)
    have hrel_f : p.rel e.u e.v = false := by
      rw [hufm.uf.rel_eq]
      simp [ru, rv, hneq]
    have hread_ru : y.mem (3 + 6 * m + n + ru.val) = rnk ru := hufm.rnk_mem ru
    have hread_rv : y.mem (3 + 6 * m + n + rv.val) = rnk rv := hufm.rnk_mem rv
    have hfit_rnk1 : Fits w (rnk ru + 1) := hfit.of_le (by
      have := ufValid_rnk_le_log hufm.uf ru
      have := Nat.log_le_self 2 n
      omega)
    let M_emit : ℕ → ℕ :=
      Function.update (Function.update (Function.update y.mem
        (3 + 6 * m + 2 * n + 1 + 3 * acc.length) e.u.val)
        (3 + 6 * m + 2 * n + 1 + 3 * acc.length + 1) e.v.val)
        (3 + 6 * m + 2 * n + 1 + 3 * acc.length + 1 + 1) e.weight
    have hacc_emit : HoldsEdges (3 + 6 * m + 2 * n + 1) (acc ++ [e]) M_emit :=
      holdsEdges_append_singleton
        (holdsEdges_frame hufm.acc_mem fun a _ _ => by mem_frame)
        (by mem_frame) (by mem_frame) (by mem_frame)
    have hlink (a b : Fin n) :
        let M := Function.update M_emit (3 + 6 * m + a.val) b.val
        Modifies (Block.mk (3 + 6 * m) (2 * n + 1 + 3 * m)).footprint x_mem M ∧
        (∀ z : Fin n, M (3 + 6 * m + z.val) = (Function.update par a b z).val) ∧
        (∀ z : Fin n, M (3 + 6 * m + n + z.val) = rnk z) ∧
        HoldsEdges (3 + 6 * m + 2 * n + 1) (acc ++ [e]) M := by
      have := a.isLt
      refine ⟨by mem_frame, fun z => ?_, fun z => by mem_frame [hufm.rnk_mem z],
        holdsEdges_frame hacc_emit fun c _ _ => Function.update_of_ne (by omega) _ _⟩
      have := z.isLt
      by_cases hza : z = a
      · subst hza
        simp
      · have hne : z.val ≠ a.val := fun h => hza (Fin.ext h)
        rw [Function.update_of_ne hza]
        mem_frame [hufm.par_mem z]
    have hclose (a b : Fin n) (repOf' : Fin n → Fin n) (z : Data 26)
        (hmem : z.mem = Function.update M_emit (3 + 6 * m + a.val) b.val)
        (how : z.regs outWords = 3 * acc.length + 3)
        (huf' : UFValid (p.merge e.u e.v) (Function.update par a b) rnk repOf') :
        Modifies (Block.mk (3 + 6 * m) (2 * n + 1 + 3 * m)).footprint x_mem z.mem ∧
        ∃ p' par' rnk' repOf' acc',
          UFMem m p' par' rnk' repOf' acc' z.mem ∧ z.regs outWords = 3 * acc'.length ∧
          (if !p.rel e.u e.v then p' = p.merge e.u e.v ∧ acc' = acc ++ [e]
           else p' = p ∧ acc' = acc) := by
      obtain ⟨hL1, hL2, hL3, hL4⟩ := hlink a b
      refine ⟨hmem ▸ hL1, p.merge e.u e.v, Function.update par a b, rnk, repOf', acc ++ [e],
        hmem ▸ ⟨huf', hL2, hL3, hL4⟩, by simp [how]; omega, by simp [hrel_f]⟩
    wram_exec * [emitAndUnionCode, hsame, hread_ru, hread_rv, hfit_rnk1]
    · exact hclose ru rv _ _ (by wram_simp [M_emit, Data.write_mem]) (by wram_simp *)
        (ufValid_link_lt hufm.uf hneq hc)
    · obtain ⟨hL1, hL2, hL3, hL4⟩ := hlink rv ru
      refine ⟨by mem_frame,
        p.merge e.u e.v, Function.update par rv ru, Function.update rnk ru (rnk ru + 1),
        (fun z => if repOf z = rv then ru else repOf z), acc ++ [e],
        ⟨ufValid_link_eq hufm.uf hneq hc, fun z => ?_, fun z => ?_, ?_⟩, ?_, by simp [hrel_f]⟩
      · have := z.isLt
        wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hL2 z
      · wram_simp [Data.write_mem]
        by_cases hzu : z = ru
        · subst hzu
          simp [hc]
        · have hne : z.val ≠ ru.val := fun h => hzu (Fin.ext h)
          rw [Function.update_of_ne (by omega), Function.update_of_ne hzu]
          exact hL3 z
      · wram_simp [Data.write_mem]
        exact holdsEdges_frame hL4 fun c _ _ => Function.update_of_ne (by omega) _ _
      · wram_simp * [List.length_append, List.length_singleton]
        omega
    · exact hclose rv ru _ _ (by wram_simp [M_emit, Data.write_mem]) (by wram_simp *)
        (Partition.merge_comm p e.u e.v ▸
          ufValid_link_lt hufm.uf hneq.symm (show rnk rv < rnk ru by omega))

private theorem kruskalScanBody_exec {w n : ℕ}
    (es sorted : List (WeightedEdge n ℕ)) (perm : List ℕ) (x_mem : ℕ → ℕ)
    (hsorted_len : sorted.length = es.length)
    (hperm_len : perm.length = es.length)
    (hperm_bound : ∀ i ∈ perm, i < es.length)
    (hsorted_eq : perm.filterMap (es[·]?) = sorted)
    (hes_mem : HoldsEdges 3 es x_mem)
    (hperm_mem : Block.HoldsList (3 + 4 * es.length) perm x_mem)
    (hfit : Fits w (9 * es.length + 2 * n + 4))
    (y : Data 26) (s : ℕ) (hs : y.regs ctr = s) (hlt : s < es.length)
    (hregs : KruskalRegs n es.length y)
    (hy : ScanInv sorted es.length x_mem s y) :
    WP w kruskalScanBody y fun z t =>
      t ≤ 16 * Nat.log 2 n + 51 ∧ z.regs ctr = s + 1 ∧
        ScanInv sorted es.length x_mem (s + 1) z := by
  obtain ⟨hmodS, p, par, rnk, repOf, acc, hufm, hyow, hacc_le, hscan_eq⟩ := hy
  have hs_p : s < perm.length := by omega
  have hi_lt : perm[s] < es.length := hperm_bound _ (List.getElem_mem hs_p)
  have he_eq : sorted[s]'(by omega) = es[perm[s]] := by
    have h := getElem?_filterMap_getElem? es hperm_bound hs_p
    rw [hsorted_eq, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  set e := sorted[s]'(by omega)
  have hread_i : y.mem (3 + 4 * es.length + s) = perm[s] :=
    (Modifies.block_iff.mp hmodS _ (by dsimp only; omega)).trans (hperm_mem.get s hs_p)
  obtain ⟨heu, hev, hew⟩ := holdsEdges_frame hes_mem
    (fun a _ _ => Modifies.block_iff.mp hmodS a (by dsimp only; omega)) _ hi_lt
  rw [← he_eq] at heu hev hew
  have he0 : y.mem (3 + (perm[s] + perm[s] + perm[s])) = e.u.val := by
    rwa [show perm[s] + perm[s] + perm[s] = 3 * perm[s] by omega]
  have he1 : y.mem (3 + (perm[s] + perm[s] + perm[s]) + 1) = e.v.val := by
    rwa [show perm[s] + perm[s] + perm[s] = 3 * perm[s] by omega]
  have he2 : y.mem (3 + (perm[s] + perm[s] + perm[s]) + 1 + 1) = e.weight := by
    rwa [show 3 + (perm[s] + perm[s] + perm[s]) + 1 + 1 = 3 + 3 * perm[s] + 2 by omega]
  wram_exec * [kruskalScanBody, loadScanEdge, hs, hread_i, he0, he1, he2]
  wram_call (findRoot_exec hufm.uf uReg ruReg (by decide) e.u _ (by regs_frame) (by regs_frame)
    (by wram_simp) hufm.par_mem (by fits)) framed with v₁ m₁ ⟨hm₁, hru⟩
  refine WP.seq ?_
  wram_call (findRoot_exec hufm.uf vReg rvReg (by decide) e.v _ (by regs_frame) (by regs_frame)
    (by wram_simp) (by simpa [Data.havoc_mem, hm₁] using hufm.par_mem) (by fits)) framed
    with v₂ m₂ ⟨hm₂, hrv⟩
  have hm₂_eq : m₂ = y.mem := hm₂.trans hm₁
  refine WP.seq ?_
  wram_call (emitAndUnion_exec (repOf := repOf) e acc x_mem _ hlt hacc_le hfit (by regs_frame)
    (by wram_simp *) (by wram_simp *) (by wram_simp *) (by wram_simp *) (by wram_simp [hru])
    (by wram_simp [hrv]) ..) framed [hm₂_eq, hmodS, hufm]
    with v₃ m₃ ⟨hmod₃, p', par', rnk', repOf', acc', hufm', how', hbranch⟩
  wram_exec * [hs]
  refine ⟨by wram_simp, ?_, p', par', rnk', repOf', acc',
    by simpa [Data.set_mem, Data.havoc_mem] using hufm', by wram_simp [how'], ?_, ?_⟩
  · simpa [Data.set_mem, Data.havoc_mem] using hmod₃
  · split_ifs at hbranch <;> simp [hbranch.2] <;> omega
  · rw [List.drop_eq_getElem_cons (by omega : s < sorted.length), kruskalScan_cons] at hscan_eq
    split_ifs at hbranch hscan_eq
    · rw [hbranch.1, hbranch.2, List.append_assoc, List.singleton_append]
      exact hscan_eq
    · rw [hbranch.1, hbranch.2]
      exact hscan_eq

private theorem kruskalScan_exec {w n : ℕ}
    (es sorted : List (WeightedEdge n ℕ)) (perm : List ℕ) (yU : Data 26)
    (hsorted_len : sorted.length = es.length)
    (hperm_len : perm.length = es.length)
    (hperm_bound : ∀ i ∈ perm, i < es.length)
    (hsorted_eq : perm.filterMap (es[·]?) = sorted)
    (hfit : Fits w (9 * es.length + 2 * n + 4))
    (hregs : KruskalRegs n es.length yU)
    (hes_mem : HoldsEdges 3 es yU.mem)
    (hperm_mem : Block.HoldsList (3 + 4 * es.length) perm yU.mem)
    (hpar_init : ∀ i : ℕ, i < n → yU.mem (3 + 6 * es.length + i) = i)
    (hrnk_init : ∀ i : ℕ, i < n → yU.mem (3 + 6 * es.length + n + i) = 0) :
    ∃ yF : Data 26,
      ExecWithin w kruskalScanCode yU yF
        (16 * es.length * Nat.log 2 n + 53 * es.length + 5) ∧
      Modifies (Block.mk (3 + 6 * es.length) (2 * n + 1 + 3 * es.length)).footprint yU.mem yF.mem ∧
      outputList yF.mem (yF.regs out) =
        encodeEdges (kruskalScan (Partition.discrete n) sorted) := by
  refine WP.exists_execWithin ?_
  wram_exec * [kruskalScanCode]
  refine WP.loop_count (N := es.length) (T := 16 * Nat.log 2 n + 51)
    (ScanInv sorted es.length yU.mem) (by decide) (by regs_frame)
    (by wram_simp [Nat.zero_le]) ?_ ?_ ?_
  · refine ⟨Modifies.refl _ _, Partition.discrete n, id, (fun _ => 0), id, [],
      ⟨ufValid_discrete n, fun z => hpar_init z.val z.isLt, fun z => hrnk_init z.val z.isLt,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      by wram_simp [List.length_nil], Nat.zero_le _, by wram_simp [List.drop_zero, List.nil_append]⟩
  · intro s hs v m hidx hy
    exact kruskalScanBody_exec es sorted perm yU.mem hsorted_len hperm_len hperm_bound
      hsorted_eq hes_mem hperm_mem hfit _ s hidx hs (by regs_frame) hy
  · intro v m hctr ⟨hmodS, p, par, rnk, repOf, acc, hufm, how, hacc_le, hscan_end⟩
    wram_simp [Data.havoc_mem] at hmodS hufm
    rw [← hsorted_len, List.drop_length, kruskalScan_nil, List.append_nil] at hscan_end
    wram_exec * [how]
    refine ⟨?_, by mem_frame, ?_⟩
    · wram_simp
      have hmul : es.length * (16 * Nat.log 2 n + 51 + 2) =
          16 * es.length * Nat.log 2 n + 53 * es.length := by ring
      omega
    · wram_simp * [Data.write_mem, Data.havoc_mem]
      rw [outputList_eq_iff, ← hscan_end, length_encodeEdges]
      exact ⟨Function.update_self _ _ _,
        (holdsList_of_holdsEdges hufm.acc_mem).frame
          fun a _ _ => Function.update_of_ne (by omega) _ _⟩

/-! ## End-to-End `kruskalProgram_spec` and `SimpleGraph` Specialization -/

/-- Structured `ExecWithin` specification of `kruskalCode`: halts within
`52 * m * Nat.clog 2 m + 16 * m * Nat.log 2 n + 69 * m + 7 * n + 33` instructions, preserves the
input words `Block.HoldsList 1 (encode es) yF.mem`, and writes `encodeEdges (kruskalEdges es)` as a
length-prefixed list at `yF.regs Reg.out`. -/
theorem kruskalCode_exec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hfit : Fits w (9 * es.length + 2 * n + 4)) :
    ∃ yF : Data 26,
      ExecWithin w kruskalCode (Data.init (encode es)) yF
        (52 * es.length * Nat.clog 2 es.length + 16 * es.length * Nat.log 2 n +
          69 * es.length + 7 * n + 33) ∧
      Block.HoldsList 1 (encode es) yF.mem ∧
      yF.regs Reg.out = 3 + 6 * es.length + 2 * n ∧
      outputList yF.mem (yF.regs Reg.out) = encodeEdges (kruskalEdges es) := by
  have hinit : Block.HoldsList 1 (encode es) (Data.init (encode es) : Data 26).mem :=
    (outputList_eq_iff.mp (outputList_init (encode es))).2
  refine WP.exists_execWithin ?_
  unfold kruskalCode
  refine WP.seq ?_
  wram_call (kruskalSetup_exec es hfit) framed with v₁ m₁ ⟨hm₁, hregs₁⟩
  have hes₁ : HoldsEdges 3 es m₁ := hm₁ ▸ holdsEdges_init es
  refine WP.seq ?_
  wram_call (keys_exec es _ hregs₁ ..) framed [hes₁] with vK mK ⟨hmodK, hkeys⟩
  refine WP.seq ?_
  wram_call (MergeSort.mergeSortPerm_exec (kb := 3 + 3 * es.length) (pb := 3 + 4 * es.length)
      (bb := 3 + 5 * es.length) (es.map WeightedEdge.weight)) renamed sortMap_injective
      [List.length_map] with yS ⟨⟨perm, hmodS, hperm_mem, hperm_range, hperm_stable, _,
        hySm, hySkb, hySpb, hySbb⟩, hout_sort⟩
  case hn =>
    rw [List.length_map]
    regs_frame
  simp only [List.length_map] at hmodS hperm_range hySm
  have hregsS : KruskalRegs n es.length yS := by regs_frame
  refine WP.seq ?_
  wram_call (ufInit_exec yS hregsS ..) framed with vU mU ⟨hmodU, hpar_init, hrnk_init⟩
  have hperm_len : perm.length = es.length := by simpa using hperm_range.length_eq
  have hperm_bound : ∀ i ∈ perm, i < es.length := fun i hi =>
    List.mem_range.mp (hperm_range.subset hi)
  have hsorted_eq : perm.filterMap (es[·]?) = sortEdges es :=
    MergeSort.filterMap_getElem?_eq_mergeSort es WeightedEdge.weight hperm_range hperm_stable
  wram_call (kruskalScan_exec es (sortEdges es) perm _ (sortEdges_length es) hperm_len
      hperm_bound hsorted_eq hfit (by regs_frame)
      (holdsEdges_frame hes₁ fun a _ _ => by mem_frame)
      (hperm_mem.frame fun a _ _ => by mem_frame) ..) framed [hpar_init, hrnk_init]
    with vF mF ⟨hmodF, houtF⟩
  refine ⟨by simp only [List.length_map]; omega, ?_, by regs_frame, houtF⟩
  have hlen := length_encode es
  exact hinit.frame fun a _ _ => by mem_frame

/-- **`O(m log m + m log n + n)` Word-RAM Kruskal Minimum Spanning Forest Theorem**
([Kruskal1956]; [CLRS2009], Section 23.2, `MST-KRUSKAL`): on any weighted undirected multigraph
`es : List (WeightedEdge n ℕ)` (`m = es.length`) encoded in `State.init (encode es)` at word width
`w` satisfying `Fits w (9 * m + 2 * n + 4)` (with `∀ e ∈ es, Fits w e.weight` additionally
needed for `InputFits w (encode es)` / `Data.Bounded w` via `inputFits_encode`), `kruskalProgram`
halts within `52 * m * Nat.clog 2 m + 16 * m * Nat.log 2 n + 69 * m + 7 * n + 34` instructions
and outputs `encodeEdges (kruskalEdges es)` via `ExecutesList`, where `kruskalEdges es` is a
minimum-weight spanning forest of `es` (`kruskalEdges_isMinSpanningForest`), a minimum spanning
tree when `(edgePartition es).numComponents = 1` (`kruskalEdges_isMinSpanningTree`), and
`encodeEdges` is injective (`encodeEdges_injective`). -/
theorem kruskalProgram_spec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hfit : Fits w (9 * es.length + 2 * n + 4)) :
    ∃ steps : ℕ,
      ExecutesList w kruskalProgram (.init (encode es)) (encodeEdges (kruskalEdges es)) steps ∧
      steps ≤ 52 * es.length * Nat.clog 2 es.length + 16 * es.length * Nat.log 2 n +
        69 * es.length + 7 * n + 34 ∧
      IsMinSpanningForest es (kruskalEdges es) := by
  obtain ⟨yF, ⟨t_exact, ht_le, hex_code⟩, _, hyFop, houtF⟩ := kruskalCode_exec es hfit
  have hlen_le : (kruskalEdges es).length ≤ es.length :=
    (kruskalScan_sublist _ _).length_le.trans (sortEdges_length es).le
  have hfit_out : Fits w (yF.regs Reg.out + (outputList yF.mem (yF.regs Reg.out)).length) := by
    rw [houtF, hyFop, length_encodeEdges]; exact hfit.of_le (by omega)
  have hex_list : ExecutesList w kruskalProgram (.init (encode es))
      (encodeEdges (kruskalEdges es)) (t_exact + 1) := by
    rw [kruskalProgram, ← houtF]
    exact hex_code.executesList Reg.out hfit_out
  exact ⟨t_exact + 1, hex_list, by omega, kruskalEdges_isMinSpanningForest es⟩

/-- **`SimpleGraph (Fin n)` Specialization of Word-RAM Kruskal**: on the pre-encoded canonical
`|E|`-edge list `encode (graphEdges G wt)` (`|E| = G.edgeFinset.card`) of `G : SimpleGraph (Fin n)`
weighted by `wt : Sym2 (Fin n) → ℕ`, at word width `w` satisfying `Fits w (9 * |E| + 2 * n + 4)`
(with `∀ e ∈ graphEdges G wt, Fits w e.weight` additionally needed for `InputFits` /
`Data.Bounded w` via `inputFits_encode`), `kruskalProgram` halts within
`52 * |E| * Nat.clog 2 |E| + 16 * |E| * Nat.log 2 n + 69 * |E| + 7 * n + 34` instructions
outputting `encodeEdges (kruskalGraph G wt)`, whose spanned simple graph is a minimum spanning tree
of `G` when `G.Connected`. -/
theorem kruskalProgram_graphEdges_spec {w n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Sym2 (Fin n) → ℕ)
    (hfit : Fits w (9 * G.edgeFinset.card + 2 * n + 4)) :
    ∃ steps : ℕ,
      ExecutesList w kruskalProgram (.init (encode (graphEdges G wt)))
        (encodeEdges (kruskalGraph G wt)) steps ∧
      steps ≤ 52 * G.edgeFinset.card * Nat.clog 2 G.edgeFinset.card +
        16 * G.edgeFinset.card * Nat.log 2 n + 69 * G.edgeFinset.card + 7 * n + 34 ∧
      (G.Connected → G.IsMST wt (toSimpleGraph (kruskalGraph G wt))) := by
  obtain ⟨steps, hex, hst, _⟩ := kruskalProgram_spec (graphEdges G wt) (by rwa [length_graphEdges])
  rw [length_graphEdges] at hst
  exact ⟨steps, hex, hst, fun hconn => kruskalGraph_isMST hconn wt⟩

end Cslib.Algorithms.WordRAM.Kruskal
