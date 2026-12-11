/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Filter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth, large-image Label Cover

A Label Cover instance `g : Graph (β → γ)` is **`δ`-smooth** (`Cslib.PCP.Encoded.Graph.IsSmooth`)
when, for every left vertex `u` and any two distinct left labels `x₁ ≠ x₂`, at most a `δ` fraction
of the edges leaving `u` map `x₁` and `x₂` to the same right label. The predicate is stated in
multiplicative, division-free form so that isolated left vertices satisfy it without division by
zero.

1. **Parallel repetition preserves smoothness and multiplies projection image sizes**:
   `Cslib.PCP.Encoded.LabelCoverRepetition.isSmooth_pow` shows that `k`-fold parallel repetition
   (`LabelCoverRepetition.pow k g`) keeps smoothness `δ`, and
   `Cslib.PCP.Encoded.LabelCoverRepetition.card_image_pow_ge` shows that a uniform lower bound
   `minImg` on edge image sizes raises to `minImg ^ k`.
2. **Smooth, large-image incidence reduction**: for any parameter `t : ℕ`,
   `Cslib.PCP.Encoded.LabelCoverSmooth.smoothIncidence` groups `(t + 1)`-tuples of edge occurrences
   of a binary CSP `G : Graph (α → α → Bool)` into left vertices with labels
   `Fin (t + 1) → α × α`, and for each coordinate `j : Fin (t + 1)` and endpoint side `s : Bool`
   emits a projection to `(Fin t → α × α) × α` that reveals the remaining `t` pair labels together
   with the repaired `s`-endpoint label of edge `j`.
   `Cslib.PCP.Encoded.LabelCoverSmooth.reduce` falls back to `badGraph a b` (a loopless two-edge
   contradiction of value `1 / 2`) when any edge of `G` has no satisfying pair in `pairs`.

The construction preserves satisfiability (`satisfiable_reduce`), avoids parallel edges on loopless
inputs (`noParallelEdges_reduce`), achieves `1 / (t + 1)`-smoothness (`isSmooth_reduce`), gives
every projection image cardinality at least `(|α| ^ 2) ^ t` (`card_image_reduce_ge`), and retains
unsatisfiability value at least `min (G.unsatVal / 2) (1 / 4)` (`min_half_unsatVal_le_reduce`).

**Scope.** This module provides the structural and soundness core for smooth, large-image Label
Cover used as a prerequisite for Håstad's Theorem 6.5 (perfect-completeness MAX-E3SAT hardness,
#8364). Polynomial-time compilation of `reduce` and the downstream hardness reduction are proved
separately.

## Main definitions

* `Cslib.PCP.Encoded.Graph.IsSmooth`: division-free `δ`-smoothness of a Label Cover graph.
* `Cslib.PCP.Encoded.LabelCoverSmooth.badGraph`: loopless two-edge contradiction of value `1 / 2`.
* `Cslib.PCP.Encoded.LabelCoverSmooth.smoothEdge`,
  `Cslib.PCP.Encoded.LabelCoverSmooth.smoothIncidence`,
  `Cslib.PCP.Encoded.LabelCoverSmooth.reduce`: `1 / (t + 1)`-smooth, large-image incidence
  construction from binary CSP to Label Cover.

## Main results

* `Cslib.PCP.Encoded.LabelCoverRepetition.isSmooth_pow`: parallel repetition preserves smoothness.
* `Cslib.PCP.Encoded.LabelCoverRepetition.card_image_pow_ge`: parallel repetition raises edge
  image-size lower bounds to the `k`-th power.
* `Cslib.PCP.Encoded.LabelCoverSmooth.unsatVal_badGraph`: `badGraph a b` has value `1 / 2` when
  `a ≠ b`.
* `Cslib.PCP.Encoded.LabelCoverSmooth.satisfiable_reduce`: perfect completeness.
* `Cslib.PCP.Encoded.LabelCoverSmooth.noParallelEdges_reduce`: loopless inputs give instances
  without parallel edges.
* `Cslib.PCP.Encoded.LabelCoverSmooth.isSmooth_reduce`: unconditional `1 / (t + 1)`-smoothness.
* `Cslib.PCP.Encoded.LabelCoverSmooth.card_image_reduce_ge`: every projection has image size at
  least `(|α| ^ 2) ^ t`.
* `Cslib.PCP.Encoded.LabelCoverSmooth.min_half_unsatVal_le_reduce`: soundness bound
  `min (unsatVal / 2) (1 / 4)`.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
* [R. Raz, *A parallel repetition theorem*][Raz1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 22][AroraBarak09]
-/

public section

namespace Cslib.PCP.Encoded

open Finset
open scoped BigOperators

/-! ### Smooth Label Cover -/

/-- A Label Cover graph `g` is **`δ`-smooth** when for every left vertex `u` and any two distinct
left labels `x₁ ≠ x₂`, the number of edges from `u` on which `x₁` and `x₂` collide is at most `δ`
times the out-degree of `u`. Stated in multiplicative form to avoid division by zero at isolated
left vertices. -/
@[expose] def Graph.IsSmooth {β γ : Type} [DecidableEq γ] (g : Graph (β → γ)) (δ : ℝ) : Prop :=
  ∀ (u : ℕ) (x₁ x₂ : β), x₁ ≠ x₂ →
    ((g.edges.countP fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂) : ℕ) : ℝ) ≤
      δ * (g.edges.countP fun d => decide (d.src = u) : ℕ)

/-- Smoothness is monotone in the collision bound `δ`. -/
theorem Graph.IsSmooth.mono {β γ : Type} [DecidableEq γ] {g : Graph (β → γ)} {δ δ' : ℝ}
    (hg : g.IsSmooth δ) (hδ : δ ≤ δ') : g.IsSmooth δ' :=
  fun u x₁ x₂ hne => (hg u x₁ x₂ hne).trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))

/-! ### Parallel repetition preserves smoothness and image size -/

namespace LabelCoverRepetition

private theorem sum_map_ite_const (bs : List Bool) (c : ℕ) :
    (bs.map fun b => if b = true then c else 0).sum = bs.countP id * c := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp [ih, Nat.add_mul, Nat.add_comm]

private theorem countP_tuples_forall {α : Type*} (l : List α) :
    ∀ (k : ℕ) (p : Fin k → α → Bool),
      (tuples k l).countP (fun t => decide (∀ i, p i (t i) = true)) =
        ∏ i : Fin k, l.countP (p i)
  | 0, _ => by simp [tuples]
  | k + 1, p => by
    rw [tuples, List.countP_flatMap, Fin.prod_univ_succ]
    have hstep (a : α) :
        ((tuples k l).map (Fin.cons a)).countP (fun t => decide (∀ i, p i (t i) = true)) =
          if p 0 a = true then ∏ j : Fin k, l.countP (p j.succ) else 0 := by
      rw [List.countP_map]
      by_cases ha : p 0 a = true
      · rw [ite_eq_left ha, ← countP_tuples_forall l k (fun j => p j.succ)]
        refine List.countP_congr fun t _ => ?_
        simp only [Function.comp_apply, decide_eq_true_eq]
        exact ⟨fun h j => by simpa using h j.succ, fun h i => Fin.cases ha h i⟩
      · rw [ite_eq_right ha, List.countP_eq_zero]
        intro t _ h
        exact ha (by simpa using (of_decide_eq_true h) 0)
    have hmap :
        (l.map ((List.countP fun t => decide (∀ i, p i (t i) = true)) ∘
            fun a => (tuples k l).map (Fin.cons a))) =
          l.map ((fun b : Bool => if b = true then ∏ j : Fin k, l.countP (p j.succ) else 0) ∘
            p 0) :=
      List.map_congr_left fun a _ => hstep a
    rw [hmap, ← List.map_map, sum_map_ite_const, List.countP_map]
    rfl

/-- **Parallel repetition preserves smoothness**: if `g` is `δ`-smooth, then its `k`-fold parallel
repetition `pow k g` is also `δ`-smooth. -/
theorem isSmooth_pow {β γ : Type} [DecidableEq γ] (k : ℕ) {g : Graph (β → γ)} {δ : ℝ}
    (hg : g.IsSmooth δ) : (pow k g).IsSmooth δ := by
  intro u x₁ x₂ hne
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hne
  by_cases hu : tupleCode k (tupleDecode k u) = u
  · let v : Fin k → ℕ := tupleDecode k u
    have hsrc (e : Fin k → Edge (β → γ)) :
        (tupleCode k fun i => (e i).src) = u ↔ ∀ i, (e i).src = v i := by
      refine ⟨fun h => congrFun (tupleCode_injective k (h.trans hu.symm)),
        fun h => by simp [funext h, v, hu]⟩
    have hcoll :
        ((pow k g).edges.countP fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂)) =
          ∏ i : Fin k, g.edges.countP
            (fun d => decide (d.src = v i ∧ d.constraint (x₁ i) = d.constraint (x₂ i))) := by
      rw [edges_pow, List.countP_map, ← countP_tuples_forall]
      refine List.countP_congr fun e _ => ?_
      simp only [Function.comp_apply, decide_eq_true_eq, repEdge, hsrc, funext_iff, forall_and]
    have hdeg :
        ((pow k g).edges.countP fun d => decide (d.src = u)) =
          ∏ i : Fin k, g.edges.countP (fun d => decide (d.src = v i)) := by
      rw [edges_pow, List.countP_map, ← countP_tuples_forall]
      refine List.countP_congr fun e _ => ?_
      simp only [Function.comp_apply, decide_eq_true_eq, repEdge, hsrc]
    have hrest :
        (∏ i ∈ Finset.univ.erase m₀, g.edges.countP
            (fun d => decide (d.src = v i ∧ d.constraint (x₁ i) = d.constraint (x₂ i)))) ≤
          ∏ i ∈ Finset.univ.erase m₀, g.edges.countP (fun d => decide (d.src = v i)) :=
      Finset.prod_le_prod fun i _ => List.countP_mono_left fun d _ hd => by
        simp only [decide_eq_true_eq] at hd ⊢
        exact hd.1
    rw [hcoll, hdeg, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    push_cast
    rw [← mul_assoc]
    have hm := hg (v m₀) (x₁ m₀) (x₂ m₀) hm₀
    exact mul_le_mul hm (by exact_mod_cast hrest)
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans hm)
  · have hzero (p : Edge ((Fin k → β) → Fin k → γ) → Prop) [DecidablePred p]
        (hp : ∀ d, p d → d.src = u) :
        (pow k g).edges.countP (fun d => decide (p d)) = 0 := by
      rw [List.countP_eq_zero]
      intro d hd hpd
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
      exact hu (by rw [← hp _ (of_decide_eq_true hpd), repEdge, tupleDecode_tupleCode])
    rw [hzero (fun d => d.src = u ∧ d.constraint x₁ = d.constraint x₂) (fun _ h => h.1),
      hzero (fun d => d.src = u) (fun _ h => h)]
    simp

/-- **Parallel repetition raises projection image-size lower bounds to the `k`-th power**: if every
edge projection of `g` has image of size at least `minImg`, then every edge projection of `pow k g`
has image of size at least `minImg ^ k`. -/
theorem card_image_pow_ge {β γ : Type} [Fintype β] [DecidableEq γ] (k : ℕ)
    {g : Graph (β → γ)} {minImg : ℕ}
    (himg : ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card) :
    ∀ d' ∈ (pow k g).edges, minImg ^ k ≤ (Finset.univ.image d'.constraint).card := by
  intro d' hd'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
  have himg_eq : Finset.univ.image (repEdge e).constraint =
      Fintype.piFinset fun i : Fin k => Finset.univ.image (e i).constraint := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset, repEdge,
      funext_iff]
    exact ⟨fun ⟨a, ha⟩ i => ⟨a i, ha i⟩,
      fun h => ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩⟩
  rw [himg_eq, Fintype.card_piFinset]
  calc minImg ^ k = ∏ _ : Fin k, minImg := by simp
    _ ≤ ∏ i : Fin k, (Finset.univ.image (e i).constraint).card :=
      Finset.prod_le_prod fun i _ => himg (e i) (mem_tuples.mp he i)

end LabelCoverRepetition

/-! ### Smooth, large-image incidence construction -/

namespace LabelCoverSmooth

open Cslib.Complexity

variable {α : Type}

/-- A loopless two-vertex, two-edge binary CSP gadget forcing `(x₀, x₁)` to equal both `(a, a)`
and `(b, b)`. When `a ≠ b`, it has unsatisfiability value `1 / 2` (`unsatVal_badGraph`). -/
@[expose] def badGraph [DecidableEq α] (a b : α) : Graph (α → α → Bool) :=
  ⟨2, [⟨0, 1, fun x y => decide (x = a ∧ y = a)⟩,
       ⟨0, 1, fun x y => decide (x = b ∧ y = b)⟩]⟩

private theorem isLoopless_badGraph [DecidableEq α] (a b : α) : (badGraph a b).IsLoopless := by
  intro d hd
  simp only [badGraph, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact Nat.zero_ne_one

/-- When `a ≠ b`, `badGraph a b` has unsatisfiability value exactly `1 / 2`. -/
theorem unsatVal_badGraph [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ((badGraph a b).toGraph id).unsatVal = 1 / 2 := by
  let : Nonempty α := ⟨a⟩
  have hcount (σ : ℕ → α) :
      1 ≤ (badGraph a b).edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) := by
    by_cases ha : σ 0 = a
    · simp [badGraph, ha, hab]
    · simp [badGraph, ha]
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun σ => ?_)
  · have h := ((badGraph a b).toGraph id).unsatVal_le fun _ => a
    rw [Graph.unsatFrac_toGraph] at h
    simpa [badGraph, hab] using h
  · rw [Graph.unsatFrac_toGraph]
    simpa [badGraph] using
      (div_le_div_iff_of_pos_right (zero_lt_two' ℝ)).2 (Nat.one_le_cast.mpr (hcount σ))

/-- One smooth incidence edge for a `(t + 1)`-tuple `e` of indexed source edges, a chosen
coordinate `j : Fin (t + 1)`, and an endpoint selector `s : Bool` (`false` for `src`, `true` for
`dst`). Its projection reveals the remaining `t` pair labels together with the repaired endpoint
label of coordinate `j`. -/
@[expose] def smoothEdge (pairs : List (α × α)) (fallback : α × α) {t : ℕ}
    (e : Fin (t + 1) → Edge (α → α → Bool) × ℕ) (j : Fin (t + 1)) (s : Bool) :
    Edge ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) :=
  ⟨LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2,
   Nat.pair j.val
     (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e (j.succAbove r)).2)
       (if s then (e j).1.dst else (e j).1.src)),
   fun y =>
     (fun r => y (j.succAbove r),
      if s then (LabelCoverIncidence.repair pairs fallback (e j).1.constraint (y j)).2
      else (LabelCoverIncidence.repair pairs fallback (e j).1.constraint (y j)).1)⟩

/-- The `1 / (t + 1)`-smooth, large-image incidence Label Cover graph of a binary CSP `G`. Left
vertices are `(t + 1)`-tuples of indexed edge occurrences of `G`; each left vertex has `2 * (t + 1)`
incident edges, one for each coordinate `j : Fin (t + 1)` and endpoint side `s : Bool`. -/
@[expose] def smoothIncidence (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    Graph ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) :=
  ⟨max (LabelCoverRepetition.tupleCode (t + 1) fun _ => G.edges.length)
      (Nat.pair t
        (Nat.pair (LabelCoverRepetition.tupleCode t fun _ => G.edges.length) G.vertices)) + 1,
   (LabelCoverRepetition.tuples (t + 1) G.edges.zipIdx).flatMap fun e =>
     (List.finRange (t + 1)).flatMap fun j =>
       [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true]⟩

/-- The smooth, large-image incidence reduction from binary CSP to Label Cover: if any edge of `G`
has no satisfying pair in `pairs`, substitute `badGraph a b` before applying `smoothIncidence`;
otherwise apply `smoothIncidence` directly to `G`. -/
@[expose] def reduce [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    Graph ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) :=
  if G.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) then
    smoothIncidence pairs (a, a) t (badGraph a b)
  else
    smoothIncidence pairs (a, a) t G

/-! #### Internal helpers for `smoothIncidence` -/

private theorem length_edges_smoothIncidence (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    (smoothIncidence pairs fallback t G).edges.length =
      G.edges.length ^ (t + 1) * ((t + 1) * 2) := by
  unfold smoothIncidence
  rw [List.length_flatMap_of_forall_length_eq (k := (t + 1) * 2) fun _ _ => by
      rw [List.length_flatMap_of_forall_length_eq (k := 2) (fun _ _ => rfl), List.length_finRange],
    LabelCoverRepetition.length_tuples, List.length_zipIdx]

private theorem map_tuples {β γ : Type*} (f : β → γ) (l : List β) :
    ∀ k : ℕ, (LabelCoverRepetition.tuples k l).map (fun e i => f (e i)) =
      LabelCoverRepetition.tuples k (l.map f)
  | 0 => by
    simp only [LabelCoverRepetition.tuples, List.map_cons, List.map_nil]
    congr 1
    exact funext fun i => i.elim0
  | k + 1 => by
    simp only [LabelCoverRepetition.tuples, List.map_flatMap, List.flatMap_map, List.map_map]
    refine List.flatMap_congr fun a _ => ?_
    rw [← map_tuples f l k, List.map_map]
    refine List.map_congr_left fun t _ => funext fun i => ?_
    exact Fin.cases rfl (fun _ => rfl) i

private theorem nodup_tuples {β : Type*} {l : List β} (hl : l.Nodup) :
    ∀ k : ℕ, (LabelCoverRepetition.tuples k l).Nodup
  | 0 => by simp [LabelCoverRepetition.tuples]
  | k + 1 => by
    rw [LabelCoverRepetition.tuples, List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_tuples hl k).map fun t₁ t₂ h => ?_, ?_⟩
    · exact funext fun j => by simpa using congrFun h j.succ
    · refine hl.imp fun hne x hx₁ hx₂ => ?_
      obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨t₂, _, h⟩ := List.mem_map.mp hx₂
      exact hne (by simpa using (congrFun h 0).symm)

private theorem sum_flatMap_nat {β : Type*} (l : List β) (f : β → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_map_tuples {β : Type*} (l : List β) :
    ∀ (k : ℕ) (f : (Fin k → β) → ℕ),
      ((LabelCoverRepetition.tuples k l).map f).sum =
        ∑ t : Fin k → Fin l.length, f fun i => l.get (t i)
  | 0, f => by
    have h (t : Fin 0 → Fin l.length) : (fun i => l.get (t i)) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [LabelCoverRepetition.tuples, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, h, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  | k + 1, f => by
    rw [LabelCoverRepetition.tuples, List.map_flatMap, sum_flatMap_nat,
      ← Fin.sum_univ_fun_getElem]
    simp only [List.map_map, sum_map_tuples l k, Function.comp_apply]
    rw [← (Fin.consEquiv fun _ => Fin l.length).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    congr 1
    exact funext fun i => Fin.cases (by simp) (fun _ => by simp) i

private theorem mul_sum_map_le {β : Type*} (l : List β) (c : ℕ) (f g : β → ℕ)
    (h : ∀ x ∈ l, c * f x ≤ g x) : c * (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem satisfiable_smoothIncidence [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) {G : Graph (α → α → Bool)} (hG : (G.toGraph id).Satisfiable) :
    ((smoothIncidence pairs fallback t G).toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hG
  let edge (idx : ℕ) : Edge (α → α → Bool) := G.edges.getD idx ⟨0, 0, fun _ _ => false⟩
  let ℓ (u : ℕ) : Fin (t + 1) → α × α := fun i =>
    let d := edge (LabelCoverRepetition.tupleDecode (t + 1) u i)
    (σ d.src, σ d.dst)
  let r (v : ℕ) : (Fin t → α × α) × α :=
    let w := (Nat.unpair (Nat.unpair v).2).1
    let z := (Nat.unpair (Nat.unpair v).2).2
    (fun rIdx =>
      let d := edge (LabelCoverRepetition.tupleDecode t w rIdx)
      (σ d.src, σ d.dst), σ z)
  refine (satisfiable_toGraph_projectionEval_iff _).2 ⟨ℓ, r, fun d hd => ?_⟩
  obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨j, _, hd⟩ := List.mem_flatMap.mp hd
  have hmem := LabelCoverRepetition.mem_tuples.mp he
  have hedge (i : Fin (t + 1)) : edge (e i).2 = (e i).1 := by
    simp only [edge, List.getD_eq_getElem?_getD, List.mk_mem_zipIdx_iff_getElem?.mp (hmem i),
      Option.getD_some]
  obtain ⟨k, hk⟩ := List.get_of_mem (List.fst_mem_of_mem_zipIdx (hmem j))
  have hrep : LabelCoverIncidence.repair pairs fallback (e j).1.constraint
      (σ (e j).1.src, σ (e j).1.dst) = (σ (e j).1.src, σ (e j).1.dst) :=
    LabelCoverIncidence.repair_eq pairs fallback (hk ▸ hσ k)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> simp [smoothEdge, ℓ, r, hedge, hrep]

private theorem fst_eq_of_mem_smoothBlock (pairs : List (α × α)) (fallback : α × α) {t : ℕ}
    (e : Fin (t + 1) → Edge (α → α → Bool) × ℕ) {x : ℕ × ℕ}
    (hx : x ∈ ((List.finRange (t + 1)).flatMap fun j =>
        [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true]).map
          fun d => (d.src, d.dst)) :
    x.1 = LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2 := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, hd⟩ := List.mem_flatMap.mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> rfl

private theorem noParallelEdges_smoothIncidence (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    {G : Graph (α → α → Bool)} (hG : G.IsLoopless) :
    (smoothIncidence pairs fallback t G).NoParallelEdges := by
  unfold Graph.NoParallelEdges smoothIncidence
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun e he => ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · have hne : (e j).1.src ≠ (e j).1.dst :=
        hG _ (List.fst_mem_of_mem_zipIdx (LabelCoverRepetition.mem_tuples.mp he j))
      simpa [smoothEdge] using hne
    · refine (List.nodup_finRange (t + 1)).imp fun hne x hx₁ hx₂ => ?_
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
        exact hne (Fin.ext (by simpa [smoothEdge] using congrArg (fun p => (Nat.unpair p.2).1) h))
  · have hnodup : ((LabelCoverRepetition.tuples (t + 1) G.edges.zipIdx).map
        fun e => LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2).Nodup := by
      have hmap : ((LabelCoverRepetition.tuples (t + 1) G.edges.zipIdx).map
          fun e i => (e i).2).Nodup := by
        rw [map_tuples, List.zipIdx_map_snd]
        exact nodup_tuples List.nodup_range' (t + 1)
      rw [show (fun e : Fin (t + 1) → Edge (α → α → Bool) × ℕ =>
            LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2) =
          LabelCoverRepetition.tupleCode (t + 1) ∘ fun e i => (e i).2 from rfl, ← List.map_map]
      exact hmap.map (LabelCoverRepetition.tupleCode_injective (t + 1))
    refine List.Pairwise.of_map (fun e => LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2)
      (fun e₁ e₂ hne x hx₁ hx₂ => ?_) hnodup
    exact hne ((fst_eq_of_mem_smoothBlock pairs fallback e₁ hx₁).symm.trans
      (fst_eq_of_mem_smoothBlock pairs fallback e₂ hx₂))

private theorem isSmooth_smoothIncidence [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (G : Graph (α → α → Bool)) :
    (smoothIncidence pairs fallback t G).IsSmooth (1 / ((t : ℝ) + 1)) := by
  intro u x₁ x₂ hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  have hnat :
      (t + 1) * ((smoothIncidence pairs fallback t G).edges.countP
          fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂)) ≤
        (smoothIncidence pairs fallback t G).edges.countP fun d => decide (d.src = u) := by
    unfold smoothIncidence
    rw [List.countP_flatMap, List.countP_flatMap]
    refine mul_sum_map_le _ (t + 1) _ _ fun e _ => ?_
    simp only [Function.comp_apply, List.countP_flatMap, ← Fin.sum_univ_def]
    by_cases hsrc : LabelCoverRepetition.tupleCode (t + 1) (fun i => (e i).2) = u
    · have hdeg :
          (∑ j : Fin (t + 1),
              [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true].countP
                fun d => decide (d.src = u)) = 2 * (t + 1) := by
        simp [smoothEdge, hsrc, Nat.mul_comm]
      have hcoll :
          (∑ j : Fin (t + 1),
              [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true].countP
                fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂)) ≤ 2 := by
        calc ∑ j : Fin (t + 1),
              [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true].countP
                (fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂))
            = [smoothEdge pairs fallback e j₀ false, smoothEdge pairs fallback e j₀ true].countP
                (fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂)) := by
              refine Finset.sum_eq_single j₀ (fun j _ hj => ?_)
                (fun h => (h (Finset.mem_univ _)).elim)
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
              have hneq (s : Bool) :
                  (smoothEdge pairs fallback e j s).constraint x₁ ≠
                    (smoothEdge pairs fallback e j s).constraint x₂ := fun h =>
                hj₀ (by simpa [smoothEdge, hr] using congrFun (congrArg Prod.fst h) r)
              simp [hneq false, hneq true]
          _ ≤ 2 := List.countP_le_length
      rw [hdeg]
      exact (Nat.mul_le_mul_left (t + 1) hcoll).trans_eq (Nat.mul_comm _ _)
    · have hzero :
          (∑ j : Fin (t + 1),
              [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true].countP
                fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [smoothEdge, hsrc]
      rw [hzero, mul_zero]
      exact Nat.zero_le _
  have hreal : (((t : ℝ) + 1) *
      ((smoothIncidence pairs fallback t G).edges.countP
        fun d => decide (d.src = u ∧ d.constraint x₁ = d.constraint x₂) : ℕ)) ≤
      ((smoothIncidence pairs fallback t G).edges.countP fun d => decide (d.src = u) : ℕ) := by
    exact_mod_cast hnat
  rw [one_div_mul_eq_div, le_div_iff₀' (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
  exact hreal

private theorem card_image_smoothIncidence_ge [Fintype α] [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (G : Graph (α → α → Bool)) :
    ∀ d ∈ (smoothIncidence pairs fallback t G).edges,
      (Fintype.card α ^ 2) ^ t ≤ (Finset.univ.image d.constraint).card := by
  intro d hd
  obtain ⟨e, _, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨j, _, hd⟩ := List.mem_flatMap.mp hd
  have hsurj (s : Bool) :
      Function.Surjective (Prod.fst ∘ (smoothEdge pairs fallback e j s).constraint) := by
    intro z
    refine ⟨j.insertNth fallback z, funext fun r => ?_⟩
    simp [smoothEdge]
  have hge (s : Bool) :
      (Fintype.card α ^ 2) ^ t ≤
        (Finset.univ.image (smoothEdge pairs fallback e j s).constraint).card := by
    calc (Fintype.card α ^ 2) ^ t
        = Fintype.card (Fin t → α × α) := by simp [sq]
      _ = (Finset.univ : Finset (Fin t → α × α)).card := Finset.card_univ.symm
      _ = ((Finset.univ.image (smoothEdge pairs fallback e j s).constraint).image Prod.fst).card :=
        by rw [Finset.image_image, Finset.image_univ_of_surjective (hsurj s)]
      _ ≤ (Finset.univ.image (smoothEdge pairs fallback e j s).constraint).card :=
        Finset.card_image_le
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact hge false
  · exact hge true

private theorem countP_smoothIncidence_eq (pairs : List (α × α)) (fallback : α × α) (t : ℕ)
    (G : Graph (α → α → Bool))
    (Q : Edge ((Fin (t + 1) → α × α) → (Fin t → α × α) × α) → Bool) :
    (smoothIncidence pairs fallback t G).edges.countP Q =
      ∑ j : Fin (t + 1), ∑ idx' : Fin t → Fin G.edges.zipIdx.length,
        ∑ p : Fin G.edges.zipIdx.length,
          [smoothEdge pairs fallback
              (fun i => G.edges.zipIdx.get
                (j.insertNth (α := fun _ => Fin G.edges.zipIdx.length) p idx' i)) j false,
           smoothEdge pairs fallback
              (fun i => G.edges.zipIdx.get
                (j.insertNth (α := fun _ => Fin G.edges.zipIdx.length) p idx' i)) j true].countP
            Q := by
  set z := G.edges.zipIdx
  have h1 : (smoothIncidence pairs fallback t G).edges.countP Q =
      ∑ idx : Fin (t + 1) → Fin z.length, ∑ j : Fin (t + 1),
        [smoothEdge pairs fallback (fun i => z.get (idx i)) j false,
         smoothEdge pairs fallback (fun i => z.get (idx i)) j true].countP Q := by
    unfold smoothIncidence
    rw [List.countP_flatMap, sum_map_tuples]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [Function.comp_apply, List.countP_flatMap, ← Fin.sum_univ_def]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (Fin.insertNthEquiv (fun _ => Fin z.length) j).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

private theorem one_le_countP_smoothPair [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) {t : ℕ} (e : Fin (t + 1) → Edge (α → α → Bool) × ℕ) (j : Fin (t + 1))
    (τ : ℕ → (Fin (t + 1) → α × α) × ((Fin t → α × α) × α))
    (hgood : (e j).1.constraint
      (LabelCoverIncidence.repair pairs fallback (e j).1.constraint
        ((τ (LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2)).1 j)).1
      (LabelCoverIncidence.repair pairs fallback (e j).1.constraint
        ((τ (LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2)).1 j)).2 = true)
    (hbad : (e j).1.constraint
      (τ (Nat.pair j.val
        (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e (j.succAbove r)).2)
          (e j).1.src))).2.2
      (τ (Nat.pair j.val
        (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e (j.succAbove r)).2)
          (e j).1.dst))).2.2 = false) :
    1 ≤ [smoothEdge pairs fallback e j false, smoothEdge pairs fallback e j true].countP
      (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) := by
  let σ (v : ℕ) : α :=
    (τ (Nat.pair j.val
      (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (e (j.succAbove r)).2) v))).2.2
  let q := LabelCoverIncidence.repair pairs fallback (e j).1.constraint
    ((τ (LabelCoverRepetition.tupleCode (t + 1) fun i => (e i).2)).1 j)
  have hfail (s : Bool)
      (hs : (if s then q.2 else q.1) ≠ σ (if s then (e j).1.dst else (e j).1.src)) :
      (!projectionEval (smoothEdge pairs fallback e j s).constraint
        (τ (smoothEdge pairs fallback e j s).src)
        (τ (smoothEdge pairs fallback e j s).dst)) = true := by
    simp only [projectionEval, Bool.not_eq_true', decide_eq_false_iff_not]
    intro h
    exact hs (by simpa only [smoothEdge, q, σ] using congrArg Prod.snd h)
  by_cases h₁ : q.1 = σ (e j).1.src
  · have h₂ : q.2 ≠ σ (e j).1.dst := fun h₂ => by
      have hg : (e j).1.constraint q.1 q.2 = true := hgood
      rw [h₁, h₂] at hg
      exact Bool.noConfusion (hg.symm.trans hbad)
    exact List.countP_pos_iff.mpr ⟨smoothEdge pairs fallback e j true, by simp, hfail true h₂⟩
  · exact List.countP_pos_iff.mpr ⟨smoothEdge pairs fallback e j false, by simp, hfail false h₁⟩

private theorem unsatVal_le_sum_insertNth [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (G : Graph (α → α → Bool)) (hm : 0 < G.edges.length)
    (hR : ∀ d ∈ G.edges, ∀ p,
      d.constraint (LabelCoverIncidence.repair pairs fallback d.constraint p).1
        (LabelCoverIncidence.repair pairs fallback d.constraint p).2 = true)
    (τ : ℕ → (Fin (t + 1) → α × α) × ((Fin t → α × α) × α))
    (j : Fin (t + 1)) (idx' : Fin t → Fin G.edges.zipIdx.length) :
    (G.edges.length : ℝ) * (G.toGraph id).unsatVal ≤
      (∑ p : Fin G.edges.zipIdx.length,
        [smoothEdge pairs fallback
            (fun i => G.edges.zipIdx.get
              (j.insertNth (α := fun _ => Fin G.edges.zipIdx.length) p idx' i)) j false,
         smoothEdge pairs fallback
            (fun i => G.edges.zipIdx.get
              (j.insertNth (α := fun _ => Fin G.edges.zipIdx.length) p idx' i)) j true].countP
          (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) : ℕ) := by
  let z := G.edges.zipIdx
  let σ (v : ℕ) : α :=
    (τ (Nat.pair j.val
      (Nat.pair (LabelCoverRepetition.tupleCode t fun r => (z.get (idx' r)).2) v))).2.2
  have hval := (G.toGraph id).unsatVal_le σ
  rw [Graph.unsatFrac_toGraph] at hval
  have hmul : (G.edges.length : ℝ) * (G.toGraph id).unsatVal ≤
      (G.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) : ℝ) :=
    (le_div_iff₀' (by exact_mod_cast hm : (0 : ℝ) < G.edges.length)).mp
      (by simpa only [id_eq] using hval)
  refine hmul.trans (Nat.cast_le.mpr ?_)
  have hzip : G.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) =
      ∑ p : Fin z.length,
        if !(z.get p).1.constraint (σ (z.get p).1.src) (σ (z.get p).1.dst) then 1 else 0 := by
    have h1 : G.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) =
        z.countP (fun x => !x.1.constraint (σ x.1.src) (σ x.1.dst)) := by
      change G.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) =
        z.countP ((fun d : Edge (α → α → Bool) => !d.constraint (σ d.src) (σ d.dst)) ∘ Prod.fst)
      rw [← List.countP_map, List.zipIdx_map_fst]
    rw [h1, ← List.sum_map_eq_countP
        (f := fun x : Edge (α → α → Bool) × ℕ =>
          if !x.1.constraint (σ x.1.src) (σ x.1.dst) then 1 else 0)
        (p := fun x : Edge (α → α → Bool) × ℕ => !x.1.constraint (σ x.1.src) (σ x.1.dst))
        (fun _ _ => rfl),
      ← Fin.sum_univ_fun_getElem]
    rfl
  rw [hzip]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with hbad
  · let e := fun i => z.get (j.insertNth (α := fun _ => Fin z.length) p idx' i)
    have hej : e j = z.get p := by simp [e]
    have her (r : Fin t) : e (j.succAbove r) = z.get (idx' r) := by simp [e]
    refine one_le_countP_smoothPair pairs fallback e j τ ?_ ?_
    · simpa only [hej] using hR _ (List.fst_mem_of_mem_zipIdx (List.get_mem z p)) _
    · simpa only [σ, hej, her, Bool.not_eq_true'] using hbad
  · exact Nat.zero_le _

private theorem half_unsatVal_le_smoothIncidence [DecidableEq α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (G : Graph (α → α → Bool))
    (hR : ∀ d ∈ G.edges, ∀ p,
      d.constraint (LabelCoverIncidence.repair pairs fallback d.constraint p).1
        (LabelCoverIncidence.repair pairs fallback d.constraint p).2 = true) :
    (G.toGraph id).unsatVal / 2 ≤
      ((smoothIncidence pairs fallback t G).toGraph projectionEval).unsatVal := by
  let : Nonempty α := ⟨fallback.1⟩
  rcases eq_or_ne G.edges [] with hnil | hne
  · have : IsEmpty (Fin G.edges.length) := ⟨fun i => by simpa [hnil] using i.isLt⟩
    rw [(G.toGraph id).unsatVal_of_isEmpty, zero_div]
    exact ((smoothIncidence pairs fallback t G).toGraph projectionEval).unsatVal_nonneg
  have hm : 0 < G.edges.length := List.length_pos_iff.mpr hne
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_
  have htot :
      (((t + 1 : ℕ) : ℝ) * (G.edges.length : ℝ) ^ t *
          ((G.edges.length : ℝ) * (G.toGraph id).unsatVal)) ≤
        ((smoothIncidence pairs fallback t G).edges.countP
          (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) : ℝ) := by
    rw [countP_smoothIncidence_eq]
    calc (((t + 1 : ℕ) : ℝ) * (G.edges.length : ℝ) ^ t *
            ((G.edges.length : ℝ) * (G.toGraph id).unsatVal))
        = ∑ _j : Fin (t + 1), ∑ _idx' : Fin t → Fin G.edges.zipIdx.length,
            (G.edges.length : ℝ) * (G.toGraph id).unsatVal := by
          simp [List.length_zipIdx, mul_assoc]
      _ ≤ ∑ j : Fin (t + 1), ∑ idx' : Fin t → Fin G.edges.zipIdx.length,
            ((∑ p : Fin G.edges.zipIdx.length,
              [smoothEdge pairs fallback
                  (fun i => G.edges.zipIdx.get
                    (j.insertNth (α := fun _ => Fin G.edges.zipIdx.length) p idx' i)) j false,
               smoothEdge pairs fallback
                  (fun i => G.edges.zipIdx.get
                    (j.insertNth (α := fun _ => Fin G.edges.zipIdx.length) p idx' i)) j true].countP
                (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun idx' _ =>
            unsatVal_le_sum_insertNth pairs fallback t G hm hR τ j idx'
      _ = _ := by simp only [Nat.cast_sum]
  rw [Graph.unsatFrac_toGraph, length_edges_smoothIncidence]
  have hden : (0 : ℝ) < ((G.edges.length ^ (t + 1) * ((t + 1) * 2) : ℕ) : ℝ) := by
    push_cast
    positivity
  rw [le_div_iff₀ hden]
  calc (G.toGraph id).unsatVal / 2 * ((G.edges.length ^ (t + 1) * ((t + 1) * 2) : ℕ) : ℝ)
      = ((t + 1 : ℕ) : ℝ) * (G.edges.length : ℝ) ^ t *
          ((G.edges.length : ℝ) * (G.toGraph id).unsatVal) := by
        push_cast
        ring
    _ ≤ _ := htot

/-! #### Main theorems for `reduce` -/

/-- **Perfect completeness of the smooth incidence reduction**: every satisfiable binary CSP maps
to a satisfiable Label Cover instance, provided `pairs` enumerates all pairs of symbols. -/
theorem satisfiable_reduce [DecidableEq α] (pairs : List (α × α)) (hpairs : ∀ p, p ∈ pairs)
    (a b : α) (t : ℕ) {G : Graph (α → α → Bool)} (hG : (G.toGraph id).Satisfiable) :
    ((reduce pairs a b t G).toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hG
  have hnone : G.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) = false :=
    List.any_eq_false.mpr fun d hd => by
      obtain ⟨i, rfl⟩ := List.get_of_mem hd
      simpa using ⟨σ (G.edges.get i).src, σ (G.edges.get i).dst, hpairs _, hσ i⟩
  rw [reduce, hnone]
  exact satisfiable_smoothIncidence pairs (a, a) t ⟨σ, hσ⟩

/-- **The smooth incidence reduction of a loopless binary CSP has no parallel edges**, including on
the `badGraph` fallback branch. -/
theorem noParallelEdges_reduce [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    {G : Graph (α → α → Bool)} (hG : G.IsLoopless) :
    (reduce pairs a b t G).NoParallelEdges := by
  unfold reduce
  split
  · exact noParallelEdges_smoothIncidence pairs (a, a) t (isLoopless_badGraph a b)
  · exact noParallelEdges_smoothIncidence pairs (a, a) t hG

/-- **Unconditional `1 / (t + 1)`-smoothness**: every output of `reduce` is `1 / (t + 1)`-smooth. -/
theorem isSmooth_reduce [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    (reduce pairs a b t G).IsSmooth (1 / ((t : ℝ) + 1)) := by
  unfold reduce
  split
  · exact isSmooth_smoothIncidence pairs (a, a) t (badGraph a b)
  · exact isSmooth_smoothIncidence pairs (a, a) t G

/-- **Large projection images**: every edge projection of `reduce pairs a b t G` has image
cardinality at least `(|α| ^ 2) ^ t`. -/
theorem card_image_reduce_ge [Fintype α] [DecidableEq α] (pairs : List (α × α)) (a b : α) (t : ℕ)
    (G : Graph (α → α → Bool)) :
    ∀ d ∈ (reduce pairs a b t G).edges,
      (Fintype.card α ^ 2) ^ t ≤ (Finset.univ.image d.constraint).card := by
  unfold reduce
  split
  · exact card_image_smoothIncidence_ge pairs (a, a) t (badGraph a b)
  · exact card_image_smoothIncidence_ge pairs (a, a) t G

/-- **Soundness of the smooth incidence reduction**: when `a ≠ b` and `(b, b) ∈ pairs`, the
unsatisfiability value of `reduce pairs a b t G` is at least `min (G.unsatVal / 2) (1 / 4)`. -/
theorem min_half_unsatVal_le_reduce [DecidableEq α] (pairs : List (α × α)) (a b : α)
    (hbb : (b, b) ∈ pairs) (hab : a ≠ b) (t : ℕ) (G : Graph (α → α → Bool)) :
    min ((G.toGraph id).unsatVal / 2) (1 / 4) ≤
      ((reduce pairs a b t G).toGraph projectionEval).unsatVal := by
  by_cases hnone : G.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) = true
  · rw [reduce, ite_eq_left hnone]
    have hbad : ∀ d ∈ (badGraph a b).edges, ∀ p,
        d.constraint (LabelCoverIncidence.repair pairs (a, a) d.constraint p).1
          (LabelCoverIncidence.repair pairs (a, a) d.constraint p).2 = true := by
      intro d hd p
      simp only [badGraph, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · unfold LabelCoverIncidence.repair
        split_ifs with hp
        · exact hp
        · cases hfind : pairs.find? (fun q => decide (q.1 = a ∧ q.2 = a)) with
          | none => simp
          | some q => simpa only [Option.getD_some] using List.find?_some hfind
      · exact LabelCoverIncidence.satisfies_repair pairs (a, a)
          (List.any_eq_true.mpr ⟨(b, b), hbb, by simp⟩) p
    have h := half_unsatVal_le_smoothIncidence pairs (a, a) t (badGraph a b) hbad
    rw [unsatVal_badGraph a b hab] at h
    exact (min_le_right _ _).trans (by linarith)
  · rw [reduce, ite_eq_right hnone]
    refine (min_le_left _ _).trans
      (half_unsatVal_le_smoothIncidence pairs (a, a) t G fun d hd => ?_)
    exact LabelCoverIncidence.satisfies_repair pairs (a, a) (by
      simpa using List.any_eq_false.mp (Bool.eq_false_iff.mpr hnone) d hd)

/-! #### Concrete boundary and non-vacuity checks -/

private example : ((badGraph false true).toGraph id).unsatVal = 1 / 2 :=
  unsatVal_badGraph false true (by decide)

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let H := reduce pairs false true 1 (badGraph false true)
    H.IsSmooth (1 / 2) ∧ H.NoParallelEdges ∧
      (∀ d ∈ H.edges, 4 ≤ (Finset.univ.image d.constraint).card) ∧
      (1 / 4 : ℝ) ≤ (H.toGraph projectionEval).unsatVal := by
  refine ⟨?_, noParallelEdges_reduce _ false true 1 (isLoopless_badGraph false true), ?_, ?_⟩
  · have h := isSmooth_reduce
      [(false, false), (false, true), (true, false), (true, true)] false true 1
      (badGraph false true)
    norm_num at h
    exact h
  · simpa using card_image_reduce_ge
      [(false, false), (false, true), (true, false), (true, true)] false true 1
      (badGraph false true)
  · have h := min_half_unsatVal_le_reduce
      [(false, false), (false, true), (true, false), (true, true)] false true (by simp)
      (by decide) 1 (badGraph false true)
    rw [unsatVal_badGraph false true (by decide)] at h
    norm_num at h
    exact h

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let H := LabelCoverRepetition.pow 2 (reduce pairs false true 1 (badGraph false true))
    H.IsSmooth (1 / 2) ∧ ∀ d ∈ H.edges, 16 ≤ (Finset.univ.image d.constraint).card := by
  refine ⟨LabelCoverRepetition.isSmooth_pow 2 ?_, ?_⟩
  · have h := isSmooth_reduce
      [(false, false), (false, true), (true, false), (true, true)] false true 1
      (badGraph false true)
    norm_num at h
    exact h
  · have h := LabelCoverRepetition.card_image_pow_ge 2 (minImg := 4) (by
      simpa using card_image_reduce_ge
        [(false, false), (false, true), (true, false), (true, true)] false true 1
        (badGraph false true))
    simpa using h

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let G : Graph (Bool → Bool → Bool) := ⟨0, []⟩
    ((reduce pairs false true 1 G).toGraph projectionEval).Satisfiable ∧
      (reduce pairs false true 1 G).NoParallelEdges :=
  ⟨satisfiable_reduce _ (by rintro ⟨_ | _, _ | _⟩ <;> simp) false true 1
      ⟨fun _ => false, fun i => i.elim0⟩,
   noParallelEdges_reduce _ false true 1 (Graph.isLoopless_of_edges_eq_nil rfl)⟩

private example :
    let pairs : List (Bool × Bool) :=
      [(false, false), (false, true), (true, false), (true, true)]
    let loopGraph : Graph (Bool → Bool → Bool) := ⟨1, [⟨0, 0, fun _ _ => true⟩]⟩
    ¬ (reduce pairs false true 0 loopGraph).NoParallelEdges := by
  decide

end LabelCoverSmooth

end Cslib.PCP.Encoded
