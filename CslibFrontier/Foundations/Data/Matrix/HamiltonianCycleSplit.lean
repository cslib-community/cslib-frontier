/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
import CslibFrontier.Foundations.GroupTheory.Perm.InsertTwo

/-!
# Splitting a vertex keeps the Hamiltonian cycle sum

Read a square matrix `M` over `α` as arc weights of the complete directed graph on `α`. Split a
vertex `a` into `a` and a new vertex `none`: the only arc leaving `a` goes to `none`, with weight
`1`, and `none` takes over the arcs that left `a` (`Matrix.splitVertex`). Every Hamiltonian cycle
of the new graph of nonzero weight enters `none` from `a`, so contracting that arc is a bijection
onto the Hamiltonian cycles of the old graph that keeps the weights
(`Matrix.hamiltonianCycleSum_splitVertex`).

This is the padding step in the proof of Corollary 6 of the manuscript of #8623
[Anonymous, Section 11][Anonymous2026MonotoneCNF]: splitting a vertex into a forced path pads a
projection of `HC_m` to any larger order, and each entry of `M` labels at most one arc of the new
matrix.

## Main definitions

* `Matrix.splitVertex`: the matrix with vertex `a` split along a forced arc.

## Main results

* `Matrix.hamiltonianCycleSum_splitVertex`: splitting a vertex keeps the Hamiltonian cycle sum.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 11][Anonymous2026MonotoneCNF]
-/

public section

namespace Matrix

open Equiv Equiv.Perm.Insertion Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommSemiring R]

/-- Split vertex `a` of the arc weights `M` along a forced arc `a → none` of weight `1`: the new
vertex `none` takes over the arcs leaving `a`, and `a` keeps only the forced arc. -/
@[expose] def splitVertex (M : Matrix α α R) (a : α) : Matrix (Option α) (Option α) R
  | some i, some j => if i = a then 0 else M i j
  | some i, none => if i = a then 1 else 0
  | none, some j => M a j
  | none, none => 0

/-- A permutation is one cycle through all of a type when every two elements are in the same
cycle. -/
private theorem isCycleOn_univ_iff {β : Type*} (f : Perm β) :
    f.IsCycleOn Set.univ ↔ ∀ x y, f.SameCycle x y :=
  ⟨fun h x y => h.2 (Set.mem_univ x) (Set.mem_univ y),
    fun h => ⟨Set.bijOn_univ.2 f.bijective, fun x _ y _ => h x y⟩⟩

omit [Fintype α] in
/-- Inserting the new vertex after `a` keeps a permutation one cycle through all vertices. -/
private theorem isCycleOn_insertAfter_iff [Finite α] (a : α) (σ : Perm α) :
    (insertAfter σ a).IsCycleOn Set.univ ↔ σ.IsCycleOn Set.univ := by
  rw [isCycleOn_univ_iff, isCycleOn_univ_iff]
  exact ⟨fun h x y => (sameCycle_iff σ a (some x) (some y)).1 (h _ _),
    fun h u v => (sameCycle_iff σ a u v).2 (h _ _)⟩

/-- The weight of `insertAfter σ a` in the split graph is the weight of `σ`. -/
private theorem prod_splitVertex_insertAfter (M : Matrix α α R) (a : α) (σ : Perm α) :
    ∏ o, splitVertex M a o (insertAfter σ a o) = ∏ i, M i (σ i) := by
  rw [Fintype.prod_option, insertAfter_none, Fintype.prod_eq_mul_prod_compl a,
    Fintype.prod_eq_mul_prod_compl a, insertAfter_at]
  simp only [splitVertex, ite_true, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi : i ≠ a := by simpa using hi
  rw [insertAfter_other σ a i hi]
  simp [hi]

/-- **Splitting a vertex keeps the Hamiltonian cycle sum.** -/
theorem hamiltonianCycleSum_splitVertex (M : Matrix α α R) (a : α) :
    (splitVertex M a).hamiltonianCycleSum = M.hamiltonianCycleSum := by
  classical
  unfold hamiltonianCycleSum
  symm
  refine Finset.sum_bij_ne_zero (fun σ _ _ => insertAfter σ a) (fun σ hσ _ => ?_)
    (fun σ _ _ τ _ _ h => by simpa using congrArg removeNone h) (fun τ hτ hne => ?_)
    (fun σ _ _ => (prod_splitVertex_insertAfter M a σ).symm)
  · simpa [isCycleOn_insertAfter_iff] using hσ
  · -- a cycle of nonzero weight takes the forced arc out of `a`, so it is an insertion
    have hfor : τ (some a) = none := by
      by_contra hne'
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne'
      exact hne (Finset.prod_eq_zero (Finset.mem_univ (some a)) (by simp [hj, splitVertex]))
    have hins := insertAfter_removeNone τ a hfor
    refine ⟨removeNone τ, ?_, ?_, hins⟩
    · have hτc : τ.IsCycleOn Set.univ := by simpa using hτ
      rw [← hins, isCycleOn_insertAfter_iff] at hτc
      simpa using hτc
    · rw [(prod_splitVertex_insertAfter M a _).symm, hins]
      exact hne

end Matrix
