/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceRealization
public import CslibFrontier.Computability.Circuit.Rectifier.Basic
import Mathlib.Data.Set.Card

/-!
# Rectifier circuits and realizations of distances

The arcs of a graph that realizes distances from sources to sinks form a rectifier circuit. It
computes the Boolean matrix that says which distances are finite. So lower bounds on rectifier
circuits are lower bounds on realizations with auxiliary vertices, whatever the weights are.

## Main results

* `Cslib.Circuits.orComplexity_le_ncard_of_isDistanceRealization`: a realization has at least as
  many arcs as the smallest rectifier circuit.
* `Cslib.Circuits.ncard_le_ncard_of_isDistanceRealization`: if no two sources have finite distances
  to the same two sinks, then auxiliary vertices do not save any arcs.

The other direction does not hold in general, even if all finite distances are `0`. A
`RectifierCircuit` may have walks between two inputs, which would be finite distances.
-/

public section

namespace Cslib.Circuits

open Algorithms.ShortestPaths

variable {α β W G : Type*} [AddCommMonoid G] [LinearOrder G]
  [DecidableEq α] [DecidableEq β] {M : β → α → WithTop G} {A : Matrix α β Bool}

/-- **Rectifier circuits bound realizations from below**: a graph that realizes a block of distances
from `β` to `α` has at least `orComplexity A` arcs, where `A` says which of them are finite. The
weights do not matter. -/
theorem orComplexity_le_ncard_of_isDistanceRealization [Finite W] {H : W → W → WithTop G}
    {f : β ⊕ α → W} (h : IsDistanceRealization H f (zeroDiag (blockGraph M)))
    (hA : ∀ i j, A i j = true ↔ M j i ≠ ⊤) :
    orComplexity A ≤ {e : W × W | H e.1 e.2 ≠ ⊤}.ncard := by
  classical
  obtain ⟨e, he, hfe⟩ := h
  have hfin : {e : W × W | H e.1 e.2 ≠ ⊤}.Finite := Set.toFinite _
  -- Vertices of the block with an infinite distance are different.
  have hinj {x y : β ⊕ α} (hxy : f x = f y) : zeroDiag (blockGraph M) x y = 0 := by
    rw [← hfe, hxy, he.self]
  let C : RectifierCircuit α β W :=
    { edges := hfin.toFinset
      inp := ⟨fun j => f (.inl j), fun j j' hj => by simpa [zeroDiag, blockGraph] using hinj hj⟩
      out := ⟨fun i => f (.inr i), fun i i' hi => by simpa [zeroDiag, blockGraph] using hinj hi⟩
      disjoint_poles := Set.disjoint_iff_forall_ne.mpr <| by
        rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ hij
        simpa [zeroDiag, blockGraph] using hinj hij.symm }
  have toWalk : ∀ {x y : W} (p), (distanceGraph H).IsWalk (fun _ => True) x y p →
      Nonempty (C.Walk x y) := by
    intro x y p
    induction p generalizing x with
    | nil => rintro rfl; exact ⟨.nil _⟩
    | cons a p ih =>
      rintro ⟨rfl, -, hp⟩
      obtain ⟨q⟩ := ih hp
      exact ⟨.cons (hfin.mem_toFinset.mpr a.property) q⟩
  have ofWalk {x y : W} (q : C.Walk x y) : e x y ≠ ⊤ := by
    induction q with
    | nil u => simp [he.self]
    | cons hu _ ih =>
      exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr
        ⟨ne_top_of_le_ne_top (hfin.mem_toFinset.mp hu) (he.le _ _), ih⟩) (he.tri _ _ _)
  have hM (i : α) (j : β) : e (f (.inl j)) (f (.inr i)) = M j i := by
    simp [hfe, zeroDiag, blockGraph]
  have hC : C.Computes A := fun i j => by
    rw [hA, ← hM]
    refine ⟨fun hne => ?_, fun ⟨q⟩ => ofWalk q⟩
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨p, hp, -⟩ := he.walk _ _ w hw.symm
    exact toWalk p hp
  refine hC.orComplexity_le.trans_eq ?_
  rw [RectifierCircuit.size, Set.ncard_eq_toFinset_card _ hfin]

/-- **Distances without rectangles cannot be compressed**: if no two sources have finite distances
to the same two sinks, then every realization has at least as many arcs as there are finite
distances, whatever the weights and the auxiliary vertices. -/
theorem ncard_le_ncard_of_isDistanceRealization [Finite α] [Finite β] [Finite W]
    {H : W → W → WithTop G} {f : β ⊕ α → W}
    (h : IsDistanceRealization H f (zeroDiag (blockGraph M)))
    (hM : ∀ j j' i i', j ≠ j' → i ≠ i' → M j i ≠ ⊤ → M j i' ≠ ⊤ → M j' i ≠ ⊤ → M j' i' = ⊤) :
    {e : β × α | M e.1 e.2 ≠ ⊤}.ncard ≤ {e : W × W | H e.1 e.2 ≠ ⊤}.ncard := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let A : Matrix α β Bool := Matrix.of fun i j => decide (M j i ≠ ⊤)
  have hA : IsRectangleFreeMatrix A 2 := fun I J hI hJ hIJ => by
    obtain ⟨i, i', hi, rfl⟩ := Finset.card_eq_two.mp hI
    obtain ⟨j, j', hj, rfl⟩ := Finset.card_eq_two.mp hJ
    simp only [A, Matrix.of_apply, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq] at hIJ
    exact hIJ.2.2 (hM j j' i i' hj hi hIJ.1.1 hIJ.2.1 hIJ.1.2)
  have hle := orComplexity_le_ncard_of_isDistanceRealization h (A := A) (by simp [A])
  rw [orComplexity_eq_boolMatrixWeight_of_isRectangleFree_two hA, Nat.cast_le] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [Set.ncard_eq_toFinset_card', boolMatrixWeight]
  exact Finset.card_bij (fun e _ => (e.2, e.1)) (by simp [A]) (by simp +contextual [Prod.ext_iff])
    fun e he => ⟨(e.2, e.1), by simpa [A] using he, rfl⟩

end Cslib.Circuits
