/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Assignment.TropicalRank
public import CslibFrontier.Algorithms.ShortestPaths.DistanceRealization
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Algorithms.ShortestPaths.HubGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Barvinok rank and the size of realizations

A factorization of a matrix over the (min,+) semiring is a graph with one auxiliary vertex for each
rank-one term, whose shortest distances from the rows to the columns are the entries. So matrices of
low Barvinok rank have realizations with few arcs. The converse is wrong, because auxiliary vertices
may be joined to each other and need not be joined to every row and column.

## Main results

* `exists_isDistanceRealization_ncard_le_barvinokRank`: a matrix of Barvinok rank `r` has a
  realization with at most `r * (|I| + |J|)` arcs.
* `barvinokRank_eq_and_exists_isDistanceRealization_ncard_le`: the `n × n` matrix `|i - j|` has
  Barvinok rank `n`, which is the greatest possible, and needs `n ^ 2` arcs without auxiliary
  vertices, but has a realization with at most `4 * n` arcs.
-/

public section

namespace Cslib.Algorithms.Tropical

open Lean.Assignment ShortestPaths

section Factorization

variable {I J G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [Finite I] [Finite J] [DecidableEq I] [DecidableEq J]

/-- **Low factor rank gives small realizations**: a matrix of Barvinok rank `r` is the block of
distances from `I` to `J` of a graph with `r` auxiliary vertices and at most `r * (|I| + |J|)`
arcs. -/
theorem exists_isDistanceRealization_ncard_le_barvinokRank (M : Matrix I J G) :
    ∃ H : (I ⊕ J) ⊕ Fin (barvinokRank M) → (I ⊕ J) ⊕ Fin (barvinokRank M) → WithTop G,
      IsDistanceRealization H Sum.inl (zeroDiag (blockGraph fun i j => (M i j : WithTop G))) ∧
        {e : _ × _ | H e.1 e.2 ≠ ⊤}.ncard ≤ barvinokRank M * (Nat.card I + Nat.card J) := by
  obtain ⟨X, Y, h⟩ := barvinokRank_le_iff.mp (le_refl (barvinokRank M))
  refine ⟨hubGraph (fun _ _ => ⊤) (fun v k => v.elim (fun i => X i k) fun _ => ⊤)
    (fun k v => v.elim (fun _ => ⊤) fun j => Y k j),
    (isShortestDistanceMatrix_blockGraph _).isDistanceRealization_hubGraph ?_ (by simp) ?_, ?_⟩
  · rintro (i | _) k (_ | j)
    · simp
    · rw [zeroDiag_of_ne _ Sum.inl_ne_inr]
      exact WithTop.coe_le_coe.mpr ((h i j).2 ⟨k, rfl⟩)
    all_goals simp
  · rintro (i | _) (_ | j)
    · exact .inl le_rfl
    · obtain ⟨k, hk⟩ := (h i j).1
      exact .inr ⟨k, WithTop.coe_le_coe.mpr hk.le⟩
    all_goals exact .inl le_rfl
  · rw [ncard_hubGraph]
    have h₁ : {e : (I ⊕ J) × Fin (barvinokRank M) |
        (e.1.elim (fun i => (X i e.2 : WithTop G)) fun _ => ⊤) ≠ ⊤} ⊆
          Set.range (Prod.map Sum.inl id : I × Fin (barvinokRank M) → _) := by
      rintro ⟨_ | _, _⟩ <;> simp
    have h₂ : {e : Fin (barvinokRank M) × (I ⊕ J) |
        (e.2.elim (fun _ => ⊤) fun j => (Y e.1 j : WithTop G)) ≠ ⊤} ⊆
          Set.range (Prod.map id Sum.inr : Fin (barvinokRank M) × J → _) := by
      rintro ⟨_, _ | _⟩ <;> simp
    have h₁ := Set.ncard_le_ncard h₁ (Set.toFinite _)
    have h₂ := Set.ncard_le_ncard h₂ (Set.toFinite _)
    rw [Set.ncard_range_of_injective (Sum.inl_injective.prodMap Function.injective_id)] at h₁
    rw [Set.ncard_range_of_injective (Function.injective_id.prodMap Sum.inr_injective)] at h₂
    simp only [Nat.card_prod, Nat.card_fin] at h₁ h₂
    simp only [ne_eq, not_true_eq_false, Set.ofPred_false, Set.ncard_empty, zero_add]
    rw [mul_add, mul_comm _ (Nat.card I)]
    exact add_le_add h₁ h₂

end Factorization

/-- The distances `|i - j|` from `n` sources to `n` sinks. -/
@[expose] def lineDistance (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => |(i : ℤ) - j|

/-- The Barvinok rank of `|i - j|` is as large as possible. -/
theorem barvinokRank_lineDistance (n : ℕ) : barvinokRank (lineDistance n) = n := by
  apply le_antisymm
  · refine barvinokRank_le_iff.mpr ⟨lineDistance n, lineDistance n, fun i j =>
      ⟨⟨i, by simp [lineDistance]⟩, ?_⟩⟩
    rintro _ ⟨k, rfl⟩
    exact abs_sub_le _ _ _
  · refine le_trans ?_ (tropicalRank_le_barvinokRank _)
    refine (isGreatest_tropicalRank _).2 ⟨.refl _, .refl _, (not_isTropicallySingular_iff _).mpr
      ⟨1, fun τ hτ => ?_⟩⟩
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ i := by
      by_contra! h
      exact hτ (Equiv.ext h)
    simp only [lineDistance, Matrix.of_apply, Function.Embedding.refl_apply, Equiv.Perm.one_apply,
      sub_self, abs_zero, Finset.sum_const_zero]
    refine Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.mpr ?_⟩
    rw [sub_ne_zero]
    exact fun h => hi (Fin.ext (by exact_mod_cast h.symm))

/-- A line of auxiliary vertices with arcs of weight `1` in both directions. Each source has an arc
to its place on the line, and each sink has one from there. -/
private def lineGraph (n : ℕ) :
    (Fin n ⊕ Fin n) ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n → WithTop ℤ
  | .inl (.inl i), .inr k => if i = k then 0 else ⊤
  | .inr k, .inl (.inr j) => if k = j then 0 else ⊤
  | .inr k, .inr l => if (k : ℕ) + 1 = l ∨ (l : ℕ) + 1 = k then 1 else ⊤
  | _, _ => ⊤

private theorem ncard_lineGraph_le (n : ℕ) :
    {e : _ × _ | lineGraph n e.1 e.2 ≠ ⊤}.ncard ≤ 4 * n := by
  let next (k : Fin n) : Fin n := if h : (k : ℕ) + 1 < n then ⟨k + 1, h⟩ else k
  let f : Fin 4 × Fin n → ((Fin n ⊕ Fin n) ⊕ Fin n) × ((Fin n ⊕ Fin n) ⊕ Fin n) := fun a =>
    ![(.inl (.inl a.2), .inr a.2), (.inr a.2, .inl (.inr a.2)), (.inr a.2, .inr (next a.2)),
      (.inr (next a.2), .inr a.2)] a.1
  have hnext {k l : Fin n} (h : (k : ℕ) + 1 = l) : next k = l := by
    simp [next, h]
  have hsub : {e : _ × _ | lineGraph n e.1 e.2 ≠ ⊤} ⊆ Set.range f := by
    rintro ⟨(i | i) | k, (j | j) | l⟩ he
    any_goals exact absurd rfl he
    · obtain rfl := (ite_ne_right_iff.mp he).1
      exact ⟨(0, i), rfl⟩
    · obtain rfl := (ite_ne_right_iff.mp he).1
      exact ⟨(1, k), rfl⟩
    · rcases (ite_ne_right_iff.mp he).1 with h | h
      · exact ⟨(2, k), by simp [f, hnext h]⟩
      · exact ⟨(3, l), by simp [f, hnext h]⟩
  calc _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ Nat.card (Fin 4 × Fin n) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le (Set.toFinite _)
    _ = 4 * n := by simp

private theorem isDistanceRealization_lineGraph (n : ℕ) :
    IsDistanceRealization (lineGraph n) Sum.inl
      (zeroDiag (blockGraph fun i j => (lineDistance n i j : WithTop ℤ))) := by
  have hM := isShortestDistanceMatrix_blockGraph fun i j => (lineDistance n i j : WithTop ℤ)
  refine (isDistanceRealization_iff_forall hM.toIsDistanceMatrix).mpr fun p => ?_
  rw [← hM.isFeasiblePotential_iff]
  simp only [isFeasiblePotential_distanceGraph_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    -- Values on the line differ by at most the number of steps.
    have up (k : Fin n) : ∀ (m : ℕ) (l : Fin n), (l : ℕ) = k + m →
        s (.inr l) ≤ s (.inr k) + m ∧ s (.inr k) ≤ s (.inr l) + m := by
      intro m
      induction m with
      | zero => intro l hl; obtain rfl : l = k := Fin.ext hl; simp
      | succ m ih =>
        intro l hl
        obtain ⟨h₁, h₂⟩ := ih ⟨k + m, by omega⟩ rfl
        have h₃ := hs (.inr ⟨k + m, by omega⟩) (.inr l)
        have h₄ := hs (.inr l) (.inr ⟨k + m, by omega⟩)
        simp only [lineGraph, hl, add_assoc, true_or, or_true, ite_true] at h₃ h₄
        norm_cast at h₃ h₄
        push_cast
        omega
    rintro (i | i) (j | j) <;> simp only [blockGraph, WithTop.add_top, le_top]
    have h₁ := hs (.inl (.inl i)) (.inr i)
    have h₂ := hs (.inr j) (.inl (.inr j))
    simp only [lineGraph, ite_true, add_zero] at h₁ h₂
    norm_cast at h₁ h₂ ⊢
    simp only [Function.comp_apply, lineDistance, Matrix.of_apply]
    rcases le_total (i : ℕ) j with h | h
    · have := (up i (j - i) j (by omega)).1
      rw [abs_sub_comm, abs_of_nonneg (by omega)]
      omega
    · have := (up j (i - j) i (by omega)).2
      rw [abs_of_nonneg (by omega)]
      omega
  · intro h
    have h (i j : Fin n) : p (.inr j) ≤ p (.inl i) + |(i : ℤ) - j| := by
      have := h (.inl i) (.inr j)
      simp only [blockGraph, lineDistance, Matrix.of_apply] at this
      exact_mod_cast this
    have hmin (k : Fin n) : ∃ i : Fin n, ∀ l : Fin n,
        p (.inl i) + |(i : ℤ) - k| ≤ p (.inl l) + |(l : ℤ) - k| :=
      have : Nonempty (Fin n) := ⟨k⟩
      Finite.exists_min _
    choose g hg using hmin
    refine ⟨Sum.elim p fun k => p (.inl (g k)) + |(g k : ℤ) - k|, ?_, rfl⟩
    rintro ((i | i) | k) ((j | j) | l) <;>
      simp only [lineGraph, WithTop.add_top, le_top, Sum.elim_inl, Sum.elim_inr]
    · split_ifs with hij
      · subst hij
        have := hg i i
        simp only [sub_self, abs_zero, add_zero] at this ⊢
        exact_mod_cast this
      · simp
    · split_ifs with hij
      · subst hij
        rw [add_zero]
        exact_mod_cast h (g k) k
      · simp
    · split_ifs with hkl
      · have h₁ := hg l (g k)
        have h₂ := abs_sub_le (g k : ℤ) k l
        have h₃ : |(k : ℤ) - l| = 1 := by
          rcases hkl with h | h
          · rw [← h]; simp
          · rw [← h]; simp
        have : p (.inl (g l)) + |(g l : ℤ) - l| ≤ p (.inl (g k)) + |(g k : ℤ) - k| + 1 := by omega
        exact_mod_cast this
      · simp

/-- **Factor rank does not bound the size of a realization from below**: the distances `|i - j|`
from `n` sources to `n` sinks have the greatest possible Barvinok rank `n`, and any graph without
auxiliary vertices needs `n ^ 2` arcs. With auxiliary vertices `4 * n` arcs are enough. -/
theorem barvinokRank_eq_and_exists_isDistanceRealization_ncard_le (n : ℕ) :
    barvinokRank (lineDistance n) = n ∧
      (∀ B, IsShortestDistanceMatrix B
        (zeroDiag (blockGraph fun i j => (lineDistance n i j : WithTop ℤ))) →
          n ^ 2 ≤ {e : _ × _ | B e.1 e.2 ≠ ⊤}.ncard) ∧
      ∃ H : (Fin n ⊕ Fin n) ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n → WithTop ℤ,
        IsDistanceRealization H Sum.inl
          (zeroDiag (blockGraph fun i j => (lineDistance n i j : WithTop ℤ))) ∧
            {e : _ × _ | H e.1 e.2 ≠ ⊤}.ncard ≤ 4 * n := by
  refine ⟨barvinokRank_lineDistance n, fun B hB => ?_,
    lineGraph n, isDistanceRealization_lineGraph n, ncard_lineGraph_le n⟩
  have := (isLeast_ncard_isShortestDistanceMatrix_blockGraph _).2 ⟨B, hB, rfl⟩
  simpa [Set.ncard_univ, sq] using this

end Cslib.Algorithms.Tropical
