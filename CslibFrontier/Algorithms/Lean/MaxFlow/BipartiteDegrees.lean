/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegralTransportation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Exact degrees in bipartite subgraphs

A rational matrix bounded by the indicator of the allowed edges and with natural row and column
margins certifies a subgraph with those exact degrees. Integral transportation rounds the matrix
while preserving its bounds and margins. Conversely, a subgraph supplies its indicator matrix.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.exists_fractional_bipartite_degrees_iff` characterizes rational
  feasibility by the existence of an exact-degree subgraph.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open scoped BigOperators

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

private theorem sum_filter_indicator {V A : Type*} [Fintype V] [AddCommMonoidWithOne A]
    (M : Finset V) [DecidablePred (· ∈ M)] (p : V → Prop) [DecidablePred p] :
    (∑ v : V, if p v then (if v ∈ M then 1 else 0) else 0 : A) = (M.filter p).card := by
  simp only [← ite_and, Finset.sum_boole]
  exact congrArg (fun s : Finset V => (s.card : A)) (by ext v; simp [and_comm])

private theorem sum_selected_fiber {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [AddCommMonoid A] (i : I) (f : I → J → A) :
    (∑ u : I, ∑ v : J, if u = i then f u v else 0) = ∑ v : J, f i v := by
  have h (u : I) := (Finset.ite_sum_zero (u = i) Finset.univ (f u)).symm
  simp only [h, Fintype.sum_ite_eq']

private theorem sum_degree_indicators [Fintype L] [Fintype R] {A : Type*} [AddCommMonoidWithOne A]
    (M : Finset (L × R)) :
    (∀ i : L, (∑ j : R, if (i, j) ∈ M then 1 else 0 : A) = (M.filter fun p => p.1 = i).card) ∧
    (∀ j : R, (∑ i : L, if (i, j) ∈ M then 1 else 0 : A) = (M.filter fun p => p.2 = j).card) := by
  constructor
  · intro i
    simpa only [Fintype.sum_prod_type, sum_selected_fiber] using
      sum_filter_indicator (A := A) M (fun p => p.1 = i)
  · intro j
    simpa only [Fintype.sum_prod_type_right, sum_selected_fiber] using
      sum_filter_indicator (A := A) M (fun p => p.2 = j)

/-- A rational matrix supported on the allowed edges `G`, with entries in `[0, 1]` and
margins `degL` and `degR`, exists exactly when a subgraph of `G` has those degrees on both sides. -/
theorem exists_fractional_bipartite_degrees_iff
    [Fintype L] [Fintype R] (G : Finset (L × R)) (degL : L → ℕ) (degR : R → ℕ) :
    (∃ x : Matrix L R ℚ, (∀ i j, 0 ≤ x i j ∧ x i j ≤ if (i, j) ∈ G then 1 else 0) ∧
      (∀ i, ∑ j, x i j = (degL i : ℚ)) ∧ (∀ j, ∑ i, x i j = (degR j : ℚ))) ↔
    ∃ M : Finset (L × R), M ⊆ G ∧
      (∀ i : L, (M.filter fun p => p.1 = i).card = degL i) ∧
      (∀ j : R, (M.filter fun p => p.2 = j).card = degR j) := by
  constructor
  · rintro ⟨x, hx, hrow, hcol⟩
    obtain ⟨y, hy, hyrow, hycol⟩ :=
      Cslib.Matrix.exists_integral_transportation (fun _ _ => 0)
        (fun i j => if (i, j) ∈ G then 1 else 0) (fun i => degL i) (fun j => degR j) x
        (fun i j => by simpa only [Int.cast_zero, Int.cast_ite, Int.cast_one] using hx i j)
        (fun i => by simpa only [Int.cast_natCast] using hrow i)
        (fun j => by simpa only [Int.cast_natCast] using hcol j)
    let M := G.filter fun p => y p.1 p.2 = 1
    have hIndicator (i : L) (j : R) : (if (i, j) ∈ M then 1 else 0 : ℤ) = y i j := by
      have ⟨hnonneg, hupper⟩ := hy i j
      change 0 ≤ y i j at hnonneg
      change y i j ≤ (if (i, j) ∈ G then 1 else 0) at hupper
      by_cases hG : (i, j) ∈ G
      · simp only [M, Finset.mem_filter, hG, ite_true, true_and] at hupper ⊢
        split_ifs <;> omega
      · simp only [M, Finset.mem_filter, hG, ite_false, false_and] at hupper ⊢
        omega
    obtain ⟨hrows, hcols⟩ := sum_degree_indicators (A := ℤ) M
    refine ⟨M, Finset.filter_subset _ _, fun i => ?_, fun j => ?_⟩
    · exact Int.ofNat_inj.mp ((hrows i).symm.trans
        ((Finset.sum_congr rfl fun j _ => hIndicator i j).trans (hyrow i)))
    · exact Int.ofNat_inj.mp ((hcols j).symm.trans
        ((Finset.sum_congr rfl fun i _ => hIndicator i j).trans (hycol j)))
  · rintro ⟨M, hMG, hrow, hcol⟩
    obtain ⟨hrows, hcols⟩ := sum_degree_indicators (A := ℚ) M
    refine ⟨fun i j => if (i, j) ∈ M then 1 else 0, fun i j => ?_, ?_, ?_⟩
    · by_cases hM : (i, j) ∈ M
      · simp [hM, hMG hM]
      · simp only [hM, ite_false, le_refl, true_and]
        split <;> norm_num
    · intro i
      rw [hrows, hrow]
    · intro j
      rw [hcols, hcol]

-- A fully fractional matrix on the complete bipartite graph certifies degree two at every vertex.
private example :
    ∃ M : Finset (Fin 3 × Fin 3),
      (∀ i : Fin 3, (M.filter fun p => p.1 = i).card = 2) ∧
      (∀ j : Fin 3, (M.filter fun p => p.2 = j).card = 2) := by
  obtain ⟨M, _, hrow, hcol⟩ :=
    (exists_fractional_bipartite_degrees_iff (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun _ => 2) (fun _ => 2)).mp
      ⟨fun _ _ => 2 / 3, by intro i j; norm_num,
        by intro i; norm_num [Finset.sum_const, nsmul_eq_mul],
        by intro j; norm_num [Finset.sum_const, nsmul_eq_mul]⟩
  exact ⟨M, hrow, hcol⟩

-- With only diagonal edges allowed, unit margins saturate both disconnected edges.
private example :
    ∃ x : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ if (i, j) ∈ ({(0, 0), (1, 1)} : Finset _) then 1 else 0) ∧
      (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j = 1) := by
  exact (exists_fractional_bipartite_degrees_iff ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2))
    (fun _ => 1) (fun _ => 1)).mpr
    ⟨_, Finset.Subset.rfl, by decide, by decide⟩

-- Equal totals cannot compensate for a forbidden pair at an isolated vertex.
private example :
    ¬ ∃ x : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ if (i, j) ∈ ({(1, 0)} : Finset _) then 1 else 0) ∧
      (∀ i, ∑ j, x i j = (if i = 0 then 1 else 0)) ∧
      (∀ j, ∑ i, x i j = (if j = 1 then 1 else 0)) := by
  intro h
  obtain ⟨M, hMG, hrow, _⟩ :=
    (exists_fractional_bipartite_degrees_iff ({(1, 0)} : Finset (Fin 2 × Fin 2))
      (fun i => if i = 0 then 1 else 0) (fun j => if j = 1 then 1 else 0)).mp (by
        simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h)
  have hle := Finset.card_le_card (Finset.filter_subset_filter (fun p => p.1 = 0) hMG)
  rw [hrow 0] at hle
  exact (by decide : ¬ (1 : ℕ) ≤
    (({(1, 0)} : Finset (Fin 2 × Fin 2)).filter fun p => p.1 = 0).card) hle

-- Even on the complete bipartite graph, unequal totals are infeasible.
private example :
    ¬ ∃ M : Finset (Unit × Unit),
      (∀ i : Unit, (M.filter fun p => p.1 = i).card = 1) ∧
      (∀ j : Unit, (M.filter fun p => p.2 = j).card = 0) := by
  rintro ⟨M, hrow, hcol⟩
  obtain ⟨x, _, hxrow, hxcol⟩ :=
    (exists_fractional_bipartite_degrees_iff Finset.univ (fun _ => 1) (fun _ => 0)).mpr
      ⟨M, Finset.subset_univ _, hrow, hcol⟩
  simpa using (hxrow ()).symm.trans (hxcol ())

-- With no left vertices the isolated right vertex has degree zero.
private example :
    ∃ x : Matrix (Fin 0) Unit ℚ, (∀ i j, 0 ≤ x i j ∧ x i j ≤ 0) ∧
      (∀ i, ∑ j, x i j = 0) ∧ (∀ j, ∑ i, x i j = 0) := by
  simpa only [Finset.notMem_empty, ite_false, Nat.cast_zero] using
    (exists_fractional_bipartite_degrees_iff (∅ : Finset (Fin 0 × Unit)) (fun _ => 0)
      (fun _ => 0)).mpr ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

end Cslib.Algorithms.Lean.MaxFlow
