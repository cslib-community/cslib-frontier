/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.Algorithms.Lean.Assignment.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
import CslibFrontier.Algorithms.ShortestPaths.Closure
import CslibFrontier.Algorithms.ShortestPaths.DistanceBaseChange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Assignment costs and feasible potentials

Given two indexed families of vertices, use the shortest distances from the first to the second as
assignment costs. Every permutation gives an upper bound on the total potential difference,
and a single integer potential attains the minimum assignment cost for integer weights.
For attainment, only distances from the first family to the second must be finite.
Mapping the weights by a monotone additive homomorphism sends this potential to an optimizer
even among all potentials valued in the target preordered group.

For example, on a graph of lower and upper time endpoints, the sum is total window width.
An integer optimizer remains optimal for real schedules. To certify an upper bound, one
walk from each lower endpoint to its assigned upper endpoint suffices.

For each vertex, take the least distance from a source minus that source's assignment price.
Where these values are finite, the triangle inequality gives a partial potential. It extends
to the whole graph, even when no source reaches some vertices.

## Main results

* `IsRealizedByWalks.sum_sub_le_sum_perm` bounds the total potential difference by
  the cost of a permutation.
* `IsShortestDistanceMatrix.exists_perm_isGreatest_sum_sub` gives a minimum-cost permutation
  and identifies its cost as the greatest total difference of a feasible potential.
* `IsShortestDistanceMatrix.exists_isGreatest_sum_sub_map` gives an integer potential that
  maximizes the total difference both before and after mapping the graph weights.

## References

This is an independent formulation using the local Hungarian theorem
`Cslib.Algorithms.Lean.MaxFlow.exists_perm_assignment` and the distance-potential extension
theorem `IsDistanceMatrix.exists_isFeasiblePotential_eqOn`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

open scoped BigOperators

/-- Bounds on walk weights along a permutation bound the total potential difference.
Unmatched pairs may be unreachable. -/
theorem IsRealizedByWalks.sum_sub_le_sum_perm
    {V ι G : Type*} [Fintype ι] [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
    {D d : V → V → WithTop G} (hd : IsRealizedByWalks D d)
    (s t : ι → V) (σ : Equiv.Perm ι) (b : ι → G) (hb : ∀ i, d (s i) (t (σ i)) ≤ ↑(b i))
    {h : V → G} (hh : (distanceGraph D).IsFeasiblePotential (fun _ => True) h) :
    (∑ i, (h (t i) - h (s i))) ≤ ∑ i, b i := by
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  apply Lean.Assignment.sum_add_sum_le_sum_perm σ
  intro i
  have hfin : d (s i) (t (σ i)) ≠ ⊤ := fun he => WithTop.not_top_le_coe _ (he ▸ hb i)
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨p, hp, hweight⟩ := hd _ _ _ hw.symm
  have hle : w ≤ b i := WithTop.coe_le_coe.mp (hw.le.trans (hb i))
  rw [add_comm, ← sub_eq_add_neg, sub_le_iff_le_add, add_comm (b i)]
  exact (hh.le_add_walkWeight hp).trans (add_le_add_right (hweight.le.trans hle) _)

/-- A feasible assignment dual gives upper bounds at the sources and lower bounds at the targets
that a single graph potential can meet. -/
private theorem exists_potential_of_assignment_dual
    {V : Type*} [Finite V] {n : ℕ} {d : V → V → WithTop ℤ}
    (hd : IsDistanceMatrix d) (s t : Fin n → V) (c : Fin n × Fin n → ℤ)
    (hc : ∀ i j, d (s i) (t j) = ↑(c (i, j))) {y z : Fin n → ℤ}
    (hyz : ∀ i j, y i + z j ≤ c (i, j)) :
    ∃ h : V → ℤ, (distanceGraph d).IsFeasiblePotential (fun _ => True) h ∧
      (∀ i, h (s i) ≤ -y i) ∧ ∀ j, z j ≤ h (t j) := by
  let p (v : V) : WithTop ℤ := Finset.univ.inf fun i => ↑(-y i) + d (s i) v
  have hle (i : Fin n) (v : V) : p v ≤ ↑(-y i) + d (s i) v :=
    Finset.inf_le (Finset.mem_univ i)
  have hs (i : Fin n) : p (s i) ≤ ↑(-y i) := by
    simpa only [hd.self, add_zero] using hle i (s i)
  have ht (j : Fin n) : p (t j) ≤ ↑(-y j + c (j, j)) := by
    simpa only [hc, WithTop.coe_add] using hle j (t j)
  let S : Set V := {v | p v ≠ ⊤}
  have hcoe {v : V} (hv : v ∈ S) : (↑((p v).untopD 0) : WithTop ℤ) = p v := by
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hv
    simp [← hw]
  obtain ⟨h, hh, he⟩ := hd.exists_isFeasiblePotential_eqOn (S := S)
    (t := fun v => (p v).untopD 0) (by
      intro u hu v hv
      rw [hcoe hu, hcoe hv]
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra! hn
        exact hu (by simp only [p, hn, Finset.inf_empty])
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf _ hne (fun i => ↑(-y i) + d (s i) u)
      change p u = _ at hi
      rw [hi, add_assoc]
      exact (hle i v).trans (add_le_add_right (hd.tri (s i) v u) _))
  refine ⟨h, hh, fun i => ?_, fun j => ?_⟩
  · have hi : s i ∈ S := ne_top_of_le_ne_top WithTop.coe_ne_top (hs i)
    rw [he hi]
    exact WithTop.coe_le_coe.mp ((hcoe hi).trans_le (hs i))
  · have hj : t j ∈ S := ne_top_of_le_ne_top WithTop.coe_ne_top (ht j)
    rw [he hj]
    apply WithTop.coe_le_coe.mp
    rw [hcoe hj]
    refine Finset.le_inf fun i _ => ?_
    rw [hc, ← WithTop.coe_add, WithTop.coe_le_coe]
    simpa only [neg_add_cancel_left] using add_le_add_right (hyz i j) (-y i)

/-- The minimum assignment cost between two indexed families of vertices is the greatest total
potential difference. The families may be empty or contain repeated vertices. -/
theorem IsShortestDistanceMatrix.exists_perm_isGreatest_sum_sub
    {V : Type*} [Finite V] {n : ℕ} {D d : V → V → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d) (s t : Fin n → V) (c : Fin n × Fin n → ℤ)
    (hc : ∀ i j, d (s i) (t j) = ↑(c (i, j))) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ τ : Equiv.Perm (Fin n), (∑ i, c (i, σ i)) ≤ ∑ i, c (i, τ i)) ∧
      IsGreatest ((fun h : V → ℤ => ∑ i, (h (t i) - h (s i))) ''
        {h | (distanceGraph D).IsFeasiblePotential (fun _ => True) h})
        (∑ i, c (i, σ i)) := by
  obtain ⟨σ, y, z, hmin, hyz, hcost⟩ := Lean.MaxFlow.exists_perm_assignment c
  obtain ⟨h, hh, hs, ht⟩ := exists_potential_of_assignment_dual hd.toIsDistanceMatrix s t c hc hyz
  have hhD := hd.isFeasiblePotential_iff.mpr hh
  have hlo : (∑ i, c (i, σ i)) ≤ ∑ i, (h (t i) - h (s i)) := by
    rw [hcost, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      have hsi := hs i
      have hti := ht i
      omega
  have hub {p : V → ℤ} (hp : (distanceGraph D).IsFeasiblePotential (fun _ => True) p) :=
    hd.walk.sum_sub_le_sum_perm s t σ (fun i => c (i, σ i)) (fun i => (hc i (σ i)).le) hp
  refine ⟨σ, hmin, ⟨h, hhD, le_antisymm (hub hhD) hlo⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hub hf

/-- When every source-to-target distance is finite, a single integer potential attains the
greatest total difference in the original graph and, after mapping its values, in the graph
whose finite weights are mapped by `f`. -/
theorem IsShortestDistanceMatrix.exists_isGreatest_sum_sub_map
    {V G : Type*} [Finite V] [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
    {n : ℕ} {D d : V → V → WithTop ℤ} (hd : IsShortestDistanceMatrix D d)
    (s t : Fin n → V) (hfin : ∀ i j, d (s i) (t j) ≠ ⊤)
    (f : ℤ →+ G) (hf : Monotone f) :
    ∃ h : V → ℤ, (distanceGraph D).IsFeasiblePotential (fun _ => True) h ∧
      IsGreatest ((fun p : V → G => ∑ i, (p (t i) - p (s i))) ''
        {p | (distanceGraph (fun i j => (D i j).map f)).IsFeasiblePotential (fun _ => True) p})
        (∑ i, (f (h (t i)) - f (h (s i)))) ∧
      IsGreatest ((fun p : V → ℤ => ∑ i, (p (t i) - p (s i))) ''
        {p | (distanceGraph D).IsFeasiblePotential (fun _ => True) p})
        (∑ i, (h (t i) - h (s i))) := by
  let c : Fin n × Fin n → ℤ := fun (i, j) => (d (s i) (t j)).untop (hfin i j)
  have hc (i j : Fin n) : d (s i) (t j) = ↑(c (i, j)) := (WithTop.coe_untop _ (hfin i j)).symm
  obtain ⟨σ, _, ⟨h, hh, hcost⟩, hmax⟩ := hd.exists_perm_isGreatest_sum_sub s t c hc
  change (∑ i, (h (t i) - h (s i))) = _ at hcost
  have hcost' : (∑ i, (f (h (t i)) - f (h (s i)))) = ∑ i, f (c (i, σ i)) := by
    simpa only [map_sum, map_sub] using congrArg f hcost
  refine ⟨h, hh, ⟨⟨fun v => f (h v), isFeasiblePotential_distanceGraph_map hh f hf, rfl⟩, ?_⟩,
    ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hcost']
    exact (hd.walk.map f).sum_sub_le_sum_perm s t σ (fun i => f (c (i, σ i)))
      (fun i => by rw [hc, WithTop.map_coe]) hp
  · rw [hcost]
    exact ⟨⟨h, hh, hcost⟩, hmax⟩

/-- The source 0 cannot reach 2, but both constrain the target 1. -/
private def oneWay (i j : Fin 3) : WithTop ℤ :=
  if i = j then 0 else if j = 1 then ↑(if i = 0 then (-1 : ℤ) else -3) else ⊤

private theorem oneWay_shortest : IsShortestDistanceMatrix oneWay (zeroDiag oneWay) :=
  isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [0, 1, 2]) (by decide)
    (close_eq_inr_self (by decide) _)

-- The two copies of 0 → 1 attain a total of -2. The potential must also
-- satisfy the incoming edge of weight -3 from the unreachable vertex 2.
private example : IsGreatest ((fun h : Fin 3 → ℤ => h 1 - h 0 + (h 1 - h 0)) ''
    {h | (distanceGraph oneWay).IsFeasiblePotential (fun _ => True) h}) (-2) := by
  obtain ⟨_, _, h⟩ := oneWay_shortest.exists_perm_isGreatest_sum_sub (n := 2)
    (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ _ => rfl)
  have hcost : (-1 : ℤ) + -1 = -2 := by decide
  simpa only [Fin.sum_univ_two, hcost] using h

-- Vertex 2 cannot reach 0. The swapped pairs 0 → 0 and 2 → 1 still bound the sum,
-- even with the loose bound -2 on the second walk of weight -3.
private example (h : Fin 3 → ℤ)
    (hh : (distanceGraph oneWay).IsFeasiblePotential (fun _ => True) h) :
    h 1 - h 0 + (h 0 - h 2) ≤ -2 := by
  have hub := oneWay_shortest.walk.sum_sub_le_sum_perm
    (fun i : Fin 2 => if i = 0 then 0 else 2) (fun i => if i = 0 then 1 else 0)
    (Equiv.swap 0 1) (fun i => if i = 0 then 0 else -2) (by decide) hh
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hub
  exact hub

-- The zero homomorphism ties the negative weights with zero while preserving the missing arc.
private example :
    (oneWay 0 2).map (0 : ℤ →+ ℤ) = ⊤ ∧
    IsGreatest ((fun h : Fin 3 → ℤ => h 1 - h 0 + (h 1 - h 0)) ''
      {h | (distanceGraph (fun i j => (oneWay i j).map (0 : ℤ →+ ℤ))).IsFeasiblePotential
        (fun _ => True) h}) 0 := by
  obtain ⟨_, _, hmax, _⟩ := oneWay_shortest.exists_isGreatest_sum_sub_map (n := 2)
    (fun _ => 0) (fun _ => 1) (fun _ _ => WithTop.coe_ne_top)
    (0 : ℤ →+ ℤ) (fun _ _ _ => le_rfl)
  refine ⟨rfl, ?_⟩
  simpa only [Fin.sum_univ_two, zero_apply, sub_self, add_zero] using hmax

end Cslib.Algorithms.ShortestPaths
