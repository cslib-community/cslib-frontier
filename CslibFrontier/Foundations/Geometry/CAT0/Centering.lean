/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Cone
public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import CslibFrontier.Foundations.Geometry.CAT0.Convexity
import Mathlib.Topology.Order.ExtrClosure

/-!
# Centering at a minimizer

Let `u_1, …, u_N` be points of a Euclidean cone. If the tip minimizes `q ↦ ∑ᵢ |q u_i|²`, the points
are centered: `∑ᵢ ⟨v, u_i⟩ ≤ 0` for every `v` (`Cslib.CAT0.EuclideanCone.centered_of_forall_le`).
Compare the sum at the dilation `a v` with the sum at the tip: the cone law gives
`2 a ∑ᵢ ⟨u_i, v⟩ ≤ N a² |v|²`, and `a ↓ 0`.

In a complete CAT(0) space, a point `b` that minimizes the sum over a midpoint-convex set `F`
containing the points minimizes it over the whole space
(`Cslib.CAT0.forall_sum_dist_sq_le_of_midConvex`). Nearest-point projection onto the closure of
`F`, which is closed and midpoint-convex (`Cslib.CAT0.MidConvex.closure`), decreases every
distance to the points. Neither closedness of `F` nor `b ∈ F` is needed.

These are the cone and projection steps of
[OpenAI2026HamiltonianPermanent, Section 10.2, Equation (10.2)]. The site-flag client supplies its
map into the cone and the midpoint-convex image.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 10.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] {ι : Type*} [Fintype ι]

/-- **Projection extends a minimizer.** If `b` minimizes `q ↦ ∑ᵢ |q u_i|²` over a
midpoint-convex set `F` containing the points `u_i`, it minimizes it over the whole space. `F` need
not be closed, and `b` need not lie in `F`. -/
theorem forall_sum_dist_sq_le_of_midConvex [CompleteCAT0Space Y] {F : Set Y}
    (hconv : MidConvex F) (u : ι → Y) (hu : ∀ i, u i ∈ F) {b : Y}
    (hmin : ∀ q ∈ F, ∑ i, dist b (u i) ^ 2 ≤ ∑ i, dist q (u i) ^ 2) (q : Y) :
    ∑ i, dist b (u i) ^ 2 ≤ ∑ i, dist q (u i) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hmin' : IsMinOn (fun q => ∑ i, dist q (u i) ^ 2) (closure F) b :=
    IsMinOn.closure hmin (by fun_prop)
  obtain ⟨P, hP, -, hproj⟩ := exists_proj (closure F) isClosed_closure
    ⟨u i₀, subset_closure (hu i₀)⟩ hconv.closure q
  refine (hmin' hP).trans (sum_le_sum fun i _ => ?_)
  linarith [hproj (u i) (subset_closure (hu i)), sq_nonneg (dist q P)]

namespace EuclideanCone

variable (C : EuclideanCone Y)

/-- **Centering at a minimizer.** If the tip minimizes `q ↦ ∑ᵢ |q u_i|²`, the points `u_i` are
centered. -/
theorem centered_of_forall_le (u : ι → Y)
    (hmin : ∀ q, ∑ i, dist C.tip (u i) ^ 2 ≤ ∑ i, dist q (u i) ^ 2) : C.Centered u := by
  intro v
  set S := ∑ i, pairing C.tip v (u i)
  set c := (Fintype.card ι : ℝ) * dist C.tip v ^ 2
  have hc : 0 ≤ c := by positivity
  have hle (a : ℝ) (ha : 0 < a) : 2 * S ≤ a * c := by
    have h := hmin (C.dilate a v)
    have hexp (i : ι) : dist (C.dilate a v) (u i) ^ 2 = dist C.tip (u i) ^ 2 -
        2 * a * pairing C.tip v (u i) + a ^ 2 * dist C.tip v ^ 2 := by
      rw [dist_comm, C.dist_dilate_sq a ha.le, pairing_comm]
    simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul] at h
    have : 0 ≤ a * (a * c - 2 * S) := by simp only [c, S] at *; nlinarith
    nlinarith [(mul_nonneg_iff_of_pos_left ha).1 this]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := hle (ε / (c + 1)) (by positivity)
  have : ε / (c + 1) * c ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end EuclideanCone

end Cslib.CAT0
