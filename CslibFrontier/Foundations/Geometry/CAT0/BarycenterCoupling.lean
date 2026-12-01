/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit

/-!
# Barycenters contract couplings

In a complete CAT(0) space, the barycenters of two finitely supported distributions are at most
the root-mean-square distance of any coupling apart: if `π` is a coupling of the weights of the
points `x_i` and `y_k`, with barycenters `b` and `b'`, then
`(∑ π) |b b'|² ≤ ∑_{i,k} π_{ik} |x_i y_k|²`
(`Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`). This is the root-mean-square form of the
contraction of barycenters under couplings [Sturm2003], which the proof of
[OpenAI2026HamiltonianPermanent, Lemma 7.2] uses for its successive barycenters.

The proof uses only the variance inequality of each barycenter, evaluated at the other, and the
quadrilateral inequality (`Cslib.CAT0.dist_sq_add_dist_sq_le_sides`) for the quadrangles
`b, y_k, b', x_i`, weighted by the coupling.

## Main results

* `Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`.

## References

* [K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*][Sturm2003]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 7.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- **Barycenters contract couplings.** If `π ≥ 0` is a coupling of the weights of the points
`x_i` and `y_k` (the weights are its marginals), and `b`, `b'` are their barycenters, then
`(∑ π) |b b'|² ≤ ∑_{i,k} π_{ik} |x_i y_k|²`. -/
theorem IsBarycenter.dist_sq_le_of_coupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → κ → ℝ) (hπ : ∀ i k, 0 ≤ π i k) {x : ι → Y} {y : κ → Y} {b b' : Y}
    (hb : IsBarycenter (fun i => ∑ k, π i k) x b) (hb' : IsBarycenter (fun k => ∑ i, π i k) y b') :
    (∑ i, ∑ k, π i k) * dist b b' ^ 2 ≤ ∑ i, ∑ k, π i k * dist (x i) (y k) ^ 2 := by
  have h1 := hb b'
  have h2 := hb' b
  -- the weighted quadrilateral inequality for `b, y_k, b', x_i`
  have hq : ∑ i, ∑ k, π i k * (dist b (y k) ^ 2 + dist b' (x i) ^ 2) ≤
      ∑ i, ∑ k, π i k * (dist b b' ^ 2 + dist b' (y k) ^ 2 + dist (y k) (x i) ^ 2 +
        dist b (x i) ^ 2) :=
    sum_le_sum fun i _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (by
        have := dist_sq_add_dist_sq_le_sides b (y k) b' (x i)
        linarith) (hπ i k)
  simp only [mul_add, sum_add_distrib] at hq
  simp only [sum_mul] at h1 h2
  have hT : ∑ k, ∑ i, π i k = ∑ i, ∑ k, π i k := sum_comm
  have e1 : ∑ k, ∑ i, π i k * dist b (y k) ^ 2 = ∑ i, ∑ k, π i k * dist b (y k) ^ 2 := sum_comm
  have e2 : ∑ k, ∑ i, π i k * dist b' (y k) ^ 2 = ∑ i, ∑ k, π i k * dist b' (y k) ^ 2 := sum_comm
  have e3 : ∑ k, ∑ i, π i k * dist b b' ^ 2 = ∑ i, ∑ k, π i k * dist b b' ^ 2 := sum_comm
  have e4 : ∑ i, ∑ k, π i k * dist (y k) (x i) ^ 2 = ∑ i, ∑ k, π i k * dist (x i) (y k) ^ 2 :=
    sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [dist_comm]
  have e5 : ∑ i, ∑ k, π i k * dist b b' ^ 2 = (∑ i, ∑ k, π i k) * dist b b' ^ 2 := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [sum_mul]
  rw [dist_comm b' b] at h1
  linarith

end Cslib.CAT0
