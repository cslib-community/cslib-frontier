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

Sturm's Theorem 6.3, equation (6.1), bounds the mean distance. Lifting both families to the
coupling and applying weighted Cauchy–Schwarz yields the squared bound.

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
  let w (t : ι × κ) := π t.1 t.2
  let d (t : ι × κ) := dist (x t.1) (y t.2)
  have hw (t : ι × κ) : 0 ≤ w t := hπ _ _
  have h₁ : IsBarycenter w (fun t => x t.1) b := fun z => by
    simpa only [Fintype.sum_prod_type, w, sum_mul] using hb z
  have h₂ : IsBarycenter w (fun t => y t.2) b' := fun z => by
    have h := hb' z
    simp only [sum_mul] at h
    rw [sum_comm, sum_comm (f := fun k i => π i k * dist z b' ^ 2),
      sum_comm (f := fun k i => π i k * dist z (y k) ^ 2)] at h
    simpa only [Fintype.sum_prod_type, w, sum_mul] using h
  have hmean := IsBarycenter.sum_mul_dist_le hw h₁ h₂
  change (∑ t, w t) * dist b b' ≤ ∑ t, w t * d t at hmean
  have hmass := sum_nonneg (fun t (_ : t ∈ univ) => hw t)
  have hsq : (∑ t, w t * d t) ^ 2 ≤ (∑ t, w t) * ∑ t, w t * d t ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun t _ => hw t)
      (fun t _ => mul_nonneg (hw t) (sq_nonneg _)) (fun t _ => by ring_nf; rfl)
  have hbound : (∑ t, w t) * dist b b' ^ 2 ≤ ∑ t, w t * d t ^ 2 := by
    rcases hmass.eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
      exact sum_nonneg fun t _ => mul_nonneg (hw t) (sq_nonneg _)
    · apply le_of_mul_le_mul_left _ hp
      calc
        _ = ((∑ t, w t) * dist b b') ^ 2 := by ring
        _ ≤ _ := (pow_le_pow_left₀ (mul_nonneg hmass dist_nonneg) hmean 2).trans hsq
  simpa only [Fintype.sum_prod_type, w, d] using hbound

end Cslib.CAT0
