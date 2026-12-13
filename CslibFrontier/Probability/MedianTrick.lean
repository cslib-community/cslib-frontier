/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.IID
public import Mathlib.Data.Finset.Density
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum

/-!
# The median trick

The **median trick** [Chakrabarti2025, Section 2.4] amplifies the success probability of any
estimator: if an estimate misses its target by more than `t` with probability at most `q ≤ 1 / 2`,
the median of `2 r` independent estimates misses by more than `t` with probability at most
`(4 * q * (1 - q)) ^ r` (`Cslib.Probability.pmf_iid_abs_median_sub_gt_le`). In particular, for
uniform samples with single-trial failure density at most `1 / 3`, the median misses with density
at most `(8 / 9) ^ r` (`Cslib.Probability.dens_abs_median_sub_gt_le`).

This holds for any estimate, whatever its distribution; algorithms such as Count-Sketch and KMV
distinct elements use it for estimators that are not averages.

## Main results

* `Cslib.Probability.pmf_iid_abs_median_sub_gt_le`: the median of `2 r` independent draws from an
  arbitrary distribution `p : PMF α` that each miss `μ` by more than `t` with probability at most
  `q ≤ 1 / 2` misses `μ` by more than `t` with probability at most `(4 * q * (1 - q)) ^ r`.
* `Cslib.Probability.dens_abs_median_sub_gt_le`: the uniform density specialization at `q = 1 / 3`
  giving error at most `(8 / 9) ^ r`.

## References

* [A. Chakrabarti, *Data Stream Algorithms*, Section 2.4][Chakrabarti2025]
-/

public section

namespace Cslib.Probability

open Finset Fintype

/-- **The median trick for arbitrary distributions** [Chakrabarti2025, Section 2.4]: if an
estimate `g x` drawn from `p : PMF α` misses `μ` by more than `t` with probability at most
`q ≤ 1 / 2`, the median of `2 r` independent draws misses `μ` by more than `t` with probability
at most `(4 * q * (1 - q)) ^ r`. -/
theorem pmf_iid_abs_median_sub_gt_le {α : Type*} (p : PMF α) (g : α → ℝ)
    {μ t q : ℝ} (hfail : (p.toOuterMeasure {x | t < |g x - μ|}).toReal ≤ q)
    (hq : q ≤ 1 / 2) (r : ℕ) :
    ((PMF.iid p (2 * r)).toOuterMeasure
      {ω | t < |median (fun i => g (ω i)) - μ|}).toReal ≤
      (4 * q * (1 - q)) ^ r := by
  classical
  let bad : α → Bool := fun x => decide (t < |g x - μ|)
  have hbad : ((p.map bad) true).toReal ≤ q := by
    simpa only [bad, PMF.map_decide_apply_true] using hfail
  have hsub :
      {ω : Fin (2 * r) → α | t < |median (fun i => g (ω i)) - μ|} ⊆
        (fun ω i => bad (ω i)) ⁻¹'
          {v : Fin (2 * r) → Bool | r ≤ #{i | v i = true}} := fun ω hω => by
    change r ≤ #{i : Fin (2 * r) | bad (ω i) = true}
    by_contra! hlt
    have hgood : Fintype.card (Fin (2 * r)) < 2 * #{i : Fin (2 * r) | |g (ω i) - μ| ≤ t} := by
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
        (fun i => |g (ω i) - μ| ≤ t)
      have hbad_eq : #{i : Fin (2 * r) | bad (ω i) = true} =
          #{i : Fin (2 * r) | ¬ |g (ω i) - μ| ≤ t} := by
        congr 1
        ext i
        simp [bad, not_le]
      rw [card_univ, Fintype.card_fin] at hpart
      rw [Fintype.card_fin]
      omega
    exact not_le_of_gt hω (abs_median_sub_le hgood)
  calc ((PMF.iid p (2 * r)).toOuterMeasure
          {ω | t < |median (fun i => g (ω i)) - μ|}).toReal
      ≤ ((PMF.iid p (2 * r)).toOuterMeasure
          ((fun ω i => bad (ω i)) ⁻¹' {v | r ≤ #{i | v i = true}})).toReal :=
        PMF.toOuterMeasure_toReal_mono _ hsub
    _ = ((PMF.iid (p.map bad) (2 * r)).toOuterMeasure {v | r ≤ #{i | v i = true}}).toReal := by
        rw [PMF.iid_map, PMF.toOuterMeasure_map_apply]
    _ ≤ (4 * q * (1 - q)) ^ r := PMF.iid_card_ge_le hbad hq r

variable {Ω : Type*} [Fintype Ω]

/-- **The median trick** [Chakrabarti2025, Section 2.4]: if the estimate `g x` misses `μ` by more
than `t` for at most a third of the samples `x`, the median of `2 r` independent estimates misses
`μ` by more than `t` for at most an `(8 / 9) ^ r` fraction of the samples. -/
theorem dens_abs_median_sub_gt_le [Nonempty Ω] (g : Ω → ℝ) {μ t : ℝ}
    (hg : (dens {x | t < |g x - μ|} : ℝ) ≤ 1 / 3) (r : ℕ) :
    (dens {ω : Fin (2 * r) → Ω | t < |median (fun i => g (ω i)) - μ|} : ℝ) ≤ (8 / 9) ^ r := by
  classical
  rw [Finset.nnratCast_dens] at hg ⊢
  have h := pmf_iid_abs_median_sub_gt_le (PMF.uniformOfFintype Ω) g (q := 1 / 3)
    (by simpa only [PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq] using hg)
    (by norm_num) r
  rw [PMF.iid_uniformOfFintype, PMF.toOuterMeasure_uniformOfFintype_toReal] at h
  simpa only [Set.mem_ofPred_eq, show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num] using h

end Cslib.Probability
