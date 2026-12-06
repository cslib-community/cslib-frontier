/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max

/-!
# The price of complementary binomial sectors

`Cslib.Logistic.binomialPrice r t n` is `max_{0 ≤ p ≤ n} (r log C(n, p) + t p) / n`. For `r > 0`
it lies within `r log (n + 1) / n` of the logistic transport cost
`Real.transportCost r t = r log (1 + e^{t / r})`
(`Cslib.Logistic.binomialPrice_bounds`), so it converges to that cost
(`Cslib.Logistic.tendsto_binomialPrice`), which is its supremum over positive `n`
(`Cslib.Logistic.iSup_binomialPrice`). The binomial theorem gives the finite-`n` error, endpoint
degrees included.

This is the limit in [OpenAI2026HamiltonianPermanent, Section 10.2] ("Site flags and the
barycenter"). There, complementary exterior degrees `p` and `n - p` in `n` copies give a perfect
pairing of dimension `C(n, p)`, priced at the distance `r` times its log dimension. Taking the
entropy limit and maximizing over `p / n` gives the value of two suppliers, with the exterior value
of Section 8. That reading is the intended application. This file proves only the real-valued
optimization, and states nothing about pairings, prices or exterior values.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 8 and 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology

namespace Cslib.Logistic

/-- The largest biased degree price per copy among the `n + 1` complementary degree sectors,
`max_{0 ≤ p ≤ n} (r log C(n, p) + t p) / n`. At `n = 0` the division by zero makes it `0`, a
junk value; the theorems below assume `0 < n`. -/
@[expose] noncomputable def binomialPrice (r t : ℝ) (n : ℕ) : ℝ :=
  (range (n + 1)).sup' (nonempty_range_add_one) (fun p => r * Real.log (n.choose p) + t * p) / n

/-- The finite-copy gap is at most the log of the number of sectors times `r/n`. -/
theorem binomialPrice_bounds {r : ℝ} (hr : 0 < r) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Real.transportCost r t - r * Real.log (n + 1) / n ≤ binomialPrice r t n ∧
      binomialPrice r t n ≤ Real.transportCost r t := by
  let w := fun p : ℕ => (n.choose p : ℝ) * Real.exp (t / r) ^ p
  let v := fun p : ℕ => r * Real.log (n.choose p) + t * p
  let S := range (n + 1)
  have hS : S.Nonempty := nonempty_range_add_one
  have hw {p} (hp : p ∈ S) : 0 < w p :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hp))))
      (by positivity)
  have hv {p} (hp : p ∈ S) : r * Real.log (w p) = v p := by
    have hc : 0 < n.choose p := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hp))
    rw [show w p = _ from rfl, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_exp]
    dsimp only [v]
    field_simp
  have htotal : ∑ p ∈ S, w p = (1 + Real.exp (t / r)) ^ n := by
    simp [S, w, add_comm 1 (Real.exp _), add_pow, mul_comm]
  have hlogsum : r * Real.log (∑ p ∈ S, w p) = (n : ℝ) * Real.transportCost r t := by
    rw [htotal, Real.log_pow, Real.transportCost, Real.softplus]
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image w hS
  have he : S.sup' hS v = v k := by
    refine le_antisymm (sup'_le _ _ fun p hp => ?_) (le_sup' v hk)
    rw [← hv hp, ← hv hk]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hw hp) (hmax p hp)) hr.le
  change _ ≤ S.sup' hS v / n ∧ S.sup' hS v / n ≤ _
  rw [he, ← hv hk]
  have hsum : ∑ p ∈ S, w p ≤ (n + 1 : ℝ) * w k := by
    simpa [S, nsmul_eq_mul] using sum_le_card_nsmul S w (w k) hmax
  have hsumpos : 0 < ∑ p ∈ S, w p := by rw [htotal]; positivity
  have hu := Real.log_le_log hsumpos hsum
  rw [Real.log_mul (by positivity) (hw hk).ne'] at hu
  have hl := Real.log_le_log (hw hk) (single_le_sum (fun p hp => (hw hp).le) hk)
  constructor
  · apply (le_div_iff₀ hn').mpr
    have h := mul_le_mul_of_nonneg_left hu hr.le
    rw [hlogsum] at h
    field_simp
    nlinarith only [h]
  · apply (div_le_iff₀ hn').mpr
    have h := mul_le_mul_of_nonneg_left hl hr.le
    rw [hlogsum] at h
    linarith

/-- As the number of copies grows, `binomialPrice r t n` converges to the transport cost
`r log (1 + e^{t / r})`. -/
theorem tendsto_binomialPrice {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Tendsto (binomialPrice r t) atTop (𝓝 (Real.transportCost r t)) := by
  have hinf : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have herr : Tendsto (fun n : ℕ => r * Real.log (n + 1) / n) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hinf).const_mul r
    simpa [Function.comp_def, mul_div_assoc] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun n hn => (binomialPrice_bounds hr t hn).1)
    ((eventually_gt_atTop 0).mono fun n hn => (binomialPrice_bounds hr t hn).2)
  simpa using herr.const_sub (Real.transportCost r t)

/-- The supremum of `binomialPrice r t n` over positive copy counts `n` is the transport cost
`r log (1 + e^{t / r})`. In [OpenAI2026HamiltonianPermanent, Section 10.2] this supremum is the
exterior value of two suppliers whose sector prices are those of complementary perfect pairings;
that reading is not formalized here. -/
theorem iSup_binomialPrice {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ⨆ n : ℕ, binomialPrice r t (n + 1) = Real.transportCost r t := by
  have hu (n : ℕ) := (binomialPrice_bounds hr t (Nat.succ_pos n)).2
  refine le_antisymm (ciSup_le hu) ?_
  have hbd : BddAbove (Set.range fun n : ℕ => binomialPrice r t (n + 1)) :=
    ⟨_, Set.forall_mem_range.mpr hu⟩
  have hlim := (tendsto_binomialPrice hr t).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto' hlim (fun n => le_ciSup hbd n)

end Cslib.Logistic
