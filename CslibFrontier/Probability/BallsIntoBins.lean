/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Probability.PMF.Pointwise

/-!
# A uniform bin versus a uniform ball

Throw the balls `R` into the bins `C` by a map `bin : R → C`. Two ways to pick a ball together with
its bin are compared:

* `binFirst bin`: choose a uniform bin, then a uniform ball in it (`none` if the bin is empty);
* `ballFirst bin`: choose a uniform ball and report its bin.

Their statistical distance is at most the *load deficit*
`loadDeficit bin = ∑ c, (1/|C| - load c / |R|)⁺`, half the `ℓ₁` distance between the uniform law
on bins and the law of the bin of a uniform ball (`closeTo_binFirst_ballFirst`). For a pairwise
independent hash family, in particular a uniformly random map, the expected load deficit is at most
`√(|C| / |R|) / 2` (`IsPairwiseIndependentHash.expect_loadDeficit_le`, `sum_loadDeficit_le`): each
load has mean `|R| / |C|` and variance at most `|R| / |C|`
(`IsPairwiseIndependentHash.expect_card_filter_sub_sq_le`), and Cauchy–Schwarz bounds its mean
absolute deviation by the square root of the variance.

This is the statistical core of Lemma B.1 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025], which the paper imports from Boyle, Gilboa, Ishai and Kolobov without
proof: there the balls are the inputs of a puncturable PRF, `bin` is the PRF shifted by a random
offset, `binFirst` is how `Prog` chooses the punctured point and `ballFirst` is the same choice
made before the offset. The argument here is original to this library.

## Main definitions

* `Cslib.Probability.BallsIntoBins.load`, `Cslib.Probability.BallsIntoBins.loadDeficit`.
* `Cslib.Probability.BallsIntoBins.binFirst`, `Cslib.Probability.BallsIntoBins.ballFirst`.

## Main results

* `Cslib.Probability.BallsIntoBins.closeTo_binFirst_ballFirst`: the two choices are within
  statistical distance `loadDeficit bin`.
* `Cslib.Probability.IsPairwiseIndependentHash.expect_loadDeficit_le`: for a pairwise independent
  family `h i : R → C`, the load deficit of `h i` is on average at most `√(|C| / |R|) / 2`.
* `Cslib.Probability.BallsIntoBins.sum_loadDeficit_le`: the same bound averaged over all maps
  `R → C`, the case of the identity family.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Appendix B.1,
  Lemma B.1.
-/

@[expose] public section

namespace Cslib.Probability.BallsIntoBins

open Finset
open scoped BigOperators ENNReal NNReal

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]

/-- The load of bin `c`: the number of balls that `bin` throws into `c`. -/
def load (bin : R → C) (c : C) : ℕ := (univ.filter fun r => bin r = c).card

/-- The load deficit `∑ c, (1/|C| - load c / |R|)⁺` (truncated subtraction): the statistical
distance between the uniform law on bins and the law of the bin of a uniform ball. -/
noncomputable def loadDeficit (bin : R → C) : ℝ≥0 :=
  ∑ c, ((Fintype.card C : ℝ≥0)⁻¹ - (load bin c : ℝ≥0) / Fintype.card R)

/-- Choose a uniform bin, then a uniform ball in it; `none` if the chosen bin is empty. -/
noncomputable def binFirst [Nonempty C] (bin : R → C) : PMF (Option (R × C)) :=
  (PMF.uniformOfFintype C).bind fun c =>
    if h : (univ.filter fun r => bin r = c).Nonempty then
      (PMF.uniformOfFinset _ h).map fun r => some (r, c)
    else
      PMF.pure none

/-- Choose a uniform ball and report it together with its bin. -/
noncomputable def ballFirst [Nonempty R] (bin : R → C) : PMF (Option (R × C)) :=
  (PMF.uniformOfFintype R).map fun r => some (r, bin r)

omit [Fintype C] in
private theorem load_eq_zero_iff (bin : R → C) (c : C) :
    load bin c = 0 ↔ ¬ (univ.filter fun r => bin r = c).Nonempty := by
  rw [load, Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty]

/-- The loads add up to the number of balls. -/
theorem sum_load (bin : R → C) : ∑ c, load bin c = Fintype.card R := by
  simp only [load]
  rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (bin r))]

/-- Choosing the bin first gives `none` with probability `1/|C|` per empty bin. -/
theorem binFirst_none [Nonempty C] (bin : R → C) :
    binFirst bin none =
      ∑ c, if load bin c = 0 then (Fintype.card C : ℝ≥0∞)⁻¹ else 0 := by
  rw [binFirst, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PMF.uniformOfFintype_apply]
  by_cases h : (univ.filter fun r => bin r = c).Nonempty
  · have h0 : load bin c ≠ 0 := fun h0 => (load_eq_zero_iff bin c).1 h0 h
    simp [h, h0, PMF.map_apply]
  · have h0 : load bin c = 0 := (load_eq_zero_iff bin c).2 h
    simp [h, h0]

/-- Choosing the bin first gives ball `r` in bin `c` with probability `1/(|C| · load c)` if `r` is
in `c`, and never otherwise. -/
theorem binFirst_some [Nonempty C] (bin : R → C) (r : R) (c : C) :
    binFirst bin (some (r, c)) =
      if bin r = c then (Fintype.card C : ℝ≥0∞)⁻¹ * (load bin c : ℝ≥0∞)⁻¹ else 0 := by
  rw [binFirst, PMF.bind_apply_eq_of_unique _ (a₀ := c) fun c' _ hc' => by
    split_ifs with h
    · exact PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ h' =>
        hc' (Prod.mk.inj (Option.some.inj h')).2
    · simp]
  rw [PMF.uniformOfFintype_apply]
  by_cases h : (univ.filter fun r => bin r = c).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true h),
      PMF.map_apply_eq_of_unique _ (a₀ := r) rfl fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).1]
    by_cases hr : bin r = c <;> simp [hr, PMF.uniformOfFinset_apply, load]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hr : bin r ≠ c := fun hr => h ⟨r, by simp [hr]⟩
    simp [hr]

omit [Fintype C] [DecidableEq C] in
/-- Choosing the ball first never gives `none`. -/
theorem ballFirst_none [Nonempty R] (bin : R → C) : ballFirst bin none = 0 := by
  simp [ballFirst, PMF.map_apply]

omit [Fintype C] in
/-- Choosing the ball first gives ball `r` in bin `c` with probability `1/|R|` if `r` is in `c`,
and never otherwise. -/
theorem ballFirst_some [Nonempty R] (bin : R → C) (r : R) (c : C) :
    ballFirst bin (some (r, c)) = if bin r = c then (Fintype.card R : ℝ≥0∞)⁻¹ else 0 := by
  rw [ballFirst]
  split_ifs with hr
  · rw [PMF.map_apply_eq_of_unique _ (a₀ := r) (by simp [hr])
      fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1]
    simp
  · exact PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ h =>
      hr ((Prod.mk.inj (Option.some.inj h)).1 ▸ (Prod.mk.inj (Option.some.inj h)).2)

/-- Positive part of one bin's term, summed over the balls of that bin. -/
private theorem sum_fiber_tsub (bin : R → C) (c : C) :
    (∑ _r ∈ univ.filter (fun r => bin r = c),
        ((Fintype.card C : ℝ≥0∞)⁻¹ * (load bin c : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹)) +
      (if load bin c = 0 then (Fintype.card C : ℝ≥0∞)⁻¹ else 0) =
      (Fintype.card C : ℝ≥0∞)⁻¹ - (load bin c : ℝ≥0∞) / Fintype.card R := by
  rw [Finset.sum_const, nsmul_eq_mul]
  change (load bin c : ℝ≥0∞) * _ + _ = _
  by_cases h0 : load bin c = 0
  · simp [h0]
  · have hL : (load bin c : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
    have hLt : (load bin c : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    simp only [h0, ↓reduceIte, add_zero]
    rw [ENNReal.mul_sub (fun _ _ => hLt), ← mul_assoc,
      mul_comm (load bin c : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hL hLt, mul_one,
      div_eq_mul_inv]

/-- **Statistical core of Lemma B.1.** Choosing a uniform bin and then a uniform ball in it is
within statistical distance `loadDeficit bin` of choosing a uniform ball. -/
theorem closeTo_binFirst_ballFirst [Nonempty R] [Nonempty C] (bin : R → C) :
    CloseTo (binFirst bin) (ballFirst bin) (loadDeficit bin) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_option, binFirst_none, ballFirst_none,
    tsub_zero, Fintype.sum_prod_type]
  have hsome : ∀ r : R, ∑ c, (binFirst bin (some (r, c)) - ballFirst bin (some (r, c))) =
      (Fintype.card C : ℝ≥0∞)⁻¹ * (load bin (bin r) : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹ := by
    intro r
    rw [Finset.sum_eq_single (bin r) (fun c _ hc => by
      simp [binFirst_some, ballFirst_some, Ne.symm hc]) (by simp)]
    simp [binFirst_some, ballFirst_some]
  simp only [hsome]
  rw [← Finset.sum_fiberwise univ bin, add_comm, ← Finset.sum_add_distrib]
  have hfib : ∀ c : C, ∑ r ∈ univ.filter (fun r => bin r = c),
      ((Fintype.card C : ℝ≥0∞)⁻¹ * (load bin (bin r) : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹) =
      ∑ r ∈ univ.filter (fun r => bin r = c),
        ((Fintype.card C : ℝ≥0∞)⁻¹ * (load bin c : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹) :=
    fun c => Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]
  simp only [hfib, sum_fiber_tsub, loadDeficit]
  push_cast
  refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
  rfl

/-! ### The expected load deficit of a pairwise independent hash -/

/-- The load deficit as half the `ℓ₁` deviation of the loads from their mean, in real numbers. -/
private theorem coe_loadDeficit [Nonempty R] [Nonempty C] (bin : R → C) :
    (loadDeficit bin : ℝ) = (∑ c, |(load bin c : ℝ) - Fintype.card R / Fintype.card C|) /
      (2 * Fintype.card R) := by
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ c, ((load bin c : ℝ) - Fintype.card R / Fintype.card C) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (∑ c, (load bin c : ℝ)) = Fintype.card R := by exact_mod_cast sum_load bin
    rw [this]
    field_simp
    ring
  have hterm : ∀ c, (((Fintype.card C : ℝ≥0)⁻¹ - (load bin c : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ) =
      (|(load bin c : ℝ) - Fintype.card R / Fintype.card C| -
        ((load bin c : ℝ) - Fintype.card R / Fintype.card C)) / (2 * Fintype.card R) := by
    intro c
    rw [NNReal.coe_sub_def, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_natCast, NNReal.coe_natCast]
    rcases le_total ((load bin c : ℝ) - Fintype.card R / Fintype.card C) 0 with h | h
    · rw [abs_of_nonpos h]
      have : (0 : ℝ) ≤ (Fintype.card C : ℝ)⁻¹ - load bin c / Fintype.card R := by
        rw [sub_nonneg, div_le_iff₀ hR, inv_mul_eq_div]
        linarith
      rw [max_eq_left this]
      field_simp
      ring
    · rw [abs_of_nonneg h, sub_self, zero_div]
      apply max_eq_right
      rw [sub_nonpos, le_div_iff₀ hR, inv_mul_eq_div]
      linarith
  rw [loadDeficit, NNReal.coe_sum]
  simp only [hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, sub_zero]

/-- **Expected load deficit of a pairwise independent hash.** For a pairwise independent family
`h i : R → C`, the load deficit of `h i` is on average at most `√(|C| / |R|) / 2`: each load has
mean `|R| / |C|` and variance at most `|R| / |C|`
(`IsPairwiseIndependentHash.expect_card_filter_sub_sq_le`), so its mean absolute deviation is at
most `√(|R| / |C|)`. -/
theorem _root_.Cslib.Probability.IsPairwiseIndependentHash.expect_loadDeficit_le [Nonempty R]
    {ι : Type*} [Fintype ι] {h : ι → R → C} (hh : IsPairwiseIndependentHash h) :
    𝔼 i, (loadDeficit (h i) : ℝ) ≤ √(Fintype.card C / Fintype.card R) / 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp only [univ_eq_empty, expect_empty]
    positivity
  have : Nonempty C := ⟨h i₀ (Classical.arbitrary R)⟩
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hbin (c : C) : 𝔼 i, |(load (h i) c : ℝ) - Fintype.card R / Fintype.card C| ≤
      √(Fintype.card R / Fintype.card C) := by
    refine Real.expect_le_sqrt_of_expect_sq_le _ ?_
    simpa only [sq_abs, load, card_univ] using hh.expect_card_filter_sub_sq_le (𝕜 := ℝ) univ c
  simp only [coe_loadDeficit]
  rw [← expect_div, expect_sum_comm, div_le_iff₀ (by positivity)]
  have hsplit : (Fintype.card C : ℝ) * √(Fintype.card R / Fintype.card C) =
      √(Fintype.card C / Fintype.card R) / 2 * (2 * Fintype.card R) := by
    rw [show (Fintype.card C : ℝ) * √(Fintype.card R / Fintype.card C) =
        √((Fintype.card C : ℝ) ^ 2 * (Fintype.card R / Fintype.card C)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC.le],
      show √(Fintype.card C / Fintype.card R) / 2 * (2 * Fintype.card R) =
        √((Fintype.card C : ℝ) / Fintype.card R * Fintype.card R ^ 2) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
        ring]
    congr 1
    field_simp
  calc ∑ c, 𝔼 i, |(load (h i) c : ℝ) - Fintype.card R / Fintype.card C|
      ≤ ∑ _c : C, √(Fintype.card R / Fintype.card C) := sum_le_sum fun c _ => hbin c
    _ = √(Fintype.card C / Fintype.card R) / 2 * (2 * Fintype.card R) := by
      rw [sum_const, card_univ, nsmul_eq_mul, hsplit]

/-- **Expected load deficit of a random map.** Summed over all maps `R → C`, the load deficit is
at most `|C| ^ |R| * (√(|C| / |R|) / 2)`: a uniformly random map is a pairwise independent hash
(`isKWiseIndependentHash_id`). With no bins there are no maps and both sides are `0`. -/
theorem sum_loadDeficit_le [DecidableEq R] [Nonempty R] :
    ∑ F : R → C, (loadDeficit F : ℝ) ≤
      (Fintype.card C : ℝ) ^ Fintype.card R * (√(Fintype.card C / Fintype.card R) / 2) := by
  rcases isEmpty_or_nonempty C with hC | hC
  · simp [Fintype.card_eq_zero, Fintype.card_ne_zero]
  have h := ((isKWiseIndependentHash_id (X := R) (Y := C) 2).isPairwiseIndependentHash
    le_rfl).expect_loadDeficit_le
  rw [expect_eq_sum_div_card, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr univ_nonempty)),
    card_univ, Fintype.card_fun,
    Nat.cast_pow] at h
  simpa only [id, mul_comm] using h

end Cslib.Probability.BallsIntoBins
