/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram

/-!
# Add/remove histogram adjacency and lower bounds: witnesses and boundary checks

* **Negative adjacency boundary:** replacing one record keeps `histogramWeight` fixed at `2`
  while giving `histogramL1Dist = 2`, so `HistogramAdjacent` fails even though `HammingAdjacent`
  holds on the underlying `Fin 2 → Bool` row tuples.
* **Group privacy & one-way marginals:** any `(ε, 0)`-private mechanism preserves privacy at `ℓ₁`
  distance `2` with parameter `2 ε`, and any constant `(0, 0)`-private mechanism fails the
  one-way marginals accuracy condition on some histogram of weight `1`.
* **McShane extension & optimal row matching:** `exists_perm_hammingDist_eq_countExcess` aligns two
  permuted datasets at Hamming distance `0`, and `exists_histogram_lipschitz_extension` extends
  a symmetric counting query to a `(1 / 2)`-`ℓ₁`-Lipschitz histogram query matching `rowCount`.
* **De's small-universe lower bound (`[DworkRoth2014]`, Theorem 8.8):** non-vacuity and parameter
  witnesses at `k = 2`, `d = 33`, `ε = 1 / 40` (`n = 40`, noise `5 / 128`) and at the boundary
  `ε = 1 / 36` (`n = 36`, noise `9 / 256`), witnessed by a constant `(0, 0)`-private mechanism.
-/

public section

namespace CslibFrontierTests.PrivacyHistogramLowerBound

open Cslib Cslib.Privacy
open scoped ENNReal

/-! ### Negative boundary: row replacement is distance 2, not adjacent -/

/-- A one-record replacement on weight `2` over `Bool` changes two histogram bins by `1` each,
giving `histogramL1Dist = 2` and therefore failing `HistogramAdjacent`. -/
example :
    let h₁ : Histogram Bool := fun b => if b = false then 2 else 0
    let h₂ : Histogram Bool := fun _ => 1
    histogramWeight h₁ = 2 ∧ histogramWeight h₂ = 2 ∧
      histogramL1Dist h₁ h₂ = 2 ∧ ¬ HistogramAdjacent h₁ h₂ := by
  simp only [histogramWeight, histogramL1Dist, HistogramAdjacent, Fintype.sum_bool, Nat.dist]
  norm_num

/-- Transferring row-replacement `HammingAdjacent` through `rowCount` gives `histogramL1Dist = 2`,
showing why `DifferentiallyPrivate.comp_rowCount` doubles `ε`. -/
example :
    let x : Fin 2 → Bool := ![false, true]
    let y : Fin 2 → Bool := ![true, true]
    HammingAdjacent x y ∧ histogramL1Dist (rowCount x) (rowCount y) = 2 ∧
      ¬ HistogramAdjacent (rowCount x) (rowCount y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hammingAdjacent_iff_hammingDist_le_one]
    decide
  · simp only [histogramL1Dist, rowCount_apply, Fintype.sum_bool, Nat.dist]
    decide
  · simp only [HistogramAdjacent, histogramL1Dist, rowCount_apply, Fintype.sum_bool, Nat.dist]
    decide

/-! ### Group privacy and one-way marginals on histograms -/

/-- Pure `ℓ₁` group privacy at distance `2` and `rowCount` transfer for `HammingAdjacent`. -/
example {M : Histogram Bool → PMF Unit} {ε : ℝ}
    (hM : DifferentiallyPrivate HistogramAdjacent M ε 0) :
    DifferentiallyPrivate (fun h₁ h₂ => histogramL1Dist h₁ h₂ ≤ 2) M (2 * ε) 0 ∧
      DifferentiallyPrivate HammingAdjacent (fun x : Fin 2 → Bool => M (rowCount x))
        (2 * ε) 0 := by
  refine ⟨?_, hM.comp_rowCount_of_pure⟩
  simpa only [Nat.cast_ofNat] using hM.histogramL1Dist_le_of_pure 2

/-- A constant mechanism over `Histogram (Fin 2 → Bool)` is `(0, 0)`-private, so by
`DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals_histogram` it cannot be accurate on every
histogram of weight `1`. -/
example :
    let M : Histogram (Fin 2 → Bool) → PMF (Fin 2 → ℝ) := fun _ => PMF.pure 0
    DifferentiallyPrivate HistogramAdjacent M 0 0 ∧
      ¬ (∀ h : Histogram (Fin 2 → Bool), histogramWeight h = 1 →
        2⁻¹ ≤ (M h).toOuterMeasure (accurateHistogramMarginals 1 h)) := by
  refine ⟨fun _ _ _ S => by simp, fun hacc => ?_⟩
  have hle := DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals_histogram
    (κ := Fin 2) (M := fun _ => PMF.pure 0) (ε := 0) (fun _ _ _ S => by simp) 1 hacc
  norm_num at hle
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-! ### Optimal row matching and McShane Lipschitz extension -/

/-- Permuted `Fin 2 → Bool` datasets match with Hamming distance `0 = countExcess`. -/
example :
    ∃ σ : Equiv.Perm (Fin 2),
      hammingDist ![false, true] (![true, false] ∘ σ) =
        countExcess ![false, true] ![true, false] :=
  exists_perm_hammingDist_eq_countExcess ![false, true] ![true, false]

/-- Extending the permutation-invariant `1`-Hamming-Lipschitz query `fun x => (rowCount x true : ℝ)`
yields a `(1 / 2)`-`ℓ₁`-Lipschitz histogram query matching `rowCount`. -/
example :
    ∃ F : Histogram Bool → ℝ,
      (∀ h₁ h₂, |F h₁ - F h₂| ≤ (histogramL1Dist h₁ h₂ : ℝ) / 2) ∧
      ∀ x : Fin 2 → Bool, F (rowCount x) = (rowCount x true : ℝ) := by
  refine exists_histogram_lipschitz_extension
    (fun x σ => congrArg Nat.cast (rowCount_comp_equiv x σ true)) fun x y hxy => ?_
  have hdist : histogramL1Dist (rowCount x) (rowCount y) ≤ 2 :=
    (histogramL1Dist_rowCount_le_two_mul_hammingDist x y).trans
      (Nat.mul_le_mul_left 2 (hammingAdjacent_iff_hammingDist_le_one.mp hxy))
  have hw : rowCount x true + rowCount x false = rowCount y true + rowCount y false := by
    have hx := histogramWeight_rowCount x
    have hy := histogramWeight_rowCount y
    simp only [histogramWeight, Fintype.sum_bool] at hx hy
    omega
  simp only [histogramL1Dist, Fintype.sum_bool, Nat.dist] at hdist
  have h1 : rowCount x true ≤ rowCount y true + 1 := by omega
  have h2 : rowCount y true ≤ rowCount x true + 1 := by omega
  rw [abs_le]
  constructor
  · have : (rowCount y true : ℝ) ≤ rowCount x true + 1 := by exact_mod_cast h2
    linarith
  · have : (rowCount x true : ℝ) ≤ rowCount y true + 1 := by exact_mod_cast h1
    linarith

/-! ### Theorem 8.8 witnesses in add/remove histogram adjacency -/

/-- Constant `0` mechanism witness for `exists_histogram_query_forall_exists_half_lt` over
`Fin 33` with `k = 2`. -/
theorem histogram_theorem8_8_const_witness (n : ℕ) (ε c : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 36)
    (hn : min (2 : ℝ) 33 / (2 * ε) ≤ n) (hc : min (2 : ℝ) 33 / (2048 * ε) = c) :
    ∃ F : Histogram (Fin 33) → Fin 2 → ℝ,
      PointwiseSensitivity HistogramAdjacent F 1 ∧
      ∃ h : Histogram (Fin 33), histogramWeight h = n ∧ ∃ j, c ≤ |F h j| := by
  obtain ⟨F, hFsens, hF⟩ := exists_histogram_query_forall_exists_half_lt
    (X := Fin 33) (k := 2) (n := n) le_rfl (by simp only [Fintype.card_fin]; norm_num)
    hε hε' (by simpa only [Nat.cast_ofNat, Fintype.card_fin] using hn)
  have h0 : DifferentiallyPrivate HistogramAdjacent
      (fun _ : Histogram (Fin 33) => PMF.pure (0 : Fin 2 → ℝ)) 0 0 := fun _ _ _ S => by simp
  obtain ⟨h, hw, hgt⟩ := hF _ (h0.mono hε.le le_rfl)
  refine ⟨F, hFsens, h, hw, ?_⟩
  by_contra! hlt
  have hnot : (0 : Fin 2 → ℝ) ∉
      {a | ∃ j, min (2 : ℝ) (Fintype.card (Fin 33)) / (2048 * ε) ≤ |a j - F h j|} := by
    rintro ⟨j, hj⟩
    simp only [Fintype.card_fin, Pi.zero_apply, zero_sub, abs_neg] at hj
    rw [show min (2 : ℝ) (33 : ℕ) / (2048 * ε) = c by simpa using hc] at hj
    linarith [hlt j]
  have hzero : (PMF.pure (0 : Fin 2 → ℝ)).toOuterMeasure
      {a | ∃ j, min (2 : ℝ) (Fintype.card (Fin 33)) / (2048 * ε) ≤ |a j - F h j|} = 0 := by
    rw [PMF.toOuterMeasure_pure_apply]
    split
    · exact absurd ‹_› hnot
    · rfl
  rw [Nat.cast_ofNat, hzero] at hgt
  norm_num at hgt

/-- At `k = 2`, `d = 33`, `ε = 1 / 40`, and `n = 40`, `exists_histogram_query_forall_exists_half_lt`
is non-vacuous and produces sensitivity `≤ 1` and a weight-`40` histogram where the constant `0`
mechanism incurs noise at least `5 / 128`. -/
example :
    ∃ F : Histogram (Fin 33) → Fin 2 → ℝ,
      PointwiseSensitivity HistogramAdjacent F 1 ∧
      ∃ h : Histogram (Fin 33), histogramWeight h = 40 ∧ ∃ j, (5 / 128 : ℝ) ≤ |F h j| :=
  histogram_theorem8_8_const_witness 40 (1 / 40) (5 / 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Tightness at the threshold `ε = 1 / 36` (`n = 36`, noise `9 / 256`) with `k = 2`, `d = 33`. -/
example :
    ∃ F : Histogram (Fin 33) → Fin 2 → ℝ,
      PointwiseSensitivity HistogramAdjacent F 1 ∧
      ∃ h : Histogram (Fin 33), histogramWeight h = 36 ∧ ∃ j, (9 / 256 : ℝ) ≤ |F h j| :=
  histogram_theorem8_8_const_witness 36 (1 / 36) (9 / 256)
    (by norm_num) le_rfl (by norm_num) (by norm_num)

end CslibFrontierTests.PrivacyHistogramLowerBound
