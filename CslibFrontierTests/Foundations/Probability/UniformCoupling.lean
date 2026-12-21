/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Probability.UniformCoupling

/-!
# Tests for Sequential Maximal Uniform Coupling

Concrete non-vacuity and automation witnesses for
`CslibFrontier.Foundations.Probability.UniformCoupling`:

* `μ₂` on `Fin 2 → Bool` with point masses `(1/2, 1/4, 1/8, 1/8)`: exact `maxProb μ₂ = 1 / 2`
  and `minEntropyDeficit μ₂ = 1 > 0`, witnessing coupling marginals, Lemma 3.1 (a)
  (`expectedHammingDist_le_sqrt`), Equation (5) collision probability
  (`collisionProb_hybridLaw_le`), Lemma 3.1 (b) (`prob_condProb_gt_le`) on the nontrivial proper
  subset `{0}`, and random-subset expected Hamming distance
  (`bernoulliAverage_expectedHammingDist_restrict`,
  `bernoulliAverage_expectedHammingDist_restrict_le`).
* `μ₃` on `Fin 3 → Bool` supported on `{x | x 0 = true}` with uniform mass `1 / 4` on each
  supported string: exercises the zero-probability conditional-tail fallback branch
  (`headMarginal μ₃ false = 0`) with exact `minEntropyDeficit μ₃ = 1 > 0`, nontrivial proper
  subset `{0, 2}`, and genuinely nontrivial (`< 1`) Lemma 3.1 (b) thresholds satisfying
  `m - |I| > D + s` (`I = ∅, s = 1` with threshold `1 / 2 < 1`, and proper subset `I = {0},
  s = 1 / 2` with threshold `2 ^ (-1 / 2) < 1`).
* Automation witnesses (`witness_simp_api` and `witness_grind_api`) actively exercising every
  exported `@[simp]` and `scoped grind` rule under `open scoped Cslib.Probability.UniformCoupling`.
-/

public section

noncomputable section

open Cslib.Probability.UniformCoupling
open scoped BigOperators Cslib.Probability.UniformCoupling

namespace Cslib.Tests.UniformCoupling

/-! ### Witness 1: Non-uniform distribution on `Fin 2 → Bool` (`D_∞ = 1`) -/

/-- Non-uniform probability distribution on `Fin 2 → Bool` with masses `1/2, 1/4, 1/8, 1/8`. -/
@[expose] def mu2 (x : Fin 2 → Bool) : ℝ :=
  if x 0 then (if x 1 then 1 / 2 else 1 / 4) else (if x 1 then 1 / 8 else 1 / 8)

/-- `mu2` is nonnegative everywhere. -/
theorem mu2_nonneg (x : Fin 2 → Bool) : 0 ≤ mu2 x := by
  unfold mu2
  split_ifs <;> norm_num

/-- Helper evaluating a sum over `Fin 2 → Bool` into its 4 explicit terms. -/
private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 (a : Bool) :
      ∑ y : Fin 1 → Bool, f ((Fin.consEquiv (fun _ : Fin 2 => Bool)) (a, y)) =
        f ![a, true] + f ![a, false] := by
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
    refine congrArg₂ (· + ·) (congrArg f ?_) (congrArg f ?_)
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  rw [h1 true, h1 false]
  ring

/-- `mu2` sums to `1`. -/
theorem sum_mu2 : ∑ x : Fin 2 → Bool, mu2 x = 1 := by
  rw [sum_fin2_bool]
  norm_num [mu2]

/-- The maximum point mass of `mu2` is exactly `1 / 2`. -/
theorem maxProb_mu2 : maxProb mu2 = 1 / 2 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
  · unfold mu2
    split_ifs <;> norm_num
  · have h := le_maxProb mu2 ![true, true]
    simpa only [mu2, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true] using h

/-- The min-entropy deficit of `mu2` is exactly `1 > 0`. -/
theorem minEntropyDeficit_mu2 : minEntropyDeficit mu2 = 1 := by
  unfold minEntropyDeficit
  rw [maxProb_mu2]
  have h : (2 : ℝ) ^ (2 : ℕ) * (1 / 2 : ℝ) = 2 := by norm_num
  rw [h, Real.logb_self_eq_one (by norm_num)]

/-- Concrete non-vacuity witness on `Fin 2 → Bool` exercising marginals, Lemma 3.1 (a),
Equation (5) collision probability, Lemma 3.1 (b) on `{0}`, and random-subset Hamming distance. -/
theorem witness_mu2_all :
    (∀ x, ∑ u, uniformCoupling mu2 (x, u) = mu2 x) ∧
    (∀ u, ∑ x, uniformCoupling mu2 (x, u) = (2 : ℝ)⁻¹ ^ 2) ∧
    expectedHammingDist mu2 ≤ Real.sqrt 2 ∧
    collisionProb (hybridLaw mu2 ({0} : Finset (Fin 2))) ≤ 1 / 2 ∧
    (∑ p : (Fin 2 → Bool) × (Fin 2 → Bool),
      if condProb mu2 ({0} : Finset (Fin 2)) (restrict {0} p.2) (restrictCompl {0} p.1) >
          (2 : ℝ) ^ (-((2 - ({0} : Finset (Fin 2)).card : ℕ) : ℝ) + 1 + 1)
      then uniformCoupling mu2 p else 0) ≤ (2 : ℝ) ^ (-(1 : ℝ)) ∧
    Cslib.BitString.bernoulliAverage (1 / 2 : ℝ)
        (fun M : Fin 2 → Bool =>
          ∑ p : (Fin 2 → Bool) × (Fin 2 → Bool),
            uniformCoupling mu2 p *
              (hammingDist (restrict (maskToFinset M) p.1)
                (restrict (maskToFinset M) p.2) : ℝ)) ≤
      (1 / 2 : ℝ) * Real.sqrt 2 := by
  have hD : minEntropyDeficit mu2 ≤ 1 := minEntropyDeficit_mu2.le
  refine ⟨sum_uniformCoupling_right mu2_nonneg sum_mu2,
    sum_uniformCoupling_left mu2_nonneg sum_mu2, ?_, ?_, ?_, ?_⟩
  · have h := expectedHammingDist_le_sqrt (D := 1) mu2_nonneg sum_mu2 hD
    simpa only [Nat.cast_ofNat, mul_one] using h
  · rw [← maxProb_mu2]
    exact collisionProb_hybridLaw_le mu2_nonneg sum_mu2 {0}
  · exact prob_condProb_gt_le (D := 1) (s := 1) mu2_nonneg sum_mu2 hD {0}
  · have h := bernoulliAverage_expectedHammingDist_restrict_le
      (ρ := (1 / 2 : ℝ)) (D := 1) (by norm_num) mu2_nonneg sum_mu2 hD
    simpa only [Nat.cast_ofNat, mul_one] using h

/-! ### Witness 2: Supported half-cube distribution on `Fin 3 → Bool` (`D_∞ = 1`) -/

/-- Distribution on `Fin 3 → Bool` placing mass `1 / 4` on strings with `x 0 = true` and `0`
elsewhere, exercising the zero-mass `condTail` fallback branch. -/
@[expose] def mu3 (x : Fin 3 → Bool) : ℝ :=
  if x 0 then 1 / 4 else 0

/-- `mu3` is nonnegative everywhere. -/
theorem mu3_nonneg (x : Fin 3 → Bool) : 0 ≤ mu3 x := by
  unfold mu3
  split_ifs <;> norm_num

/-- `mu3` sums to `1`. -/
theorem sum_mu3 : ∑ x : Fin 3 → Bool, mu3 x = 1 := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, mu3, Fin.cons_zero, Bool.false_eq_true, ite_true, ite_false,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Maximum point mass of `mu3` is `1 / 4`. -/
theorem maxProb_mu3 : maxProb mu3 = 1 / 4 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
  · unfold mu3
    split_ifs <;> norm_num
  · have h := le_maxProb mu3 (fun _ => true)
    simpa only [mu3, ite_true] using h

/-- Min-entropy deficit of `mu3` is `1`. -/
theorem minEntropyDeficit_mu3 : minEntropyDeficit mu3 = 1 := by
  unfold minEntropyDeficit
  rw [maxProb_mu3]
  have h : (2 : ℝ) ^ (3 : ℕ) * (1 / 4 : ℝ) = 2 := by norm_num
  rw [h, Real.logb_self_eq_one (by norm_num)]

/-- Concrete non-vacuity witness on `Fin 3 → Bool` with nontrivial proper subset `{0, 2}`. -/
theorem witness_mu3_all :
    headMarginal mu3 false = 0 ∧
    (∀ u, ∑ x, uniformCoupling mu3 (x, u) = (2 : ℝ)⁻¹ ^ 3) ∧
    expectedHammingDist mu3 ≤ Real.sqrt 3 ∧
    collisionProb (hybridLaw mu3 ({0, 2} : Finset (Fin 3))) ≤ 1 / 4 ∧
    (∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
      if condProb mu3 ({0, 2} : Finset (Fin 3)) (restrict {0, 2} p.2) (restrictCompl {0, 2} p.1) >
          (2 : ℝ) ^ (-((3 - ({0, 2} : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 2)
      then uniformCoupling mu3 p else 0) ≤ (2 : ℝ) ^ (-(2 : ℝ)) ∧
    Cslib.BitString.bernoulliAverage (1 / 3 : ℝ)
        (fun M : Fin 3 → Bool =>
          ∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
            uniformCoupling mu3 p *
              (hammingDist (restrict (maskToFinset M) p.1)
                (restrict (maskToFinset M) p.2) : ℝ)) =
      (1 / 3 : ℝ) * expectedHammingDist mu3 := by
  have hD : minEntropyDeficit mu3 ≤ 1 := minEntropyDeficit_mu3.le
  refine ⟨?_, sum_uniformCoupling_left mu3_nonneg sum_mu3, ?_, ?_, ?_,
    bernoulliAverage_expectedHammingDist_restrict (1 / 3 : ℝ) mu3⟩
  · simp only [headMarginal, mu3, Fin.cons_zero, Bool.false_eq_true, ite_false,
      Finset.sum_const_zero]
  · have h := expectedHammingDist_le_sqrt (D := 1) mu3_nonneg sum_mu3 hD
    simpa only [Nat.cast_ofNat, mul_one] using h
  · rw [← maxProb_mu3]
    exact collisionProb_hybridLaw_le mu3_nonneg sum_mu3 {0, 2}
  · exact prob_condProb_gt_le (D := 1) (s := 2) mu3_nonneg sum_mu3 hD {0, 2}

/-- Nontrivial `< 1` threshold witnesses for Lemma 3.1 (b) (`prob_condProb_gt_le`) on `mu3`
(`m = 3, D = 1`) where `m - |I| > D + s`:
1. `I = ∅, s = 1` gives threshold `2 ^ (-3 + 1 + 1) = 1 / 2 < 1` and tail bound `≤ 1 / 2`.
2. Proper subset `I = {0}, s = 1 / 2` gives threshold `2 ^ (-2 + 1 + 1/2) = 2 ^ (-1/2) < 1` and
   tail bound `≤ 2 ^ (-1/2)`. -/
theorem witness_mu3_nontrivial_tail :
    (2 : ℝ) ^ (-((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1) = 1 / 2 ∧
    (∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
      if condProb mu3 (∅ : Finset (Fin 3)) (restrict ∅ p.2) (restrictCompl ∅ p.1) >
          (2 : ℝ) ^ (-((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1)
      then uniformCoupling mu3 p else 0) ≤ (2 : ℝ) ^ (-(1 : ℝ)) ∧
    (2 : ℝ) ^ (-((3 - ({0} : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)) < 1 ∧
    (∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
      if condProb mu3 ({0} : Finset (Fin 3)) (restrict {0} p.2) (restrictCompl {0} p.1) >
          (2 : ℝ) ^ (-((3 - ({0} : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + (1 / 2 : ℝ))
      then uniformCoupling mu3 p else 0) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hD : minEntropyDeficit mu3 ≤ 1 := minEntropyDeficit_mu3.le
  have hthr1 : (2 : ℝ) ^ (-((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1) = 1 / 2 := by
    have hexp : -((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1 = (-1 : ℝ) := by
      norm_num
    rw [hexp, Real.rpow_neg_one]
    norm_num
  have hthr2 : (2 : ℝ) ^ (-((3 - ({0} : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    norm_num
  refine ⟨hthr1, prob_condProb_gt_le (D := 1) (s := 1) mu3_nonneg sum_mu3 hD ∅, hthr2,
    prob_condProb_gt_le (D := 1) (s := 1 / 2) mu3_nonneg sum_mu3 hD {0}⟩

/-! ### Automation API witnesses (`simp` and `scoped grind`) -/

/-- Exercises every exported `@[simp]` normal-form lemma in `Cslib.Probability.UniformCoupling`. -/
theorem witness_simp_api {m : ℕ} (p : ℝ) (I : Finset (Fin m)) (J : Finset (Fin (m + 1)))
    (u : {i : Fin m // i ∈ I} → Bool) (y : {i : Fin m // i ∉ I} → Bool)
    (v x M : Fin m → Bool) (i : Fin m) (μ₀ : (Fin 0 → Bool) → ℝ)
    (μ₁ : (Fin (m + 1) → Bool) → ℝ) (q : (Fin 0 → Bool) × (Fin 0 → Bool))
    (x₁ u₁ : Fin (m + 1) → Bool) (I₀ : Finset (Fin 0)) (z₀ : Fin 0 → Bool) :
    bitCoupling p true true = min p (1 / 2) ∧
    bitCoupling p true false = max (p - 1 / 2) 0 ∧
    bitCoupling p false true = max (1 / 2 - p) 0 ∧
    bitCoupling p false false = min (1 - p) (1 / 2) ∧
    restrict I (combine I u y) = u ∧
    restrictCompl I (combine I u y) = y ∧
    combine I (restrict I v) (restrictCompl I x) = splice I v x ∧
    splice ∅ v x = x ∧
    splice Finset.univ v x = v ∧
    (i ∈ maskToFinset M ↔ M i = true) ∧
    (i ∈ tailFinset J ↔ i.succ ∈ J) ∧
    uniformCoupling μ₀ q = 1 ∧
    uniformCoupling μ₁ (x₁, u₁) =
      bitCoupling (headMarginal μ₁ true) (x₁ 0) (u₁ 0) *
        uniformCoupling (condTail μ₁ (x₁ 0)) (Fin.tail x₁, Fin.tail u₁) ∧
    binaryEntropy 0 = 0 ∧
    binaryEntropy 1 = 0 ∧
    binaryEntropy (2 : ℝ)⁻¹ = 1 ∧
    expectedHammingDist μ₀ = 0 ∧
    biasSumSq μ₀ = 0 ∧
    hybridLaw μ₀ I₀ z₀ = 1 := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Exercises every exported `scoped grind` equation in `Cslib.Probability.UniformCoupling`. -/
theorem witness_grind_api {m : ℕ} (I : Finset (Fin m)) (J : Finset (Fin (m + 1)))
    (u : {i : Fin m // i ∈ I} → Bool) (y : {i : Fin m // i ∉ I} → Bool)
    (v x M : Fin m → Bool) (i : Fin m) (j : {i : Fin m // i ∈ I}) (k : {i : Fin m // i ∉ I})
    (μ₀ : (Fin 0 → Bool) → ℝ) (μ₁ : (Fin (m + 1) → Bool) → ℝ)
    (q : (Fin 0 → Bool) × (Fin 0 → Bool)) (x₁ u₁ : Fin (m + 1) → Bool)
    (I₀ : Finset (Fin 0)) (z₀ : Fin 0 → Bool) :
    restrict I v j = v j.val ∧
    restrictCompl I x k = x k.val ∧
    splice I v x i = (if i ∈ I then v i else x i) ∧
    restrict I (combine I u y) = u ∧
    restrictCompl I (combine I u y) = y ∧
    combine I (restrict I v) (restrictCompl I x) = splice I v x ∧
    splice ∅ v x = x ∧
    splice Finset.univ v x = v ∧
    (i ∈ maskToFinset M ↔ M i = true) ∧
    (i ∈ tailFinset J ↔ i.succ ∈ J) ∧
    uniformCoupling μ₀ q = 1 ∧
    uniformCoupling μ₁ (x₁, u₁) =
      bitCoupling (headMarginal μ₁ true) (x₁ 0) (u₁ 0) *
        uniformCoupling (condTail μ₁ (x₁ 0)) (Fin.tail x₁, Fin.tail u₁) ∧
    binaryEntropy 0 = 0 ∧
    binaryEntropy 1 = 0 ∧
    binaryEntropy (2 : ℝ)⁻¹ = 1 ∧
    expectedHammingDist μ₀ = 0 ∧
    biasSumSq μ₀ = 0 ∧
    hybridLaw μ₀ I₀ z₀ = 1 := by
  have h1 : restrict I v j = v j.val := by grind
  have h2 : restrictCompl I x k = x k.val := by grind
  have h3 : splice I v x i = (if i ∈ I then v i else x i) := by grind
  have h4 : restrict I (combine I u y) = u := by grind
  have h5 : restrictCompl I (combine I u y) = y := by grind
  have h6 : combine I (restrict I v) (restrictCompl I x) = splice I v x := by grind
  have h7 : splice ∅ v x = x := by grind
  have h8 : splice Finset.univ v x = v := by grind
  have h9 : (i ∈ maskToFinset M ↔ M i = true) := by grind
  have h10 : (i ∈ tailFinset J ↔ i.succ ∈ J) := by grind
  have h11 : uniformCoupling μ₀ q = 1 := by grind
  have h12 : uniformCoupling μ₁ (x₁, u₁) =
      bitCoupling (headMarginal μ₁ true) (x₁ 0) (u₁ 0) *
        uniformCoupling (condTail μ₁ (x₁ 0)) (Fin.tail x₁, Fin.tail u₁) := by grind
  have h13 : binaryEntropy 0 = 0 := by grind
  have h14 : binaryEntropy 1 = 0 := by grind
  have h15 : binaryEntropy (2 : ℝ)⁻¹ = 1 := by grind
  have h16 : expectedHammingDist μ₀ = 0 := by grind
  have h17 : biasSumSq μ₀ = 0 := by grind
  have h18 : hybridLaw μ₀ I₀ z₀ = 1 := by grind
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

end Cslib.Tests.UniformCoupling
