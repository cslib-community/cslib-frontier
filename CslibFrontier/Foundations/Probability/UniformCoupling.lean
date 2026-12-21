/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sequential Maximal Uniform Coupling for High Min-Entropy Distributions

This module formalizes **Marton's sequential maximal uniform coupling** on the Boolean cube
`Fin m → Bool`, following Section 3 (Lemma 3.1, pp. 5–6) of
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026], which attributes the sequential maximal coupling
construction to [Marton1986].

Given any finite probability distribution `μ : (Fin m → Bool) → ℝ` (`∀ x, 0 ≤ μ x`,
`∑ x, μ x = 1`) with maximum point mass `maxProb μ = ‖μ‖_∞` and min-entropy deficit
`minEntropyDeficit μ = log₂ (2 ^ m * maxProb μ)`, we construct inductively on `m` an explicit
discrete joint distribution `uniformCoupling μ : (Fin m → Bool) × (Fin m → Bool) → ℝ` whose
left marginal is `μ` (`sum_uniformCoupling_right`) and whose right marginal is the uniform
distribution `U_m` (`sum_uniformCoupling_left`). At each bit, `bitCoupling` couples `Ber(p)` and
`Ber(1/2)` maximally so their disagreement probability is `|2 p - 1| / 2`, and the recursion
continues on the conditional tail distribution `condTail μ (x 0)` (falling back to the uniform
distribution on zero-probability branches so every branch remains a valid probability law).

## Main definitions

* `Cslib.Probability.UniformCoupling.bitCoupling`: explicit 4-point maximal coupling of `Ber(p)`
  and `Ber(1/2)`.
* `Cslib.Probability.UniformCoupling.headMarginal`, `Cslib.Probability.UniformCoupling.condTail`:
  first-bit marginal probability and conditional tail distribution on `Fin m → Bool`.
* `Cslib.Probability.UniformCoupling.uniformCoupling`: explicit discrete sequential maximal
  coupling of `μ` with the uniform distribution `U_m` on `Fin m → Bool`.
* `Cslib.Probability.UniformCoupling.maxProb`,
  `Cslib.Probability.UniformCoupling.minEntropyDeficit`,
  `Cslib.Probability.UniformCoupling.shannonEntropy`,
  `Cslib.Probability.UniformCoupling.binaryEntropy`: finite min-entropy deficit and base-2 Shannon
  and binary entropy.
* `Cslib.Probability.UniformCoupling.expectedHammingDist`,
  `Cslib.Probability.UniformCoupling.biasSumSq`: expected Hamming distance under the coupling and
  conditional quadratic bias sum.
* `Cslib.Probability.UniformCoupling.restrict`,
  `Cslib.Probability.UniformCoupling.restrictCompl`,
  `Cslib.Probability.UniformCoupling.combine`, `Cslib.Probability.UniformCoupling.splice`,
  `Cslib.Probability.UniformCoupling.maskToFinset`: coordinate restriction, combination, and
  splicing helpers.
* `Cslib.Probability.UniformCoupling.hybridLaw`, `Cslib.Probability.UniformCoupling.collisionProb`,
  `Cslib.Probability.UniformCoupling.condProb`: induced distribution of `(U_I, X_{Iᶜ})`, its
  collision probability, and the conditional law `Pr[X_{Iᶜ} = y | U_I = u]`.

## Main results

* `Cslib.Probability.UniformCoupling.uniformCoupling_nonneg`,
  `Cslib.Probability.UniformCoupling.sum_uniformCoupling_right`,
  `Cslib.Probability.UniformCoupling.sum_uniformCoupling_left`,
  `Cslib.Probability.UniformCoupling.sum_uniformCoupling`: exact discrete coupling axioms.
* `Cslib.Probability.UniformCoupling.binEntropy_le_log_two_sub_sq_div_two`,
  `Cslib.Probability.UniformCoupling.binaryEntropy_le_one_sub_sq_div_four`: sharp Pinsker and
  elementary quadratic upper bounds on binary entropy.
* `Cslib.Probability.UniformCoupling.shannonEntropy_cons`,
  `Cslib.Probability.UniformCoupling.sub_minEntropyDeficit_le_shannonEntropy`: Shannon entropy
  chain rule and min-entropy lower bound.
* `Cslib.Probability.UniformCoupling.expectedHammingDist_le_sqrt`: **Lemma 3.1 (a)**
  (`E[dist(X, U)] ≤ √(m D)` whenever `minEntropyDeficit μ ≤ D`).
* `Cslib.Probability.UniformCoupling.collisionProb_hybridLaw_le`: **Equation (5)** collision
  probability induction (`∑ z, (Pr[(U_I, X_{Iᶜ}) = z])^2 ≤ maxProb μ`).
* `Cslib.Probability.UniformCoupling.prob_condProb_gt_le`: **Lemma 3.1 (b)** (Equation (3),
  `Pr[condProb I U_I X_{Iᶜ} > 2 ^ (-(m - |I|) + D + s)] ≤ 2 ^ (-s)`).
* `Cslib.Probability.UniformCoupling.bernoulliAverage_expectedHammingDist_restrict`,
  `Cslib.Probability.UniformCoupling.bernoulliAverage_expectedHammingDist_restrict_le`: random
  `Ber(ρ)^m`-subset expected Hamming distance identity and bound (Section 4, Lemma 4.1, p. 7).

## References

* [Y. Dahiya, M. Göös, N. Harms, H. Hatami, P. Hatami, S. Lovett, and W. Yuan, *Communication
  Complexity of Disambiguations of Gap Hamming Distance*, Section 3 (Lemma 3.1, pp. 5–6) and
  Section 4 (Lemma 4.1, p. 7)][DahiyaGoosHarmsHatamiHatamiLovettYuan2026]
* [K. Marton, *A Simple Proof of the Blowing-Up Lemma*][Marton1986]
-/

public section

namespace Cslib.Probability.UniformCoupling

open Finset
open scoped BigOperators

/-! ### Bit-level maximal coupling of `Ber(p)` and `Ber(1/2)` -/

/-- Explicit 4-point maximal coupling of `Ber(p)` (first bit) and `Ber(1/2)` (second bit). -/
@[expose] noncomputable def bitCoupling (p : ℝ) : Bool → Bool → ℝ
  | true, true => min p (1 / 2)
  | true, false => max (p - 1 / 2) 0
  | false, true => max (1 / 2 - p) 0
  | false, false => min (1 - p) (1 / 2)

/-- Simplification of `bitCoupling p true true`. -/
@[simp]
theorem bitCoupling_true_true (p : ℝ) : bitCoupling p true true = min p (1 / 2) := rfl

/-- Simplification of `bitCoupling p true false`. -/
@[simp]
theorem bitCoupling_true_false (p : ℝ) : bitCoupling p true false = max (p - 1 / 2) 0 := rfl

/-- Simplification of `bitCoupling p false true`. -/
@[simp]
theorem bitCoupling_false_true (p : ℝ) : bitCoupling p false true = max (1 / 2 - p) 0 := rfl

/-- Simplification of `bitCoupling p false false`. -/
@[simp]
theorem bitCoupling_false_false (p : ℝ) : bitCoupling p false false = min (1 - p) (1 / 2) := rfl

/-- Every entry of `bitCoupling p` is nonnegative when `p ∈ [0, 1]`. -/
theorem bitCoupling_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : Bool) :
    0 ≤ bitCoupling p a b := by
  cases a <;> cases b <;> simp only [bitCoupling]
  · exact le_min (by linarith) (by norm_num)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min hp0 (by norm_num)

/-- Summing `bitCoupling p a b` over the second bit recovers the `Ber(p)` marginal. -/
theorem sum_bitCoupling_right (p : ℝ) (a : Bool) :
    ∑ b : Bool, bitCoupling p a b = if a then p else 1 - p := by
  rw [Fintype.sum_bool]
  cases a <;> simp only [bitCoupling, Bool.false_eq_true, ite_false, ite_true]
  · rcases le_total p (1 / 2) with h | h
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rcases le_total p (1 / 2) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- Summing `bitCoupling p a b` over the first bit recovers the uniform `Ber(1/2)` marginal. -/
theorem sum_bitCoupling_left (p : ℝ) (b : Bool) :
    ∑ a : Bool, bitCoupling p a b = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases b <;> simp only [bitCoupling]
  · rcases le_total p (1 / 2) with h | h
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · rcases le_total p (1 / 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Disagreement probability under `bitCoupling p` equals `|2 p - 1| / 2`. -/
theorem bitCoupling_disagree (p : ℝ) :
    bitCoupling p true false + bitCoupling p false true = |2 * p - 1| / 2 := by
  simp only [bitCoupling]
  rcases le_total p (1 / 2) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

/-! ### Coordinate restriction, combination, and splicing helpers -/

/-- Restrict a bit string on `Fin m` to the coordinates in `I`. -/
@[expose] def restrict {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool) :
    {i : Fin m // i ∈ I} → Bool :=
  fun i => x i.val

/-- Restrict a bit string on `Fin m` to the coordinates outside `I`. -/
@[expose] def restrictCompl {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool) :
    {i : Fin m // i ∉ I} → Bool :=
  fun i => x i.val

/-- Combine a bit string on `I` and a bit string on `Iᶜ` into a full string on `Fin m`. -/
@[expose] def combine {m : ℕ} (I : Finset (Fin m)) (u : {i : Fin m // i ∈ I} → Bool)
    (y : {i : Fin m // i ∉ I} → Bool) : Fin m → Bool :=
  fun i => if h : i ∈ I then u ⟨i, h⟩ else y ⟨i, h⟩

/-- Splice two full bit strings `u` (on `I`) and `x` (outside `I`) into a single bit string. -/
@[expose] def splice {m : ℕ} (I : Finset (Fin m)) (u x : Fin m → Bool) : Fin m → Bool :=
  fun i => if i ∈ I then u i else x i

/-- Convert a Boolean coordinate mask `M : Fin m → Bool` into its selected coordinate set. -/
@[expose] def maskToFinset {m : ℕ} (M : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => M i = true

/-- Shift a coordinate subset of `Fin (m + 1)` to the tail coordinates `Fin m`. -/
@[expose] def tailFinset {m : ℕ} (I : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun j => j.succ ∈ I

/-- Coordinate evaluation of `restrict`. -/
@[scoped grind =]
theorem restrict_apply {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool) (i : {i : Fin m // i ∈ I}) :
    restrict I x i = x i.val := rfl

/-- Coordinate evaluation of `restrictCompl`. -/
@[scoped grind =]
theorem restrictCompl_apply {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool)
    (i : {i : Fin m // i ∉ I}) :
    restrictCompl I x i = x i.val := rfl

/-- Coordinate evaluation of `splice`. -/
@[scoped grind =]
theorem splice_apply {m : ℕ} (I : Finset (Fin m)) (u x : Fin m → Bool) (i : Fin m) :
    splice I u x i = if i ∈ I then u i else x i := rfl

/-- Restricting `combine I u y` to `I` recovers `u`. -/
@[simp, scoped grind =]
theorem restrict_combine {m : ℕ} (I : Finset (Fin m)) (u : {i : Fin m // i ∈ I} → Bool)
    (y : {i : Fin m // i ∉ I} → Bool) :
    restrict I (combine I u y) = u := by
  funext ⟨i, hi⟩
  exact dite_eq_left hi

/-- Restricting `combine I u y` to `Iᶜ` recovers `y`. -/
@[simp, scoped grind =]
theorem restrictCompl_combine {m : ℕ} (I : Finset (Fin m)) (u : {i : Fin m // i ∈ I} → Bool)
    (y : {i : Fin m // i ∉ I} → Bool) :
    restrictCompl I (combine I u y) = y := by
  funext ⟨i, hi⟩
  exact dite_eq_right hi

/-- Combining the `I`-restriction of `u` and the `Iᶜ`-restriction of `x` equals `splice I u x`. -/
@[simp, scoped grind =]
theorem combine_restrict_restrictCompl {m : ℕ} (I : Finset (Fin m)) (u x : Fin m → Bool) :
    combine I (restrict I u) (restrictCompl I x) = splice I u x := by
  funext i
  by_cases hi : i ∈ I
  · simp only [combine, restrict, splice, hi, dite_true, ite_true]
  · simp only [combine, restrictCompl, splice, hi, dite_false, ite_false]

/-- Splicing on the empty set returns the second string. -/
@[simp, scoped grind =]
theorem splice_empty {m : ℕ} (u x : Fin m → Bool) : splice ∅ u x = x := by
  funext i
  simp only [splice, notMem_empty, ite_false]

/-- Splicing on `univ` returns the first string. -/
@[simp, scoped grind =]
theorem splice_univ {m : ℕ} (u x : Fin m → Bool) : splice Finset.univ u x = u := by
  funext i
  simp only [splice, mem_univ, ite_true]

/-- Membership characterization for `maskToFinset`. -/
@[simp, scoped grind =]
theorem mem_maskToFinset {m : ℕ} (M : Fin m → Bool) (i : Fin m) :
    i ∈ maskToFinset M ↔ M i = true := by
  simp only [maskToFinset, mem_filter, mem_univ, true_and]

/-- Membership characterization for `tailFinset`. -/
@[simp, scoped grind =]
theorem mem_tailFinset {m : ℕ} (I : Finset (Fin (m + 1))) (j : Fin m) :
    j ∈ tailFinset I ↔ j.succ ∈ I := by
  simp only [tailFinset, mem_filter, mem_univ, true_and]

/-- `splice` decomposes cleanly under `Fin.cons`. -/
theorem splice_cons {m : ℕ} (I : Finset (Fin (m + 1))) (b a : Bool) (u' x' : Fin m → Bool) :
    splice I (Fin.cons b u') (Fin.cons a x') =
      Fin.cons (if (0 : Fin (m + 1)) ∈ I then b else a) (splice (tailFinset I) u' x') := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [splice, Fin.cons_zero]
  · intro j
    simp only [splice, Fin.cons_succ, mem_tailFinset]

/-- Sum over `Fin (m + 1) → Bool` by splitting into head bit and tail string. -/
private theorem sum_fin_cons {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, f x = ∑ a : Bool, ∑ x' : Fin m → Bool, f (Fin.cons a x') := by
  rw [← Fintype.sum_prod_type (f := fun p : Bool × (Fin m → Bool) => f (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)) _ _ fun _ => rfl).symm

/-- Equality of `Fin.cons` bit strings splits into equality of head and tail. -/
private theorem cons_eq_cons_iff {m : ℕ} (a b : Bool) (x y : Fin m → Bool) :
    (Fin.cons a x : Fin (m + 1) → Bool) = Fin.cons b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    refine ⟨?_, funext fun j => ?_⟩
    · simpa only [Fin.cons_zero] using congrFun h 0
    · simpa only [Fin.cons_succ] using congrFun h j.succ
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Equivalence splitting `Fin m → Bool` along `I` and `Iᶜ` via `combine`. -/
private def combineEquiv {m : ℕ} (I : Finset (Fin m)) :
    ({i : Fin m // i ∈ I} → Bool) × ({i : Fin m // i ∉ I} → Bool) ≃ (Fin m → Bool) where
  toFun p := combine I p.1 p.2
  invFun z := (restrict I z, restrictCompl I z)
  left_inv p := Prod.ext (restrict_combine I p.1 p.2) (restrictCompl_combine I p.1 p.2)
  right_inv z := by
    funext i
    by_cases hi : i ∈ I
    · simp only [combine, restrict, hi, dite_true]
    · simp only [combine, restrictCompl, hi, dite_false]

/-! ### Head marginal, conditional tail, and sequential maximal coupling -/

/-- Marginal probability `Pr_{X ∼ μ}[X_0 = a]` of the first coordinate. -/
@[expose] noncomputable def headMarginal {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) (a : Bool) : ℝ :=
  ∑ x' : Fin m → Bool, μ (Fin.cons a x')

/-- Conditional distribution of `Fin.tail X` given `X_0 = a`, falling back to the uniform law
`2⁻¹ ^ m` when `headMarginal μ a = 0` so every branch is unconditionally a probability law. -/
@[expose] noncomputable def condTail {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) (a : Bool) :
    (Fin m → Bool) → ℝ :=
  if headMarginal μ a = 0 then fun _ => (2 : ℝ)⁻¹ ^ m
  else fun x' => μ (Fin.cons a x') / headMarginal μ a

/-- **Marton's sequential maximal uniform coupling** on `Fin m → Bool`
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, Section 3, Lemma 3.1, pp. 5–6] [Marton1986].
Given `μ : (Fin m → Bool) → ℝ`, inductively couples `X_0` with a uniform bit `U_0` via
`bitCoupling (headMarginal μ true)` and recurses on the conditional tail distribution
`condTail μ (x 0)`. -/
@[expose] noncomputable def uniformCoupling :
    ∀ {m : ℕ}, ((Fin m → Bool) → ℝ) → (Fin m → Bool) × (Fin m → Bool) → ℝ
  | 0, _, _ => 1
  | _ + 1, μ, (x, u) =>
    bitCoupling (headMarginal μ true) (x 0) (u 0) *
      uniformCoupling (condTail μ (x 0)) (Fin.tail x, Fin.tail u)

/-- Base case of `uniformCoupling` at `m = 0`. -/
@[simp, scoped grind =]
theorem uniformCoupling_zero (μ : (Fin 0 → Bool) → ℝ)
    (p : (Fin 0 → Bool) × (Fin 0 → Bool)) :
    uniformCoupling μ p = 1 := rfl

/-- Recursive step of `uniformCoupling` at `m + 1`. -/
@[simp, scoped grind =]
theorem uniformCoupling_succ {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    (x u : Fin (m + 1) → Bool) :
    uniformCoupling μ (x, u) =
      bitCoupling (headMarginal μ true) (x 0) (u 0) *
        uniformCoupling (condTail μ (x 0)) (Fin.tail x, Fin.tail u) := rfl

/-- The head marginals sum to the total mass of `μ`. -/
theorem headMarginal_true_add_false {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) :
    headMarginal μ true + headMarginal μ false = ∑ x : Fin (m + 1) → Bool, μ x := by
  unfold headMarginal
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply]

/-- For a probability distribution `μ`, every head marginal is nonnegative. -/
theorem headMarginal_nonneg {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ₀ : ∀ x, 0 ≤ μ x)
    (a : Bool) : 0 ≤ headMarginal μ a :=
  Finset.sum_nonneg fun x' _ => hμ₀ (Fin.cons a x')

/-- For a probability distribution `μ`, `headMarginal μ false = 1 - headMarginal μ true`. -/
theorem headMarginal_false_eq_one_sub {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₁ : ∑ x, μ x = 1) :
    headMarginal μ false = 1 - headMarginal μ true := by
  linarith [headMarginal_true_add_false μ]

/-- For a probability distribution `μ`, every head marginal is at most `1`. -/
theorem headMarginal_le_one {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (a : Bool) :
    headMarginal μ a ≤ 1 := by
  have hsum := headMarginal_true_add_false μ
  have ht := headMarginal_nonneg hμ₀ true
  have hf := headMarginal_nonneg hμ₀ false
  cases a <;> linarith

/-- Every branch of `condTail μ a` is nonnegative. -/
theorem condTail_nonneg {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ₀ : ∀ x, 0 ≤ μ x)
    (a : Bool) (x' : Fin m → Bool) :
    0 ≤ condTail μ a x' := by
  unfold condTail
  split_ifs with h
  · positivity
  · exact div_nonneg (hμ₀ (Fin.cons a x')) (headMarginal_nonneg hμ₀ a)

/-- Every branch of `condTail μ a` sums to `1`. -/
theorem sum_condTail {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) (a : Bool) :
    ∑ x' : Fin m → Bool, condTail μ a x' = 1 := by
  unfold condTail
  split_ifs with h
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_inv_cancel₀ (by positivity)]
  · rw [← Finset.sum_div]
    exact div_self h

/-- If `headMarginal μ a = 0` and `μ ≥ 0`, then `μ (Fin.cons a x') = 0` for all `x'`. -/
theorem eq_zero_of_headMarginal_eq_zero {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) {a : Bool} (ha : headMarginal μ a = 0) (x' : Fin m → Bool) :
    μ (Fin.cons a x') = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hμ₀ (Fin.cons a y)).mp ha x' (Finset.mem_univ x')

/-- Summing `bitCoupling (headMarginal μ true) a b` over `b` recovers `headMarginal μ a`. -/
private theorem sum_bitCoupling_right_headMarginal {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₁ : ∑ x, μ x = 1) (a : Bool) :
    ∑ b : Bool, bitCoupling (headMarginal μ true) a b = headMarginal μ a := by
  rw [sum_bitCoupling_right]
  cases a
  · simp only [Bool.false_eq_true, ite_false, headMarginal_false_eq_one_sub hμ₁]
  · simp only [ite_true]

/-- Fundamental product identity `headMarginal μ a * condTail μ a x' = μ (Fin.cons a x')`. -/
theorem headMarginal_mul_condTail {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (a : Bool) (x' : Fin m → Bool) :
    headMarginal μ a * condTail μ a x' = μ (Fin.cons a x') := by
  unfold condTail
  split_ifs with h
  · rw [h, zero_mul, eq_zero_of_headMarginal_eq_zero hμ₀ h x']
  · exact mul_div_cancel₀ _ h

/-- Every probability mass of `uniformCoupling μ` is nonnegative. -/
theorem uniformCoupling_nonneg : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ p, 0 ≤ uniformCoupling μ p
  | 0, _, _, _, _ => zero_le_one
  | _ + 1, μ, hμ₀, hμ₁, (x, _) =>
    mul_nonneg
      (bitCoupling_nonneg (headMarginal_nonneg hμ₀ true) (headMarginal_le_one hμ₀ hμ₁ true) _ _)
      (uniformCoupling_nonneg (condTail_nonneg hμ₀ (x 0)) (sum_condTail μ (x 0)) _)

/-- Left marginal of `uniformCoupling μ` equals `μ`. -/
theorem sum_uniformCoupling_right : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ x, ∑ u, uniformCoupling μ (x, u) = μ x
  | 0, μ, _, hμ₁, x => by
    have huniq : ∑ y : Fin 0 → Bool, μ y = μ x := by
      rw [Fintype.sum_unique]
      exact congrArg μ (Subsingleton.elim _ x)
    rw [Fintype.sum_unique, uniformCoupling_zero, ← huniq, hμ₁]
  | m + 1, μ, hμ₀, hμ₁, x => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons,
      ← Finset.mul_sum]
    have ih := sum_uniformCoupling_right (condTail_nonneg hμ₀ (x 0)) (sum_condTail μ (x 0))
      (Fin.tail x)
    simp only [ih, ← Finset.sum_mul, sum_bitCoupling_right_headMarginal hμ₁]
    rw [headMarginal_mul_condTail hμ₀ (x 0) (Fin.tail x), Fin.cons_self_tail]

/-- Right marginal of `uniformCoupling μ` is the uniform distribution `2⁻¹ ^ m`. -/
theorem sum_uniformCoupling_left : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ u, ∑ x, uniformCoupling μ (x, u) = (2 : ℝ)⁻¹ ^ m
  | 0, _, _, _, _ => by
    rw [Fintype.sum_unique, uniformCoupling_zero, pow_zero]
  | m + 1, μ, hμ₀, _, u => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons,
      ← Finset.mul_sum]
    have ih (a : Bool) :=
      sum_uniformCoupling_left (condTail_nonneg hμ₀ a) (sum_condTail μ a) (Fin.tail u)
    simp only [ih, ← Finset.sum_mul, sum_bitCoupling_left, one_div, pow_succ']

/-- Total mass of `uniformCoupling μ` equals `1`. -/
theorem sum_uniformCoupling {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) :
    ∑ p : (Fin m → Bool) × (Fin m → Bool), uniformCoupling μ p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_uniformCoupling_right hμ₀ hμ₁, hμ₁]

/-! ### Min-entropy deficit, Shannon entropy, and elementary binary entropy bound -/

/-- Maximum point probability `‖μ‖_∞` of a distribution on `Fin m → Bool`. -/
@[expose] noncomputable def maxProb {m : ℕ} (μ : (Fin m → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty μ

/-- Min-entropy deficit `D_∞(μ) = log₂ (2 ^ m * ‖μ‖_∞)`
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, Section 1, p. 3]. -/
@[expose] noncomputable def minEntropyDeficit {m : ℕ} (μ : (Fin m → Bool) → ℝ) : ℝ :=
  Real.logb 2 ((2 : ℝ) ^ m * maxProb μ)

/-- Base-2 Shannon entropy `H(μ) = ∑ x, (-μ x log₂ (μ x))` on any finite type. -/
@[expose] noncomputable def shannonEntropy {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (μ x) / Real.log 2

/-- Base-2 binary entropy `H_2(p) = (-p log₂ p - (1 - p) log₂ (1 - p))`. -/
@[expose] noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Every point mass is bounded above by `maxProb μ`. -/
theorem le_maxProb {m : ℕ} (μ : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    μ x ≤ maxProb μ :=
  Finset.le_sup' μ (Finset.mem_univ x)

/-- Any probability distribution on `Fin m → Bool` satisfies `2⁻¹ ^ m ≤ maxProb μ`. -/
theorem inv_two_pow_le_maxProb {m : ℕ} {μ : (Fin m → Bool) → ℝ} (hμ₁ : ∑ x, μ x = 1) :
    (2 : ℝ)⁻¹ ^ m ≤ maxProb μ := by
  have hle : (1 : ℝ) ≤ (2 : ℝ) ^ m * maxProb μ := by
    calc (1 : ℝ) = ∑ x : Fin m → Bool, μ x := hμ₁.symm
      _ ≤ ∑ _ : Fin m → Bool, maxProb μ := Finset.sum_le_sum fun x _ => le_maxProb μ x
      _ = (2 : ℝ) ^ m * maxProb μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [inv_pow]
  exact (inv_le_iff_one_le_mul₀' h2).mpr hle

/-- `maxProb μ` is strictly positive for any probability distribution. -/
theorem maxProb_pos {m : ℕ} {μ : (Fin m → Bool) → ℝ} (hμ₁ : ∑ x, μ x = 1) :
    0 < maxProb μ :=
  lt_of_lt_of_le (by positivity) (inv_two_pow_le_maxProb hμ₁)

/-- `minEntropyDeficit μ` is nonnegative for any probability distribution. -/
theorem minEntropyDeficit_nonneg {m : ℕ} {μ : (Fin m → Bool) → ℝ} (hμ₁ : ∑ x, μ x = 1) :
    0 ≤ minEntropyDeficit μ := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m * maxProb μ := by
    have h := inv_two_pow_le_maxProb hμ₁
    rw [inv_pow] at h
    exact (inv_le_iff_one_le_mul₀' (by positivity)).mp h
  exact Real.logb_nonneg (by norm_num) h1

/-- Conditioning on `X_0 = a` with positive probability satisfies
`maxProb (condTail μ a) ≤ maxProb μ / headMarginal μ a`. -/
theorem maxProb_condTail_le {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    {a : Bool} (ha : 0 < headMarginal μ a) :
    maxProb (condTail μ a) ≤ maxProb μ / headMarginal μ a := by
  refine Finset.sup'_le _ _ fun x' _ => ?_
  simp only [condTail, ha.ne', ite_false]
  exact div_le_div_of_nonneg_right (le_maxProb μ (Fin.cons a x')) ha.le

/-- `binaryEntropy 0 = 0`. -/
@[simp, scoped grind =]
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp only [binaryEntropy, Real.binEntropy_zero, zero_div]

/-- `binaryEntropy 1 = 0`. -/
@[simp, scoped grind =]
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp only [binaryEntropy, Real.binEntropy_one, zero_div]

/-- `binaryEntropy 2⁻¹ = 1`. -/
@[simp, scoped grind =]
theorem binaryEntropy_two_inv : binaryEntropy (2 : ℝ)⁻¹ = 1 := by
  rw [binaryEntropy, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

/-- `binaryEntropy (1 / 2) = 1`. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  rw [one_div, binaryEntropy_two_inv]

/-- Symmetry of binary entropy: `binaryEntropy (1 - p) = binaryEntropy p`. -/
theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp only [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel,
    add_comm]

/-- Helper inequality: `2 t ≤ log (1 + t) - log (1 - t)` for `0 ≤ t < 1`. -/
private theorem two_mul_le_log_one_add_sub_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - Real.log (1 - s) - 2 * s
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt g (2 * s ^ 2 / (1 - s ^ 2)) s := fun s hs => by
    have h1 : (1 + s : ℝ) ≠ 0 := by linarith [hs.1]
    have h2 : (1 - s : ℝ) ≠ 0 := by linarith [hs.2]
    have h12 : (1 - s ^ 2 : ℝ) ≠ 0 := by nlinarith [hs.1, hs.2, ht1]
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa only [one_div] using ((hasDerivAt_id' s).const_add 1).log h1
    have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
      simpa only [neg_div, one_div] using ((hasDerivAt_id' s).const_sub 1).log h2
    have hd3 : HasDerivAt (fun x => 2 * x) 2 s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul 2
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    field_simp [h1, h2, h12]
    ring
  have hmono : g 0 ≤ g t :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        have hden : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2, ht1]
        exact div_nonneg (by positivity) hden.le)
      ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [g, add_zero, sub_zero, Real.log_one, mul_zero] at hmono
  linarith

/-- Helper inequality on `[0, 1)`:
`t ^ 2 / 2 ≤ (1 + t) / 2 * log (1 + t) + (1 - t) / 2 * log (1 - t)`. -/
private theorem sq_div_two_le_symm_kl {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / 2 ≤ (1 + t) / 2 * Real.log (1 + t) + (1 - t) / 2 * Real.log (1 - t) := by
  let f : ℝ → ℝ := fun s =>
    (1 + s) / 2 * Real.log (1 + s) + (1 - s) / 2 * Real.log (1 - s) - s ^ 2 / 2
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt f ((Real.log (1 + s) - Real.log (1 - s) - 2 * s) / 2) s := fun s hs => by
    have h1 : (1 + s : ℝ) ≠ 0 := by linarith [hs.1]
    have h2 : (1 - s : ℝ) ≠ 0 := by linarith [hs.2]
    have ha : HasDerivAt (fun x => (1 + x) / 2) (1 / 2) s :=
      ((hasDerivAt_id' s).const_add 1).div_const 2
    have hb : HasDerivAt (fun x => (1 - x) / 2) (-1 / 2) s :=
      ((hasDerivAt_id' s).const_sub 1).div_const 2
    have hla : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa only [one_div] using ((hasDerivAt_id' s).const_add 1).log h1
    have hlb : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
      simpa only [neg_div, one_div] using ((hasDerivAt_id' s).const_sub 1).log h2
    have hsq : HasDerivAt (fun x => x ^ 2 / 2) s s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)
    refine (((ha.mul hla).add (hb.mul hlb)).sub hsq).congr_deriv ?_
    field_simp [h1, h2]
    ring
  have hmono : f 0 ≤ f t :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        have h := two_mul_le_log_one_add_sub_log_one_sub hs'.1 (lt_of_le_of_lt hs'.2 ht1)
        linarith)
      ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [f, add_zero, sub_zero, Real.log_one, mul_zero, zero_pow two_ne_zero, zero_div] at hmono
  linarith

/-- **Sharp quadratic Pinsker bound on binary entropy (in nats)**:
`Real.binEntropy p ≤ Real.log 2 - (2 * p - 1) ^ 2 / 2` for all `p ∈ [0, 1]`. -/
theorem binEntropy_le_log_two_sub_sq_div_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ Real.log 2 - (2 * p - 1) ^ 2 / 2 := by
  suffices hhalf : ∀ q : ℝ, 1 / 2 ≤ q → q ≤ 1 →
      Real.binEntropy q ≤ Real.log 2 - (2 * q - 1) ^ 2 / 2 by
    rcases le_total (1 / 2) p with h | h
    · exact hhalf p h hp1
    · have hsym : Real.binEntropy p = Real.binEntropy (1 - p) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]
      rw [hsym, show (2 * p - 1) ^ 2 = (2 * (1 - p) - 1) ^ 2 by ring]
      exact hhalf (1 - p) (by linarith) (by linarith)
  intro q hq0 hq1
  rcases eq_or_lt_of_le hq1 with rfl | hqlt
  · rw [Real.binEntropy_one]
    linarith [Real.log_two_gt_d9]
  · set t := 2 * q - 1
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t < 1 := by linarith
    have hq_eq : q = (1 + t) / 2 := by simp only [t]; ring
    have h1q_eq : 1 - q = (1 - t) / 2 := by simp only [t]; ring
    have hkl := sq_div_two_le_symm_kl ht0 ht1
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      h1q_eq, hq_eq, Real.log_div (by linarith) two_ne_zero,
      Real.log_div (by linarith) two_ne_zero]
    linarith

/-- **Elementary binary entropy bound** [DahiyaGoosHarmsHatamiHatamiLovettYuan2026, p. 5]:
for `p ∈ [0, 1]`, `binaryEntropy p ≤ 1 - (2 * p - 1) ^ 2 / 4`. -/
theorem binaryEntropy_le_one_sub_sq_div_four {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 - (2 * p - 1) ^ 2 / 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
  have hnat := binEntropy_le_log_two_sub_sq_div_two hp0 hp1
  rw [binaryEntropy, div_le_iff₀ hlog2_pos]
  nlinarith [sq_nonneg (2 * p - 1)]

/-- **Chain rule for Shannon entropy** on `Fin (m + 1) → Bool`. -/
theorem shannonEntropy_cons {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) :
    shannonEntropy μ =
      binaryEntropy (headMarginal μ true) +
        ∑ a : Bool, headMarginal μ a * shannonEntropy (condTail μ a) := by
  have hbranch (a : Bool) :
      ∑ x' : Fin m → Bool, Real.negMulLog (μ (Fin.cons a x')) =
        Real.negMulLog (headMarginal μ a) +
          headMarginal μ a * ∑ x' : Fin m → Bool, Real.negMulLog (condTail μ a x') := by
    by_cases ha : headMarginal μ a = 0
    · have hz (x' : Fin m → Bool) : μ (Fin.cons a x') = 0 :=
        eq_zero_of_headMarginal_eq_zero hμ₀ ha x'
      simp only [hz, ha, Real.negMulLog_zero, Finset.sum_const_zero, zero_mul, add_zero]
    · calc ∑ x' : Fin m → Bool, Real.negMulLog (μ (Fin.cons a x'))
          = ∑ x' : Fin m → Bool,
              Real.negMulLog (headMarginal μ a * condTail μ a x') :=
            Finset.sum_congr rfl fun x' _ => by rw [headMarginal_mul_condTail hμ₀ a x']
        _ = ∑ x' : Fin m → Bool,
              (condTail μ a x' * Real.negMulLog (headMarginal μ a) +
                headMarginal μ a * Real.negMulLog (condTail μ a x')) :=
            Finset.sum_congr rfl fun x' _ => Real.negMulLog_mul _ _
        _ = (∑ x' : Fin m → Bool, condTail μ a x') * Real.negMulLog (headMarginal μ a) +
              headMarginal μ a * ∑ x' : Fin m → Bool, Real.negMulLog (condTail μ a x') := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Real.negMulLog (headMarginal μ a) +
              headMarginal μ a * ∑ x' : Fin m → Bool, Real.negMulLog (condTail μ a x') := by
            rw [sum_condTail, one_mul]
  unfold shannonEntropy binaryEntropy
  rw [← Finset.sum_div, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, hbranch, Finset.sum_add_distrib, add_div,
    Fintype.sum_bool, headMarginal_false_eq_one_sub hμ₁,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← Finset.sum_div]
  ring

/-- **Shannon entropy is at least min-entropy**:
`m - minEntropyDeficit μ ≤ shannonEntropy μ`
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, p. 5]. -/
theorem sub_minEntropyDeficit_le_shannonEntropy {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) :
    (m : ℝ) - minEntropyDeficit μ ≤ shannonEntropy μ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMpos : 0 < maxProb μ := maxProb_pos hμ₁
  have hdef : (m : ℝ) - minEntropyDeficit μ = -(Real.log (maxProb μ) / Real.log 2) := by
    unfold minEntropyDeficit
    rw [Real.logb, Real.log_mul (by positivity) hMpos.ne', Real.log_pow, add_div,
      mul_div_cancel_right₀ _ hlog2.ne']
    ring
  rw [hdef, ← one_mul (-(Real.log (maxProb μ) / Real.log 2)), ← hμ₁, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_lt_of_le (hμ₀ x) with hx0 | hxpos
  · rw [← hx0, zero_mul, Real.negMulLog_zero, zero_div]
  · have hlog_le : Real.log (μ x) ≤ Real.log (maxProb μ) :=
      Real.log_le_log hxpos (le_maxProb μ x)
    rw [Real.negMulLog, neg_mul, neg_div, mul_neg, neg_le_neg_iff, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hxpos.le) hlog2.le

/-! ### Lemma 3.1 (a): expected Hamming distance bound -/

/-- Expected Hamming distance `E_{(X, U)}[dist(X, U)]` under `uniformCoupling μ`. -/
@[expose] noncomputable def expectedHammingDist {m : ℕ} (μ : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ p : (Fin m → Bool) × (Fin m → Bool),
    uniformCoupling μ p * (hammingDist p.1 p.2 : ℝ)

/-- Conditional quadratic bias sum `∑_{i=1}^m E[a_i(X_{<i})²]`
where `a_i = 2 Pr[X_i = true | X_{<i}] - 1`. -/
@[expose] noncomputable def biasSumSq : ∀ {m : ℕ}, ((Fin m → Bool) → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, μ =>
    (2 * headMarginal μ true - 1) ^ 2 +
      ∑ a : Bool, headMarginal μ a * biasSumSq (condTail μ a)

/-- `expectedHammingDist` vanishes at `m = 0`. -/
@[simp, scoped grind =]
theorem expectedHammingDist_zero (μ : (Fin 0 → Bool) → ℝ) :
    expectedHammingDist μ = 0 := by
  rw [expectedHammingDist, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique,
    hammingDist_self, Nat.cast_zero, mul_zero]

/-- `biasSumSq` vanishes at `m = 0`. -/
@[simp, scoped grind =]
theorem biasSumSq_zero (μ : (Fin 0 → Bool) → ℝ) :
    biasSumSq μ = 0 := rfl

/-- `biasSumSq` is nonnegative for any probability distribution. -/
theorem biasSumSq_nonneg : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → 0 ≤ biasSumSq μ
  | 0, _, _, _ => le_rfl
  | _ + 1, μ, hμ₀, _ =>
    add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun a _ =>
        mul_nonneg (headMarginal_nonneg hμ₀ a)
          (biasSumSq_nonneg (condTail_nonneg hμ₀ a) (sum_condTail μ a)))

/-- `expectedHammingDist` is nonnegative for any probability distribution. -/
theorem expectedHammingDist_nonneg {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) :
    0 ≤ expectedHammingDist μ :=
  Finset.sum_nonneg fun p _ =>
    mul_nonneg (uniformCoupling_nonneg hμ₀ hμ₁ p) (Nat.cast_nonneg _)

/-- Splitting Hamming distance under `Fin.cons`. -/
private theorem hammingDist_cons {m : ℕ} (a b : Bool) (x' u' : Fin m → Bool) :
    (hammingDist (Fin.cons a x' : Fin (m + 1) → Bool) (Fin.cons b u') : ℝ) =
      (if a ≠ b then (1 : ℝ) else 0) + (hammingDist x' u' : ℝ) := by
  have hnat : hammingDist (Fin.cons a x' : Fin (m + 1) → Bool) (Fin.cons b u') =
      (if a ≠ b then 1 else 0) + hammingDist x' u' := by
    simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [hnat, Nat.cast_add]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]

/-- Recursive decomposition of `expectedHammingDist` on `Fin (m + 1) → Bool`. -/
theorem expectedHammingDist_succ {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) :
    expectedHammingDist μ =
      |2 * headMarginal μ true - 1| / 2 +
        ∑ a : Bool, headMarginal μ a * expectedHammingDist (condTail μ a) := by
  unfold expectedHammingDist
  rw [Fintype.sum_prod_type, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type]
  have hinner (a : Bool) :
      ∑ x' : Fin m → Bool, ∑ u : Fin (m + 1) → Bool,
        uniformCoupling μ (Fin.cons a x', u) * (hammingDist (Fin.cons a x') u : ℝ) =
      (∑ b : Bool, bitCoupling (headMarginal μ true) a b * (if a ≠ b then (1 : ℝ) else 0)) +
        headMarginal μ a * expectedHammingDist (condTail μ a) := by
    have hrewrite (x' : Fin m → Bool) :
        ∑ u : Fin (m + 1) → Bool,
          uniformCoupling μ (Fin.cons a x', u) * (hammingDist (Fin.cons a x') u : ℝ) =
        ∑ b : Bool, ∑ u' : Fin m → Bool,
          bitCoupling (headMarginal μ true) a b *
            uniformCoupling (condTail μ a) (x', u') *
            ((if a ≠ b then (1 : ℝ) else 0) + (hammingDist x' u' : ℝ)) := by
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u' _ => ?_
      simp only [Fin.consEquiv_apply, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons,
        hammingDist_cons]
    simp_rw [hrewrite, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have htot := sum_uniformCoupling (condTail_nonneg hμ₀ a) (sum_condTail μ a)
      rw [Fintype.sum_prod_type] at htot
      calc ∑ x' : Fin m → Bool, ∑ u' : Fin m → Bool,
              bitCoupling (headMarginal μ true) a b *
                uniformCoupling (condTail μ a) (x', u') * (if a ≠ b then (1 : ℝ) else 0)
          = bitCoupling (headMarginal μ true) a b * (if a ≠ b then (1 : ℝ) else 0) *
              ∑ x' : Fin m → Bool, ∑ u' : Fin m → Bool,
                uniformCoupling (condTail μ a) (x', u') := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun u' _ => by ring
        _ = bitCoupling (headMarginal μ true) a b * (if a ≠ b then (1 : ℝ) else 0) := by
            rw [htot, mul_one]
    · rw [expectedHammingDist, Fintype.sum_prod_type,
        ← sum_bitCoupling_right_headMarginal hμ₁ a, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.mul_sum, mul_assoc]
  simp only [Fin.consEquiv_apply, hinner, Finset.sum_add_distrib]
  congr 1
  simp only [Fintype.sum_bool, ne_eq, not_true_eq_false, ite_false, mul_zero,
    Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, ite_true, mul_one,
    zero_add, add_zero]
  exact bitCoupling_disagree (headMarginal μ true)

/-- Entropy upper bound via conditional biases:
`shannonEntropy μ ≤ m - biasSumSq μ / 4`
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, Eq. (4), p. 5]. -/
theorem shannonEntropy_le_sub_biasSumSq : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
    shannonEntropy μ ≤ (m : ℝ) - biasSumSq μ / 4
  | 0, μ, _, hμ₁ => by
    have huniq : ∀ x : Fin 0 → Bool, μ x = 1 := fun x =>
      (Finset.sum_eq_single x (fun y _ hne => (hne (Subsingleton.elim y x)).elim)
        (fun h => (h (Finset.mem_univ x)).elim)).symm.trans hμ₁
    simp only [shannonEntropy, huniq, Real.negMulLog_one, zero_div, Finset.sum_const_zero,
      Nat.cast_zero, biasSumSq_zero, sub_zero, le_rfl]
  | m + 1, μ, hμ₀, hμ₁ => by
    rw [shannonEntropy_cons hμ₀ hμ₁, biasSumSq, Nat.cast_succ]
    have hbit := binaryEntropy_le_one_sub_sq_div_four
      (headMarginal_nonneg hμ₀ true) (headMarginal_le_one hμ₀ hμ₁ true)
    have htail : ∑ a : Bool, headMarginal μ a * shannonEntropy (condTail μ a) ≤
        ∑ a : Bool, headMarginal μ a * ((m : ℝ) - biasSumSq (condTail μ a) / 4) :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left
          (shannonEntropy_le_sub_biasSumSq (condTail_nonneg hμ₀ a) (sum_condTail μ a))
          (headMarginal_nonneg hμ₀ a)
    have hsum_hm : ∑ a : Bool, headMarginal μ a = 1 := by
      rw [Fintype.sum_bool, headMarginal_true_add_false, hμ₁]
    have hlin : ∑ a : Bool, headMarginal μ a * ((m : ℝ) - biasSumSq (condTail μ a) / 4) =
        (m : ℝ) - (∑ a : Bool, headMarginal μ a * biasSumSq (condTail μ a)) / 4 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_hm, one_mul,
        ← mul_div_assoc, ← Finset.sum_div]
    linarith

/-- Equation (4) of [DahiyaGoosHarmsHatamiHatamiLovettYuan2026, p. 5]:
`biasSumSq μ / 4 ≤ minEntropyDeficit μ`. -/
theorem biasSumSq_div_four_le_minEntropyDeficit {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) :
    biasSumSq μ / 4 ≤ minEntropyDeficit μ := by
  linarith [shannonEntropy_le_sub_biasSumSq hμ₀ hμ₁,
    sub_minEntropyDeficit_le_shannonEntropy hμ₀ hμ₁]

/-- Elementary two-term Cauchy–Schwarz step used in the inductive proof of Lemma 3.1 (a). -/
private theorem add_sq_le_succ_mul_add {u v A B : ℝ} {m : ℕ}
    (hA : u ^ 2 ≤ A) (hB0 : 0 ≤ B) (hB : v ^ 2 ≤ (m : ℝ) * B) :
    (u + v) ^ 2 ≤ ((m : ℝ) + 1) * (A + B) := by
  have hA0 : 0 ≤ A := (sq_nonneg u).trans hA
  have hprod : (2 * u * v) ^ 2 ≤ ((m : ℝ) * A + B) ^ 2 := by
    have h1 : u ^ 2 * v ^ 2 ≤ A * ((m : ℝ) * B) :=
      mul_le_mul hA hB (sq_nonneg v) hA0
    nlinarith [sq_nonneg ((m : ℝ) * A - B)]
  have hcross : 2 * u * v ≤ (m : ℝ) * A + B := by
    have hnonneg : 0 ≤ (m : ℝ) * A + B := by positivity
    nlinarith [sq_nonneg (2 * u * v - ((m : ℝ) * A + B))]
  nlinarith

/-- Inductive Cauchy–Schwarz bound: `(expectedHammingDist μ) ^ 2 ≤ m * (biasSumSq μ / 4)`. -/
theorem sq_expectedHammingDist_le_mul_biasSumSq : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
    expectedHammingDist μ ^ 2 ≤ (m : ℝ) * (biasSumSq μ / 4)
  | 0, μ, _, _ => by
    simp only [expectedHammingDist_zero, zero_pow two_ne_zero, Nat.cast_zero, zero_mul, le_rfl]
  | m + 1, μ, hμ₀, hμ₁ => by
    rw [expectedHammingDist_succ hμ₀ hμ₁, biasSumSq, Nat.cast_succ, add_div]
    set p := headMarginal μ true
    set u := |2 * p - 1| / 2
    set v := ∑ a : Bool, headMarginal μ a * expectedHammingDist (condTail μ a)
    set B := (∑ a : Bool, headMarginal μ a * biasSumSq (condTail μ a)) / 4
    have hB0 : 0 ≤ B :=
      div_nonneg
        (Finset.sum_nonneg fun a _ =>
          mul_nonneg (headMarginal_nonneg hμ₀ a)
            (biasSumSq_nonneg (condTail_nonneg hμ₀ a) (sum_condTail μ a)))
        (by norm_num)
    have hu_sq : u ^ 2 ≤ (2 * p - 1) ^ 2 / 4 := by
      simp only [u, div_pow, sq_abs]
      norm_num
    -- Two-point Jensen for `t ↦ t ^ 2` with weights `p` and `1 - p`
    have hjensen : v ^ 2 ≤
        ∑ a : Bool, headMarginal μ a * expectedHammingDist (condTail μ a) ^ 2 := by
      have hp0 : 0 ≤ p := headMarginal_nonneg hμ₀ true
      have hp1 : p ≤ 1 := headMarginal_le_one hμ₀ hμ₁ true
      simp only [v, Fintype.sum_bool, headMarginal_false_eq_one_sub hμ₁]
      nlinarith [mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1))
        (sq_nonneg (expectedHammingDist (condTail μ true) -
          expectedHammingDist (condTail μ false)))]
    have hv_sq : v ^ 2 ≤ (m : ℝ) * B := by
      calc v ^ 2
          ≤ ∑ a : Bool, headMarginal μ a * expectedHammingDist (condTail μ a) ^ 2 := hjensen
        _ ≤ ∑ a : Bool, headMarginal μ a * ((m : ℝ) * (biasSumSq (condTail μ a) / 4)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left
                (sq_expectedHammingDist_le_mul_biasSumSq
                  (condTail_nonneg hμ₀ a) (sum_condTail μ a))
                (headMarginal_nonneg hμ₀ a)
        _ = (m : ℝ) * B := by
            simp only [B, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
            refine congrArg (· / 4) (Finset.sum_congr rfl fun a _ => by ring)
    exact add_sq_le_succ_mul_add hu_sq hB0 hv_sq

/-- **Lemma 3.1 (a)** [DahiyaGoosHarmsHatamiHatamiLovettYuan2026, pp. 5–6]:
if `μ` is a probability distribution on `Fin m → Bool` with `minEntropyDeficit μ ≤ D`, then
the expected Hamming distance under `uniformCoupling μ` satisfies
`expectedHammingDist μ ≤ Real.sqrt (m * D)`. -/
theorem expectedHammingDist_le_sqrt {m : ℕ} {μ : (Fin m → Bool) → ℝ} {D : ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (hD : minEntropyDeficit μ ≤ D) :
    expectedHammingDist μ ≤ Real.sqrt ((m : ℝ) * D) := by
  have hsq : expectedHammingDist μ ^ 2 ≤ (m : ℝ) * D :=
    (sq_expectedHammingDist_le_mul_biasSumSq hμ₀ hμ₁).trans
      (mul_le_mul_of_nonneg_left
        ((biasSumSq_div_four_le_minEntropyDeficit hμ₀ hμ₁).trans hD)
        (Nat.cast_nonneg m))
  exact Real.le_sqrt_of_sq_le hsq

/-! ### Equation (5) collision probability induction and Lemma 3.1 (b) -/

/-- Distribution of the spliced string `Z = splice I U X` (bijectively encoding `(U_I, X_{Iᶜ})`)
under `uniformCoupling μ`. -/
@[expose] noncomputable def hybridLaw {m : ℕ} (μ : (Fin m → Bool) → ℝ)
    (I : Finset (Fin m)) (z : Fin m → Bool) : ℝ :=
  ∑ p : (Fin m → Bool) × (Fin m → Bool),
    if splice I p.2 p.1 = z then uniformCoupling μ p else 0

/-- Collision probability `∑ z, ν z ^ 2` of a distribution `ν` on `Fin m → Bool`. -/
@[expose] noncomputable def collisionProb {m : ℕ} (ν : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ z : Fin m → Bool, ν z ^ 2

/-- Every entry of `hybridLaw μ I` is nonnegative. -/
theorem hybridLaw_nonneg {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (I : Finset (Fin m)) (z : Fin m → Bool) :
    0 ≤ hybridLaw μ I z := by
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact uniformCoupling_nonneg hμ₀ hμ₁ p
  · exact le_rfl

/-- Base case of `hybridLaw` at `m = 0`. -/
@[simp, scoped grind =]
theorem hybridLaw_zero (μ : (Fin 0 → Bool) → ℝ) (I : Finset (Fin 0)) (z : Fin 0 → Bool) :
    hybridLaw μ I z = 1 := by
  rw [hybridLaw, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique,
    Subsingleton.elim (splice I _ _) z, ite_eq_left rfl, uniformCoupling_zero]

/-- Unified recursive expansion of `hybridLaw` at `Fin.cons c z'`. -/
private theorem hybridLaw_cons {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    (I : Finset (Fin (m + 1))) (c : Bool) (z' : Fin m → Bool) :
    hybridLaw μ I (Fin.cons c z') =
      ∑ a : Bool, ∑ b : Bool,
        if (if (0 : Fin (m + 1)) ∈ I then b else a) = c then
          bitCoupling (headMarginal μ true) a b * hybridLaw (condTail μ a) (tailFinset I) z'
        else 0 := by
  unfold hybridLaw
  rw [Fintype.sum_prod_type, sum_fin_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [sum_fin_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hterm (x' u' : Fin m → Bool) :
      (if splice I (Fin.cons b u') (Fin.cons a x') = Fin.cons c z' then
        uniformCoupling μ (Fin.cons a x', Fin.cons b u') else 0) =
      if (if (0 : Fin (m + 1)) ∈ I then b else a) = c then
        bitCoupling (headMarginal μ true) a b *
          (if splice (tailFinset I) u' x' = z' then
            uniformCoupling (condTail μ a) (x', u') else 0)
      else 0 := by
    simp only [splice_cons, cons_eq_cons_iff, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons]
    by_cases h1 : (if (0 : Fin (m + 1)) ∈ I then b else a) = c <;>
      by_cases h2 : splice (tailFinset I) u' x' = z' <;> simp [h1, h2]
  simp_rw [hterm]
  by_cases hc : (if (0 : Fin (m + 1)) ∈ I then b else a) = c
  · simp only [hc, ite_true, ← Finset.mul_sum, Fintype.sum_prod_type]
  · simp only [hc, ite_false, Finset.sum_const_zero]

/-- Recursive formula for `hybridLaw` when `0 ∉ I`: `Z_0 = X_0`. -/
private theorem hybridLaw_cons_notMem {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₁ : ∑ x, μ x = 1) {I : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∉ I)
    (c : Bool) (z' : Fin m → Bool) :
    hybridLaw μ I (Fin.cons c z') =
      headMarginal μ c * hybridLaw (condTail μ c) (tailFinset I) z' := by
  rw [hybridLaw_cons]
  have hinner (a : Bool) :
      (∑ b : Bool, if (if (0 : Fin (m + 1)) ∈ I then b else a) = c then
        bitCoupling (headMarginal μ true) a b * hybridLaw (condTail μ a) (tailFinset I) z'
      else 0) =
      if a = c then
        headMarginal μ a * hybridLaw (condTail μ a) (tailFinset I) z'
      else 0 := by
    simp only [ite_eq_right h0]
    by_cases hac : a = c
    · simp only [hac, ite_true, ← Finset.sum_mul, sum_bitCoupling_right_headMarginal hμ₁]
    · simp only [hac, ite_false, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]

/-- Recursive formula for `hybridLaw` when `0 ∈ I`: `Z_0 = U_0`. -/
private theorem hybridLaw_cons_mem {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    {I : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ I)
    (c : Bool) (z' : Fin m → Bool) :
    hybridLaw μ I (Fin.cons c z') =
      ∑ a : Bool, bitCoupling (headMarginal μ true) a c *
        hybridLaw (condTail μ a) (tailFinset I) z' := by
  rw [hybridLaw_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_eq_left h0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two-point convexity of `t ↦ t ^ 2` scaled to weights summing to `1 / 2`. -/
private theorem sq_sum_bool_le_half_sum_sq {w : Bool → ℝ} {v : Bool → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a : Bool, w a = 1 / 2) :
    (∑ a : Bool, w a * v a) ^ 2 ≤ (1 / 2 : ℝ) * ∑ a : Bool, w a * v a ^ 2 := by
  simp only [Fintype.sum_bool] at hwsum ⊢
  nlinarith [mul_nonneg (mul_nonneg (hw0 true) (hw0 false)) (sq_nonneg (v true - v false))]

/-- **Collision Probability Induction (Equation (5))**
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, p. 6]:
for every coordinate set `I : Finset (Fin m)`, the induced hybrid law `Z = (U_I, X_{Iᶜ})` under
`uniformCoupling μ` satisfies `collisionProb (hybridLaw μ I) ≤ maxProb μ`. -/
theorem collisionProb_hybridLaw_le : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ (I : Finset (Fin m)),
    collisionProb (hybridLaw μ I) ≤ maxProb μ
  | 0, μ, _, hμ₁, I => by
    have huniq : ∀ x : Fin 0 → Bool, μ x = 1 := fun x =>
      (Finset.sum_eq_single x (fun y _ hne => (hne (Subsingleton.elim y x)).elim)
        (fun h => (h (Finset.mem_univ x)).elim)).symm.trans hμ₁
    have hmax : maxProb μ = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun x _ => (huniq x).le)
        ((huniq Fin.elim0).symm.le.trans (le_maxProb μ Fin.elim0))
    simp only [collisionProb, Fintype.sum_unique, hybridLaw_zero, one_pow, hmax, le_rfl]
  | m + 1, μ, hμ₀, hμ₁, I => by
    unfold collisionProb
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    have hih (a : Bool) :
        headMarginal μ a * collisionProb (hybridLaw (condTail μ a) (tailFinset I)) ≤ maxProb μ := by
      rcases eq_or_lt_of_le (headMarginal_nonneg hμ₀ a) with ha0 | hapos
      · rw [← ha0, zero_mul]
        exact (maxProb_pos hμ₁).le
      · calc headMarginal μ a * collisionProb (hybridLaw (condTail μ a) (tailFinset I))
            ≤ headMarginal μ a * maxProb (condTail μ a) :=
              mul_le_mul_of_nonneg_left
                (collisionProb_hybridLaw_le (condTail_nonneg hμ₀ a) (sum_condTail μ a)
                  (tailFinset I))
                hapos.le
          _ ≤ headMarginal μ a * (maxProb μ / headMarginal μ a) :=
              mul_le_mul_of_nonneg_left (maxProb_condTail_le hapos) hapos.le
          _ = maxProb μ := mul_div_cancel₀ _ hapos.ne'
    by_cases h0 : (0 : Fin (m + 1)) ∈ I
    · have hpt (c : Bool) (z' : Fin m → Bool) :
          hybridLaw μ I (Fin.cons c z') ^ 2 ≤
            (1 / 2 : ℝ) * ∑ a : Bool, bitCoupling (headMarginal μ true) a c *
              hybridLaw (condTail μ a) (tailFinset I) z' ^ 2 := by
        rw [hybridLaw_cons_mem μ h0 c z']
        exact sq_sum_bool_le_half_sum_sq
          (fun a => bitCoupling_nonneg (headMarginal_nonneg hμ₀ true)
            (headMarginal_le_one hμ₀ hμ₁ true) a c)
          (sum_bitCoupling_left (headMarginal μ true) c)
      calc ∑ c : Bool, ∑ z' : Fin m → Bool, hybridLaw μ I (Fin.cons c z') ^ 2
          ≤ ∑ c : Bool, ∑ z' : Fin m → Bool,
              (1 / 2 : ℝ) * ∑ a : Bool, bitCoupling (headMarginal μ true) a c *
                hybridLaw (condTail μ a) (tailFinset I) z' ^ 2 :=
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun z' _ => hpt c z'
        _ = (1 / 2 : ℝ) * ∑ a : Bool, headMarginal μ a *
              collisionProb (hybridLaw (condTail μ a) (tailFinset I)) := by
            simp only [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            have hswap : ∀ z' : Fin m → Bool,
                ∑ c : Bool, ∑ a : Bool, bitCoupling (headMarginal μ true) a c *
                  hybridLaw (condTail μ a) (tailFinset I) z' ^ 2 =
                ∑ a : Bool, headMarginal μ a *
                  hybridLaw (condTail μ a) (tailFinset I) z' ^ 2 := fun z' => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_mul, sum_bitCoupling_right_headMarginal hμ₁ a]
            simp_rw [hswap]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, collisionProb]
        _ ≤ (1 / 2 : ℝ) * ∑ _a : Bool, maxProb μ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hih a) (by norm_num)
        _ = maxProb μ := by
            rw [Fintype.sum_bool]
            ring
    · calc ∑ c : Bool, ∑ z' : Fin m → Bool, hybridLaw μ I (Fin.cons c z') ^ 2
          = ∑ c : Bool, headMarginal μ c *
              (headMarginal μ c * collisionProb (hybridLaw (condTail μ c) (tailFinset I))) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [hybridLaw_cons_notMem hμ₁ h0, mul_pow, ← Finset.mul_sum, collisionProb]
            ring
        _ ≤ ∑ c : Bool, headMarginal μ c * maxProb μ :=
            Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (hih c) (headMarginal_nonneg hμ₀ c)
        _ = maxProb μ := by
            rw [← Finset.sum_mul, Fintype.sum_bool, headMarginal_true_add_false, hμ₁, one_mul]

/-- Conditional probability `Pr[X_{Iᶜ} = y | U_I = u]` under `uniformCoupling μ`. Since `U_I` is
uniform with point mass `2⁻¹ ^ |I|`, this equals `2 ^ |I| * hybridLaw μ I (combine I u y)`. -/
@[expose] noncomputable def condProb {m : ℕ} (μ : (Fin m → Bool) → ℝ)
    (I : Finset (Fin m)) (u : {i : Fin m // i ∈ I} → Bool)
    (y : {i : Fin m // i ∉ I} → Bool) : ℝ :=
  (2 : ℝ) ^ I.card * hybridLaw μ I (combine I u y)

/-- `condProb` is nonnegative. -/
theorem condProb_nonneg {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) (y : {i : Fin m // i ∉ I} → Bool) :
    0 ≤ condProb μ I u y :=
  mul_nonneg (by positivity) (hybridLaw_nonneg hμ₀ hμ₁ I _)

/-- The marginal probability `Pr[U_I = u]` under `uniformCoupling μ` equals `2⁻¹ ^ I.card`. -/
theorem sum_uniformCoupling_restrict_eq {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) :
    (∑ p : (Fin m → Bool) × (Fin m → Bool),
      if restrict I p.2 = u then uniformCoupling μ p else 0) = (2 : ℝ)⁻¹ ^ I.card := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner (v : Fin m → Bool) :
      ∑ x : Fin m → Bool, (if restrict I v = u then uniformCoupling μ (x, v) else 0) =
        if restrict I v = u then (2 : ℝ)⁻¹ ^ m else 0 := by
    split_ifs
    · exact sum_uniformCoupling_left hμ₀ hμ₁ v
    · exact Finset.sum_const_zero
  simp_rw [hinner]
  have hsplit :
      (∑ v : Fin m → Bool, if restrict I v = u then (2 : ℝ)⁻¹ ^ m else 0) =
      ∑ w : {i : Fin m // i ∈ I} → Bool, ∑ _y : {i : Fin m // i ∉ I} → Bool,
        if w = u then (2 : ℝ)⁻¹ ^ m else 0 := by
    rw [← Fintype.sum_prod_type
      (f := fun p : ({i : Fin m // i ∈ I} → Bool) × ({i : Fin m // i ∉ I} → Bool) =>
        if p.1 = u then (2 : ℝ)⁻¹ ^ m else 0)]
    exact (Fintype.sum_equiv (combineEquiv I) _ _ fun p => by
      simp only [combineEquiv, Equiv.coe_fn_mk, restrict_combine]).symm
  rw [hsplit, Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)]
  have hcard : Fintype.card ({i : Fin m // i ∉ I} → Bool) = 2 ^ (m - I.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype,
      Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hle : I.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
  rw [inv_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity),
    eq_inv_mul_iff_mul_eq₀ (by positivity), ← pow_add, Nat.add_sub_of_le hle]

/-- `condProb μ I u y` equals the exact conditional probability ratio
`Pr[U_I = u ∧ X_{Iᶜ} = y] / Pr[U_I = u]`. -/
theorem condProb_eq_div {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) (y : {i : Fin m // i ∉ I} → Bool) :
    condProb μ I u y =
      (∑ p : (Fin m → Bool) × (Fin m → Bool),
        if restrict I p.2 = u ∧ restrictCompl I p.1 = y then uniformCoupling μ p else 0) /
      (∑ p : (Fin m → Bool) × (Fin m → Bool),
        if restrict I p.2 = u then uniformCoupling μ p else 0) := by
  rw [sum_uniformCoupling_restrict_eq hμ₀ hμ₁ I u, inv_pow, div_inv_eq_mul, mul_comm, condProb,
    hybridLaw]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have heq : splice I p.2 p.1 = combine I u y ↔
      restrict I p.2 = u ∧ restrictCompl I p.1 = y := by
    rw [← combine_restrict_restrictCompl I p.2 p.1]
    exact ((combineEquiv I).injective.eq_iff (a := (restrict I p.2, restrictCompl I p.1))
      (b := (u, y))).trans Prod.ext_iff
  exact if_congr heq rfl rfl

/-- For every fixed `u`, `condProb μ I u` is a probability distribution on `{i // i ∉ I} → Bool`. -/
theorem sum_condProb_eq_one {m : ℕ} {μ : (Fin m → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) :
    ∑ y : {i : Fin m // i ∉ I} → Bool, condProb μ I u y = 1 := by
  simp_rw [condProb_eq_div hμ₀ hμ₁ I u]
  rw [← Finset.sum_div, sum_uniformCoupling_restrict_eq hμ₀ hμ₁ I u]
  have hnum :
      ∑ y : {i : Fin m // i ∉ I} → Bool, ∑ p : (Fin m → Bool) × (Fin m → Bool),
        (if restrict I p.2 = u ∧ restrictCompl I p.1 = y then uniformCoupling μ p else 0) =
      (2 : ℝ)⁻¹ ^ I.card := by
    rw [Finset.sum_comm, ← sum_uniformCoupling_restrict_eq hμ₀ hμ₁ I u]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hu : restrict I p.2 = u
    · simp only [hu, true_and, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
    · simp only [hu, false_and, ite_false, Finset.sum_const_zero]
  rw [hnum, div_self (by positivity)]

/-- Expectation identity from p. 6 of [DahiyaGoosHarmsHatamiHatamiLovettYuan2026]:
`E[2 ^ (m - |I|) * condProb μ I U_I X_{Iᶜ}] = 2 ^ m * collisionProb (hybridLaw μ I)`. -/
theorem expect_two_pow_mul_condProb_eq {m : ℕ} (μ : (Fin m → Bool) → ℝ) (I : Finset (Fin m)) :
    (∑ p : (Fin m → Bool) × (Fin m → Bool),
      uniformCoupling μ p *
        ((2 : ℝ) ^ (m - I.card) * condProb μ I (restrict I p.2) (restrictCompl I p.1))) =
      (2 : ℝ) ^ m * collisionProb (hybridLaw μ I) := by
  have hle : I.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
  have hterm (p : (Fin m → Bool) × (Fin m → Bool)) :
      uniformCoupling μ p *
        ((2 : ℝ) ^ (m - I.card) * condProb μ I (restrict I p.2) (restrictCompl I p.1)) =
      (2 : ℝ) ^ m * (uniformCoupling μ p * hybridLaw μ I (splice I p.2 p.1)) := by
    rw [condProb, combine_restrict_restrictCompl, ← mul_assoc ((2 : ℝ) ^ (m - I.card)),
      ← pow_add, Nat.sub_add_cancel hle]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [collisionProb]
  calc ∑ p : (Fin m → Bool) × (Fin m → Bool),
          uniformCoupling μ p * hybridLaw μ I (splice I p.2 p.1)
      = ∑ p : (Fin m → Bool) × (Fin m → Bool), ∑ z : Fin m → Bool,
          (if splice I p.2 p.1 = z then uniformCoupling μ p else 0) * hybridLaw μ I z := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ z : Fin m → Bool, hybridLaw μ I z ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul, ← hybridLaw, sq]

/-- **Lemma 3.1 (b) (Equation (3))**
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, pp. 5–6]:
if `minEntropyDeficit μ ≤ D`, then for every coordinate subset `I : Finset (Fin m)` and `s : ℝ`
(in particular `s > 0`),
`Pr_{(X, U)}[condProb μ I (restrict I U) (restrictCompl I X) > 2 ^ (-(m - |I|) + D + s)]`
is at most `2 ^ (-s)`. -/
theorem prob_condProb_gt_le {m : ℕ} {μ : (Fin m → Bool) → ℝ} {D s : ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (hD : minEntropyDeficit μ ≤ D)
    (I : Finset (Fin m)) :
    (∑ p : (Fin m → Bool) × (Fin m → Bool),
      if condProb μ I (restrict I p.2) (restrictCompl I p.1) >
          (2 : ℝ) ^ (-((m - I.card : ℕ) : ℝ) + D + s)
      then uniformCoupling μ p else 0) ≤ (2 : ℝ) ^ (-s) := by
  set P : ℝ :=
    ∑ p : (Fin m → Bool) × (Fin m → Bool),
      if condProb μ I (restrict I p.2) (restrictCompl I p.1) >
          (2 : ℝ) ^ (-((m - I.card : ℕ) : ℝ) + D + s)
      then uniformCoupling μ p else 0
  set E : ℝ :=
    ∑ p : (Fin m → Bool) × (Fin m → Bool),
      uniformCoupling μ p *
        ((2 : ℝ) ^ (m - I.card) * condProb μ I (restrict I p.2) (restrictCompl I p.1))
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2m_max : (2 : ℝ) ^ m * maxProb μ ≤ (2 : ℝ) ^ D := by
    have hpos : 0 < (2 : ℝ) ^ m * maxProb μ := mul_pos (by positivity) (maxProb_pos hμ₁)
    rw [← Real.rpow_logb h2pos (by norm_num) hpos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hD
  have hexp : E ≤ (2 : ℝ) ^ D := by
    rw [show E = (2 : ℝ) ^ m * collisionProb (hybridLaw μ I) from
      expect_two_pow_mul_condProb_eq μ I]
    exact (mul_le_mul_of_nonneg_left (collisionProb_hybridLaw_le hμ₀ hμ₁ I) (by positivity)).trans
      h2m_max
  have hmarkov : (2 : ℝ) ^ (D + s) * P ≤ E := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hcp : 0 ≤ uniformCoupling μ p := uniformCoupling_nonneg hμ₀ hμ₁ p
    split_ifs with hgt
    · have hpow : (2 : ℝ) ^ (m - I.card) * (2 : ℝ) ^ (-((m - I.card : ℕ) : ℝ) + D + s) =
          (2 : ℝ) ^ (D + s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add h2pos]
        congr 1
        ring
      have hscale : (2 : ℝ) ^ (D + s) ≤
          (2 : ℝ) ^ (m - I.card) * condProb μ I (restrict I p.2) (restrictCompl I p.1) := by
        linarith [mul_le_mul_of_nonneg_left hgt.le
          (show (0 : ℝ) ≤ (2 : ℝ) ^ (m - I.card) by positivity)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hscale hcp
    · rw [mul_zero]
      exact mul_nonneg hcp (mul_nonneg (by positivity) (condProb_nonneg hμ₀ hμ₁ I _ _))
  have hle : (2 : ℝ) ^ s * P ≤ 1 := by
    have h1 : (2 : ℝ) ^ D * ((2 : ℝ) ^ s * P) ≤ (2 : ℝ) ^ D * 1 := by
      rw [← mul_assoc, ← Real.rpow_add h2pos, mul_one]
      exact hmarkov.trans hexp
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos h2pos D)
  rw [Real.rpow_neg h2pos.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h2pos s)]
  simpa only [mul_comm] using hle

/-! ### Random subset expected Hamming distance (Lemma 4.1, p. 7) -/

/-- Restricted Hamming distance on `maskToFinset M` expressed as a coordinate sum. -/
private theorem hammingDist_restrict_maskToFinset {m : ℕ} (M x u : Fin m → Bool) :
    (hammingDist (restrict (maskToFinset M) x) (restrict (maskToFinset M) u) : ℝ) =
      ∑ i : Fin m, (if x i ≠ u i then (1 : ℝ) else 0) * (if M i then (1 : ℝ) else 0) := by
  have hnat : hammingDist (restrict (maskToFinset M) x) (restrict (maskToFinset M) u) =
      #{i : Fin m | x i ≠ u i ∧ M i = true} := by
    unfold hammingDist
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ?_)
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2, (mem_maskToFinset M i.val).mp i.property⟩
    · rw [Finset.mem_filter] at hi
      exact ⟨⟨i, (mem_maskToFinset M i).mpr hi.2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩, rfl⟩
  rw [hnat, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hxu : x i ≠ u i <;> cases M i <;> simp [hxu]

/-- For fixed strings `x, u : Fin m → Bool` and a random coordinate subset `I ∼ Ber(ρ)^m`,
`E_I[dist(x_I, u_I)] = ρ * dist(x, u)`. -/
theorem bernoulliAverage_hammingDist_restrict {m : ℕ} (ρ : ℝ) (x u : Fin m → Bool) :
    Cslib.BitString.bernoulliAverage ρ
        (fun M : Fin m → Bool =>
          (hammingDist (restrict (maskToFinset M) x) (restrict (maskToFinset M) u) : ℝ)) =
      ρ * (hammingDist x u : ℝ) := by
  simp_rw [hammingDist_restrict_maskToFinset, Cslib.BitString.bernoulliAverage_sum,
    Cslib.BitString.bernoulliAverage_const_mul, Cslib.BitString.bernoulliAverage_coordinate]
  rw [← Finset.sum_mul, mul_comm, hammingDist, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]

/-- **Random subset expected Hamming distance identity**
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, Section 4, Lemma 4.1, p. 7]:
`E_{I ∼ Ber(ρ)^m} E_{(X, U)}[dist(X_I, U_I)] = ρ * expectedHammingDist μ`. -/
theorem bernoulliAverage_expectedHammingDist_restrict {m : ℕ} (ρ : ℝ)
    (μ : (Fin m → Bool) → ℝ) :
    Cslib.BitString.bernoulliAverage ρ
        (fun M : Fin m → Bool =>
          ∑ p : (Fin m → Bool) × (Fin m → Bool),
            uniformCoupling μ p *
              (hammingDist (restrict (maskToFinset M) p.1)
                (restrict (maskToFinset M) p.2) : ℝ)) =
      ρ * expectedHammingDist μ := by
  rw [Cslib.BitString.bernoulliAverage_sum]
  simp_rw [Cslib.BitString.bernoulliAverage_const_mul, bernoulliAverage_hammingDist_restrict]
  rw [expectedHammingDist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- **Random subset expected Hamming distance bound**
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, Section 4, Lemma 4.1, p. 7]:
for `0 ≤ ρ` and `minEntropyDeficit μ ≤ D`,
`E_{I ∼ Ber(ρ)^m} E_{(X, U)}[dist(X_I, U_I)] ≤ ρ * √(m * D)`. -/
theorem bernoulliAverage_expectedHammingDist_restrict_le {m : ℕ} {ρ D : ℝ}
    {μ : (Fin m → Bool) → ℝ} (hρ : 0 ≤ ρ) (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1)
    (hD : minEntropyDeficit μ ≤ D) :
    Cslib.BitString.bernoulliAverage ρ
        (fun M : Fin m → Bool =>
          ∑ p : (Fin m → Bool) × (Fin m → Bool),
            uniformCoupling μ p *
              (hammingDist (restrict (maskToFinset M) p.1)
                (restrict (maskToFinset M) p.2) : ℝ)) ≤
      ρ * Real.sqrt ((m : ℝ) * D) := by
  rw [bernoulliAverage_expectedHammingDist_restrict]
  exact mul_le_mul_of_nonneg_left (expectedHammingDist_le_sqrt hμ₀ hμ₁ hD) hρ

end Cslib.Probability.UniformCoupling
