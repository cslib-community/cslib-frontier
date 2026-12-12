/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import Mathlib.Algebra.Order.Chebyshev

/-!
# First-moment bounds from the binomial basis

A function of a rectangle multiplicity can be written in the binomial basis
`m ↦ ∑ j, c j * m.choose j`.  The degree-`j` term is a sum over intersections of
`j` rectangles.  Applying the quadratic rectangle bound before summing needs only the
first moment of the resulting nonnegative subset mass, rather than the second moment of
the approximating polynomial.

## Main results

* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_binomialBasis` bounds correlation
  using the approximation error and a coefficient-weighted first moment.
* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_cutBinomialBasis`
  applies the result to feasible crossing-state counts of a Boolean constraint network.
* `Cslib.Circuits.Frontier.Network.abs_correlation_le_of_cutBinomialBasisMoments`
  normalizes the approximation error and first-moment mass into a correlation bound.
* `Cslib.Circuits.Frontier.Network.abs_correlation_le_of_binomialFactorialMoments`
  specializes to inclusion--exclusion using only low-order factorial moments.
* `Cslib.Circuits.Frontier.Network.abs_correlation_le_of_binomialAverageTail`
  derives those moments from the average ambiguity tail alone.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_hiddenCutBinomialBasis`
  is the direct multi-output hidden-witness circuit specialization.

The technique is useful when the polynomial value has a heavy tail: its ordinary Frobenius
bound grows like the square of a degree-`d` polynomial, whereas the new mass contains only
`m.choose j` for `j ≤ d`.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem weighted_binomial_signedCount
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (A : (ι → Bool) → Finset κ)
    (hR : ∀ t : Finset κ, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | t ⊆ A x} = rectangle X U V)
    (c : ℕ → ℝ) (d : ℕ) :
    let D := subsetsUpTo κ d
    let B : ℝ := D.card
    let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1),
      (c j) ^ 2 * ((A x).card.choose j : ℝ)
    let N : ℝ := Fintype.card (ι → Bool)
    |∑ t ∈ D, c t.card * signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}| ≤
      √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro D B M N
  have hK : (0 : ℝ) < 2 ^ (Q + Qᵀ).cutRank X := by positivity
  have hn : N = 2 ^ Fintype.card ι := by simp [N, Fintype.card_bool]
  have hmass :
      (∑ t ∈ D, (c t.card) ^ 2 * ({x | t ⊆ A x}.ncard : ℝ)) = M := by
    have hcard (t : Finset κ) :
        ({x | t ⊆ A x}.ncard : ℝ) = ∑ x, if t ⊆ A x then 1 else 0 := by
      rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa [D, mul_ite] using sum_subsets_card d (fun j => (c j) ^ 2) (A x)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, le_div_iff₀ hK]
  have habs :
      |∑ t ∈ D, c t.card *
        signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}| ≤
        ∑ t ∈ D, |c t.card *
          signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}| :=
    Finset.abs_sum_le_sum_abs _ _
  calc
    (∑ t ∈ D, c t.card *
        signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}) ^ 2 *
          2 ^ (Q + Qᵀ).cutRank X
        = |∑ t ∈ D, c t.card *
        signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}| ^ 2 *
          2 ^ (Q + Qᵀ).cutRank X := by rw [sq_abs]
    _ ≤ (∑ t ∈ D, |c t.card *
            signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}|) ^ 2 *
              2 ^ (Q + Qᵀ).cutRank X := by
          gcongr
    _ ≤ (D.card : ℝ) * (∑ t ∈ D,
        |c t.card * signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}| ^ 2 *
          2 ^ (Q + Qᵀ).cutRank X) := by
          rw [← Finset.sum_mul]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (sq_sum_le_card_mul_sum_sq (s := D) (f := fun t =>
              |c t.card * signedCount {x | BitString.quadForm Q x} {x | t ⊆ A x}|))
            hK.le
    _ ≤ (D.card : ℝ) * (∑ t ∈ D, (c t.card) ^ 2 *
            (({x | t ⊆ A x}.ncard : ℝ) * N)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_)
            (Nat.cast_nonneg _)
          obtain ⟨U, V, he⟩ := hR t
          rw [abs_mul, mul_pow]
          simp only [sq_abs]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [he, hn]
          exact_mod_cast sq_signedCount_quadForm_rectangle_mul_le Q X U V
    _ = B * M * N := by
          rw [show (D.card : ℝ) = B from rfl]
          have hs :
              (∑ t ∈ D, (c t.card) ^ 2 * (({x | t ⊆ A x}.ncard : ℝ) * N)) =
                (∑ t ∈ D, (c t.card) ^ 2 * ({x | t ⊆ A x}.ncard : ℝ)) * N := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
          rw [hs, hmass]
          ring

/-- **Binomial-basis first-moment bound.** Approximate the target sign by
`∑ j ≤ d, c j * m.choose j`, where `m` counts the rectangles containing an input.
The approximation contributes its `L¹` error.  The remaining term depends on the first
moment of the nonnegative mass `∑ j ≤ d, c j ^ 2 * m.choose j`.

Unlike a Frobenius estimate for the polynomial value itself, this mass has degree only `d`
in `m`, not `2d`. -/
theorem abs_correlation_quadForm_le_of_binomialBasis
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (T : Set (ι → Bool))
    [DecidablePred (· ∈ T)]
    (A : (ι → Bool) → Finset κ)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V)
    (c : ℕ → ℝ) (d : ℕ) :
    let F : (ι → Bool) → ℝ := fun x =>
      ∑ j ∈ Finset.range (d + 1), c j * ((A x).card.choose j : ℝ)
    let E : ℝ := ∑ x, |(if x ∈ T then (1 : ℝ) else -1) - F x|
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1),
      (c j) ^ 2 * ((A x).card.choose j : ℝ)
    let N : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      E + √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro F E B M N
  let S := {x | BitString.quadForm Q x}
  let D := subsetsUpTo κ d
  have hD : (D.card : ℝ) = B := by
    simpa [D, B] using sum_subsets_card d (fun _ => 1) (Finset.univ : Finset κ)
  have hF (x : ι → Bool) :
      F x = ∑ t ∈ D, if t ⊆ A x then c t.card else 0 := by
    symm
    simpa [F, D] using sum_subsets_card d c (A x)
  have hmain :
      (∑ t ∈ D, c t.card * signedCount S {x | t ⊆ A x}) =
        ∑ x, (if BitString.quadForm Q x then (1 : ℝ) else -1) * F x := by
    simp_rw [signedCount_eq_sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ⊆ A x <;> simp [S, ht]
  have happrox :
      |correlation S T * N -
        ∑ t ∈ D, c t.card * signedCount S {x | t ⊆ A x}| ≤ E := by
    rw [hmain, show N = Fintype.card (ι → Bool) by rfl,
      correlation_mul_card_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    let s : ℝ := if x ∈ S then 1 else -1
    have he : (if x ∈ S ↔ x ∈ T then (1 : ℝ) else -1) =
        (if x ∈ T then (1 : ℝ) else -1) * s := by
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [s, hs, ht]
    have hs : (if BitString.quadForm Q x then (1 : ℝ) else -1) = s := by simp [s, S]
    rw [he, hs, mul_comm s (F x), ← sub_mul, abs_mul,
      show |s| = 1 by simp [s, apply_ite abs], mul_one]
  have hrect := subset_rectangles_of_singletons X A hr
  have hbound := weighted_binomial_signedCount Q X A hrect c d
  dsimp only at hbound
  rw [hD] at hbound
  calc
    |correlation S T| * N = |correlation S T * N| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N)]
    _ ≤ |correlation S T * N -
          ∑ t ∈ D, c t.card * signedCount S {x | t ⊆ A x}| +
        |∑ t ∈ D, c t.card * signedCount S {x | t ⊆ A x}| := by
      simpa only [sub_add_cancel] using
        abs_add_le (correlation S T * N -
          ∑ t ∈ D, c t.card * signedCount S {x | t ⊆ A x})
          (∑ t ∈ D, c t.card * signedCount S {x | t ⊆ A x})
    _ ≤ _ := add_le_add happrox hbound

private theorem binomialSignWeight_sq_choose_sum (m d : ℕ) :
    (∑ j ∈ Finset.range (d + 1),
      (binomialSignWeight j) ^ 2 * (m.choose j : ℝ)) =
      1 + 4 * ∑ j ∈ Finset.range d, (m.choose (j + 1) : ℝ) := by
  rw [Finset.sum_range_succ']
  norm_num [binomialSignWeight]
  have h :
      (∑ j ∈ Finset.range d,
        (2 * (-1 : ℝ) ^ (j + 1)) ^ 2 * (m.choose (j + 1) : ℝ)) =
        4 * ∑ j ∈ Finset.range d, (m.choose (j + 1) : ℝ) := by
    calc
      _ = ∑ j ∈ Finset.range d, 4 * (m.choose (j + 1) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
        have hs : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := by
          rw [← pow_mul]
          norm_num
        rw [hs]
        norm_num
      _ = _ := by rw [Finset.mul_sum]
  rw [h]
  ring

namespace Network

variable {V E : Type*} [Finite E]

/-- Apply the binomial-basis first-moment criterion to feasible crossing-state counts.
This is an actual Boolean constraint-network endpoint; the cut width determines the number
of available rectangle indices, while callers choose coefficients suited to their
multiplicity distribution. -/
theorem abs_correlation_quadForm_le_of_cutBinomialBasis
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    (c : ℕ → ℝ) (d : ℕ) :
    let a := fun x => (N.feasibleCutStates L x).ncard
    let F : (ι → Bool) → ℝ := fun x =>
      ∑ j ∈ Finset.range (d + 1), c j * (a x).choose j
    let E₁ : ℝ := ∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - F x|
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (2 ^ (N.edgeCut L).ncard).choose j
    let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1), (c j) ^ 2 * (a x).choose j
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      E₁ + √(B * M * C / 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  classical
  intro a F E₁ B M C
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, he, hrect⟩ := N.exists_feasibleCutStateData L
  have H := abs_correlation_quadForm_le_of_binomialBasis
    Q (N.readIn L) N.accepted A hrect c d
  have hsign (x : ι → Bool) :
      (if (N.feasibleCutStates L x).ncard ≠ 0 then (1 : ℝ) else -1) =
        if (N.feasibleCutStates L x).ncard = 0 then -1 else 1 := by
    by_cases hx : (N.feasibleCutStates L x).ncard = 0 <;> simp [hx]
  simp_rw [he, ha, hsign] at H
  simpa only [a, F, E₁, B, M, C, Fintype.card_fun, Fintype.card_bool,
    Set.fintypeCard_eq_ncard, Nat.cast_pow, Nat.cast_ofNat] using H

/-- Normalize the approximation error and coefficient-weighted first-moment mass in the
binomial-basis bound. This is the reusable cut criterion for choosing coefficients adapted to a
particular multiplicity distribution. -/
theorem abs_correlation_le_of_cutBinomialBasisMoments
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    (coeff : ℕ → ℝ) (d : ℕ) {ε p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (he : (∑ x, |(if (N.feasibleCutStates L x).ncard = 0 then (-1 : ℝ) else 1) -
      ∑ j ∈ Finset.range (d + 1), coeff j *
        (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)|) ≤
          ε * 2 ^ Fintype.card ι)
    (hm : (∑ x, ∑ j ∈ Finset.range (d + 1), (coeff j) ^ 2 *
      (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)) ≤
        p ^ 2 * 2 ^ Fintype.card ι)
    (hgap : (∑ j ∈ Finset.range (d + 1),
      ((2 ^ (N.edgeCut L).ncard).choose j : ℕ) : ℝ) ≤
        r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤ ε + p * r := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let C : ℝ := 2 ^ Fintype.card ι
  let K : ℝ := 2 ^ (Q + Qᵀ).cutRank (N.readIn L)
  let B : ℝ := ∑ j ∈ Finset.range (d + 1), ((2 ^ (N.edgeCut L).ncard).choose j : ℕ)
  let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1), (coeff j) ^ 2 *
    (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)
  let A : ℝ := ∑ x, |(if (N.feasibleCutStates L x).ncard = 0 then (-1 : ℝ) else 1) -
    ∑ j ∈ Finset.range (d + 1), coeff j *
      (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)|
  have H := N.abs_correlation_quadForm_le_of_cutBinomialBasis L Q coeff d
  dsimp only at H
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at H
  change |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
    A + √(B * M * C / K) at H
  have hC : 0 < C := by positivity
  have hK : 0 < K := by positivity
  have hmain : √(B * M * C / K) ≤ p * r * C := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hK).mpr ?_⟩
    calc
      B * M * C ≤ (r ^ 2 * K) * (p ^ 2 * C) * C := by gcongr
      _ = (p * r * C) ^ 2 * K := by ring
  apply le_of_mul_le_mul_right _ hC
  change |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤ (ε + p * r) * C
  calc
    _ ≤ A + √(B * M * C / K) := H
    _ ≤ ε * C + p * r * C := add_le_add he hmain
    _ = _ := by ring

/-- **First-moment factorial criterion.** The truncated inclusion--exclusion sign incurs the
usual degree-`d` binomial tail. Its rectangle term requires only the sum of the first `d`
positive factorial moments, rather than a second moment of the sign polynomial. -/
theorem abs_correlation_le_of_binomialFactorialMoments
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hd : 0 < d) {δ μ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (hm : (∑ x, ∑ j ∈ Finset.range d,
      (((N.feasibleCutStates L x).ncard.choose (j + 1) : ℕ) : ℝ)) ≤
        μ * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤
      2 * δ + √(1 + 4 * μ) * r := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  refine N.abs_correlation_le_of_cutBinomialBasisMoments
    L Q binomialSignWeight d (Real.sqrt_nonneg _) hr ?_ ?_ ?_
  · simp_rw [binomialSignWeight_error _ d hd]
    rw [← Finset.mul_sum]
    calc
      2 * ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) ≤
          2 * (δ * 2 ^ Fintype.card ι) := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 2 * δ * 2 ^ Fintype.card ι := by ring
  · simp_rw [binomialSignWeight_sq_choose_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.sq_sqrt]
    · linarith
    · have hS0 : 0 ≤ ∑ x, ∑ j ∈ Finset.range d,
          (((N.feasibleCutStates L x).ncard.choose (j + 1) : ℕ) : ℝ) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hn : 0 < (2 : ℝ) ^ Fintype.card ι := by positivity
      have hμ : 0 ≤ μ := by
        by_contra h
        have hneg : μ * 2 ^ Fintype.card ι < 0 :=
          mul_neg_of_neg_of_pos (lt_of_not_ge h) hn
        linarith
      positivity
  · have hb : (∑ j ∈ Finset.range (d + 1),
        ((2 ^ (N.edgeCut L).ncard).choose j : ℕ) : ℝ) ≤
        2 ^ (((N.edgeCut L).ncard + 1) * d) := by
      exact_mod_cast sum_choose_two_pow_le (N.edgeCut L).ncard d
    exact hb.trans hgap

/-- **Average-tail criterion.** The average degree-`d` ambiguity tail controls all of the first
`d` factorial moments, so the factorial-moment correlation theorem needs no separate moment
hypothesis. The sharp binomial-mass envelope gives the same coefficient `2 ^ d - 1` for the
baseline and tail-dependent terms. -/
theorem abs_correlation_le_of_binomialAverageTail
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤
      2 * δ + √(1 + 4 * (((2 ^ d - 1 : ℕ) : ℝ) +
        ((2 ^ d - 1 : ℕ) : ℝ) * δ)) * r := by
  classical
  refine N.abs_correlation_le_of_binomialFactorialMoments L Q hd hr ht ?_ hgap
  let A : ℝ := ((2 ^ d - 1 : ℕ) : ℝ)
  let B : ℝ := ((2 ^ d - 1 : ℕ) : ℝ)
  have hpoint (m : ℕ) :
      (∑ j ∈ Finset.range d, (m.choose (j + 1) : ℝ)) ≤
        A + B * ((m - 1).choose d : ℝ) := by
    have h := sum_choose_le_pow_add_tail m d
    rw [Finset.sum_range_succ', Nat.choose_zero_right] at h
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hnat : ∑ j ∈ Finset.range d, m.choose (j + 1) ≤
        (2 ^ d - 1) + (2 ^ d - 1) * (m - 1).choose d := by omega
    dsimp only [A, B]
    exact_mod_cast hnat
  calc
    (∑ x, ∑ j ∈ Finset.range d,
        (((N.feasibleCutStates L x).ncard.choose (j + 1) : ℕ) : ℝ)) ≤
        ∑ x, (A + B * (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) :=
      Finset.sum_le_sum fun x _ => hpoint (N.feasibleCutStates L x).ncard
    _ = A * 2 ^ Fintype.card ι + B *
        ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.mul_sum, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ A * 2 ^ Fintype.card ι + B * (δ * 2 ^ Fintype.card ι) := by
      gcongr
    _ = (A + B * δ) * 2 ^ Fintype.card ι := by ring

end Network

/-- **Circuit-level binomial-basis first-moment bound.** Hide the witness inputs and apply
the coefficient-weighted rectangle estimate directly to the feasible cut-state count.
The hidden length and output arity are unrestricted. -/
theorem abs_correlation_quadForm_le_of_hiddenCutBinomialBasis
    {σ : Signature} {n k m : ℕ} (circuit : Circuit σ (n + k) m)
    (I : Interpretation σ Bool) (Acc : Fin m → Set Bool)
    (L : Set (Compiler.Vertex circuit)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (coeff : ℕ → ℝ) (d : ℕ) :
    let N := Compiler.hiddenNetwork circuit I Acc
    let a := fun x => (N.feasibleCutStates L x).ncard
    let F : (Fin n → Bool) → ℝ := fun x =>
      ∑ j ∈ Finset.range (d + 1), coeff j * (a x).choose j
    let E₁ : ℝ := ∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - F x|
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (2 ^ (N.edgeCut L).ncard).choose j
    let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1), (coeff j) ^ 2 * (a x).choose j
    let C : ℝ := 2 ^ n
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, ∀ o, circuit.eval I (Fin.append x y) o ∈ Acc o}| * C ≤
      E₁ + √(B * M * C / 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  dsimp only
  rw [← Compiler.accepted_hiddenNetwork circuit I Acc]
  have H := (Compiler.hiddenNetwork circuit I Acc).abs_correlation_quadForm_le_of_cutBinomialBasis
    L Q coeff d
  classical
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat] using H

end Cslib.Circuits.Frontier
