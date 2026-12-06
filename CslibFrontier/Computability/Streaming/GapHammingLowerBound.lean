/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Computability.Streaming.GraphStream
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Woodruff's `Ω(ε⁻²)` streaming lower bounds for `F₀` and `F_k` via Gap-Hamming Distance

This module proves the unconditional `Ω(ε⁻²)` space lower bounds of Woodruff [Woodruff2004] for
one-pass randomized streaming algorithms that `(1 ± ε)`-approximate the number of distinct
elements `F₀` or any frequency moment `F_k` (`k ≠ 1`, including `F₂`), via the elementary one-way
Gap-Hamming Distance (`GHD_N`) reduction of Jayram, Kumar and Sivakumar
[JayramKumarSivakumar2008].

## Proof architecture

1. **Elementary one-way `INDEX` compression bound**
   (`Cslib.Streaming.oneWay_index_lower_bound_exp`): for any `0 ≤ η ≤ 1 / 2`, any deterministic
   encoder/decoder pair `(enc : BitString ℓ → BitString b, dec : BitString b → BitString ℓ)` whose
   average coordinate error over `(x, i) ∈ {0, 1}^ℓ × Fin ℓ` is at most `1 / 2 - 2 * η` satisfies
   `2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b` (via
   `Cslib.BitString.card_filter_le_card_filter_sub_half_le`), directly covering bounded-error
   `δ = 1 / 3` without repetition amplification.
2. **Jayram–Kumar–Sivakumar one-way `GHD_N` lower bound**
   (`Cslib.Streaming.oneWay_gapHamming_lower_bound`,
   `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third`, [JayramKumarSivakumar2008]): for odd
   `ℓ = 2 * r + 1`, Alice maps `x` and a shared random vector `R ∈ {0, 1}^ℓ` to the sign of the
   `±1` inner product `⟨x, R⟩`, while Bob reads `R i`. Exact sign-flip symmetry over the `2 * r`
   coordinates `j ≠ i` yields the exact mismatch probability
   `1 / 2 - (±1) * C(2 r, r) / 2 ^ (2 * r + 1)`, with central binomial bound
   `(4 ^ r) ^ 2 ≤ (4 * r + 1) * C(2 r, r) ^ 2` (no Gaussians or Berry–Esseen needed). Repeating
   over `N` independent shared vectors via Hoeffding's inequality
   (`Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`,
   `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`) and Yao averaging yields
   `N ≤ 7056 * b + 21312` for any `1 / 3`-error one-way `GHD_N` solver with gap `√N`.
3. **Woodruff's reduction to `F₀` and all `F_k` (`k ≠ 1`)**
   (`Cslib.Streaming.solvesOneWayGapHamming_of_solves_freqMoment`,
   `Cslib.Streaming.le_of_approx_freqMoment_fin_one_third`,
   `Cslib.Streaming.inv_sq_le_of_approx_freqMoment_one_third`,
   `Cslib.Streaming.inv_sq_le_of_approx_distinctElements_one_third`, [Woodruff2004]):
   concatenating the graph streams `graphStream u ++ graphStream v` (`GraphStream.lean`) gives
   `F₀ = N + d(u, v)` and `F_k = 2 ^ k * (N - d(u, v)) + 2 * d(u, v)` for all `k`. Whenever
   `3 * ε * N < 2 * (1 - ε) * g` (in particular `9 * ε ^ 2 * N < 1` at `g = √N`, which forces
   `ε < 1 / 3` whenever `1 ≤ N`),
   any `(1 ± ε)`-approximator for `F_k` (`k ≠ 1`) separates the two `GHD_N` regimes with constants
   independent of `k`. Embedding `Fin N × Bool ↪ Fin M` yields `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`
   whenever `1 / (5 * ε ^ 2) ≤ M`, matching the `O(ε⁻² log n)` KMV sketch
   (`CslibFrontier.Computability.Streaming.DistinctElements`) and `O(ε⁻²)` AMS sketch
   (`CslibFrontier.Computability.Streaming.AMS`) up to the logarithmic factor.

## Scope

All streaming lower bounds hold directly on canonical `Cslib.Streaming.Randomized` algorithms
(arbitrary state type `σ`, free public randomness) and reuse canonical `Cslib.Streaming.freqMoment`
and `Cslib.Streaming.graphStream`. Under the free public-coin convention of
`Cslib.Streaming.Randomized`, an additive `Ω(log M)` lower bound for constant-error `F₀` does not
hold (public-coin subsampling achieves `O(ε⁻² + log log M)` memory without charging hash seeds);
the `Ω(log M)` distinct-elements barrier applies in seed-charged / private-coin models, whereas the
`Ω(min(M, ε⁻²))` barrier proved here holds unconditionally even with free public coins.

## Main definitions

* `Cslib.Streaming.SolvesOneWayGapHamming`: a public-coin one-way `(enc, dec)` solver for the
  `N`-bit Gap-Hamming Distance problem with gap `g` and error at most `δ`.

## Main results

* `Cslib.Streaming.oneWay_index_lower_bound_exp`: deterministic one-way `INDEX_ℓ` with average
  error at most `1 / 2 - 2 * η` satisfies `2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`.
* `Cslib.Streaming.oneWay_gapHamming_lower_bound`,
  `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third`: Jayram–Kumar–Sivakumar `Ω(N)`
  one-way lower bound for Gap-Hamming Distance (`N ≤ 7056 * b + 21312` at gap `√N`, error `1 / 3`).
* `Cslib.Streaming.solvesOneWayGapHamming_of_solves_freqMoment`: Woodruff's reduction from
  `GHD_N` to `(1 ± ε)`-approximating `F_k` (`k ≠ 1`) in one streaming pass.
* `Cslib.Streaming.le_of_approx_freqMoment_fin_one_third`,
  `Cslib.Streaming.inv_sq_le_of_approx_freqMoment_one_third`,
  `Cslib.Streaming.inv_sq_le_of_approx_distinctElements_one_third`: Woodruff's `Ω(min(M, ε⁻²))`
  space lower bounds for `(1 ± ε)`-approximating `F_k` (`k ≠ 1`) and distinct elements `F₀`.

## References

* [T. S. Jayram, R. Kumar, D. Sivakumar, *The One-Way Communication Complexity of Hamming
  Distance*][JayramKumarSivakumar2008]
* [D. P. Woodruff, *Optimal Space Lower Bounds for All Frequency Moments*][Woodruff2004]
-/

public section

namespace Cslib.Streaming

open Finset
open scoped BigOperators ENNReal

/-! ### Part 1: Elementary one-way `INDEX` compression bound -/

private theorem card_filter_xor_false_add_hammingDist {ℓ : ℕ} (x y : BitString ℓ) :
    #{i ∈ (univ : Finset (Fin ℓ)) | xor (x i) (y i) = false} + hammingDist x y = ℓ := by
  have hcomp : #{i ∈ (univ : Finset (Fin ℓ)) | xor (x i) (y i) = false} =
      #{i : Fin ℓ | x i = y i} := by
    congr 1
    ext i
    cases x i <;> cases y i <;> simp
  rw [hcomp]
  simpa only [Fintype.card_fin] using card_filter_eq_add_hammingDist x y

/-- Hoeffding upper bound on the binary Hamming ball around any `y : BitString ℓ` of radius
`ℓ / 2 - t`, transporting `Cslib.BitString.card_filter_le_card_filter_sub_half_le` via coordinate
XOR. -/
private theorem card_hammingBall_le_exp {ℓ : ℕ} (y : BitString ℓ) {t : ℝ} (ht : 0 ≤ t) :
    (#{x : BitString ℓ | (hammingDist x y : ℝ) ≤ (ℓ : ℝ) / 2 - t} : ℝ) ≤
      2 ^ ℓ * Real.exp (-(2 * t ^ 2 / ℓ)) := by
  have heq : #{x : BitString ℓ | (hammingDist x y : ℝ) ≤ (ℓ : ℝ) / 2 - t} =
      #{z : BitString ℓ | t ≤ (#{i ∈ (univ : Finset (Fin ℓ)) | z i = false} : ℝ) -
        (#(univ : Finset (Fin ℓ)) : ℝ) / 2} := by
    refine card_bij (fun x _ => fun i => xor (x i) (y i)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin] at hx ⊢
      cast_linarith [card_filter_xor_false_add_hammingDist x y]
    · intro x₁ _ x₂ _ h
      funext i
      have hi := congrFun h i
      cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hy : y i <;> simp_all
    · intro z hz
      refine ⟨fun i => xor (z i) (y i), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin] at hz ⊢
        have hxor : ∀ i, xor (xor (z i) (y i)) (y i) = z i := fun i => by
          cases z i <;> cases y i <;> rfl
        have h := card_filter_xor_false_add_hammingDist (fun i => xor (z i) (y i)) y
        simp only [hxor] at h
        cast_linarith [h]
      · funext i
        dsimp only
        cases z i <;> cases y i <;> rfl
  rw [heq]
  simpa only [Fintype.card_fin, card_univ] using
    BitString.card_filter_le_card_filter_sub_half_le (univ : Finset (Fin ℓ)) false ht

private theorem card_good_ge_of_avg_hamming_le {ℓ b : ℕ} {η : ℝ} (hℓ : 0 < ℓ) (hη0 : 0 ≤ η)
    (enc : BitString ℓ → BitString b) (dec : BitString b → BitString ℓ)
    (herr : (∑ x : BitString ℓ, (hammingDist x (dec (enc x)) : ℝ)) ≤
      (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ) :
    2 * η * 2 ^ ℓ ≤
      (#(univ.filter fun x : BitString ℓ =>
        (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ) : ℝ) := by
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  let G : Finset (BitString ℓ) :=
    univ.filter fun x => (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ
  let B : Finset (BitString ℓ) :=
    univ.filter fun x => (1 / 2 - η) * ℓ < (hammingDist x (dec (enc x)) : ℝ)
  have hGB : (#G : ℝ) + (#B : ℝ) = 2 ^ ℓ := by
    have hdisj : Disjoint G B := disjoint_filter.2 fun _ _ h1 h2 => by linarith
    have hunion : G ∪ B = univ := by
      ext x
      simp only [G, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have hnat : #G + #B = 2 ^ ℓ := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    exact_mod_cast hnat
  have hB_le : (1 / 2 - η) * (#B : ℝ) ≤ (1 / 2 - 2 * η) * 2 ^ ℓ := by
    have hsum : ((1 / 2 - η) * ℓ) * (#B : ℝ) ≤
        ∑ x ∈ B, (hammingDist x (dec (enc x)) : ℝ) := by
      calc ((1 / 2 - η) * ℓ) * (#B : ℝ)
          = ∑ _x ∈ B, (1 / 2 - η) * ℓ := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ B, (hammingDist x (dec (enc x)) : ℝ) :=
          sum_le_sum fun x hx => le_of_lt (mem_filter.1 hx).2
    have hsum2 : ((1 / 2 - η) * ℓ) * (#B : ℝ) ≤ (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ :=
      hsum.trans ((sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans herr)
    nlinarith
  have h1 : (1 / 2 - η) * 2 ^ ℓ ≤ (1 / 2 - η) * (#G : ℝ) + (1 / 2 - 2 * η) * 2 ^ ℓ := by
    nlinarith [hGB, hB_le]
  have h2 : η * 2 ^ ℓ ≤ (1 / 2 - η) * (#G : ℝ) := by linarith
  have h3 : (1 / 2 - η) * (#G : ℝ) ≤ (1 / 2) * (#G : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) #G]
  linarith

/-- **General-error one-way `INDEX` lower bound**: for any `0 ≤ η ≤ 1 / 2`, if a deterministic
encoder/decoder pair `(enc : BitString ℓ → BitString b, dec : BitString b → BitString ℓ)` has
average coordinate mismatch at most `1 / 2 - 2 * η`, then
`2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`. -/
theorem oneWay_index_lower_bound_exp {ℓ b : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (enc : BitString ℓ → BitString b) (dec : BitString b → BitString ℓ)
    (herr : (∑ x : BitString ℓ, (hammingDist x (dec (enc x)) : ℝ)) ≤
      (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ) :
    2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp only [CharP.cast_eq_zero, mul_zero, Real.exp_zero, mul_one]
    cast_linarith [Nat.one_le_two_pow (n := b)]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  let G : Finset (BitString ℓ) :=
    univ.filter fun x => (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ
  have hG_lo : 2 * η * 2 ^ ℓ ≤ (#G : ℝ) := card_good_ge_of_avg_hamming_le hℓ hη0 enc dec herr
  have hG_hi : (#G : ℝ) ≤ 2 ^ b * (2 ^ ℓ * Real.exp (-(2 * η ^ 2 * ℓ))) := by
    have hpart : G ⊆ univ.biUnion fun m : BitString b =>
        univ.filter fun x : BitString ℓ => (hammingDist x (dec m) : ℝ) ≤ (ℓ : ℝ) / 2 - η * ℓ := by
      intro x hx
      refine mem_biUnion.2 ⟨enc x, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      have hx' := (mem_filter.1 hx).2
      linarith
    have hcard : (#G : ℝ) ≤
        ∑ m : BitString b,
          (#{x : BitString ℓ | (hammingDist x (dec m) : ℝ) ≤ (ℓ : ℝ) / 2 - η * ℓ} : ℝ) := by
      exact_mod_cast (card_le_card hpart).trans card_biUnion_le
    have hexp_eq : 2 * (η * ℓ) ^ 2 / (ℓ : ℝ) = 2 * η ^ 2 * ℓ := by
      field_simp
    calc (#G : ℝ)
        ≤ ∑ m : BitString b,
            (#{x : BitString ℓ | (hammingDist x (dec m) : ℝ) ≤ (ℓ : ℝ) / 2 - η * ℓ} : ℝ) := hcard
      _ ≤ ∑ _m : BitString b, (2 ^ ℓ * Real.exp (-(2 * (η * ℓ) ^ 2 / ℓ))) :=
          sum_le_sum fun m _ => card_hammingBall_le_exp (dec m) (by positivity)
      _ = 2 ^ b * (2 ^ ℓ * Real.exp (-(2 * η ^ 2 * ℓ))) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, hexp_eq]
          norm_cast
  have h2pos : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp (2 * η ^ 2 * ℓ) := Real.exp_pos _
  have hcomb : 2 * η * 2 ^ ℓ ≤ 2 ^ b * (2 ^ ℓ * (Real.exp (2 * η ^ 2 * ℓ))⁻¹) := by
    simpa only [Real.exp_neg] using hG_lo.trans hG_hi
  have hcancel : 2 * η ≤ 2 ^ b * (Real.exp (2 * η ^ 2 * ℓ))⁻¹ := by
    nlinarith
  calc 2 * η * Real.exp (2 * η ^ 2 * ℓ)
      ≤ (2 ^ b * (Real.exp (2 * η ^ 2 * ℓ))⁻¹) * Real.exp (2 * η ^ 2 * ℓ) :=
        mul_le_mul_of_nonneg_right hcancel hexp_pos.le
    _ = 2 ^ b := by field_simp

/-! ### Part 2: Jayram–Kumar–Sivakumar one-way Gap-Hamming Distance lower bound -/

/-- A public-coin one-way solver `μ` over `(enc, dec)` pairs solves the **`N`-bit Gap-Hamming
Distance problem** with gap `g` and error at most `δ` if it outputs `true` with probability at
least `1 - δ` whenever `hammingDist u v ≤ N / 2 - g`, and `false` with probability at least
`1 - δ` whenever `N / 2 + g ≤ hammingDist u v`. -/
@[expose] def SolvesOneWayGapHamming {N b : ℕ}
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (g δ : ℝ) : Prop :=
  (∀ u v : BitString N, (hammingDist u v : ℝ) ≤ (N : ℝ) / 2 - g →
    (μ.toOuterMeasure {p | p.2 (p.1 u) v ≠ true}).toReal ≤ δ) ∧
  (∀ u v : BitString N, (N : ℝ) / 2 + g ≤ (hammingDist u v : ℝ) →
    (μ.toOuterMeasure {p | p.2 (p.1 u) v ≠ false}).toReal ≤ δ)

/-- The `±1` inner product `⟨x, R⟩` in `ℤ` used in the Jayram–Kumar–Sivakumar reduction. -/
private def jksSignInner {ℓ : ℕ} (x R : BitString ℓ) : ℤ :=
  ∑ j : Fin ℓ, (if x j then (1 : ℤ) else -1) * (if R j then 1 else -1)

/-- Alice's single-coordinate JKS bit: `true` iff `⟨x, R⟩ > 0`. -/
private def jksAliceBit {ℓ : ℕ} (x R : BitString ℓ) : Bool :=
  decide (0 < jksSignInner x R)

/-- The contribution of coordinates `j ≠ i` to `⟨x, R⟩`, weighted by `±1` of `R i`. -/
private def jksRest {ℓ : ℕ} (x R : BitString ℓ) (i : Fin ℓ) : ℤ :=
  ∑ j ∈ univ.erase i, (if x j = R j then (1 : ℤ) else -1)

private def jksTwistedRest {ℓ : ℕ} (x : BitString ℓ) (i : Fin ℓ) (R : BitString ℓ) : ℤ :=
  (if R i then (1 : ℤ) else -1) * jksRest x R i

private theorem jksRest_eq_two_mul_sub {r : ℕ} (x R : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    jksRest x R i = 2 * (#{j ∈ univ.erase i | x j = R j} : ℤ) - (2 * r : ℤ) := by
  have hcard : #(univ.erase i) = 2 * r := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have hsplit : ∑ j ∈ univ.erase i, (if x j = R j then (1 : ℤ) else -1) =
      ∑ j ∈ univ.erase i, (if x j = R j then (2 : ℤ) else 0) -
        ∑ _j ∈ univ.erase i, (1 : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [jksRest, hsplit, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, hcard]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem jksTwistedRest_even {r : ℕ} (x R : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    ∃ m : ℤ, jksTwistedRest x i R = 2 * m := by
  rw [jksTwistedRest, jksRest_eq_two_mul_sub]
  cases R i
  · exact ⟨r - #{j ∈ univ.erase i | x j = R j}, by simp; ring⟩
  · exact ⟨#{j ∈ univ.erase i | x j = R j} - r, by simp; ring⟩

private theorem jksSignInner_mul_sign {r : ℕ} (x R : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    (if R i then (1 : ℤ) else -1) * jksSignInner x R =
      (if x i then (1 : ℤ) else -1) + jksTwistedRest x i R := by
  have hterm : ∀ j : Fin (2 * r + 1),
      (if x j then (1 : ℤ) else -1) * (if R j then 1 else -1) =
        if x j = R j then 1 else -1 := fun j => by
    cases x j <;> cases R j <;> rfl
  have hsplit : jksSignInner x R = (if x i = R i then (1 : ℤ) else -1) + jksRest x R i := by
    rw [jksSignInner, jksRest, ← add_sum_erase _ _ (mem_univ i)]
    congr 1
    · exact hterm i
    · exact sum_congr rfl fun j _ => hterm j
  rw [hsplit, mul_add, jksTwistedRest]
  congr 1
  cases x i <;> cases R i <;> rfl

private theorem jksAliceBit_ne_iff {r : ℕ} (x R : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    jksAliceBit x R ≠ R i ↔
      (if x i then jksTwistedRest x i R < 0 else jksTwistedRest x i R ≤ 0) := by
  obtain ⟨m, hm⟩ := jksTwistedRest_even x R i
  have hmul := jksSignInner_mul_sign x R i
  rw [hm] at hmul
  rw [jksAliceBit]
  cases hx : x i <;> cases hR : R i <;> simp only [hx, hR, Bool.false_eq_true, ↓reduceIte, ne_eq,
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, hm, one_mul,
    neg_one_mul] at hmul ⊢ <;> omega

private theorem card_jksTwistedRest_eq_zero {r : ℕ} (x : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    #{R : BitString (2 * r + 1) | jksTwistedRest x i R = 0} = 2 * (2 * r).choose r := by
  have hcard_erase : #(univ.erase i) = 2 * r := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  let T : Finset (Bool × Finset (Fin (2 * r + 1))) :=
    (univ : Finset Bool) ×ˢ powersetCard r (univ.erase i)
  have hbij : #T = #{R : BitString (2 * r + 1) | jksTwistedRest x i R = 0} := by
    refine card_bij
      (fun p _ => fun j => if j = i then p.1 else if j ∈ p.2 then x j else !x j) ?_ ?_ ?_
    · intro p hp
      simp only [T, mem_product, mem_univ, true_and, mem_powersetCard] at hp
      simp only [mem_filter, mem_univ, true_and, jksTwistedRest, jksRest_eq_two_mul_sub]
      have hf : (univ.erase i).filter
          (fun j => x j = if j = i then p.1 else if j ∈ p.2 then x j else !x j) = p.2 := by
        ext j
        simp only [mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨hji, hxj⟩
          simp only [hji, ↓reduceIte] at hxj
          by_cases hjp : j ∈ p.2
          · exact hjp
          · simp only [hjp, ↓reduceIte] at hxj
            cases hx : x j <;> simp_all
        · intro hjp
          have hji : j ≠ i := (mem_erase.1 (hp.1 hjp)).1
          refine ⟨hji, ?_⟩
          simp only [hji, hjp, ↓reduceIte]
      rw [hf, hp.2]
      simp
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [T, mem_product, mem_univ, true_and, mem_powersetCard] at hp₁ hp₂
      ext
      · have hi := congrFun h i
        simpa using hi
      · rename_i j
        by_cases hji : j = i
        · rw [hji]
          have h1 : i ∉ p₁.2 := fun h1 => (mem_erase.1 (hp₁.1 h1)).1 rfl
          have h2 : i ∉ p₂.2 := fun h2 => (mem_erase.1 (hp₂.1 h2)).1 rfl
          simp [h1, h2]
        · have hj := congrFun h j
          simp only [hji, ↓reduceIte] at hj
          by_cases h1 : j ∈ p₁.2 <;> by_cases h2 : j ∈ p₂.2 <;> simp_all
    · intro R hR
      simp only [mem_filter, mem_univ, true_and, jksTwistedRest, jksRest_eq_two_mul_sub] at hR
      have hcard_eq : #{j ∈ univ.erase i | x j = R j} = r := by
        cases hRi : R i <;>
          simp only [hRi, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hR <;> omega
      refine ⟨(R i, (univ.erase i).filter fun j => x j = R j), ?_, ?_⟩
      · simp only [T, mem_product, mem_univ, true_and, mem_powersetCard]
        exact ⟨filter_subset _ _, hcard_eq⟩
      · funext j
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte, mem_filter, mem_erase, mem_univ, and_true, ne_eq,
            not_false_eq_true, true_and]
          cases x j <;> cases R j <;> simp
  rw [← hbij, card_product, card_univ, Fintype.card_bool, card_powersetCard, hcard_erase]

private theorem card_jksTwistedRest_lt_eq_gt {r : ℕ} (x : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    #{R : BitString (2 * r + 1) | jksTwistedRest x i R < 0} =
      #{R : BitString (2 * r + 1) | 0 < jksTwistedRest x i R} := by
  let flip : BitString (2 * r + 1) → BitString (2 * r + 1) :=
    fun R j => if j = i then R j else !R j
  have hflip_rest : ∀ R, jksRest x (flip R) i = -jksRest x R i := by
    intro R
    rw [jksRest, jksRest, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (mem_erase.1 hj).1
    simp only [flip, hji, ↓reduceIte]
    cases x j <;> cases R j <;> rfl
  have hflip_tw : ∀ R, jksTwistedRest x i (flip R) = -jksTwistedRest x i R := fun R => by
    simp only [jksTwistedRest, flip, ↓reduceIte, hflip_rest, mul_neg]
  have hflip_invol : ∀ R, flip (flip R) = R := fun R => by
    funext j
    simp only [flip]
    split_ifs <;> simp
  refine card_bij (fun R _ => flip R) ?_ ?_ ?_
  · intro R hR
    simp only [mem_filter, mem_univ, true_and] at hR ⊢
    rw [hflip_tw]
    omega
  · intro R₁ _ R₂ _ h
    have := congrArg flip h
    rwa [hflip_invol, hflip_invol] at this
  · intro R hR
    refine ⟨flip R, ?_, hflip_invol R⟩
    simp only [mem_filter, mem_univ, true_and] at hR ⊢
    rw [hflip_tw]
    omega

/-- **Exact JKS single-coordinate mismatch count**: for odd `ℓ = 2 * r + 1`, the number of
`R : BitString ℓ` with `jksAliceBit x R ≠ R i` is `4 ^ r - C(2 r, r)` if `x i = true` and
`4 ^ r + C(2 r, r)` if `x i = false`. -/
private theorem card_jksAliceBit_ne {r : ℕ} (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    #{R : BitString (2 * r + 1) | jksAliceBit x R ≠ R i} =
      if x i then 2 ^ (2 * r) - (2 * r).choose r else 2 ^ (2 * r) + (2 * r).choose r := by
  set L := univ.filter fun R : BitString (2 * r + 1) => jksTwistedRest x i R < 0
  set Z := univ.filter fun R : BitString (2 * r + 1) => jksTwistedRest x i R = 0
  set G := univ.filter fun R : BitString (2 * r + 1) => 0 < jksTwistedRest x i R
  have hZ : #Z = 2 * (2 * r).choose r := card_jksTwistedRest_eq_zero x i
  have hLG : #L = #G := card_jksTwistedRest_lt_eq_gt x i
  have htot : #L + #Z + #G = 2 ^ (2 * r + 1) := by
    have hLZ : Disjoint L Z := disjoint_filter.2 fun _ _ h1 h2 => by omega
    have hLZG : Disjoint (L ∪ Z) G := by
      rw [disjoint_union_left]
      exact ⟨disjoint_filter.2 fun _ _ h1 h2 => by omega,
        disjoint_filter.2 fun _ _ h1 h2 => by omega⟩
    have hunion : L ∪ Z ∪ G = univ := by
      ext R
      simp only [L, Z, G, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [← card_union_of_disjoint hLZ, ← card_union_of_disjoint hLZG, hunion, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hL : #L = 2 ^ (2 * r) - (2 * r).choose r := by
    have hpow : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by
      rw [pow_succ]
      ring
    omega
  cases hx : x i
  · have hfilter :
        (univ.filter fun R : BitString (2 * r + 1) => jksAliceBit x R ≠ R i) = L ∪ Z := by
      ext R
      simp only [L, Z, mem_union, mem_filter, mem_univ, true_and, jksAliceBit_ne_iff, hx,
        Bool.false_eq_true, ↓reduceIte]
      omega
    have hLZ : Disjoint L Z := disjoint_filter.2 fun _ _ h1 h2 => by omega
    rw [hfilter, card_union_of_disjoint hLZ, hL, hZ]
    have hle := Nat.choose_le_two_pow (2 * r) r
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have hfilter : (univ.filter fun R : BitString (2 * r + 1) => jksAliceBit x R ≠ R i) = L := by
      ext R
      simp only [L, mem_filter, mem_univ, true_and, jksAliceBit_ne_iff, hx, ↓reduceIte]
    rw [hfilter, hL]
    simp

/-- Elementary central-binomial lower bound: `(4 ^ r) ^ 2 ≤ (4 * r + 1) * C(2 r, r) ^ 2`. -/
private theorem pow_four_sq_le_mul_choose_sq (r : ℕ) :
    (4 ^ r) ^ 2 ≤ (4 * r + 1) * ((2 * r).choose r) ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec : (r + 1) * (2 * (r + 1)).choose (r + 1) = (4 * r + 2) * (2 * r).choose r := by
      have hf1 : (2 * (r + 1)).choose (r + 1) * (r + 1).factorial * (r + 1).factorial =
          (2 * (r + 1)).factorial := by
        simpa only [show 2 * (r + 1) - (r + 1) = r + 1 by omega] using
          Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
      have hf0 : (2 * r).choose r * r.factorial * r.factorial = (2 * r).factorial := by
        simpa only [show 2 * r - r = r by omega] using
          Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      have hfac2 : (2 * (r + 1)).factorial = (2 * r + 2) * ((2 * r + 1) * (2 * r).factorial) := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      have hmul : ((r + 1) * (2 * (r + 1)).choose (r + 1)) * (r.factorial * (r + 1).factorial) =
          ((4 * r + 2) * (2 * r).choose r) * (r.factorial * (r + 1).factorial) := by
        calc ((r + 1) * (2 * (r + 1)).choose (r + 1)) * (r.factorial * (r + 1).factorial)
            = (2 * (r + 1)).choose (r + 1) * ((r + 1) * r.factorial) * (r + 1).factorial := by ring
          _ = (2 * (r + 1)).choose (r + 1) * (r + 1).factorial * (r + 1).factorial := by
              rw [Nat.factorial_succ]
          _ = (2 * r + 2) * ((2 * r + 1) * ((2 * r).choose r * r.factorial * r.factorial)) := by
              rw [hf1, hfac2, hf0]
          _ = (4 * r + 2) * (2 * r).choose r * (r.factorial * ((r + 1) * r.factorial)) := by ring
          _ = ((4 * r + 2) * (2 * r).choose r) * (r.factorial * (r + 1).factorial) := by
              rw [Nat.factorial_succ]
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        hmul
    have hpoly : 16 * (4 * r + 1) * (r + 1) ^ 2 ≤ (4 * (r + 1) + 1) * (4 * r + 2) ^ 2 := by
      nlinarith
    have hmul : (4 ^ (r + 1)) ^ 2 * (r + 1) ^ 2 ≤
        (4 * (r + 1) + 1) * ((2 * (r + 1)).choose (r + 1)) ^ 2 * (r + 1) ^ 2 := by
      calc (4 ^ (r + 1)) ^ 2 * (r + 1) ^ 2
          = 16 * (4 ^ r) ^ 2 * (r + 1) ^ 2 := by
            rw [pow_succ]
            ring
        _ ≤ 16 * ((4 * r + 1) * ((2 * r).choose r) ^ 2) * (r + 1) ^ 2 := by gcongr
        _ = (16 * (4 * r + 1) * (r + 1) ^ 2) * ((2 * r).choose r) ^ 2 := by ring
        _ ≤ ((4 * (r + 1) + 1) * (4 * r + 2) ^ 2) * ((2 * r).choose r) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = (4 * (r + 1) + 1) * ((4 * r + 2) * (2 * r).choose r) ^ 2 := by ring
        _ = (4 * (r + 1) + 1) * ((r + 1) * (2 * (r + 1)).choose (r + 1)) ^ 2 := by rw [← hrec]
        _ = (4 * (r + 1) + 1) * ((2 * (r + 1)).choose (r + 1)) ^ 2 * (r + 1) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Real lower bound on the JKS central-binomial bias `C(2 r, r) / 2 ^ (2 * r + 1)`. -/
private theorem jksBias_ge (r : ℕ) :
    1 / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) ≤
      ((2 * r).choose r : ℝ) / (2 ^ (2 * r + 1) : ℝ) := by
  have h2 : (4 * r + 1 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by linarith
  have h1 : (4 ^ r : ℝ) ^ 2 ≤ (4 * r + 1 : ℝ) * ((2 * r).choose r : ℝ) ^ 2 := by
    exact_mod_cast pow_four_sq_le_mul_choose_sq r
  have h3 : (2 ^ (2 * r + 1) : ℝ) ^ 2 ≤
      (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * ((2 * r).choose r : ℝ)) ^ 2 := by
    have hsq : (Real.sqrt (2 * (2 * r + 1 : ℝ))) ^ 2 = 2 * (2 * r + 1 : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h4 : (2 ^ (2 * r + 1) : ℝ) ^ 2 = 4 * (4 ^ r : ℝ) ^ 2 := by
      have : (2 ^ (2 * r + 1) : ℝ) = 2 * (4 : ℝ) ^ r := by
        rw [pow_succ, pow_mul]
        norm_num
        ring
      rw [this]
      ring
    rw [h4, mul_pow, mul_pow, hsq]
    nlinarith [sq_nonneg ((2 * r).choose r : ℝ)]
  have h4 : (2 ^ (2 * r + 1) : ℝ) ≤
      2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * ((2 * r).choose r : ℝ) := by
    have hnn1 : (0 : ℝ) ≤ 2 ^ (2 * r + 1) := by positivity
    have hnn2 : (0 : ℝ) ≤ 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * ((2 * r).choose r : ℝ) := by
      positivity
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Exact expected mismatch probability of a single JKS trial over a uniform `R : BitString ℓ`. -/
private theorem jks_single_expect {r : ℕ} (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    ∑ R : BitString (2 * r + 1),
        (Probability.PMF.uniformOfFintype (BitString (2 * r + 1)) R).toReal *
          (if jksAliceBit x R ≠ R i then (1 : ℝ) else 0) =
      if x i then 1 / 2 - ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1)
      else 1 / 2 + ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1) := by
  have hunif : ∀ R : BitString (2 * r + 1),
      (Probability.PMF.uniformOfFintype (BitString (2 * r + 1)) R).toReal =
        (2 ^ (2 * r + 1) : ℝ)⁻¹ := fun R => by
    simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat]
  simp_rw [hunif, ← mul_sum, sum_boole]
  rw [card_jksAliceBit_ne x i]
  have hle := Nat.choose_le_two_pow (2 * r) r
  have hpow : (2 ^ (2 * r + 1) : ℝ) = 2 * (2 ^ (2 * r) : ℝ) := by
    rw [pow_succ]
    ring
  cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpow]
    ring
  · rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpow]
    ring

/-- Hoeffding concentration for the `N`-coordinate JKS reduction: for every `(x, i)`, the
probability that `hammingDist u v` fails to land in the intended `GHD_N` regime is at most
`exp (-2 * (N * p_lo - g) ^ 2 / N)`. -/
private theorem jks_bad_prob_le {N r : ℕ} {g : ℝ} (hN : 0 < N)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    let q := Probability.PMF.pi (fun _ : Fin N =>
      Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
    let u : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => jksAliceBit x (Rs j)
    let v : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => Rs j i
    (q.toOuterMeasure {Rs |
      if x i then (N : ℝ) / 2 - g < (hammingDist (u Rs) (v Rs) : ℝ)
      else (hammingDist (u Rs) (v Rs) : ℝ) < (N : ℝ) / 2 + g}).toReal ≤
      Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) := by
  intro q u v
  set p_r : ℝ := ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1)
  set p_lo : ℝ := 1 / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)))
  have hp : p_lo ≤ p_r := jksBias_ge r
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmargin : 0 ≤ p_lo - g / N :=
    sub_nonneg.2 ((div_le_iff₀ hNR).2 (by simpa [p_lo, div_eq_mul_inv, mul_comm] using hgap))
  set γ : ℝ := p_r - g / N
  have hγ_ge : p_lo - g / N ≤ γ := by linarith
  have hγ0 : 0 ≤ γ := hmargin.trans hγ_ge
  let score : Fin N → BitString (2 * r + 1) → ℝ :=
    fun _ R => if jksAliceBit x R ≠ R i then 1 else 0
  have hscore_Icc : ∀ (j : Fin N) (R : BitString (2 * r + 1)),
      R ∈ (Probability.PMF.uniformOfFintype (BitString (2 * r + 1))).support →
        score j R ∈ Set.Icc (0 : ℝ) 1 := fun _ R _ => by
    simp only [score]
    split_ifs <;> norm_num
  have hsum_hd : ∀ Rs : Fin N → BitString (2 * r + 1),
      ∑ j : Fin N, score j (Rs j) = (hammingDist (u Rs) (v Rs) : ℝ) := fun Rs => by
    change ∑ j : Fin N, (if u Rs j ≠ v Rs j then (1 : ℝ) else 0) = (hammingDist (u Rs) (v Rs) : ℝ)
    rw [sum_boole, hammingDist]
  have hmean : ∑ j : Fin N, ∑ R : BitString (2 * r + 1),
      (Probability.PMF.uniformOfFintype (BitString (2 * r + 1)) R).toReal * score j R =
        N * (if x i then 1 / 2 - p_r else 1 / 2 + p_r) := by
    simp only [score]
    simp_rw [jks_single_expect x i]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNγ : (N : ℝ) * γ = (N : ℝ) * p_r - g := by
    simp only [γ]
    field_simp
  have hexp_le : Real.exp (-2 * N * γ ^ 2) ≤
      Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) := by
    refine Real.exp_le_exp.2 ?_
    have hsq : (p_lo - g / N) ^ 2 ≤ γ ^ 2 := by nlinarith
    have hrew : -2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N =
        -2 * N * (p_lo - g / N) ^ 2 := by
      simp only [p_lo]
      field_simp
    rw [hrew]
    nlinarith
  cases hx : x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhoeff := Probability.PMF.pi_sum_le_mean_sub_card_mul
      (fun _ : Fin N => Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
      score hscore_Icc hγ0
    rw [Fintype.card_fin] at hhoeff
    refine (Probability.PMF.toOuterMeasure_toReal_mono q fun Rs hRs => ?_).trans
      (hhoeff.trans hexp_le)
    simp only [Set.mem_ofPred_eq, hsum_hd, hmean, hx, Bool.false_eq_true, ↓reduceIte] at hRs ⊢
    linarith
  · simp only [↓reduceIte]
    have hhoeff := Probability.PMF.pi_sum_ge_mean_add_card_mul
      (fun _ : Fin N => Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
      score hscore_Icc hγ0
    rw [Fintype.card_fin] at hhoeff
    refine (Probability.PMF.toOuterMeasure_toReal_mono q fun Rs hRs => ?_).trans
      (hhoeff.trans hexp_le)
    simp only [Set.mem_ofPred_eq, hsum_hd, hmean, hx, ↓reduceIte] at hRs ⊢
    linarith

/-- Yao averaging over a finite PMF: some outcome attains at most the expected value. -/
private theorem exists_le_sum_pmf_mul {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {c : ℝ} (h : ∑ a, (p a).toReal * f a ≤ c) : ∃ a, f a ≤ c := by
  by_contra hall
  push Not at hall
  have hsum : ∑ a, (p a).toReal = 1 := Probability.PMF.sum_toReal p
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have ha₀pos : 0 < (p a₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p a₀).1 ha₀) (PMF.apply_ne_top p a₀)
  have hlt : ∑ a, (p a).toReal * c < ∑ a, (p a).toReal * f a :=
    Finset.sum_lt_sum
      (fun a _ => mul_le_mul_of_nonneg_left (le_of_lt (hall a)) ENNReal.toReal_nonneg)
      ⟨a₀, mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀pos⟩
  rw [← sum_mul, hsum, one_mul] at hlt
  linarith

private theorem nonneg_delta_of_solvesOneWayGapHamming {N b r : ℕ} {g δ : ℝ} (hN : 0 < N)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    {μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool))}
    (hμ : SolvesOneWayGapHamming μ g δ) : 0 ≤ δ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * (2 * r + 1 : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hg_le : g ≤ (N : ℝ) / 2 :=
    hgap.trans (div_le_div_of_nonneg_left hN0.le (by norm_num) (by linarith))
  exact ENNReal.toReal_nonneg.trans
    (hμ.1 (fun _ => false) (fun _ => false) (by simpa [hammingDist_self] using hg_le))

private theorem jks_pointwise_error_le {N b r : ℕ} {g δ τ : ℝ} (hN : 0 < N)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    (hhoeff : Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) ≤ τ)
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (hμ : SolvesOneWayGapHamming μ g δ)
    (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    let q := Probability.PMF.pi (fun _ : Fin N =>
      Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
    ∑ Rs : Fin N → BitString (2 * r + 1), (q Rs).toReal *
      (∑ p, (μ p).toReal *
        (if p.2 (p.1 (fun j => jksAliceBit x (Rs j))) (fun j => Rs j i) ≠ x i then
          (1 : ℝ) else 0)) ≤ δ + τ := by
  intro q
  let u : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => jksAliceBit x (Rs j)
  let v : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => Rs j i
  let bad : Set (Fin N → BitString (2 * r + 1)) := {Rs |
    if x i then (N : ℝ) / 2 - g < (hammingDist (u Rs) (v Rs) : ℝ)
    else (hammingDist (u Rs) (v Rs) : ℝ) < (N : ℝ) / 2 + g}
  have hδ0 : 0 ≤ δ := nonneg_delta_of_solvesOneWayGapHamming hN hgap hμ
  have hstep : ∀ Rs : Fin N → BitString (2 * r + 1),
      (∑ p, (μ p).toReal * (if p.2 (p.1 (u Rs)) (v Rs) ≠ x i then (1 : ℝ) else 0)) ≤
        δ + 1 * (if Rs ∈ bad then (1 : ℝ) else 0) := by
    intro Rs
    by_cases hRs : Rs ∈ bad
    · simp only [hRs, ↓reduceIte, mul_one]
      have hle1 : ∑ p, (μ p).toReal *
          (if p.2 (p.1 (u Rs)) (v Rs) ≠ x i then (1 : ℝ) else 0) ≤ 1 :=
        Probability.PMF.sum_mul_le μ _ 1 fun p => by split_ifs <;> norm_num
      linarith
    · simp only [hRs, ↓reduceIte, mul_zero, add_zero]
      have hprob : (∑ p, (μ p).toReal *
          (if p.2 (p.1 (u Rs)) (v Rs) ≠ x i then (1 : ℝ) else 0)) =
          (μ.toOuterMeasure {p | p.2 (p.1 (u Rs)) (v Rs) ≠ x i}).toReal := by
        rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : p.2 (p.1 (u Rs)) (v Rs) ≠ x i <;> simp [hp]
      rw [hprob]
      cases hx : x i
      · simp only [bad, Set.mem_ofPred_eq, hx, Bool.false_eq_true, ↓reduceIte, not_lt] at hRs
        exact hμ.2 (u Rs) (v Rs) hRs
      · simp only [bad, Set.mem_ofPred_eq, hx, ↓reduceIte, not_lt] at hRs
        exact hμ.1 (u Rs) (v Rs) hRs
  have hle := Probability.PMF.sum_le_affine q hstep
  rw [one_mul, ← Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at hle
  have hbad_le : (q.toOuterMeasure bad).toReal ≤ τ := (jks_bad_prob_le hN hgap x i).trans hhoeff
  linarith

private theorem sum_four_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (w₁ : α → ℝ) (w₂ : β → ℝ) (f : α → β → γ → δ → ℝ) :
    ∑ a, w₁ a * (∑ b, w₂ b * (∑ c, ∑ d, f a b c d)) =
      ∑ c, ∑ d, ∑ a, w₁ a * (∑ b, w₂ b * f a b c d) := by
  have hinner : ∀ a, w₁ a * (∑ b, w₂ b * (∑ c, ∑ d, f a b c d)) =
      ∑ c, ∑ d, w₁ a * (∑ b, w₂ b * f a b c d) := fun a => by
    have h1 : ∑ b, w₂ b * (∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ b, w₂ b * f a b c d := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_comm
    rw [h1, mul_sum]
    exact sum_congr rfl fun c _ => mul_sum _ _ _
  simp_rw [hinner]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_comm

/-- **Jayram–Kumar–Sivakumar one-way Gap-Hamming Distance lower bound**
[JayramKumarSivakumar2008]: for any `N > 0`, `r`, `0 ≤ η`, and `δ + τ ≤ 1 / 2 - 2 * η`, if a
public-coin one-way `b`-bit solver solves `GHD_N` with gap `g` and error `δ`, and the JKS
Hoeffding margin at `ℓ = 2 * r + 1` satisfies
`exp (-2 * (N / (2 √(2 ℓ)) - g) ^ 2 / N) ≤ τ`, then
`2 * η * exp (2 * η ^ 2 * (2 * r + 1)) ≤ 2 ^ b`. -/
theorem oneWay_gapHamming_lower_bound {N b r : ℕ} {g δ τ η : ℝ}
    (hN : 0 < N) (hη0 : 0 ≤ η) (hδτ : δ + τ ≤ 1 / 2 - 2 * η)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    (hhoeff : Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) ≤ τ)
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (hμ : SolvesOneWayGapHamming μ g δ) :
    2 * η * Real.exp (2 * η ^ 2 * (2 * r + 1)) ≤ 2 ^ b := by
  set ℓ := 2 * r + 1
  have hδ0 : 0 ≤ δ := nonneg_delta_of_solvesOneWayGapHamming hN hgap hμ
  have hτ0 : 0 ≤ τ := (Real.exp_pos _).le.trans hhoeff
  have hη : η ≤ 1 / 2 := by linarith
  let q := Probability.PMF.pi (fun _ : Fin N =>
    Probability.PMF.uniformOfFintype (BitString ℓ))
  let u : BitString ℓ → (Fin N → BitString ℓ) → BitString N :=
    fun x Rs j => jksAliceBit x (Rs j)
  let v : Fin ℓ → (Fin N → BitString ℓ) → BitString N :=
    fun i Rs j => Rs j i
  have havg : ∑ Rs : Fin N → BitString ℓ, (q Rs).toReal *
      (∑ p, (μ p).toReal *
        (∑ x : BitString ℓ, (hammingDist x (fun i => p.2 (p.1 (u x Rs)) (v i Rs)) : ℝ))) ≤
      (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ := by
    have hrewrite : ∀ (Rs : Fin N → BitString ℓ)
        (p : (BitString N → BitString b) × (BitString b → BitString N → Bool)),
        ∑ x : BitString ℓ, (hammingDist x (fun i => p.2 (p.1 (u x Rs)) (v i Rs)) : ℝ) =
          ∑ x : BitString ℓ, ∑ i : Fin ℓ,
            if p.2 (p.1 (u x Rs)) (v i Rs) ≠ x i then (1 : ℝ) else 0 := fun Rs p => by
      refine sum_congr rfl fun x _ => ?_
      rw [hammingDist, sum_boole]
      refine congrArg Nat.cast (congrArg Finset.card ?_)
      ext i
      simp [ne_comm]
    simp_rw [hrewrite]
    rw [sum_four_swap]
    calc ∑ x : BitString ℓ, ∑ i : Fin ℓ,
            ∑ Rs : Fin N → BitString ℓ, (q Rs).toReal *
              (∑ p, (μ p).toReal *
                (if p.2 (p.1 (u x Rs)) (v i Rs) ≠ x i then (1 : ℝ) else 0))
        ≤ ∑ _x : BitString ℓ, ∑ _i : Fin ℓ, (δ + τ) :=
          sum_le_sum fun x _ => sum_le_sum fun i _ =>
            jks_pointwise_error_le hN hgap hhoeff μ hμ x i
      _ = (δ + τ) * ℓ * 2 ^ ℓ := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ ≤ (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ := by
          have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) * 2 ^ ℓ := by positivity
          nlinarith
  obtain ⟨Rs, hRs⟩ := exists_le_sum_pmf_mul q _ havg
  obtain ⟨p, hp⟩ := exists_le_sum_pmf_mul μ _ hRs
  simpa only [ℓ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    oneWay_index_lower_bound_exp hη0 hη (fun x => p.1 (u x Rs)) (fun m i => p.2 m (v i Rs)) hp

private theorem jks_one_third_hoeffding_le {N r : ℕ} (h72 : 72 * (2 * r + 1) ≤ N) :
    Real.sqrt N ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) ∧
    Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N) ^ 2 / N) ≤
      1 / 81 := by
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have h3sqrt : 3 * Real.sqrt N ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (3 * Real.sqrt N * (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)))) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have h1 : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hNR.le
      have h2 : (Real.sqrt (2 * (2 * r + 1 : ℝ))) ^ 2 = 2 * (2 * r + 1 : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h72R : 72 * (2 * r + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h72
      calc (3 * Real.sqrt N * (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)))) ^ 2
          = 36 * (Real.sqrt N) ^ 2 * (Real.sqrt (2 * (2 * r + 1 : ℝ))) ^ 2 := by ring
        _ = 72 * (2 * r + 1 : ℝ) * (N : ℝ) := by
            rw [h1, h2]
            ring
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h72R hNR.le
        _ = (N : ℝ) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg N, Real.sqrt_nonneg (2 * (2 * r + 1 : ℝ))]
  refine ⟨by linarith [Real.sqrt_nonneg N], ?_⟩
  have hdiff : 2 * Real.sqrt N ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N := by
    linarith
  have hsq : 4 * (N : ℝ) ≤ (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N) ^ 2 := by
    have h1 : (2 * Real.sqrt N) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hNR.le]
      norm_num
    nlinarith [Real.sqrt_nonneg N]
  have hexp_le : -2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N) ^ 2 / N ≤ -8 := by
    rw [div_le_iff₀ hNR]
    linarith
  have he8 : (81 : ℝ) ≤ Real.exp 8 := by
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc (81 : ℝ) = 3 ^ 4 := by norm_num
      _ ≤ (Real.exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
      _ = Real.exp 8 := by
          rw [← Real.exp_natCast_mul]
          norm_num
  have hinv : Real.exp (-8) ≤ 1 / 81 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he8
  exact (Real.exp_le_exp.2 hexp_le).trans hinv

/-- **Jayram–Kumar–Sivakumar `Ω(N)` one-way Gap-Hamming Distance bound at error `1 / 3`**
[JayramKumarSivakumar2008]: any public-coin one-way `b`-bit solver for `GHD_N` with gap `√N` and
error at most `1 / 3` satisfies `N ≤ 7056 * b + 21312`. -/
theorem oneWay_gapHamming_lower_bound_one_third {N b : ℕ}
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (hμ : SolvesOneWayGapHamming μ (Real.sqrt N) (1 / 3)) :
    N ≤ 7056 * b + 21312 := by
  by_cases hN72 : N < 72
  · omega
  push Not at hN72
  set r := (N / 72 - 1) / 2
  set ℓ := 2 * r + 1
  have h72ℓ : 72 * ℓ ≤ N := by omega
  have hN_hi : N ≤ 72 * (ℓ + 2) := by omega
  have hNpos : 0 < N := by omega
  obtain ⟨hgap, hhoeff⟩ := jks_one_third_hoeffding_le (N := N) (r := r) h72ℓ
  have hbound := oneWay_gapHamming_lower_bound (r := r) (δ := 1 / 3) (τ := 1 / 81) (η := 1 / 14)
    hNpos (by norm_num) (by norm_num) hgap hhoeff μ hμ
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h7le : (7 : ℝ) ≤ Real.exp 3 := by
    calc (7 : ℝ) ≤ 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2le 3
      _ = Real.exp 3 := by
          rw [← Real.exp_natCast_mul]
          norm_num
  have h2b : (2 : ℝ) ^ b ≤ Real.exp (b : ℝ) := by
    calc (2 : ℝ) ^ b ≤ (Real.exp 1) ^ b := pow_le_pow_left₀ (by norm_num) h2le b
      _ = Real.exp (b : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have hℓcast : (ℓ : ℝ) = 2 * (r : ℝ) + 1 := by
    simp only [ℓ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hexp_all : Real.exp ((ℓ : ℝ) / 98) ≤ Real.exp ((b : ℝ) + 3) := by
    have hsimp : 2 * (1 / 14 : ℝ) ^ 2 * (2 * (r : ℝ) + 1) = (ℓ : ℝ) / 98 := by
      rw [← hℓcast]
      ring
    have h1 : Real.exp ((ℓ : ℝ) / 98) ≤ 7 * (2 : ℝ) ^ b := by
      rw [hsimp] at hbound
      linarith
    calc Real.exp ((ℓ : ℝ) / 98)
        ≤ 7 * (2 : ℝ) ^ b := h1
      _ ≤ Real.exp 3 * Real.exp (b : ℝ) :=
          mul_le_mul h7le h2b (by positivity) (by positivity)
      _ = Real.exp ((b : ℝ) + 3) := by
          rw [← Real.exp_add]
          ring_nf
  have hℓ_le_R : (ℓ : ℝ) ≤ 98 * ((b : ℝ) + 3) := by
    have := Real.exp_le_exp.1 hexp_all
    linarith
  have hℓ_le : ℓ ≤ 98 * (b + 3) := by exact_mod_cast hℓ_le_R
  omega

/-! ### Part 3: Woodruff's reduction from `GHD_N` to `F₀` and all `F_k` (`k ≠ 1`) -/

/-- **Woodruff's threshold separation on concatenated graph streams** [Woodruff2004]: for `k ≠ 1`,
`0 ≤ ε < 1`, and `3 * ε * N < 2 * (1 - ε) * g`, any `(1 ± ε)`-approximation `ans` to
`freqMoment k (graphStream u ++ graphStream v)` separates `hammingDist u v ≤ N / 2 - g` (accepted
as `true`) from `N / 2 + g ≤ hammingDist u v` (rejected as `false`) around `(3 / 2) * N` (`k = 0`)
or `((2 ^ k + 2) / 2) * N` (`k ≥ 2`). -/
theorem freqMoment_graphStream_sep {N k : ℕ} {ε g : ℝ} (hk : k ≠ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hgap : 3 * ε * N < 2 * (1 - ε) * g) (u v : BitString N) (ans : ℝ)
    (hans : |ans - freqMoment k (graphStream u ++ graphStream v)| ≤
      ε * freqMoment k (graphStream u ++ graphStream v)) :
    let thresh : ℝ := if k = 0 then (3 / 2 : ℝ) * N else ((2 ^ k + 2 : ℝ) / 2) * N
    let accept : ℝ → Bool := fun a =>
      if k = 0 then decide (a ≤ thresh) else decide (thresh ≤ a)
    ((hammingDist u v : ℝ) ≤ (N : ℝ) / 2 - g → accept ans = true) ∧
    ((N : ℝ) / 2 + g ≤ (hammingDist u v : ℝ) → accept ans = false) := by
  intro thresh accept
  have hsum_eqR : (#{i : Fin N | u i = v i} : ℝ) + (hammingDist u v : ℝ) = (N : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using card_filter_eq_add_hammingDist u v :
      #{i : Fin N | u i = v i} + hammingDist u v = N)
  have hfmR : (freqMoment k (graphStream u ++ graphStream v) : ℝ) =
      (2 : ℝ) ^ k * ((N : ℝ) - (hammingDist u v : ℝ)) + 2 * (hammingDist u v : ℝ) := by
    rw [freqMoment_graphStream_append_eq k u v, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [show (#{i : Fin N | u i = v i} : ℝ) = (N : ℝ) - (hammingDist u v : ℝ) by linarith]
  have hlo : (1 - ε) * (freqMoment k (graphStream u ++ graphStream v) : ℝ) ≤ ans := by
    linarith [(abs_le.1 hans).1]
  have hhi : ans ≤ (1 + ε) * (freqMoment k (graphStream u ++ graphStream v) : ℝ) := by
    linarith [(abs_le.1 hans).2]
  have hgpos : 0 < g := by
    have : 0 ≤ 3 * ε * (N : ℝ) := by positivity
    nlinarith
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hf0 : (freqMoment 0 (graphStream u ++ graphStream v) : ℝ) =
        (N : ℝ) + (hammingDist u v : ℝ) := by
      rw [hfmR]
      ring
    rw [hf0] at hlo hhi
    have hεg : (1 - ε) * g ≤ (1 + ε) * g := by nlinarith
    refine ⟨fun hsmall => ?_, fun hbig => ?_⟩
    · simp only [accept, thresh, ↓reduceIte, decide_eq_true_eq]
      nlinarith
    · simp only [accept, thresh, ↓reduceIte, decide_eq_false_iff_not, not_le]
      nlinarith
  · have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hsep_k : ε * (((2 : ℝ) ^ k + 2) / 2 * (N : ℝ)) <
        (1 - ε) * (((2 : ℝ) ^ k - 2) * g) := by
      have h1 : ε * (((2 : ℝ) ^ k + 2) / 2 * (N : ℝ)) ≤
          ((2 : ℝ) ^ k - 2) / 2 * (3 * ε * (N : ℝ)) := by
        have : 0 ≤ ε * (N : ℝ) := by positivity
        nlinarith
      have h2 := mul_lt_mul_of_pos_left hgap (show (0 : ℝ) < ((2 : ℝ) ^ k - 2) / 2 by linarith)
      linarith
    have hεgk : (1 - ε) * (((2 : ℝ) ^ k - 2) * g) ≤ (1 + ε) * (((2 : ℝ) ^ k - 2) * g) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hgpos.le)
    have hk0 : k ≠ 0 := hkpos.ne'
    refine ⟨fun hsmall => ?_, fun hbig => ?_⟩
    · simp only [accept, thresh, hk0, ↓reduceIte, decide_eq_true_eq]
      have hfk_ge : ((2 : ℝ) ^ k + 2) / 2 * (N : ℝ) + ((2 : ℝ) ^ k - 2) * g ≤
          (freqMoment k (graphStream u ++ graphStream v) : ℝ) := by
        rw [hfmR]
        nlinarith
      nlinarith
    · simp only [accept, thresh, hk0, ↓reduceIte, decide_eq_false_iff_not, not_le]
      have hfk_le : (freqMoment k (graphStream u ++ graphStream v) : ℝ) ≤
          ((2 : ℝ) ^ k + 2) / 2 * (N : ℝ) - ((2 : ℝ) ^ k - 2) * g := by
        rw [hfmR]
        nlinarith
      nlinarith

/-- **Woodruff's `GHD_N → F_k` reduction** [Woodruff2004]: any randomized one-pass streaming
algorithm over `Fin N × Bool` that `(1 ± ε)`-approximates `F_k` (`k ≠ 1`, `0 ≤ ε < 1`) with error
at most `δ` on streams of length at most `2 * N` and uses at most `b` bits of memory on streams of
length at most `N` yields a public-coin one-way `b`-bit solver for `GHD_N` with gap `g` and error
at most `δ`, whenever `3 * ε * N < 2 * (1 - ε) * g`. -/
theorem solvesOneWayGapHamming_of_solves_freqMoment {σ : Type*} {N b k : ℕ} {ε g δ : ℝ}
    (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hgap : 3 * ε * N < 2 * (1 - ε) * g)
    (μ : Randomized σ (Fin N × Bool) ℝ)
    (hμ : μ.Solves δ (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) (2 * N))
    (hspace : μ.SpaceLE N b) :
    ∃ ν : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)),
      SolvesOneWayGapHamming ν g δ := by
  classical
  let thresh : ℝ := if k = 0 then (3 / 2 : ℝ) * N else ((2 ^ k + 2 : ℝ) / 2) * N
  let accept : ℝ → Bool := fun ans =>
    if k = 0 then decide (ans ≤ thresh) else decide (thresh ≤ ans)
  let toOneWay : Algorithm σ (Fin N × Bool) ℝ →
      (BitString N → BitString b) × (BitString b → BitString N → Bool) := fun A =>
    if hA : A.SpaceLE N b then
      let enc := Classical.choose hA
      haveI : Nonempty σ := ⟨A.init⟩
      (fun u => enc (A.state (graphStream u)),
       fun m v => accept (A.output (A.stateFrom (Function.invFunOn enc (A.reachable N) m)
         (graphStream v))))
    else
      (fun _ _ => false, fun _ _ => false)
  have hsim : ∀ A ∈ μ.support, ∀ u v : BitString N,
      (toOneWay A).2 ((toOneWay A).1 u) v = accept (A.run (graphStream u ++ graphStream v)) := by
    intro A hA u v
    have hsp : A.SpaceLE N b := hspace A hA
    simp only [toOneWay, dite_eq_left hsp]
    have : Nonempty σ := ⟨A.init⟩
    have henc : Set.InjOn (Classical.choose hsp) (A.reachable N) := Classical.choose_spec hsp
    have hmem : A.state (graphStream u) ∈ A.reachable N :=
      A.state_mem_reachable (length_graphStream u).le
    rw [henc.leftInvOn_invFunOn hmem, Algorithm.run, Algorithm.state_append]
  have hprob_le : ∀ (u v : BitString N) (target : Bool),
      (∀ ans : ℝ, |ans - freqMoment k (graphStream u ++ graphStream v)| ≤
        ε * freqMoment k (graphStream u ++ graphStream v) → accept ans = target) →
      ((μ.map toOneWay).toOuterMeasure {p | p.2 (p.1 u) v ≠ target}).toReal ≤ δ := by
    intro u v target htarget
    have hlen : (graphStream u ++ graphStream v).length ≤ 2 * N := by
      simp only [List.length_append, length_graphStream]
      omega
    refine le_trans ?_ (hμ (graphStream u ++ graphStream v) hlen)
    rw [PMF.toOuterMeasure_map_apply, Randomized.errorProb]
    refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : A ∈ μ.support
    · by_cases hmem : A ∈ toOneWay ⁻¹' {p | p.2 (p.1 u) v ≠ target}
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem]
        intro hgood
        exact hmem ((hsim A hA u v).trans (htarget (A.run _) hgood))
      · rw [Set.indicator_of_notMem hmem]
        exact zero_le
    · have h0 : μ A = 0 := by rwa [PMF.mem_support_iff, not_not] at hA
      simp only [Set.indicator, h0, ite_self, le_refl]
  exact ⟨μ.map toOneWay,
    fun u v hsmall => hprob_le u v true fun ans hans =>
      (freqMoment_graphStream_sep hk hε0 hε1 hgap u v ans hans).1 hsmall,
    fun u v hbig => hprob_le u v false fun ans hans =>
      (freqMoment_graphStream_sep hk hε0 hε1 hgap u v ans hans).2 hbig⟩

/-- When `0 < N`, `0 ≤ ε`, and `9 * ε ^ 2 * N < 1`, we automatically have `ε < 1` and the
Woodruff gap-separation condition `3 * ε * N < 2 * (1 - ε) * √N` at gap `g = √N`. -/
theorem gap_sep_of_nine_mul_sq_lt_one {N : ℕ} {ε : ℝ}
    (hNpos : 0 < N) (hε0 : 0 ≤ ε) (hNε : 9 * ε ^ 2 * N < 1) :
    ε < 1 ∧ 3 * ε * N < 2 * (1 - ε) * Real.sqrt N := by
  have hNR : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hNpos
  have h9ε2 : 9 * ε ^ 2 < 1 := by nlinarith [sq_nonneg ε]
  have hε_lt : ε < 1 / 3 := by nlinarith
  have h1 : 3 * ε * (N : ℝ) < Real.sqrt N := by
    have hsq : (3 * ε * (N : ℝ)) ^ 2 < (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      have : (3 * ε * (N : ℝ)) ^ 2 = (9 * ε ^ 2 * (N : ℝ)) * (N : ℝ) := by ring
      rw [this]
      nlinarith
    nlinarith [Real.sqrt_nonneg N]
  exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg N]⟩

private theorem le_of_approx_freqMoment_one_third {σ : Type*} {N b k : ℕ} {ε : ℝ}
    (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hNε : 9 * ε ^ 2 * N < 1)
    (μ : Randomized σ (Fin N × Bool) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) (2 * N))
    (hspace : μ.SpaceLE N b) :
    N ≤ 7056 * b + 21312 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · omega
  obtain ⟨hε1, hsep⟩ := gap_sep_of_nine_mul_sq_lt_one hNpos hε0 hNε
  obtain ⟨ν, hν⟩ :=
    solvesOneWayGapHamming_of_solves_freqMoment hk hε0 hε1 hsep μ hμ hspace
  exact oneWay_gapHamming_lower_bound_one_third ν hν

/-- Embed `Fin N × Bool` into `Fin M` whenever `2 * N ≤ M`. -/
def pairBoolEmbedding {N M : ℕ} (hNM : 2 * N ≤ M) : Fin N × Bool ↪ Fin M where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
  inj' := by
    rintro ⟨⟨a, ha⟩, ba⟩ ⟨⟨c, hc⟩, bc⟩ h
    simp only [Fin.mk.injEq] at h
    cases ba <;> cases bc <;> simp_all <;> omega

/-- **Woodruff's `Ω(N)` space lower bound over `Fin M` at error `1 / 3`**
[Woodruff2004][JayramKumarSivakumar2008]: for any `k ≠ 1`, `0 ≤ ε`, and `N` with `2 * N ≤ M` and
`9 * ε ^ 2 * N < 1`, any one-pass randomized streaming algorithm over `Fin M` that
`(1 ± ε)`-approximates `F_k` with error at most `1 / 3` on streams of length at most `2 * N` and
uses at most `b` bits of memory on streams of length at most `N` satisfies
`N ≤ 7056 * b + 21312`. -/
theorem le_of_approx_freqMoment_fin_one_third {σ : Type*} {M N b k : ℕ} {ε : ℝ}
    (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hNM : 2 * N ≤ M)
    (hNε : 9 * ε ^ 2 * N < 1) (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) (2 * N))
    (hspace : μ.SpaceLE N b) :
    N ≤ 7056 * b + 21312 := by
  let e := pairBoolEmbedding hNM
  let μ' : Randomized σ (Fin N × Bool) ℝ := μ.map fun A => A.reduce [] e id
  have hμ' : μ'.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s)
      (2 * N) := by
    intro s hs
    have hmap := Randomized.errorProb_map_reduce_le μ [] e id s
      (R := fun t ans => |ans - freqMoment k t| ≤ ε * freqMoment k t)
      (R' := fun t ans => |ans - freqMoment k t| ≤ ε * freqMoment k t)
      (fun ans ht => by simpa only [List.nil_append, id, freqMoment_map e.injective] using ht)
    exact hmap.trans (hμ (s.map e) (by simpa [List.length_map] using hs))
  have hspace' : μ'.SpaceLE N b :=
    Randomized.SpaceLE.map_reduce [] (by simpa only [List.length_nil, Nat.zero_add] using hspace)
      e id
  exact le_of_approx_freqMoment_one_third hk hε0 hNε μ' hμ' hspace'

/-- Floor-scaling step turning a linear lower bound `N ≤ B` for every `N` with `2 * N ≤ M` and
`9 * ε ^ 2 * N < 1` into `1 / (10 * ε ^ 2) ≤ B + 1` whenever `1 / (5 * ε ^ 2) ≤ M`. -/
theorem inv_sq_le_of_floor_bound {M B : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (hbound : ∀ N : ℕ, 2 * N ≤ M → 9 * ε ^ 2 * (N : ℝ) < 1 → N ≤ B) :
    1 / (10 * ε ^ 2) ≤ (B : ℝ) + 1 := by
  set N := ⌊1 / (10 * ε ^ 2)⌋₊
  have hN_le : (N : ℝ) ≤ 1 / (10 * ε ^ 2) := Nat.floor_le (by positivity)
  have h2NM : 2 * N ≤ M := by
    have hdiv : 2 * (1 / (10 * ε ^ 2)) = 1 / (5 * ε ^ 2) := by ring
    cast_linarith
  have hNε : 9 * ε ^ 2 * (N : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left hN_le (by positivity)).trans_lt (by
      field_simp
      norm_num)
  cast_linarith [hbound N h2NM hNε, Nat.lt_floor_add_one (1 / (10 * ε ^ 2))]

/-- **Woodruff's `Ω(ε⁻²)` space lower bound for all frequency moments `F_k` (`k ≠ 1`)**
[Woodruff2004][JayramKumarSivakumar2008]: over any universe `Fin M` of size `M ≥ 1 / (5 * ε ^ 2)`
(`0 < ε`), any one-pass randomized streaming algorithm `(1 ± ε)`-approximating `F_k` (`k ≠ 1`) with
error at most `1 / 3` on streams of length at most `M` and using at most `b` bits of memory on
streams of length at most `M / 2` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`. -/
theorem inv_sq_le_of_approx_freqMoment_one_third {σ : Type*} {M b k : ℕ} {ε : ℝ}
    (hk : k ≠ 1) (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) M)
    (hspace : μ.SpaceLE (M / 2) b) :
    1 / (10 * ε ^ 2) ≤ 7056 * (b : ℝ) + 21313 := by
  have h := inv_sq_le_of_floor_bound hε0 hM fun N h2NM hNε =>
    le_of_approx_freqMoment_fin_one_third hk hε0.le h2NM hNε μ
      (hμ.mono le_rfl h2NM) (hspace.mono (by omega))
  cast_linarith [h]

/-- **Woodruff's `Ω(ε⁻²)` space lower bound for distinct elements (`F₀`)**
[Woodruff2004][JayramKumarSivakumar2008]: stated directly in terms of `s.toFinset.card`. Over any
universe `Fin M` of size `M ≥ 1 / (5 * ε ^ 2)` (`0 < ε`), any one-pass randomized streaming
algorithm `(1 ± ε)`-approximating the number of distinct elements `s.toFinset.card` with error at
most `1 / 3` on streams of length at most `M` and using at most `b` bits of memory on streams of
length at most `M / 2` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`. -/
theorem inv_sq_le_of_approx_distinctElements_one_third {σ : Type*} {M b : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s ans => |ans - s.toFinset.card| ≤ ε * s.toFinset.card) M)
    (hspace : μ.SpaceLE (M / 2) b) :
    1 / (10 * ε ^ 2) ≤ 7056 * (b : ℝ) + 21313 :=
  inv_sq_le_of_approx_freqMoment_one_third (k := 0) (by decide) hε0 hM μ
    (by simpa only [freqMoment_zero] using hμ) hspace

end Cslib.Streaming
