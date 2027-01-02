/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Nondeterministic.ExtendedFormulation.Matching.Partition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Communication.Nondeterministic.ExtendedFormulation.Matching.BadPairs

/-!
# Measure-increase inequality and dual weight matrix bounds

Matching-specific intermediate measure-increase inequality, dual hyperplane weight matrix `W`,
odd-cut slack inner-product identity, and `k = 501` rectangle weight upper bound for the
exponential extension-complexity lower bound on the matching polytope, following the arguments in
T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
(2017), `arXiv:1311.2369v4`, Section 2 (pp. 7-8), Section 3 (p. 8), and Section 3.3 (p. 12)
(cited as source passages for the arguments).

Domain and parameter scope differences relative to the source passages:

* **Bare `k : ℕ` and `7 ≤ k` (`exists_delta_m0_mu_three_le`):** quantifies over bare `k : ℕ`,
  with oddness and `7 ≤ k` enforced via `P : RothvossParams` when `P.k = k` (strengthening the
  source's `k ≥ 3` on pp. 7-8 because `k = 3` degenerates and `k = 5` admits partition-respecting
  cuts with `|U ∩ C| = 1`, while still admitting `k = 501`; non-admissible `k` hold vacuously).
* **Finite support-restricted weight matrix (`rothvossWeight`,
  `exists_delta_m0_sum_rothvossWeight_rect_le`):** sets `rothvossWeight` to `0` on `Q_1` (where
  `oddCutSlack = 0`) and restricts rectangles to the support `oddCutSlack ≠ 0`, avoiding the
  extended-real `-∞` entries used in Rothvoss v4 (Section 2, pp. 7-8).
* **Block-parameter exponent (`2 ^ (-δ * m)`):** states exponential decay in the odd block count
  `m` (where `n = 1494 * m + 1002`), leaving the linear `m`-to-`n` reparametrization and
  hyperplane-separation assembly to the concluding matching-polytope theorem module.

## Main definitions

* `rothvoss501Params`: Rothvoss parameter bundle at `k = 501` for any odd `m`.
* `rothvossWeight`: dual weight matrix `W` on odd cuts and perfect matchings, assigning
  `1 / |Q_3|` on `Q_3`, `-1 / ((k - 1) * |Q_k|)` on `Q_k`, and `0` elsewhere.

## Main results

* `exists_delta_m0_mu_three_le`: for bare `k : ℕ`, there exist `δ > 0` and `m₀ : ℕ` such that for
  all `P` with `P.k = k` and `m₀ ≤ P.m` and every rectangle `R` with `μ_1(R) = 0`,
  `μ_3(R) ≤ (400 / k^2) * μ_k(R) + 2 ^ (-δ * m)` (source passages: Section 3, Lemma 7, p. 8 and
  Section 3.3, p. 12).
* `sum_rothvossWeight_mul_oddCutSlack`:
  `∑ U, ∑ M, rothvossWeight P U M * oddCutSlack ℝ (Fin P.n) U M = 1` (source passage: Section 2,
  Eq. (2), p. 8).
* `exists_delta_m0_mu_three_sub_div_le`, `exists_delta_m0_sum_rothvossWeight_rect_le`: at
  `k = 501`, `μ_3(R) - μ_501(R) / 500 ≤ 2 ^ (-δ * m)` whenever `μ_1(R) = 0`, and every rectangle
  `(rows, cols)` disjoint from the zeros of `oddCutSlack ℝ (Fin n)` has `rothvossWeight` sum at
  most `2 ^ (-δ * m)` for all sufficiently large odd `m` (source passages: Section 2, Lemma 6,
  p. 8 and Section 3, p. 8).

## References

* T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
  (2017), `arXiv:1311.2369v4`, Section 2 (pp. 7-8), Section 3 (p. 8), and Section 3.3 (p. 12)
  (source passages for the arguments).
* Builds on `BadPairs.lean`, `GoodPairs.lean`, `Sampling.lean`, `Partition.lean`, and
  `Polytope.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching

section MeasureIncrease

/-- Matching-specific intermediate measure-increase bound: for any bare `k : ℕ`, there exist
`δ > 0` and `m₀ : ℕ` such that for all `P : RothvossParams` with `P.k = k` and `m₀ ≤ P.m` and
every rectangle `R` with `μ_1(R) = 0`, `μ_3(R) ≤ (400 / k^2) * μ_k(R) + 2 ^ (-δ * m)`, following
the good/small/bad decomposition argument in Rothvoss v4 (Section 3, Lemma 7, p. 8 and
Section 3.3, p. 12; generalized here to bare `k : ℕ` with oddness and `7 ≤ k` carried in
`RothvossParams`). -/
theorem exists_delta_m0_mu_three_le (k : ℕ) :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ (P : RothvossParams), P.k = k → m₀ ≤ P.m →
      ∀ R : MatchingRectangle P, mu P 1 R = 0 →
        mu P 3 R ≤ (400 / (k : ℝ) ^ 2) * mu P k R + (2 : ℝ) ^ (-δ * (P.m : ℝ)) := by
  obtain ⟨δ₁, hδ₁, m₁, hbad⟩ :=
    exists_delta_m0_bad_pair_expectation_le k (ε := 1 / 8) (by norm_num)
  refine ⟨δ₁ / 2, half_pos hδ₁, max m₁ (Nat.ceil (2 / δ₁) + 1), fun P hk hm R hR => ?_⟩
  have hsplit := mu_three_le_good_add_small_add_bad R (1 / 8) δ₁
  have hgood := good_pair_expectation_le hR (ε := 1 / 8) le_rfl
  rw [hk] at hgood
  have hsmall := small_pair_expectation_le R δ₁
  have hbad' := hbad P hk ((le_max_left _ _).trans hm) R
  have hcoeff : (1600 / 7 : ℝ) / (k : ℝ) ^ 2 * mu P k R ≤ (400 / (k : ℝ) ^ 2) * mu P k R := by
    refine mul_le_mul_of_nonneg_right ?_ (mu_nonneg k R)
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hm_ge : (2 : ℝ) / δ₁ ≤ (P.m : ℝ) := by
    have h1 : (Nat.ceil (2 / δ₁) : ℝ) ≤ (P.m : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right m₁ _).trans hm)
    exact (Nat.le_ceil _).trans h1
  have hexp : (1 : ℝ) ≤ (δ₁ / 2) * (P.m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm_ge (half_pos hδ₁).le
    rwa [show δ₁ / 2 * (2 / δ₁) = 1 by field_simp] at h
  have hpow : (8 / 7 : ℝ) * (2 : ℝ) ^ (-δ₁ * (P.m : ℝ)) ≤
      (2 : ℝ) ^ (-(δ₁ / 2) * (P.m : ℝ)) := by
    have h2 : (8 / 7 : ℝ) ≤ (2 : ℝ) ^ ((δ₁ / 2) * (P.m : ℝ)) :=
      (by norm_num : (8 / 7 : ℝ) ≤ 2).trans <|
        (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
    calc (8 / 7 : ℝ) * (2 : ℝ) ^ (-δ₁ * (P.m : ℝ))
        ≤ (2 : ℝ) ^ ((δ₁ / 2) * (P.m : ℝ)) * (2 : ℝ) ^ (-δ₁ * (P.m : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
      _ = (2 : ℝ) ^ ((δ₁ / 2) * (P.m : ℝ) + -δ₁ * (P.m : ℝ)) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ (-(δ₁ / 2) * (P.m : ℝ)) := by ring_nf
  have hlin : mu P 3 R ≤ (1600 / 7 : ℝ) / (k : ℝ) ^ 2 * mu P k R +
      (8 / 7 : ℝ) * (2 : ℝ) ^ (-δ₁ * (P.m : ℝ)) := by
    have h78 : (7 / 8 : ℝ) * mu P 3 R ≤
        (200 / (k : ℝ) ^ 2) * mu P k R + (2 : ℝ) ^ (-δ₁ * (P.m : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h78 (by norm_num : (0 : ℝ) ≤ 8 / 7)
    linarith [show (8 / 7 : ℝ) * ((200 / (k : ℝ) ^ 2) * mu P k R + (2 : ℝ) ^ (-δ₁ * (P.m : ℝ))) =
      (1600 / 7 : ℝ) / (k : ℝ) ^ 2 * mu P k R + (8 / 7 : ℝ) * (2 : ℝ) ^ (-δ₁ * (P.m : ℝ)) by ring]
  linarith

end MeasureIncrease

section Rothvoss501

/-- Rothvoss parameter bundle at `k = 501` for any odd `m` (source passages: Rothvoss v4,
Section 2, p. 8 and Section 3, p. 8). -/
def rothvoss501Params (m : ℕ) (hm : Odd m) : RothvossParams :=
  ⟨501, m, ⟨250, rfl⟩, by decide, hm⟩

/-- The cut parameter `k` of `rothvoss501Params m hm` is `501`. -/
@[simp, scoped grind =]
theorem rothvoss501Params_k (m : ℕ) (hm : Odd m) : (rothvoss501Params m hm).k = 501 := by rfl

/-- The block parameter `m` of `rothvoss501Params m hm` is `m`. -/
@[simp, scoped grind =]
theorem rothvoss501Params_m (m : ℕ) (hm : Odd m) : (rothvoss501Params m hm).m = m := by rfl

/-- The vertex count of `rothvoss501Params m hm` is `1494 * m + 1002`. -/
@[simp, scoped grind =]
theorem rothvoss501Params_n (m : ℕ) (hm : Odd m) :
    (rothvoss501Params m hm).n = 1494 * m + 1002 := by
  simp only [RothvossParams.n_eq, rothvoss501Params]
  ring

/-- The cut size `t` of `rothvoss501Params m hm` is `((m + 1) / 2) * 498 + 3`. -/
@[simp, scoped grind =]
theorem rothvoss501Params_t (m : ℕ) (hm : Odd m) :
    (rothvoss501Params m hm).t = ((m + 1) / 2) * 498 + 3 := by
  simp [RothvossParams.t_eq, rothvoss501Params]

end Rothvoss501

section RothvossWeight

variable (P : RothvossParams)

private theorem disjoint_qSet_three_qSet_k : Disjoint (QSet P 3) (QSet P P.k) :=
  Finset.disjoint_left.2 fun _ h3 hk => by
    have h1 := (mem_qSet_iff.1 h3).2.2
    have h2 := (mem_qSet_iff.1 hk).2.2
    have := P.hk_ge
    omega

open scoped Classical in
/-- Dual hyperplane weight matrix `W` on odd cuts and perfect matchings, assigning `1 / |Q_3|` on
`Q_3`, `-1 / ((k - 1) * |Q_k|)` on `Q_k`, and `0` elsewhere (following the finite support-restricted
form of Rothvoss v4, Section 2, p. 7, avoiding extended-real `-∞` entries on `Q_1`). -/
noncomputable def rothvossWeight :
    Matrix {U : Finset (Fin P.n) // Odd U.card}
      {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M} ℝ :=
  Matrix.of fun U M =>
    if (U.val, M.val) ∈ QSet P 3 then (1 : ℝ) / ((QSet P 3).card : ℝ)
    else if (U.val, M.val) ∈ QSet P P.k then
      -(1 : ℝ) / (((P.k - 1 : ℕ) : ℝ) * ((QSet P P.k).card : ℝ))
    else 0

variable {P}

/-- Entry evaluation of `rothvossWeight P` on `QSet P 3`. -/
@[simp, scoped grind =]
theorem rothvossWeight_of_mem_qSet_three {U : {U : Finset (Fin P.n) // Odd U.card}}
    {M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}}
    (h : (U.val, M.val) ∈ QSet P 3) :
    rothvossWeight P U M = (1 : ℝ) / ((QSet P 3).card : ℝ) := by
  simp only [rothvossWeight, Matrix.of_apply, h, ↓reduceIte]

/-- Entry evaluation of `rothvossWeight P` on `QSet P P.k`. -/
@[simp, scoped grind =]
theorem rothvossWeight_of_mem_qSet_k {U : {U : Finset (Fin P.n) // Odd U.card}}
    {M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}}
    (h : (U.val, M.val) ∈ QSet P P.k) :
    rothvossWeight P U M = -(1 : ℝ) / (((P.k - 1 : ℕ) : ℝ) * ((QSet P P.k).card : ℝ)) := by
  have h3 : (U.val, M.val) ∉ QSet P 3 := Finset.disjoint_right.1 (disjoint_qSet_three_qSet_k P) h
  simp only [rothvossWeight, Matrix.of_apply, h3, h, ↓reduceIte]

/-- Entry evaluation of `rothvossWeight P` outside `QSet P 3 ∪ QSet P P.k`. -/
@[simp, scoped grind =]
theorem rothvossWeight_of_notMem {U : {U : Finset (Fin P.n) // Odd U.card}}
    {M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}}
    (h3 : (U.val, M.val) ∉ QSet P 3) (hk : (U.val, M.val) ∉ QSet P P.k) :
    rothvossWeight P U M = 0 := by
  simp only [rothvossWeight, Matrix.of_apply, h3, hk, ↓reduceIte]

open scoped Classical in
private theorem sum_subtype_pair_ite_qSet (P : RothvossParams) (ℓ : ℕ)
    (f : Finset (Fin P.n) → Finset (CompleteEdge (Fin P.n)) → ℝ) :
    (∑ U : {U : Finset (Fin P.n) // Odd U.card},
      ∑ M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M},
        if (U.val, M.val) ∈ QSet P ℓ then f U.val M.val else 0) =
      ∑ p ∈ QSet P ℓ, f p.1 p.2 := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_nbij (fun p => (p.1.val, p.2.val))
    (fun _ hp => (Finset.mem_filter.1 hp).2)
    (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun q hq => ⟨(⟨q.1, odd_card_of_mem_uall (mem_qSet_iff.1 hq).1⟩,
        ⟨q.2, mem_mall_iff.1 (mem_qSet_iff.1 hq).2.1⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩)
    (fun _ _ => rfl)

open scoped Classical in
/-- Matching-specific intermediate inner-product identity: the Frobenius inner product of
`rothvossWeight P` with the Edmonds odd-cut slack matrix `oddCutSlack ℝ (Fin P.n)` equals `1`,
following Rothvoss v4 (Section 2, Eq. (2), p. 8). -/
theorem sum_rothvossWeight_mul_oddCutSlack (P : RothvossParams) :
    ∑ U : {U : Finset (Fin P.n) // Odd U.card},
      ∑ M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M},
        rothvossWeight P U M * oddCutSlack ℝ (Fin P.n) U M = 1 := by
  have hpoint (U : {U : Finset (Fin P.n) // Odd U.card})
      (M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}) :
      rothvossWeight P U M * oddCutSlack ℝ (Fin P.n) U M =
        (if (U.val, M.val) ∈ QSet P 3 then (1 : ℝ) / ((QSet P 3).card : ℝ) * 2 else 0) +
        (if (U.val, M.val) ∈ QSet P P.k then
          -(1 : ℝ) / (((P.k - 1 : ℕ) : ℝ) * ((QSet P P.k).card : ℝ)) * ((P.k - 1 : ℕ) : ℝ)
        else 0) := by
    by_cases h3 : (U.val, M.val) ∈ QSet P 3
    · have hk : (U.val, M.val) ∉ QSet P P.k :=
        Finset.disjoint_left.1 (disjoint_qSet_three_qSet_k P) h3
      rw [rothvossWeight_of_mem_qSet_three h3, oddCutSlack_apply, (mem_qSet_iff.1 h3).2.2]
      simp only [h3, hk, ↓reduceIte, add_zero]
      norm_num
    · by_cases hk : (U.val, M.val) ∈ QSet P P.k
      · rw [rothvossWeight_of_mem_qSet_k hk, oddCutSlack_apply, (mem_qSet_iff.1 hk).2.2]
        have hk1 : 1 ≤ P.k := le_trans (by decide) P.hk_ge
        simp only [h3, hk, ↓reduceIte, zero_add, Nat.cast_sub hk1, Nat.cast_one]
      · rw [rothvossWeight_of_notMem h3 hk]
        simp only [h3, hk, ↓reduceIte, zero_mul, add_zero]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [sum_subtype_pair_ite_qSet P 3 (fun _ _ => (1 : ℝ) / ((QSet P 3).card : ℝ) * 2),
    sum_subtype_pair_ite_qSet P P.k
      (fun _ _ => -(1 : ℝ) / (((P.k - 1 : ℕ) : ℝ) * ((QSet P P.k).card : ℝ)) * ((P.k - 1 : ℕ) : ℝ)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hQ3_ne : ((QSet P 3).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2
    (qSet_nonempty (P := P) ⟨1, rfl⟩ (le_trans (by decide) (P.hk_ge.trans P.k_le_t))).card_pos.ne'
  have hQk_ne : ((QSet P P.k).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (qSet_nonempty (P := P) P.hk_odd P.k_le_t).card_pos.ne'
  have hk_ne : ((P.k - 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (by decide) P.hk_ge))
  field_simp
  ring

private def rectToMatchingRectangle
    (rows : Finset {U : Finset (Fin P.n) // Odd U.card})
    (cols : Finset {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}) :
    MatchingRectangle P where
  cuts := rows.image Subtype.val
  matchings := cols.image Subtype.val

private theorem val_mem_rectToMatchingRectangle_cuts
    (rows : Finset {U : Finset (Fin P.n) // Odd U.card})
    (cols : Finset {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M})
    (U : {U : Finset (Fin P.n) // Odd U.card}) :
    U.val ∈ (rectToMatchingRectangle rows cols).cuts ↔ U ∈ rows := by
  simp [rectToMatchingRectangle, U.prop]

private theorem val_mem_rectToMatchingRectangle_matchings
    (rows : Finset {U : Finset (Fin P.n) // Odd U.card})
    (cols : Finset {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M})
    (M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}) :
    M.val ∈ (rectToMatchingRectangle rows cols).matchings ↔ M ∈ cols := by
  simp [rectToMatchingRectangle, M.prop]

open scoped Classical in
private theorem sum_rothvossWeight_rect_eq
    (rows : Finset {U : Finset (Fin P.n) // Odd U.card})
    (cols : Finset {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}) :
    ∑ U ∈ rows, ∑ M ∈ cols, rothvossWeight P U M =
      mu P 3 (rectToMatchingRectangle rows cols) -
        mu P P.k (rectToMatchingRectangle rows cols) / ((P.k - 1 : ℕ) : ℝ) := by
  let R := rectToMatchingRectangle rows cols
  have hrect : (∑ U ∈ rows, ∑ M ∈ cols, rothvossWeight P U M) =
      ∑ U : {U : Finset (Fin P.n) // Odd U.card},
        ∑ M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M},
          ((if (U.val, M.val) ∈ QSet P 3 then
              if U.val ∈ R.cuts ∧ M.val ∈ R.matchings then (1 : ℝ) / ((QSet P 3).card : ℝ) else 0
            else 0) +
           (if (U.val, M.val) ∈ QSet P P.k then
              if U.val ∈ R.cuts ∧ M.val ∈ R.matchings then
                -(1 : ℝ) / (((P.k - 1 : ℕ) : ℝ) * ((QSet P P.k).card : ℝ))
              else 0
            else 0)) := by
    symm
    rw [← Finset.sum_subset (Finset.subset_univ rows) (fun U _ hU =>
      Finset.sum_eq_zero fun M _ => by simp [R, val_mem_rectToMatchingRectangle_cuts, hU])]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [← Finset.sum_subset (Finset.subset_univ cols) (fun M _ hM => by
      simp [R, val_mem_rectToMatchingRectangle_matchings, hM])]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hmem : U.val ∈ R.cuts ∧ M.val ∈ R.matchings :=
      ⟨(val_mem_rectToMatchingRectangle_cuts rows cols U).2 hU,
        (val_mem_rectToMatchingRectangle_matchings rows cols M).2 hM⟩
    by_cases h3 : (U.val, M.val) ∈ QSet P 3
    · have hk : (U.val, M.val) ∉ QSet P P.k :=
        Finset.disjoint_left.1 (disjoint_qSet_three_qSet_k P) h3
      simp only [hmem, and_self, h3, hk, ↓reduceIte, add_zero, rothvossWeight_of_mem_qSet_three]
    · by_cases hk : (U.val, M.val) ∈ QSet P P.k
      · simp only [hmem, and_self, h3, hk, ↓reduceIte, zero_add, rothvossWeight_of_mem_qSet_k]
      · simp only [h3, hk, ↓reduceIte, add_zero, rothvossWeight_of_notMem h3 hk]
  rw [hrect]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_subtype_pair_ite_qSet P 3 (fun U M =>
      if U ∈ R.cuts ∧ M ∈ R.matchings then (1 : ℝ) / ((QSet P 3).card : ℝ) else 0),
    sum_subtype_pair_ite_qSet P P.k (fun U M =>
      if U ∈ R.cuts ∧ M ∈ R.matchings then
        -(1 : ℝ) / (((P.k - 1 : ℕ) : ℝ) * ((QSet P P.k).card : ℝ)) else 0),
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mu_eq, mu_eq]
  ring

private theorem mu_one_rectToMatchingRectangle_eq_zero
    {rows : Finset {U : Finset (Fin P.n) // Odd U.card}}
    {cols : Finset {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}}
    (hsupp : ∀ U ∈ rows, ∀ M ∈ cols, oddCutSlack ℝ (Fin P.n) U M ≠ 0) :
    mu P 1 (rectToMatchingRectangle rows cols) = 0 := by
  rw [mu_eq_zero_iff]
  intro U M hUM ⟨hU, hM⟩
  obtain ⟨U', hU'r, hU'eq⟩ := Finset.mem_image.1 hU
  obtain ⟨M', hM'c, hM'eq⟩ := Finset.mem_image.1 hM
  refine hsupp U' hU'r M' hM'c ?_
  rw [oddCutSlack_apply, hU'eq, hM'eq, (mem_qSet_iff.1 hUM).2.2]
  norm_num

end RothvossWeight

section WeightBound501

/-- Matching-specific intermediate `k = 501` measure-difference bound: there exist `δ > 0` and
`m₀ : ℕ` such that for all odd `m ≥ m₀` and every `R` with `μ_1(R) = 0`,
`μ_3(R) - μ_501(R) / 500 ≤ 2 ^ (-δ * m)`, following the `k = 501` specialization in Rothvoss v4
(Section 2, Lemma 6, p. 8 and Section 3, p. 8; stated here with decay in the odd block count
`m`). -/
theorem exists_delta_m0_mu_three_sub_div_le :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : Odd m), m₀ ≤ m →
      ∀ R : MatchingRectangle (rothvoss501Params m hm),
        mu (rothvoss501Params m hm) 1 R = 0 →
        mu (rothvoss501Params m hm) 3 R -
            mu (rothvoss501Params m hm) 501 R / ((501 - 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (-δ * (m : ℝ)) := by
  obtain ⟨δ, hδ, m₀, h7⟩ := exists_delta_m0_mu_three_le 501
  refine ⟨δ, hδ, m₀, fun m hm hm0 R hR => ?_⟩
  have hle := h7 (rothvoss501Params m hm) rfl hm0 R hR
  rw [rothvoss501Params_m] at hle
  have hterm : (400 / (501 : ℝ) ^ 2) * mu (rothvoss501Params m hm) 501 R ≤
      mu (rothvoss501Params m hm) 501 R / ((501 - 1 : ℕ) : ℝ) := by
    rw [show mu (rothvoss501Params m hm) 501 R / ((501 - 1 : ℕ) : ℝ) =
      (1 / ((501 - 1 : ℕ) : ℝ)) * mu (rothvoss501Params m hm) 501 R by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mu_nonneg 501 R)
  linarith

/-- Matching-specific intermediate `k = 501` support-restricted rectangle weight bound: there exist
`δ > 0` and `m₀ : ℕ` such that for all odd `m ≥ m₀`, every combinatorial rectangle `(rows, cols)`
disjoint from the zero entries of `oddCutSlack ℝ (Fin n)` has `rothvossWeight` sum at most
`2 ^ (-δ * m)`, following Rothvoss v4 (Section 2, Lemma 6, p. 8 and Section 3, p. 8; stated here
using finite support-restricted rectangles and decay in the odd block count `m`). -/
theorem exists_delta_m0_sum_rothvossWeight_rect_le :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : Odd m), m₀ ≤ m →
      ∀ (rows : Finset {U : Finset (Fin (rothvoss501Params m hm).n) // Odd U.card})
        (cols : Finset {M : Finset (CompleteEdge (Fin (rothvoss501Params m hm).n)) //
          IsPerfectMatching M}),
        (∀ U ∈ rows, ∀ M ∈ cols, oddCutSlack ℝ (Fin (rothvoss501Params m hm).n) U M ≠ 0) →
        ∑ U ∈ rows, ∑ M ∈ cols, rothvossWeight (rothvoss501Params m hm) U M ≤
          (2 : ℝ) ^ (-δ * (m : ℝ)) := by
  obtain ⟨δ, hδ, m₀, h6⟩ := exists_delta_m0_mu_three_sub_div_le
  refine ⟨δ, hδ, m₀, fun m hm hm0 rows cols hsupp => ?_⟩
  rw [sum_rothvossWeight_rect_eq]
  exact h6 m hm hm0 (rectToMatchingRectangle rows cols)
    (mu_one_rectToMatchingRectangle_eq_zero hsupp)

end WeightBound501

section Witnesses

/-- Non-vacuity and threshold witness: `k = 501` satisfies `400 / k^2 ≤ 1 / (k - 1)`, while
`k = 7` does not. -/
private example : (400 : ℝ) / (501 : ℝ) ^ 2 ≤ 1 / ((501 - 1 : ℕ) : ℝ) ∧
    ¬ ((400 : ℝ) / (7 : ℝ) ^ 2 ≤ 1 / ((7 - 1 : ℕ) : ℝ)) := by
  norm_num

open scoped Classical in
/-- Non-vacuity witness: the inner-product identity holds on `rothvoss501Params 1 ⟨0, rfl⟩`. -/
private example :
    ∑ U : {U : Finset (Fin (rothvoss501Params 1 ⟨0, rfl⟩).n) // Odd U.card},
      ∑ M : {M : Finset (CompleteEdge (Fin (rothvoss501Params 1 ⟨0, rfl⟩).n)) //
          IsPerfectMatching M},
        rothvossWeight (rothvoss501Params 1 ⟨0, rfl⟩) U M *
          oddCutSlack ℝ (Fin (rothvoss501Params 1 ⟨0, rfl⟩).n) U M = 1 :=
  sum_rothvossWeight_mul_oddCutSlack (rothvoss501Params 1 ⟨0, rfl⟩)

/-- Zero-support boundary witness: `rothvossWeight P` vanishes wherever `oddCutSlack ℝ (Fin P.n)`
vanishes. -/
private example {P : RothvossParams} {U : {U : Finset (Fin P.n) // Odd U.card}}
    {M : {M : Finset (CompleteEdge (Fin P.n)) // IsPerfectMatching M}}
    (h0 : oddCutSlack ℝ (Fin P.n) U M = 0) :
    rothvossWeight P U M = 0 := by
  have h1 : (M.val ∩ cutEdges U.val).card = 1 := by
    simpa [oddCutSlack_apply, sub_eq_zero] using h0
  refine rothvossWeight_of_notMem (fun h3 => ?_) (fun hk => ?_)
  · have h3c : (M.val ∩ cutEdges U.val).card = 3 := (mem_qSet_iff.1 h3).2.2
    omega
  · have hkc : (M.val ∩ cutEdges U.val).card = P.k := (mem_qSet_iff.1 hk).2.2
    have := P.hk_ge
    omega

/-- Non-vacuity quantitative witness: `exists_delta_m0_sum_rothvossWeight_rect_le` instantiates at
an admitted odd `m` where the upper bound `2 ^ (-δ * m)` is strictly below `1`. -/
private example :
    ∃ (δ : ℝ) (m : ℕ) (hm : Odd m), 0 < δ ∧ (2 : ℝ) ^ (-δ * (m : ℝ)) < 1 ∧
      ∀ (rows : Finset {U : Finset (Fin (rothvoss501Params m hm).n) // Odd U.card})
        (cols : Finset {M : Finset (CompleteEdge (Fin (rothvoss501Params m hm).n)) //
          IsPerfectMatching M}),
        (∀ U ∈ rows, ∀ M ∈ cols, oddCutSlack ℝ (Fin (rothvoss501Params m hm).n) U M ≠ 0) →
        ∑ U ∈ rows, ∑ M ∈ cols, rothvossWeight (rothvoss501Params m hm) U M ≤
          (2 : ℝ) ^ (-δ * (m : ℝ)) := by
  obtain ⟨δ, hδ, m₀, h⟩ := exists_delta_m0_sum_rothvossWeight_rect_le
  refine ⟨δ, 2 * m₀ + 1, ⟨m₀, rfl⟩, hδ,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (neg_lt_zero.2 hδ) (by positivity)),
    h (2 * m₀ + 1) ⟨m₀, rfl⟩ (by omega)⟩

open scoped Classical in
/-- Boundary witness: the full rectangle `(Finset.univ, Finset.univ)` has `μ_1 ≠ 0`, showing
the disjoint-from-zeros support hypothesis is genuinely necessary. -/
private example (P : RothvossParams) :
    mu P 1 (rectToMatchingRectangle Finset.univ Finset.univ) ≠ 0 := by
  intro h0
  obtain ⟨⟨U, M⟩, hUM⟩ := qSet_nonempty (P := P) ⟨0, rfl⟩
    (le_trans (by decide : 1 ≤ 7) (P.hk_ge.trans P.k_le_t))
  exact (mu_eq_zero_iff 1 _).1 h0 U M hUM
    ⟨Finset.mem_image.2 ⟨⟨U, odd_card_of_mem_uall (mem_qSet_iff.1 hUM).1⟩, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.2 ⟨⟨M, mem_mall_iff.1 (mem_qSet_iff.1 hUM).2.1⟩, Finset.mem_univ _, rfl⟩⟩

end Witnesses

end Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching
