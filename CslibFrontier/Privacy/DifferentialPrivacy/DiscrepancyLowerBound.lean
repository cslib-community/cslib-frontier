/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.Foundations.Combinatorics.Discrepancy.Partial
public import CslibFrontier.Privacy.DifferentialPrivacy.PackingCharacterization
import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.Privacy.DifferentialPrivacy.Reconstruction
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial and hereditary discrepancy lower bounds for differential privacy

This module formalizes [Vadhan2016, §5.1] (Definitions 5.1 and 5.4, Corollary 5.3, Theorems 5.5,
5.8, and 5.9, and Proposition 5.11 together with its spectral and VC-dimension DP lower-bound
corollaries):

1. **Blatant non-privacy and impossibility under DP** ([Vadhan2016, §5.1.1, Definition 5.1,
   printed p. 33 / PDF p. 34]):
   * `Cslib.Privacy.BlatantlyNonPrivate`: a mechanism `M : (ι → X) → PMF R` is blatantly
     non-private at probability `p` if an adversary `A : R → (ι → X)` reconstructs every dataset
     `x : ι → X` to within Hamming distance `|ι| / 10` with probability at least `p`.
   * `Cslib.Privacy.DifferentiallyPrivate.sum_sum_toOuterMeasure_apply_eq_le`: over a uniformly
     random dataset `x ∈ X^n`, an `(ε, δ)`-DP mechanism guesses an expected fraction of at most
     `exp ε / |X| + δ` coordinates correctly.
   * `Cslib.Privacy.DifferentiallyPrivate.not_blatantlyNonPrivate` and
     `Cslib.Privacy.DifferentiallyPrivate.not_blatantlyNonPrivate_one_tenth`: a sharper `|X| - 1`
     pairing bound showing `(1, 1 / 10)`-DP mechanisms cannot be blatantly non-private at
     probability `9 / 10` whenever `2 ≤ |X|` and `1 ≤ |ι|`.

2. **Reconstruction via partial discrepancy and all-subsets corollary** ([Vadhan2016, §5.1.1,
   Corollary 5.3 and Theorem 5.5, printed pp. 34–35 / PDF pp. 35–36]):
   * `Cslib.Privacy.hammingDist_le_div_ten_of_normInnerProd_within` and
     `Cslib.Privacy.blatantlyNonPrivate_of_normInnerProd_accuracy`: any mechanism answering
     normalized inner-product queries `q : Q → ι → Bool` within additive error
     `α < PDisc(Q) / (2 |ι|)` with probability at least `p` is blatantly non-private at probability
     `p` (Theorem 5.5).
   * `Cslib.Privacy.blatantlyNonPrivate_of_all_normInnerProd_accuracy`: answering all `2 ^ |ι|`
     normalized inner-product queries within error `α ≤ 1 / 40` is blatantly non-private
     (Corollary 5.3, derived from Theorem 5.5 via `PDisc(Q) > |ι| / 20`).

3. **Partial discrepancy and hereditary discrepancy lower bounds for counting queries**
   ([Vadhan2016, §5.1.2, Theorems 5.8 and 5.9, printed pp. 37–38 / PDF pp. 38–39]):
   * `Cslib.Privacy.DifferentiallyPrivate.partialDiscrepancy_div_two_mul_card_le` and
     `Cslib.Privacy.DifferentiallyPrivate.sup'_partialDiscrepancy_div_two_mul_card_le` (plus the
     `(1, 1 / 10)`-DP specialization `partialDiscrepancy_lower_bound_one_tenth`): any `(ε, δ)`-DP
     mechanism answering counting queries `q : Q → X → Bool` within error `α ≥ 0` with probability
     `p` satisfying `exp ε + δ < (1 + exp ε) (9 / 10) p` satisfies
     `α ≥ max_{S ⊆ X, |S| ≤ 2 |ι|, |S| even} PDisc(Q_S) / (2 |ι|)` (Theorem 5.8).
   * `Cslib.Privacy.DifferentiallyPrivate.hereditaryPartialDiscrepancy_sub_one_div_le` (plus
     `hereditaryPartialDiscrepancy_lower_bound_one_tenth`): whenever `|X| ≤ 2 |ι|`,
     `α ≥ (HerPDisc(Q) - 1) / (2 |ι|)` (Theorem 5.9).

4. **VC-dimension bound on partial discrepancy and spectral/VC DP corollaries** ([Vadhan2016,
   §5.1.3, Proposition 5.11, printed p. 39 / PDF p. 40]):
   * `Cslib.Privacy.min_vcDim_sub_one_div_twenty_le_sup'_partialDiscrepancy` and
     `Cslib.Privacy.min_vcDim_sub_one_div_twenty_lt_sup'_partialDiscrepancy`:
     `max_{S ⊆ X, |S| ≤ 2 n, |S| even} PDisc(Q_S) ≥ min (VC(Q) - 1) (2 n) / 20` (with strict `>`
     whenever `2 ≤ VC(Q)` and `1 ≤ n`).
   * `Cslib.Privacy.DifferentiallyPrivate.singularValues_lower_bound_of_countingQueryVec` and
     `Cslib.Privacy.DifferentiallyPrivate.vcDim_lower_bound_of_countingQueryVec`: DP error lower
     bounds in terms of least singular values of submatrices `Q_S^T` and `VC(Q)`.

## Scope and model notes

* Mechanisms are discrete (`(ι → X) → PMF R`) under `HammingAdjacent`, matching `Cslib.Privacy`.
* Reconstruction adversaries (`reconstructByPartialDiscrepancy`) are information-theoretic
  (noncomputable search over `ι → Bool`); computational efficiency is not modeled (matching
  [Vadhan2016, §5.1.1, p. 36]).
* [Vadhan2016] states Theorems 5.8 and 5.9 for "(1, .1)-DP with high probability". Here the main
  theorems are parameterized by arbitrary `(ε, δ, p)` satisfying
  `exp ε + δ.toReal < (1 + exp ε) * (9 / 10) * p`, with explicit `(1, 1 / 10)`-DP corollaries at
  success probability `p = 9 / 10`.
* In Proposition 5.11(2), [Vadhan2016, p. 39] writes a strict inequality `>` unconditionally; at
  `VC(Q) ≤ 1` or `n = 0` both sides can equal `0` (e.g. constant queries `0, 1` on `Fin 2` have
  `VC(Q) = 1` and `PDisc(Q_S) = 0` for all even `S`), so the non-strict bound holds unconditionally
  and the strict bound holds whenever `2 ≤ VC(Q)` and `1 ≤ n`.

## Main definitions

* `Cslib.Privacy.BlatantlyNonPrivate`: blatant non-privacy ([Vadhan2016, Definition 5.1]).
* `Cslib.Privacy.normInnerProd`: normalized inner-product queries `⟨q_j, x⟩ / |ι|`.
* `Cslib.Privacy.queryMatrix`: `{0, 1}` matrix of a Boolean query family `q : Q → X → Bool`.
* `Cslib.Privacy.reconstructByPartialDiscrepancy`: brute-force reconstruction adversary of
  [Vadhan2016, Theorem 5.5].
* `Cslib.Privacy.evenSubsetsLe`: finset of even-sized subsets `S ⊆ X` of cardinality at most `k`.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.sum_sum_toOuterMeasure_apply_eq_le`,
  `Cslib.Privacy.DifferentiallyPrivate.not_blatantlyNonPrivate`,
  `Cslib.Privacy.DifferentiallyPrivate.not_blatantlyNonPrivate_one_tenth`.
* `Cslib.Privacy.blatantlyNonPrivate_of_normInnerProd_accuracy`,
  `Cslib.Privacy.blatantlyNonPrivate_of_all_normInnerProd_accuracy`.
* `Cslib.Privacy.DifferentiallyPrivate.partialDiscrepancy_div_two_mul_card_le`,
  `Cslib.Privacy.DifferentiallyPrivate.sup'_partialDiscrepancy_div_two_mul_card_le`,
  `Cslib.Privacy.DifferentiallyPrivate.partialDiscrepancy_lower_bound_one_tenth`.
* `Cslib.Privacy.DifferentiallyPrivate.hereditaryPartialDiscrepancy_sub_one_div_le`,
  `Cslib.Privacy.DifferentiallyPrivate.hereditaryPartialDiscrepancy_lower_bound_one_tenth`.
* `Cslib.Privacy.min_vcDim_sub_one_div_twenty_le_sup'_partialDiscrepancy`,
  `Cslib.Privacy.min_vcDim_sub_one_div_twenty_lt_sup'_partialDiscrepancy`,
  `Cslib.Privacy.DifferentiallyPrivate.singularValues_lower_bound_of_countingQueryVec`,
  `Cslib.Privacy.DifferentiallyPrivate.vcDim_lower_bound_of_countingQueryVec`.

## References

* [Vadhan2016]
-/

open scoped ENNReal BigOperators

public section

namespace Cslib.Privacy

open Cslib.Combinatorics.Discrepancy
open Cslib.MachineLearning.PACLearning

/-! ### 1. Blatant non-privacy (Vadhan 2016, Definition 5.1) and impossibility under DP -/

section BlatantNonPrivacy

variable {ι X R : Type*}

/-- **Blatant non-privacy** ([Vadhan2016, §5.1.1, Definition 5.1, printed p. 33 / PDF p. 34]):
a mechanism `M : (ι → X) → PMF R` is blatantly non-private at success probability `p` if an
adversary `A : R → (ι → X)` reconstructs every dataset `x : ι → X` to within Hamming distance
`|ι| / 10` with probability at least `p`. -/
@[expose] def BlatantlyNonPrivate [Fintype ι] [DecidableEq X]
    (M : (ι → X) → PMF R) (p : ℝ≥0∞) : Prop :=
  ∃ A : R → (ι → X), ∀ x : ι → X,
    p ≤ (M x).toOuterMeasure {o | (hammingDist (A o) x : ℝ) ≤ (Fintype.card ι : ℝ) / 10}

namespace DifferentiallyPrivate

variable [Fintype ι] [Fintype X]

/-- **Expected reconstructed fraction under DP** ([Vadhan2016, §5.1.1, p. 33]): for an `(ε, δ)`-DP
mechanism `G : (ι → X) → PMF (ι → X)`, over a uniformly random dataset `x ∈ X ^ n`, the expected
fraction of rows guessed correctly is at most `exp ε / |X| + δ` (stated in division-free form). -/
theorem sum_sum_toOuterMeasure_apply_eq_le [DecidableEq ι] {G : (ι → X) → PMF (ι → X)} {ε : ℝ}
    {δ : ℝ≥0∞} (h : DifferentiallyPrivate HammingAdjacent G ε δ) :
    Fintype.card X * ∑ x : ι → X, ∑ i : ι, (G x).toOuterMeasure {c | c i = x i} ≤
      (Fintype.card X : ℝ≥0∞) ^ Fintype.card ι * Fintype.card ι *
        (ENNReal.ofReal (Real.exp ε) + Fintype.card X * δ) := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ i : ι, (Fintype.card X : ℝ≥0∞) * ∑ x : ι → X, (G x).toOuterMeasure {c | c i = x i}
      ≤ ∑ _i : ι, (Fintype.card X : ℝ≥0∞) ^ Fintype.card ι *
          (ENNReal.ofReal (Real.exp ε) + Fintype.card X * δ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hstep (x : ι → X) : (Fintype.card X : ℝ≥0∞) * (G x).toOuterMeasure {c | c i = x i} ≤
            ENNReal.ofReal (Real.exp ε) *
              ∑ a : X, (G (Function.update x i a)).toOuterMeasure {c | c i = x i} +
              Fintype.card X * δ := by
          calc (Fintype.card X : ℝ≥0∞) * (G x).toOuterMeasure {c | c i = x i}
              = ∑ _a : X, (G x).toOuterMeasure {c | c i = x i} := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ ∑ a : X, (ENNReal.ofReal (Real.exp ε) *
                  (G (Function.update x i a)).toOuterMeasure {c | c i = x i} + δ) :=
                Finset.sum_le_sum fun a _ => h (hammingAdjacent_update x i a) _
            _ = ENNReal.ofReal (Real.exp ε) *
                  ∑ a : X, (G (Function.update x i a)).toOuterMeasure {c | c i = x i} +
                  Fintype.card X * δ := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul]
        calc (Fintype.card X : ℝ≥0∞) * ∑ x : ι → X, (G x).toOuterMeasure {c | c i = x i}
            = ∑ x : ι → X, (Fintype.card X : ℝ≥0∞) * (G x).toOuterMeasure {c | c i = x i} :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ x : ι → X, (ENNReal.ofReal (Real.exp ε) *
                ∑ a : X, (G (Function.update x i a)).toOuterMeasure {c | c i = x i} +
                Fintype.card X * δ) := Finset.sum_le_sum fun x _ => hstep x
          _ = (Fintype.card X : ℝ≥0∞) ^ Fintype.card ι *
                (ENNReal.ofReal (Real.exp ε) + Fintype.card X * δ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                sum_sum_update_toOuterMeasure_eq G i, Finset.sum_const, Finset.card_univ,
                Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
              ring
    _ = (Fintype.card X : ℝ≥0∞) ^ Fintype.card ι * Fintype.card ι *
          (ENNReal.ofReal (Real.exp ε) + Fintype.card X * δ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Differentially private mechanisms cannot be blatantly non-private** ([Vadhan2016, §5.1.1,
p. 33]): for nonempty `ι` and nonempty finite `X`, an `(ε, δ)`-DP mechanism (`δ ≠ ⊤`) cannot be
blatantly non-private at any probability `p` satisfying
`exp ε + (|X| - 1) δ < ((|X| - 1) + exp ε) (9 / 10) p`. -/
theorem not_blatantlyNonPrivate [DecidableEq X] [Nonempty ι] [Nonempty X] {M : (ι → X) → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤) {p : ℝ}
    (hparam : Real.exp ε + (Fintype.card X - 1 : ℕ) * δ.toReal <
      ((Fintype.card X - 1 : ℕ) + Real.exp ε) * (9 / 10) * p) :
    ¬ BlatantlyNonPrivate M (ENNReal.ofReal p) := by
  rintro ⟨A, hA⟩
  have hp0 : 0 ≤ p := by
    have hcoeff : (0 : ℝ) < ((Fintype.card X - 1 : ℕ) + Real.exp ε) * (9 / 10) := by positivity
    have hpos : (0 : ℝ) < Real.exp ε + (Fintype.card X - 1 : ℕ) * δ.toReal := by positivity
    nlinarith
  have hrec := (hM.map A).mul_card_sub_mul_le_real_of_fintype hδ hp0
    (r := (Fintype.card ι : ℝ) / 10) fun x =>
    (hA x).trans_eq
      (PMF.toOuterMeasure_map_apply A (M x) {c | (hammingDist c x : ℝ) ≤ _}).symm
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) / 10 =
      (Fintype.card ι : ℝ) * (9 / 10) := by ring
  rw [hsub] at hrec
  nlinarith

/-- Concrete `(1, 1 / 10)`-DP impossibility of blatant non-privacy at probability `9 / 10` for any
alphabet with `2 ≤ |X|` and nonempty `ι` ([Vadhan2016, §5.1.1, p. 33]). -/
theorem not_blatantlyNonPrivate_one_tenth [DecidableEq X] [Nonempty ι] (hX : 2 ≤ Fintype.card X)
    {M : (ι → X) → PMF R}
    (hM : DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10))) :
    ¬ BlatantlyNonPrivate M (ENNReal.ofReal (9 / 10)) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  refine hM.not_blatantlyNonPrivate ENNReal.ofReal_ne_top ?_
  rw [ENNReal.toReal_ofReal (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hX1 : (1 : ℝ) ≤ (Fintype.card X - 1 : ℕ) := by
    exact_mod_cast (show 1 ≤ Fintype.card X - 1 by omega)
  nlinarith

end DifferentiallyPrivate

end BlatantNonPrivacy

/-! ### 2. Reconstruction via partial discrepancy (Vadhan 2016, Theorem 5.5 & Corollary 5.3) -/

section PartialDiscrepancyReconstruction

/-- Normalized inner-product query `⟨q_j, x⟩ / |ι|` on bitstrings `x : ι → Bool`
([Vadhan2016, §5.1.1, p. 33]). -/
@[expose] noncomputable def normInnerProd {Q ι : Type*} [Fintype ι]
    (q : Q → ι → Bool) (x : ι → Bool) (j : Q) : ℝ :=
  ((Finset.univ.filter fun i => q j i = true ∧ x i = true).card : ℝ) / Fintype.card ι

/-- `{0, 1}` query matrix of a Boolean query family `q : Q → X → Bool`
([Vadhan2016, §5.1.1–§5.1.2, pp. 35, 37]). -/
@[expose] def queryMatrix {Q X : Type*} (q : Q → X → Bool) : Matrix Q X ℝ :=
  Matrix.of fun j x => if q j x then 1 else 0

private def boolDiffSign {ι : Type*} (x x' : ι → Bool) (i : ι) : SignType :=
  match x i, x' i with
  | true, false => SignType.pos
  | false, true => SignType.neg
  | _, _ => SignType.zero

private theorem boolDiffSign_ne_zero_iff {ι : Type*} (x x' : ι → Bool) (i : ι) :
    boolDiffSign x x' i ≠ 0 ↔ x i ≠ x' i := by
  unfold boolDiffSign
  cases x i <;> cases x' i <;> decide

private theorem sum_queryMatrix_mul_boolDiffSign {Q ι : Type*} [Fintype ι]
    (q : Q → ι → Bool) (x x' : ι → Bool) (j : Q) :
    ∑ i : ι, queryMatrix q j i * (boolDiffSign x x' i : ℝ) =
      ((Finset.univ.filter fun i => q j i = true ∧ x i = true).card : ℝ) -
        ((Finset.univ.filter fun i => q j i = true ∧ x' i = true).card : ℝ) := by
  have hsub (b : Bool) (c : Bool) (c' : Bool) :
      (if b then (1 : ℝ) else 0) * ((match c, c' with
        | true, false => SignType.pos
        | false, true => SignType.neg
        | _, _ => SignType.zero : SignType) : ℝ) =
      (if b = true ∧ c = true then (1 : ℝ) else 0) -
        (if b = true ∧ c' = true then (1 : ℝ) else 0) := by
    cases b <;> cases c <;> cases c' <;> simp
  calc ∑ i : ι, queryMatrix q j i * (boolDiffSign x x' i : ℝ)
      = ∑ i : ι, ((if q j i = true ∧ x i = true then (1 : ℝ) else 0) -
          (if q j i = true ∧ x' i = true then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun i _ => hsub (q j i) (x i) (x' i)
    _ = (∑ i : ι, if q j i = true ∧ x i = true then (1 : ℝ) else 0) -
          ∑ i : ι, if q j i = true ∧ x' i = true then (1 : ℝ) else 0 :=
        Finset.sum_sub_distrib _ _
    _ = ((Finset.univ.filter fun i => q j i = true ∧ x i = true).card : ℝ) -
          ((Finset.univ.filter fun i => q j i = true ∧ x' i = true).card : ℝ) := by
        simp only [Finset.sum_boole]

/-- **Deterministic partial-discrepancy reconstruction bound** ([Vadhan2016, §5.1.1, Theorem 5.5
proof, p. 35]): if two bitstrings `x, x' : ι → Bool` both fit answers `y : Q → ℝ` within additive
error `α ≥ 0` on every normalized inner-product query `q j`, and `2 α |ι| < PDisc(Q)`, then
`hammingDist x x' ≤ |ι| / 10`. -/
theorem hammingDist_le_div_ten_of_normInnerProd_within {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q : Q → ι → Bool} {y : Q → ℝ} {x x' : ι → Bool} {α : ℝ} (hα0 : 0 ≤ α)
    (hx : ∀ j, |y j - normInnerProd q x j| ≤ α) (hx' : ∀ j, |y j - normInnerProd q x' j| ≤ α)
    (hα : 2 * α * Fintype.card ι < partialDiscrepancy (queryMatrix q)) :
    (hammingDist x x' : ℝ) ≤ (Fintype.card ι : ℝ) / 10 := by
  by_contra hgt
  push Not at hgt
  have hlt_nat : Fintype.card ι < 10 * hammingDist x x' := by
    have : (Fintype.card ι : ℝ) < 10 * (hammingDist x x' : ℝ) := by linarith
    exact_mod_cast this
  have hz : boolDiffSign x x' ∈ partialColorings ι := by
    rw [mem_partialColorings]
    have hcard : (Finset.univ.filter fun i : ι => boolDiffSign x x' i ≠ 0).card =
        hammingDist x x' := by
      unfold hammingDist
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolDiffSign_ne_zero_iff]
    rwa [hcard]
  have hcol : colorDiscrepancy (queryMatrix q) (fun i => (boolDiffSign x x' i : ℝ)) ≤
      2 * α * Fintype.card ι := by
    rw [colorDiscrepancy_le_iff]
    refine ⟨by positivity, fun j => ?_⟩
    rw [sum_queryMatrix_mul_boolDiffSign]
    have hdiff : ((Finset.univ.filter fun i => q j i = true ∧ x i = true).card : ℝ) -
        ((Finset.univ.filter fun i => q j i = true ∧ x' i = true).card : ℝ) =
        (normInnerProd q x j - normInnerProd q x' j) * Fintype.card ι := by
      have hn : (Fintype.card ι : ℝ) ≠ 0 := by
        have hpos : 0 < hammingDist x x' := by omega
        have hne : Nonempty ι :=
          let ⟨i, _⟩ := Finset.card_pos.mp hpos; ⟨i⟩
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      unfold normInnerProd
      field_simp [hn]
    rw [hdiff, abs_mul, Nat.abs_cast]
    have htri : |normInnerProd q x j - normInnerProd q x' j| ≤ 2 * α := by
      calc |normInnerProd q x j - normInnerProd q x' j|
          ≤ |normInnerProd q x j - y j| + |y j - normInnerProd q x' j| := abs_sub_le _ _ _
        _ = |y j - normInnerProd q x j| + |y j - normInnerProd q x' j| := by rw [abs_sub_comm]
        _ ≤ α + α := add_le_add (hx j) (hx' j)
        _ = 2 * α := by ring
    exact mul_le_mul_of_nonneg_right htri (Nat.cast_nonneg _)
  linarith [partialDiscrepancy_le_colorDiscrepancy (queryMatrix q) hz]

open Classical in
/-- Brute-force reconstruction adversary of [Vadhan2016, Theorem 5.5, p. 35]: given answers
`y : Q → ℝ`, output any bitstring `x' : ι → Bool` whose normalized inner-product answers are all
within `α` of `y` (or `fun _ => false` if none exists). -/
noncomputable def reconstructByPartialDiscrepancy {Q ι : Type*} [Fintype ι]
    (q : Q → ι → Bool) (α : ℝ) (y : Q → ℝ) : ι → Bool :=
  if h : ∃ x' : ι → Bool, ∀ j, |y j - normInnerProd q x' j| ≤ α then h.choose else fun _ => false

/-- Accuracy of `reconstructByPartialDiscrepancy` whenever `0 ≤ α` and `2 α |ι| < PDisc(Q)`
([Vadhan2016, Theorem 5.5, p. 35]). -/
theorem hammingDist_reconstructByPartialDiscrepancy_le {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q : Q → ι → Bool} {y : Q → ℝ} {x : ι → Bool} {α : ℝ} (hα0 : 0 ≤ α)
    (hx : ∀ j, |y j - normInnerProd q x j| ≤ α)
    (hα : 2 * α * Fintype.card ι < partialDiscrepancy (queryMatrix q)) :
    (hammingDist (reconstructByPartialDiscrepancy q α y) x : ℝ) ≤ (Fintype.card ι : ℝ) / 10 := by
  have hex : ∃ x' : ι → Bool, ∀ j, |y j - normInnerProd q x' j| ≤ α := ⟨x, hx⟩
  rw [reconstructByPartialDiscrepancy, dite_eq_left hex]
  exact hammingDist_le_div_ten_of_normInnerProd_within hα0 hex.choose_spec hx hα

/-- **Theorem 5.5 (reconstruction via partial discrepancy)** ([Vadhan2016, §5.1.1, printed p. 35 /
PDF p. 36]): any mechanism `M : (ι → Bool) → PMF (Q → ℝ)` that answers all normalized
inner-product queries `q : Q → ι → Bool` within additive error `0 ≤ α < PDisc(Q) / (2 |ι|)` with
probability at least `p` on every dataset is blatantly non-private at probability `p`. -/
theorem blatantlyNonPrivate_of_normInnerProd_accuracy {Q ι : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq ι] {q : Q → ι → Bool} {M : (ι → Bool) → PMF (Q → ℝ)} {α : ℝ} {p : ℝ≥0∞}
    (hα0 : 0 ≤ α) (hα : α < partialDiscrepancy (queryMatrix q) / (2 * Fintype.card ι))
    (hacc : ∀ x, p ≤ (M x).toOuterMeasure {y | ∀ j, |y j - normInnerProd q x j| ≤ α}) :
    BlatantlyNonPrivate M p := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ => fun i => IsEmpty.elim ‹IsEmpty ι› i, fun x => (hacc x).trans
      ((M x).toOuterMeasure.mono fun _ _ => ?_)⟩
    have heq : (fun i => IsEmpty.elim ‹IsEmpty ι› i) = x :=
      funext fun i => IsEmpty.elim ‹IsEmpty ι› i
    simp [heq]
  · have hn_pos : (0 : ℝ) < 2 * Fintype.card ι := by
      have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      linarith
    have hα' : 2 * α * Fintype.card ι < partialDiscrepancy (queryMatrix q) := by
      have := (lt_div_iff₀ hn_pos).mp hα
      linarith
    exact ⟨reconstructByPartialDiscrepancy q α, fun x =>
      (hacc x).trans ((M x).toOuterMeasure.mono fun y hy =>
        hammingDist_reconstructByPartialDiscrepancy_le hα0 hy hα')⟩

/-- **Corollary 5.3** ([Vadhan2016, §5.1.1, printed pp. 34–35 / PDF pp. 35–36]): any mechanism
answering all `2 ^ |ι|` normalized inner-product queries within additive error `α ≤ 1 / 40` with
probability at least `p` is blatantly non-private at probability `p` (derived from Theorem 5.5 via
`PDisc(Q) > |ι| / 20`). -/
theorem blatantlyNonPrivate_of_all_normInnerProd_accuracy {ι : Type*} [Fintype ι]
    {M : (ι → Bool) → PMF ((ι → Bool) → ℝ)} {α : ℝ} {p : ℝ≥0∞}
    (hα : α ≤ 1 / 40)
    (hacc : ∀ x, p ≤ (M x).toOuterMeasure {y | ∀ q, |y q - normInnerProd id x q| ≤ α}) :
    BlatantlyNonPrivate M p := by
  classical
  rcases lt_or_ge α 0 with hα_neg | hα0
  · refine ⟨fun _ => fun _ => false, fun x => (hacc x).trans
      ((M x).toOuterMeasure.mono fun y hy => ?_)⟩
    exfalso
    linarith [abs_nonneg (y (fun _ => false) - normInnerProd id x (fun _ => false)),
      hy (fun _ => false)]
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ => fun i => IsEmpty.elim ‹IsEmpty ι› i, fun x => (hacc x).trans
      ((M x).toOuterMeasure.mono fun _ _ => ?_)⟩
    have heq : (fun i => IsEmpty.elim ‹IsEmpty ι› i) = x :=
      funext fun i => IsEmpty.elim ‹IsEmpty ι› i
    simp [heq]
  · have hpd : (Fintype.card ι : ℝ) / 20 <
        partialDiscrepancy (queryMatrix (id : (ι → Bool) → _)) :=
      card_div_twenty_lt_partialDiscrepancy_of_forall_bool _ fun f => ⟨f, fun _ => rfl⟩
    have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hlt : α <
        partialDiscrepancy (queryMatrix (id : (ι → Bool) → _)) / (2 * Fintype.card ι) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    exact blatantlyNonPrivate_of_normInnerProd_accuracy hα0 hlt hacc

end PartialDiscrepancyReconstruction

/-! ### 3. Partial and hereditary discrepancy lower bounds for DP (Vadhan 2016, Thms. 5.8 & 5.9) -/

section DiscrepancyDPLowerBounds

/-- Even-sized subsets `S ⊆ X` of cardinality at most `k` ([Vadhan2016, Theorem 5.8, p. 37]). -/
@[expose] def evenSubsetsLe {X : Type*} [Fintype X] (k : ℕ) : Finset (Finset X) :=
  Finset.univ.filter fun S => S.card ≤ k ∧ Even S.card

theorem mem_evenSubsetsLe {X : Type*} [Fintype X] {k : ℕ} {S : Finset X} :
    S ∈ evenSubsetsLe k ↔ S.card ≤ k ∧ Even S.card := by
  simp only [evenSubsetsLe, Finset.mem_filter, Finset.mem_univ, true_and]

theorem evenSubsetsLe_nonempty {X : Type*} [Fintype X] (k : ℕ) :
    (evenSubsetsLe (X := X) k).Nonempty :=
  ⟨∅, mem_evenSubsetsLe.mpr ⟨Nat.zero_le k, Even.zero⟩⟩

/-- Indicator vector on `S` induced by choosing `a k` when `c k = true` and `b k` when
`c k = false` along a pairing `e : Fin m ⊕ Fin m ≃ S`. -/
private def pairedIndicator {X : Type*} {S : Finset X} {m : ℕ}
    (e : Fin m ⊕ Fin m ≃ S) (c : Fin m → Bool) (s : S) : Bool :=
  match e.symm s with
  | Sum.inl k => c k
  | Sum.inr k => !(c k)

private theorem hammingDist_pairedIndicator {X : Type*} {S : Finset X} {m : ℕ}
    (e : Fin m ⊕ Fin m ≃ S) (c c' : Fin m → Bool) :
    hammingDist (pairedIndicator e c) (pairedIndicator e c') = 2 * hammingDist c c' := by
  simp only [hammingDist, Finset.card_filter]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib, two_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pairedIndicator, Equiv.symm_apply_apply]
  cases c k <;> cases c' k <;> decide

private theorem countingQueryVec_paired_eq {Q ι X : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset X} {m : ℕ} (hn : Fintype.card ι ≠ 0) (pos : Fin m ↪ ι) (e : Fin m ⊕ Fin m ≃ S)
    (w₀ : X) (q : Q → X → Bool) (c : Fin m → Bool) (j : Q) :
    (Fintype.card ι : ℝ) * countingQueryVec q
        (padDataset pos w₀ fun k => (e (if c k then Sum.inl k else Sum.inr k)).val) j =
      ((Finset.univ.filter fun s : S => q j s.val = true ∧ pairedIndicator e c s = true).card : ℝ) +
        ((Finset.univ.map pos)ᶜ.filter fun _ => q j w₀ = true).card := by
  set y : Fin m → X := fun k => (e (if c k then Sum.inl k else Sum.inr k)).val
  have hcard : (Finset.univ.filter fun i : ι => q j (padDataset pos w₀ y i) = true).card =
      (Finset.univ.filter fun k : Fin m => q j (y k) = true).card +
        ((Finset.univ.map pos)ᶜ.filter fun _ => q j w₀ = true).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_sum_compl (Finset.univ.map pos), Finset.sum_map]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by simp only [padDataset_apply]
    · exact Finset.sum_congr rfl fun i hi => by
        have hnot : i ∉ Set.range pos := fun ⟨k, hk⟩ =>
          (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
        rw [padDataset_apply_of_notMem_range pos w₀ y hnot]
  have hbij : (Finset.univ.filter fun k : Fin m => q j (y k) = true).card =
      (Finset.univ.filter fun s : S => q j s.val = true ∧ pairedIndicator e c s = true).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [y, pairedIndicator, Equiv.symm_apply_apply]
    rcases Bool.eq_false_or_eq_true (c k) with hck | hck <;> simp [hck]
  unfold countingQueryVec
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), hcard, hbij, Nat.cast_add]

namespace DifferentiallyPrivate

/-- **Theorem 5.8 (partial discrepancy lower bound, single-subset form over arbitrary `X`)**
([Vadhan2016, §5.1.2, printed p. 37 / PDF p. 38]): let `q : Q → X → Bool` be a finite family of
counting queries and `M : (ι → X) → PMF (Q → ℝ)` be an `(ε, δ)`-DP mechanism (`δ ≠ ⊤`) that
answers every query in `Q` within error `α ≥ 0` with probability at least `p` on every dataset.
If `exp ε + δ < (1 + exp ε) (9 / 10) p`, then for every even-sized finite subset `S ⊆ X` with
`S.card ≤ 2 |ι|`, `PDisc(Q_S) / (2 |ι|) ≤ α`. -/
theorem partialDiscrepancy_div_two_mul_card_le {Q ι X : Type*} [Fintype Q] [Fintype ι]
    [DecidableEq X] {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤)
    {α p : ℝ} (hα0 : 0 ≤ α)
    (hparam : Real.exp ε + δ.toReal < (1 + Real.exp ε) * (9 / 10) * p)
    (hacc : ∀ x, ENNReal.ofReal p ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α})
    {S : Finset X} (hSe : Even S.card) (hSle : S.card ≤ 2 * Fintype.card ι) :
    partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X)) /
        (2 * Fintype.card ι) ≤ α := by
  classical
  obtain ⟨m, hm⟩ := hSe
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have : IsEmpty S := Finset.isEmpty_coe_sort.mpr (Finset.card_eq_zero.mp hm)
    rw [partialDiscrepancy_of_isEmpty_right, zero_div]
    exact hα0
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have hS_card : Fintype.card S = 2 * m := by simpa [Fintype.card_coe, two_mul] using hm
  obtain ⟨e⟩ : Nonempty (Fin m ⊕ Fin m ≃ S) := ⟨Fintype.equivOfCardEq (by simp [hS_card, two_mul])⟩
  obtain ⟨pos⟩ : Nonempty (Fin m ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (show m ≤ Fintype.card ι by omega))
  set w₀ : X := (e (Sum.inl ⟨0, hm_pos⟩)).val
  let enc (c : Fin m → Bool) : ι → X :=
    padDataset pos w₀ fun k => (e (if c k then Sum.inl k else Sum.inr k)).val
  have henc_adj : ∀ ⦃c c'⦄, HammingAdjacent c c' → HammingAdjacent (enc c) (enc c') :=
    fun c c' hcc' => hammingAdjacent_padDataset pos w₀ fun k₁ hk₁ k₂ hk₂ =>
      hcc' (fun h => hk₁ (by simp [h])) (fun h => hk₂ (by simp [h]))
  by_contra hlt
  push Not at hlt
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr (by omega)
  set α' : ℝ := (Fintype.card ι : ℝ) / Fintype.card S * α
  set qS : Q → S → Bool := fun j s => q j s.val
  have hpd_gt : 2 * α' * Fintype.card S <
      partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X)) := by
    have h2 : 2 * α' * Fintype.card S = 2 * α * Fintype.card ι := by
      simp only [α', div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel₀ _ hSpos.ne', mul_comm,
        mul_left_comm, mul_assoc]
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card ι)).mp hlt]
  let shift (a : Q → ℝ) (j : Q) : ℝ :=
    ((Fintype.card ι : ℝ) * a j -
      ((Finset.univ.map pos)ᶜ.filter fun _ => q j w₀ = true).card) / Fintype.card S
  let fits (a : Q → ℝ) (c : Fin m → Bool) : Prop :=
    ∀ j, |shift a j - normInnerProd qS (pairedIndicator e c) j| ≤ α'
  let recAdv (a : Q → ℝ) : Fin m → Bool :=
    if h : ∃ c', fits a c' then h.choose else fun _ => false
  have hrec_good (c : Fin m → Bool) (a : Q → ℝ)
      (ha : ∀ j, |a j - countingQueryVec q (enc c) j| ≤ α) :
      (hammingDist (recAdv a) c : ℝ) ≤ (m : ℝ) / 10 := by
    have hc_fit : fits a c := fun j => by
      have hdiff : shift a j - normInnerProd qS (pairedIndicator e c) j =
          (Fintype.card ι : ℝ) / Fintype.card S * (a j - countingQueryVec q (enc c) j) := by
        unfold shift normInnerProd enc qS
        rw [← sub_div, div_mul_eq_mul_div, mul_sub]
        exact congrArg (· / _) (by linarith [countingQueryVec_paired_eq (by omega) pos e w₀ q c j])
      rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hSpos.le)]
      exact mul_le_mul_of_nonneg_left (ha j) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
    have hex : ∃ c', fits a c' := ⟨c, hc_fit⟩
    have hdistS := hammingDist_le_div_ten_of_normInnerProd_within
      (q := qS) (by positivity) hex.choose_spec hc_fit hpd_gt
    rw [show recAdv a = hex.choose from dite_eq_left hex]
    rw [hammingDist_pairedIndicator, Nat.cast_mul, Nat.cast_ofNat] at hdistS
    linarith [show (Fintype.card S : ℝ) = 2 * (m : ℝ) by exact_mod_cast hS_card]
  have hp0 : 0 ≤ p := by nlinarith [Real.exp_pos ε, ENNReal.toReal_nonneg (a := δ)]
  have hdp_rec := ((hM.comp enc henc_adj).map recAdv).mul_card_sub_mul_le_real hδ hp0 fun c =>
    (hacc (enc c)).trans
      (((M (enc c)).toOuterMeasure.mono fun a ha => hrec_good c a ha).trans_eq
        (PMF.toOuterMeasure_map_apply recAdv (M (enc c)) _).symm)
  rw [Fintype.card_fin] at hdp_rec
  nlinarith [show (0 : ℝ) < m from Nat.cast_pos.mpr hm_pos,
    show (m : ℝ) - (m : ℝ) / 10 = (m : ℝ) * (9 / 10) by ring]

/-- **Theorem 5.8 (partial discrepancy lower bound, supremum form)** ([Vadhan2016, §5.1.2,
printed p. 37 / PDF p. 38]):
`max_{S ⊆ X, |S| ≤ 2 |ι|, |S| even} PDisc(Q_S) / (2 |ι|) ≤ α`. -/
theorem sup'_partialDiscrepancy_div_two_mul_card_le {Q ι X : Type*} [Fintype Q] [Fintype ι]
    [Fintype X] [DecidableEq X] {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ}
    {δ : ℝ≥0∞} (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤)
    {α p : ℝ} (hα0 : 0 ≤ α)
    (hparam : Real.exp ε + δ.toReal < (1 + Real.exp ε) * (9 / 10) * p)
    (hacc : ∀ x, ENNReal.ofReal p ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    ((evenSubsetsLe (X := X) (2 * Fintype.card ι)).sup' (evenSubsetsLe_nonempty _) fun S =>
      partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X))) /
        (2 * Fintype.card ι) ≤ α := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn_pos
  · simp [hn0, hα0]
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card ι)]
    refine Finset.sup'_le (evenSubsetsLe_nonempty _) _ fun S hS => ?_
    obtain ⟨hSle, hSe⟩ := mem_evenSubsetsLe.mp hS
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card ι)).mp
      (hM.partialDiscrepancy_div_two_mul_card_le hδ hα0 hparam hacc hSe hSle)

/-- Concrete `(1, 1 / 10)`-DP specialization of Theorem 5.8 at success probability `9 / 10`
([Vadhan2016, §5.1.2, Theorem 5.8, p. 37]). -/
theorem partialDiscrepancy_lower_bound_one_tenth {Q ι X : Type*} [Fintype Q] [Fintype ι]
    [Fintype X] [DecidableEq X] {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)}
    (hM : DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10)))
    {α : ℝ} (hα0 : 0 ≤ α)
    (hacc : ∀ x, ENNReal.ofReal (9 / 10) ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    ((evenSubsetsLe (X := X) (2 * Fintype.card ι)).sup' (evenSubsetsLe_nonempty _) fun S =>
      partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X))) /
        (2 * Fintype.card ι) ≤ α := by
  refine hM.sup'_partialDiscrepancy_div_two_mul_card_le ENNReal.ofReal_ne_top hα0 ?_ hacc
  rw [ENNReal.toReal_ofReal (by norm_num)]
  linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

/-- **Theorem 5.9 (hereditary discrepancy lower bound)** ([Vadhan2016, §5.1.2, printed p. 38 /
PDF p. 39]): for `|X| ≤ 2 |ι|` (i.e. `n ≥ |X| / 2`), any `(ε, δ)`-DP mechanism (`δ ≠ ⊤`)
answering `q : Q → X → Bool` within error `α ≥ 0` with probability `p` satisfying
`exp ε + δ < (1 + exp ε) (9 / 10) p` satisfies `(HerPDisc(Q) - 1) / (2 |ι|) ≤ α`. -/
theorem hereditaryPartialDiscrepancy_sub_one_div_le {Q ι X : Type*} [Fintype Q] [Fintype ι]
    [Fintype X] [DecidableEq X] {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ}
    {δ : ℝ≥0∞} (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤)
    (hn : Fintype.card X ≤ 2 * Fintype.card ι)
    {α p : ℝ} (hα0 : 0 ≤ α)
    (hparam : Real.exp ε + δ.toReal < (1 + Real.exp ε) * (9 / 10) * p)
    (hacc : ∀ x, ENNReal.ofReal p ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    (hereditaryPartialDiscrepancy (queryMatrix q) - 1) / (2 * Fintype.card ι) ≤ α := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn_pos
  · simp [hn0, hα0]
  have hbound : hereditaryPartialDiscrepancy (queryMatrix q) - 1 ≤
      (evenSubsetsLe (X := X) (2 * Fintype.card ι)).sup' (evenSubsetsLe_nonempty _) fun S =>
        partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X)) := by
    rw [sub_le_iff_le_add]
    unfold hereditaryPartialDiscrepancy
    refine Finset.sup'_le Finset.univ_nonempty _ fun S _ => ?_
    have hSle : S.card ≤ 2 * Fintype.card ι := S.card_le_univ.trans hn
    rcases Nat.even_or_odd S.card with hSe | hSo
    · have hmem : S ∈ evenSubsetsLe (2 * Fintype.card ι) := mem_evenSubsetsLe.mpr ⟨hSle, hSe⟩
      linarith [Finset.le_sup' (f := fun S : Finset X =>
        partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X))) hmem]
    · obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.mp (by
        obtain ⟨k, hk⟩ := hSo
        omega)
      have hA : ∀ j, |queryMatrix q j a| ≤ 1 := fun j => by
        unfold queryMatrix
        simp only [Matrix.of_apply]
        cases q j a <;> simp
      have herase := partialDiscrepancy_submatrix_le_erase_add_one (queryMatrix q) ha hA
      have hSe' : Even (S.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        obtain ⟨k, hk⟩ := hSo
        exact ⟨k, by omega⟩
      have hSle' : (S.erase a).card ≤ 2 * Fintype.card ι :=
        (Finset.card_erase_le).trans hSle
      have hmem : S.erase a ∈ evenSubsetsLe (2 * Fintype.card ι) :=
        mem_evenSubsetsLe.mpr ⟨hSle', hSe'⟩
      have hle := Finset.le_sup' (f := fun S : Finset X =>
        partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X))) hmem
      linarith
  have h58 := hM.sup'_partialDiscrepancy_div_two_mul_card_le hδ hα0 hparam hacc
  exact (div_le_div_of_nonneg_right hbound (by positivity)).trans h58

/-- Concrete `(1, 1 / 10)`-DP specialization of Theorem 5.9 at success probability `9 / 10`
([Vadhan2016, §5.1.2, Theorem 5.9, p. 38]). -/
theorem hereditaryPartialDiscrepancy_lower_bound_one_tenth {Q ι X : Type*} [Fintype Q] [Fintype ι]
    [Fintype X] [DecidableEq X] {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)}
    (hM : DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10)))
    (hn : Fintype.card X ≤ 2 * Fintype.card ι)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hacc : ∀ x, ENNReal.ofReal (9 / 10) ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    (hereditaryPartialDiscrepancy (queryMatrix q) - 1) / (2 * Fintype.card ι) ≤ α := by
  refine hM.hereditaryPartialDiscrepancy_sub_one_div_le ENNReal.ofReal_ne_top hn hα0 ?_ hacc
  rw [ENNReal.toReal_ofReal (by norm_num)]
  linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

end DifferentiallyPrivate

end DiscrepancyDPLowerBounds

/-! ### 4. VC-dimension bound on `PDisc` and spectral/VC DP corollaries (Vadhan 2016, Prop. 5.11) -/

section Proposition511

/-- On any nonempty shattered finite set `S ⊆ X`, `|S| / 20 < PDisc(Q_S)`. -/
private theorem card_div_twenty_lt_partialDiscrepancy_of_shattered {Q X : Type*} [Fintype Q]
    [DecidableEq X] {q : Q → X → Bool} {S : Finset X} (hS : S.Nonempty)
    (hshat : SetShatters (Set.range q) (S : Set X)) :
    (S.card : ℝ) / 20 <
      partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X)) := by
  have : Nonempty S := hS.to_subtype
  have h := card_div_twenty_lt_partialDiscrepancy_of_forall_bool
    ((queryMatrix q).submatrix id (Subtype.val : S → X)) fun f => by
    let T : Set X := {x | ∃ h : x ∈ S, f ⟨x, h⟩ = true}
    have hTS : T ⊆ (S : Set X) := fun _ ⟨h, _⟩ => h
    obtain ⟨g, ⟨j, rfl⟩, hj⟩ := hshat T hTS
    refine ⟨j, fun s => ?_⟩
    have hiff : q j s.val = true ↔ f s = true := by
      have hm : s.val ∈ q j ⁻¹' {true} ∩ (S : Set X) ↔ s.val ∈ T := by rw [hj]
      constructor
      · intro hq
        obtain ⟨_, hf⟩ := hm.mp ⟨hq, s.property⟩
        exact hf
      · intro hf
        exact (hm.mpr ⟨s.property, hf⟩).1
    simp only [Matrix.submatrix_apply, id_eq, queryMatrix, Matrix.of_apply]
    cases hq : q j s.val <;> cases hf : f s <;> simp_all
  simpa only [Fintype.card_coe] using h

/-- **Proposition 5.11(2), strict form** ([Vadhan2016, §5.1.3, printed p. 39 / PDF p. 40]):
whenever `2 ≤ VC(Q)` and `1 ≤ n`,
`min (VC(Q) - 1) (2 n) / 20 < max_{S ⊆ X, |S| ≤ 2 n, |S| even} PDisc(Q_S)`. -/
theorem min_vcDim_sub_one_div_twenty_lt_sup'_partialDiscrepancy {Q X : Type*} [Fintype Q]
    [Fintype X] [DecidableEq X] (q : Q → X → Bool) {n : ℕ}
    (hvc : 2 ≤ vcDim (Set.range q)) (hn : 1 ≤ n) :
    ((min (vcDim (Set.range q) - 1) (2 * n) : ℕ) : ℝ) / 20 <
      (evenSubsetsLe (X := X) (2 * n)).sup' (evenSubsetsLe_nonempty _) fun S =>
        partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X)) := by
  have hfin : HasFiniteVCDim (Set.range q) := hasFiniteVCDim_of_finite _
  have hmem : vcDim (Set.range q) ∈ {k : ℕ | ∃ W : Finset X, W.card = k ∧
      SetShatters (Set.range q) (W : Set X)} :=
    Nat.sSup_mem ⟨0, ∅, rfl, fun T hT => by
      obtain ⟨j⟩ : Nonempty Q := by
        by_contra hempty
        have hI : IsEmpty Q := not_nonempty_iff.mp hempty
        have hemptyS : {k : ℕ | ∃ W : Finset X, W.card = k ∧
            SetShatters (Set.range q) (W : Set X)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun k ⟨W, _, hW⟩ => by
            obtain ⟨_, ⟨j, _⟩, _⟩ := hW ∅ (Set.empty_subset _)
            exact hI.elim j
        have hvc0 : vcDim (Set.range q) = 0 := by simp [vcDim, hemptyS]
        omega
      rw [Finset.coe_empty] at hT
      have hTeq : T = ∅ := Set.subset_empty_iff.mp hT
      exact ⟨q j, ⟨j, rfl⟩, by simp [hTeq]⟩⟩ hfin
  obtain ⟨W, hWcard, hWshat⟩ := hmem
  set s := 2 * min (vcDim (Set.range q) / 2) n
  have hs_le_W : s ≤ W.card := by omega
  have hs_le_2n : s ≤ 2 * n := by omega
  have hs_even : Even s := ⟨min (vcDim (Set.range q) / 2) n, by omega⟩
  have hs_pos : 0 < s := by omega
  have hmin_le : min (vcDim (Set.range q) - 1) (2 * n) ≤ s := by omega
  obtain ⟨S, hSW, hScard⟩ := Finset.exists_subset_card_eq hs_le_W
  have hSshat : SetShatters (Set.range q) (S : Set X) := hWshat.subset (Finset.coe_subset.mpr hSW)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hgt := card_div_twenty_lt_partialDiscrepancy_of_shattered hS_ne hSshat
  have hS_mem : S ∈ evenSubsetsLe (2 * n) :=
    mem_evenSubsetsLe.mpr ⟨by omega, by rwa [hScard]⟩
  have hsup := Finset.le_sup' (f := fun S : Finset X =>
    partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X))) hS_mem
  have hminR : ((min (vcDim (Set.range q) - 1) (2 * n) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hmin_le.trans hScard.symm.le
  linarith

/-- **Proposition 5.11(2), unconditional non-strict form** ([Vadhan2016, §5.1.3, p. 39]):
for every finite query family `q : Q → X → Bool` on a finite universe `X` and every `n : ℕ`,
`min (VC(Q) - 1) (2 n) / 20 ≤ max_{S ⊆ X, |S| ≤ 2 n, |S| even} PDisc(Q_S)`. -/
theorem min_vcDim_sub_one_div_twenty_le_sup'_partialDiscrepancy {Q X : Type*} [Fintype Q]
    [Fintype X] [DecidableEq X] (q : Q → X → Bool) (n : ℕ) :
    ((min (vcDim (Set.range q) - 1) (2 * n) : ℕ) : ℝ) / 20 ≤
      (evenSubsetsLe (X := X) (2 * n)).sup' (evenSubsetsLe_nonempty _) fun S =>
        partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X)) := by
  by_cases h : 2 ≤ vcDim (Set.range q) ∧ 1 ≤ n
  · exact (min_vcDim_sub_one_div_twenty_lt_sup'_partialDiscrepancy q h.1 h.2).le
  · have hzero : min (vcDim (Set.range q) - 1) (2 * n) = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div]
    exact (partialDiscrepancy_nonneg _).trans (Finset.le_sup' (f := fun S : Finset X =>
      partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → X)))
      ((mem_evenSubsetsLe (S := ∅)).mpr ⟨Nat.zero_le (2 * n), Even.zero⟩))

namespace DifferentiallyPrivate

/-- **Spectral DP error lower bound** ([Vadhan2016, §5.1.3, p. 39], combining Theorem 5.8 and
Proposition 5.11(1); credited to Kasiviswanathan et al.): for any nonempty even `S ⊆ X` with
`S.card ≤ 2 |ι|` and any finite row subset `T ⊆ Q` (for arbitrary, not necessarily finite, `Q`),
`(1 / 20) √(|S| / |T|) σ_min(Q_S^T) / |ι| ≤ α`. -/
theorem singularValues_lower_bound_of_countingQueryVec {Q ι X : Type*} [Fintype ι]
    [DecidableEq X] {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤)
    {α p : ℝ} (hα0 : 0 ≤ α)
    (hparam : Real.exp ε + δ.toReal < (1 + Real.exp ε) * (9 / 10) * p)
    (hacc : ∀ x, ENNReal.ofReal p ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α})
    {S : Finset X} (hS : S.Nonempty) (hSe : Even S.card) (hSle : S.card ≤ 2 * Fintype.card ι)
    (T : Finset Q) :
    (1 / 20 : ℝ) * Real.sqrt ((S.card : ℝ) / T.card) *
        Cslib.ForMathlib.Matrix.singularValues
          ((queryMatrix q).submatrix (Subtype.val : T → Q) (Subtype.val : S → X))
          ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩ /
        Fintype.card ι ≤ α := by
  have : Nonempty S := hS.to_subtype
  let qT : T → X → Bool := fun t x => q t.val x
  let res : (Q → ℝ) → (T → ℝ) := fun a t => a t.val
  have hmat : (queryMatrix qT).submatrix id (Subtype.val : S → X) =
      (queryMatrix q).submatrix (Subtype.val : T → Q) (Subtype.val : S → X) := by
    ext t s
    rfl
  have hspec : (1 / 10 : ℝ) * Real.sqrt ((S.card : ℝ) / T.card) *
      Cslib.ForMathlib.Matrix.singularValues
        ((queryMatrix q).submatrix (Subtype.val : T → Q) (Subtype.val : S → X))
        ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩ ≤
      partialDiscrepancy ((queryMatrix qT).submatrix id (Subtype.val : S → X)) := by
    rw [hmat]
    simpa only [Fintype.card_coe] using
      singularValues_mul_sqrt_le_partialDiscrepancy
        ((queryMatrix q).submatrix (Subtype.val : T → Q) (Subtype.val : S → X))
  have h58 := (hM.map res).partialDiscrepancy_div_two_mul_card_le (q := qT) hδ hα0 hparam
    (fun x => (hacc x).trans (by
      rw [PMF.toOuterMeasure_map_apply]
      exact (M x).toOuterMeasure.mono fun a ha t => ha t.val))
    hSe hSle
  have hdiv := div_le_div_of_nonneg_right hspec (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)
  have heq : (1 / 10 : ℝ) * Real.sqrt ((S.card : ℝ) / T.card) *
      Cslib.ForMathlib.Matrix.singularValues
        ((queryMatrix q).submatrix (Subtype.val : T → Q) (Subtype.val : S → X))
        ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩ /
      (2 * Fintype.card ι) =
    (1 / 20 : ℝ) * Real.sqrt ((S.card : ℝ) / T.card) *
      Cslib.ForMathlib.Matrix.singularValues
        ((queryMatrix q).submatrix (Subtype.val : T → Q) (Subtype.val : S → X))
        ⟨Fintype.card S - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hS.to_subtype) one_pos⟩ /
      Fintype.card ι := by ring
  exact (heq ▸ hdiv).trans h58

/-- **VC-dimension DP error lower bound** ([Vadhan2016, §5.1.3, p. 39], combining Theorem 5.8 and
Proposition 5.11(2); credited to Blum et al.): for any query family `q : Q → X → Bool` on a finite
universe `X` (without assuming `Q` is finite),
`min (VC(Q) - 1) (2 |ι|) / (40 |ι|) ≤ α`. -/
theorem vcDim_lower_bound_of_countingQueryVec {Q ι X : Type*} [Fintype ι] [Finite X]
    {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hδ : δ ≠ ⊤)
    {α p : ℝ} (hα0 : 0 ≤ α)
    (hparam : Real.exp ε + δ.toReal < (1 + Real.exp ε) * (9 / 10) * p)
    (hacc : ∀ x, ENNReal.ofReal p ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    ((min (vcDim (Set.range q) - 1) (2 * Fintype.card ι) : ℕ) : ℝ) /
        (40 * Fintype.card ι) ≤ α := by
  classical
  have := Fintype.ofFinite X
  let Q' := Set.range q
  let q' : Q' → X → Bool := fun f => f.val
  let res : (Q → ℝ) → (Q' → ℝ) := fun a f => a f.property.choose
  have hvc := min_vcDim_sub_one_div_twenty_le_sup'_partialDiscrepancy q' (Fintype.card ι)
  rw [show Set.range q' = Set.range q from Subtype.range_coe] at hvc
  have h58 := (hM.map res).sup'_partialDiscrepancy_div_two_mul_card_le (q := q') hδ hα0 hparam
    fun x => (hacc x).trans (by
      rw [PMF.toOuterMeasure_map_apply]
      exact (M x).toOuterMeasure.mono fun a ha f => by
        have hqeq : countingQueryVec q' x f = countingQueryVec q x f.property.choose := by
          unfold countingQueryVec
          simp [q', f.property.choose_spec]
        simpa only [res, hqeq] using ha f.property.choose)
  have hdiv := div_le_div_of_nonneg_right hvc (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)
  have heq : ((min (vcDim (Set.range q) - 1) (2 * Fintype.card ι) : ℕ) : ℝ) / 20 /
      (2 * Fintype.card ι) =
    ((min (vcDim (Set.range q) - 1) (2 * Fintype.card ι) : ℕ) : ℝ) / (40 * Fintype.card ι) := by
    ring
  exact (heq ▸ hdiv).trans h58

end DifferentiallyPrivate

end Proposition511

end Cslib.Privacy
