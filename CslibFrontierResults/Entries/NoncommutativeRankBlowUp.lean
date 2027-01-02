/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.BlowUpRegularity
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.BlowUpWitness

/-!
# Noncommutative rank: blow-up regularity, Derksen-Makam blow-up bounds, and unconditional GGOW

Registers the cited endpoints of `BlowUpRegularity.lean` and `BlowUpWitness.lean`, keeping the
`ShrunkSubspace.lean` / `WongSequence.lean` registration tracked in #26030 distinct.
-/

open Cslib.NoncommutativeRank in
register_result "iqs-blowup-regularity" where
  title := "IQS blow-up regularity lemma (divisibility of square blow-up rank by d)"
  topic := "algebraic complexity"
  sources := [
    { paper := IvanyosQiaoSubrahmanyam2017,
      theorem := "Lemma 5.6",
      locator := "arXiv:1508.00690v2, §5.2 p. 17" },
    { paper := DerksenMakam2017,
      theorem := "Proposition 2.3",
      locator := "arXiv:1512.03393v1, §2 p. 5" }
  ]
  theorems := [
    dvd_blowUpRank_of_natCast_ne_zero,
    dvd_blowUpRank
  ]
  corollaries := [
    blowUpRank_map_eq
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by codex-edemaine-fidelity-26158 (@edemaine, \
    agent review, not human review) on 2027-01-02 at PR #26044 head 81a98a8cf6c0 against \
    IvanyosQiaoSubrahmanyam2017 arXiv:1508.00690v2 §5.2 p. 17 Lemma 5.6 and DerksenMakam2017 \
    arXiv:1512.03393v1 §2 p. 5 Prop. 2.3."
  scope := "Proves that d divides blowUpRank A d d for every finite tuple A of square matrices \
    over an infinite field K with (d : K) ≠ 0 (dvd_blowUpRank_of_natCast_ne_zero), and for every \
    d : ℕ over any characteristic-zero field K (dvd_blowUpRank), by passing through \
    AlgebraicClosure K and the cyclic skew-Laurent division ring representation in \
    SkewLaurentSeries.lean. Finite fields (where blowUpRank_map_eq is not established) and the \
    case (d : K) = 0 in positive characteristic are excluded. Paywalled journal editions \
    (Comput. Complexity 2017, Adv. Math. 2017) were not directly inspected; locators follow \
    arXiv:1508.00690v2 and arXiv:1512.03393v1."

open Cslib.NoncommutativeRank in
register_result "iqs-ncrank-blowup-characterization-and-field-invariance" where
  title := "Exact blow-up rank characterization and field-extension invariance of noncommutative \
    rank"
  topic := "algebraic complexity"
  sources := [
    { paper := IvanyosQiaoSubrahmanyam2017,
      theorem := "Theorem 5.11 (existential blow-up rank characterization over characteristic \
        zero)",
      locator := "arXiv:1508.00690v2, §5.3 p. 20" },
    { paper := IvanyosQiaoSubrahmanyam2018,
      theorem := "Lemma 5.3",
      locator := "arXiv:1512.03531v6, §5 p. 16" }
  ]
  theorems := [
    exists_blowUpRank_eq_ncRank_mul,
    isFullNCRank_iff_exists_blowUpRank_eq,
    ncRank_map_eq
  ]
  corollaries := [
    ncRank_map_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by codex-edemaine-fidelity-26158 (@edemaine, \
    agent review, not human review) on 2027-01-02 at PR #26044 head 81a98a8cf6c0 against \
    IvanyosQiaoSubrahmanyam2017 arXiv:1508.00690v2 §5.3 p. 20 Thm. 5.11 and \
    IvanyosQiaoSubrahmanyam2018 arXiv:1512.03531v6 §5 p. 16 Lemma 5.3."
  scope := "Over any characteristic-zero field K ([CharZero K]), proves the non-algorithmic \
    existential blow-up rank characterization: every finite tuple A of square matrices has some \
    positive blow-up size d attaining blowUpRank A d d = ncRank A * d \
    (exists_blowUpRank_eq_ncRank_mul), IsFullNCRank A holds if and only if some d > 0 satisfies \
    blowUpRank A d d = |α| * d (isFullNCRank_iff_exists_blowUpRank_eq), and ncRank is invariant \
    under every field extension φ : K →+* L (ncRank_map_eq; the inequality ncRank_map_le holds \
    over arbitrary fields). Explicitly not formalized here from IvanyosQiaoSubrahmanyam2017 \
    Theorem 5.11: the deterministic algorithm, the explicit d' ≤ (n + 1)! / (s + 1)! blow-up \
    size bound, the (n - r)-shrunk subspace output when r < n, and the arithmetic and \
    bit-complexity bounds (nor positive-characteristic or finite-field variants). \
    ShrunkSubspace.lean and WongSequence.lean endpoints remain tracked separately under #26030. \
    Paywalled Comput. Complexity 2017/2018 editions were not directly inspected; locators follow \
    arXiv:1508.00690v2 and arXiv:1512.03531v6."

open Cslib.NoncommutativeRank in
register_result "derksen-makam-blowup-concavity-and-upper-bound" where
  title := "Derksen-Makam blow-up concavity, step-down, and d >= n - 1 full-rank blow-up witness \
    bound"
  topic := "algebraic complexity"
  sources := [
    { paper := DerksenMakam2017,
      theorem := "Lemma 2.7, Lemma 2.9, Proposition 2.10, and Theorem 1.8 (blow-up rank and \
        determinant nonvanishing witness form)",
      locator := "arXiv:1512.03393v1, §1 p. 3 & §2 pp. 5–7" }
  ]
  theorems := [
    blowUpRank_mono_right,
    blowUpRank_mono_left,
    blowUpRank_concave_right,
    blowUpRank_concave_left,
    blowUpRank_eq_of_blowUpRank_one_one_eq_one,
    blowUpRank_step_down,
    isFullNCRank_iff_blowUpRank_eq,
    isFullNCRank_iff_exists_blowUp_det_ne_zero,
    exists_blowUp_det_ne_zero_of_isFullNCRank
  ]
  corollaries := [
    ncRank_eq_one_of_maxRank_eq_one,
    blowUpRank_transpose,
    mul_blowUpRank_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by codex-edemaine-fidelity-26158 (@edemaine, \
    agent review, not human review) on 2027-01-02 at PR #26044 head 81a98a8cf6c0 against \
    DerksenMakam2017 arXiv:1512.03393v1 §1 p. 3 Thm. 1.8 and §2 pp. 5–7 Lemmas 2.7, 2.9 and \
    Prop. 2.10."
  scope := "Formalizes the blow-up rank and determinant nonvanishing witness side of \
    DerksenMakam2017: monotonicity (blowUpRank_mono_right, blowUpRank_mono_left, arbitrary field) \
    and discrete concavity (blowUpRank_concave_right, blowUpRank_concave_left, [Infinite K], \
    Lemma 2.7); rank-1 rigidity (blowUpRank_eq_of_blowUpRank_one_one_eq_one, arbitrary field, \
    Lemma 2.9); d + 1 to d step-down (blowUpRank_step_down, [Infinite K] with (d : K) ≠ 0 and \
    |α| ≤ d + 1, Proposition 2.10); and for 0 < d with |α| - 1 ≤ d over [CharZero K], full \
    noncommutative rank IsFullNCRank A holds if and only if blowUpRank A d d = |α| * d \
    (isFullNCRank_iff_blowUpRank_eq) or equivalently some d × d blow-up has nonzero determinant \
    (isFullNCRank_iff_exists_blowUp_det_ne_zero, uniform witness d = max 1 (|α| - 1) in \
    exists_blowUp_det_ne_zero_of_isFullNCRank). Explicitly not formalized here: matrix \
    semi-invariant rings, null cones, polynomial generating degree bounds, and \
    positive-characteristic versions of Theorem 1.8. Paywalled Adv. Math. 2017 pagination was \
    not directly inspected; locators follow arXiv:1512.03393v1."

open Cslib.NoncommutativeRank in
register_result "derksen-makam-blowup-lower-bound" where
  title := "Derksen-Makam explicit blow-up witness lower bound (minimum invertible size \
    floor(sqrt(n + 1)))"
  topic := "algebraic complexity"
  sources := [
    { paper := DerksenMakam2017,
      theorem := "Lemma 4.2 and Theorem 1.10 (blow-up rank and determinant nonvanishing witness \
        lower bound)",
      locator := "arXiv:1512.03393v1, §1 p. 3 & §4 pp. 8–12" }
  ]
  theorems := [
    exists_blowUp_det_ne_zero_with_first_one,
    blowUpRank_derksenMakamTuple_lt,
    blowUpRank_derksenMakamTuple_eq,
    isFullNCRank_derksenMakamTuple,
    exists_fullNCRank_blowUp_lower_bound
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by codex-edemaine-fidelity-26158 (@edemaine, \
    agent review, not human review) on 2027-01-02 at PR #26044 head 81a98a8cf6c0 against \
    DerksenMakam2017 arXiv:1512.03393v1 §1 p. 3 Thm. 1.10 and §4 pp. 8–12 Lemma 4.2."
  scope := "Formalizes Lemma 4.2 (exists_blowUp_det_ne_zero_with_first_one, over [Infinite K]) \
    and the explicit (d + 1)-tuple derksenMakamTuple K d of (d² - 1) × (d² - 1) matrices \
    realizing Derksen-Makam §4 (F_d): every k × k blow-up with 1 ≤ k < d is singular over any \
    field K (blowUpRank_derksenMakamTuple_lt), the tuple has full noncommutative rank over any \
    field K (isFullNCRank_derksenMakamTuple), its d × d blow-up has full rank over any infinite \
    field K (blowUpRank_derksenMakamTuple_eq), and padding to arbitrary n : ℕ over [Infinite K] \
    gives an n × n full-ncRank tuple invertible at d = ⌊√(n + 1)⌋ and singular for all 1 ≤ k < d \
    (exists_fullNCRank_blowUp_lower_bound). Proves the blow-up rank / determinant nonvanishing \
    witness lower bound for IsFullNCRank only; matrix semi-invariant ring and null-cone degree \
    claims are not formalized here. Paywalled Adv. Math. 2017 pagination was not directly \
    inspected; locators follow arXiv:1512.03393v1."

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-small-norm-integer-blowup-witness" where
  title := "GGOW small-norm nonnegative integer blow-up witness via Combinatorial Nullstellensatz"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Corollary 2.16 (integer/real specialization and blow-up determinant step)",
      locator := "arXiv:1511.03730v4, §2.3 p. 25" }
  ]
  theorems := [
    exists_nonneg_int_blowUp_witness_of_det_ne_zero,
    exists_small_norm_blowUp_witness_of_not_isRankDecreasing
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by codex-edemaine-fidelity-26158 (@edemaine, \
    agent review, not human review) on 2027-01-02 at PR #26044 head 81a98a8cf6c0 against \
    GargGurvitsOliveiraWigderson2020 arXiv:1511.03730v4 §2.3 p. 25 Cor. 2.16."
  scope := "Formalizes the integer/real specialization of Corollary 2.16 (arXiv:1511.03730v4, \
    §2.3 p. 25) and its internal blow-up determinant step. For any integer tuple \
    A : Fin m → Matrix (Fin n) (Fin n) ℤ with an invertible d × d real blow-up, \
    exists_nonneg_int_blowUp_witness_of_det_ne_zero applies Combinatorial Nullstellensatz \
    (GridNullstellensatz.schauz_lason_grid_coeff, specializing the background Lemma 2.15 \
    statement) to produce nonnegative integer matrices D of size d × d with \
    det (∑ i, D i ⊗ₖ A i) ≠ 0 and ∑ i, ∑ k, ∑ l, (D i k l)^2 ≤ n^2 * d; this proves only the \
    blow-up determinant specialization used inside the proof of Corollary 2.16, not the general \
    multivariate complex polynomial Combinatorial Nullstellensatz of Lemma 2.15 over \
    ℂ[x₁, ..., xₙ]. Combining this step with Derksen-Makam's explicit witness size \
    d = max 1 (n - 1) yields exists_small_norm_blowUp_witness_of_not_isRankDecreasing whenever \
    ¬ IsRankDecreasing A 1 over ℝ. Explicitly restricted relative to Corollary 2.16: the paper \
    applies to arbitrary complex matrices A₁, ..., Aₘ ∈ Mₙ(ℂ), whereas this formalization is \
    restricted to integer tuples A : Fin m → Matrix (Fin n) (Fin n) ℤ with real \
    ¬ IsRankDecreasing (while strengthening the witness dimension to explicit d = max 1 (n - 1)). \
    FoCM 2020 journal pagination was not directly inspected; locator follows arXiv:1511.03730v4 \
    p. 25."

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-unconditional-capacity-lower-bounds" where
  title := "Unconditional GGOW capacity lower bounds for rank non-decreasing integer Kraus tuples"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Theorem 2.18 and Theorem 2.20",
      locator := "arXiv:1511.03730v4, §2.3 pp. 26–28" }
  ]
  theorems := [
    inv_pow_le_capacity_of_not_isRankDecreasing,
    inv_pow_le_capacity_rightNorm_of_not_isRankDecreasing
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by codex-edemaine-fidelity-26158 (@edemaine, \
    agent review, not human review) on 2027-01-02 at PR #26044 head 81a98a8cf6c0 against \
    GargGurvitsOliveiraWigderson2020 arXiv:1511.03730v4 §2.3 pp. 26–28 Thms. 2.18 and 2.20."
  scope := "Discharges the blow-up witness hypotheses of OperatorScaling.lean to establish \
    unconditional capacity lower bounds for every rank non-decreasing integer Kraus tuple \
    A : Fin m → Matrix (Fin n) (Fin n) ℤ with 1 ≤ n: ((n : ℝ)^(2 * n))⁻¹ ≤ capacity A \
    (inv_pow_le_capacity_of_not_isRankDecreasing, Theorem 2.18) and, when |A i r c| ≤ M for all \
    i, r, c, ((M * m * n : ℝ)^(3 * n))⁻¹ ≤ capacity (rightNorm A) \
    (inv_pow_le_capacity_rightNorm_of_not_isRankDecreasing, Theorem 2.20). Formulated over real \
    Kraus tuples embedded from ℤ using real transpose in place of complex adjoint. FoCM 2020 \
    journal pagination was not directly inspected; locators follow arXiv:1511.03730v4."

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-exact-algorithm-g-stopping-criterion" where
  title := "Unconditional exact real-arithmetic Algorithm G stopping criterion for integer Kraus \
    tuples"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Theorem 2.14 (exact real-arithmetic stopping criterion)",
      locator := "arXiv:1511.03730v4, §2.2 p. 24" }
  ]
  theorems := [
    exists_exactIter_dsDist_lt_iff,
    exists_exactIter_dsDist_lt_iff_isFullNCRank
  ]
  corollaries := [
    isRankDecreasing_iff_hasShrunkSubspace,
    ncRank_eq_sub_maxRankDecrease,
    maxRankDecrease_eq_sub_ncRank,
    isFullNCRank_iff_not_isRankDecreasing,
    ncRank_rat_eq_real,
    isFullNCRank_rat_iff_not_isRankDecreasing,
    sub_maxRankDecreaseVia_eq_ncRank
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source review by codex-edemaine-fidelity-26158 (@edemaine, \
    agent review, not human review) on 2027-01-02 at PR #26044 head 81a98a8cf6c0 against \
    GargGurvitsOliveiraWigderson2020 arXiv:1511.03730v4 §2.2 p. 24 Thm. 2.14."
  scope := "Formalizes the unconditional exact real-arithmetic stopping criterion of GGOW \
    Theorem 2.14 for every integer Kraus tuple A : Fin m → Matrix (Fin n) (Fin n) ℤ with 1 ≤ n \
    and |A i r c| ≤ M: ∃ j ≤ ggowIterBound n m M, dsDist (exactIter A j) < 1 / (12 * n) holds if \
    and only if ¬ IsRankDecreasing A 1 (exists_exactIter_dsDist_lt_iff), equivalently \
    IsFullNCRank over ℚ (exists_exactIter_dsDist_lt_iff_isFullNCRank), with zero blow-up \
    hypothesis. Corollaries record the exact ℝ/ℚ bridges between OperatorScaling and \
    Cslib.NoncommutativeRank. Explicitly not formalized here: finite-precision dyadic truncation \
    and Algorithm G' (in OperatorScalingTruncation.lean) and polynomial-time runtime, \
    which are outside this entry. FoCM 2020 journal pagination was not directly inspected; \
    locators follow arXiv:1511.03730v4."
