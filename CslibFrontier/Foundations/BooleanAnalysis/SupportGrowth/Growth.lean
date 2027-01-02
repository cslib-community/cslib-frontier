/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.SupportGrowth.Multilinear
public import CslibFrontier.Foundations.BooleanAnalysis.SupportGrowth.Prediction
public import CslibFrontier.Foundations.LinearAlgebra.ProjectionTrace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Minimal

/-!
# Supports of low degree grow slowly

Free each coordinate of the cube independently with probability at most `η`. The cylinder of a
support `B` of degree `k` along the freed coordinates then has expected cubeDensity at most
`exp (3 k η^(1/3))` times that of `B` (`Cslib.BitString.expect_density_cylinder_le`), whatever
the number of variables. Equivalently, the chance of an *escape*, that a uniform point is a zero
of a real polynomial of degree `k` which can be made nonzero by changing only freed coordinates,
is at most `3 k η^(1/3)` (`Cslib.BitString.escapeProb_le`). Modulo a prime both fail: the zeros of
`x₁ + ⋯ + xₙ` stay escapable with probability near `1 / p`.

The proof compares two bounds on the prediction function `g(x) = ‖Π_B vₓ‖²` of
`CslibFrontier.Foundations.BooleanAnalysis.SupportGrowth.Prediction`. Its mean is little more
than the cubeDensity of `B` (Lemma 4.2), because the values on `B` of a polynomial `q` of degree `j`
are recorded in the product `Q q`, which has degree `j + k` and lives on `B`, so they carry at
most a fraction of the dimension proportional to the cubeDensity of `B` (Lemma 4.1, the *affine
Hilbert function* bound `Cslib.BitString.hilbert_le`). And `g` is large wherever an escape is
likely (Lemma 4.3), because an escape offers a route of at most `k` flips into `B`, and two
independent routes overlap little.

This is Section 4 and Lemma 2.1 of [AnthropicCryptoNotes2026OrProbabilisticDegree].

## Main definitions

* `Cslib.BitString.hilbert`: the affine Hilbert function of a set of points.
* `Cslib.BitString.escapeProb`: the chance of an escape.

## Main results

* `Cslib.BitString.hilbert_le`: **Lemma 4.1**.
* `Cslib.BitString.expect_explained_le`: **Lemma 4.2**.
* `Cslib.BitString.prob_mem_cylinder_le`: **Lemma 4.3**.
* `Cslib.BitString.expect_density_cylinder_le`: **Lemma 2.1**, the growth of supports.
* `Cslib.BitString.escapeProb_le`: escapes are unlikely.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Lemma 2.1 and Section 4][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.BitString

open Finset Module RealInnerProductSpace Cslib.Probability Cslib.ForMathlib.Submodule
open EuclideanSpace (basisFun)
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t η : ℝ} {k j : ℕ} {B : Set (ι → Bool)}

/-! ### Lemma 4.1: the affine Hilbert function -/

/-- Keep only the values on `B`. -/
noncomputable def valuesOn (B : Set (ι → Bool)) : ((ι → Bool) → ℝ) →ₗ[ℝ] B → ℝ :=
  LinearMap.funLeft ℝ ℝ Subtype.val

omit [Fintype ι] [DecidableEq ι] in
theorem mem_ker_valuesOn {q : (ι → Bool) → ℝ} :
    q ∈ LinearMap.ker (valuesOn B) ↔ ∀ x ∈ B, q x = 0 := by
  simp [valuesOn, funext_iff]

variable (B) in
/-- The affine Hilbert function `hⱼ` of `B`: the dimension of the space of values on `B` of the
functions of degree at most `j`. -/
noncomputable def hilbert (j : ℕ) : ℕ :=
  finrank ℝ ((lowDegree ℝ ι j).map (valuesOn B))

/-- A function of degree `j` has at most a fraction `Nⱼ / 2ⁿ` of its squared length on any one
point, where `Nⱼ` is the number of sets of at most `j` variables. -/
theorem sq_apply_le_of_mem_lowDegree {q : (ι → Bool) → ℝ} (hq : q ∈ lowDegree ℝ ι j)
    (x : ι → Bool) :
    q x ^ 2 ≤ (#{S : Finset ι | #S ≤ j} : ℝ) / 2 ^ Fintype.card ι * ∑ y, q y ^ 2 := by
  have low := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hq
  calc q x ^ 2 = (∑ S with #S ≤ j, fourierCoeff q S * chi ℝ S x) ^ 2 := by
        rw [sum_filter_of_ne fun S _ ne => not_lt.1 fun h => ne (by rw [low S h, zero_mul]),
          sum_fourierCoeff_mul_chi]
    _ ≤ (∑ S with #S ≤ j, fourierCoeff q S ^ 2) * ∑ S with #S ≤ j, chi ℝ S x ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (𝔼 y, q y ^ 2) * #{S : Finset ι | #S ≤ j} := by
        have hchi : ∑ S with #S ≤ j, chi ℝ S x ^ 2 = #{S : Finset ι | #S ≤ j} := by
          simp [sq, chi_mul_self]
        rw [hchi]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [expect_sq_eq_sum_fourierCoeff_sq]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = _ := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool]
        push_cast
        ring

/-- **Lemma 4.1.** For a support `B` of degree `k`, `hⱼ ≤ μ(B) N_{j+k}`. -/
theorem hilbert_le (hB : IsSupport k B) (j : ℕ) :
    (hilbert B j : ℝ) ≤ cubeDensity B * #{S : Finset ι | #S ≤ j + k} := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := hB
  -- The product `Q q` is zero exactly when `q` vanishes on `B`, so `Q 𝒫ⱼ` has dimension `hⱼ`.
  let timesQ : ((ι → Bool) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι → Bool) :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ Q
  have ker : LinearMap.ker (valuesOn (Function.support Q)) = LinearMap.ker timesQ := by
    ext q
    rw [mem_ker_valuesOn]
    simp [timesQ, funext_iff, or_iff_not_imp_left]
  have dim : hilbert (Function.support Q) j = finrank ℝ ((lowDegree ℝ ι j).map timesQ) := by
    have h1 := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker
      (valuesOn (Function.support Q)) (lowDegree ℝ ι j)
    have h2 := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker timesQ (lowDegree ℝ ι j)
    rw [ker] at h1
    unfold hilbert
    omega
  calc (hilbert (Function.support Q) j : ℝ)
      ≤ ∑ x, (if x ∈ Function.support Q then 1 else 0) *
          ((#{S : Finset ι | #S ≤ j + k} : ℝ) / 2 ^ Fintype.card ι) := by
        rw [dim]
        refine finrank_le_sum _ _ (fun x => by positivity) ?_
        rintro _ ⟨q, hq, rfl⟩ x
        by_cases hx : Q x = 0
        · simp [timesQ, hx]
        · rw [ite_eq_left (Function.mem_support.2 hx), one_mul, EuclideanSpace.real_norm_sq_eq]
          have := sq_apply_le_of_mem_lowDegree (mul_mem_lowDegree hq hQ) x
          simpa [timesQ, mul_comm] using this
    _ = _ := by
        rw [← sum_mul, cubeDensity, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
          Fintype.card_bool]
        push_cast
        ring

/-! ### Lemma 4.2: the mean of `g` -/

/-- The vector whose inner product with each `vₓ` is `q x`. -/
noncomputable def dualVec (t : ℝ) : ((ι → Bool) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Finset ι) where
  toFun q := WithLp.toLp 2 fun S => fourierCoeff q S / √(fourierWeight t S)
  map_add' q q' := PiLp.ext fun S =>
    (congrArg (· / _) (fourierCoeff_add q q' S)).trans (add_div _ _ _)
  map_smul' c q := PiLp.ext fun S =>
    (congrArg (· / _) (fourierCoeff_const_mul c q S)).trans (mul_div_assoc _ _ _)

theorem inner_pointVec_dualVec (ht : 0 < t) (q : (ι → Bool) → ℝ) (x : ι → Bool) :
    ⟪pointVec t x, dualVec t q⟫ = q x := by
  rw [← sum_fourierCoeff_mul_chi q x]
  simp only [PiLp.inner_apply, pointVec_apply, RCLike.inner_apply, conj_trivial]
  refine sum_congr rfl fun S _ => ?_
  change fourierCoeff q S / √(fourierWeight t S) * (√(fourierWeight t S) * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (fourierWeight_pos ht S)).ne']

/-- A function that vanishes on `B` gives a direction orthogonal to `V_B`. -/
theorem dualVec_mem_orthogonal (ht : 0 < t) {q : (ι → Bool) → ℝ} (zero : ∀ x ∈ B, q x = 0) :
    dualVec t q ∈ (revealed t B)ᗮ := by
  refine (Submodule.isOrtho_span.2 ?_).ge (Submodule.mem_span_singleton_self _)
  rintro _ ⟨x, hx, rfl⟩ _ rfl
  rw [inner_pointVec_dualVec ht, zero x hx]

omit [DecidableEq ι] in
/-- The degrees up to `j` contribute at most `hⱼ` to the trace of the projection onto `V_B`. -/
theorem partial_trace_le (ht : 0 < t) (B : Set (ι → Bool)) (j : ℕ) :
    ∑ S with #S ≤ j, projDiag (revealed t B) S ≤ hilbert B j := by
  classical
  let vanishing := lowDegree ℝ ι j ⊓ LinearMap.ker (valuesOn B)
  have injective : Function.Injective (dualVec (ι := ι) t) := fun q q' h => funext fun x => by
    have := congrArg (⟪pointVec t x, ·⟫) h
    simpa only [inner_pointVec_dualVec ht] using this
  have dim : (hilbert B j + finrank ℝ (vanishing.map (dualVec t)) : ℝ) =
      #{S : Finset ι | #S ≤ j} := by
    rw [← (Submodule.equivMapOfInjective _ injective vanishing).finrank_eq,
      ← finrank_lowDegree (K := ℝ)]
    exact_mod_cast Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker (valuesOn B)
      (lowDegree ℝ ι j)
  have trace : finrank ℝ (vanishing.map (dualVec t)) ≤
      ∑ S, if #S ≤ j then projDiag (revealed t B)ᗮ S else 0 := by
    refine finrank_le_sum _ _ (fun S => ite_nonneg (projDiag_nonneg S) le_rfl) ?_
    rintro _ ⟨q, ⟨low, zero⟩, rfl⟩ S
    split_ifs with hS
    · exact sq_apply_le_of_mem (dualVec_mem_orthogonal ht (mem_ker_valuesOn.1 zero)) S
    · simp [dualVec, fourierCoeff_eq_zero_of_mem_lowDegree low (not_le.1 hS)]
  rw [← sum_filter] at trace
  simp only [projDiag_orthogonal] at trace
  rw [sum_sub_distrib, sum_const, nsmul_one] at trace
  linarith

/-- Summation by parts: a sum with geometric weights is a positive combination of partial
sums. -/
private theorem hasSum_partial_sums {α : Type*} [Fintype α] (h0 : 0 ≤ t) (h1 : t < 1)
    (level : α → ℕ) (p : α → ℝ) :
    HasSum (fun j => (1 - t) * t ^ j * ∑ a with level a ≤ j, p a) (∑ a, t ^ level a * p a) := by
  simp only [sum_filter, Finset.mul_sum]
  refine hasSum_sum fun a _ => ?_
  rw [← hasSum_nat_add_iff' (level a),
    sum_eq_zero fun j hj => by rw [ite_eq_right (mem_range.1 hj).not_ge, mul_zero], sub_zero]
  convert (hasSum_geometric_of_lt_one h0 h1).mul_left ((1 - t) * t ^ level a * p a) using 1
  · ext j
    rw [ite_eq_left (Nat.le_add_left _ _)]
    ring
  · field_simp [(sub_pos.2 h1).ne']

/-- **Lemma 4.2.** For a support of degree `k`, the mean of `g` is at most `μ(B) / tᵏ`. -/
theorem expect_explained_le (hB : IsSupport k B) (h0 : 0 < t) (h1 : t < 1) :
    (𝔼 x, explained t B x) ≤ cubeDensity B / t ^ k := by
  have by_parts : ∑ S, t ^ #S * projDiag (revealed t B) S ≤
      ∑ S : Finset ι, t ^ (#S - k) * cubeDensity B := by
    refine hasSum_le (fun j => ?_) (hasSum_partial_sums h0.le h1 card _)
      (hasSum_partial_sums h0.le h1 (#· - k) _)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.2 h1.le) (pow_nonneg h0.le j))
    calc ∑ S with #S ≤ j, projDiag (revealed t B) S ≤ hilbert B j := partial_trace_le h0 B j
      _ ≤ cubeDensity B * #{S : Finset ι | #S ≤ j + k} := hilbert_le hB j
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
          congr 3
          ext S
          simp only [mem_filter, mem_univ, true_and]
          omega
  have shift (S : Finset ι) : t ^ (#S - k) ≤ t ^ #S / t ^ k := by
    rw [le_div_iff₀ (pow_pos h0 k), ← pow_add]
    exact pow_le_pow_of_le_one h0.le h1.le (by omega)
  calc (𝔼 x, explained t B x) = ∑ S, fourierWeight t S * projDiag (revealed t B) S := by
        simp only [projDiag_eq_norm_sq, explained]
        exact expect_norm_sq_pointVec h0 _
    _ = (∑ S, t ^ #S * projDiag (revealed t B) S) / (1 + t) ^ Fintype.card ι := by
        simp only [fourierWeight, sum_div, div_mul_eq_mul_div]
    _ ≤ (∑ S : Finset ι, t ^ #S / t ^ k * cubeDensity B) / (1 + t) ^ Fintype.card ι :=
        div_le_div_of_nonneg_right (by_parts.trans (sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_right (shift S) (cubeDensity_nonneg B))) (by positivity)
    _ = (∑ S : Finset ι, fourierWeight t S) * (cubeDensity B / t ^ k) := by
        rw [sum_div, Finset.sum_mul]
        exact sum_congr rfl fun S _ => by rw [fourierWeight]; ring
    _ = _ := by rw [sum_fourierWeight h0, one_mul]

/-! ### Lemma 4.3: where escape is likely, prediction is easy -/

omit [Fintype ι] in
/-- A minimal route to a support of degree `k` flips at most `k` coordinates: in coordinates
centred at `x`, it is a minimal monomial of the polynomial. -/
theorem exists_short_route [Finite ι] (hB : IsSupport k B) {x : ι → Bool} {R : Finset ι}
    (hx : x ∈ cylinder B R) : ∃ S ⊆ R, #S ≤ k ∧ flipOn S x ∈ B := by
  have := Fintype.ofFinite ι
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨y, hy, agree⟩ := hx
  have hcomp : (fun z : ι → Bool => Q fun i => xor (x i) (z i)) ∈ lowDegree ℝ ι k := by
    refine comp_mem_lowDegree (fun i => ?_) hQ
    cases hxi : x i
    · simpa [hxi] using bitVal_mem_lowDegree (R := ℝ) i
    · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) i) using 1
      ext z
      cases hz : z i <;> simp [bitVal, hz]
  obtain ⟨P, degree, centered⟩ := Multilinear.exists_eval_eq hcomp
  have value (T : Finset ι) : Q (flipOn T x) = ∑ S with S ⊆ T, P.coeff S := by
    rw [← P.eval_indicator, centered]
    congr 1
    ext i
    by_cases hi : i ∈ T <;> cases hx : x i <;> simp [flipOn_apply, hi, hx]
  obtain ⟨T, inside, rfl⟩ := exists_flipOn_eq agree
  rw [Function.mem_support, value] at hy
  obtain ⟨W, hW, monomial⟩ := exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨S, sub, minimal⟩ := exists_minimal_le_of_wellFoundedLT (P.coeff · ≠ 0) W monomial
  refine ⟨S, sub.trans ((mem_filter.1 hW).2.trans inside),
    degree S (Multilinear.mem_monomials.2 minimal.prop), ?_⟩
  rw [Function.mem_support, value, sum_eq_single_of_mem S (by simp)]
  · exact minimal.prop
  · exact fun S' hS' ne =>
      not_not.1 (minimal.not_prop_of_lt (lt_of_le_of_ne (mem_filter.1 hS').2 ne))

/-- The estimate of `vₓ` along the route `S`. -/
noncomputable def estimate (t : ℝ) (x : ι → Bool) (S : Finset ι) : EuclideanSpace ℝ (Finset ι) :=
  (correlation t ^ #S)⁻¹ • pointVec t (flipOn S x)

omit [Fintype ι] [DecidableEq ι] in
theorem correlation_pos (h0 : 0 < t) (h1 : t < 1) : 0 < correlation t :=
  div_pos (sub_pos.2 h1) (by positivity)

omit [Fintype ι] [DecidableEq ι] in
theorem one_le_inv_correlation_sq (h0 : 0 < t) (h1 : t < 1) : 1 ≤ (correlation t ^ 2)⁻¹ := by
  have pos := correlation_pos h0 h1
  exact (one_le_inv₀ (by positivity)).2
    (pow_le_one₀ pos.le ((div_le_one (by positivity)).2 (by linarith)))

/-- Each coordinate that two routes share multiplies the inner product of their estimates by
`1 / ρ²`. -/
theorem inner_estimate (h0 : 0 < t) (h1 : t < 1) (x : ι → Bool) (S S' : Finset ι) :
    ⟪estimate t x S, estimate t x S'⟫ = (correlation t ^ 2)⁻¹ ^ #(S ∩ S') := by
  have ne := (correlation_pos h0 h1).ne'
  have distance : #S + #S' = hammingDist (flipOn S x) (flipOn S' x) + 2 * #(S ∩ S') := by
    have differ : ({i | flipOn S x i ≠ flipOn S' x i} : Finset ι) = (S ∪ S') \ (S ∩ S') := by
      ext i
      rw [Finset.mem_filter, flipOn_apply, flipOn_apply]
      by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp [h, h']
    rw [hammingDist, differ, two_mul, ← add_assoc, card_sdiff_add_card_eq_card inter_subset_union,
      card_union_add_card_inter]
  rw [estimate, estimate, real_inner_smul_left, real_inner_smul_right, inner_pointVec h0,
    ← mul_assoc, ← mul_inv, ← pow_add, distance, pow_add, pow_mul, inv_pow]
  field_simp

/-- **Lemma 4.3.** The chance of reaching `B` from `x` by changing freed coordinates is at most
`βᵏ g(x)`, where `β = 1 + η (1 / ρ² - 1)`. -/
theorem prob_mem_cylinder_le (hB : IsSupport k B) (h0 : 0 < t) (h1 : t < 1) (hη : 0 ≤ η)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hpη : ∀ i, p i ≤ η) (x : ι → Bool) :
    (randomSubset p hp).prob (fun R => x ∈ cylinder B R) ≤
      (1 + η * ((correlation t ^ 2)⁻¹ - 1)) ^ k * explained t B x := by
  classical
  have hc := one_le_inv_correlation_sq h0 h1
  have hβ : 1 ≤ 1 + η * ((correlation t ^ 2)⁻¹ - 1) :=
    le_add_of_nonneg_right (mul_nonneg hη (sub_nonneg.2 hc))
  choose! route inside short arrives using fun R => exists_short_route hB (x := x) (R := R)
  refine le_mul_norm_starProjection_sq (randomSubset p hp)
    (z := fun R => if x ∈ cylinder B R then estimate t x (route R) else 0)
    (pow_nonneg (by linarith) k) (fun R => ?mem) ?first ?second
  case mem =>
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, arrives R h, rfl⟩)
    · exact Submodule.zero_mem _
  case first =>
    have start : pointVec t x = estimate t x ∅ := by simp [estimate]
    rw [FinDist.prob_eq_expect_ite]
    refine FinDist.expect_congr _ fun R => ?_
    by_cases h : x ∈ cylinder B R <;> simp [h, start, inner_estimate h0 h1]
  case second =>
    rw [FinDist.prob_eq_expect_ite, ← FinDist.expect_mul_const]
    refine FinDist.expect_mono _ fun R => ?_
    by_cases h : x ∈ cylinder B R
    · simp only [h, ↓reduceIte, one_mul]
      calc _ ≤ (randomSubset p hp).expect fun R' => (correlation t ^ 2)⁻¹ ^ #(route R ∩ R') := by
            refine FinDist.expect_mono _ fun R' => ?_
            split_ifs with h'
            · rw [inner_estimate h0 h1]
              exact pow_le_pow_right₀ hc (card_le_card (inter_subset_inter_left (inside R' h')))
            · exact (inner_zero_right _).trans_le (pow_nonneg (by linarith) _)
        _ ≤ (1 + η * ((correlation t ^ 2)⁻¹ - 1)) ^ #(route R) :=
            expect_pow_card_inter_le hp hpη hc _
        _ ≤ _ := pow_le_pow_right₀ hβ (short R h)
    · simp [h, FinDist.expect_const]

/-! ### Lemma 2.1: the growth of supports -/

/-- If every rate is `0`, the random subset is empty. -/
private theorem expect_randomSubset_of_forall_eq_zero {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (zero : ∀ i, p i = 0) (g : Finset ι → ℝ) : (randomSubset p hp).expect g = g ∅ := by
  rw [expect_randomSubset, FinDist.expect, sum_eq_single fun _ => false]
  · simp [zero]
  · intro R _ ne
    obtain ⟨i, hi⟩ : ∃ i, R i = true := by
      by_contra! h
      exact ne (funext fun i => by simpa using h i)
    rw [FinDist.pi_pmf, prod_eq_zero (mem_univ i) (by simp [hi, zero]), zero_mul]
  · simp

/-- The choice `ρ = tanh s`, that is `t = exp (-2 s)`, makes `1 / ρ² - 1` equal to
`1 / sinh² s`. -/
private theorem inv_correlation_sq {s : ℝ} (hs : 0 < s) :
    (correlation (Real.exp s ^ 2)⁻¹ ^ 2)⁻¹ - 1 = 1 / Real.sinh s ^ 2 := by
  have : Real.exp s ^ 2 - 1 ≠ 0 :=
    (sub_pos.2 (one_lt_pow₀ (Real.one_lt_exp_iff.2 hs) two_ne_zero)).ne'
  have := Real.exp_pos s
  rw [correlation, Real.sinh_eq, Real.exp_neg]
  field_simp
  ring

/-- **Lemma 2.1 (growth of supports).** Freeing each coordinate independently with probability
at most `η ≤ 1` enlarges a support `B` of degree `k` by an expected factor of at most
`exp (3 k η^(1/3))`. -/
theorem expect_density_cylinder_le (hB : IsSupport k B) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hpη : ∀ i, p i ≤ η) :
    ((randomSubset p hp).expect fun R => cubeDensity (cylinder B R)) ≤
      Real.exp (3 * k * η ^ (1 / 3 : ℝ)) * cubeDensity B := by
  obtain rfl | pos := hη.1.eq_or_lt
  · rw [expect_randomSubset_of_forall_eq_zero hp fun i => le_antisymm (hpη i) (hp i).1]
    simp
  have cube : (η ^ (1 / 3 : ℝ)) ^ 3 = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le]
    norm_num
  have hs := Real.rpow_pos_of_pos pos (1 / 3)
  generalize η ^ (1 / 3 : ℝ) = s at *
  set t := (Real.exp s ^ 2)⁻¹
  have h0 : 0 < t := by positivity
  have h1 : t < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Real.one_lt_exp_iff.2 hs) two_ne_zero)
  have hβ : 1 + η * (1 / Real.sinh s ^ 2) ≤ Real.exp s :=
    calc 1 + η * (1 / Real.sinh s ^ 2) ≤ 1 + η * (1 / s ^ 2) := by
          gcongr
          exact Real.self_le_sinh_iff.2 hs.le
      _ = s + 1 := by rw [← cube]; field_simp; ring
      _ ≤ Real.exp s := Real.add_one_le_exp s
  have hswap : ((randomSubset p hp).expect fun R => cubeDensity (cylinder B R)) =
      𝔼 x, (randomSubset p hp).prob fun R => x ∈ cylinder B R := by
    classical
    simp only [cubeDensity, FinDist.prob_eq_expect_ite, FinDist.expect, mul_expect]
    rw [expect_sum_comm]
  calc ((randomSubset p hp).expect fun R => cubeDensity (cylinder B R))
      = 𝔼 x, (randomSubset p hp).prob fun R => x ∈ cylinder B R := hswap
    _ ≤ 𝔼 x, Real.exp s ^ k * explained t B x := by
        refine expect_le_expect fun x _ => (prob_mem_cylinder_le hB h0 h1 hη.1 hp hpη x).trans ?_
        rw [inv_correlation_sq hs]
        exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)
    _ ≤ Real.exp s ^ k * (cubeDensity B / t ^ k) := by
        rw [← mul_expect]
        gcongr
        exact expect_explained_le hB h0 h1
    _ = Real.exp (3 * k * s) * cubeDensity B := by
        rw [show (3 * k : ℝ) = (3 * k : ℕ) by simp, Real.exp_natCast_mul, inv_pow, div_inv_eq_mul]
        ring

/-! ### Escapes -/

/-- The chance of an escape from the zeros of `f`: a uniformly random point is a zero of `f`,
and `f` can be made nonzero by changing coordinates in an `η`-random subset. -/
noncomputable def escapeProb (f : (ι → Bool) → ℝ) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  (randomSubset (fun _ => η) fun _ => hη).expect fun R =>
    cubeDensity (cylinder (Function.support f) R \ Function.support f)

/-- **Escapes are unlikely.** For a real function of degree at most `k` on the cube, the chance
of an escape along an `η`-random subset is at most `3 k η^(1/3)`, whatever the number of
variables. -/
theorem escapeProb_le {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : escapeProb f η hη ≤ 3 * k * η ^ (1 / 3 : ℝ) := by
  set δ := 3 * k * η ^ (1 / 3 : ℝ)
  set grown := (randomSubset (fun _ => η) fun _ => hη).expect fun R =>
    cubeDensity (cylinder (Function.support f) R)
  have hδ : 0 ≤ δ := mul_nonneg (by positivity) (Real.rpow_nonneg hη.1 _)
  have slow : Real.exp (-δ) * grown ≤ cubeDensity (Function.support f) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos δ)]
    exact expect_density_cylinder_le ⟨f, hf, rfl⟩ hη (fun _ => hη) fun _ => le_rfl
  have hgrown : 0 ≤ grown := FinDist.expect_nonneg _ fun _ => cubeDensity_nonneg _
  calc escapeProb f η hη = grown - cubeDensity (Function.support f) := by
        simp only [escapeProb, cubeDensity_diff (subset_cylinder _ _), FinDist.expect_sub,
          FinDist.expect_const, grown]
    _ ≤ δ * grown := by
        nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-δ)) hgrown]
    _ ≤ δ := by
        refine mul_le_of_le_one_right hδ ?_
        calc grown ≤ (randomSubset (fun _ => η) fun _ => hη).expect fun _ => (1 : ℝ) :=
              FinDist.expect_mono _ fun _ => cubeDensity_le_one _
          _ = 1 := FinDist.expect_const _ _

end Cslib.BitString
