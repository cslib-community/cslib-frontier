/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Combinators
public import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
public import CslibFrontier.Privacy.DifferentialPrivacy.TabularCombinators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Approximate Laplace Projection (ALP) mechanism: definitions and privacy

This module formalizes the definitions, random rounding error, pure differential privacy, and
OpenDP `Measurement` packaging of the Approximate Laplace Projection (ALP) mechanism of Aumüller,
Lebeda, and Pagh [AumullerLebedaPagh2021, §2, §4] (corresponding to OpenDP's `make_alp_queryable`
sparse-vector primitive). Expected per-entry error and exponential tail guarantees are proved in
`CslibFrontier.Privacy.DifferentialPrivacy.ALPProjectionUtility`.

Given a nonnegative sparse vector `x : ι → ℝ`, the mechanism scales each entry, applies unbiased
random rounding (`stochasticRound`), encodes the resulting integers in unary inside an `s × m`
bit-array via `m` independent hash functions, perturbs every bit with randomized response
(`randomizedResponseLaw`) at flip probability `1 / (α + 2)`, and releases the hash seeds together
with the perturbed bit-array (`alp1Projection`, Algorithm 2; `alpProjection`, Algorithm 4). A
coordinate `i : ι` is estimated by averaging the maximizers of the prefix sum of `±1`-mapped
queried bits (`alp1Estimator`, Algorithm 3; `alpEstimator`, Algorithm 5).

## Main definitions

* `Cslib.Privacy.alpSketchBits`: unary hashed bit-array `z : Fin s × Fin m → Bool`
  [AumullerLebedaPagh2021, Algorithm 2, Step (2)].
* `Cslib.Privacy.alpTruthProb`: randomized-response truthful probability `(α + 1) / (α + 2)` (so
  the flip probability is `1 / (α + 2)`).
* `Cslib.Privacy.alp1FromRounded`, `Cslib.Privacy.alp1Sketch`, `Cslib.Privacy.alp1Projection`:
  post-rounding, fixed-hash, and full `1`-differentially private `ALP1-projection`
  [AumullerLebedaPagh2021, Algorithm 2].
* `Cslib.Privacy.alpProjection`: `ε`-differentially private `ALP-projection` obtained by scaling
  the input vector by `ε` [AumullerLebedaPagh2021, Algorithm 4].
* `Cslib.Privacy.alpPrefixSum`, `Cslib.Privacy.alpMaximizers`,
  `Cslib.Privacy.alp1IntegerEstimate`, `Cslib.Privacy.alp1Estimator`,
  `Cslib.Privacy.alpEstimator`: `ALP1-estimator` and `ALP-estimator`
  [AumullerLebedaPagh2021, Algorithms 3 and 5].
* `Cslib.Privacy.alpGamma`: hash-collision-adjusted parameter `γ = (α + 2) / (1 + α k / s) - 2`.
* `Cslib.Privacy.alpProjectionMeasurement`, `Cslib.Privacy.alpQueryMeasurement`,
  `Cslib.Privacy.alpHistogramMeasurement`: OpenDP-style `Measurement` packages over
  `pureDPMeasure`, `l1DistMetric`, and `symmetricDistanceMetric`.

## Main results

* `Cslib.Privacy.stochasticRound_expected_abs_err`,
  `Cslib.Privacy.stochasticRound_expected_abs_err_le`: exact expected rounding error
  `2 * Int.fract r * (1 - Int.fract r) ≤ 1 / 2` [AumullerLebedaPagh2021, Lemma 2.8].
* `Cslib.Privacy.alp1Sketch_apply_le`,
  `Cslib.Privacy.differentiallyPrivate_alp1Projection`: `ℓ₁`-Lipschitz pointwise likelihood ratio
  and pure `1`-DP of `ALP1-projection` for arbitrary `s`, `m`, and hash functions
  [AumullerLebedaPagh2021, Lemma 4.1].
* `Cslib.Privacy.differentiallyPrivate_alpProjection`: pure `ε`-DP of `ALP-projection` under
  `ℓ₁`-neighboring nonnegative vectors [AumullerLebedaPagh2021, Lemma 4.12].

## Scope and model disclosures

This formalization models the discrete probability distributions of the ALP mechanism over exact
`PMF` laws and exact `ℝ`/`ℤ` arithmetic, parameterized by an abstract finite index type `ι` and
explicit column count `m : ℕ`. It does **not** formalize the Word-RAM access-time bounds
(Lemmas 4.3, 4.14 runtime, Theorem 4.16), hash-seed bit-packing (Lemmas 4.2, 4.13), or Section 5's
combined thresholding data structures (Algorithms 6–9, Theorems 5.10–5.11).

## References

* [M. Aumüller, C. J. Lebeda, and R. Pagh, *Differentially Private Sparse Vectors with Low Error,
  Optimal Space, and Fast Access*][AumullerLebedaPagh2021], §2, §4 (arXiv:2106.10068v2).
-/

open scoped ENNReal unitInterval BigOperators

public section

namespace Cslib.Privacy


section RandomRounding

/-- Exact expected absolute error of `stochasticRound r`:
`E[|r - RandRound(r)|] = 2 * Int.fract r * (1 - Int.fract r)`, maximized at `Int.fract r = 1 / 2`
[AumullerLebedaPagh2021, Lemma 2.8]. -/
theorem stochasticRound_expected_abs_err (r : ℝ) :
    (∑' z : ℤ, (stochasticRound r z).toReal * |r - (z : ℝ)|) =
      2 * Int.fract r * (1 - Int.fract r) := by
  have hsupp : Function.support (fun z : ℤ => (stochasticRound r z).toReal * |r - (z : ℝ)|) ⊆
      ({⌊r⌋, ⌊r⌋ + 1} : Finset ℤ) := by
    intro z hz
    have hne : stochasticRound r z ≠ 0 := by
      intro h0
      apply hz
      simp [h0]
    have hmem := stochasticRound_support_subset r ((PMF.mem_support_iff _ _).mpr hne)
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hmem
  rw [tsum_eq_sum (s := ({⌊r⌋, ⌊r⌋ + 1} : Finset ℤ)) fun z hz => by
    by_contra hnz
    exact hz (hsupp hnz)]
  have hne : (⌊r⌋ : ℤ) ≠ ⌊r⌋ + 1 := by omega
  have h0 : 0 ≤ Int.fract r := Int.fract_nonneg r
  have h1 : Int.fract r < 1 := Int.fract_lt_one r
  have hfx : (⌊r⌋ : ℝ) + Int.fract r = r := Int.floor_add_fract r
  rw [Finset.sum_pair hne, stochasticRound_apply_floor, stochasticRound_apply_floor_add_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le), ENNReal.toReal_ofReal h0]
  have ha1 : |r - (⌊r⌋ : ℝ)| = Int.fract r := by
    rw [show r - (⌊r⌋ : ℝ) = Int.fract r by linarith, abs_of_nonneg h0]
  have ha2 : |r - ((⌊r⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract r := by
    push_cast
    rw [show r - ((⌊r⌋ : ℝ) + 1) = -(1 - Int.fract r) by linarith, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr h1.le)]
  rw [ha1, ha2]
  ring

/-- Expected absolute error of `stochasticRound r` is at most `1 / 2`
[AumullerLebedaPagh2021, Lemma 2.8]. -/
theorem stochasticRound_expected_abs_err_le (r : ℝ) :
    (∑' z : ℤ, (stochasticRound r z).toReal * |r - (z : ℝ)|) ≤ 1 / 2 := by
  rw [stochasticRound_expected_abs_err]
  nlinarith [sq_nonneg (Int.fract r - 1 / 2)]

/-- `stochasticRound x` is supported on nonnegative integers whenever `0 ≤ x`. -/
theorem nonneg_of_mem_support_stochasticRound {x : ℝ} (hx : 0 ≤ x) {z : ℤ}
    (hz : z ∈ (stochasticRound x).support) : 0 ≤ z := by
  have hfl : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  rcases stochasticRound_support_subset x hz with rfl | rfl
  · exact hfl
  · omega

/-- Every sample `z ∈ (stochasticRound x).support` satisfies `z ≤ m` whenever `x ≤ m`. -/
theorem le_of_mem_support_stochasticRound {x : ℝ} {m : ℕ} (hxm : x ≤ (m : ℝ)) {z : ℤ}
    (hz : z ∈ (stochasticRound x).support) : z ≤ (m : ℤ) := by
  rcases hxm.eq_or_lt with rfl | hlt
  · rcases stochasticRound_support_subset (m : ℝ) hz with rfl | rfl
    · simp
    · exfalso
      rw [PMF.mem_support_iff, stochasticRound_apply_floor_add_one, Int.fract_natCast,
        ENNReal.ofReal_zero] at hz
      exact hz rfl
  · have hfl : ⌊x⌋ < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
    rcases stochasticRound_support_subset x hz with rfl | rfl
    · omega
    · omega

/-- `stochasticRound 0 = PMF.pure 0`. -/
@[simp] theorem stochasticRound_zero : stochasticRound 0 = PMF.pure 0 := by
  ext z
  simp [stochasticRound]

end RandomRounding

/-! ### Section 2: ALP mechanism definitions (Algorithms 2–5) -/

section Definitions

/-- Unary hashed bit-array `z : Fin s × Fin m → Bool` of an integer vector `y : ι → ℤ` under hash
functions `h : Fin m → ι → Fin s`: cell `(a, b)` is `true` iff some coordinate `i` has
`b + 1 ≤ y i` and `h b i = a` [AumullerLebedaPagh2021, Algorithm 2, Step (2)]. -/
@[expose] def alpSketchBits {ι : Type*} [Fintype ι] {s m : ℕ}
    (h : Fin m → ι → Fin s) (y : ι → ℤ) : Fin s × Fin m → Bool :=
  fun ab => decide (∃ i : ι, (ab.2.val + 1 : ℤ) ≤ y i ∧ h ab.2 i = ab.1)

/-- Truthful probability `q = (α + 1) / (α + 2) ∈ (0, 1)` used in ALP randomized response so that
the bit-flip probability is `1 - q = 1 / (α + 2)` [AumullerLebedaPagh2021, Algorithm 2, Step (3)].
-/
@[expose] noncomputable def alpTruthProb {α : ℝ} (hα : 0 < α) : I :=
  ⟨(α + 1) / (α + 2), by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Post-rounding stage of `ALP1-projection`: given an integer vector `y : ι → ℤ`, sample
independent hash seeds `seeds : Fin m → Seed`, form the unary hashed bit-array `alpSketchBits`, and
perturb each bit independently with `randomizedResponseLaw (alpTruthProb hα)`
[AumullerLebedaPagh2021, Algorithm 2, Steps (2)–(3)]. -/
@[expose] noncomputable def alp1FromRounded {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) (y : ι → ℤ) :
    PMF ((Fin m → Seed) × (Fin s × Fin m → Bool)) :=
  (Probability.PMF.piFin seed).bind fun seeds =>
    (Probability.PMF.piFintype fun ab : Fin s × Fin m =>
      randomizedResponseLaw (alpTruthProb hα)
        (alpSketchBits (fun b => hash (seeds b)) y ab)).map (seeds, ·)

/-- Fixed-hash `ALP1-projection` sketch distribution: applies independent
`stochasticRound (x i / α)` to every entry, forms the `s × m` unary hashed bit-array
`alpSketchBits h y`, and perturbs each bit independently with
`randomizedResponseLaw (alpTruthProb hα)` [AumullerLebedaPagh2021, Algorithm 2, Steps (1)–(3)]. -/
@[expose] noncomputable def alp1Sketch {ι : Type*} [Fintype ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (h : Fin m → ι → Fin s) (x : ι → ℝ) :
    PMF (Fin s × Fin m → Bool) :=
  (Probability.PMF.piFintype fun i : ι => stochasticRound (x i / α)).bind fun y =>
    Probability.PMF.piFintype fun ab : Fin s × Fin m =>
      randomizedResponseLaw (alpTruthProb hα) (alpSketchBits h y ab)

/-- Full `1`-differentially private `ALP1-projection` releasing both the independently sampled hash
seeds `seeds : Fin m → Seed` and the perturbed `s × m` bit-array
[AumullerLebedaPagh2021, Algorithm 2]. -/
@[expose] noncomputable def alp1Projection {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) (x : ι → ℝ) :
    PMF ((Fin m → Seed) × (Fin s × Fin m → Bool)) :=
  (Probability.PMF.piFin seed).bind fun seeds =>
    (alp1Sketch hα (fun b => hash (seeds b)) x).map (seeds, ·)

/-- Full `ε`-differentially private `ALP-projection`, scaling each entry by `ε` before invoking
`alp1Projection` [AumullerLebedaPagh2021, Algorithm 4]. -/
@[expose] noncomputable def alpProjection {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (ε : ℝ) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (x : ι → ℝ) : PMF ((Fin m → Seed) × (Fin s × Fin m → Bool)) :=
  alp1Projection hα seed hash (fun i => ε * x i)

/-- Prefix sum `f(n) = ∑_{a < n} (2 * z̃_{h_a(i), a} - 1)` for `n ∈ {0, ..., m}`
[AumullerLebedaPagh2021, Algorithm 3, Step (1)]. -/
@[expose] def alpPrefixSum {ι : Type*} {s m : ℕ} (z : Fin s × Fin m → Bool)
    (h : Fin m → ι → Fin s) (i : ι) (n : Fin (m + 1)) : ℤ :=
  ∑ a : Fin m, if a.val < n.val then (if z (h a i, a) then (1 : ℤ) else -1) else 0

/-- Set `P` of global maximizers of `alpPrefixSum z h i` on `{0, ..., m}`
[AumullerLebedaPagh2021, Algorithm 3, Step (2)]. -/
@[expose] def alpMaximizers {ι : Type*} {s m : ℕ} (z : Fin s × Fin m → Bool)
    (h : Fin m → ι → Fin s) (i : ι) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun n => ∀ a : Fin (m + 1), alpPrefixSum z h i a ≤ alpPrefixSum z h i n

/-- `alpMaximizers` is always nonempty since `Fin (m + 1)` is finite and nonempty. -/
theorem alpMaximizers_nonempty {ι : Type*} {s m : ℕ} (z : Fin s × Fin m → Bool)
    (h : Fin m → ι → Fin s) (i : ι) : (alpMaximizers z h i).Nonempty := by
  obtain ⟨n, -, hn⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
    (alpPrefixSum z h i) Finset.univ_nonempty
  exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, fun a => hn a (Finset.mem_univ a)⟩⟩

/-- Integer estimate `ỹ_i = average(P)` of the rounded scaled entry `y_i`
[AumullerLebedaPagh2021, Algorithm 3, Step (3)]. -/
@[expose] noncomputable def alp1IntegerEstimate {ι : Type*} {s m : ℕ} (z : Fin s × Fin m → Bool)
    (h : Fin m → ι → Fin s) (i : ι) : ℝ :=
  (∑ n ∈ alpMaximizers z h i, (n.val : ℝ)) / ((alpMaximizers z h i).card : ℝ)

/-- `ALP1-estimator` returning `ỹ_i * α` [AumullerLebedaPagh2021, Algorithm 3]. -/
@[expose] noncomputable def alp1Estimator {ι : Type*} {s m : ℕ} (α : ℝ)
    (z : Fin s × Fin m → Bool) (h : Fin m → ι → Fin s) (i : ι) : ℝ :=
  alp1IntegerEstimate z h i * α

/-- `ALP-estimator` returning `ALP1-estimator(z̃, h, i) / ε`
[AumullerLebedaPagh2021, Algorithm 5]. -/
@[expose] noncomputable def alpEstimator {ι : Type*} {s m : ℕ} (α ε : ℝ)
    (z : Fin s × Fin m → Bool) (h : Fin m → ι → Fin s) (i : ι) : ℝ :=
  alp1Estimator α z h i / ε

/-- Hash-collision-adjusted parameter `γ = (α + 2) / (1 + α k / s) - 2` governing the rightward
random walk in the ALP analysis [AumullerLebedaPagh2021, Lemmas 4.7, 4.9–4.11, 4.15]. -/
@[expose] noncomputable def alpGamma (α : ℝ) (k s : ℕ) : ℝ :=
  (α + 2) / (1 + α * (k : ℝ) / (s : ℝ)) - 2

/-- Whenever `0 < α` and `2 * k < s`, the collision-adjusted parameter `alpGamma α k s` is strictly
positive and at most `α`. -/
theorem alpGamma_pos {α : ℝ} (hα : 0 < α) {k s : ℕ} (hs : 2 * k < s) :
    0 < alpGamma α k s := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hks : 2 * (k : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hden : 0 < 1 + α * (k : ℝ) / (s : ℝ) := by positivity
  rw [alpGamma, sub_pos, lt_div_iff₀ hden]
  have hlt : 2 * (α * (k : ℝ) / (s : ℝ)) < α := by
    rw [mul_div_assoc', div_lt_iff₀ hs0]
    nlinarith
  linarith

theorem alpGamma_le {α : ℝ} (hα : 0 ≤ α) (k s : ℕ) : alpGamma α k s ≤ α := by
  have hden : 1 ≤ 1 + α * (k : ℝ) / (s : ℝ) := le_add_of_nonneg_right (by positivity)
  rw [alpGamma, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

end Definitions

/-! ### Section 3: Pure differential privacy and OpenDP `Measurement`s (Lemmas 4.1 and 4.12) -/

section Privacy

/-- On any interval `[k * α, (k + 1) * α]` with `α > 0`, `stochasticRound (t / α)` is the convex
mixture of `PMF.pure (k + 1)` with weight `t / α - k` and `PMF.pure k` with weight
`1 - (t / α - k)`. -/
private theorem stochasticRound_eq_mix_of_mem_Icc {α t : ℝ} (hα : 0 < α) {k : ℕ}
    (hlo : (k : ℝ) * α ≤ t) (hhi : t ≤ ((k + 1 : ℕ) : ℝ) * α) :
    stochasticRound (t / α) =
      Probability.PMF.mix
        ⟨t / α - (k : ℝ),
          sub_nonneg.mpr ((le_div_iff₀ hα).mpr hlo),
          by
            have h1 : t / α ≤ (k : ℝ) + 1 := by
              rw [div_le_iff₀ hα]
              simpa [Nat.cast_add] using hhi
            linarith⟩
        (PMF.pure ((k : ℤ) + 1)) (PMF.pure (k : ℤ)) := by
  have hdiv_lo : (k : ℝ) ≤ t / α := (le_div_iff₀ hα).mpr hlo
  have hdiv_hi : t / α ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hα]
    simpa [Nat.cast_add] using hhi
  rcases hdiv_hi.eq_or_lt with heq | hlt
  · have hcast : t / α = ((k + 1 : ℕ) : ℝ) := by
      rw [heq]
      push_cast
      ring
    have hw : (⟨t / α - (k : ℝ), sub_nonneg.mpr hdiv_lo, by linarith⟩ : I) = 1 := by
      ext
      simp [heq]
    rw [hw]
    ext z
    simp only [stochasticRound, hcast, Int.fract_natCast, Int.floor_natCast,
      Probability.PMF.mix_apply, Set.Icc.coe_one, sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero,
      one_mul, zero_mul, add_zero, zero_add]
    have hfl : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_succ k
    simp [hfl]
  · have hfl : ⌊t / α⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hdiv_lo,
      by exact_mod_cast hlt⟩
    have hfr : Int.fract (t / α) = t / α - (k : ℝ) := by
      rw [Int.fract, hfl]
      simp
    simp only [stochasticRound, hfl]
    congr 1
    ext
    exact hfr

/-- Single-cell randomized-response likelihood ratio under a Bernoulli mixture with weights
`r₁, r₂ ∈ [0, 1]` and ALP truthful probability `q = (α + 1) / (α + 2)`. -/
theorem alp_rr_mix_apply_le {α : ℝ} (hα : 0 < α) (r₁ r₂ : I) (c : Bool) :
    Probability.PMF.mix r₁ (randomizedResponseLaw (alpTruthProb hα) true)
        (randomizedResponseLaw (alpTruthProb hα) false) c ≤
      ENNReal.ofReal (Real.exp (|(r₁ : ℝ) - (r₂ : ℝ)| * α)) *
        Probability.PMF.mix r₂ (randomizedResponseLaw (alpTruthProb hα) true)
          (randomizedResponseLaw (alpTruthProb hα) false) c := by
  set q : ℝ := (α + 1) / (α + 2)
  set p : ℝ := 1 / (α + 2)
  have h1q : 1 - q = p := by
    dsimp only [q, p]
    field_simp
    ring
  have hqp : q - p = α / (α + 2) := by
    dsimp only [q, p]
    field_simp
    ring
  have hp0 : 0 < p := div_pos zero_lt_one (by linarith)
  have hqp0 : 0 < q - p := hqp.symm ▸ div_pos hα (by linarith)
  have hval (r : I) :
      Probability.PMF.mix r (randomizedResponseLaw (alpTruthProb hα) true)
          (randomizedResponseLaw (alpTruthProb hα) false) c =
        ENNReal.ofReal (if c then p + (r : ℝ) * (q - p) else q - (r : ℝ) * (q - p)) := by
    rw [Probability.PMF.mix_apply, randomizedResponseLaw_apply, randomizedResponseLaw_apply,
      show (alpTruthProb hα : ℝ) = q from rfl, h1q]
    cases c <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      rw [← ENNReal.ofReal_mul r.property.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr r.property.2),
        ← ENNReal.ofReal_add (mul_nonneg r.property.1 (by linarith))
          (mul_nonneg (sub_nonneg.mpr r.property.2) (by linarith))] <;>
      congr 1 <;> ring
  rw [hval r₁, hval r₂, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : 1 + |(r₁ : ℝ) - (r₂ : ℝ)| * α ≤ Real.exp (|(r₁ : ℝ) - (r₂ : ℝ)| * α) := by
    linarith [Real.add_one_le_exp (|(r₁ : ℝ) - (r₂ : ℝ)| * α)]
  have hscale : |(r₁ : ℝ) - (r₂ : ℝ)| * (q - p) = |(r₁ : ℝ) - (r₂ : ℝ)| * α * p := by
    rw [hqp]
    dsimp only [p]
    ring
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hr2 : p ≤ q - (r₂ : ℝ) * (q - p) := by nlinarith [r₂.property.2, hqp0]
    have hmul := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ |(r₁ : ℝ) - (r₂ : ℝ)| * α)
    nlinarith [neg_abs_le ((r₁ : ℝ) - (r₂ : ℝ)), hqp0]
  · have hr2 : p ≤ p + (r₂ : ℝ) * (q - p) := by nlinarith [r₂.property.1, hqp0]
    have hmul := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ |(r₁ : ℝ) - (r₂ : ℝ)| * α)
    nlinarith [le_abs_self ((r₁ : ℝ) - (r₂ : ℝ)), hqp0]

/-- Conditioning on all coordinates `j ≠ i` and changing `y i` from `k` to `k + 1` affects at most
the single cell `(h ⟨k, hk⟩ i, ⟨k, hk⟩)` of `alpSketchBits`. -/
private theorem alpSketchBits_update_eq_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {s m : ℕ}
    (h : Fin m → ι → Fin s) (y : ι → ℤ) (i : ι) (k : ℕ) (ab : Fin s × Fin m)
    (hab : ab.2.val ≠ k ∨ ab.1 ≠ h ab.2 i) :
    alpSketchBits h (Function.update y i ((k : ℤ) + 1)) ab =
      alpSketchBits h (Function.update y i (k : ℤ)) ab := by
  simp only [alpSketchBits, decide_eq_decide]
  constructor
  · rintro ⟨j, hj, hhj⟩
    refine ⟨j, ?_, hhj⟩
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self] at hj ⊢
      rcases hab with hne | hne
      · omega
      · exact absurd hhj.symm hne
    · simpa [Function.update_of_ne hji] using hj
  · rintro ⟨j, hj, hhj⟩
    refine ⟨j, ?_, hhj⟩
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self] at hj ⊢
      omega
    · simpa [Function.update_of_ne hji] using hj

/-- Conditional bit-array mixture ratio when `y_i` varies between `k` and `k + 1` with weights
`r₁, r₂ ∈ [0, 1]`. -/
private theorem alp_bitLaw_mix_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (h : Fin m → ι → Fin s) (y₀ : ι → ℤ) (i : ι) (k : ℕ)
    (hy0 : y₀ i = (k : ℤ)) (r₁ r₂ : I) (Z : Fin s × Fin m → Bool) :
    let bitLaw (y : ι → ℤ) : PMF (Fin s × Fin m → Bool) :=
      Probability.PMF.piFintype fun ab =>
        randomizedResponseLaw (alpTruthProb hα) (alpSketchBits h y ab)
    Probability.PMF.mix r₁ (bitLaw (Function.update y₀ i ((k : ℤ) + 1))) (bitLaw y₀) Z ≤
      ENNReal.ofReal (Real.exp (|(r₁ : ℝ) - (r₂ : ℝ)| * α)) *
        Probability.PMF.mix r₂ (bitLaw (Function.update y₀ i ((k : ℤ) + 1))) (bitLaw y₀) Z := by
  intro bitLaw
  set y₁ : ι → ℤ := Function.update y₀ i ((k : ℤ) + 1)
  have hy0_upd : Function.update y₀ i (k : ℤ) = y₀ :=
    funext fun j => by by_cases hj : j = i <;> simp [hj, hy0]
  have hconst_case (heq : bitLaw y₁ Z = bitLaw y₀ Z) :
      Probability.PMF.mix r₁ (bitLaw y₁) (bitLaw y₀) Z ≤
        ENNReal.ofReal (Real.exp (|(r₁ : ℝ) - (r₂ : ℝ)| * α)) *
          Probability.PMF.mix r₂ (bitLaw y₁) (bitLaw y₀) Z := by
    simp only [Probability.PMF.mix_apply, heq, ← add_mul,
      ← ENNReal.ofReal_add r₁.property.1 (sub_nonneg.mpr r₁.property.2),
      ← ENNReal.ofReal_add r₂.property.1 (sub_nonneg.mpr r₂.property.2),
      add_sub_cancel, ENNReal.ofReal_one, one_mul]
    exact le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity)))
  by_cases hkm : k < m
  · let ab₀ : Fin s × Fin m := (h ⟨k, hkm⟩ i, ⟨k, hkm⟩)
    have hagree : ∀ ab ≠ ab₀, alpSketchBits h y₁ ab = alpSketchBits h y₀ ab := fun ab hab =>
      hy0_upd ▸ alpSketchBits_update_eq_of_ne h y₀ i k ab <|
        if hb : ab.2.val = k then Or.inr fun h1 => hab (Prod.ext
          (by rwa [show ab.2 = ⟨k, hkm⟩ from Fin.ext hb] at h1) (Fin.ext hb))
        else Or.inl hb
    have hprod (b : Bool) (y : ι → ℤ) (hval : alpSketchBits h y ab₀ = b)
        (hrest : ∀ ab ≠ ab₀, alpSketchBits h y ab = alpSketchBits h y₀ ab) :
        bitLaw y Z =
          (∏ ab ∈ Finset.univ.erase ab₀,
            randomizedResponseLaw (alpTruthProb hα) (alpSketchBits h y₀ ab) (Z ab)) *
            randomizedResponseLaw (alpTruthProb hα) b (Z ab₀) := by
      rw [Probability.PMF.piFintype_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ab₀),
        mul_comm, hval]
      exact congrArg (· * _) (Finset.prod_congr rfl fun ab hab => by
        rw [hrest ab (Finset.mem_erase.mp hab).1])
    by_cases hcol : alpSketchBits h y₀ ab₀ = true
    · have hcol1 : alpSketchBits h y₁ ab₀ = true := decide_eq_true ⟨i, by simp [y₁, ab₀], rfl⟩
      exact hconst_case (by rw [hprod true y₁ hcol1 hagree, hprod true y₀ hcol fun _ _ => rfl])
    · have htrue1 : alpSketchBits h y₁ ab₀ = true := decide_eq_true ⟨i, by simp [y₁, ab₀], rfl⟩
      have hmix (r : I) : Probability.PMF.mix r (bitLaw y₁) (bitLaw y₀) Z =
          (∏ ab ∈ Finset.univ.erase ab₀,
            randomizedResponseLaw (alpTruthProb hα) (alpSketchBits h y₀ ab) (Z ab)) *
            Probability.PMF.mix r (randomizedResponseLaw (alpTruthProb hα) true)
              (randomizedResponseLaw (alpTruthProb hα) false) (Z ab₀) := by
        simp only [Probability.PMF.mix_apply, hprod true y₁ htrue1 hagree,
          hprod false y₀ (Bool.eq_false_iff.mpr hcol) fun _ _ => rfl]
        ring
      rw [hmix r₁, hmix r₂, mul_left_comm]
      exact mul_le_mul_right (alp_rr_mix_apply_le hα r₁ r₂ (Z ab₀)) _
  · exact hconst_case <| congrArg (· Z) (congrArg Probability.PMF.piFintype (funext fun ab => by
      rw [← hy0_upd, alpSketchBits_update_eq_of_ne h y₀ i k ab (Or.inl (by omega))]))

/-- Single-coordinate, single-interval `[k * α, (k + 1) * α]` likelihood-ratio bound for
`alp1Sketch` [AumullerLebedaPagh2021, Lemma 4.1, base case]. -/
private theorem alp1Sketch_apply_update_le_of_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s m : ℕ} {α : ℝ} (hα : 0 < α) (h : Fin m → ι → Fin s) (x : ι → ℝ) (i : ι) (k : ℕ)
    {t₁ t₂ : ℝ} (ht₁_lo : (k : ℝ) * α ≤ t₁) (ht₁_hi : t₁ ≤ ((k + 1 : ℕ) : ℝ) * α)
    (ht₂_lo : (k : ℝ) * α ≤ t₂) (ht₂_hi : t₂ ≤ ((k + 1 : ℕ) : ℝ) * α)
    (Z : Fin s × Fin m → Bool) :
    alp1Sketch hα h (Function.update x i t₁) Z ≤
      ENNReal.ofReal (Real.exp |t₁ - t₂|) * alp1Sketch hα h (Function.update x i t₂) Z := by
  let r₁ : I := ⟨t₁ / α - (k : ℝ), sub_nonneg.mpr ((le_div_iff₀ hα).mpr ht₁_lo),
    sub_le_iff_le_add'.mpr ((div_le_iff₀ hα).mpr (by simpa [Nat.cast_add] using ht₁_hi))⟩
  let r₂ : I := ⟨t₂ / α - (k : ℝ), sub_nonneg.mpr ((le_div_iff₀ hα).mpr ht₂_lo),
    sub_le_iff_le_add'.mpr ((div_le_iff₀ hα).mpr (by simpa [Nat.cast_add] using ht₂_hi))⟩
  have hdiff : |(r₁ : ℝ) - (r₂ : ℝ)| * α = |t₁ - t₂| := by
    change |t₁ / α - (k : ℝ) - (t₂ / α - (k : ℝ))| * α = |t₁ - t₂|
    rw [show t₁ / α - (k : ℝ) - (t₂ / α - (k : ℝ)) = (t₁ - t₂) / α by ring, abs_div,
      abs_of_pos hα, div_mul_cancel₀ _ hα.ne']
  let otherLaw : PMF ({j : ι // j ≠ i} → ℤ) :=
    Probability.PMF.piFintype fun j : {j : ι // j ≠ i} => stochasticRound (x j.val / α)
  let splice (rest : {j : ι // j ≠ i} → ℤ) (v : ℤ) : ι → ℤ :=
    fun j => if hj : j = i then v else rest ⟨j, hj⟩
  let bitLaw (y : ι → ℤ) : PMF (Fin s × Fin m → Bool) :=
    Probability.PMF.piFintype fun ab =>
      randomizedResponseLaw (alpTruthProb hα) (alpSketchBits h y ab)
  have hrewrite (t : ℝ) (r : I)
      (hr : stochasticRound (t / α) =
        Probability.PMF.mix r (PMF.pure ((k : ℤ) + 1)) (PMF.pure (k : ℤ))) :
      alp1Sketch hα h (Function.update x i t) Z =
        ∑' rest, otherLaw rest *
          (Probability.PMF.mix r (bitLaw (splice rest ((k : ℤ) + 1)))
            (bitLaw (splice rest (k : ℤ)))) Z := by
    simp only [alp1Sketch]
    rw [Probability.PMF.piFintype_eq_bind_erase
        (fun j => stochasticRound (Function.update x i t j / α)) i,
      Function.update_self, hr,
      show (fun j : {j : ι // j ≠ i} => stochasticRound (Function.update x i t j.val / α)) =
        fun j : {j : ι // j ≠ i} => stochasticRound (x j.val / α) from
        funext fun j => by rw [Function.update_of_ne j.property]]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    simp only [Probability.PMF.mix_bind, PMF.pure_bind, PMF.bind_apply]
    rfl
  rw [hrewrite t₁ r₁ (stochasticRound_eq_mix_of_mem_Icc hα ht₁_lo ht₁_hi),
    hrewrite t₂ r₂ (stochasticRound_eq_mix_of_mem_Icc hα ht₂_lo ht₂_hi),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun rest => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ (otherLaw rest)
  have hupd : Function.update (splice rest (k : ℤ)) i ((k : ℤ) + 1) =
      splice rest ((k : ℤ) + 1) :=
    funext fun j => by by_cases hj : j = i <;> simp [splice, hj]
  rw [← hupd, ← hdiff]
  exact alp_bitLaw_mix_apply_le hα h (splice rest (k : ℤ)) i k (by simp [splice]) r₁ r₂ Z

/-- Single-coordinate likelihood-ratio bound for `alp1Sketch` across arbitrary `0 ≤ t₁, t₂`, proved
by induction on the number of `α`-grid cells separating `min t₁ t₂` and `max t₁ t₂`. -/
private theorem alp1Sketch_apply_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (h : Fin m → ι → Fin s) (x : ι → ℝ) (i : ι)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (Z : Fin s × Fin m → Bool) :
    alp1Sketch hα h (Function.update x i t₁) Z ≤
      ENNReal.ofReal (Real.exp |t₁ - t₂|) * alp1Sketch hα h (Function.update x i t₂) Z := by
  have hcell (t : ℝ) (ht : 0 ≤ t) :
      ((⌊t / α⌋.toNat : ℕ) : ℝ) * α ≤ t ∧ t ≤ ((⌊t / α⌋.toNat + 1 : ℕ) : ℝ) * α := by
    have hfl : (⌊t / α⌋ : ℝ) = (⌊t / α⌋.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg ht hα.le))).symm
    refine ⟨(le_div_iff₀ hα).mp (hfl ▸ Int.floor_le (t / α)),
      (div_le_iff₀ hα).mp ?_⟩
    rw [Nat.cast_add, Nat.cast_one, ← hfl]
    exact (Int.lt_floor_add_one (t / α)).le
  have hord : ∀ d : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → ⌊b / α⌋.toNat - ⌊a / α⌋.toNat ≤ d →
      alp1Sketch hα h (Function.update x i a) Z ≤
          ENNReal.ofReal (Real.exp (b - a)) * alp1Sketch hα h (Function.update x i b) Z ∧
        alp1Sketch hα h (Function.update x i b) Z ≤
          ENNReal.ofReal (Real.exp (b - a)) * alp1Sketch hα h (Function.update x i a) Z := by
    intro d
    induction d with
    | zero =>
      intro a b ha hab hd
      have hkeq : ⌊a / α⌋.toNat = ⌊b / α⌋.toNat :=
        le_antisymm (Int.toNat_le_toNat (Int.floor_mono (div_le_div_of_nonneg_right hab hα.le)))
          (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd))
      have hca := hcell a ha
      have hcb := hkeq ▸ hcell b (ha.trans hab)
      have hab' : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
      exact ⟨(abs_sub_comm a b ▸ hab') ▸
          alp1Sketch_apply_update_le_of_mem_Icc hα h x i _ hca.1 hca.2 hcb.1 hcb.2 Z,
        hab' ▸ alp1Sketch_apply_update_le_of_mem_Icc hα h x i _ hcb.1 hcb.2 hca.1 hca.2 Z⟩
    | succ d ih =>
      intro a b ha hab hd
      set k₁ := ⌊a / α⌋.toNat
      set k₂ := ⌊b / α⌋.toNat
      by_cases hlt : k₁ < k₂
      · set tmid : ℝ := ((k₁ + 1 : ℕ) : ℝ) * α
        have hca := hcell a ha
        have hmid_le : tmid ≤ b :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hα.le).trans
            (hcell b (ha.trans hab)).1
        have hfl_mid : ⌊tmid / α⌋.toNat = k₁ + 1 := by
          rw [mul_div_cancel_right₀ _ hα.ne', Int.floor_natCast, Int.toNat_natCast]
        have hk1_le : (k₁ : ℝ) * α ≤ tmid :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k₁) hα.le
        have h1L := alp1Sketch_apply_update_le_of_mem_Icc hα h x i k₁ hca.1 hca.2 hk1_le le_rfl Z
        have h1R := alp1Sketch_apply_update_le_of_mem_Icc hα h x i k₁ hk1_le le_rfl hca.1 hca.2 Z
        have ⟨h2L, h2R⟩ := ih tmid b (by positivity) hmid_le (hfl_mid ▸ by omega)
        have hm2 : |tmid - a| = tmid - a := abs_of_nonneg (sub_nonneg.mpr hca.2)
        have hexp : ENNReal.ofReal (Real.exp (tmid - a)) * ENNReal.ofReal (Real.exp (b - tmid)) =
            ENNReal.ofReal (Real.exp (b - a)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show (tmid - a) + (b - tmid) = b - a by ring]
        refine ⟨((abs_sub_comm a tmid ▸ hm2) ▸ h1L).trans
            ((mul_le_mul_right h2L _).trans_eq (by rw [← mul_assoc, hexp])),
          h2R.trans ((mul_le_mul_right (hm2 ▸ h1R) _).trans_eq
            (by rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (b - tmid))), hexp]))⟩
      · exact ih a b ha hab (Nat.sub_eq_zero_of_le (not_lt.mp hlt) ▸ Nat.zero_le d)
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (hord _ t₁ t₂ ht₁ hle le_rfl).1
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (hord _ t₂ t₁ ht₂ hle le_rfl).2

/-- **Pointwise `ℓ₁`-Lipschitz privacy bound for `alp1Sketch`**
[AumullerLebedaPagh2021, Lemma 4.1, pp. 5–6]: for any `α > 0`, any hash sequence
`h : Fin m → ι → Fin s`, and any two nonnegative vectors `x, x' : ι → ℝ`, every sketch `Z`
satisfies `Pr[ALP1-sketch(x) = Z] ≤ exp (‖x - x'‖₁) * Pr[ALP1-sketch(x') = Z]`. -/
theorem alp1Sketch_apply_le {ι : Type*} [Fintype ι] {s m : ℕ} {α : ℝ} (hα : 0 < α)
    (h : Fin m → ι → Fin s) {x x' : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i)
    (Z : Fin s × Fin m → Bool) :
    alp1Sketch hα h x Z ≤
      ENNReal.ofReal (Real.exp (∑ i, |x i - x' i|)) * alp1Sketch hα h x' Z := by
  classical
  suffices hfin : ∀ S : Finset ι,
      alp1Sketch hα h (fun j => if j ∈ S then x j else x' j) Z ≤
        ENNReal.ofReal (Real.exp (∑ i ∈ S, |x i - x' i|)) * alp1Sketch hα h x' Z by
    simpa only [Finset.mem_univ, ↓reduceIte] using hfin Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    let y : ι → ℝ := fun j => if j ∈ S then x j else x' j
    have hy1 : Function.update y i (x i) = fun j => if j ∈ insert i S then x j else x' j := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [y, hj]
    have hy2 : Function.update y i (x' i) = y := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [y, hi]
      · simp [Function.update_of_ne hj]
    have hstep := alp1Sketch_apply_update_le hα h y i (hx i) (hx' i) Z
    rw [hy1, hy2] at hstep
    rw [Finset.sum_insert hi, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    exact hstep.trans (mul_le_mul_right ih _)

/-- Pointwise likelihood-ratio bound for `alp1Projection`. -/
private theorem alp1Projection_apply_le {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    {x x' : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i)
    (r : (Fin m → Seed) × (Fin s × Fin m → Bool)) :
    alp1Projection hα seed hash x r ≤
      ENNReal.ofReal (Real.exp (∑ i, |x i - x' i|)) * alp1Projection hα seed hash x' r := by
  classical
  rcases r with ⟨seeds, Z⟩
  have hval (v : ι → ℝ) :
      alp1Projection hα seed hash v (seeds, Z) =
        Probability.PMF.piFin seed seeds * alp1Sketch hα (fun b => hash (seeds b)) v Z := by
    simp only [alp1Projection, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single seeds fun s' hs' => ?_]
    · congr 1
      rw [tsum_eq_single Z fun Z' hZ' => by simp [hZ'.symm]]
      simp
    · rw [tsum_eq_zero_iff.mpr fun Z' => by simp [hs'.symm], mul_zero]
  rw [hval x, hval x', mul_left_comm]
  exact mul_le_mul_right (alp1Sketch_apply_le hα (fun b => hash (seeds b)) hx hx' Z) _

/-- **`ALP1-projection` is `1`-differentially private** [AumullerLebedaPagh2021, Lemma 4.1]:
for any `α > 0` and any data-independent hash-seed distribution `seed`, `alp1Projection` satisfies
pure `(1, 0)`-differential privacy for `ℓ₁`-neighboring nonnegative vectors (`‖x - x'‖₁ ≤ 1`). -/
theorem differentiallyPrivate_alp1Projection {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α : ℝ} (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) :
    DifferentiallyPrivate
      (fun x x' : {v : ι → ℝ // ∀ i, 0 ≤ v i} => ∑ i, |x.val i - x'.val i| ≤ 1)
      (fun x => alp1Projection hα seed hash x.val) 1 0 :=
  DifferentiallyPrivate.of_apply_le fun x x' hxx' r =>
    (alp1Projection_apply_le hα seed hash x.property x'.property r).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hxx')) _)

/-- **`ALP-projection` is `ε`-differentially private** [AumullerLebedaPagh2021, Lemma 4.12]:
for any `α > 0`, `ε ≥ 0`, and data-independent hash-seed distribution `seed`, `alpProjection`
satisfies pure `(ε, 0)`-differential privacy for `ℓ₁`-neighboring nonnegative vectors
(`‖x - x'‖₁ ≤ 1`). -/
theorem differentiallyPrivate_alpProjection {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) :
    DifferentiallyPrivate
      (fun x x' : {v : ι → ℝ // ∀ i, 0 ≤ v i} => ∑ i, |x.val i - x'.val i| ≤ 1)
      (fun x => alpProjection hα ε seed hash x.val) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun x x' hxx' r => ?_
  have hscale : ∑ i, |ε * x.val i - ε * x'.val i| ≤ ε := by
    have hmul : ∑ i, |ε * x.val i - ε * x'.val i| = ε * ∑ i, |x.val i - x'.val i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hε]
    rw [hmul]
    nlinarith
  exact (alp1Projection_apply_le hα seed hash
      (fun i => mul_nonneg hε (x.property i)) (fun i => mul_nonneg hε (x'.property i)) r).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hscale)) _)

/-- OpenDP-style `Measurement` packaging `alpProjection` on nonnegative vectors under
`l1DistMetric ι` and `pureDPMeasure`, with linear privacy map `d ↦ ε * d`
[AumullerLebedaPagh2021, Lemma 4.12]. -/
@[expose] noncomputable def alpProjectionMeasurement {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) :
    Measurement (β := (Fin m → Seed) × (Fin s × Fin m → Bool))
      {x : ι → ℝ | ∀ i, 0 ≤ x i} (l1DistMetric ι) pureDPMeasure.toPrivacyMeasure where
  eval := alpProjection hα ε seed hash
  privacyMap d := ε * d
  privacy d x x' hx hx' hxx' := by
    have hscale : ∑ i, |ε * x i - ε * x' i| ≤ ε * d := by
      have hmul : ∑ i, |ε * x i - ε * x' i| = ε * ∑ i, |x i - x' i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg hε]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hxx' hε
    have hpt : ∀ r, alpProjection hα ε seed hash x r ≤
        ENNReal.ofReal (Real.exp (ε * d)) * alpProjection hα ε seed hash x' r := fun r =>
      (alp1Projection_apply_le hα seed hash
          (fun i => mul_nonneg hε (hx i)) (fun i => mul_nonneg hε (hx' i)) r).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hscale)) _)
    intro S
    simpa only [add_zero] using
      (DifferentiallyPrivate.of_apply_le (Adj := fun a b => a = x ∧ b = x')
        (M := alpProjection hα ε seed hash) (ε := ε * d)
        (fun _ _ ⟨ha, hb⟩ r => ha ▸ hb ▸ hpt r)) ⟨rfl, rfl⟩ S

/-- OpenDP-style queryable `Measurement` (`make_alp_queryable` point query) obtained by
deterministic post-processing of `alpProjectionMeasurement` with `alpEstimator`
[AumullerLebedaPagh2021, Algorithms 4–5, Lemma 4.12]. -/
@[expose] noncomputable def alpQueryMeasurement {ι : Type*} {Seed : Type} [Fintype ι] {s m : ℕ}
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (i : ι) :
    Measurement (β := ℝ) {x : ι → ℝ | ∀ j, 0 ≤ x j} (l1DistMetric ι)
      pureDPMeasure.toPrivacyMeasure :=
  (alpProjectionMeasurement hα hε seed hash).postProcess fun p =>
    alpEstimator α ε p.2 (fun b => hash (p.1 b)) i

/-- OpenDP-style `Measurement` applying `alpProjection` directly to `Histogram ι` under
`symmetricDistanceMetric ι` (add/remove `ℓ₁` distance) with privacy map `d ↦ ε * d`. -/
@[expose] noncomputable def alpHistogramMeasurement {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) :
    Measurement (β := (Fin m → Seed) × (Fin s × Fin m → Bool))
      Set.univ (symmetricDistanceMetric ι) pureDPMeasure.toPrivacyMeasure :=
  (alpProjectionMeasurement hα hε seed hash).compTransformation
    { eval := fun h i => (h i : ℝ)
      mapsTo := fun h _ i => Nat.cast_nonneg (h i)
      stabilityMap := fun d => (d : ℝ)
      stability := fun d h₁ h₂ _ _ h12 => by
        change ∑ i : ι, |(h₁ i : ℝ) - (h₂ i : ℝ)| ≤ (d : ℝ)
        rw [sum_abs_sub_histogram_eq]
        exact_mod_cast h12 }

end Privacy

end Cslib.Privacy

end
