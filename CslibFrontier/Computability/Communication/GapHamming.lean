/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Computability.Streaming.GapHammingLowerBound
public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.Streaming.GraphStream
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interactive Gap-Hamming Distance and Multi-Pass Streaming Lower Bounds

This module formalizes the unrestricted interactive (multi-round) public-coin communication
complexity lower bound `R_{1/3}(GHD_N) = Ω(N)` — and the tight parametric lower bound
`R_{1/3}(GHD_{N, g}) = Ω(min(N, N² / g²))` (equivalently `Ω(N / t²)` at normalized gap
`g = t √N`) — for the **Gap-Hamming Distance** problem [ChakrabartiRegev2012][Vidick2012]
[Sherstov2012], together with the resulting **`Ω(ε⁻² / p)`** space lower bounds for `p`-pass
randomized streaming algorithms `(1 ± ε)`-approximating distinct elements `F₀` and all frequency
moments `F_k` (`k ≠ 1`) [Woodruff2004], extending the one-pass / one-way bounds of
`CslibFrontier.Computability.Streaming.GapHammingLowerBound` to arbitrary multi-round communication
protocols and `p`-pass streaming algorithms (`CslibFrontier.Computability.Streaming.MultiPass`).

## Proof architecture

1. **Exponential subspace-projection concentration on the Boolean cube
   (`sum_exp_subspace_proj_le`):**
   Using Gaussian linearization over `Measure.pi (fun _ : Fin d => gaussianReal 0 1)`
   (`ProbabilityTheory.mgf_id_gaussianReal`, `Real.cosh_le_exp_half_sq`, and
   `ProbabilityTheory.integral_exp_mul_sq_gaussianReal`), for any `d`-dimensional subspace
   `V ⊆ EuclideanSpace ℝ (Fin n)` and any `0 ≤ λ < 1 / 2`:
   `2⁻ⁿ ∑_{x ∈ {0, 1}ⁿ} exp(λ ‖proj_V(sign(x))‖²) ≤ (√(1 - 2 λ))⁻ᵈ`.
   Applying Markov's inequality directly to `V` gives the exponential upper tail for
   `‖proj_V(sign(x))‖²`; applying the same inequality to the orthogonal complement `Vᗮ` (using
   `‖sign(y)‖² = n`) yields the matching exponential lower tail
   `Pr[‖proj_V(sign(y))‖² ≤ d / 2] ≤ exp(-d² / (32 n))`, completely self-contained without
   invoking Talagrand's convex-distance inequality or Borell isoperimetry.
2. **Sherstov's near-orthogonal core and anti-concentration
   (`card_mul_card_le_of_almost_orthogonal`, [Sherstov2012]):**
   - Given `k` vectors `x_0, ..., x_{k-1} ∈ {-1, +1}ⁿ` whose projection onto the span of earlier
     vectors has squared norm at most `n / 9`, Gram–Schmidt orthogonalization expresses the Gram
     matrix `G = M Mᵀ` as `C · diag(‖u_j‖²) · Cᵀ` with unit lower-triangular `C` and
     `‖u_j‖² ≥ (8 / 9) n`, giving `det G ≥ ((8 / 9) n)ᵏ` while `tr G = k n`. By AM–GM on the
     nonnegative eigenvalues of `G` (`Matrix.IsHermitian.det_eq_prod_eigenvalues`,
     `trace_eq_sum_eigenvalues`), at least `k / 2` eigenvalues satisfy `λ_i ≥ n / 4`.
   - Mapping those eigenvectors to `s ≥ k / 2` orthonormal right singular vectors `w_i ∈ ℝⁿ` and
     applying the complementary-subspace lower tail yields
     `Pr_y[∀ j < k, |⟨x_j, y⟩| ≤ √n / 4] ≤ exp(-k² / (128 n))`.
   - For any rectangle `A × B` where at most a `10⁻⁶`-fraction of pairs satisfy
     `|⟨x, y⟩| > √n / 4`, inductive deterministic averaging over `A` extracts `k = ⌊n / 50⌋`
     near-orthogonal vectors preserving a `(1 - 4 · 10⁻⁶)ᵏ` fraction of `B`, forcing
     `|A| · |B| ≤ 2 · 4ⁿ · exp(-n / 500000)` (`256 ≤ n`).
3. **Interactive Gap Orthogonality and Gap-Hamming Distance lower bounds
   (`PublicCoin.le_mul_ecomplexity_gapOrth_add`,
   `PublicCoin.le_mul_ecomplexity_gapHamming_add`,
   `PublicCoin.gapHamming_parametric_lower_bound`,
   `PublicCoin.gapHamming_normalized_gap_lower_bound`):**
   - An elementary central-binomial + Bernoulli lower bound gives
     `Pr_U[|⟨x, y⟩| ≤ √n / 8] ≥ 1 / 256` (`256 ≤ n`). Summing the rectangle corruption inequality
     over leaves of a deterministic protocol and amplifying `1 / 3`-error public-coin protocols
     (`PublicCoin.amplify`) yields `R_{1/3}(GAPORT_n) = Ω(n)`.
   - Repeating each coordinate `2048` times, shifting by `384 ⌊√n⌋` via `(true, false)` padding, and
     running two amplified `GHD_N` calls (on `x` and `!x`) reduces `GAPORT_n` to `GHD_N` at gap
     `√N`, proving `R_{1/3}(GHD_N) = Ω(N)`.
   - Block repetition (`k = ⌈4 g² / N⌉`) reduces `GHD_{m, √m}` (`m = ⌊N / k⌋`) to `GHD_{N, g}`,
     giving the tight parametric bound `R_{1/3}(GHD_{N, g}) = Ω(min(N, N² / g²))` and `Ω(N / t²)`
     at `g = t √N`.
4. **Canonical bridges and multi-pass streaming `Ω(ε⁻² / p)` lower bounds
   (`PublicCoin.ecomplexity_gapHamming_le_of_solvesOneWayGapHamming`,
   `PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment`,
   `Cslib.Streaming.MultiPass.inv_sq_le_of_approx_freqMoment_one_third`,
   `Cslib.Streaming.MultiPass.inv_sq_le_of_approx_distinctElements_one_third`):**
   Bridging `Cslib.Streaming.MultiPass.toProtocol` and `Cslib.Streaming.graphStream` directly to
   `GapHammingRel` via `Cslib.Streaming.freqMoment_graphStream_sep` yields
   `1 / (10 ε²) ≤ C · ((2 p - 1) b + 1) + D` for every `p`-pass randomized streaming algorithm
   (`p ≥ 1`, `M ≥ 1 / (5 ε²)`, `0 < ε`) approximating `F_k` (`k ≠ 1`) or `F₀` within `(1 ± ε)` with
   error `1 / 3`.

## Main definitions

* `Cslib.Communication.signInner`: the `±1` inner product `∑ i, sign(x i) * sign(y i)` on
  `BitString n`.
* `Cslib.Communication.GapHammingRel`: the partial Gap-Hamming Distance relation at gap `g`.
* `Cslib.Communication.GapOrthRel`: the partial Gap Orthogonality relation with thresholds `a, b`.

## Main results

* `Cslib.Communication.sum_exp_subspace_proj_le`: exponential moment bound for subspace
  projections of uniform `{-1, +1}ⁿ` vectors.
* `Cslib.Communication.card_mul_card_le_of_almost_orthogonal`: Sherstov's rectangle
  anti-concentration bound [Sherstov2012].
* `Cslib.Communication.gapOrth_rectangle_corrupted`: uniform rectangle corruption for
  `GapOrthRel`.
* `Cslib.Communication.PublicCoin.le_mul_ecomplexity_gapOrth_add`: `R_{1/3}(GAPORT_n) = Ω(n)`.
* `Cslib.Communication.PublicCoin.le_mul_ecomplexity_gapHamming_add`: `R_{1/3}(GHD_N) = Ω(N)`.
* `Cslib.Communication.PublicCoin.gapHamming_parametric_lower_bound`,
  `Cslib.Communication.PublicCoin.gapHamming_normalized_gap_lower_bound`: tight `Ω(min(N, N²/g²))`
  and `Ω(N / t²)` parametric Gap-Hamming Distance lower bounds.
* `Cslib.Communication.PublicCoin.ecomplexity_gapHamming_le_of_solvesOneWayGapHamming`,
  `Cslib.Communication.PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment`: canonical
  bridges to `Cslib.Streaming.SolvesOneWayGapHamming` and `Cslib.Streaming.MultiPass.Randomized`.
* `Cslib.Streaming.MultiPass.inv_sq_le_of_approx_freqMoment_one_third`,
  `Cslib.Streaming.MultiPass.inv_sq_le_of_approx_distinctElements_one_third`: multi-pass streaming
  `Ω(ε⁻² / p)` space lower bounds for all `F_k` (`k ≠ 1`) and distinct elements `F₀`.

## References

* [A. Chakrabarti and O. Regev, *An Optimal Lower Bound on the Communication Complexity of
  Gap-Hamming-Distance*][ChakrabartiRegev2012]
* [T. Vidick, *A Concentration Inequality for the Overlap of a Vector on a Large Set, with
  Application to the Communication Complexity of the Gap-Hamming-Distance Problem*][Vidick2012]
* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
* [D. P. Woodruff, *Optimal Space Lower Bounds for All Frequency Moments*][Woodruff2004]
-/

public section

namespace Cslib.Communication

open Finset InnerProductSpace MeasureTheory Probability ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 1: Core relations and `±1` inner product -/

/-- The `±1` inner product `⟨x, y⟩ = ∑_{i < n} sign(x i) * sign(y i)` on `n`-bit strings. -/
@[expose] def signInner {n : ℕ} (x y : BitString n) : ℤ :=
  ∑ i : Fin n, (if x i then (1 : ℤ) else -1) * (if y i then 1 else -1)

/-- The **Gap-Hamming Distance relation** on `n`-bit strings with additive gap `g`: requires
output `true` when `hammingDist x y ≤ n / 2 - g`, and `false` when `n / 2 + g ≤ hammingDist x y`,
leaving inputs strictly inside the gap unconstrained. -/
@[expose] def GapHammingRel (n : ℕ) (g : ℝ) (x y : BitString n) (b : Bool) : Prop :=
  ((hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → b = true) ∧
  ((n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → b = false)

/-- The **Gap Orthogonality relation** on `n`-bit strings with thresholds `a` and `b`: requires
output `true` when `|⟨x, y⟩| ≤ a`, and `false` when `b < |⟨x, y⟩|`. -/
@[expose] def GapOrthRel (n : ℕ) (a b : ℝ) (x y : BitString n) (out : Bool) : Prop :=
  (|(signInner x y : ℝ)| ≤ a → out = true) ∧
  (b < |(signInner x y : ℝ)| → out = false)

/-- Exact identity relating `signInner` and `hammingDist`: `⟨x, y⟩ = n - 2 · d(x, y)`. -/
theorem signInner_eq_sub_two_mul_hammingDist {n : ℕ} (x y : BitString n) :
    signInner x y = (n : ℤ) - 2 * (hammingDist x y : ℤ) := by
  unfold signInner hammingDist
  have h1 : ∀ i : Fin n,
      (if x i then (1 : ℤ) else -1) * (if y i then 1 else -1) =
        1 - 2 * if x i ≠ y i then (1 : ℤ) else 0 := fun i => by
    cases x i <;> cases y i <;> simp
  simp_rw [h1, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_boole]

/-- Symmetry of the `±1` inner product. -/
theorem signInner_comm {n : ℕ} (x y : BitString n) : signInner x y = signInner y x := by
  unfold signInner
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Bitwise negation negates the `±1` inner product. -/
theorem signInner_not_left {n : ℕ} (x y : BitString n) :
    signInner (fun i => !x i) y = -signInner x y := by
  unfold signInner
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy]

/-- Enlarging the gap relaxes `GapHammingRel`. -/
theorem gapHammingRel_mono {n : ℕ} {g₁ g₂ : ℝ} (hg : g₁ ≤ g₂) {x y : BitString n} {b : Bool}
    (h : GapHammingRel n g₁ x y b) : GapHammingRel n g₂ x y b :=
  ⟨fun hle => h.1 (by linarith), fun hge => h.2 (by linarith)⟩

/-! ### Section 2: Exponential subspace-projection concentration on `{-1, +1}ⁿ` -/

/-- Embed `x : BitString n` into `EuclideanSpace ℝ (Fin n)` with `±1` coordinates. -/
private noncomputable def toSignEuclid {n : ℕ} (x : BitString n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if x i then (1 : ℝ) else -1)

private theorem inner_toSignEuclid {n : ℕ} (x y : BitString n) :
    ⟪toSignEuclid x, toSignEuclid y⟫ = (signInner x y : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [toSignEuclid, star_trivial, signInner, Int.cast_sum, Int.cast_mul]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp

private theorem norm_sq_toSignEuclid {n : ℕ} (x : BitString n) :
    ‖toSignEuclid x‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, ((toSignEuclid x).ofLp i) ^ 2
      = ∑ _i : Fin n, (1 : ℝ) := sum_congr rfl fun i _ => by
          dsimp only [toSignEuclid]
          cases x i <;> norm_num
    _ = (n : ℝ) := by simp

/-- Averaging `exp (∑ i, c i * sign(x i))` over `BitString n` yields `2^n ∏ i, cosh (c i)`. -/
private theorem sum_bitString_exp_sign :
    ∀ {n : ℕ} (c : Fin n → ℝ),
      ∑ x : BitString n, Real.exp (∑ i : Fin n, c i * (if x i then (1 : ℝ) else -1)) =
        (2 : ℝ) ^ n * ∏ i : Fin n, Real.cosh (c i)
  | 0, _ => by simp
  | n + 1, c => by
      let e : (Bool × BitString n) ≃ BitString (n + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun x => (x 0, Fin.tail x)
          left_inv := fun ⟨b, t⟩ => by ext <;> simp [Fin.tail]
          right_inv := fun x => by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      have hsplit (b : Bool) (t : BitString n) :
          Real.exp (∑ i : Fin (n + 1), c i * (if e (b, t) i then (1 : ℝ) else -1)) =
            Real.exp (c 0 * (if b then (1 : ℝ) else -1)) *
              Real.exp (∑ i : Fin n, c i.succ * (if t i then (1 : ℝ) else -1)) := by
        rw [Fin.sum_univ_succ, Real.exp_add]
        simp [e]
      simp_rw [hsplit, ← mul_sum, sum_bitString_exp_sign (fun i => c i.succ)]
      rw [Fin.prod_univ_succ, pow_succ', Real.cosh_eq]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      ring

/-- Gaussian moment generating function of `gaussianReal 0 1` as an explicit integral. -/
private theorem integral_exp_mul_stdGaussian (t : ℝ) :
    ∫ z : ℝ, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) t
  simpa [mgf] using h

/-- Pointwise Boolean-cube sum bound inside the Gaussian linearization of an orthonormal
projection's exponential moment. -/
private theorem sum_exp_orthonormal_pointwise_le {n d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u)
    {lam c : ℝ} (hc2 : c ^ 2 = 2 * lam) (g : Fin d → ℝ) :
    (∑ x : BitString n, ∏ j : Fin d, Real.exp ((c * ⟪u j, toSignEuclid x⟫) * g j)) ≤
      (2 : ℝ) ^ n * ∏ j : Fin d, Real.exp (lam * g j ^ 2) := by
  let w : Fin n → ℝ := fun i => ∑ j : Fin d, g j * (u j).ofLp i
  have hrew (x : BitString n) :
      (∏ j : Fin d, Real.exp ((c * ⟪u j, toSignEuclid x⟫) * g j)) =
        Real.exp (∑ i : Fin n, (c * w i) * (if x i then (1 : ℝ) else -1)) := by
    rw [← Real.exp_sum]
    congr 1
    have hinner (j : Fin d) :
        ⟪u j, toSignEuclid x⟫ = ∑ i : Fin n, (u j).ofLp i * (if x i then (1 : ℝ) else -1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact sum_congr rfl fun i _ => by simp [toSignEuclid, mul_comm]
    simp_rw [hinner, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [w]
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [hrew]
  rw [sum_bitString_exp_sign (fun i => c * w i)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcosh : ∏ i : Fin n, Real.cosh (c * w i) ≤ ∏ i : Fin n, Real.exp ((c * w i) ^ 2 / 2) :=
    prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) (fun _ _ => Real.cosh_le_exp_half_sq _)
  refine hcosh.trans ?_
  rw [← Real.exp_sum, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_w : ∑ i : Fin n, (c * w i) ^ 2 / 2 = lam * ∑ i : Fin n, (w i) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow, hc2]
    ring
  have hortho_norm : ∑ i : Fin n, (w i) ^ 2 = ∑ j : Fin d, (g j) ^ 2 := by
    have hvec : ∑ i : Fin n, (w i) ^ 2 = ‖∑ j : Fin d, g j • u j‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl fun i _ => by simp [w]
    rw [hvec, ← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu.1 j]
      simp [sq]
    · intro j' _ hne
      rw [inner_smul_left, inner_smul_right, hu.2 hne.symm]
      simp
    · intro hnot
      exact absurd (mem_univ j) hnot
  rw [hsum_w, hortho_norm, mul_sum]

/-- **Exponential moment bound for orthonormal projections of uniform `{-1, +1}ⁿ` vectors**:
for any orthonormal family `u : Fin d → EuclideanSpace ℝ (Fin n)` and `0 ≤ λ < 1 / 2`,
`∑_{x : BitString n} exp (λ * ∑ j, ⟪u j, toSignEuclid x⟫²) ≤ 2^n * (√(1 - 2λ))⁻ᵈ`. -/
private theorem sum_exp_orthonormal_sq_le {n d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    (∑ x : BitString n, Real.exp (lam * ∑ j : Fin d, ⟪u j, toSignEuclid x⟫ ^ 2)) ≤
      (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ d := by
  let γ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let c : ℝ := Real.sqrt (2 * lam)
  have hc2 : c ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  have hlin (x : BitString n) :
      Real.exp (lam * ∑ j : Fin d, ⟪u j, toSignEuclid x⟫ ^ 2) =
        ∫ g : Fin d → ℝ,
          (∏ j : Fin d, Real.exp ((c * ⟪u j, toSignEuclid x⟫) * g j)) ∂γ := by
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun j z => Real.exp ((c * ⟪u j, toSignEuclid x⟫) * z))]
    simp_rw [integral_exp_mul_stdGaussian, ← Real.exp_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, hc2]
    ring
  have hint_x (x : BitString n) :
      Integrable (fun g : Fin d → ℝ =>
        ∏ j : Fin d, Real.exp ((c * ⟪u j, toSignEuclid x⟫) * g j)) γ :=
    Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1) fun j =>
      integrable_exp_mul_gaussianReal (c * ⟪u j, toSignEuclid x⟫)
  have hswap :
      (∑ x : BitString n, Real.exp (lam * ∑ j : Fin d, ⟪u j, toSignEuclid x⟫ ^ 2)) =
        ∫ g : Fin d → ℝ,
          (∑ x : BitString n,
            ∏ j : Fin d, Real.exp ((c * ⟪u j, toSignEuclid x⟫) * g j)) ∂γ := by
    simp_rw [hlin]
    exact (integral_finsetSum univ fun x _ => hint_x x).symm
  have hint_rhs : Integrable (fun g : Fin d → ℝ =>
      (2 : ℝ) ^ n * ∏ j : Fin d, Real.exp (lam * g j ^ 2)) γ :=
    Integrable.const_mul (Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1) fun _ =>
      integrable_exp_mul_sq_gaussianReal (v := (1 : ℝ≥0)) (c := lam) (by simpa using hlam)) _
  rw [hswap]
  refine (integral_mono (integrable_finsetSum univ fun x _ => hint_x x) hint_rhs
    (sum_exp_orthonormal_pointwise_le u hu hc2)).trans_eq ?_
  rw [integral_const_mul, integral_fintype_prod_eq_pow (μ := gaussianReal 0 1)
    (f := fun z => Real.exp (lam * z ^ 2)),
    integral_exp_mul_sq_gaussianReal (v := (1 : ℝ≥0)) (c := lam) (by simpa using hlam)]
  simp

/-- Squared norm of `V.starProjection z` expressed via any orthonormal basis `b` of `V`. -/
private theorem norm_sq_starProjection_eq_sum_inner {n : ℕ} {ι : Type*} [Fintype ι]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (b : OrthonormalBasis ι ℝ V)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖V.starProjection z‖ ^ 2 = ∑ j : ι, ⟪(b j : EuclideanSpace ℝ (Fin n)), z⟫ ^ 2 := by
  have hparseval := b.sum_sq_inner_right (V.orthogonalProjectionOnto z)
  have heq : ‖V.starProjection z‖ = ‖V.orthogonalProjectionOnto z‖ := rfl
  rw [heq, ← hparseval]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ⟪(b j : EuclideanSpace ℝ (Fin n)), V.starProjection z⟫ =
      ⟪V.starProjection (b j : EuclideanSpace ℝ (Fin n)), z⟫ :=
    (V.inner_starProjection_left_eq_right _ _).symm
  rw [V.starProjection_eq_self_iff.mpr (b j).property] at h1
  exact congrArg (· ^ 2) h1

/-- **Subspace projection exponential moment bound**: for any linear subspace
`V : Submodule ℝ (EuclideanSpace ℝ (Fin n))` and `0 ≤ λ < 1 / 2`,
`∑_{x : BitString n} exp (λ * ‖V.starProjection (toSignEuclid x)‖²) ≤
  2^n * (√(1 - 2λ)) ^ (-finrank V)`. -/
theorem sum_exp_subspace_proj_le {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    (∑ x : BitString n,
      Real.exp (lam * ‖V.starProjection (WithLp.toLp 2
        (fun i => if x i then (1 : ℝ) else -1))‖ ^ 2)) ≤
      (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ Module.finrank ℝ V := by
  let b := stdOrthonormalBasis ℝ V
  let u : Fin (Module.finrank ℝ V) → EuclideanSpace ℝ (Fin n) := fun j => (b j : _)
  have hu : Orthonormal ℝ u :=
    ⟨fun j => b.orthonormal.1 j, fun {j₁ j₂} hne => b.orthonormal.2 hne⟩
  change (∑ x : BitString n, Real.exp (lam * ‖V.starProjection (toSignEuclid x)‖ ^ 2)) ≤ _
  simp_rw [norm_sq_starProjection_eq_sum_inner V b]
  exact sum_exp_orthonormal_sq_le u hu hlam0 hlam

/-- Upper tail for the squared norm of a subspace projection of a uniform `{-1, +1}ⁿ` vector. -/
private theorem card_subspace_proj_ge_le {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {lam t : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    (#{x : BitString n | t ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2} : ℝ) ≤
      (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ Module.finrank ℝ V * Real.exp (-lam * t) := by
  have hmarkov :
      (#{x : BitString n | t ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2} : ℝ) *
        Real.exp (lam * t) ≤
      ∑ x : BitString n, Real.exp (lam * ‖V.starProjection (toSignEuclid x)‖ ^ 2) := by
    calc (#{x : BitString n | t ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2} : ℝ) *
            Real.exp (lam * t)
        = ∑ _x ∈ univ.filter (fun x : BitString n => t ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2),
            Real.exp (lam * t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (fun x : BitString n => t ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2),
            Real.exp (lam * ‖V.starProjection (toSignEuclid x)‖ ^ 2) :=
          sum_le_sum fun x hx =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 hlam0)
      _ ≤ ∑ x : BitString n, Real.exp (lam * ‖V.starProjection (toSignEuclid x)‖ ^ 2) :=
          sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hbound := hmarkov.trans (sum_exp_subspace_proj_le V hlam0 hlam)
  calc (#{x : BitString n | t ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2} : ℝ)
      = (#{x : BitString n | t ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2} : ℝ) *
          Real.exp (lam * t) * Real.exp (-lam * t) := by
            rw [mul_assoc, ← Real.exp_add]
            simp
    _ ≤ (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ Module.finrank ℝ V * Real.exp (-lam * t) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Elementary bound `(√(1 - 2 λ))⁻¹ ≤ exp (λ + 2 λ²)` for `0 ≤ λ ≤ 1 / 6`. -/
private theorem inv_sqrt_one_sub_two_mul_le_exp {lam : ℝ} (h0 : 0 ≤ lam) (h6 : lam ≤ 1 / 6) :
    (Real.sqrt (1 - 2 * lam))⁻¹ ≤ Real.exp (lam + 2 * lam ^ 2) := by
  have h12 : 0 < 1 - 2 * lam := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - 2 * lam) := Real.sqrt_pos.mpr h12
  rw [inv_le_comm₀ hsq_pos (Real.exp_pos _)]
  have hpoly : 1 ≤
      (1 - 2 * lam) * (1 + (2 * lam + 4 * lam ^ 2) + (2 * lam + 4 * lam ^ 2) ^ 2 / 2) := by
    nlinarith [sq_nonneg lam]
  have hexp_ge : 1 + (2 * lam + 4 * lam ^ 2) + (2 * lam + 4 * lam ^ 2) ^ 2 / 2 ≤
      Real.exp (2 * lam + 4 * lam ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := 2 * lam + 4 * lam ^ 2) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hmul : 1 ≤ (1 - 2 * lam) * Real.exp (2 * lam + 4 * lam ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge h12.le)
  have hinv : (Real.exp (lam + 2 * lam ^ 2))⁻¹ ^ 2 ≤ (Real.sqrt (1 - 2 * lam)) ^ 2 := by
    rw [Real.sq_sqrt h12.le, inv_pow, ← Real.exp_natCast_mul]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h2eq : (2 : ℕ) * (lam + 2 * lam ^ 2) = 2 * lam + 4 * lam ^ 2 := by
      push_cast
      ring
    rw [h2eq]
    exact hmul
  exact le_of_sq_le_sq hinv hsq_pos.le

/-- Squared norm of projection onto the span of an orthonormal family `w`. -/
private theorem norm_sq_starProjection_span_orthonormal {n s : ℕ}
    (w : Fin s → EuclideanSpace ℝ (Fin n)) (hw : Orthonormal ℝ w)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖(Submodule.span ℝ (Set.range w)).starProjection z‖ ^ 2 = ∑ i : Fin s, ⟪w i, z⟫ ^ 2 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range w)
  let bV : OrthonormalBasis (Fin s) ℝ V :=
    OrthonormalBasis.mkOfOrthogonalEqBot
      (v := fun i => (⟨w i, Submodule.subset_span (Set.mem_range_self i)⟩ : V))
      ⟨fun i => hw.1 i, fun {i j} hne => hw.2 hne⟩
      (by
        rw [Submodule.orthogonal_eq_bot_iff]
        ext ⟨u, hu⟩
        simp only [Submodule.mem_top, iff_true]
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun r _ _ ha => Submodule.smul_mem _ r ha) hu
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span (Set.mem_range_self i))
  rw [norm_sq_starProjection_eq_sum_inner V bV]
  refine sum_congr rfl fun i _ => ?_
  have hcoe : (bV i : EuclideanSpace ℝ (Fin n)) = w i :=
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) i)
  rw [hcoe]

/-- **Lower tail for orthonormal projections on `{-1, +1}ⁿ` via the orthogonal complement**:
for any orthonormal family `w : Fin s → EuclideanSpace ℝ (Fin n)` (`0 < s ≤ n`),
`#{y : BitString n | ∑ i, ⟪w i, toSignEuclid y⟫² ≤ s / 2} ≤ 2^n * exp (-s² / (32 n))`. -/
private theorem card_orthonormal_sq_le_half_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (w : Fin s → EuclideanSpace ℝ (Fin n)) (hw : Orthonormal ℝ w) :
    (#{y : BitString n | ∑ i : Fin s, ⟪w i, toSignEuclid y⟫ ^ 2 ≤ (s : ℝ) / 2} : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-((s : ℝ) ^ 2 / (32 * n))) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range w)
  have hdimV : Module.finrank ℝ V = s := by
    rw [finrank_span_eq_card hw.linearIndependent, Fintype.card_fin]
  have hdim_sum : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal V
  have hsn : s ≤ n := by omega
  have hdim_orth : Module.finrank ℝ Vᗮ = n - s := by omega
  have hsub :
      (univ.filter fun y : BitString n => ∑ i : Fin s, ⟪w i, toSignEuclid y⟫ ^ 2 ≤ (s : ℝ) / 2) ⊆
      (univ.filter fun y : BitString n =>
        (n : ℝ) - (s : ℝ) / 2 ≤ ‖Vᗮ.starProjection (toSignEuclid y)‖ ^ 2) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (toSignEuclid y) V
    rw [norm_sq_toSignEuclid, norm_sq_starProjection_span_orthonormal w hw] at hpyth
    linarith
  have hcard_le :
      (#{y : BitString n | ∑ i : Fin s, ⟪w i, toSignEuclid y⟫ ^ 2 ≤ (s : ℝ) / 2} : ℝ) ≤
      (#{y : BitString n | (n : ℝ) - (s : ℝ) / 2 ≤ ‖Vᗮ.starProjection (toSignEuclid y)‖ ^ 2} : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  set lam : ℝ := (s : ℝ) / (8 * n)
  have hNR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsnR : (s : ℝ) ≤ n := Nat.cast_le.mpr hsn
  have hlam0 : 0 ≤ lam := by positivity
  have hlam6 : lam ≤ 1 / 6 := by
    dsimp only [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hupper := card_subspace_proj_ge_le Vᗮ (t := (n : ℝ) - (s : ℝ) / 2) hlam0 (by linarith)
  rw [hdim_orth] at hupper
  refine hcard_le.trans (hupper.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpow : ((Real.sqrt (1 - 2 * lam))⁻¹) ^ (n - s) ≤
      Real.exp (((n - s : ℕ) : ℝ) * (lam + 2 * lam ^ 2)) := by
    calc ((Real.sqrt (1 - 2 * lam))⁻¹) ^ (n - s)
        ≤ (Real.exp (lam + 2 * lam ^ 2)) ^ (n - s) :=
          pow_le_pow_left₀ (by positivity) (inv_sqrt_one_sub_two_mul_le_exp hlam0 hlam6) _
      _ = Real.exp (((n - s : ℕ) : ℝ) * (lam + 2 * lam ^ 2)) := by rw [← Real.exp_natCast_mul]
  calc ((Real.sqrt (1 - 2 * lam))⁻¹) ^ (n - s) * Real.exp (-lam * ((n : ℝ) - (s : ℝ) / 2))
      ≤ Real.exp (((n - s : ℕ) : ℝ) * (lam + 2 * lam ^ 2)) *
          Real.exp (-lam * ((n : ℝ) - (s : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (((n - s : ℕ) : ℝ) * (lam + 2 * lam ^ 2) + (-lam * ((n : ℝ) - (s : ℝ) / 2))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((s : ℝ) ^ 2 / (32 * n))) := by
        refine Real.exp_le_exp.mpr ?_
        rw [Nat.cast_sub hsn]
        have hcalc : ((n : ℝ) - s) * (lam + 2 * lam ^ 2) + (-lam * ((n : ℝ) - s / 2)) =
            -((s : ℝ) ^ 2 / (32 * n)) - (s : ℝ) ^ 3 / (32 * n ^ 2) := by
          dsimp only [lam]
          field_simp
          ring
        rw [hcalc]
        have hnonneg : 0 ≤ (s : ℝ) ^ 3 / (32 * (n : ℝ) ^ 2) := by positivity
        linarith

/-! ### Section 3: Sherstov's near-orthogonal core and rectangle anti-concentration -/

private theorem five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  linarith

/-- Uniform AM–GM upper bound on a nonempty finite set `S`. -/
private theorem prod_le_pow_avg_of_sum_le {ι : Type*} (S : Finset ι) (hS : 0 < #S)
    (f : ι → ℝ) (hnn : ∀ i, 0 ≤ f i) {M : ℝ} (hsum : ∑ i ∈ S, f i ≤ M) :
    ∏ i ∈ S, f i ≤ (M / (#S : ℝ)) ^ #S := by
  have hsR : (0 : ℝ) < #S := Nat.cast_pos.mpr hS
  have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 : ℝ) / (#S : ℝ)) f
    (fun _ _ => by positivity)
    (by
      rw [sum_const, nsmul_eq_mul]
      field_simp)
    (fun i _ => hnn i)
  have hlhs_eq : (∏ i ∈ S, f i ^ ((1 : ℝ) / (#S : ℝ))) ^ #S = ∏ i ∈ S, f i := by
    rw [← Finset.prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn i)]
    have : (1 : ℝ) / (#S : ℝ) * (#S : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hrhs_le : ∑ i ∈ S, (1 : ℝ) / (#S : ℝ) * f i ≤ M / (#S : ℝ) := by
    rw [← mul_sum]
    calc (1 : ℝ) / (#S : ℝ) * ∑ i ∈ S, f i ≤ (1 : ℝ) / (#S : ℝ) * M :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M / (#S : ℝ) := by ring
  rw [← hlhs_eq]
  exact pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (hnn i) _)
    (hamgm.trans hrhs_le) #S

/-- Elementary bound `(k / s) ^ s ≤ exp (2 / 5) ^ k` for `0 < s` and `0 < k`. -/
private theorem pow_div_card_le_exp_two_fifths {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    ((k : ℝ) / s) ^ s ≤ (Real.exp (2 / 5)) ^ k := by
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdiv_pos : 0 < (k : ℝ) / (Real.exp 1 * s) := by positivity
  have hsub := Real.log_le_sub_one_of_pos hdiv_pos
  have hsplit_log : Real.log ((k : ℝ) / (Real.exp 1 * s)) = Real.log ((k : ℝ) / s) - 1 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' hsR.ne', Real.log_exp,
      Real.log_div (by positivity) hsR.ne']
    ring
  have h1 : Real.log ((k : ℝ) / s) ≤ (k : ℝ) / (Real.exp 1 * s) := by linarith
  have hlog : (s : ℝ) * Real.log ((k : ℝ) / s) ≤ (2 / 5 : ℝ) * k := by
    calc (s : ℝ) * Real.log ((k : ℝ) / s)
        ≤ (s : ℝ) * ((k : ℝ) / (Real.exp 1 * s)) := mul_le_mul_of_nonneg_left h1 hsR.le
      _ = (k : ℝ) / Real.exp 1 := by field_simp
      _ ≤ (k : ℝ) / (5 / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) five_halves_le_exp_one
      _ = (2 / 5 : ℝ) * k := by ring
  rw [← Real.exp_natCast_mul]
  have hks_pos : 0 < (k : ℝ) / s := by positivity
  rw [← Real.exp_log (pow_pos hks_pos s), Real.log_pow]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem exp_two_lt_sixteen_ninths_pow_five : Real.exp 2 < (16 / 9 : ℝ) ^ 5 := by
  have he1 : Real.exp 1 < 3 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_ofNat] at hb
    linarith [(abs_le.mp hb).2]
  calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    _ < 3 ^ 2 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le two_ne_zero
    _ < (16 / 9 : ℝ) ^ 5 := by norm_num

/-- AM–GM eigenvalue-count lemma: if `k` nonnegative reals have sum `k * n` and product at least
`((8 / 9) * n) ^ k` (`n > 0`), then at least `k / 2` of them are at least `n / 4`. -/
private theorem half_le_card_large_of_sum_prod {k : ℕ} {n : ℝ} (hn : 0 < n)
    (ev : Fin k → ℝ) (hnn : ∀ i, 0 ≤ ev i) (hsum : ∑ i : Fin k, ev i = k * n)
    (hprod : ((8 / 9 : ℝ) * n) ^ k ≤ ∏ i : Fin k, ev i) :
    k ≤ 2 * #{i : Fin k | n / 4 ≤ ev i} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  set S : Finset (Fin k) := univ.filter fun i => n / 4 ≤ ev i
  set s := #S
  by_contra hlt
  push Not at hlt
  have hprod_split : ∏ i : Fin k, ev i = (∏ i ∈ S, ev i) * (∏ i ∈ Sᶜ, ev i) :=
    (Finset.prod_mul_prod_compl S ev).symm
  have hsmall : ∏ i ∈ Sᶜ, ev i ≤ (n / 4) ^ (k - s) := by
    have hcard_c : #(Sᶜ) = k - s := by rw [card_compl, Fintype.card_fin]
    calc ∏ i ∈ Sᶜ, ev i
        ≤ ∏ _i ∈ Sᶜ, (n / 4) := prod_le_prod₀ (fun i _ => hnn i) fun i hi => by
            have hnot : i ∉ S := Finset.mem_compl.mp hi
            simp only [S, mem_filter, mem_univ, true_and, not_le] at hnot
            exact hnot.le
      _ = (n / 4) ^ (k - s) := by rw [prod_const, hcard_c]
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · have hS_empty : S = ∅ := card_eq_zero.mp hs0
    rw [hprod_split, hS_empty, prod_empty, one_mul] at hprod
    rw [hs0, Nat.sub_zero] at hsmall
    have hle := hprod.trans (hS_empty ▸ hsmall)
    have hlt2 : (n / 4) ^ k < ((8 / 9 : ℝ) * n) ^ k :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    linarith
  · have hS_sum : ∑ i ∈ S, ev i ≤ k * n := by
      rw [← hsum]
      exact sum_le_univ_sum_of_nonneg hnn
    have hlarge : ∏ i ∈ S, ev i ≤ (k * n / s) ^ s :=
      prod_le_pow_avg_of_sum_le S hs_pos ev hnn hS_sum
    have hcomb : ((8 / 9 : ℝ) * n) ^ k ≤ (k * n / s) ^ s * (n / 4) ^ (k - s) := by
      rw [hprod_split] at hprod
      exact hprod.trans (mul_le_mul hlarge hsmall (prod_nonneg fun i _ => hnn i) (by positivity))
    have hcancel : (8 / 9 : ℝ) ^ k ≤ (k / s : ℝ) ^ s * (1 / 4 : ℝ) ^ (k - s) := by
      have h1 : (8 / 9 : ℝ) ^ k * n ^ k ≤ ((k / s : ℝ) ^ s * (1 / 4 : ℝ) ^ (k - s)) * n ^ k := by
        have hks : s + (k - s) = k := by omega
        calc (8 / 9 : ℝ) ^ k * n ^ k = ((8 / 9 : ℝ) * n) ^ k := (mul_pow _ _ _).symm
          _ ≤ (k * n / s) ^ s * (n / 4) ^ (k - s) := hcomb
          _ = ((k / s : ℝ) * n) ^ s * ((1 / 4 : ℝ) * n) ^ (k - s) := by ring
          _ = ((k / s : ℝ) ^ s * (1 / 4 : ℝ) ^ (k - s)) * (n ^ s * n ^ (k - s)) := by
                rw [mul_pow, mul_pow]
                ring
          _ = ((k / s : ℝ) ^ s * (1 / 4 : ℝ) ^ (k - s)) * n ^ k := by rw [← pow_add, hks]
      exact le_of_mul_le_mul_right h1 (pow_pos hn k)
    have hquarter : (1 / 4 : ℝ) ^ (k - s) ≤ (1 / 2 : ℝ) ^ k := by
      calc (1 / 4 : ℝ) ^ (k - s) = ((1 / 2 : ℝ) ^ 2) ^ (k - s) := by norm_num
        _ = (1 / 2 : ℝ) ^ (2 * (k - s)) := by rw [← pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hcontra : (8 / 9 : ℝ) ^ k ≤ (Real.exp (2 / 5) * (1 / 2)) ^ k := by
      rw [mul_pow]
      exact hcancel.trans (mul_le_mul (pow_div_card_le_exp_two_fifths hk hs_pos)
        hquarter (by positivity) (by positivity))
    have hbase : (8 / 9 : ℝ) ≤ Real.exp (2 / 5) * (1 / 2) :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) hcontra
    have h5 : (16 / 9 : ℝ) ^ 5 ≤ Real.exp 2 := by
      calc (16 / 9 : ℝ) ^ 5 ≤ (Real.exp (2 / 5)) ^ 5 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 5
        _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith [exp_two_lt_sixteen_ninths_pow_five]

/-- Gram–Schmidt orthogonalization of vectors whose projections onto earlier spans have squared
norm at most `n / 9` preserves squared norm at least `(8 / 9) * n`. -/
private theorem gramSchmidt_norm_sq_ge_of_proj_le {n k : ℕ} (x : Fin k → BitString n)
    (hproj : ∀ i : Fin k,
      ‖(Submodule.span ℝ (Set.image (fun j : Fin k => toSignEuclid (x j))
        {j | j < i})).starProjection (toSignEuclid (x i))‖ ^ 2 ≤ (n : ℝ) / 9)
    (i : Fin k) :
    (8 / 9 : ℝ) * n ≤ ‖gramSchmidt ℝ (fun j => toSignEuclid (x j)) i‖ ^ 2 := by
  let xv : Fin k → EuclideanSpace ℝ (Fin n) := fun j => toSignEuclid (x j)
  let u : Fin k → EuclideanSpace ℝ (Fin n) := fun j => gramSchmidt ℝ xv j
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.image xv {j | j < i})
  have hV_eq : V = Submodule.span ℝ (Set.image xv (Set.Iio i)) := rfl
  have hmem_sub : xv i - u i ∈ V := by
    have hu_def : u i = xv i - ∑ j ∈ Finset.Iio i, (ℝ ∙ u j).starProjection (xv i) :=
      gramSchmidt_def ℝ xv i
    have hsub : xv i - u i = ∑ j ∈ Finset.Iio i, (ℝ ∙ u j).starProjection (xv i) := by
      rw [hu_def]
      abel
    rw [hsub, hV_eq, ← span_gramSchmidt_Iio ℝ xv i]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hle : (ℝ ∙ u j) ≤ Submodule.span ℝ (u '' Set.Iio i) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Set.mem_image_of_mem u (Finset.mem_Iio.mp hj))
    exact hle (Submodule.starProjection_apply_mem _ _)
  have horth_u : u i ∈ Vᗮ := by
    rw [hV_eq, ← span_gramSchmidt_Iio ℝ xv i, Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha => by rw [inner_smul_left, ha, mul_zero]) hz
    rintro _ ⟨j, hj, rfl⟩
    exact gramSchmidt_pairwise_orthogonal ℝ xv (ne_of_lt hj)
  have hproj_eq : V.starProjection (xv i) = xv i - u i := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (u := xv i) hmem_sub ?_
    simpa [sub_sub_cancel] using horth_u
  have horth_proj : Vᗮ.starProjection (xv i) = u i := by
    have hsum_proj := V.starProjection_add_starProjection_orthogonal (xv i)
    rw [hproj_eq] at hsum_proj
    calc Vᗮ.starProjection (xv i)
        = (xv i - u i + Vᗮ.starProjection (xv i)) - (xv i - u i) := by abel
      _ = xv i - (xv i - u i) := by rw [hsum_proj]
      _ = u i := by abel
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (xv i) V
  rw [horth_proj, norm_sq_toSignEuclid] at hpyth
  linarith [hproj i]

/-- Lower-triangular Gram–Schmidt expansion of `xv` in terms of `u = gramSchmidt ℝ xv`. -/
private theorem gramSchmidt_expand_lowerTriangular {n k : ℕ}
    (xv : Fin k → EuclideanSpace ℝ (Fin n)) :
    let u := gramSchmidt ℝ xv
    let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
      if j < i then ⟪u j, xv i⟫ / ‖u j‖ ^ 2 else if j = i then 1 else 0
    (∀ i, xv i = ∑ j : Fin k, C i j • u j) ∧ C.det = 1 := by
  intro u C
  refine ⟨fun i => ?_, ?_⟩
  · have hdef : u i = xv i - ∑ j ∈ Finset.Iio i, ((⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j) := by
      refine (gramSchmidt_def ℝ xv i).trans ?_
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Submodule.starProjection_singleton]
      rfl
    have hsum_iio : ∑ j ∈ Finset.Iio i, ((⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j) =
        ∑ j : Fin k, if j < i then (⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j else 0 := by
      rw [← Finset.sum_filter]
      exact sum_congr (by ext j; simp) fun _ _ => rfl
    have hsplit : ∑ j : Fin k, C i j • u j =
        u i + ∑ j : Fin k, if j < i then (⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j else 0 := by
      have hterm (j : Fin k) :
          C i j • u j = (if j = i then u i else 0) +
            (if j < i then (⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j else 0) := by
        dsimp only [C, Matrix.of_apply]
        by_cases hlt : j < i
        · simp [hlt, ne_of_lt hlt]
        · by_cases heq : j = i
          · subst heq
            simp
          · simp [hlt, heq]
      simp_rw [hterm, sum_add_distrib]
      rw [Finset.sum_ite_eq' univ i (fun _ => u i)]
      simp
    rw [hsplit, ← hsum_iio, hdef]
    abel
  · have hC_lower : C.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      dsimp only [C, Matrix.of_apply]
      simp [not_lt.mpr hij'.le, ne_of_gt hij']
    rw [Matrix.det_of_isLowerTriangular C hC_lower]
    exact prod_eq_one fun i _ => by simp [C]

/-- Determinant lower bound and exact trace of the Gram matrix `G_{i, j} = ⟪toSignEuclid (x i),
toSignEuclid (x j)⟫` for a near-orthogonal sequence `x`. -/
private theorem gramMatrix_det_ge_and_trace_eq {n k : ℕ} (x : Fin k → BitString n)
    (hu_norm_ge : ∀ i : Fin k,
      (8 / 9 : ℝ) * n ≤ ‖gramSchmidt ℝ (fun j => toSignEuclid (x j)) i‖ ^ 2) :
    let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
      ⟪toSignEuclid (x i), toSignEuclid (x j)⟫
    G.IsHermitian ∧ ((8 / 9 : ℝ) * n) ^ k ≤ G.det ∧ G.trace = (k : ℝ) * n := by
  intro G
  let xv : Fin k → EuclideanSpace ℝ (Fin n) := fun j => toSignEuclid (x j)
  let u := gramSchmidt ℝ xv
  have hu_orth : Pairwise fun i j => ⟪u i, u j⟫ = 0 := gramSchmidt_pairwise_orthogonal ℝ xv
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    if j < i then ⟪u j, xv i⟫ / ‖u j‖ ^ 2 else if j = i then 1 else 0
  obtain ⟨hx_expand, hC_det⟩ := gramSchmidt_expand_lowerTriangular xv
  have hG_fac : G = C * Matrix.diagonal (fun j => ‖u j‖ ^ 2) * Cᵀ := by
    ext i j
    simp only [G, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    change ⟪xv i, xv j⟫ = _
    conv_lhs => rw [hx_expand i, hx_expand j]
    rw [sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial,
        Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        ring
      · intro b _ hba
        simp [hba]
      · intro hnot
        exact absurd (mem_univ a) hnot
    · intro b _ hba
      rw [inner_smul_left, inner_smul_right, hu_orth hba.symm]
      simp
    · intro hnot
      exact absurd (mem_univ a) hnot
  refine ⟨by ext i j; simp [G, real_inner_comm], ?_, ?_⟩
  · rw [hG_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC_det, Matrix.det_diagonal]
    simp only [one_mul, mul_one]
    calc ((8 / 9 : ℝ) * n) ^ k = ∏ _i : Fin k, ((8 / 9 : ℝ) * n) := by simp
      _ ≤ ∏ i : Fin k, ‖u i‖ ^ 2 :=
          prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hu_norm_ge i)
  · rw [Matrix.trace]
    have hterm (i : Fin k) : G.diag i = (n : ℝ) := by
      simp only [Matrix.diag_apply, G, Matrix.of_apply, real_inner_self_eq_norm_sq,
        norm_sq_toSignEuclid]
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Bilinear form identity for a Gram matrix `G_{i, j} = ⟪xv i, xv j⟫`. -/
private theorem inner_sum_smul_eq_dotProduct_mulVec {n k : ℕ}
    (xv : Fin k → EuclideanSpace ℝ (Fin n)) (a b : Fin k → ℝ) :
    ⟪∑ j : Fin k, a j • xv j, ∑ l : Fin k, b l • xv l⟫ =
      dotProduct a ((Matrix.of fun i j => ⟪xv i, xv j⟫) *ᵥ b) := by
  rw [sum_inner, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum, Matrix.mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [inner_smul_left, inner_smul_right, conj_trivial]
  simp only [Matrix.of_apply]
  ring

/-- Every eigenvalue of a real Gram matrix `G_{i, j} = ⟪xv i, xv j⟫` is nonnegative. -/
private theorem gramMatrix_eigenvalues_nonneg {n k : ℕ} (xv : Fin k → EuclideanSpace ℝ (Fin n))
    (hG_herm : (Matrix.of fun i j => ⟪xv i, xv j⟫).IsHermitian) (i : Fin k) :
    0 ≤ hG_herm.eigenvalues i := by
  rw [hG_herm.eigenvalues_eq i]
  have hval := inner_sum_smul_eq_dotProduct_mulVec xv
    (hG_herm.eigenvectorBasis i).ofLp (hG_herm.eigenvectorBasis i).ofLp
  rw [real_inner_self_eq_norm_sq] at hval
  simp only [RCLike.re_to_real, star_trivial]
  change 0 ≤ dotProduct (hG_herm.eigenvectorBasis i).ofLp
    ((Matrix.of fun a b => ⟪xv a, xv b⟫) *ᵥ (hG_herm.eigenvectorBasis i).ofLp)
  rw [← hval]
  exact sq_nonneg _

/-- Right singular vectors associated to strictly positive eigenvalues of a Gram matrix form an
orthonormal family. -/
private theorem gramMatrix_rightSingular_orthonormal {n k s : ℕ}
    (xv : Fin k → EuclideanSpace ℝ (Fin n))
    (hG_herm : (Matrix.of fun i j => ⟪xv i, xv j⟫).IsHermitian)
    (idx : Fin s ↪ Fin k) (hpos : ∀ a : Fin s, 0 < hG_herm.eigenvalues (idx a)) :
    Orthonormal ℝ fun a : Fin s =>
      (Real.sqrt (hG_herm.eigenvalues (idx a)))⁻¹ •
        ∑ j : Fin k, (hG_herm.eigenvectorBasis (idx a)).ofLp j • xv j := by
  let w : Fin s → EuclideanSpace ℝ (Fin n) := fun a =>
    (Real.sqrt (hG_herm.eigenvalues (idx a)))⁻¹ •
      ∑ j : Fin k, (hG_herm.eigenvectorBasis (idx a)).ofLp j • xv j
  have hw_inner (a b : Fin s) : ⟪w a, w b⟫ = if a = b then 1 else 0 := by
    set ia := idx a
    set ib := idx b
    have hquad :
        ⟪∑ j : Fin k, (hG_herm.eigenvectorBasis ia).ofLp j • xv j,
         ∑ l : Fin k, (hG_herm.eigenvectorBasis ib).ofLp l • xv l⟫ =
        hG_herm.eigenvalues ib * ⟪hG_herm.eigenvectorBasis ia, hG_herm.eigenvectorBasis ib⟫ := by
      rw [inner_sum_smul_eq_dotProduct_mulVec]
      rw [hG_herm.mulVec_eigenvectorBasis ib, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, star_trivial]
      ring
    dsimp only [w]
    rw [inner_smul_left, inner_smul_right, hquad]
    simp only [conj_trivial]
    by_cases hab : a = b
    · subst hab
      have hnorm1 : ⟪hG_herm.eigenvectorBasis ia, hG_herm.eigenvectorBasis ia⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hG_herm.eigenvectorBasis.orthonormal.1 ia]
        norm_num
      rw [hnorm1, mul_one, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos a).le]
      exact inv_mul_cancel₀ (hpos a).ne'
    · rw [hG_herm.eigenvectorBasis.orthonormal.2 (idx.injective.ne hab)]
      simp [hab]
  refine ⟨fun a => ?_, fun {a b} hne => by simpa [hne] using hw_inner a b⟩
  have h := hw_inner a a
  simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (w a)]

/-- Squared Euclidean norm bound for a vector of `k` inner products bounded by `√n / 4`. -/
private theorem norm_sq_signInner_vec_le {n k : ℕ} (x : Fin k → BitString n) {y : BitString n}
    (hy : ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) :
    ‖WithLp.toLp 2 (fun j : Fin k => (signInner (x j) y : ℝ))‖ ^ 2 ≤ (k : ℝ) * (n : ℝ) / 16 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ j : Fin k, ((signInner (x j) y : ℝ)) ^ 2
      ≤ ∑ _j : Fin k, ((n : ℝ) / 16) := by
          refine sum_le_sum fun j _ => ?_
          have hsq : |(signInner (x j) y : ℝ)| ^ 2 ≤ (Real.sqrt n / 4) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
          rw [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
          linarith
    _ = (k : ℝ) * (n : ℝ) / 16 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Parseval projection bound: if `y` has small inner products `|⟨x i, y⟩| ≤ √n / 4` with every
`x i`, then its squared projection onto the right singular vectors of eigenvalues `≥ n / 4` is at
most `#S / 2`. -/
private theorem gramMatrix_rightSingular_proj_le {n k : ℕ} (hn : 0 < n)
    (x : Fin k → BitString n)
    (hG_herm : (Matrix.of fun i j => ⟪toSignEuclid (x i), toSignEuclid (x j)⟫).IsHermitian)
    (S : Finset (Fin k)) (hS_ge : ∀ i ∈ S, (n : ℝ) / 4 ≤ hG_herm.eigenvalues i)
    (hS_half : k ≤ 2 * #S) (emb : Fin #S ≃ S)
    {y : BitString n} (hy : ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) :
    ∑ a : Fin #S,
      ⟪(Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ •
          ∑ j : Fin k, (hG_herm.eigenvectorBasis (emb a).val).ofLp j • toSignEuclid (x j),
        toSignEuclid y⟫ ^ 2 ≤ (#S : ℝ) / 2 := by
  have hNR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hev_S_pos (a : Fin #S) : 0 < hG_herm.eigenvalues (emb a).val := by
    linarith [hS_ge (emb a).val (emb a).property]
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j => (signInner (x j) y : ℝ))
  have hterm (a : Fin #S) :
      ⟪(Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ •
          ∑ j : Fin k, (hG_herm.eigenvectorBasis (emb a).val).ofLp j • toSignEuclid (x j),
        toSignEuclid y⟫ ^ 2 =
        (hG_herm.eigenvalues (emb a).val)⁻¹ * ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 := by
    have hin :
        ⟪(Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ •
            ∑ j : Fin k, (hG_herm.eigenvectorBasis (emb a).val).ofLp j • toSignEuclid (x j),
          toSignEuclid y⟫ =
          (Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ *
            ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ := by
      rw [inner_smul_left, sum_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [conj_trivial]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, conj_trivial, inner_toSignEuclid]
      simp [v, mul_comm]
    rw [hin, mul_pow, inv_pow, Real.sq_sqrt (hev_S_pos a).le]
  simp_rw [hterm]
  have hbound1 :
      ∑ a : Fin #S, (hG_herm.eigenvalues (emb a).val)⁻¹ *
          ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 ≤
      (4 / (n : ℝ)) * ‖v‖ ^ 2 := by
    rw [← hG_herm.eigenvectorBasis.sum_sq_inner_right v]
    calc ∑ a : Fin #S, (hG_herm.eigenvalues (emb a).val)⁻¹ *
            ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2
        ≤ ∑ a : Fin #S, (4 / (n : ℝ)) * ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 := by
            refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [inv_le_comm₀ (hev_S_pos a) (by positivity)]
            simpa [one_div] using hS_ge (emb a).val (emb a).property
      _ = (4 / (n : ℝ)) * ∑ a : Fin #S, ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 := by
            rw [mul_sum]
      _ = (4 / (n : ℝ)) * ∑ i ∈ S, ⟪hG_herm.eigenvectorBasis i, v⟫ ^ 2 := by
            congr 1
            rw [← Finset.sum_coe_sort S]
            exact Fintype.sum_equiv emb _ _ fun _ => rfl
      _ ≤ (4 / (n : ℝ)) * ∑ i : Fin k, ⟪hG_herm.eigenvectorBasis i, v⟫ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)
  have h4 : (4 / (n : ℝ)) * ‖v‖ ^ 2 ≤ (k : ℝ) / 4 := by
    calc (4 / (n : ℝ)) * ‖v‖ ^ 2 ≤ (4 / (n : ℝ)) * ((k : ℝ) * (n : ℝ) / 16) :=
          mul_le_mul_of_nonneg_left (norm_sq_signInner_vec_le x hy) (by positivity)
      _ = (k : ℝ) / 4 := by
          field_simp
          ring
  cast_linarith [hbound1, h4, hS_half]

/-- **Near-orthogonal core anti-concentration** [Sherstov2012]: given `k` vectors
`x : Fin k → BitString n` (`n > 0`) such that each `x i` has squared orthogonal projection at most
`n / 9` onto `span {x j | j < i}`, at most `2^n * exp (-k² / (128 n))` strings `y : BitString n`
satisfy `|⟨x i, y⟩| ≤ √n / 4` for all `i`. -/
private theorem card_filter_forall_abs_signInner_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (x : Fin k → BitString n)
    (hproj : ∀ i : Fin k,
      ‖(Submodule.span ℝ (Set.image (fun j : Fin k => toSignEuclid (x j))
        {j | j < i})).starProjection
        (toSignEuclid (x i))‖ ^ 2 ≤ (n : ℝ) / 9) :
    (#{y : BitString n | ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4} : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-((k : ℝ) ^ 2 / (128 * n))) := by
  let xv : Fin k → EuclideanSpace ℝ (Fin n) := fun i => toSignEuclid (x i)
  obtain ⟨hG_herm, hG_det, hG_trace⟩ :=
    gramMatrix_det_ge_and_trace_eq x (gramSchmidt_norm_sq_ge_of_proj_le x hproj)
  have hev_nn := gramMatrix_eigenvalues_nonneg xv hG_herm
  have hsum_ev : ∑ i : Fin k, hG_herm.eigenvalues i = k * n := by
    simpa [hG_trace] using hG_herm.trace_eq_sum_eigenvalues.symm
  have hprod_ev : ((8 / 9 : ℝ) * n) ^ k ≤ ∏ i : Fin k, hG_herm.eigenvalues i := by
    simpa [hG_herm.det_eq_prod_eigenvalues] using hG_det
  set S : Finset (Fin k) := univ.filter fun i => (n : ℝ) / 4 ≤ hG_herm.eigenvalues i
  have hS_half : k ≤ 2 * #S :=
    half_le_card_large_of_sum_prod (Nat.cast_pos.mpr hn) hG_herm.eigenvalues hev_nn hsum_ev hprod_ev
  have hs_pos : 0 < #S := by omega
  let emb : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let idx : Fin #S ↪ Fin k := emb.toEmbedding.trans (Function.Embedding.subtype _)
  have hNR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hev_S_pos (a : Fin #S) : 0 < hG_herm.eigenvalues (idx a) := by
    have h := (mem_filter.mp (emb a).property).2
    change 0 < hG_herm.eigenvalues (emb a).val
    linarith
  let w : Fin #S → EuclideanSpace ℝ (Fin n) := fun a =>
    (Real.sqrt (hG_herm.eigenvalues (idx a)))⁻¹ •
      ∑ j : Fin k, (hG_herm.eigenvectorBasis (idx a)).ofLp j • xv j
  have hw_ortho : Orthonormal ℝ w :=
    gramMatrix_rightSingular_orthonormal xv hG_herm idx hev_S_pos
  have hsub_y :
      (univ.filter fun y : BitString n =>
        ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) ⊆
      (univ.filter fun y : BitString n =>
        ∑ a : Fin #S, ⟪w a, toSignEuclid y⟫ ^ 2 ≤ (#S : ℝ) / 2) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact gramMatrix_rightSingular_proj_le hn x hG_herm S
      (fun _ hi => (mem_filter.mp hi).2) hS_half emb hy
  have h1 : (#{y : BitString n | ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4} : ℝ) ≤
      (#{y : BitString n | ∑ a : Fin #S, ⟪w a, toSignEuclid y⟫ ^ 2 ≤ (#S : ℝ) / 2} : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub_y)
  refine h1.trans ((card_orthonormal_sq_le_half_le hn hs_pos w hw_ortho).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : (k : ℝ) ^ 2 ≤ 4 * (#S : ℝ) ^ 2 := by cast_nlinarith [hS_half]
  rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Markov pruning on a rectangle: if at most an `ε`-fraction of `A × B` satisfies a bad predicate,
at least `#B / 2` elements of `B` have at most `2 * ε * #A` bad partners in `A`. -/
private theorem card_filter_good_partners_ge_half {α β : Type*}
    (A : Finset α) (B : Finset β) (bad : α → β → Prop) [DecidableRel bad]
    {ε : ℝ} (hε : 0 < ε) (hA : (0 : ℝ) < #A)
    (hfrac : (#{q ∈ A ×ˢ B | bad q.1 q.2} : ℝ) ≤ ε * (#A : ℝ) * (#B : ℝ)) :
    (#B : ℝ) / 2 ≤
      (#(B.filter fun y => (#(A.filter fun x => bad x y) : ℝ) ≤ 2 * ε * (#A : ℝ)) : ℝ) := by
  classical
  let B' := B.filter fun y => (#(A.filter fun x => bad x y) : ℝ) ≤ 2 * ε * (#A : ℝ)
  let Bbad := B.filter fun y => 2 * ε * (#A : ℝ) < (#(A.filter fun x => bad x y) : ℝ)
  have hdisj : Disjoint B' Bbad := disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hunion : B' ∪ Bbad = B := by
    ext y
    simp only [B', Bbad, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (#(A.filter fun x => bad x y) : ℝ) (2 * ε * (#A : ℝ)) with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hcard_sum : (#B' : ℝ) + (#Bbad : ℝ) = (#B : ℝ) := by
    exact_mod_cast (by rw [← card_union_of_disjoint hdisj, hunion] : #B' + #Bbad = #B)
  have hbad_sum : (2 * ε * (#A : ℝ)) * (#Bbad : ℝ) ≤ (#{q ∈ A ×ˢ B | bad q.1 q.2} : ℝ) := by
    have h1 : (2 * ε * (#A : ℝ)) * (#Bbad : ℝ) ≤
        ∑ y ∈ Bbad, (#(A.filter fun x => bad x y) : ℝ) := by
      calc (2 * ε * (#A : ℝ)) * (#Bbad : ℝ)
          = ∑ _y ∈ Bbad, (2 * ε * (#A : ℝ)) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Bbad, (#(A.filter fun x => bad x y) : ℝ) :=
            sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    have h2 : ∑ y ∈ Bbad, (#(A.filter fun x => bad x y) : ℝ) ≤
        ∑ y ∈ B, (#(A.filter fun x => bad x y) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : ∑ y ∈ B, #(A.filter fun x => bad x y) = #{q ∈ A ×ˢ B | bad q.1 q.2} := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, ← Finset.sum_product']
    cast_linarith [h1, h2, h3]
  have h2ε : 0 < 2 * ε * (#A : ℝ) := by positivity
  nlinarith

/-- Upper tail bound on vectors with squared projection `≥ n / 9` onto a subspace of dimension at
most `n / 50`. -/
private theorem card_subspace_proj_ge_ninth_le {n m : ℕ} (hm : m ≤ n / 50)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hdim : Module.finrank ℝ V ≤ m) :
    (#{x : BitString n | (n : ℝ) / 9 ≤ ‖V.starProjection (toSignEuclid x)‖ ^ 2} : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50) := by
  have h2le_exp : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hup := card_subspace_proj_ge_le V (lam := 1 / 4) (t := (n : ℝ) / 9)
    (by norm_num) (by norm_num)
  refine hup.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsq2 : (Real.sqrt (1 - 2 * (1 / 4 : ℝ)))⁻¹ = Real.sqrt 2 := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
  rw [hsq2]
  have hsqrt2 : Real.sqrt 2 ≤ Real.exp (3 / 8) := by
    have hsq : (Real.sqrt 2) ^ 2 ≤ (Real.exp (3 / 8)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), ← Real.exp_natCast_mul,
        show (2 : ℕ) * (3 / 8 : ℝ) = 3 / 4 by norm_num]
      exact h2le_exp
    exact le_of_sq_le_sq hsq (Real.exp_pos _).le
  have hpow_le : (Real.sqrt 2) ^ Module.finrank ℝ V ≤ Real.exp ((3 / 8 : ℝ) * m) := by
    calc (Real.sqrt 2) ^ Module.finrank ℝ V
        ≤ (Real.exp (3 / 8)) ^ Module.finrank ℝ V :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt2 _
      _ = Real.exp ((Module.finrank ℝ V : ℝ) * (3 / 8)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp ((3 / 8 : ℝ) * m) := by
          refine Real.exp_le_exp.mpr ?_
          cast_linarith [hdim]
  calc (Real.sqrt 2) ^ Module.finrank ℝ V * Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) / 9))
      ≤ Real.exp ((3 / 8 : ℝ) * m) * Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) / 9)) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = Real.exp ((3 / 8 : ℝ) * m - (n : ℝ) / 36) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-(n : ℝ) / 50) := by
        refine Real.exp_le_exp.mpr ?_
        have hm50 : m * 50 ≤ n := by omega
        cast_linarith [hm50]

/-- Averaging step: given `Agood ⊆ A` with `#A / 2 ≤ #Agood` and `Bprev ⊆ B'` where every `y ∈ B'`
has at most `2 * ε * #A` bad partners in `A`, some `a_new ∈ Agood` preserves at least
`(1 - 4 * ε) * #Bprev` elements of `Bprev`. -/
private theorem exists_good_partner_avg {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (A Agood Bprev : Finset (BitString n)) (hsub : Agood ⊆ A)
    (hAgood_ge : (#A : ℝ) / 2 ≤ (#Agood : ℝ)) (hAgood_pos : (0 : ℝ) < #Agood)
    (hBprev_bad : ∀ y ∈ Bprev,
      (#(A.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) : ℝ) ≤ 2 * ε * (#A : ℝ)) :
    ∃ a ∈ Agood,
      (1 - 4 * ε) * (#Bprev : ℝ) ≤
        (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
  have hAgood_ne : Agood.Nonempty := card_pos.mp (by exact_mod_cast hAgood_pos)
  have hswapR :
      ∑ a ∈ Agood, (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) =
      ∑ y ∈ Bprev, (#(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
    have hswap_cnt :
        ∑ a ∈ Agood, #(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) =
        ∑ y ∈ Bprev, #(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hswap_cnt
  have hsum_good :
      (1 - 4 * ε) * (#Agood : ℝ) * (#Bprev : ℝ) ≤
      ∑ a ∈ Agood, (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
    rw [hswapR]
    calc (1 - 4 * ε) * (#Agood : ℝ) * (#Bprev : ℝ)
        = ∑ _y ∈ Bprev, ((1 - 4 * ε) * (#Agood : ℝ)) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Bprev,
            (#(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
          refine sum_le_sum fun y hy => ?_
          have hsplit :
              (#(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) +
              (#(Agood.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) : ℝ) =
              (#Agood : ℝ) := by
            have hd : Disjoint
                (Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4)
                (Agood.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) :=
              disjoint_filter.mpr fun _ _ h1 h2 => by linarith
            have hu : (Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) ∪
                (Agood.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) = Agood := by
              ext a
              simp only [mem_union, mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro h
                rcases le_or_gt |(signInner a y : ℝ)| (Real.sqrt n / 4) with h1 | h2
                · exact Or.inl ⟨h, h1⟩
                · exact Or.inr ⟨h, h2⟩
            exact_mod_cast (by rw [← card_union_of_disjoint hd, hu] :
              #(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) +
              #(Agood.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) = #Agood)
          have hsub_bad := filter_subset_filter
            (fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) hsub
          have h1 : (#(Agood.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) : ℝ) ≤
              2 * ε * (#A : ℝ) :=
            (Nat.cast_le.mpr (card_le_card hsub_bad)).trans (hBprev_bad y hy)
          nlinarith
  by_contra hall
  push Not at hall
  have hlt : ∑ a ∈ Agood,
      (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) <
      ∑ _a ∈ Agood, (1 - 4 * ε) * (#Bprev : ℝ) :=
    sum_lt_sum_of_nonempty hAgood_ne fun a ha => hall a ha
  rw [sum_const, nsmul_eq_mul] at hlt
  linarith

/-- Extending a near-orthogonal sequence `xprev` by `a_new` via `Fin.snoc` preserves the prefix
projection invariant. -/
private theorem snoc_proj_invariant {n m : ℕ} (xprev : Fin m → BitString n) (a_new : BitString n)
    (hproj_prev : ∀ i : Fin m,
      ‖(Submodule.span ℝ (Set.image (fun j : Fin m => toSignEuclid (xprev j))
        {j | j < i})).starProjection (toSignEuclid (xprev i))‖ ^ 2 ≤ (n : ℝ) / 9)
    (hnew : ‖(Submodule.span ℝ (Set.range fun j : Fin m => toSignEuclid (xprev j))).starProjection
      (toSignEuclid a_new)‖ ^ 2 ≤ (n : ℝ) / 9)
    (i : Fin (m + 1)) :
    ‖(Submodule.span ℝ (Set.image
      (fun j : Fin (m + 1) => toSignEuclid (Fin.snoc (α := fun _ => BitString n) xprev a_new j))
      {j | j < i})).starProjection
      (toSignEuclid (Fin.snoc (α := fun _ => BitString n) xprev a_new i))‖ ^ 2 ≤ (n : ℝ) / 9 := by
  let xnext : Fin (m + 1) → BitString n := Fin.snoc xprev a_new
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hset : Set.image (fun l : Fin (m + 1) => toSignEuclid (xnext l)) {l | l < Fin.last m} =
        Set.range (fun j : Fin m => toSignEuclid (xprev j)) := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨l, hl, rfl⟩
        refine ⟨⟨l.val, hl⟩, ?_⟩
        have hsnoc : xnext l = xprev ⟨l.val, hl⟩ := by
          have h1 : l = (⟨l.val, hl⟩ : Fin m).castSucc := Fin.ext rfl
          conv_lhs => rw [h1]
          dsimp only [xnext]
          rw [Fin.snoc_castSucc]
        rw [hsnoc]
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, j.castSucc_lt_last, by simp [xnext]⟩
    rw [hset]
    simpa [xnext, Fin.snoc_last] using hnew
  · have hset : Set.image (fun l : Fin (m + 1) => toSignEuclid (xnext l)) {l | l < j.castSucc} =
        Set.image (fun l : Fin m => toSignEuclid (xprev l)) {l | l < j} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨l, hl, rfl⟩
        have hlt : l.val < m := lt_trans hl j.isLt
        refine ⟨⟨l.val, hlt⟩, hl, ?_⟩
        have hsnoc : xnext l = xprev ⟨l.val, hlt⟩ := by
          have h1 : l = (⟨l.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
          conv_lhs => rw [h1]
          dsimp only [xnext]
          rw [Fin.snoc_castSucc]
        rw [hsnoc]
      · rintro ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, hl, by simp [xnext]⟩
    rw [hset]
    simpa [xnext, Fin.snoc_castSucc] using hproj_prev j

/-- Inductive extraction of `m ≤ n / 50` near-orthogonal vectors from `A` preserving a
`(1 - 4 * ε) ^ m` fraction of `B'`. -/
private theorem exists_near_orthogonal_core {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h4ε : 4 * ε ≤ 1)
    (A B' : Finset (BitString n))
    (hA_large : 2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50) ≤ (#A : ℝ))
    (hB'_bad : ∀ y ∈ B',
      (#(A.filter fun x => Real.sqrt n / 4 < |(signInner x y : ℝ)|) : ℝ) ≤ 2 * ε * (#A : ℝ)) :
    ∀ m : ℕ, m ≤ n / 50 →
      ∃ x : Fin m → BitString n,
        (∀ i : Fin m,
          ‖(Submodule.span ℝ (Set.image (fun j : Fin m => toSignEuclid (x j))
            {j | j < i})).starProjection (toSignEuclid (x i))‖ ^ 2 ≤ (n : ℝ) / 9) ∧
        (1 - 4 * ε) ^ m * (#B' : ℝ) ≤
          (#(B'.filter fun y => ∀ i : Fin m, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
  intro m
  induction m with
  | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ m ih =>
      intro hm
      obtain ⟨xprev, hproj_prev, hB_prev⟩ := ih (by omega)
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ (Set.range fun j : Fin m => toSignEuclid (xprev j))
      have hdimV : Module.finrank ℝ V ≤ m := by
        have h1 := finrank_span_le_card (R := ℝ) (Set.range fun j : Fin m => toSignEuclid (xprev j))
        rw [Set.toFinset_card] at h1
        have h2 : Fintype.card (Set.range fun j : Fin m => toSignEuclid (xprev j)) ≤ m := by
          simpa using Fintype.card_range_le fun j : Fin m => toSignEuclid (xprev j)
        exact h1.trans h2
      let Agood := A.filter fun a => ‖V.starProjection (toSignEuclid a)‖ ^ 2 ≤ (n : ℝ) / 9
      have hAgood_ge : (#A : ℝ) / 2 ≤ (#Agood : ℝ) := by
        let Abad := A.filter fun a => (n : ℝ) / 9 < ‖V.starProjection (toSignEuclid a)‖ ^ 2
        have hdisj : Disjoint Agood Abad := disjoint_filter.mpr fun _ _ h1 h2 => by linarith
        have hunion : Agood ∪ Abad = A := by
          ext a
          simp only [Agood, Abad, mem_union, mem_filter]
          exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h =>
            (le_or_gt _ _).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
        have hsum_A : (#Agood : ℝ) + (#Abad : ℝ) = (#A : ℝ) := by
          exact_mod_cast (by rw [← card_union_of_disjoint hdisj, hunion] : #Agood + #Abad = #A)
        have hAbad_sub : Abad ⊆ univ.filter fun a : BitString n =>
            (n : ℝ) / 9 ≤ ‖V.starProjection (toSignEuclid a)‖ ^ 2 := fun a ha => by
          simp only [Abad, mem_filter, mem_univ, true_and] at ha ⊢
          exact ha.2.le
        have hAbad_le : (#Abad : ℝ) ≤ (#A : ℝ) / 2 :=
          ((Nat.cast_le.mpr (card_le_card hAbad_sub)).trans
            (card_subspace_proj_ge_ninth_le (by omega) V hdimV)).trans (by linarith)
        linarith
      have hAgood_pos : (0 : ℝ) < #Agood :=
        lt_of_lt_of_le (by positivity)
          (by linarith : (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50) ≤ (#Agood : ℝ))
      let Bprev := B'.filter fun y => ∀ i : Fin m, |(signInner (xprev i) y : ℝ)| ≤ Real.sqrt n / 4
      obtain ⟨a_new, ha_new, hB_new⟩ := exists_good_partner_avg hε A Agood Bprev
        (filter_subset _ _) hAgood_ge hAgood_pos fun y hy => hB'_bad y (mem_filter.mp hy).1
      let xnext : Fin (m + 1) → BitString n := Fin.snoc xprev a_new
      refine ⟨xnext, snoc_proj_invariant xprev a_new hproj_prev (mem_filter.mp ha_new).2, ?_⟩
      have hfilter_eq :
          (B'.filter fun y =>
            ∀ i : Fin (m + 1), |(signInner (xnext i) y : ℝ)| ≤ Real.sqrt n / 4) =
          (Bprev.filter fun y => |(signInner a_new y : ℝ)| ≤ Real.sqrt n / 4) := by
        ext y
        simp only [Bprev, mem_filter]
        refine ⟨fun ⟨hy, hall⟩ =>
            ⟨⟨hy, fun j => by simpa [xnext, Fin.snoc_castSucc] using hall j.castSucc⟩,
              by simpa [xnext, Fin.snoc_last] using hall (Fin.last m)⟩,
          fun ⟨⟨hy, hprev⟩, hlast⟩ => ⟨hy, fun i =>
            Fin.lastCases (by simpa [xnext, Fin.snoc_last] using hlast)
              (fun j => by simpa [xnext, Fin.snoc_castSucc] using hprev j) i⟩⟩
      rw [hfilter_eq, pow_succ']
      calc (1 - 4 * ε) * (1 - 4 * ε) ^ m * (#B' : ℝ)
          = (1 - 4 * ε) * ((1 - 4 * ε) ^ m * (#B' : ℝ)) := by ring
        _ ≤ (1 - 4 * ε) * (#Bprev : ℝ) := mul_le_mul_of_nonneg_left hB_prev (by linarith)
        _ ≤ (#(Bprev.filter fun y => |(signInner a_new y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := hB_new

/-- Exponent-cancellation step converting `(1 - 4 * 10⁻⁶)^k * (b / 2) ≤ 2^n * exp (-k² / (128 n))`
(`k = n / 50`, `256 ≤ n`) into `b ≤ 2 * 2^n * exp (-n / 500000)`. -/
private theorem le_two_mul_pow_exp_of_core_bound {n : ℕ} (hn : 256 ≤ n) {b : ℝ} (hb : 0 ≤ b)
    (hchain : (1 - 4 * (1 / 1000000 : ℝ)) ^ (n / 50) * (b / 2) ≤
      (2 : ℝ) ^ n * Real.exp (-(((n / 50 : ℕ) : ℝ) ^ 2 / (128 * n)))) :
    b ≤ 2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 500000) := by
  set ε : ℝ := 1 / 1000000
  set k := n / 50
  have hpow_ge : Real.exp (-(8 * ε * k)) ≤ (1 - 4 * ε) ^ k := by
    have hexp_1m4 : Real.exp (-(8 * ε)) ≤ 1 - 4 * ε := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num [ε])]
      exact (by norm_num [ε] : (1 - 4 * ε)⁻¹ ≤ 1 + 8 * ε).trans
        (by linarith [Real.add_one_le_exp (8 * ε)])
    calc Real.exp (-(8 * ε * k)) = Real.exp ((k : ℕ) * (-(8 * ε))) := by congr 1; ring
      _ = (Real.exp (-(8 * ε))) ^ k := Real.exp_natCast_mul _ _
      _ ≤ (1 - 4 * ε) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1m4 k
  have h1 := (mul_le_mul_of_nonneg_right hpow_ge (by positivity)).trans hchain
  have h2 : b / 2 ≤ (2 : ℝ) ^ n * Real.exp (8 * ε * k - (k : ℝ) ^ 2 / (128 * n)) := by
    calc b / 2
        = Real.exp (8 * ε * k) * (Real.exp (-(8 * ε * k)) * (b / 2)) := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
      _ ≤ Real.exp (8 * ε * k) * ((2 : ℝ) ^ n * Real.exp (-((k : ℝ) ^ 2 / (128 * n)))) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (2 : ℝ) ^ n * Real.exp (8 * ε * k - (k : ℝ) ^ 2 / (128 * n)) := by
            rw [mul_left_comm, ← Real.exp_add]
            ring_nf
  have hexp_net : 8 * ε * k - (k : ℝ) ^ 2 / (128 * n) ≤ -(n : ℝ) / 500000 := by
    have hk_lo : (n : ℝ) / 60 ≤ k := by cast_linarith [show n ≤ 60 * k by omega]
    have hk_hi : (k : ℝ) ≤ (n : ℝ) / 50 := by cast_linarith [show 50 * k ≤ n by omega]
    have hNR : (0 : ℝ) < n := by positivity
    have hk2 : (n : ℝ) / 460800 ≤ (k : ℝ) ^ 2 / (128 * n) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    norm_num [ε] at hk_hi ⊢
    linarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_net) (by positivity))
  linarith

/-- **Rectangle anti-concentration for near-orthogonal sets** [Sherstov2012]:
if `256 ≤ n` and `A, B : Finset (BitString n)` satisfy
`#{q ∈ A ×ˢ B | √n / 4 < |⟨q.1, q.2⟩|} ≤ 10⁻⁶ * #A * #B`, then
`#A * #B ≤ 2 * 4^n * exp (-n / 500000)`. -/
theorem card_mul_card_le_of_almost_orthogonal {n : ℕ} (hn : 256 ≤ n)
    (A B : Finset (BitString n))
    (hfrac : (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) ≤
      (1 / 1000000 : ℝ) * (#A : ℝ) * (#B : ℝ)) :
    (#A : ℝ) * (#B : ℝ) ≤ 2 * (4 : ℝ) ^ n * Real.exp (-(n : ℝ) / 500000) := by
  have h4pow : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hA_max : (#A : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ A).trans_eq (by simp)
  have hB_max : (#B : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ B).trans_eq (by simp)
  by_cases hA_small : (#A : ℝ) < 2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50)
  · rw [h4pow]
    have hexp : Real.exp (-(n : ℝ) / 50) ≤ Real.exp (-(n : ℝ) / 500000) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc (#A : ℝ) * (#B : ℝ)
        ≤ (2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50)) * (2 : ℝ) ^ n :=
          mul_le_mul hA_small.le hB_max (Nat.cast_nonneg _) (by positivity)
      _ = 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.exp (-(n : ℝ) / 50) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.exp (-(n : ℝ) / 500000) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  push Not at hA_small
  set ε : ℝ := 1 / 1000000
  let B' := B.filter fun y =>
    (#(A.filter fun x => Real.sqrt n / 4 < |(signInner x y : ℝ)|) : ℝ) ≤ 2 * ε * (#A : ℝ)
  have hB'_ge : (#B : ℝ) / 2 ≤ (#B' : ℝ) := card_filter_good_partners_ge_half A B
    (fun x y => Real.sqrt n / 4 < |(signInner x y : ℝ)|) (by positivity)
    (lt_of_lt_of_le (by positivity) hA_small) hfrac
  set k := n / 50
  obtain ⟨xk, hproj_k, hB_k⟩ := exists_near_orthogonal_core (by positivity) (by norm_num [ε]) A B'
    hA_small (fun y hy => (mem_filter.mp hy).2) k le_rfl
  have hB_chain :
      (1 - 4 * ε) ^ k * ((#B : ℝ) / 2) ≤ (2 : ℝ) ^ n * Real.exp (-((k : ℝ) ^ 2 / (128 * n))) := by
    have hsub_all :
        (B'.filter fun y => ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4) ⊆
        (univ.filter fun y : BitString n =>
          ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4) := fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy.2
    calc (1 - 4 * ε) ^ k * ((#B : ℝ) / 2)
        ≤ (1 - 4 * ε) ^ k * (#B' : ℝ) :=
          mul_le_mul_of_nonneg_left hB'_ge (pow_nonneg (by norm_num [ε]) k)
      _ ≤ (#(B'.filter fun y => ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) :=
          hB_k
      _ ≤ (#{y : BitString n | ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4} : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub_all)
      _ ≤ (2 : ℝ) ^ n * Real.exp (-((k : ℝ) ^ 2 / (128 * n))) :=
          card_filter_forall_abs_signInner_le (by omega) (by omega) xk hproj_k
  have hB_le := le_two_mul_pow_exp_of_core_bound hn (Nat.cast_nonneg _) hB_chain
  rw [h4pow]
  calc (#A : ℝ) * (#B : ℝ)
      ≤ (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 500000)) :=
        mul_le_mul hA_max hB_le (Nat.cast_nonneg _) (by positivity)
    _ = 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.exp (-(n : ℝ) / 500000) := by ring

/-- **Uniform rectangle corruption for Gap Orthogonality**: under the uniform distribution
`ν = PMF.uniformOfFintype (BitString n × BitString n)` (`256 ≤ n`), every rectangle `A × B`
satisfies
`10⁻⁶ * ν(A × B ∩ {|⟨x, y⟩| ≤ √n / 8}) ≤ ν(A × B ∩ {|⟨x, y⟩| > √n / 4}) + 2 exp (-n / 500000)`. -/
theorem gapOrth_rectangle_corrupted {n : ℕ} (hn : 256 ≤ n)
    (A B : Finset (BitString n)) :
    (1 / 1000000 : ℝ) *
        ∑ x ∈ A, ∑ y ∈ B,
          (if |(signInner x y : ℝ)| ≤ Real.sqrt n / 8 then
            ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) ≤
      (∑ x ∈ A, ∑ y ∈ B,
        if Real.sqrt n / 4 < |(signInner x y : ℝ)| then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) +
      2 * Real.exp (-(n : ℝ) / 500000) := by
  have hcard_prod : (Fintype.card (BitString n × BitString n) : ℝ) = (4 : ℝ) ^ n := by
    rw [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hmass (x y : BitString n) :
      ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal = 1 / (4 : ℝ) ^ n := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_prod, one_div]
  have hyes_le :
      (∑ x ∈ A, ∑ y ∈ B,
        if |(signInner x y : ℝ)| ≤ Real.sqrt n / 8 then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) ≤
      (#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n := by
    calc _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, (1 / (4 : ℝ) ^ n) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [hmass]
            split_ifs
            · exact le_rfl
            · positivity
      _ = (#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n := by
          simp only [sum_const, nsmul_eq_mul]
          ring
  have hno_eq :
      (∑ x ∈ A, ∑ y ∈ B,
        if Real.sqrt n / 4 < |(signInner x y : ℝ)| then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) =
      (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) / (4 : ℝ) ^ n := by
    simp_rw [hmass]
    have hcnt :
        (∑ x ∈ A, ∑ y ∈ B, if Real.sqrt n / 4 < |(signInner x y : ℝ)| then (1 : ℝ) else 0) =
        (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) := by
      rw [← Finset.sum_product', Finset.card_filter, Nat.cast_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [← hcnt, sum_div]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  by_cases hbig :
      (1 / 1000000 : ℝ) * (#A : ℝ) * (#B : ℝ) ≤
        (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ)
  · rw [hno_eq]
    have h1 : (1 / 1000000 : ℝ) * ((#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n) ≤
        (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) / (4 : ℝ) ^ n := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hyes_le (by norm_num : (0 : ℝ) ≤ 1 / 1000000),
      Real.exp_pos (-(n : ℝ) / 500000)]
  · push Not at hbig
    have hsh := card_mul_card_le_of_almost_orthogonal hn A B hbig.le
    have hdiv : (#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n ≤ 2 * Real.exp (-(n : ℝ) / 500000) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hno_nn : 0 ≤ ∑ x ∈ A, ∑ y ∈ B,
        if Real.sqrt n / 4 < |(signInner x y : ℝ)| then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith [mul_le_mul_of_nonneg_left (hyes_le.trans hdiv) (by norm_num : (0 : ℝ) ≤ 1 / 1000000),
      Real.exp_pos (-(n : ℝ) / 500000)]

/-! ### Section 4: Uniform `YES` mass and `R_{1/3}(GAPORT_n) = Ω(n)` -/

/-- Elementary central binomial lower bound `(4 ^ m) ^ 2 ≤ (4 * m + 1) * (m.centralBinom) ^ 2`. -/
private theorem centralBinom_sq_ge (m : ℕ) :
    (4 ^ m) ^ 2 ≤ (4 * m + 1) * m.centralBinom ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hrec := Nat.succ_mul_centralBinom_succ m
      have h1 : (m + 1) ^ 2 * (4 ^ (m + 1)) ^ 2 = 16 * (m + 1) ^ 2 * (4 ^ m) ^ 2 := by
        rw [pow_succ]
        ring
      have h2 : (m + 1) ^ 2 * ((4 * (m + 1) + 1) * (m + 1).centralBinom ^ 2) =
          (4 * m + 5) * (2 * (2 * m + 1)) ^ 2 * m.centralBinom ^ 2 := by
        calc (m + 1) ^ 2 * ((4 * (m + 1) + 1) * (m + 1).centralBinom ^ 2)
            = (4 * m + 5) * ((m + 1) * (m + 1).centralBinom) ^ 2 := by ring
          _ = (4 * m + 5) * (2 * (2 * m + 1) * m.centralBinom) ^ 2 := by rw [hrec]
          _ = (4 * m + 5) * (2 * (2 * m + 1)) ^ 2 * m.centralBinom ^ 2 := by ring
      have hcoef : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ (4 * m + 5) * (2 * (2 * m + 1)) ^ 2 := by
        nlinarith
      have hmul : (m + 1) ^ 2 * (4 ^ (m + 1)) ^ 2 ≤
          (m + 1) ^ 2 * ((4 * (m + 1) + 1) * (m + 1).centralBinom ^ 2) := by
        rw [h1, h2]
        calc 16 * (m + 1) ^ 2 * (4 ^ m) ^ 2
            ≤ 16 * (m + 1) ^ 2 * ((4 * m + 1) * m.centralBinom ^ 2) :=
              Nat.mul_le_mul_left _ ih
          _ = (16 * (m + 1) ^ 2 * (4 * m + 1)) * m.centralBinom ^ 2 := by ring
          _ ≤ ((4 * m + 5) * (2 * (2 * m + 1)) ^ 2) * m.centralBinom ^ 2 :=
              Nat.mul_le_mul_right _ hcoef
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (Nat.succ_pos m))

/-- Lower bound on the middle binomial coefficient: `2 ^ n / (4 * √n) ≤ C(n, ⌊n / 2⌋)`. -/
private theorem choose_half_ge_div_sqrt {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ n / (4 * Real.sqrt n) ≤ (n.choose (n / 2) : ℝ) := by
  set m := n / 2
  have hcb_m : ((4 ^ m : ℕ) : ℝ) ^ 2 ≤ ((4 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
    have h := centralBinom_sq_ge m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  have h4m_le : ((4 * m + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
    have : 4 * m + 1 ≤ 4 * n := by omega
    exact_mod_cast this
  have h2m_choose : (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt n) ≤ ((2 * m).choose m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : ((2 : ℝ) ^ (2 * m)) ^ 2 ≤ (((2 * m).choose m : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
      have h4eq : ((4 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
        norm_num
      rw [← h4eq]
      calc ((4 ^ m : ℕ) : ℝ) ^ 2
          ≤ ((4 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := hcb_m
        _ ≤ (4 * (n : ℝ)) * ((2 * m).choose m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h4m_le (sq_nonneg _)
        _ = (((2 * m).choose m : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  rcases Nat.even_or_odd' n with ⟨m', rfl | rfl⟩
  · have hm_eq : m = m' := by omega
    rw [hm_eq] at h2m_choose ⊢
    have hdiv : (2 : ℝ) ^ (2 * m') / (4 * Real.sqrt ((2 * m' : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (2 * m') / (2 * Real.sqrt ((2 * m' : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [Real.sqrt_nonneg ((2 * m' : ℕ) : ℝ)])
    exact hdiv.trans h2m_choose
  · have hm_eq : m = m' := by omega
    rw [hm_eq]
    have hchR : ((2 * m').choose m' : ℝ) ≤ ((2 * m' + 1).choose m' : ℝ) := by
      exact_mod_cast Nat.choose_le_choose m' (Nat.le_succ _)
    have hpow : (2 : ℝ) ^ (2 * m' + 1) / (4 * Real.sqrt ((2 * m' + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (2 * m') / (2 * Real.sqrt ((2 * m' + 1 : ℕ) : ℝ)) := by
      rw [pow_succ]
      ring
    rw [hpow]
    exact (hm_eq ▸ h2m_choose).trans hchR

/-- Single-step ratio lower bound `(n - (m + j)) / (m + j + 1) ≥ 1 - (2 * r + 1) / m`. -/
private theorem choose_shift_step_ge {n j : ℕ} (hn : 256 ≤ n) (hj : j ≤ Nat.sqrt n / 32) :
    1 - ((2 * ((Nat.sqrt n / 32 : ℕ) : ℝ) + 1) / (n / 2 : ℕ)) ≤
      ((n - (n / 2 + j) : ℕ) : ℝ) / ((n / 2 + j + 1 : ℕ) : ℝ) := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have hmj_le : m + j ≤ n := by
    have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < (m + j + 1 : ℕ) := by positivity
  rw [le_div_iff₀ hmj_pos]
  have hsub : ((n - (m + j) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub hmj_le]
    push_cast
    ring
  rw [hsub]
  have hnm : (m : ℝ) ≤ (n : ℝ) - m := by cast_linarith [show 2 * m ≤ n by omega]
  have h1 : 2 * (j : ℝ) + 1 ≤ ((2 * (r : ℝ) + 1) / m) * ((m + j + 1 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    cast_nlinarith [hj]
  cast_linarith [hnm, h1]

/-- Bernoulli lower bound on binomial coefficients shifted by `j ≤ ⌊√n⌋ / 32` from `⌊n / 2⌋`. -/
private theorem choose_shift_ratio_ge {n : ℕ} (hn : 256 ≤ n) :
    ∀ j : ℕ, j ≤ Nat.sqrt n / 32 →
      (1 - ((j : ℝ) * (2 * (Nat.sqrt n / 32 : ℕ) + 1) / (n / 2 : ℕ))) * (n.choose (n / 2) : ℝ) ≤
        (n.choose (n / 2 + j) : ℝ) := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have h1024 : 1024 * r ^ 2 ≤ n := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hr2 : 32 * r ≤ Nat.sqrt n := Nat.mul_div_le _ 32
    nlinarith
  have hm2 : n ≤ 2 * m + 1 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1m_nn : 0 ≤ 1 - ((2 * (r : ℝ) + 1) / m) := by
    rw [sub_nonneg, div_le_one hm_pos]
    have : 2 * r + 1 ≤ m := by nlinarith
    exact_mod_cast this
  intro j
  induction j with
  | zero =>
      intro _
      simp
  | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep_nat : (m + j + 1) * n.choose (m + j + 1) = (n - (m + j)) * n.choose (m + j) := by
        have := Nat.choose_succ_right_eq n (m + j)
        linarith
      have hstepR : ((m + j + 1 : ℕ) : ℝ) * (n.choose (m + j + 1) : ℝ) =
          ((n - (m + j) : ℕ) : ℝ) * (n.choose (m + j) : ℝ) := by exact_mod_cast hstep_nat
      have hmj_pos : (0 : ℝ) < (m + j + 1 : ℕ) := by positivity
      have hprod_ge :
          (1 - ((j + 1 : ℕ) : ℝ) * (2 * r + 1) / m) ≤
            (1 - ((2 * (r : ℝ) + 1) / m)) * (1 - ((j : ℝ) * (2 * r + 1) / m)) := by
        have hnn : 0 ≤ ((2 * (r : ℝ) + 1) / m) * ((j : ℝ) * (2 * r + 1) / m) := by positivity
        have hexp :
            (1 - ((2 * (r : ℝ) + 1) / m)) * (1 - ((j : ℝ) * (2 * r + 1) / m)) -
            (1 - ((j + 1 : ℕ) : ℝ) * (2 * r + 1) / m) =
            ((2 * (r : ℝ) + 1) / m) * ((j : ℝ) * (2 * r + 1) / m) := by
          push_cast
          ring
        linarith
      calc (1 - ((j + 1 : ℕ) : ℝ) * (2 * r + 1) / m) * (n.choose m : ℝ)
          ≤ (1 - ((2 * (r : ℝ) + 1) / m)) *
              ((1 - ((j : ℝ) * (2 * r + 1) / m)) * (n.choose m : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg _)
        _ ≤ (1 - ((2 * (r : ℝ) + 1) / m)) * (n.choose (m + j) : ℝ) :=
            mul_le_mul_of_nonneg_left hprev h1m_nn
        _ ≤ (((n - (m + j) : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) * (n.choose (m + j) : ℝ) :=
            mul_le_mul_of_nonneg_right (choose_shift_step_ge hn (by omega)) (Nat.cast_nonneg _)
        _ = (n.choose (m + (j + 1)) : ℝ) := by
            rw [show m + (j + 1) = m + j + 1 by omega, div_mul_eq_mul_div, ← hstepR,
              mul_div_cancel_left₀ _ hmj_pos.ne']

/-- Every shifted binomial coefficient `C(n, ⌊n / 2⌋ + j)` (`j ≤ ⌊√n⌋ / 32`) is at least half the
middle binomial coefficient. -/
private theorem choose_shift_ge_half {n j : ℕ} (hn : 256 ≤ n) (hj : j ≤ Nat.sqrt n / 32) :
    (n.choose (n / 2) : ℝ) / 2 ≤ (n.choose (n / 2 + j) : ℝ) := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have h1 := choose_shift_ratio_ge hn j hj
  have h2r : 2 * r * (2 * r + 1) ≤ m := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hr2 : 32 * r ≤ Nat.sqrt n := Nat.mul_div_le _ 32
    have hm2 : n ≤ 2 * m + 1 := by omega
    have h1024 : 1024 * r ^ 2 ≤ n := by nlinarith
    nlinarith
  have hle_half : (j : ℝ) * (2 * r + 1) / m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
    have hnat : 2 * j * (2 * r + 1) ≤ m :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hj)).trans h2r
    cast_linarith [hnat]
  nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose m)]

/-- Counting strings `z : BitString n` with `|n - 2 * #{i | z i = false}| ≤ √n / 8` by summing
exact weight slices `n / 2 + j` for `0 ≤ j ≤ ⌊√n⌋ / 32`. -/
private theorem sum_choose_le_card_false_near_half {n : ℕ} (hn : 256 ≤ n) :
    ∑ j ∈ range (Nat.sqrt n / 32 + 1), n.choose (n / 2 + j) ≤
      #{z : BitString n |
        |((n : ℝ) - 2 * (#{i : Fin n | z i = false} : ℝ))| ≤ Real.sqrt n / 8} := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  let F (k : ℕ) : Finset (BitString n) := univ.filter fun z => #{i : Fin n | z i = false} = k
  have hF_card (k : ℕ) : #(F k) = n.choose k := by
    let e : BitString n ≃ Finset (Fin n) :=
      { toFun := fun z => univ.filter fun i => z i = false
        invFun := fun S i => decide (i ∉ S)
        left_inv := fun z => by
          funext i
          cases h : z i <;> simp [h]
        right_inv := fun S => by
          ext i
          simp }
    have hbij : #(F k) = #(powersetCard k (univ : Finset (Fin n))) := by
      refine card_bij (fun z _ => e z) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro z hz
        simp only [F, mem_filter, mem_univ, true_and] at hz
        exact mem_powersetCard.mpr ⟨subset_univ _, hz⟩
      · intro S hS
        refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
        simp only [F, mem_filter, mem_univ, true_and]
        simpa [e, e.apply_symm_apply S] using (mem_powersetCard.mp hS).2
    rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]
  have hsub : (range (r + 1)).biUnion (fun j => F (m + j)) ⊆
      univ.filter fun z : BitString n =>
        |((n : ℝ) - 2 * (#{i : Fin n | z i = false} : ℝ))| ≤ Real.sqrt n / 8 := by
    intro z hz
    rcases mem_biUnion.mp hz with ⟨j, hj, hzF⟩
    simp only [F, mem_filter, mem_univ, true_and] at hzF ⊢
    rw [hzF]
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsqrt_ge : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    have h16 : (16 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      cast_linarith [hn]
    have h32r : (32 * r : ℝ) ≤ Real.sqrt n := by
      have hdiv : 32 * r ≤ Nat.sqrt n := Nat.mul_div_le _ 32
      cast_linarith [hdiv, hsqrt_ge]
    have hm2_1 : 2 * m ≤ n := by omega
    have hm2_2 : n ≤ 2 * m + 1 := by omega
    rw [abs_le]
    constructor <;> cast_linarith [hm2_1, hm2_2, hj_le, h16, h32r]
  have hdisj : Set.PairwiseDisjoint (↑(range (r + 1))) (fun j => F (m + j)) :=
    fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h1 h2 => hne (by omega)
  calc ∑ j ∈ range (r + 1), n.choose (m + j)
      = ∑ j ∈ range (r + 1), #(F (m + j)) := sum_congr rfl fun _ _ => (hF_card _).symm
    _ = #((range (r + 1)).biUnion (fun j => F (m + j))) := (card_biUnion hdisj).symm
    _ ≤ _ := card_le_card hsub

/-- Translation invariance via `(x, y) ↦ (x, x == y)`: pairs `(x, y)` with `|⟨x, y⟩| ≤ √n / 8`
number `2 ^ n` times the single-string slices with `|n - 2 * #{i | z i = false}| ≤ √n / 8`. -/
private theorem card_pair_abs_signInner_le_eq (n : ℕ) :
    #{q : BitString n × BitString n | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8} =
      2 ^ n * #{z : BitString n |
        |((n : ℝ) - 2 * (#{i : Fin n | z i = false} : ℝ))| ≤ Real.sqrt n / 8} := by
  let S := univ.filter fun z : BitString n =>
    |((n : ℝ) - 2 * (#{i : Fin n | z i = false} : ℝ))| ≤ Real.sqrt n / 8
  have hbij : #{q : BitString n × BitString n | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8} =
      #((univ : Finset (BitString n)) ×ˢ S) := by
    refine card_bij (fun q _ => (q.1, fun i => q.1 i == q.2 i)) ?_ ?_ ?_
    · intro q hq
      simp only [mem_filter, mem_univ, true_and, mem_product, S] at hq ⊢
      have hhd : hammingDist q.1 q.2 = #{i : Fin n | (q.1 i == q.2 i) = false} := by
        unfold hammingDist
        refine congrArg Finset.card ?_
        ext i
        simp only [mem_filter, mem_univ, true_and]
        cases q.1 i <;> cases q.2 i <;> simp
      rw [signInner_eq_sub_two_mul_hammingDist, hhd] at hq
      simpa using hq
    · intro q₁ _ q₂ _ h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext h.1 ?_
      funext i
      have hi := congrFun h.2 i
      rw [h.1] at hi
      cases h2 : q₂.1 i <;> cases a : q₁.2 i <;> cases b : q₂.2 i <;> simp_all
    · intro p hp
      simp only [mem_product, mem_univ, true_and, mem_filter, S] at hp
      refine ⟨(p.1, fun i => if p.2 i then p.1 i else !p.1 i), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hhd : hammingDist p.1 (fun i => if p.2 i then p.1 i else !p.1 i) =
            #{i : Fin n | p.2 i = false} := by
          unfold hammingDist
          refine congrArg Finset.card ?_
          ext i
          simp only [mem_filter, mem_univ, true_and]
          cases p.1 i <;> cases p.2 i <;> simp
        rw [signInner_eq_sub_two_mul_hammingDist, hhd]
        simpa using hp
      · refine Prod.ext rfl ?_
        funext i
        dsimp only
        cases p.1 i <;> cases p.2 i <;> simp
  rw [hbij, card_product, card_univ, BitString.card]

/-- Elementary lower bound on the uniform near-orthogonal probability: for all `256 ≤ n`,
`Pr_{(x, y) ~ U}[|⟨x, y⟩| ≤ √n / 8] ≥ 1 / 256`. -/
private theorem uniform_signInner_small_ge {n : ℕ} (hn : 256 ≤ n) :
    (1 / 256 : ℝ) ≤
      ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
        {q | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8}).toReal := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have hmid_ge : (2 : ℝ) ^ n / (4 * Real.sqrt n) ≤ (n.choose m : ℝ) :=
    choose_half_ge_div_sqrt (by omega)
  have hz_card :
      (2 : ℝ) ^ n / 256 ≤
        (#{z : BitString n |
          |((n : ℝ) - 2 * (#{i : Fin n | z i = false} : ℝ))| ≤ Real.sqrt n / 8} : ℝ) := by
    have hsumR :
        ∑ j ∈ range (r + 1), (n.choose (m + j) : ℝ) ≤
          (#{z : BitString n |
            |((n : ℝ) - 2 * (#{i : Fin n | z i = false} : ℝ))| ≤ Real.sqrt n / 8} : ℝ) := by
      exact_mod_cast sum_choose_le_card_false_near_half hn
    have hr1 : Real.sqrt n / 32 ≤ (r : ℝ) + 1 := by
      have hsq_lt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity), sq]
        exact_mod_cast Nat.lt_succ_sqrt n
      have hdiv : Nat.sqrt n + 1 ≤ 32 * (r + 1) := by omega
      cast_linarith [hsq_lt, hdiv]
    have hlb : (2 : ℝ) ^ n / 256 ≤ ∑ j ∈ range (r + 1), (n.choose (m + j) : ℝ) := by
      calc (2 : ℝ) ^ n / 256
          = (Real.sqrt n / 32) * (((2 : ℝ) ^ n / (4 * Real.sqrt n)) / 2) := by
              have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
              field_simp
              ring
        _ ≤ ((r : ℝ) + 1) * ((n.choose m : ℝ) / 2) :=
              mul_le_mul hr1 (div_le_div_of_nonneg_right hmid_ge (by norm_num))
                (by positivity) (by positivity)
        _ = ∑ _j ∈ range (r + 1), ((n.choose m : ℝ) / 2) := by
              rw [sum_const, card_range, nsmul_eq_mul]
              push_cast
              rfl
        _ ≤ ∑ j ∈ range (r + 1), (n.choose (m + j) : ℝ) :=
              sum_le_sum fun j hj => choose_shift_ge_half hn (Nat.lt_succ_iff.mp (mem_range.mp hj))
    exact hlb.trans hsumR
  rw [PMF.toOuterMeasure_apply_toReal]
  have hcard_prod : (Fintype.card (BitString n × BitString n) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpt (q : BitString n × BitString n) :
      ((PMF.uniformOfFintype (BitString n × BitString n)) q).toReal =
        1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_prod, one_div]
  refine le_trans ?_ (le_of_eq (by
    have hconst :
        (#{q : BitString n × BitString n | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8} : ℝ) /
          ((2 : ℝ) ^ n * (2 : ℝ) ^ n) =
        ∑ q ∈ univ.filter (fun q : BitString n × BitString n =>
            |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8),
          (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) := by
      rw [sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv]
    refine hconst.trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [hpt q]
    by_cases h : |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 <;> simp [h]))
  rw [card_pair_abs_signInner_le_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [hz_card, pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- Relate uniform YES mass accepted by `p` and NO mass falsely accepted by `p` to the
distributional error `E` of `p` on `GapOrthRel`. -/
private theorem gapOrth_det_yes_no_bounds {n : ℕ}
    (p : Protocol (BitString n) (BitString n) Bool) :
    let ν := PMF.uniformOfFintype (BitString n × BitString n)
    let E := p.distributionalError ν (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4))
    (ν.toOuterMeasure {q | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8}).toReal ≤
      (∑ q : BitString n × BitString n,
        if p.run q.1 q.2 = true ∧ |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 then (ν q).toReal
        else 0) + E ∧
    (∑ q : BitString n × BitString n,
      if p.run q.1 q.2 = true ∧ Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)| then (ν q).toReal
      else 0) ≤ E := by
  classical
  intro ν E
  have hE_eq : E = ∑ q : BitString n × BitString n,
      if GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) q.1 q.2 (p.run q.1 q.2) then 0
      else (ν q).toReal := PMF.errorProb_eq_sum _ ν p
  refine ⟨?_, ?_⟩
  · rw [PMF.toOuterMeasure_apply_toReal, hE_eq, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    by_cases h1 : |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8
    · cases hp : p.run q.1 q.2
      · have hnot : ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) q.1 q.2 false :=
          fun h => Bool.noConfusion (h.1 h1)
        simp [h1, hnot]
      · simp only [Set.mem_ofPred_eq, h1, and_self, ↓reduceIte]
        split_ifs
        · linarith
        · linarith [ENNReal.toReal_nonneg (a := ν q)]
    · simp only [Set.mem_ofPred_eq, h1, and_false, ↓reduceIte, zero_add]
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
  · rw [hE_eq]
    refine sum_le_sum fun q _ => ?_
    by_cases hp : p.run q.1 q.2 = true
    · by_cases h2 : Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|
      · have hnot : ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) q.1 q.2 true :=
          fun h => Bool.noConfusion (h.2 h2)
        simp only [hp, h2, and_self, ↓reduceIte, hnot]
        exact le_rfl
      · simp only [hp, h2, and_false, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    · have hpf : p.run q.1 q.2 = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, false_and, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg

/-- Leaf-summed corruption inequality for a deterministic protocol on `GapOrthRel`. -/
private theorem gapOrth_det_error_comb {n : ℕ} (hn : 256 ≤ n)
    (p : Protocol (BitString n) (BitString n) Bool) :
    let ν := PMF.uniformOfFintype (BitString n × BitString n)
    let E := p.distributionalError ν (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4))
    (1 / 1000000 : ℝ) * ((1 / 256 : ℝ) - E) ≤
      E + (2 : ℝ) ^ p.depth * (2 * Real.exp (-(n : ℝ) / 500000)) := by
  classical
  intro ν E
  set ε : ℝ := 1 / 1000000
  set δ : ℝ := 2 * Real.exp (-(n : ℝ) / 500000)
  let w : BitString n → BitString n → ℝ := fun x y =>
    ε * (if |(signInner x y : ℝ)| ≤ Real.sqrt n / 8 then (ν (x, y)).toReal else 0) -
      (if Real.sqrt n / 4 < |(signInner x y : ℝ)| then (ν (x, y)).toReal else 0)
  have hsum := p.sum_filter_run_le_mul true w (K := δ) fun i _ => by
    have hcorr := gapOrth_rectangle_corrupted hn {x | x ∈ p.leafAlice i} {y | y ∈ p.leafBob i}
    simp only [w, sum_sub_distrib, ← mul_sum]
    linarith
  have hleaves : (#{i | p.leafOutput i = true} : ℝ) * δ ≤ (2 : ℝ) ^ p.depth * δ := by
    have h1 : #{i | p.leafOutput i = true} ≤ 2 ^ p.depth :=
      (card_le_univ _).trans (by simpa using p.leafCount_le_two_pow_depth)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  have hw_eq : ∑ q : BitString n × BitString n with p.run q.1 q.2 = true, w q.1 q.2 =
      ε * (∑ q : BitString n × BitString n,
        if p.run q.1 q.2 = true ∧ |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 then (ν q).toReal
        else 0) -
      (∑ q : BitString n × BitString n,
        if p.run q.1 q.2 = true ∧ Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)| then (ν q).toReal
        else 0) := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [w]
    by_cases hp : p.run q.1 q.2 = true <;>
      by_cases h1 : |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 <;>
      by_cases h2 : Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)| <;> simp [hp, h1, h2]
  obtain ⟨hyes_split, hno_le_E⟩ := gapOrth_det_yes_no_bounds p
  have h1 := mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mpr ((uniform_signInner_small_ge hn).trans hyes_split))
    (by norm_num [ε] : (0 : ℝ) ≤ ε)
  linarith [hsum, hleaves, hw_eq, hno_le_E]

/-- Deterministic corruption lower bound for `GapOrthRel n (√n / 8) (√n / 4)` under the uniform
distribution: if a depth-`d` deterministic protocol has distributional error `≤ 10⁻⁹`, then
`n ≤ 500000 * d + 11500000`. -/
private theorem le_of_det_gapOrth_error_le {n : ℕ} (p : Protocol (BitString n) (BitString n) Bool)
    (herr : p.distributionalError (PMF.uniformOfFintype (BitString n × BitString n))
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) ≤ 1 / 1000000000) :
    n ≤ 500000 * p.depth + 11500000 := by
  by_cases hn : n < 256
  · omega
  push Not at hn
  have hcomb := gapOrth_det_error_comb hn p
  have h2e9 : (2 : ℝ) / 1000000000 ≤ (2 : ℝ) ^ (p.depth + 1) * Real.exp (-(n : ℝ) / 500000) := by
    have hpow : (2 : ℝ) ^ p.depth * (2 * Real.exp (-(n : ℝ) / 500000)) =
        (2 : ℝ) ^ (p.depth + 1) * Real.exp (-(n : ℝ) / 500000) := by
      rw [pow_succ]
      ring
    linarith
  have he22 : Real.exp (-22) ≤ (2 : ℝ) / 1000000000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    calc ((2 : ℝ) / 1000000000)⁻¹ = 500000000 := by norm_num
      _ ≤ (5 / 2 : ℝ) ^ 22 := by norm_num
      _ ≤ (Real.exp 1) ^ 22 := pow_le_pow_left₀ (by norm_num) five_halves_le_exp_one 22
      _ = Real.exp 22 := by
          rw [← Real.exp_natCast_mul]
          norm_num
  have h2exp : (2 : ℝ) ^ (p.depth + 1) ≤ Real.exp ((p.depth + 1 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (p.depth + 1) ≤ (Real.exp 1) ^ (p.depth + 1) :=
          pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((p.depth + 1 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have hexp_le : Real.exp ((n : ℝ) / 500000 - 22) ≤ Real.exp ((p.depth + 1 : ℕ) : ℝ) := by
    have h2 := (he22.trans h2e9).trans (mul_le_mul_of_nonneg_right h2exp (Real.exp_pos _).le)
    have h3 : Real.exp ((n : ℝ) / 500000 - 22) = Real.exp ((n : ℝ) / 500000) * Real.exp (-22) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h3]
    calc Real.exp ((n : ℝ) / 500000) * Real.exp (-22)
        ≤ Real.exp ((n : ℝ) / 500000) *
            (Real.exp ((p.depth + 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) / 500000)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp ((p.depth + 1 : ℕ) : ℝ) := by
          rw [mul_left_comm, ← Real.exp_add,
            show (n : ℝ) / 500000 + -(n : ℝ) / 500000 = 0 by ring, Real.exp_zero, mul_one]
  have hlin := Real.exp_le_exp.mp hexp_le
  cast_linarith [hlin]

/-- Pointwise amplification of a partial relation on a single input `(x, y)` where the relation
reduces to matching a fixed Boolean value `target`. -/
private theorem amplify_partial_rel_const {X Y : Type*} {R : X → Y → Bool → Prop}
    {μ : PublicCoin X Y Bool} {ε : ℝ} (hε : ε ≤ 1 / 2) {x : X} {y : Y} (target : Bool)
    (hrel : ∀ b : Bool, R x y b ↔ target = b) (hpt : μ.errorProb R x y ≤ ε) (r : ℕ) :
    (μ.amplify r).errorProb R x y ≤ (4 * ε * (1 - ε)) ^ r := by
  have hsol_pt : μ.Solves ε (fun _ _ b => target = b) {x} {y} := by
    intro x' hx' y' hy'
    rw [Set.mem_singleton_iff] at hx' hy'
    subst x'
    subst y'
    simpa only [PublicCoin.errorProb, PMF.errorProb, hrel] using hpt
  have hamp := (PublicCoin.Solves.amplify (f := fun _ _ => target) hsol_pt hε r) x rfl y rfl
  simpa only [PublicCoin.errorProb, PMF.errorProb, hrel] using hamp

/-- Amplify any public-coin protocol solving a partial Boolean relation `(P x y → b = true) ∧
(Q x y → b = false)` with error `ε ≤ 1 / 2` to error `(4 ε (1 - ε)) ^ r` at `2 r` times depth. -/
private theorem amplify_partial_rel {X Y : Type*} {P Q : X → Y → Prop}
    {μ : PublicCoin X Y Bool} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hsol : μ.Solves ε (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) Set.univ Set.univ)
    (r : ℕ) :
    (μ.amplify r).Solves ((4 * ε * (1 - ε)) ^ r)
      (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) Set.univ Set.univ := by
  intro x _ y _
  have hnonneg : 0 ≤ (4 * ε * (1 - ε)) ^ r := by
    have hε0 : 0 ≤ ε := (PublicCoin.errorProb_nonneg (μ := μ)
      (R := fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) (x := x) (y := y)).trans
      (hsol x trivial y trivial)
    exact pow_nonneg (by nlinarith) r
  by_cases hP : P x y
  · by_cases hQ : Q x y
    · have h1 : μ.errorProb (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) x y = 1 := by
        unfold PublicCoin.errorProb PMF.errorProb
        have heq : {p : Protocol X Y Bool |
            ¬((P x y → p.run x y = true) ∧ (Q x y → p.run x y = false))} = Set.univ := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rintro ⟨ht, hf⟩
          exact Bool.noConfusion ((ht hP).symm.trans (hf hQ))
        rw [heq, PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one]
      linarith [hsol x trivial y trivial]
    · exact amplify_partial_rel_const hε true (fun b => by simp [hP, hQ, eq_comm])
        (hsol x trivial y trivial) r
  · by_cases hQ : Q x y
    · exact amplify_partial_rel_const hε false (fun b => by simp [hP, hQ, eq_comm])
        (hsol x trivial y trivial) r
    · have h0 : (μ.amplify r).errorProb
          (fun x y b => (P x y → b = true) ∧ (Q x y → b = false)) x y = 0 := by
        unfold PublicCoin.errorProb PMF.errorProb
        have heq : {p : Protocol X Y Bool |
            ¬((P x y → p.run x y = true) ∧ (Q x y → p.run x y = false))} = ∅ := by
          ext p
          simp [hP, hQ]
        rw [heq, measure_empty, ENNReal.toReal_zero]
      linarith

private theorem amplify_one_third_six_mul_le (m : ℕ) :
    (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * m) ≤ (1 / 2 : ℝ) ^ m := by
  rw [show 4 * (1 / 3 : ℝ) * (1 - 1 / 3) = 8 / 9 by norm_num, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

/-- **Unrestricted interactive `R_{1/3}(GAPORT_n) = Ω(n)` lower bound** [Sherstov2012]:
`(n : ℕ∞) ≤ 180000000 * R_{1/3}(GAPORT_n) + 11500000`. -/
theorem PublicCoin.le_mul_ecomplexity_gapOrth_add (n : ℕ) :
    (n : ℕ∞) ≤
      180000000 * PublicCoin.ecomplexity (1 / 3)
        (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) Set.univ Set.univ + 11500000 := by
  cases h : PublicCoin.ecomplexity (1 / 3)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) Set.univ Set.univ using ENat.recTopCoe with
  | top => simp
  | coe c =>
      obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp h.le
      have hamp_sol := amplify_partial_rel (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hsol 180
      have hamp_depth : (μ.amplify 180).depth ≤ ((2 * 180 * c : ℕ) : ℕ∞) :=
        PublicCoin.depth_amplify_le hdepth 180
      have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 180 ≤ 1 / 1000000000 :=
        (amplify_one_third_six_mul_le 30).trans (by norm_num)
      have hamp_sol' := hamp_sol.mono h89 subset_rfl subset_rfl
      obtain ⟨p, hp_supp, hp_err⟩ := hamp_sol'.exists_distributionalError_le
        (PMF.uniformOfFintype (BitString n × BitString n)) (fun _ _ => ⟨trivial, trivial⟩)
      have hp_depth : p.depth ≤ 360 * c := by
        have h1 : (p.depth : ℕ∞) ≤ ((2 * 180 * c : ℕ) : ℕ∞) :=
          (PublicCoin.depth_le_depth hp_supp).trans hamp_depth
        have h2 : p.depth ≤ 2 * 180 * c := Nat.cast_le.mp h1
        omega
      have hlb := le_of_det_gapOrth_error_le p hp_err
      have hfin : n ≤ 180000000 * c + 11500000 := by omega
      exact_mod_cast hfin

/-! ### Section 5: Unrestricted interactive `R_{1/3}(GHD_N) = Ω(N)` & parametric `Ω(N² / g²)` -/

/-- Alternating `±1` sum over `range t` always lies in `{0, 1}`. -/
private theorem sum_alt_sign_range (t : ℕ) :
    0 ≤ (∑ j ∈ range t, if j % 2 = 0 then (1 : ℤ) else -1) ∧
    (∑ j ∈ range t, if j % 2 = 0 then (1 : ℤ) else -1) ≤ 1 := by
  have heven : ∀ q : ℕ, ∑ j ∈ range (2 * q), (if j % 2 = 0 then (1 : ℤ) else -1) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
        have h1 : (2 * q) % 2 = 0 := by omega
        simp [h1]
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · rw [heven q]
    omega
  · rw [sum_range_succ, heven q]
    have h1 : (2 * q) % 2 = 0 := by omega
    simp [h1]

/-- Sum of a `k`-fold block-repeated function on `[0, k * m) ⊆ Fin N`. -/
private theorem sum_repeat_block_eq {m N k : ℕ} (hk : 0 < k) (hfit : k * m ≤ N)
    (f : Fin N → ℤ) (g : Fin m → ℤ)
    (hagree : ∀ (i : Fin N) (hi : i.val < k * m), f i = g ⟨i.val / k, Nat.div_lt_of_lt_mul hi⟩) :
    ∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i = (k : ℤ) * ∑ j : Fin m, g j := by
  let e : Fin m × Fin k → Fin N := fun p => ⟨k * p.1.val + p.2.val, by
    have h1 : k * p.1.val + p.2.val < k * (p.1.val + 1) := by
      rw [mul_add, mul_one]
      omega
    exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_left k p.1.isLt).trans hfit)⟩
  have hbij : ∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i =
      ∑ p : Fin m × Fin k, f (e p) := by
    refine (sum_bij (fun p _ => e p) ?_ ?_ ?_ fun _ _ => rfl).symm
    · intro p _
      simp only [mem_filter, mem_univ, true_and, e]
      have h1 : k * p.1.val + p.2.val < k * (p.1.val + 1) := by
        rw [mul_add, mul_one]
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k p.1.isLt)
    · intro p₁ _ p₂ _ h
      simp only [e, Fin.mk.injEq] at h
      have hdiv1 : (k * p₁.1.val + p₁.2.val) / k = p₁.1.val := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
      have hdiv2 : (k * p₂.1.val + p₂.2.val) / k = p₂.1.val := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
      have heq1 : p₁.1 = p₂.1 := Fin.ext (by rw [← hdiv1, h, hdiv2])
      exact Prod.ext heq1 (Fin.ext (by rw [heq1] at h; omega))
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨(⟨i.val / k, Nat.div_lt_of_lt_mul hi⟩, ⟨i.val % k, Nat.mod_lt _ hk⟩),
        mem_univ _, Fin.ext ?_⟩
      dsimp only [e]
      have := Nat.div_add_mod i.val k
      nlinarith
  rw [hbij, Fintype.sum_prod_type]
  have hpt (j : Fin m) (r : Fin k) : f (e (j, r)) = g j := by
    have hlt : (e (j, r)).val < k * m := by
      dsimp only [e]
      have h1 : k * j.val + r.val < k * (j.val + 1) := by
        rw [mul_add, mul_one]
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k j.isLt)
    rw [hagree (e (j, r)) hlt]
    congr 1
    exact Fin.ext (by dsimp only [e]; rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero])
  simp_rw [hpt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]

/-- Sum of an alternating `±1` tail on `[off, N) ⊆ Fin N` lies in `{0, 1}`. -/
private theorem sum_alt_tail_bounds {N off : ℕ} (hoff : off ≤ N) (f : Fin N → ℤ)
    (hagree : ∀ i : Fin N, off ≤ i.val → f i = if (i.val - off) % 2 = 0 then (1 : ℤ) else -1) :
    0 ≤ ∑ i ∈ univ.filter (fun i : Fin N => off ≤ i.val), f i ∧
    ∑ i ∈ univ.filter (fun i : Fin N => off ≤ i.val), f i ≤ 1 := by
  have hbij : ∑ i ∈ univ.filter (fun i : Fin N => off ≤ i.val), f i =
      ∑ j ∈ range (N - off), if j % 2 = 0 then (1 : ℤ) else -1 := by
    refine (sum_bij (fun j hj => (⟨off + j, by have := mem_range.mp hj; omega⟩ : Fin N))
      ?_ ?_ ?_ ?_).symm
    · intro j _
      simp only [mem_filter, mem_univ, true_and]
      omega
    · intro j₁ _ j₂ _ h
      simp only [Fin.mk.injEq] at h
      omega
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨i.val - off, mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
    · intro j _
      rw [hagree _ (by dsimp only; omega)]
      simp only [Nat.add_sub_cancel_left]
  rw [hbij]
  exact sum_alt_sign_range (N - off)

/-- Padding map for reducing `GapOrthRel` on `n` bits to `GapHammingRel` on `N` bits
(`2048 * n + s ≤ N`): repeats each bit `2048` times, appends `s` copies of `shiftBit`, and pads
the remaining coordinates with alternating `(true, true)` / `(true, false)` (or `(true, i % 2 = 0)`
for Bob). -/
private def padGapOrth {n N : ℕ} (s : ℕ) (shiftBit : Bool) (altTail : Bool)
    (x : BitString n) : BitString N := fun i =>
  if h1 : i.val < 2048 * n then
    x ⟨i.val / 2048, Nat.div_lt_of_lt_mul (by omega)⟩
  else if i.val < 2048 * n + s then
    shiftBit
  else if altTail then
    decide ((i.val - (2048 * n + s)) % 2 = 0)
  else
    true

/-- Exact `signInner` of padded strings: `2048 * signInner x y - s + tail` with `tail ∈ {0, 1}`. -/
private theorem signInner_padGapOrth {n N s : ℕ} (hfit : 2048 * n + s ≤ N) (x y : BitString n) :
    let d := signInner (padGapOrth (N := N) s true false x) (padGapOrth (N := N) s false true y)
    2048 * signInner x y - (s : ℤ) ≤ d ∧ d ≤ 2048 * signInner x y - (s : ℤ) + 1 := by
  let f : Fin N → ℤ := fun i =>
    (if padGapOrth (N := N) s true false x i then (1 : ℤ) else -1) *
    (if padGapOrth (N := N) s false true y i then (1 : ℤ) else -1)
  have hsplit : ∑ i : Fin N, f i =
      (∑ i ∈ univ.filter (fun i : Fin N => i.val < 2048 * n), f i) +
      (∑ i ∈ univ.filter (fun i : Fin N => 2048 * n ≤ i.val ∧ i.val < 2048 * n + s), f i) +
      (∑ i ∈ univ.filter (fun i : Fin N => 2048 * n + s ≤ i.val), f i) := by
    let S1 := univ.filter fun i : Fin N => i.val < 2048 * n
    let S2 := univ.filter fun i : Fin N => 2048 * n ≤ i.val ∧ i.val < 2048 * n + s
    let S3 := univ.filter fun i : Fin N => 2048 * n + s ≤ i.val
    have hd12 : Disjoint S1 S2 := disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd123 : Disjoint (S1 ∪ S2) S3 := disjoint_union_left.mpr
      ⟨disjoint_filter.mpr fun _ _ h1 h2 => by omega,
       disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    have hunion : S1 ∪ S2 ∪ S3 = univ := by
      ext i
      simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [← sum_union hd12, ← sum_union hd123, hunion]
  have hpart1 : ∑ i ∈ univ.filter (fun i : Fin N => i.val < 2048 * n), f i =
      2048 * signInner x y := by
    have h := sum_repeat_block_eq (k := 2048) (by omega) (by omega : 2048 * n ≤ N) f
      (fun j => (if x j then (1 : ℤ) else -1) * (if y j then 1 else -1))
      (fun i hi => by simp only [f, padGapOrth, hi, ↓reduceDIte])
    simpa only [signInner, Nat.cast_ofNat] using h
  have hpart2 :
      ∑ i ∈ univ.filter (fun i : Fin N => 2048 * n ≤ i.val ∧ i.val < 2048 * n + s), f i =
      -(s : ℤ) := by
    have hconst : ∀ i ∈ univ.filter (fun i : Fin N => 2048 * n ≤ i.val ∧ i.val < 2048 * n + s),
        f i = -1 := fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi
      have h1 : ¬i.val < 2048 * n := by omega
      simp only [f, padGapOrth, h1, hi.2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
      norm_num
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hbij : #(univ : Finset (Fin s)) =
        #(univ.filter fun i : Fin N => 2048 * n ≤ i.val ∧ i.val < 2048 * n + s) := by
      refine card_bij (fun (j : Fin s) _ => (⟨2048 * n + j.val, by omega⟩ : Fin N)) ?_ ?_ ?_
      · intro j _
        simp only [mem_filter, mem_univ, true_and]
        omega
      · intro j₁ _ j₂ _ h
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨⟨i.val - 2048 * n, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩
    rw [← hbij, card_univ, Fintype.card_fin]
    ring
  have hpart3 := sum_alt_tail_bounds hfit f fun i hi => by
    have h1 : ¬i.val < 2048 * n := by omega
    have h2 : ¬i.val < 2048 * n + s := by omega
    simp only [f, padGapOrth, h1, h2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    by_cases he : (i.val - (2048 * n + s)) % 2 = 0 <;> simp [he]
  change 2048 * signInner x y - (s : ℤ) ≤ ∑ i : Fin N, f i ∧
    ∑ i : Fin N, f i ≤ 2048 * signInner x y - (s : ℤ) + 1
  rw [hsplit, hpart1, hpart2]
  omega

/-- Translate `±2 √N` inner-product bounds into `GapHammingRel N √N` Hamming-distance bounds. -/
private theorem signInner_to_hammingDist {N : ℕ} (u v : BitString N) :
    (2 * Real.sqrt N ≤ (signInner u v : ℝ) →
      (hammingDist u v : ℝ) ≤ (N : ℝ) / 2 - Real.sqrt N) ∧
    ((signInner u v : ℝ) ≤ -(2 * Real.sqrt N) →
      (N : ℝ) / 2 + Real.sqrt N ≤ (hammingDist u v : ℝ)) :=
  let hid := signInner_eq_sub_two_mul_hammingDist u v
  ⟨fun h => by cast_linarith [hid, h], fun h => by cast_linarith [hid, h]⟩

/-- Error bound for the `GapOrthRel → GapHammingRel` two-call reduction on YES inputs
(`|⟨x, y⟩| ≤ √n / 8`). -/
private theorem gapOrth_to_gapHamming_small_err {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_lo : 384 * (Real.sqrt n - 1) ≤ s)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {x y : BitString n} (hsmall : |(signInner x y : ℝ)| ≤ Real.sqrt n / 8) :
    let pA : BitString n → BitString N := padGapOrth s true false
    let pB : BitString n → BitString N := padGapOrth s false true
    let comb : Protocol (BitString N) (BitString N) Bool →
        Protocol (BitString n) (BitString n) Bool := fun p =>
      (p.comap pA pB).bind fun b₁ =>
        (p.comap (fun u => pA (fun i => !u i)) pB).map fun b₂ => !(b₁ || b₂)
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  intro pA pB comb
  unfold PublicCoin.errorProb PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  have h1_bad : (N : ℝ) / 2 + Real.sqrt N ≤ (hammingDist (pA x) (pB y) : ℝ) :=
    (signInner_to_hammingDist _ _).2 (by
      cast_linarith [(signInner_padGapOrth hfit x y).2, (abs_le.mp hsmall).2])
  have h2_bad : (N : ℝ) / 2 + Real.sqrt N ≤ (hammingDist (pA (fun i => !x i)) (pB y) : ℝ) :=
    (signInner_to_hammingDist _ _).2 (by
      cast_linarith [(signInner_padGapOrth hfit (fun i => !x i) y).2,
        signInner_not_left x y, (abs_le.mp hsmall).1])
  have hsub : comb ⁻¹'
      {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N (Real.sqrt N) (pA x) (pB y) (p.run (pA x) (pB y))} ∪
      {p | ¬GapHammingRel N (Real.sqrt N) (pA (fun i => !x i)) (pB y)
        (p.run (pA (fun i => !x i)) (pB y))} := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hboth
    push Not at hboth
    have hrun : (comb p).run x y = true := by simp [comb, hboth.1.2 h1_bad, hboth.2.2 h2_bad]
    exact hp (hrun ▸ ⟨fun _ => rfl, fun hgt => by linarith [Real.sqrt_nonneg n]⟩)
  have hmu_le :
      μ1.toOuterMeasure
        (comb ⁻¹' {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)}) ≤
      μ1.toOuterMeasure
        {p | ¬GapHammingRel N (Real.sqrt N) (pA x) (pB y) (p.run (pA x) (pB y))} +
      μ1.toOuterMeasure
        {p | ¬GapHammingRel N (Real.sqrt N) (pA (fun i => !x i)) (pB y)
          (p.run (pA (fun i => !x i)) (pB y))} :=
    calc μ1.toOuterMeasure
          (comb ⁻¹' {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)})
        ≤ μ1.toOuterMeasure
            ({p | ¬GapHammingRel N (Real.sqrt N) (pA x) (pB y) (p.run (pA x) (pB y))} ∪
             {p | ¬GapHammingRel N (Real.sqrt N) (pA (fun i => !x i)) (pB y)
               (p.run (pA (fun i => !x i)) (pB y))}) := μ1.toOuterMeasure.mono hsub
      _ ≤ _ := measure_union_le _ _
  have hunion := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩) hmu_le
  rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at hunion
  have he1 := hμ1 (pA x) trivial (pB y) trivial
  have he2 := hμ1 (pA (fun i => !x i)) trivial (pB y) trivial
  unfold PublicCoin.errorProb PMF.errorProb at he1 he2
  exact hunion.trans ((add_le_add he1 he2).trans (by norm_num))

/-- Shared one-branch step for `gapOrth_to_gapHamming_big_err` whenever a padded call `u` has
`√n / 4 < ⟨u, y⟩` and accepting `p.run (pA u) (pB y) = true` forces `comb p` to output `false`. -/
private theorem gapOrth_to_gapHamming_big_branch {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_hi : (s : ℝ) ≤ 384 * Real.sqrt n)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {comb : Protocol (BitString N) (BitString N) Bool → Protocol (BitString n) (BitString n) Bool}
    {x y u : BitString n} (hu : Real.sqrt n / 4 < (signInner u y : ℝ))
    (hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|)
    (hfire : ∀ p, p.run (padGapOrth s true false u) (padGapOrth s false true y) = true →
      (comb p).run x y = false) :
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  let pA : BitString n → BitString N := padGapOrth s true false
  let pB : BitString n → BitString N := padGapOrth s false true
  unfold PublicCoin.errorProb PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  have hgood : (hammingDist (pA u) (pB y) : ℝ) ≤ (N : ℝ) / 2 - Real.sqrt N :=
    (signInner_to_hammingDist _ _).1 (by cast_linarith [(signInner_padGapOrth hfit u y).1, hu])
  have hsub : comb ⁻¹'
      {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N (Real.sqrt N) (pA u) (pB y) (p.run (pA u) (pB y))} := by
    intro p hp hok
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    exact hp (hfire p (hok.1 hgood) ▸ ⟨fun hle => by linarith [Real.sqrt_nonneg n], fun _ => rfl⟩)
  have he := hμ1 (pA u) trivial (pB y) trivial
  unfold PublicCoin.errorProb PMF.errorProb at he
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (μ1.toOuterMeasure.mono hsub)).trans (he.trans (by norm_num))

/-- Error bound for the `GapOrthRel → GapHammingRel` two-call reduction on NO inputs
(`√n / 4 < |⟨x, y⟩|`). -/
private theorem gapOrth_to_gapHamming_big_err {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_hi : (s : ℝ) ≤ 384 * Real.sqrt n)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {x y : BitString n} (hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|) :
    let pA : BitString n → BitString N := padGapOrth s true false
    let pB : BitString n → BitString N := padGapOrth s false true
    let comb : Protocol (BitString N) (BitString N) Bool →
        Protocol (BitString n) (BitString n) Bool := fun p =>
      (p.comap pA pB).bind fun b₁ =>
        (p.comap (fun u => pA (fun i => !u i)) pB).map fun b₂ => !(b₁ || b₂)
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  intro pA pB comb
  rcases le_or_gt 0 (signInner x y : ℝ) with hpos | hneg_s
  · exact gapOrth_to_gapHamming_big_branch hfit hmargin hs_hi hμ1 (u := x)
      (by rwa [abs_of_nonneg hpos] at hbig) hbig (fun p h => by simp [comb, pA, pB, h])
  · exact gapOrth_to_gapHamming_big_branch hfit hmargin hs_hi hμ1 (u := fun i => !x i)
      (by
        rw [abs_of_neg hneg_s] at hbig
        cast_linarith [signInner_not_left x y, hbig])
      hbig (fun p h => by simp [comb, pA, pB, h])

/-- Parameter bounds for the `GapOrthRel_{N/2500} → GapHammingRel_N` padding (`N ≥ 562500`). -/
private theorem gapOrth_pad_params {N : ℕ} (hN : 562500 ≤ N) :
    let n := N / 2500
    let s := 384 * Nat.sqrt n
    2048 * n + s ≤ N ∧ 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385 ∧
      384 * (Real.sqrt n - 1) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 384 * Real.sqrt n := by
  intro n s
  have hn225 : 225 ≤ n := by omega
  have hfit : 2048 * n + s ≤ N := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h15 : 15 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      omega
    have hsq_le : 15 * Nat.sqrt n ≤ n := by nlinarith
    omega
  have hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385 := by
    have hsqN : Real.sqrt N ≤ 51 * Real.sqrt n := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      cast_linarith [show N ≤ 2601 * n by omega]
    have hsqn : (15 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
      cast_linarith [hn225]
    linarith
  have hs_lo : 384 * (Real.sqrt n - 1) ≤ (s : ℝ) := by
    have hlt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity), sq]
      exact_mod_cast Nat.lt_succ_sqrt n
    dsimp only [s]
    cast_linarith [hlt]
  have hs_hi : (s : ℝ) ≤ 384 * Real.sqrt n := by
    have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    dsimp only [s]
    cast_linarith [h1]
  exact ⟨hfit, hmargin, hs_lo, hs_hi⟩

/-- **Unrestricted interactive Gap-Hamming Distance lower bound (`R_{1/3}(GHD_N) = Ω(N)`)**
[ChakrabartiRegev2012][Vidick2012][Sherstov2012]: for every `N : ℕ`,
`(N : ℕ∞) ≤ 32400000000000 * R_{1/3}(GHD_{N, √N}) + 28750002500`. -/
theorem PublicCoin.le_mul_ecomplexity_gapHamming_add (N : ℕ) :
    (N : ℕ∞) ≤
      32400000000000 * PublicCoin.ecomplexity (1 / 3)
        (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ + 28750002500 := by
  by_cases hN : N < 562500
  · exact le_trans (by exact_mod_cast (by omega : N ≤ 28750002500)) le_add_self
  push Not at hN
  cases h : PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ using ENat.recTopCoe with
  | top => simp
  | coe c =>
      obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp h.le
      set n := N / 2500
      set s := 384 * Nat.sqrt n
      obtain ⟨hfit, hmargin, hs_lo, hs_hi⟩ := gapOrth_pad_params hN
      have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 18 ≤ 1 / 8 :=
        (amplify_one_third_six_mul_le 3).trans (by norm_num)
      have hμ1_sol := (amplify_partial_rel (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hsol 18).mono
        h89 subset_rfl subset_rfl
      have hμ1_depth : (μ.amplify 18).depth ≤ ((36 * c : ℕ) : ℕ∞) := by
        refine (PublicCoin.depth_amplify_le hdepth 18).trans_eq ?_
        norm_cast
      let pA : BitString n → BitString N := padGapOrth s true false
      let pB : BitString n → BitString N := padGapOrth s false true
      let comb : Protocol (BitString N) (BitString N) Bool →
          Protocol (BitString n) (BitString n) Bool := fun p =>
        (p.comap pA pB).bind fun b₁ =>
          (p.comap (fun x => pA (fun i => !x i)) pB).map fun b₂ => !(b₁ || b₂)
      let μ_orth : PublicCoin (BitString n) (BitString n) Bool := (μ.amplify 18).map comb
      have hdepth_orth : PublicCoin.depth μ_orth ≤ ((72 * c : ℕ) : ℕ∞) := by
        refine PMF.maxCost_map_le_of_le Protocol.depth comb (μ.amplify 18) fun p hp => ?_
        have hpd : p.depth ≤ 36 * c :=
          Nat.cast_le.mp ((PublicCoin.depth_le_depth hp).trans hμ1_depth)
        have hcb : (comb p).depth ≤ p.depth + p.depth := by
          simpa [comb] using Protocol.depth_bind_le (p := p.comap pA pB)
            (q := fun b₁ => (p.comap (fun x => pA (fun i => !x i)) pB).map fun b₂ => !(b₁ || b₂))
            (d := p.depth) (fun _ => by simp)
        exact_mod_cast (by omega : (comb p).depth ≤ 72 * c)
      have hsol_orth :
          PublicCoin.Solves μ_orth (1 / 3) (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4))
            Set.univ Set.univ := by
        intro x _ y _
        by_cases hsmall : |(signInner x y : ℝ)| ≤ Real.sqrt n / 8
        · exact gapOrth_to_gapHamming_small_err hfit hmargin hs_lo hμ1_sol hsmall
        · by_cases hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|
          · exact gapOrth_to_gapHamming_big_err hfit hmargin hs_hi hμ1_sol hbig
          · unfold PublicCoin.errorProb PMF.errorProb
            rw [PMF.toOuterMeasure_map_apply]
            have hempty : comb ⁻¹'
                {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} = ∅ := by
              ext p
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_not]
              exact ⟨fun hle => absurd hle hsmall, fun hgt => absurd hgt hbig⟩
            rw [hempty, measure_empty, ENNReal.toReal_zero]
            norm_num
      have horth_le := (PublicCoin.ecomplexity_le_depth hsol_orth).trans hdepth_orth
      have hn_le : (n : ℕ∞) ≤ ((180000000 * (72 * c) + 11500000 : ℕ) : ℕ∞) := by
        refine (PublicCoin.le_mul_ecomplexity_gapOrth_add n).trans ?_
        exact_mod_cast add_le_add_left (mul_le_mul_right horth_le (180000000 : ℕ∞)) (11500000 : ℕ∞)
      have hn_nat : n ≤ 180000000 * (72 * c) + 11500000 := Nat.cast_le.mp hn_le
      exact_mod_cast (by omega : N ≤ 32400000000000 * c + 28750002500)

/-- Block-repetition map embedding `m`-bit strings into `N`-bit strings (`k * m ≤ N`) by repeating
each coordinate `k` times and padding the tail with alternating `(true, true)` / `(true, false)`. -/
private def blockRepeat {m N : ℕ} (k : ℕ) (altTail : Bool) (x : BitString m) : BitString N :=
  fun i =>
    if h1 : i.val < k * m then
      x ⟨i.val / k, Nat.div_lt_of_lt_mul (by omega)⟩
    else if altTail then
      decide ((i.val - k * m) % 2 = 0)
    else
      true

private theorem signInner_blockRepeat {m N k : ℕ} (hk : 0 < k) (hfit : k * m ≤ N)
    (x y : BitString m) :
    let d := signInner (blockRepeat (N := N) k false x) (blockRepeat (N := N) k true y)
    (k : ℤ) * signInner x y ≤ d ∧ d ≤ (k : ℤ) * signInner x y + 1 := by
  let f : Fin N → ℤ := fun i =>
    (if blockRepeat (N := N) k false x i then (1 : ℤ) else -1) *
    (if blockRepeat (N := N) k true y i then (1 : ℤ) else -1)
  have hsplit : ∑ i : Fin N, f i =
      (∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i) +
      (∑ i ∈ univ.filter (fun i : Fin N => k * m ≤ i.val), f i) := by
    have hd : Disjoint (univ.filter fun i : Fin N => i.val < k * m)
        (univ.filter fun i : Fin N => k * m ≤ i.val) :=
      disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hu : (univ.filter fun i : Fin N => i.val < k * m) ∪
        (univ.filter fun i : Fin N => k * m ≤ i.val) = univ := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [← sum_union hd, hu]
  have hpart1 : ∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i =
      (k : ℤ) * signInner x y := by
    have h := sum_repeat_block_eq hk hfit f
      (fun j => (if x j then (1 : ℤ) else -1) * (if y j then 1 else -1))
      (fun i hi => by simp only [f, blockRepeat, hi, ↓reduceDIte])
    simpa only [signInner] using h
  have hpart2 := sum_alt_tail_bounds hfit f fun i hi => by
    have h1 : ¬i.val < k * m := by omega
    simp only [f, blockRepeat, h1, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    by_cases he : (i.val - k * m) % 2 = 0 <;> simp [he]
  change (k : ℤ) * signInner x y ≤ ∑ i : Fin N, f i ∧ ∑ i : Fin N, f i ≤ (k : ℤ) * signInner x y + 1
  rw [hsplit, hpart1]
  omega

/-- Pulling back a `GapHammingRel N g` solver along `blockRepeat k` solves `GapHammingRel m √m`
whenever `2 * g + 1 ≤ 2 * k * √m`. -/
private theorem gapHamming_blockRepeat_solves {N m k : ℕ} {g : ℝ}
    (hk : 0 < k) (hfit : k * m ≤ N) (h2km : 2 * g + 1 ≤ 2 * (k : ℝ) * Real.sqrt m)
    {μ : PublicCoin (BitString N) (BitString N) Bool}
    (hsol : PublicCoin.Solves μ (1 / 3) (GapHammingRel N g) Set.univ Set.univ) :
    PublicCoin.Solves (μ.map (Protocol.comap (blockRepeat k false) (blockRepeat k true)))
      (1 / 3) (GapHammingRel m (Real.sqrt m)) Set.univ Set.univ := by
  intro x _ y _
  unfold PublicCoin.errorProb PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  let x' := blockRepeat (N := N) k false x
  let y' := blockRepeat (N := N) k true y
  have hsub : (Protocol.comap (blockRepeat (N := N) k false) (blockRepeat (N := N) k true)) ⁻¹'
      {p | ¬GapHammingRel m (Real.sqrt m) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N g x' y' (p.run x' y')} := by
    intro p hp hok
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_comap] at hp
    apply hp
    have hid_m := signInner_eq_sub_two_mul_hammingDist x y
    have hid_N := signInner_eq_sub_two_mul_hammingDist x' y'
    have hrep := signInner_blockRepeat hk hfit x y
    refine ⟨fun hsmall => hok.1 ?_, fun hbig => hok.2 ?_⟩
    · have h1 : 2 * Real.sqrt m ≤ (signInner x y : ℝ) := by cast_linarith [hid_m, hsmall]
      have h2 : 2 * (k : ℝ) * Real.sqrt m ≤ (signInner x' y' : ℝ) := by
        cast_nlinarith [h1, hrep.1]
      cast_linarith [hid_N, h2, h2km]
    · have h1 : (signInner x y : ℝ) ≤ -(2 * Real.sqrt m) := by cast_linarith [hid_m, hbig]
      have h2 : (signInner x' y' : ℝ) ≤ -(2 * (k : ℝ) * Real.sqrt m) + 1 := by
        cast_nlinarith [h1, hrep.2]
      cast_linarith [hid_N, h2, h2km]
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (OuterMeasure.mono _ hsub)).trans (hsol x' trivial y' trivial)

/-- Block-repetition parameter bounds for `4 ≤ N` and `√N ≤ g` with `k = ⌈4 g² / N⌉₊`. -/
private theorem blockRepeat_params {N : ℕ} {g : ℝ} (hN4 : 4 ≤ N) (hg_sq : Real.sqrt N ≤ g) :
    let k := ⌈4 * g ^ 2 / N⌉₊
    0 < k ∧ (k : ℝ) ≤ 5 * g ^ 2 / N ∧
      (0 < N / k → 2 * g + 1 ≤ 2 * (k : ℝ) * Real.sqrt (N / k : ℕ)) := by
  intro k
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg2 : (2 : ℝ) ≤ g := le_trans (by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
    cast_linarith [hN4]) hg_sq
  have hk_ge : 4 * g ^ 2 / N ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < 4 * g ^ 2 / N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hg2_ge_N : (N : ℝ) ≤ g ^ 2 := by
    rw [← Real.sq_sqrt hNR.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_sq 2
  have hk_le_5 : (k : ℝ) ≤ 5 * g ^ 2 / N := by
    have h1 : (1 : ℝ) ≤ g ^ 2 / N := (one_le_div hNR).mpr hg2_ge_N
    calc (k : ℝ) ≤ 4 * g ^ 2 / N + 1 := hk_lt.le
      _ ≤ 4 * g ^ 2 / N + g ^ 2 / N := by linarith
      _ = 5 * g ^ 2 / N := by ring
  refine ⟨hk_pos, hk_le_5, fun hm_pos => ?_⟩
  set m := N / k
  have hkm_ge : (N : ℝ) / 2 ≤ (k : ℝ) * m := by
    have h1 : N < k * (m + 1) := Nat.lt_mul_div_succ N hk_pos
    have h2 : k * (m + 1) ≤ 2 * (k * m) := by nlinarith
    cast_linarith [show N ≤ 2 * (k * m) by omega]
  have hsq : (8 : ℝ) * g ^ 2 ≤ (2 * (k : ℝ) * Real.sqrt m) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc 8 * g ^ 2 = 2 * (4 * g ^ 2 / N) * N := by field_simp; ring
      _ ≤ 2 * (k : ℝ) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ge (by norm_num)) hNR.le
      _ = 4 * (k : ℝ) * ((N : ℝ) / 2) := by ring
      _ ≤ 4 * (k : ℝ) * ((k : ℝ) * m) := mul_le_mul_of_nonneg_left hkm_ge (by positivity)
      _ = 2 ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) := by ring
  exact le_of_sq_le_sq ((by nlinarith : (2 * g + 1) ^ 2 ≤ 8 * g ^ 2).trans hsq) (by positivity)

/-- **Tight parametric Gap-Hamming Distance lower bound (`R_{1/3}(GHD_{N, g}) = Ω(N² / g²)`)**
[ChakrabartiRegev2012][Vidick2012][Sherstov2012]: for every `N, c : ℕ` and `√N ≤ g`, any `c`-bit
`1 / 3`-error interactive protocol for `GapHammingRel N g` satisfies
`N² / (5 g²) ≤ 32400000000000 * c + 28750002501`. -/
theorem PublicCoin.gapHamming_parametric_lower_bound {N c : ℕ} {g : ℝ}
    (hg_sq : Real.sqrt N ≤ g)
    (hc : PublicCoin.ecomplexity (1 / 3) (GapHammingRel N g) Set.univ Set.univ ≤ c) :
    (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ 32400000000000 * (c : ℝ) + 28750002501 := by
  by_cases hN4 : N < 4
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity
    · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hg2_ge : (N : ℝ) ≤ g ^ 2 := by
        rw [← Real.sq_sqrt hNR.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_sq 2
      have hg2_pos : 0 < g ^ 2 := lt_of_lt_of_le hNR hg2_ge
      have hle : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ (N : ℝ) / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      cast_linarith [hN4, hle]
  push Not at hN4
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg_pos : 0 < g := lt_of_lt_of_le (Real.sqrt_pos.mpr hNR) hg_sq
  set k : ℕ := ⌈4 * g ^ 2 / N⌉₊
  obtain ⟨hk_pos, hk_le_5, hmargin_fn⟩ := blockRepeat_params hN4 hg_sq
  set m : ℕ := N / k
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hNk : N < k := by
      by_contra hge
      push Not at hge
      have := Nat.div_pos hge hk_pos
      omega
    have h1 : (N : ℝ) < 5 * g ^ 2 / N := (Nat.cast_lt.mpr hNk).trans_le hk_le_5
    rw [lt_div_iff₀ hNR] at h1
    have hlt1 : (N : ℝ) ^ 2 / (5 * g ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith [Nat.cast_nonneg (α := ℝ) c]
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  let μm : PublicCoin (BitString m) (BitString m) Bool :=
    μ.map (Protocol.comap (blockRepeat k false) (blockRepeat k true))
  have hsol_m : PublicCoin.Solves μm (1 / 3) (GapHammingRel m (Real.sqrt m)) Set.univ Set.univ :=
    gapHamming_blockRepeat_solves hk_pos (Nat.mul_div_le N k) (hmargin_fn hm_pos) hsol
  have hdepth_m : PublicCoin.depth μm ≤ (c : ℕ∞) :=
    PMF.maxCost_map_le_of_le Protocol.depth _ μ fun p hp => by
      simpa using (PublicCoin.depth_le_depth hp).trans hdepth
  have hm_le : (m : ℕ∞) ≤ ((32400000000000 * c + 28750002500 : ℕ) : ℕ∞) := by
    have hcomp := (PublicCoin.ecomplexity_le_depth hsol_m).trans hdepth_m
    refine (PublicCoin.le_mul_ecomplexity_gapHamming_add m).trans ?_
    exact_mod_cast add_le_add_left (mul_le_mul_right hcomp (32400000000000 : ℕ∞)) (28750002500 : ℕ∞)
  have hm_nat : m ≤ 32400000000000 * c + 28750002500 := Nat.cast_le.mp hm_le
  have hdiv_ge : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ (m : ℝ) + 1 := by
    have h2 : (N : ℝ) / (k : ℝ) ≤ (m : ℝ) + 1 :=
      (div_le_iff₀ (by positivity)).mpr (by cast_linarith [Nat.lt_mul_div_succ N hk_pos])
    have h3 : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ (N : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hk_le_5 hNR.le
      rw [show (N : ℝ) * (5 * g ^ 2 / N) = 5 * g ^ 2 by field_simp] at hmul
      nlinarith
    exact h3.trans h2
  cast_linarith [hm_nat, hdiv_ge]

/-- **Normalized gap-`t √N` Gap-Hamming Distance lower bound**
(`R_{1/3}(GHD_{N, t √N}) = Ω(N / t²)`, [ChakrabartiRegev2012][Vidick2012][Sherstov2012]):
for any `1 ≤ t`, any `c`-bit `1 / 3`-error interactive protocol for `GapHammingRel N (t * √N)`
satisfies `N / (5 t²) ≤ 32400000000000 * c + 28750002501`. -/
theorem PublicCoin.gapHamming_normalized_gap_lower_bound {N c : ℕ} {t : ℝ}
    (ht : 1 ≤ t)
    (hc : PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel N (t * Real.sqrt N)) Set.univ Set.univ ≤ c) :
    (N : ℝ) / (5 * t ^ 2) ≤ 32400000000000 * (c : ℝ) + 28750002501 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [Nat.cast_zero, zero_div]
    positivity
  have hsq : Real.sqrt N ≤ t * Real.sqrt N := le_mul_of_one_le_left (Real.sqrt_nonneg N) ht
  have h := PublicCoin.gapHamming_parametric_lower_bound hsq hc
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have heq : (N : ℝ) ^ 2 / (5 * (t * Real.sqrt N) ^ 2) = (N : ℝ) / (5 * t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hNR.le]
    field_simp
  rwa [heq] at h

/-! ### Section 6: Canonical bridges & multi-pass streaming `Ω(ε⁻² / p)` lower bounds -/

/-- **Canonical bridge to `Cslib.Streaming.SolvesOneWayGapHamming`**: for `0 < g` and `0 ≤ δ`, any
`b`-bit one-way public-coin Gap-Hamming Distance solver yields an interactive `PublicCoin` protocol
of depth at most `b + 1` solving `GapHammingRel N g` with the same error `δ`. -/
theorem PublicCoin.ecomplexity_gapHamming_le_of_solvesOneWayGapHamming {N b : ℕ} {g δ : ℝ}
    (hg : 0 < g) (hδ : 0 ≤ δ)
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (hμ : Streaming.SolvesOneWayGapHamming μ g δ) :
    PublicCoin.ecomplexity δ (GapHammingRel N g) Set.univ Set.univ ≤ ((b + 1 : ℕ) : ℕ∞) := by
  let toProto : ((BitString N → BitString b) × (BitString b → BitString N → Bool)) →
      Protocol (BitString N) (BitString N) Bool := fun p =>
    Protocol.aliceSend b p.1 fun m =>
      Protocol.bob (fun y => p.2 m y) (.output false) (.output true)
  have hrun (p : (BitString N → BitString b) × (BitString b → BitString N → Bool))
      (u v : BitString N) : (toProto p).run u v = p.2 (p.1 u) v := by
    simp only [toProto, Protocol.run_aliceSend, Protocol.run_bob]
    cases p.2 (p.1 u) v <;> rfl
  have hdepth (p : (BitString N → BitString b) × (BitString b → BitString N → Bool)) :
      (toProto p).depth ≤ b + 1 := Protocol.depth_aliceSend_le fun _ => by simp
  have hsol : PublicCoin.Solves (μ.map toProto) δ (GapHammingRel N g) Set.univ Set.univ := by
    intro u _ v _
    unfold PublicCoin.errorProb PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    by_cases h1 : (hammingDist u v : ℝ) ≤ (N : ℝ) / 2 - g
    · refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (OuterMeasure.mono _ fun p hp => ?_)).trans (hμ.1 u v h1)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun] at hp ⊢
      intro ht
      exact hp ⟨fun _ => ht, fun h2 => by linarith⟩
    · by_cases h2 : (N : ℝ) / 2 + g ≤ (hammingDist u v : ℝ)
      · refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (OuterMeasure.mono _ fun p hp => ?_)).trans (hμ.2 u v h2)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun] at hp ⊢
        intro hf
        exact hp ⟨fun hle => absurd hle h1, fun _ => hf⟩
      · have hempty : toProto ⁻¹' {p | ¬GapHammingRel N g u v (p.run u v)} = ∅ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_not]
          exact ⟨fun hle => absurd hle h1, fun hge => absurd hge h2⟩
        rw [hempty, measure_empty, ENNReal.toReal_zero]
        exact hδ
  exact (PublicCoin.ecomplexity_le_depth hsol).trans
    (PMF.maxCost_map_le_of_le Protocol.depth toProto μ fun p _ => Nat.cast_le.mpr (hdepth p))

/-- **Multi-pass streaming `GHD_N → F_k` reduction** [Woodruff2004]: for any `p ≥ 1`, `k ≠ 1`,
`0 ≤ ε < 1`, and `3 * ε * N < 2 * (1 - ε) * g`, any `p`-pass randomized streaming algorithm
`μ : Streaming.MultiPass.Randomized σ (Fin N × Bool) ℝ` that `(1 ± ε)`-approximates `F_k` with
error at most `δ` on streams of length at most `2 * N` and uses at most `b` bits of memory yields a
public-coin protocol for `GapHammingRel N g` of cost at most `(2 * p - 1) * b + 1`. -/
theorem PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment {σ : Type*} {N p b k : ℕ}
    {ε g δ : ℝ} (hp : 0 < p) (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hgap : 3 * ε * N < 2 * (1 - ε) * g)
    (μ : Streaming.MultiPass.Randomized σ (Fin N × Bool) ℝ)
    (hμ : μ.Solves p δ
      (fun s ans => |ans - Streaming.freqMoment k s| ≤ ε * Streaming.freqMoment k s)
      (2 * N))
    (hspace : μ.SpaceLE p (2 * N) b) :
    PublicCoin.ecomplexity δ (GapHammingRel N g) Set.univ Set.univ ≤
      (((2 * p - 1) * b + 1 : ℕ) : ℕ∞) := by
  classical
  let accept : ℝ → Bool := fun ans =>
    if k = 0 then decide (ans ≤ (3 / 2 : ℝ) * N) else decide (((2 ^ k + 2 : ℝ) / 2) * N ≤ ans)
  let toProto : Streaming.MultiPass σ (Fin N × Bool) ℝ →
      Protocol (BitString N) (BitString N) Bool := fun A =>
    if hA : A.SpaceLE p (2 * N) b then
      A.toProtocol p (2 * N) b hA.choose Streaming.graphStream Streaming.graphStream accept
    else Protocol.output false
  have hsol : PublicCoin.Solves (μ.map toProto) δ (GapHammingRel N g) Set.univ Set.univ := by
    intro u _ v _
    have hlen : (Streaming.graphStream u ++ Streaming.graphStream v).length ≤ 2 * N := by
      simp only [List.length_append, Streaming.length_graphStream]
      omega
    unfold PublicCoin.errorProb PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_).trans
      (hμ (Streaming.graphStream u ++ Streaming.graphStream v) hlen)
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : A ∈ μ.support
    · by_cases hmem : A ∈ toProto ⁻¹' {q | ¬GapHammingRel N g u v (q.run u v)}
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem]
        intro hgood
        have hsp := hspace A hA
        have hrun : (toProto A).run u v =
            accept (A.run p (Streaming.graphStream u ++ Streaming.graphStream v)) := by
          simp only [toProto, dite_eq_left hsp]
          exact A.run_toProtocol hp hsp.choose_spec Streaming.graphStream Streaming.graphStream
            accept hlen
        have hsep : GapHammingRel N g u v
            (accept (A.run p (Streaming.graphStream u ++ Streaming.graphStream v))) := by
          have h := Streaming.freqMoment_graphStream_sep hk hε0 hε1 hgap u v _ hgood
          by_cases hk0 : k = 0 <;> simpa only [accept, GapHammingRel, hk0, ↓reduceIte] using h
        exact hmem (hrun ▸ hsep)
      · rw [Set.indicator_of_notMem hmem]
        exact bot_le
    · have h0 : μ A = 0 := by rwa [PMF.mem_support_iff, not_not] at hA
      simp only [Set.indicator, h0, ite_self, le_refl]
  exact (PublicCoin.ecomplexity_le_depth hsol).trans
    (PMF.maxCost_map_le_of_le Protocol.depth toProto μ fun A hA => by
      have hsp := hspace A hA
      simp only [toProto, dite_eq_left hsp]
      exact Nat.cast_le.mpr (A.depth_toProtocol_le hp (2 * N) b hsp.choose
        Streaming.graphStream Streaming.graphStream accept))

end Cslib.Communication

namespace Cslib.Streaming.MultiPass

open Communication

/-- Pull back a multi-pass streaming algorithm over `α'` along an item map `e : α → α'`. -/
private def comapItems {σ α α' β : Type*} (A : MultiPass σ α' β) (e : α → α') :
    MultiPass σ α β where
  init := A.init
  update q a := A.update q (e a)
  output := A.output
  endPass := A.endPass

private theorem stateFrom_comapItems {σ α α' β : Type*} (A : MultiPass σ α' β) (e : α → α')
    (q : σ) (s : List α) : (comapItems A e).stateFrom q s = A.stateFrom q (s.map e) := by
  induction s generalizing q with
  | nil => rfl
  | cons a t ih => exact ih _

private theorem passes_comapItems {σ α α' β : Type*} (A : MultiPass σ α' β) (e : α → α')
    (s : List α) (k : ℕ) : (comapItems A e).passes s k = A.passes (s.map e) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [passes_succ, passes_succ, ih, pass, pass, stateFrom_comapItems]
      rfl

private theorem spaceLE_comapItems {σ α α' β : Type*} {A : MultiPass σ α' β} {p m b : ℕ}
    (h : A.SpaceLE p m b) (e : α → α') : (comapItems A e).SpaceLE p m b := by
  obtain ⟨enc, henc⟩ := h
  refine ⟨enc, henc.mono ?_⟩
  rintro q ⟨s, hs, k, hk, t, ht, rfl⟩
  refine ⟨s.map e, by simpa using hs, k, hk, t.map e, ht.map e, ?_⟩
  rw [← passes_comapItems, ← stateFrom_comapItems]

private theorem le_of_approx_freqMoment_fin_one_third {σ : Type*} {M N p b k : ℕ} {ε : ℝ}
    (hp : 0 < p) (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hNM : 2 * N ≤ M) (hNε : 9 * ε ^ 2 * N < 1)
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves p (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) M)
    (hspace : μ.SpaceLE p M b) :
    N ≤ 32400000000000 * ((2 * p - 1) * b + 1) + 28750002500 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · omega
  obtain ⟨hε1, hsep⟩ := gap_sep_of_nine_mul_sq_lt_one hNpos hε0 hNε
  let e := pairBoolEmbedding hNM
  let μ' : Randomized σ (Fin N × Bool) ℝ := μ.map fun A => comapItems A e
  have hμ' : Randomized.Solves μ' p (1 / 3)
      (fun s ans => |ans - (freqMoment k s : ℝ)| ≤ ε * (freqMoment k s : ℝ)) (2 * N) := by
    intro s hs
    unfold Randomized.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun A : MultiPass σ (Fin M) ℝ => comapItems A e) ⁻¹'
        {A | ¬|A.run p s - (freqMoment k s : ℝ)| ≤ ε * (freqMoment k s : ℝ)} =
        {A | ¬|A.run p (s.map e) - (freqMoment k (s.map e) : ℝ)| ≤
          ε * (freqMoment k (s.map e) : ℝ)} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, MultiPass.run, passes_comapItems,
        freqMoment_map e.injective]
      rfl
    rw [hpre]
    exact hμ (s.map e) (by simpa [List.length_map] using hs.trans hNM)
  have hspace' : Randomized.SpaceLE μ' p (2 * N) b := fun A hA => by
    obtain ⟨A₀, hA₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
    exact spaceLE_comapItems ((hspace A₀ hA₀).mono le_rfl hNM) e
  have hcomm := PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment hp hk hε0 hε1
    hsep μ' hμ' hspace'
  have hN_le_comm : (N : ℕ∞) ≤
      ((32400000000000 * ((2 * p - 1) * b + 1) + 28750002500 : ℕ) : ℕ∞) := by
    refine (PublicCoin.le_mul_ecomplexity_gapHamming_add N).trans ?_
    exact_mod_cast add_le_add_left (mul_le_mul_right hcomm (32400000000000 : ℕ∞))
      (28750002500 : ℕ∞)
  exact Nat.cast_le.mp hN_le_comm

/-- **Multi-pass streaming `Ω(ε⁻² / p)` space lower bound for all frequency moments `F_k`
(`k ≠ 1`)** [ChakrabartiRegev2012][Sherstov2012][Woodruff2004]: over any universe `Fin M` of size
`M ≥ 1 / (5 ε²)` (`0 < ε`), any `p`-pass (`p ≥ 1`) randomized streaming algorithm
`(1 ± ε)`-approximating `F_k` (`k ≠ 1`) with error at most `1 / 3` on streams of length at most
`M` and using at most `b` bits of memory satisfies
`1 / (10 ε²) ≤ 32400000000000 * ((2 * p - 1) * b + 1) + 28750002501`. -/
theorem inv_sq_le_of_approx_freqMoment_one_third {σ : Type*} {M p b k : ℕ} {ε : ℝ}
    (hp : 0 < p) (hk : k ≠ 1) (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves p (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) M)
    (hspace : μ.SpaceLE p M b) :
    1 / (10 * ε ^ 2) ≤
      32400000000000 * (((2 * p - 1) * b + 1 : ℕ) : ℝ) + 28750002501 := by
  have h := inv_sq_le_of_floor_bound hε0 hM fun N h2NM hNε =>
    le_of_approx_freqMoment_fin_one_third hp hk hε0.le h2NM hNε μ hμ hspace
  cast_linarith [h]

/-- **Multi-pass streaming `Ω(ε⁻² / p)` space lower bound for distinct elements (`F₀`)**
[ChakrabartiRegev2012][Sherstov2012][Woodruff2004]: stated directly for `s.toFinset.card`. -/
theorem inv_sq_le_of_approx_distinctElements_one_third {σ : Type*} {M p b : ℕ} {ε : ℝ}
    (hp : 0 < p) (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves p (1 / 3) (fun s ans => |ans - s.toFinset.card| ≤ ε * s.toFinset.card) M)
    (hspace : μ.SpaceLE p M b) :
    1 / (10 * ε ^ 2) ≤
      32400000000000 * (((2 * p - 1) * b + 1 : ℕ) : ℝ) + 28750002501 :=
  inv_sq_le_of_approx_freqMoment_one_third (k := 0) hp (by decide) hε0 hM μ
    (by simpa only [freqMoment_zero] using hμ) hspace

end Cslib.Streaming.MultiPass
