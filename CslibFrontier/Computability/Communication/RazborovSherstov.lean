/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ForsterDepthTwo
public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Razborov–Sherstov exponential sign-rank lower bound for `AC⁰`

This module combines Sherstov's pattern-matrix spectral bound (`PatternMatrix.lean`)
[Sherstov2011PatternMatrix] with the robust margin-deficit Forster inequality (`Forster.lean`)
[RazborovSherstov2010] to establish unconditional exponential sign-rank, unbounded-error
communication, and depth-two unrestricted-real-top-weight threshold circuit lower bounds for an
explicit depth-3 `AC⁰` Boolean function.

## Mathematical summary and scope

1. **Robust smooth-dual pattern-matrix sign-rank lifting** (`signRank_patternFun_robust`):
   combining `PatternMatrix.abs_sum_mul_patternMatrix_le`,
   `PatternMatrix.patternSpectralMax_le_of_pure_high_degree`, and
   `Forster.mul_card_mul_card_le_add_mul_signRank`, for any `f : (Fin n → Bool) → Bool`, any
   `ψ : (Fin n → Bool) → ℝ` orthogonal to degree `< d`, any `k ≥ 1`, and any margin `μ : ℝ`:
   `μ ≤ ((𝔼 |ψ|) / √(k ^ d) + 𝔼 max 0 (μ - (-1)^{f z} ψ z)) · signRank (patternFun n k f)`.
2. **Explicit smooth dual for Minsky–Papert `AND_m ∘ OR_{256 m³}`** (`two_pow_le_signRank_rsMatrix`,
   `le_uppComplexityFun_rsMatrix`): along the `2 m + 1` interpolation nodes
   `0, 2 m + 1, ..., 4 m`, the quadratic bias curve `p_i(u) = (1 / 2) (1 - u / (2 m + 2 i + 1))²`
   yields an explicit signed mixture of product Bernoulli distributions orthogonal to all characters
   of size `< m`, with `ℓ¹` expectation at most `2 ^ (6 m - 1)` and average margin deficit at most
   `(1 / 2) · 2 ^ (-m)`. Lifting via `PatternMatrix.patternFun` with constant gadget width `2 ^ 14`
   gives `2 ^ m ≤ signRank` and `m ≤ PrivateCoin.uppComplexityFun` for every `m : ℕ` (on `N = Θ(m⁴)`
   bits, i.e. `2 ^ Ω(N^{1/4})`).
   *(Note on exponent: [RazborovSherstov2010] achieves the sharper `2 ^ Ω(N^{1/3})` exponent on
   `4 m³` bits; this constructive Bernoulli-mixture proof achieves `2 ^ Ω(N^{1/4})` on `Θ(m⁴)` bits
   while delivering all qualitative complexity separations unconditionally.)*
3. **Depth-3 `AC⁰` membership and `Σ₂^{cc} ⊄ UPP^{cc}`** (`exists_depth_three_circuit_rsSlice`,
   `rsLang_mem_AC0`, `rsCommFamily_mem_Sigma2CC`, `rsCommFamily_notMem_UPPCC`,
   `Sigma2CC_not_subset_UPPCC`): the bit-encoded language `rsLang` has linear-size `AND ∘ OR ∘ AND`
   circuits of AND/OR depth at most `3`, and its negated communication family lies in `Σ₂^{cc}`
   with `O(log n)` cost while requiring `Ω(n^{1/4})` unbounded-error communication.
4. **Depth-2 unrestricted-real-top-weight threshold separations**
   (`two_pow_le_thrOfSym_rsSlice`, `two_pow_le_thrOfPolyThr_rsSlice`,
   `two_pow_le_thrOfAnd_rsSlice`, `AC0_not_subset_thrOfSymClass`,
   `AC0_not_subset_thrOfPolyThrClass`, `AC0_not_subset_thrOfAndClass`): reusing the canonical
   depth-two models and rank bounds of `ForsterDepthTwo.lean`, any depth-2 circuit with an
   unrestricted real-weight top threshold gate over literal conjunctions (`THR_∞ ∘ AND`),
   polynomial-weight integer threshold gates (`THR_∞ ∘ THR_{poly}`), or polynomial-fan-in symmetric
   gates (`THR_∞ ∘ SYM`) requires `2 ^ Ω(n^{1/4})` bottom gates to compute `rsLang ∈ AC⁰`.

## Main definitions

* `Cslib.Communication.mpFunc`, `Cslib.Communication.mpFlat`,
  `Cslib.Communication.rsBlockCount`, `Cslib.Communication.rsGadgetWidth`,
  `Cslib.Communication.rsMatrix`: the explicit depth-3 `AC⁰` pattern function of
  `AND_m ∘ OR_{256 m³}` (built via `PatternMatrix.patternFun`).
* `Cslib.Communication.rsSlice`, `Cslib.Communication.rsLang`: the bit-encoded depth-3 `AC⁰`
  language.
* `Cslib.Communication.HasSigma2Protocol`, `Cslib.Communication.sigma2ComplexityFun`,
  `Cslib.Communication.Sigma2CC`, `Cslib.Communication.UPPCC`,
  `Cslib.Communication.rsCommFamily`: `Σ₂^{cc}` and `UPP^{cc}` communication classes.

## Main results

* `Cslib.Communication.signRank_patternFun_robust`: robust smooth-dual pattern-matrix sign-rank
  lower bound allowing pointwise margin deficits.
* `Cslib.Communication.two_pow_le_signRank_rsMatrix`,
  `Cslib.Communication.le_uppComplexityFun_rsMatrix`,
  `Cslib.Communication.two_pow_le_signRank_rsSlice`: exponential sign-rank and unbounded-error
  communication lower bounds for `rsMatrix m` and `rsSlice (rsInputLen m)`.
* `Cslib.Communication.exists_depth_three_circuit_rsSlice`,
  `Cslib.Communication.rsLang_mem_AC0`: `rsLang` is computed by linear-size depth-3 `AC⁰` circuits.
* `Cslib.Communication.hasSigma2Protocol_not_rsMatrix`,
  `Cslib.Communication.rsCommFamily_mem_Sigma2CC`, `Cslib.Communication.equality_mem_UPPCC`,
  `Cslib.Communication.rsCommFamily_notMem_UPPCC`,
  `Cslib.Communication.Sigma2CC_not_subset_UPPCC`: `Σ₂^{cc} ⊄ UPP^{cc}` with checked membership
  witnesses for both classes.
* `Cslib.Communication.two_pow_le_thrOfSym_rsSlice`,
  `Cslib.Communication.two_pow_le_thrOfPolyThr_rsSlice`,
  `Cslib.Communication.two_pow_le_thrOfAnd_rsSlice`,
  `Cslib.Communication.rsLang_notMem_thrOfSymClass`,
  `Cslib.Communication.AC0_not_subset_thrOfSymClass`,
  `Cslib.Communication.AC0_not_subset_thrOfPolyThrClass`,
  `Cslib.Communication.AC0_not_subset_thrOfAndClass`: exponential lower bounds separating depth-3
  `AC⁰` from the canonical `WeightedThreshold` classes `THR_∞ ∘ SYM`, `THR_∞ ∘ THR_{poly}`, and
  `THR_∞ ∘ AND`.

## References

* [M. Minsky and S. Papert, *Perceptrons*][MinskyPapert1969]
* [A. A. Razborov and A. A. Sherstov, *The Sign-Rank of AC⁰*][RazborovSherstov2010]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
* [M. Göös, T. Pitassi, T. Watson, *The Landscape of Communication Complexity
  Classes*][GoosPitassiWatson2018Landscape]
-/

open Finset Matrix
open scoped BigOperators

public section

namespace Cslib.Communication

/-! ### Robust smooth-dual pattern-matrix sign-rank lifting -/

/-- **Robust smooth-dual pattern-matrix sign-rank lower bound** [Sherstov2011PatternMatrix]
[RazborovSherstov2010]: for any `f : (Fin n → Bool) → Bool`, any `ψ : (Fin n → Bool) → ℝ` with
vanishing Fourier coefficients on sets of size `< d`, any `k ≥ 1`, and any margin `μ : ℝ`:
`μ ≤ ((𝔼 |ψ|) / √(k ^ d) + 𝔼 max 0 (μ - (-1)^{f z} ψ z)) · signRank (patternFun n k f)`. -/
theorem signRank_patternFun_robust {n k d : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ) (μ : ℝ)
    (hdeg : ∀ S : Finset (Fin n), #S < d → BitString.fourierCoeff ψ S = 0) :
    μ ≤ ((𝔼 z : Fin n → Bool, |ψ z|) / √((k : ℝ) ^ d) +
        𝔼 z : Fin n → Bool, max 0 (μ - BitString.signVal (f z) * ψ z)) *
      signRank (patternFun n k f) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  let X := Fin n → Fin k → Bool
  let Y := (Fin n → Fin k) × (Fin n → Bool)
  let M := patternMatrix n k ψ
  let B : ℝ := (𝔼 z : Fin n → Bool, |ψ z|) / √((k : ℝ) ^ d)
  set N : ℝ := √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) with hN_def
  have hN_pos : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hspec_max : patternSpectralMax n k ψ ≤ B :=
    patternSpectralMax_le_of_pure_high_degree (d := d) hk ψ hdeg
  have hforster := mul_card_mul_card_le_add_mul_signRank (patternFun n k f) M (μ := μ)
    (lam := N * B)
    (fun p q => by
      have hbil := abs_sum_mul_patternMatrix_le hk ψ p q
      refine hbil.trans ?_
      have h1 : N * patternSpectralMax n k ψ ≤ N * B :=
        mul_le_mul_of_nonneg_left hspec_max hN_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hcardX : (Fintype.card X : ℝ) = (2 : ℝ) ^ (n * k) := by
    simp only [X, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← pow_mul, mul_comm k n]
  have hcardY : (Fintype.card Y : ℝ) = (2 * (k : ℝ)) ^ n := by
    simp only [Y, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm, ← mul_pow]
  have hXY : (Fintype.card X : ℝ) * Fintype.card Y = (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n := by
    rw [hcardX, hcardY]
  have hXY_pos : (0 : ℝ) < (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n := by positivity
  have hsqrtXY : √((Fintype.card X : ℝ) * Fintype.card Y) = N := by rw [hXY]
  have hdef : ∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
        max 0 (μ - signMatrix ℝ (patternFun n k f) x y * M x y) =
      ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        𝔼 z : Fin n → Bool, max 0 (μ - BitString.signVal (f z) * ψ z) := by
    have hcongr : (∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
          max 0 (μ - signMatrix ℝ (patternFun n k f) x y * M x y)) =
        ∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
          (fun z => max 0 (μ - BitString.signVal (f z) * ψ z)) (patternProj x y) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        dsimp only [M]
        rw [signMatrix_apply_eq_signVal, patternFun, patternMatrix, Matrix.of_apply]
    rw [hcongr, sum_patternProj (n := n) (k := k)
        (fun z => max 0 (μ - BitString.signVal (f z) * ψ z)),
      expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hNN : N * B * N = ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * B := by
    rw [mul_right_comm, Real.mul_self_sqrt hXY_pos.le]
  rw [hsqrtXY, hdef, hNN, mul_assoc μ, hXY] at hforster
  have hforster' : ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * μ ≤
      ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        ((B + 𝔼 z : Fin n → Bool, max 0 (μ - BitString.signVal (f z) * ψ z)) *
          signRank (patternFun n k f)) := by
    linarith
  exact le_of_mul_le_mul_left hforster' hXY_pos

/-! ### Explicit smooth dual for Minsky–Papert `AND_m ∘ OR_{256 m³}` -/

/-- The Minsky–Papert `AND_m ∘ OR_R` Boolean function on `m` blocks of `R` bits each: `true` iff
every block contains at least one `true` bit [MinskyPapert1969]. -/
@[expose] def mpFunc (m R : ℕ) (z : Fin m × Fin R → Bool) : Bool :=
  decide (∀ i : Fin m, ∃ j : Fin R, z (i, j) = true)

/-- The flattened Minsky–Papert `AND_m ∘ OR_R` Boolean function on `Fin (m * R) → Bool`, obtained
from `mpFunc m R` via `finProdFinEquiv`. -/
@[expose] def mpFlat (m R : ℕ) (z : Fin (m * R) → Bool) : Bool :=
  mpFunc m R (z ∘ finProdFinEquiv)

/-- Block size `R_m = 256 m³` used in the explicit Bernoulli-mixture smooth dual. -/
@[expose] def rsBlockCount (m : ℕ) : ℕ :=
  256 * m ^ 3

/-- Constant pattern-matrix gadget width `k = 2 ^ 14`. -/
@[expose] def rsGadgetWidth : ℕ :=
  2 ^ 14

/-- The explicit depth-3 `AC⁰` communication matrix
`patternFun (m * rsBlockCount m) rsGadgetWidth (mpFlat m (rsBlockCount m))`, using the canonical
`PatternMatrix.patternFun` with Alice's input of `2 ^ 14 * 256 m⁴` bits and Bob's input of
`15 * 256 m⁴` bits. -/
@[expose] def rsMatrix (m : ℕ) :
    (Fin (m * rsBlockCount m) → Fin rsGadgetWidth → Bool) →
      ((Fin (m * rsBlockCount m) → Fin rsGadgetWidth) ×
        (Fin (m * rsBlockCount m) → Bool)) → Bool :=
  patternFun (m * rsBlockCount m) rsGadgetWidth (mpFlat m (rsBlockCount m))

/-- Divided-difference vanishing: for any `N + 1` distinct real nodes `v`, any real polynomial `P`
of degree `< N` is orthogonal to the Lagrange weights `(∏_{u ≠ s} (v s - v u))⁻¹`. -/
private theorem sum_lagrangeWeight_mul_eval_eq_zero {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hv : Function.Injective v) (P : Polynomial ℝ) (hP : P.degree < (N : WithBot ℕ)) :
    ∑ s : Fin (N + 1), (∏ u ∈ univ.erase s, (v s - v u))⁻¹ * P.eval (v s) = 0 := by
  have hlt : P.degree < #(univ : Finset (Fin (N + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_trans hP (WithBot.coe_lt_coe.2 (Nat.lt_succ_self N))
  have heq := congrArg (Polynomial.lcoeff ℝ N)
    (Lagrange.eq_interpolate (s := (univ : Finset (Fin (N + 1)))) hv.injOn hlt)
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_eq_zero_of_degree_lt hP,
    Lagrange.interpolate_apply, map_sum] at heq
  rw [heq]
  refine sum_congr rfl fun s _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, mul_comm]
  congr 1
  have hdeg : (Lagrange.basis (univ : Finset (Fin (N + 1))) v s).natDegree = N := by
    rw [Lagrange.natDegree_basis hv.injOn (mem_univ s), card_univ, Fintype.card_fin]
    omega
  rw [← Lagrange.leadingCoeff_basis hv.injOn (mem_univ s), Polynomial.leadingCoeff, hdeg]

/-- Product Bernoulli probability mass on `Fin m × Fin R → Bool` with bias `p i` in block `i`. -/
private def blockBernoulli {m R : ℕ} (p : Fin m → ℝ) (z : Fin m × Fin R → Bool) : ℝ :=
  ∏ e : Fin m × Fin R, if z e then p e.1 else 1 - p e.1

private theorem blockBernoulli_nonneg {m R : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (z : Fin m × Fin R → Bool) :
    0 ≤ blockBernoulli p z :=
  prod_nonneg fun e _ => by
    cases z e
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hp e.1).2]
    · simp only [↓reduceIte]; exact (hp e.1).1

private theorem sum_blockBernoulli {m R : ℕ} (p : Fin m → ℝ) :
    ∑ z : Fin m × Fin R → Bool, blockBernoulli p z = 1 := by
  have h := (Fintype.prod_sum (fun (e : Fin m × Fin R) (b : Bool) =>
    if b then p e.1 else 1 - p e.1)).symm
  refine h.trans ?_
  refine prod_eq_one fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private theorem blockBernoulli_half {m R : ℕ} (z : Fin m × Fin R → Bool) :
    blockBernoulli (fun _ => (1 / 2 : ℝ)) z = ((2 : ℝ) ^ (m * R))⁻¹ := by
  have hterm (e : Fin m × Fin R) :
      (if z e then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := by
    cases z e <;> norm_num
  simp only [blockBernoulli, hterm, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    inv_pow]

private theorem blockBernoulli_eq_zero_of_zero {m R : ℕ} {p : Fin m → ℝ} {r : Fin m}
    (hr : p r = 0) {z : Fin m × Fin R → Bool} (hz : mpFunc m R z = true) :
    blockBernoulli p z = 0 := by
  obtain ⟨j, hj⟩ := (decide_eq_true_iff.1 hz) r
  exact prod_eq_zero (mem_univ (r, j)) (by simp only [hj, ↓reduceIte, hr])

private theorem sum_blockBernoulli_false_le {m R : ℕ} {p : Fin m → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hp : ∀ i, q ≤ p i ∧ p i ≤ 1) :
    ∑ z : Fin m × Fin R → Bool, (if mpFunc m R z = false then blockBernoulli p z else 0) ≤
      (m : ℝ) * (1 - q) ^ R := by
  have hp0 (i : Fin m) : 0 ≤ p i ∧ p i ≤ 1 := ⟨hq0.trans (hp i).1, (hp i).2⟩
  have hpt (z : Fin m × Fin R → Bool) :
      (if mpFunc m R z = false then blockBernoulli p z else 0) ≤
        ∑ i : Fin m, if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0 := by
    by_cases hf : mpFunc m R z = false
    · simp only [hf, ↓reduceIte]
      have hex : ∃ i : Fin m, ∀ j : Fin R, z (i, j) = false := by
        have hnot : ¬ ∀ i : Fin m, ∃ j : Fin R, z (i, j) = true := by
          simpa only [mpFunc, decide_eq_false_iff_not] using hf
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        exact ⟨i, fun j => Bool.eq_false_iff.2 (hi j)⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hsingle := single_le_sum (f := fun i : Fin m =>
          if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0)
        (fun i _ => by split_ifs; exacts [blockBernoulli_nonneg hp0 z, le_rfl]) (mem_univ i₀)
      split_ifs at hsingle
      exact hsingle
    · split_ifs
      exact sum_nonneg fun i _ => by split_ifs; exacts [blockBernoulli_nonneg hp0 z, le_rfl]
  have hblock (i : Fin m) :
      ∑ z : Fin m × Fin R → Bool,
          (if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0) =
        (1 - p i) ^ R := by
    let g (e : Fin m × Fin R) (b : Bool) : ℝ :=
      if e.1 = i then (if b = false then 1 - p i else 0) else (if b then p e.1 else 1 - p e.1)
    have hcongr (z : Fin m × Fin R → Bool) :
        (if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0) =
          ∏ e : Fin m × Fin R, g e (z e) := by
      split_ifs with hall
      · rw [blockBernoulli]
        refine prod_congr rfl fun e _ => ?_
        by_cases he : e.1 = i
        · have hz : z e = false := by
            rcases e with ⟨e1, e2⟩
            simp only at he
            subst he
            exact hall e2
          simp only [g, he, ↓reduceIte, hz, Bool.false_eq_true]
        · simp only [g, he, ↓reduceIte]
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        have hj' : z (i, j) = true := Bool.eq_true_of_not_eq_false hj
        exact (prod_eq_zero (mem_univ (i, j))
          (by simp only [g, ↓reduceIte, hj', Bool.true_eq_false])).symm
    simp only [hcongr]
    rw [(Fintype.prod_sum g).symm, Fintype.prod_prod_type]
    have hinner (i' : Fin m) :
        ∏ j : Fin R, ∑ b : Bool, g (i', j) b = if i' = i then (1 - p i) ^ R else 1 := by
      split_ifs with hi'
      · subst hi'
        have ht (j : Fin R) : ∑ b : Bool, g (i', j) b = 1 - p i' := by
          rw [Fintype.sum_bool]
          simp only [g, ↓reduceIte, Bool.true_eq_false]
          ring
        simp only [ht, prod_const, card_univ, Fintype.card_fin]
      · refine prod_eq_one fun j _ => ?_
        rw [Fintype.sum_bool]
        simp only [g, hi', ↓reduceIte, Bool.false_eq_true]
        ring
    simp only [hinner, prod_ite_eq', mem_univ, ↓reduceIte]
  calc ∑ z : Fin m × Fin R → Bool, (if mpFunc m R z = false then blockBernoulli p z else 0)
      ≤ ∑ z : Fin m × Fin R → Bool,
          ∑ i : Fin m, if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0 :=
        sum_le_sum fun z _ => hpt z
    _ = ∑ i : Fin m, ∑ z : Fin m × Fin R → Bool,
          if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0 := sum_comm
    _ = ∑ i : Fin m, (1 - p i) ^ R := sum_congr rfl fun i _ => hblock i
    _ ≤ ∑ _i : Fin m, (1 - q) ^ R := sum_le_sum fun i _ =>
        pow_le_pow_left₀ (by linarith [(hp i).2]) (by linarith [(hp i).1]) R
    _ = (m : ℝ) * (1 - q) ^ R := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact character expectation under `blockBernoulli p`:
`∑_z blockBernoulli p z * χ_S(z) = ∏_{e ∈ S} (1 - 2 p_{e.1})`. -/
private theorem sum_blockBernoulli_mul_chi {m R : ℕ} (p : Fin m → ℝ)
    (S : Finset (Fin m × Fin R)) :
    ∑ z : Fin m × Fin R → Bool, blockBernoulli p z * BitString.chi ℝ S z =
      ∏ e ∈ S, (1 - 2 * p e.1) := by
  let g (e : Fin m × Fin R) (b : Bool) : ℝ :=
    (if b then p e.1 else 1 - p e.1) * (if e ∈ S then (-1 : ℝ) ^ b.toNat else 1)
  have hcongr (z : Fin m × Fin R → Bool) :
      blockBernoulli p z * BitString.chi ℝ S z = ∏ e : Fin m × Fin R, g e (z e) := by
    rw [blockBernoulli, BitString.chi_eq_prod_univ, ← prod_mul_distrib]
  simp only [hcongr]
  rw [(Fintype.prod_sum g).symm]
  have hterm (e : Fin m × Fin R) :
      ∑ b : Bool, g e b = if e ∈ S then 1 - 2 * p e.1 else 1 := by
    rw [Fintype.sum_bool]
    by_cases he : e ∈ S <;> simp only [g, he, ↓reduceIte, Bool.false_eq_true, Bool.toNat_true,
      Bool.toNat_false, pow_one, pow_zero] <;> ring
  simp only [hterm, prod_ite_mem, univ_inter]

/-! #### Nodes, bias curve, and divided-difference weights -/

/-- The `2 m + 1` interpolation nodes `0, 2 m + 1, 2 m + 2, ..., 4 m`. -/
private def rsNode (m : ℕ) (s : Fin (2 * m + 1)) : ℝ :=
  if s.val = 0 then 0 else ((2 * m + s.val : ℕ) : ℝ)

private theorem rsNode_strictMono (m : ℕ) : StrictMono (rsNode m) := by
  intro a b hab
  have hlt : a.val < b.val := hab
  by_cases ha : a.val = 0
  · have hb : b.val ≠ 0 := by omega
    simp only [rsNode, ha, hb, ↓reduceIte]
    have : 0 < 2 * m + b.val := by omega
    exact_mod_cast this
  · have hb : b.val ≠ 0 := by omega
    simp only [rsNode, ha, hb, ↓reduceIte]
    exact_mod_cast (by omega : 2 * m + a.val < 2 * m + b.val)

/-- The `m` block roots `a_i = 2 m + 2 i + 1` (the odd-indexed nodes). -/
private def rsRoot (m : ℕ) (i : Fin m) : ℝ :=
  ((2 * m + 2 * i.val + 1 : ℕ) : ℝ)

private theorem rsRoot_pos (m : ℕ) (i : Fin m) : 0 < rsRoot m i := by
  simp only [rsRoot]
  exact_mod_cast (by omega : 0 < 2 * m + 2 * i.val + 1)

/-- Quadratic bias polynomial `p_i(u) = (1 / 2) * (1 - u / a_i) ^ 2`. -/
private noncomputable def rsBiasPoly (m : ℕ) (i : Fin m) : Polynomial ℝ :=
  Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.C (rsRoot m i)⁻¹ * Polynomial.X) ^ 2

private theorem natDegree_one_sub_two_mul_rsBiasPoly_le (m : ℕ) (i : Fin m) :
    (1 - Polynomial.C (2 : ℝ) * rsBiasPoly m i).natDegree ≤ 2 := by
  unfold rsBiasPoly
  compute_degree!

/-- Block bias `p_i(t_s) = (1 / 2) * (1 - t_s / a_i) ^ 2` at node `s`. -/
private noncomputable def rsBias (m : ℕ) (s : Fin (2 * m + 1)) (i : Fin m) : ℝ :=
  (rsBiasPoly m i).eval (rsNode m s)

private theorem rsBias_eq (m : ℕ) (s : Fin (2 * m + 1)) (i : Fin m) :
    rsBias m s i = (1 / 2 : ℝ) * (1 - rsNode m s / rsRoot m i) ^ 2 := by
  simp only [rsBias, rsBiasPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, div_eq_inv_mul]

private theorem rsBias_mem_Icc (m : ℕ) (s : Fin (2 * m + 1)) (i : Fin m) :
    0 ≤ rsBias m s i ∧ rsBias m s i ≤ 1 := by
  rw [rsBias_eq]
  have ha : 0 < rsRoot m i := rsRoot_pos m i
  have ht0 : 0 ≤ rsNode m s := by
    simp only [rsNode]; split_ifs <;> positivity
  have ht_le : rsNode m s ≤ 2 * rsRoot m i := by
    simp only [rsNode, rsRoot]
    split_ifs
    · positivity
    · exact_mod_cast (by omega : 2 * m + s.val ≤ 2 * (2 * m + 2 * i.val + 1))
  have hdiv_nn : 0 ≤ rsNode m s / rsRoot m i := div_nonneg ht0 ha.le
  have hdiv_le : rsNode m s / rsRoot m i ≤ 2 := (div_le_iff₀ ha).2 ht_le
  have habs : (1 - rsNode m s / rsRoot m i) ^ 2 ≤ 1 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (1 - rsNode m s / rsRoot m i)]

private theorem rsBias_zero (m : ℕ) (i : Fin m) : rsBias m 0 i = 1 / 2 := by
  rw [rsBias_eq]
  simp only [rsNode, Fin.val_zero, ↓reduceIte, zero_div, sub_zero, one_pow, mul_one]

private theorem rsBias_odd_zero (m : ℕ) (r : Fin m) :
    rsBias m ⟨2 * r.val + 1, by omega⟩ r = 0 := by
  rw [rsBias_eq]
  have hne : (2 * r.val + 1 : ℕ) ≠ 0 := by omega
  have hnode : rsNode m ⟨2 * r.val + 1, by omega⟩ = rsRoot m r := by
    simp only [rsNode, hne, ↓reduceIte, rsRoot, Nat.add_assoc]
  rw [hnode, div_self (rsRoot_pos m r).ne', sub_self, zero_pow two_ne_zero, mul_zero]

private theorem rsBias_even_ge {m : ℕ} (hm : 1 ≤ m) {s : Fin (2 * m + 1)} (heven : Even s.val)
    (i : Fin m) : 1 / (32 * (m : ℝ) ^ 2) ≤ rsBias m s i := by
  rw [rsBias_eq]
  have ha_pos : 0 < rsRoot m i := rsRoot_pos m i
  have ha_le : rsRoot m i ≤ 4 * (m : ℝ) := by
    simp only [rsRoot]
    exact_mod_cast (by omega : 2 * m + 2 * i.val + 1 ≤ 4 * m)
  by_cases hs0 : s.val = 0
  · have hnode : rsNode m s = 0 := by simp only [rsNode, hs0, ↓reduceIte]
    rw [hnode, zero_div, sub_zero, one_pow, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith [hm]
  · obtain ⟨r, hr⟩ := heven
    have hnode : rsNode m s = ((2 * m + s.val : ℕ) : ℝ) := by simp only [rsNode, hs0, ↓reduceIte]
    have hsq : 1 ≤ (rsNode m s - rsRoot m i) ^ 2 := by
      rw [hnode, rsRoot]
      rcases lt_or_gt_of_ne (by omega : 2 * m + s.val ≠ 2 * m + 2 * i.val + 1) with hlt | hgt
      · cast_nlinarith [hlt]
      · cast_nlinarith [hgt]
    have heq : (1 - rsNode m s / rsRoot m i) ^ 2 =
        (rsNode m s - rsRoot m i) ^ 2 / rsRoot m i ^ 2 := by
      field_simp
      ring
    rw [heq, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Raw Lagrange divided-difference weight at node `s`. -/
private noncomputable def rsAlpha (m : ℕ) (s : Fin (2 * m + 1)) : ℝ :=
  (∏ u ∈ univ.erase s, (rsNode m s - rsNode m u))⁻¹

/-- Normalized Lagrange weight `β_s = α_s / α_0` (with `β_0 = 1`). -/
private noncomputable def rsBeta (m : ℕ) (s : Fin (2 * m + 1)) : ℝ :=
  rsAlpha m s / rsAlpha m 0

/-- Helper factorial product: `∏ j : Fin k, (a + j + 1) = (a + k)! / a!`. -/
private theorem prod_fin_nat_add_succ (a k : ℕ) :
    ∏ j : Fin k, ((a + j.val + 1 : ℕ) : ℝ) = ((a + k).factorial : ℝ) / (a.factorial : ℝ) := by
  induction k with
  | zero =>
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    simp [div_self hfac]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [Nat.add_succ, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    field_simp

private theorem prod_erase_zero (m : ℕ) :
    ∏ u ∈ univ.erase (0 : Fin (2 * m + 1)), (rsNode m 0 - rsNode m u) =
      ((4 * m).factorial : ℝ) / ((2 * m).factorial : ℝ) := by
  let e : Fin (2 * m) ≃ {u : Fin (2 * m + 1) // u ∈ univ.erase (0 : Fin (2 * m + 1))} :=
    { toFun := fun j => ⟨⟨j.val + 1, by omega⟩, mem_erase.2 ⟨by simp [Fin.ext_iff], mem_univ _⟩⟩
      invFun := fun u => ⟨u.val.val - 1, by
        have hne : u.val.val ≠ 0 := fun h0 => (mem_erase.1 u.property).1 (Fin.ext h0)
        omega⟩
      left_inv := fun j => by ext; simp
      right_inv := fun u => by
        ext
        have hne : u.val.val ≠ 0 := fun h0 => (mem_erase.1 u.property).1 (Fin.ext h0)
        simp only
        omega }
  rw [← prod_coe_sort (univ.erase (0 : Fin (2 * m + 1))),
    ← Equiv.prod_comp e (fun u => rsNode m 0 - rsNode m u.val)]
  have hterm (j : Fin (2 * m)) :
      rsNode m 0 - rsNode m (e j).val = (-1 : ℝ) * ((2 * m + j.val + 1 : ℕ) : ℝ) := by
    have hne : (j.val + 1 : ℕ) ≠ 0 := by omega
    change rsNode m 0 - rsNode m ⟨j.val + 1, _⟩ = _
    simp only [rsNode, Fin.val_zero, hne, ↓reduceIte, zero_sub, neg_one_mul, Nat.add_assoc]
  simp only [hterm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_fin_nat_add_succ]
  have hneg : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [hneg, one_mul, show 2 * m + 2 * m = 4 * m by omega]

private theorem prod_erase_succ (m : ℕ) (k : Fin (2 * m)) :
    ∏ u ∈ univ.erase (⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)),
        (rsNode m ⟨k.val + 1, by omega⟩ - rsNode m u) =
      (-1 : ℝ) ^ (2 * m - 1 - k.val) * ((2 * m + k.val + 1 : ℕ) : ℝ) *
        (k.val.factorial : ℝ) * ((2 * m - 1 - k.val).factorial : ℝ) := by
  set s : Fin (2 * m + 1) := ⟨k.val + 1, by omega⟩
  have hs_val : rsNode m s = ((2 * m + k.val + 1 : ℕ) : ℝ) := by
    simp only [rsNode, s, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_assoc]
  have h0_mem : (0 : Fin (2 * m + 1)) ∈ univ.erase s :=
    mem_erase.2 ⟨by simp [s, Fin.ext_iff], mem_univ _⟩
  rw [← mul_prod_erase _ _ h0_mem]
  have h0_factor : rsNode m s - rsNode m 0 = ((2 * m + k.val + 1 : ℕ) : ℝ) := by
    rw [hs_val]
    simp only [rsNode, Fin.val_zero, ↓reduceIte, sub_zero]
  set rest := (univ.erase s).erase 0
  rw [← prod_filter_mul_prod_filter_not rest (fun u : Fin (2 * m + 1) => u.val < k.val + 1)]
  have hlo : ∏ u ∈ rest.filter (fun u => u.val < k.val + 1), (rsNode m s - rsNode m u) =
      (k.val.factorial : ℝ) := by
    have hbij : ∏ j : Fin k.val, ((0 + j.val + 1 : ℕ) : ℝ) =
        ∏ u ∈ rest.filter (fun u => u.val < k.val + 1), (rsNode m s - rsNode m u) := by
      refine Finset.prod_bij (fun j _ => (⟨k.val - j.val, by omega⟩ : Fin (2 * m + 1)))
        (fun j _ => by
          simp only [rest, mem_filter, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_zero, s]
          omega)
        (fun a _ b _ hab => Fin.ext (by simp only [Fin.mk.injEq] at hab; omega))
        (fun u hu => by
          simp only [rest, mem_filter, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_zero, s] at hu
          exact ⟨⟨k.val - u.val, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hne : (k.val - j.val : ℕ) ≠ 0 := by omega
          rw [hs_val]
          simp only [rsNode, hne, ↓reduceIte, zero_add]
          rw [← Nat.cast_sub (by omega : 2 * m + (k.val - j.val) ≤ 2 * m + k.val + 1)]
          congr 1
          omega)
    rw [← hbij, prod_fin_nat_add_succ 0 k.val, zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
  have hhi : ∏ u ∈ rest.filter (fun u => ¬ u.val < k.val + 1), (rsNode m s - rsNode m u) =
      (-1 : ℝ) ^ (2 * m - 1 - k.val) * ((2 * m - 1 - k.val).factorial : ℝ) := by
    have hbij : ∏ j : Fin (2 * m - 1 - k.val), (-1 : ℝ) * ((0 + j.val + 1 : ℕ) : ℝ) =
        ∏ u ∈ rest.filter (fun u => ¬ u.val < k.val + 1), (rsNode m s - rsNode m u) := by
      refine Finset.prod_bij (fun j _ => (⟨k.val + 2 + j.val, by omega⟩ : Fin (2 * m + 1)))
        (fun j _ => by
          simp only [rest, mem_filter, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_zero, s]
          omega)
        (fun a _ b _ hab => Fin.ext (by simp only [Fin.mk.injEq] at hab; omega))
        (fun u hu => by
          simp only [rest, mem_filter, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_zero, s] at hu
          exact ⟨⟨u.val - (k.val + 2), by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hne : (k.val + 2 + j.val : ℕ) ≠ 0 := by omega
          rw [hs_val]
          simp only [rsNode, hne, ↓reduceIte, zero_add, neg_one_mul]
          rw [show 2 * m + (k.val + 2 + j.val) = (2 * m + k.val + 1) + (j.val + 1) by omega]
          push_cast
          ring)
    rw [← hbij, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_fin_nat_add_succ 0 (2 * m - 1 - k.val), zero_add, Nat.factorial_zero, Nat.cast_one,
      div_one]
  rw [h0_factor, hlo, hhi]
  ring

private theorem rsAlpha_zero_pos (m : ℕ) : 0 < rsAlpha m 0 := by
  rw [rsAlpha, prod_erase_zero]
  have h1 : (0 : ℝ) < ((4 * m).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  positivity

private theorem rsBeta_zero (m : ℕ) : rsBeta m 0 = 1 :=
  div_self (rsAlpha_zero_pos m).ne'

private theorem rsBeta_succ_eq {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m)) :
    rsBeta m ⟨k.val + 1, by omega⟩ =
      (-1 : ℝ) ^ (k.val + 1) * ((2 * m : ℝ) / ((2 * m + k.val + 1 : ℕ) : ℝ)) *
        (((4 * m).choose (2 * m) : ℕ) : ℝ) * (((2 * m - 1).choose k.val : ℕ) : ℝ) := by
  rw [rsBeta, rsAlpha, rsAlpha, prod_erase_zero, prod_erase_succ]
  have hsign : (-1 : ℝ) ^ (2 * m - 1 - k.val) = (-1 : ℝ) ^ (k.val + 1) := by
    have hmul : (-1 : ℝ) ^ (2 * m - 1 - k.val) * (-1 : ℝ) ^ (k.val + 1) = 1 := by
      rw [← pow_add, show 2 * m - 1 - k.val + (k.val + 1) = 2 * m by omega, pow_mul]
      norm_num
    have hsq : (-1 : ℝ) ^ (k.val + 1) * (-1 : ℝ) ^ (k.val + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (-1 : ℝ) ^ (k.val + 1) * hmul - (-1 : ℝ) ^ (2 * m - 1 - k.val) * hsq
  have hc1 : (((4 * m).choose (2 * m) : ℕ) : ℝ) * ((2 * m).factorial : ℝ) *
      ((2 * m).factorial : ℝ) = ((4 * m).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
    rw [show 4 * m - 2 * m = 2 * m by omega] at h
    exact_mod_cast h
  have hc2 : (((2 * m - 1).choose k.val : ℕ) : ℝ) * (k.val.factorial : ℝ) *
      ((2 * m - 1 - k.val).factorial : ℝ) = ((2 * m - 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k.val ≤ 2 * m - 1 by omega)
  have h2m_fac : (2 * m : ℝ) * ((2 * m - 1).factorial : ℝ) = ((2 * m).factorial : ℝ) := by
    have h : 2 * m * (2 * m - 1).factorial = (2 * m).factorial := by
      rw [← Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)]
    exact_mod_cast h
  have hne : ((2 * m).factorial : ℝ) ≠ 0 ∧ (k.val.factorial : ℝ) ≠ 0 ∧
      ((2 * m - 1 - k.val).factorial : ℝ) ≠ 0 :=
    ⟨Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)⟩
  rw [hsign, div_eq_mul_inv, inv_inv, ← hc1, ← h2m_fac, ← hc2]
  simp only [_root_.mul_inv_rev, ← inv_pow, inv_neg, inv_one]
  field_simp [hne.1, hne.2.1, hne.2.2]

private theorem rsBeta_pos_of_even {m : ℕ} (hm : 1 ≤ m) {s : Fin (2 * m + 1)} (heven : Even s.val) :
    0 < rsBeta m s := by
  by_cases hs0 : s.val = 0
  · have : s = 0 := Fin.ext hs0
    rw [this, rsBeta_zero]
    exact one_pos
  · have hlt : s.val - 1 < 2 * m := by omega
    have hs_eq : s = ⟨(s.val - 1) + 1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [hs_eq, rsBeta_succ_eq hm ⟨s.val - 1, hlt⟩]
    have hev' : Even ((s.val - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
    rw [hev'.neg_one_pow, one_mul]
    have hc1 : 0 < (4 * m).choose (2 * m) := Nat.choose_pos (by omega)
    have hc2 : 0 < (2 * m - 1).choose (s.val - 1) := Nat.choose_pos (by omega)
    have hm_pos : (0 : ℝ) < (2 * m : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    have hd_pos : (0 : ℝ) < ((2 * m + (s.val - 1) + 1 : ℕ) : ℝ) := by positivity
    positivity

private theorem rsBeta_neg_of_odd {m : ℕ} (hm : 1 ≤ m) {s : Fin (2 * m + 1)} (hodd : Odd s.val) :
    rsBeta m s < 0 := by
  have hs0 : s.val ≠ 0 := fun h => Nat.not_odd_zero (h ▸ hodd)
  have hlt : s.val - 1 < 2 * m := by omega
  have hs_eq : s = ⟨(s.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hodd' : Odd ((s.val - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
  rw [hs_eq, rsBeta_succ_eq hm ⟨s.val - 1, hlt⟩, hodd'.neg_one_pow]
  have hc1 : (0 : ℝ) < (((4 * m).choose (2 * m) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < (((2 * m - 1).choose (s.val - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hm_pos : (0 : ℝ) < (2 * m : ℝ) := by cast_linarith [hm]
  have hpos : (0 : ℝ) < ((2 * m : ℝ) / ((2 * m + (s.val - 1) + 1 : ℕ) : ℝ)) *
      (((4 * m).choose (2 * m) : ℕ) : ℝ) * (((2 * m - 1).choose (s.val - 1) : ℕ) : ℝ) := by
    positivity
  linarith

private theorem sum_abs_rsBeta_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin (2 * m + 1), |rsBeta m s| ≤ (2 : ℝ) ^ (6 * m - 1) := by
  rw [Fin.sum_univ_succ, rsBeta_zero, abs_one]
  have hterm (k : Fin (2 * m)) :
      |rsBeta m k.succ| ≤ (((4 * m).choose (2 * m) : ℕ) : ℝ) *
        (((2 * m - 1).choose k.val : ℕ) : ℝ) := by
    have hk_eq : k.succ = ⟨k.val + 1, by omega⟩ := rfl
    rw [hk_eq, rsBeta_succ_eq hm k]
    have hfrac_le : (2 * m : ℝ) / ((2 * m + k.val + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 2 * m ≤ 2 * m + k.val + 1)
    have hfrac_nn : 0 ≤ (2 * m : ℝ) / ((2 * m + k.val + 1 : ℕ) : ℝ) := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hfrac_nn, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc ((2 * m : ℝ) / ((2 * m + k.val + 1 : ℕ) : ℝ)) *
          (((4 * m).choose (2 * m) : ℕ) : ℝ) * (((2 * m - 1).choose k.val : ℕ) : ℝ)
        ≤ 1 * (((4 * m).choose (2 * m) : ℕ) : ℝ) * (((2 * m - 1).choose k.val : ℕ) : ℝ) := by
          gcongr
      _ = _ := by ring
  have hsum_choose : ∑ k : Fin (2 * m), (((2 * m - 1).choose k.val : ℕ) : ℝ) =
      (2 : ℝ) ^ (2 * m - 1) := by
    have hnat : ∑ k : Fin (2 * m), (2 * m - 1).choose k.val = 2 ^ (2 * m - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (2 * m - 1).choose j)]
      rw [show 2 * m = (2 * m - 1) + 1 by omega]
      exact Nat.sum_range_choose (2 * m - 1)
    exact_mod_cast hnat
  have hcentral : ((4 * m).choose (2 * m) : ℕ) + 1 ≤ 2 ^ (4 * m) := by
    have hsum := Nat.sum_range_choose (4 * m)
    have hsub : ({0, 2 * m} : Finset ℕ) ⊆ range (4 * m + 1) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp only [mem_range] <;> omega
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun j => (4 * m).choose j)
    rw [hsum, sum_pair (by omega : 0 ≠ 2 * m), Nat.choose_zero_right] at hle
    omega
  have hcentral' : (((4 * m).choose (2 * m) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * m) - 1 := by
    cast_linarith [hcentral]
  calc (1 : ℝ) + ∑ k : Fin (2 * m), |rsBeta m k.succ|
      ≤ 1 + ∑ k : Fin (2 * m),
          (((4 * m).choose (2 * m) : ℕ) : ℝ) * (((2 * m - 1).choose k.val : ℕ) : ℝ) :=
        add_le_add le_rfl (sum_le_sum fun k _ => hterm k)
    _ = 1 + (((4 * m).choose (2 * m) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m - 1) := by
        rw [← mul_sum, hsum_choose]
    _ ≤ 1 + ((2 : ℝ) ^ (4 * m) - 1) * (2 : ℝ) ^ (2 * m - 1) := by gcongr
    _ = (2 : ℝ) ^ (6 * m - 1) - ((2 : ℝ) ^ (2 * m - 1) - 1) := by
        rw [sub_mul, one_mul, ← pow_add, show 4 * m + (2 * m - 1) = 6 * m - 1 by omega]
        ring
    _ ≤ (2 : ℝ) ^ (6 * m - 1) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m - 1) := one_le_pow₀ (by norm_num)
        linarith

/-! #### Explicit Bernoulli-mixture dual witness `mpDual` -/

/-- Explicit Bernoulli-mixture smooth dual witness for `mpFunc m (rsBlockCount m)`:
`mpDual m z = -2 ^ (m * R_m) * ∑_{s=0}^{2m} β_s · blockBernoulli (p_s) z`. -/
private noncomputable def mpDual (m : ℕ) (z : Fin m × Fin (rsBlockCount m) → Bool) : ℝ :=
  -((2 : ℝ) ^ (m * rsBlockCount m)) *
    ∑ s : Fin (2 * m + 1), rsBeta m s * blockBernoulli (rsBias m s) z

/-- Exact pure high degree `< m`: every Fourier coefficient of `mpDual m` on a set of size `< m`
vanishes identically. -/
private theorem fourierCoeff_mpDual_eq_zero {m : ℕ}
    {S : Finset (Fin m × Fin (rsBlockCount m))} (hS : #S < m) :
    BitString.fourierCoeff (mpDual m) S = 0 := by
  rw [BitString.fourierCoeff_eq_sum]
  have hsum : ∑ z : Fin m × Fin (rsBlockCount m) → Bool, mpDual m z * BitString.chi ℝ S z = 0 := by
    simp only [mpDual, mul_assoc, ← mul_sum]
    have hinner : ∑ z : Fin m × Fin (rsBlockCount m) → Bool,
        (∑ s : Fin (2 * m + 1), rsBeta m s * blockBernoulli (rsBias m s) z) *
          BitString.chi ℝ S z = 0 := by
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      have hterm (s : Fin (2 * m + 1)) :
          ∑ z : Fin m × Fin (rsBlockCount m) → Bool,
              rsBeta m s * (blockBernoulli (rsBias m s) z * BitString.chi ℝ S z) =
            rsBeta m s * (∏ e ∈ S, (1 - Polynomial.C (2 : ℝ) * rsBiasPoly m e.1)).eval
              (rsNode m s) := by
        rw [← mul_sum, sum_blockBernoulli_mul_chi, Polynomial.eval_prod]
        congr 1
        refine prod_congr rfl fun e _ => ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, rsBias]
      simp only [hterm]
      set P : Polynomial ℝ := ∏ e ∈ S, (1 - Polynomial.C (2 : ℝ) * rsBiasPoly m e.1)
      have hdeg : P.natDegree ≤ 2 * #S := by
        refine (Polynomial.natDegree_prod_le S _).trans ?_
        calc ∑ e ∈ S, (1 - Polynomial.C (2 : ℝ) * rsBiasPoly m e.1).natDegree
            ≤ ∑ _e ∈ S, 2 := sum_le_sum fun e _ => natDegree_one_sub_two_mul_rsBiasPoly_le m e.1
          _ = 2 * #S := by rw [sum_const, smul_eq_mul, mul_comm]
      have hP : P.degree < ((2 * m : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.2 (by omega : P.natDegree < 2 * m))
      have hvan := sum_lagrangeWeight_mul_eval_eq_zero (rsNode m)
        (rsNode_strictMono m).injective P hP
      have heq : ∑ s : Fin (2 * m + 1), rsBeta m s * P.eval (rsNode m s) =
          (rsAlpha m 0)⁻¹ *
            ∑ s : Fin (2 * m + 1), (∏ u ∈ univ.erase s, (rsNode m s - rsNode m u))⁻¹ *
              P.eval (rsNode m s) := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        simp only [rsBeta, rsAlpha]
        ring
      rw [heq, hvan, mul_zero]
    rw [hinner, mul_zero]
  rw [hsum, zero_div]

/-- Expectation `ℓ¹`-norm bound: `𝔼 |mpDual m| ≤ 2 ^ (6 m - 1)`. -/
private theorem expect_abs_mpDual_le {m : ℕ} (hm : 1 ≤ m) :
    𝔼 z : Fin m × Fin (rsBlockCount m) → Bool, |mpDual m z| ≤ (2 : ℝ) ^ (6 * m - 1) := by
  rw [expect_eq_sum_div_card, card_univ]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m * rsBlockCount m) := by positivity
  rw [div_le_iff₀ h2pos]
  calc ∑ z : Fin m × Fin (rsBlockCount m) → Bool, |mpDual m z|
      = (2 : ℝ) ^ (m * rsBlockCount m) *
          ∑ z : Fin m × Fin (rsBlockCount m) → Bool,
            |∑ s : Fin (2 * m + 1), rsBeta m s * blockBernoulli (rsBias m s) z| := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [mpDual, abs_mul, abs_neg, abs_of_pos h2pos]
    _ ≤ (2 : ℝ) ^ (m * rsBlockCount m) *
          ∑ z : Fin m × Fin (rsBlockCount m) → Bool,
            ∑ s : Fin (2 * m + 1), |rsBeta m s| * blockBernoulli (rsBias m s) z := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) h2pos.le
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s _ => ?_)
        rw [abs_mul, abs_of_nonneg (blockBernoulli_nonneg (rsBias_mem_Icc m s) z)]
    _ = (2 : ℝ) ^ (m * rsBlockCount m) * ∑ s : Fin (2 * m + 1), |rsBeta m s| := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum, sum_blockBernoulli, mul_one]
    _ ≤ (2 : ℝ) ^ (m * rsBlockCount m) * (2 : ℝ) ^ (6 * m - 1) :=
        mul_le_mul_of_nonneg_left (sum_abs_rsBeta_le hm) h2pos.le
    _ = (2 : ℝ) ^ (6 * m - 1) * (2 : ℝ) ^ (m * rsBlockCount m) := mul_comm _ _

/-- Elementary Bernoulli bound `(1 - 1 / x) ^ x ≤ 1 / 2` for every integer `x ≥ 2`. -/
private theorem one_sub_inv_pow_le_half {x : ℕ} (hx : 2 ≤ x) :
    (1 - (x : ℝ)⁻¹) ^ x ≤ 1 / 2 := by
  have hx0 : (0 : ℝ) < x := by cast_linarith [hx]
  have hx1 : (0 : ℝ) < (x : ℝ) - 1 := by cast_linarith [hx]
  have hbern : (2 : ℝ) ≤ (1 + ((x : ℝ) - 1)⁻¹) ^ x := by
    have h1 := one_add_mul_le_pow (a := ((x : ℝ) - 1)⁻¹) (by linarith [inv_pos.2 hx1]) x
    have h2 : (1 : ℝ) ≤ (x : ℝ) * ((x : ℝ) - 1)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hx1]
      linarith
    linarith
  have hmul : (1 - (x : ℝ)⁻¹) ^ x * (1 + ((x : ℝ) - 1)⁻¹) ^ x = 1 := by
    rw [← mul_pow, show (1 - (x : ℝ)⁻¹) * (1 + ((x : ℝ) - 1)⁻¹) = 1 by
      field_simp
      ring, one_pow]
  have hnn : 0 ≤ (1 - (x : ℝ)⁻¹) ^ x :=
    pow_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by cast_linarith [hx]))) x
  nlinarith

/-- Margin-deficit bound for `mpDual m`: on every `true` input `z` the margin is at least `1`, and
the average deficit over all `false` inputs is at most `(1 / 2) * 2 ^ (-m)`. -/
private theorem expect_deficit_mpDual_le {m : ℕ} (hm : 1 ≤ m) :
    𝔼 z : Fin m × Fin (rsBlockCount m) → Bool,
        max 0 (1 - BitString.signVal (mpFunc m (rsBlockCount m) z) * mpDual m z) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
  set R := rsBlockCount m with hR_def
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m * R) := by positivity
  have hsub_nn : 0 ≤ 1 - 1 / (32 * (m : ℝ) ^ 2) := by
    have : 1 / (32 * (m : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      cast_nlinarith [hm]
    linarith
  -- Pointwise normalized bound on `max 0 (1 - signVal (mpFunc m R z) * mpDual m z) / 2^(m R)`.
  have hpt (z : Fin m × Fin R → Bool) :
      max 0 (1 - BitString.signVal (mpFunc m R z) * mpDual m z) / (2 : ℝ) ^ (m * R) ≤
        (if mpFunc m R z = false then blockBernoulli (fun _ => (1 / 2 : ℝ)) z else 0) +
          ∑ s : Fin (2 * m + 1),
            if Even s.val then
              rsBeta m s * (if mpFunc m R z = false then blockBernoulli (rsBias m s) z else 0)
            else 0 := by
    cases hfz : mpFunc m R z
    · simp only [BitString.signVal_false, one_mul, ↓reduceIte, mpDual, neg_mul, sub_neg_eq_add,
        blockBernoulli_half]
      rw [div_le_iff₀ h2pos, add_mul, inv_mul_cancel₀ h2pos.ne', mul_comm _ ((2 : ℝ) ^ (m * R))]
      have hnn_even (s : Fin (2 * m + 1)) :
          0 ≤ if Even s.val then rsBeta m s * blockBernoulli (rsBias m s) z else 0 := by
        split_ifs with hev
        · exact mul_nonneg (rsBeta_pos_of_even hm hev).le
            (blockBernoulli_nonneg (rsBias_mem_Icc m s) z)
        · exact le_rfl
      refine max_le
        (add_nonneg zero_le_one (mul_nonneg h2pos.le (sum_nonneg fun s _ => hnn_even s)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) h2pos.le))
      split_ifs with hev
      · exact le_rfl
      · exact mul_nonpos_of_nonpos_of_nonneg
          (rsBeta_neg_of_odd hm (Nat.not_even_iff_odd.1 hev)).le
          (blockBernoulli_nonneg (rsBias_mem_Icc m s) z)
    · simp only [BitString.signVal_true, mpDual, neg_mul, Bool.true_eq_false, ↓reduceIte,
        mul_zero, ite_self, sum_const_zero, add_zero]
      have hterm_nn (s : Fin (2 * m + 1)) : 0 ≤ rsBeta m s * blockBernoulli (rsBias m s) z := by
        by_cases hev : Even s.val
        · exact mul_nonneg (rsBeta_pos_of_even hm hev).le
            (blockBernoulli_nonneg (rsBias_mem_Icc m s) z)
        · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hev
          rw [show s = ⟨2 * r + 1, by omega⟩ from Fin.ext hr,
            blockBernoulli_eq_zero_of_zero (r := ⟨r, by omega⟩) (rsBias_odd_zero m _) hfz, mul_zero]
      have h0 := single_le_sum (f := fun s : Fin (2 * m + 1) =>
          rsBeta m s * blockBernoulli (rsBias m s) z)
        (fun s _ => hterm_nn s) (mem_univ (0 : Fin (2 * m + 1)))
      rw [rsBeta_zero, one_mul,
        show rsBias m 0 = fun _ => (1 / 2 : ℝ) from funext (rsBias_zero m),
        blockBernoulli_half] at h0
      have hge1 : 1 ≤ (2 : ℝ) ^ (m * R) *
          ∑ s : Fin (2 * m + 1), rsBeta m s * blockBernoulli (rsBias m s) z := by
        simpa only [mul_inv_cancel₀ h2pos.ne'] using mul_le_mul_of_nonneg_left h0 h2pos.le
      exact div_nonpos_of_nonpos_of_nonneg (max_le le_rfl (by linarith)) h2pos.le
  -- Average the pointwise bound over `z` and apply `sum_blockBernoulli_false_le`.
  rw [expect_eq_sum_div_card, card_univ]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, sum_div]
  let falseMass (p : Fin m → ℝ) : ℝ :=
    ∑ z : Fin m × Fin R → Bool, if mpFunc m R z = false then blockBernoulli p z else 0
  have hsum_le :
      (∑ z : Fin m × Fin R → Bool,
          max 0 (1 - BitString.signVal (mpFunc m R z) * mpDual m z) / (2 : ℝ) ^ (m * R)) ≤
        (m : ℝ) * (1 - (1 / 2 : ℝ)) ^ R +
          (2 : ℝ) ^ (6 * m - 1) * ((m : ℝ) * (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ R) := by
    have hsplit : (∑ z : Fin m × Fin R → Bool,
          max 0 (1 - BitString.signVal (mpFunc m R z) * mpDual m z) / (2 : ℝ) ^ (m * R)) ≤
        falseMass (fun _ => (1 / 2 : ℝ)) +
          ∑ s : Fin (2 * m + 1), if Even s.val then rsBeta m s * falseMass (rsBias m s) else 0 := by
      refine (sum_le_sum fun z _ => hpt z).trans_eq ?_
      rw [sum_add_distrib, sum_comm]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      by_cases hev : Even s.val <;> simp only [hev, ↓reduceIte, mul_sum, sum_const_zero, falseMass]
    have hfalse_unif : falseMass (fun _ => (1 / 2 : ℝ)) ≤ (m : ℝ) * (1 - (1 / 2 : ℝ)) ^ R :=
      sum_blockBernoulli_false_le (by norm_num) fun _ => ⟨le_rfl, by norm_num⟩
    have heven_sum : (∑ s : Fin (2 * m + 1),
          if Even s.val then rsBeta m s * falseMass (rsBias m s) else 0) ≤
        (2 : ℝ) ^ (6 * m - 1) * ((m : ℝ) * (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ R) := by
      calc _ ≤ ∑ s : Fin (2 * m + 1),
              |rsBeta m s| * ((m : ℝ) * (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ R) :=
            sum_le_sum fun s _ => by
              split_ifs with hev
              · have hbpos := rsBeta_pos_of_even hm hev
                rw [abs_of_pos hbpos]
                exact mul_le_mul_of_nonneg_left
                  (sum_blockBernoulli_false_le (by positivity) fun i =>
                    ⟨rsBias_even_ge hm hev i, (rsBias_mem_Icc m s i).2⟩) hbpos.le
              · positivity
        _ = (∑ s : Fin (2 * m + 1), |rsBeta m s|) *
              ((m : ℝ) * (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ R) := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_rsBeta_le hm) (by positivity)
    exact hsplit.trans (add_le_add hfalse_unif heven_sum)
  refine hsum_le.trans ?_
  -- Elementary arithmetic bounds on the two terms using `R = 256 m³ = (32 m²) * (8 m)`.
  have h2m_le : 2 * m ≤ 2 ^ m := by
    have hlt := Nat.lt_two_pow_self (n := m - 1)
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    omega
  have h2m_real : (m : ℝ) ≤ (2 : ℝ) ^ m / 2 := by cast_linarith [h2m_le]
  have hterm1 : (m : ℝ) * (1 - (1 / 2 : ℝ)) ^ R ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
    have hR_ge : 2 * m + 1 ≤ R := by
      have : m ≤ m ^ 3 := by nlinarith [one_le_pow₀ hm (n := 2)]
      rw [hR_def, rsBlockCount]
      omega
    have hpow : (1 - (1 / 2 : ℝ)) ^ R ≤ ((2 : ℝ) ^ (2 * m + 1))⁻¹ := by
      rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, inv_pow,
        inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hR_ge
    calc (m : ℝ) * (1 - (1 / 2 : ℝ)) ^ R
        ≤ ((2 : ℝ) ^ m / 2) * ((2 : ℝ) ^ (2 * m + 1))⁻¹ := by gcongr
      _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          rw [pow_succ, two_mul, pow_add]
          have : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp
          ring
  have hterm2 : (2 : ℝ) ^ (6 * m - 1) * ((m : ℝ) * (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ R) ≤
      (1 / 4 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
    have hbase : (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ (32 * m ^ 2) ≤ 1 / 2 := by
      simpa only [one_div, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        one_sub_inv_pow_le_half (by nlinarith [one_le_pow₀ hm (n := 2)] : 2 ≤ 32 * m ^ 2)
    have hpow : (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ R ≤ ((2 : ℝ) ^ (8 * m))⁻¹ := by
      rw [show R = (32 * m ^ 2) * (8 * m) by rw [hR_def, rsBlockCount]; ring, pow_mul]
      calc ((1 - 1 / (32 * (m : ℝ) ^ 2)) ^ (32 * m ^ 2)) ^ (8 * m)
          ≤ (1 / 2 : ℝ) ^ (8 * m) := pow_le_pow_left₀ (pow_nonneg hsub_nn _) hbase (8 * m)
        _ = ((2 : ℝ) ^ (8 * m))⁻¹ := by rw [one_div, inv_pow]
    have h6m : (2 : ℝ) ^ (6 * m - 1) = (2 : ℝ) ^ (6 * m) / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ 6 * m)]
    calc (2 : ℝ) ^ (6 * m - 1) * ((m : ℝ) * (1 - 1 / (32 * (m : ℝ) ^ 2)) ^ R)
        ≤ (2 : ℝ) ^ (6 * m - 1) * (((2 : ℝ) ^ m / 2) * ((2 : ℝ) ^ (8 * m))⁻¹) := by gcongr
      _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          rw [h6m, show 8 * m = 6 * m + m + m by omega, pow_add, pow_add]
          have h1 : (2 : ℝ) ^ (6 * m) ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp
          ring
  linarith

/-- Flattened dual witness on `Fin (m * rsBlockCount m) → Bool` via `finProdFinEquiv`. -/
private noncomputable def mpDualFlat (m : ℕ) (z : Fin (m * rsBlockCount m) → Bool) : ℝ :=
  mpDual m (z ∘ finProdFinEquiv)

private theorem fourierCoeff_mpDualFlat_eq_zero {m : ℕ}
    {S : Finset (Fin (m * rsBlockCount m))} (hS : #S < m) :
    BitString.fourierCoeff (mpDualFlat m) S = 0 := by
  have heq := BitString.fourierCoeff_comp_arrowCongr
    (finProdFinEquiv (m := m) (n := rsBlockCount m)).symm (mpDual m) S
  have hfun : (fun y : Fin (m * rsBlockCount m) → Bool =>
      mpDual m fun j => y (finProdFinEquiv.symm.symm j)) = mpDualFlat m := rfl
  rw [hfun] at heq
  rw [heq]
  exact fourierCoeff_mpDual_eq_zero (by simpa only [card_map] using hS)

private theorem expect_abs_mpDualFlat_le {m : ℕ} (hm : 1 ≤ m) :
    𝔼 z : Fin (m * rsBlockCount m) → Bool, |mpDualFlat m z| ≤ (2 : ℝ) ^ (6 * m - 1) := by
  have heq : (𝔼 z : Fin (m * rsBlockCount m) → Bool, |mpDualFlat m z|) =
      𝔼 z : Fin m × Fin (rsBlockCount m) → Bool, |mpDual m z| :=
    Fintype.expect_equiv
      ((finProdFinEquiv (m := m) (n := rsBlockCount m)).symm.arrowCongr (Equiv.refl Bool))
      _ _ fun _ => rfl
  rw [heq]
  exact expect_abs_mpDual_le hm

private theorem expect_deficit_mpDualFlat_le {m : ℕ} (hm : 1 ≤ m) :
    𝔼 z : Fin (m * rsBlockCount m) → Bool,
        max 0 (1 - BitString.signVal (mpFlat m (rsBlockCount m) z) * mpDualFlat m z) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
  have heq : (𝔼 z : Fin (m * rsBlockCount m) → Bool,
        max 0 (1 - BitString.signVal (mpFlat m (rsBlockCount m) z) * mpDualFlat m z)) =
      𝔼 z : Fin m × Fin (rsBlockCount m) → Bool,
        max 0 (1 - BitString.signVal (mpFunc m (rsBlockCount m) z) * mpDual m z) :=
    Fintype.expect_equiv
      ((finProdFinEquiv (m := m) (n := rsBlockCount m)).symm.arrowCongr (Equiv.refl Bool))
      _ _ fun _ => rfl
  rw [heq]
  exact expect_deficit_mpDual_le hm

/-- **Exponential sign-rank lower bound for an explicit depth-3 `AC⁰` function**
(after [RazborovSherstov2010]): for every `m : ℕ`, the pattern matrix `rsMatrix m` of
`AND_m ∘ OR_{256 m³}` with constant gadget width `2 ^ 14` (on `Θ(m⁴)` bits) has sign-rank at least
`2 ^ m`. -/
theorem two_pow_le_signRank_rsMatrix (m : ℕ) :
    2 ^ m ≤ signRank (rsMatrix m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Nonempty (Fin rsGadgetWidth) := ⟨⟨0, by decide⟩⟩
    exact signRank_pos (rsMatrix 0)
  have hrob := signRank_patternFun_robust (n := m * rsBlockCount m) (k := rsGadgetWidth) (d := m)
    (by decide : 1 ≤ rsGadgetWidth) (mpFlat m (rsBlockCount m)) (mpDualFlat m) 1
    (fun S hS => fourierCoeff_mpDualFlat_eq_zero hS)
  have hsqrt_k : √((rsGadgetWidth : ℝ) ^ m) = (2 : ℝ) ^ (7 * m) := by
    have hkw : (rsGadgetWidth : ℝ) ^ m = ((2 : ℝ) ^ (7 * m)) ^ 2 := by
      simp only [rsGadgetWidth, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      congr 1
      ring
    rw [hkw, Real.sqrt_sq (by positivity)]
  have hspec : (𝔼 z, |mpDualFlat m z|) / √((rsGadgetWidth : ℝ) ^ m) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
    rw [hsqrt_k]
    calc (𝔼 z, |mpDualFlat m z|) / (2 : ℝ) ^ (7 * m)
        ≤ (2 : ℝ) ^ (6 * m - 1) / (2 : ℝ) ^ (7 * m) :=
          div_le_div_of_nonneg_right (expect_abs_mpDualFlat_le hm) (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          have h6m : (2 : ℝ) ^ (6 * m - 1) = (2 : ℝ) ^ (6 * m) / 2 := by
            rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ,
              Nat.sub_add_cancel (by omega : 1 ≤ 6 * m)]
          rw [h6m, show 7 * m = 6 * m + m by omega, pow_add]
          have h1 : (2 : ℝ) ^ (6 * m) ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp
  have hdef := expect_deficit_mpDualFlat_le hm
  have hcomb : (1 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ * (signRank (rsMatrix m) : ℝ) := by
    have hsum : (𝔼 z, |mpDualFlat m z|) / √((rsGadgetWidth : ℝ) ^ m) +
        𝔼 z, max 0 (1 - BitString.signVal (mpFlat m (rsBlockCount m) z) * mpDualFlat m z) ≤
        ((2 : ℝ) ^ m)⁻¹ := by linarith
    exact hrob.trans (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _))
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hreal : (2 : ℝ) ^ m ≤ (signRank (rsMatrix m) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hcomb h2m.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ h2m.ne', one_mul] at this
  exact_mod_cast hreal

/-- **Unbounded-error communication lower bound** (after [RazborovSherstov2010]): for every
`m : ℕ`, computing `rsMatrix m` with unbounded error requires at least `m` bits of communication. -/
theorem le_uppComplexityFun_rsMatrix (m : ℕ) :
    (m : ℕ∞) ≤ PrivateCoin.uppComplexityFun (rsMatrix m) := by
  refine le_trans ?_ (PrivateCoin.clog_signRank_le_uppComplexityFun (rsMatrix m))
  have h1 : 2 ^ m ≤ signRank (rsMatrix m) := two_pow_le_signRank_rsMatrix m
  have h2 : signRank (rsMatrix m) ≤ 2 ^ Nat.clog 2 (signRank (rsMatrix m)) :=
    Nat.le_pow_clog one_lt_two _
  have h3 : m ≤ Nat.clog 2 (signRank (rsMatrix m)) :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 (h1.trans h2)
  exact_mod_cast h3

/-! ### Bit-string encoding, depth-3 `AC⁰` circuits, `Σ₂^{cc} ⊄ UPP^{cc}`, and `THR_∞` bounds -/

section BitEncodingAndAC0

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Number of Minsky–Papert coordinates `m * 256 m³ = 256 m⁴`. -/
private abbrev rsCoordCount (m : ℕ) : ℕ :=
  m * rsBlockCount m

/-- Number of Alice input bits for parameter `m`: `m * rsBlockCount m * 2 ^ 14`. -/
@[expose] def rsAliceLen (m : ℕ) : ℕ :=
  m * rsBlockCount m * rsGadgetWidth

/-- Number of Bob input bits for parameter `m`: `m * rsBlockCount m * 15` (`14` selection bits and
`1` mask bit per coordinate). -/
@[expose] def rsBobLen (m : ℕ) : ℕ :=
  m * rsBlockCount m * 15

/-- Total bit length `rsAliceLen m + rsBobLen m` for parameter `m`. -/
abbrev rsInputLen (m : ℕ) : ℕ :=
  rsAliceLen m + rsBobLen m

private theorem rsInputLen_eq (m : ℕ) : rsInputLen m = 4198144 * m ^ 4 := by
  simp only [rsInputLen, rsAliceLen, rsBobLen, rsBlockCount, rsGadgetWidth]
  ring

private theorem rsInputLen_zero : rsInputLen 0 = 0 := by
  rw [rsInputLen_eq]
  norm_num

private theorem rsInputLen_strictMono : StrictMono rsInputLen := by
  intro a b hab
  rw [rsInputLen_eq, rsInputLen_eq]
  have : a ^ 4 < b ^ 4 := Nat.pow_lt_pow_left hab (by omega)
  omega

private theorem le_rsInputLen (m : ℕ) : m ≤ rsInputLen m := by
  rw [rsInputLen_eq]
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num
  · have h1 : 1 ≤ m ^ 3 := one_le_pow₀ (by omega)
    have h2 : m ≤ m ^ 4 := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right m h1
    omega

/-- Largest parameter `m` with `rsInputLen m ≤ n`. -/
private def rsParam (n : ℕ) : ℕ :=
  ((range (n + 1)).filter fun m => rsInputLen m ≤ n).max'
    ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos n), by rw [rsInputLen_zero]; exact Nat.zero_le n⟩⟩

private theorem rsInputLen_rsParam_le (n : ℕ) : rsInputLen (rsParam n) ≤ n := by
  unfold rsParam
  exact (mem_filter.1 (max'_mem ((range (n + 1)).filter fun m => rsInputLen m ≤ n) _)).2

private theorem le_rsParam_of_le {m n : ℕ} (h : rsInputLen m ≤ n) : m ≤ rsParam n :=
  le_max' _ m (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ((le_rsInputLen m).trans h)), h⟩)

private theorem rsParam_rsInputLen (m : ℕ) : rsParam (rsInputLen m) = m := by
  refine le_antisymm ?_ (le_rsParam_of_le le_rfl)
  by_contra hlt
  have hgt : m < rsParam (rsInputLen m) := Nat.lt_of_not_le hlt
  have := rsInputLen_strictMono hgt
  have := rsInputLen_rsParam_le (rsInputLen m)
  omega

private def bitsToFin14 (v : BitString 14) : Fin rsGadgetWidth :=
  BitString.equivFin 14 v

private theorem bitsToFin14_eq_iff (v : BitString 14) (a : Fin rsGadgetWidth) :
    bitsToFin14 v = a ↔ ∀ t : Fin 14, v t = a.val.testBit t.val := by
  let a' : Fin (2 ^ 14) := a
  change BitString.equivFin 14 v = a' ↔ ∀ t : Fin 14, v t = a'.val.testBit t.val
  rw [← (BitString.equivFin 14).eq_symm_apply, funext_iff]
  exact forall_congr' fun t => by rw [BitString.equivFin_symm_apply]

/-- Named index for a bottom conjunction term `(j, a, b)` inside one Minsky–Papert block. -/
private structure RsTermIdx (m : ℕ) where
  blockBit : Fin (rsBlockCount m)
  gadget : Fin rsGadgetWidth
  mask : Bool

private def rsTermIdxEquiv (m : ℕ) :
    Fin (rsBlockCount m * rsGadgetWidth * 2) ≃ RsTermIdx m where
  toFun r :=
    let p := finProdFinEquiv.symm r
    let q := finProdFinEquiv.symm p.1
    ⟨q.1, q.2, finTwoEquiv p.2⟩
  invFun t :=
    finProdFinEquiv (finProdFinEquiv (t.blockBit, t.gadget), finTwoEquiv.symm t.mask)
  left_inv r := by
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv t := by
    cases t
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private def rsAliceBitIdx {m : ℕ} (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) :
    Fin (rsAliceLen m) :=
  ⟨c.val * rsGadgetWidth + a.val, by
    have h1 : c.val + 1 ≤ rsCoordCount m := c.isLt
    have h2 : a.val < rsGadgetWidth := a.isLt
    calc c.val * rsGadgetWidth + a.val
        < c.val * rsGadgetWidth + rsGadgetWidth := Nat.add_lt_add_left h2 _
      _ = (c.val + 1) * rsGadgetWidth := by ring
      _ ≤ rsCoordCount m * rsGadgetWidth := Nat.mul_le_mul_right _ h1⟩

private def rsBobSelBitIdx {m : ℕ} (c : Fin (rsCoordCount m)) (t : Fin 14) :
    Fin (rsBobLen m) :=
  ⟨c.val * 15 + t.val, by
    have h1 : c.val + 1 ≤ rsCoordCount m := c.isLt
    have h2 : t.val < 14 := t.isLt
    calc c.val * 15 + t.val
        < c.val * 15 + 15 := by omega
      _ = (c.val + 1) * 15 := by ring
      _ ≤ rsCoordCount m * 15 := Nat.mul_le_mul_right _ h1⟩

private def rsBobMaskBitIdx {m : ℕ} (c : Fin (rsCoordCount m)) : Fin (rsBobLen m) :=
  ⟨c.val * 15 + 14, by
    have h1 : c.val + 1 ≤ rsCoordCount m := c.isLt
    calc c.val * 15 + 14
        < c.val * 15 + 15 := by omega
      _ = (c.val + 1) * 15 := by ring
      _ ≤ rsCoordCount m * 15 := Nat.mul_le_mul_right _ h1⟩

/-- Decode Alice's bit string of length `rsAliceLen m` into her `rsMatrix m` table. -/
private def rsDecodeAlice (m : ℕ) (x : BitString (rsAliceLen m)) :
    Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool :=
  fun c a => x (rsAliceBitIdx c a)

/-- Decode Bob's bit string of length `rsBobLen m` into his selection-and-mask pair `(V, w)`. -/
private def rsDecodeBob (m : ℕ) (y : BitString (rsBobLen m)) :
    (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool) :=
  (fun c => bitsToFin14 fun t => y (rsBobSelBitIdx c t), fun c => y (rsBobMaskBitIdx c))

/-- Right-inverse encoding of Alice's `rsMatrix m` input into `BitString (rsAliceLen m)`. -/
private def rsEncodeAlice (m : ℕ) (x : Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool) :
    BitString (rsAliceLen m) :=
  fun idx =>
    let c : Fin (rsCoordCount m) := ⟨idx.val / rsGadgetWidth, by
      have hidx : idx.val < rsCoordCount m * rsGadgetWidth := idx.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let a : Fin rsGadgetWidth := ⟨idx.val % rsGadgetWidth, Nat.mod_lt _ (by decide)⟩
    x c a

private theorem rsDecodeAlice_encode {m : ℕ}
    (x : Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool) :
    rsDecodeAlice m (rsEncodeAlice m x) = x := by
  funext c a
  have hK : 0 < rsGadgetWidth := by decide
  simp only [rsDecodeAlice, rsEncodeAlice, rsAliceBitIdx]
  have hdiv : (c.val * rsGadgetWidth + a.val) / rsGadgetWidth = c.val := by
    rw [mul_comm _ rsGadgetWidth, Nat.mul_add_div hK, Nat.div_eq_of_lt a.isLt, add_zero]
  have hmod : (c.val * rsGadgetWidth + a.val) % rsGadgetWidth = a.val := by
    rw [mul_comm _ rsGadgetWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  exact congrArg₂ x (Fin.ext hdiv) (Fin.ext hmod)

/-- Right-inverse encoding of Bob's `rsMatrix m` input into `BitString (rsBobLen m)`. -/
private def rsEncodeBob (m : ℕ)
    (vw : (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool)) :
    BitString (rsBobLen m) :=
  fun idx =>
    let c : Fin (rsCoordCount m) := ⟨idx.val / 15, by
      have hidx : idx.val < rsCoordCount m * 15 := idx.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let r := idx.val % 15
    if r = 14 then vw.2 c else (vw.1 c).val.testBit r

private theorem rsDecodeBob_encode {m : ℕ}
    (vw : (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool)) :
    rsDecodeBob m (rsEncodeBob m vw) = vw := by
  rcases vw with ⟨V, w⟩
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · simp only [rsDecodeBob]
    rw [bitsToFin14_eq_iff]
    intro t
    simp only [rsEncodeBob, rsBobSelBitIdx]
    have hdiv : (c.val * 15 + t.val) / 15 = c.val := by
      rw [mul_comm _ 15, Nat.mul_add_div (by omega : 0 < 15),
        Nat.div_eq_of_lt (by omega : t.val < 15), add_zero]
    have hmod : (c.val * 15 + t.val) % 15 = t.val := by
      rw [mul_comm _ 15, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t.val < 15)]
    have hne14 : t.val ≠ 14 := by omega
    simp only [hmod, hne14, ↓reduceIte, hdiv, Fin.eta]
  · simp only [rsDecodeBob, rsEncodeBob, rsBobMaskBitIdx]
    have hdiv : (c.val * 15 + 14) / 15 = c.val := by
      rw [mul_comm _ 15, Nat.mul_add_div (by omega : 0 < 15),
        Nat.div_eq_of_lt (by omega : 14 < 15), add_zero]
    have hmod : (c.val * 15 + 14) % 15 = 14 := by
      rw [mul_comm _ 15, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 14 < 15)]
    simp only [hmod, ↓reduceIte, hdiv, Fin.eta]

/-- The `n`-bit slice of our explicit depth-3 `AC⁰` language: uses the largest parameter
`m = rsParam n` with `rsInputLen m ≤ n` (and outputs `false` when `m = 0`). -/
def rsSlice (n : ℕ) (z : BitString n) : Bool :=
  if rsParam n = 0 then false
  else
    let m := rsParam n
    have hle : rsAliceLen m + rsBobLen m ≤ n := rsInputLen_rsParam_le n
    let x : BitString (rsAliceLen m) := fun i => z ⟨i.val, by omega⟩
    let y : BitString (rsBobLen m) := fun j => z ⟨rsAliceLen m + j.val, by omega⟩
    rsMatrix m (rsDecodeAlice m x) (rsDecodeBob m y)

/-- The explicit depth-3 `AC⁰` language `Language.ofSlices rsSlice`. -/
@[expose] def rsLang : Language Bool :=
  Language.ofSlices rsSlice

private theorem rsSlice_eq_of_rsParam_eq {n m : ℕ} (hm : rsParam n = m) (hm0 : m ≠ 0)
    (z : BitString n) :
    rsSlice n z = rsMatrix m
      (rsDecodeAlice m fun i => z ⟨i.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩)
      (rsDecodeBob m fun j => z ⟨rsAliceLen m + j.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩) := by
  subst hm
  simp only [rsSlice, hm0, ↓reduceIte]

private theorem rsSlice_append_rsInputLen {m : ℕ} (hm : 1 ≤ m)
    (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) :
    rsSlice (rsInputLen m) (Fin.append x y) =
      rsMatrix m (rsDecodeAlice m x) (rsDecodeBob m y) := by
  have h := rsSlice_eq_of_rsParam_eq (n := rsInputLen m) (m := m)
    (rsParam_rsInputLen m) (by omega) (Fin.append x y)
  refine h.trans ?_
  have hA : (fun i : Fin (rsAliceLen m) => Fin.append x y ⟨i.val, by omega⟩) = x :=
    funext fun i => Fin.append_left x y i
  have hB : (fun j : Fin (rsBobLen m) => Fin.append x y ⟨rsAliceLen m + j.val, by omega⟩) = y :=
    funext fun j => Fin.append_right x y j
  exact congrArg₂ (rsMatrix m) (congrArg (rsDecodeAlice m) hA) (congrArg (rsDecodeBob m) hB)

/-- Sign-rank lower bound on the canonical Alice/Bob split of `rsSlice (rsInputLen m)`. -/
theorem two_pow_le_signRank_rsSlice (m : ℕ) :
    2 ^ m ≤ signRank (fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
      rsSlice (rsInputLen m) (Fin.append x y)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact signRank_pos _
  refine (two_pow_le_signRank_rsMatrix m).trans ?_
  have hsub := signRank_comap_le
    (fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
      rsSlice (rsInputLen m) (Fin.append x y))
    (rsEncodeAlice m) (rsEncodeBob m)
  have heq : (fun x y => rsSlice (rsInputLen m)
      (Fin.append (rsEncodeAlice m x) (rsEncodeBob m y))) = rsMatrix m := by
    funext x y
    rw [rsSlice_append_rsInputLen hm, rsDecodeAlice_encode, rsDecodeBob_encode]
  rwa [heq] at hsub

/-! #### Explicit depth-3 `AC⁰` circuit construction for `rsSlice n` -/

/-- A single positive or negated input literal over `Unbounded.signature`. -/
private def litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) : Circuit Unbounded.signature n 1 :=
  if pos then Circuit.wiring Unbounded.signature (fun _ => idx)
  else Circuit.oneGate (σ := Unbounded.signature) .not (fun _ => idx)

private theorem eval_litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) (z : BitString n) :
    (litCircuit idx pos).eval Unbounded.interpretation z 0 = decide (z idx = pos) := by
  cases pos <;> cases h : z idx <;> simp [litCircuit, h]

private theorem size_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).size ≤ 1 := by
  cases pos <;> simp [litCircuit]

private theorem depthWith_litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).depthWith Unbounded.andOrCost = 0 := by
  cases pos
  · simp [litCircuit]
  · exact le_antisymm
      ((Circuit.depthWith_le_iff _ _).2 fun _ => by simp [litCircuit]) (Nat.zero_le _)

private theorem depth_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).depth ≤ 1 := by
  cases pos
  · simp [litCircuit]
  · simp only [litCircuit, ↓reduceIte]
    exact (Circuit.depth_le_iff _).2 fun _ => by simp

private theorem depthWith_oneGate_comp_pi_le {n k : ℕ} (op : Unbounded.Op) (h : op.arity = k)
    (cs : Fin k → Circuit Unbounded.signature n 1) {D : ℕ}
    (hcs : ∀ j, (cs j).depthWith Unbounded.andOrCost ≤ D) :
    ((Circuit.oneGate (σ := Unbounded.signature) op (Fin.cast h)).comp (Circuit.pi cs)).depthWith
      Unbounded.andOrCost ≤ Unbounded.andOrCost op + D := by
  refine (Circuit.depthWith_comp_le _ _ _).trans ?_
  rw [Circuit.depthWith_oneGate]
  exact Nat.add_le_add_left (Circuit.depthWith_pi_le _ cs hcs) _

private theorem depth_oneGate_comp_pi_le {n k : ℕ} (op : Unbounded.Op) (h : op.arity = k)
    (cs : Fin k → Circuit Unbounded.signature n 1) {D : ℕ}
    (hcs : ∀ j, (cs j).depth ≤ D) :
    ((Circuit.oneGate (σ := Unbounded.signature) op (Fin.cast h)).comp (Circuit.pi cs)).depth ≤
      1 + D := by
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_oneGate]
  exact Nat.add_le_add_left (Circuit.depth_pi_le cs hcs) 1

private theorem size_oneGate_comp_pi_le {n k : ℕ} (op : Unbounded.Op) (h : op.arity = k)
    (cs : Fin k → Circuit Unbounded.signature n 1) {B : ℕ}
    (hcs : ∀ j, (cs j).size ≤ B) :
    ((Circuit.oneGate (σ := Unbounded.signature) op (Fin.cast h)).comp (Circuit.pi cs)).size ≤
      k * B + 1 := by
  simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
  have hsum : ∑ j : Fin k, (cs j).size ≤ ∑ _j : Fin k, B := sum_le_sum fun j _ => hcs j
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Bottom-layer literal circuits testing `(V c = a) ∧ (w c = b) ∧ (x c a = !b)`. -/
private def rsTermLits {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) (b : Bool) :
    Fin 16 → Circuit Unbounded.signature n 1 := fun l =>
  if hl : l.val < 14 then
    litCircuit ⟨rsAliceLen m + (rsBobSelBitIdx c ⟨l.val, hl⟩).val,
      by have := (rsBobSelBitIdx c ⟨l.val, hl⟩).isLt; omega⟩ (a.val.testBit l.val)
  else if l.val = 14 then
    litCircuit ⟨rsAliceLen m + (rsBobMaskBitIdx c).val,
      by have := (rsBobMaskBitIdx c).isLt; omega⟩ b
  else
    litCircuit ⟨(rsAliceBitIdx c a).val, by have := (rsAliceBitIdx c a).isLt; omega⟩ (!b)

/-- Bottom-layer 16-literal conjunction circuit for `(c, a, b)`. -/
private def rsTermCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) (b : Bool) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.and 16) id).comp
    (Circuit.pi (rsTermLits hle c a b))

/-- Middle-layer OR circuit for Minsky–Papert block `i`. -/
private def rsBlockCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n) (i : Fin m) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.or (rsBlockCount m * rsGadgetWidth * 2)) id).comp
    (Circuit.pi fun r =>
      let p := rsTermIdxEquiv m r
      rsTermCircuit hle (finProdFinEquiv (i, p.blockBit)) p.gadget p.mask)

/-- Top-layer `AND ∘ OR ∘ AND` circuit computing `rsMatrix m` on the first `rsInputLen m` bits. -/
private def rsSliceCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.and m) id).comp
    (Circuit.pi (rsBlockCircuit hle))

private theorem eval_rsTermCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) (b : Bool) (z : BitString n) :
    (rsTermCircuit hle c a b).eval Unbounded.interpretation z 0 = true ↔
      (bitsToFin14 (fun t => z ⟨rsAliceLen m + (rsBobSelBitIdx c t).val,
          by have := (rsBobSelBitIdx c t).isLt; omega⟩) = a ∧
        z ⟨rsAliceLen m + (rsBobMaskBitIdx c).val,
          by have := (rsBobMaskBitIdx c).isLt; omega⟩ = b ∧
        z ⟨(rsAliceBitIdx c a).val, by have := (rsAliceBitIdx c a).isLt; omega⟩ = !b) := by
  simp only [rsTermCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_and,
    Circuit.eval_pi, id, decide_eq_true_eq, bitsToFin14_eq_iff]
  refine ⟨fun hall => ⟨fun t => ?_, ?_, ?_⟩, fun ⟨hV, hw, hx⟩ l => ?_⟩
  · simpa only [rsTermLits, t.isLt, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq] using
      hall ⟨t.val, by omega⟩
  · simpa only [rsTermLits, show ¬ (14 < 14) by omega, ↓reduceDIte, ↓reduceIte,
      eval_litCircuit, decide_eq_true_eq] using hall ⟨14, by omega⟩
  · simpa only [rsTermLits, show ¬ (15 < 14) by omega, show (15 : ℕ) ≠ 14 by omega,
      ↓reduceDIte, ↓reduceIte, eval_litCircuit, decide_eq_true_eq] using hall ⟨15, by omega⟩
  · simp only [rsTermLits]
    split_ifs with hl h14 <;> rw [eval_litCircuit, decide_eq_true_eq]
    · exact hV ⟨l.val, hl⟩
    · exact hw
    · exact hx

private theorem eval_rsBlockCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (i : Fin m) (z : BitString n) :
    (rsBlockCircuit hle i).eval Unbounded.interpretation z 0 = true ↔
      ∃ j : Fin (rsBlockCount m),
        xor (z ⟨(rsAliceBitIdx (finProdFinEquiv (i, j))
          (bitsToFin14 fun t => z ⟨rsAliceLen m + (rsBobSelBitIdx (finProdFinEquiv (i, j)) t).val,
            by have := (rsBobSelBitIdx (finProdFinEquiv (i, j)) t).isLt; omega⟩)).val,
          lt_of_lt_of_le (Fin.isLt _) (by omega)⟩)
          (z ⟨rsAliceLen m + (rsBobMaskBitIdx (finProdFinEquiv (i, j))).val,
            by have := (rsBobMaskBitIdx (finProdFinEquiv (i, j))).isLt; omega⟩) = true := by
  simp only [rsBlockCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_or,
    Circuit.eval_pi, id, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hV, hw, hx⟩ := (eval_rsTermCircuit hle _ _ _ z).1 hr
    refine ⟨(rsTermIdxEquiv m r).blockBit, ?_⟩
    rw [hV, hw, hx]
    cases (rsTermIdxEquiv m r).mask <;> decide
  · rintro ⟨j, hj⟩
    set c := finProdFinEquiv (i, j)
    set a := bitsToFin14 fun t => z ⟨rsAliceLen m + (rsBobSelBitIdx c t).val,
      by have := (rsBobSelBitIdx c t).isLt; omega⟩
    set b := z ⟨rsAliceLen m + (rsBobMaskBitIdx c).val, by have := (rsBobMaskBitIdx c).isLt; omega⟩
    refine ⟨(rsTermIdxEquiv m).symm ⟨j, a, b⟩, ?_⟩
    rw [Equiv.apply_symm_apply, eval_rsTermCircuit]
    refine ⟨rfl, rfl, ?_⟩
    change xor (z ⟨(rsAliceBitIdx c a).val, by have := (rsAliceBitIdx c a).isLt; omega⟩) b = true
      at hj
    cases hb : b <;> cases hx : z ⟨(rsAliceBitIdx c a).val,
      by have := (rsAliceBitIdx c a).isLt; omega⟩ <;> simp_all

private theorem depthWith_rsSliceCircuit_le {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n) :
    (rsSliceCircuit hle).depthWith Unbounded.andOrCost ≤ 3 := by
  have hterm (c a b) : (rsTermCircuit hle c a b).depthWith Unbounded.andOrCost ≤ 1 :=
    (depthWith_oneGate_comp_pi_le (.and 16) rfl (rsTermLits hle c a b) fun l => by
      simp only [rsTermLits]
      split_ifs <;> exact (depthWith_litCircuit _ _).le).trans (by simp)
  have hblock (i : Fin m) : (rsBlockCircuit hle i).depthWith Unbounded.andOrCost ≤ 2 :=
    (depthWith_oneGate_comp_pi_le (.or _) rfl _ fun r => hterm _ _ _).trans (by simp)
  exact (depthWith_oneGate_comp_pi_le (.and m) rfl _ hblock).trans (by simp)

private theorem depth_rsSliceCircuit_le {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n) :
    (rsSliceCircuit hle).depth ≤ 4 := by
  have hterm (c a b) : (rsTermCircuit hle c a b).depth ≤ 2 :=
    (depth_oneGate_comp_pi_le (.and 16) rfl (rsTermLits hle c a b) fun l => by
      simp only [rsTermLits]
      split_ifs <;> exact depth_litCircuit_le _ _).trans (by omega)
  have hblock (i : Fin m) : (rsBlockCircuit hle i).depth ≤ 3 :=
    (depth_oneGate_comp_pi_le (.or _) rfl _ fun r => hterm _ _ _).trans (by omega)
  exact (depth_oneGate_comp_pi_le (.and m) rfl _ hblock).trans (by omega)

private theorem size_rsSliceCircuit_le {n m : ℕ} (hm : 1 ≤ m)
    (hle : rsAliceLen m + rsBobLen m ≤ n) :
    (rsSliceCircuit hle).size ≤ 35 * n + 1 := by
  have hterm (c a b) : (rsTermCircuit hle c a b).size ≤ 17 :=
    (size_oneGate_comp_pi_le (.and 16) rfl (rsTermLits hle c a b) fun l => by
      simp only [rsTermLits]
      split_ifs <;> exact size_litCircuit_le _ _).trans (by decide)
  have hblock (i : Fin m) :
      (rsBlockCircuit hle i).size ≤ 34 * (rsBlockCount m * rsGadgetWidth) + 1 :=
    (size_oneGate_comp_pi_le (.or _) rfl _ fun r => hterm _ _ _).trans_eq (by ring)
  have hC : (rsSliceCircuit hle).size ≤ m * (34 * (rsBlockCount m * rsGadgetWidth) + 1) + 1 :=
    size_oneGate_comp_pi_le (.and m) rfl (rsBlockCircuit hle) hblock
  have h1 : m ≤ rsAliceLen m := by
    have : 1 ≤ rsBlockCount m * rsGadgetWidth := by
      have : 1 ≤ m ^ 3 := one_le_pow₀ hm
      rw [rsBlockCount, rsGadgetWidth]
      omega
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * (rsBlockCount m * rsGadgetWidth) := Nat.mul_le_mul_left m this
      _ = rsAliceLen m := by rw [rsAliceLen, mul_assoc]
  have hmul : m * (34 * (rsBlockCount m * rsGadgetWidth) + 1) ≤ 35 * rsAliceLen m := by
    rw [show m * (34 * (rsBlockCount m * rsGadgetWidth) + 1) = 34 * rsAliceLen m + m by
      rw [rsAliceLen]
      ring]
    omega
  omega

/-- **Explicit linear-size depth-3 `AC⁰` circuit for `rsSlice n`**: for every `n`, `rsSlice n` is
computed by an `AND ∘ OR ∘ AND` circuit over `Unbounded.signature` of AND/OR depth at most `3`,
total depth (counting negations) at most `4`, and size at most `35 * n + 1`. -/
theorem exists_depth_three_circuit_rsSlice (n : ℕ) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (rsSlice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 35 * n + 1 := by
  by_cases hm0 : rsParam n = 0
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun z => funext fun o => ?_,
      ?_, ?_, ?_⟩
    · rw [Unbounded.eval_constCircuit]
      simp only [Circuits.single_apply, rsSlice, hm0, ↓reduceIte]
    · simp only [Unbounded.constCircuit, Circuit.mapOp_id, Circuit.depthWith_oneGate,
        Unbounded.andOrCost_or]
      omega
    · exact (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) false).trans (by omega)
    · rw [Unbounded.size_constCircuit]
      omega
  · set m := rsParam n with hm_def
    have hle : rsInputLen m ≤ n := rsInputLen_rsParam_le n
    refine ⟨rsSliceCircuit hle, fun z => funext fun o => ?_, depthWith_rsSliceCircuit_le hle,
      depth_rsSliceCircuit_le hle, size_rsSliceCircuit_le (by omega) hle⟩
    rw [Subsingleton.elim o 0, Circuits.single_apply, Bool.eq_iff_iff,
      rsSlice_eq_of_rsParam_eq hm_def.symm hm0]
    simp only [rsSliceCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
      Unbounded.interpretation_and, Circuit.eval_pi, id, decide_eq_true_eq, eval_rsBlockCircuit,
      rsMatrix, patternFun, mpFlat, mpFunc]
    rfl

/-- **The explicit Razborov–Sherstov language lies in `AC⁰`** (computed by linear-size depth-3
`AND ∘ OR ∘ AND` circuits). -/
theorem rsLang_mem_AC0 : rsLang ∈ AC0 := by
  refine ConstDepth.mem_iff.2 ⟨4, fun n => 35 * n + 1, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hcomp, _, hdepth, hsize⟩ := exists_depth_three_circuit_rsSlice n
  refine ⟨C, ?_, hdepth, hsize⟩
  simpa only [rsLang, Language.slice_ofSlices] using hcomp

end BitEncodingAndAC0

/-! ### `Σ₂^{cc} ⊄ UPP^{cc}` -/

section Sigma2VsUPP

/-- A Boolean function `f : X → Y → Bool` has a `Σ₂` communication protocol of cost `c` when there
exist `k₁ + k₂ ≤ c` and a family `g : BitString k₁ → X → Y → Bool` such that `f x y = true` iff
`∃ u, g u x y = true`, where every `g u` has co-nondeterministic communication complexity at most
`k₂` [GoosPitassiWatson2018Landscape]. -/
@[expose] def HasSigma2Protocol {X Y : Type*} (f : X → Y → Bool) (c : ℕ) : Prop :=
  ∃ (k₁ k₂ : ℕ), k₁ + k₂ ≤ c ∧ ∃ g : BitString k₁ → X → Y → Bool,
    (∀ x y, f x y = true ↔ ∃ u : BitString k₁, g u x y = true) ∧
    ∀ u : BitString k₁, Nondeterministic.ecomplexityFun false (g u) Set.univ Set.univ ≤ k₂

/-- The `Σ₂` communication complexity of a Boolean function `f`. -/
noncomputable def sigma2ComplexityFun {X Y : Type*} (f : X → Y → Bool) : ℕ∞ :=
  ⨅ c : {c : ℕ // HasSigma2Protocol f c}, (c.val : ℕ∞)

/-- Lower bounds on `sigma2ComplexityFun f` are lower bounds on the cost of every `Σ₂` protocol. -/
theorem le_sigma2ComplexityFun_iff {X Y : Type*} {f : X → Y → Bool} {c : ℕ∞} :
    c ≤ sigma2ComplexityFun f ↔ ∀ k : ℕ, HasSigma2Protocol f k → c ≤ k :=
  ENat.le_iInf_subtype_natCast_iff (d := id)

/-- `sigma2ComplexityFun f ≤ c` holds iff `f` admits a `Σ₂` communication protocol of cost `c`. -/
theorem sigma2ComplexityFun_le_iff {X Y : Type*} {f : X → Y → Bool} {c : ℕ} :
    sigma2ComplexityFun f ≤ c ↔ HasSigma2Protocol f c :=
  (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans
    ⟨fun ⟨_, ⟨k₁, k₂, hk, g, hiff, hcov⟩, hle⟩ => ⟨k₁, k₂, hk.trans hle, g, hiff, hcov⟩,
      fun h => ⟨c, h, le_rfl⟩⟩

theorem sigma2ComplexityFun_le {X Y : Type*} {f : X → Y → Bool} {c : ℕ}
    (h : HasSigma2Protocol f c) : sigma2ComplexityFun f ≤ c :=
  sigma2ComplexityFun_le_iff.2 h

/-- The communication complexity class `Σ₂^{cc}` of families of two-party Boolean functions
computable with `Σ₂` communication cost polylogarithmic in the input length `n`. -/
@[expose] def Sigma2CC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ n, sigma2ComplexityFun (F n) ≤ (p (Nat.clog 2 n + 1) : ℕ∞)}

/-- The communication complexity class `UPP^{cc}` of families of two-party Boolean functions
computable with unbounded-error private-coin communication cost polylogarithmic in `n`. -/
@[expose] def UPPCC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ n, PrivateCoin.uppComplexityFun (F n) ≤ (p (Nat.clog 2 n + 1) : ℕ∞)}

/-- Checked non-vacuity witness for `UPPCC`: two-party equality on `n`-bit strings has
unbounded-error communication complexity at most `3` for every `n`. -/
theorem equality_mem_UPPCC : (fun n (x y : BitString n) => equality x y) ∈ UPPCC :=
  ⟨fun _ => 3, by fun_prop, fun _ => PrivateCoin.uppComplexityFun_equality_le_three⟩

/-- `!rsMatrix m` has `Σ₂` communication cost at most
`⌈log₂ m⌉ + ⌈log₂ (2 * 2 ^ 14 * 256 m³)⌉ = O(log m)`. -/
theorem hasSigma2Protocol_not_rsMatrix (m : ℕ) :
    HasSigma2Protocol (fun x y => !rsMatrix m x y)
      (Nat.clog 2 m + Nat.clog 2 (rsBlockCount m * rsGadgetWidth * 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, 0, Nat.zero_le _, fun _ _ _ => false, fun x y => ?_, fun _ => ?_⟩
    · simp only [rsMatrix, patternFun, mpFlat, mpFunc, IsEmpty.forall_iff, decide_true,
        Bool.not_true, Bool.false_eq_true, exists_const]
    · exact Nondeterministic.ecomplexity_le_iff.2 ⟨fun _ => (Set.univ, Set.univ),
        Nondeterministic.isCover_fun_iff.2 ⟨fun _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ _ => ⟨fun i => i.elim0, trivial, trivial⟩⟩⟩
  set k₁ := Nat.clog 2 m
  set k₂ := Nat.clog 2 (rsBlockCount m * rsGadgetWidth * 2)
  have hk₁ : m ≤ 2 ^ k₁ := Nat.le_pow_clog one_lt_two m
  let decodeU (u : BitString k₁) : Fin m :=
    if h : (BitString.equivFin k₁ u).val < m then ⟨(BitString.equivFin k₁ u).val, h⟩ else ⟨0, hm⟩
  let g (u : BitString k₁) (x : Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool)
      (vw : (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool)) : Bool :=
    decide (∀ j : Fin (rsBlockCount m),
      patternProj x vw (finProdFinEquiv (decodeU u, j)) = false)
  refine ⟨k₁, k₂, le_rfl, g, fun x vw => ?_, fun u => ?_⟩
  · simp only [rsMatrix, patternFun, mpFlat, mpFunc, Function.comp_apply, Bool.not_eq_true',
      decide_eq_false_iff_not, not_forall, not_exists, g, decide_eq_true_eq]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨u, hu⟩ => ⟨decodeU u, fun j => by rw [hu j]; decide⟩⟩
    let u : BitString k₁ := (BitString.equivFin k₁).symm ⟨i.val, lt_of_lt_of_le i.isLt hk₁⟩
    refine ⟨u, fun j => ?_⟩
    have hdec : decodeU u = i := by
      simp only [decodeU, u, Equiv.apply_symm_apply, i.isLt, ↓reduceDIte, Fin.eta]
    exact hdec ▸ Bool.eq_false_iff.2 (hi j)
  · refine Nondeterministic.ecomplexity_le_clog ?_
    let C (r : Fin (rsBlockCount m * rsGadgetWidth * 2)) :
        Set (Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool) ×
          Set ((Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool)) :=
      let p := rsTermIdxEquiv m r
      let c := finProdFinEquiv (decodeU u, p.blockBit)
      ({x | x c p.gadget = !p.mask}, {vw | vw.1 c = p.gadget ∧ vw.2 c = p.mask})
    have hC : Nondeterministic.IsCover false (fun x vw b => g u x vw = b) Set.univ Set.univ C := by
      refine Nondeterministic.isCover_fun_iff.2 ⟨fun r x _ hx vw _ hvw => ?_,
        fun x _ vw _ hgf => ?_⟩
      · simp only [C, Set.mem_ofPred_eq] at hx hvw
        simp only [g, decide_eq_false_iff_not, not_forall]
        refine ⟨(rsTermIdxEquiv m r).blockBit, ?_⟩
        simp only [patternProj, hvw.1, hvw.2, hx]
        cases (rsTermIdxEquiv m r).mask <;> decide
      · simp only [g, decide_eq_false_iff_not, not_forall] at hgf
        obtain ⟨j, hj⟩ := hgf
        set c := finProdFinEquiv (decodeU u, j)
        refine ⟨(rsTermIdxEquiv m).symm ⟨j, vw.1 c, vw.2 c⟩, ?_, ?_⟩
        · simp only [C, Equiv.apply_symm_apply, Set.mem_ofPred_eq]
          simp only [patternProj] at hj
          cases hb : vw.2 c <;> cases hx : x c (vw.1 c) <;> simp_all [c]
        · simp only [C, Equiv.apply_symm_apply, Set.mem_ofPred_eq]
          exact ⟨rfl, rfl⟩
    simpa only [Fintype.card_fin] using hC.coverNumber_le

/-- The padded two-party communication family on `BitString n × BitString n` separating `Σ₂^{cc}`
from `UPP^{cc}`. -/
def rsCommFamily (n : ℕ) (x y : BitString n) : Bool :=
  if rsParam n = 0 then false
  else
    let m := rsParam n
    have hle : rsAliceLen m + rsBobLen m ≤ n := rsInputLen_rsParam_le n
    !rsMatrix m
      (rsDecodeAlice m fun i => x ⟨i.val, by omega⟩)
      (rsDecodeBob m fun j => y ⟨j.val, by omega⟩)

private theorem rsCommFamily_eq_of_rsParam_eq {n m : ℕ} (hm : rsParam n = m) (hm0 : m ≠ 0)
    (x y : BitString n) :
    rsCommFamily n x y = !rsMatrix m
      (rsDecodeAlice m fun i => x ⟨i.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩)
      (rsDecodeBob m fun j => y ⟨j.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩) := by
  subst hm
  simp only [rsCommFamily, hm0, ↓reduceIte]

/-- `rsCommFamily ∈ Σ₂^{cc}` (with `O(log n)` cost). -/
theorem rsCommFamily_mem_Sigma2CC : rsCommFamily ∈ Sigma2CC := by
  refine ⟨fun l => 4 * l + 30, by fun_prop, fun n => ?_⟩
  by_cases hm0 : rsParam n = 0
  · refine (sigma2ComplexityFun_le (c := 0) ?_).trans (by exact_mod_cast Nat.zero_le _)
    refine ⟨0, 0, le_rfl, fun _ _ _ => false, fun x y => by simp [rsCommFamily, hm0], fun _ => ?_⟩
    refine Nondeterministic.ecomplexity_le_iff.2 ⟨fun _ => (Set.univ, Set.univ), ?_⟩
    exact Nondeterministic.isCover_fun_iff.2 ⟨fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => ⟨fun i => i.elim0, trivial, trivial⟩⟩
  · set m := rsParam n with hm_def
    have hle : rsAliceLen m + rsBobLen m ≤ n := rsInputLen_rsParam_le n
    obtain ⟨k₁, k₂, hk, g, hg_iff, hg_cov⟩ := hasSigma2Protocol_not_rsMatrix m
    have hprot : HasSigma2Protocol (rsCommFamily n) (k₁ + k₂) := by
      let fA (x : BitString n) := rsDecodeAlice m fun i => x ⟨i.val, by omega⟩
      let fB (y : BitString n) := rsDecodeBob m fun j => y ⟨j.val, by omega⟩
      refine ⟨k₁, k₂, le_rfl, fun u x y => g u (fA x) (fB y), fun x y => ?_, fun u => ?_⟩
      · rw [rsCommFamily_eq_of_rsParam_eq hm_def.symm hm0]
        exact hg_iff (fA x) (fB y)
      · refine Nondeterministic.ecomplexity_le_iff.2 ?_
        obtain ⟨C, hC⟩ := Nondeterministic.ecomplexity_le_iff.1 (hg_cov u)
        refine ⟨fun v => (fA ⁻¹' (C v).1, fB ⁻¹' (C v).2),
          Nondeterministic.isCover_fun_iff.2 ⟨fun v x _ hx y _ hy =>
            (Nondeterministic.isCover_fun_iff.1 hC).1 v (fA x) trivial hx (fB y) trivial hy,
            fun x _ y _ hgf => (Nondeterministic.isCover_fun_iff.1 hC).2 (fA x) trivial
              (fB y) trivial hgf⟩⟩
    refine (sigma2ComplexityFun_le hprot).trans ?_
    have hm_le_n : m ≤ n := (le_rsInputLen m).trans hle
    have hclog1 : Nat.clog 2 m ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hm_le_n
    have hprod_le : rsBlockCount m * rsGadgetWidth * 2 ≤ 2 ^ 23 * n ^ 3 := by
      have hm3 : m ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm_le_n 3
      rw [rsBlockCount, rsGadgetWidth]
      omega
    have hclog2 : Nat.clog 2 (rsBlockCount m * rsGadgetWidth * 2) ≤ 3 * Nat.clog 2 n + 23 := by
      refine Nat.clog_le_of_le_pow ?_
      have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
      calc rsBlockCount m * rsGadgetWidth * 2
          ≤ 2 ^ 23 * n ^ 3 := hprod_le
        _ ≤ 2 ^ 23 * (2 ^ Nat.clog 2 n) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3)
        _ = 2 ^ (3 * Nat.clog 2 n + 23) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
    exact_mod_cast (by omega : k₁ + k₂ ≤ 4 * (Nat.clog 2 n + 1) + 30)

/-- `rsCommFamily ∉ UPP^{cc}`: unbounded-error complexity is `Ω(n^{1/4})`, beating every
polylogarithmic bound. -/
theorem rsCommFamily_notMem_UPPCC : rsCommFamily ∉ UPPCC := by
  rintro ⟨p, hp, hbound⟩
  obtain ⟨d, hd⟩ := hp
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hd
  let M : ℕ := ((range N₀).sup p) + 1
  have hp_le (t : ℕ) : p t ≤ M + t ^ d := by
    by_cases ht : N₀ ≤ t
    · exact (hN₀ t ht).trans (Nat.le_add_left _ _)
    · have hmem : t ∈ range N₀ := mem_range.2 (Nat.lt_of_not_le ht)
      exact (le_sup hmem).trans (by omega)
  have hpoly : PolynomiallyBounded fun k : ℕ => M + (4 * k + 24) ^ d := by fun_prop
  obtain ⟨k, hk_lt⟩ := hpoly.eventually_lt_two_pow.exists
  set m := 2 ^ k
  have hm : 1 ≤ m := Nat.one_le_two_pow
  set n := rsInputLen m
  have hn_le : n ≤ 2 ^ (4 * k + 23) := by
    rw [show n = 4198144 * m ^ 4 from rsInputLen_eq m]
    have h4 : m ^ 4 = 2 ^ (4 * k) := by
      simp only [m, ← pow_mul]
      congr 1
      ring
    rw [h4, pow_add, mul_comm (2 ^ (4 * k))]
    exact Nat.mul_le_mul_right _ (by decide : 4198144 ≤ 2 ^ 23)
  have hclog_le : Nat.clog 2 n + 1 ≤ 4 * k + 24 := by
    have := Nat.clog_le_of_le_pow hn_le
    omega
  have hupp_lb : (m : ℕ∞) ≤ PrivateCoin.uppComplexityFun (rsCommFamily n) := by
    have hnot : signRank (fun x y => !rsMatrix m x y) = signRank (rsMatrix m) :=
      signRank_not (rsMatrix m)
    have hlb_not : (m : ℕ∞) ≤ PrivateCoin.uppComplexityFun (fun x y => !rsMatrix m x y) := by
      refine le_trans ?_ (PrivateCoin.clog_signRank_le_uppComplexityFun _)
      rw [hnot]
      have hs := two_pow_le_signRank_rsMatrix m
      have hc := Nat.le_pow_clog one_lt_two (signRank (rsMatrix m))
      exact_mod_cast (Nat.pow_le_pow_iff_right one_lt_two).1 (hs.trans hc)
    refine hlb_not.trans ?_
    have hle : rsAliceLen m + rsBobLen m ≤ n := le_rfl
    let embA (x : Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool) : BitString n :=
      fun i => if hi : i.val < rsAliceLen m then rsEncodeAlice m x ⟨i.val, hi⟩ else false
    let embB (y : (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool)) :
        BitString n :=
      fun j => if hj : j.val < rsBobLen m then rsEncodeBob m y ⟨j.val, hj⟩ else false
    have hcomap := PrivateCoin.uppComplexityFun_comap_le (rsCommFamily n) embA embB
    have heq : (fun x y => rsCommFamily n (embA x) (embB y)) = fun x y => !rsMatrix m x y := by
      funext x y
      rw [rsCommFamily_eq_of_rsParam_eq (rsParam_rsInputLen m) (by omega)]
      have hA : (fun i : Fin (rsAliceLen m) => embA x ⟨i.val, by omega⟩) = rsEncodeAlice m x := by
        funext i
        simp only [embA, i.isLt, ↓reduceDIte]
      have hB : (fun j : Fin (rsBobLen m) => embB y ⟨j.val, by omega⟩) = rsEncodeBob m y := by
        funext j
        simp only [embB, j.isLt, ↓reduceDIte]
      rw [hA, hB, rsDecodeAlice_encode, rsDecodeBob_encode]
    rwa [heq] at hcomap
  have hupp_ub : PrivateCoin.uppComplexityFun (rsCommFamily n) ≤ (M + (4 * k + 24) ^ d : ℕ) := by
    refine (hbound n).trans ?_
    exact_mod_cast (hp_le _).trans (Nat.add_le_add_left (Nat.pow_le_pow_left hclog_le d) M)
  have hle_nat : m ≤ M + (4 * k + 24) ^ d := by exact_mod_cast hupp_lb.trans hupp_ub
  omega

/-- **Unconditional separation `Σ₂^{cc} ⊄ UPP^{cc}`** [RazborovSherstov2010]. -/
theorem Sigma2CC_not_subset_UPPCC : ¬ Sigma2CC ⊆ UPPCC :=
  fun h => rsCommFamily_notMem_UPPCC (h rsCommFamily_mem_Sigma2CC)

end Sigma2VsUPP

/-! ### Exponential lower bounds for `THR_∞ ∘ SYM`, `THR_∞ ∘ THR_{poly}`, and `THR_∞ ∘ AND` -/

section DepthTwoRealThresholdLowerBounds

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.WeightedThreshold

private theorem polynomiallyBounded_rsInputLen : PolynomiallyBounded rsInputLen := by
  have : rsInputLen = fun m => 4198144 * m ^ 4 := funext rsInputLen_eq
  rw [this]
  fun_prop

private theorem mem_rsLang_ofFn {n : ℕ} (z : BitString n) :
    List.ofFn z ∈ rsLang ↔ rsSlice n z = true := by
  rw [← Language.slice_ofSlices rsSlice n, ← rsLang]
  simp [Language.slice]

/-- **Exponential `THR_∞ ∘ SYM` lower bound on `rsSlice`:** for every `m : ℕ`, any canonical
`WeightedThreshold.ThrOfSymGate (rsInputLen m)` computing `rsSlice (rsInputLen m)` satisfies
`2 ^ m ≤ 1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)`. -/
theorem two_pow_le_thrOfSym_rsSlice {m : ℕ}
    (C : WeightedThreshold.ThrOfSymGate (rsInputLen m))
    (h : ∀ z : BitString (rsInputLen m), C.eval z = rsSlice (rsInputLen m) z) :
    2 ^ m ≤ 1 + C.gateCount * (C.maxBottomFanIn / 2 + 1) := by
  have heq : (fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
        rsSlice (rsInputLen m) (Fin.append x y)) =
      fun x y => C.eval (Fin.append x y) := funext fun x => funext fun y => (h _).symm
  exact (two_pow_le_signRank_rsSlice m).trans
    (heq ▸ WeightedThreshold.signRank_le_one_add_mul_thrOfSym C)

/-- **Exponential `THR_∞ ∘ THR_W` lower bound on `rsSlice`:** for every `m : ℕ`, any canonical
`WeightedThreshold.ThrOfPolyThrGate (rsInputLen m)` computing `rsSlice (rsInputLen m)` satisfies
`2 ^ m ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`. -/
theorem two_pow_le_thrOfPolyThr_rsSlice {m : ℕ}
    (C : WeightedThreshold.ThrOfPolyThrGate (rsInputLen m))
    (h : ∀ z : BitString (rsInputLen m), C.eval z = rsSlice (rsInputLen m) z) :
    2 ^ m ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1) := by
  have heq : (fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
        rsSlice (rsInputLen m) (Fin.append x y)) =
      fun x y => C.eval (Fin.append x y) := funext fun x => funext fun y => (h _).symm
  exact (two_pow_le_signRank_rsSlice m).trans
    (heq ▸ WeightedThreshold.signRank_le_one_add_mul_thrOfPolyThr C)

private theorem forall_fin_add_iff {m₁ m₂ : ℕ} (P : Fin (m₁ + m₂) → Prop) :
    (∀ c, P c) ↔ (∀ a : Fin m₁, P (Fin.castAdd m₂ a)) ∧ (∀ b : Fin m₂, P (Fin.natAdd m₁ b)) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨h1, h2⟩ => Fin.addCases h1 h2⟩

private theorem rank_communicationMatrix_literalTermEval_le_one {m₁ m₂ : ℕ}
    (P N : Finset (Fin (m₁ + m₂))) :
    (communicationMatrix ℝ fun (x : BitString m₁) (y : BitString m₂) =>
      literalTermEval P N (Fin.append x y)).rank ≤ 1 := by
  classical
  let pL (x : BitString m₁) : Prop :=
    (∀ a : Fin m₁, Fin.castAdd m₂ a ∈ P → x a = true) ∧
    (∀ a : Fin m₁, Fin.castAdd m₂ a ∈ N → x a = false)
  let pR (y : BitString m₂) : Prop :=
    (∀ b : Fin m₂, Fin.natAdd m₁ b ∈ P → y b = true) ∧
    (∀ b : Fin m₂, Fin.natAdd m₁ b ∈ N → y b = false)
  have hmat : communicationMatrix ℝ (fun (x : BitString m₁) (y : BitString m₂) =>
        literalTermEval P N (Fin.append x y)) =
      Matrix.vecMulVec (fun x => if pL x then (1 : ℝ) else 0)
        (fun y => if pR y then (1 : ℝ) else 0) := by
    ext x y
    have hiff : ((∀ c ∈ P, Fin.append x y c = true) ∧ (∀ c ∈ N, Fin.append x y c = false)) ↔
        pL x ∧ pR y := by
      simp only [forall_fin_add_iff, Fin.append_left, Fin.append_right, pL, pR]
      tauto
    simp only [communicationMatrix_apply, Matrix.vecMulVec_apply, literalTermEval,
      decide_eq_true_eq, hiff]
    by_cases hL : pL x <;> by_cases hR : pR y <;> simp [hL, hR]
  rw [hmat]
  exact Matrix.rank_vecMulVec_le _ _

/-- **Exponential `THR_∞ ∘ AND` lower bound on `rsSlice`:** for every `m : ℕ`, any
`WeightedThreshold.ThrOfAndGate (rsInputLen m)` computing `rsSlice (rsInputLen m)` satisfies
`2 ^ m ≤ 1 + C.termCount`. -/
theorem two_pow_le_thrOfAnd_rsSlice {m : ℕ}
    (C : WeightedThreshold.ThrOfAndGate (rsInputLen m))
    (h : ∀ z : BitString (rsInputLen m), C.eval z = rsSlice (rsInputLen m) z) :
    2 ^ m ≤ 1 + C.termCount := by
  refine (two_pow_le_signRank_rsSlice m).trans ?_
  have heq : (fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
        rsSlice (rsInputLen m) (Fin.append x y)) =
      fun x y => C.eval (Fin.append x y) := funext fun x => funext fun y => (h _).symm
  rw [heq]
  refine (WeightedThreshold.signRank_le_of_realThreshold C.weight C.threshold
    (fun r (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
      literalTermEval (C.posLits r) (C.negLits r) (Fin.append x y))).trans
    (Nat.add_le_add_left ?_ 1)
  calc ∑ r : Fin C.termCount,
        (communicationMatrix ℝ fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
          literalTermEval (C.posLits r) (C.negLits r) (Fin.append x y)).rank
      ≤ ∑ _r : Fin C.termCount, 1 :=
        sum_le_sum fun r _ => rank_communicationMatrix_literalTermEval_le_one _ _
    _ = C.termCount := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **`rsLang ∉ WeightedThreshold.ThrOfSymClass`**: no polynomial-size, polynomial-fan-in
`THR_∞ ∘ SYM` circuit family (even with unrestricted real top weights and threshold) decides
`rsLang`. -/
theorem rsLang_notMem_thrOfSymClass :
    (rsLang : Set (List Bool)) ∉ WeightedThreshold.ThrOfSymClass := by
  rintro ⟨s, hs, hC⟩
  have h1 : PolynomiallyBounded fun m => s (rsInputLen m) :=
    hs.comp polynomiallyBounded_rsInputLen
  have hdiv : PolynomiallyBounded fun m => s (rsInputLen m) / 2 :=
    h1.mono (Filter.Eventually.of_forall fun m => Nat.div_le_self _ 2)
  have hpoly : PolynomiallyBounded fun m => 1 + s (rsInputLen m) * (s (rsInputLen m) / 2 + 1) :=
    (PolynomiallyBounded.const 1).add (h1.mul (hdiv.add (PolynomiallyBounded.const 1)))
  obtain ⟨m, hlt⟩ := hpoly.eventually_lt_two_pow.exists
  obtain ⟨C, hg, hfan, heval⟩ := hC (rsInputLen m)
  have hcomp : ∀ z : BitString (rsInputLen m), C.eval z = rsSlice (rsInputLen m) z := fun z =>
    Bool.eq_iff_iff.2 ((heval z).symm.trans (mem_rsLang_ofFn z))
  have hlb := two_pow_le_thrOfSym_rsSlice C hcomp
  have hdiv_le : C.maxBottomFanIn / 2 ≤ s (rsInputLen m) / 2 := Nat.div_le_div_right hfan
  have hmul := Nat.mul_le_mul hg (Nat.add_le_add_right hdiv_le 1)
  omega

/-- **Unconditional separation `AC⁰ ⊄ THR_∞ ∘ SYM`** [RazborovSherstov2010]: an explicit depth-3
`AC⁰` language (`rsLang`) cannot be computed by any polynomial-size, polynomial-fan-in depth-2
circuit with an unrestricted real-weight top threshold gate over symmetric bottom gates
(`WeightedThreshold.ThrOfSymClass`). -/
theorem AC0_not_subset_thrOfSymClass :
    ¬ (AC0 : Set (Set (List Bool))) ⊆ WeightedThreshold.ThrOfSymClass :=
  fun h => rsLang_notMem_thrOfSymClass (h rsLang_mem_AC0)

/-- **Unconditional separation `AC⁰ ⊄ THR_∞ ∘ THR_{poly}`** [RazborovSherstov2010]: an explicit
depth-3 `AC⁰` language cannot be computed by any polynomial-size, polynomial-bottom-weight depth-2
threshold circuit with unrestricted real top weights (`WeightedThreshold.ThrOfPolyThrClass`). -/
theorem AC0_not_subset_thrOfPolyThrClass :
    ¬ (AC0 : Set (Set (List Bool))) ⊆ WeightedThreshold.ThrOfPolyThrClass :=
  fun h => AC0_not_subset_thrOfSymClass
    (h.trans WeightedThreshold.thrOfPolyThrClass_subset_thrOfSymClass)

/-- **Unconditional separation `AC⁰ ⊄ THR_∞ ∘ AND`** [RazborovSherstov2010]: an explicit depth-3
`AC⁰` language cannot be computed by any polynomial-term sparse real PTF
(`WeightedThreshold.ThrOfAndClass`). -/
theorem AC0_not_subset_thrOfAndClass :
    ¬ (AC0 : Set (Set (List Bool))) ⊆ WeightedThreshold.ThrOfAndClass :=
  fun h => AC0_not_subset_thrOfPolyThrClass
    (h.trans WeightedThreshold.thrOfAndClass_subset_thrOfPolyThrClass)

end DepthTwoRealThresholdLowerBounds

end Cslib.Communication

end
