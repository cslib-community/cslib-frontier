/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leverage-Projection Duality, Dickson Pencils, and Flat Quadratic Fourier Spectra

Weight-free $L^2(\mu)$ Leverage-Projection Duality for sign representations over arbitrary real
weights on a finite domain `X`, together with symplectic rank, Dickson decompositions, flat
quadratic Fourier spectra, and sharp `4 |A|` quadratic-pencil leverage bounds over `𝔽₂ = ZMod 2`.

For any probability weight `μ : X → ℝ`, subspace `V ≤ (X → ℝ)`, leverage bound `Lmax`, and
projection bound `ε` against a `±1`-valued target `F` on `supp(μ)`, `Lmax * ε ^ 2 < 1` refutes
every strict sign representation `0 < F x * v x` (`v ∈ V`) regardless of weight magnitudes, and on
any `μ`-orthonormal basis `u` constructs an explicit nonnegative Gordan dual distribution
`gordanDualMu μ u F x = μ x * (1 - F x * orthoProjMu μ u F x)` orthogonal to `F * V`.

## Main definitions

* `Cslib.BitString.innerMu`, `Cslib.BitString.normSqMu`, `Cslib.BitString.IsProbWeight`:
  weighted $L^2(\mu)$ bilinear form, squared seminorm, and probability weights on a finite domain.
* `Cslib.BitString.HasLeverageBound`, `Cslib.BitString.HasProjBound`: variational leverage and
  orthogonal-projection upper-bound predicates on `V : Submodule ℝ (X → ℝ)`.
* `Cslib.BitString.IsOrthonormalMu`, `Cslib.BitString.christoffelMu`,
  `Cslib.BitString.orthoProjMu`, `Cslib.BitString.gordanDualMu`: `μ`-orthonormal families,
  Christoffel function, orthogonal projection, and constructive Gordan dual distribution.
* `Cslib.BitString.sharpZeroingMu`: renormalized sharp-zeroing restriction of `μ` to `G : Finset X`.
* `Cslib.BitString.zmod2Sign`, `Cslib.BitString.polarForm`, `Cslib.BitString.symplecticRank`:
  real `±1` character of `ZMod 2`, alternating polar form, and symplectic rank of Boolean-cube
  functions over `ZMod 2`.
* `Cslib.BitString.unifMu`, `Cslib.BitString.quadPencilSpan`: uniform probability weight on
  `BitString n` and inhomogeneous quadratic-pencil character subspace.

## Main results

* `Cslib.BitString.not_exists_pos_mul_of_leverage_proj_lt_one`: weight-free Leverage-Projection
  non-representability when `Lmax * ε ^ 2 < 1`.
* `Cslib.BitString.sum_mu_mul_christoffelMu`,
  `Cslib.BitString.sq_eval_le_christoffelMu_mul_normSqMu`,
  `Cslib.BitString.gordanDualMu_nonneg`, `Cslib.BitString.sum_gordanDualMu_pos`,
  `Cslib.BitString.sum_gordanDualMu_mul_eq_zero`: Kiefer–Wolfowitz trace identity, reproducing
  Christoffel bound, and constructive Gordan dual orthogonality.
* `Cslib.BitString.hasLeverageBound_sharpZeroingMu`,
  `Cslib.BitString.hasProjBound_sharpZeroingMu`,
  `Cslib.BitString.sharpZeroing_leverage_proj_le`: sharp-zeroing transfer `(Φ + c) / (1 - c)`.
* `Cslib.BitString.even_symplecticRank`,
  `Cslib.BitString.exists_dickson_decomp_of_symplecticRank_le`,
  `Cslib.BitString.exists_finset_card_le_four_pow_mem_span_chi`: Dickson decomposition and `4 ^ h`
  Walsh character span for `symplecticRank Δ ≤ 2 * h`.
* `Cslib.BitString.fourierCoeff_sq_zmod2Sign_of_mem_lowDegree_two`,
  `Cslib.BitString.card_fourierSupport_zmod2Sign_of_mem_lowDegree_two`: flat quadratic Fourier
  spectrum `ĝ(S) ^ 2 ∈ {0, 1 / 4 ^ k}` of support size `4 ^ k` (`symplecticRank Q = 2 * k`).
* `Cslib.BitString.hasLeverageBound_quadPencilSpan_unifMu`,
  `Cslib.BitString.hasProjBound_quadPencilSpan_of_mu_ge`: sharp `4 |A|` uniform leverage bound and
  `(2 / c) |A| ε ^ 2` projection bound on `quadPencilSpan Q₀ A`.

## References

* [J. Bourgain, *Estimation of certain exponential sums arising in complexity theory*][Bourgain2007]
* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

@[expose] public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### Section 1: Weight-Free Leverage-Projection Duality & Constructive Gordan Certificates -/

section LeverageDuality

variable {X : Type*} [Fintype X]

/-- Weighted $L^2(\mu)$ inner product `∑ x, μ x * f x * g x` on a finite domain `X`. -/
def innerMu (μ f g : X → ℝ) : ℝ :=
  ∑ x, μ x * f x * g x

/-- Weighted $L^2(\mu)$ squared seminorm `∑ x, μ x * f x ^ 2` on a finite domain `X`. -/
def normSqMu (μ f : X → ℝ) : ℝ :=
  ∑ x, μ x * f x ^ 2

/-- `μ : X → ℝ` is a probability weight on `X`. -/
def IsProbWeight (μ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Subspace `V` has `μ`-leverage bounded by `Lmax` on `supp(μ)`. -/
def HasLeverageBound (V : Submodule ℝ (X → ℝ)) (μ : X → ℝ) (Lmax : ℝ) : Prop :=
  ∀ v ∈ V, ∀ x, 0 < μ x → v x ^ 2 ≤ Lmax * normSqMu μ v

/-- Subspace `V` has `μ`-projection correlation against `F` bounded by `ε`. -/
def HasProjBound (V : Submodule ℝ (X → ℝ)) (μ F : X → ℝ) (ε : ℝ) : Prop :=
  ∀ v ∈ V, innerMu μ F v ^ 2 ≤ ε ^ 2 * normSqMu μ v

/-- `normSqMu μ f` equals `innerMu μ f f`. -/
theorem normSqMu_eq_innerMu (μ f : X → ℝ) : normSqMu μ f = innerMu μ f f := by
  simp only [normSqMu, innerMu, sq, mul_assoc]

/-- `innerMu μ` is symmetric in `f` and `g`. -/
theorem innerMu_comm (μ f g : X → ℝ) : innerMu μ f g = innerMu μ g f :=
  sum_congr rfl fun _ _ => by ring

/-- When `μ ≥ 0` pointwise, `normSqMu μ f ≥ 0`. -/
theorem normSqMu_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : X → ℝ) : 0 ≤ normSqMu μ f :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg (f x))

/-- Every probability weight attains a strictly positive mass at some point of `X`. -/
theorem IsProbWeight.exists_pos {μ : X → ℝ} (hμ : IsProbWeight μ) : ∃ x, 0 < μ x := by
  by_contra! hle
  have hzero : ∑ x, μ x = 0 := sum_eq_zero fun x _ => le_antisymm (hle x) (hμ.1 x)
  linarith [hμ.2]

/-- Leverage upper bounds are monotone under subspace inclusion. -/
theorem HasLeverageBound.mono_subspace {V W : Submodule ℝ (X → ℝ)} {μ : X → ℝ} {Lmax : ℝ}
    (hVW : V ≤ W) (hW : HasLeverageBound W μ Lmax) : HasLeverageBound V μ Lmax :=
  fun v hv => hW v (hVW hv)

/-- Pointwise dominance `c * μ₀ ≤ μ` (`c > 0`) transfers a `μ₀`-leverage bound `Lmax` to `Lmax / c`
under `μ`. -/
theorem HasLeverageBound.of_mu_ge {V : Submodule ℝ (X → ℝ)} {μ₀ μ : X → ℝ} {Lmax c : ℝ}
    (hc : 0 < c) (hdom : ∀ x, c * μ₀ x ≤ μ x)
    (hsupp : ∀ x, 0 < μ x → 0 < μ₀ x) (hL0 : 0 ≤ Lmax)
    (hlev : HasLeverageBound V μ₀ Lmax) : HasLeverageBound V μ (Lmax / c) := by
  intro v hv x hx
  have hnorm : c * normSqMu μ₀ v ≤ normSqMu μ v := by
    rw [normSqMu, normSqMu, mul_sum]
    refine sum_le_sum fun y _ => ?_
    calc
      c * (μ₀ y * v y ^ 2) = (c * μ₀ y) * v y ^ 2 := by ring
      _ ≤ μ y * v y ^ 2 := mul_le_mul_of_nonneg_right (hdom y) (sq_nonneg _)
  calc
    v x ^ 2 ≤ Lmax * normSqMu μ₀ v := hlev v hv x (hsupp x hx)
    _ = (Lmax / c) * (c * normSqMu μ₀ v) := by field_simp
    _ ≤ (Lmax / c) * normSqMu μ v :=
      mul_le_mul_of_nonneg_left hnorm (div_nonneg hL0 hc.le)

/-- **Weight-Free Leverage-Projection Duality (Primal Non-Representability).**
If `μ` is a probability weight on `X`, `F` is `±1`-valued on `supp(μ)`, `V` has `μ`-leverage at
most `Lmax` and `μ`-projection correlation against `F` at most `ε`, and `Lmax * ε ^ 2 < 1`, then
no function `v ∈ V` (with arbitrary real coefficients) can strictly sign-represent `F` on
`supp(μ)`. -/
theorem not_exists_pos_mul_of_leverage_proj_lt_one {V : Submodule ℝ (X → ℝ)} {μ F : X → ℝ}
    {Lmax ε : ℝ} (hμ : IsProbWeight μ) (hF : ∀ x, 0 < μ x → F x ^ 2 = 1)
    (hL0 : 0 ≤ Lmax) (hlev : HasLeverageBound V μ Lmax)
    (hproj : HasProjBound V μ F ε) (hlt : Lmax * ε ^ 2 < 1) :
    ¬∃ v ∈ V, ∀ x, 0 < μ x → 0 < F x * v x := by
  rintro ⟨v, hv, hsign⟩
  obtain ⟨x₀, hx₀⟩ := hμ.exists_pos
  have hvx₀ : v x₀ ≠ 0 := fun h0 => by
    have hp := hsign x₀ hx₀
    rw [h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hN_pos : 0 < normSqMu μ v := by
    have hterm : 0 < μ x₀ * v x₀ ^ 2 := mul_pos hx₀ (sq_pos_of_ne_zero hvx₀)
    refine hterm.trans_le ?_
    exact single_le_sum (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg (v x))) (mem_univ x₀)
  set N := normSqMu μ v
  set B := √Lmax * √N
  have hB_nonneg : 0 ≤ B := by positivity
  have hpt : ∀ x, μ x * v x ^ 2 ≤ μ x * (B * (F x * v x)) := fun x => by
    rcases eq_or_lt_of_le (hμ.1 x) with hx | hx
    · simp only [← hx, zero_mul, le_refl]
    · have hFx2 := hF x hx
      have hsx := hsign x hx
      have hv2 : v x ^ 2 ≤ B ^ 2 := by
        calc
          v x ^ 2 ≤ Lmax * N := hlev v hv x hx
          _ = B ^ 2 := by
            dsimp only [B]
            rw [mul_pow, Real.sq_sqrt hL0, Real.sq_sqrt hN_pos.le]
      have habs_v : |v x| ≤ B := by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hv2).trans_eq (Real.sqrt_sq hB_nonneg)
      have hv2_eq : v x ^ 2 = |v x| * (F x * v x) := by
        have habs_prod : |F x * v x| = |v x| := by
          have hFabs : |F x| = 1 := sq_eq_one_iff.mp hFx2 |>.elim
            (fun h1 => by rw [h1, abs_one]) (fun h1 => by rw [h1, abs_neg, abs_one])
          rw [abs_mul, hFabs, one_mul]
        calc
          v x ^ 2 = F x ^ 2 * v x ^ 2 := by rw [hFx2, one_mul]
          _ = (F x * v x) * (F x * v x) := by ring
          _ = |F x * v x| * (F x * v x) := by rw [abs_of_pos hsx]
          _ = |v x| * (F x * v x) := by rw [habs_prod]
      refine mul_le_mul_of_nonneg_left ?_ hx.le
      rw [hv2_eq]
      exact mul_le_mul_of_nonneg_right habs_v hsx.le
  have hsum : N ≤ B * innerMu μ F v := by
    calc
      N = ∑ x, μ x * v x ^ 2 := rfl
      _ ≤ ∑ x, μ x * (B * (F x * v x)) := sum_le_sum fun x _ => hpt x
      _ = B * innerMu μ F v := by
        rw [innerMu, mul_sum]
        exact sum_congr rfl fun x _ => by ring
  have hsq1 : N ^ 2 ≤ (B * innerMu μ F v) ^ 2 :=
    pow_le_pow_left₀ hN_pos.le hsum 2
  have hB2 : B ^ 2 = Lmax * N := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hL0, Real.sq_sqrt hN_pos.le]
  have hsq2 : (B * innerMu μ F v) ^ 2 ≤ (Lmax * ε ^ 2) * N ^ 2 := by
    calc
      (B * innerMu μ F v) ^ 2 = B ^ 2 * innerMu μ F v ^ 2 := by ring
      _ = (Lmax * N) * innerMu μ F v ^ 2 := by rw [hB2]
      _ ≤ (Lmax * N) * (ε ^ 2 * N) :=
        mul_le_mul_of_nonneg_left (hproj v hv) (mul_nonneg hL0 hN_pos.le)
      _ = (Lmax * ε ^ 2) * N ^ 2 := by ring
  have hN2_pos : 0 < N ^ 2 := sq_pos_of_pos hN_pos
  have hlt_N2 : (Lmax * ε ^ 2) * N ^ 2 < 1 * N ^ 2 :=
    mul_lt_mul_of_pos_right hlt hN2_pos
  linarith

open Classical in
/-- Family `u : ι → X → ℝ` is orthonormal with respect to `innerMu μ`. -/
def IsOrthonormalMu {ι : Type*} (μ : X → ℝ) (u : ι → X → ℝ) : Prop :=
  ∀ i j, innerMu μ (u i) (u j) = if i = j then 1 else 0

/-- Christoffel (leverage) function `∑ i, u i x ^ 2` of a `μ`-orthonormal family `u`. -/
def christoffelMu {ι : Type*} [Fintype ι] (u : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, u i x ^ 2

/-- Orthogonal projection `∑ i, ⟪F, u i⟫_μ * u i` onto the span of a `μ`-orthonormal family `u`. -/
def orthoProjMu {ι : Type*} [Fintype ι] (μ : X → ℝ) (u : ι → X → ℝ) (F : X → ℝ) (x : X) : ℝ :=
  ∑ i, innerMu μ F (u i) * u i x

/-- Constructive Gordan dual weight `ν x = μ x * (1 - F x * orthoProjMu μ u F x)`. -/
def gordanDualMu {ι : Type*} [Fintype ι] (μ : X → ℝ) (u : ι → X → ℝ) (F : X → ℝ) (x : X) : ℝ :=
  μ x * (1 - F x * orthoProjMu μ u F x)

/-- **Kiefer–Wolfowitz Trace Identity**: the `μ`-weighted sum of the Christoffel function of a
`μ`-orthonormal family `u : ι → X → ℝ` equals `Fintype.card ι`. -/
theorem sum_mu_mul_christoffelMu {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    (hu : IsOrthonormalMu μ u) : ∑ x, μ x * christoffelMu u x = Fintype.card ι := by
  classical
  simp only [christoffelMu, mul_sum]
  rw [sum_comm]
  have hunit : ∀ i : ι, ∑ x, μ x * u i x ^ 2 = 1 := fun i => by
    have hi := hu i i
    simpa only [innerMu, sq, mul_assoc, ite_true] using hi
  simp only [hunit, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- Every probability weight `μ` has a positive-mass point where `christoffelMu u x ≥ |ι|`. -/
theorem exists_card_le_christoffelMu {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    (hμ : IsProbWeight μ) (hu : IsOrthonormalMu μ u) :
    ∃ x, 0 < μ x ∧ (Fintype.card ι : ℝ) ≤ christoffelMu u x := by
  by_contra! hlt
  have hpt : ∀ x, μ x * christoffelMu u x ≤ μ x * Fintype.card ι := fun x => by
    rcases eq_or_lt_of_le (hμ.1 x) with hx | hx
    · simp only [← hx, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (hlt x hx).le hx.le
  obtain ⟨x₀, hx₀⟩ := hμ.exists_pos
  have hstrict : μ x₀ * christoffelMu u x₀ < μ x₀ * Fintype.card ι :=
    mul_lt_mul_of_pos_left (hlt x₀ hx₀) hx₀
  have hsum : ∑ x, μ x * christoffelMu u x < ∑ x, μ x * Fintype.card ι :=
    sum_lt_sum (fun x _ => hpt x) ⟨x₀, mem_univ x₀, hstrict⟩
  rw [sum_mu_mul_christoffelMu hu, ← sum_mul, hμ.2, one_mul] at hsum
  exact lt_irrefl _ hsum

/-- Coordinates and Parseval norm expansion of `∑ i, c i • u i` under `IsOrthonormalMu μ u`. -/
theorem normSqMu_sum_smul_orthonormal {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    (hu : IsOrthonormalMu μ u) (c : ι → ℝ) :
    normSqMu μ (∑ i, c i • u i) = ∑ i, c i ^ 2 := by
  classical
  have expand : ∀ x, (∑ i, c i • u i) x ^ 2 = ∑ i, ∑ j, c i * c j * (u i x * u j x) := fun x => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [normSqMu, expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have hterm : ∀ j, (∑ x, μ x * (c i * c j * (u i x * u j x))) =
      c i * c j * innerMu μ (u i) (u j) := fun j => by
    rw [innerMu, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hortho : ∀ j, innerMu μ (u i) (u j) = if i = j then 1 else 0 := hu i
  simp only [hterm, hortho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, sq]

omit [Fintype X] in
/-- Every `v ∈ Submodule.span ℝ (Set.range u)` expands with coordinates `c : ι → ℝ`. -/
private theorem exists_sum_smul_of_mem_span_range {ι : Type*} [Fintype ι] {u : ι → X → ℝ}
    {v : X → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range u)) : ∃ c : ι → ℝ, v = ∑ i, c i • u i := by
  classical
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i₀, rfl⟩ := hw
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
  | zero =>
    exact ⟨0, by simp only [Pi.zero_apply, zero_smul, sum_const_zero]⟩
  | add w₁ w₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, rfl⟩ := ih₁
    obtain ⟨c₂, rfl⟩ := ih₂
    exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_smul, sum_add_distrib]⟩
  | smul a w _ ih =>
    obtain ⟨c, rfl⟩ := ih
    refine ⟨a • c, ?_⟩
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul]

/-- **Christoffel Reproducing-Kernel Bound**: for every `v ∈ span ℝ (range u)`,
`v x ^ 2 ≤ christoffelMu u x * normSqMu μ v`. -/
theorem sq_eval_le_christoffelMu_mul_normSqMu {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    (hu : IsOrthonormalMu μ u) {v : X → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range u)) (x : X) :
    v x ^ 2 ≤ christoffelMu u x * normSqMu μ v := by
  obtain ⟨c, rfl⟩ := exists_sum_smul_of_mem_span_range hv
  rw [normSqMu_sum_smul_orthonormal hu c, christoffelMu, mul_comm]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    sum_mul_sq_le_sq_mul_sq univ c (fun i => u i x)

/-- Pointwise bound `christoffelMu u x ≤ Lmax` on `supp(μ)` yields `HasLeverageBound` on
`span ℝ (range u)`. -/
theorem hasLeverageBound_span_orthonormal {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    {Lmax : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hu : IsOrthonormalMu μ u)
    (hL : ∀ x, 0 < μ x → christoffelMu u x ≤ Lmax) :
    HasLeverageBound (Submodule.span ℝ (Set.range u)) μ Lmax :=
  fun v hv x hx => (sq_eval_le_christoffelMu_mul_normSqMu hu hv x).trans
    (mul_le_mul_of_nonneg_right (hL x hx) (normSqMu_nonneg hμ v))

/-- `orthoProjMu μ u F` belongs to `Submodule.span ℝ (Set.range u)`. -/
theorem orthoProjMu_mem_span {ι : Type*} [Fintype ι] (μ : X → ℝ) (u : ι → X → ℝ) (F : X → ℝ) :
    orthoProjMu μ u F ∈ Submodule.span ℝ (Set.range u) := by
  have heq : orthoProjMu μ u F = ∑ i, innerMu μ F (u i) • u i := by
    ext x
    simp only [orthoProjMu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Squared norm of `orthoProjMu μ u F` is `∑ i, innerMu μ F (u i) ^ 2`. -/
theorem normSqMu_orthoProjMu {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    (hu : IsOrthonormalMu μ u) (F : X → ℝ) :
    normSqMu μ (orthoProjMu μ u F) = ∑ i, innerMu μ F (u i) ^ 2 := by
  have heq : orthoProjMu μ u F = ∑ i, innerMu μ F (u i) • u i := by
    ext x
    simp only [orthoProjMu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq, normSqMu_sum_smul_orthonormal hu]

/-- Residual `F - orthoProjMu μ u F` is `μ`-orthogonal to `Submodule.span ℝ (Set.range u)`. -/
theorem innerMu_sub_orthoProjMu_eq_zero {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    (hu : IsOrthonormalMu μ u) (F : X → ℝ) {v : X → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range u)) :
    innerMu μ (fun x => F x - orthoProjMu μ u F x) v = 0 := by
  classical
  have hbase : ∀ j : ι, innerMu μ (fun x => F x - orthoProjMu μ u F x) (u j) = 0 := fun j => by
    have hsplit : innerMu μ (fun x => F x - orthoProjMu μ u F x) (u j) =
        innerMu μ F (u j) - ∑ i, innerMu μ F (u i) * innerMu μ (u i) (u j) := by
      have hexp : ∀ x, μ x * (F x - orthoProjMu μ u F x) * u j x =
          μ x * F x * u j x - ∑ i, innerMu μ F (u i) * (μ x * u i x * u j x) := fun x => by
        simp only [orthoProjMu]
        have hmul : μ x * (∑ i, innerMu μ F (u i) * u i x) * u j x =
            ∑ i, innerMu μ F (u i) * (μ x * u i x * u j x) := by
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun i _ => by ring
        linarith
      simp only [innerMu, hexp, sum_sub_distrib]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (mul_sum univ _ _).symm
    have hortho : ∀ i, innerMu μ (u i) (u j) = if i = j then 1 else 0 := fun i => hu i j
    rw [hsplit]
    simp only [hortho, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sub_self]
  obtain ⟨c, rfl⟩ := exists_sum_smul_of_mem_span_range hv
  have hlin : innerMu μ (fun x => F x - orthoProjMu μ u F x) (∑ j, c j • u j) =
      ∑ j, c j * innerMu μ (fun x => F x - orthoProjMu μ u F x) (u j) := by
    have hexp : ∀ x, μ x * (F x - orthoProjMu μ u F x) * (∑ j, c j • u j) x =
        ∑ j, c j * (μ x * (F x - orthoProjMu μ u F x) * u j x) := fun x => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [innerMu, hexp]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum univ _ _).symm
  simp only [hlin, hbase, mul_zero, sum_const_zero]

/-- `HasProjBound` for `span ℝ (range u)` from the `L^2` norm of `orthoProjMu μ u F`. -/
theorem hasProjBound_span_orthonormal {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    {F : X → ℝ} {ε : ℝ} (hu : IsOrthonormalMu μ u)
    (hε : ∑ i, innerMu μ F (u i) ^ 2 ≤ ε ^ 2) :
    HasProjBound (Submodule.span ℝ (Set.range u)) μ F ε := by
  intro v hv
  obtain ⟨c, rfl⟩ := exists_sum_smul_of_mem_span_range hv
  have hlin : innerMu μ F (∑ i, c i • u i) = ∑ i, innerMu μ F (u i) * c i := by
    have hexp : ∀ x, μ x * F x * (∑ i, c i • u i) x =
        ∑ i, (μ x * F x * u i x) * c i := fun x => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp only [innerMu, hexp]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_mul univ _ _).symm
  rw [hlin, normSqMu_sum_smul_orthonormal hu c]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => innerMu μ F (u i)) c).trans
    (mul_le_mul_of_nonneg_right hε (sum_nonneg fun i _ => sq_nonneg (c i)))

private theorem mul_orthoProjMu_lt_one {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    {F : X → ℝ} {Lmax : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hu : IsOrthonormalMu μ u)
    (hF : ∀ x, 0 < μ x → F x ^ 2 = 1) (hL : ∀ x, 0 < μ x → christoffelMu u x ≤ Lmax)
    (hlt : Lmax * normSqMu μ (orthoProjMu μ u F) < 1) {x : X} (hx : 0 < μ x) :
    F x * orthoProjMu μ u F x < 1 := by
  have hp_mem := orthoProjMu_mem_span μ u F
  have hp_sq : (F x * orthoProjMu μ u F x) ^ 2 < 1 := by
    calc
      (F x * orthoProjMu μ u F x) ^ 2
        = F x ^ 2 * orthoProjMu μ u F x ^ 2 := by ring
      _ = orthoProjMu μ u F x ^ 2 := by rw [hF x hx, one_mul]
      _ ≤ christoffelMu u x * normSqMu μ (orthoProjMu μ u F) :=
        sq_eval_le_christoffelMu_mul_normSqMu hu hp_mem x
      _ ≤ Lmax * normSqMu μ (orthoProjMu μ u F) :=
        mul_le_mul_of_nonneg_right (hL x hx) (normSqMu_nonneg hμ _)
      _ < 1 := hlt
  nlinarith [hp_sq]

/-- **Constructive Gordan Dual Nonnegativity**: when `Lmax * ‖orthoProjMu μ u F‖_μ ^ 2 < 1`,
`gordanDualMu μ u F x ≥ 0` everywhere on `X`. -/
theorem gordanDualMu_nonneg {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ} {F : X → ℝ}
    {Lmax : ℝ} (hμ : IsProbWeight μ) (hu : IsOrthonormalMu μ u)
    (hF : ∀ x, 0 < μ x → F x ^ 2 = 1)
    (hL : ∀ x, 0 < μ x → christoffelMu u x ≤ Lmax)
    (hlt : Lmax * normSqMu μ (orthoProjMu μ u F) < 1) (x : X) :
    0 ≤ gordanDualMu μ u F x := by
  rcases eq_or_lt_of_le (hμ.1 x) with hx | hx
  · simp only [gordanDualMu, ← hx, zero_mul, le_refl]
  · have hlt1 := mul_orthoProjMu_lt_one hμ.1 hu hF hL hlt hx
    exact mul_nonneg hx.le (by linarith)

/-- **Constructive Gordan Dual Strict Total Mass**: `0 < ∑ x, gordanDualMu μ u F x`. -/
theorem sum_gordanDualMu_pos {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ} {F : X → ℝ}
    {Lmax : ℝ} (hμ : IsProbWeight μ) (hu : IsOrthonormalMu μ u)
    (hF : ∀ x, 0 < μ x → F x ^ 2 = 1)
    (hL : ∀ x, 0 < μ x → christoffelMu u x ≤ Lmax)
    (hlt : Lmax * normSqMu μ (orthoProjMu μ u F) < 1) :
    0 < ∑ x, gordanDualMu μ u F x := by
  obtain ⟨x₀, hx₀⟩ := hμ.exists_pos
  have hlt1 := mul_orthoProjMu_lt_one hμ.1 hu hF hL hlt hx₀
  have hpos₀ : 0 < gordanDualMu μ u F x₀ := mul_pos hx₀ (by linarith)
  exact hpos₀.trans_le (single_le_sum
    (fun x _ => gordanDualMu_nonneg hμ hu hF hL hlt x) (mem_univ x₀))

/-- **Constructive Gordan Dual Orthogonality**: `∑ x, gordanDualMu μ u F x * F x * v x = 0` for
every `v ∈ Submodule.span ℝ (Set.range u)`. -/
theorem sum_gordanDualMu_mul_eq_zero {ι : Type*} [Fintype ι] {μ : X → ℝ} {u : ι → X → ℝ}
    {F : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hu : IsOrthonormalMu μ u)
    (hF : ∀ x, 0 < μ x → F x ^ 2 = 1) {v : X → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range u)) :
    ∑ x, gordanDualMu μ u F x * F x * v x = 0 := by
  have hcongr : ∑ x, gordanDualMu μ u F x * F x * v x =
      innerMu μ (fun x => F x - orthoProjMu μ u F x) v := by
    refine sum_congr rfl fun x _ => ?_
    rcases eq_or_lt_of_le (hμ x) with hx | hx
    · simp only [gordanDualMu, ← hx, zero_mul]
    · have hFx2 := hF x hx
      dsimp only [gordanDualMu]
      linear_combination -(μ x * orthoProjMu μ u F x * v x) * hFx2
  rw [hcongr, innerMu_sub_orthoProjMu_eq_zero hu F hv]

/-! ### Sharp-Zeroing Transfer (`K3`: `(Φ + c) / (1 - c)`) -/

/-- Renormalized restriction of a probability weight `μ` to an agreement set `G : Finset X`. -/
noncomputable def sharpZeroingMu [DecidableEq X] (μ : X → ℝ) (G : Finset X) (x : X) : ℝ :=
  if x ∈ G then μ x / (∑ y ∈ G, μ y) else 0

/-- `sharpZeroingMu μ G` is a probability weight whenever `0 < ∑ y ∈ G, μ y`. -/
theorem isProbWeight_sharpZeroingMu [DecidableEq X] {μ : X → ℝ} {G : Finset X}
    (hμ : ∀ x, 0 ≤ μ x) (hG : 0 < ∑ y ∈ G, μ y) : IsProbWeight (sharpZeroingMu μ G) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [sharpZeroingMu]
    split_ifs
    · exact div_nonneg (hμ x) hG.le
    · exact le_rfl
  · simp only [sharpZeroingMu, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self hG.ne'

/-- Norm contraction bound
`(1 - η * Lmax) * normSqMu μ v ≤ (1 - η) * normSqMu (sharpZeroingMu μ G) v`
under sharp zeroing outside `G`. -/
theorem mul_normSqMu_le_sharpZeroingMu [DecidableEq X] {V : Submodule ℝ (X → ℝ)} {μ : X → ℝ}
    (G : Finset X) {Lmax : ℝ} (hμ : IsProbWeight μ)
    (hlev : HasLeverageBound V μ Lmax) {v : X → ℝ} (hv : v ∈ V) :
    (1 - (∑ y ∈ univ \ G, μ y) * Lmax) * normSqMu μ v ≤
      (∑ y ∈ G, μ y) * normSqMu (sharpZeroingMu μ G) v := by
  set η := ∑ y ∈ univ \ G, μ y
  set mG := ∑ y ∈ G, μ y
  have hmG_nonneg : 0 ≤ mG := sum_nonneg fun y _ => hμ.1 y
  have hsplit : normSqMu μ v = ∑ y ∈ G, μ y * v y ^ 2 + ∑ y ∈ univ \ G, μ y * v y ^ 2 := by
    have h := sum_sdiff (subset_univ G) (f := fun y => μ y * v y ^ 2)
    dsimp only [normSqMu]
    linarith
  have htail : ∑ y ∈ univ \ G, μ y * v y ^ 2 ≤ η * Lmax * normSqMu μ v := by
    calc
      ∑ y ∈ univ \ G, μ y * v y ^ 2
        ≤ ∑ y ∈ univ \ G, μ y * (Lmax * normSqMu μ v) := sum_le_sum fun y _ => by
          rcases eq_or_lt_of_le (hμ.1 y) with hy0 | hy_pos
          · simp only [← hy0, zero_mul, le_refl]
          · exact mul_le_mul_of_nonneg_left (hlev v hv y hy_pos) hy_pos.le
      _ = η * (Lmax * normSqMu μ v) := by rw [← sum_mul]
      _ = η * Lmax * normSqMu μ v := by ring
  rcases eq_or_lt_of_le hmG_nonneg with hmG0 | hmG_pos
  · have hG_zero : ∑ y ∈ G, μ y * v y ^ 2 = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have hμy : μ y = 0 := le_antisymm
        ((single_le_sum (fun z _ => hμ.1 z) hy).trans hmG0.symm.le) (hμ.1 y)
      simp only [hμy, zero_mul]
    have hη1 : η = 1 := by
      have hpart := sum_sdiff (subset_univ G) (f := μ)
      linarith [hμ.2, hmG0]
    rw [hη1, one_mul] at htail ⊢
    rw [← hmG0, zero_mul]
    linarith
  · have hG_norm : mG * normSqMu (sharpZeroingMu μ G) v = ∑ y ∈ G, μ y * v y ^ 2 := by
      simp only [normSqMu, sharpZeroingMu, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
        univ_inter, div_mul_eq_mul_div, ← sum_div]
      exact mul_div_cancel₀ _ hmG_pos.ne'
    linarith

/-- **Sharp-Zeroing Leverage Bound (`K3`)**: if `η = ∑ y ∈ univ \ G, μ y < 1` and
`c = η * Lmax < 1`, then `sharpZeroingMu μ G` has leverage at most
`Lmax * (1 - η) / (1 - c)`. -/
theorem hasLeverageBound_sharpZeroingMu [DecidableEq X] {V : Submodule ℝ (X → ℝ)} {μ : X → ℝ}
    {G : Finset X} {Lmax : ℝ} (hμ : IsProbWeight μ) (hL0 : 0 ≤ Lmax)
    (hlev : HasLeverageBound V μ Lmax)
    (hη : ∑ y ∈ univ \ G, μ y < 1) (hc : (∑ y ∈ univ \ G, μ y) * Lmax < 1) :
    HasLeverageBound V (sharpZeroingMu μ G)
      (Lmax * (1 - ∑ y ∈ univ \ G, μ y) / (1 - (∑ y ∈ univ \ G, μ y) * Lmax)) := by
  set η := ∑ y ∈ univ \ G, μ y
  have hmG_eq : ∑ y ∈ G, μ y = 1 - η := by
    have h := sum_sdiff (subset_univ G) (f := μ)
    linarith [hμ.2]
  have hmG_pos : 0 < ∑ y ∈ G, μ y := by linarith
  have hc_pos : 0 < 1 - η * Lmax := by linarith
  have hc_ne : 1 - η * Lmax ≠ 0 := hc_pos.ne'
  intro v hv x hx
  have hxG : x ∈ G := by
    by_contra hxG
    simp only [sharpZeroingMu, hxG, ite_false, lt_irrefl] at hx
  have hμx_pos : 0 < μ x := by
    simp only [sharpZeroingMu, hxG, ite_true] at hx
    exact (div_pos_iff_of_pos_right hmG_pos).mp hx
  have h1 := hlev v hv x hμx_pos
  have h2 := mul_normSqMu_le_sharpZeroingMu G hμ hlev hv
  rw [hmG_eq] at h2
  calc
    v x ^ 2 ≤ Lmax * normSqMu μ v := h1
    _ = (Lmax / (1 - η * Lmax)) * ((1 - η * Lmax) * normSqMu μ v) := by
      have hring : (Lmax / (1 - η * Lmax)) * ((1 - η * Lmax) * normSqMu μ v) =
          ((1 - η * Lmax) / (1 - η * Lmax)) * (Lmax * normSqMu μ v) := by ring
      rw [hring, div_self hc_ne, one_mul]
    _ ≤ (Lmax / (1 - η * Lmax)) * ((1 - η) * normSqMu (sharpZeroingMu μ G) v) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg hL0 hc_pos.le)
    _ = (Lmax * (1 - η) / (1 - η * Lmax)) * normSqMu (sharpZeroingMu μ G) v := by ring

/-- **Sharp-Zeroing Projection Bound (`K3`)**: under `η < 1` and `c = η * Lmax < 1`, restricting
`μ` to `G` shifts the projection norm as `(ε + η * √Lmax) / √((1 - η) * (1 - c))`. -/
theorem hasProjBound_sharpZeroingMu [DecidableEq X] {V : Submodule ℝ (X → ℝ)} {μ F : X → ℝ}
    {G : Finset X} {Lmax ε : ℝ} (hμ : IsProbWeight μ) (hF : ∀ x, |F x| ≤ 1)
    (hL0 : 0 ≤ Lmax) (hε0 : 0 ≤ ε) (hlev : HasLeverageBound V μ Lmax)
    (hproj : HasProjBound V μ F ε)
    (hη : ∑ y ∈ univ \ G, μ y < 1) (hc : (∑ y ∈ univ \ G, μ y) * Lmax < 1) :
    HasProjBound V (sharpZeroingMu μ G) F
      ((ε + (∑ y ∈ univ \ G, μ y) * √Lmax) /
        √((1 - ∑ y ∈ univ \ G, μ y) * (1 - (∑ y ∈ univ \ G, μ y) * Lmax))) := by
  set η := ∑ y ∈ univ \ G, μ y
  have hmG_eq : ∑ y ∈ G, μ y = 1 - η := by
    have h := sum_sdiff (subset_univ G) (f := μ)
    linarith [hμ.2]
  have hmG_pos : 0 < 1 - η := by linarith
  have hmG_ne : ∑ y ∈ G, μ y ≠ 0 := by linarith
  have hc_pos : 0 < 1 - η * Lmax := by linarith
  intro v hv
  set N := normSqMu μ v
  have hN0 : 0 ≤ N := normSqMu_nonneg hμ.1 v
  have hinnerG : (1 - η) * innerMu (sharpZeroingMu μ G) F v =
      innerMu μ F v - ∑ y ∈ univ \ G, μ y * F y * v y := by
    have hsplit : innerMu μ F v =
        ∑ y ∈ G, μ y * F y * v y + ∑ y ∈ univ \ G, μ y * F y * v y := by
      have h := sum_sdiff (subset_univ G) (f := fun y => μ y * F y * v y)
      dsimp only [innerMu]
      linarith
    have hG_eq : (1 - η) * innerMu (sharpZeroingMu μ G) F v = ∑ y ∈ G, μ y * F y * v y := by
      rw [← hmG_eq]
      simp only [innerMu, sharpZeroingMu, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
        univ_inter, div_mul_eq_mul_div, ← sum_div]
      exact mul_div_cancel₀ _ hmG_ne
    linarith
  have habs_main : |innerMu μ F v| ≤ ε * √N := by
    rw [← Real.sqrt_sq_eq_abs]
    refine (Real.sqrt_le_sqrt (hproj v hv)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
  have habs_tail : |∑ y ∈ univ \ G, μ y * F y * v y| ≤ η * (√Lmax * √N) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ y ∈ univ \ G, |μ y * F y * v y|
        ≤ ∑ y ∈ univ \ G, μ y * (√Lmax * √N) := sum_le_sum fun y _ => by
          rcases eq_or_lt_of_le (hμ.1 y) with hy0 | hy_pos
          · simp only [← hy0, zero_mul, abs_zero, le_refl]
          · have hv_abs : |v y| ≤ √Lmax * √N := by
              rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hL0]
              exact Real.sqrt_le_sqrt (hlev v hv y hy_pos)
            rw [abs_mul, abs_mul, abs_of_pos hy_pos]
            calc
              μ y * |F y| * |v y| ≤ μ y * 1 * (√Lmax * √N) := by
                gcongr
                exact hF y
              _ = μ y * (√Lmax * √N) := by ring
      _ = η * (√Lmax * √N) := by rw [← sum_mul]
  have habsG : (1 - η) * |innerMu (sharpZeroingMu μ G) F v| ≤ (ε + η * √Lmax) * √N := by
    have hsub := abs_sub (innerMu μ F v) (∑ y ∈ univ \ G, μ y * F y * v y)
    rw [← abs_of_pos hmG_pos, ← abs_mul, hinnerG]
    linarith
  have hsqG : (1 - η) ^ 2 * innerMu (sharpZeroingMu μ G) F v ^ 2 ≤
      (ε + η * √Lmax) ^ 2 * N := by
    have h1 := pow_le_pow_left₀ (by positivity) habsG 2
    simpa only [mul_pow, sq_abs, Real.sq_sqrt hN0] using h1
  have h2 := mul_normSqMu_le_sharpZeroingMu G hμ hlev hv
  rw [hmG_eq] at h2
  have hden_pos : 0 < (1 - η) * (1 - η * Lmax) := mul_pos hmG_pos hc_pos
  rw [div_pow, Real.sq_sqrt hden_pos.le, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  have hcomb : (1 - η) ^ 2 * ((1 - η * Lmax) * innerMu (sharpZeroingMu μ G) F v ^ 2) ≤
      (1 - η) * ((ε + η * √Lmax) ^ 2 * normSqMu (sharpZeroingMu μ G) v) := by
    calc
      (1 - η) ^ 2 * ((1 - η * Lmax) * innerMu (sharpZeroingMu μ G) F v ^ 2)
        = (1 - η * Lmax) * ((1 - η) ^ 2 * innerMu (sharpZeroingMu μ G) F v ^ 2) := by ring
      _ ≤ (1 - η * Lmax) * ((ε + η * √Lmax) ^ 2 * N) :=
        mul_le_mul_of_nonneg_left hsqG hc_pos.le
      _ = (ε + η * √Lmax) ^ 2 * ((1 - η * Lmax) * N) := by ring
      _ ≤ (ε + η * √Lmax) ^ 2 * ((1 - η) * normSqMu (sharpZeroingMu μ G) v) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (1 - η) * ((ε + η * √Lmax) ^ 2 * normSqMu (sharpZeroingMu μ G) v) := by ring
  have hcancel : innerMu (sharpZeroingMu μ G) F v ^ 2 * ((1 - η) * (1 - η * Lmax)) =
      ((1 - η) ^ 2 * ((1 - η * Lmax) * innerMu (sharpZeroingMu μ G) F v ^ 2)) / (1 - η) := by
    field_simp
  rw [hcancel, div_le_iff₀ hmG_pos]
  linarith

/-- **Closed-Form Sharp-Zeroing `Φ` Shift (`K3`)**: multiplying the sharp-zeroing leverage and
projection bounds yields `L_G * ε_G ^ 2 = ((√Lmax * ε + c) / (1 - c)) ^ 2` where
`c = η * Lmax`. -/
theorem sharpZeroing_leverage_proj_le {Lmax ε η : ℝ} (hL0 : 0 ≤ Lmax)
    (hη : η < 1) (hc : η * Lmax < 1) :
    (Lmax * (1 - η) / (1 - η * Lmax)) *
      ((ε + η * √Lmax) / √((1 - η) * (1 - η * Lmax))) ^ 2 =
      ((√Lmax * ε + η * Lmax) / (1 - η * Lmax)) ^ 2 := by
  have hmG : 0 < 1 - η := by linarith
  have hc_pos : 0 < 1 - η * Lmax := by linarith
  have hden : 0 < (1 - η) * (1 - η * Lmax) := mul_pos hmG hc_pos
  rw [div_pow, Real.sq_sqrt hden.le]
  have hnum : √Lmax * (ε + η * √Lmax) = √Lmax * ε + η * Lmax := by
    calc
      √Lmax * (ε + η * √Lmax) = √Lmax * ε + η * (√Lmax ^ 2) := by ring
      _ = √Lmax * ε + η * Lmax := by rw [Real.sq_sqrt hL0]
  have hnum_sq : Lmax * (ε + η * √Lmax) ^ 2 = (√Lmax * ε + η * Lmax) ^ 2 := by
    calc
      Lmax * (ε + η * √Lmax) ^ 2 = √Lmax ^ 2 * (ε + η * √Lmax) ^ 2 := by rw [Real.sq_sqrt hL0]
      _ = (√Lmax * (ε + η * √Lmax)) ^ 2 := by ring
      _ = (√Lmax * ε + η * Lmax) ^ 2 := by rw [hnum]
  have hmul : Lmax * (1 - η) * (ε + η * √Lmax) ^ 2 =
      (1 - η) * (√Lmax * ε + η * Lmax) ^ 2 := by
    linear_combination (1 - η) * hnum_sq
  have hden_eq : (1 - η * Lmax) * ((1 - η) * (1 - η * Lmax)) =
      (1 - η) * (1 - η * Lmax) ^ 2 := by ring
  rw [div_mul_div_comm, hmul, hden_eq, div_pow]
  exact mul_div_mul_left _ _ hmG.ne'

end LeverageDuality

/-! ### Section 2: Symplectic Rank, Dickson Decomposition, and `4 ^ h` Character Span -/

section DicksonAndPolar

/-- Real `±1` character of `ZMod 2`: `0 ↦ 1`, `1 ↦ -1`. -/
def zmod2Sign (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

@[simp]
theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

@[simp]
theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [zmod2Sign, h10, ite_false]

/-- `zmod2Sign` converts `ZMod 2` addition into real multiplication. -/
theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
    simp only [add_zero, zero_add, zmod2Sign_zero, zmod2Sign_one,
      show (1 : ZMod 2) + 1 = 0 by decide] <;>
    norm_num

/-- `zmod2Sign` squares to `1`. -/
theorem zmod2Sign_mul_self (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> norm_num

@[simp]
theorem zmod2Sign_sq (a : ZMod 2) : zmod2Sign a ^ 2 = 1 := by
  rw [sq, zmod2Sign_mul_self]

@[simp]
theorem abs_zmod2Sign (a : ZMod 2) : |zmod2Sign a| = 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> norm_num

/-- `zmod2Sign (bitVal (ZMod 2) b)` agrees with `signVal b`. -/
@[simp]
theorem zmod2Sign_bitVal (b : Bool) : zmod2Sign (bitVal (ZMod 2) b) = signVal b := by
  cases b <;> norm_num

/-- In `ZMod 2`, `bitVal (ZMod 2)` sends `Bool` XOR (`+` on `Bool`) to `+`. -/
theorem bitVal_zmod2_add (a b : Bool) :
    bitVal (ZMod 2) (a + b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
  cases a <;> cases b <;> decide

/-- Coordinatewise `AddEquiv` between `BitString n` (`Fin n → Bool`) and `Fin n → ZMod 2`. -/
def bitStringZMod2Equiv (n : ℕ) : BitString n ≃+ (Fin n → ZMod 2) where
  toFun x i := bitVal (ZMod 2) (x i)
  invFun v i := decide (v i = 1)
  left_inv x := by
    ext i
    change decide (bitVal (ZMod 2) (x i) = 1) = x i
    cases x i <;> decide
  right_inv v := by
    ext i
    change bitVal (ZMod 2) (decide (v i = 1)) = v i
    rcases ZMod.eq_zero_or_one (v i) with h | h <;> (rw [h]; decide)
  map_add' x y := by
    ext i
    exact bitVal_zmod2_add (x i) (y i)

/-- Alternating polar form `polarForm Q x y = Q (x + y) + Q x + Q y + Q 0` on `BitString n`. -/
def polarForm {n : ℕ} (Q : BitString n → ZMod 2) (x y : BitString n) : ZMod 2 :=
  Q (x + y) + Q x + Q y + Q 0

/-- Symplectic rank of `Q : BitString n → ZMod 2`: the `ZMod 2`-dimension of the span of rows of
`polarForm Q`. -/
noncomputable def symplecticRank {n : ℕ} (Q : BitString n → ZMod 2) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (polarForm Q)))

/-- On `BitString n`, `x + x = 0`. -/
private theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 := by
  ext i
  change (x i ^^ x i) = false
  simp

/-- `polarForm Q` is symmetric. -/
theorem polarForm_comm {n : ℕ} (Q : BitString n → ZMod 2) (x y : BitString n) :
    polarForm Q x y = polarForm Q y x := by
  simp only [polarForm, add_comm x y]
  ring

/-- `polarForm Q` is alternating (`polarForm Q x x = 0`). -/
@[simp]
theorem polarForm_self {n : ℕ} (Q : BitString n → ZMod 2) (x : BitString n) :
    polarForm Q x x = 0 := by
  simp only [polarForm, bitString_add_self]
  calc
    Q 0 + Q x + Q x + Q 0 = (Q 0 + Q 0) + (Q x + Q x) := by ring
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

@[simp]
theorem polarForm_zero_left {n : ℕ} (Q : BitString n → ZMod 2) (y : BitString n) :
    polarForm Q 0 y = 0 := by
  simp only [polarForm, zero_add]
  calc
    Q y + Q 0 + Q y + Q 0 = (Q y + Q y) + (Q 0 + Q 0) := by ring
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

@[simp]
theorem polarForm_zero_right {n : ℕ} (Q : BitString n → ZMod 2) (x : BitString n) :
    polarForm Q x 0 = 0 := by
  rw [polarForm_comm, polarForm_zero_left]

/-- `polarForm` is additive in `Q`. -/
theorem polarForm_add_fn {n : ℕ} (Q₁ Q₂ : BitString n → ZMod 2) (x y : BitString n) :
    polarForm (Q₁ + Q₂) x y = polarForm Q₁ x y + polarForm Q₂ x y := by
  simp only [polarForm, Pi.add_apply]
  ring

/-- `polarForm` of a `lowDegree (ZMod 2) (Fin n) 1` function vanishes identically. -/
theorem polarForm_eq_zero_of_mem_lowDegree_one {n : ℕ} {L : BitString n → ZMod 2}
    (hL : L ∈ lowDegree (ZMod 2) (Fin n) 1) (x y : BitString n) : polarForm L x y = 0 := by
  induction hL using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    have hS1 : #S ≤ 1 := hS
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with h0 | h1
    · rw [card_eq_zero.mp h0, monomial_empty]
      simp only [polarForm, Pi.one_apply]
      decide
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      simp only [polarForm, monomial_singleton, Pi.add_apply, bitVal_zmod2_add,
        Pi.zero_apply, Bool.zero_eq_false, bitVal_false]
      calc
        bitVal (ZMod 2) (x i) + bitVal (ZMod 2) (y i) + bitVal (ZMod 2) (x i) +
            bitVal (ZMod 2) (y i) + 0
          = (bitVal (ZMod 2) (x i) + bitVal (ZMod 2) (x i)) +
              (bitVal (ZMod 2) (y i) + bitVal (ZMod 2) (y i)) := by ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  | zero => simp only [polarForm, Pi.zero_apply, add_zero]
  | add f g _ _ ihf ihg => rw [polarForm_add_fn, ihf, ihg, add_zero]
  | smul c f _ ihf =>
    have hsm : polarForm (c • f) x y = c * polarForm f x y := by
      simp only [polarForm, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsm, ihf, mul_zero]

/-- For every `Q ∈ lowDegree (ZMod 2) (Fin n) 2`, `polarForm Q` is additive in its first
argument. -/
theorem polarForm_add_left {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (x₁ x₂ y : BitString n) :
    polarForm Q (x₁ + x₂) y = polarForm Q x₁ y + polarForm Q x₂ y := by
  induction hQ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    have hS2 : #S ≤ 2 := hS
    by_cases h1 : #S ≤ 1
    · have hm1 : monomial (ZMod 2) S ∈ lowDegree (ZMod 2) (Fin n) 1 := monomial_mem_lowDegree h1
      simp only [polarForm_eq_zero_of_mem_lowDegree_one hm1, add_zero]
    · have h2 : #S = 2 := by omega
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h2
      have hmon : ∀ z : BitString n,
          monomial (ZMod 2) {i, j} z = bitVal (ZMod 2) (z i) * bitVal (ZMod 2) (z j) := fun z => by
        simp only [monomial, prod_pair hij]
      simp only [polarForm, hmon, Pi.add_apply, bitVal_zmod2_add, Pi.zero_apply,
        Bool.zero_eq_false, bitVal_false, mul_zero]
      have h2z : (2 : ZMod 2) = 0 := by decide
      have h4z : (4 : ZMod 2) = 0 := by decide
      ring_nf
      simp only [h2z, h4z, mul_zero, add_zero]
  | zero => simp only [polarForm, Pi.zero_apply, add_zero]
  | add f g _ _ ihf ihg =>
    simp only [polarForm_add_fn, ihf, ihg]
    ring
  | smul c f _ ihf =>
    have hsm : ∀ u v, polarForm (c • f) u v = c * polarForm f u v := fun u v => by
      simp only [polarForm, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsm, hsm, hsm, ihf, mul_add]

/-- For every `Q ∈ lowDegree (ZMod 2) (Fin n) 2`, `polarForm Q` is additive in its second
argument. -/
theorem polarForm_add_right {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (x y₁ y₂ : BitString n) :
    polarForm Q x (y₁ + y₂) = polarForm Q x y₁ + polarForm Q x y₂ := by
  rw [polarForm_comm Q x (y₁ + y₂), polarForm_add_left hQ,
    polarForm_comm Q y₁ x, polarForm_comm Q y₂ x]

/-- `ZMod 2`-bilinear map `(Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2`
associated to `Q ∈ lowDegree (ZMod 2) (Fin n) 2`. -/
def polarFormBilin {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun u :=
    { toFun := fun v =>
        polarForm Q ((bitStringZMod2Equiv n).symm u) ((bitStringZMod2Equiv n).symm v)
      map_add' := fun v₁ v₂ => by
        rw [map_add]
        exact polarForm_add_right hQ _ _ _
      map_smul' := fun c v => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, map_zero, polarForm_zero_right]
        · simp only [one_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v => ?_
    change polarForm Q ((bitStringZMod2Equiv n).symm (u₁ + u₂))
      ((bitStringZMod2Equiv n).symm v) = _
    rw [map_add]
    exact polarForm_add_left hQ _ _ _
  map_smul' c u := by
    refine LinearMap.ext fun v => ?_
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, map_zero, polarForm_zero_left, LinearMap.zero_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
    · simp only [one_smul, RingHom.id_apply]

/-- `symplecticRank Q` equals `Module.finrank (ZMod 2) (LinearMap.range (polarFormBilin hQ))` when
`Q ∈ lowDegree (ZMod 2) (Fin n) 2`. -/
theorem symplecticRank_eq_finrank_range {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) :
    symplecticRank Q = Module.finrank (ZMod 2) (LinearMap.range (polarFormBilin hQ)) := by
  let pull : ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (BitString n → ZMod 2) :=
    { toFun := fun φ y => φ (bitStringZMod2Equiv n y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective pull := fun φ₁ φ₂ h => by
    refine LinearMap.ext fun v => ?_
    have hy := congr_fun h ((bitStringZMod2Equiv n).symm v)
    simpa only [pull, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.apply_symm_apply] using hy
  have hmap : Submodule.map pull (LinearMap.range (polarFormBilin hQ)) =
      Submodule.span (ZMod 2) (Set.range (polarForm Q)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨φ, ⟨u, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨(bitStringZMod2Equiv n).symm u, ?_⟩
      ext y
      simp only [pull, polarFormBilin, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply]
    · rintro _ ⟨x, rfl⟩
      refine ⟨polarFormBilin hQ (bitStringZMod2Equiv n x), ⟨bitStringZMod2Equiv n x, rfl⟩, ?_⟩
      ext y
      simp only [pull, polarFormBilin, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply]
  rw [symplecticRank, ← hmap]
  exact (Submodule.equivMapOfInjective pull hinj
    (LinearMap.range (polarFormBilin hQ))).symm.finrank_eq

/-- `parityOn S` read in `ZMod 2` equals `∑ i ∈ S, bitVal (ZMod 2) (x i)`. -/
theorem bitVal_zmod2_parityOn {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    bitVal (ZMod 2) (parityOn S x) = ∑ i ∈ S, bitVal (ZMod 2) (x i) := by
  induction S using Finset.induction_on with
  | empty => simp [parityOn]
  | insert i S hi ih =>
    rw [parityOn_insert hi, sum_insert hi, ← ih]
    exact bitVal_zmod2_add (x i) (parityOn S x)

/-- `parityOn S` read in `ZMod 2` has degree at most `1`. -/
theorem bitVal_zmod2_parityOn_mem_lowDegree {n : ℕ} (S : Finset (Fin n)) :
    (fun x : BitString n => bitVal (ZMod 2) (parityOn S x)) ∈ lowDegree (ZMod 2) (Fin n) 1 := by
  have heq : (fun x : BitString n => bitVal (ZMod 2) (parityOn S x)) =
      ∑ i ∈ S, fun x : BitString n => bitVal (ZMod 2) (x i) := by
    ext x
    simp only [bitVal_zmod2_parityOn, Finset.sum_apply]
  rw [heq]
  exact sum_mem_lowDegree S fun i _ => bitVal_mem_lowDegree i

/-- Every `ZMod 2`-linear functional on `Fin n → ZMod 2` evaluates on `bitStringZMod2Equiv n x` as
`bitVal (ZMod 2) (parityOn S x)` for an explicit `S : Finset (Fin n)`. -/
theorem exists_finset_parityOn_of_linear {n : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ S : Finset (Fin n), ∀ x : BitString n,
      φ (bitStringZMod2Equiv n x) = bitVal (ZMod 2) (parityOn S x) := by
  refine ⟨univ.filter fun i : Fin n => φ (Pi.single i 1) = 1, fun x => ?_⟩
  have hexp : bitStringZMod2Equiv n x =
      ∑ i : Fin n, bitVal (ZMod 2) (x i) • Pi.single i (1 : ZMod 2) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, ite_true, bitStringZMod2Equiv, AddEquiv.coe_mk,
      Equiv.coe_fn_mk]
  rw [hexp, map_sum, bitVal_zmod2_parityOn, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact match φ (Pi.single i 1) with | 0 => by simp | 1 => by simp

/-- Base case of Dickson's decomposition: a quadratic with vanishing polar bilinear form is
affine (`symplecticRank Q = 0`). -/
private theorem dickson_affine_of_polarFormBilin_eq_zero {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (hB0 : polarFormBilin hQ = 0) :
    symplecticRank Q = 0 ∧
      ∃ S₀ : Finset (Fin n), ∀ x : BitString n, Q x = Q 0 + bitVal (ZMod 2) (parityOn S₀ x) := by
  have hr0 : symplecticRank Q = 0 := by
    rw [symplecticRank_eq_finrank_range hQ, LinearMap.range_eq_bot.mpr hB0, finrank_bot]
  have hpol0 : ∀ x y : BitString n, polarForm Q x y = 0 := fun x y => by
    have h1 : polarFormBilin hQ (bitStringZMod2Equiv n x) (bitStringZMod2Equiv n y) = 0 := by
      rw [hB0]; rfl
    simpa only [polarFormBilin, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply] using h1
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => Q ((bitStringZMod2Equiv n).symm v) + Q 0
      map_add' := fun v₁ v₂ => by
        rw [map_add]
        set x₁ := (bitStringZMod2Equiv n).symm v₁
        set x₂ := (bitStringZMod2Equiv n).symm v₂
        have hp := hpol0 x₁ x₂
        dsimp only [polarForm] at hp
        have hchar : ∀ z : ZMod 2, 2 * z = 0 :=
          fun z => CharP.cast_eq_zero (ZMod 2) 2 ▸ zero_mul z
        calc
          Q (x₁ + x₂) + Q 0
            = (Q (x₁ + x₂) + Q x₁ + Q x₂ + Q 0) + (Q x₁ + Q 0) + (Q x₂ + Q 0) -
                2 * (Q x₁ + Q x₂ + Q 0) := by ring
          _ = (Q x₁ + Q 0) + (Q x₂ + Q 0) := by rw [hp, hchar, zero_add, sub_zero]
      map_smul' := fun c v => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, map_zero, CharTwo.add_self_eq_zero]
        · simp only [one_smul, RingHom.id_apply] }
  obtain ⟨S₀, hS₀⟩ := exists_finset_parityOn_of_linear φ
  refine ⟨hr0, S₀, fun x => ?_⟩
  have hx := hS₀ x
  dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hx
  rw [AddEquiv.symm_apply_apply] at hx
  have hchar : ∀ z : ZMod 2, 2 * z = 0 := fun z => CharP.cast_eq_zero (ZMod 2) 2 ▸ zero_mul z
  calc
    Q x = Q 0 + (Q x + Q 0) - 2 * Q 0 := by ring
    _ = Q 0 + bitVal (ZMod 2) (parityOn S₀ x) := by rw [hx, hchar, sub_zero]

/-- Rank-drop accounting for one hyperbolic peeling step in Dickson's decomposition: peeling
off a rank-`2` hyperbolic pair `(u, v)` reduces `symplecticRank` by exactly `2`. -/
private theorem dickson_peel_finrank_split {n : ℕ} {Q Q' : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (hQ' : Q' ∈ lowDegree (ZMod 2) (Fin n) 2)
    {u v : Fin n → ZMod 2}
    (huu : polarFormBilin hQ u u = 0) (hvv : polarFormBilin hQ v v = 0)
    (huv : polarFormBilin hQ u v = 1) (hvu : polarFormBilin hQ v u = 1)
    (hB'_eq : ∀ w₁ : Fin n → ZMod 2,
      polarFormBilin hQ' w₁ = polarFormBilin hQ w₁ +
        (polarFormBilin hQ v w₁) • polarFormBilin hQ u +
        (polarFormBilin hQ u w₁) • polarFormBilin hQ v)
    (hB'_uv : ∀ w : Fin n → ZMod 2,
      polarFormBilin hQ' w u = 0 ∧ polarFormBilin hQ' w v = 0) :
    symplecticRank Q = symplecticRank Q' + 2 := by
  set B := polarFormBilin hQ
  set B' := polarFormBilin hQ'
  let gUV : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun p => p.1 • B u + p.2 • B v
      map_add' := fun p q => LinearMap.ext fun z => by
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
        ring
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul,
          RingHom.id_apply] }
  have hg_inj : Function.Injective gUV := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    have hv_eq := LinearMap.congr_fun h v
    have hu_eq := LinearMap.congr_fun h u
    simp only [gUV, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, huu, huv, hvu, hvv, mul_zero, mul_one, add_zero, zero_add] at hv_eq hu_eq
    exact Prod.ext hv_eq hu_eq
  have hsup : LinearMap.range B' ⊔ LinearMap.range gUV = LinearMap.range B := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨w, rfl⟩
      rw [hB'_eq]
      exact add_mem (add_mem ⟨w, rfl⟩ (Submodule.smul_mem _ _ ⟨u, rfl⟩))
        (Submodule.smul_mem _ _ ⟨v, rfl⟩)
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact add_mem (Submodule.smul_mem _ a ⟨u, rfl⟩) (Submodule.smul_mem _ b ⟨v, rfl⟩)
    · rintro _ ⟨w, rfl⟩
      have hdecomp : B w = B' w + gUV (B v w, B u w) := LinearMap.ext fun z => by
        simp only [hB'_eq, gUV, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul]
        have h2z : (2 : ZMod 2) = 0 := by decide
        ring_nf
        simp only [h2z, mul_zero, add_zero]
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨(B v w, B u w), rfl⟩
  have hinf : LinearMap.range B' ⊓ LinearMap.range gUV = ⊥ := by
    rw [eq_bot_iff]
    rintro φ ⟨⟨w, rfl⟩, ⟨⟨a, b⟩, heq⟩⟩
    have h_uv := hB'_uv w
    rw [← heq] at h_uv
    simp only [gUV, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, huu, huv, hvu, hvv, mul_zero, mul_one, add_zero, zero_add] at h_uv
    rw [← heq, h_uv.2, h_uv.1]
    simp only [gUV, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero, Submodule.mem_bot]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range B') (LinearMap.range gUV)
  rw [hsup, hinf, finrank_bot, add_zero] at hmod
  have hg_dim : Module.finrank (ZMod 2) (LinearMap.range gUV) = 2 := by
    rw [← (LinearEquiv.ofInjective gUV hg_inj).finrank_eq, Module.finrank_prod, Module.finrank_self]
  dsimp only [B, B'] at hmod
  rw [symplecticRank_eq_finrank_range hQ, symplecticRank_eq_finrank_range hQ']
  omega

/-- Hyperbolic peeling step of Dickson's decomposition: whenever `polarFormBilin hQ ≠ 0`,
subtracting one product of two linear parities drops `symplecticRank` by exactly `2`. -/
private theorem dickson_peel_hyperbolic_step {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (hB0 : polarFormBilin hQ ≠ 0) :
    ∃ (A₁ A₂ : Finset (Fin n)) (Q' : BitString n → ZMod 2),
      Q' ∈ lowDegree (ZMod 2) (Fin n) 2 ∧
      symplecticRank Q = symplecticRank Q' + 2 ∧
      ∀ x : BitString n,
        Q x = Q' x + bitVal (ZMod 2) (parityOn A₁ x) * bitVal (ZMod 2) (parityOn A₂ x) := by
  set B := polarFormBilin hQ
  obtain ⟨u, hu⟩ : ∃ u, B u ≠ 0 := by by_contra! hall; exact hB0 (LinearMap.ext hall)
  obtain ⟨v, huv_ne⟩ : ∃ v, B u v ≠ 0 := by by_contra! hall; exact hu (LinearMap.ext hall)
  have huv : B u v = 1 := ZMod.eq_one_of_ne_zero huv_ne
  have hvu : B v u = 1 := by
    dsimp only [B, polarFormBilin, LinearMap.coe_mk, AddHom.coe_mk] at huv ⊢
    rw [polarForm_comm]; exact huv
  have huu : B u u = 0 := polarForm_self Q _
  have hvv : B v v = 0 := polarForm_self Q _
  obtain ⟨A₁, hA₁⟩ := exists_finset_parityOn_of_linear (B v)
  obtain ⟨A₂, hA₂⟩ := exists_finset_parityOn_of_linear (B u)
  let P : (Fin n → Bool) → ZMod 2 :=
    (fun x => bitVal (ZMod 2) (parityOn A₁ x)) * (fun x => bitVal (ZMod 2) (parityOn A₂ x))
  have hP_deg : P ∈ lowDegree (ZMod 2) (Fin n) 2 :=
    mul_mem_lowDegree (a := 1) (b := 1) (bitVal_zmod2_parityOn_mem_lowDegree A₁)
      (bitVal_zmod2_parityOn_mem_lowDegree A₂)
  let Q' : (Fin n → Bool) → ZMod 2 := (Q : (Fin n → Bool) → ZMod 2) + P
  have hQ'_deg : Q' ∈ lowDegree (ZMod 2) (Fin n) 2 := add_mem hQ hP_deg
  have hP_val : ∀ w : Fin n → ZMod 2, P ((bitStringZMod2Equiv n).symm w) = B v w * B u w :=
    fun w => by
      dsimp only [P, Pi.mul_apply]
      rw [← hA₁, ← hA₂, AddEquiv.apply_symm_apply]
  have hB'_apply : ∀ w₁ w₂ : Fin n → ZMod 2,
      polarFormBilin hQ'_deg w₁ w₂ = B w₁ w₂ + B v w₁ * B u w₂ + B v w₂ * B u w₁ := fun w₁ w₂ => by
    have hP0 : P 0 = 0 := by
      have h0 := hP_val 0; rw [map_zero, map_zero, zero_mul] at h0; simpa using h0
    have hBw : B w₁ w₂ = polarForm Q ((bitStringZMod2Equiv n).symm w₁)
        ((bitStringZMod2Equiv n).symm w₂) := rfl
    change polarForm (Q + P) ((bitStringZMod2Equiv n).symm w₁)
        ((bitStringZMod2Equiv n).symm w₂) = _
    rw [polarForm_add_fn Q P, ← hBw]
    dsimp only [polarForm]
    rw [← map_add (bitStringZMod2Equiv n).symm w₁ w₂, hP_val, hP_val, hP_val, hP0,
      map_add (B v), map_add (B u)]
    have h2z : (2 : ZMod 2) = 0 := by decide
    ring_nf; simp only [h2z, mul_zero, add_zero]
  have hB'_eq : ∀ w₁ : Fin n → ZMod 2,
      polarFormBilin hQ'_deg w₁ = B w₁ + (B v w₁) • B u + (B u w₁) • B v :=
    fun w₁ => LinearMap.ext fun w₂ => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB'_apply]; ring
  have hB'_uv : ∀ w : Fin n → ZMod 2,
      polarFormBilin hQ'_deg w u = 0 ∧ polarFormBilin hQ'_deg w v = 0 := fun w => by
    have hwu : B w u = B u w := polarForm_comm Q _ _
    have hwv : B w v = B v w := polarForm_comm Q _ _
    simp only [hB'_apply, huu, huv, hvu, hvv, mul_zero, zero_mul, mul_one, one_mul, add_zero]
    exact ⟨by rw [hwu, CharTwo.add_self_eq_zero], by rw [hwv, CharTwo.add_self_eq_zero]⟩
  refine ⟨A₁, A₂, Q', hQ'_deg,
    dickson_peel_finrank_split hQ hQ'_deg huu hvv huv hvu hB'_eq hB'_uv, fun x => ?_⟩
  dsimp only [Q', P, Pi.add_apply, Pi.mul_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Dickson's Symplectic Decomposition Theorem over `𝔽₂` (Exact Rank Form).**
Every quadratic `Q ∈ lowDegree (ZMod 2) (Fin n) 2` has even symplectic rank `2 * k` and decomposes
into `c + parityOn S₀ + ∑_{t : Fin k} parityOn (S₁ t) * parityOn (S₂ t)`. -/
theorem exists_dickson_exact_of_mem_lowDegree_two {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) :
    ∃ (k : ℕ) (c : ZMod 2) (S₀ : Finset (Fin n)) (S₁ S₂ : Fin k → Finset (Fin n)),
      symplecticRank Q = 2 * k ∧
      ∀ x : BitString n,
        Q x = c + bitVal (ZMod 2) (parityOn S₀ x) +
          ∑ t : Fin k, bitVal (ZMod 2) (parityOn (S₁ t) x) *
            bitVal (ZMod 2) (parityOn (S₂ t) x) := by
  suffices hind : ∀ r : ℕ, ∀ {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2),
      symplecticRank Q = r →
      ∃ (k : ℕ) (c : ZMod 2) (S₀ : Finset (Fin n)) (S₁ S₂ : Fin k → Finset (Fin n)),
        r = 2 * k ∧
        ∀ x : BitString n,
          Q x = c + bitVal (ZMod 2) (parityOn S₀ x) +
            ∑ t : Fin k, bitVal (ZMod 2) (parityOn (S₁ t) x) *
              bitVal (ZMod 2) (parityOn (S₂ t) x) from hind (symplecticRank Q) hQ rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro Q hQ hr
    by_cases hB0 : polarFormBilin hQ = 0
    · obtain ⟨hr0, S₀, hS₀⟩ := dickson_affine_of_polarFormBilin_eq_zero hQ hB0
      refine ⟨0, Q 0, S₀, Fin.elim0, Fin.elim0, by omega, fun x => ?_⟩
      simp only [univ_eq_empty, sum_empty, add_zero]
      exact hS₀ x
    · obtain ⟨A₁, A₂, Q', hQ'_deg, hr_split, hQ_eq⟩ := dickson_peel_hyperbolic_step hQ hB0
      obtain ⟨k', c', S₀', S₁', S₂', hr', hQ'_eq⟩ := ih (symplecticRank Q') (by omega) hQ'_deg rfl
      refine ⟨k' + 1, c', S₀', Fin.cons A₁ S₁', Fin.cons A₂ S₂', by omega, fun x => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hQ_eq x, hQ'_eq x]
      ring

/-- Every `Q ∈ lowDegree (ZMod 2) (Fin n) 2` has even symplectic rank. -/
theorem even_symplecticRank {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) : Even (symplecticRank Q) := by
  obtain ⟨k, _, _, _, _, hr, _⟩ := exists_dickson_exact_of_mem_lowDegree_two hQ
  exact ⟨k, by omega⟩

/-- **Dickson Decomposition Bounded by `h`**: if `Q ∈ lowDegree (ZMod 2) (Fin n) 2` satisfies
`symplecticRank Q ≤ 2 * h`, then `Q` decomposes into at most `h` products of linear forms plus an
affine linear form. -/
theorem exists_dickson_decomp_of_symplecticRank_le {n h : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (hr : symplecticRank Q ≤ 2 * h) :
    ∃ (c : ZMod 2) (S₀ : Finset (Fin n)) (S₁ S₂ : Fin h → Finset (Fin n)),
      ∀ x : BitString n,
        Q x = c + bitVal (ZMod 2) (parityOn S₀ x) +
          ∑ t : Fin h, bitVal (ZMod 2) (parityOn (S₁ t) x) *
            bitVal (ZMod 2) (parityOn (S₂ t) x) := by
  obtain ⟨k, c, S₀, A₁, A₂, hk, hQx⟩ := exists_dickson_exact_of_mem_lowDegree_two hQ
  have hkh : k ≤ h := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkh
  refine ⟨c, S₀, Fin.addCases A₁ (fun _ => ∅), Fin.addCases A₂ (fun _ => ∅), fun x => ?_⟩
  rw [hQx x, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, parityOn_empty, bitVal_false, mul_zero,
    sum_const_zero, add_zero]

/-- **4-Character Walsh Identity for Rank-1 Quadratic Products**:
`(-1) ^ (parityOn A x * parityOn B x) = (1 + χ_A x + χ_B x - χ_{A ∆ B} x) / 2`. -/
theorem zmod2Sign_mul_parityOn_eq {n : ℕ} (A B : Finset (Fin n)) (x : BitString n) :
    zmod2Sign (bitVal (ZMod 2) (parityOn A x) * bitVal (ZMod 2) (parityOn B x)) =
      (1 + chi ℝ A x + chi ℝ B x - chi ℝ (symmDiff A B) x) / 2 := by
  rw [← chi_mul_chi, chi_eq_signVal_parityOn, chi_eq_signVal_parityOn]
  cases parityOn A x <;> cases parityOn B x <;> norm_num

/-- Pointwise products of functions in character spans over `A` and `B` lie in the character span
over their pointwise symmetric-difference image `(A ×ˢ B).image (fun p => symmDiff p.1 p.2)`. -/
private theorem mul_mem_span_chi_image_symmDiff {n : ℕ} (A B : Finset (Finset (Fin n)))
    {u v : BitString n → ℝ}
    (hu : u ∈ Submodule.span ℝ (chi ℝ '' (A : Set (Finset (Fin n)))))
    (hv : v ∈ Submodule.span ℝ (chi ℝ '' (B : Set (Finset (Fin n))))) :
    u * v ∈ Submodule.span ℝ
      (chi ℝ ''
        (((A ×ˢ B).image fun p => symmDiff p.1 p.2 : Finset _) : Set (Finset (Fin n)))) := by
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    induction hv using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hg
      have hchi : chi ℝ S * chi ℝ T = chi ℝ (symmDiff S T) := funext (chi_mul_chi S T)
      rw [hchi]
      exact Submodule.subset_span
        ⟨symmDiff S T, mem_image.mpr ⟨(S, T), mem_product.mpr ⟨hS, hT⟩, rfl⟩, rfl⟩
    | zero => simp only [mul_zero, Submodule.zero_mem]
    | add g₁ g₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul r g _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => simp only [zero_mul, Submodule.zero_mem]
  | add f₁ f₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul r f _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

/-- Inductive `4 ^ m` character-span bound for products of `m` rank-`2` quadratic factors
`zmod2Sign (parityOn (A₁ t) x * parityOn (A₂ t) x)`. -/
private theorem exists_finset_card_le_four_pow_prod_pairs {n : ℕ} :
    ∀ (m : ℕ) (A₁ A₂ : Fin m → Finset (Fin n)),
      ∃ B : Finset (Finset (Fin n)), B.Nonempty ∧ #B ≤ 4 ^ m ∧
        (fun x => ∏ t : Fin m,
          zmod2Sign (bitVal (ZMod 2) (parityOn (A₁ t) x) * bitVal (ZMod 2) (parityOn (A₂ t) x))) ∈
          Submodule.span ℝ (chi ℝ '' (B : Set (Finset (Fin n))))
  | 0, _, _ => by
    refine ⟨{∅}, singleton_nonempty ∅, by simp, ?_⟩
    have h1 : (fun _ : BitString n => ∏ _t : Fin 0, (1 : ℝ)) = chi ℝ ∅ := funext fun _ => by simp
    have hmem : chi ℝ (∅ : Finset (Fin n)) ∈
        Submodule.span ℝ (chi ℝ '' (({∅} : Finset (Finset (Fin n))) : Set (Finset (Fin n)))) :=
      Submodule.subset_span ⟨∅, by simp, rfl⟩
    simpa only [prod_empty] using h1.symm ▸ hmem
  | m + 1, A₁, A₂ => by
    obtain ⟨B, hB_ne, hB_card, hB_mem⟩ :=
      exists_finset_card_le_four_pow_prod_pairs m (Fin.tail A₁) (Fin.tail A₂)
    let Qpair : Finset (Finset (Fin n)) := {∅, A₁ 0, A₂ 0, symmDiff (A₁ 0) (A₂ 0)}
    have hQ_ne : Qpair.Nonempty := ⟨∅, by simp [Qpair]⟩
    have hQ_card : #Qpair ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)) 1)
    let C := (Qpair ×ˢ B).image (fun p => symmDiff p.1 p.2)
    refine ⟨C, (hQ_ne.product hB_ne).image _, ?_, ?_⟩
    · calc
        #C ≤ #(Qpair ×ˢ B) := card_image_le
        _ = #Qpair * #B := card_product Qpair B
        _ ≤ 4 * 4 ^ m := Nat.mul_le_mul hQ_card hB_card
        _ = 4 ^ (m + 1) := by rw [pow_succ']
    · have hhead : (fun x =>
          zmod2Sign (bitVal (ZMod 2) (parityOn (A₁ 0) x) * bitVal (ZMod 2) (parityOn (A₂ 0) x))) ∈
          Submodule.span ℝ (chi ℝ '' (Qpair : Set (Finset (Fin n)))) := by
        have heq : (fun x =>
            zmod2Sign (bitVal (ZMod 2) (parityOn (A₁ 0) x) *
              bitVal (ZMod 2) (parityOn (A₂ 0) x))) =
            (1 / 2 : ℝ) • chi ℝ ∅ + (1 / 2 : ℝ) • chi ℝ (A₁ 0) +
              (1 / 2 : ℝ) • chi ℝ (A₂ 0) -
              (1 / 2 : ℝ) • chi ℝ (symmDiff (A₁ 0) (A₂ 0)) := by
          ext x
          rw [zmod2Sign_mul_parityOn_eq]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, chi_empty]
          ring
        rw [heq]
        refine Submodule.sub_mem _ (add_mem (add_mem ?_ ?_) ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp [Qpair], rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A₁ 0, by simp [Qpair], rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A₂ 0, by simp [Qpair], rfl⟩)
        · exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨symmDiff (A₁ 0) (A₂ 0), by simp [Qpair], rfl⟩)
      have hprod_split : (fun x => ∏ t : Fin (m + 1),
          zmod2Sign (bitVal (ZMod 2) (parityOn (A₁ t) x) * bitVal (ZMod 2) (parityOn (A₂ t) x))) =
          (fun x =>
            zmod2Sign (bitVal (ZMod 2) (parityOn (A₁ 0) x) *
              bitVal (ZMod 2) (parityOn (A₂ 0) x))) *
          (fun x => ∏ t : Fin m,
            zmod2Sign (bitVal (ZMod 2) (parityOn (Fin.tail A₁ t) x) *
              bitVal (ZMod 2) (parityOn (Fin.tail A₂ t) x))) := funext fun _ => Fin.prod_univ_succ _
      rw [hprod_split]
      exact mul_mem_span_chi_image_symmDiff Qpair B hhead hB_mem

/-- **Bounded-Dickson-Index `4 ^ h` Character Span**: if `Δ ∈ lowDegree (ZMod 2) (Fin n) 2` has
`symplecticRank Δ ≤ 2 * h`, then `x ↦ zmod2Sign (Δ x)` lies in `Submodule.span ℝ (chi ℝ '' A)` for a
nonempty `A : Finset (Finset (Fin n))` of cardinality at most `4 ^ h`. -/
theorem exists_finset_card_le_four_pow_mem_span_chi {n h : ℕ} {Δ : BitString n → ZMod 2}
    (hΔ : Δ ∈ lowDegree (ZMod 2) (Fin n) 2) (hr : symplecticRank Δ ≤ 2 * h) :
    ∃ A : Finset (Finset (Fin n)), A.Nonempty ∧ #A ≤ 4 ^ h ∧
      (fun x => zmod2Sign (Δ x)) ∈ Submodule.span ℝ (chi ℝ '' (A : Set (Finset (Fin n)))) := by
  obtain ⟨c, S₀, S₁, S₂, hdecomp⟩ := exists_dickson_decomp_of_symplecticRank_le hΔ hr
  obtain ⟨B, hB_ne, hB_card, hB_mem⟩ := exists_finset_card_le_four_pow_prod_pairs h S₁ S₂
  let A := ({S₀} ×ˢ B).image (fun p => symmDiff p.1 p.2)
  refine ⟨A, ((singleton_nonempty S₀).product hB_ne).image _, ?_, ?_⟩
  · calc
      #A ≤ #({S₀} ×ˢ B) := card_image_le
      _ = #B := by rw [card_product, card_singleton, one_mul]
      _ ≤ 4 ^ h := hB_card
  · have hsum_sign : ∀ (m : ℕ) (f : Fin m → ZMod 2),
        zmod2Sign (∑ t : Fin m, f t) = ∏ t : Fin m, zmod2Sign (f t) := by
      intro m f
      induction m with
      | zero => simp [zmod2Sign]
      | succ m ihm => rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, zmod2Sign_add, ihm]
    have hΔ_eq : (fun x => zmod2Sign (Δ x)) =
        zmod2Sign c • (chi ℝ S₀ *
          fun x => ∏ t : Fin h,
            zmod2Sign (bitVal (ZMod 2) (parityOn (S₁ t) x) *
              bitVal (ZMod 2) (parityOn (S₂ t) x))) := by
      ext x
      rw [hdecomp x, zmod2Sign_add, zmod2Sign_add, zmod2Sign_bitVal, ← chi_eq_signVal_parityOn,
        hsum_sign]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]
    rw [hΔ_eq]
    refine Submodule.smul_mem _ _ (mul_mem_span_chi_image_symmDiff {S₀} B ?_ hB_mem)
    exact Submodule.subset_span ⟨S₀, mem_singleton_self S₀, rfl⟩

end DicksonAndPolar

/-! ### Section 3: Flat Quadratic Fourier Spectra and Sharp `4 |A|` Pencil Leverage -/

section QuadPencilLeverage

/-- Uniform probability weight `1 / 2 ^ n` on `BitString n`. -/
noncomputable def unifMu (n : ℕ) (_ : BitString n) : ℝ :=
  1 / 2 ^ n

/-- `unifMu n` is a probability weight on `BitString n`. -/
theorem isProbWeight_unifMu (n : ℕ) : IsProbWeight (unifMu n) := by
  refine ⟨fun _ => by dsimp only [unifMu]; positivity, ?_⟩
  simp only [unifMu, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

/-- `innerMu (unifMu n) f g` equals the uniform expectation `𝔼 x, f x * g x`. -/
theorem innerMu_unifMu_eq_expect {n : ℕ} (f g : BitString n → ℝ) :
    innerMu (unifMu n) f g = 𝔼 x, f x * g x := by
  rw [expect_eq_sum_div_card, card_univ, BitString.card, innerMu, sum_div]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only [unifMu]
  push_cast
  ring

/-- `normSqMu (unifMu n) f` equals the uniform expectation `𝔼 x, f x ^ 2`. -/
theorem normSqMu_unifMu_eq_expect {n : ℕ} (f : BitString n → ℝ) :
    normSqMu (unifMu n) f = 𝔼 x, f x ^ 2 := by
  rw [normSqMu_eq_innerMu, innerMu_unifMu_eq_expect]
  exact expect_congr rfl fun _ _ => (sq _).symm

/-- Shift-differencing formula for squared Fourier coefficients of `x ↦ zmod2Sign (Q x)`. -/
private theorem fourierCoeff_sq_zmod2Sign_shift {n : ℕ} (Q : BitString n → ZMod 2)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => zmod2Sign (Q x)) S ^ 2 =
      𝔼 y : BitString n,
        (chi ℝ S y * zmod2Sign (Q y + Q 0)) * (𝔼 x : BitString n, zmod2Sign (polarForm Q x y)) := by
  set g : BitString n → ℝ := fun x => zmod2Sign (Q x)
  rw [sq]
  dsimp only [fourierCoeff]
  have h1 : (𝔼 x, g x * chi ℝ S x) * (𝔼 z, g z * chi ℝ S z) =
      𝔼 x, 𝔼 y, (g x * chi ℝ S x) * (g (x + y) * chi ℝ S (x + y)) := by
    rw [expect_mul]
    refine expect_congr rfl fun x _ => ?_
    rw [mul_expect]
    exact (Fintype.expect_equiv (Equiv.addLeft x)
      (fun y => g x * chi ℝ S x * (g (x + y) * chi ℝ S (x + y)))
      (fun z => g x * chi ℝ S x * (g z * chi ℝ S z)) fun _ => rfl).symm
  rw [h1, expect_comm]
  refine expect_congr rfl fun y _ => ?_
  have hpoint : ∀ x : BitString n,
      (g x * chi ℝ S x) * (g (x + y) * chi ℝ S (x + y)) =
        (chi ℝ S y * zmod2Sign (Q y + Q 0)) * zmod2Sign (polarForm Q x y) := fun x => by
    have hchi : chi ℝ S x * chi ℝ S (x + y) = chi ℝ S y := by
      rw [chi_add, ← mul_assoc, chi_mul_self, one_mul]
    have hQxy : Q x + Q (x + y) = (Q y + Q 0) + polarForm Q x y := by
      dsimp only [polarForm]
      have h2z : (2 : ZMod 2) = 0 := by decide
      ring_nf; simp only [h2z, mul_zero, add_zero]
    have hg : g x * g (x + y) = zmod2Sign (Q y + Q 0) * zmod2Sign (polarForm Q x y) := by
      dsimp only [g]; rw [← zmod2Sign_add, hQxy, zmod2Sign_add]
    calc
      (g x * chi ℝ S x) * (g (x + y) * chi ℝ S (x + y))
        = (chi ℝ S x * chi ℝ S (x + y)) * (g x * g (x + y)) := by ring
      _ = chi ℝ S y * (zmod2Sign (Q y + Q 0) * zmod2Sign (polarForm Q x y)) := by rw [hchi, hg]
      _ = (chi ℝ S y * zmod2Sign (Q y + Q 0)) * zmod2Sign (polarForm Q x y) := by ring
  simp only [hpoint, ← mul_expect]

/-- Inner character orthogonality for the polar form of a quadratic `Q`: the average of
`zmod2Sign (polarForm Q x y)` over `x` is `1` iff `y` lies in the radical of `polarFormBilin hQ`. -/
private theorem expect_zmod2Sign_polarForm_eq_ite {n : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (y : BitString n)
    [Decidable (polarFormBilin hQ (bitStringZMod2Equiv n y) = 0)] :
    (𝔼 x : BitString n, zmod2Sign (polarForm Q x y)) =
      if polarFormBilin hQ (bitStringZMod2Equiv n y) = 0 then 1 else 0 := by
  set B := polarFormBilin hQ
  split_ifs with hBy
  · have h0 : ∀ x : BitString n, polarForm Q x y = 0 := fun x => by
      have hx : B (bitStringZMod2Equiv n y) (bitStringZMod2Equiv n x) = 0 := by rw [hBy]; rfl
      dsimp only [B, polarFormBilin, LinearMap.coe_mk, AddHom.coe_mk] at hx
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, polarForm_comm] at hx
      exact hx
    simp only [h0, zmod2Sign_zero]
    exact expect_const univ_nonempty 1
  · obtain ⟨u, hu⟩ : ∃ u, B (bitStringZMod2Equiv n y) u ≠ 0 := by
      by_contra! hall; exact hBy (LinearMap.ext hall)
    set x₀ := (bitStringZMod2Equiv n).symm u
    have hx₀ : polarForm Q x₀ y = 1 := by
      have hval : B (bitStringZMod2Equiv n y) u = polarForm Q x₀ y := by
        dsimp only [B, polarFormBilin, LinearMap.coe_mk, AddHom.coe_mk, x₀]
        rw [AddEquiv.symm_apply_apply, polarForm_comm]
      exact hval.symm.trans (ZMod.eq_one_of_ne_zero hu)
    have hneg : (𝔼 x, zmod2Sign (polarForm Q x y)) = -(𝔼 x, zmod2Sign (polarForm Q x y)) := by
      calc
        𝔼 x, zmod2Sign (polarForm Q x y)
          = 𝔼 x, zmod2Sign (polarForm Q (x + x₀) y) :=
            (Fintype.expect_equiv (Equiv.addRight x₀) _ _ fun _ => rfl).symm
        _ = 𝔼 x, -zmod2Sign (polarForm Q x y) := expect_congr rfl fun x _ => by
            rw [polarForm_add_left hQ, zmod2Sign_add, hx₀, zmod2Sign_one, mul_neg_one]
        _ = -(𝔼 x, zmod2Sign (polarForm Q x y)) := expect_neg_distrib univ _
    linarith

/-- Cardinality of the polar-form radical `{y | polarFormBilin hQ y = 0}` is `2 ^ (n - 2 * k)`. -/
private theorem card_filter_polarFormBilin_eq_zero {n k : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (hr : symplecticRank Q = 2 * k) :
    letI := Classical.decEq ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    #(univ.filter fun y : BitString n => polarFormBilin hQ (bitStringZMod2Equiv n y) = 0) =
      2 ^ (n - 2 * k) := by
  classical
  set B := polarFormBilin hQ
  have hrank : 2 * k + Module.finrank (ZMod 2) (LinearMap.ker B) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B
    rw [← symplecticRank_eq_finrank_range hQ, hr, Module.finrank_fin_fun] at h1
    exact h1
  let : Fintype (LinearMap.ker B) := Fintype.ofFinite (LinearMap.ker B)
  have heq : #(univ.filter fun y : BitString n => B (bitStringZMod2Equiv n y) = 0) =
      Fintype.card (LinearMap.ker B) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun y => ⟨bitStringZMod2Equiv n y.val,
          LinearMap.mem_ker.mpr (mem_filter.mp y.property).2⟩
        invFun := fun v => ⟨(bitStringZMod2Equiv n).symm v.val,
          mem_filter.mpr ⟨mem_univ _, by
            rw [AddEquiv.apply_symm_apply]; exact LinearMap.mem_ker.mp v.property⟩⟩
        left_inv := fun y => Subtype.ext (AddEquiv.symm_apply_apply _ _)
        right_inv := fun v => Subtype.ext (AddEquiv.apply_symm_apply _ _) }
  rw [heq, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker B), ZMod.card]
  congr 1
  omega

/-- **Flat Quadratic Fourier Spectrum**: if `Q ∈ lowDegree (ZMod 2) (Fin n) 2` has
`symplecticRank Q = 2 * k`, then every Fourier coefficient of `x ↦ zmod2Sign (Q x)` satisfies
`fourierCoeff (zmod2Sign ∘ Q) S ^ 2 = 0 ∨ fourierCoeff (zmod2Sign ∘ Q) S ^ 2 = 1 / 4 ^ k`. -/
theorem fourierCoeff_sq_zmod2Sign_of_mem_lowDegree_two {n k : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (hr : symplecticRank Q = 2 * k)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => zmod2Sign (Q x)) S ^ 2 = 0 ∨
      fourierCoeff (fun x => zmod2Sign (Q x)) S ^ 2 = 1 / (4 : ℝ) ^ k := by
  classical
  set g : BitString n → ℝ := fun x => zmod2Sign (Q x)
  set B := polarFormBilin hQ
  let K : Finset (BitString n) := univ.filter fun y => B (bitStringZMod2Equiv n y) = 0
  let ψ : BitString n → ℝ := fun y => chi ℝ S y * zmod2Sign (Q y + Q 0)
  have hsumK : fourierCoeff g S ^ 2 = (∑ y ∈ K, ψ y) / 2 ^ n := by
    rw [fourierCoeff_sq_zmod2Sign_shift Q S, expect_eq_sum_div_card, card_univ, BitString.card]
    simp only [Nat.cast_pow, Nat.cast_ofNat, expect_zmod2Sign_polarForm_eq_ite hQ, mul_ite, mul_one,
      mul_zero]
    rw [← sum_filter]
  have hK_add : ∀ {y₁ y₂ : BitString n}, y₁ ∈ K → y₂ ∈ K → y₁ + y₂ ∈ K := fun hy₁ hy₂ => by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_add, map_add, (mem_filter.mp hy₁).2, (mem_filter.mp hy₂).2, add_zero]
  have hψ_mul : ∀ {y₁ y₂ : BitString n}, y₁ ∈ K → y₂ ∈ K → ψ (y₁ + y₂) = ψ y₁ * ψ y₂ := by
    intro y₁ y₂ hy₁ _
    have hpol0 : polarForm Q y₁ y₂ = 0 := by
      have h := LinearMap.congr_fun (mem_filter.mp hy₁).2 (bitStringZMod2Equiv n y₂)
      simpa only [B, polarFormBilin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        AddEquiv.symm_apply_apply] using h
    have hQadd : Q (y₁ + y₂) + Q 0 = (Q y₁ + Q 0) + (Q y₂ + Q 0) := by
      dsimp only [polarForm] at hpol0
      have h2z : (2 : ZMod 2) = 0 := by decide
      calc
        Q (y₁ + y₂) + Q 0
          = (Q (y₁ + y₂) + Q y₁ + Q y₂ + Q 0) + (Q y₁ + Q 0) + (Q y₂ + Q 0) -
              2 * (Q y₁ + Q y₂ + Q 0) := by ring
        _ = (Q y₁ + Q 0) + (Q y₂ + Q 0) := by rw [hpol0, h2z, zero_mul, zero_add, sub_zero]
    dsimp only [ψ]; rw [chi_add, hQadd, zmod2Sign_add]; ring
  by_cases hall1 : ∀ y ∈ K, ψ y = 1
  · right
    have hsum1 : ∑ y ∈ K, ψ y = #K := by
      rw [sum_congr rfl hall1, sum_const, nsmul_eq_mul, mul_one]
    have h2k_le : 2 * k ≤ n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker B
      rw [← symplecticRank_eq_finrank_range hQ, hr, Module.finrank_fin_fun] at h1
      omega
    have hK_card : #K = 2 ^ (n - 2 * k) := card_filter_polarFormBilin_eq_zero hQ hr
    rw [hsumK, hsum1, hK_card]
    push_cast
    have hn_split : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2 * k) * (4 : ℝ) ^ k := by
      calc
        (2 : ℝ) ^ n = (2 : ℝ) ^ ((n - 2 * k) + 2 * k) := by congr 1; omega
        _ = (2 : ℝ) ^ (n - 2 * k) * ((2 ^ 2 : ℝ) ^ k) := by rw [pow_add, pow_mul]
        _ = (2 : ℝ) ^ (n - 2 * k) * (4 : ℝ) ^ k := by norm_num
    rw [hn_split]; field_simp
  · left
    push Not at hall1
    obtain ⟨y₀, hy₀, hne1⟩ := hall1
    have hψ_neg1 : ψ y₀ = -1 := by
      have hsq : ψ y₀ ^ 2 = 1 := by
        dsimp only [ψ]; rw [mul_pow, sq, chi_mul_self, zmod2Sign_sq, one_mul]
      exact (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hsum0 : ∑ y ∈ K, ψ y = -(∑ y ∈ K, ψ y) := by
      calc
        ∑ y ∈ K, ψ y = ∑ y ∈ K, ψ (y + y₀) := (sum_nbij' (fun y => y + y₀) (fun y => y + y₀)
          (fun _ hy => hK_add hy hy₀) (fun _ hy => hK_add hy hy₀)
          (fun _ _ => by rw [add_assoc, bitString_add_self, add_zero])
          (fun _ _ => by rw [add_assoc, bitString_add_self, add_zero]) (fun _ _ => rfl)).symm
        _ = ∑ y ∈ K, -ψ y := sum_congr rfl fun _ hy => by rw [hψ_mul hy hy₀, hψ_neg1, mul_neg_one]
        _ = -(∑ y ∈ K, ψ y) := sum_neg_distrib (s := K) (f := ψ)
    have h0 : ∑ y ∈ K, ψ y = 0 := by linarith
    rw [hsumK, h0, zero_div]

/-- For `Q ∈ lowDegree (ZMod 2) (Fin n) 2` of `symplecticRank Q = 2 * k`, the Fourier support of
`zmod2Sign ∘ Q` has exact cardinality `4 ^ k`. -/
theorem card_fourierSupport_zmod2Sign_of_mem_lowDegree_two {n k : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) 2) (hr : symplecticRank Q = 2 * k) :
    #(univ.filter fun S : Finset (Fin n) => fourierCoeff (fun x => zmod2Sign (Q x)) S ≠ 0) =
      4 ^ k := by
  set g : BitString n → ℝ := fun x => zmod2Sign (Q x)
  set S₀ := univ.filter fun S : Finset (Fin n) => fourierCoeff g S ≠ 0
  have hparseval : ∑ S : Finset (Fin n), fourierCoeff g S ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_fourierCoeff_sq]
    simp only [g, zmod2Sign_sq]
    exact expect_const univ_nonempty 1
  have hval : ∀ S ∈ S₀, fourierCoeff g S ^ 2 = 1 / (4 : ℝ) ^ k := fun S hS => by
    have hne : fourierCoeff g S ≠ 0 := (mem_filter.mp hS).2
    exact (fourierCoeff_sq_zmod2Sign_of_mem_lowDegree_two hQ hr S).resolve_left
      (pow_ne_zero 2 hne)
  have hsplit : ∑ S : Finset (Fin n), fourierCoeff g S ^ 2 = ∑ S ∈ S₀, fourierCoeff g S ^ 2 := by
    refine (sum_subset (subset_univ S₀) fun S _ hnot => ?_).symm
    have h0 : fourierCoeff g S = 0 := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨mem_univ S, hne⟩)
    rw [h0, sq, mul_zero]
  rw [hsplit, sum_congr rfl hval, sum_const, nsmul_eq_mul] at hparseval
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hcast : (#S₀ : ℝ) = (4 : ℝ) ^ k := by
    field_simp at hparseval
    exact hparseval
  exact_mod_cast hcast

/-- Inhomogeneous quadratic-pencil character subspace
`span ℝ ({1} ∪ {x ↦ zmod2Sign (Q₀ x) * χ_S x | S ∈ A})`. -/
noncomputable def quadPencilSpan {n : ℕ} (Q₀ : BitString n → ZMod 2)
    (A : Finset (Finset (Fin n))) : Submodule ℝ (BitString n → ℝ) :=
  Submodule.span ℝ (insert (1 : BitString n → ℝ)
    ((fun S x => zmod2Sign (Q₀ x) * chi ℝ S x) '' (A : Set (Finset (Fin n)))))

/-- Sum-of-squares algebraic inequality for the `m > 4 ^ k / 2` quadratic-pencil leverage case:
for `x = 2 ^ k`, `1 ≤ a`, `t ≤ a`, and `2 * t < x ^ 2`, `(x + t) ^ 2 ≤ 3 * a * (x ^ 2 - t)`. -/
private theorem sq_add_le_three_mul_sub {k t a : ℕ} (ha : 1 ≤ a) (hta : t ≤ a)
    (ht2 : 2 * t < 4 ^ k) :
    ((2 : ℝ) ^ k + t) ^ 2 ≤ 3 * (a : ℝ) * ((4 : ℝ) ^ k - t) := by
  have hx2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht1
  · push_cast
    rw [add_zero, sub_zero, hx2]
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    nlinarith
  · have h4_gt : 2 < 4 ^ k := by omega
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · norm_num at h4_gt
      · omega
    have hx_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have h := Nat.pow_le_pow_right (by omega : 0 < 2) hk1
      exact_mod_cast h
    have hsub_pos : (0 : ℝ) ≤ (4 : ℝ) ^ k - t := by
      have hlt : (t : ℝ) < (4 : ℝ) ^ k := by exact_mod_cast (by omega : t < 4 ^ k)
      linarith
    have ha_ge_t : (t : ℝ) ≤ a := by exact_mod_cast hta
    suffices h_t : ((2 : ℝ) ^ k + t) ^ 2 ≤ 3 * (t : ℝ) * ((4 : ℝ) ^ k - t) by
      exact h_t.trans (mul_le_mul_of_nonneg_right (by linarith) hsub_pos)
    rcases eq_or_lt_of_le (by omega : 1 ≤ t) with rfl | ht_ge2
    · push_cast
      rw [← hx2]
      set x := (2 : ℝ) ^ k
      have h_id : 3 * 1 * (x ^ 2 - 1) - (x + 1) ^ 2 = 2 * (x - 2) * (x + 1) := by ring
      nlinarith
    · have ht2_real : (2 : ℝ) ≤ t := by exact_mod_cast ht_ge2
      have hgap : 2 * (t : ℝ) + 1 ≤ ((2 : ℝ) ^ k) ^ 2 := by
        rw [hx2]
        exact_mod_cast (by omega : 2 * t + 1 ≤ 4 ^ k)
      set x := (2 : ℝ) ^ k
      have h_sos : 3 * (t : ℝ) * (x ^ 2 - t) - (x + t) ^ 2 =
          (t - x) ^ 2 + (3 * t - 2) * (x ^ 2 - (2 * t + 1)) + (t - 2) * (t + 1) := by ring
      rw [← hx2]
      nlinarith [sq_nonneg ((t : ℝ) - x)]

private theorem innerMu_div_const_left {X : Type*} [Fintype X] (μ f g : X → ℝ) (c : ℝ) :
    innerMu μ (fun x => f x / c) g = innerMu μ f g / c := by
  dsimp only [innerMu]
  have hterm : ∀ x, μ x * (f x / c) * g x = (μ x * f x * g x) / c := fun _ => by ring
  simp only [hterm]
  exact (sum_div univ _ c).symm

private theorem innerMu_div_const_right {X : Type*} [Fintype X] (μ f g : X → ℝ) (c : ℝ) :
    innerMu μ f (fun x => g x / c) = innerMu μ f g / c := by
  rw [innerMu_comm, innerMu_div_const_left, innerMu_comm]

private theorem normSqMu_div_const {X : Type*} [Fintype X] (μ f : X → ℝ) (c : ℝ) :
    normSqMu μ (fun x => f x / c) = normSqMu μ f / c ^ 2 := by
  dsimp only [normSqMu]
  have hterm : ∀ x, μ x * (f x / c) ^ 2 = (μ x * f x ^ 2) / c ^ 2 := fun _ => by ring
  simp only [hterm]
  exact (sum_div univ _ (c ^ 2)).symm

/-- The character-shifted quadratic family `{x ↦ zmod2Sign (Q₀ x) * chi ℝ S x | S ∈ A}` is
`unifMu n`-orthonormal. -/
private theorem isOrthonormalMu_quadPencilChars {n : ℕ} (Q₀ : BitString n → ZMod 2)
    (A : Finset (Finset (Fin n))) :
    IsOrthonormalMu (unifMu n) (fun (S : A) x => zmod2Sign (Q₀ x) * chi ℝ S.val x) := fun S T => by
  rw [innerMu_unifMu_eq_expect]
  have hprod : ∀ x, (zmod2Sign (Q₀ x) * chi ℝ S.val x) * (zmod2Sign (Q₀ x) * chi ℝ T.val x) =
      chi ℝ S.val x * chi ℝ T.val x := fun x => by
    calc
      (zmod2Sign (Q₀ x) * chi ℝ S.val x) * (zmod2Sign (Q₀ x) * chi ℝ T.val x)
        = zmod2Sign (Q₀ x) ^ 2 * (chi ℝ S.val x * chi ℝ T.val x) := by ring
      _ = chi ℝ S.val x * chi ℝ T.val x := by rw [zmod2Sign_sq, one_mul]
  simp only [hprod, expect_chi_mul_chi]
  by_cases hST : S = T
  · subst hST; simp only [ite_true]
  · have hval : S.val ≠ T.val := fun hv => hST (Subtype.ext hv)
    simp only [hST, hval, ite_false]

/-- Fourier expansion of the constant function `1` in the `g₀`-twisted character basis over the
Fourier support `S₀` of `g₀ = zmod2Sign ∘ Q₀`. -/
private theorem quadPencil_one_eq_sum_fourierSupport {n : ℕ} (Q₀ : BitString n → ZMod 2)
    (x : BitString n) :
    letI := Classical.decEq ℝ
    let g₀ : BitString n → ℝ := fun y => zmod2Sign (Q₀ y)
    let S₀ := univ.filter fun S : Finset (Fin n) => fourierCoeff g₀ S ≠ 0
    (1 : ℝ) = ∑ S ∈ S₀, fourierCoeff g₀ S * (g₀ x * chi ℝ S x) := by
  classical
  intro g₀ S₀
  have hf := sum_fourierCoeff_mul_chi g₀ x
  have hsupp : ∑ S : Finset (Fin n), fourierCoeff g₀ S * chi ℝ S x =
      ∑ S ∈ S₀, fourierCoeff g₀ S * chi ℝ S x := by
    refine (sum_subset (subset_univ S₀) fun S _ hnot => ?_).symm
    have h0 : fourierCoeff g₀ S = 0 := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨mem_univ S, hne⟩)
    rw [h0, zero_mul]
  calc
    (1 : ℝ) = g₀ x * g₀ x := by rw [← sq, zmod2Sign_sq]
    _ = g₀ x * (∑ S ∈ S₀, fourierCoeff g₀ S * chi ℝ S x) := by rw [← hsupp, hf]
    _ = ∑ S ∈ S₀, fourierCoeff g₀ S * (g₀ x * chi ℝ S x) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

/-- Orthogonality and `L²(unifMu n)` squared norm of the off-`A` Fourier residual `r_perp`. -/
private theorem quadPencil_residual_ortho_and_normSq {n k : ℕ} (Q₀ : BitString n → ZMod 2)
    (A M : Finset (Finset (Fin n))) (hdisj : ∀ U ∈ M, U ∉ A)
    (hcoeff_sq : ∀ U ∈ M, fourierCoeff (fun x => zmod2Sign (Q₀ x)) U ^ 2 = 1 / (4 : ℝ) ^ k) :
    let g₀ : BitString n → ℝ := fun x => zmod2Sign (Q₀ x)
    let r_perp : BitString n → ℝ := fun x => ∑ S ∈ M, fourierCoeff g₀ S * (g₀ x * chi ℝ S x)
    (∀ S : A, innerMu (unifMu n) r_perp (fun x => g₀ x * chi ℝ S.val x) = 0) ∧
      normSqMu (unifMu n) r_perp = (#M : ℝ) / (4 : ℝ) ^ k := by
  intro g₀ r_perp
  have hprod : ∀ U V x,
      (g₀ x * chi ℝ U x) * (g₀ x * chi ℝ V x) = chi ℝ U x * chi ℝ V x := fun U V x => by
    calc
      (g₀ x * chi ℝ U x) * (g₀ x * chi ℝ V x)
        = g₀ x ^ 2 * (chi ℝ U x * chi ℝ V x) := by ring
      _ = chi ℝ U x * chi ℝ V x := by rw [zmod2Sign_sq, one_mul]
  refine ⟨fun S => ?_, ?_⟩
  · rw [innerMu_unifMu_eq_expect]
    have hexp : (𝔼 x, r_perp x * (g₀ x * chi ℝ S.val x)) =
        ∑ U ∈ M, fourierCoeff g₀ U * (𝔼 x, (g₀ x * chi ℝ U x) * (g₀ x * chi ℝ S.val x)) := by
      dsimp only [r_perp]; simp only [sum_mul, mul_assoc]; rw [expect_sum_comm]
      exact sum_congr rfl fun _ _ => by rw [← mul_expect]
    rw [hexp]
    refine sum_eq_zero fun U hU => ?_
    have hne : U ≠ S.val := fun heq => hdisj U hU (heq ▸ S.property)
    simp only [hprod, expect_chi_mul_chi, hne, ite_false, mul_zero]
  · rw [normSqMu_unifMu_eq_expect]
    have hexp : (𝔼 x, r_perp x ^ 2) =
        ∑ U ∈ M, ∑ V ∈ M,
          fourierCoeff g₀ U * fourierCoeff g₀ V *
            (𝔼 x, (g₀ x * chi ℝ U x) * (g₀ x * chi ℝ V x)) := by
      have hsq : ∀ x, r_perp x ^ 2 =
          ∑ U ∈ M, ∑ V ∈ M,
            fourierCoeff g₀ U * fourierCoeff g₀ V *
              ((g₀ x * chi ℝ U x) * (g₀ x * chi ℝ V x)) := fun x => by
        dsimp only [r_perp]; rw [sq, sum_mul]
        refine sum_congr rfl fun _ _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      simp only [hsq]; rw [expect_sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [expect_sum_comm]; exact sum_congr rfl fun _ _ => by rw [← mul_expect]
    rw [hexp]
    have hdiag : ∀ U ∈ M,
        (∑ V ∈ M, fourierCoeff g₀ U * fourierCoeff g₀ V *
          (𝔼 x, (g₀ x * chi ℝ U x) * (g₀ x * chi ℝ V x))) = 1 / (4 : ℝ) ^ k := fun U hU => by
      simp only [hprod, expect_chi_mul_chi, mul_ite, mul_one, mul_zero, sum_ite_eq, hU, ite_true,
        ← sq]
      exact hcoeff_sq U hU
    rw [sum_congr rfl hdiag, sum_const, nsmul_eq_mul, mul_one_div]

/-- Pointwise bound `(r_perp x / σ) ^ 2 ≤ 3 * #A` for the normalized off-`A` quadratic residual. -/
private theorem quadPencil_residual_pointwise_sq_le {n k : ℕ} (Q₀ : BitString n → ZMod 2)
    (A S₀ : Finset (Finset (Fin n))) (hA_ge1 : 1 ≤ #A) (hS₀_card : #S₀ = 4 ^ k)
    (hM_pos : 1 ≤ #(S₀ \ A))
    (hcoeff_abs : ∀ S ∈ S₀, |fourierCoeff (fun x => zmod2Sign (Q₀ x)) S| = 1 / (2 : ℝ) ^ k)
    (hr_perp_alt : ∀ x : BitString n,
      (∑ S ∈ S₀ \ A, fourierCoeff (fun y => zmod2Sign (Q₀ y)) S *
        (zmod2Sign (Q₀ x) * chi ℝ S x)) =
      1 - ∑ S ∈ S₀ ∩ A, fourierCoeff (fun y => zmod2Sign (Q₀ y)) S *
        (zmod2Sign (Q₀ x) * chi ℝ S x))
    (x : BitString n) :
    let g₀ : BitString n → ℝ := fun y => zmod2Sign (Q₀ y)
    let r_perp : BitString n → ℝ := fun y => ∑ S ∈ S₀ \ A, fourierCoeff g₀ S * (g₀ y * chi ℝ S y)
    let σ := √((#(S₀ \ A) : ℝ) / (4 : ℝ) ^ k)
    (r_perp x / σ) ^ 2 ≤ 3 * #A := by
  intro g₀ r_perp σ
  set M := S₀ \ A
  set Tset := S₀ ∩ A
  set m := #M
  set t := #Tset
  have hTM_card : t + m = 4 ^ k := by
    simpa only [Tset, M, t, m, hS₀_card] using card_inter_add_card_sdiff S₀ A
  have hT_le_A : t ≤ #A := card_le_card inter_subset_right
  have hσ_sq : σ ^ 2 = (m : ℝ) / (4 : ℝ) ^ k := Real.sq_sqrt (by positivity)
  have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have habs_sum : ∀ U ⊆ S₀,
      |∑ S ∈ U, fourierCoeff g₀ S * (g₀ x * chi ℝ S x)| ≤ (#U : ℝ) / (2 : ℝ) ^ k :=
    fun U hU => (abs_sum_le_sum_abs _ _).trans <| by
      have hterm : ∀ S ∈ U, |fourierCoeff g₀ S * (g₀ x * chi ℝ S x)| = 1 / (2 : ℝ) ^ k :=
        fun S hS => by
          rw [abs_mul, abs_mul, hcoeff_abs S (hU hS), abs_zmod2Sign, abs_chi, mul_one, mul_one]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one_div]
  rw [div_pow, hσ_sq]
  by_cases hm_small : 2 * m ≤ 4 ^ k
  · have hm_le_A : (m : ℝ) ≤ #A := by exact_mod_cast (by omega : m ≤ t).trans hT_le_A
    have habs_M : |r_perp x| ≤ (m : ℝ) / (2 : ℝ) ^ k := habs_sum M sdiff_subset
    have hsq_M : r_perp x ^ 2 ≤ (m : ℝ) ^ 2 / (4 : ℝ) ^ k := by
      simpa only [sq_abs, div_pow, h4] using pow_le_pow_left₀ (abs_nonneg _) habs_M 2
    have hdiv : r_perp x ^ 2 / ((m : ℝ) / (4 : ℝ) ^ k) ≤ m := by
      rw [div_le_iff₀ (div_pos (by exact_mod_cast hM_pos) (by positivity))]
      exact hsq_M.trans_eq (by ring)
    linarith
  · have ht_small : 2 * t < 4 ^ k := by omega
    have habs_T : |r_perp x| ≤ 1 + (t : ℝ) / (2 : ℝ) ^ k := by
      dsimp only [r_perp]
      rw [hr_perp_alt x]
      have hsub := abs_sub (1 : ℝ) (∑ S ∈ Tset, fourierCoeff g₀ S * (g₀ x * chi ℝ S x))
      have hsum_abs := habs_sum Tset inter_subset_left
      rw [abs_one] at hsub
      linarith
    have hsq_T : r_perp x ^ 2 ≤ (((2 : ℝ) ^ k + t) / (2 : ℝ) ^ k) ^ 2 := by
      have heq1 : 1 + (t : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k + t) / (2 : ℝ) ^ k := by field_simp
      rw [← heq1, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_T 2
    rw [div_le_iff₀ (div_pos (by exact_mod_cast hM_pos) (by positivity))]
    have hm_eq : (m : ℝ) = (4 : ℝ) ^ k - t := by
      have hc : (t : ℝ) + m = (4 : ℝ) ^ k := by exact_mod_cast hTM_card
      linarith
    have hsos := sq_add_le_three_mul_sub hA_ge1 hT_le_A ht_small
    calc
      r_perp x ^ 2 ≤ ((2 : ℝ) ^ k + t) ^ 2 / (4 : ℝ) ^ k := by simpa only [div_pow, h4] using hsq_T
      _ ≤ (3 * (#A : ℝ) * ((4 : ℝ) ^ k - t)) / (4 : ℝ) ^ k := by gcongr
      _ = 3 * (#A : ℝ) * ((m : ℝ) / (4 : ℝ) ^ k) := by rw [← hm_eq]; ring

/-- Correlation bound `innerMu μ F (r_perp / σ) ^ 2 ≤ #A * ε ^ 2` for any centered target `F`
whose correlations with all `g₀ * χ_S` are bounded by `ε`. -/
private theorem quadPencil_residual_innerMu_sq_le {n k : ℕ} (Q₀ : BitString n → ZMod 2)
    (A S₀ : Finset (Finset (Fin n))) (hS₀_card : #S₀ = 4 ^ k) (hM_pos : 1 ≤ #(S₀ \ A))
    (hcoeff_abs : ∀ S ∈ S₀, |fourierCoeff (fun x => zmod2Sign (Q₀ x)) S| = 1 / (2 : ℝ) ^ k)
    (hr_perp_alt : ∀ x : BitString n,
      (∑ S ∈ S₀ \ A, fourierCoeff (fun y => zmod2Sign (Q₀ y)) S *
        (zmod2Sign (Q₀ x) * chi ℝ S x)) =
      1 - ∑ S ∈ S₀ ∩ A, fourierCoeff (fun y => zmod2Sign (Q₀ y)) S *
        (zmod2Sign (Q₀ x) * chi ℝ S x))
    {μ F : BitString n → ℝ} {ε : ℝ} (hF1 : innerMu μ F 1 = 0)
    (hcorr : ∀ S : Finset (Fin n),
      |innerMu μ F (fun x => zmod2Sign (Q₀ x) * chi ℝ S x)| ≤ ε) :
    let g₀ : BitString n → ℝ := fun y => zmod2Sign (Q₀ y)
    let r_perp : BitString n → ℝ := fun y => ∑ S ∈ S₀ \ A, fourierCoeff g₀ S * (g₀ y * chi ℝ S y)
    let σ := √((#(S₀ \ A) : ℝ) / (4 : ℝ) ^ k)
    innerMu μ F (fun x => r_perp x / σ) ^ 2 ≤ #A * ε ^ 2 := by
  intro g₀ r_perp σ
  set M := S₀ \ A
  set Tset := S₀ ∩ A
  set m := #M
  set t := #Tset
  have hTM_card : t + m = 4 ^ k := by
    simpa only [Tset, M, t, m, hS₀_card] using card_inter_add_card_sdiff S₀ A
  have hT_le_A : t ≤ #A := card_le_card inter_subset_right
  have hσ_sq : σ ^ 2 = (m : ℝ) / (4 : ℝ) ^ k := Real.sq_sqrt (by positivity)
  rw [innerMu_div_const_right, div_pow, hσ_sq,
    div_le_iff₀ (div_pos (by exact_mod_cast hM_pos) (by positivity))]
  have hbound_set : ∀ U ⊆ S₀, (#U : ℝ) ≤ #A → (#U : ℝ) ≤ m →
      |innerMu μ F r_perp| =
        |∑ S ∈ U, fourierCoeff g₀ S * innerMu μ F (fun x => g₀ x * chi ℝ S x)| →
      innerMu μ F r_perp ^ 2 ≤ (#A : ℝ) * ε ^ 2 * ((m : ℝ) / (4 : ℝ) ^ k) := by
    intro U hU hU_A hU_m hU_eq
    have habs_in : |innerMu μ F r_perp| ≤ (#U : ℝ) * ε / (2 : ℝ) ^ k := by
      rw [hU_eq]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ S ∈ U, |fourierCoeff g₀ S * innerMu μ F (fun x => g₀ x * chi ℝ S x)|
          ≤ ∑ _S ∈ U, (1 / (2 : ℝ) ^ k) * ε := sum_le_sum fun S hS => by
            rw [abs_mul, hcoeff_abs S (hU hS)]
            exact mul_le_mul_of_nonneg_left (hcorr S) (by positivity)
        _ = (#U : ℝ) * ε / (2 : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]; ring
    have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hsq_in : innerMu μ F r_perp ^ 2 ≤ (#U : ℝ) ^ 2 * ε ^ 2 / (4 : ℝ) ^ k := by
      simpa only [sq_abs, div_pow, mul_pow, h4] using pow_le_pow_left₀ (abs_nonneg _) habs_in 2
    calc
      innerMu μ F r_perp ^ 2 ≤ (#U : ℝ) ^ 2 * ε ^ 2 / (4 : ℝ) ^ k := hsq_in
      _ = (#U : ℝ) * ε ^ 2 * ((#U : ℝ) / (4 : ℝ) ^ k) := by ring
      _ ≤ (#A : ℝ) * ε ^ 2 * ((m : ℝ) / (4 : ℝ) ^ k) := by gcongr
  by_cases hm_small : 2 * m ≤ 4 ^ k
  · have hm_le_A : (m : ℝ) ≤ #A := by exact_mod_cast (by omega : m ≤ t).trans hT_le_A
    refine hbound_set M sdiff_subset hm_le_A le_rfl ?_
    congr 1
    have hexp : ∀ x, μ x * F x * r_perp x =
        ∑ S ∈ M, fourierCoeff g₀ S * (μ x * F x * (g₀ x * chi ℝ S x)) := fun x => by
      dsimp only [r_perp]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    dsimp only [innerMu]; simp only [hexp]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum univ _ _).symm
  · refine hbound_set Tset inter_subset_left (by exact_mod_cast hT_le_A)
      (by exact_mod_cast (by omega : t ≤ m)) ?_
    have hlin : innerMu μ F r_perp =
        -(∑ S ∈ Tset, fourierCoeff g₀ S * innerMu μ F (fun x => g₀ x * chi ℝ S x)) := by
      have hexp : ∀ x, μ x * F x * r_perp x =
          μ x * F x * 1 - ∑ S ∈ Tset, fourierCoeff g₀ S * (μ x * F x * (g₀ x * chi ℝ S x)) :=
        fun x => by
          dsimp only [r_perp]
          rw [hr_perp_alt x, mul_sub, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
      dsimp only [innerMu]; simp only [hexp, sum_sub_distrib]
      rw [show (∑ x, μ x * F x * 1) = 0 from hF1, zero_sub, sum_comm]
      congr 1; exact sum_congr rfl fun _ _ => (mul_sum univ _ _).symm
    rw [hlin, abs_neg]

/-- Extending `{g₀ * χ_S | S ∈ A}` by `r_norm = r_perp / σ` spans `quadPencilSpan Q₀ A`. -/
private theorem quadPencil_span_le_option {n : ℕ} (Q₀ : BitString n → ZMod 2)
    (A S₀ : Finset (Finset (Fin n))) {σ : ℝ} (hσ_ne : σ ≠ 0)
    (hr_perp_alt : ∀ x : BitString n,
      (∑ S ∈ S₀ \ A, fourierCoeff (fun y => zmod2Sign (Q₀ y)) S *
        (zmod2Sign (Q₀ x) * chi ℝ S x)) =
      1 - ∑ S ∈ S₀ ∩ A, fourierCoeff (fun y => zmod2Sign (Q₀ y)) S *
        (zmod2Sign (Q₀ x) * chi ℝ S x)) :
    let g₀ : BitString n → ℝ := fun y => zmod2Sign (Q₀ y)
    let uA : A → BitString n → ℝ := fun S x => g₀ x * chi ℝ S.val x
    let r_norm : BitString n → ℝ :=
      fun x => (∑ S ∈ S₀ \ A, fourierCoeff g₀ S * (g₀ x * chi ℝ S x)) / σ
    quadPencilSpan Q₀ A ≤
      Submodule.span ℝ (Set.range fun o : Option A => o.elim r_norm uA) := by
  classical
  intro g₀ uA r_norm
  set Tset := S₀ ∩ A
  refine Submodule.span_le.mpr ?_
  rintro v (rfl | ⟨S, hSA, rfl⟩)
  · have hone_eq : (1 : BitString n → ℝ) =
        σ • r_norm + ∑ S : A, (if S.val ∈ Tset then fourierCoeff g₀ S.val else 0) • uA S := by
      ext x
      simp only [Pi.one_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ite_mul,
        zero_mul]
      have hrn : σ * r_norm x = ∑ S ∈ S₀ \ A, fourierCoeff g₀ S * (g₀ x * chi ℝ S x) :=
        mul_div_cancel₀ _ hσ_ne
      rw [hrn, hr_perp_alt x]
      have hsumT : (∑ S : A, if S.val ∈ Tset then fourierCoeff g₀ S.val * uA S x else 0) =
          ∑ S ∈ Tset, fourierCoeff g₀ S * (g₀ x * chi ℝ S x) := by
        have hcoe := sum_coe_sort A
          (fun S => if S ∈ Tset then fourierCoeff g₀ S * (g₀ x * chi ℝ S x) else 0)
        rw [hcoe, ← sum_filter, filter_mem_eq_inter, inter_comm,
          inter_eq_left.mpr inter_subset_right]
      linarith
    rw [hone_eq]
    refine add_mem (Submodule.smul_mem _ σ (Submodule.subset_span ⟨none, rfl⟩)) ?_
    exact Submodule.sum_mem _ fun S _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨some S, rfl⟩)
  · exact Submodule.subset_span ⟨some ⟨S, hSA⟩, rfl⟩

/-- Orthonormal basis construction for `quadPencilSpan Q₀ A`: either `1` lies in the character span
`W`, or normalizing `r_⊥ = ∑_{S ∈ S₀ \ A} ĝ₀(S) * (g₀ * χ_S)` extends `{g₀ * χ_S | S ∈ A}` to an
explicit `U`-orthonormal spanning family with `u_∞ x ^ 2 ≤ 3 * #A`. -/
private theorem exists_orthonormal_quadPencilSpan {n : ℕ} {Q₀ : BitString n → ZMod 2}
    (hQ₀ : Q₀ ∈ lowDegree (ZMod 2) (Fin n) 2) {A : Finset (Finset (Fin n))} (hA : A.Nonempty) :
    let g₀ : BitString n → ℝ := fun x => zmod2Sign (Q₀ x)
    let uA : A → BitString n → ℝ := fun S x => g₀ x * chi ℝ S.val x
    (quadPencilSpan Q₀ A ≤ Submodule.span ℝ (Set.range uA) ∧
        IsOrthonormalMu (unifMu n) uA) ∨
      ∃ r_norm : BitString n → ℝ,
        IsOrthonormalMu (unifMu n) (fun o : Option A => o.elim r_norm uA) ∧
        quadPencilSpan Q₀ A ≤
          Submodule.span ℝ (Set.range fun o : Option A => o.elim r_norm uA) ∧
        (∀ x, r_norm x ^ 2 ≤ 3 * #A) ∧
        ∀ (μ F : BitString n → ℝ) (ε : ℝ),
          0 ≤ ε → innerMu μ F 1 = 0 →
          (∀ S : Finset (Fin n), |innerMu μ F (fun x => g₀ x * chi ℝ S x)| ≤ ε) →
          innerMu μ F r_norm ^ 2 ≤ #A * ε ^ 2 := by
  classical
  intro g₀ uA
  obtain ⟨k, _, _, _, _, hrk, _⟩ := exists_dickson_exact_of_mem_lowDegree_two hQ₀
  have huA_ortho : IsOrthonormalMu (unifMu n) uA := isOrthonormalMu_quadPencilChars Q₀ A
  set S₀ := univ.filter fun S : Finset (Fin n) => fourierCoeff g₀ S ≠ 0
  have hS₀_card : #S₀ = 4 ^ k := card_fourierSupport_zmod2Sign_of_mem_lowDegree_two hQ₀ hrk
  have hcoeff_sq : ∀ S ∈ S₀, fourierCoeff g₀ S ^ 2 = 1 / (4 : ℝ) ^ k := fun S hS =>
    (fourierCoeff_sq_zmod2Sign_of_mem_lowDegree_two hQ₀ hrk S).resolve_left
      (pow_ne_zero 2 (mem_filter.mp hS).2)
  have hcoeff_abs : ∀ S ∈ S₀, |fourierCoeff g₀ S| = 1 / (2 : ℝ) ^ k := fun S hS => by
    have hrhs : (1 / (4 : ℝ) ^ k) = (1 / (2 : ℝ) ^ k) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [← Real.sqrt_sq_eq_abs, hcoeff_sq S hS, hrhs, Real.sqrt_sq (by positivity)]
  set M := S₀ \ A
  by_cases hM_empty : M = ∅
  · left
    refine ⟨Submodule.span_le.mpr ?_, huA_ortho⟩
    rintro v (rfl | ⟨S, hSA, rfl⟩)
    · have hS₀_sub : S₀ ⊆ A := sdiff_eq_empty_iff_subset.mp hM_empty
      have hone_eq : (1 : BitString n → ℝ) =
          ∑ S : A, (if S.val ∈ S₀ then fourierCoeff g₀ S.val else 0) • uA S := by
        ext x
        rw [Pi.one_apply, quadPencil_one_eq_sum_fourierSupport Q₀ x]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul]
        have hcoe := sum_coe_sort A
          (fun S => if S ∈ S₀ then fourierCoeff g₀ S * (g₀ x * chi ℝ S x) else 0)
        rw [hcoe, ← sum_filter, filter_mem_eq_inter, inter_comm, inter_eq_left.mpr hS₀_sub]
      rw [hone_eq]
      exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
    · exact Submodule.subset_span ⟨⟨S, hSA⟩, rfl⟩
  · right
    have hm_pos : 1 ≤ #M := Finset.card_pos.mpr (ne_empty_iff_nonempty.mp hM_empty)
    let r_perp : BitString n → ℝ := fun x => ∑ S ∈ M, fourierCoeff g₀ S * (g₀ x * chi ℝ S x)
    have hr_perp_alt : ∀ x : BitString n,
        r_perp x = 1 - ∑ S ∈ S₀ ∩ A, fourierCoeff g₀ S * (g₀ x * chi ℝ S x) := fun x => by
      have h1 := quadPencil_one_eq_sum_fourierSupport Q₀ x
      have hsplit := sum_inter_add_sum_sdiff S₀ A
        (fun S => fourierCoeff g₀ S * (g₀ x * chi ℝ S x))
      dsimp only [r_perp, M, S₀, g₀] at hsplit h1 ⊢; linarith
    set σ := √((#M : ℝ) / (4 : ℝ) ^ k)
    have hσ_sq : σ ^ 2 = (#M : ℝ) / (4 : ℝ) ^ k := Real.sq_sqrt (by positivity)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hm_pos) (by positivity))
    let r_norm : BitString n → ℝ := fun x => r_perp x / σ
    obtain ⟨hr_ortho, hr_norm⟩ := quadPencil_residual_ortho_and_normSq Q₀ A M
      (fun _ hU => (mem_sdiff.mp hU).2) (fun U hU => hcoeff_sq U (mem_sdiff.mp hU).1)
    refine ⟨r_norm, fun o₁ o₂ => ?_, quadPencil_span_le_option Q₀ A S₀ hσ_pos.ne' hr_perp_alt,
      quadPencil_residual_pointwise_sq_le Q₀ A S₀ (Finset.card_pos.mpr hA) hS₀_card hm_pos
        hcoeff_abs hr_perp_alt,
      fun μ F ε _hε0 hF1 hcorr =>
        quadPencil_residual_innerMu_sq_le Q₀ A S₀ hS₀_card hm_pos hcoeff_abs hr_perp_alt hF1
          hcorr⟩
    cases o₁ with
    | none =>
      cases o₂ with
      | none =>
        simp only [Option.elim_none, ite_true, ← normSqMu_eq_innerMu]
        rw [normSqMu_div_const, hr_norm, ← hσ_sq, div_self (pow_ne_zero 2 hσ_pos.ne')]
      | some S =>
        simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ite_false]
        rw [innerMu_div_const_left, hr_ortho S, zero_div]
    | some S =>
      cases o₂ with
      | none =>
        simp only [Option.elim_some, Option.elim_none, reduceCtorEq, ite_false]
        rw [innerMu_div_const_right, innerMu_comm, hr_ortho S, zero_div]
      | some T =>
        simp only [Option.elim_some]
        by_cases hST : S = T
        · subst hST; simpa only [ite_true] using huA_ortho S S
        · have hne : (some S : Option A) ≠ some T := (Option.some_injective A).ne hST
          simpa only [hne, hST, ite_false] using huA_ortho S T

/-- **Sharp `4 |A|` Uniform Leverage Bound on `quadPencilSpan Q₀ A` (`K1`)**:
for every `Q₀ ∈ lowDegree (ZMod 2) (Fin n) 2` and nonempty `A : Finset (Finset (Fin n))`,
`HasLeverageBound (quadPencilSpan Q₀ A) (unifMu n) (4 * #A)`. -/
theorem hasLeverageBound_quadPencilSpan_unifMu {n : ℕ} {Q₀ : BitString n → ZMod 2}
    (hQ₀ : Q₀ ∈ lowDegree (ZMod 2) (Fin n) 2) {A : Finset (Finset (Fin n))} (hA : A.Nonempty) :
    HasLeverageBound (quadPencilSpan Q₀ A) (unifMu n) (4 * #A) := by
  rcases exists_orthonormal_quadPencilSpan hQ₀ hA with ⟨hsub, hortho⟩ |
      ⟨r_norm, hortho, hsub, hr_sq, _⟩
  · refine HasLeverageBound.mono_subspace hsub
      (hasLeverageBound_span_orthonormal (isProbWeight_unifMu n).1 hortho fun x _ => ?_)
    have hchr : christoffelMu (fun S : A => fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) x = #A := by
      dsimp only [christoffelMu]
      have h1 : ∀ S : A, (zmod2Sign (Q₀ x) * chi ℝ S.val x) ^ 2 = 1 := fun S => by
        rw [mul_pow, zmod2Sign_sq, sq, chi_mul_self, one_mul]
      simp only [h1, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    rw [hchr]
    have h0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    linarith
  · refine HasLeverageBound.mono_subspace hsub
      (hasLeverageBound_span_orthonormal (isProbWeight_unifMu n).1 hortho fun x _ => ?_)
    have hchr : christoffelMu
        (fun o : Option A => o.elim r_norm fun S x => zmod2Sign (Q₀ x) * chi ℝ S.val x) x =
        r_norm x ^ 2 + #A := by
      dsimp only [christoffelMu]
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      have h1 : ∀ S : A, (zmod2Sign (Q₀ x) * chi ℝ S.val x) ^ 2 = 1 := fun S => by
        rw [mul_pow, zmod2Sign_sq, sq, chi_mul_self, one_mul]
      simp only [h1, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    linarith [hr_sq x]

/-- **Unified Projection Bound on `quadPencilSpan Q₀ A` (`K1`)**:
for any weight `μ ≥ c * unifMu n` (`c > 0`) and `μ`-unbiased target `F` (`innerMu μ F 1 = 0`)
whose correlation with every `zmod2Sign ∘ Q₀ * χ_S` is at most `ε ≥ 0`,
`HasProjBound (quadPencilSpan Q₀ A) μ F (√(2 * #A / c) * ε)`. -/
theorem hasProjBound_quadPencilSpan_of_mu_ge {n : ℕ} {Q₀ : BitString n → ZMod 2}
    (hQ₀ : Q₀ ∈ lowDegree (ZMod 2) (Fin n) 2) {A : Finset (Finset (Fin n))} (hA : A.Nonempty)
    {μ F : BitString n → ℝ} {c ε : ℝ} (hc : 0 < c) (hdom : ∀ x, c * unifMu n x ≤ μ x)
    (hε0 : 0 ≤ ε) (hF1 : innerMu μ F 1 = 0)
    (hcorr : ∀ S : Finset (Fin n), |innerMu μ F (fun x => zmod2Sign (Q₀ x) * chi ℝ S x)| ≤ ε) :
    HasProjBound (quadPencilSpan Q₀ A) μ F (√(2 * #A / c) * ε) := by
  have hnorm_dom : ∀ v : BitString n → ℝ, normSqMu (unifMu n) v ≤ normSqMu μ v / c := fun v => by
    rw [le_div_iff₀ hc, mul_comm, normSqMu, normSqMu, mul_sum]
    refine sum_le_sum fun x _ => ?_
    calc
      c * (unifMu n x * v x ^ 2) = (c * unifMu n x) * v x ^ 2 := by ring
      _ ≤ μ x * v x ^ 2 := mul_le_mul_of_nonneg_right (hdom x) (sq_nonneg _)
  have hcoeff_eq : (√(2 * #A / c) * ε) ^ 2 = (2 * #A * ε ^ 2) / c := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rcases exists_orthonormal_quadPencilSpan hQ₀ hA with ⟨hsub, hortho⟩ |
      ⟨r_norm, hortho, hsub, _, hr_in⟩
  · intro v hv
    obtain ⟨w, rfl⟩ := exists_sum_smul_of_mem_span_range (hsub hv)
    have hlin : innerMu μ F
        (∑ S : A, w S • fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) =
        ∑ S : A, innerMu μ F (fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) * w S := by
      have hexp : ∀ x, μ x * F x *
          (∑ S : A, w S • fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) x =
          ∑ S : A, (μ x * F x * (zmod2Sign (Q₀ x) * chi ℝ S.val x)) * w S := fun x => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      simp only [innerMu, hexp]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_mul univ _ _).symm
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun S : A => innerMu μ F (fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x)) w
    have hsum_in : (∑ S : A, innerMu μ F (fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) ^ 2) ≤
        2 * #A * ε ^ 2 := by
      calc
        (∑ S : A, innerMu μ F (fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) ^ 2)
          ≤ ∑ _S : A, ε ^ 2 := sum_le_sum fun S _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcorr S.val) 2
        _ = #A * ε ^ 2 := by simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ 2 * #A * ε ^ 2 := by nlinarith [sq_nonneg ε, (Nat.cast_nonneg #A : (0 : ℝ) ≤ #A)]
    rw [hlin, hcoeff_eq]
    calc
      (∑ S : A, innerMu μ F (fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) * w S) ^ 2
        ≤ (2 * #A * ε ^ 2) * (∑ S : A, w S ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_right hsum_in (sum_nonneg fun S _ => sq_nonneg (w S)))
      _ = (2 * #A * ε ^ 2) * normSqMu (unifMu n)
            (∑ S : A, w S • fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) := by
          rw [normSqMu_sum_smul_orthonormal hortho w]
      _ ≤ (2 * #A * ε ^ 2) * (normSqMu μ
            (∑ S : A, w S • fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) / c) :=
          mul_le_mul_of_nonneg_left (hnorm_dom _) (by positivity)
      _ = (2 * #A * ε ^ 2) / c * normSqMu μ
            (∑ S : A, w S • fun x => zmod2Sign (Q₀ x) * chi ℝ S.val x) := by ring
  · intro v hv
    set uOpt : Option A → BitString n → ℝ :=
      fun o => o.elim r_norm fun S x => zmod2Sign (Q₀ x) * chi ℝ S.val x
    obtain ⟨w, rfl⟩ := exists_sum_smul_of_mem_span_range (hsub hv)
    have hlin : innerMu μ F (∑ o : Option A, w o • uOpt o) =
        ∑ o : Option A, innerMu μ F (uOpt o) * w o := by
      have hexp : ∀ x, μ x * F x * (∑ o : Option A, w o • uOpt o) x =
          ∑ o : Option A, (μ x * F x * uOpt o x) * w o := fun x => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      simp only [innerMu, hexp]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_mul univ _ _).symm
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun o : Option A => innerMu μ F (uOpt o)) w
    have hsum_in : (∑ o : Option A, innerMu μ F (uOpt o) ^ 2) ≤ 2 * #A * ε ^ 2 := by
      rw [Fintype.sum_option]
      have hnone : innerMu μ F (uOpt none) ^ 2 ≤ #A * ε ^ 2 := hr_in μ F ε hε0 hF1 hcorr
      have hsome : (∑ S : A, innerMu μ F (uOpt (some S)) ^ 2) ≤ #A * ε ^ 2 := by
        calc
          (∑ S : A, innerMu μ F (uOpt (some S)) ^ 2)
            ≤ ∑ _S : A, ε ^ 2 := sum_le_sum fun S _ => by
              dsimp only [uOpt, Option.elim_some]
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcorr S.val) 2
          _ = #A * ε ^ 2 := by simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith
    rw [hlin, hcoeff_eq]
    calc
      (∑ o : Option A, innerMu μ F (uOpt o) * w o) ^ 2
        ≤ (2 * #A * ε ^ 2) * (∑ o : Option A, w o ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_right hsum_in (sum_nonneg fun o _ => sq_nonneg (w o)))
      _ = (2 * #A * ε ^ 2) * normSqMu (unifMu n) (∑ o : Option A, w o • uOpt o) := by
          rw [normSqMu_sum_smul_orthonormal hortho w]
      _ ≤ (2 * #A * ε ^ 2) * (normSqMu μ (∑ o : Option A, w o • uOpt o) / c) :=
          mul_le_mul_of_nonneg_left (hnorm_dom _) (by positivity)
      _ = (2 * #A * ε ^ 2) / c * normSqMu μ (∑ o : Option A, w o • uOpt o) := by ring

end QuadPencilLeverage

end Cslib.BitString

