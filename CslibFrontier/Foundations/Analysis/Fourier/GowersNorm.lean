/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gowers Uniformity Norms and the Generalized von Neumann Theorem

Iterated additive discrete derivatives (built on Mathlib's `fwdDiff`), multiplicative discrete
derivatives, Gowers uniformity norms `‖f‖_{U^d}` on finite abelian groups, systems of linear forms
over finite prime fields, an analytic uniformity-control property for linear-form averages,
monotonicity and phase invariance of Gowers norms, and the generalized von Neumann inequality.

## Main definitions

* `LinearForm`, `LinearFormSystem`, `HasFiniteComplexity`: systems of linear forms over `𝔽_p`
  and the finite-complexity (nonzero, pairwise non-proportional) condition.
* `iterAddDeriv`: iterated additive discrete derivatives `D_{h₁} ⋯ D_{h_d} f` built from
  Mathlib's `fwdDiff`.
* `mulDeriv`, `iterMulDeriv`: multiplicative discrete derivatives `Δ_h f`.
* `gowersNormPow`, `gowersNorm`: the Gowers uniformity norm `‖f‖_{U^d}`.
* `linearFormExpectation`, `linearFormExpectationC`, `HasComplexityAtMost`: real- and
  complex-valued multilinear linear-form averages, and the analytic uniformity-control property at
  Gowers order `d + 1` for independently chosen `[-1, 1]`-valued functions.

## Main results

* `gowersNormPow_succ_eq_expect_norm_sq`: recursive expectation identity for `‖f‖_{U^{d+1}}`.
* `gowersNorm_one_eq`: `‖f‖_{U^1} = ‖𝔼_{x ∈ V} f(x)‖`.
* `gowersNorm_le_succ`, `gowersNorm_mono`: monotonicity `‖f‖_{U^d} ≤ ‖f‖_{U^{d'}}` for `d ≤ d'`.
* `gowersNorm_mul_phase_eq`: invariance of `‖f‖_{U^d}` under multiplication by a real phase whose
  `d`-fold iterated forward difference takes integer values.
* `norm_linearFormExpectationC_le_gowersNorm`: generalized von Neumann inequality bounding
  `‖Λ_L(f)‖ ≤ ‖f i₀‖_{U^{m - 1}}` for `m ≥ 2` nonzero, pairwise non-proportional linear forms and
  `1`-bounded complex-valued functions.
* `hasComplexityAtMost_of_hasFiniteComplexity`: analytic uniformity-control corollary
  `HasComplexityAtMost L (m - 2)` (Gowers order `m - 1`) for a finite-complexity system of `m ≥ 2`
  linear forms, restricted to real-valued `[-1, 1]`-bounded inputs with `δ = ε`.

## Provenance and Scope

`HasComplexityAtMost` states the analytic uniformity-control property for independently chosen
real-valued `[-1, 1]`-bounded functions on `Fin n → ZMod p` with one small `U^{d+1}` Gowers norm;
it carries no algebraic partition or span condition (unlike the combinatorial Cauchy–Schwarz
complexity or algebraic true complexity in [HatamiHatamiLovett2016]).

The generalized von Neumann bound `norm_linearFormExpectationC_le_gowersNorm`
(`‖Λ_L(f)‖ ≤ ‖f i₀‖_{U^{m - 1}}` for `m ≥ 2` nonzero, pairwise non-proportional linear forms over
`𝔽_p` and `1`-bounded complex-valued functions on any finite `𝔽_p`-vector space `V`) follows
[Hatami, Hatami, and Lovett, §3.3, Lemma 3.14 and the singleton-partition observation immediately
after it, pp. 462–463][HatamiHatamiLovett2016], which gives Cauchy–Schwarz complexity at most
`m - 2` and hence Gowers order `m - 1` for pairwise linearly independent forms. The Lean corollary
`hasComplexityAtMost_of_hasFiniteComplexity` restricts that bound to real-valued `[-1, 1]`-bounded
inputs on `Fin n → ZMod p` and takes `δ = ε`.

## References

* [H. Hatami, P. Hatami, S. Lovett, *General Systems of Linear Forms: Equidistribution and True
  Complexity*][HatamiHatamiLovett2016]
-/

public section

open scoped BigOperators

namespace Cslib.Fourier

section LinearForms

variable {p : ℕ} [Fact p.Prime]

/-- A linear form over `𝔽_p` in `ℓ` variables. -/
abbrev LinearForm (p ℓ : ℕ) := Fin ℓ → ZMod p

/-- Evaluation of a linear form `L` at `x : Fin ℓ → V`. -/
def LinearForm.eval {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (x : Fin ℓ → V) : V :=
  ∑ i : Fin ℓ, L i • x i

theorem LinearForm.eval_eq_sum {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (x : Fin ℓ → V) :
    L.eval x = ∑ i : Fin ℓ, L i • x i := by
  rfl

@[simp]
theorem LinearForm.eval_zero_form {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (x : Fin ℓ → V) : LinearForm.eval (p := p) (0 : LinearForm p ℓ) x = 0 := by
  simp [LinearForm.eval]

@[simp]
theorem LinearForm.eval_zero_arg {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) : L.eval (0 : Fin ℓ → V) = 0 := by
  simp [LinearForm.eval]

theorem LinearForm.eval_add_arg {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (x y : Fin ℓ → V) :
    L.eval (x + y) = L.eval x + L.eval y := by
  simp [LinearForm.eval, Finset.sum_add_distrib]

theorem LinearForm.eval_smul_arg {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (c : ZMod p) (x : Fin ℓ → V) :
    L.eval (c • x) = c • L.eval x := by
  simp only [LinearForm.eval, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]

theorem LinearForm.eval_smul_form {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (c : ZMod p) (L : LinearForm p ℓ) (x : Fin ℓ → V) :
    (c • L).eval x = c • L.eval x := by
  simp only [LinearForm.eval, Pi.smul_apply, Finset.smul_sum, smul_eq_mul, mul_smul]

theorem LinearForm.eval_map {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] {ℓ : ℕ}
    (φ : V →ₗ[ZMod p] W) (L : LinearForm p ℓ) (x : Fin ℓ → V) :
    φ (L.eval x) = L.eval (φ ∘ x) := by
  simp [LinearForm.eval, map_sum, map_smul]

/-- A system of linear forms over `𝔽_p` in `ℓ` variables, indexed by `ι`. -/
abbrev LinearFormSystem (p : ℕ) (ι : Type*) (ℓ : ℕ) := ι → LinearForm p ℓ

/-- Real-valued multilinear expectation `𝔼_{x ∈ V^ℓ} [∏_{i ∈ ι} f_i(L_i(x))]`. -/
noncomputable def linearFormExpectation {ι : Type*} [Fintype ι] {ℓ : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℝ) : ℝ :=
  (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℝ)

theorem linearFormExpectation_eq_sum_div {ι : Type*} [Fintype ι] {ℓ : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℝ) :
    linearFormExpectation L f =
      (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℝ) := by
  rfl

/-- A system of linear forms has *finite complexity* if no
form is identically zero and no two distinct forms are scalar multiples of each other. -/
def HasFiniteComplexity {ι : Type*} {ℓ : ℕ} (L : LinearFormSystem p ι ℓ) : Prop :=
  (∀ i : ι, L i ≠ 0) ∧ (∀ i j : ι, i ≠ j → ∀ c : ZMod p, L i ≠ c • L j)

theorem hasFiniteComplexity_iff {ι : Type*} {ℓ : ℕ} (L : LinearFormSystem p ι ℓ) :
    HasFiniteComplexity (p := p) L ↔
      (∀ i : ι, L i ≠ 0) ∧ (∀ i j : ι, i ≠ j → ∀ c : ZMod p, L i ≠ c • L j) := by
  rfl

end LinearForms


/-- Iterated additive discrete derivative `D_{h₁} ⋯ D_{h_d} f`, built from Mathlib's `fwdDiff`. -/
def iterAddDeriv {V G : Type*} [AddCommMonoid V] [AddCommGroup G] :
    ∀ {d : ℕ}, (Fin d → V) → (V → G) → (V → G)
  | 0, _, f => f
  | _ + 1, h, f => fwdDiff (h 0) (iterAddDeriv (fun i => h i.succ) f)

@[simp]
theorem iterAddDeriv_zero {V G : Type*} [AddCommMonoid V] [AddCommGroup G]
    (h : Fin 0 → V) (f : V → G) : iterAddDeriv h f = f := by rfl

theorem iterAddDeriv_succ {V G : Type*} [AddCommMonoid V] [AddCommGroup G] {d : ℕ}
    (h : Fin (d + 1) → V) (f : V → G) :
    iterAddDeriv h f = fwdDiff (h 0) (iterAddDeriv (fun i => h i.succ) f) := by rfl

theorem iterAddDeriv_add {V G : Type*} [AddCommMonoid V] [AddCommGroup G] :
    ∀ {d : ℕ} (h : Fin d → V) (f g : V → G),
      iterAddDeriv h (f + g) = iterAddDeriv h f + iterAddDeriv h g
  | 0, _, _, _ => rfl
  | _ + 1, h, f, g => by
    rw [iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_add, fwdDiff_add]

theorem iterAddDeriv_neg {V G : Type*} [AddCommMonoid V] [AddCommGroup G] :
    ∀ {d : ℕ} (h : Fin d → V) (f : V → G),
      iterAddDeriv h (-f) = -iterAddDeriv h f
  | 0, _, _ => rfl
  | _ + 1, h, f => by
    rw [iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_neg]
    exact map_neg (fwdDiff_aux.fwdDiffₗ V G (h 0)) _

theorem iterAddDeriv_const_smul {V G R : Type*} [AddCommMonoid V] [AddCommGroup G]
    [Monoid R] [DistribMulAction R G] :
    ∀ {d : ℕ} (r : R) (h : Fin d → V) (f : V → G),
      iterAddDeriv h (r • f) = r • iterAddDeriv h f
  | 0, _, _, _ => rfl
  | _ + 1, r, h, f => by
    rw [iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_const_smul, fwdDiff_const_smul]

theorem iterAddDeriv_const {V G : Type*} [AddCommMonoid V] [AddCommGroup G] {d : ℕ}
    (h : Fin (d + 1) → V) (c : G) :
    iterAddDeriv h (fun _ => c) = 0 := by
  induction d with
  | zero =>
    rw [iterAddDeriv_succ, iterAddDeriv_zero, fwdDiff_const]
    rfl
  | succ d ih =>
    rw [iterAddDeriv_succ, ih]
    exact fwdDiff_const (h 0) (0 : G)

/-- Multiplicative derivative `(Δ_h f)(x) = f(x + h) * conj(f(x))`. -/
def mulDeriv {V : Type*} [Add V] (h : V) (f : V → ℂ) (x : V) : ℂ :=
  f (x + h) * starRingEnd ℂ (f x)

theorem mulDeriv_apply {V : Type*} [Add V] (h : V) (f : V → ℂ) (x : V) :
    mulDeriv h f x = f (x + h) * starRingEnd ℂ (f x) := by rfl

/-- Iterated multiplicative derivative `Δ_{h₁} ⋯ Δ_{h_d} f`. -/
def iterMulDeriv {V : Type*} [Add V] : ∀ {d : ℕ}, (Fin d → V) → (V → ℂ) → (V → ℂ)
  | 0, _, f => f
  | _ + 1, h, f => mulDeriv (h 0) (iterMulDeriv (fun i => h i.succ) f)

@[simp]
theorem iterMulDeriv_zero {V : Type*} [Add V] (h : Fin 0 → V) (f : V → ℂ) :
    iterMulDeriv h f = f := by rfl

theorem iterMulDeriv_succ {V : Type*} [Add V] {d : ℕ} (h : Fin (d + 1) → V) (f : V → ℂ) :
    iterMulDeriv h f = mulDeriv (h 0) (iterMulDeriv (fun i => h i.succ) f) := by rfl

theorem mulDeriv_mul {V : Type*} [Add V] (h : V) (f g : V → ℂ) (x : V) :
    mulDeriv h (fun y => f y * g y) x = mulDeriv h f x * mulDeriv h g x := by
  simp only [mulDeriv, map_mul]
  ring

theorem iterMulDeriv_mul {V : Type*} [Add V] :
    ∀ {d : ℕ} (h : Fin d → V) (f g : V → ℂ) (x : V),
      iterMulDeriv h (fun y => f y * g y) x = iterMulDeriv h f x * iterMulDeriv h g x
  | 0, _, _, _, _ => rfl
  | _ + 1, h, f, g, x => by
    simp only [iterMulDeriv_succ]
    have ih : iterMulDeriv (fun i => h i.succ) (fun y => f y * g y) =
        fun y => iterMulDeriv (fun i => h i.succ) f y *
          iterMulDeriv (fun i => h i.succ) g y :=
      funext (iterMulDeriv_mul (fun i => h i.succ) f g)
    rw [ih, mulDeriv_mul]

theorem mulDeriv_comm {V : Type*} [AddCommMonoid V] (h₁ h₂ : V) (f : V → ℂ) (x : V) :
    mulDeriv h₁ (mulDeriv h₂ f) x = mulDeriv h₂ (mulDeriv h₁ f) x := by
  simp only [mulDeriv, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    add_right_comm]
  ring

theorem iterMulDeriv_mulDeriv {V : Type*} [AddCommMonoid V] :
    ∀ {d : ℕ} (h : Fin d → V) (k : V) (f : V → ℂ) (x : V),
      iterMulDeriv h (mulDeriv k f) x = mulDeriv k (iterMulDeriv h f) x
  | 0, _, _, _, _ => rfl
  | _ + 1, h, k, f, x => by
    simp only [iterMulDeriv_succ]
    have ih : iterMulDeriv (fun i => h i.succ) (mulDeriv k f) =
        mulDeriv k (iterMulDeriv (fun i => h i.succ) f) :=
      funext (iterMulDeriv_mulDeriv (fun i => h i.succ) k f)
    rw [ih, mulDeriv_comm]

theorem norm_mulDeriv_le_one {V : Type*} [Add V] {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h x : V) : ‖mulDeriv h f x‖ ≤ 1 := by
  simp only [mulDeriv, norm_mul, RCLike.norm_conj]
  calc
    ‖f (x + h)‖ * ‖f x‖ ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The `2^d`-th power of the Gowers uniformity norm:
`𝔼_{x, h₁, ..., h_d ∈ V} (Δ_{h₁} ⋯ Δ_{h_d} f)(x)`. -/
noncomputable def gowersNormPow {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) : ℂ :=
  (∑ h : Fin d → V, ∑ x : V, iterMulDeriv h f x) / ((Fintype.card V : ℂ) ^ (d + 1))

/-- The Gowers uniformity norm `‖f‖_{U^d} = |𝔼_{x, h₁, ..., h_d} Δ_{h₁} ⋯ Δ_{h_d} f(x)|^{1/2^d}`. -/
noncomputable def gowersNorm {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) : ℝ :=
  ‖gowersNormPow d f‖ ^ ((1 : ℝ) / (2 ^ d : ℝ))

theorem gowersNorm_nonneg {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) : 0 ≤ gowersNorm d f :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem gowersNormPow_eq {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNormPow d f =
      (∑ h : Fin d → V, ∑ x : V, iterMulDeriv h f x) / ((Fintype.card V : ℂ) ^ (d + 1)) := by
  rfl

theorem gowersNorm_eq {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNorm d f = ‖gowersNormPow d f‖ ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by
  rfl

/-- Elementary double-sum identity `∑_{h, x} g(x + h) conj(g(x)) = ‖∑_x g(x)‖²`. -/
theorem sum_mulDeriv_eq_norm_sq {V : Type*} [AddCommGroup V] [Fintype V] (g : V → ℂ) :
    (∑ h : V, ∑ x : V, mulDeriv h g x) = ((‖∑ x : V, g x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (∑ h : V, ∑ x : V, mulDeriv h g x) =
      ∑ x : V, (∑ h : V, g (x + h)) * starRingEnd ℂ (g x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mulDeriv, Finset.sum_mul]
  have hshift : ∀ x : V, ∑ h : V, g (x + h) = ∑ y : V, g y := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  rw [h1]
  simp_rw [hshift, ← Finset.mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Inductive identity:
`gowersNormPow (d + 1) f = 𝔼_{h ∈ V^d} ‖𝔼_{x ∈ V} (Δ_h f)(x)‖²`. -/
theorem gowersNormPow_succ_eq_expect_norm_sq {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNormPow (d + 1) f =
      (((∑ h : Fin d → V,
          ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2) /
          ((Fintype.card V : ℝ) ^ d) : ℝ) : ℂ) := by
  unfold gowersNormPow
  have hsum :
      (∑ h : Fin (d + 1) → V, ∑ x : V, iterMulDeriv h f x) =
        ∑ hs : Fin d → V, ((‖∑ x : V, iterMulDeriv hs f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => V)).symm _
      (fun p => ∑ x : V, mulDeriv p.1 (iterMulDeriv p.2 f) x) (fun h => by
        simp only [Fin.consEquiv_symm_apply, iterMulDeriv_succ]
        rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun hs _ => ?_
    exact sum_mulDeriv_eq_norm_sq (iterMulDeriv hs f)
  rw [hsum]
  have hcard_pos : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have hcard_posC : (Fintype.card V : ℂ) ≠ 0 := by
    exact_mod_cast hcard_pos
  have hnorm_div : ∀ hs : Fin d → V,
      ‖(∑ x : V, iterMulDeriv hs f x) / (Fintype.card V : ℂ)‖ ^ 2 =
        ‖∑ x : V, iterMulDeriv hs f x‖ ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
    intro hs
    rw [norm_div, Complex.norm_natCast, div_pow]
  simp_rw [hnorm_div, ← Finset.sum_div, div_div, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  congr 1
  ring

/-- `gowersNormPow (d + 1) f` is equal to the average of `gowersNormPow d (mulDeriv k f)` over
`k ∈ V`. -/
theorem gowersNormPow_succ_eq_avg_mulDeriv {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNormPow (d + 1) f =
      (∑ k : V, gowersNormPow d (mulDeriv k f)) / (Fintype.card V : ℂ) := by
  unfold gowersNormPow
  rw [← Finset.sum_div, div_div, ← pow_succ]
  congr 1
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => V)).symm _
    (fun p => ∑ x : V, iterMulDeriv p.2 (mulDeriv p.1 f) x) (fun h => by
      simp only [Fin.consEquiv_symm_apply, iterMulDeriv_succ]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (iterMulDeriv_mulDeriv (fun i => h i.succ) (h 0) f x).symm)]
  rw [Fintype.sum_prod_type]

theorem gowersNorm_pow_two_pow {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNorm d f ^ (2 ^ d) = ‖gowersNormPow d f‖ := by
  unfold gowersNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have h2 : (2 ^ d : ℝ) ≠ 0 := by positivity
  have hcast : ((2 ^ d : ℕ) : ℝ) = (2 ^ d : ℝ) := by push_cast; rfl
  rw [hcast, one_div_mul_cancel h2, Real.rpow_one]

/-- `‖f‖_{U^1} = ‖𝔼_{x ∈ V} f(x)‖`. -/
theorem gowersNorm_one_eq {V : Type*} [AddCommGroup V] [Fintype V] (f : V → ℂ) :
    gowersNorm 1 f = ‖(∑ x : V, f x) / (Fintype.card V : ℂ)‖ := by
  unfold gowersNorm
  rw [gowersNormPow_succ_eq_expect_norm_sq 0 f]
  simp only [pow_zero, div_one, Fintype.sum_unique, iterMulDeriv_zero, Complex.norm_real,
    Real.norm_eq_abs, pow_one]
  rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- Complex conjugation commutes with averages. -/
private theorem conj_expect {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    starRingEnd ℂ (𝔼 i, g i) = 𝔼 i, starRingEnd ℂ (g i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

/-- Cauchy–Schwarz for averages: `‖𝔼 z‖² ≤ 𝔼 ‖z‖²`. -/
private theorem norm_expect_sq_le {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℂ) :
    ‖𝔼 i, z i‖ ^ 2 ≤ 𝔼 i, ‖z i‖ ^ 2 := by
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖z i‖) 1
  simp only [Pi.one_apply, mul_one, one_pow, Fintype.expect_const] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℝ)) 2).trans hcs

/-- Jensen's inequality for powers of averages of nonnegative reals. -/
private theorem pow_expect_le_expect_pow {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) (n : ℕ) : (𝔼 i, g i) ^ n ≤ 𝔼 i, g i ^ n := by
  rcases n with _ | n
  · simp
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    pow_succ (Fintype.card ι : ℝ), ← div_div, div_le_div_iff_of_pos_right (by positivity)]
  exact pow_sum_div_card_le_sum_pow (fun i _ => hg i) n

/-- Monotonicity of Gowers uniformity norms: `‖f‖_{U^d} ≤ ‖f‖_{U^{d+1}}` for every `d ≥ 0`. -/
theorem gowersNorm_le_succ {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNorm d f ≤ gowersNorm (d + 1) f := by
  -- Cauchy–Schwarz over `h ∈ V^d`: `‖𝔼_h 𝔼_x Δ_h f‖² ≤ 𝔼_h ‖𝔼_x Δ_h f‖²`.
  have hpow : ‖gowersNormPow d f‖ ^ 2 ≤ ‖gowersNormPow (d + 1) f‖ := by
    have hcs := norm_expect_sq_le fun h : Fin d → V =>
      (∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)
    rw [gowersNormPow_succ_eq_expect_norm_sq, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), gowersNormPow, pow_succ' (Fintype.card V : ℂ), ← div_div,
      Finset.sum_div]
    simpa only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow] using hcs
  refine le_of_pow_le_pow_left₀ (pow_ne_zero (d + 1) two_ne_zero) (gowersNorm_nonneg _ _) ?_
  rwa [gowersNorm_pow_two_pow, pow_succ, pow_mul, gowersNorm_pow_two_pow]

theorem gowersNorm_mono {V : Type*} [AddCommGroup V] [Fintype V]
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (f : V → ℂ) :
    gowersNorm d₁ f ≤ gowersNorm d₂ f := by
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (gowersNorm_le_succ _ f)

/-- Multiplicative derivative of a real phase `x ↦ exp(2πi P(x))` equals
`exp(2πi (fwdDiff h P x))`. -/
theorem mulDeriv_cexp_phase {V : Type*} [AddCommMonoid V] (h : V) (P : V → ℝ) (x : V) :
    mulDeriv h (fun y => Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) x =
      Complex.exp (2 * Real.pi * Complex.I * ((fwdDiff h P x : ℝ) : ℂ)) := by
  unfold mulDeriv fwdDiff
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem iterMulDeriv_cexp_phase {V : Type*} [AddCommMonoid V] :
    ∀ {d : ℕ} (h : Fin d → V) (P : V → ℝ) (x : V),
      iterMulDeriv h (fun y => Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) x =
        Complex.exp (2 * Real.pi * Complex.I * ((iterAddDeriv h P x : ℝ) : ℂ))
  | 0, _, _, _ => rfl
  | _ + 1, h, P, x => by
    simp only [iterMulDeriv_succ, iterAddDeriv_succ]
    have ih :
        iterMulDeriv (fun i => h i.succ)
          (fun y => Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) =
        fun y => Complex.exp
          (2 * Real.pi * Complex.I * ((iterAddDeriv (fun i => h i.succ) P y : ℝ) : ℂ)) :=
      funext (iterMulDeriv_cexp_phase (fun i => h i.succ) P)
    rw [ih, mulDeriv_cexp_phase]

/-- Invariance of the Gowers `U^d`-norm under multiplication by a real phase whose `d`-fold
iterated forward difference takes integer values (`P` of degree `< d`). -/
theorem gowersNorm_mul_phase_eq {V : Type*} [AddCommGroup V] [Fintype V]
    {d : ℕ} (f : V → ℂ) (P : V → ℝ)
    (hP : ∀ (h : Fin d → V) (x : V), ∃ k : ℤ, iterAddDeriv h P x = (k : ℝ)) :
    gowersNorm d (fun x => f x * Complex.exp (2 * Real.pi * Complex.I * (P x : ℂ))) =
      gowersNorm d f := by
  unfold gowersNorm gowersNormPow
  have hsum :
      (∑ h : Fin d → V, ∑ x : V,
          iterMulDeriv h (fun y => f y * Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) x) =
        ∑ h : Fin d → V, ∑ x : V, iterMulDeriv h f x := by
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
    rw [iterMulDeriv_mul, iterMulDeriv_cexp_phase]
    obtain ⟨k, hk⟩ := hP h x
    rw [hk]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = 1 := by
      have hmul :
          (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp, mul_one]
  rw [hsum]

/-- Complex-valued linear-form expectation
`Λ_L(f₁, ..., f_m) = 𝔼_{x ∈ V^ℓ} [∏_i f_i(L_i(x))]`. -/
noncomputable def linearFormExpectationC {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℂ) : ℂ :=
  (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℂ)

theorem linearFormExpectationC_eq_sum_div {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℂ) :
    linearFormExpectationC L f =
      (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℂ) := by
  rfl

theorem linearFormExpectationC_ofReal {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℝ) :
    linearFormExpectationC L (fun i x => (f i x : ℂ)) =
      (linearFormExpectation L f : ℂ) := by
  unfold linearFormExpectationC
  rw [linearFormExpectation_eq_sum_div]
  push_cast
  rfl

/-- Analytic uniformity-control property at Gowers order `d + 1` for a system `L` of linear forms
over `𝔽_p`: for every `ε > 0` there exists `δ > 0` such that for every `n : ℕ` and independently
chosen real-valued functions `f_i : (Fin n → ZMod p) → [-1, 1]`, if some `f_i` has
`‖f_i‖_{U^{d+1}} ≤ δ`, then `|Λ_L(f)| ≤ ε`. This is an analytic uniformity-control property
without an algebraic partition or span condition. -/
def HasComplexityAtMost {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (L : LinearFormSystem p ι ℓ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (f : ι → (Fin n → ZMod p) → ℝ),
      (∀ i x, |f i x| ≤ 1) →
      (∃ i : ι, gowersNorm (d + 1) (fun x => (f i x : ℂ)) ≤ δ) →
      |linearFormExpectation L f| ≤ ε

theorem hasComplexityAtMost_iff {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (L : LinearFormSystem p ι ℓ) (d : ℕ) :
    HasComplexityAtMost L d ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (f : ι → (Fin n → ZMod p) → ℝ),
          (∀ i x, |f i x| ≤ 1) →
          (∃ i : ι, gowersNorm (d + 1) (fun x => (f i x : ℂ)) ≤ δ) →
          |linearFormExpectation L f| ≤ ε := by
  rfl

/-- Linear-algebraic separation lemma: if `L₀` is not a scalar multiple of `L₁`, then there
exists `w ∈ 𝔽_p^ℓ` with `L₁(w) = 0` and `L₀(w) = 1`. -/
private theorem exists_sep_vector {p ℓ : ℕ} [Fact p.Prime]
    {L₀ L₁ : LinearForm p ℓ} (hnot : ∀ c : ZMod p, L₀ ≠ c • L₁) :
    ∃ w : Fin ℓ → ZMod p, L₁ ⬝ᵥ w = 0 ∧ L₀ ⬝ᵥ w = 1 := by
  classical
  suffices ∃ w : Fin ℓ → ZMod p, L₁ ⬝ᵥ w = 0 ∧ L₀ ⬝ᵥ w ≠ 0 by
    obtain ⟨w, h₁, h₀⟩ := this
    refine ⟨(L₀ ⬝ᵥ w)⁻¹ • w, ?_, ?_⟩ <;>
      simp only [dotProduct_smul, smul_eq_mul, h₁, mul_zero, inv_mul_cancel₀ h₀]
  by_cases hL₁ : L₁ = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (by simpa [hL₁] using hnot 0)
    exact ⟨Pi.single i 1, by simp [hL₁], by simpa using hi⟩
  · obtain ⟨j, hj : L₁ j ≠ 0⟩ := Function.ne_iff.mp hL₁
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hnot (L₀ j / L₁ j))
    refine ⟨L₁ j • Pi.single i 1 - L₁ i • Pi.single j 1, by simp [mul_comm], fun h => hi ?_⟩
    simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h

/-- Shifting the variables along `w h` shifts `L(x)` by `(L ⬝ᵥ w) h`. -/
private theorem linearForm_eval_shift {p ℓ : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    (L : LinearForm p ℓ) (x : Fin ℓ → V) (w : Fin ℓ → ZMod p) (h : V) :
    L.eval (x + fun j => w j • h) = L.eval x + (L ⬝ᵥ w) • h := by
  simp only [LinearForm.eval_eq_sum, dotProduct, Pi.add_apply, smul_add, Finset.sum_add_distrib,
    smul_smul, Finset.sum_smul]

/-- Reindexing a finite-complexity system along an injection keeps finite complexity. -/
private theorem HasFiniteComplexity.comp_injective {p ℓ : ℕ} [Fact p.Prime] {ι κ : Type*}
    {L : LinearFormSystem p ι ℓ} (hL : HasFiniteComplexity (p := p) L) {e : κ → ι}
    (he : Function.Injective e) : HasFiniteComplexity (p := p) (L ∘ e) :=
  ⟨fun i => hL.1 (e i), fun i j hij => hL.2 (e i) (e j) (he.ne hij)⟩

/-- Splitting off the last form along a vector `w` in its kernel:
`Λ_L(f) = 𝔼_x f_last(L_last x) · 𝔼_h ∏_{i < last} f_i(L_i(x + w h))`. -/
private theorem linearFormExpectationC_eq_expect_shift {p ℓ m : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p (Fin (m + 1)) ℓ) (f : Fin (m + 1) → V → ℂ) (w : Fin ℓ → ZMod p)
    (hw : L (Fin.last m) ⬝ᵥ w = 0) :
    linearFormExpectationC L f =
      𝔼 x : Fin ℓ → V, f (Fin.last m) ((L (Fin.last m)).eval x) *
        𝔼 h : V, ∏ i : Fin m, f i.castSucc ((L i.castSucc).eval (x + fun j => w j • h)) := by
  rw [linearFormExpectationC, ← Fintype.expect_eq_sum_div_card]
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm, ← Fintype.expect_const (ι := V) (𝔼 x : Fin ℓ → V, _)]
  refine Finset.expect_congr rfl fun h _ => ?_
  refine (Fintype.expect_equiv (Equiv.addRight fun j => w j • h) _ _ fun x => ?_).symm
  rw [Equiv.coe_addRight, Fin.prod_univ_castSucc, mul_comm, linearForm_eval_shift (L _), hw,
    zero_smul, add_zero]

/-- Inductive generalized von Neumann bound for `k + 2` linear forms indexed by `Fin (k + 2)`
bounding `‖Λ_L(f)‖` by `‖f 0‖_{U^{k+1}}`. -/
private theorem norm_linearFormExpectationC_fin_le {p ℓ : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] :
    ∀ (k : ℕ) (L : LinearFormSystem p (Fin (k + 2)) ℓ),
      HasFiniteComplexity (p := p) L →
      ∀ (f : Fin (k + 2) → V → ℂ),
        (∀ i x, ‖f i x‖ ≤ 1) →
        ‖linearFormExpectationC L f‖ ≤ gowersNorm (k + 1) (f 0)
  | 0, L, hL, f, hf => by
    obtain ⟨w, hw1, hw0⟩ := exists_sep_vector (p := p) (hL.2 0 1 (by decide))
    -- With one form left, the inner average is `𝔼_v f₀ v` for every `x`.
    have hS : ∀ x : Fin ℓ → V, 𝔼 h : V, ∏ i : Fin 1,
        f i.castSucc ((L i.castSucc).eval (x + fun j => w j • h)) = 𝔼 v, f 0 v := fun x =>
      Fintype.expect_equiv (Equiv.addLeft ((L 0).eval x)) _ _ fun h => by
        simp [linearForm_eval_shift, hw0]
    rw [linearFormExpectationC_eq_expect_shift L f w hw1, gowersNorm_one_eq,
      ← Fintype.expect_eq_sum_div_card]
    simp_rw [hS, ← Finset.expect_mul, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ((RCLike.norm_expect_le (K := ℝ)).trans ?_)
    exact Finset.expect_le Finset.univ_nonempty fun x _ => hf _ _
  | k + 1, L, hL, f, hf => by
    let last : Fin (k + 3) := Fin.last (k + 2)
    obtain ⟨w, hwlast, hw0⟩ := exists_sep_vector (p := p) (hL.2 0 last Fin.last_pos.ne)
    let L' : LinearFormSystem p (Fin (k + 2)) ℓ := L ∘ Fin.castSucc
    have hL' : HasFiniteComplexity (p := p) L' := hL.comp_injective (Fin.castSucc_injective _)
    let S : (Fin ℓ → V) → ℂ := fun x =>
      𝔼 h : V, ∏ i : Fin (k + 2), f i.castSucc ((L' i).eval (x + fun j => w j • h))
    -- Cauchy–Schwarz over `x ∈ V^ℓ`: `‖Λ_L(f)‖² ≤ 𝔼_x ‖S x‖²`.
    have hcs : ‖linearFormExpectationC L f‖ ^ 2 ≤ 𝔼 x, ‖S x‖ ^ 2 := by
      rw [linearFormExpectationC_eq_expect_shift L f w hwlast]
      refine (norm_expect_sq_le _).trans (Finset.expect_le_expect fun x _ => ?_)
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hf _ _))
    -- Expand `𝔼_x ‖S x‖² = 𝔼_{h ∈ V} Λ_{L'}(Δ_{(L_i·w) h} f_i)` by the change of variables
    -- `(x, h₁, h₂) ↦ (x + w h₂, h₁ - h₂, h₂)`.
    let coeff : Fin (k + 2) → ZMod p := fun i => L' i ⬝ᵥ w
    let fShift : V → Fin (k + 2) → V → ℂ := fun h i => mulDeriv (coeff i • h) (f i.castSucc)
    have hexpand : ((𝔼 x, ‖S x‖ ^ 2 : ℝ) : ℂ) = 𝔼 h, linearFormExpectationC L' (fShift h) := by
      let G : V → (Fin ℓ → V) → ℂ := fun h y => ∏ i : Fin (k + 2), fShift h i ((L' i).eval y)
      have hterm : ∀ (x : Fin ℓ → V) (h₁ h₂ : V),
          ∏ i : Fin (k + 2), f i.castSucc ((L' i).eval (x + fun j => w j • h₁)) *
              starRingEnd ℂ (f i.castSucc ((L' i).eval (x + fun j => w j • h₂))) =
            G (h₁ - h₂) (x + fun j => w j • h₂) := fun x h₁ h₂ =>
        Finset.prod_congr rfl fun i _ => by
          simp only [fShift, mulDeriv, coeff, linearForm_eval_shift, smul_sub, add_add_sub_cancel]
      have hsub : ∀ x : Fin ℓ → V, 𝔼 h₁ : V, 𝔼 h₂ : V, G (h₁ - h₂) (x + fun j => w j • h₂) =
          𝔼 h₂ : V, 𝔼 h : V, G h (x + fun j => w j • h₂) := fun x => by
        rw [Finset.expect_comm]
        exact Finset.expect_congr rfl fun h₂ _ =>
          Fintype.expect_equiv (Equiv.subRight h₂) _ _ fun _ => rfl
      have hshift : ∀ h₂ : V, 𝔼 x : Fin ℓ → V, 𝔼 h : V, G h (x + fun j => w j • h₂) =
          𝔼 x : Fin ℓ → V, 𝔼 h : V, G h x := fun h₂ =>
        Fintype.expect_equiv (Equiv.addRight fun j => w j • h₂) _ (fun y => 𝔼 h : V, G h y)
          fun _ => rfl
      simp_rw [Complex.ofReal_expect, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, S, conj_expect, map_prod, Fintype.expect_mul_expect,
        ← Finset.prod_mul_distrib, hterm, hsub]
      rw [Finset.expect_comm]
      simp_rw [hshift, Fintype.expect_const, linearFormExpectationC,
        ← Fintype.expect_eq_sum_div_card]
      exact Finset.expect_comm _ _ _
    -- Apply the inductive hypothesis to each `h ∈ V`, using `coeff 0 = 1`.
    have hih : ∀ h : V,
        ‖linearFormExpectationC L' (fShift h)‖ ≤ gowersNorm (k + 1) (mulDeriv h (f 0)) := by
      intro h
      have hf0 : fShift h 0 = mulDeriv h (f 0) := by
        simp [fShift, coeff, L', hw0]
      rw [← hf0]
      exact norm_linearFormExpectationC_fin_le k L' hL' (fShift h)
        fun i x => norm_mulDeriv_le_one (hf _) _ x
    have hle : ‖linearFormExpectationC L f‖ ^ 2 ≤ 𝔼 h, gowersNorm (k + 1) (mulDeriv h (f 0)) :=
      calc
        ‖linearFormExpectationC L f‖ ^ 2 ≤ ‖((𝔼 x, ‖S x‖ ^ 2 : ℝ) : ℂ)‖ := by
          rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ 𝔼 h, ‖linearFormExpectationC L' (fShift h)‖ := by
          rw [hexpand]
          exact RCLike.norm_expect_le (K := ℝ)
        _ ≤ _ := Finset.expect_le_expect fun h _ => hih h
    -- `𝔼_h ‖Δ_h f₀‖_{U^{k+1}}^{2^{k+1}} = ‖f₀‖_{U^{k+2}}^{2^{k+2}}`, then Jensen.
    have hrhs : 𝔼 h, gowersNorm (k + 1) (mulDeriv h (f 0)) ^ 2 ^ (k + 1) =
        gowersNorm (k + 2) (f 0) ^ 2 ^ (k + 2) := by
      have hreal : ∀ h : V, gowersNormPow (k + 1) (mulDeriv h (f 0)) =
          (‖gowersNormPow (k + 1) (mulDeriv h (f 0))‖ : ℂ) := fun h => by
        rw [gowersNormPow_succ_eq_expect_norm_sq, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp_rw [gowersNorm_pow_two_pow]
      rw [gowersNormPow_succ_eq_avg_mulDeriv, ← Fintype.expect_eq_sum_div_card,
        Finset.expect_congr rfl fun h _ => hreal h, ← Complex.ofReal_expect, Complex.norm_real,
        Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => norm_nonneg _)]
    refine le_of_pow_le_pow_left₀ (pow_ne_zero (k + 2) two_ne_zero) (gowersNorm_nonneg _ _) ?_
    rw [← hrhs, pow_succ' 2 (k + 1), pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hle _).trans
      (pow_expect_le_expect_pow (fun _ => gowersNorm_nonneg _ _) _)

/-- Generalized von Neumann inequality for pairwise non-proportional linear forms
([Hatami, Hatami, and Lovett, §3.3, Lemma 3.14 and the singleton-partition observation immediately
after it, pp. 462–463][HatamiHatamiLovett2016]): for any finite-complexity system `L` of `m ≥ 2`
nonzero, pairwise non-proportional linear forms over `𝔽_p`, any finite `𝔽_p`-vector space `V`,
any `1`-bounded complex-valued functions `f_i : V → ℂ`, and any index `i₀`,
`‖Λ_L(f)‖ ≤ ‖f_{i₀}‖_{U^{m - 1}}`. -/
theorem norm_linearFormExpectationC_le_gowersNorm {p ℓ : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {L : LinearFormSystem p ι ℓ} (hL : HasFiniteComplexity (p := p) L)
    (hm : 2 ≤ Fintype.card ι) (f : ι → V → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (i₀ : ι) :
    ‖linearFormExpectationC L f‖ ≤ gowersNorm (Fintype.card ι - 1) (f i₀) := by
  classical
  let k : ℕ := Fintype.card ι - 2
  have hk : Fintype.card ι = k + 2 := by omega
  have hk1 : Fintype.card ι - 1 = k + 1 := by omega
  let e0 : Fin (k + 2) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  let j₀ : Fin (k + 2) := e0.symm i₀
  let e : Fin (k + 2) ≃ ι := (Equiv.swap (0 : Fin (k + 2)) j₀).trans e0
  have he0 : e 0 = i₀ := by
    simp [e, j₀]
  have hEq : linearFormExpectationC L f = linearFormExpectationC (L ∘ e) (f ∘ e) := by
    simp only [linearFormExpectationC, Function.comp_apply]
    congr! 2 with x
    exact (e.prod_comp fun i => f i ((L i).eval x)).symm
  rw [hEq, hk1, ← he0]
  exact norm_linearFormExpectationC_fin_le k (L ∘ e) (hL.comp_injective e.injective) (f ∘ e)
    fun i x => hf (e i) x

/-- Analytic uniformity-control corollary of `norm_linearFormExpectationC_le_gowersNorm`: every
finite-complexity system of `m ≥ 2` nonzero, pairwise non-proportional linear forms over `𝔽_p`
satisfies `HasComplexityAtMost L (m - 2)` (Gowers order `m - 1`). Compared with
`norm_linearFormExpectationC_le_gowersNorm`, this corollary restricts to real-valued
`[-1, 1]`-bounded inputs on `Fin n → ZMod p` and takes `δ = ε`. -/
theorem hasComplexityAtMost_of_hasFiniteComplexity {p ℓ : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {L : LinearFormSystem p ι ℓ}
    (hL : HasFiniteComplexity (p := p) L) (hm : 2 ≤ Fintype.card ι) :
    HasComplexityAtMost L (Fintype.card ι - 2) := by
  intro ε hε
  refine ⟨ε, hε, fun n f hf ⟨i₀, hi₀⟩ => ?_⟩
  have hk : Fintype.card ι - 2 + 1 = Fintype.card ι - 1 := by omega
  have hC := norm_linearFormExpectationC_le_gowersNorm hL hm (fun i x => (f i x : ℂ))
    (fun i x => by simpa [Complex.norm_real, Real.norm_eq_abs] using hf i x) i₀
  rw [linearFormExpectationC_ofReal, Complex.norm_real, Real.norm_eq_abs, ← hk] at hC
  exact le_trans hC hi₀

end Cslib.Fourier
