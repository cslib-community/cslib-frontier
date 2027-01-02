/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Transformers.GLPR.Energy
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repulsive spherical self-attention, Gaussian-kernel energy, and regular simplices

Formalizes the repulsive (`V = -I`) regime of spherical unnormalized self-attention (USA) and
normalized softmax self-attention (SA), the Gaussian-kernel energy representation, and the exact
simplex energy lower bound and attainment on the unit sphere, following Geshkovski, Letrouit,
Polyanskiy, and Rigollet [Geshkovski2025] (background framing only; no specific theorem number or
locator claimed):

* **Repulsive (`V = -I`) USA and SA dynamics:** unit-sphere invariance
  (`repulsive_usa_sphere_invariant`, `repulsive_sa_sphere_invariant`), exact negative energy
  dissipation (`repulsive_usa_energy_deriv`, `repulsive_sa_energy_deriv`), and Lyapunov energy
  decay (`repulsive_usa_energy_antitone`, `repulsive_sa_energy_antitone`) in any real inner
  product space `E`.
* **Gaussian-kernel energy rewrite:** `exp_inner_eq_gaussian`, `saEnergy_eq_gaussian`, the
  discrete Gaussian energy `discreteGaussianEnergy`, and the identification
  `saEnergy_eq_discreteGaussianEnergy` for injective unit-sphere configurations.
* **Simplex lower bound and antipodal minimality:** `saEnergy_ge_simplex` (`0 < β`, `2 ≤ |ι|`),
  the exact equality characterization `saEnergy_eq_simplex_iff` (`0 < β`, `2 ≤ |ι|`, characterizing
  origin-centered regular simplices with pairwise inner product `-1 / (|ι| - 1)`), antipodal pair
  minimality `saEnergy_two_antipodal_min`, and the finite-set form
  `discreteGaussianEnergy_simplex_min` (`0 < β`, `2 ≤ |C|`).
* **Existence and attainment of regular simplices:** `exists_regular_simplex` constructs an
  origin-centered regular `(n - 1)`-simplex on `S^{d-1}` for every `2 ≤ n ≤ d + 1`, and
  `exists_discreteGaussianEnergy_simplex_attained` shows that the simplex energy lower bound is
  attained in this range.

## Main definitions

* `Cslib.MachineLearning.Transformers.GLPR.discreteGaussianEnergy`: discrete Gaussian-kernel
  interaction energy on a finite set of points in `E`.

## Main results

* `Cslib.MachineLearning.Transformers.GLPR.repulsive_usa_energy_antitone`,
  `Cslib.MachineLearning.Transformers.GLPR.repulsive_sa_energy_antitone`: energy decay along
  repulsive (`V = -I`) spherical USA and SA trajectories.
* `Cslib.MachineLearning.Transformers.GLPR.saEnergy_ge_simplex`,
  `Cslib.MachineLearning.Transformers.GLPR.saEnergy_eq_simplex_iff`: simplex lower bound and exact
  equality characterization for `saEnergy`.
* `Cslib.MachineLearning.Transformers.GLPR.saEnergy_two_antipodal_min`: exact global minimality
  of antipodal pairs for `n = 2`.
* `Cslib.MachineLearning.Transformers.GLPR.exists_regular_simplex`,
  `Cslib.MachineLearning.Transformers.GLPR.exists_discreteGaussianEnergy_simplex_attained`:
  existence of origin-centered regular `(n - 1)`-simplices on `S^{d-1}` for `2 ≤ n ≤ d + 1` and
  attainment of the discrete Gaussian energy lower bound.

## References

* [B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on
  Transformers*][Geshkovski2025], Bull. AMS 62(3), 427–479.
-/

public noncomputable section

namespace Cslib.MachineLearning.Transformers.GLPR

open Cslib.ForMathlib
open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-! ### Repulsive (`V = -I`) USA and SA dynamics -/

/-- Every repulsive (`V = -I`) USA trajectory with continuous `g'` starting on the unit sphere
remains on the unit sphere for all `t ∈ ℝ`. -/
theorem repulsive_usa_sphere_invariant {g' : ℝ → ℝ} (hg' : Continuous g') {x : ℝ → ι → E}
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (-usaVel g' (x t) i) t)
    (h0 : ∀ i, ‖x 0 i‖ = 1) (t : ℝ) (i : ι) :
    ‖x t i‖ = 1 := by
  let y : ℝ → ι → E := fun s => x (-s)
  have hy (s : ℝ) (j : ι) : HasDerivAt (fun τ => y τ j) (usaVel g' (y s) j) s :=
    ((hx (-s) j).scomp s (hasDerivAt_neg s)).congr_deriv (by simp [y])
  simpa [y] using usa_sphere_invariant hg' hy (fun j => by simpa [y] using h0 j) (-t) i

/-- **Exact repulsive USA energy-dissipation identity:** along any spherical repulsive USA
trajectory `x_i'(t) = -usaVel g' (x t) i`,
`d/dt E_g(x(t)) = -|ι|⁻¹ * ∑ i, ‖usaVel g' (x t) i‖²`. -/
theorem repulsive_usa_energy_deriv {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    {x : ℝ → ι → E} {t : ℝ} (hunit : ∀ i, ‖x t i‖ = 1)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (-usaVel g' (x t) i) t) :
    HasDerivAt (fun s => interactionEnergy g (x s))
      (-((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖usaVel g' (x t) i‖ ^ 2)) t := by
  let y : ℝ → ι → E := fun s => x (-s)
  have hy (i : ι) : HasDerivAt (fun s => y s i) (usaVel g' (y (-t)) i) (-t) := by
    have h1 : HasDerivAt (fun s => x s i) (-usaVel g' (x t) i) (-(-t)) := by
      simpa using hx i
    exact (h1.scomp (-t) (hasDerivAt_neg (-t))).congr_deriv (by simp [y])
  have hcomp := (usa_energy_deriv hg (by simpa [y] using hunit) hy).comp t (hasDerivAt_neg t)
  exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [y])).congr_deriv
    (by simp [y])

/-- `interactionEnergy g` is nonincreasing along any spherical repulsive USA trajectory. -/
theorem repulsive_usa_energy_antitone {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    {x : ℝ → ι → E} (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (-usaVel g' (x t) i) t) :
    Antitone (fun t => interactionEnergy g (x t)) := by
  refine antitone_of_deriv_nonpos
    (fun t => (repulsive_usa_energy_deriv hg (hunit t) (hx t)).differentiableAt) fun t => ?_
  rw [(repulsive_usa_energy_deriv hg (hunit t) (hx t)).deriv]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Every repulsive (`V = -I`) SA trajectory starting on the unit sphere remains on the unit
sphere for all `t ∈ ℝ`. -/
theorem repulsive_sa_sphere_invariant (β : ℝ) {x : ℝ → ι → E}
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (-saVel β (x t) i) t)
    (h0 : ∀ i, ‖x 0 i‖ = 1) (t : ℝ) (i : ι) :
    ‖x t i‖ = 1 := by
  let y : ℝ → ι → E := fun s => x (-s)
  have hy (s : ℝ) (j : ι) : HasDerivAt (fun τ => y τ j) (saVel β (y s) j) s :=
    ((hx (-s) j).scomp s (hasDerivAt_neg s)).congr_deriv (by simp [y])
  simpa [y] using sa_sphere_invariant β hy (fun j => by simpa [y] using h0 j) (-t) i

/-- **Exact repulsive SA energy-dissipation identity:** for `β ≠ 0`, along any spherical
repulsive SA trajectory `x_i'(t) = -saVel β (x t) i`,
`d/dt E_β(x(t)) = -|ι|⁻² * ∑ i, Z_i(t) * ‖saVel β (x t) i‖²`. -/
theorem repulsive_sa_energy_deriv {β : ℝ} (hβ : β ≠ 0) {x : ℝ → ι → E} {t : ℝ}
    (hunit : ∀ i, ‖x t i‖ = 1)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (-saVel β (x t) i) t) :
    HasDerivAt (fun s => saEnergy β (x s))
      (-(((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ i : ι, saPartition β (x t) i * ‖saVel β (x t) i‖ ^ 2)) t := by
  let y : ℝ → ι → E := fun s => x (-s)
  have hy (i : ι) : HasDerivAt (fun s => y s i) (saVel β (y (-t)) i) (-t) := by
    have h1 : HasDerivAt (fun s => x s i) (-saVel β (x t) i) (-(-t)) := by
      simpa using hx i
    exact (h1.scomp (-t) (hasDerivAt_neg (-t))).congr_deriv (by simp [y])
  have hcomp := (sa_energy_deriv hβ (by simpa [y] using hunit) hy).comp t (hasDerivAt_neg t)
  exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [y])).congr_deriv
    (by simp [y])

/-- For `β ≠ 0`, `saEnergy β` is nonincreasing along any spherical repulsive SA trajectory. -/
theorem repulsive_sa_energy_antitone {β : ℝ} (hβ : β ≠ 0) {x : ℝ → ι → E}
    (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (-saVel β (x t) i) t) :
    Antitone (fun t => saEnergy β (x t)) := by
  refine antitone_of_deriv_nonpos
    (fun t => (repulsive_sa_energy_deriv hβ (hunit t) (hx t)).differentiableAt) fun t => ?_
  rw [(repulsive_sa_energy_deriv hβ (hunit t) (hx t)).deriv]
  exact neg_nonpos.mpr (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (saPartition_pos β (x t) i).le (sq_nonneg _)))

/-! ### Gaussian-kernel energy rewrite and discrete Gaussian energy -/

/-- On the unit sphere, `exp (β * ⟪x, y⟫) = exp β * exp (-(β / 2) * ‖x - y‖²)`. -/
theorem exp_inner_eq_gaussian (β : ℝ) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.exp (β * ⟪x, y⟫) = Real.exp β * Real.exp (-(β / 2) * ‖x - y‖ ^ 2) := by
  rw [← Real.exp_add, norm_sub_sq_real, hx, hy]
  congr 1
  ring

/-- Gaussian-kernel rewrite of `saEnergy` for unit-sphere configurations `x : ι → E`. -/
theorem saEnergy_eq_gaussian (β : ℝ) {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    saEnergy β x =
      (Real.exp β / (2 * β * (Fintype.card ι : ℝ) ^ 2)) *
        ∑ i : ι, ∑ j : ι, Real.exp (-(β / 2) * ‖x i - x j‖ ^ 2) := by
  rw [saEnergy_def, div_eq_mul_inv]
  have hsum : ∑ i : ι, ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) =
      Real.exp β * ∑ i : ι, ∑ j : ι, Real.exp (-(β / 2) * ‖x i - x j‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => exp_inner_eq_gaussian β (hx i) (hx j)
  rw [hsum]
  ring

/-- Discrete Gaussian-kernel energy on a finite set `C ⊆ E`:
`discreteGaussianEnergy β C = (e^β / (2 * |C|² * β)) * ∑_{x, y ∈ C} e^{-(β/2) ‖x - y‖²}`. -/
def discreteGaussianEnergy (β : ℝ) (C : Finset E) : ℝ :=
  (Real.exp β / (2 * (C.card : ℝ) ^ 2 * β)) *
    ∑ x ∈ C, ∑ y ∈ C, Real.exp (-(β / 2) * ‖x - y‖ ^ 2)

omit [InnerProductSpace ℝ E] in
/-- Defining formula for `discreteGaussianEnergy`. -/
theorem discreteGaussianEnergy_def (β : ℝ) (C : Finset E) :
    discreteGaussianEnergy β C =
      (Real.exp β / (2 * (C.card : ℝ) ^ 2 * β)) *
        ∑ x ∈ C, ∑ y ∈ C, Real.exp (-(β / 2) * ‖x - y‖ ^ 2) := by
  rw [discreteGaussianEnergy]

/-- For an injective tuple `x : ι → E` of unit vectors, `saEnergy β x` coincides with
`discreteGaussianEnergy β (Finset.univ.image x)`. -/
theorem saEnergy_eq_discreteGaussianEnergy [DecidableEq E] (β : ℝ)
    {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    saEnergy β x = discreteGaussianEnergy β (Finset.univ.image x) := by
  rw [saEnergy_eq_gaussian β hx, discreteGaussianEnergy_def,
    Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hinner :
      (∑ i : ι, ∑ y ∈ Finset.univ.image x, Real.exp (-(β / 2) * ‖x i - y‖ ^ 2)) =
      ∑ i : ι, ∑ j : ι, Real.exp (-(β / 2) * ‖x i - x j‖ ^ 2) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_image (fun _ _ _ _ h => hinj h)
  rw [hinner]
  have hden : 2 * (Fintype.card ι : ℝ) ^ 2 * β = 2 * β * (Fintype.card ι : ℝ) ^ 2 := by
    ring
  rw [hden]

/-! ### Simplex lower bound, equality characterization, and antipodal minimality -/

private theorem exp_tangent_le (β c s : ℝ) :
    Real.exp (β * c) * (1 + β * (s - c)) ≤ Real.exp (β * s) := by
  have h1 : β * (s - c) + 1 ≤ Real.exp (β * (s - c)) := Real.add_one_le_exp _
  calc Real.exp (β * c) * (1 + β * (s - c))
      ≤ Real.exp (β * c) * Real.exp (β * (s - c)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = Real.exp (β * s) := by
        rw [← Real.exp_add]
        congr 1
        ring

private theorem sum_offDiag_tangent_eq [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    (β c : ℝ) (x : ι → E) :
    ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Real.exp (β * c) * (1 + β * (⟪x i, x j⟫ - c)) =
      Real.exp (β * c) * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) +
        β * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (⟪x i, x j⟫ - c)) := by
  have hcard (i : ι) : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

private theorem sum_offDiag_inner_sub_nonneg [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (⟪x i, x j⟫ - (-1 / ((Fintype.card ι : ℝ) - 1))) := by
  have hn1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    linarith
  have hnn : 0 ≤ ‖∑ i : ι, x i‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hnn
  have hsplit : ∑ i : ι, ⟪x i, ∑ j : ι, x j⟫ =
      (Fintype.card ι : ℝ) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪x i, x j⟫ := by
    have h1 (i : ι) : ⟪x i, ∑ j : ι, x j⟫ = 1 + ∑ j ∈ Finset.univ.erase i, ⟪x i, x j⟫ := by
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        real_inner_self_eq_norm_sq, hx i, one_pow]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard (i : ι) : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc_eq : (Fintype.card ι : ℝ) * (((Fintype.card ι : ℝ) - 1) *
      (-1 / ((Fintype.card ι : ℝ) - 1))) = -(Fintype.card ι : ℝ) := by
    field_simp [hn1.ne']
  linarith

private theorem sum_exp_inner_split [DecidableEq ι] (β : ℝ) {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    ∑ i : ι, ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) =
      (Fintype.card ι : ℝ) * Real.exp β +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Real.exp (β * ⟪x i, x j⟫) := by
  have h1 (i : ι) : ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) =
      Real.exp β + ∑ j ∈ Finset.univ.erase i, Real.exp (β * ⟪x i, x j⟫) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq, hx i, one_pow, mul_one]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Simplex lower bound for `saEnergy` (`0 < β`, `2 ≤ |ι|`):** for every unit-sphere
configuration `x : ι → E`,
`saEnergy β x ≥ (exp β + (|ι| - 1) * exp (-β / (|ι| - 1))) / (2 * β * |ι|)`. -/
theorem saEnergy_ge_simplex {β : ℝ} (hβ : 0 < β) (hn : 2 ≤ Fintype.card ι)
    {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    (Real.exp β + ((Fintype.card ι : ℝ) - 1) *
        Real.exp (-β / ((Fintype.card ι : ℝ) - 1))) / (2 * β * (Fintype.card ι : ℝ)) ≤
      saEnergy β x := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    linarith
  let c : ℝ := -1 / (n - 1)
  have hbc : β * c = -β / (n - 1) := by
    dsimp only [c]
    ring
  have hoff : n * (n - 1) * Real.exp (β * c) ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Real.exp (β * ⟪x i, x j⟫) := by
    have hprod_nn : 0 ≤ β * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (⟪x i, x j⟫ - c) :=
      mul_nonneg hβ.le (sum_offDiag_inner_sub_nonneg hn hx)
    calc n * (n - 1) * Real.exp (β * c)
        ≤ Real.exp (β * c) * (n * (n - 1) +
            β * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (⟪x i, x j⟫ - c)) := by
          nlinarith [Real.exp_pos (β * c)]
      _ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            Real.exp (β * c) * (1 + β * (⟪x i, x j⟫ - c)) :=
          (sum_offDiag_tangent_eq hn β c x).symm
      _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Real.exp (β * ⟪x i, x j⟫) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            exp_tangent_le β c ⟪x i, x j⟫
  rw [saEnergy_def, sum_exp_inner_split β hx, ← hbc]
  have hlhs : (Real.exp β + (n - 1) * Real.exp (β * c)) / (2 * β * n) =
      (2 * β * n ^ 2)⁻¹ * (n * Real.exp β + n * (n - 1) * Real.exp (β * c)) := by
    field_simp [hβ.ne', hn_pos.ne']
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Exact equality case of the simplex lower bound (`0 < β`, `2 ≤ |ι|`):** a unit-sphere
configuration `x : ι → E` attains the simplex lower bound iff every distinct pair has inner product
`-1 / (|ι| - 1)` (an origin-centered regular simplex). -/
theorem saEnergy_eq_simplex_iff {β : ℝ} (hβ : 0 < β) (hn : 2 ≤ Fintype.card ι)
    {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    saEnergy β x =
        (Real.exp β + ((Fintype.card ι : ℝ) - 1) *
          Real.exp (-β / ((Fintype.card ι : ℝ) - 1))) / (2 * β * (Fintype.card ι : ℝ)) ↔
      ∀ i j : ι, i ≠ j → ⟪x i, x j⟫ = -1 / ((Fintype.card ι : ℝ) - 1) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    linarith
  let c : ℝ := -1 / (n - 1)
  have hbc : β * c = -β / (n - 1) := by
    dsimp only [c]
    ring
  constructor
  · intro heq
    rw [saEnergy_def, sum_exp_inner_split β hx, ← hbc] at heq
    have hoff_eq : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Real.exp (β * ⟪x i, x j⟫) =
        n * (n - 1) * Real.exp (β * c) := by
      dsimp only [n] at heq ⊢
      field_simp [hβ.ne', hn_pos.ne'] at heq
      nlinarith [hn_pos]
    let gap : ι → ι → ℝ := fun i j =>
      Real.exp (β * ⟪x i, x j⟫) - Real.exp (β * c) * (1 + β * (⟪x i, x j⟫ - c))
    have hgap_nn (i j : ι) : 0 ≤ gap i j := sub_nonneg.mpr (exp_tangent_le β c ⟪x i, x j⟫)
    have hgap_zero : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, gap i j = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hgap_nn i j)
      have hprod_nn : 0 ≤ Real.exp (β * c) *
          (β * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (⟪x i, x j⟫ - c)) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg hβ.le (sum_offDiag_inner_sub_nonneg hn hx))
      simp only [gap, Finset.sum_sub_distrib, hoff_eq, sum_offDiag_tangent_eq hn β c x]
      simp only [Finset.sum_sub_distrib] at hprod_nn
      dsimp only [n]
      nlinarith only [hprod_nn]
    have hzi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hgap_nn i j).mp hgap_zero
    intro i j hij
    have hzij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hgap_nn i k).mp
      (hzi i (Finset.mem_univ i)) j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    by_contra hne
    have hlt := Real.add_one_lt_exp (mul_ne_zero hβ.ne' (sub_ne_zero.mpr hne))
    have h2 : Real.exp (β * c) * Real.exp (β * (⟪x i, x j⟫ - c)) =
        Real.exp (β * ⟪x i, x j⟫) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [gap] at hzij
    nlinarith [Real.exp_pos (β * c)]
  · intro hsim
    rw [saEnergy_def, sum_exp_inner_split β hx, ← hbc]
    have h1 (i : ι) : ∑ j ∈ Finset.univ.erase i, Real.exp (β * ⟪x i, x j⟫) =
        (n - 1) * Real.exp (β * c) := by
      rw [Finset.sum_congr rfl fun j hj => by
        rw [hsim i j (Finset.ne_of_mem_erase hj).symm]]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [n]
    field_simp [hβ.ne', hn_pos.ne']

/-- **Exact global minimality of antipodal pairs (`n = 2`, `0 < β`):** for `x : Fin 2 → E` on
the unit sphere, `saEnergy β x ≥ (exp β + exp (-β)) / (4 * β)`, with equality iff `x 1 = -x 0`. -/
theorem saEnergy_two_antipodal_min {β : ℝ} (hβ : 0 < β)
    {x : Fin 2 → E} (hx : ∀ i, ‖x i‖ = 1) :
    (Real.exp β + Real.exp (-β)) / (4 * β) ≤ saEnergy β x ∧
    (saEnergy β x = (Real.exp β + Real.exp (-β)) / (4 * β) ↔ x 1 = -x 0) := by
  have hval : (Real.exp β + ((Fintype.card (Fin 2) : ℝ) - 1) *
        Real.exp (-β / ((Fintype.card (Fin 2) : ℝ) - 1))) /
      (2 * β * (Fintype.card (Fin 2) : ℝ)) = (Real.exp β + Real.exp (-β)) / (4 * β) := by
    norm_num
    ring
  have hge := saEnergy_ge_simplex hβ (by norm_num : 2 ≤ Fintype.card (Fin 2)) hx
  have hiff := saEnergy_eq_simplex_iff hβ (by norm_num : 2 ≤ Fintype.card (Fin 2)) hx
  rw [hval] at hge hiff
  refine ⟨hge, hiff.trans ?_⟩
  constructor
  · intro h
    have h01 : ⟪x 0, x 1⟫ = -1 := by
      have h' := h 0 1 (by decide)
      norm_num at h'
      exact h'
    have hsq : ‖x 1 + x 0‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hx 1, hx 0, real_inner_comm (x 0) (x 1), h01]
      norm_num
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro h10 i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, h10, inner_neg_right, real_inner_self_eq_norm_sq,
        hx 0, one_pow, Fintype.card_fin, Nat.cast_ofNat]
      norm_num
    · simp only [Fin.mk_one, Fin.zero_eta, h10, inner_neg_left, real_inner_self_eq_norm_sq,
        hx 0, one_pow, Fintype.card_fin, Nat.cast_ofNat]
      norm_num
    · exact absurd rfl hij

/-- **Simplex lower bound and equality case for `discreteGaussianEnergy` (`0 < β`, `2 ≤ |C|`):**
for any finite subset `C` of the unit sphere in `E` with `2 ≤ C.card`,
`discreteGaussianEnergy β C ≥ (e^β + (|C| - 1) e^{-β / (|C| - 1)}) / (2 β |C|)`, with equality
iff every distinct pair in `C` has inner product `-1 / (|C| - 1)`. -/
theorem discreteGaussianEnergy_simplex_min {β : ℝ} (hβ : 0 < β)
    {C : Finset E} (hcard : 2 ≤ C.card) (hC : ∀ x ∈ C, ‖x‖ = 1) :
    (Real.exp β + ((C.card : ℝ) - 1) * Real.exp (-β / ((C.card : ℝ) - 1))) /
        (2 * β * (C.card : ℝ)) ≤ discreteGaussianEnergy β C ∧
    (discreteGaussianEnergy β C =
        (Real.exp β + ((C.card : ℝ) - 1) * Real.exp (-β / ((C.card : ℝ) - 1))) /
          (2 * β * (C.card : ℝ)) ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫ = -1 / ((C.card : ℝ) - 1)) := by
  classical
  let x : C → E := Subtype.val
  have hx : ∀ i : C, ‖x i‖ = 1 := fun i => hC i.val i.property
  have himg : Finset.univ.image x = C := by
    ext z
    simp [x]
  have heq : discreteGaussianEnergy β C = saEnergy β x :=
    (congrArg (discreteGaussianEnergy β) himg.symm).trans
      (saEnergy_eq_discreteGaussianEnergy β hx Subtype.val_injective).symm
  rw [heq]
  have hge := saEnergy_ge_simplex hβ (Fintype.card_coe C ▸ hcard) hx
  have hiff := saEnergy_eq_simplex_iff hβ (Fintype.card_coe C ▸ hcard) hx
  rw [Fintype.card_coe] at hge hiff
  refine ⟨hge, hiff.trans ?_⟩
  constructor
  · intro h u hu v hv huv
    exact h ⟨u, hu⟩ ⟨v, hv⟩ (fun he => huv (congrArg Subtype.val he))
  · intro h i j hij
    exact h i.val i.property j.val j.property (fun he => hij (Subtype.ext he))

/-! ### Existence of origin-centered regular simplices on `S^{d-1}` -/

/-- **Existence of an origin-centered regular `(n - 1)`-simplex on `S^{d-1}` (`2 ≤ n ≤ d + 1`):**
constructed by projecting the standard orthonormal basis of `ℝ^n` onto `(span {1})ᗮ` and
isometrically embedding into `ℝ^d`. -/
theorem exists_regular_simplex {d n : ℕ} (hn : 2 ≤ n) (hnd : n ≤ d + 1) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i, ‖x i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪x i, x j⟫ = -1 / ((n : ℝ) - 1)) ∧
      Function.Injective x := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let one : EuclideanSpace ℝ (Fin n) := ∑ k : Fin n, b k
  have hb_one (i : Fin n) : ⟪b i, one⟫ = 1 := by
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji => b.orthonormal.2 hji.symm)
      (fun h => absurd (Finset.mem_univ i) h), real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow]
  have hone_sq : ⟪one, one⟫ = (n : ℝ) := by
    rw [show ⟪one, one⟫ = ∑ k : Fin n, ⟪b k, one⟫ from sum_inner _ _ _]
    simp [hb_one]
  have hone_ne : one ≠ 0 := by
    intro h
    have h0 := hb_one ⟨0, by omega⟩
    rw [h, inner_zero_right] at h0
    norm_num at h0
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {one})ᗮ
  have hfinW : Module.finrank ℝ W = n - 1 := by
    have h1 := (Submodule.span ℝ {one}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hone_ne, finrank_euclideanSpace_fin] at h1
    change 1 + Module.finrank ℝ W = n at h1
    omega
  let s : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
  have hs_sq : s ^ 2 = (n : ℝ) / ((n : ℝ) - 1) := Real.sq_sqrt (by positivity)
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => b i - (n : ℝ)⁻¹ • one
  have hv_mem (i : Fin n) : v i ∈ W := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_comm (b i) one, hb_one i, hone_sq, inv_mul_cancel₀ hn_pos.ne', sub_self, mul_zero]
  let eW := stdOrthonormalBasis ℝ W
  let pad := LinearIsometry.piLpExtendByZero 2 ℝ ℝ
    (Fin.castLEEmb (hfinW.symm ▸ Nat.sub_le_of_le_add hnd))
  let x : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i => pad (eW.repr ⟨s • v i, W.smul_mem s (hv_mem i)⟩)
  have hx_in (i j : Fin n) : ⟪x i, x j⟫ = s ^ 2 * (⟪b i, b j⟫ - (n : ℝ)⁻¹) := by
    dsimp only [x]
    rw [pad.inner_map_map, eW.repr.inner_map_map]
    change ⟪s • v i, s • v j⟫ = _
    simp only [v, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hb_one, real_inner_comm (b _) one, hone_sq]
    field_simp [hn_pos.ne']
    ring
  have hunit (i : Fin n) : ‖x i‖ = 1 := by
    have hsq : ‖x i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hx_in i i, hs_sq, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow]
      field_simp [hn_pos.ne', hn1.ne']
    nlinarith [norm_nonneg (x i)]
  have hoff (i j : Fin n) (hij : i ≠ j) : ⟪x i, x j⟫ = -1 / ((n : ℝ) - 1) := by
    rw [hx_in i j, hs_sq, b.orthonormal.2 hij]
    field_simp [hn_pos.ne', hn1.ne']
    ring
  refine ⟨x, hunit, hoff, fun i j hij => ?_⟩
  by_contra hne
  have h1 := hoff i j hne
  rw [hij, real_inner_self_eq_norm_sq, hunit j, one_pow] at h1
  linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hn1]

/-- For every `2 ≤ n ≤ d + 1` and `0 < β`, there exists an `n`-point subset `C ⊆ S^{d-1}`
attaining the simplex global minimum of `discreteGaussianEnergy β`. -/
theorem exists_discreteGaussianEnergy_simplex_attained {d n : ℕ} (hn : 2 ≤ n) (hnd : n ≤ d + 1)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.card = n ∧ (∀ x ∈ C, ‖x‖ = 1) ∧
      discreteGaussianEnergy β C =
        (Real.exp β + ((n : ℝ) - 1) * Real.exp (-β / ((n : ℝ) - 1))) / (2 * β * (n : ℝ)) := by
  classical
  obtain ⟨x, hx, hoff, hinj⟩ := exists_regular_simplex (d := d) hn hnd
  have hcard : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hC : ∀ y ∈ Finset.univ.image x, ‖y‖ = 1 := fun y hy => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx i
  refine ⟨Finset.univ.image x, hcard, hC, ?_⟩
  have hmin := (discreteGaussianEnergy_simplex_min hβ (hcard.symm ▸ hn) hC).2.mpr
    fun u hu v hv huv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    rw [hcard]
    exact hoff i j (fun h => huv (congrArg x h))
  rwa [hcard] at hmin

/-! ### Non-vacuity witnesses -/

/-- Witness: antipodal unit vectors `1, -1 ∈ ℝ` attain the `n = 2` global minimum of `saEnergy`. -/
private example {β : ℝ} (hβ : 0 < β) :
    saEnergy β (E := ℝ) ![1, -1] = (Real.exp β + Real.exp (-β)) / (4 * β) := by
  refine (saEnergy_two_antipodal_min hβ (x := ![1, -1]) fun i => ?_).2.mpr (by simp)
  fin_cases i <;> norm_num

/-- Witness: there exists an origin-centered equilateral triangle (`n = 3`) on `S¹ ⊂ ℝ²`. -/
private example :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖x i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪x i, x j⟫ = -1 / ((3 : ℝ) - 1)) ∧
      Function.Injective x :=
  exists_regular_simplex (d := 2) (n := 3) (by omega) (by omega)

end Cslib.MachineLearning.Transformers.GLPR
