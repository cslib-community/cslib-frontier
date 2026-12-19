/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.PhaseGap
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Spectrum
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import CslibFrontier.Probability.MarkovChain.Spectral
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing

/-!
# Szegedy Quantum Walk: Reversible Bridge, Graph-Walk Amplification, and Tightness

Combines converse spectral exhaustion (`SzegedyWalk.Spectrum`) with trigonometric phase-gap bounds
(`SzegedyWalk.PhaseGap`) to prove walk-level, reversible, lazy, simple-graph random-walk, and
Cheeger conductance quadratic phase-gap amplification, plus two-state tightness and asymptotic
quadratic separation witnesses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix ComplexOrder Cslib.Quantum
open Cslib.Probability
open Cslib.Probability.MarkovChain (randomWalk degreeStationary isReversible_randomWalk)

public section

namespace Cslib.Quantum

section WalkLevel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Walk-level single-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004). -/
theorem szegedyStep_phase_gap_ge (P : MarkovChain V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → μ ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ Real.sqrt (2 * δ) ≤ ‖lam - 1‖ := by
  rcases szegedyStep_spectrum_exhaustive P hψ heig with rfl | rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · have hsqrt2 : Real.sqrt (2 * δ) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hδ2]⟩
    refine ⟨?_, ?_⟩
    · rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos]
      exact hsqrt2.trans Real.two_le_pi
    · simpa only [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)] using hsqrt2
  · exact szegedyStep_eigenphase_gap_of_le hδ0 (le_of_lt (abs_lt.mp hlt).1)
      (hgap μ v hv hveig hlt) hlam

/-- Two-sided walk-level single-step Szegedy quadratic phase-gap amplification. -/
theorem szegedyStep_phase_gap_ge_of_abs_le (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → |μ| ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) (hne_neg1 : lam ≠ -1) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ |lam.arg| ≤ Real.pi - Real.sqrt (2 * δ) ∧
      Real.sqrt (2 * δ) ≤ ‖lam - 1‖ ∧ Real.sqrt (2 * δ) ≤ ‖lam + 1‖ := by
  rcases szegedyStep_spectrum_exhaustive P hψ heig with rfl | rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · exact (hne_neg1 rfl).elim
  · exact szegedyStep_eigenphase_gap_of_abs_le hδ (hgap μ v hv hveig hlt) hlam

/-- Walk-level two-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004). -/
theorem szegedyWalk_phase_gap_ge (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → |μ| ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ := by
  rcases szegedyWalk_spectrum_exhaustive P hψ heig with rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · exact szegedyWalk_eigenphase_gap_of_abs_le hδ (hgap μ v hv hveig hlt) hlam

/-- Lazy / nonnegative-discriminant two-step Szegedy quadratic phase-gap amplification. -/
theorem szegedyWalk_phase_gap_ge_of_nonneg (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → 0 ≤ μ ∧ μ ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge P hδ (fun μ v hv hveig hlt => by
    obtain ⟨h0, hle⟩ := hgap μ v hv hveig hlt
    rwa [abs_of_nonneg h0]) hψ heig hne1

end WalkLevel

/-! ### Row-Stochastic Adapter and Stationary Similarity -/

private theorem pmf_toReal_pos {V : Type*} {p : PMF V} (hpos : ∀ x, p x ≠ 0) (x : V) :
    0 < (p x).toReal := ENNReal.toReal_pos (hpos x) (p.apply_ne_top x)

section PointwiseAdapter
variable {V : Type*}

/-- Entrywise evaluation of `transitionMatrix P.lazy` in terms of `transitionMatrix P`. -/
theorem transitionMatrix_lazy_apply [DecidableEq V] (P : MarkovChain V) (x y : V) :
    transitionMatrix P.lazy x y =
      2⁻¹ * transitionMatrix P x y + if y = x then (2⁻¹ : ℝ) else 0 := by
  rw [transitionMatrix_apply, MarkovChain.lazy_apply]
  ennreal_to_real
  rfl

/-- Matrix formula for the lazy transition matrix: `transitionMatrix P.lazy = 2⁻¹ • (T + 1)`. -/
theorem transitionMatrix_lazy [DecidableEq V] (P : MarkovChain V) :
    transitionMatrix P.lazy = (2⁻¹ : ℝ) • (transitionMatrix P + 1) := by
  ext x y
  rw [transitionMatrix_lazy_apply]
  by_cases hxy : x = y <;> simp [hxy, eq_comm, mul_add]

/-- The stationary amplitude vector `sqrtPi π x = √(π x)` in `ℝ^V`. -/
@[expose] noncomputable def sqrtPi (π : PMF V) : V → ℝ := fun x => Real.sqrt (π x).toReal

/-- Similarity scaling map `f ↦ (x ↦ √(π x) · f x)` from `L²(π)` to `ℓ²(V)`. -/
@[expose] noncomputable def sqrtPiScale (π : PMF V) (f : V → ℝ) : V → ℝ :=
  fun x => Real.sqrt (π x).toReal * f x

/-- Inverse similarity scaling map `v ↦ (x ↦ (√(π x))⁻¹ · v x)` from `ℓ²(V)` to `L²(π)`. -/
@[expose] noncomputable def sqrtPiUnscale (π : PMF V) (v : V → ℝ) : V → ℝ :=
  fun x => (Real.sqrt (π x).toReal)⁻¹ * v x

/-- Every entry of `sqrtPi π` is strictly positive when `π` has full support. -/
theorem sqrtPi_pos {π : PMF V} (hpos : ∀ x, π x ≠ 0) (x : V) : 0 < sqrtPi π x :=
  Real.sqrt_pos.mpr (pmf_toReal_pos hpos x)

/-- The stationary amplitude vector `sqrtPi π` is always nonzero. -/
theorem sqrtPi_ne_zero (π : PMF V) : sqrtPi π ≠ 0 := by
  obtain ⟨x, hx⟩ := π.support_nonempty
  exact fun h0 => (Real.sqrt_pos.mpr (ENNReal.toReal_pos hx (π.apply_ne_top x))).ne' (congrFun h0 x)

/-- `sqrtPiUnscale π` is left inverse to `sqrtPiScale π` when `π` has full support. -/
theorem sqrtPiUnscale_sqrtPiScale {π : PMF V} (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    sqrtPiUnscale π (sqrtPiScale π f) = f :=
  funext fun x => inv_mul_cancel_left₀ (sqrtPi_pos hpos x).ne' (f x)

/-- `sqrtPiScale π` is left inverse to `sqrtPiUnscale π` when `π` has full support. -/
theorem sqrtPiScale_sqrtPiUnscale {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    sqrtPiScale π (sqrtPiUnscale π v) = v :=
  funext fun x => mul_inv_cancel_left₀ (sqrtPi_pos hpos x).ne' (v x)

private theorem pointwise_mul_eq_zero_iff {w f : V → ℝ} (hw : ∀ x, w x ≠ 0) :
    (fun x => w x * f x) = 0 ↔ f = 0 :=
  ⟨fun h => funext fun x => (mul_eq_zero.mp (congrFun h x)).resolve_left (hw x),
   fun h => funext fun _ => by simp [h]⟩

/-- `sqrtPiScale π f = 0 ↔ f = 0` when `π` has full support. -/
theorem sqrtPiScale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    sqrtPiScale π f = 0 ↔ f = 0 :=
  pointwise_mul_eq_zero_iff fun x => (sqrtPi_pos hpos x).ne'

/-- `sqrtPiUnscale π v = 0 ↔ v = 0` when `π` has full support. -/
theorem sqrtPiUnscale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    sqrtPiUnscale π v = 0 ↔ v = 0 :=
  pointwise_mul_eq_zero_iff fun x => inv_ne_zero (sqrtPi_pos hpos x).ne'

/-- Entrywise reversible similarity `D(P)_{x,y} = √(π x) · P(x,y) · (√(π y))⁻¹`. -/
theorem discriminant_apply_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (x y : V) :
    discriminant P x y =
      Real.sqrt (π x).toReal * transitionMatrix P x y * (Real.sqrt (π y).toReal)⁻¹ := by
  have hpx := pmf_toReal_pos hpos x
  have hpy := pmf_toReal_pos hpos y
  have hdb : (π x).toReal * (P x y).toReal = (π y).toReal * (P y x).toReal := by
    simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal (hrev x y)
  rw [discriminant_apply, transitionMatrix_apply,
    show (P x y).toReal * (P y x).toReal =
      (Real.sqrt (π x).toReal * (P x y).toReal * (Real.sqrt (π y).toReal)⁻¹) ^ 2 by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpx.le, Real.sq_sqrt hpy.le]
      field_simp [hpy.ne']
      linear_combination -(P x y).toReal * hdb,
    Real.sqrt_sq (by positivity)]

/-- Unconditional lazy discriminant `discriminant P.lazy = (1 / 2) • (1 + discriminant P)`. -/
theorem discriminant_lazy [DecidableEq V] (P : MarkovChain V) :
    discriminant P.lazy = (1 / 2 : ℝ) • (1 + discriminant P) := Matrix.ext fun x y => by
  simp only [discriminant_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  have hxy_lazy := transitionMatrix_lazy_apply P x y
  have hyx_lazy := transitionMatrix_lazy_apply P y x
  simp only [transitionMatrix_apply] at hxy_lazy hyx_lazy
  by_cases hxy : x = y
  · subst hxy
    simp only [hxy_lazy, ↓reduceIte, Real.sqrt_mul_self ENNReal.toReal_nonneg,
      Real.sqrt_mul_self (by linarith [ENNReal.toReal_nonneg (a := P x x)] :
        0 ≤ 2⁻¹ * (P x x).toReal + 2⁻¹)]
    ring
  · simp only [hxy_lazy, hyx_lazy, hxy, Ne.symm hxy, ↓reduceIte, add_zero, zero_add]
    rw [show 2⁻¹ * (P x y).toReal * (2⁻¹ * (P y x).toReal) =
        (2⁻¹ : ℝ) ^ 2 * ((P x y).toReal * (P y x).toReal) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring

end PointwiseAdapter

section FiniteSimilarity
variable {V : Type*} [Fintype V]

/-- Left multiplication by `transitionMatrix P` agrees with `P.stepOp`. -/
theorem transitionMatrix_mulVec_eq_stepOp (P : MarkovChain V) (f : V → ℝ) :
    (transitionMatrix P).mulVec f = P.stepOp f :=
  funext fun x => by simp [Matrix.mulVec, dotProduct, MarkovChain.stepOp_apply]

/-- The transition matrix of any finite Markov chain belongs to `Matrix.rowStochastic ℝ V`. -/
theorem transitionMatrix_mem_rowStochastic [DecidableEq V] (P : MarkovChain V) :
    transitionMatrix P ∈ Matrix.rowStochastic ℝ V :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨transitionMatrix_nonneg P, sum_transitionMatrix_row P⟩

/-- Construct a finite `MarkovChain V` from a real row-stochastic matrix `M`. -/
@[expose] noncomputable def ofRowStochastic [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) : MarkovChain V where
  step x := PMF.ofFintype (fun y => ENNReal.ofReal (M x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Matrix.nonneg_of_mem_rowStochastic hM),
      Matrix.sum_row_of_mem_rowStochastic hM x, ENNReal.ofReal_one])

/-- Transition probabilities of `ofRowStochastic hM`. -/
@[simp] theorem ofRowStochastic_apply [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) (x y : V) :
    (ofRowStochastic hM) x y = ENNReal.ofReal (M x y) := by
  dsimp only [ofRowStochastic]
  exact PMF.ofFintype_apply _ y

/-- Round-trip identity `transitionMatrix (ofRowStochastic hM) = M`. -/
@[simp] theorem transitionMatrix_ofRowStochastic [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) : transitionMatrix (ofRowStochastic hM) = M := by
  ext x y
  simp [ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hM)]

/-- Reverse round-trip `ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P`. -/
@[simp] theorem ofRowStochastic_transitionMatrix [DecidableEq V] (P : MarkovChain V) :
    ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P := by
  cases P with
  | mk step =>
    exact congrArg MarkovChain.mk <| funext fun x => PMF.ext fun y =>
      ENNReal.ofReal_toReal ((step x).apply_ne_top y)

/-- The stationary amplitude vector `sqrtPi π` is a unit vector in `ℓ²(V)`. -/
theorem dotProduct_sqrtPi_self (π : PMF V) : dotProduct (sqrtPi π) (sqrtPi π) = 1 := by
  simp only [dotProduct, sqrtPi, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  exact Cslib.Probability.PMF.sum_toReal π

/-- `sqrtPiScale π` is an isometry from `L²(π)` to `ℓ²(V)`. -/
theorem dotProduct_sqrtPiScale (π : PMF V) (f g : V → ℝ) :
    dotProduct (sqrtPiScale π f) (sqrtPiScale π g) = ∑ x : V, (π x).toReal * f x * g x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [sqrtPiScale]
  linear_combination f x * g x * Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := π x))

/-- `sqrtPiScale π` sends the `π`-mean of `f` to `dotProduct (sqrtPi π) (sqrtPiScale π f)`. -/
theorem dotProduct_sqrtPi_sqrtPiScale (π : PMF V) (f : V → ℝ) :
    dotProduct (sqrtPi π) (sqrtPiScale π f) = ∑ x : V, (π x).toReal * f x := by
  have h1 : sqrtPiScale π (fun _ => 1) = sqrtPi π := funext fun _ => mul_one _
  simpa only [h1, mul_one] using dotProduct_sqrtPiScale π (fun _ => 1) f

/-- `π`-zero-mean functions correspond to vectors orthogonal to `sqrtPi π`. -/
theorem sum_mul_eq_zero_iff_dotProduct_sqrtPi (π : PMF V) (f : V → ℝ) :
    ∑ x : V, (π x).toReal * f x = 0 ↔ dotProduct (sqrtPi π) (sqrtPiScale π f) = 0 := by
  rw [dotProduct_sqrtPi_sqrtPiScale]

/-- Vectors orthogonal to `sqrtPi π` unscale to `π`-zero-mean functions. -/
theorem sum_mul_sqrtPiUnscale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    ∑ x : V, (π x).toReal * sqrtPiUnscale π v x = 0 ↔ dotProduct (sqrtPi π) v = 0 := by
  rw [sum_mul_eq_zero_iff_dotProduct_sqrtPi, sqrtPiScale_sqrtPiUnscale hpos]

/-- Matrix diagonal similarity between `discriminant P` and `transitionMatrix P` for a reversible
Markov chain with strictly positive stationary distribution `π`. -/
theorem discriminant_eq_conj_transitionMatrix [DecidableEq V] {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    discriminant P =
      Matrix.diagonal (fun x => Real.sqrt (π x).toReal) *
        transitionMatrix P * Matrix.diagonal (fun x => (Real.sqrt (π x).toReal)⁻¹) := by
  ext x y
  rw [discriminant_apply_of_isReversible hrev hpos]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Intertwining identity: `discriminant P` acts on `sqrtPiScale π f` as `P.stepOp` on `f`. -/
theorem discriminant_mulVec_sqrtPiScale {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = sqrtPiScale π (P.stepOp f) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, sqrtPiScale, MarkovChain.stepOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [discriminant_apply_of_isReversible hrev hpos x y, transitionMatrix_apply]
  linear_combination Real.sqrt (π x).toReal * (P x y).toReal * f y *
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (pmf_toReal_pos hpos y)).ne'

/-- Eigenpair equivalence (forward) between `discriminant P` and `P.stepOp`. -/
theorem discriminant_mulVec_eq_iff_stepOp_eq {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) (μ : ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = μ • sqrtPiScale π f ↔ P.stepOp f = μ • f := by
  rw [discriminant_mulVec_sqrtPiScale hrev hpos,
    show μ • sqrtPiScale π f = sqrtPiScale π (μ • f) from funext fun x => by
      simp [sqrtPiScale, mul_left_comm]]
  exact ⟨fun h => by simpa only [sqrtPiUnscale_sqrtPiScale hpos] using congrArg (sqrtPiUnscale π) h,
    congrArg (sqrtPiScale π)⟩

/-- Eigenpair equivalence (inverse) between `discriminant P` and `P.stepOp`. -/
theorem discriminant_mulVec_eq_iff_stepOp_unscale_eq {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) (μ : ℝ) :
    (discriminant P).mulVec v = μ • v ↔
      P.stepOp (sqrtPiUnscale π v) = μ • sqrtPiUnscale π v := by
  conv_lhs => rw [← sqrtPiScale_sqrtPiUnscale hpos v]
  exact discriminant_mulVec_eq_iff_stepOp_eq hrev hpos (sqrtPiUnscale π v) μ

/-- The stationary amplitude vector `sqrtPi π` is a `1`-eigenvector of `discriminant P`. -/
theorem discriminant_mulVec_sqrtPi {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    (discriminant P).mulVec (sqrtPi π) = sqrtPi π := by
  have h1 : sqrtPi π = sqrtPiScale π (fun _ => 1) := funext fun _ => (mul_one _).symm
  rw [h1, discriminant_mulVec_sqrtPiScale hrev hpos, MarkovChain.stepOp_const]

/-- By symmetry of `discriminant P`, every eigenvector with `μ ≠ 1` is orthogonal to `sqrtPi π`. -/
theorem dotProduct_sqrtPi_eq_zero_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hμ : μ ≠ 1) (heig : (discriminant P).mulVec v = μ • v) :
    dotProduct (sqrtPi π) v = 0 := by
  have hsymm : dotProduct ((discriminant P).mulVec (sqrtPi π)) v =
      dotProduct (sqrtPi π) ((discriminant P).mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, discriminant_transpose]
  rw [discriminant_mulVec_sqrtPi hrev hpos, heig, dotProduct_smul, smul_eq_mul] at hsymm
  exact (mul_eq_zero.mp (by linarith : (1 - μ) * dotProduct (sqrtPi π) v = 0)).resolve_left
    (sub_ne_zero.mpr hμ.symm)

/-! ### Classical Spectral Transfer -/

private theorem sum_pi_mul_sq_pos {π : PMF V} (hpos : ∀ x, π x ≠ 0) {f : V → ℝ} (hf : f ≠ 0) :
    0 < ∑ x : V, (π x).toReal * f x ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf
  exact Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (pmf_toReal_pos hpos x₀) (sq_pos_of_ne_zero hx₀)⟩

private theorem sum_pi_mul_stepOp_of_eigen {P : MarkovChain V} {π : PMF V}
    {f : V → ℝ} {μ : ℝ} (heig : P.stepOp f = μ • f) :
    ∑ x : V, (π x).toReal * f x * P.stepOp f x = μ * ∑ x : V, (π x).toReal * f x ^ 2 := by
  sum_ring [heig, Pi.smul_apply, smul_eq_mul]

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ P.spectralContraction π`. -/
theorem abs_le_spectralContraction_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) : |μ| ≤ P.spectralContraction π := by
  have hS := sum_pi_mul_sq_pos hpos (mt (sqrtPiUnscale_eq_zero_iff hpos v).mp hv)
  have hbound := hrev.isStationary.abs_sum_mul_stepOp_le_spectralContraction
    ((sum_mul_sqrtPiUnscale_eq_zero_iff hpos v).mpr horth)
  rw [sum_pi_mul_stepOp_of_eigen ((discriminant_mulVec_eq_iff_stepOp_unscale_eq hrev hpos v μ).mp
    heig), abs_mul, abs_of_pos hS] at hbound
  exact le_of_mul_le_mul_right hbound hS

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ 1 - P.absSpectralGap π`. -/
theorem abs_le_one_sub_absSpectralGap_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) : |μ| ≤ 1 - P.absSpectralGap π := by
  rw [MarkovChain.one_sub_absSpectralGap]
  exact abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hv horth heig

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`μ ≤ 1 - P.spectralGap π`. -/
theorem le_one_sub_spectralGap_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) : μ ≤ 1 - P.spectralGap π := by
  have hS := sum_pi_mul_sq_pos hpos (mt (sqrtPiUnscale_eq_zero_iff hpos v).mp hv)
  have hgap := P.spectralGap_mul_le_dirichletForm π (sqrtPiUnscale π v)
  rw [(sum_mul_sqrtPiUnscale_eq_zero_iff hpos v).mpr horth] at hgap
  simp only [sub_zero] at hgap
  rw [hrev.dirichletForm_eq_sub, sum_pi_mul_stepOp_of_eigen
    ((discriminant_mulVec_eq_iff_stepOp_unscale_eq hrev hpos v μ).mp heig)] at hgap
  linarith [le_of_mul_le_mul_right (by linarith : P.spectralGap π * _ ≤ (1 - μ) * _) hS]

/-- Unconditional positivity of lazy discriminant eigenvalues: every real eigenvalue `μ` of
`discriminant P.lazy` satisfies `0 ≤ μ`. -/
theorem nonneg_of_discriminant_lazy_eigenvalue {P : MarkovChain V}
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : (discriminant P.lazy).mulVec v = μ • v) : 0 ≤ μ := by
  classical
  have heig' : (discriminant P).mulVec v = (2 * μ - 1) • v := by
    rw [discriminant_lazy, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at heig
    ext x
    have hx : (1 / 2 : ℝ) * (v x + (discriminant P *ᵥ v) x) = μ * v x := congrFun heig x
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  linarith [(abs_le.mp (discriminant_eigenvalue_abs_le_one hv heig')).1]

/-- Every real eigenvalue `μ` of `discriminant P.lazy` on `(sqrtPi π)⊥` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2`. -/
theorem le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P.lazy).mulVec v = μ • v) : 0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 :=
  ⟨nonneg_of_discriminant_lazy_eigenvalue hv heig,
   by simpa only [MarkovChain.spectralGap_lazy] using
     le_one_sub_spectralGap_of_discriminant_eigenvalue hrev.lazy hpos hv horth heig⟩

/-- Every real eigenvalue `μ` of `discriminant P.lazy` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ 1 - P.spectralGap π / 2`. -/
theorem abs_le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P.lazy).mulVec v = μ • v) : |μ| ≤ 1 - P.spectralGap π / 2 := by
  obtain ⟨h0, h1⟩ :=
    le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv horth heig
  rwa [abs_of_nonneg h0]

/-- Attainment of the top nontrivial discriminant eigenvalue `1 - P.spectralGap π`. -/
theorem exists_discriminant_eigenvector_eq_one_sub_spectralGap [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ v : V → ℝ, v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P).mulVec v = (1 - P.spectralGap π) • v := by
  obtain ⟨f, hf_ne, hf_mean, hf_eig⟩ := hrev.exists_eigenfunction_eq_one_sub_spectralGap hpos
  exact ⟨sqrtPiScale π f, mt (sqrtPiScale_eq_zero_iff hpos f).mp hf_ne,
    (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean,
    (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f _).mpr hf_eig⟩

/-- Attainment of the maximum-modulus nontrivial discriminant eigenvalue
`|μ| = P.spectralContraction π`. -/
theorem exists_discriminant_eigenvector_abs_eq_spectralContraction [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ (v : V → ℝ) (μ : ℝ), v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P).mulVec v = μ • v ∧ |μ| = P.spectralContraction π := by
  obtain ⟨f, μ, hf_ne, hf_mean, hf_eig, hμ⟩ :=
    hrev.exists_eigenfunction_abs_eq_spectralContraction hpos
  exact ⟨sqrtPiScale π f, μ, mt (sqrtPiScale_eq_zero_iff hpos f).mp hf_ne,
    (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean,
    (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f μ).mpr hf_eig, hμ⟩

/-- Classical contraction, absolute-gap, and spectral-gap bounds for `μ ≠ 1`. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧ |μ| ≤ 1 - P.absSpectralGap π ∧ μ ≤ 1 - P.spectralGap π :=
  let horth := dotProduct_sqrtPi_eq_zero_of_ne_one hrev hpos hμ heig
  ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hv horth heig,
   abs_le_one_sub_absSpectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig,
   le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig⟩

/-- Classical bounds for every interior eigenvalue `|μ| < 1` of `discriminant P`. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : |μ| < 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧ |μ| ≤ 1 - P.absSpectralGap π ∧ μ ≤ 1 - P.spectralGap π :=
  spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos hv (ne_of_lt (abs_lt.mp hμ).2) heig

/-- Lazy spectral bounds `0 ≤ μ ≤ 1 - P.spectralGap π / 2` for `μ ≠ 1`. -/
theorem lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P.lazy).mulVec v = μ • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 ∧ |μ| ≤ 1 - P.spectralGap π / 2 := by
  obtain ⟨h0, h1⟩ := le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv
    (dotProduct_sqrtPi_eq_zero_of_ne_one hrev.lazy hpos hμ heig) heig
  exact ⟨h0, h1, by rwa [abs_of_nonneg h0]⟩

/-- Attainment of the top nontrivial lazy discriminant eigenvalue `1 - P.spectralGap π / 2`. -/
theorem exists_discriminant_lazy_eigenvector_eq_one_sub_spectralGap_div_two [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ v : V → ℝ, v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P.lazy).mulVec v = (1 - P.spectralGap π / 2) • v := by
  simpa only [MarkovChain.spectralGap_lazy] using
    exists_discriminant_eigenvector_eq_one_sub_spectralGap hrev.lazy hpos

/-! ### Complexified Discriminant Lifts and Random-Walk Bridge -/

/-- The complexified stationary vector `fun x => (sqrtPi π x : ℂ)` is a `1`-eigenvector of
`discriminantC P`. -/
theorem discriminantC_mulVec_sqrtPi {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    (discriminantC P).mulVec (fun x => (sqrtPi π x : ℂ)) = fun x => (sqrtPi π x : ℂ) := by
  rw [discriminantC_mulVec_ofReal, discriminant_mulVec_sqrtPi hrev hpos]

private theorem exists_real_part_eigenvector_of_discriminantC {P : MarkovChain V} {π : PMF V}
    {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ∃ w : V → ℝ, w ≠ 0 ∧ dotProduct (sqrtPi π) w = 0 ∧ (discriminant P).mulVec w = μ • w := by
  by_cases hre : (fun x => (v x).re) = 0
  · exact ⟨fun x => (v x).im,
      fun him => hv (funext fun x => Complex.ext (congrFun hre x) (congrFun him x)),
      by simpa [dotProduct] using congrArg Complex.im horth,
      discriminant_mulVec_im_of_discriminantC heig⟩
  · exact ⟨fun x => (v x).re, hre,
      by simpa [dotProduct] using congrArg Complex.re horth,
      discriminant_mulVec_re_of_discriminantC heig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ P.spectralContraction π` and `μ ≤ 1 - P.spectralGap π`. -/
theorem spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    |μ| ≤ P.spectralContraction π ∧ μ ≤ 1 - P.spectralGap π := by
  obtain ⟨w, hw, hw_orth, hw_eig⟩ := exists_real_part_eigenvector_of_discriminantC hv horth heig
  exact ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig,
    le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P.lazy` on `(sqrtPi π)⊥` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2`. -/
theorem lazy_spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P.lazy).mulVec v = (μ : ℂ) • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 := by
  obtain ⟨w, hw, hw_orth, hw_eig⟩ := exists_real_part_eigenvector_of_discriminantC hv horth heig
  exact le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hw hw_orth hw_eig

/-- For a nonempty simple graph `G` without isolated vertices, `degreeStationary G hG` has
full support. -/
theorem degreeStationary_ne_zero_of_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (v : V) :
    MarkovChain.degreeStationary G hG v ≠ 0 := by
  rw [MarkovChain.degreeStationary_apply]
  exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (hdeg v).ne',
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)⟩

/-- Explicit entry formula `D(randomWalk G)_{x,y} = (√(deg x · deg y))⁻¹` for adjacent `x, y`. -/
theorem discriminant_randomWalk_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x y : V) :
    discriminant (MarkovChain.randomWalk G) x y =
      if G.Adj x y then (Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)))⁻¹ else 0 := by
  rw [discriminant_apply, MarkovChain.randomWalk_apply (hdeg x) y,
    MarkovChain.randomWalk_apply (hdeg y) x]
  by_cases hxy : G.Adj x y
  · simp only [hxy, hxy.symm, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← mul_inv, Real.sqrt_inv]
  · simp [hxy, show ¬ G.Adj y x from fun h => hxy h.symm]

/-- Spectral-gap and contraction bounds for the discriminant of `MarkovChain.randomWalk G`. -/
theorem spectral_bounds_of_discriminant_randomWalk_eigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant (MarkovChain.randomWalk G)).mulVec v = μ • v) :
    |μ| ≤ (MarkovChain.randomWalk G).spectralContraction (MarkovChain.degreeStationary G hG) ∧
      μ ≤ 1 - (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) := by
  obtain ⟨hcontr, _, hgap⟩ := spectral_bounds_of_discriminant_eigenvalue_of_ne_one
    (MarkovChain.isReversible_randomWalk hG) (degreeStationary_ne_zero_of_degree_pos hG hdeg)
    hv hμ heig
  exact ⟨hcontr, hgap⟩

private theorem degreeStationary_toReal_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (v : V) :
    (MarkovChain.degreeStationary G hG v).toReal =
      (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [MarkovChain.degreeStationary_apply]
  ennreal_to_real

private theorem sum_degreeStationary_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (g : V → ℝ) :
    ∑ v : V, (MarkovChain.degreeStationary G hG v).toReal * g v =
      (∑ v : V, g v * (G.degree v : ℝ)) / (2 * (G.edgeFinset.card : ℝ)) := by
  sum_ring [degreeStationary_toReal_eq hG]

end FiniteSimilarity

/-! ### End-to-End Reversible, Lazy, and Graph-Walk Phase-Gap Amplification -/

section Amplification
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem two_mul_sqrt_div_two (x : ℝ) : 2 * Real.sqrt (x / 2) = Real.sqrt (2 * x) := by
  calc 2 * Real.sqrt (x / 2)
      = Real.sqrt (2 ^ 2) * Real.sqrt (x / 2) := by rw [Real.sqrt_sq zero_le_two]
    _ = Real.sqrt (2 ^ 2 * (x / 2)) := (Real.sqrt_mul (sq_nonneg 2) _).symm
    _ = Real.sqrt (2 * x) := by ring_nf

private theorem conductance_le_sqrt_two_mul_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] : G.conductance ≤ Real.sqrt (2 * G.normSpectralGap) :=
  (Real.sqrt_sq G.conductance_nonneg).symm.trans_le <|
    Real.sqrt_le_sqrt (by linarith [G.conductance_sq_div_two_le_normSpectralGap])

/-- End-to-end one-sided single-step Szegedy amplification for a reversible chain. -/
theorem szegedyStep_phase_gap_ge_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * P.spectralGap π) ≤ |lam.arg| ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ :=
  szegedyStep_phase_gap_ge P (P.spectralGap_nonneg π) hrev.spectralGap_le_two
    (fun _ _ hv hveig hlt =>
      (spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig).2.2)
    hψ heig hne1

/-- End-to-end two-sided single-step Szegedy amplification via `P.absSpectralGap π`. -/
theorem szegedyStep_phase_gap_ge_of_absSpectralGap_of_isReversible {P : MarkovChain V}
    {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1)
    (hne_neg1 : lam ≠ -1) :
    Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      |lam.arg| ≤ Real.pi - Real.sqrt (2 * P.absSpectralGap π) ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ ‖lam + 1‖ :=
  szegedyStep_phase_gap_ge_of_abs_le P hrev.isStationary.absSpectralGap_nonneg
    (fun _ _ hv hveig hlt =>
      (spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig).2.1)
    hψ heig hne1 hne_neg1

/-- End-to-end two-step Szegedy walk amplification via `P.absSpectralGap π`. -/
theorem szegedyWalk_phase_gap_ge_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      2 * Real.sqrt (P.absSpectralGap π * (2 - P.absSpectralGap π)) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt (P.absSpectralGap π) ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge P hrev.isStationary.absSpectralGap_nonneg
    (fun _ _ hv hveig hlt =>
      (spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig).2.1)
    hψ heig hne1

/-- End-to-end lazy single-step Szegedy amplification for a reversible chain. -/
theorem szegedyStep_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧ Real.sqrt (P.spectralGap π) ≤ ‖lam - 1‖ := by
  simpa only [MarkovChain.spectralGap_lazy, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
    szegedyStep_phase_gap_ge_of_isReversible hrev.lazy hpos hψ heig hne1

/-- End-to-end lazy two-step Szegedy walk amplification using only `P.spectralGap π`. -/
theorem szegedyWalk_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧
      2 * Real.sqrt ((P.spectralGap π / 2) * (2 - P.spectralGap π / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ := by
  simpa only [mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), two_mul_sqrt_div_two] using
    szegedyWalk_phase_gap_ge_of_nonneg P.lazy (div_nonneg (P.spectralGap_nonneg π) zero_le_two)
      (fun _ _ hv hveig hlt => by
        obtain ⟨h0, hle, _⟩ := lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos
          hv (ne_of_lt (abs_lt.mp hlt).2) hveig
        exact ⟨h0, hle⟩) hψ heig hne1

/-- Identification of the random-walk Dirichlet form with the normalized graph Laplacian form. -/
theorem dirichletForm_randomWalk_eq_lapMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    (MarkovChain.randomWalk G).dirichletForm (MarkovChain.degreeStationary G hG) f =
      (f ⬝ᵥ (G.lapMatrix ℝ).mulVec f) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [(MarkovChain.isReversible_randomWalk hG).dirichletForm_eq_sub f,
    sum_degreeStationary_mul hG (fun x => f x ^ 2)]
  have h2 : ∑ x : V, (MarkovChain.degreeStationary G hG x).toReal * f x *
      (MarkovChain.randomWalk G).stepOp f x =
      (∑ x : V, f x * ∑ y ∈ G.neighborFinset x, f y) / (2 * (G.edgeFinset.card : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MarkovChain.stepOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      show G.neighborFinset x = Finset.univ.filter (G.Adj x) from Finset.ext fun _ => by simp,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [degreeStationary_toReal_eq hG x, MarkovChain.randomWalk_apply (hdeg x) y]
    by_cases hxy : G.Adj x y
    · simp only [hxy, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      field_simp [Nat.cast_ne_zero.mpr (hdeg x).ne']
    · simp [hxy]
  rw [h2, ← sub_div, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  ring

/-- Exact identification of `(MarkovChain.randomWalk G).spectralGap` with `G.normSpectralGap`. -/
theorem spectralGap_randomWalk_eq_normSpectralGap {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) :
    (randomWalk G).spectralGap (degreeStationary G hG) = G.normSpectralGap := by
  have : Nontrivial V := by
    obtain ⟨e, he⟩ := SimpleGraph.edgeFinset_nonempty.mpr hG
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨u, v, G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)⟩⟩
  have hpos := degreeStationary_ne_zero_of_degree_pos hG hdeg
  have hE : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) :=
    mul_pos two_pos (Nat.cast_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hG).card_pos)
  have hmean (f : V → ℝ) :
      (∑ v : V, (degreeStationary G hG v).toReal * f v = 0) ↔
        (∑ v : V, f v * (G.degree v : ℝ) = 0) := by
    rw [sum_degreeStationary_mul hG f, div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right hE.ne', Or.inl⟩
  have hdir (c : ℝ) (f : V → ℝ) :
      c * (∑ v : V, (degreeStationary G hG v).toReal * f v ^ 2) ≤
        (randomWalk G).dirichletForm (degreeStationary G hG) f ↔
      c * (∑ v : V, f v ^ 2 * (G.degree v : ℝ)) ≤ f ⬝ᵥ (G.lapMatrix ℝ).mulVec f := by
    rw [sum_degreeStationary_mul hG (fun v => f v ^ 2),
      dirichletForm_randomWalk_eq_lapMatrix hG hdeg, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hE]
  refine le_antisymm ((SimpleGraph.le_normSpectralGap_iff G hG).mpr fun f hm hp => ?_)
    ((MarkovChain.le_spectralGap_iff hpos).mpr fun f hm => ?_)
  · rw [SimpleGraph.normRayleigh_def, le_div_iff₀ hp, ← hdir]
    exact (MarkovChain.le_spectralGap_iff hpos).mp le_rfl f ((hmean f).mpr hm)
  · rcases (Finset.sum_nonneg fun v _ => by positivity :
        0 ≤ ∑ v : V, f v ^ 2 * (G.degree v : ℝ)).eq_or_lt with hzero | hpos_var
    · rw [sum_degreeStationary_mul hG (fun v => f v ^ 2), ← hzero, zero_div, mul_zero]
      exact MarkovChain.dirichletForm_nonneg _ _ _
    · rw [hdir]
      exact (le_div_iff₀ hpos_var).mp <| SimpleGraph.normRayleigh_def (G := G) (f := f) ▸
        G.normSpectralGap_le_normRayleigh ((hmean f).mp hm) hpos_var

/-- Single-step Szegedy quadratic phase-gap amplification for `MarkovChain.randomWalk G`. -/
theorem szegedyStep_phase_gap_ge_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * (randomWalk G).spectralGap (degreeStationary G hG)) ≤ |lam.arg| ∧
      Real.sqrt (2 * (randomWalk G).spectralGap (degreeStationary G hG)) ≤ ‖lam - 1‖ :=
  szegedyStep_phase_gap_ge_of_isReversible (isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Two-step Szegedy walk quadratic phase-gap amplification for `MarkovChain.randomWalk G`. -/
theorem szegedyWalk_phase_gap_ge_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * (randomWalk G).absSpectralGap (degreeStationary G hG)) ≤ |lam.arg| ∧
      2 * Real.sqrt ((randomWalk G).absSpectralGap (degreeStationary G hG) *
        (2 - (randomWalk G).absSpectralGap (degreeStationary G hG))) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt ((randomWalk G).absSpectralGap (degreeStationary G hG)) ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge_of_isReversible (isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Lazy two-step Szegedy walk amplification for `(MarkovChain.randomWalk G).lazy`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt ((randomWalk G).spectralGap (degreeStationary G hG)) ≤ |lam.arg| ∧
      2 * Real.sqrt (((randomWalk G).spectralGap (degreeStationary G hG) / 2) *
        (2 - (randomWalk G).spectralGap (degreeStationary G hG) / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * (randomWalk G).spectralGap (degreeStationary G hG)) ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge_lazy_of_isReversible (isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Single-step Szegedy amplification for `MarkovChain.randomWalk G` via `G.normSpectralGap`. -/
theorem szegedyStep_phase_gap_ge_randomWalk_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * G.normSpectralGap) ≤ |lam.arg| ∧
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ :=
  spectralGap_randomWalk_eq_normSpectralGap hG hdeg ▸
    szegedyStep_phase_gap_ge_randomWalk hG hdeg hψ heig hne1

/-- Lazy two-step Szegedy amplification for `MarkovChain.randomWalk G` via `G.normSpectralGap`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt G.normSpectralGap ≤ |lam.arg| ∧
      2 * Real.sqrt ((G.normSpectralGap / 2) * (2 - G.normSpectralGap / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ :=
  spectralGap_randomWalk_eq_normSpectralGap hG hdeg ▸
    szegedyWalk_phase_gap_ge_lazy_randomWalk hG hdeg hψ heig hne1

/-- Cheeger-to-Szegedy single-step amplification via `G.conductance`. -/
theorem szegedyStep_phase_gap_ge_randomWalk_conductance {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ :=
  let ⟨harg, hchord⟩ := szegedyStep_phase_gap_ge_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  ⟨conductance_le_sqrt_two_mul_normSpectralGap.trans harg,
    conductance_le_sqrt_two_mul_normSpectralGap.trans hchord⟩

/-- Cheeger-to-Szegedy lazy two-step amplification via `G.conductance`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_conductance {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt 2 * G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ :=
  let ⟨harg, _, hchord⟩ :=
    szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  ⟨(show Real.sqrt 2 * G.conductance = 2 * Real.sqrt (G.conductance ^ 2 / 2) by
        rw [two_mul_sqrt_div_two, Real.sqrt_mul zero_le_two,
          Real.sqrt_sq G.conductance_nonneg]).trans_le
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt G.conductance_sq_div_two_le_normSpectralGap)
        zero_le_two).trans harg),
    conductance_le_sqrt_two_mul_normSpectralGap.trans hchord⟩

end Amplification

/-! ### Two-State Tightness and Asymptotic Quadratic Separation -/

section PrivateTwoStateFamily

private noncomputable def quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain Bool where
  step b := PMF.ofFintype (fun b' => ENNReal.ofReal (if b = b' then 1 - p else p)) (by
    cases b <;>
      simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1])

private def quadSepAltVec : Bool → ℝ := fun b => if b then 1 else -1

@[local simp]
private theorem quadSepChain_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b b' : Bool) :
    ((quadSepChain p hp0 hp1) b b').toReal = if b = b' then 1 - p else p := by
  simpa [quadSepChain] using ENNReal.toReal_ofReal (by split_ifs <;> linarith)

private noncomputable abbrev uniformBool : PMF Bool := PMF.uniformOfFintype Bool

private theorem isReversible_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).IsReversible uniformBool := fun x y => by
  simp only [uniformBool, PMF.uniformOfFintype_apply, quadSepChain, PMF.ofFintype_apply]
  congr 2
  by_cases h : x = y <;> simp [h, Ne.symm]

private theorem uniformBool_ne_zero (b : Bool) : uniformBool b ≠ 0 := by
  simp [uniformBool, PMF.uniformOfFintype_apply]

@[local simp]
private theorem uniformBool_toReal (b : Bool) : (uniformBool b).toReal = 1 / 2 := by
  norm_num [uniformBool, PMF.uniformOfFintype_apply]

private theorem uniformBool_zero_mean_iff (f : Bool → ℝ) :
    (∑ x : Bool, (uniformBool x).toReal * f x = 0) ↔ f false = -f true := by
  simp only [Fintype.sum_bool, uniformBool_toReal]
  constructor <;> intro h <;> linarith

private theorem quadSepChain_stepOp_of_zero_mean (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Bool → ℝ} (hf : f false = -f true) (b : Bool) :
    (quadSepChain p hp0 hp1).stepOp f b = (1 - 2 * p) * f b := by
  cases b <;> simp [MarkovChain.stepOp_apply, hf] <;> ring

private theorem quadSepChain_zero_mean_forms (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Bool → ℝ} (hm : f false = -f true) :
    (∑ x : Bool, (uniformBool x).toReal * f x ^ 2 = f true ^ 2) ∧
      (∑ x : Bool, (uniformBool x).toReal * f x * (quadSepChain p hp0 hp1).stepOp f x =
        (1 - 2 * p) * f true ^ 2) ∧
      ((quadSepChain p hp0 hp1).dirichletForm uniformBool f = 2 * p * f true ^ 2) := by
  have h1 : ∑ x : Bool, (uniformBool x).toReal * f x ^ 2 = f true ^ 2 := by
    simp only [Fintype.sum_bool, uniformBool_toReal, hm]
    ring
  have h2 : ∑ x : Bool, (uniformBool x).toReal * f x * (quadSepChain p hp0 hp1).stepOp f x =
      (1 - 2 * p) * f true ^ 2 := by
    simp only [Fintype.sum_bool, uniformBool_toReal,
      quadSepChain_stepOp_of_zero_mean p hp0 hp1 hm, hm]
    ring
  exact ⟨h1, h2, by
    rw [(isReversible_quadSepChain p hp0 hp1).dirichletForm_eq_sub f, h1, h2]
    ring⟩

private theorem discriminant_quadSepChain_mulVec_alt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (discriminant (quadSepChain p hp0 hp1)).mulVec quadSepAltVec =
      (1 - 2 * p) • quadSepAltVec := funext fun b => by
  cases b <;>
    simp [Matrix.mulVec, dotProduct, quadSepAltVec, Real.sqrt_mul_self (by linarith : 0 ≤ 1 - p),
      Real.sqrt_mul_self hp0] <;> ring

private theorem spectralContraction_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralContraction uniformBool = |1 - 2 * p| := by
  have hstat := (isReversible_quadSepChain p hp0 hp1).isStationary
  refine le_antisymm ((hstat.spectralContraction_le_iff (abs_nonneg _)).mpr fun f hf => ?_) ?_
  · have hm := (uniformBool_zero_mean_iff f).mp hf
    rw [(quadSepChain_zero_mean_forms p hp0 hp1 hm).1]
    simp only [Fintype.sum_bool, uniformBool_toReal,
      quadSepChain_stepOp_of_zero_mean p hp0 hp1 hm, hm, sq_abs]
    linarith [sq_nonneg ((1 - 2 * p) * f true)]
  · have hbound := hstat.abs_sum_mul_stepOp_le_spectralContraction
      ((uniformBool_zero_mean_iff quadSepAltVec).mpr rfl)
    obtain ⟨h1, h2, _⟩ := quadSepChain_zero_mean_forms p hp0 hp1 (f := quadSepAltVec) rfl
    rw [h1, h2] at hbound
    simpa [quadSepAltVec] using hbound

private theorem spectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralGap uniformBool = 2 * p :=
  le_antisymm (by
    have hbound := (quadSepChain p hp0 hp1).spectralGap_mul_le_dirichletForm
      uniformBool quadSepAltVec
    obtain ⟨h1, _, h3⟩ := quadSepChain_zero_mean_forms p hp0 hp1 (f := quadSepAltVec) rfl
    simpa [(uniformBool_zero_mean_iff quadSepAltVec).mpr rfl, h1, h3, quadSepAltVec] using hbound)
    ((MarkovChain.le_spectralGap_iff uniformBool_ne_zero).mpr fun f hf => by
      obtain ⟨h1, _, h3⟩ :=
        quadSepChain_zero_mean_forms p hp0 hp1 ((uniformBool_zero_mean_iff f).mp hf)
      rw [h1, h3])

private theorem absSpectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).absSpectralGap uniformBool = 1 - |1 - 2 * p| := by
  linarith [MarkovChain.one_sub_absSpectralGap (quadSepChain p hp0 hp1) uniformBool,
    spectralContraction_quadSepChain p hp0 hp1]

private theorem exists_small_delta_for_quadratic_sep (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * δ < Real.sqrt δ := by
  set M := max C 0 + 1
  have hM1 : 1 ≤ M := by linarith only [le_max_right C 0]
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨1 / M ^ 2, div_pos zero_lt_one (sq_pos_of_pos hMpos),
    (div_le_one (sq_pos_of_pos hMpos)).mpr (one_le_pow₀ hM1), ?_⟩
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hMpos.le]
  exact (mul_lt_mul_of_pos_right (by linarith only [le_max_left C 0] : C < M)
    (div_pos zero_lt_one (sq_pos_of_pos hMpos))).trans_eq (by field_simp)

end PrivateTwoStateFamily

/-- Prescribed-gap tightness of Szegedy's quadratic phase-gap amplification on `Bool`. -/
theorem exists_reversible_with_exact_szegedy_eigenphase {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      P.spectralGap π = δ ∧ P.absSpectralGap π = δ ∧ ψ ≠ 0 ∧
      (szegedyStep P).mulVec ψ = Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ)) • ψ ∧
      (szegedyWalk P).mulVec ψ =
        Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ)) • ψ ∧
      |(Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ))).arg| = Real.arccos (1 - δ) ∧
      ‖Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ)) - 1‖ = Real.sqrt (2 * δ) ∧
      |(Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ))).arg| = 2 * Real.arccos (1 - δ) ∧
      ‖Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ)) - 1‖ =
        2 * Real.sqrt (δ * (2 - δ)) := by
  let p := δ / 2
  have hp0 : 0 < p := div_pos hδ0 two_pos
  have hp1 : p < 1 := by
    dsimp [p]
    linarith
  have h2p : 2 * p = δ := mul_div_cancel₀ δ two_ne_zero
  set P := quadSepChain p hp0.le hp1.le
  obtain ⟨hψ, _, _, _, _, hstep, _, hwalk, _⟩ := szegedyForward_interior P
    (fun h => one_ne_zero (congrFun h true))
    (discriminant_quadSepChain_mulVec_alt p hp0.le hp1.le)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  refine ⟨P, PMF.uniformOfFintype Bool,
    szegedyEigenvecPos P (Complex.ofReal ∘ quadSepAltVec) (Real.arccos (1 - 2 * p)),
    isReversible_quadSepChain p hp0.le hp1.le, uniformBool_ne_zero,
    by rw [spectralGap_quadSepChain, h2p],
    by rw [absSpectralGap_quadSepChain, h2p, abs_of_nonneg (by linarith), sub_sub_cancel],
    hψ, by simpa only [h2p] using hstep, by simpa only [h2p] using hwalk,
    abs_arg_exp_I_mul_arccos (1 - δ),
    by rw [norm_exp_I_mul_arccos_sub_one (by linarith) (by linarith),
      show 2 * (1 - (1 - δ)) = 2 * δ by ring],
    ?_, by rw [norm_exp_two_I_mul_arccos_sub_one, show 1 - (1 - δ) ^ 2 = δ * (2 - δ) by ring]⟩
  have : Real.arccos (1 - δ) ≤ Real.pi / 2 :=
    Real.arccos_zero ▸ Real.arccos_le_arccos (by linarith)
  grind

/-- Non-vacuous asymptotic quadratic separation for `szegedyStep`. -/
theorem exists_reversible_szegedyStep_quadratic_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (lam : ℂ) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      ψ ≠ 0 ∧ (szegedyStep P).mulVec ψ = lam • ψ ∧ lam ≠ 1 ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      ‖lam - 1‖ = Real.sqrt (2 * P.absSpectralGap π) ∧
      C * P.absSpectralGap π < |lam.arg| ∧ C * P.absSpectralGap π < ‖lam - 1‖ := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, ψ, hrev, hpos, hgap, habs, hψ, hstep, _, harg, hnorm, _, _⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  set lam := Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ))
  have hsqrt_le := sqrt_two_mul_le_arccos hδ0.le (by linarith)
  have hne1 : lam ≠ 1 := fun h1 =>
    (Real.sqrt_pos.mpr (by linarith : 0 < 2 * δ)).ne (by rwa [h1, sub_self, norm_zero] at hnorm)
  have hlt := Real.sqrt_lt_sqrt hδ0.le (by linarith : δ < 2 * δ)
  refine ⟨P, π, lam, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hstep, hne1,
    ?_, by rwa [habs], ?_, ?_⟩ <;> simp only [habs, harg, hnorm] <;> linarith

/-- Non-vacuous asymptotic quadratic separation for `szegedyWalk`. -/
theorem exists_reversible_szegedyWalk_quadratic_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (lam : ℂ) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      ψ ≠ 0 ∧ (szegedyWalk P).mulVec ψ = lam • ψ ∧ lam ≠ 1 ∧
      2 * Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      ‖lam - 1‖ = 2 * Real.sqrt (P.absSpectralGap π * (2 - P.absSpectralGap π)) ∧
      C * P.absSpectralGap π < 2 * Real.sqrt (2 * P.absSpectralGap π) ∧
      C * P.absSpectralGap π < |lam.arg| ∧ C * P.absSpectralGap π < ‖lam - 1‖ := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, ψ, hrev, hpos, hgap, habs, hψ, _, hwalk, _, _, harg2, hnorm2⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  set lam := Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ))
  have hsqrt_le := sqrt_two_mul_le_arccos hδ0.le (by linarith)
  have hne1 : lam ≠ 1 := fun h1 =>
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hδ0 (by linarith : 0 < 2 - δ)))).ne
      (by rwa [h1, sub_self, norm_zero] at hnorm2)
  have hlt1 := Real.sqrt_lt_sqrt hδ0.le (by linarith : δ < 2 * δ)
  have hle2 := Real.sqrt_le_sqrt (le_mul_of_one_le_right hδ0.le (by linarith : 1 ≤ 2 - δ))
  have hpos_s := Real.sqrt_pos.mpr hδ0
  refine ⟨P, π, lam, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hwalk, hne1,
    ?_, by rwa [habs], ?_, ?_, ?_⟩ <;> simp only [habs, harg2, hnorm2] <;> linarith

/-- Unconditional asymptotic quadratic separation between the classical gap `δ` and `2√(2δ)`. -/
theorem exists_reversible_quadratic_gap_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      C * P.absSpectralGap π < 2 * Real.sqrt (2 * P.absSpectralGap π) :=
  let ⟨P, π, _, _, hrev, hpos, hposG, hgap, _, _, _, _, _, hC, _, _⟩ :=
    exists_reversible_szegedyWalk_quadratic_separation C
  ⟨P, π, hrev, hpos, hposG, hgap, hC⟩

/-- Sharpness of `absSpectralGap` vs `spectralGap` for `szegedyWalk` on `Bool` (`spectralGap = 2`,
`absSpectralGap = 0`, and a `(-1)`-eigenvector of `szegedyStep P`). -/
theorem exists_reversible_spectralGap_pos_absSpectralGap_zero :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      P.spectralGap π = 2 ∧ P.absSpectralGap π = 0 ∧ ψ ≠ 0 ∧
      (szegedyStep P).mulVec ψ = (-1 : ℂ) • ψ ∧ (szegedyWalk P).mulVec ψ = (1 : ℂ) • ψ := by
  set P := quadSepChain 1 (by norm_num) (by norm_num)
  have hD : (discriminant P).mulVec quadSepAltVec = (-1 : ℝ) • quadSepAltVec := by
    simpa only [P, show (1 : ℝ) - 2 * 1 = -1 by norm_num] using
      discriminant_quadSepChain_mulVec_alt 1 (by norm_num) (by norm_num)
  obtain ⟨_, hψ, hstep, hwalk⟩ :=
    szegedyForward_eigen_neg_one P (fun h => one_ne_zero (congrFun h true)) hD
  exact ⟨P, uniformBool,
    (szegedyIsometryA P).mulVec (Complex.ofReal ∘ quadSepAltVec),
    isReversible_quadSepChain 1 (by norm_num) (by norm_num), uniformBool_ne_zero,
    by norm_num [P, spectralGap_quadSepChain], by norm_num [P, absSpectralGap_quadSepChain],
    hψ, by rw [hstep, neg_one_smul], by rw [hwalk, one_smul]⟩

end Cslib.Quantum
