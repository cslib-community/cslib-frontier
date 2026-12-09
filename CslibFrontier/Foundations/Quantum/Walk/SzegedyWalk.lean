/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Quantum.JordanProjectors
public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import CslibFrontier.Probability.MarkovChain.Spectral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.LinearAlgebra.PlaneRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Szegedy Quantum Walk

Formalizes Szegedy's single-chain (`Q = P`) discrete-time quantum walk on a finite Markov chain
`P : Cslib.Probability.MarkovChain V`, its complete spectral mapping theorem (forward direction,
orthogonal invariant-block decomposition, converse spectral exhaustion, exact `λ = ±1` eigenspace
characterizations, 2D Jordan plane rotation, and `Cslib.Quantum.ProjectorPair` / Jordan projector
bridge), and end-to-end quadratic phase-gap and chordal-gap amplification for reversible Markov
chains, lazy chains, and simple-graph random walks (including Cheeger conductance bounds and
asymptotic quadratic separation witnesses).

## Main definitions

- `Cslib.Quantum.transitionMatrix`, `Cslib.Quantum.discriminant`, `Cslib.Quantum.discriminantC`:
  transition matrix `P_{x,y}` and symmetric/Hermitian discriminant `D_{x,y} = √(P_{x,y} P_{y,x})`.
- `Cslib.Quantum.szegedyIsometryA`, `Cslib.Quantum.szegedySwap`, `Cslib.Quantum.szegedyIsometryB`:
  register-lifting isometries `A`, `B = S A` and register swap `S`.
- `Cslib.Quantum.szegedyProjA`, `Cslib.Quantum.szegedyProjB`, `Cslib.Quantum.szegedyProjectorPair`,
  `Cslib.Quantum.szegedyRefA`, `Cslib.Quantum.szegedyRefB`:
  orthogonal projectors `Π_A, Π_B`, canonical `ProjectorPair`, and reflections `R_A, R_B`.
- `Cslib.Quantum.szegedyStep` (`U = S R_A`) and `Cslib.Quantum.szegedyWalk` (`W = R_B R_A = U²`).
- `Cslib.Quantum.szegedyEigenvecPos`, `Cslib.Quantum.szegedyEigenvecNeg`,
  `Cslib.Quantum.szegedyInertPos`, `Cslib.Quantum.szegedyInertNeg`, `Cslib.Quantum.jordanOrtho`:
  explicit lifted eigenvectors, inert `±1` swap splitting, and Jordan plane orthonormal frame.
- `Cslib.Quantum.szegedyEigenbasis`, `Cslib.Quantum.szegedyEigenvalue`, `Cslib.Quantum.invBlock`,
  `Cslib.Quantum.busyOrth`, `Cslib.Quantum.decompBlock`, `Cslib.Quantum.szegedySpanBlock`:
  orthogonal invariant-block decomposition of `EuclideanSpace ℂ (V × V)`.
- `Cslib.Quantum.ofRowStochastic`, `Cslib.Quantum.sqrtPi`, `Cslib.Quantum.sqrtPiScale`,
  `Cslib.Quantum.sqrtPiUnscale`: row-stochastic adapter and reversible `D_π^{1/2}` similarity.

## Main results

- **Core operator algebra & spectral norm bound**: `Aᴴ A = Bᴴ B = 1`, `Aᴴ B = Bᴴ A = D_ℂ`,
  unitarity of `szegedyStep P` and `szegedyWalk P`, `W = U²`, and `|μ| ≤ 1` for every eigenvalue
  `μ` of `discriminant P` (`discriminant_eigenvalue_abs_le_one`).
- **Forward spectral mapping**: `szegedyForward_eigen_one`, `szegedyForward_eigen_neg_one`,
  `szegedyForward_interior`, `szegedyForward_of_real_eigenpair`, and inert swap splitting.
- **Orthogonal invariant-block decomposition**: `busyOrth_sup_iSup_invBlock_eq_top`,
  `starProjection_decomp`, `szegedyStep_eigenvector_split`, `szegedyWalk_eigenvector_split`.
- **Converse spectral exhaustion**: `szegedyStep_spectrum_exhaustive`,
  `szegedyWalk_spectrum_exhaustive`, and `szegedyStep_eigenvec_formula`.
- **Exact `λ = ±1` eigenspaces & 2D Jordan plane rotation**: `szegedyWalk_eigenspace_one_iff`,
  `szegedyStep_eigenspace_one_iff`, `szegedyStep_eigenspace_neg_one_iff`,
  `szegedyWalk_pow_mulVec_jordanPlane`, and `szegedyStep_pow_mulVec_jordanPlane`.
- **Jordan projector bridge**: `szegedyProjectorPair_acceptOp_eq`,
  `szegedyProjectorPair_spectral_altChain_mixture`, `finrank_szegedySpanBlock_eq_two`, and
  `finrank_szegedySpanBlock_eq_one_of_abs_eq_one`.
- **Quadratic phase-gap amplification**: `szegedyStep_phase_gap_ge`,
  `szegedyWalk_phase_gap_ge`, `szegedyStep_phase_gap_ge_of_isReversible`,
  `szegedyWalk_phase_gap_ge_of_isReversible`, `szegedyWalk_phase_gap_ge_lazy_of_isReversible`,
  `spectralGap_randomWalk_eq_normSpectralGap`, `szegedyStep_phase_gap_ge_randomWalk_conductance`,
  and `szegedyWalk_phase_gap_ge_lazy_randomWalk_conductance`.
- **Tightness & asymptotic quadratic separation**: `arccos_one_sub_le_pi_div_two_mul_sqrt`,
  `exists_reversible_with_exact_szegedy_eigenphase`, `exists_reversible_quadratic_gap_separation`,
  `exists_reversible_szegedyStep_quadratic_separation`,
  `exists_reversible_szegedyWalk_quadratic_separation`, and
  `exists_reversible_spectralGap_pos_absSpectralGap_zero`.

## References

- M. Szegedy, *Quantum Speed-Up of Markov Chain Based Algorithms*, FOCS 2004, pp. 32–41.
- F. Magniez, A. Nayak, J. Roland, and M. Santha, *Search via Quantum Walk*, STOC 2007, pp. 575–584
  (journal version: SIAM J. Comput. 40(1):142–164, 2011).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix ComplexOrder
open Cslib.Probability

public section

namespace Cslib.Quantum

/-! ## Section 1: Core Definitions, Operator Algebra, and Discriminant Norm Bound -/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transition matrix `(P x y).toReal` of a finite Markov chain `P`. -/
@[expose] noncomputable def transitionMatrix (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun x y => (P x y).toReal

/-- Real symmetric Szegedy discriminant matrix `D_{x,y} = √(P(x, y) P(y, x))`. -/
@[expose] noncomputable def discriminant (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun x y => Real.sqrt ((P x y).toReal * (P y x).toReal)

/-- Complexification of the Szegedy discriminant matrix `discriminant P`. -/
@[expose] noncomputable def discriminantC (P : MarkovChain V) : Matrix V V ℂ :=
  (discriminant P).map Complex.ofReal

/-- Left-register Szegedy isometry `A : ℂ^V → ℂ^(V × V)` with entries
`A_{(x, y), z} = δ_{x, z} √(P(x, y))`. -/
@[expose] noncomputable def szegedyIsometryA (P : MarkovChain V) : Matrix (V × V) V ℂ :=
  Matrix.of fun p z => if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0

/-- Swap matrix `S` on `V × V` exchanging the two registers `|x, y⟩ ↦ |y, x⟩`. -/
@[expose] def szegedySwap (V : Type*) [DecidableEq V] : Matrix (V × V) (V × V) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Right-register Szegedy isometry `B = S A : ℂ^V → ℂ^(V × V)`. -/
@[expose] noncomputable def szegedyIsometryB (P : MarkovChain V) : Matrix (V × V) V ℂ :=
  szegedySwap V * szegedyIsometryA P

/-- Orthogonal projector `Π_A = A Aᴴ` onto the range of `szegedyIsometryA P`. -/
@[expose] noncomputable def szegedyProjA (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedyIsometryA P * (szegedyIsometryA P)ᴴ

/-- Orthogonal projector `Π_B = B Bᴴ` onto the range of `szegedyIsometryB P`. -/
@[expose] noncomputable def szegedyProjB (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedyIsometryB P * (szegedyIsometryB P)ᴴ

/-- Reflection `R_A = 2 Π_A - 1` about the range of `szegedyIsometryA P`. -/
@[expose] noncomputable def szegedyRefA (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  (2 : ℂ) • szegedyProjA P - 1

/-- Reflection `R_B = 2 Π_B - 1` about the range of `szegedyIsometryB P`. -/
@[expose] noncomputable def szegedyRefB (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  (2 : ℂ) • szegedyProjB P - 1

/-- Single-step Szegedy quantum walk operator `U = S R_A`. -/
@[expose] noncomputable def szegedyStep (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedySwap V * szegedyRefA P

/-- Two-step Szegedy quantum walk operator `W = R_B R_A`. -/
@[expose] noncomputable def szegedyWalk (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedyRefB P * szegedyRefA P

end Definitions

section MatrixEntryLemmas

variable {V : Type*}

/-- Entrywise evaluation of `transitionMatrix P`. -/
@[simp] theorem transitionMatrix_apply (P : MarkovChain V) (x y : V) :
    transitionMatrix P x y = (P x y).toReal :=
  rfl

/-- Every entry of `transitionMatrix P` is non-negative. -/
theorem transitionMatrix_nonneg (P : MarkovChain V) (x y : V) :
    0 ≤ transitionMatrix P x y :=
  ENNReal.toReal_nonneg

/-- Entrywise evaluation of `discriminant P`. -/
@[simp] theorem discriminant_apply (P : MarkovChain V) (x y : V) :
    discriminant P x y = Real.sqrt ((P x y).toReal * (P y x).toReal) :=
  rfl

/-- Every entry of `discriminant P` is non-negative. -/
theorem discriminant_nonneg (P : MarkovChain V) (x y : V) :
    0 ≤ discriminant P x y :=
  Real.sqrt_nonneg _

/-- `discriminant P` is a symmetric real matrix. -/
theorem discriminant_transpose (P : MarkovChain V) :
    (discriminant P)ᵀ = discriminant P := by
  ext x y
  simp only [Matrix.transpose_apply, discriminant_apply, mul_comm]

/-- `discriminant P` is Hermitian. -/
theorem discriminant_isHermitian (P : MarkovChain V) :
    (discriminant P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact discriminant_transpose P

/-- Entrywise evaluation of `discriminantC P`. -/
@[simp] theorem discriminantC_apply (P : MarkovChain V) (x y : V) :
    discriminantC P x y = ((Real.sqrt ((P x y).toReal * (P y x).toReal) : ℝ) : ℂ) :=
  rfl

/-- `discriminantC P` is Hermitian. -/
theorem discriminantC_isHermitian (P : MarkovChain V) :
    (discriminantC P).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, discriminantC_apply, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- Each row of `transitionMatrix P` sums to `1`. -/
theorem sum_transitionMatrix_row [Fintype V] (P : MarkovChain V) (x : V) :
    ∑ y : V, transitionMatrix P x y = 1 :=
  Cslib.Probability.PMF.sum_toReal (P x)

/-- Action of `discriminantC P` on a real vector lifted to `ℂ`. -/
theorem discriminantC_mulVec_ofReal [Fintype V] (P : MarkovChain V) (v : V → ℝ) :
    (discriminantC P).mulVec (fun x => (v x : ℂ)) =
      fun x => ((discriminant P).mulVec v x : ℂ) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- Entrywise evaluation of `szegedyIsometryA P`. -/
@[simp] theorem szegedyIsometryA_apply [DecidableEq V] (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryA P p z =
      if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0 :=
  rfl

/-- Entrywise evaluation of `szegedySwap V`. -/
@[simp] theorem szegedySwap_apply [DecidableEq V] (p q : V × V) :
    szegedySwap V p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 :=
  rfl

/-- `szegedySwap V` is Hermitian. -/
theorem szegedySwap_isHermitian [DecidableEq V] : (szegedySwap V).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, szegedySwap_apply]
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact False.elim (h2 ⟨h1.2.symm, h1.1.symm⟩)
  · exact False.elim (h1 ⟨h3.2.symm, h3.1.symm⟩)
  · exact star_zero ℂ

/-- Explicit conjugate transpose identity `(szegedySwap V)ᴴ = szegedySwap V`. -/
@[simp] theorem szegedySwap_conjTranspose [DecidableEq V] : (szegedySwap V)ᴴ = szegedySwap V :=
  szegedySwap_isHermitian

end MatrixEntryLemmas

section IsometryAndWalkIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_szegedySwap_mul (p : V × V) (f : V × V → ℂ) :
    ∑ q : V × V, szegedySwap V p q * f q = f (p.2, p.1) := by
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp only [szegedySwap_apply, and_self, ↓reduceIte, one_mul]
  · intro q _ hq
    have hne : ¬ (p.1 = q.2 ∧ p.2 = q.1) := fun ⟨h1, h2⟩ => hq (Prod.ext h2.symm h1.symm)
    simp only [szegedySwap_apply, hne, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `szegedySwap V` is an involution: `S * S = 1`. -/
@[simp] theorem szegedySwap_mul_self : szegedySwap V * szegedySwap V = 1 := by
  ext p r
  rw [Matrix.mul_apply, sum_szegedySwap_mul, szegedySwap_apply, Matrix.one_apply]
  by_cases hpr : p = r
  · subst hpr
    simp only [↓reduceIte, and_self]
  · have hne : ¬ (p.2 = r.2 ∧ p.1 = r.1) := fun ⟨h2, h1⟩ => hpr (Prod.ext h1 h2)
    simp only [hpr, hne, ↓reduceIte]

/-- `szegedySwap V` belongs to the unitary group. -/
theorem szegedySwap_mem_unitaryGroup : szegedySwap V ∈ Matrix.unitaryGroup (V × V) ℂ :=
  szegedySwap_isHermitian.mem_unitaryGroup_of_mul_self szegedySwap_mul_self

/-- Entrywise evaluation of `szegedyIsometryB P`. -/
@[simp] theorem szegedyIsometryB_apply (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryB P p z =
      if p.2 = z then ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) else 0 := by
  rw [szegedyIsometryB, Matrix.mul_apply, sum_szegedySwap_mul, szegedyIsometryA_apply]

/-- Action of `szegedySwap V` on a vector swaps its coordinates. -/
@[simp] theorem szegedySwap_mulVec (ψ : V × V → ℂ) (p : V × V) :
    (szegedySwap V).mulVec ψ p = ψ (p.2, p.1) :=
  sum_szegedySwap_mul p ψ

/-- Coordinatewise action of `szegedyIsometryA P` on a vector. -/
@[simp] theorem szegedyIsometryA_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryA P).mulVec v p = ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) * v p.1 := by
  simp only [Matrix.mulVec, dotProduct, szegedyIsometryA_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinatewise action of `szegedyIsometryB P` on a vector. -/
@[simp] theorem szegedyIsometryB_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryB P).mulVec v p = ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) * v p.2 := by
  simp only [Matrix.mulVec, dotProduct, szegedyIsometryB_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinatewise action of `(szegedyIsometryA P)ᴴ` on a vector. -/
theorem szegedyIsometryA_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (x : V) :
    (szegedyIsometryA P)ᴴ.mulVec ψ x =
      ∑ y : V, ((Real.sqrt (P x y).toReal : ℝ) : ℂ) * ψ (x, y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, szegedyIsometryA_apply,
    Fintype.sum_prod_type]
  have hsum :
      ∀ u : V,
        ∑ y : V,
            star (if u = x then ((Real.sqrt (P u y).toReal : ℝ) : ℂ) else 0) * ψ (u, y) =
          if u = x then ∑ y : V, ((Real.sqrt (P x y).toReal : ℝ) : ℂ) * ψ (x, y) else 0 := by
    intro u
    by_cases hu : u = x
    · subst hu
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · simp only [hu, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinatewise action of `(szegedyIsometryB P)ᴴ` on a vector. -/
theorem szegedyIsometryB_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (y : V) :
    (szegedyIsometryB P)ᴴ.mulVec ψ y =
      ∑ x : V, ((Real.sqrt (P y x).toReal : ℝ) : ℂ) * ψ (x, y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, szegedyIsometryB_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hsum :
      ∀ v : V,
        ∑ x : V,
            star (if v = y then ((Real.sqrt (P v x).toReal : ℝ) : ℂ) else 0) * ψ (x, v) =
          if v = y then ∑ x : V, ((Real.sqrt (P y x).toReal : ℝ) : ℂ) * ψ (x, y) else 0 := by
    intro v
    by_cases hv : v = y
    · subst hv
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · simp only [hv, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `S * A = B`. -/
@[simp] theorem szegedySwap_mul_isometryA (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryA P = szegedyIsometryB P :=
  rfl

/-- `S * B = A`. -/
@[simp] theorem szegedySwap_mul_isometryB (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryB P = szegedyIsometryA P := by
  rw [szegedyIsometryB, ← Matrix.mul_assoc, szegedySwap_mul_self, Matrix.one_mul]

/-- `Aᴴ * S = Bᴴ`. -/
@[simp] theorem isometryA_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedySwap V = (szegedyIsometryB P)ᴴ := by
  rw [szegedyIsometryB, Matrix.conjTranspose_mul, szegedySwap_conjTranspose]

/-- `Bᴴ * S = Aᴴ`. -/
@[simp] theorem isometryB_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedySwap V = (szegedyIsometryA P)ᴴ := by
  rw [← isometryA_conjTranspose_mul_swap, Matrix.mul_assoc, szegedySwap_mul_self, Matrix.mul_one]

/-- `szegedyIsometryA P` is an isometry: `Aᴴ * A = 1`. -/
@[simp] theorem isometryA_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryA P = 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, szegedyIsometryA_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      have hterm : ∀ y : V, ((Real.sqrt (P x y).toReal : ℝ) : ℂ) *
          ((Real.sqrt (P x y).toReal : ℝ) : ℂ) = ((P x y).toReal : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_one]
      exact congrArg Complex.ofReal (sum_transitionMatrix_row P x)
    · simp only [hxz, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro u _ hux
    simp only [hux, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- `szegedyIsometryB P` is an isometry: `Bᴴ * B = 1`. -/
@[simp] theorem isometryB_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryB P = 1 := by
  rw [szegedyIsometryB, Matrix.conjTranspose_mul, szegedySwap_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (szegedySwap V), szegedySwap_mul_self, Matrix.one_mul,
    isometryA_conjTranspose_mul_isometryA]

/-- Fundamental overlap identity: `Aᴴ * B = discriminantC P`. -/
@[simp] theorem isometryA_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryB P = discriminantC P := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, szegedyIsometryA_apply,
    szegedyIsometryB_apply, discriminantC_apply, Fintype.sum_prod_type]
  have hsum :
      ∀ u : V,
        ∑ v : V,
            star (if u = x then ((Real.sqrt (P u v).toReal : ℝ) : ℂ) else 0) *
              (if v = y then ((Real.sqrt (P v u).toReal : ℝ) : ℂ) else 0) =
          if u = x then ((Real.sqrt ((P x y).toReal * (P y x).toReal) : ℝ) : ℂ) else 0 := by
    intro u
    by_cases hu : u = x
    · subst hu
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul ENNReal.toReal_nonneg]
    · simp only [hu, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Symmetric overlap identity: `Bᴴ * A = discriminantC P`. -/
@[simp] theorem isometryB_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryA P = discriminantC P := by
  have h := congrArg Matrix.conjTranspose (isometryA_conjTranspose_mul_isometryB P)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (discriminantC_isHermitian P).eq] at h
  exact h

private theorem mulVec_eq_zero_iff_of_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℂ} (hM : Mᴴ * M = 1) (v : n → ℂ) :
    M.mulVec v = 0 ↔ v = 0 :=
  ⟨fun h => by
    have h' := congrArg Mᴴ.mulVec h
    rwa [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, Matrix.mulVec_zero] at h',
   fun h => by rw [h, Matrix.mulVec_zero]⟩

/-- `szegedyIsometryA P` has trivial kernel. -/
theorem szegedyIsometryA_mulVec_eq_zero_iff (P : MarkovChain V) (v : V → ℂ) :
    (szegedyIsometryA P).mulVec v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_conjTranspose_mul (isometryA_conjTranspose_mul_isometryA P) v

/-- `szegedyIsometryB P` has trivial kernel. -/
theorem szegedyIsometryB_mulVec_eq_zero_iff (P : MarkovChain V) (v : V → ℂ) :
    (szegedyIsometryB P).mulVec v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_conjTranspose_mul (isometryB_conjTranspose_mul_isometryB P) v

/-- `szegedyIsometryA P` preserves Hermitian dot products. -/
theorem dotProduct_star_isometryA_mulVec (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryA P).mulVec u) ⬝ᵥ (szegedyIsometryA P).mulVec v = star u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
    isometryA_conjTranspose_mul_isometryA, Matrix.vecMul_one]

/-- `szegedyIsometryB P` preserves Hermitian dot products. -/
theorem dotProduct_star_isometryB_mulVec (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryB P).mulVec u) ⬝ᵥ (szegedyIsometryB P).mulVec v = star u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
    isometryB_conjTranspose_mul_isometryB, Matrix.vecMul_one]

/-- Cross Hermitian dot product between ranges of `A` and `B` equals the `D` bilinear form. -/
theorem dotProduct_star_isometryA_isometryB (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryA P).mulVec u) ⬝ᵥ (szegedyIsometryB P).mulVec v =
      star u ⬝ᵥ (discriminantC P).mulVec v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
    isometryA_conjTranspose_mul_isometryB, Matrix.dotProduct_mulVec]

/-- Cross Hermitian dot product between ranges of `B` and `A` equals the `D` bilinear form. -/
theorem dotProduct_star_isometryB_isometryA (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryB P).mulVec u) ⬝ᵥ (szegedyIsometryA P).mulVec v =
      star u ⬝ᵥ (discriminantC P).mulVec v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
    isometryB_conjTranspose_mul_isometryA, Matrix.dotProduct_mulVec]

/-- `szegedyProjA P` is Hermitian. -/
theorem szegedyProjA_isHermitian (P : MarkovChain V) : (szegedyProjA P).IsHermitian := by
  rw [Matrix.IsHermitian, szegedyProjA, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `szegedyProjB P` is Hermitian. -/
theorem szegedyProjB_isHermitian (P : MarkovChain V) : (szegedyProjB P).IsHermitian := by
  rw [Matrix.IsHermitian, szegedyProjB, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `szegedyProjA P` is idempotent: `Π_A * Π_A = Π_A`. -/
@[simp] theorem szegedyProjA_mul_self (P : MarkovChain V) :
    szegedyProjA P * szegedyProjA P = szegedyProjA P := by
  rw [szegedyProjA, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryA P)ᴴ,
    isometryA_conjTranspose_mul_isometryA, Matrix.one_mul]

/-- `szegedyProjB P` is idempotent: `Π_B * Π_B = Π_B`. -/
@[simp] theorem szegedyProjB_mul_self (P : MarkovChain V) :
    szegedyProjB P * szegedyProjB P = szegedyProjB P := by
  rw [szegedyProjB, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryB P)ᴴ,
    isometryB_conjTranspose_mul_isometryB, Matrix.one_mul]

/-- Conjugating `Π_A` by `S` gives `Π_B`. -/
@[simp] theorem szegedySwap_mul_projA_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyProjA P * szegedySwap V = szegedyProjB P := by
  simp only [szegedyProjA, szegedyProjB, szegedyIsometryB, Matrix.conjTranspose_mul,
    szegedySwap_conjTranspose, Matrix.mul_assoc]

/-- Conjugating `Π_B` by `S` gives `Π_A`. -/
@[simp] theorem szegedySwap_mul_projB_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyProjB P * szegedySwap V = szegedyProjA P := by
  rw [← szegedySwap_mul_projA_mul_swap, ← Matrix.mul_assoc (szegedySwap V),
    ← Matrix.mul_assoc (szegedySwap V), szegedySwap_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, szegedySwap_mul_self, Matrix.mul_one]

/-- `Π_A * A = A`. -/
@[simp] theorem szegedyProjA_mul_isometryA (P : MarkovChain V) :
    szegedyProjA P * szegedyIsometryA P = szegedyIsometryA P := by
  rw [szegedyProjA, Matrix.mul_assoc, isometryA_conjTranspose_mul_isometryA, Matrix.mul_one]

/-- `Π_B * B = B`. -/
@[simp] theorem szegedyProjB_mul_isometryB (P : MarkovChain V) :
    szegedyProjB P * szegedyIsometryB P = szegedyIsometryB P := by
  rw [szegedyProjB, Matrix.mul_assoc, isometryB_conjTranspose_mul_isometryB, Matrix.mul_one]

/-- `Π_A * B = A * D`. -/
@[simp] theorem szegedyProjA_mul_isometryB (P : MarkovChain V) :
    szegedyProjA P * szegedyIsometryB P = szegedyIsometryA P * discriminantC P := by
  rw [szegedyProjA, Matrix.mul_assoc, isometryA_conjTranspose_mul_isometryB]

/-- `Π_B * A = B * D`. -/
@[simp] theorem szegedyProjB_mul_isometryA (P : MarkovChain V) :
    szegedyProjB P * szegedyIsometryA P = szegedyIsometryB P * discriminantC P := by
  rw [szegedyProjB, Matrix.mul_assoc, isometryB_conjTranspose_mul_isometryA]

/-- Jordan compression identity: `Π_A * Π_B * Π_A = A * D² * Aᴴ`. -/
theorem szegedyProjA_mul_projB_mul_projA (P : MarkovChain V) :
    szegedyProjA P * szegedyProjB P * szegedyProjA P =
      szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ := by
  calc
    szegedyProjA P * szegedyProjB P * szegedyProjA P
        = szegedyIsometryA P *
            (((szegedyIsometryA P)ᴴ * szegedyIsometryB P) *
              ((szegedyIsometryB P)ᴴ * szegedyIsometryA P)) *
            (szegedyIsometryA P)ᴴ := by
          simp only [szegedyProjA, szegedyProjB, Matrix.mul_assoc]
    _ = szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ := by
          rw [isometryA_conjTranspose_mul_isometryB, isometryB_conjTranspose_mul_isometryA]

/-- `szegedyRefA P` is Hermitian. -/
theorem szegedyRefA_isHermitian (P : MarkovChain V) : (szegedyRefA P).IsHermitian := by
  rw [Matrix.IsHermitian, szegedyRefA, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (szegedyProjA_isHermitian P).eq]
  simp only [star_ofNat]

/-- `szegedyRefB P` is Hermitian. -/
theorem szegedyRefB_isHermitian (P : MarkovChain V) : (szegedyRefB P).IsHermitian := by
  rw [Matrix.IsHermitian, szegedyRefB, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (szegedyProjB_isHermitian P).eq]
  simp only [star_ofNat]

private theorem reflection_mul_self_of_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M * M = M) :
    ((2 : ℂ) • M - 1) * ((2 : ℂ) • M - 1) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    hM, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, smul_smul]
  have h4 : ((2 : ℂ) * 2) • M = (2 : ℂ) • M + (2 : ℂ) • M := by
    rw [← add_smul]
    norm_num
  rw [h4]
  abel

private theorem reflection_mul_of_proj_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} {M : Matrix m n ℂ} (hPM : P * M = M) :
    ((2 : ℂ) • P - 1) * M = M := by
  rw [Matrix.sub_mul, Matrix.smul_mul, hPM, Matrix.one_mul, two_smul, add_sub_cancel_right]

/-- `szegedyRefA P` is an involution: `R_A * R_A = 1`. -/
@[simp] theorem szegedyRefA_mul_self (P : MarkovChain V) :
    szegedyRefA P * szegedyRefA P = 1 :=
  reflection_mul_self_of_idemp (szegedyProjA_mul_self P)

/-- `szegedyRefB P` is an involution: `R_B * R_B = 1`. -/
@[simp] theorem szegedyRefB_mul_self (P : MarkovChain V) :
    szegedyRefB P * szegedyRefB P = 1 :=
  reflection_mul_self_of_idemp (szegedyProjB_mul_self P)

/-- `szegedyRefA P` belongs to the unitary group. -/
theorem szegedyRefA_mem_unitaryGroup (P : MarkovChain V) :
    szegedyRefA P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  (szegedyRefA_isHermitian P).mem_unitaryGroup_of_mul_self (szegedyRefA_mul_self P)

/-- `szegedyRefB P` belongs to the unitary group. -/
theorem szegedyRefB_mem_unitaryGroup (P : MarkovChain V) :
    szegedyRefB P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  (szegedyRefB_isHermitian P).mem_unitaryGroup_of_mul_self (szegedyRefB_mul_self P)

/-- Conjugating `R_A` by `S` yields `R_B`. -/
@[simp] theorem szegedySwap_mul_refA_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyRefA P * szegedySwap V = szegedyRefB P := by
  rw [szegedyRefA, szegedyRefB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    szegedySwap_mul_projA_mul_swap, Matrix.mul_one, szegedySwap_mul_self]

/-- `R_A * A = A`. -/
@[simp] theorem szegedyRefA_mul_isometryA (P : MarkovChain V) :
    szegedyRefA P * szegedyIsometryA P = szegedyIsometryA P :=
  reflection_mul_of_proj_mul (szegedyProjA_mul_isometryA P)

/-- `R_B * B = B`. -/
@[simp] theorem szegedyRefB_mul_isometryB (P : MarkovChain V) :
    szegedyRefB P * szegedyIsometryB P = szegedyIsometryB P :=
  reflection_mul_of_proj_mul (szegedyProjB_mul_isometryB P)

/-- `R_A * B = 2 A D - B`. -/
theorem szegedyRefA_mul_isometryB (P : MarkovChain V) :
    szegedyRefA P * szegedyIsometryB P =
      (2 : ℂ) • (szegedyIsometryA P * discriminantC P) - szegedyIsometryB P := by
  rw [szegedyRefA, Matrix.sub_mul, Matrix.smul_mul, szegedyProjA_mul_isometryB, Matrix.one_mul]

/-- `R_B * A = 2 B D - A`. -/
theorem szegedyRefB_mul_isometryA (P : MarkovChain V) :
    szegedyRefB P * szegedyIsometryA P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P := by
  rw [szegedyRefB, Matrix.sub_mul, Matrix.smul_mul, szegedyProjB_mul_isometryA, Matrix.one_mul]

/-- Single-step action on `A`: `U * A = B`. -/
@[simp] theorem szegedyStep_mul_isometryA (P : MarkovChain V) :
    szegedyStep P * szegedyIsometryA P = szegedyIsometryB P := by
  rw [szegedyStep, Matrix.mul_assoc, szegedyRefA_mul_isometryA, szegedySwap_mul_isometryA]

/-- Single-step action on `B`: `U * B = 2 B D - A`. -/
theorem szegedyStep_mul_isometryB (P : MarkovChain V) :
    szegedyStep P * szegedyIsometryB P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P := by
  rw [szegedyStep, Matrix.mul_assoc, szegedyRefA_mul_isometryB, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc, szegedySwap_mul_isometryA, szegedySwap_mul_isometryB]

/-- Two-step Szegedy walk equals the square of the single-step operator: `W = U * U`. -/
theorem szegedyWalk_eq_step_mul_step (P : MarkovChain V) :
    szegedyWalk P = szegedyStep P * szegedyStep P := by
  rw [szegedyStep, szegedyWalk, ← Matrix.mul_assoc (szegedySwap V * szegedyRefA P),
    szegedySwap_mul_refA_mul_swap]

/-- Two-step action on `A`: `W * A = 2 B D - A`. -/
theorem szegedyWalk_mul_isometryA (P : MarkovChain V) :
    szegedyWalk P * szegedyIsometryA P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P := by
  rw [szegedyWalk, Matrix.mul_assoc, szegedyRefA_mul_isometryA, szegedyRefB_mul_isometryA]

/-- `szegedyStep P` belongs to the unitary group. -/
theorem szegedyStep_mem_unitaryGroup (P : MarkovChain V) :
    szegedyStep P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  Submonoid.mul_mem _ szegedySwap_mem_unitaryGroup (szegedyRefA_mem_unitaryGroup P)

/-- `szegedyWalk P` belongs to the unitary group. -/
theorem szegedyWalk_mem_unitaryGroup (P : MarkovChain V) :
    szegedyWalk P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  Submonoid.mul_mem _ (szegedyRefB_mem_unitaryGroup P) (szegedyRefA_mem_unitaryGroup P)

/-- The canonical `ProjectorPair` `(Π_A, Π_B)` on `EuclideanSpace ℂ (V × V)` associated to `P`. -/
@[expose] noncomputable def szegedyProjectorPair (P : MarkovChain V) :
    ProjectorPair (EuclideanSpace ℂ (V × V)) where
  P0 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P)
  P1 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P)
  isIdemp_P0 := by
    rw [← map_mul, szegedyProjA_mul_self]
  isSelfAdjoint_P0 := by
    rw [IsSelfAdjoint, ← map_star]
    exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (szegedyProjA_isHermitian P).eq
  isIdemp_P1 := by
    rw [← map_mul, szegedyProjB_mul_self]
  isSelfAdjoint_P1 := by
    rw [IsSelfAdjoint, ← map_star]
    exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (szegedyProjB_isHermitian P).eq

/-- First projector of `szegedyProjectorPair P`. -/
@[simp] theorem szegedyProjectorPair_P0 (P : MarkovChain V) :
    (szegedyProjectorPair P).P0 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P) :=
  rfl

/-- Second projector of `szegedyProjectorPair P`. -/
@[simp] theorem szegedyProjectorPair_P1 (P : MarkovChain V) :
    (szegedyProjectorPair P).P1 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P) :=
  rfl

end IsometryAndWalkIdentities

section DiscriminantSpectrum

variable {V : Type*} [Fintype V]

private theorem sum_sq_pos_of_ne_zero {v : V → ℝ} (hv : v ≠ 0) :
    0 < ∑ x : V, v x ^ 2 := by
  have hex : ∃ x : V, v x ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ => sq_nonneg (v x)) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩

private theorem sum_signed_sq_discriminant (P : MarkovChain V) (v : V → ℝ)
    {s : ℝ} (hs : s ^ 2 = 1) :
    ∑ x : V, ∑ y : V,
        (Real.sqrt (P x y).toReal * v x + s * (Real.sqrt (P y x).toReal * v y)) ^ 2 =
      2 * (∑ x : V, v x ^ 2) + 2 * s * ∑ x : V, v x * (discriminant P).mulVec v x := by
  have hexpand :
      ∀ x y : V,
        (Real.sqrt (P x y).toReal * v x + s * (Real.sqrt (P y x).toReal * v y)) ^ 2 =
          (P x y).toReal * v x ^ 2 + (P y x).toReal * v y ^ 2 +
            2 * s * (v x * (discriminant P x y * v y)) := by
    intro x y
    have h1 : Real.sqrt (P x y).toReal ^ 2 = (P x y).toReal :=
      Real.sq_sqrt ENNReal.toReal_nonneg
    have h2 : Real.sqrt (P y x).toReal ^ 2 = (P y x).toReal :=
      Real.sq_sqrt ENNReal.toReal_nonneg
    have h12 : Real.sqrt (P x y).toReal * Real.sqrt (P y x).toReal = discriminant P x y := by
      rw [discriminant_apply, Real.sqrt_mul ENNReal.toReal_nonneg]
    calc
      (Real.sqrt (P x y).toReal * v x + s * (Real.sqrt (P y x).toReal * v y)) ^ 2
          = Real.sqrt (P x y).toReal ^ 2 * v x ^ 2 +
              s ^ 2 * (Real.sqrt (P y x).toReal ^ 2 * v y ^ 2) +
              2 * s * (v x * ((Real.sqrt (P x y).toReal * Real.sqrt (P y x).toReal) * v y)) := by
            ring
      _ = (P x y).toReal * v x ^ 2 + (P y x).toReal * v y ^ 2 +
            2 * s * (v x * (discriminant P x y * v y)) := by
            rw [h1, h2, h12, hs, one_mul]
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hL : ∑ x : V, ∑ y : V, (P x y).toReal * v x ^ 2 = ∑ x : V, v x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hrow : ∑ y : V, (P x y).toReal = 1 := sum_transitionMatrix_row P x
    rw [← Finset.sum_mul, hrow, one_mul]
  have hR : ∑ x : V, ∑ y : V, (P y x).toReal * v y ^ 2 = ∑ y : V, v y ^ 2 := by
    rw [Finset.sum_comm]
    exact hL
  have hC :
      ∑ x : V, ∑ y : V, 2 * s * (v x * (discriminant P x y * v y)) =
        2 * s * ∑ x : V, v x * (discriminant P).mulVec v x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hL, hR, hC]
  ring

/-- Every real eigenvalue `μ` of the Szegedy discriminant matrix satisfies `|μ| ≤ 1`. -/
theorem discriminant_eigenvalue_abs_le_one {P : MarkovChain V} {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (h : (discriminant P).mulVec v = μ • v) : |μ| ≤ 1 := by
  have hpos : 0 < ∑ x : V, v x ^ 2 := sum_sq_pos_of_ne_zero hv
  have hquad : ∑ x : V, v x * (discriminant P).mulVec v x = μ * ∑ x : V, v x ^ 2 := by
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hsub : 0 ≤ 2 * (∑ x : V, v x ^ 2) + 2 * (-1) * (μ * ∑ x : V, v x ^ 2) := by
    rw [← hquad, ← sum_signed_sq_discriminant P v (s := -1) (by norm_num)]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hadd : 0 ≤ 2 * (∑ x : V, v x ^ 2) + 2 * 1 * (μ * ∑ x : V, v x ^ 2) := by
    rw [← hquad, ← sum_signed_sq_discriminant P v (s := 1) (by norm_num)]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  rw [abs_le]
  have hle1 : μ * ∑ x : V, v x ^ 2 ≤ 1 * ∑ x : V, v x ^ 2 := by linarith only [hsub]
  have hge1 : (-1 : ℝ) * ∑ x : V, v x ^ 2 ≤ μ * ∑ x : V, v x ^ 2 := by linarith only [hadd]
  exact ⟨le_of_mul_le_mul_right hge1 hpos, le_of_mul_le_mul_right hle1 hpos⟩

/-- Every complex eigenvector of `discriminantC P` for a real eigenvalue `μ` yields a nonzero
real eigenvector of `discriminant P` for the same eigenvalue `μ`. -/
theorem exists_real_eigenvector_of_discriminantC {P : MarkovChain V} {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (h : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ∃ v : V → ℝ, v ≠ 0 ∧ (discriminant P).mulVec v = μ • v := by
  have hre : (discriminant P).mulVec (fun x => (w x).re) = μ • (fun x => (w x).re) := by
    ext x
    have hx := congrArg Complex.re (congrFun h x)
    simp only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hx ⊢
    exact hx
  have him : (discriminant P).mulVec (fun x => (w x).im) = μ • (fun x => (w x).im) := by
    ext x
    have hx := congrArg Complex.im (congrFun h x)
    simp only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at hx ⊢
    exact hx
  by_cases hre0 : (fun x => (w x).re) = 0
  · refine ⟨fun x => (w x).im, ?_, him⟩
    intro him0
    apply hw
    funext x
    apply Complex.ext
    · exact congrFun hre0 x
    · exact congrFun him0 x
  · exact ⟨fun x => (w x).re, hre0, hre⟩

/-- Every real eigenvalue `μ` of `discriminantC P` satisfies `|μ| ≤ 1`. -/
theorem discriminantC_eigenvalue_abs_le_one {P : MarkovChain V} {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (h : (discriminantC P).mulVec w = (μ : ℂ) • w) : |μ| ≤ 1 := by
  obtain ⟨v, hv, hDv⟩ := exists_real_eigenvector_of_discriminantC hw h
  exact discriminant_eigenvalue_abs_le_one hv hDv

end DiscriminantSpectrum

/-! ## Section 2: Forward Spectral Mapping and Inert Swap Splitting -/

section ForwardSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Private Euclidean and exponential helpers -/

private theorem inner_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) = dotProduct (star u) w := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem norm_sq_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) = dotProduct (star u) u := by
  rw [← inner_toLp_eq_star_dotProduct, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_pow]
  rfl

private theorem norm_toLp_eq_of_star_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    {u : m → ℂ} {w : n → ℂ} (h : dotProduct (star u) u = dotProduct (star w) w) :
    ‖WithLp.toLp 2 u‖ = ‖WithLp.toLp 2 w‖ := by
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    apply Complex.ofReal_inj.mp
    rw [norm_sq_toLp_eq_star_dotProduct, norm_sq_toLp_eq_star_dotProduct, h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : n → ℂ) (y : m → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

private theorem exp_sub_exp_neg_eq_two_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, mul_comm Complex.I (θ : ℂ), ← neg_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) := by ring
    _ = (Complex.I * Complex.I) *
          (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [hI, neg_one_mul]
    _ = 2 * Complex.I *
          ((Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.I / 2) := by ring

private theorem star_exp_I_ofReal (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

omit [DecidableEq V] in
private theorem norm_toLp_ofReal (v : V → ℝ) :
    ‖WithLp.toLp 2 (Complex.ofReal ∘ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (Complex.ofReal ∘ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Function.comp_apply, Complex.norm_real]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [Fintype V] [DecidableEq V] in
private theorem ofReal_comp_ne_zero {v : V → ℝ} (hv : v ≠ 0) :
    (Complex.ofReal ∘ v : V → ℂ) ≠ 0 := by
  intro h
  apply hv
  ext x
  exact Complex.ofReal_eq_zero.mp (congrFun h x)

omit [DecidableEq V] in
private theorem real_mulVec_to_complex (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    (discriminantC P).mulVec (Complex.ofReal ∘ v) = (μ : ℂ) • (Complex.ofReal ∘ v) := by
  change (discriminantC P).mulVec (fun y => (v y : ℂ)) = (μ : ℂ) • (fun y => (v y : ℂ))
  rw [discriminantC_mulVec_ofReal, heig]
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

/-! ### Forward spectral definitions -/

/-- The `+`-branch Szegedy eigenvector candidate `w_+ = B w - exp(-i θ) A w` corresponding to
eigenvalue `exp(i θ)` of `szegedyStep P` and `exp(2 i θ)` of `szegedyWalk P`. -/
@[expose] noncomputable def szegedyEigenvecPos (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    V × V → ℂ :=
  (szegedyIsometryB P).mulVec w -
    Complex.exp (-(Complex.I * (θ : ℂ))) • (szegedyIsometryA P).mulVec w

/-- The `-`-branch Szegedy eigenvector candidate `w_- = B w - exp(i θ) A w` corresponding to
eigenvalue `exp(-i θ)` of `szegedyStep P` and `exp(-2 i θ)` of `szegedyWalk P`. -/
@[expose] noncomputable def szegedyEigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    V × V → ℂ :=
  (szegedyIsometryB P).mulVec w -
    Complex.exp (Complex.I * (θ : ℂ)) • (szegedyIsometryA P).mulVec w

/-- The `(+1)`-eigencomponent `(ψ - S ψ) / 2` of an inert vector `ψ ∈ ker Aᴴ ∩ ker Bᴴ` under
`szegedyStep P`. -/
@[expose] noncomputable def szegedyInertPos (V : Type*) [Fintype V] [DecidableEq V]
    (ψ : V × V → ℂ) : V × V → ℂ :=
  (2⁻¹ : ℂ) • (ψ - (szegedySwap V).mulVec ψ)

/-- The `(-1)`-eigencomponent `(ψ + S ψ) / 2` of an inert vector `ψ ∈ ker Aᴴ ∩ ker Bᴴ` under
`szegedyStep P`. -/
@[expose] noncomputable def szegedyInertNeg (V : Type*) [Fintype V] [DecidableEq V]
    (ψ : V × V → ℂ) : V × V → ℂ :=
  (2⁻¹ : ℂ) • (ψ + (szegedySwap V).mulVec ψ)

/-! ### Inner-product and norm identities for the lifting isometries -/

/-- The left lifting map `A` preserves Euclidean inner products. -/
theorem inner_szegedyIsometryA_mulVec (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) := by
  rw [inner_toLp_eq_star_dotProduct, inner_toLp_eq_star_dotProduct,
    dotProduct_star_isometryA_mulVec]

/-- The right lifting map `B` preserves Euclidean inner products. -/
theorem inner_szegedyIsometryB_mulVec (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) := by
  rw [inner_toLp_eq_star_dotProduct, inner_toLp_eq_star_dotProduct,
    dotProduct_star_isometryB_mulVec]

/-- The cross inner product `⟨A u, B w⟩` equals `⟨u, D_ℂ w⟩`. -/
theorem inner_szegedyIsometryA_szegedyIsometryB (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) := by
  rw [inner_toLp_eq_star_dotProduct, inner_toLp_eq_star_dotProduct,
    dotProduct_star_isometryA_isometryB]

/-- The cross inner product `⟨B u, A w⟩` equals `⟨u, D_ℂ w⟩`. -/
theorem inner_szegedyIsometryB_szegedyIsometryA (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) := by
  rw [inner_toLp_eq_star_dotProduct, inner_toLp_eq_star_dotProduct,
    dotProduct_star_isometryB_isometryA]

/-- The left lifting map `A` is an isometry on `EuclideanSpace ℂ V`. -/
theorem norm_szegedyIsometryA_mulVec (P : MarkovChain V) (w : V → ℂ) :
    ‖WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)‖ = ‖WithLp.toLp 2 w‖ :=
  norm_toLp_eq_of_star_dotProduct (dotProduct_star_isometryA_mulVec P w w)

/-- The right lifting map `B` is an isometry on `EuclideanSpace ℂ V`. -/
theorem norm_szegedyIsometryB_mulVec (P : MarkovChain V) (w : V → ℂ) :
    ‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)‖ = ‖WithLp.toLp 2 w‖ :=
  norm_toLp_eq_of_star_dotProduct (dotProduct_star_isometryB_mulVec P w w)

/-- The left lift `A w` is nonzero whenever `w ≠ 0`. -/
theorem szegedyIsometryA_mulVec_ne_zero (P : MarkovChain V) {w : V → ℂ} (hw : w ≠ 0) :
    (szegedyIsometryA P).mulVec w ≠ 0 :=
  mt (szegedyIsometryA_mulVec_eq_zero_iff P w).mp hw

/-- The right lift `B w` is nonzero whenever `w ≠ 0`. -/
theorem szegedyIsometryB_mulVec_ne_zero (P : MarkovChain V) {w : V → ℂ} (hw : w ≠ 0) :
    (szegedyIsometryB P).mulVec w ≠ 0 :=
  mt (szegedyIsometryB_mulVec_eq_zero_iff P w).mp hw

/-! ### Action of `szegedyStep` and `szegedyWalk` on lifted vectors -/

/-- Applying `szegedyStep P` to `A w` produces `B w`. -/
theorem szegedyStep_mulVec_liftA (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryB P).mulVec w := by
  rw [Matrix.mulVec_mulVec, szegedyStep_mul_isometryA]

/-- Applying `szegedyStep P` to `B w` produces `2 • B (D_ℂ w) - A w`. -/
theorem szegedyStep_mulVec_liftB (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec w) =
      (2 : ℂ) • (szegedyIsometryB P).mulVec ((discriminantC P).mulVec w) -
        (szegedyIsometryA P).mulVec w := by
  rw [Matrix.mulVec_mulVec, szegedyStep_mul_isometryB, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec]

/-! ### Boundary eigenvalues `μ = 1` and `μ = -1` -/

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, the left and right lifts coincide:
`A w = B w`. -/
theorem szegedyIsometryA_mulVec_eq_B_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyIsometryA P).mulVec w = (szegedyIsometryB P).mulVec w := by
  have hnorm : ((‖WithLp.toLp 2 ((szegedyIsometryA P).mulVec w -
      (szegedyIsometryB P).mulVec w)‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [norm_sq_toLp_eq_star_dotProduct, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_star_isometryA_mulVec, dotProduct_star_isometryB_mulVec,
      dotProduct_star_isometryA_isometryB, dotProduct_star_isometryB_isometryA, hD]
    ring
  have h0 : ‖WithLp.toLp 2 ((szegedyIsometryA P).mulVec w - (szegedyIsometryB P).mulVec w)‖ = 0 :=
    sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hnorm)
  have hsub : (szegedyIsometryA P).mulVec w - (szegedyIsometryB P).mulVec w = 0 :=
    congrArg WithLp.ofLp (norm_eq_zero.mp h0)
  exact sub_eq_zero.mp hsub

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyStep P`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  rw [szegedyStep_mulVec_liftA, ← szegedyIsometryA_mulVec_eq_B_of_eigen_one P hD]

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_liftA_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec,
    szegedyStep_mulVec_liftA_of_eigen_one P hD, szegedyStep_mulVec_liftA_of_eigen_one P hD]

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, the right lift satisfies `B w = -(A w)`. -/
theorem szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyIsometryB P).mulVec w = -((szegedyIsometryA P).mulVec w) := by
  have hnorm : ((‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w +
      (szegedyIsometryA P).mulVec w)‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [norm_sq_toLp_eq_star_dotProduct, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_star_isometryA_mulVec, dotProduct_star_isometryB_mulVec,
      dotProduct_star_isometryA_isometryB, dotProduct_star_isometryB_isometryA, hD, dotProduct_neg]
    ring
  have h0 : ‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w + (szegedyIsometryA P).mulVec w)‖ = 0 :=
    sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hnorm)
  have hadd : (szegedyIsometryB P).mulVec w + (szegedyIsometryA P).mulVec w = 0 :=
    congrArg WithLp.ofLp (norm_eq_zero.mp h0)
  exact eq_neg_of_add_eq_zero_left hadd

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `A w` is a `(-1)`-eigenvector of
`szegedyStep P`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) =
      -((szegedyIsometryA P).mulVec w) := by
  rw [szegedyStep_mulVec_liftA, szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hD]

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec,
    szegedyStep_mulVec_liftA_of_eigen_neg_one P hD, Matrix.mulVec_neg,
    szegedyStep_mulVec_liftA_of_eigen_neg_one P hD, neg_neg]

/-- Forward spectral mapping for a real `(+1)`-eigenpair `(1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryA P).mulVec vC = (szegedyIsometryB P).mulVec vC ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) =
        (szegedyIsometryA P).mulVec vC ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) =
        (szegedyIsometryA P).mulVec vC := by
  intro vC
  have hDC : (discriminantC P).mulVec vC = vC := by
    simpa only [Complex.ofReal_one, one_smul] using real_mulVec_to_complex P hD
  refine ⟨szegedyIsometryA_mulVec_eq_B_of_eigen_one P hDC,
    szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
    szegedyStep_mulVec_liftA_of_eigen_one P hDC,
    szegedyWalk_mulVec_liftA_of_eigen_one P hDC⟩

/-- Forward spectral mapping for a real `(-1)`-eigenpair `(-1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_neg_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (-1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryB P).mulVec vC = -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) =
        -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) =
        (szegedyIsometryA P).mulVec vC := by
  intro vC
  have hDC : (discriminantC P).mulVec vC = -vC := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      real_mulVec_to_complex P hD
  refine ⟨szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hDC,
    szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
    szegedyStep_mulVec_liftA_of_eigen_neg_one P hDC,
    szegedyWalk_mulVec_liftA_of_eigen_neg_one P hDC⟩

/-! ### Interior eigenvalues `|μ| < 1` (and general `|μ| ≤ 1`) -/

private theorem exp_I_arccos_pair {μ : ℝ} (hμ : |μ| ≤ 1) :
    Complex.exp (Complex.I * (Real.arccos μ : ℂ)) +
        Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) = 2 * (μ : ℂ) ∧
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) *
        Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) = 1 :=
  ⟨by
    have hcos : Real.cos (Real.arccos μ) = μ :=
      Real.cos_arccos (abs_le.mp hμ).1 (abs_le.mp hμ).2
    conv_rhs => rw [← hcos]
    rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I, ← neg_mul]
    ring,
   by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

private theorem szegedyStep_mulVec_sub_smul (P : MarkovChain V) {μ : ℝ} {w : V → ℂ} {α β : ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w)
    (hsum : α + β = 2 * (μ : ℂ)) (hprod : α * β = 1) :
    (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w) =
      α • ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, szegedyStep_mulVec_liftB, szegedyStep_mulVec_liftA,
    hD, Matrix.mulVec_smul, smul_smul]
  ext p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(szegedyIsometryB P).mulVec w p * hsum +
    (szegedyIsometryA P).mulVec w p * hprod

/-- Exact eigenrelation `U w_+ = exp(i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) •
        szegedyEigenvecPos P w (Real.arccos μ) := by
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  exact szegedyStep_mulVec_sub_smul P hD hsum hprod

/-- Exact eigenrelation `U w_- = exp(-i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
        szegedyEigenvecNeg P w (Real.arccos μ) := by
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  exact szegedyStep_mulVec_sub_smul P hD ((add_comm _ _).trans hsum) ((mul_comm _ _).trans hprod)

/-- Exact eigenrelation `W w_+ = exp(2 i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) •
        szegedyEigenvecPos P w (Real.arccos μ) := by
  rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec,
    szegedyStep_mulVec_eigenvecPos P hμ hD, Matrix.mulVec_smul,
    szegedyStep_mulVec_eigenvecPos P hμ hD, smul_smul, ← Complex.exp_add]
  congr 2
  ring

/-- Exact eigenrelation `W w_- = exp(-2 i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) •
        szegedyEigenvecNeg P w (Real.arccos μ) := by
  rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec,
    szegedyStep_mulVec_eigenvecNeg P hμ hD, Matrix.mulVec_smul,
    szegedyStep_mulVec_eigenvecNeg P hμ hD, smul_smul, ← Complex.exp_add]
  congr 2
  ring

private theorem inner_B_sub_smul_A (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) (α β : ℂ) :
    inner ℂ
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w)) =
    (1 - (β + star α) * (μ : ℂ) + star α * β) * ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_toLp_eq_star_dotProduct, norm_sq_toLp_eq_star_dotProduct, star_sub, star_smul,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_star_isometryA_mulVec, dotProduct_star_isometryB_mulVec,
    dotProduct_star_isometryA_isometryB, dotProduct_star_isometryB_isometryA, hD, dotProduct_smul,
    smul_eq_mul]
  ring

private theorem norm_sq_B_sub_smul_A (P : MarkovChain V) {μ : ℝ} {w : V → ℂ} {α : ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w)
    (hsum : α + star α = 2 * (μ : ℂ)) (hprod : star α * α = 1) :
    ‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w)‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  have h1 : ((‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w -
      α • (szegedyIsometryA P).mulVec w)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ
        (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w))
        (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w)) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_pow]
    rfl
  rw [h1, inner_B_sub_smul_A P hD α α, hsum, hprod]
  push_cast
  ring

/-- Exact squared-norm identity `‖w_+‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  have hstar : star (Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) := by
    rw [← star_exp_I_ofReal, star_star]
  exact norm_sq_B_sub_smul_A P hD (by rw [hstar, add_comm, hsum]) (by rw [hstar, hprod])

/-- Exact squared-norm identity `‖w_-‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  exact norm_sq_B_sub_smul_A P hD
    (by rw [star_exp_I_ofReal, hsum])
    (by rw [star_exp_I_ofReal, mul_comm, hprod])

omit [DecidableEq V] in
private theorem ne_zero_of_norm_sq_eq_two_mul_one_sub_sq {μ : ℝ} {w : V → ℂ} {u : V × V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1)
    (hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2) :
    u ≠ 0 := by
  intro h0
  rw [h0, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos1 : (0 : ℝ) < 1 - μ ^ 2 := by
    rw [sub_pos, ← sq_abs]
    exact pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero
  have hpos2 : (0 : ℝ) < ‖WithLp.toLp 2 w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun hlp => hw (congrArg WithLp.ofLp hlp))
  exact ne_of_lt (mul_pos (mul_pos two_pos hpos1) hpos2) hsq

/-- When `w ≠ 0` and `|μ| < 1`, the `+`-branch eigenvector `w_+` is nonzero. -/
theorem szegedyEigenvecPos_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecPos P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq_two_mul_one_sub_sq hw hμ (norm_sq_szegedyEigenvecPos P (le_of_lt hμ) hD)

/-- When `w ≠ 0` and `|μ| < 1`, the `-`-branch eigenvector `w_-` is nonzero. -/
theorem szegedyEigenvecNeg_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecNeg P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq_two_mul_one_sub_sq hw hμ (norm_sq_szegedyEigenvecNeg P (le_of_lt hμ) hD)

/-- The two forward-branch eigenvectors `w_+` and `w_-` are mutually orthogonal. -/
theorem inner_szegedyEigenvecPos_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    inner ℂ
      (WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ)))
      (WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))) = 0 := by
  set θ : ℝ := Real.arccos μ
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  have h2 := inner_B_sub_smul_A P hD
    (Complex.exp (-(Complex.I * (θ : ℂ)))) (Complex.exp (Complex.I * (θ : ℂ)))
  have hstar : star (Complex.exp (-(Complex.I * (θ : ℂ)))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← star_exp_I_ofReal, star_star]
  rw [hstar] at h2
  have hquad : 1 - (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ))) *
      (μ : ℂ) + Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 0 := by
    linear_combination Complex.exp (Complex.I * (θ : ℂ)) * hsum - hprod
  change inner ℂ
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w -
        Complex.exp (-(Complex.I * (θ : ℂ))) • (szegedyIsometryA P).mulVec w))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w -
        Complex.exp (Complex.I * (θ : ℂ)) • (szegedyIsometryA P).mulVec w)) = 0
  rw [h2, hquad, zero_mul]

/-! ### Explicit span reconstruction of `A w` and `B w` from `w_+` and `w_-` -/

/-- Difference of the two branch eigenvectors: `w_+ - w_- = (2 i sin θ) • A w`. -/
theorem szegedyEigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    szegedyEigenvecPos P w θ - szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryA P).mulVec w := by
  ext p
  simp only [szegedyEigenvecPos, szegedyEigenvecNeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← exp_sub_exp_neg_eq_two_I_sin θ]
  ring

/-- Weighted difference of the two branch eigenvectors:
`e^{i θ} w_+ - e^{-i θ} w_- = (2 i sin θ) • B w`. -/
theorem exp_smul_eigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • szegedyEigenvecPos P w θ -
      Complex.exp (-(Complex.I * (θ : ℂ))) • szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryB P).mulVec w := by
  ext p
  simp only [szegedyEigenvecPos, szegedyEigenvecNeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← exp_sub_exp_neg_eq_two_I_sin θ]
  ring

private theorem two_mul_I_mul_sin_arccos_ne_zero {μ : ℝ} (hμ : |μ| < 1) :
    (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ)) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  rw [Real.sin_arccos]
  have h1 : (0 : ℝ) < 1 - μ ^ 2 := by
    rw [sub_pos, ← sq_abs]
    exact pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr h1))

/-- When `|μ| < 1`, `A w` is an explicit linear combination of `w_+` and `w_-`. -/
theorem szegedyIsometryA_mulVec_eq_linComb_eigenvecs (P : MarkovChain V) {μ : ℝ} (w : V → ℂ)
    (hμ : |μ| < 1) :
    (szegedyIsometryA P).mulVec w =
      (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ))⁻¹ •
        (szegedyEigenvecPos P w (Real.arccos μ) - szegedyEigenvecNeg P w (Real.arccos μ)) := by
  rw [szegedyEigenvecPos_sub_eigenvecNeg, smul_smul,
    inv_mul_cancel₀ (two_mul_I_mul_sin_arccos_ne_zero hμ), one_smul]

/-- When `|μ| < 1`, `B w` is an explicit linear combination of `w_+` and `w_-`. -/
theorem szegedyIsometryB_mulVec_eq_linComb_eigenvecs (P : MarkovChain V) {μ : ℝ} (w : V → ℂ)
    (hμ : |μ| < 1) :
    (szegedyIsometryB P).mulVec w =
      (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ))⁻¹ •
        (Complex.exp (Complex.I * (Real.arccos μ : ℂ)) •
          szegedyEigenvecPos P w (Real.arccos μ) -
        Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
          szegedyEigenvecNeg P w (Real.arccos μ)) := by
  rw [exp_smul_eigenvecPos_sub_eigenvecNeg, smul_smul,
    inv_mul_cancel₀ (two_mul_I_mul_sin_arccos_ne_zero hμ), one_smul]

/-- Bundled forward spectral mapping for a real interior eigenpair `(μ, v)` (`|μ| < 1`) of
`discriminant P`. -/
theorem szegedyForward_interior (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (hD : (discriminant P).mulVec v = μ • v) (hμ : |μ| < 1) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    let θ : ℝ := Real.arccos μ
    let wPos := szegedyEigenvecPos P vC θ
    let wNeg := szegedyEigenvecNeg P vC θ
    wPos ≠ 0 ∧ wNeg ≠ 0 ∧
      ‖WithLp.toLp 2 wPos‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 ∧
      ‖WithLp.toLp 2 wNeg‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 ∧
      inner ℂ (WithLp.toLp 2 wPos) (WithLp.toLp 2 wNeg) = 0 ∧
      (szegedyStep P).mulVec wPos = Complex.exp (Complex.I * (θ : ℂ)) • wPos ∧
      (szegedyStep P).mulVec wNeg = Complex.exp (-(Complex.I * (θ : ℂ))) • wNeg ∧
      (szegedyWalk P).mulVec wPos = Complex.exp (2 * Complex.I * (θ : ℂ)) • wPos ∧
      (szegedyWalk P).mulVec wNeg = Complex.exp (-(2 * Complex.I * (θ : ℂ))) • wNeg := by
  intro vC θ wPos wNeg
  have hDC : (discriminantC P).mulVec vC = (μ : ℂ) • vC := real_mulVec_to_complex P hD
  have hvC : vC ≠ 0 := ofReal_comp_ne_zero hv
  have hnormV : ‖WithLp.toLp 2 vC‖ = ‖WithLp.toLp 2 v‖ := norm_toLp_ofReal v
  have hle : |μ| ≤ 1 := le_of_lt hμ
  refine ⟨szegedyEigenvecPos_ne_zero P hvC hμ hDC,
    szegedyEigenvecNeg_ne_zero P hvC hμ hDC, ?_, ?_,
    inner_szegedyEigenvecPos_eigenvecNeg P hle hDC,
    szegedyStep_mulVec_eigenvecPos P hle hDC,
    szegedyStep_mulVec_eigenvecNeg P hle hDC,
    szegedyWalk_mulVec_eigenvecPos P hle hDC,
    szegedyWalk_mulVec_eigenvecNeg P hle hDC⟩
  · rw [norm_sq_szegedyEigenvecPos P hle hDC, hnormV]
  · rw [norm_sq_szegedyEigenvecNeg P hle hDC, hnormV]

/-- Complete forward spectral trichotomy for any real eigenpair `(μ, v)` of `discriminant P`:
automatically `|μ| ≤ 1`, and either `μ = 1`, `μ = -1`, or `|μ| < 1` with orthogonal lifted
eigenpairs for both `szegedyStep P` and `szegedyWalk P`. -/
theorem szegedyForward_of_real_eigenpair (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (hD : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ 1 ∧
      ((μ = 1 ∧ (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          (szegedyIsometryA P).mulVec (Complex.ofReal ∘ v) ∧
        (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          (szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) ∨
      (μ = -1 ∧ (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          -((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) ∧
        (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          (szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) ∨
      (|μ| < 1 ∧
        szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ) ≠ 0 ∧
        szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ) ≠ 0 ∧
        (szegedyStep P).mulVec (szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (Complex.I * (Real.arccos μ : ℂ)) •
            szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ) ∧
        (szegedyStep P).mulVec (szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
            szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ) ∧
        (szegedyWalk P).mulVec (szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) •
            szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ) ∧
        (szegedyWalk P).mulVec (szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) •
            szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ))) := by
  have hle : |μ| ≤ 1 := discriminant_eigenvalue_abs_le_one hv hD
  refine ⟨hle, ?_⟩
  rcases eq_or_lt_of_le hle with habs | hlt
  · rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · left
      rcases szegedyForward_eigen_one P hv hD with ⟨_, _, hstep, hwalk⟩
      exact ⟨rfl, hstep, hwalk⟩
    · right
      left
      rcases szegedyForward_eigen_neg_one P hv hD with ⟨_, _, hstep, hwalk⟩
      exact ⟨rfl, hstep, hwalk⟩
  · right
    right
    rcases szegedyForward_interior P hv hD hlt with
      ⟨hpos, hneg, _, _, _, hstepPos, hstepNeg, hwalkPos, hwalkNeg⟩
    exact ⟨hlt, hpos, hneg, hstepPos, hstepNeg, hwalkPos, hwalkNeg⟩

/-! ### Action and orthogonal `±1` swap splitting on `ker Aᴴ ∩ ker Bᴴ` -/

/-- On `ker Aᴴ`, the reflection `szegedyRefA P` acts as negation. -/
theorem szegedyRefA_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) :
    (szegedyRefA P).mulVec ψ = -ψ := by
  rw [szegedyRefA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    szegedyProjA, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero, smul_zero, zero_sub]

/-- On `ker Bᴴ`, the reflection `szegedyRefB P` acts as negation. -/
theorem szegedyRefB_mulVec_of_kerB (P : MarkovChain V) {ψ : V × V → ℂ}
    (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyRefB P).mulVec ψ = -ψ := by
  rw [szegedyRefB, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    szegedyProjB, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero, smul_zero, zero_sub]

/-- On `ker Aᴴ`, the single-step walk `szegedyStep P` acts as `-S`. -/
theorem szegedyStep_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec ψ = -((szegedySwap V).mulVec ψ) := by
  rw [szegedyStep, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_of_kerA P hA, Matrix.mulVec_neg]

/-- On the inert subspace `ker Aᴴ ∩ ker Bᴴ`, the two-step walk `szegedyWalk P` acts as the
identity. -/
theorem szegedyWalk_mulVec_of_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec ψ = ψ := by
  rw [szegedyWalk, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_of_kerA P hA, Matrix.mulVec_neg,
    szegedyRefB_mulVec_of_kerB P hB, neg_neg]

/-- Bundled action of `R_A`, `R_B`, `U`, and `W` on `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInert_action (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyRefA P).mulVec ψ = -ψ ∧
      (szegedyRefB P).mulVec ψ = -ψ ∧
      (szegedyStep P).mulVec ψ = -((szegedySwap V).mulVec ψ) ∧
      (szegedyWalk P).mulVec ψ = ψ :=
  ⟨szegedyRefA_mulVec_of_kerA P hA, szegedyRefB_mulVec_of_kerB P hB,
    szegedyStep_mulVec_of_kerA P hA, szegedyWalk_mulVec_of_inert P hA hB⟩

/-- The `±1` swap splitting decomposes every vector `ψ` as
`szegedyInertPos V ψ + szegedyInertNeg V ψ = ψ`. -/
theorem szegedyInertPos_add_neg (ψ : V × V → ℂ) :
    szegedyInertPos V ψ + szegedyInertNeg V ψ = ψ := by
  ext p
  simp only [szegedyInertPos, szegedyInertNeg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

/-- The swap-antisymmetric component `szegedyInertPos V ψ` stays in `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInertPos_mem_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyIsometryA P)ᴴ.mulVec (szegedyInertPos V ψ) = 0 ∧
      (szegedyIsometryB P)ᴴ.mulVec (szegedyInertPos V ψ) = 0 := by
  constructor
  · rw [szegedyInertPos, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      isometryA_conjTranspose_mul_swap, hA, hB, sub_self, smul_zero]
  · rw [szegedyInertPos, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      isometryB_conjTranspose_mul_swap, hA, hB, sub_self, smul_zero]

/-- The swap-symmetric component `szegedyInertNeg V ψ` stays in `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInertNeg_mem_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyIsometryA P)ᴴ.mulVec (szegedyInertNeg V ψ) = 0 ∧
      (szegedyIsometryB P)ᴴ.mulVec (szegedyInertNeg V ψ) = 0 := by
  constructor
  · rw [szegedyInertNeg, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      isometryA_conjTranspose_mul_swap, hA, hB, add_zero, smul_zero]
  · rw [szegedyInertNeg, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      isometryB_conjTranspose_mul_swap, hA, hB, add_zero, smul_zero]

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertPos V ψ` is a `(+1)`-eigenvector of `szegedyStep P`. -/
theorem szegedyStep_mulVec_inertPos (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec (szegedyInertPos V ψ) = szegedyInertPos V ψ := by
  have hmem := (szegedyInertPos_mem_inert P hA hB).1
  rw [szegedyStep_mulVec_of_kerA P hmem, szegedyInertPos, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, szegedySwap_mul_self, Matrix.one_mulVec]
  ext p
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is a `(-1)`-eigenvector of `szegedyStep P`. -/
theorem szegedyStep_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec (szegedyInertNeg V ψ) = -(szegedyInertNeg V ψ) := by
  have hmem := (szegedyInertNeg_mem_inert P hA hB).1
  rw [szegedyStep_mulVec_of_kerA P hmem, szegedyInertNeg, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, szegedySwap_mul_self, Matrix.one_mulVec]
  ext p
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertPos V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertPos (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertPos V ψ) = szegedyInertPos V ψ := by
  have hmem := szegedyInertPos_mem_inert P hA hB
  exact szegedyWalk_mulVec_of_inert P hmem.1 hmem.2

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertNeg V ψ) = szegedyInertNeg V ψ := by
  have hmem := szegedyInertNeg_mem_inert P hA hB
  exact szegedyWalk_mulVec_of_inert P hmem.1 hmem.2

/-- The two swap-splitting components `szegedyInertPos V ψ` and `szegedyInertNeg V ψ` are
orthogonal for every `ψ : V × V → ℂ`. -/
theorem inner_szegedyInertPos_inertNeg (ψ : V × V → ℂ) :
    inner ℂ (WithLp.toLp 2 (szegedyInertPos V ψ))
      (WithLp.toLp 2 (szegedyInertNeg V ψ)) = 0 := by
  rw [inner_toLp_eq_star_dotProduct, szegedyInertPos, szegedyInertNeg, star_smul, star_sub,
    smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_add, dotProduct_add,
    smul_eq_mul, smul_eq_mul]
  have hSS : dotProduct (star ((szegedySwap V).mulVec ψ)) ((szegedySwap V).mulVec ψ) =
      dotProduct (star ψ) ψ := by
    rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, szegedySwap_conjTranspose,
      szegedySwap_mul_self, Matrix.one_mulVec]
  have hS1 : dotProduct (star ((szegedySwap V).mulVec ψ)) ψ =
      dotProduct (star ψ) ((szegedySwap V).mulVec ψ) := by
    rw [star_mulVec_dotProduct, szegedySwap_conjTranspose]
  rw [hSS, hS1]
  ring

end ForwardSpectrum

/-! ## Section 3: Orthogonal Invariant-Block Decomposition -/

section OrthogonalDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Private `Matrix.toEuclideanLin` transport helpers -/

private theorem toEuclideanLin_eq_toLp_mulVec_aux {m n : Type*}
    [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin M x = WithLp.toLp 2 (M.mulVec x.ofLp) := by
  rfl

private theorem toEuclideanLin_mul_aux {l m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix l m ℂ) (N : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  rw [toEuclideanLin_eq_toLp_mulVec_aux, toEuclideanLin_eq_toLp_mulVec_aux,
    toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_aux {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (1 : Matrix n n ℂ) x = x := by
  rw [toEuclideanLin_eq_toLp_mulVec_aux, Matrix.one_mulVec, WithLp.toLp_ofLp]

private theorem toEuclideanLin_inner_adjoint_aux {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    inner ℂ (Matrix.toEuclideanLin M x) y = inner ℂ x (Matrix.toEuclideanLin Mᴴ y) := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-! ### Eigenbasis, invariant blocks, and common orthogonal complement -/

/-- Canonical orthonormal eigenbasis of the Hermitian discriminant matrix `discriminantC P`. -/
@[expose] noncomputable def szegedyEigenbasis (P : MarkovChain V) :
    OrthonormalBasis V ℂ (EuclideanSpace ℂ V) :=
  (discriminantC_isHermitian P).eigenvectorBasis

/-- Real eigenvalues of the Hermitian discriminant matrix `discriminantC P`, indexed by `V`. -/
@[expose] noncomputable def szegedyEigenvalue (P : MarkovChain V) (j : V) : ℝ :=
  (discriminantC_isHermitian P).eigenvalues j

/-- The 1D/2D Szegedy invariant block associated with the `j`-th eigenpair of `discriminantC P`,
spanned by `A (b j)` and `B (b j)`. -/
@[expose] noncomputable def invBlock (P : MarkovChain V) (j : V) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  Submodule.span ℂ
    {WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp),
     WithLp.toLp 2 ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp)}

/-- The common orthogonal complement `ker Aᴴ ⊓ ker Bᴴ` of the ranges of `A` and `B`. -/
@[expose] noncomputable def busyOrth (P : MarkovChain V) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  LinearMap.ker (Matrix.toEuclideanLin (szegedyIsometryA P)ᴴ) ⊓
    LinearMap.ker (Matrix.toEuclideanLin (szegedyIsometryB P)ᴴ)

/-- Indexed family of orthogonal blocks over `Option V`: `none ↦ busyOrth P`,
`some j ↦ invBlock P j`. -/
@[expose] noncomputable def decompBlock (P : MarkovChain V) :
    Option V → Submodule ℂ (EuclideanSpace ℂ (V × V))
  | none => busyOrth P
  | some j => invBlock P j

/-! ### Eigenbasis and inner-product identities -/

/-- By proof irrelevance, `szegedyEigenbasis P` coincides definitionally with
`hDc.eigenvectorBasis` for any Hermiticity proof `hDc`. -/
theorem szegedyEigenbasis_eq_eigenvectorBasis (P : MarkovChain V)
    (hDc : (discriminantC P).IsHermitian) :
    szegedyEigenbasis P = hDc.eigenvectorBasis :=
  rfl

/-- By proof irrelevance, `szegedyEigenvalue P j` coincides definitionally with
`hDc.eigenvalues j` for any Hermiticity proof `hDc`. -/
theorem szegedyEigenvalue_eq_eigenvalues (P : MarkovChain V)
    (hDc : (discriminantC P).IsHermitian) (j : V) :
    szegedyEigenvalue P j = hDc.eigenvalues j :=
  rfl

/-- Eigenvector equation `(discriminantC P).mulVec (b j) = μ_j • (b j)` for
`szegedyEigenbasis P`. -/
theorem szegedyEigenbasis_mulVec (P : MarkovChain V) (j : V) :
    (discriminantC P).mulVec (szegedyEigenbasis P j).ofLp =
      (szegedyEigenvalue P j : ℂ) • (szegedyEigenbasis P j).ofLp := by
  have h := (discriminantC_isHermitian P).mulVec_eigenvectorBasis j
  ext x
  have hx := congrFun h x
  simpa only [szegedyEigenbasis, szegedyEigenvalue, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul] using hx

/-- Euclidean linear-map form of the eigenvector equation for `szegedyEigenbasis P`. -/
theorem szegedyEigenbasis_toEuclideanLin (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (discriminantC P) (szegedyEigenbasis P j) =
      (szegedyEigenvalue P j : ℂ) • szegedyEigenbasis P j := by
  apply WithLp.ofLp_injective
  simpa only [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
    szegedyEigenbasis_mulVec P j

/-- Every basis vector in `szegedyEigenbasis P` is nonzero. -/
theorem szegedyEigenbasis_ne_zero (P : MarkovChain V) (j : V) :
    szegedyEigenbasis P j ≠ 0 := by
  intro h0
  have hnorm : ‖szegedyEigenbasis P j‖ = 1 := (szegedyEigenbasis P).orthonormal.1 j
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `szegedyIsometryA P` preserves inner products (`Aᴴ A = I`). -/
theorem inner_toEuclideanLin_szegedyIsometryA (P : MarkovChain V)
    (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryA P) u)
      (Matrix.toEuclideanLin (szegedyIsometryA P) v) = inner ℂ u v := by
  rw [toEuclideanLin_inner_adjoint_aux, ← toEuclideanLin_mul_aux,
    isometryA_conjTranspose_mul_isometryA, toEuclideanLin_one_aux]

/-- `szegedyIsometryB P` preserves inner products (`Bᴴ B = I`). -/
theorem inner_toEuclideanLin_szegedyIsometryB (P : MarkovChain V)
    (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) = inner ℂ u v := by
  rw [toEuclideanLin_inner_adjoint_aux, ← toEuclideanLin_mul_aux,
    isometryB_conjTranspose_mul_isometryB, toEuclideanLin_one_aux]

/-- Cross inner product `⟪A u, B v⟫ = ⟪u, D v⟫` (`Aᴴ B = D`). -/
theorem inner_toEuclideanLin_szegedyIsometryA_B (P : MarkovChain V)
    (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryA P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by
  rw [toEuclideanLin_inner_adjoint_aux, ← toEuclideanLin_mul_aux,
    isometryA_conjTranspose_mul_isometryB]

/-- Cross inner product `⟪B u, A v⟫ = ⟪u, D v⟫` (`Bᴴ A = D`). -/
theorem inner_toEuclideanLin_szegedyIsometryB_A (P : MarkovChain V)
    (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryA P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by
  rw [toEuclideanLin_inner_adjoint_aux, ← toEuclideanLin_mul_aux,
    isometryB_conjTranspose_mul_isometryA]

/-! ### Characterization and pairwise orthogonality of `invBlock` and `busyOrth` -/

/-- Equivalent `Matrix.toEuclideanLin` span presentation of `invBlock P j`. -/
theorem invBlock_eq_span_toEuclideanLin (P : MarkovChain V) (j : V) :
    invBlock P j = Submodule.span ℂ
      {Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j),
       Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)} := by
  simp only [invBlock, toEuclideanLin_eq_toLp_mulVec_aux]

/-- Explicit linear-combination characterization of membership in `invBlock P j`. -/
theorem mem_invBlock_iff (P : MarkovChain V) (j : V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ invBlock P j ↔
      ∃ α β : ℂ,
        α • Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) +
          β • Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) = φ := by
  rw [invBlock_eq_span_toEuclideanLin, Submodule.mem_span_pair]

/-- Explicit `WithLp.toLp` characterization of membership in `invBlock P j`. -/
theorem mem_invBlock_iff_toLp (P : MarkovChain V) (j : V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ invBlock P j ↔
      ∃ α β : ℂ,
        α • WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp) +
          β • WithLp.toLp 2 ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp) = φ := by
  rw [invBlock, Submodule.mem_span_pair]

/-- Coordinatewise `mulVec` characterization of membership in `busyOrth P`. -/
theorem mem_busyOrth_iff (P : MarkovChain V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ busyOrth P ↔
      (szegedyIsometryA P)ᴴ.mulVec φ.ofLp = 0 ∧ (szegedyIsometryB P)ᴴ.mulVec φ.ofLp = 0 := by
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have := congrArg WithLp.ofLp hA
      simpa only [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_zero] using this
    · have := congrArg WithLp.ofLp hB
      simpa only [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_zero] using this
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · apply WithLp.ofLp_injective
      simpa only [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hA
    · apply WithLp.ofLp_injective
      simpa only [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hB

/-- Distinct invariant blocks `invBlock P j` and `invBlock P k` (`j ≠ k`) are orthogonal. -/
theorem invBlock_isOrtho (P : MarkovChain V) {j k : V} (hjk : j ≠ k) :
    invBlock P j ⟂ invBlock P k := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rcases (mem_invBlock_iff P j x).mp hx with ⟨α₁, β₁, rfl⟩
  rcases (mem_invBlock_iff P k y).mp hy with ⟨α₂, β₂, rfl⟩
  have hjk0 : inner ℂ (szegedyEigenbasis P j) (szegedyEigenbasis P k) = 0 :=
    (szegedyEigenbasis P).orthonormal.inner_eq_zero hjk
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_toEuclideanLin_szegedyIsometryA, inner_toEuclideanLin_szegedyIsometryB,
    inner_toEuclideanLin_szegedyIsometryA_B, inner_toEuclideanLin_szegedyIsometryB_A,
    szegedyEigenbasis_toEuclideanLin, hjk0, mul_zero, add_zero]

/-- Elementwise orthogonality between distinct invariant blocks. -/
theorem inner_eq_zero_of_mem_invBlock (P : MarkovChain V) {j k : V} (hjk : j ≠ k)
    {x y : EuclideanSpace ℂ (V × V)} (hx : x ∈ invBlock P j) (hy : y ∈ invBlock P k) :
    inner ℂ x y = 0 :=
  (invBlock_isOrtho P hjk).inner_eq hx hy

/-- Every invariant block `invBlock P j` is orthogonal to `busyOrth P`. -/
theorem invBlock_isOrtho_busyOrth (P : MarkovChain V) (j : V) :
    invBlock P j ⟂ busyOrth P := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rcases (mem_invBlock_iff P j x).mp hx with ⟨α, β, rfl⟩
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker] at hy
  simp only [inner_add_left, inner_smul_left, toEuclideanLin_inner_adjoint_aux,
    hy.1, hy.2, inner_zero_right, mul_zero, add_zero]

/-- `busyOrth P` is orthogonal to every invariant block `invBlock P j`. -/
theorem busyOrth_isOrtho_invBlock (P : MarkovChain V) (j : V) :
    busyOrth P ⟂ invBlock P j :=
  (invBlock_isOrtho_busyOrth P j).symm

/-- Elementwise orthogonality between `invBlock P j` and `busyOrth P`. -/
theorem inner_eq_zero_of_mem_invBlock_busyOrth (P : MarkovChain V) (j : V)
    {x y : EuclideanSpace ℂ (V × V)} (hx : x ∈ invBlock P j) (hy : y ∈ busyOrth P) :
    inner ℂ x y = 0 :=
  (invBlock_isOrtho_busyOrth P j).inner_eq hx hy

/-- The family `j ↦ invBlock P j` forms an `OrthogonalFamily`. -/
theorem invBlock_orthogonalFamily (P : MarkovChain V) :
    OrthogonalFamily ℂ (fun j : V => ↥(invBlock P j)) (fun j => (invBlock P j).subtypeₗᵢ) := by
  intro j k hjk x y
  exact (invBlock_isOrtho P hjk).inner_eq x.property y.property

/-- The combined family `Option V ↦ decompBlock P` (`busyOrth P` together with all `invBlock P j`)
forms an `OrthogonalFamily`. -/
theorem decompBlock_orthogonalFamily (P : MarkovChain V) :
    OrthogonalFamily ℂ (fun o : Option V => ↥(decompBlock P o))
      (fun o => (decompBlock P o).subtypeₗᵢ) := by
  intro o₁ o₂ hne x y
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact absurd rfl hne
    | some k => exact (busyOrth_isOrtho_invBlock P k).inner_eq x.property y.property
  | some j =>
    cases o₂ with
    | none => exact (invBlock_isOrtho_busyOrth P j).inner_eq x.property y.property
    | some k =>
      have hjk : j ≠ k := fun h => hne (congrArg some h)
      exact (invBlock_isOrtho P hjk).inner_eq x.property y.property

/-! ### Exact orthogonal complement, completeness, and unique decomposition -/

/-- The orthogonal complement of `⨆ j, invBlock P j` is exactly `busyOrth P`. -/
theorem orthogonal_iSup_invBlock (P : MarkovChain V) :
    (⨆ j : V, invBlock P j)ᗮ = busyOrth P := by
  apply le_antisymm
  · intro ψ hψ
    have horth : ∀ j : V, ψ ∈ (invBlock P j)ᗮ := fun j =>
      Submodule.orthogonal_le (le_iSup (fun i : V => invBlock P i) j) hψ
    have hker : ∀ (M : Matrix (V × V) V ℂ),
        (∀ j, Matrix.toEuclideanLin M (szegedyEigenbasis P j) ∈ invBlock P j) →
        Matrix.toEuclideanLin Mᴴ ψ = 0 := by
      intro M hM
      apply (szegedyEigenbasis P).repr.injective
      ext j
      rw [map_zero, WithLp.ofLp_zero, Pi.zero_apply, OrthonormalBasis.repr_apply_apply,
        ← toEuclideanLin_inner_adjoint_aux]
      exact (Submodule.mem_orthogonal _ _).mp (horth j) _ (hM j)
    refine ⟨hker _ fun j => ?_, hker _ fun j => ?_⟩
    · rw [invBlock_eq_span_toEuclideanLin]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [invBlock_eq_span_toEuclideanLin]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [← Submodule.isOrtho_iff_le, Submodule.isOrtho_iSup_right]
    intro j
    exact busyOrth_isOrtho_invBlock P j

/-- The orthogonal complement of `busyOrth P` is exactly `⨆ j, invBlock P j`. -/
theorem orthogonal_busyOrth (P : MarkovChain V) :
    (busyOrth P)ᗮ = ⨆ j : V, invBlock P j := by
  rw [← orthogonal_iSup_invBlock P, Submodule.orthogonal_orthogonal]

/-- Completeness of the orthogonal direct-sum decomposition:
`busyOrth P ⊔ ⨆ j, invBlock P j = ⊤`. -/
theorem busyOrth_sup_iSup_invBlock_eq_top (P : MarkovChain V) :
    busyOrth P ⊔ ⨆ j : V, invBlock P j = ⊤ := by
  rw [← orthogonal_iSup_invBlock P, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Completeness of the `Option V`-indexed family `decompBlock P`. -/
theorem iSup_decompBlock_eq_top (P : MarkovChain V) :
    ⨆ o : Option V, decompBlock P o = ⊤ := by
  have hsplit : (⨆ o : Option V, decompBlock P o) = busyOrth P ⊔ ⨆ j : V, invBlock P j := by
    apply le_antisymm
    · refine iSup_le ?_
      intro o
      cases o with
      | none => exact le_sup_left
      | some j => exact le_trans (le_iSup (fun k : V => invBlock P k) j) le_sup_right
    · refine sup_le (le_iSup (decompBlock P) none) (iSup_le fun j => ?_)
      exact le_iSup (decompBlock P) (some j)
  rw [hsplit, busyOrth_sup_iSup_invBlock_eq_top]

/-- Explicit orthogonal-projection decomposition of every `ψ : EuclideanSpace ℂ (V × V)`:
`(busyOrth P).starProjection ψ + ∑ j, (invBlock P j).starProjection ψ = ψ`. -/
theorem starProjection_decomp (P : MarkovChain V) (ψ : EuclideanSpace ℂ (V × V)) :
    (busyOrth P).starProjection ψ + ∑ j : V, (invBlock P j).starProjection ψ = ψ := by
  have hmem : ψ ∈ ⨆ o : Option V, decompBlock P o := by
    rw [iSup_decompBlock_eq_top]
    trivial
  have hsum := (decompBlock_orthogonalFamily P).sum_projection_of_mem_iSup ψ hmem
  simpa only [Fintype.sum_option, decompBlock] using hsum

/-- Existence of an orthogonal decomposition `ψ = ψ₀ + ∑ j, ψb j` with `ψ₀ ∈ busyOrth P` and
`∀ j, ψb j ∈ invBlock P j`. -/
theorem exists_orthogonal_decomp (P : MarkovChain V) (ψ : EuclideanSpace ℂ (V × V)) :
    ∃ (ψ₀ : EuclideanSpace ℂ (V × V)) (ψb : V → EuclideanSpace ℂ (V × V)),
      ψ₀ ∈ busyOrth P ∧ (∀ j, ψb j ∈ invBlock P j) ∧ ψ = ψ₀ + ∑ j, ψb j := by
  refine ⟨(busyOrth P).starProjection ψ, fun j => (invBlock P j).starProjection ψ,
    Submodule.starProjection_apply_mem (busyOrth P) ψ,
    fun j => Submodule.starProjection_apply_mem (invBlock P j) ψ,
    (starProjection_decomp P ψ).symm⟩

/-- A zero sum of orthogonal components in `busyOrth P` and `invBlock P j` vanishes term-by-term. -/
theorem orthogonal_decomp_eq_zero (P : MarkovChain V)
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (hsum : ψ₀ + ∑ j, ψb j = 0) :
    ψ₀ = 0 ∧ ∀ j, ψb j = 0 := by
  have hψ₀ : ψ₀ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have h0 := congrArg (inner ℂ ψ₀) hsum
    rw [inner_zero_right, inner_add_right, inner_sum] at h0
    have hsum0 : ∑ j : V, inner ℂ ψ₀ (ψb j) = 0 :=
      Finset.sum_eq_zero fun j _ => (busyOrth_isOrtho_invBlock P j).inner_eq h₀ (hb j)
    rw [hsum0, add_zero] at h0
    exact h0
  refine ⟨hψ₀, fun k => ?_⟩
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have hk := congrArg (inner ℂ (ψb k)) hsum
  rw [inner_zero_right, inner_add_right, inner_sum] at hk
  have h0k : inner ℂ (ψb k) ψ₀ = 0 := (invBlock_isOrtho_busyOrth P k).inner_eq (hb k) h₀
  have hsingle : ∑ j : V, inner ℂ (ψb k) (ψb j) = inner ℂ (ψb k) (ψb k) := by
    rw [Finset.sum_eq_single k]
    · intro j _ hjk
      exact (invBlock_isOrtho P hjk.symm).inner_eq (hb k) (hb j)
    · intro hkmem
      exact absurd (Finset.mem_univ k) hkmem
  rw [h0k, zero_add, hsingle] at hk
  exact hk

/-- Uniqueness of the orthogonal decomposition into `busyOrth P` and `invBlock P j`. -/
theorem orthogonal_decomp_unique (P : MarkovChain V)
    {ψ₀ φ₀ : EuclideanSpace ℂ (V × V)} {ψb φb : V → EuclideanSpace ℂ (V × V)}
    (hψ₀ : ψ₀ ∈ busyOrth P) (hφ₀ : φ₀ ∈ busyOrth P)
    (hψb : ∀ j, ψb j ∈ invBlock P j) (hφb : ∀ j, φb j ∈ invBlock P j)
    (heq : ψ₀ + ∑ j, ψb j = φ₀ + ∑ j, φb j) :
    ψ₀ = φ₀ ∧ ∀ j, ψb j = φb j := by
  have hdiff : (ψ₀ - φ₀) + ∑ j, (ψb j - φb j) = 0 := by
    rw [Finset.sum_sub_distrib]
    calc
      (ψ₀ - φ₀) + ((∑ j, ψb j) - ∑ j, φb j) = (ψ₀ + ∑ j, ψb j) - (φ₀ + ∑ j, φb j) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hzero := orthogonal_decomp_eq_zero P
    (Submodule.sub_mem _ hψ₀ hφ₀)
    (fun j => Submodule.sub_mem _ (hψb j) (hφb j))
    hdiff
  exact ⟨sub_eq_zero.mp hzero.1, fun j => sub_eq_zero.mp (hzero.2 j)⟩

/-- Any orthogonal decomposition `ψ = ψ₀ + ∑ j, ψb j` coincides with the `starProjection`
components of `ψ`. -/
theorem orthogonal_decomp_eq_starProjection (P : MarkovChain V)
    {ψ ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (hsum : ψ = ψ₀ + ∑ j, ψb j) :
    ψ₀ = (busyOrth P).starProjection ψ ∧ ∀ j, ψb j = (invBlock P j).starProjection ψ :=
  orthogonal_decomp_unique P h₀ (Submodule.starProjection_apply_mem (busyOrth P) ψ)
    hb (fun j => Submodule.starProjection_apply_mem (invBlock P j) ψ)
    (hsum.symm.trans (starProjection_decomp P ψ).symm)

/-! ### Action and invariance of `szegedyStep` and `szegedyWalk` -/

/-- Single-step action on `A (b j)`: `U (A (b j)) = B (b j)`. -/
theorem szegedyStep_apply_liftA_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyStep P)
      (Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j)) =
      Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) := by
  rw [← toEuclideanLin_mul_aux, szegedyStep_mul_isometryA]

/-- Single-step action on `B (b j)`: `U (B (b j)) = (2 μ_j) • B (b j) - A (b j)`. -/
theorem szegedyStep_apply_liftB_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyStep P)
      (Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)) =
      ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  apply WithLp.ofLp_injective
  simp only [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_sub,
    WithLp.ofLp_smul, szegedyStep_mulVec_liftB, szegedyEigenbasis_mulVec,
    Matrix.mulVec_smul, smul_smul]

/-- Two-step walk action on `A (b j)`: `W (A (b j)) = (2 μ_j) • B (b j) - A (b j)`. -/
theorem szegedyWalk_apply_liftA_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyWalk P)
      (Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j)) =
      ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux,
    szegedyStep_apply_liftA_eigenbasis, szegedyStep_apply_liftB_eigenbasis]

/-- Two-step walk action on `B (b j)`:
`W (B (b j)) = (4 μ_j^2 - 1) • B (b j) - (2 μ_j) • A (b j)`. -/
theorem szegedyWalk_apply_liftB_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyWalk P)
      (Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)) =
      ((4 : ℂ) * (szegedyEigenvalue P j : ℂ) ^ 2 - 1) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
          Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  apply WithLp.ofLp_injective
  simp only [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_sub,
    WithLp.ofLp_smul, szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec,
    szegedyStep_mulVec_liftB, szegedyEigenbasis_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, szegedyStep_mulVec_liftA]
  ext p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The swap operator preserves `busyOrth P`. -/
theorem szegedySwap_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) :
    Matrix.toEuclideanLin (szegedySwap V) φ ∈ busyOrth P := by
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker] at hφ ⊢
  refine ⟨?_, ?_⟩
  · rw [← toEuclideanLin_mul_aux, isometryA_conjTranspose_mul_swap, hφ.2]
  · rw [← toEuclideanLin_mul_aux, isometryB_conjTranspose_mul_swap, hφ.1]

/-- On `busyOrth P`, the single-step operator acts as `-szegedySwap V`. -/
theorem szegedyStep_apply_of_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) :
    Matrix.toEuclideanLin (szegedyStep P) φ = -(Matrix.toEuclideanLin (szegedySwap V) φ) := by
  apply WithLp.ofLp_injective
  rw [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_neg, toEuclideanLin_eq_toLp_mulVec_aux,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  exact szegedyStep_mulVec_of_kerA P ((mem_busyOrth_iff P φ).mp hφ).1

/-- On `busyOrth P`, the two-step walk acts as the identity. -/
theorem szegedyWalk_apply_of_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) :
    Matrix.toEuclideanLin (szegedyWalk P) φ = φ := by
  apply WithLp.ofLp_injective
  rw [toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp]
  have ⟨hA, hB⟩ := (mem_busyOrth_iff P φ).mp hφ
  exact szegedyWalk_mulVec_of_inert P hA hB

/-- `busyOrth P` is invariant under `szegedyStep P`. -/
theorem szegedyStep_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) :
    Matrix.toEuclideanLin (szegedyStep P) φ ∈ busyOrth P := by
  rw [szegedyStep_apply_of_mem_busyOrth P hφ]
  exact Submodule.neg_mem _ (szegedySwap_mem_busyOrth P hφ)

/-- `busyOrth P` is invariant under `szegedyWalk P`. -/
theorem szegedyWalk_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) :
    Matrix.toEuclideanLin (szegedyWalk P) φ ∈ busyOrth P := by
  rw [szegedyWalk_apply_of_mem_busyOrth P hφ]
  exact hφ

/-- Every invariant block `invBlock P j` is invariant under `szegedyStep P`. -/
theorem szegedyStep_mem_invBlock (P : MarkovChain V) (j : V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ invBlock P j) :
    Matrix.toEuclideanLin (szegedyStep P) φ ∈ invBlock P j := by
  rcases (mem_invBlock_iff P j φ).mp hφ with ⟨α, β, rfl⟩
  rw [map_add, map_smul, map_smul, szegedyStep_apply_liftA_eigenbasis,
    szegedyStep_apply_liftB_eigenbasis]
  have hA : Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) ∈ invBlock P j := by
    rw [invBlock_eq_span_toEuclideanLin]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hB : Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) ∈ invBlock P j := by
    rw [invBlock_eq_span_toEuclideanLin]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hB)
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hB) hA))

/-- Every invariant block `invBlock P j` is invariant under `szegedyWalk P`. -/
theorem szegedyWalk_mem_invBlock (P : MarkovChain V) (j : V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ invBlock P j) :
    Matrix.toEuclideanLin (szegedyWalk P) φ ∈ invBlock P j := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux]
  exact szegedyStep_mem_invBlock P j (szegedyStep_mem_invBlock P j hφ)

/-- Submodule-map invariance of `busyOrth P` under `szegedyStep P`. -/
theorem map_szegedyStep_busyOrth_le (P : MarkovChain V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyStep P)) (busyOrth P) ≤ busyOrth P := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact szegedyStep_mem_busyOrth P hφ

/-- Submodule-map invariance of `busyOrth P` under `szegedyWalk P`. -/
theorem map_szegedyWalk_busyOrth_le (P : MarkovChain V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyWalk P)) (busyOrth P) ≤ busyOrth P := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact szegedyWalk_mem_busyOrth P hφ

/-- Submodule-map invariance of `invBlock P j` under `szegedyStep P`. -/
theorem map_szegedyStep_invBlock_le (P : MarkovChain V) (j : V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyStep P)) (invBlock P j) ≤ invBlock P j := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact szegedyStep_mem_invBlock P j hφ

/-- Submodule-map invariance of `invBlock P j` under `szegedyWalk P`. -/
theorem map_szegedyWalk_invBlock_le (P : MarkovChain V) (j : V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyWalk P)) (invBlock P j) ≤ invBlock P j := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact szegedyWalk_mem_invBlock P j hφ

/-- Any eigenvalue of `szegedyStep P` attained by a nonzero vector in `busyOrth P` is `±1`. -/
theorem szegedyStep_eigenvalue_of_mem_busyOrth (P : MarkovChain V) {lam : ℂ}
    {φ : EuclideanSpace ℂ (V × V)} (hφ : φ ∈ busyOrth P) (hne : φ ≠ 0)
    (heig : Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ) :
    lam = 1 ∨ lam = -1 := by
  have hsq : (lam * lam) • φ = φ := by
    rw [mul_smul, ← heig, ← map_smul, ← heig, ← toEuclideanLin_mul_aux,
      ← szegedyWalk_eq_step_mul_step, szegedyWalk_apply_of_mem_busyOrth P hφ]
  have hsub : (lam * lam - 1) • φ = 0 := by
    rw [sub_smul, one_smul, hsq, sub_self]
  have hmul : lam * lam - 1 = 0 := (smul_eq_zero.mp hsub).resolve_right hne
  have hfac : (lam - 1) * (lam + 1) = 0 := by linear_combination hmul
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Any eigenvalue of `szegedyWalk P` attained by a nonzero vector in `busyOrth P` is `1`. -/
theorem szegedyWalk_eigenvalue_of_mem_busyOrth (P : MarkovChain V) {lam : ℂ}
    {φ : EuclideanSpace ℂ (V × V)} (hφ : φ ∈ busyOrth P) (hne : φ ≠ 0)
    (heig : Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ) :
    lam = 1 := by
  have h1 : lam • φ = φ := heig.symm.trans (szegedyWalk_apply_of_mem_busyOrth P hφ)
  have hsub : (lam - 1) • φ = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)

/-! ### Orthogonal-component eigenvector splitting and nonzero-block reduction -/

/-- General orthogonal-component eigenvector splitting: if a linear operator `T` preserves
`busyOrth P` and every `invBlock P j`, and `T (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)`,
then every orthogonal component is itself a `lam`-eigenvector of `T`. -/
theorem orthogonal_decomp_eigenvector_split (P : MarkovChain V)
    (T : EuclideanSpace ℂ (V × V) →ₗ[ℂ] EuclideanSpace ℂ (V × V))
    (hT₀ : ∀ x ∈ busyOrth P, T x ∈ busyOrth P)
    (hTb : ∀ j, ∀ x ∈ invBlock P j, T x ∈ invBlock P j)
    {lam : ℂ} {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : T (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    T ψ₀ = lam • ψ₀ ∧ ∀ j, T (ψb j) = lam • ψb j := by
  have hsum : (T ψ₀ - lam • ψ₀) + ∑ j, (T (ψb j) - lam • ψb j) = 0 := by
    rw [Finset.sum_sub_distrib, sub_add_sub_comm, ← map_sum, ← map_add, ← Finset.smul_sum,
      ← smul_add, sub_eq_zero.mpr heig]
  have hzero := orthogonal_decomp_eq_zero P
    (Submodule.sub_mem _ (hT₀ ψ₀ h₀) (Submodule.smul_mem _ lam h₀))
    (fun j => Submodule.sub_mem _ (hTb j (ψb j) (hb j)) (Submodule.smul_mem _ lam (hb j)))
    hsum
  exact ⟨sub_eq_zero.mp hzero.1, fun j => sub_eq_zero.mp (hzero.2 j)⟩

/-- `starProjection` form of general orthogonal-component eigenvector splitting. -/
theorem orthogonal_decomp_starProjection_eigenvector_split (P : MarkovChain V)
    (T : EuclideanSpace ℂ (V × V) →ₗ[ℂ] EuclideanSpace ℂ (V × V))
    (hT₀ : ∀ x ∈ busyOrth P, T x ∈ busyOrth P)
    (hTb : ∀ j, ∀ x ∈ invBlock P j, T x ∈ invBlock P j)
    {lam : ℂ} {ψ : EuclideanSpace ℂ (V × V)} (heig : T ψ = lam • ψ) :
    T ((busyOrth P).starProjection ψ) = lam • (busyOrth P).starProjection ψ ∧
      ∀ j, T ((invBlock P j).starProjection ψ) = lam • (invBlock P j).starProjection ψ := by
  have heig' :
      T ((busyOrth P).starProjection ψ + ∑ j : V, (invBlock P j).starProjection ψ) =
        lam • ((busyOrth P).starProjection ψ + ∑ j : V, (invBlock P j).starProjection ψ) := by
    rw [starProjection_decomp P ψ]
    exact heig
  exact orthogonal_decomp_eigenvector_split P T hT₀ hTb
    (Submodule.starProjection_apply_mem (busyOrth P) ψ)
    (fun j => Submodule.starProjection_apply_mem (invBlock P j) ψ)
    heig'

/-- Orthogonal-component eigenvector splitting for `szegedyStep P`. -/
theorem szegedyStep_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : Matrix.toEuclideanLin (szegedyStep P) (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    Matrix.toEuclideanLin (szegedyStep P) ψ₀ = lam • ψ₀ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyStep P) (ψb j) = lam • ψb j :=
  orthogonal_decomp_eigenvector_split P (Matrix.toEuclideanLin (szegedyStep P))
    (fun _ hx => szegedyStep_mem_busyOrth P hx)
    (fun j _ hx => szegedyStep_mem_invBlock P j hx)
    h₀ hb heig

/-- `starProjection` eigenvector splitting for `szegedyStep P`. -/
theorem szegedyStep_starProjection_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ : EuclideanSpace ℂ (V × V)}
    (heig : Matrix.toEuclideanLin (szegedyStep P) ψ = lam • ψ) :
    Matrix.toEuclideanLin (szegedyStep P) ((busyOrth P).starProjection ψ) =
        lam • (busyOrth P).starProjection ψ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyStep P) ((invBlock P j).starProjection ψ) =
        lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_starProjection_eigenvector_split P (Matrix.toEuclideanLin (szegedyStep P))
    (fun _ hx => szegedyStep_mem_busyOrth P hx)
    (fun j _ hx => szegedyStep_mem_invBlock P j hx)
    heig

/-- Orthogonal-component eigenvector splitting for `szegedyWalk P`. -/
theorem szegedyWalk_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : Matrix.toEuclideanLin (szegedyWalk P) (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    Matrix.toEuclideanLin (szegedyWalk P) ψ₀ = lam • ψ₀ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyWalk P) (ψb j) = lam • ψb j :=
  orthogonal_decomp_eigenvector_split P (Matrix.toEuclideanLin (szegedyWalk P))
    (fun _ hx => szegedyWalk_mem_busyOrth P hx)
    (fun j _ hx => szegedyWalk_mem_invBlock P j hx)
    h₀ hb heig

/-- `starProjection` eigenvector splitting for `szegedyWalk P`. -/
theorem szegedyWalk_starProjection_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ : EuclideanSpace ℂ (V × V)}
    (heig : Matrix.toEuclideanLin (szegedyWalk P) ψ = lam • ψ) :
    Matrix.toEuclideanLin (szegedyWalk P) ((busyOrth P).starProjection ψ) =
        lam • (busyOrth P).starProjection ψ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyWalk P) ((invBlock P j).starProjection ψ) =
        lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_starProjection_eigenvector_split P (Matrix.toEuclideanLin (szegedyWalk P))
    (fun _ hx => szegedyWalk_mem_busyOrth P hx)
    (fun j _ hx => szegedyWalk_mem_invBlock P j hx)
    heig

private theorem exists_nonzero_decomp_eigenvector (P : MarkovChain V)
    (M : Matrix (V × V) (V × V) ℂ)
    (hM₀ : ∀ x ∈ busyOrth P, Matrix.toEuclideanLin M x ∈ busyOrth P)
    (hMb : ∀ j, ∀ x ∈ invBlock P j, Matrix.toEuclideanLin M x ∈ invBlock P j)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : M.mulVec ψ = lam • ψ) :
    (∃ φ ∈ busyOrth P, φ ≠ 0 ∧ Matrix.toEuclideanLin M φ = lam • φ) ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin M φ = lam • φ := by
  let ψE : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 ψ
  have hψE : ψE ≠ 0 := fun h0 => hψ (congrArg WithLp.ofLp h0)
  have heigE : Matrix.toEuclideanLin M ψE = lam • ψE := by
    apply WithLp.ofLp_injective
    simpa only [ψE, toEuclideanLin_eq_toLp_mulVec_aux, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
      heig
  obtain ⟨ψ₀, ψb, h0_mem, hb_mem, hdecomp⟩ := exists_orthogonal_decomp P ψE
  have hsplit := orthogonal_decomp_eigenvector_split P (Matrix.toEuclideanLin M) hM₀ hMb
    h0_mem hb_mem (hdecomp ▸ heigE)
  by_cases h0 : ψ₀ = 0
  · right
    by_contra hall
    have hb0 : ∀ j : V, ψb j = 0 := fun j => by
      by_contra hne
      exact hall ⟨j, ψb j, hb_mem j, hne, hsplit.2 j⟩
    rw [h0, zero_add, Finset.sum_eq_zero (fun j _ => hb0 j)] at hdecomp
    exact hψE hdecomp
  · exact Or.inl ⟨ψ₀, h0_mem, h0, hsplit.1⟩

/-- Every nonzero `lam`-eigenvector of `szegedyStep P` either forces `lam = ±1` (via a nonzero
component in `busyOrth P`) or projects to a nonzero `lam`-eigenvector inside some single
invariant block `invBlock P j`. -/
theorem szegedyStep_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam = 1 ∨ lam = -1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ := by
  rcases exists_nonzero_decomp_eigenvector P (szegedyStep P)
      (fun _ hx => szegedyStep_mem_busyOrth P hx)
      (fun j _ hx => szegedyStep_mem_invBlock P j hx) hψ heig with
    ⟨φ, hφ, hne, hφeig⟩ | hblk
  · rcases szegedyStep_eigenvalue_of_mem_busyOrth P hφ hne hφeig with h1 | hm1
    · exact Or.inl h1
    · exact Or.inr (Or.inl hm1)
  · exact Or.inr (Or.inr hblk)

/-- Every nonzero `lam`-eigenvector of `szegedyWalk P` either forces `lam = 1` (via a nonzero
component in `busyOrth P`) or projects to a nonzero `lam`-eigenvector inside some single
invariant block `invBlock P j`. -/
theorem szegedyWalk_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ := by
  rcases exists_nonzero_decomp_eigenvector P (szegedyWalk P)
      (fun _ hx => szegedyWalk_mem_busyOrth P hx)
      (fun j _ hx => szegedyWalk_mem_invBlock P j hx) hψ heig with
    ⟨φ, hφ, hne, hφeig⟩ | hblk
  · exact Or.inl (szegedyWalk_eigenvalue_of_mem_busyOrth P hφ hne hφeig)
  · exact Or.inr hblk

end OrthogonalDecomp

/-! ## Section 4: Converse Spectral Exhaustion -/

section ConverseExhaustion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Private Algebraic & Norm Helpers -/

private theorem isoB_herm_mul_step (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyStep P = (szegedyIsometryA P)ᴴ := by
  rw [szegedyStep, ← Matrix.mul_assoc, isometryB_conjTranspose_mul_swap]
  have h : ((szegedyIsometryA P)ᴴ * szegedyRefA P)ᴴ = szegedyIsometryA P := by
    rw [Matrix.conjTranspose_mul, (szegedyRefA_isHermitian P).eq,
      Matrix.conjTranspose_conjTranspose, szegedyRefA_mul_isometryA]
  have h' := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_conjTranspose] using h'

private theorem isoA_herm_mul_step (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyStep P =
      (2 : ℂ) • (discriminantC P * (szegedyIsometryA P)ᴴ) - (szegedyIsometryB P)ᴴ := by
  rw [szegedyStep, ← Matrix.mul_assoc, isometryA_conjTranspose_mul_swap]
  have h : ((szegedyIsometryB P)ᴴ * szegedyRefA P)ᴴ =
      (2 : ℂ) • (szegedyIsometryA P * discriminantC P) - szegedyIsometryB P := by
    rw [Matrix.conjTranspose_mul, (szegedyRefA_isHermitian P).eq,
      Matrix.conjTranspose_conjTranspose, szegedyRefA_mul_isometryB]
  have h' := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (discriminantC_isHermitian P).eq,
    star_ofNat] using h'

private theorem norm_eq_one_of_unitary_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {ψ : ι → ℂ} {lam : ℂ}
    (hψ : ψ ≠ 0) (heig : U *ᵥ ψ = lam • ψ) :
    ‖lam‖ = 1 := by
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hnorm : ‖WithLp.toLp 2 (U *ᵥ ψ)‖ = ‖WithLp.toLp 2 ψ‖ := by
    refine norm_toLp_eq_of_star_dotProduct ?_
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU',
      Matrix.one_mulVec]
  rw [heig, WithLp.toLp_smul, norm_smul] at hnorm
  have hne : ‖WithLp.toLp 2 ψ‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 => hψ (congrArg WithLp.ofLp h0)
  exact mul_right_cancel₀ hne (hnorm.trans (one_mul _).symm)

private theorem unit_eq_exp_I_arccos {lam : ℂ} (hnorm : ‖lam‖ = 1) :
    |lam.re| ≤ 1 ∧
      (lam = Complex.exp (Complex.I * Real.arccos lam.re) ∨
        lam = Complex.exp (-(Complex.I * Real.arccos lam.re))) := by
  have hsq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq lam
    rw [Complex.normSq_apply, hnorm, one_pow, ← sq, ← sq] at hns
    exact hns
  have hre : |lam.re| ≤ 1 := hnorm ▸ Complex.abs_re_le_norm lam
  obtain ⟨h1, h2⟩ := abs_le.mp hre
  have hcos : Real.cos (Real.arccos lam.re) = lam.re := Real.cos_arccos h1 h2
  have hsin : Real.sin (Real.arccos lam.re) = Real.sqrt (1 - lam.re ^ 2) :=
    Real.sin_arccos lam.re
  have him2 : lam.im ^ 2 = (Real.sin (Real.arccos lam.re)) ^ 2 := by
    have hnn : 0 ≤ 1 - lam.re ^ 2 := by
      rw [sub_nonneg, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hre
    rw [hsin, Real.sq_sqrt hnn]
    linarith only [hsq]
  refine ⟨hre, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him2 with him_pos | him_neg
  · left
    rw [mul_comm Complex.I]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, hcos]
    · rw [Complex.exp_ofReal_mul_I_im, him_pos]
  · right
    have heq : -(Complex.I * (Real.arccos lam.re : ℂ)) =
        ((-Real.arccos lam.re : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, him_neg]

/-! ### Eigenvalue Norm Bounds -/

/-- Every eigenvalue of `szegedyStep P` lies on the unit circle. -/
theorem szegedyStep_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyStep_mem_unitaryGroup P) hψ h

/-- Every eigenvalue of `szegedyWalk P` lies on the unit circle. -/
theorem szegedyWalk_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) :
    ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyWalk_mem_unitaryGroup P) hψ h

/-! ### Flagship Converse Spectral Exhaustion Theorems -/

/-- Converse spectral exhaustion for the single-step Szegedy walk `szegedyStep P`:
every eigenvalue `lam` is either `1`, `-1`, or `exp (± I * arccos μ)` for some real eigenvalue `μ`
of `discriminant P` with `|μ| < 1`. -/
theorem szegedyStep_spectrum_exhaustive (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam = 1 ∨ lam = -1 ∨
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(Complex.I * Real.arccos μ))) := by
  by_cases h1 : lam = 1
  · exact Or.inl h1
  by_cases hm1 : lam = -1
  · exact Or.inr (Or.inl hm1)
  refine Or.inr (Or.inr ?_)
  have hnorm : ‖lam‖ = 1 := szegedyStep_eigenvalue_norm_eq_one P hψ h
  set a : V → ℂ := (szegedyIsometryA P)ᴴ *ᵥ ψ
  set b : V → ℂ := (szegedyIsometryB P)ᴴ *ᵥ ψ
  have hab : lam • b = a := by
    calc lam • b = (szegedyIsometryB P)ᴴ *ᵥ (lam • ψ) := (Matrix.mulVec_smul _ _ _).symm
      _ = (szegedyIsometryB P)ᴴ *ᵥ (szegedyStep P *ᵥ ψ) := by rw [h]
      _ = ((szegedyIsometryB P)ᴴ * szegedyStep P) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
      _ = a := by rw [isoB_herm_mul_step]
  have hDa : lam • a = (2 : ℂ) • (discriminantC P *ᵥ a) - b := by
    calc lam • a = (szegedyIsometryA P)ᴴ *ᵥ (lam • ψ) := (Matrix.mulVec_smul _ _ _).symm
      _ = (szegedyIsometryA P)ᴴ *ᵥ (szegedyStep P *ᵥ ψ) := by rw [h]
      _ = ((szegedyIsometryA P)ᴴ * szegedyStep P) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
      _ = ((2 : ℂ) • (discriminantC P * (szegedyIsometryA P)ᴴ) -
            (szegedyIsometryB P)ᴴ) *ᵥ ψ := by rw [isoA_herm_mul_step]
      _ = (2 : ℂ) • (discriminantC P *ᵥ a) - b := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have ha_ne : a ≠ 0 := by
    intro ha
    have hlam0 : lam ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hb : b = 0 := by
      rw [ha] at hab
      exact (smul_eq_zero.mp hab).resolve_left hlam0
    have hWψ : szegedyWalk P *ᵥ ψ = ψ := szegedyWalk_mulVec_of_inert P ha hb
    have hsq : (lam * lam) • ψ = ψ := by
      rw [← smul_smul, ← h, ← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec,
        ← szegedyWalk_eq_step_mul_step, hWψ]
    obtain ⟨p, hp⟩ : ∃ p, ψ p ≠ 0 := Function.ne_iff.mp hψ
    have hlam2 : lam ^ 2 = 1 := by
      have hp' := congrFun hsq p
      simp only [Pi.smul_apply, smul_eq_mul] at hp'
      have hmul : (lam * lam - 1) * ψ p = 0 := by linear_combination hp'
      have h0 : lam * lam - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hp
      linear_combination h0
    rcases sq_eq_one_iff.mp hlam2 with rfl | rfl
    · exact h1 rfl
    · exact hm1 rfl
  have hlam_inv : lam * star lam = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  have hre_id : lam + star lam = ((2 * lam.re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  have hb_eq : b = star lam • a := by
    calc b = (1 : ℂ) • b := (one_smul _ _).symm
      _ = (star lam * lam) • b := by rw [mul_comm, hlam_inv]
      _ = star lam • (lam • b) := mul_smul _ _ _
      _ = star lam • a := by rw [hab]
  have hDeig : discriminantC P *ᵥ a = (lam.re : ℂ) • a := by
    ext x
    have hx := congrFun hDa x
    have hbx := congrFun hb_eq x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hx hbx ⊢
    have hsum : (2 : ℂ) * (discriminantC P *ᵥ a) x = (lam + star lam) * a x := by
      linear_combination -hx + hbx
    rw [hre_id] at hsum
    have h2 : (2 : ℂ) * (discriminantC P *ᵥ a) x = (2 : ℂ) * ((lam.re : ℂ) * a x) := by
      rw [hsum]
      push_cast
      ring
    exact mul_left_cancel₀ (by norm_num) h2
  obtain ⟨v, hv, hveig⟩ := exists_real_eigenvector_of_discriminantC ha_ne hDeig
  obtain ⟨hre_le, hexp⟩ := unit_eq_exp_I_arccos hnorm
  have hre_lt : |lam.re| < 1 := lt_of_le_of_ne hre_le fun habs => by
    rcases eq_or_eq_neg_of_abs_eq habs with hre1 | hrem1
    · rcases hexp with he | he
      · rw [hre1, Real.arccos_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at he
        exact h1 he
      · rw [hre1, Real.arccos_one, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at he
        exact h1 he
    · rcases hexp with he | he
      · rw [hrem1, Real.arccos_neg_one, mul_comm Complex.I, Complex.exp_pi_mul_I] at he
        exact hm1 he
      · rw [hrem1, Real.arccos_neg_one, mul_comm Complex.I, Complex.exp_neg,
          Complex.exp_pi_mul_I, inv_neg, inv_one] at he
        exact hm1 he
  exact ⟨lam.re, v, hv, hveig, hre_lt, hexp⟩

/-- Converse spectral exhaustion for the full Szegedy walk `szegedyWalk P`:
every eigenvalue `lam` is either `1`, or `exp (± 2 * I * arccos μ)` for some real eigenvalue `μ`
of `discriminant P` with `|μ| < 1`. -/
theorem szegedyWalk_spectrum_exhaustive (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (2 * Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(2 * Complex.I * Real.arccos μ))) := by
  by_cases h1 : lam = 1
  · exact Or.inl h1
  refine Or.inr ?_
  have hnorm : ‖lam‖ = 1 := szegedyWalk_eigenvalue_norm_eq_one P hψ h
  let ζ : ℂ := Complex.exp (((lam.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hζsq : ζ * ζ = lam := by
    dsimp only [ζ]
    rw [← Complex.exp_add]
    have harg : (((lam.arg / 2 : ℝ) : ℂ) * Complex.I) + (((lam.arg / 2 : ℝ) : ℂ) * Complex.I) =
        (lam.arg : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I lam
    rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  have liftFromStep : ∀ {z : ℂ} {φ : V × V → ℂ}, z * z = lam → φ ≠ 0 →
      (szegedyStep P).mulVec φ = z • φ →
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (2 * Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(2 * Complex.I * Real.arccos μ))) := by
    intro z φ hzsq hφ hstep
    have hne1 : z ≠ 1 := fun hz => h1 (by rw [← hzsq, hz, mul_one])
    have hnem1 : z ≠ -1 := fun hz => h1 (by rw [← hzsq, hz]; norm_num)
    rcases szegedyStep_spectrum_exhaustive P hφ hstep with
      hz1 | hzm1 | ⟨μ, v, hv, hveig, hμlt, hzpos | hzneg⟩
    · exact absurd hz1 hne1
    · exact absurd hzm1 hnem1
    · refine ⟨μ, v, hv, hveig, hμlt, Or.inl ?_⟩
      rw [← hzsq, hzpos, ← Complex.exp_add]
      congr 1
      ring
    · refine ⟨μ, v, hv, hveig, hμlt, Or.inr ?_⟩
      rw [← hzsq, hzneg, ← Complex.exp_add]
      congr 1
      ring
  let φ : V × V → ℂ := szegedyStep P *ᵥ ψ + ζ • ψ
  by_cases hφ : φ = 0
  · have hstep : szegedyStep P *ᵥ ψ = (-ζ) • ψ := by
      ext p
      have hp := congrFun hφ p
      simp only [φ, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hp ⊢
      linear_combination hp
    exact liftFromStep (by rw [neg_mul_neg, hζsq]) hψ hstep
  · have hstep : szegedyStep P *ᵥ φ = ζ • φ := by
      dsimp only [φ]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← szegedyWalk_eq_step_mul_step, h,
        Matrix.mulVec_smul, ← hζsq, smul_add, smul_smul, add_comm]
    exact liftFromStep hζsq hφ hstep

/-! ### Explicit Eigenvector Reconstruction Identity -/

/-- Exact reconstruction identity for any eigenpair `(lam, ψ)` of `szegedyStep P`:
`(1 - lam ^ 2) • ψ = (2 : ℂ) • (A *ᵥ a - lam • (B *ᵥ a))` where `a = Aᴴ *ᵥ ψ`.
In particular, when `lam ≠ ±1`, every `lam`-eigenvector lies in `span {A *ᵥ a, B *ᵥ a}`. -/
theorem szegedyStep_eigenvec_formula (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    (1 - lam ^ 2) • ψ =
      (2 : ℂ) • (szegedyIsometryA P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ) -
        lam • (szegedyIsometryB P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ))) := by
  set a : V → ℂ := (szegedyIsometryA P)ᴴ *ᵥ ψ
  have heq1 : ψ + lam • (szegedySwap V *ᵥ ψ) = (2 : ℂ) • (szegedyIsometryA P *ᵥ a) := by
    have hS : szegedySwap V *ᵥ (szegedyStep P *ᵥ ψ) = szegedyRefA P *ᵥ ψ := by
      unfold szegedyStep
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, szegedySwap_mul_self, Matrix.one_mul]
    rw [h, Matrix.mulVec_smul] at hS
    unfold szegedyRefA szegedyProjA at hS
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hS
    ext p
    have hp := congrFun hS p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    linear_combination hp
  have heq2 : szegedySwap V *ᵥ ψ + lam • ψ = (2 : ℂ) • (szegedyIsometryB P *ᵥ a) := by
    have hS := congrArg (fun w => szegedySwap V *ᵥ w) heq1
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, szegedySwap_mul_self,
      Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hS
    exact hS
  ext p
  have hp1 := congrFun heq1 p
  have hp2 := congrFun heq2 p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp1 hp2 ⊢
  linear_combination hp1 - lam * hp2

end ConverseExhaustion

/-! ## Section 5: Exact `λ = ±1` Eigenspaces and 2D Jordan Plane Rotation -/

section EigenspaceAndJordanPlane

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjoint identity moving `Mᴴ` from the left argument to `M` on the right argument. -/
private theorem star_conjTranspose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : m → ℂ) (y : n → ℂ) :
    star (Mᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := by
  rw [star_mulVec_dotProduct, Matrix.conjTranspose_conjTranspose]

/-- A vector `ψ` is fixed by `szegedyWalk P` if and only if `Π_A ψ = Π_B ψ`. -/
theorem szegedyWalk_mulVec_eq_self_iff_projA_eq_projB (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyWalk P *ᵥ ψ = ψ ↔ szegedyProjA P *ᵥ ψ = szegedyProjB P *ᵥ ψ := by
  constructor
  · intro hψ
    have hR : szegedyRefA P *ᵥ ψ = szegedyRefB P *ᵥ ψ := by
      have h1 := congrArg (szegedyRefB P).mulVec hψ
      rw [szegedyWalk, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, szegedyRefB_mul_self,
        Matrix.one_mul] at h1
      exact h1
    ext p
    have hp := congrFun hR p
    simp only [szegedyRefA, szegedyRefB, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ htwo (sub_left_inj.1 hp)
  · intro hProj
    have hR : szegedyRefA P *ᵥ ψ = szegedyRefB P *ᵥ ψ := by
      simp only [szegedyRefA, szegedyRefB, Matrix.sub_mulVec, Matrix.smul_mulVec, hProj]
    rw [szegedyWalk, ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_mulVec,
      szegedyRefB_mul_self, Matrix.one_mulVec]

/-- Complete orthogonal decomposition of the `λ = 1` eigenspace of `szegedyWalk P`:
every fixed vector decomposes into `ψ_perp ∈ ker Aᴴ ∩ ker Bᴴ` plus `A *ᵥ v_pos`
(`D v_pos = v_pos`) plus `A *ᵥ v_neg` (`D v_neg = -v_neg`), pairwise orthogonal. -/
theorem szegedyWalk_eigenspace_one_decomp (P : MarkovChain V) {ψ : V × V → ℂ}
    (hψ : szegedyWalk P *ᵥ ψ = ψ) :
    ∃ (ψ_perp : V × V → ℂ) (v_pos v_neg : V → ℂ),
      ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg ∧
      (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧
      (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
      discriminantC P *ᵥ v_pos = v_pos ∧
      discriminantC P *ᵥ v_neg = -v_neg ∧
      star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 ∧
      star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 ∧
      star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  have hProj : szegedyProjA P *ᵥ ψ = szegedyProjB P *ᵥ ψ :=
    (szegedyWalk_mulVec_eq_self_iff_projA_eq_projB P ψ).1 hψ
  let u : V → ℂ := (szegedyIsometryA P)ᴴ *ᵥ ψ
  let w : V → ℂ := (szegedyIsometryB P)ᴴ *ᵥ ψ
  have hAuBw : szegedyIsometryA P *ᵥ u = szegedyIsometryB P *ᵥ w := by
    simpa only [u, w, szegedyProjA, szegedyProjB, Matrix.mulVec_mulVec] using hProj
  have huDw : u = discriminantC P *ᵥ w := by
    have h1 := congrArg (szegedyIsometryA P)ᴴ.mulVec hAuBw
    simpa only [Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA, Matrix.one_mulVec,
      isometryA_conjTranspose_mul_isometryB] using h1
  have hwDu : w = discriminantC P *ᵥ u := by
    have h1 := congrArg (szegedyIsometryB P)ᴴ.mulVec hAuBw
    simpa only [Matrix.mulVec_mulVec, isometryB_conjTranspose_mul_isometryB, Matrix.one_mulVec,
      isometryB_conjTranspose_mul_isometryA] using h1.symm
  have hD2u : discriminantC P *ᵥ (discriminantC P *ᵥ u) = u := by
    rw [← hwDu, ← huDw]
  let ψ_perp : V × V → ℂ := ψ - szegedyIsometryA P *ᵥ u
  let v_pos : V → ℂ := (2 : ℂ)⁻¹ • (u + discriminantC P *ᵥ u)
  let v_neg : V → ℂ := (2 : ℂ)⁻¹ • (u - discriminantC P *ᵥ u)
  have hsum_v : v_pos + v_neg = u := by
    ext x
    simp only [v_pos, v_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA,
      Matrix.one_mulVec, sub_self]
  have hkerB : (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, isometryB_conjTranspose_mul_isometryA,
      ← hwDu, sub_self]
  have hvpos : discriminantC P *ᵥ v_pos = v_pos := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, hD2u, add_comm]
  have hvneg : discriminantC P *ᵥ v_neg = -v_neg := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hD2u]
    ext x
    simp only [v_neg, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have horth1 : star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 := by
    rw [← star_conjTranspose_mulVec_dotProduct, hkerA, star_zero, zero_dotProduct]
  have horth2 : star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
    rw [← star_conjTranspose_mulVec_dotProduct, hkerA, star_zero, zero_dotProduct]
  have horth3 : star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
    rw [dotProduct_star_isometryA_mulVec]
    have hneg : star v_pos ⬝ᵥ v_neg = -(star v_pos ⬝ᵥ v_neg) := by
      calc
        star v_pos ⬝ᵥ v_neg = star (discriminantC P *ᵥ v_pos) ⬝ᵥ v_neg := by rw [hvpos]
        _ = star v_pos ⬝ᵥ ((discriminantC P)ᴴ *ᵥ v_neg) :=
          star_mulVec_dotProduct (discriminantC P) v_pos v_neg
        _ = star v_pos ⬝ᵥ (discriminantC P *ᵥ v_neg) := by
          rw [(discriminantC_isHermitian P).eq]
        _ = star v_pos ⬝ᵥ (-v_neg) := by rw [hvneg]
        _ = -(star v_pos ⬝ᵥ v_neg) := dotProduct_neg _ _
    have h2 : (2 : ℂ) * (star v_pos ⬝ᵥ v_neg) = 0 := by linear_combination hneg
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨ψ_perp, v_pos, v_neg, ?_, hkerA, hkerB, hvpos, hvneg, horth1, horth2, horth3⟩
  rw [add_assoc, ← Matrix.mulVec_add, hsum_v, sub_add_cancel]

/-- Exact characterization of the `λ = 1` eigenspace of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyWalk P *ᵥ ψ = ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_pos v_neg : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧
        (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        discriminantC P *ᵥ v_pos = v_pos ∧
        discriminantC P *ᵥ v_neg = -v_neg ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 ∧
        star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  constructor
  · exact szegedyWalk_eigenspace_one_decomp P
  · rintro ⟨ψ_perp, v_pos, v_neg, rfl, hkerA, hkerB, hvpos, hvneg, -, -, -⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_add, szegedyWalk_mulVec_of_inert P hkerA hkerB,
      szegedyWalk_mulVec_liftA_of_eigen_one P hvpos,
      szegedyWalk_mulVec_liftA_of_eigen_neg_one P hvneg]

/-- Uniqueness of the `λ = 1` eigenspace decomposition of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_pos v_pos' v_neg v_neg' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg =
      ψ_perp' + szegedyIsometryA P *ᵥ v_pos' + szegedyIsometryA P *ᵥ v_neg')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0)
    (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0)
    (hpos : discriminantC P *ᵥ v_pos = v_pos)
    (hpos' : discriminantC P *ᵥ v_pos' = v_pos')
    (hneg : discriminantC P *ᵥ v_neg = -v_neg)
    (hneg' : discriminantC P *ᵥ v_neg' = -v_neg') :
    ψ_perp = ψ_perp' ∧ v_pos = v_pos' ∧ v_neg = v_neg' := by
  have hsum : v_pos + v_neg = v_pos' + v_neg' := by
    have h1 := congrArg (szegedyIsometryA P)ᴴ.mulVec heq
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA,
      Matrix.one_mulVec, hkerA, hkerA', zero_add] using h1
  have hdiff : v_pos - v_neg = v_pos' - v_neg' := by
    have h1 := congrArg (discriminantC P).mulVec hsum
    simpa only [Matrix.mulVec_add, hpos, hpos', hneg, hneg', ← sub_eq_add_neg] using h1
  have hvpos : v_pos = v_pos' := by
    ext x
    have h1 := congrFun hsum x
    have h2 := congrFun hdiff x
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    have htwo : (2 : ℂ) * v_pos x = (2 : ℂ) * v_pos' x := by linear_combination h1 + h2
    exact mul_left_cancel₀ two_ne_zero htwo
  have hvneg : v_neg = v_neg' := by
    subst hvpos
    exact add_left_cancel hsum
  have hperp : ψ_perp = ψ_perp' := by
    subst hvpos
    subst hvneg
    exact add_right_cancel (add_right_cancel heq)
  exact ⟨hperp, hvpos, hvneg⟩

private theorem szegedyStep_eigenspace_sign_iff (P : MarkovChain V) (ψ : V × V → ℂ) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    szegedyStep P *ᵥ ψ = ε • ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧
        (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = (-ε) • ψ_perp ∧
        discriminantC P *ᵥ v = ε • v ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v) = 0 := by
  constructor
  · intro hψ
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hW : szegedyWalk P *ᵥ ψ = ψ := by
      rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul, hψ,
        smul_smul, hε2, one_smul]
    rcases szegedyWalk_eigenspace_one_decomp P hW with
      ⟨ψ_perp, v_pos, v_neg, hdecomp, hkerA, hkerB, hpos, hneg, horth1, horth2, -⟩
    have hS : -(szegedySwap V *ᵥ ψ_perp) + szegedyIsometryA P *ᵥ v_pos -
        szegedyIsometryA P *ᵥ v_neg =
        ε • (ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg) := by
      have h1 := hψ
      nth_rw 1 [hdecomp] at h1
      rwa [Matrix.mulVec_add, Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA,
        szegedyStep_mulVec_liftA_of_eigen_one P hpos,
        szegedyStep_mulVec_liftA_of_eigen_neg_one P hneg, ← sub_eq_add_neg, hdecomp] at h1
    have hswapA : (szegedyIsometryA P)ᴴ *ᵥ (szegedySwap V *ᵥ ψ_perp) = 0 := by
      rw [Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_swap, hkerB]
    have hAproj : v_pos - v_neg = ε • (v_pos + v_neg) := by
      simpa only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA, Matrix.one_mulVec,
        hkerA, hswapA, neg_zero, zero_add] using congrArg (szegedyIsometryA P)ᴴ.mulVec hS
    rcases hε with rfl | rfl
    · have hvneg0 : v_neg = 0 := funext fun x => by
        have hx := congrFun hAproj x
        simp only [Pi.sub_apply, Pi.add_apply, one_smul] at hx
        exact (mul_eq_zero.1 (by linear_combination -hx : (2 : ℂ) * v_neg x = 0)).resolve_left
          two_ne_zero
      rw [hvneg0, Matrix.mulVec_zero, sub_zero, add_zero, one_smul] at hS
      exact ⟨ψ_perp, v_pos, by rw [hdecomp, hvneg0, Matrix.mulVec_zero, add_zero],
        hkerA, hkerB, by rw [neg_one_smul]; exact neg_eq_iff_eq_neg.1 (add_right_cancel hS),
        by rwa [one_smul], horth1⟩
    · have hvpos0 : v_pos = 0 := funext fun x => by
        have hx := congrFun hAproj x
        simp only [Pi.sub_apply, Pi.add_apply, neg_one_smul, Pi.neg_apply] at hx
        exact (mul_eq_zero.1 (by linear_combination hx : (2 : ℂ) * v_pos x = 0)).resolve_left
          two_ne_zero
      rw [hvpos0, Matrix.mulVec_zero, add_zero, add_zero, neg_one_smul, neg_add] at hS
      exact ⟨ψ_perp, v_neg, by rw [hdecomp, hvpos0, Matrix.mulVec_zero, add_zero],
        hkerA, hkerB, by
          rw [neg_neg, one_smul]
          exact neg_inj.1 (add_right_cancel (by simpa only [sub_eq_add_neg] using hS)),
        by rwa [neg_one_smul], horth2⟩
  · rintro ⟨ψ_perp, v, rfl, hkerA, -, hswap, hv, -⟩
    rcases hε with rfl | rfl
    · rw [one_smul] at hv ⊢
      rw [neg_one_smul] at hswap
      rw [Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA, hswap, neg_neg,
        szegedyStep_mulVec_liftA_of_eigen_one P hv]
    · rw [neg_one_smul] at hv ⊢
      rw [neg_neg, one_smul] at hswap
      rw [Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA, hswap,
        szegedyStep_mulVec_liftA_of_eigen_neg_one P hv, neg_add]

/-- Exact characterization of the `λ = +1` eigenspace of `szegedyStep P`:
`ψ = ψ_perp + A *ᵥ v_pos` with `ψ_perp ∈ ker Aᴴ ∩ ker Bᴴ`, `S *ᵥ ψ_perp = -ψ_perp`,
and `D *ᵥ v_pos = v_pos`. -/
theorem szegedyStep_eigenspace_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_pos : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧
        (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = -ψ_perp ∧
        discriminantC P *ᵥ v_pos = v_pos ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 := by
  simpa only [one_smul, neg_one_smul] using szegedyStep_eigenspace_sign_iff P ψ (Or.inl rfl)

/-- Exact characterization of the `λ = -1` eigenspace of `szegedyStep P`:
`ψ = ψ_perp + A *ᵥ v_neg` with `ψ_perp ∈ ker Aᴴ ∩ ker Bᴴ`, `S *ᵥ ψ_perp = ψ_perp`,
and `D *ᵥ v_neg = -v_neg`. -/
theorem szegedyStep_eigenspace_neg_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = -ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_neg : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_neg ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧
        (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = ψ_perp ∧
        discriminantC P *ᵥ v_neg = -v_neg ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  simpa only [neg_one_smul, neg_neg, one_smul] using
    szegedyStep_eigenspace_sign_iff P ψ (Or.inr rfl)

/-- Uniqueness of the `λ = +1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_pos v_pos' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_pos = ψ_perp' + szegedyIsometryA P *ᵥ v_pos')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0)
    (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_pos = v_pos' := by
  have hv : v_pos = v_pos' := by
    have h1 := congrArg (szegedyIsometryA P)ᴴ.mulVec heq
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA,
      Matrix.one_mulVec, hkerA, hkerA', zero_add] using h1
  subst hv
  exact ⟨add_right_cancel heq, rfl⟩

/-- Uniqueness of the `λ = -1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_neg_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_neg v_neg' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_neg = ψ_perp' + szegedyIsometryA P *ᵥ v_neg')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0)
    (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_neg = v_neg' :=
  szegedyStep_eigenspace_one_decomp_unique P heq hkerA hkerA'

/-! ### 2D Jordan Plane and `PlaneRotation` Iteration -/

/-- Orthogonal partner of `szegedyIsometryA P *ᵥ v` inside the 2D Jordan plane
`span {A *ᵥ v, B *ᵥ v}` for an eigenangle `θ` with `discriminantC P *ᵥ v = (cos θ) • v`. -/
@[expose] noncomputable def jordanOrtho (P : MarkovChain V) (v : V → ℂ) (θ : ℝ) : V × V → ℂ :=
  ((Real.sin θ)⁻¹ : ℂ) •
    (szegedyIsometryB P *ᵥ v - (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v))

/-- Expansion of `szegedyIsometryB P *ᵥ v` in the `(A *ᵥ v, jordanOrtho P v θ)` basis. -/
theorem szegedyIsometryB_mulVec_eq_jordan (P : MarkovChain V) (v : V → ℂ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    szegedyIsometryB P *ᵥ v =
      (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin θ : ℂ) • jordanOrtho P v θ := by
  rw [jordanOrtho, smul_smul]
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin
  rw [mul_inv_cancel₀ hsinC, one_smul, add_sub_cancel]

private theorem sin_sq_add_cos_sq_C (θ : ℝ) :
    (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
  simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
    congrArg Complex.ofReal (Real.sin_sq_add_cos_sq θ)

/-- `szegedyIsometryA P *ᵥ v` and `jordanOrtho P v θ` are orthogonal. -/
theorem star_isometryA_dotProduct_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    star (szegedyIsometryA P *ᵥ v) ⬝ᵥ jordanOrtho P v θ = 0 := by
  rw [jordanOrtho, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_star_isometryA_isometryB, dotProduct_star_isometryA_mulVec,
    hv, dotProduct_smul, sub_self, smul_zero]

/-- `jordanOrtho P v θ` has the same squared norm as `v` (and `szegedyIsometryA P *ᵥ v`). -/
theorem star_jordanOrtho_dotProduct_self (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    star (jordanOrtho P v θ) ⬝ᵥ jordanOrtho P v θ = star v ⬝ᵥ v := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin
  have hpyth := sin_sq_add_cos_sq_C θ
  rw [jordanOrtho, star_smul, smul_dotProduct, dotProduct_smul,
    star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    star_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    dotProduct_star_isometryB_mulVec, dotProduct_star_isometryB_isometryA,
    dotProduct_star_isometryA_isometryB, dotProduct_star_isometryA_mulVec,
    hv, dotProduct_smul]
  simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hinv : (Real.sin θ : ℂ)⁻¹ * (Real.sin θ : ℂ) = 1 := inv_mul_cancel₀ hsinC
  linear_combination
    (Real.sin θ : ℂ)⁻¹ ^ 2 * (star v ⬝ᵥ v) * (-hpyth) +
      ((Real.sin θ : ℂ)⁻¹ * (Real.sin θ : ℂ) + 1) * (star v ⬝ᵥ v) * hinv

/-- For a unit eigenvector `v` of `discriminantC P` with eigenvalue `cos θ` (`sin θ ≠ 0`),
the pair `(A *ᵥ v, jordanOrtho P v θ)` is orthonormal in `EuclideanSpace ℂ (V × V)`. -/
theorem orthonormal_jordanPlane_of_unit (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v)
    (hunit : star v ⬝ᵥ v = 1) :
    Orthonormal ℂ (fun i : Fin 2 =>
      if i = 0 then WithLp.toLp 2 (szegedyIsometryA P *ᵥ v)
      else WithLp.toLp 2 (jordanOrtho P v θ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm]
  · rw [inner_toLp_eq_star_dotProduct, dotProduct_star_isometryA_mulVec, hunit]
  · rw [inner_toLp_eq_star_dotProduct, star_isometryA_dotProduct_jordanOrtho P hv]
  · rw [← inner_conj_symm, inner_toLp_eq_star_dotProduct,
      star_isometryA_dotProduct_jordanOrtho P hv, map_zero]
  · rw [inner_toLp_eq_star_dotProduct, star_jordanOrtho_dotProduct_self P hsin hv, hunit]

/-- `szegedyRefA P` negates `jordanOrtho P v θ`. -/
private theorem szegedyRefA_mulVec_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    szegedyRefA P *ᵥ jordanOrtho P v θ = -jordanOrtho P v θ := by
  apply szegedyRefA_mulVec_of_kerA
  rw [jordanOrtho, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    isometryA_conjTranspose_mul_isometryB, isometryA_conjTranspose_mul_isometryA,
    Matrix.one_mulVec, hv, sub_self, smul_zero]

/-- `szegedyRefB P` negates `(cos θ) • jordanOrtho P v θ - (sin θ) • (A *ᵥ v)`. -/
private theorem szegedyRefB_mulVec_jordanCompl (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    szegedyRefB P *ᵥ
        ((Real.cos θ : ℂ) • jordanOrtho P v θ - (Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v)) =
      -((Real.cos θ : ℂ) • jordanOrtho P v θ - (Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v)) := by
  apply szegedyRefB_mulVec_of_kerB
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin
  have hpyth := sin_sq_add_cos_sq_C θ
  have hinv : (Real.sin θ : ℂ)⁻¹ * (Real.sin θ : ℂ) = 1 := inv_mul_cancel₀ hsinC
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    jordanOrtho, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    isometryB_conjTranspose_mul_isometryB, isometryB_conjTranspose_mul_isometryA,
    Matrix.one_mulVec, hv]
  ext x
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  linear_combination
    -(Real.sin θ : ℂ)⁻¹ * (Real.cos θ : ℂ) * v x * hpyth +
      (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * v x * hinv

/-- Helper relating `T`-fold iteration of `-(W *ᵥ ·)` to `(-1)^T • (W ^ T *ᵥ ·)`. -/
private theorem iterate_neg_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (T : ℕ) (x : n → ℂ) :
    (fun y => -(M *ᵥ y))^[T] x = ((-1 : ℂ) ^ T) • (M ^ T *ᵥ x) := by
  induction T with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_smul, Matrix.one_mulVec]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, pow_succ', pow_succ', neg_one_mul, neg_smul]

/-- Exact `T`-step 2D plane rotation of `szegedyWalk P ^ T` on `span {A *ᵥ v, B *ᵥ v}`,
proved via `Cslib.LinearAlgebra.iterate_reflection_comp_reflection`. -/
theorem szegedyWalk_pow_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v)
    (T : ℕ) (α : ℝ) :
    (szegedyWalk P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) +
          (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  let Ra : (V × V → ℂ) →ₗ[ℂ] (V × V → ℂ) := (szegedyRefA P).mulVecLin
  let Rb : (V × V → ℂ) →ₗ[ℂ] (V × V → ℂ) := -(szegedyRefB P).mulVecLin
  have hRa_a : Ra (jordanOrtho P v θ) = -jordanOrtho P v θ :=
    szegedyRefA_mulVec_jordanOrtho P hv
  have hRa_e : Ra (szegedyIsometryA P *ᵥ v) = szegedyIsometryA P *ᵥ v := by
    simp only [Ra, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, szegedyRefA_mul_isometryA]
  have hRb_1 :
      Rb ((Real.sin θ : ℂ) • jordanOrtho P v θ + (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v)) =
        -((Real.sin θ : ℂ) • jordanOrtho P v θ + (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v)) := by
    have hB : (Real.sin θ : ℂ) • jordanOrtho P v θ +
        (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v) = szegedyIsometryB P *ᵥ v := by
      rw [add_comm, szegedyIsometryB_mulVec_eq_jordan P v hsin]
    rw [hB]
    simp only [Rb, LinearMap.neg_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      szegedyRefB_mul_isometryB]
  have hRb_2 :
      Rb ((Real.cos θ : ℂ) • jordanOrtho P v θ - (Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v)) =
        (Real.cos θ : ℂ) • jordanOrtho P v θ - (Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v) := by
    simp only [Rb, LinearMap.neg_apply, Matrix.mulVecLin_apply,
      szegedyRefB_mulVec_jordanCompl P hsin hv, neg_neg]
  have hiter := Cslib.LinearAlgebra.iterate_reflection_comp_reflection Ra Rb hRa_a hRa_e hRb_1 hRb_2
    T (Real.pi / 2 - α)
  have hfn : (fun y => Rb (Ra y)) = (fun y => -(szegedyWalk P *ᵥ y)) := by
    funext y
    simp only [Rb, Ra, LinearMap.neg_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      szegedyWalk]
  rw [hfn, iterate_neg_mulVec] at hiter
  have hcos1 : Real.cos (Real.pi / 2 - α) = Real.sin α := Real.cos_pi_div_two_sub α
  have hsin1 : Real.sin (Real.pi / 2 - α) = Real.cos α := Real.sin_pi_div_two_sub α
  have hang : Real.pi / 2 - α - 2 * (T : ℝ) * θ = Real.pi / 2 - (α + 2 * (T : ℝ) * θ) := by ring
  have hcos2 : Real.cos (Real.pi / 2 - α - 2 * (T : ℝ) * θ) =
      Real.sin (α + 2 * (T : ℝ) * θ) := by
    rw [hang, Real.cos_pi_div_two_sub]
  have hsin2 : Real.sin (Real.pi / 2 - α - 2 * (T : ℝ) * θ) =
      Real.cos (α + 2 * (T : ℝ) * θ) := by
    rw [hang, Real.sin_pi_div_two_sub]
  rw [hcos1, hsin1, hcos2, hsin2] at hiter
  have hsign : ((-1 : ℂ) ^ T) ≠ 0 := pow_ne_zero T (neg_ne_zero.mpr one_ne_zero)
  have hrot' := smul_right_injective (V × V → ℂ) hsign hiter
  rw [add_comm ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v)),
    add_comm ((Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v))]
  exact hrot'

/-- Exact single-step 2D plane rotation of `szegedyWalk P` on `span {A *ᵥ v, B *ᵥ v}`,
obtained as the `T = 1` specialization of `szegedyWalk_pow_mulVec_jordanPlane`. -/
theorem szegedyWalk_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (α : ℝ) :
    szegedyWalk P *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) +
          (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * θ) : ℂ) • jordanOrtho P v θ := by
  simpa only [pow_one, Nat.cast_one, mul_one] using
    szegedyWalk_pow_mulVec_jordanPlane P hsin hv 1 α

/-- `T`-step rotation of `szegedyWalk P ^ T` starting from `szegedyIsometryA P *ᵥ v`. -/
theorem szegedyWalk_pow_mulVec_isometryA (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) :
    (szegedyWalk P ^ T) *ᵥ (szegedyIsometryA P *ᵥ v) =
      (Real.cos (2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  simpa only [Real.cos_zero, Complex.ofReal_one, one_smul, Real.sin_zero, Complex.ofReal_zero,
    zero_smul, add_zero, zero_add] using szegedyWalk_pow_mulVec_jordanPlane P hsin hv T 0

/-- Single-step `szegedyStep P` action on `jordanOrtho P v θ`: rotates by `+θ`. -/
private theorem szegedyStep_mulVec_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    szegedyStep P *ᵥ jordanOrtho P v θ =
      -(Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.cos θ : ℂ) • jordanOrtho P v θ := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin
  have hpyth := sin_sq_add_cos_sq_C θ
  have hinv : (Real.sin θ : ℂ)⁻¹ * (Real.sin θ : ℂ) = 1 := inv_mul_cancel₀ hsinC
  have hswapB : szegedySwap V *ᵥ (szegedyIsometryB P *ᵥ v) = szegedyIsometryA P *ᵥ v := by
    rw [Matrix.mulVec_mulVec, szegedySwap_mul_isometryB]
  have hswapA : szegedySwap V *ᵥ (szegedyIsometryA P *ᵥ v) = szegedyIsometryB P *ᵥ v := by
    rw [Matrix.mulVec_mulVec, szegedySwap_mul_isometryA]
  rw [szegedyStep, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_jordanOrtho P hv,
    Matrix.mulVec_neg, jordanOrtho, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    hswapB, hswapA, szegedyIsometryB_mulVec_eq_jordan P v hsin]
  ext p
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (Real.sin θ : ℂ)⁻¹ * (szegedyIsometryA P *ᵥ v) p * hpyth -
      (Real.sin θ : ℂ) * (szegedyIsometryA P *ᵥ v) p * hinv

/-- Exact `T`-step 2D plane rotation of `szegedyStep P ^ T` on `span {A *ᵥ v, B *ᵥ v}`
by angle `T * θ`. -/
theorem szegedyStep_pow_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v)
    (T : ℕ) (α : ℝ) :
    (szegedyStep P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) +
          (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  induction T with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, szegedyStep_mulVec_liftA,
      szegedyIsometryB_mulVec_eq_jordan P v hsin, szegedyStep_mulVec_jordanOrtho P hsin hv]
    have hadd : α + ((k + 1 : ℕ) : ℝ) * θ = (α + (k : ℝ) * θ) + θ := by
      push_cast
      ring
    rw [hadd, Real.cos_add (α + (k : ℝ) * θ) θ, Real.sin_add (α + (k : ℝ) * θ) θ]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring

omit [DecidableEq V] in
private theorem real_eigen_to_cos_discriminantC (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) :
    Real.sin (Real.arccos μ) ≠ 0 ∧
      discriminantC P *ᵥ (fun x => (v x : ℂ)) =
        (Real.cos (Real.arccos μ) : ℂ) • (fun x => (v x : ℂ)) := by
  have hcos : Real.cos (Real.arccos μ) = μ :=
    Real.cos_arccos (le_of_lt (abs_lt.1 hμ).1) (le_of_lt (abs_lt.1 hμ).2)
  have hsin : Real.sin (Real.arccos μ) ≠ 0 := by
    rw [Real.sin_arccos]
    have h1 : (0 : ℝ) < 1 - μ ^ 2 := by
      rw [sub_pos, ← sq_abs]
      exact pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero
    exact ne_of_gt (Real.sqrt_pos.2 h1)
  refine ⟨hsin, ?_⟩
  rw [hcos]
  exact real_mulVec_to_complex P hv

/-- Real-eigenvector specialization: for any real eigenvector `v : V → ℝ` of `discriminant P`
with `|μ| < 1` and `θ = Real.arccos μ`, `(szegedyWalk P ^ T)` rotates the 2D Jordan plane by
`2 * T * θ`. -/
theorem szegedyWalk_pow_mulVec_of_real_eigen (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) (T : ℕ) (α : ℝ) :
    let vC : V → ℂ := fun x => (v x : ℂ)
    let θ : ℝ := Real.arccos μ
    (szegedyWalk P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ vC) +
          (Real.sin α : ℂ) • jordanOrtho P vC θ) =
      (Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ vC) +
        (Real.sin (α + 2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P vC θ := by
  obtain ⟨hsin, hvC⟩ := real_eigen_to_cos_discriminantC P hμ hv
  exact szegedyWalk_pow_mulVec_jordanPlane P hsin hvC T α

/-- Real-eigenvector specialization for `szegedyStep P`: for any real eigenvector `v : V → ℝ`
of `discriminant P` with `|μ| < 1` and `θ = Real.arccos μ`, `(szegedyStep P ^ T)` rotates the
2D Jordan plane by `T * θ`. -/
theorem szegedyStep_pow_mulVec_of_real_eigen (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) (T : ℕ) (α : ℝ) :
    let vC : V → ℂ := fun x => (v x : ℂ)
    let θ : ℝ := Real.arccos μ
    (szegedyStep P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ vC) +
          (Real.sin α : ℂ) • jordanOrtho P vC θ) =
      (Real.cos (α + (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ vC) +
        (Real.sin (α + (T : ℝ) * θ) : ℂ) • jordanOrtho P vC θ := by
  obtain ⟨hsin, hvC⟩ := real_eigen_to_cos_discriminantC P hμ hv
  exact szegedyStep_pow_mulVec_jordanPlane P hsin hvC T α

end EigenspaceAndJordanPlane

/-! ## Section 6: Jordan Projector Bridge and Invariant Block Geometry -/

section JordanBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Private Euclidean inner-product adapters -/

private theorem norm_sq_sum_smul_of_inner_eq_zero {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ι → ℂ) (u : ι → E)
    (horth : ∀ j k : ι, j ≠ k → inner ℂ (u j) (u k) = 0) :
    ‖∑ j : ι, c j • u j‖ ^ 2 = ∑ j : ι, ‖c j‖ ^ 2 * ‖u j‖ ^ 2 := by
  classical
  have hinner : inner ℂ (∑ j : ι, c j • u j) (∑ j : ι, c j • u j) =
      ∑ j : ι, ((‖c j‖ ^ 2 * ‖u j‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change (starRingEnd ℂ (c j)) * (c j * (((‖u j‖ : ℝ) : ℂ) ^ 2)) = _
      rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    · intro k _ hkj
      rw [inner_smul_left, inner_smul_right, horth j k hkj.symm, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.re_sum] at hre
  change ((((‖∑ j : ι, c j • u j‖ : ℝ) : ℂ) ^ 2)).re = _ at hre
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  simpa only [Complex.ofReal_re] using hre

/-! ### Bridge to `Cslib.Quantum.ProjectorPair.acceptOp` and `JordanProjectors.lean` -/

/-- The Jordan acceptance operator `(szegedyProjectorPair P).acceptOp = Π_A Π_B Π_A` equals
`Matrix.toEuclideanCLM (𝕜 := ℂ) (A * (D_ℂ * D_ℂ) * Aᴴ)`. -/
theorem szegedyProjectorPair_acceptOp_eq (P : MarkovChain V) :
    (szegedyProjectorPair P).acceptOp =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ) := by
  simp only [ProjectorPair.acceptOp, szegedyProjectorPair_P0, szegedyProjectorPair_P1, ← map_mul,
    szegedyProjA_mul_projB_mul_projA]

/-- `(szegedyProjectorPair P).P0` fixes every lifted vector `A v`. -/
theorem szegedyProjectorPair_P0_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P0 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  simp only [szegedyProjectorPair_P0, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
    szegedyProjA_mul_isometryA]

/-- `(szegedyProjectorPair P).P1` fixes every lifted vector `B v`. -/
theorem szegedyProjectorPair_P1_isometryB (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) := by
  simp only [szegedyProjectorPair_P1, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
    szegedyProjB_mul_isometryB]

/-- Action of `(szegedyProjectorPair P).P1` on `A v`: `Π_B (A v) = B (D_ℂ v)`. -/
theorem szegedyProjectorPair_P1_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec ((discriminantC P).mulVec v)) := by
  simp only [szegedyProjectorPair_P1, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
    szegedyProjB_mul_isometryA]

/-- Every complex eigenvector `D_ℂ v = μ • v` lifts via `A` to an eigenvector of
`(szegedyProjectorPair P).acceptOp` with real eigenvalue `μ²`. -/
theorem szegedyProjectorPair_acceptOp_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (szegedyProjectorPair P).acceptOp (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      ((μ ^ 2 : ℝ) : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  rw [szegedyProjectorPair_acceptOp_eq, Matrix.toEuclideanCLM_toLp]
  have hmul :
      (szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ).mulVec
          ((szegedyIsometryA P).mulVec v) =
        ((μ ^ 2 : ℝ) : ℂ) • (szegedyIsometryA P).mulVec v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      isometryA_conjTranspose_mul_isometryA, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, Matrix.mulVec_smul]
    congr 1
    push_cast
    ring
  rw [hmul, WithLp.toLp_smul]

/-- For every real eigenpair `(μ, v)` of `discriminant P`, `A v_ℂ` is an eigenvector of
`(szegedyProjectorPair P).acceptOp` with eigenvalue `μ²`. -/
theorem szegedyProjectorPair_acceptOp_mulVec (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    (szegedyProjectorPair P).acceptOp
        (WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v))) =
      ((μ ^ 2 : ℝ) : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) :=
  szegedyProjectorPair_acceptOp_mulVecC P (real_mulVec_to_complex P heig)

/-- Exact squared norm `‖P1 (A v)‖² = μ² ‖v‖²` for any complex eigenvector `D_ℂ v = μ • v`. -/
theorem szegedyProjectorPair_norm_sq_P1_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ‖(szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      μ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have h := (szegedyProjectorPair P).norm_sq_P1_of_eigen
    (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig)
  rw [norm_szegedyIsometryA_mulVec] at h
  exact h

/-- Exact squared norm `‖P1 (A v_ℂ)‖² = μ² ‖v_ℂ‖²` for any real eigenpair `(μ, v)` of
`discriminant P`. -/
theorem szegedyProjectorPair_norm_sq_P1_mulVec (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    ‖(szegedyProjectorPair P).P1
        (WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)))‖ ^ 2 =
      μ ^ 2 * ‖WithLp.toLp 2 (Complex.ofReal ∘ v)‖ ^ 2 :=
  szegedyProjectorPair_norm_sq_P1_mulVecC P (real_mulVec_to_complex P heig)

/-- Exact complementary squared norm `‖(1 - P1) (A v)‖² = (1 - μ²) ‖v‖²`. -/
theorem szegedyProjectorPair_norm_sq_one_sub_P1_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ‖(1 - (szegedyProjectorPair P).P1) (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      (1 - μ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have h := (szegedyProjectorPair P).norm_sq_one_sub_P1_of_eigen
    (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig)
  rw [norm_szegedyIsometryA_mulVec] at h
  exact h

/-- Marriott–Watrous / `JordanProjectors` alternating-measurement probability formula on a
normalized lifted eigenvector `A v` of `discriminantC P`. -/
theorem szegedyProjectorPair_norm_sq_altChain_eigenvec (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (hv : ‖WithLp.toLp 2 v‖ = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v)
    {T : ℕ} (a : Fin T → Bool) :
    ‖((szegedyProjectorPair P).altChain a) (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      (μ ^ 2) ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = true).card *
        (1 - μ ^ 2) ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = false).card := by
  have hnorm : ‖WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)‖ = 1 := by
    rw [norm_szegedyIsometryA_mulVec, hv]
  exact (szegedyProjectorPair P).norm_sq_altChain_eigenvec hnorm
    (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig) a

/-- Canonical lifted eigenbasis vector `A (b j)` in `EuclideanSpace ℂ (V × V)` built from
`szegedyEigenbasis P`. -/
@[expose] noncomputable def szegedyEigenBasisVec (P : MarkovChain V) (j : V) :
    EuclideanSpace ℂ (V × V) :=
  WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp)

/-- The canonical lifted eigenbasis vectors `szegedyEigenBasisVec P` are orthonormal. -/
theorem orthonormal_szegedyEigenBasisVec (P : MarkovChain V) :
    Orthonormal ℂ (szegedyEigenBasisVec P) := by
  have hB := (szegedyEigenbasis P).orthonormal
  rw [orthonormal_iff_ite] at hB ⊢
  intro i j
  simp only [szegedyEigenBasisVec, inner_szegedyIsometryA_mulVec]
  simpa only [WithLp.toLp_ofLp] using hB i j

/-- Explicit canonical spectral alternating-measurement mixture for `szegedyProjectorPair P`
indexed by `V` with Jordan acceptance probabilities `p j = (szegedyEigenvalue P j)² ∈ [0, 1]`. -/
theorem szegedyProjectorPair_spectral_altChain_mixture (P : MarkovChain V) :
    let ψ := szegedyEigenBasisVec P
    let p : V → ℝ := fun j => szegedyEigenvalue P j ^ 2
    (∀ j, ‖ψ j‖ = 1) ∧
    (∀ j, (szegedyProjectorPair P).P0 (ψ j) = ψ j) ∧
    (∀ j, (szegedyProjectorPair P).acceptOp (ψ j) = (p j : ℂ) • ψ j) ∧
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧
    (∀ ξ : EuclideanSpace ℂ (V × V), (szegedyProjectorPair P).P0 ξ = ξ →
      (∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 = ‖ξ‖ ^ 2) ∧
      (∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 * p j = ‖(szegedyProjectorPair P).P1 ξ‖ ^ 2) ∧
      (∀ {T : ℕ} (a : Fin T → Bool),
        ‖((szegedyProjectorPair P).altChain a) ξ‖ ^ 2 =
          ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 *
            (p j ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = true).card *
              (1 - p j) ^
                (Finset.univ.filter fun t : Fin T => transitionBits a t = false).card))) := by
  intro ψ p
  have horth : Orthonormal ℂ ψ := orthonormal_szegedyEigenBasisVec P
  have hnorm : ∀ j, ‖ψ j‖ = 1 := horth.1
  have hP0 : ∀ j, (szegedyProjectorPair P).P0 (ψ j) = ψ j := fun j =>
    szegedyProjectorPair_P0_isometryA P _
  have hDeig : ∀ j, (discriminantC P).mulVec (szegedyEigenbasis P j).ofLp =
      (szegedyEigenvalue P j : ℂ) • (szegedyEigenbasis P j).ofLp :=
    szegedyEigenbasis_mulVec P
  have hacc : ∀ j, (szegedyProjectorPair P).acceptOp (ψ j) = (p j : ℂ) • ψ j := fun j =>
    szegedyProjectorPair_acceptOp_mulVecC P (hDeig j)
  have hpIcc : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j =>
    (szegedyProjectorPair P).eigenval_mem_Icc
      (norm_ne_zero_iff.mp (by rw [hnorm j]; exact one_ne_zero)) (hP0 j) (hacc j)
  refine ⟨hnorm, hP0, hacc, hpIcc, ?_⟩
  intro ξ hξP0
  have hξ_expand : ξ = ∑ j : V, inner ℂ (ψ j) ξ • ψ j := by
    let u : EuclideanSpace ℂ V := WithLp.toLp 2 ((szegedyIsometryA P)ᴴ.mulVec ξ.ofLp)
    have hAu : WithLp.toLp 2 ((szegedyIsometryA P).mulVec u.ofLp) = ξ := by
      have h1 : (szegedyProjectorPair P).P0 ξ = ξ := hξP0
      have h2 := congrArg WithLp.ofLp h1
      rw [szegedyProjectorPair_P0, Matrix.ofLp_toEuclideanCLM] at h2
      apply WithLp.ofLp_injective 2
      simpa only [u, WithLp.ofLp_toLp, szegedyProjA, Matrix.mulVec_mulVec] using h2
    have hu_exp : u = ∑ j : V, inner ℂ (szegedyEigenbasis P j) u • szegedyEigenbasis P j := by
      simpa only [OrthonormalBasis.repr_apply_apply] using ((szegedyEigenbasis P).sum_repr' u).symm
    have hcoeff : ∀ j, inner ℂ (szegedyEigenbasis P j) u = inner ℂ (ψ j) ξ := fun j => by
      rw [← hAu]
      simpa only [ψ, szegedyEigenBasisVec, WithLp.toLp_ofLp] using
        (inner_szegedyIsometryA_mulVec P (szegedyEigenbasis P j).ofLp u.ofLp).symm
    apply WithLp.ofLp_injective 2
    conv_lhs => rw [← hAu]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
    have hlin : (szegedyIsometryA P).mulVec u.ofLp =
        ∑ j : V, inner ℂ (szegedyEigenbasis P j) u •
          (szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp := by
      conv_lhs => rw [hu_exp]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hlin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff j]
    rfl
  have hparseval : ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    conv_rhs => rw [hξ_expand]
    rw [norm_sq_sum_smul_of_inner_eq_zero _ ψ fun _ _ hjk => horth.2 hjk]
    simp only [hnorm, one_pow, mul_one]
  have hP1 : ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 * p j = ‖(szegedyProjectorPair P).P1 ξ‖ ^ 2 := by
    have hP1_exp : (szegedyProjectorPair P).P1 ξ =
        ∑ j : V, inner ℂ (ψ j) ξ • (szegedyProjectorPair P).P1 (ψ j) := by
      conv_lhs => rw [hξ_expand]
      simp only [map_sum, map_smul]
    have hP1_orth : ∀ j k : V, j ≠ k →
        inner ℂ ((szegedyProjectorPair P).P1 (ψ j)) ((szegedyProjectorPair P).P1 (ψ k)) = 0 := by
      intro j k hjk
      simp only [ψ, szegedyEigenBasisVec, szegedyProjectorPair_P1_isometryA, hDeig,
        Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_left, inner_smul_right,
        inner_szegedyIsometryB_mulVec, WithLp.toLp_ofLp,
        (szegedyEigenbasis P).orthonormal.inner_eq_zero hjk, mul_zero]
    rw [hP1_exp, norm_sq_sum_smul_of_inner_eq_zero _ _ hP1_orth]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnj := (szegedyProjectorPair P).norm_sq_P1_of_eigen (hP0 j) (hacc j)
    rw [hnorm j, one_pow, mul_one] at hnj
    rw [hnj]
  refine ⟨hparseval, hP1, ?_⟩
  intro T a
  have halt_exp : ((szegedyProjectorPair P).altChain a) ξ =
      ∑ j : V, inner ℂ (ψ j) ξ • ((szegedyProjectorPair P).altChain a) (ψ j) := by
    conv_lhs => rw [hξ_expand]
    simp only [map_sum, map_smul]
  have halt_orth : ∀ j k : V, j ≠ k →
      inner ℂ (((szegedyProjectorPair P).altChain a) (ψ j))
        (((szegedyProjectorPair P).altChain a) (ψ k)) = 0 := fun j k hjk =>
    (szegedyProjectorPair P).inner_altChain_eq_zero_of_orthog (hP0 j) (hP0 k) (hacc j) (hacc k)
      (horth.2 hjk) a
  rw [halt_exp, norm_sq_sum_smul_of_inner_eq_zero _ _ halt_orth]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(szegedyProjectorPair P).norm_sq_altChain_eigenvec (hnorm j) (hP0 j) (hacc j) a]

/-! ### Exact geometry, orthogonality, and dimension of invariant Szegedy blocks -/

/-- The invariant subspace `span ℂ {A v, B v}` in `EuclideanSpace ℂ (V × V)` associated with a
vector `v : V → ℂ`. -/
@[expose] noncomputable def szegedySpanBlock (P : MarkovChain V) (v : V → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  Submodule.span ℂ
    {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v), WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)}

/-- Linear independence of the orthogonal pair `![w₊, w₋]` whenever `|μ| < 1` and `v ≠ 0`. -/
theorem linearIndependent_szegedyBlockVecPair (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| < 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    LinearIndependent ℂ
      ![WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
        WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))] := by
  set wPos : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ))
  set wNeg : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))
  have hwPos : wPos ≠ 0 := fun h0 =>
    szegedyEigenvecPos_ne_zero P hv hμ heig (congrArg WithLp.ofLp h0)
  have hwNeg : wNeg ≠ 0 := fun h0 =>
    szegedyEigenvecNeg_ne_zero P hv hμ heig (congrArg WithLp.ofLp h0)
  have horth : inner ℂ wPos wNeg = 0 :=
    inner_szegedyEigenvecPos_eigenvecNeg P (le_of_lt hμ) heig
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g 0 • wPos + g 1 • wNeg = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hg
  match i with
  | 0 =>
    have h0 := congrArg (inner ℂ wPos) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right, horth, mul_zero,
      add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr hwPos)
  | 1 =>
    have h0 := congrArg (inner ℂ wNeg) hsum
    have horth' : inner ℂ wNeg wPos = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    simp only [inner_add_right, inner_smul_right, inner_zero_right, horth', mul_zero,
      zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr hwNeg)

/-- Exact span equality `span {A v, B v} = span {w₊, w₋}` whenever `|μ| < 1`. -/
theorem szegedySpanBlock_eq_span_blockVecs (P : MarkovChain V) (v : V → ℂ) {μ : ℝ} (hμ : |μ| < 1) :
    szegedySpanBlock P v =
      Submodule.span ℂ
        {WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
         WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))} := by
  set wPos : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ))
  set wNeg : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))
  apply le_antisymm
  · rw [szegedySpanBlock, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hwP : wPos ∈ Submodule.span ℂ {wPos, wNeg} :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hwN : wNeg ∈ Submodule.span ℂ {wPos, wNeg} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨?_, ?_⟩
    · rw [szegedyIsometryA_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul, WithLp.toLp_sub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hwP hwN)
    · rw [szegedyIsometryB_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul, WithLp.toLp_sub,
        WithLp.toLp_smul, WithLp.toLp_smul]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ hwP) (Submodule.smul_mem _ _ hwN))
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hA : WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) ∈ szegedySpanBlock P v :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hB : WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) ∈ szegedySpanBlock P v :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨?_, ?_⟩
    · dsimp only [wPos, szegedyEigenvecPos]
      rw [WithLp.toLp_sub, WithLp.toLp_smul]
      exact Submodule.sub_mem _ hB (Submodule.smul_mem _ _ hA)
    · dsimp only [wNeg, szegedyEigenvecNeg]
      rw [WithLp.toLp_sub, WithLp.toLp_smul]
      exact Submodule.sub_mem _ hB (Submodule.smul_mem _ _ hA)

/-- Coordinate characterization of membership in `szegedySpanBlock P v` when `|μ| < 1`. -/
theorem mem_szegedySpanBlock_iff_exists_coords (P : MarkovChain V) (v : V → ℂ) {μ : ℝ}
    (hμ : |μ| < 1) (ψ : EuclideanSpace ℂ (V × V)) :
    ψ ∈ szegedySpanBlock P v ↔
      ∃ c₁ c₂ : ℂ,
        ψ = c₁ • WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)) +
          c₂ • WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ)) := by
  rw [szegedySpanBlock_eq_span_blockVecs P v hμ, Submodule.mem_span_pair]
  tauto

/-- Every invariant block with `|μ| < 1` and `v ≠ 0` has complex dimension exactly `2`. -/
theorem finrank_szegedySpanBlock_eq_two (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| < 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    Module.finrank ℂ (szegedySpanBlock P v) = 2 := by
  rw [szegedySpanBlock_eq_span_blockVecs P v hμ]
  have hrange :
      Set.range
          ![WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
            WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))] =
        {WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
         WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hrange, finrank_span_eq_card (linearIndependent_szegedyBlockVecPair P hv hμ heig)]
  simp only [Fintype.card_fin]

/-- For boundary eigenvalues `|μ| = 1`, `B v = μ • A v` and `span {A v, B v} = span {A v}`. -/
theorem szegedySpanBlock_eq_span_isometryA_of_abs_eq_one (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hμ : |μ| = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
        (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) ∧
      szegedySpanBlock P v =
        Submodule.span ℂ {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)} := by
  have hBA : WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
      (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
    rcases eq_or_eq_neg_of_abs_eq hμ with rfl | rfl
    · rw [Complex.ofReal_one, one_smul] at heig ⊢
      exact congrArg (WithLp.toLp 2) (szegedyIsometryA_mulVec_eq_B_of_eigen_one P heig).symm
    · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at heig ⊢
      rw [szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P heig, WithLp.toLp_neg]
  refine ⟨hBA, ?_⟩
  apply le_antisymm
  · rw [szegedySpanBlock, Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (Set.mem_singleton _)
    · rw [hBA]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- Every boundary invariant block with `|μ| = 1` and `v ≠ 0` has complex dimension exactly `1`. -/
theorem finrank_szegedySpanBlock_eq_one_of_abs_eq_one (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    Module.finrank ℂ (szegedySpanBlock P v) = 1 := by
  have ⟨_, hspan⟩ := szegedySpanBlock_eq_span_isometryA_of_abs_eq_one P hμ heig
  rw [hspan]
  have hAne : WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) ≠ 0 := fun h0 =>
    szegedyIsometryA_mulVec_ne_zero P hv (congrArg WithLp.ofLp h0)
  exact finrank_span_singleton hAne

/-- Cross-block orthogonality: whenever `u` is orthogonal to an eigenvector `v` of
`discriminantC P`, the invariant blocks `szegedySpanBlock P u` and `szegedySpanBlock P v` are
mutually orthogonal. -/
theorem szegedySpanBlock_orthogonal_of_orthogonal (P : MarkovChain V) {u v : V → ℂ} {ν : ℝ}
    (hv : (discriminantC P).mulVec v = (ν : ℂ) • v)
    (horth : inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = 0) :
    ∀ x ∈ szegedySpanBlock P u, ∀ y ∈ szegedySpanBlock P v, inner ℂ x y = 0 := by
  have hAA : inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) = 0 := by
    rw [inner_szegedyIsometryA_mulVec, horth]
  have hBB : inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)) = 0 := by
    rw [inner_szegedyIsometryB_mulVec, horth]
  have hAB : inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)) = 0 := by
    rw [inner_szegedyIsometryA_szegedyIsometryB, hv, WithLp.toLp_smul, inner_smul_right,
      horth, mul_zero]
  have hBA : inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) = 0 := by
    rw [inner_szegedyIsometryB_szegedyIsometryA, hv, WithLp.toLp_smul, inner_smul_right,
      horth, mul_zero]
  intro x hx y hy
  rw [szegedySpanBlock, Submodule.mem_span_pair] at hx hy
  rcases hx with ⟨a₁, a₂, rfl⟩
  rcases hy with ⟨b₁, b₂, rfl⟩
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hAA, hBB, hAB, hBA, mul_zero, add_zero]

end JordanBridge

/-! ## Section 7: Quadratic Phase-Gap and Chordal-Gap Amplification -/

/-! ### Elementary Trigonometric Phase-Gap Bounds -/

/-- Sharp lower bound `√(2δ) ≤ arccos (1 - δ)` for `δ ∈ [0, 2]`, proved from
`1 - x^2 / 2 ≤ cos x`. -/
theorem sqrt_two_mul_le_arccos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    Real.sqrt (2 * δ) ≤ Real.arccos (1 - δ) := by
  have hx0 : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
  have hx2 : Real.sqrt (2 * δ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hδ2]⟩
  have hxpi : Real.sqrt (2 * δ) ≤ Real.pi := hx2.trans Real.two_le_pi
  have hcos : 1 - δ ≤ Real.cos (Real.sqrt (2 * δ)) := by
    have hsq : Real.sqrt (2 * δ) ^ 2 = 2 * δ := Real.sq_sqrt (by linarith only [hδ0])
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt (2 * δ))
    rw [hsq] at h
    linarith only [h]
  calc Real.sqrt (2 * δ)
      = Real.arccos (Real.cos (Real.sqrt (2 * δ))) := (Real.arccos_cos hx0 hxpi).symm
    _ ≤ Real.arccos (1 - δ) := Real.arccos_le_arccos hcos

/-- Sharp upper bound `arccos (-1 + δ) ≤ π - √(2δ)` for `δ ∈ [0, 2]`. -/
theorem arccos_neg_one_add_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    Real.arccos (-1 + δ) ≤ Real.pi - Real.sqrt (2 * δ) := by
  have hneg : (-1 : ℝ) + δ = -(1 - δ) := by ring
  rw [hneg, Real.arccos_neg]
  linarith [sqrt_two_mul_le_arccos hδ0 hδ2]

/-- One-sided lower bound `√(2δ) ≤ arccos μ` for `-1 ≤ μ ≤ 1 - δ` (`0 ≤ δ`). -/
theorem sqrt_two_mul_le_arccos_of_le {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ) : Real.sqrt (2 * δ) ≤ Real.arccos μ := by
  have hδ2 : δ ≤ 2 := by linarith
  exact (sqrt_two_mul_le_arccos hδ hδ2).trans (Real.arccos_le_arccos hμ_hi)

/-- One-sided upper bound `arccos μ ≤ π - √(2δ)` for `-1 + δ ≤ μ ≤ 1` (`0 ≤ δ`). -/
theorem arccos_le_pi_sub_sqrt_two_mul {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 + δ ≤ μ)
    (hμ_hi : μ ≤ 1) : Real.arccos μ ≤ Real.pi - Real.sqrt (2 * δ) := by
  have hδ2 : δ ≤ 2 := by linarith
  exact (Real.arccos_le_arccos hμ_lo).trans (arccos_neg_one_add_le hδ hδ2)

/-- Two-sided lower bound `√(2δ) ≤ arccos μ` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem sqrt_two_mul_le_arccos_of_abs_le {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    Real.sqrt (2 * δ) ≤ Real.arccos μ := by
  have habs := abs_le.mp hμ
  exact sqrt_two_mul_le_arccos_of_le hδ (by linarith) habs.2

/-- Two-sided upper bound `arccos μ ≤ π - √(2δ)` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem arccos_le_pi_sub_sqrt_two_mul_of_abs_le {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    Real.arccos μ ≤ Real.pi - Real.sqrt (2 * δ) := by
  have habs := abs_le.mp hμ
  exact arccos_le_pi_sub_sqrt_two_mul hδ (by linarith) (by linarith)

/-- Doubled-angle lower bound `2√(2δ) ≤ 2 arccos μ` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem two_mul_sqrt_two_mul_le_two_mul_arccos {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt (2 * δ) ≤ 2 * Real.arccos μ := by
  linarith [sqrt_two_mul_le_arccos_of_abs_le hδ hμ]

/-- Doubled-angle upper bound `2 arccos μ ≤ 2π - 2√(2δ)` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem two_mul_arccos_le_two_pi_sub_two_mul_sqrt {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    2 * Real.arccos μ ≤ 2 * Real.pi - 2 * Real.sqrt (2 * δ) := by
  linarith [arccos_le_pi_sub_sqrt_two_mul_of_abs_le hδ hμ]

/-! ### Principal Argument and Chordal Distance on the Unit Circle -/

/-- Negating a real phase preserves `|(Complex.exp (I * φ)).arg|`. -/
theorem abs_arg_exp_neg_I_mul (φ : ℝ) :
    |(Complex.exp (-(Complex.I * (φ : ℂ)))).arg| = |(Complex.exp (Complex.I * (φ : ℂ))).arg| := by
  rw [← star_exp_I_ofReal, Complex.star_def, Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · exact abs_neg _

/-- On `[0, 2π]`, the principal phase distance `|(exp (I * φ)).arg|` equals `min φ (2π - φ)`. -/
theorem abs_arg_exp_I_mul_eq_min {φ : ℝ} (h0 : 0 ≤ φ) (h2pi : φ ≤ 2 * Real.pi) :
    |(Complex.exp (Complex.I * (φ : ℂ))).arg| = min φ (2 * Real.pi - φ) := by
  rw [mul_comm Complex.I (φ : ℂ)]
  by_cases hpi : φ ≤ Real.pi
  · have hmem : φ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith only [h0, Real.pi_pos], hpi⟩
    have harg : (Complex.exp ((φ : ℂ) * Complex.I)).arg = φ := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I hmem
    rw [harg, abs_of_nonneg h0, min_eq_left (by linarith only [hpi])]
  · push Not at hpi
    by_cases h2 : φ = 2 * Real.pi
    · subst h2
      have hexp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
      rw [hexp, Complex.arg_one, abs_zero, sub_self,
        min_eq_right (by linarith only [Real.pi_pos])]
    · have hlt : φ < 2 * Real.pi := lt_of_le_of_ne h2pi h2
      have hmem : φ - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith only [hpi], by linarith only [hlt, Real.pi_pos]⟩
      have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        have hsub : ((φ : ℂ) * Complex.I) =
            (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
          push_cast
          ring
        rw [hsub, Complex.exp_periodic]
      have harg : (Complex.exp ((φ : ℂ) * Complex.I)).arg = φ - 2 * Real.pi := by
        rw [hexp, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I hmem
      rw [harg, abs_of_nonpos (by linarith only [h2pi]), neg_sub,
        min_eq_right (by linarith only [hpi])]

/-- Principal argument magnitude of `exp (I * arccos μ)` is `arccos μ`. -/
theorem abs_arg_exp_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (Complex.I * (Real.arccos μ : ℂ))).arg| = Real.arccos μ := by
  have h0 : 0 ≤ Real.arccos μ := Real.arccos_nonneg μ
  have hpi : Real.arccos μ ≤ Real.pi := Real.arccos_le_pi μ
  rw [abs_arg_exp_I_mul_eq_min h0 (by linarith)]
  exact min_eq_left (by linarith)

/-- Principal argument magnitude of `exp (-(I * arccos μ))` is `arccos μ`. -/
theorem abs_arg_exp_neg_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))).arg| = Real.arccos μ := by
  rw [abs_arg_exp_neg_I_mul, abs_arg_exp_I_mul_arccos]

/-- Principal argument magnitude of `exp (2 * I * arccos μ)` is
`min (2 * arccos μ) (2π - 2 * arccos μ)`. -/
theorem abs_arg_exp_two_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ))).arg| =
      min (2 * Real.arccos μ) (2 * Real.pi - 2 * Real.arccos μ) := by
  have h0 : 0 ≤ 2 * Real.arccos μ := by linarith [Real.arccos_nonneg μ]
  have h2pi : 2 * Real.arccos μ ≤ 2 * Real.pi := by linarith [Real.arccos_le_pi μ]
  have hcast : 2 * Complex.I * (Real.arccos μ : ℂ) =
      Complex.I * ((2 * Real.arccos μ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast]
  exact abs_arg_exp_I_mul_eq_min h0 h2pi

/-- Principal argument magnitude of `exp (-(2 * I * arccos μ))` is
`min (2 * arccos μ) (2π - 2 * arccos μ)`. -/
theorem abs_arg_exp_neg_two_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ)))).arg| =
      min (2 * Real.arccos μ) (2 * Real.pi - 2 * Real.arccos μ) := by
  have hcast : -(2 * Complex.I * (Real.arccos μ : ℂ)) =
      -(Complex.I * ((2 * Real.arccos μ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcast, abs_arg_exp_neg_I_mul]
  have h0 : 0 ≤ 2 * Real.arccos μ := by linarith [Real.arccos_nonneg μ]
  have h2pi : 2 * Real.arccos μ ≤ 2 * Real.pi := by linarith [Real.arccos_le_pi μ]
  exact abs_arg_exp_I_mul_eq_min h0 h2pi

/-- Exact squared chordal distance `‖exp (I * θ) - 1‖^2 = 2 * (1 - cos θ)`. -/
theorem norm_exp_I_mul_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- Exact chordal distance `‖exp (I * θ) - 1‖ = √(2 * (1 - cos θ))`. -/
theorem norm_exp_I_mul_sub_one_eq_sqrt (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = Real.sqrt (2 * (1 - Real.cos θ)) := by
  rw [← norm_exp_I_mul_sub_one_sq θ, Real.sqrt_sq (norm_nonneg _)]

/-- Exact chordal distance `‖exp (I * θ) - 1‖ = 2 * |sin (θ / 2)|`. -/
theorem norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [norm_exp_I_mul_sub_one_eq_sqrt]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    linear_combination h2 + Real.sin_sq_add_cos_sq (θ / 2)
  have hrew : 2 * (1 - Real.cos θ) = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [hcos, mul_pow, sq_abs]
    ring
  rw [hrew, Real.sqrt_sq (mul_nonneg zero_le_two (abs_nonneg _))]

/-- Negating a real phase preserves `‖exp (I * θ) - 1‖`. -/
theorem norm_exp_neg_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
  have h : Complex.exp (-(Complex.I * (θ : ℂ))) - 1 =
      (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [map_sub, map_one, ← Complex.star_def, star_exp_I_ofReal]
  rw [h, Complex.norm_conj]

/-- Exact squared chordal distance `‖exp (I * θ) + 1‖^2 = 2 * (1 + cos θ)`. -/
theorem norm_exp_I_mul_add_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 = 2 * (1 + Real.cos θ) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- Exact chordal distance `‖exp (I * θ) + 1‖ = √(2 * (1 + cos θ))`. -/
theorem norm_exp_I_mul_add_one_eq_sqrt (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ = Real.sqrt (2 * (1 + Real.cos θ)) := by
  rw [← norm_exp_I_mul_add_one_sq θ, Real.sqrt_sq (norm_nonneg _)]

/-- Exact chordal distance `‖exp (I * θ) + 1‖ = 2 * |cos (θ / 2)|`. -/
theorem norm_exp_I_mul_add_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ = 2 * |Real.cos (θ / 2)| := by
  rw [norm_exp_I_mul_add_one_eq_sqrt]
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    exact h2
  have hrew : 2 * (1 + Real.cos θ) = (2 * |Real.cos (θ / 2)|) ^ 2 := by
    rw [hcos, mul_pow, sq_abs]
    ring
  rw [hrew, Real.sqrt_sq (mul_nonneg zero_le_two (abs_nonneg _))]

/-- Negating a real phase preserves `‖exp (I * θ) + 1‖`. -/
theorem norm_exp_neg_I_mul_add_one (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ))) + 1‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ := by
  have h : Complex.exp (-(Complex.I * (θ : ℂ))) + 1 =
      (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ)) + 1) := by
    rw [map_add, map_one, ← Complex.star_def, star_exp_I_ofReal]
  rw [h, Complex.norm_conj]

/-- Exact doubled-angle chordal distance `‖exp (2 * I * θ) - 1‖ = 2 * |sin θ|`. -/
theorem norm_exp_two_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin θ| := by
  have hcast : 2 * Complex.I * (θ : ℂ) = Complex.I * ((2 * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, norm_exp_I_mul_sub_one]
  have hhalf : 2 * θ / 2 = θ := by ring
  rw [hhalf]

/-- Exact doubled-angle chordal distance for `θ = arccos μ`:
`‖exp (2 * I * arccos μ) - 1‖ = 2 * √(1 - μ^2)`. -/
theorem norm_exp_two_I_mul_arccos_sub_one (μ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖ = 2 * Real.sqrt (1 - μ ^ 2) := by
  rw [norm_exp_two_I_mul_sub_one, Real.sin_arccos, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Exact single-step chordal distance from `1` for `μ ∈ [-1, 1]`:
`‖exp (I * arccos μ) - 1‖ = √(2 * (1 - μ))`. -/
theorem norm_exp_I_mul_arccos_sub_one {μ : ℝ} (hlo : -1 ≤ μ) (hhi : μ ≤ 1) :
    ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) - 1‖ = Real.sqrt (2 * (1 - μ)) := by
  rw [norm_exp_I_mul_sub_one_eq_sqrt, Real.cos_arccos hlo hhi]

/-- Exact single-step chordal distance from `-1` for `μ ∈ [-1, 1]`:
`‖exp (I * arccos μ) + 1‖ = √(2 * (1 + μ))`. -/
theorem norm_exp_I_mul_arccos_add_one {μ : ℝ} (hlo : -1 ≤ μ) (hhi : μ ≤ 1) :
    ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) + 1‖ = Real.sqrt (2 * (1 + μ)) := by
  rw [norm_exp_I_mul_add_one_eq_sqrt, Real.cos_arccos hlo hhi]

/-! ### Abstract Eigenphase Quadratic Gap Amplification -/

/-- One-sided single-step chordal gap: `√(2δ) ≤ ‖exp (I * arccos μ) - 1‖` for
`-1 ≤ μ ≤ 1 - δ` (`0 ≤ δ`). -/
theorem sqrt_two_mul_le_norm_exp_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ) :
    Real.sqrt (2 * δ) ≤ ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) - 1‖ := by
  rw [norm_exp_I_mul_arccos_sub_one hμ_lo (by linarith)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- One-sided single-step chordal gap for the conjugate eigenphase:
`√(2δ) ≤ ‖exp (-(I * arccos μ)) - 1‖` for `-1 ≤ μ ≤ 1 - δ` (`0 ≤ δ`). -/
theorem sqrt_two_mul_le_norm_exp_neg_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ) :
    Real.sqrt (2 * δ) ≤ ‖Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) - 1‖ := by
  rw [norm_exp_neg_I_mul_sub_one]
  exact sqrt_two_mul_le_norm_exp_I_mul_arccos_sub_one hδ hμ_lo hμ_hi

/-- Sharp two-step chordal gap `2√(δ(2 - δ)) ≤ ‖exp (2 * I * arccos μ) - 1‖` whenever
`|μ| ≤ 1 - δ`. -/
theorem two_mul_sqrt_mul_le_norm_exp_two_I_mul_arccos_sub_one {μ δ : ℝ}
    (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt (δ * (2 - δ)) ≤ ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖ := by
  rw [norm_exp_two_I_mul_arccos_sub_one]
  have hsq : μ ^ 2 ≤ (1 - δ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg μ) hμ 2
  have hle : δ * (2 - δ) ≤ 1 - μ ^ 2 := by
    have hdiff : 1 - (1 - δ) ^ 2 = δ * (2 - δ) := by ring
    linarith only [hsq, hdiff]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) zero_le_two

/-- Simplified two-step chordal gap `2√δ ≤ ‖exp (2 * I * arccos μ) - 1‖` whenever
`|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem two_mul_sqrt_le_norm_exp_two_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt δ ≤ ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖ := by
  have hle : δ ≤ δ * (2 - δ) :=
    le_mul_of_one_le_right hδ (by linarith only [abs_nonneg μ, hμ])
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) zero_le_two).trans
    (two_mul_sqrt_mul_le_norm_exp_two_I_mul_arccos_sub_one hμ)

private theorem norm_exp_neg_two_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (-(2 * Complex.I * (θ : ℂ))) - 1‖ =
      ‖Complex.exp (2 * Complex.I * (θ : ℂ)) - 1‖ := by
  have hcast : 2 * Complex.I * (θ : ℂ) = Complex.I * ((2 * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, norm_exp_neg_I_mul_sub_one]

/-- Sharp two-step chordal gap for the conjugate eigenphase:
`2√(δ(2 - δ)) ≤ ‖exp (-(2 * I * arccos μ)) - 1‖`. -/
theorem two_mul_sqrt_mul_le_norm_exp_neg_two_I_mul_arccos_sub_one {μ δ : ℝ}
    (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt (δ * (2 - δ)) ≤
      ‖Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) - 1‖ := by
  rw [norm_exp_neg_two_I_mul_sub_one]
  exact two_mul_sqrt_mul_le_norm_exp_two_I_mul_arccos_sub_one hμ

/-- Simplified two-step chordal gap for the conjugate eigenphase:
`2√δ ≤ ‖exp (-(2 * I * arccos μ)) - 1‖`. -/
theorem two_mul_sqrt_le_norm_exp_neg_two_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt δ ≤ ‖Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) - 1‖ := by
  rw [norm_exp_neg_two_I_mul_sub_one]
  exact two_mul_sqrt_le_norm_exp_two_I_mul_arccos_sub_one hδ hμ

/-- Abstract single-step eigenphase amplification (two-sided gap `|μ| ≤ 1 - δ`): every eigenphase
`lam = exp (± I * arccos μ)` satisfies `√(2δ) ≤ |lam.arg| ≤ π - √(2δ)` and
`√(2δ) ≤ ‖lam - 1‖`, `√(2δ) ≤ ‖lam + 1‖`. -/
theorem szegedyStep_eigenphase_gap_of_abs_le {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ)
    (hlam : lam = Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ |lam.arg| ≤ Real.pi - Real.sqrt (2 * δ) ∧
      Real.sqrt (2 * δ) ≤ ‖lam - 1‖ ∧ Real.sqrt (2 * δ) ≤ ‖lam + 1‖ := by
  have habs := abs_le.mp hμ
  have hμ_lo : -1 ≤ μ := by linarith
  have hμ_hi : μ ≤ 1 := by linarith
  have hadd : Real.sqrt (2 * δ) ≤ ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) + 1‖ := by
    rw [norm_exp_I_mul_arccos_add_one hμ_lo hμ_hi]
    exact Real.sqrt_le_sqrt (by linarith)
  rcases hlam with rfl | rfl
  · refine ⟨?_, ?_, ?_, hadd⟩
    · rw [abs_arg_exp_I_mul_arccos]
      exact sqrt_two_mul_le_arccos_of_abs_le hδ hμ
    · rw [abs_arg_exp_I_mul_arccos]
      exact arccos_le_pi_sub_sqrt_two_mul_of_abs_le hδ hμ
    · exact sqrt_two_mul_le_norm_exp_I_mul_arccos_sub_one hδ hμ_lo habs.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_arg_exp_neg_I_mul_arccos]
      exact sqrt_two_mul_le_arccos_of_abs_le hδ hμ
    · rw [abs_arg_exp_neg_I_mul_arccos]
      exact arccos_le_pi_sub_sqrt_two_mul_of_abs_le hδ hμ
    · exact sqrt_two_mul_le_norm_exp_neg_I_mul_arccos_sub_one hδ hμ_lo habs.2
    · rw [norm_exp_neg_I_mul_add_one]
      exact hadd

/-- Abstract single-step eigenphase amplification (one-sided gap `-1 ≤ μ ≤ 1 - δ`): every
eigenphase `lam = exp (± I * arccos μ)` satisfies `√(2δ) ≤ |lam.arg|` and
`√(2δ) ≤ ‖lam - 1‖`. -/
theorem szegedyStep_eigenphase_gap_of_le {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ)
    (hlam : lam = Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ Real.sqrt (2 * δ) ≤ ‖lam - 1‖ := by
  rcases hlam with rfl | rfl
  · refine ⟨?_, sqrt_two_mul_le_norm_exp_I_mul_arccos_sub_one hδ hμ_lo hμ_hi⟩
    rw [abs_arg_exp_I_mul_arccos]
    exact sqrt_two_mul_le_arccos_of_le hδ hμ_lo hμ_hi
  · refine ⟨?_, sqrt_two_mul_le_norm_exp_neg_I_mul_arccos_sub_one hδ hμ_lo hμ_hi⟩
    rw [abs_arg_exp_neg_I_mul_arccos]
    exact sqrt_two_mul_le_arccos_of_le hδ hμ_lo hμ_hi

/-- Abstract two-step walk eigenphase amplification (`|μ| ≤ 1 - δ`): every eigenphase
`lam = exp (± 2 * I * arccos μ)` satisfies `2√(2δ) ≤ |lam.arg|`, `2√(δ(2 - δ)) ≤ ‖lam - 1‖`,
and `2√δ ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_eigenphase_gap_of_abs_le {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ)
    (hlam : lam = Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ)))) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt δ ≤ ‖lam - 1‖ := by
  have hlo : 2 * Real.sqrt (2 * δ) ≤ 2 * Real.arccos μ :=
    two_mul_sqrt_two_mul_le_two_mul_arccos hδ hμ
  have hhi : 2 * Real.sqrt (2 * δ) ≤ 2 * Real.pi - 2 * Real.arccos μ := by
    linarith [two_mul_arccos_le_two_pi_sub_two_mul_sqrt hδ hμ]
  rcases hlam with rfl | rfl
  · refine ⟨?_, two_mul_sqrt_mul_le_norm_exp_two_I_mul_arccos_sub_one hμ,
      two_mul_sqrt_le_norm_exp_two_I_mul_arccos_sub_one hδ hμ⟩
    rw [abs_arg_exp_two_I_mul_arccos]
    exact le_min hlo hhi
  · refine ⟨?_, two_mul_sqrt_mul_le_norm_exp_neg_two_I_mul_arccos_sub_one hμ,
      two_mul_sqrt_le_norm_exp_neg_two_I_mul_arccos_sub_one hδ hμ⟩
    rw [abs_arg_exp_neg_two_I_mul_arccos]
    exact le_min hlo hhi

/-- Abstract two-step walk eigenphase amplification for nonnegative discriminant eigenvalues
`0 ≤ μ ≤ 1 - δ` (the lazy / positive-semidefinite regime), where `|lam.arg| = 2 arccos μ`. -/
theorem szegedyWalk_eigenphase_gap_of_nonneg {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ0 : 0 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ)
    (hlam : lam = Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ)))) :
    |lam.arg| = 2 * Real.arccos μ ∧
      2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt δ ≤ ‖lam - 1‖ := by
  have hμ : |μ| ≤ 1 - δ := by rwa [abs_of_nonneg hμ0]
  have hhalf : Real.arccos μ ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos hμ0
  obtain ⟨harg, hchord1, hchord2⟩ := szegedyWalk_eigenphase_gap_of_abs_le hδ hμ hlam
  refine ⟨?_, harg, hchord1, hchord2⟩
  rcases hlam with rfl | rfl
  · rw [abs_arg_exp_two_I_mul_arccos, min_eq_left (by linarith)]
  · rw [abs_arg_exp_neg_two_I_mul_arccos, min_eq_left (by linarith)]

/-! ### Walk-Level Quadratic Phase-Gap Amplification -/

section WalkLevel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Walk-level single-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004):
if `0 ≤ δ ≤ 2` and every strict-unit-disk real eigenvalue `μ` of `discriminant P` satisfies
`μ ≤ 1 - δ`, then every eigenvalue `lam ≠ 1` of `szegedyStep P` (including `lam = -1`) satisfies
`√(2δ) ≤ |lam.arg|` and `√(2δ) ≤ ‖lam - 1‖`. -/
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
    · have hnorm2 : ‖(-1 : ℂ) - 1‖ = 2 := by
        have h : (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) := by norm_num
        rw [h, Complex.norm_real]
        norm_num
      rw [hnorm2]
      exact hsqrt2
  · exact szegedyStep_eigenphase_gap_of_le hδ0 (le_of_lt (abs_lt.mp hlt).1)
      (hgap μ v hv hveig hlt) hlam

/-- Two-sided walk-level single-step Szegedy quadratic phase-gap amplification:
if every strict-unit-disk real eigenvalue `μ` of `discriminant P` satisfies `|μ| ≤ 1 - δ`, then
every eigenvalue `lam ∉ {1, -1}` of `szegedyStep P` satisfies `√(2δ) ≤ |lam.arg| ≤ π - √(2δ)`
and chordal distance bounds `√(2δ) ≤ ‖lam - 1‖`, `√(2δ) ≤ ‖lam + 1‖`. -/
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

/-- Walk-level two-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004):
if every strict-unit-disk real eigenvalue `μ` of `discriminant P` satisfies `|μ| ≤ 1 - δ`, then
every eigenvalue `lam ≠ 1` of `szegedyWalk P` satisfies `2√(2δ) ≤ |lam.arg|`,
`2√(δ(2 - δ)) ≤ ‖lam - 1‖`, and `2√δ ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_phase_gap_ge (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → |μ| ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt δ ≤ ‖lam - 1‖ := by
  rcases szegedyWalk_spectrum_exhaustive P hψ heig with rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · exact szegedyWalk_eigenphase_gap_of_abs_le hδ (hgap μ v hv hveig hlt) hlam

/-- Lazy / nonnegative-discriminant two-step Szegedy quadratic phase-gap amplification:
if every strict-unit-disk real eigenvalue `μ` of `discriminant P` satisfies `0 ≤ μ ≤ 1 - δ`, then
every eigenvalue `lam ≠ 1` of `szegedyWalk P` satisfies `2√(2δ) ≤ |lam.arg|`,
`2√(δ(2 - δ)) ≤ ‖lam - 1‖`, and `2√δ ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_phase_gap_ge_of_nonneg (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → 0 ≤ μ ∧ μ ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt δ ≤ ‖lam - 1‖ := by
  refine szegedyWalk_phase_gap_ge P hδ ?_ hψ heig hne1
  intro μ v hv hveig hlt
  obtain ⟨h0, hle⟩ := hgap μ v hv hveig hlt
  rwa [abs_of_nonneg h0]

end WalkLevel

/-! ## Section 8: Reversible Markov-Chain Bridge and Graph-Random-Walk Amplification -/

section ReversibleBridgeHelpers

variable {V : Type*}

private theorem pmf_toReal_pos {p : PMF V} (hpos : ∀ x, p x ≠ 0) (x : V) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos (hpos x) (p.apply_ne_top x)

end ReversibleBridgeHelpers

section RowStochasticAdapter

variable {V : Type*} [Fintype V]

/-- Left multiplication by `transitionMatrix P` agrees with `P.stepOp`. -/
theorem transitionMatrix_mulVec_eq_stepOp (P : MarkovChain V) (f : V → ℝ) :
    (transitionMatrix P).mulVec f = P.stepOp f := by
  funext x
  simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply, MarkovChain.stepOp_apply]

omit [Fintype V] in
/-- Entrywise evaluation of `transitionMatrix P.lazy` in terms of `transitionMatrix P`. -/
theorem transitionMatrix_lazy_apply [DecidableEq V] (P : MarkovChain V) (x y : V) :
    transitionMatrix P.lazy x y =
      2⁻¹ * transitionMatrix P x y + if y = x then (2⁻¹ : ℝ) else 0 := by
  rw [transitionMatrix_apply, MarkovChain.lazy_apply]
  have h1 : (2⁻¹ : ENNReal) * (P.step x) y ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ((P.step x).apply_ne_top y)
  have h2 : (if y = x then (2⁻¹ : ENNReal) else 0) ≠ ⊤ := by
    split_ifs <;> simp
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul]
  have hhalf : (2⁻¹ : ENNReal).toReal = (2⁻¹ : ℝ) := by
    rw [ENNReal.toReal_inv]
    norm_num
  rw [hhalf]
  split_ifs with hyx
  · rw [hhalf]
    rfl
  · simp [transitionMatrix_apply]

omit [Fintype V] in
/-- Matrix formula for the lazy transition matrix: `transitionMatrix P.lazy = 2⁻¹ • (T + 1)`. -/
theorem transitionMatrix_lazy [DecidableEq V] (P : MarkovChain V) :
    transitionMatrix P.lazy = (2⁻¹ : ℝ) • (transitionMatrix P + 1) := by
  ext x y
  rw [transitionMatrix_lazy_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp [mul_add]
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx]

/-- The transition matrix of any finite Markov chain belongs to `Matrix.rowStochastic ℝ V`. -/
theorem transitionMatrix_mem_rowStochastic [DecidableEq V] (P : MarkovChain V) :
    transitionMatrix P ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨transitionMatrix_nonneg P, sum_transitionMatrix_row P⟩

/-- Construct a finite `MarkovChain V` from a real row-stochastic matrix `M`. -/
@[expose] noncomputable def ofRowStochastic [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) : MarkovChain V where
  step x :=
    PMF.ofFintype (fun y => ENNReal.ofReal (M x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => Matrix.nonneg_of_mem_rowStochastic hM)]
      rw [Matrix.sum_row_of_mem_rowStochastic hM x, ENNReal.ofReal_one])

/-- Transition probabilities of `ofRowStochastic hM`. -/
@[simp]
theorem ofRowStochastic_apply [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) (x y : V) :
    (ofRowStochastic hM) x y = ENNReal.ofReal (M x y) := by
  dsimp only [ofRowStochastic]
  exact PMF.ofFintype_apply _ y

/-- Round-trip identity: `transitionMatrix (ofRowStochastic hM) = M`. -/
@[simp]
theorem transitionMatrix_ofRowStochastic [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) :
    transitionMatrix (ofRowStochastic hM) = M := by
  ext x y
  rw [transitionMatrix_apply, ofRowStochastic_apply,
    ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hM)]

/-- Reverse round-trip identity: `ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P`. -/
@[simp]
theorem ofRowStochastic_transitionMatrix [DecidableEq V] (P : MarkovChain V) :
    ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P := by
  cases P with
  | mk step =>
      unfold ofRowStochastic
      congr 1
      funext x
      ext y
      rw [PMF.ofFintype_apply, transitionMatrix_apply]
      exact ENNReal.ofReal_toReal ((step x).apply_ne_top y)

end RowStochasticAdapter

section ReversibleSimilarity

variable {V : Type*} [Fintype V]

/-- The stationary amplitude vector `sqrtPi π x = √(π x)` in `ℝ^V`. -/
@[expose] noncomputable def sqrtPi (π : PMF V) : V → ℝ :=
  fun x => Real.sqrt (π x).toReal

/-- Similarity scaling map `f ↦ (x ↦ √(π x) · f x)` from `L²(π)` to `ℓ²(V)`. -/
@[expose] noncomputable def sqrtPiScale (π : PMF V) (f : V → ℝ) : V → ℝ :=
  fun x => Real.sqrt (π x).toReal * f x

/-- Inverse similarity scaling map `v ↦ (x ↦ (√(π x))⁻¹ · v x)` from `ℓ²(V)` to `L²(π)`. -/
@[expose] noncomputable def sqrtPiUnscale (π : PMF V) (v : V → ℝ) : V → ℝ :=
  fun x => (Real.sqrt (π x).toReal)⁻¹ * v x

omit [Fintype V] in
/-- Every entry of `sqrtPi π` is strictly positive when `π` has full support. -/
theorem sqrtPi_pos {π : PMF V} (hpos : ∀ x, π x ≠ 0) (x : V) : 0 < sqrtPi π x :=
  Real.sqrt_pos.mpr (pmf_toReal_pos hpos x)

/-- The stationary amplitude vector `sqrtPi π` is a unit vector in `ℓ²(V)`. -/
theorem dotProduct_sqrtPi_self (π : PMF V) : dotProduct (sqrtPi π) (sqrtPi π) = 1 := by
  simp only [dotProduct, sqrtPi, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  exact Cslib.Probability.PMF.sum_toReal π

omit [Fintype V] in
/-- The stationary amplitude vector `sqrtPi π` is always nonzero. -/
theorem sqrtPi_ne_zero (π : PMF V) : sqrtPi π ≠ 0 := by
  obtain ⟨x, hx⟩ := π.support_nonempty
  have hpos : 0 < sqrtPi π x :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos hx (π.apply_ne_top x))
  intro h0
  exact ne_of_gt hpos (congrFun h0 x)

omit [Fintype V] in
/-- `sqrtPiUnscale π` is left inverse to `sqrtPiScale π` when `π` has full support. -/
theorem sqrtPiUnscale_sqrtPiScale {π : PMF V} (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    sqrtPiUnscale π (sqrtPiScale π f) = f := by
  funext x
  have hne : Real.sqrt (π x).toReal ≠ 0 := ne_of_gt (sqrtPi_pos hpos x)
  simp only [sqrtPiUnscale, sqrtPiScale, inv_mul_cancel_left₀ hne]

omit [Fintype V] in
/-- `sqrtPiScale π` is left inverse to `sqrtPiUnscale π` when `π` has full support. -/
theorem sqrtPiScale_sqrtPiUnscale {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    sqrtPiScale π (sqrtPiUnscale π v) = v := by
  funext x
  have hne : Real.sqrt (π x).toReal ≠ 0 := ne_of_gt (sqrtPi_pos hpos x)
  simp only [sqrtPiScale, sqrtPiUnscale, mul_inv_cancel_left₀ hne]

omit [Fintype V] in
/-- `sqrtPiScale π f = 0 ↔ f = 0` when `π` has full support. -/
theorem sqrtPiScale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    sqrtPiScale π f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have h' := congrArg (sqrtPiUnscale π) h
    rw [sqrtPiUnscale_sqrtPiScale hpos] at h'
    funext x
    have hx := congrFun h' x
    simpa [sqrtPiUnscale] using hx
  · intro h
    subst h
    funext x
    simp [sqrtPiScale]

omit [Fintype V] in
/-- `sqrtPiUnscale π v = 0 ↔ v = 0` when `π` has full support. -/
theorem sqrtPiUnscale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    sqrtPiUnscale π v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h' := congrArg (sqrtPiScale π) h
    rw [sqrtPiScale_sqrtPiUnscale hpos] at h'
    funext x
    have hx := congrFun h' x
    simpa [sqrtPiScale] using hx
  · intro h
    subst h
    funext x
    simp [sqrtPiUnscale]

/-- `sqrtPiScale π` is an isometry from `L²(π)` to `ℓ²(V)`. -/
theorem dotProduct_sqrtPiScale (π : PMF V) (f g : V → ℝ) :
    dotProduct (sqrtPiScale π f) (sqrtPiScale π g) = ∑ x : V, (π x).toReal * f x * g x := by
  simp only [dotProduct, sqrtPiScale]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : Real.sqrt (π x).toReal * Real.sqrt (π x).toReal = (π x).toReal :=
    Real.mul_self_sqrt ENNReal.toReal_nonneg
  calc
    Real.sqrt (π x).toReal * f x * (Real.sqrt (π x).toReal * g x)
        = (Real.sqrt (π x).toReal * Real.sqrt (π x).toReal) * f x * g x := by ring
    _ = (π x).toReal * f x * g x := by rw [hsq]

/-- `sqrtPiScale π` sends the `π`-mean of `f` to `dotProduct (sqrtPi π) (sqrtPiScale π f)`. -/
theorem dotProduct_sqrtPi_sqrtPiScale (π : PMF V) (f : V → ℝ) :
    dotProduct (sqrtPi π) (sqrtPiScale π f) = ∑ x : V, (π x).toReal * f x := by
  simp only [dotProduct, sqrtPi, sqrtPiScale]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : Real.sqrt (π x).toReal * Real.sqrt (π x).toReal = (π x).toReal :=
    Real.mul_self_sqrt ENNReal.toReal_nonneg
  calc
    Real.sqrt (π x).toReal * (Real.sqrt (π x).toReal * f x)
        = (Real.sqrt (π x).toReal * Real.sqrt (π x).toReal) * f x := by ring
    _ = (π x).toReal * f x := by rw [hsq]

/-- `π`-zero-mean functions correspond to vectors orthogonal to `sqrtPi π`. -/
theorem sum_mul_eq_zero_iff_dotProduct_sqrtPi (π : PMF V) (f : V → ℝ) :
    ∑ x : V, (π x).toReal * f x = 0 ↔ dotProduct (sqrtPi π) (sqrtPiScale π f) = 0 := by
  rw [dotProduct_sqrtPi_sqrtPiScale]

/-- Vectors orthogonal to `sqrtPi π` unscale to `π`-zero-mean functions. -/
theorem sum_mul_sqrtPiUnscale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    ∑ x : V, (π x).toReal * sqrtPiUnscale π v x = 0 ↔ dotProduct (sqrtPi π) v = 0 := by
  rw [sum_mul_eq_zero_iff_dotProduct_sqrtPi, sqrtPiScale_sqrtPiUnscale hpos]

omit [Fintype V] in
/-- Entrywise reversible similarity formula for the discriminant matrix:
`D(P)_{x,y} = √(π x) · P(x,y) · (√(π y))⁻¹`. -/
theorem discriminant_apply_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (x y : V) :
    discriminant P x y =
      Real.sqrt (π x).toReal * transitionMatrix P x y * (Real.sqrt (π y).toReal)⁻¹ := by
  rw [discriminant_apply, transitionMatrix_apply]
  have hpx : 0 < (π x).toReal := pmf_toReal_pos hpos x
  have hpy : 0 < (π y).toReal := pmf_toReal_pos hpos y
  have hdb_enn : π x * P x y = π y * P y x := hrev x y
  have hdb : (π x).toReal * (P x y).toReal = (π y).toReal * (P y x).toReal := by
    have h := congrArg ENNReal.toReal hdb_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have hpyx : (P y x).toReal = (π x).toReal * (P x y).toReal * (π y).toReal⁻¹ := by
    rw [hdb, mul_comm (π y).toReal, mul_inv_cancel_right₀ (ne_of_gt hpy)]
  have hprod :
      (P x y).toReal * (P y x).toReal =
        (Real.sqrt (π x).toReal * (P x y).toReal * (Real.sqrt (π y).toReal)⁻¹) ^ 2 := by
    rw [hpyx, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hpx), Real.sq_sqrt (le_of_lt hpy)]
    ring
  have hnn : 0 ≤ Real.sqrt (π x).toReal * (P x y).toReal * (Real.sqrt (π y).toReal)⁻¹ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [hprod, Real.sqrt_sq hnn]

/-- Matrix diagonal similarity between `discriminant P` and `transitionMatrix P` for a reversible
Markov chain with strictly positive stationary distribution `π`. -/
theorem discriminant_eq_conj_transitionMatrix [DecidableEq V] {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    discriminant P =
      Matrix.diagonal (fun x => Real.sqrt (π x).toReal) *
        transitionMatrix P *
        Matrix.diagonal (fun x => (Real.sqrt (π x).toReal)⁻¹) := by
  ext x y
  rw [discriminant_apply_of_isReversible hrev hpos]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

omit [Fintype V] in
/-- Unconditional lazy discriminant identity: for every Markov chain `P` (reversible or
not), `discriminant P.lazy = (1 / 2 : ℝ) • (1 + discriminant P)`. -/
theorem discriminant_lazy [DecidableEq V] (P : MarkovChain V) :
    discriminant P.lazy = (1 / 2 : ℝ) • (1 + discriminant P) := by
  ext x y
  simp only [discriminant_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul]
  have hxy_lazy : (P.lazy x y).toReal =
      2⁻¹ * (P x y).toReal + if y = x then (2⁻¹ : ℝ) else 0 := by
    simpa only [transitionMatrix_apply] using transitionMatrix_lazy_apply P x y
  have hyx_lazy : (P.lazy y x).toReal =
      2⁻¹ * (P y x).toReal + if x = y then (2⁻¹ : ℝ) else 0 := by
    simpa only [transitionMatrix_apply] using transitionMatrix_lazy_apply P y x
  by_cases hxy : x = y
  · subst hxy
    simp only [hxy_lazy, ↓reduceIte, Real.sqrt_mul_self ENNReal.toReal_nonneg]
    have hnn : 0 ≤ 2⁻¹ * (P x x).toReal + (2⁻¹ : ℝ) := by
      have hp : 0 ≤ (P x x).toReal := ENNReal.toReal_nonneg
      linarith
    rw [Real.sqrt_mul_self hnn]
    ring
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hxy_lazy, hyx_lazy, hxy, hyx, ↓reduceIte, add_zero, zero_add]
    have hprod :
        2⁻¹ * (P x y).toReal * (2⁻¹ * (P y x).toReal) =
          (2⁻¹ : ℝ) ^ 2 * ((P x y).toReal * (P y x).toReal) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring

/-- Intertwining identity: `discriminant P` acts on `sqrtPiScale π f` as `P.stepOp` on `f`. -/
theorem discriminant_mulVec_sqrtPiScale {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = sqrtPiScale π (P.stepOp f) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, sqrtPiScale, MarkovChain.stepOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [discriminant_apply_of_isReversible hrev hpos x y, transitionMatrix_apply]
  have hne : Real.sqrt (π y).toReal ≠ 0 := ne_of_gt (sqrtPi_pos hpos y)
  calc
    Real.sqrt (π x).toReal * (P x y).toReal * (Real.sqrt (π y).toReal)⁻¹ *
        (Real.sqrt (π y).toReal * f y)
        = Real.sqrt (π x).toReal * (P x y).toReal *
            ((Real.sqrt (π y).toReal)⁻¹ * Real.sqrt (π y).toReal) * f y := by ring
    _ = Real.sqrt (π x).toReal * (P x y).toReal * 1 * f y := by rw [inv_mul_cancel₀ hne]
    _ = Real.sqrt (π x).toReal * ((P x y).toReal * f y) := by ring

/-- Eigenpair equivalence (forward direction): `sqrtPiScale π f` is a `μ`-eigenvector of
`discriminant P` iff `f` is a `μ`-eigenfunction of `P.stepOp`. -/
theorem discriminant_mulVec_eq_iff_stepOp_eq {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) (μ : ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = μ • sqrtPiScale π f ↔ P.stepOp f = μ • f := by
  rw [discriminant_mulVec_sqrtPiScale hrev hpos]
  have hsmul : μ • sqrtPiScale π f = sqrtPiScale π (μ • f) := by
    funext x
    simp only [Pi.smul_apply, sqrtPiScale, smul_eq_mul]
    ring
  rw [hsmul]
  constructor
  · intro h
    have h' := congrArg (sqrtPiUnscale π) h
    rwa [sqrtPiUnscale_sqrtPiScale hpos, sqrtPiUnscale_sqrtPiScale hpos] at h'
  · intro h
    rw [h]

/-- Eigenpair equivalence (inverse direction): `v` is a `μ`-eigenvector of `discriminant P` iff
`sqrtPiUnscale π v` is a `μ`-eigenfunction of `P.stepOp`. -/
theorem discriminant_mulVec_eq_iff_stepOp_unscale_eq {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) (μ : ℝ) :
    (discriminant P).mulVec v = μ • v ↔
      P.stepOp (sqrtPiUnscale π v) = μ • sqrtPiUnscale π v := by
  have hv : v = sqrtPiScale π (sqrtPiUnscale π v) := (sqrtPiScale_sqrtPiUnscale hpos v).symm
  conv_lhs => rw [hv]
  exact discriminant_mulVec_eq_iff_stepOp_eq hrev hpos (sqrtPiUnscale π v) μ

/-- The stationary amplitude vector `sqrtPi π` is a `1`-eigenvector of `discriminant P`. -/
theorem discriminant_mulVec_sqrtPi {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    (discriminant P).mulVec (sqrtPi π) = sqrtPi π := by
  have h1 : sqrtPi π = sqrtPiScale π (fun _ => (1 : ℝ)) := by
    funext x
    simp [sqrtPi, sqrtPiScale]
  rw [h1, discriminant_mulVec_sqrtPiScale hrev hpos, MarkovChain.stepOp_const]

/-- Automatic orthogonality to `sqrtPi π`: by symmetry of `discriminant P`, every eigenvector `v`
with eigenvalue `μ ≠ 1` satisfies `dotProduct (sqrtPi π) v = 0`. -/
theorem dotProduct_sqrtPi_eq_zero_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hμ : μ ≠ 1) (heig : (discriminant P).mulVec v = μ • v) :
    dotProduct (sqrtPi π) v = 0 := by
  have hsymm :
      dotProduct ((discriminant P).mulVec (sqrtPi π)) v =
        dotProduct (sqrtPi π) ((discriminant P).mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, discriminant_transpose]
  rw [discriminant_mulVec_sqrtPi hrev hpos, heig, dotProduct_smul, smul_eq_mul] at hsymm
  have hfac : (1 - μ) * dotProduct (sqrtPi π) v = 0 := by linarith
  have hne : (1 : ℝ) - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  exact (mul_eq_zero.mp hfac).resolve_left hne

end ReversibleSimilarity

section SpectralTransfer

variable {V : Type*} [Fintype V]

private theorem sum_pi_mul_sq_pos {π : PMF V} (hpos : ∀ x, π x ≠ 0) {f : V → ℝ} (hf : f ≠ 0) :
    0 < ∑ x : V, (π x).toReal * f x ^ 2 := by
  have hex : ∃ x : V, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hterm : 0 < (π x₀).toReal * f x₀ ^ 2 :=
    mul_pos (pmf_toReal_pos hpos x₀) (sq_pos_of_ne_zero hx₀)
  exact Finset.sum_pos' (fun x _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    ⟨x₀, Finset.mem_univ x₀, hterm⟩

private theorem sum_pi_mul_stepOp_of_eigen {P : MarkovChain V} {π : PMF V}
    {f : V → ℝ} {μ : ℝ} (heig : P.stepOp f = μ • f) :
    ∑ x : V, (π x).toReal * f x * P.stepOp f x = μ * ∑ x : V, (π x).toReal * f x ^ 2 := by
  rw [heig, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ P.spectralContraction π`. -/
theorem abs_le_spectralContraction_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π := by
  let f : V → ℝ := sqrtPiUnscale π v
  have hf_ne : f ≠ 0 := fun h => hv ((sqrtPiUnscale_eq_zero_iff hpos v).mp h)
  have hf_mean : ∑ x : V, (π x).toReal * f x = 0 :=
    (sum_mul_sqrtPiUnscale_eq_zero_iff hpos v).mpr horth
  have hf_eig : P.stepOp f = μ • f :=
    (discriminant_mulVec_eq_iff_stepOp_unscale_eq hrev hpos v μ).mp heig
  have hbound := hrev.isStationary.abs_sum_mul_stepOp_le_spectralContraction hf_mean
  have hS : 0 < ∑ x : V, (π x).toReal * f x ^ 2 := sum_pi_mul_sq_pos hpos hf_ne
  rw [sum_pi_mul_stepOp_of_eigen hf_eig, abs_mul, abs_of_pos hS] at hbound
  exact le_of_mul_le_mul_right hbound hS

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ 1 - P.absSpectralGap π`. -/
theorem abs_le_one_sub_absSpectralGap_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ 1 - P.absSpectralGap π := by
  rw [MarkovChain.one_sub_absSpectralGap]
  exact abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hv horth heig

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`μ ≤ 1 - P.spectralGap π`. -/
theorem le_one_sub_spectralGap_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) :
    μ ≤ 1 - P.spectralGap π := by
  let f : V → ℝ := sqrtPiUnscale π v
  have hf_ne : f ≠ 0 := fun h => hv ((sqrtPiUnscale_eq_zero_iff hpos v).mp h)
  have hf_mean : ∑ x : V, (π x).toReal * f x = 0 :=
    (sum_mul_sqrtPiUnscale_eq_zero_iff hpos v).mpr horth
  have hf_eig : P.stepOp f = μ • f :=
    (discriminant_mulVec_eq_iff_stepOp_unscale_eq hrev hpos v μ).mp heig
  have hS : 0 < ∑ x : V, (π x).toReal * f x ^ 2 := sum_pi_mul_sq_pos hpos hf_ne
  have hgap := P.spectralGap_mul_le_dirichletForm π f
  rw [hf_mean] at hgap
  simp only [sub_zero] at hgap
  rw [hrev.dirichletForm_eq_sub f, sum_pi_mul_stepOp_of_eigen hf_eig] at hgap
  have hmul : P.spectralGap π * ∑ x : V, (π x).toReal * f x ^ 2 ≤
      (1 - μ) * ∑ x : V, (π x).toReal * f x ^ 2 := by
    linarith
  have hle : P.spectralGap π ≤ 1 - μ := le_of_mul_le_mul_right hmul hS
  linarith

/-- Unconditional positivity of lazy discriminant eigenvalues: for every finite Markov chain `P`
(reversible or not), every real eigenvalue `μ` of `discriminant P.lazy` satisfies `0 ≤ μ`. -/
theorem nonneg_of_discriminant_lazy_eigenvalue {P : MarkovChain V}
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : (discriminant P.lazy).mulVec v = μ • v) :
    0 ≤ μ := by
  classical
  have heig' : (discriminant P).mulVec v = (2 * μ - 1) • v := by
    rw [discriminant_lazy, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at heig
    ext x
    have hx := congrFun heig x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linarith only [hx]
  have habs : |2 * μ - 1| ≤ 1 := discriminant_eigenvalue_abs_le_one hv heig'
  linarith only [(abs_le.mp habs).1]

/-- Every real eigenvalue `μ` of `discriminant P.lazy` on `(sqrtPi π)⊥` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2`. -/
theorem le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P.lazy).mulVec v = μ • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 := by
  refine ⟨nonneg_of_discriminant_lazy_eigenvalue hv heig, ?_⟩
  have hle := le_one_sub_spectralGap_of_discriminant_eigenvalue hrev.lazy hpos hv horth heig
  rwa [MarkovChain.spectralGap_lazy] at hle

/-- Every real eigenvalue `μ` of `discriminant P.lazy` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ 1 - P.spectralGap π / 2`. -/
theorem abs_le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P.lazy).mulVec v = μ • v) :
    |μ| ≤ 1 - P.spectralGap π / 2 := by
  obtain ⟨h0, h1⟩ :=
    le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv horth heig
  rwa [abs_of_nonneg h0]

/-- Exact attainment of the top nontrivial discriminant eigenvalue `1 - P.spectralGap π` on any
nontrivial state space. -/
theorem exists_discriminant_eigenvector_eq_one_sub_spectralGap [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ v : V → ℝ,
      v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
        (discriminant P).mulVec v = (1 - P.spectralGap π) • v := by
  obtain ⟨f, hf_ne, hf_mean, hf_eig⟩ := hrev.exists_eigenfunction_eq_one_sub_spectralGap hpos
  refine ⟨sqrtPiScale π f, ?_, ?_, ?_⟩
  · exact fun h => hf_ne ((sqrtPiScale_eq_zero_iff hpos f).mp h)
  · exact (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean
  · exact (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f (1 - P.spectralGap π)).mpr hf_eig

/-- Exact attainment of the maximum-modulus nontrivial discriminant eigenvalue
`|μ| = P.spectralContraction π` on any nontrivial state space. -/
theorem exists_discriminant_eigenvector_abs_eq_spectralContraction [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ (v : V → ℝ) (μ : ℝ),
      v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
        (discriminant P).mulVec v = μ • v ∧ |μ| = P.spectralContraction π := by
  obtain ⟨f, μ, hf_ne, hf_mean, hf_eig, hμ⟩ :=
    hrev.exists_eigenfunction_abs_eq_spectralContraction hpos
  refine ⟨sqrtPiScale π f, μ, ?_, ?_, ?_, hμ⟩
  · exact fun h => hf_ne ((sqrtPiScale_eq_zero_iff hpos f).mp h)
  · exact (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean
  · exact (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f μ).mpr hf_eig

/-- Every real eigenvalue `μ ≠ 1` of `discriminant P` automatically satisfies
`|μ| ≤ P.spectralContraction π = 1 - P.absSpectralGap π` and `μ ≤ 1 - P.spectralGap π`. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧
      |μ| ≤ 1 - P.absSpectralGap π ∧
      μ ≤ 1 - P.spectralGap π := by
  have horth : dotProduct (sqrtPi π) v = 0 :=
    dotProduct_sqrtPi_eq_zero_of_ne_one hrev hpos hμ heig
  exact ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hv horth heig,
    abs_le_one_sub_absSpectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig,
    le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig⟩

/-- Every strict-interior eigenvalue `|μ| < 1` of `discriminant P` (as produced by
`szegedyStep_spectrum_exhaustive` / `szegedyWalk_spectrum_exhaustive`) automatically satisfies
`|μ| ≤ P.spectralContraction π = 1 - P.absSpectralGap π` and `μ ≤ 1 - P.spectralGap π`. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : |μ| < 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧
      |μ| ≤ 1 - P.absSpectralGap π ∧
      μ ≤ 1 - P.spectralGap π :=
  spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos hv
    (ne_of_lt (abs_lt.mp hμ).2) heig

/-- Every real eigenvalue `μ ≠ 1` of `discriminant P.lazy` automatically satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2` and `|μ| ≤ 1 - P.spectralGap π / 2`. -/
theorem lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P.lazy).mulVec v = μ • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 ∧ |μ| ≤ 1 - P.spectralGap π / 2 := by
  have horth : dotProduct (sqrtPi π) v = 0 :=
    dotProduct_sqrtPi_eq_zero_of_ne_one hrev.lazy hpos hμ heig
  obtain ⟨h0, h1⟩ :=
    le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv horth heig
  exact ⟨h0, h1, by rwa [abs_of_nonneg h0]⟩

/-- Exact attainment of the top nontrivial lazy discriminant eigenvalue `1 - P.spectralGap π / 2`
on any nontrivial state space. -/
theorem exists_discriminant_lazy_eigenvector_eq_one_sub_spectralGap_div_two [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ v : V → ℝ,
      v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
        (discriminant P.lazy).mulVec v = (1 - P.spectralGap π / 2) • v := by
  obtain ⟨v, hv, horth, heig⟩ :=
    exists_discriminant_eigenvector_eq_one_sub_spectralGap hrev.lazy hpos
  rw [MarkovChain.spectralGap_lazy] at heig
  exact ⟨v, hv, horth, heig⟩

end SpectralTransfer

section ComplexLifts

variable {V : Type*} [Fintype V]

/-- The complexified stationary vector `fun x => (sqrtPi π x : ℂ)` is a `1`-eigenvector of
`discriminantC P`. -/
theorem discriminantC_mulVec_sqrtPi {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    (discriminantC P).mulVec (fun x => (sqrtPi π x : ℂ)) = fun x => (sqrtPi π x : ℂ) := by
  rw [discriminantC_mulVec_ofReal, discriminant_mulVec_sqrtPi hrev hpos]

/-- Taking real parts of a real-eigenvalue equation for `discriminantC P` yields a real
eigenvector of `discriminant P`. -/
theorem discriminant_mulVec_re_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).re) = μ • (fun x => (v x).re) := by
  funext x
  have hx := congrArg Complex.re (congrFun heig x)
  simpa only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply, Pi.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using hx

/-- Taking imaginary parts of a real-eigenvalue equation for `discriminantC P` yields a real
eigenvector of `discriminant P`. -/
theorem discriminant_mulVec_im_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).im) = μ • (fun x => (v x).im) := by
  funext x
  have hx := congrArg Complex.im (congrFun heig x)
  simpa only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply, Pi.smul_apply,
    smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] using hx

private theorem exists_real_part_eigenvector_of_discriminantC {P : MarkovChain V} {π : PMF V}
    {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ∃ w : V → ℝ, w ≠ 0 ∧ dotProduct (sqrtPi π) w = 0 ∧ (discriminant P).mulVec w = μ • w := by
  have hre_orth : dotProduct (sqrtPi π) (fun x => (v x).re) = 0 := by
    have h := congrArg Complex.re horth
    simpa only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] using h
  have him_orth : dotProduct (sqrtPi π) (fun x => (v x).im) = 0 := by
    have h := congrArg Complex.im horth
    simpa only [dotProduct, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] using h
  by_cases hre : (fun x => (v x).re) ≠ 0
  · exact ⟨fun x => (v x).re, hre, hre_orth, discriminant_mulVec_re_of_discriminantC heig⟩
  · push Not at hre
    have him : (fun x => (v x).im) ≠ 0 := by
      intro him0
      apply hv
      funext x
      apply Complex.ext
      · exact congrFun hre x
      · exact congrFun him0 x
    exact ⟨fun x => (v x).im, him, him_orth, discriminant_mulVec_im_of_discriminantC heig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ P.spectralContraction π` and `μ ≤ 1 - P.spectralGap π`. -/
theorem spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    |μ| ≤ P.spectralContraction π ∧ μ ≤ 1 - P.spectralGap π := by
  obtain ⟨w, hw, hw_orth, hw_eig⟩ :=
    exists_real_part_eigenvector_of_discriminantC hv horth heig
  exact ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig,
    le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P.lazy` on `(sqrtPi π)⊥` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2`. -/
theorem lazy_spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P.lazy).mulVec v = (μ : ℂ) • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 := by
  obtain ⟨w, hw, hw_orth, hw_eig⟩ :=
    exists_real_part_eigenvector_of_discriminantC hv horth heig
  exact le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hw hw_orth hw_eig

end ComplexLifts

section RandomWalkBridge

variable {V : Type*} [Fintype V]

/-- For a nonempty simple graph `G` with no isolated vertices (`∀ v, 0 < G.degree v`), the
canonical degree-weighted stationary distribution `degreeStationary G hG` has full support. -/
theorem degreeStationary_ne_zero_of_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (v : V) :
    MarkovChain.degreeStationary G hG v ≠ 0 := by
  rw [MarkovChain.degreeStationary_apply]
  have hnum : ((G.degree v : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v))
  have hden : (2 : ENNReal) * (G.edgeFinset.card : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)
  exact ENNReal.div_ne_zero.mpr ⟨hnum, hden⟩

/-- Explicit entry formula for the discriminant matrix of a simple-graph random walk with no
isolated vertices: `D(randomWalk G)_{x,y} = 1 / √(deg x · deg y)` for adjacent `x, y` and `0`
otherwise. -/
theorem discriminant_randomWalk_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x y : V) :
    discriminant (MarkovChain.randomWalk G) x y =
      if G.Adj x y then (Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)))⁻¹ else 0 := by
  rw [discriminant_apply, MarkovChain.randomWalk_apply (hdeg x) y,
    MarkovChain.randomWalk_apply (hdeg y) x]
  by_cases hxy : G.Adj x y
  · have hyx : G.Adj y x := hxy.symm
    simp only [hxy, hyx, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← mul_inv, Real.sqrt_inv]
  · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
    simp only [hxy, hyx, ↓reduceIte, ENNReal.toReal_zero, mul_zero, Real.sqrt_zero]

/-- Spectral-gap and contraction bounds for the discriminant of `MarkovChain.randomWalk G` on any
nonempty graph with no isolated vertices. -/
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

end RandomWalkBridge

/-! ### End-to-End Reversible Markov-Chain Phase-Gap Amplification -/

section ReversibleAmplification

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem two_mul_sqrt_div_two (x : ℝ) :
    2 * Real.sqrt (x / 2) = Real.sqrt (2 * x) := by
  calc 2 * Real.sqrt (x / 2)
      = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (x / 2) := by
        rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt ((2 : ℝ) ^ 2 * (x / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 * x) := by
        congr 1
        ring

/-- End-to-end one-sided single-step Szegedy quadratic phase-gap amplification for a reversible
Markov chain `P` with full-support stationary distribution `π`: every eigenvalue `lam ≠ 1` of
`szegedyStep P` (including `lam = -1`) satisfies `√(2 · P.spectralGap π) ≤ |lam.arg|` and
`√(2 · P.spectralGap π) ≤ ‖lam - 1‖`. -/
theorem szegedyStep_phase_gap_ge_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * P.spectralGap π) ≤ |lam.arg| ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ := by
  refine szegedyStep_phase_gap_ge P (P.spectralGap_nonneg π) hrev.spectralGap_le_two ?_
    hψ heig hne1
  intro μ v hv hveig hlt
  obtain ⟨_, _, hgap⟩ :=
    spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig
  exact hgap

/-- End-to-end two-sided single-step Szegedy quadratic phase-gap amplification for a reversible
Markov chain `P` with full-support stationary distribution `π`: every eigenvalue `lam ∉ {1, -1}`
of `szegedyStep P` stays bounded away from both `+1` and `-1` by `√(2 · P.absSpectralGap π)`. -/
theorem szegedyStep_phase_gap_ge_of_absSpectralGap_of_isReversible {P : MarkovChain V}
    {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1)
    (hne_neg1 : lam ≠ -1) :
    Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      |lam.arg| ≤ Real.pi - Real.sqrt (2 * P.absSpectralGap π) ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ ‖lam + 1‖ := by
  refine szegedyStep_phase_gap_ge_of_abs_le P hrev.isStationary.absSpectralGap_nonneg ?_
    hψ heig hne1 hne_neg1
  intro μ v hv hveig hlt
  obtain ⟨_, habs, _⟩ :=
    spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig
  exact habs

/-- End-to-end two-step Szegedy walk quadratic phase-gap amplification for a reversible Markov
chain `P` with full-support stationary distribution `π`: every eigenvalue `lam ≠ 1` of
`szegedyWalk P` satisfies `2√(2 · P.absSpectralGap π) ≤ |lam.arg|`,
`2√(P.absSpectralGap π * (2 - P.absSpectralGap π)) ≤ ‖lam - 1‖`, and
`2√(P.absSpectralGap π) ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_phase_gap_ge_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      2 * Real.sqrt (P.absSpectralGap π * (2 - P.absSpectralGap π)) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt (P.absSpectralGap π) ≤ ‖lam - 1‖ := by
  refine szegedyWalk_phase_gap_ge P hrev.isStationary.absSpectralGap_nonneg ?_ hψ heig hne1
  intro μ v hv hveig hlt
  obtain ⟨_, habs, _⟩ :=
    spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig
  exact habs

/-- End-to-end lazy single-step Szegedy quadratic phase-gap amplification for a reversible
Markov chain `P`: every eigenvalue `lam ≠ 1` of `szegedyStep P.lazy` satisfies
`√(P.spectralGap π) ≤ |lam.arg|` and `√(P.spectralGap π) ≤ ‖lam - 1‖`. -/
theorem szegedyStep_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧
      Real.sqrt (P.spectralGap π) ≤ ‖lam - 1‖ := by
  have hmain := szegedyStep_phase_gap_ge_of_isReversible hrev.lazy hpos hψ heig hne1
  rw [MarkovChain.spectralGap_lazy] at hmain
  have hmul : 2 * (P.spectralGap π / 2) = P.spectralGap π := by ring
  rwa [hmul] at hmain

/-- End-to-end lazy two-step Szegedy walk quadratic phase-gap amplification for a reversible
Markov chain `P`: using only the one-sided spectral gap `P.spectralGap π` (even on bipartite
chains where `P.absSpectralGap π = 0`), every eigenvalue `lam ≠ 1` of `szegedyWalk P.lazy`
satisfies `2√(P.spectralGap π) ≤ |lam.arg|`,
`2√((P.spectralGap π / 2)(2 - P.spectralGap π / 2)) ≤ ‖lam - 1‖`, and
`√(2 · P.spectralGap π) ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧
      2 * Real.sqrt ((P.spectralGap π / 2) * (2 - P.spectralGap π / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ := by
  have hδ : 0 ≤ P.spectralGap π / 2 := div_nonneg (P.spectralGap_nonneg π) (by norm_num)
  have hmain := szegedyWalk_phase_gap_ge_of_nonneg P.lazy hδ ?_ hψ heig hne1
  · obtain ⟨harg, hsharp, hchord⟩ := hmain
    have hmul : 2 * (P.spectralGap π / 2) = P.spectralGap π := by ring
    rw [hmul] at harg
    rw [two_mul_sqrt_div_two (P.spectralGap π)] at hchord
    exact ⟨harg, hsharp, hchord⟩
  · intro μ v hv hveig hlt
    have hne : μ ≠ 1 := ne_of_lt (abs_lt.mp hlt).2
    obtain ⟨h0, hle, _⟩ :=
      lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos hv hne hveig
    exact ⟨h0, hle⟩

end ReversibleAmplification

/-! ### Simple-Graph Random-Walk and Cheeger Conductance Amplification -/

section RandomWalkAmplification

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem nontrivial_of_simpleGraph_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) :
    Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  apply hG
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  rw [Subsingleton.elim u v]
  exact G.loopless.irrefl v

omit [DecidableEq V] in
private theorem two_mul_edgeFinset_card_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
  have hne : G.edgeFinset.Nonempty := SimpleGraph.edgeFinset_nonempty.mpr hG
  have hcard : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  linarith

omit [DecidableEq V] in
private theorem degreeStationary_toReal_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (v : V) :
    (MarkovChain.degreeStationary G hG v).toReal =
      (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [MarkovChain.degreeStationary_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]

omit [DecidableEq V] in
private theorem degreeStationary_mul_randomWalk_toReal {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (x y : V) :
    (MarkovChain.degreeStationary G hG x).toReal * (MarkovChain.randomWalk G x y).toReal =
      if G.Adj x y then 1 / (2 * (G.edgeFinset.card : ℝ)) else 0 := by
  rw [degreeStationary_toReal_eq hG x, MarkovChain.randomWalk_apply (hdeg x) y]
  by_cases hxy : G.Adj x y
  · have hdx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg x))
    simp only [hxy, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hdx]
  · simp only [hxy, ↓reduceIte, ENNReal.toReal_zero, mul_zero]

/-- Exact identification between the Markov-chain Dirichlet form of `MarkovChain.randomWalk G`
(with respect to `degreeStationary G hG`) and the normalized graph Laplacian quadratic form
`(f ⬝ᵥ (G.lapMatrix ℝ).mulVec f) / (2 * |E(G)|)`. -/
theorem dirichletForm_randomWalk_eq_lapMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    (MarkovChain.randomWalk G).dirichletForm (MarkovChain.degreeStationary G hG) f =
      (f ⬝ᵥ (G.lapMatrix ℝ).mulVec f) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [(MarkovChain.isReversible_randomWalk hG).dirichletForm_eq_sub f]
  have h1 :
      ∑ x : V, (MarkovChain.degreeStationary G hG x).toReal * f x ^ 2 =
        (∑ x : V, (G.degree x : ℝ) * f x ^ 2) / (2 * (G.edgeFinset.card : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [degreeStationary_toReal_eq hG x]
    ring
  have h2 :
      ∑ x : V, (MarkovChain.degreeStationary G hG x).toReal * f x *
          (MarkovChain.randomWalk G).stepOp f x =
        (∑ x : V, f x * ∑ y ∈ G.neighborFinset x, f y) / (2 * (G.edgeFinset.card : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MarkovChain.stepOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    have hsum :
        ∑ y : V,
            (MarkovChain.degreeStationary G hG x).toReal * f x *
              ((MarkovChain.randomWalk G x y).toReal * f y) =
          ∑ y : V, if y ∈ G.neighborFinset x then
              f x * f y / (2 * (G.edgeFinset.card : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hmul :
          (MarkovChain.degreeStationary G hG x).toReal * f x *
              ((MarkovChain.randomWalk G x y).toReal * f y) =
            ((MarkovChain.degreeStationary G hG x).toReal *
              (MarkovChain.randomWalk G x y).toReal) * (f x * f y) := by ring
      rw [hmul, degreeStationary_mul_randomWalk_toReal hG hdeg x y]
      simp only [SimpleGraph.mem_neighborFinset]
      split_ifs
      · ring
      · exact zero_mul _
    rw [hsum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun y _ => rfl
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlap :
      f ⬝ᵥ (G.lapMatrix ℝ).mulVec f =
        (∑ x : V, (G.degree x : ℝ) * f x ^ 2) -
          (∑ x : V, f x * ∑ y ∈ G.neighborFinset x, f y) := by
    rw [← Finset.sum_sub_distrib]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [SimpleGraph.lapMatrix_mulVec_apply]
    ring
  rw [h1, h2, hlap, sub_div]

/-- Exact identification of the Markov-chain spectral gap of `MarkovChain.randomWalk G` with the
Cheeger normalized graph spectral gap `G.normSpectralGap` for every nonempty graph with no
isolated vertices. -/
theorem spectralGap_randomWalk_eq_normSpectralGap {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) :
    (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) =
      G.normSpectralGap := by
  have : Nontrivial V := nontrivial_of_simpleGraph_ne_bot hG
  have hpos : ∀ v : V, MarkovChain.degreeStationary G hG v ≠ 0 :=
    degreeStationary_ne_zero_of_degree_pos hG hdeg
  have hE : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := two_mul_edgeFinset_card_pos hG
  have hE_ne : (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := ne_of_gt hE
  have hdeg_sum : ∀ g : V → ℝ,
      ∑ v : V, (MarkovChain.degreeStationary G hG v).toReal * g v =
        (∑ v : V, g v * (G.degree v : ℝ)) / (2 * (G.edgeFinset.card : ℝ)) := fun g => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degreeStationary_toReal_eq hG v]
    ring
  have hmean_iff : ∀ f : V → ℝ,
      (∑ v : V, (MarkovChain.degreeStationary G hG v).toReal * f v = 0) ↔
        (∑ v : V, f v * (G.degree v : ℝ) = 0) := fun f => by
    rw [hdeg_sum f, div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right hE_ne, Or.inl⟩
  have hvar_eq : ∀ f : V → ℝ,
      ∑ v : V, (MarkovChain.degreeStationary G hG v).toReal * f v ^ 2 =
        (∑ v : V, f v ^ 2 * (G.degree v : ℝ)) / (2 * (G.edgeFinset.card : ℝ)) :=
    fun f => hdeg_sum (fun v => f v ^ 2)
  apply le_antisymm
  · rw [SimpleGraph.le_normSpectralGap_iff G hG]
    intro f hf_mean hf_pos
    have hf_mean' : ∑ v : V, (MarkovChain.degreeStationary G hG v).toReal * f v = 0 :=
      (hmean_iff f).mpr hf_mean
    have hineq :=
      (MarkovChain.le_spectralGap_iff (P := MarkovChain.randomWalk G) hpos).mp le_rfl f hf_mean'
    rw [hvar_eq, dirichletForm_randomWalk_eq_lapMatrix hG hdeg] at hineq
    have hmul :
        (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) *
            ∑ v : V, f v ^ 2 * (G.degree v : ℝ) ≤
          f ⬝ᵥ (G.lapMatrix ℝ).mulVec f := by
      have hdiv :
          ((MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) *
              ∑ v : V, f v ^ 2 * (G.degree v : ℝ)) / (2 * (G.edgeFinset.card : ℝ)) ≤
            (f ⬝ᵥ (G.lapMatrix ℝ).mulVec f) / (2 * (G.edgeFinset.card : ℝ)) := by
        simpa only [mul_div_assoc] using hineq
      exact (div_le_div_iff_of_pos_right hE).mp hdiv
    rw [SimpleGraph.normRayleigh_def]
    exact (le_div_iff₀ hf_pos).mpr hmul
  · rw [MarkovChain.le_spectralGap_iff hpos]
    intro f hf_mean
    have hf_mean' : ∑ v : V, f v * (G.degree v : ℝ) = 0 := (hmean_iff f).mp hf_mean
    have hdenom_nonneg : 0 ≤ ∑ v : V, f v ^ 2 * (G.degree v : ℝ) :=
      Finset.sum_nonneg fun v _ => by positivity
    rcases hdenom_nonneg.eq_or_lt with hzero | hpos_var
    · rw [hvar_eq, ← hzero, zero_div, mul_zero]
      exact MarkovChain.dirichletForm_nonneg _ _ _
    · have hray : G.normSpectralGap ≤ G.normRayleigh f :=
        G.normSpectralGap_le_normRayleigh hf_mean' hpos_var
      rw [SimpleGraph.normRayleigh_def] at hray
      have hmul : G.normSpectralGap * ∑ v : V, f v ^ 2 * (G.degree v : ℝ) ≤
          f ⬝ᵥ (G.lapMatrix ℝ).mulVec f := (le_div_iff₀ hpos_var).mp hray
      rw [hvar_eq, dirichletForm_randomWalk_eq_lapMatrix hG hdeg, ← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hE).mpr hmul

/-- Single-step Szegedy quadratic phase-gap amplification for the simple random walk on any
nonempty graph `G` with no isolated vertices, in terms of `randomWalk G`'s spectral gap. -/
theorem szegedyStep_phase_gap_ge_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (MarkovChain.randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt
        (2 * (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG)) ≤
        |lam.arg| ∧
      Real.sqrt
        (2 * (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG)) ≤
        ‖lam - 1‖ :=
  szegedyStep_phase_gap_ge_of_isReversible (MarkovChain.isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Two-step Szegedy walk quadratic phase-gap amplification for the simple random walk on any
nonempty graph `G` with no isolated vertices, in terms of `randomWalk G`'s absolute spectral
gap. -/
theorem szegedyWalk_phase_gap_ge_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (MarkovChain.randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt
        (2 * (MarkovChain.randomWalk G).absSpectralGap (MarkovChain.degreeStationary G hG)) ≤
        |lam.arg| ∧
      2 * Real.sqrt
        ((MarkovChain.randomWalk G).absSpectralGap (MarkovChain.degreeStationary G hG) *
          (2 - (MarkovChain.randomWalk G).absSpectralGap (MarkovChain.degreeStationary G hG))) ≤
        ‖lam - 1‖ ∧
      2 * Real.sqrt
        ((MarkovChain.randomWalk G).absSpectralGap (MarkovChain.degreeStationary G hG)) ≤
        ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge_of_isReversible (MarkovChain.isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Lazy two-step Szegedy walk quadratic phase-gap amplification for
`(MarkovChain.randomWalk G).lazy` on any nonempty graph `G` with no isolated vertices
(valid even on bipartite graphs). -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (MarkovChain.randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt
        ((MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG)) ≤
        |lam.arg| ∧
      2 * Real.sqrt
        (((MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) / 2) *
          (2 - (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) / 2)) ≤
        ‖lam - 1‖ ∧
      Real.sqrt
        (2 * (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG)) ≤
        ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge_lazy_of_isReversible (MarkovChain.isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Single-step Szegedy quadratic phase-gap amplification for `MarkovChain.randomWalk G` stated
directly in terms of `G.normSpectralGap`. -/
theorem szegedyStep_phase_gap_ge_randomWalk_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (MarkovChain.randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * G.normSpectralGap) ≤ |lam.arg| ∧
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ := by
  rw [← spectralGap_randomWalk_eq_normSpectralGap hG hdeg]
  exact szegedyStep_phase_gap_ge_randomWalk hG hdeg hψ heig hne1

/-- Lazy two-step Szegedy walk quadratic phase-gap amplification for
`(MarkovChain.randomWalk G).lazy` stated directly in terms of `G.normSpectralGap`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (MarkovChain.randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt G.normSpectralGap ≤ |lam.arg| ∧
      2 * Real.sqrt ((G.normSpectralGap / 2) * (2 - G.normSpectralGap / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ := by
  rw [← spectralGap_randomWalk_eq_normSpectralGap hG hdeg]
  exact szegedyWalk_phase_gap_ge_lazy_randomWalk hG hdeg hψ heig hne1

/-- Cheeger-to-Szegedy single-step amplification: every nontrivial eigenvalue `lam ≠ 1` of
`szegedyStep (MarkovChain.randomWalk G)` has phase gap and chordal gap linear in the graph
conductance `G.conductance` (quadratic speedup over Cheeger's `G.conductance² / 2` classical
spectral-gap bound). -/
theorem szegedyStep_phase_gap_ge_randomWalk_conductance {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (MarkovChain.randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ := by
  obtain ⟨harg, hchord⟩ :=
    szegedyStep_phase_gap_ge_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  have hcheeg : G.conductance ^ 2 ≤ 2 * G.normSpectralGap := by
    linarith [G.conductance_sq_div_two_le_normSpectralGap]
  have hcond : G.conductance ≤ Real.sqrt (2 * G.normSpectralGap) := by
    calc G.conductance
        = Real.sqrt (G.conductance ^ 2) := (Real.sqrt_sq G.conductance_nonneg).symm
      _ ≤ Real.sqrt (2 * G.normSpectralGap) := Real.sqrt_le_sqrt hcheeg
  exact ⟨hcond.trans harg, hcond.trans hchord⟩

/-- Cheeger-to-Szegedy lazy two-step amplification: every nontrivial eigenvalue `lam ≠ 1` of
`szegedyWalk (MarkovChain.randomWalk G).lazy` satisfies `√2 · G.conductance ≤ |lam.arg|` and
`G.conductance ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_conductance {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (MarkovChain.randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt 2 * G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ := by
  obtain ⟨harg, _, hchord⟩ :=
    szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  have hcheeg : G.conductance ^ 2 / 2 ≤ G.normSpectralGap :=
    G.conductance_sq_div_two_le_normSpectralGap
  have hcond_arg : Real.sqrt 2 * G.conductance ≤ 2 * Real.sqrt G.normSpectralGap := by
    have hmul : 2 * Real.sqrt (G.conductance ^ 2 / 2) = Real.sqrt 2 * G.conductance := by
      rw [two_mul_sqrt_div_two (G.conductance ^ 2), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq G.conductance_nonneg]
    calc Real.sqrt 2 * G.conductance
        = 2 * Real.sqrt (G.conductance ^ 2 / 2) := hmul.symm
      _ ≤ 2 * Real.sqrt G.normSpectralGap :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcheeg) (by norm_num)
  have hcond_chord : G.conductance ≤ Real.sqrt (2 * G.normSpectralGap) := by
    calc G.conductance
        = Real.sqrt (G.conductance ^ 2) := (Real.sqrt_sq G.conductance_nonneg).symm
      _ ≤ Real.sqrt (2 * G.normSpectralGap) := Real.sqrt_le_sqrt (by linarith)
  exact ⟨hcond_arg.trans harg, hcond_chord.trans hchord⟩

end RandomWalkAmplification

/-! ## Section 9: Tightness and Asymptotic Quadratic Separation -/

/-! ### Private Parametric Two-State Symmetric Chain Family -/

section PrivateTwoStateFamily

private noncomputable def quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain Bool where
  step b := PMF.ofFintype
    (fun b' => ENNReal.ofReal (if b = b' then 1 - p else p))
    (by
      cases b <;> simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false,
        Bool.false_eq_true]
      · rw [← ENNReal.ofReal_add hp0 (by linarith)]
        simp
      · rw [← ENNReal.ofReal_add (by linarith) hp0]
        simp)

private def quadSepAltVec : Bool → ℝ := fun b => if b then 1 else -1

private theorem quadSepChain_apply_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    ((quadSepChain p hp0 hp1) b b).toReal = 1 - p := by
  dsimp only [quadSepChain]
  simp only [PMF.ofFintype_apply, ↓reduceIte]
  exact ENNReal.toReal_ofReal (by linarith)

private theorem quadSepChain_apply_ne (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {b b' : Bool} (h : b ≠ b') :
    ((quadSepChain p hp0 hp1) b b').toReal = p := by
  dsimp only [quadSepChain]
  simp only [PMF.ofFintype_apply, h, ↓reduceIte]
  exact ENNReal.toReal_ofReal hp0

private theorem quadSepChain_symm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b b' : Bool) :
    (quadSepChain p hp0 hp1) b b' = (quadSepChain p hp0 hp1) b' b := by
  dsimp only [quadSepChain]
  simp only [PMF.ofFintype_apply]
  by_cases h : b = b'
  · subst h
    rfl
  · have h' : b' ≠ b := Ne.symm h
    simp [h, h']

private theorem isReversible_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).IsReversible (PMF.uniformOfFintype Bool) := by
  intro x y
  simp only [PMF.uniformOfFintype_apply]
  rw [quadSepChain_symm]

private theorem uniformBool_ne_zero (b : Bool) : PMF.uniformOfFintype Bool b ≠ 0 := by
  simp [PMF.uniformOfFintype_apply]

private theorem uniformBool_toReal (b : Bool) :
    ((PMF.uniformOfFintype Bool) b).toReal = 1 / 2 := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

private theorem discriminant_quadSepChain_diag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    discriminant (quadSepChain p hp0 hp1) b b = 1 - p := by
  simp only [discriminant, Matrix.of_apply, quadSepChain_apply_eq]
  exact Real.sqrt_mul_self (by linarith)

private theorem discriminant_quadSepChain_offDiag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {b b' : Bool} (h : b ≠ b') :
    discriminant (quadSepChain p hp0 hp1) b b' = p := by
  simp only [discriminant, Matrix.of_apply, quadSepChain_apply_ne p hp0 hp1 h,
    quadSepChain_apply_ne p hp0 hp1 h.symm]
  exact Real.sqrt_mul_self hp0

private theorem discriminant_quadSepChain_mulVec_alt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (discriminant (quadSepChain p hp0 hp1)).mulVec quadSepAltVec =
      (1 - 2 * p) • quadSepAltVec := by
  ext b
  cases b <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
      quadSepAltVec, ↓reduceIte, Bool.false_eq_true,
      discriminant_quadSepChain_diag,
      discriminant_quadSepChain_offDiag p hp0 hp1 Bool.false_ne_true.symm,
      discriminant_quadSepChain_offDiag p hp0 hp1 Bool.false_ne_true] <;>
    ring

private theorem spectralContraction_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralContraction (PMF.uniformOfFintype Bool) = |1 - 2 * p| := by
  set P := quadSepChain p hp0 hp1
  set π := PMF.uniformOfFintype Bool
  have hstat : P.IsStationary π := (isReversible_quadSepChain p hp0 hp1).isStationary
  apply le_antisymm
  · rw [hstat.spectralContraction_le_iff (abs_nonneg _)]
    intro f hf
    have hmean : f false = -f true := by
      simp only [π, Fintype.sum_bool, uniformBool_toReal] at hf
      linarith only [hf]
    have hstep_t : MarkovChain.stepOp P f true = (1 - 2 * p) * f true := by
      rw [MarkovChain.stepOp_apply, Fintype.sum_bool,
        quadSepChain_apply_eq, quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true.symm, hmean]
      ring
    have hstep_f : MarkovChain.stepOp P f false = -(1 - 2 * p) * f true := by
      rw [MarkovChain.stepOp_apply, Fintype.sum_bool,
        quadSepChain_apply_eq, quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true, hmean]
      ring
    simp only [π, Fintype.sum_bool, uniformBool_toReal, hstep_t, hstep_f, hmean, sq_abs]
    exact le_of_eq (by ring)
  · have hmean : ∑ x : Bool, (π x).toReal * quadSepAltVec x = 0 := by
      simp only [π, Fintype.sum_bool, uniformBool_toReal, quadSepAltVec, ↓reduceIte,
        Bool.false_eq_true]
      ring
    have hbound := hstat.abs_sum_mul_stepOp_le_spectralContraction hmean
    have hstep_t : MarkovChain.stepOp P quadSepAltVec true = 1 - 2 * p := by
      rw [MarkovChain.stepOp_apply, Fintype.sum_bool,
        quadSepChain_apply_eq, quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true.symm]
      simp only [quadSepAltVec, ↓reduceIte, Bool.false_eq_true]
      ring
    have hstep_f : MarkovChain.stepOp P quadSepAltVec false = -(1 - 2 * p) := by
      rw [MarkovChain.stepOp_apply, Fintype.sum_bool,
        quadSepChain_apply_eq, quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true]
      simp only [quadSepAltVec, ↓reduceIte, Bool.false_eq_true]
      ring
    have hlhs :
        ∑ x : Bool, (π x).toReal * quadSepAltVec x * MarkovChain.stepOp P quadSepAltVec x =
          1 - 2 * p := by
      simp only [π, Fintype.sum_bool, uniformBool_toReal, hstep_t, hstep_f,
        quadSepAltVec, ↓reduceIte, Bool.false_eq_true]
      ring
    have hrhs : ∑ x : Bool, (π x).toReal * quadSepAltVec x ^ 2 = 1 := by
      simp only [π, Fintype.sum_bool, uniformBool_toReal, quadSepAltVec, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
    rw [hlhs, hrhs, mul_one] at hbound
    exact hbound

private theorem absSpectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).absSpectralGap (PMF.uniformOfFintype Bool) = 1 - |1 - 2 * p| := by
  have h1 :=
    MarkovChain.one_sub_absSpectralGap (quadSepChain p hp0 hp1) (PMF.uniformOfFintype Bool)
  rw [spectralContraction_quadSepChain] at h1
  linarith only [h1]

private theorem spectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralGap (PMF.uniformOfFintype Bool) = 2 * p := by
  set P := quadSepChain p hp0 hp1
  set π := PMF.uniformOfFintype Bool
  apply le_antisymm
  · have hbound := P.spectralGap_mul_le_dirichletForm π quadSepAltVec
    have hmean : ∑ y : Bool, (π y).toReal * quadSepAltVec y = 0 := by
      simp only [π, Fintype.sum_bool, uniformBool_toReal, quadSepAltVec, ↓reduceIte,
        Bool.false_eq_true]
      ring
    have hvar : ∑ x : Bool, (π x).toReal * (quadSepAltVec x - 0) ^ 2 = 1 := by
      simp only [π, Fintype.sum_bool, uniformBool_toReal, quadSepAltVec, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
    have hdir : P.dirichletForm π quadSepAltVec = 2 * p := by
      rw [(isReversible_quadSepChain p hp0 hp1).dirichletForm_eq_sub quadSepAltVec]
      simp only [MarkovChain.stepOp_apply, Fintype.sum_bool, uniformBool_toReal, quadSepAltVec,
        ↓reduceIte, Bool.false_eq_true, quadSepChain_apply_eq,
        quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true.symm,
        quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true]
      ring
    rw [hmean, hvar, mul_one, hdir] at hbound
    exact hbound
  · rw [MarkovChain.le_spectralGap_iff uniformBool_ne_zero]
    intro f hf
    have hmean : f false = -f true := by
      simp only [Fintype.sum_bool, uniformBool_toReal] at hf
      linarith only [hf]
    have hvar : ∑ x : Bool, (π x).toReal * f x ^ 2 = f true ^ 2 := by
      simp only [π, Fintype.sum_bool, uniformBool_toReal, hmean]
      ring
    have hdir : P.dirichletForm π f = 2 * p * f true ^ 2 := by
      rw [(isReversible_quadSepChain p hp0 hp1).dirichletForm_eq_sub f]
      simp only [MarkovChain.stepOp_apply, Fintype.sum_bool, uniformBool_toReal, hmean,
        quadSepChain_apply_eq,
        quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true.symm,
        quadSepChain_apply_ne p hp0 hp1 Bool.false_ne_true]
      ring
    rw [hvar, hdir]

private theorem quadSepAltVec_ne_zero : quadSepAltVec ≠ 0 := by
  intro h
  have h1 : quadSepAltVec true = 0 := congr_fun h true
  simp only [quadSepAltVec, ↓reduceIte] at h1
  exact one_ne_zero h1

private theorem exists_small_delta_for_quadratic_sep (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * δ < Real.sqrt δ := by
  set M := max C 0 + 1
  have hM1 : 1 ≤ M := by linarith only [le_max_right C 0]
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
  have hCM : C < M := by linarith only [le_max_left C 0]
  refine ⟨1 / M ^ 2, div_pos zero_lt_one hM2pos, ?_, ?_⟩
  · rw [div_le_one hM2pos]
    exact one_le_pow₀ hM1
  · have hsqrt : Real.sqrt (1 / M ^ 2) = 1 / M := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hMpos.le]
    rw [hsqrt]
    have hmul : C * (1 / M ^ 2) < M * (1 / M ^ 2) :=
      mul_lt_mul_of_pos_right hCM (div_pos zero_lt_one hM2pos)
    have hsimp : M * (1 / M ^ 2) = 1 / M := by
      rw [sq, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul, one_div]
    exact hsimp ▸ hmul

end PrivateTwoStateFamily

/-! ### Matching Upper Bound, Exact Tightness, and Asymptotic Quadratic Separation -/

/-- Matching upper bound `arccos (1 - δ) ≤ (π / 2) * √(2δ)` for `δ ∈ [0, 1]`, complementing
`sqrt_two_mul_le_arccos` and establishing exact `Θ(√δ)` scaling of the Szegedy eigenphase. -/
theorem arccos_one_sub_le_pi_div_two_mul_sqrt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.arccos (1 - δ) ≤ (Real.pi / 2) * Real.sqrt (2 * δ) := by
  set θ := Real.arccos (1 - δ)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_half : θ ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (by linarith only [hδ1])
  have hsin : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (div_nonneg hθ0 zero_le_two) (by linarith only [hθ_half, Real.pi_pos])
  have hcos : Real.cos θ = 1 - δ :=
    Real.cos_arccos (by linarith only [hδ1]) (by linarith only [hδ0])
  have hsin_sq : 2 * Real.sin (θ / 2) ^ 2 = δ := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, hcos] at h2
    linear_combination h2 + Real.sin_sq_add_cos_sq (θ / 2)
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg hθ0 zero_le_two) (by linarith only [hθ_half, Real.pi_pos])
  have h2sin : 2 * Real.sin (θ / 2) = Real.sqrt (2 * δ) := by
    rw [← Real.sqrt_sq (mul_nonneg zero_le_two hsin_nonneg)]
    congr 1
    linear_combination 2 * hsin_sq
  have hbound : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have heq : (2 / Real.pi) * (θ / 2) = θ / Real.pi := by ring
    rwa [heq] at hsin
  have hmul_pi : θ ≤ Real.sin (θ / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).mp hbound
  calc
    θ ≤ Real.sin (θ / 2) * Real.pi := hmul_pi
    _ = (Real.pi / 2) * (2 * Real.sin (θ / 2)) := by ring
    _ = (Real.pi / 2) * Real.sqrt (2 * δ) := by rw [h2sin]

/-- Prescribed-gap tightness of Szegedy's quadratic phase-gap amplification: for every
`δ ∈ (0, 1]`, there exists a reversible full-support Markov chain `(P, π)` on `Bool` with
`P.spectralGap π = δ = P.absSpectralGap π` and a single nonzero state `ψ` witnessing exact
`szegedyStep` and `szegedyWalk` eigenphases `arccos (1 - δ)` and `2 arccos (1 - δ)` together with
tight chordal distances `√(2δ)` and `2√(δ(2 - δ))`. -/
theorem exists_reversible_with_exact_szegedy_eigenphase {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      P.spectralGap π = δ ∧ P.absSpectralGap π = δ ∧
      ψ ≠ 0 ∧
      (szegedyStep P).mulVec ψ = Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ)) • ψ ∧
      (szegedyWalk P).mulVec ψ =
        Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ)) • ψ ∧
      |(Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ))).arg| = Real.arccos (1 - δ) ∧
      ‖Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ)) - 1‖ = Real.sqrt (2 * δ) ∧
      |(Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ))).arg| =
        2 * Real.arccos (1 - δ) ∧
      ‖Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ)) - 1‖ =
        2 * Real.sqrt (δ * (2 - δ)) := by
  set p := δ / 2
  have hp0 : 0 < p := div_pos hδ0 two_pos
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hδ1]
  have h2p : 2 * p = δ := mul_div_cancel₀ δ two_ne_zero
  set P := quadSepChain p hp0.le hp1.le
  have hμ_lt : |1 - 2 * p| < 1 :=
    abs_lt.mpr ⟨by linarith only [h2p, hδ1], by linarith only [h2p, hδ0]⟩
  obtain ⟨hψ, _, _, _, _, hstep, _, hwalk, _⟩ := szegedyForward_interior P quadSepAltVec_ne_zero
    (discriminant_quadSepChain_mulVec_alt p hp0.le hp1.le) hμ_lt
  refine ⟨P, PMF.uniformOfFintype Bool,
    szegedyEigenvecPos P (Complex.ofReal ∘ quadSepAltVec) (Real.arccos (1 - 2 * p)),
    isReversible_quadSepChain p hp0.le hp1.le, uniformBool_ne_zero, ?_, ?_,
    hψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spectralGap_quadSepChain, h2p]
  · rw [absSpectralGap_quadSepChain, h2p, abs_of_nonneg (by linarith only [hδ1])]
    ring
  · simpa only [h2p] using hstep
  · simpa only [h2p] using hwalk
  · exact abs_arg_exp_I_mul_arccos (1 - δ)
  · rw [norm_exp_I_mul_arccos_sub_one (by linarith only [hδ1]) (by linarith only [hδ0])]
    congr 1
    ring
  · rw [abs_arg_exp_two_I_mul_arccos]
    have hhalf : Real.arccos (1 - δ) ≤ Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos (by linarith only [hδ1])
    exact min_eq_left (by linarith only [hhalf])
  · rw [norm_exp_two_I_mul_arccos_sub_one]
    congr 2
    ring

/-- Unconditional asymptotic quadratic separation between the classical absolute spectral gap `δ`
and the Szegedy phase-gap lower bound `2√(2δ)`: for every constant `C : ℝ`, there exists a
reversible full-support chain `(P, π)` with `0 < P.absSpectralGap π = P.spectralGap π` and
`C * P.absSpectralGap π < 2 * √(2 * P.absSpectralGap π)`. -/
theorem exists_reversible_quadratic_gap_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      C * P.absSpectralGap π < 2 * Real.sqrt (2 * P.absSpectralGap π) := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, _, hrev, hpos, hgap, habs, _⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  refine ⟨P, π, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, ?_⟩
  rw [habs]
  have hlt : Real.sqrt δ < Real.sqrt (2 * δ) :=
    Real.sqrt_lt_sqrt hδ0.le (by linarith only [hδ0])
  have hpos_s : 0 < Real.sqrt (2 * δ) := Real.sqrt_pos.mpr (by linarith only [hδ0])
  linarith only [hCδ, hlt, hpos_s]

private theorem ne_one_of_norm_sub_one_eq_pos {lam : ℂ} {r : ℝ} (hr : 0 < r)
    (hnorm : ‖lam - 1‖ = r) : lam ≠ 1 := fun h1 =>
  hr.ne (by rwa [h1, sub_self, norm_zero] at hnorm)

/-- Non-vacuous asymptotic quadratic separation for `szegedyStep`: for every `C : ℝ`, there exists
a reversible full-support Markov chain `(P, π)` with positive spectral gap
`δ = P.absSpectralGap π = P.spectralGap π` and a concrete nonzero eigenvector `ψ` of
`szegedyStep P` with eigenvalue `lam ≠ 1` whose principal eigenphase `|lam.arg|` and chordal
distance `‖lam - 1‖` both strictly exceed `C * δ`. -/
theorem exists_reversible_szegedyStep_quadratic_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (lam : ℂ) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      ψ ≠ 0 ∧ (szegedyStep P).mulVec ψ = lam • ψ ∧ lam ≠ 1 ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      ‖lam - 1‖ = Real.sqrt (2 * P.absSpectralGap π) ∧
      C * P.absSpectralGap π < |lam.arg| ∧
      C * P.absSpectralGap π < ‖lam - 1‖ := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, ψ, hrev, hpos, hgap, habs, hψ, hstep, _, harg, hnorm, _, _⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  set lam := Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ))
  have hsqrt_le : Real.sqrt (2 * δ) ≤ Real.arccos (1 - δ) :=
    sqrt_two_mul_le_arccos hδ0.le (by linarith only [hδ1])
  have hne1 : lam ≠ 1 :=
    ne_one_of_norm_sub_one_eq_pos (Real.sqrt_pos.mpr (by linarith only [hδ0])) hnorm
  have hlt : Real.sqrt δ < Real.sqrt (2 * δ) :=
    Real.sqrt_lt_sqrt hδ0.le (by linarith only [hδ0])
  refine ⟨P, π, lam, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hstep, hne1,
    ?_, ?_, ?_, ?_⟩
  · rw [habs, harg]
    exact hsqrt_le
  · rw [habs]
    exact hnorm
  · rw [habs, harg]
    exact lt_of_lt_of_le (hCδ.trans hlt) hsqrt_le
  · rw [habs, hnorm]
    exact hCδ.trans hlt

/-- Non-vacuous asymptotic quadratic separation for `szegedyWalk`: for every `C : ℝ`, there exists
a reversible full-support Markov chain `(P, π)` with positive spectral gap
`δ = P.absSpectralGap π = P.spectralGap π` and a concrete nonzero eigenvector `ψ` of
`szegedyWalk P` with eigenvalue `lam ≠ 1` whose principal eigenphase `|lam.arg|` and chordal
distance `‖lam - 1‖` both strictly exceed `C * δ`, while realizing the exact tight bounds
`2√(2δ) ≤ |lam.arg|` and `‖lam - 1‖ = 2√(δ(2 - δ))`. -/
theorem exists_reversible_szegedyWalk_quadratic_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (lam : ℂ) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      ψ ≠ 0 ∧ (szegedyWalk P).mulVec ψ = lam • ψ ∧ lam ≠ 1 ∧
      2 * Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      ‖lam - 1‖ = 2 * Real.sqrt (P.absSpectralGap π * (2 - P.absSpectralGap π)) ∧
      C * P.absSpectralGap π < 2 * Real.sqrt (2 * P.absSpectralGap π) ∧
      C * P.absSpectralGap π < |lam.arg| ∧
      C * P.absSpectralGap π < ‖lam - 1‖ := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, ψ, hrev, hpos, hgap, habs, hψ, _, hwalk, _, _, harg2, hnorm2⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  set lam := Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ))
  have hsqrt_le : Real.sqrt (2 * δ) ≤ Real.arccos (1 - δ) :=
    sqrt_two_mul_le_arccos hδ0.le (by linarith only [hδ1])
  have hne1 : lam ≠ 1 := ne_one_of_norm_sub_one_eq_pos
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hδ0 (by linarith only [hδ1])))) hnorm2
  have hlt1 : Real.sqrt δ < Real.sqrt (2 * δ) :=
    Real.sqrt_lt_sqrt hδ0.le (by linarith only [hδ0])
  have hle2 : Real.sqrt δ ≤ Real.sqrt (δ * (2 - δ)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hδ0.le (by linarith only [hδ1]))
  have hsqrt_δ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  refine ⟨P, π, lam, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hwalk, hne1,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [habs, harg2]
    exact mul_le_mul_of_nonneg_left hsqrt_le zero_le_two
  · rw [habs]
    exact hnorm2
  · rw [habs]
    linarith only [hCδ, hlt1, hsqrt_δ_pos]
  · rw [habs, harg2]
    linarith only [hCδ, hlt1, hsqrt_le, hsqrt_δ_pos]
  · rw [habs, hnorm2]
    linarith only [hCδ, hle2, hsqrt_δ_pos]

/-- Sharpness of `absSpectralGap` vs `spectralGap` for `szegedyWalk`: there exists a reversible
full-support Markov chain `(P, π)` on `Bool` with one-sided `P.spectralGap π = 2`, two-sided
`P.absSpectralGap π = 0`, and a nonzero state `ψ` satisfying
`(szegedyStep P).mulVec ψ = (-1) • ψ` and `(szegedyWalk P).mulVec ψ = ψ`. -/
theorem exists_reversible_spectralGap_pos_absSpectralGap_zero :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      P.spectralGap π = 2 ∧ P.absSpectralGap π = 0 ∧
      ψ ≠ 0 ∧
      (szegedyStep P).mulVec ψ = (-1 : ℂ) • ψ ∧
      (szegedyWalk P).mulVec ψ = (1 : ℂ) • ψ := by
  set P := quadSepChain 1 (by norm_num) (by norm_num)
  have hD : (discriminant P).mulVec quadSepAltVec = (-1 : ℝ) • quadSepAltVec := by
    have h12 : (1 : ℝ) - 2 * 1 = -1 := by norm_num
    simpa only [P, h12] using
      discriminant_quadSepChain_mulVec_alt 1 (by norm_num) (by norm_num)
  obtain ⟨_, hψ, hstep, hwalk⟩ := szegedyForward_eigen_neg_one P quadSepAltVec_ne_zero hD
  refine ⟨P, PMF.uniformOfFintype Bool,
    (szegedyIsometryA P).mulVec (Complex.ofReal ∘ quadSepAltVec),
    isReversible_quadSepChain 1 (by norm_num) (by norm_num), uniformBool_ne_zero,
    ?_, ?_, hψ, ?_, ?_⟩
  · rw [spectralGap_quadSepChain]
    norm_num
  · rw [absSpectralGap_quadSepChain]
    norm_num
  · rw [hstep, neg_one_smul]
  · rw [hwalk, one_smul]

end Cslib.Quantum
