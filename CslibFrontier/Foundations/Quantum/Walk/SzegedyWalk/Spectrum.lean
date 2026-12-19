/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Init
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Swap
public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2

/-!
# Szegedy Quantum Walk: Core Operators, Algebra, and Spectral Correspondence

Defines `transitionMatrix`, `discriminant`, `discriminantC`, `szegedyIsometryA`/`B`,
`szegedyProjA`/`B`, `szegedyRefA`/`B`, `szegedyStep`, and `szegedyWalk`; populates
`szegedy_simps` and scoped `grind` rules; proves the discriminant bound `|μ| ≤ 1`; and establishes
the complete bidirectional spectral correspondence between `discriminant P` and
`szegedyStep P` / `szegedyWalk P` (forward lifts, inert swap splitting, converse exhaustion, and
eigenvector reconstruction).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix ComplexOrder Cslib.Quantum
open Cslib.Probability

public section

namespace Cslib.Quantum

section MatrixEntries
variable {V : Type*}

/-- Transition matrix `(P x y).toReal` of a finite Markov chain `P`. -/
@[expose] noncomputable def transitionMatrix (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun x y => (P x y).toReal

/-- Real symmetric Szegedy discriminant matrix `D_{x,y} = √(P(x, y) P(y, x))`. -/
@[expose] noncomputable def discriminant (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun x y => Real.sqrt ((P x y).toReal * (P y x).toReal)

/-- Complexification of the Szegedy discriminant matrix `discriminant P`. -/
@[expose] noncomputable def discriminantC (P : MarkovChain V) : Matrix V V ℂ :=
  (discriminant P).map Complex.ofReal

/-- Left-register Szegedy isometry `A_{(x, y), z} = δ_{x, z} √(P(x, y))`. -/
@[expose] noncomputable def szegedyIsometryA [DecidableEq V] (P : MarkovChain V) :
    Matrix (V × V) V ℂ :=
  Matrix.of fun p z => if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0

/-- Entrywise evaluation of `transitionMatrix P`. -/
theorem transitionMatrix_apply (P : MarkovChain V) (x y : V) :
    transitionMatrix P x y = (P x y).toReal := rfl

/-- Every entry of `transitionMatrix P` is non-negative. -/
theorem transitionMatrix_nonneg (P : MarkovChain V) (x y : V) : 0 ≤ transitionMatrix P x y :=
  ENNReal.toReal_nonneg

/-- Entrywise evaluation of `discriminant P`. -/
theorem discriminant_apply (P : MarkovChain V) (x y : V) :
    discriminant P x y = Real.sqrt ((P x y).toReal * (P y x).toReal) := rfl

/-- Every entry of `discriminant P` is non-negative. -/
theorem discriminant_nonneg (P : MarkovChain V) (x y : V) : 0 ≤ discriminant P x y :=
  Real.sqrt_nonneg _

/-- `discriminant P` is a symmetric real matrix. -/
theorem discriminant_transpose (P : MarkovChain V) : (discriminant P)ᵀ = discriminant P :=
  Matrix.ext fun _ _ => by simp [discriminant_apply, mul_comm]

/-- `discriminant P` is Hermitian. -/
theorem discriminant_isHermitian (P : MarkovChain V) : (discriminant P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, discriminant_transpose]

/-- Entrywise evaluation of `discriminantC P`. -/
theorem discriminantC_apply (P : MarkovChain V) (x y : V) :
    discriminantC P x y = ((Real.sqrt ((P x y).toReal * (P y x).toReal) : ℝ) : ℂ) := rfl

/-- `discriminantC P` is Hermitian. -/
theorem discriminantC_isHermitian (P : MarkovChain V) : (discriminantC P).IsHermitian :=
  Matrix.ext fun _ _ => by simp [discriminantC_apply, mul_comm]

/-- Each row of `transitionMatrix P` sums to `1`. -/
theorem sum_transitionMatrix_row [Fintype V] (P : MarkovChain V) (x : V) :
    ∑ y : V, transitionMatrix P x y = 1 := Cslib.Probability.PMF.sum_toReal (P x)

/-- Action of `discriminantC P` on a real vector lifted to `ℂ`. -/
theorem discriminantC_mulVec_ofReal [Fintype V] (P : MarkovChain V) (v : V → ℝ) :
    (discriminantC P).mulVec (fun x => (v x : ℂ)) = fun x => ((discriminant P).mulVec v x : ℂ) :=
  funext fun _ => by simp [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply]

/-- Lifting a real eigenpair `(μ, v)` of `discriminant P` to `discriminantC P`. -/
theorem discriminantC_mulVec_ofReal_comp [Fintype V] (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    (discriminantC P).mulVec (Complex.ofReal ∘ v) = (μ : ℂ) • (Complex.ofReal ∘ v) :=
  funext fun x => by
    simpa [Function.comp_def, heig] using congrFun (discriminantC_mulVec_ofReal P v) x

/-- Entrywise evaluation of `szegedyIsometryA P`. -/
theorem szegedyIsometryA_apply [DecidableEq V] (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryA P p z =
      if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0 := rfl

attribute [simp]
  transitionMatrix_apply discriminant_apply discriminant_transpose discriminantC_apply
  szegedyIsometryA_apply

end MatrixEntries

section WalkOperatorsAndAlgebra
variable {V : Type*} [Fintype V] [DecidableEq V]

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

/-- Entrywise evaluation of `szegedyIsometryB P`. -/
theorem szegedyIsometryB_apply (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryB P p z =
      if p.2 = z then ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) else 0 :=
  szegedySwap_mulVec (fun q => szegedyIsometryA P q z) p

/-- Coordinatewise action of `szegedyIsometryA P` on a vector. -/
theorem szegedyIsometryA_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryA P).mulVec v p = ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) * v p.1 :=
  by simp [Matrix.mulVec, dotProduct]

/-- Coordinatewise action of `szegedyIsometryB P` on a vector. -/
theorem szegedyIsometryB_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryB P).mulVec v p = ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) * v p.2 :=
  by simp [Matrix.mulVec, dotProduct, szegedyIsometryB_apply]

/-- `S * A = B`. -/
theorem szegedySwap_mul_isometryA (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryA P = szegedyIsometryB P := rfl

/-- `S * B = A`. -/
theorem szegedySwap_mul_isometryB (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryB P = szegedyIsometryA P :=
  by rw [szegedyIsometryB, ← Matrix.mul_assoc, szegedySwap_mul_self, Matrix.one_mul]

/-- `Aᴴ * S = Bᴴ`. -/
theorem isometryA_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedySwap V = (szegedyIsometryB P)ᴴ :=
  by rw [szegedyIsometryB, Matrix.conjTranspose_mul, szegedySwap_conjTranspose]

/-- `Bᴴ * S = Aᴴ`. -/
theorem isometryB_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedySwap V = (szegedyIsometryA P)ᴴ :=
  by rw [← isometryA_conjTranspose_mul_swap, Matrix.mul_assoc, szegedySwap_mul_self, Matrix.mul_one]

/-- Coordinatewise action of `(szegedyIsometryA P)ᴴ` on a vector. -/
theorem szegedyIsometryA_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (x : V) :
    (szegedyIsometryA P)ᴴ.mulVec ψ x =
      ∑ y : V, ((Real.sqrt (P x y).toReal : ℝ) : ℂ) * ψ (x, y) :=
  by simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Coordinatewise action of `(szegedyIsometryB P)ᴴ` on a vector. -/
theorem szegedyIsometryB_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (y : V) :
    (szegedyIsometryB P)ᴴ.mulVec ψ y =
      ∑ x : V, ((Real.sqrt (P y x).toReal : ℝ) : ℂ) * ψ (x, y) := by
  simp [← isometryA_conjTranspose_mul_swap, ← Matrix.mulVec_mulVec,
    szegedyIsometryA_conjTranspose_mulVec]

/-- `szegedyIsometryA P` is an isometry: `Aᴴ * A = 1`. -/
theorem isometryA_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryA P = 1 := Matrix.ext fun x z => by
  change (szegedyIsometryA P)ᴴ.mulVec (fun p => szegedyIsometryA P p z) x = _
  rw [szegedyIsometryA_conjTranspose_mulVec, Matrix.one_apply]
  split_ifs with hxz
  · subst hxz
    simp only [szegedyIsometryA_apply, ↓reduceIte, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ENNReal.toReal_nonneg, ← Complex.ofReal_sum]
    exact_mod_cast sum_transitionMatrix_row P x
  · simp [hxz]

/-- `szegedyIsometryB P` is an isometry: `Bᴴ * B = 1`. -/
theorem isometryB_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryB P = 1 := by
  rw [← isometryA_conjTranspose_mul_swap, Matrix.mul_assoc, szegedySwap_mul_isometryB,
    isometryA_conjTranspose_mul_isometryA]

/-- Fundamental overlap identity: `Aᴴ * B = discriminantC P`. -/
theorem isometryA_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryB P = discriminantC P := Matrix.ext fun x y => by
  change (szegedyIsometryA P)ᴴ.mulVec (fun p => szegedyIsometryB P p y) x = _
  rw [szegedyIsometryA_conjTranspose_mulVec, discriminantC_apply]
  simp only [szegedyIsometryB_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← Complex.ofReal_mul, ← Real.sqrt_mul ENNReal.toReal_nonneg]

/-- Symmetric overlap identity: `Bᴴ * A = discriminantC P`. -/
theorem isometryB_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryA P = discriminantC P := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (discriminantC_isHermitian P).eq] using
    congrArg Matrix.conjTranspose (isometryA_conjTranspose_mul_isometryB P)

attribute [simp] szegedyIsometryB_apply szegedyIsometryA_mulVec szegedyIsometryB_mulVec
attribute [simp, szegedy_simps]
  szegedySwap_mul_isometryA szegedySwap_mul_isometryB isometryA_conjTranspose_mul_swap
  isometryB_conjTranspose_mul_swap isometryA_conjTranspose_mul_isometryA
  isometryB_conjTranspose_mul_isometryB isometryA_conjTranspose_mul_isometryB
  isometryB_conjTranspose_mul_isometryA

private theorem mulVec_eq_zero_iff_of_isometry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℂ} (hM : Mᴴ * M = 1) (v : n → ℂ) :
    M.mulVec v = 0 ↔ v = 0 :=
  ⟨fun h => by simpa [Matrix.mulVec_mulVec, hM] using congrArg Mᴴ.mulVec h,
   fun h => by simp [h]⟩

private theorem dotProduct_star_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℂ) (u v : n → ℂ) :
    star (M.mulVec u) ⬝ᵥ N.mulVec v = star u ⬝ᵥ (Mᴴ * N).mulVec v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- `szegedyIsometryA P` has trivial kernel. -/
theorem szegedyIsometryA_mulVec_eq_zero_iff (P : MarkovChain V) (v : V → ℂ) :
    (szegedyIsometryA P).mulVec v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_isometry (isometryA_conjTranspose_mul_isometryA P) v

/-- `szegedyIsometryB P` has trivial kernel. -/
theorem szegedyIsometryB_mulVec_eq_zero_iff (P : MarkovChain V) (v : V → ℂ) :
    (szegedyIsometryB P).mulVec v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_isometry (isometryB_conjTranspose_mul_isometryB P) v

/-- `szegedyIsometryA P` preserves Hermitian dot products. -/
theorem dotProduct_star_isometryA_mulVec (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryA P).mulVec u) ⬝ᵥ (szegedyIsometryA P).mulVec v = star u ⬝ᵥ v :=
  by simp [dotProduct_star_mulVec]

/-- `szegedyIsometryB P` preserves Hermitian dot products. -/
theorem dotProduct_star_isometryB_mulVec (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryB P).mulVec u) ⬝ᵥ (szegedyIsometryB P).mulVec v = star u ⬝ᵥ v :=
  by simp [dotProduct_star_mulVec]

/-- Cross Hermitian dot product between ranges of `A` and `B` equals the `D` bilinear form. -/
theorem dotProduct_star_isometryA_isometryB (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryA P).mulVec u) ⬝ᵥ (szegedyIsometryB P).mulVec v =
      star u ⬝ᵥ (discriminantC P).mulVec v := by simp [dotProduct_star_mulVec]

/-- Cross Hermitian dot product between ranges of `B` and `A` equals the `D` bilinear form. -/
theorem dotProduct_star_isometryB_isometryA (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryB P).mulVec u) ⬝ᵥ (szegedyIsometryA P).mulVec v =
      star u ⬝ᵥ (discriminantC P).mulVec v := by simp [dotProduct_star_mulVec]

attribute [szegedy_simps]
  dotProduct_star_isometryA_mulVec dotProduct_star_isometryB_mulVec
  dotProduct_star_isometryA_isometryB dotProduct_star_isometryB_isometryA

/-- Bilinear Hermitian dot-product contraction on `span {A w, B w}` for `D_ℂ w = μ • w`. -/
theorem dotProduct_star_linComb_isometry (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) (a₁ b₁ a₂ b₂ : ℂ) :
    star (a₁ • (szegedyIsometryA P).mulVec w + b₁ • (szegedyIsometryB P).mulVec w) ⬝ᵥ
        (a₂ • (szegedyIsometryA P).mulVec w + b₂ • (szegedyIsometryB P).mulVec w) =
      (star a₁ * a₂ + star b₁ * b₂ + (star a₁ * b₂ + star b₁ * a₂) * (μ : ℂ)) * (star w ⬝ᵥ w) := by
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, szegedy_simps, hD]
  ring

/-- `szegedyProjA P` is Hermitian. -/
theorem szegedyProjA_isHermitian (P : MarkovChain V) : (szegedyProjA P).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (szegedyIsometryA P)

/-- `szegedyProjB P` is Hermitian. -/
theorem szegedyProjB_isHermitian (P : MarkovChain V) : (szegedyProjB P).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (szegedyIsometryB P)

/-- `szegedyProjA P` is idempotent: `Π_A * Π_A = Π_A`. -/
theorem szegedyProjA_mul_self (P : MarkovChain V) :
    szegedyProjA P * szegedyProjA P = szegedyProjA P :=
  by simp [szegedyProjA, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryA P)ᴴ]

/-- `szegedyProjB P` is idempotent: `Π_B * Π_B = Π_B`. -/
theorem szegedyProjB_mul_self (P : MarkovChain V) :
    szegedyProjB P * szegedyProjB P = szegedyProjB P :=
  by simp [szegedyProjB, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryB P)ᴴ]

/-- Conjugating `Π_A` by `S` gives `Π_B`. -/
theorem szegedySwap_mul_projA_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyProjA P * szegedySwap V = szegedyProjB P := by
  simp only [szegedyProjA, szegedyProjB, szegedyIsometryB, Matrix.conjTranspose_mul,
    szegedySwap_conjTranspose, Matrix.mul_assoc]

/-- Conjugating `Π_B` by `S` gives `Π_A`. -/
theorem szegedySwap_mul_projB_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyProjB P * szegedySwap V = szegedyProjA P := by
  rw [← szegedySwap_mul_projA_mul_swap, ← Matrix.mul_assoc (szegedySwap V),
    ← Matrix.mul_assoc (szegedySwap V), szegedySwap_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, szegedySwap_mul_self, Matrix.mul_one]

/-- `Π_A * A = A`. -/
theorem szegedyProjA_mul_isometryA (P : MarkovChain V) :
    szegedyProjA P * szegedyIsometryA P = szegedyIsometryA P :=
  by simp [szegedyProjA, Matrix.mul_assoc]

/-- `Π_B * B = B`. -/
theorem szegedyProjB_mul_isometryB (P : MarkovChain V) :
    szegedyProjB P * szegedyIsometryB P = szegedyIsometryB P :=
  by simp [szegedyProjB, Matrix.mul_assoc]

/-- `Π_A * B = A * D`. -/
theorem szegedyProjA_mul_isometryB (P : MarkovChain V) :
    szegedyProjA P * szegedyIsometryB P = szegedyIsometryA P * discriminantC P :=
  by simp [szegedyProjA, Matrix.mul_assoc]

/-- `Π_B * A = B * D`. -/
theorem szegedyProjB_mul_isometryA (P : MarkovChain V) :
    szegedyProjB P * szegedyIsometryA P = szegedyIsometryB P * discriminantC P :=
  by simp [szegedyProjB, Matrix.mul_assoc]

/-- Jordan compression identity: `Π_A * Π_B * Π_A = A * D² * Aᴴ`. -/
theorem szegedyProjA_mul_projB_mul_projA (P : MarkovChain V) :
    szegedyProjA P * szegedyProjB P * szegedyProjA P =
      szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ := by
  simp only [szegedyProjA, szegedyProjB, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryA P)ᴴ,
    isometryA_conjTranspose_mul_isometryB, ← Matrix.mul_assoc (szegedyIsometryB P)ᴴ,
    isometryB_conjTranspose_mul_isometryA]

private theorem reflection_mul_self_of_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M * M = M) : ((2 : ℂ) • M - 1) * ((2 : ℂ) • M - 1) = 1 := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hM,
    Matrix.mul_one, Matrix.one_mul]
  module

private theorem reflection_mul_of_proj_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} {M : Matrix m n ℂ} (hPM : P * M = M) : ((2 : ℂ) • P - 1) * M = M := by
  rw [Matrix.sub_mul, Matrix.smul_mul, hPM, Matrix.one_mul, two_smul, add_sub_cancel_right]

private theorem mem_unitaryGroup_of_herm_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hH : M.IsHermitian) (h2 : M * M = 1) : M ∈ Matrix.unitaryGroup n ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, hH.eq, h2])

/-- `szegedyRefA P` is Hermitian. -/
theorem szegedyRefA_isHermitian (P : MarkovChain V) : (szegedyRefA P).IsHermitian :=
  by simp [szegedyRefA, Matrix.IsHermitian, (szegedyProjA_isHermitian P).eq]

/-- `szegedyRefB P` is Hermitian. -/
theorem szegedyRefB_isHermitian (P : MarkovChain V) : (szegedyRefB P).IsHermitian :=
  by simp [szegedyRefB, Matrix.IsHermitian, (szegedyProjB_isHermitian P).eq]

/-- `szegedyRefA P` is an involution: `R_A * R_A = 1`. -/
theorem szegedyRefA_mul_self (P : MarkovChain V) : szegedyRefA P * szegedyRefA P = 1 :=
  reflection_mul_self_of_idemp (szegedyProjA_mul_self P)

/-- `szegedyRefB P` is an involution: `R_B * R_B = 1`. -/
theorem szegedyRefB_mul_self (P : MarkovChain V) : szegedyRefB P * szegedyRefB P = 1 :=
  reflection_mul_self_of_idemp (szegedyProjB_mul_self P)

/-- `szegedyRefA P` belongs to the unitary group. -/
theorem szegedyRefA_mem_unitaryGroup (P : MarkovChain V) :
    szegedyRefA P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  mem_unitaryGroup_of_herm_inv (szegedyRefA_isHermitian P) (szegedyRefA_mul_self P)

/-- `szegedyRefB P` belongs to the unitary group. -/
theorem szegedyRefB_mem_unitaryGroup (P : MarkovChain V) :
    szegedyRefB P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  mem_unitaryGroup_of_herm_inv (szegedyRefB_isHermitian P) (szegedyRefB_mul_self P)

/-- Conjugating `R_A` by `S` yields `R_B`. -/
theorem szegedySwap_mul_refA_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyRefA P * szegedySwap V = szegedyRefB P := by
  simp [szegedyRefA, szegedyRefB, Matrix.mul_sub, Matrix.sub_mul, szegedySwap_mul_projA_mul_swap]

/-- `R_A * A = A`. -/
theorem szegedyRefA_mul_isometryA (P : MarkovChain V) :
    szegedyRefA P * szegedyIsometryA P = szegedyIsometryA P :=
  reflection_mul_of_proj_mul (szegedyProjA_mul_isometryA P)

/-- `R_B * B = B`. -/
theorem szegedyRefB_mul_isometryB (P : MarkovChain V) :
    szegedyRefB P * szegedyIsometryB P = szegedyIsometryB P :=
  reflection_mul_of_proj_mul (szegedyProjB_mul_isometryB P)

/-- `R_A * B = 2 A D - B`. -/
theorem szegedyRefA_mul_isometryB (P : MarkovChain V) :
    szegedyRefA P * szegedyIsometryB P =
      (2 : ℂ) • (szegedyIsometryA P * discriminantC P) - szegedyIsometryB P :=
  by simp [szegedyRefA, Matrix.sub_mul, szegedyProjA_mul_isometryB]

/-- `R_B * A = 2 B D - A`. -/
theorem szegedyRefB_mul_isometryA (P : MarkovChain V) :
    szegedyRefB P * szegedyIsometryA P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P :=
  by simp [szegedyRefB, Matrix.sub_mul, szegedyProjB_mul_isometryA]

/-- Single-step action on `A`: `U * A = B`. -/
theorem szegedyStep_mul_isometryA (P : MarkovChain V) :
    szegedyStep P * szegedyIsometryA P = szegedyIsometryB P :=
  by simp [szegedyStep, Matrix.mul_assoc, szegedyRefA_mul_isometryA]

/-- Single-step action on `B`: `U * B = 2 B D - A`. -/
theorem szegedyStep_mul_isometryB (P : MarkovChain V) :
    szegedyStep P * szegedyIsometryB P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P := by
  rw [szegedyStep, Matrix.mul_assoc, szegedyRefA_mul_isometryB, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc]
  simp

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

attribute [simp, szegedy_simps]
  szegedyProjA_mul_self szegedyProjB_mul_self szegedySwap_mul_projA_mul_swap
  szegedySwap_mul_projB_mul_swap szegedyProjA_mul_isometryA szegedyProjB_mul_isometryB
  szegedyProjA_mul_isometryB szegedyProjB_mul_isometryA szegedyRefA_mul_self szegedyRefB_mul_self
  szegedySwap_mul_refA_mul_swap szegedyRefA_mul_isometryA szegedyRefB_mul_isometryB
  szegedyStep_mul_isometryA

end WalkOperatorsAndAlgebra

section DiscriminantBound
variable {V : Type*} [Fintype V]

/-- Every real eigenvalue `μ` of the Szegedy discriminant matrix satisfies `|μ| ≤ 1`. -/
theorem discriminant_eigenvalue_abs_le_one {P : MarkovChain V} {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (h : (discriminant P).mulVec v = μ • v) : |μ| ≤ 1 := by
  classical
  have hS : 0 < ∑ x : V, v x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  have hbound (s : ℝ) (hs : s ^ 2 = 1) : 0 ≤ 1 + s * μ := by
    set ψ := (1 : ℂ) • (szegedyIsometryA P).mulVec (Complex.ofReal ∘ v) +
      (s : ℂ) • (szegedyIsometryB P).mulVec (Complex.ofReal ∘ v)
    have hnn : 0 ≤ (star ψ ⬝ᵥ ψ).re := by
      simpa [dotProduct, Complex.mul_re] using Finset.sum_nonneg fun p _ =>
        add_nonneg (mul_self_nonneg (ψ p).re) (mul_self_nonneg (ψ p).im)
    have heq : star ψ ⬝ᵥ ψ = ((2 * (1 + s * μ) * ∑ x : V, v x ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct_star_linComb_isometry P (discriminantC_mulVec_ofReal_comp P h),
        show star (Complex.ofReal ∘ v) ⬝ᵥ (Complex.ofReal ∘ v) = ((∑ x : V, v x ^ 2 : ℝ) : ℂ) by
          simp [dotProduct, sq]]
      simp only [star_one, Complex.star_def, Complex.conj_ofReal]
      push_cast
      linear_combination (∑ x : V, (v x : ℂ) ^ 2) * (by exact_mod_cast hs : (s : ℂ) ^ 2 = 1)
    rw [heq, Complex.ofReal_re] at hnn
    nlinarith
  exact abs_le.mpr ⟨by linarith [hbound 1 (by norm_num)], by linarith [hbound (-1) (by norm_num)]⟩

/-- Real parts of a real-eigenvalue equation for `discriminantC P` give an eigenvector of
`discriminant P`. -/
theorem discriminant_mulVec_re_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).re) = μ • (fun x => (v x).re) := funext fun x => by
  simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun heig x)

/-- Imaginary parts of a real-eigenvalue equation for `discriminantC P` give an eigenvector of
`discriminant P`. -/
theorem discriminant_mulVec_im_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).im) = μ • (fun x => (v x).im) := funext fun x => by
  simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun heig x)

/-- Every complex eigenvector of `discriminantC P` for a real eigenvalue `μ` yields a nonzero real
eigenvector of `discriminant P` for `μ`. -/
theorem exists_real_eigenvector_of_discriminantC {P : MarkovChain V} {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (h : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ∃ v : V → ℝ, v ≠ 0 ∧ (discriminant P).mulVec v = μ • v := by
  by_cases hre0 : (fun x => (w x).re) = 0
  · exact ⟨fun x => (w x).im,
      fun him0 => hw (funext fun x => Complex.ext (congrFun hre0 x) (congrFun him0 x)),
      discriminant_mulVec_im_of_discriminantC h⟩
  · exact ⟨fun x => (w x).re, hre0, discriminant_mulVec_re_of_discriminantC h⟩

/-- Every real eigenvalue `μ` of `discriminantC P` satisfies `|μ| ≤ 1`. -/
theorem discriminantC_eigenvalue_abs_le_one {P : MarkovChain V} {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (h : (discriminantC P).mulVec w = (μ : ℂ) • w) : |μ| ≤ 1 :=
  let ⟨_, hv, hDv⟩ := exists_real_eigenvector_of_discriminantC hw h
  discriminant_eigenvalue_abs_le_one hv hDv

end DiscriminantBound

section SpectralCorrespondence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `+`-branch Szegedy eigenvector `w_+ = B w - exp(-i θ) A w` for eigenvalue `exp(i θ)`. -/
@[expose] noncomputable def szegedyEigenvecPos (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    V × V → ℂ :=
  (szegedyIsometryB P).mulVec w -
    Complex.exp (-(Complex.I * (θ : ℂ))) • (szegedyIsometryA P).mulVec w

/-- `-`-branch Szegedy eigenvector `w_- = B w - exp(i θ) A w` for eigenvalue `exp(-i θ)`. -/
@[expose] noncomputable def szegedyEigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    V × V → ℂ :=
  (szegedyIsometryB P).mulVec w -
    Complex.exp (Complex.I * (θ : ℂ)) • (szegedyIsometryA P).mulVec w

private theorem inner_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = star u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem star_exp_neg_I_ofReal (θ : ℝ) :
    star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, neg_neg]

/-- The left lifting map `A` preserves Euclidean inner products. -/
theorem inner_szegedyIsometryA_mulVec (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) := by
  simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The right lifting map `B` preserves Euclidean inner products. -/
theorem inner_szegedyIsometryB_mulVec (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) := by
  simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The cross inner product `⟨A u, B w⟩` equals `⟨u, D_ℂ w⟩`. -/
theorem inner_szegedyIsometryA_szegedyIsometryB (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) :=
  by simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The cross inner product `⟨B u, A w⟩` equals `⟨u, D_ℂ w⟩`. -/
theorem inner_szegedyIsometryB_szegedyIsometryA (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) :=
  by simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The left lifting map `A` is an isometry on `EuclideanSpace ℂ V`. -/
theorem norm_szegedyIsometryA_mulVec (P : MarkovChain V) (w : V → ℂ) :
    ‖WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)‖ = ‖WithLp.toLp 2 w‖ :=
  Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (isometryA_conjTranspose_mul_isometryA P) (WithLp.toLp 2 w)

/-- The right lifting map `B` is an isometry on `EuclideanSpace ℂ V`. -/
theorem norm_szegedyIsometryB_mulVec (P : MarkovChain V) (w : V → ℂ) :
    ‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)‖ = ‖WithLp.toLp 2 w‖ :=
  Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (isometryB_conjTranspose_mul_isometryB P) (WithLp.toLp 2 w)

/-- The left lift `A w` is nonzero whenever `w ≠ 0`. -/
theorem szegedyIsometryA_mulVec_ne_zero (P : MarkovChain V) {w : V → ℂ} (hw : w ≠ 0) :
    (szegedyIsometryA P).mulVec w ≠ 0 := mt (szegedyIsometryA_mulVec_eq_zero_iff P w).mp hw

/-- The right lift `B w` is nonzero whenever `w ≠ 0`. -/
theorem szegedyIsometryB_mulVec_ne_zero (P : MarkovChain V) {w : V → ℂ} (hw : w ≠ 0) :
    (szegedyIsometryB P).mulVec w ≠ 0 := mt (szegedyIsometryB_mulVec_eq_zero_iff P w).mp hw

/-- Applying `szegedyStep P` to `A w` produces `B w`. -/
theorem szegedyStep_mulVec_liftA (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryB P).mulVec w :=
  by rw [Matrix.mulVec_mulVec, szegedyStep_mul_isometryA]

/-- Applying `szegedyStep P` to `B w` produces `2 • B (D_ℂ w) - A w`. -/
theorem szegedyStep_mulVec_liftB (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec w) =
      (2 : ℂ) • (szegedyIsometryB P).mulVec ((discriminantC P).mulVec w) -
        (szegedyIsometryA P).mulVec w := by
  rw [Matrix.mulVec_mulVec, szegedyStep_mul_isometryB, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec]

/-- Squaring a single-step eigenrelation `U *ᵥ ψ = α • ψ` yields `W *ᵥ ψ = (α * α) • ψ`. -/
theorem szegedyWalk_mulVec_of_step_eigen (P : MarkovChain V) {α : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = α • ψ) :
    (szegedyWalk P).mulVec ψ = (α * α) • ψ := by
  rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]

attribute [simp, szegedy_simps]
  inner_szegedyIsometryA_mulVec inner_szegedyIsometryB_mulVec
  inner_szegedyIsometryA_szegedyIsometryB inner_szegedyIsometryB_szegedyIsometryA
  norm_szegedyIsometryA_mulVec norm_szegedyIsometryB_mulVec
attribute [szegedy_simps] szegedyStep_mulVec_liftA

private theorem inner_B_sub_smul_A (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) (α β : ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w)) =
    (1 - (β + star α) * (μ : ℂ) + star α * β) * ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
  have hsub (c : ℂ) : (szegedyIsometryB P).mulVec w - c • (szegedyIsometryA P).mulVec w =
      (-c) • (szegedyIsometryA P).mulVec w + (1 : ℂ) • (szegedyIsometryB P).mulVec w := by
    rw [one_smul, neg_smul, sub_eq_neg_add]
  rw [hsub α, hsub β, inner_toLp_eq_star_dotProduct, dotProduct_star_linComb_isometry P hD,
    Complex.ofReal_pow, ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 w), WithLp.ofLp_toLp, star_neg, star_one]
  ring

private theorem isometryB_eq_smul_isometryA_of_eigen_sign (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : μ ^ 2 = 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyIsometryB P).mulVec w = (μ : ℂ) • (szegedyIsometryA P).mulVec w := by
  have hinner := inner_B_sub_smul_A P hD (μ : ℂ) (μ : ℂ)
  rw [show (1 : ℂ) - ((μ : ℂ) + star (μ : ℂ)) * (μ : ℂ) + star (μ : ℂ) * (μ : ℂ) = 0 by
      simp only [Complex.star_def, Complex.conj_ofReal]
      linear_combination -(by exact_mod_cast hμ : (μ : ℂ) ^ 2 = 1),
    zero_mul, inner_self_eq_zero] at hinner
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hinner)

/-! ### Boundary eigenvalues `μ = 1` and `μ = -1` -/

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w = B w`. -/
theorem szegedyIsometryA_mulVec_eq_B_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyIsometryA P).mulVec w = (szegedyIsometryB P).mulVec w := by
  simpa using (isometryB_eq_smul_isometryA_of_eigen_sign P (μ := 1) (by norm_num) (by simpa)).symm

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyStep P`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w :=
  by rw [szegedyStep_mulVec_liftA, ← szegedyIsometryA_mulVec_eq_B_of_eigen_one P hD]

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_liftA_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  simpa only [mul_one, one_smul] using szegedyWalk_mulVec_of_step_eigen P (α := 1)
    (by simpa only [one_smul] using szegedyStep_mulVec_liftA_of_eigen_one P hD)

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `B w = -(A w)`. -/
theorem szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyIsometryB P).mulVec w = -((szegedyIsometryA P).mulVec w) :=
  by simpa using isometryB_eq_smul_isometryA_of_eigen_sign P (μ := -1) (by norm_num) (by simpa)

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `U (A w) = -(A w)`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = -((szegedyIsometryA P).mulVec w) :=
  by rw [szegedyStep_mulVec_liftA, szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hD]

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  simpa only [neg_mul_neg, mul_one, one_smul] using szegedyWalk_mulVec_of_step_eigen P (α := -1)
    (by simpa only [neg_one_smul] using szegedyStep_mulVec_liftA_of_eigen_neg_one P hD)

omit [Fintype V] [DecidableEq V] in
private theorem ofReal_comp_ne_zero {v : V → ℝ} (hv : v ≠ 0) : (Complex.ofReal ∘ v) ≠ 0 :=
  fun h => hv (funext fun x => Complex.ofReal_eq_zero.mp (congrFun h x))

/-- Forward spectral mapping for a real `(+1)`-eigenpair `(1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryA P).mulVec vC = (szegedyIsometryB P).mulVec vC ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC :=
  have hDC : (discriminantC P).mulVec (Complex.ofReal ∘ v) = Complex.ofReal ∘ v := by
    simpa using discriminantC_mulVec_ofReal_comp P hD
  ⟨szegedyIsometryA_mulVec_eq_B_of_eigen_one P hDC,
   szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
   szegedyStep_mulVec_liftA_of_eigen_one P hDC, szegedyWalk_mulVec_liftA_of_eigen_one P hDC⟩

/-- Forward spectral mapping for a real `(-1)`-eigenpair `(-1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_neg_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (-1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryB P).mulVec vC = -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) = -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC :=
  have hDC : (discriminantC P).mulVec (Complex.ofReal ∘ v) = -(Complex.ofReal ∘ v) := by
    simpa using discriminantC_mulVec_ofReal_comp P hD
  ⟨szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hDC,
   szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
   szegedyStep_mulVec_liftA_of_eigen_neg_one P hDC, szegedyWalk_mulVec_liftA_of_eigen_neg_one P hDC⟩

/-! ### Interior eigenvalues `|μ| < 1` (and general `|μ| ≤ 1`) -/

private theorem exp_sub_exp_neg_eq_two_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, mul_comm Complex.I (θ : ℂ), ← neg_mul]
  linear_combination
    -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_mul_I

private theorem exp_I_cos_pair {θ μ : ℝ} (hcos : Real.cos θ = μ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) = 2 * (μ : ℂ) ∧
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 :=
  ⟨by rw [← hcos, Complex.ofReal_cos, Complex.cos, mul_comm Complex.I, ← neg_mul]
      ring,
   by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

private theorem szegedyEigenvecNeg_eq_pos_neg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    szegedyEigenvecNeg P w θ = szegedyEigenvecPos P w (-θ) := by
  simp [szegedyEigenvecNeg, szegedyEigenvecPos]

private theorem szegedyStep_mulVec_eigenvecPos_of_cos (P : MarkovChain V) {θ μ : ℝ} {w : V → ℂ}
    (hcos : Real.cos θ = μ) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecPos P w θ) =
      Complex.exp (Complex.I * (θ : ℂ)) • szegedyEigenvecPos P w θ := by
  obtain ⟨hsum, hprod⟩ := exp_I_cos_pair hcos
  rw [szegedyEigenvecPos, Matrix.mulVec_sub, Matrix.mulVec_smul, szegedyStep_mulVec_liftB,
    szegedyStep_mulVec_liftA, hD, Matrix.mulVec_smul, smul_smul]
  ext p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(szegedyIsometryB P).mulVec w p * hsum +
    (szegedyIsometryA P).mulVec w p * hprod

private theorem norm_sq_szegedyEigenvecPos_of_cos (P : MarkovChain V) {θ μ : ℝ} {w : V → ℂ}
    (hcos : Real.cos θ = μ) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecPos P w θ)‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨hsum, hprod⟩ := exp_I_cos_pair hcos
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_pow,
    ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 _),
    WithLp.ofLp_toLp, ← inner_toLp_eq_star_dotProduct, szegedyEigenvecPos,
    inner_B_sub_smul_A P hD, star_exp_neg_I_ofReal]
  push_cast
  linear_combination (hprod - hsum * (μ : ℂ)) * (‖WithLp.toLp 2 w‖ ^ 2 : ℂ)

private theorem cos_arccos_of_abs_le {μ : ℝ} (hμ : |μ| ≤ 1) : Real.cos (Real.arccos μ) = μ :=
  Real.cos_arccos (abs_le.mp hμ).1 (abs_le.mp hμ).2

/-- Exact eigenrelation `U w_+ = exp(i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) • szegedyEigenvecPos P w (Real.arccos μ) :=
  szegedyStep_mulVec_eigenvecPos_of_cos P (cos_arccos_of_abs_le hμ) hD

/-- Exact eigenrelation `U w_- = exp(-i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
        szegedyEigenvecNeg P w (Real.arccos μ) := by
  rw [szegedyEigenvecNeg_eq_pos_neg]
  have h := szegedyStep_mulVec_eigenvecPos_of_cos P
    (by rw [Real.cos_neg, cos_arccos_of_abs_le hμ]) hD
  rwa [Complex.ofReal_neg, mul_neg] at h

/-- Exact eigenrelation `W w_+ = exp(2 i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) •
        szegedyEigenvecPos P w (Real.arccos μ) := by
  rw [szegedyWalk_mulVec_of_step_eigen P (szegedyStep_mulVec_eigenvecPos P hμ hD),
    ← Complex.exp_add]
  congr 2
  ring

/-- Exact eigenrelation `W w_- = exp(-2 i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) •
        szegedyEigenvecNeg P w (Real.arccos μ) := by
  rw [szegedyWalk_mulVec_of_step_eigen P (szegedyStep_mulVec_eigenvecNeg P hμ hD),
    ← Complex.exp_add]
  congr 2
  ring

/-- Exact squared-norm identity `‖w_+‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 :=
  norm_sq_szegedyEigenvecPos_of_cos P (cos_arccos_of_abs_le hμ) hD

/-- Exact squared-norm identity `‖w_-‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [szegedyEigenvecNeg_eq_pos_neg]
  exact norm_sq_szegedyEigenvecPos_of_cos P (by rw [Real.cos_neg, cos_arccos_of_abs_le hμ]) hD

omit [DecidableEq V] in
private theorem one_sub_sq_pos_of_abs_lt_one {μ : ℝ} (hμ : |μ| < 1) : 0 < 1 - μ ^ 2 :=
  sub_pos.mpr (sq_abs μ ▸ pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero)

omit [DecidableEq V] in
private theorem ne_zero_of_norm_sq_eq {μ : ℝ} {w : V → ℂ} {u : V × V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1)
    (hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2) : u ≠ 0 := fun h0 => by
  rw [h0, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero] at hsq
  exact (mul_pos (mul_pos two_pos (one_sub_sq_pos_of_abs_lt_one hμ))
    (sq_pos_of_pos (norm_pos_iff.mpr fun hlp => hw (congrArg WithLp.ofLp hlp)))).ne hsq

/-- When `w ≠ 0` and `|μ| < 1`, the `+`-branch eigenvector `w_+` is nonzero. -/
theorem szegedyEigenvecPos_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecPos P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq hw hμ (norm_sq_szegedyEigenvecPos P (le_of_lt hμ) hD)

/-- When `w ≠ 0` and `|μ| < 1`, the `-`-branch eigenvector `w_-` is nonzero. -/
theorem szegedyEigenvecNeg_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecNeg P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq hw hμ (norm_sq_szegedyEigenvecNeg P (le_of_lt hμ) hD)

/-- The two forward-branch eigenvectors `w_+` and `w_-` are mutually orthogonal. -/
theorem inner_szegedyEigenvecPos_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    inner ℂ (WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ)))
      (WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))) = 0 := by
  obtain ⟨hsum, hprod⟩ := exp_I_cos_pair (cos_arccos_of_abs_le hμ)
  set z := Complex.exp (Complex.I * (Real.arccos μ : ℂ))
  rw [szegedyEigenvecPos, szegedyEigenvecNeg, inner_B_sub_smul_A P hD, star_exp_neg_I_ofReal,
    show 1 - (z + z) * (μ : ℂ) + z * z = 0 by linear_combination z * hsum - hprod, zero_mul]

/-! ### Explicit span reconstruction of `A w` and `B w` from `w_+` and `w_-` -/

/-- Difference of the two branch eigenvectors: `w_+ - w_- = (2 i sin θ) • A w`. -/
theorem szegedyEigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    szegedyEigenvecPos P w θ - szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryA P).mulVec w := by
  ext p
  simp only [szegedyEigenvecPos, szegedyEigenvecNeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← exp_sub_exp_neg_eq_two_I_sin θ]
  ring

/-- Weighted difference `e^{i θ} w_+ - e^{-i θ} w_- = (2 i sin θ) • B w`. -/
theorem exp_smul_eigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • szegedyEigenvecPos P w θ -
      Complex.exp (-(Complex.I * (θ : ℂ))) • szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryB P).mulVec w := by
  ext p
  simp only [szegedyEigenvecPos, szegedyEigenvecNeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← exp_sub_exp_neg_eq_two_I_sin θ]
  ring

private theorem two_mul_I_mul_sin_arccos_ne_zero {μ : ℝ} (hμ : |μ| < 1) :
    (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ)) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  rw [Real.sin_arccos]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hμ)).ne'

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
        (Complex.exp (Complex.I * (Real.arccos μ : ℂ)) • szegedyEigenvecPos P w (Real.arccos μ) -
        Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
          szegedyEigenvecNeg P w (Real.arccos μ)) := by
  rw [exp_smul_eigenvecPos_sub_eigenvecNeg, smul_smul,
    inv_mul_cancel₀ (two_mul_I_mul_sin_arccos_ne_zero hμ), one_smul]

/-- Bundled forward spectral mapping for a real interior eigenpair `(μ, v)` (`|μ| < 1`). -/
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
      (szegedyWalk P).mulVec wNeg = Complex.exp (-(2 * Complex.I * (θ : ℂ))) • wNeg :=
  have hDC := discriminantC_mulVec_ofReal_comp P hD
  have hnormV : ‖WithLp.toLp 2 (Complex.ofReal ∘ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  ⟨szegedyEigenvecPos_ne_zero P (ofReal_comp_ne_zero hv) hμ hDC,
   szegedyEigenvecNeg_ne_zero P (ofReal_comp_ne_zero hv) hμ hDC,
   (norm_sq_szegedyEigenvecPos P hμ.le hDC).trans (by rw [hnormV]),
   (norm_sq_szegedyEigenvecNeg P hμ.le hDC).trans (by rw [hnormV]),
   inner_szegedyEigenvecPos_eigenvecNeg P hμ.le hDC,
   szegedyStep_mulVec_eigenvecPos P hμ.le hDC, szegedyStep_mulVec_eigenvecNeg P hμ.le hDC,
   szegedyWalk_mulVec_eigenvecPos P hμ.le hDC, szegedyWalk_mulVec_eigenvecNeg P hμ.le hDC⟩

/-- Complete forward spectral trichotomy for any real eigenpair `(μ, v)` of `discriminant P`. -/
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
    · obtain ⟨_, _, hs, hw⟩ := szegedyForward_eigen_one P hv hD
      exact Or.inl ⟨rfl, hs, hw⟩
    · obtain ⟨_, _, hs, hw⟩ := szegedyForward_eigen_neg_one P hv hD
      exact Or.inr (Or.inl ⟨rfl, hs, hw⟩)
  · obtain ⟨h1, h2, _, _, _, h3, h4, h5, h6⟩ := szegedyForward_interior P hv hD hlt
    exact Or.inr (Or.inr ⟨hlt, h1, h2, h3, h4, h5, h6⟩)

/-! ### Action and orthogonal `±1` swap splitting on `ker Aᴴ ∩ ker Bᴴ` -/

/-- On `ker Aᴴ`, the reflection `szegedyRefA P` acts as negation. -/
theorem szegedyRefA_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) : (szegedyRefA P).mulVec ψ = -ψ := by
  simp [szegedyRefA, szegedyProjA, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hA]

/-- On `ker Bᴴ`, the reflection `szegedyRefB P` acts as negation. -/
theorem szegedyRefB_mulVec_of_kerB (P : MarkovChain V) {ψ : V × V → ℂ}
    (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) : (szegedyRefB P).mulVec ψ = -ψ := by
  simp [szegedyRefB, szegedyProjB, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hB]

/-- On `ker Aᴴ`, the single-step walk `szegedyStep P` acts as `-S`. -/
theorem szegedyStep_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec ψ = -((szegedySwap V).mulVec ψ) :=
  by rw [szegedyStep, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_of_kerA P hA, Matrix.mulVec_neg]

/-- On the inert subspace `ker Aᴴ ∩ ker Bᴴ`, `szegedyWalk P` acts as the identity. -/
theorem szegedyWalk_mulVec_of_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec ψ = ψ := by
  rw [szegedyWalk, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_of_kerA P hA, Matrix.mulVec_neg,
    szegedyRefB_mulVec_of_kerB P hB, neg_neg]

attribute [scoped grind =]
  szegedyRefA_mulVec_of_kerA szegedyRefB_mulVec_of_kerB szegedyStep_mulVec_of_kerA
  szegedyWalk_mulVec_of_inert

/-- Bundled action of `R_A`, `R_B`, `U`, and `W` on `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInert_action (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyRefA P).mulVec ψ = -ψ ∧ (szegedyRefB P).mulVec ψ = -ψ ∧
      (szegedyStep P).mulVec ψ = -((szegedySwap V).mulVec ψ) ∧ (szegedyWalk P).mulVec ψ = ψ :=
  by grind

/-! ### Converse spectral exhaustion and eigenvector reconstruction -/

private theorem norm_eq_one_of_unitary_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {ψ : ι → ℂ} {lam : ℂ}
    (hψ : ψ ≠ 0) (heig : U *ᵥ ψ = lam • ψ) : ‖lam‖ = 1 := by
  have hnorm := Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU)
    (WithLp.toLp 2 ψ)
  rw [WithLp.ofLp_toLp, heig, WithLp.toLp_smul, norm_smul] at hnorm
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr fun h0 => hψ (congrArg WithLp.ofLp h0))
    (hnorm.trans (one_mul _).symm)

private theorem unit_eq_exp_I_arccos {lam : ℂ} (hnorm : ‖lam‖ = 1) :
    |lam.re| ≤ 1 ∧ lam.re ^ 2 + lam.im ^ 2 = 1 ∧
      (lam = Complex.exp (Complex.I * Real.arccos lam.re) ∨
        lam = Complex.exp (-(Complex.I * Real.arccos lam.re))) := by
  have hsq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, hnorm, sq] using Complex.normSq_eq_norm_sq lam
  have hre : |lam.re| ≤ 1 := hnorm ▸ Complex.abs_re_le_norm lam
  have hcos := cos_arccos_of_abs_le hre
  have him2 : lam.im ^ 2 = Real.sin (Real.arccos lam.re) ^ 2 := by
    rw [Real.sin_arccos,
      Real.sq_sqrt (sub_nonneg.mpr (sq_abs lam.re ▸ pow_le_one₀ (abs_nonneg _) hre))]
    linarith
  refine ⟨hre, hsq, (sq_eq_sq_iff_eq_or_eq_neg.mp him2).imp (fun him => ?_) (fun him => ?_)⟩
  · exact Complex.ext (by simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, hcos])
      (by simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, him])
  · rw [← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I]
    exact Complex.ext (by simp only [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos])
      (by simp only [Complex.exp_ofReal_mul_I_im, Real.sin_neg, him])

/-- Every eigenvalue of `szegedyStep P` lies on the unit circle. -/
theorem szegedyStep_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyStep P).mulVec ψ = lam • ψ) : ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyStep_mem_unitaryGroup P) hψ h

/-- Every eigenvalue of `szegedyWalk P` lies on the unit circle. -/
theorem szegedyWalk_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) : ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyWalk_mem_unitaryGroup P) hψ h

private theorem szegedyStep_eigenvector_discriminant_eq (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hnorm : ‖lam‖ = 1) (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam • ((szegedyIsometryB P)ᴴ *ᵥ ψ) = (szegedyIsometryA P)ᴴ *ᵥ ψ ∧
      discriminantC P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ) =
        (lam.re : ℂ) • ((szegedyIsometryA P)ᴴ *ᵥ ψ) := by
  have hBstep : (szegedyIsometryB P)ᴴ * szegedyStep P = (szegedyIsometryA P)ᴴ := by
    rw [szegedyStep, ← Matrix.mul_assoc, isometryB_conjTranspose_mul_swap]
    simpa only [Matrix.conjTranspose_mul, (szegedyRefA_isHermitian P).eq] using
      congrArg Matrix.conjTranspose (szegedyRefA_mul_isometryA P)
  have hAstep : (szegedyIsometryA P)ᴴ * szegedyStep P =
      (2 : ℂ) • (discriminantC P * (szegedyIsometryA P)ᴴ) - (szegedyIsometryB P)ᴴ := by
    rw [szegedyStep, ← Matrix.mul_assoc, isometryA_conjTranspose_mul_swap]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      (szegedyRefA_isHermitian P).eq, (discriminantC_isHermitian P).eq, star_ofNat] using
      congrArg Matrix.conjTranspose (szegedyRefA_mul_isometryB P)
  set a := (szegedyIsometryA P)ᴴ *ᵥ ψ
  set b := (szegedyIsometryB P)ᴴ *ᵥ ψ
  have hab : lam • b = a := by rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, hBstep]
  have hDa : lam • a = (2 : ℂ) • (discriminantC P *ᵥ a) - b := by
    rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, hAstep, Matrix.sub_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hb_eq : b = star lam • a := by
    simpa [smul_smul, mul_comm, Complex.star_def, Complex.mul_conj', hnorm] using
      congrArg (star lam • ·) hab
  refine ⟨hab, funext fun x => mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_⟩
  have hx := congrFun hDa x
  have hbx := congrFun hb_eq x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def] at hx hbx ⊢
  linear_combination -hx + hbx + a x *
    (by exact_mod_cast Complex.add_conj lam : lam + starRingEnd ℂ lam = 2 * (lam.re : ℂ))

/-- Converse spectral exhaustion for `szegedyStep P`: every eigenvalue `lam` is `1`, `-1`, or
`exp (± I * arccos μ)` for some real eigenvalue `μ` of `discriminant P` with `|μ| < 1`. -/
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
  have hnorm := szegedyStep_eigenvalue_norm_eq_one P hψ h
  obtain ⟨hab, hDeig⟩ := szegedyStep_eigenvector_discriminant_eq P hnorm h
  have ha_ne : (szegedyIsometryA P)ᴴ *ᵥ ψ ≠ 0 := fun ha => by
    have hb := (smul_eq_zero.mp (hab.trans ha)).resolve_left (fun h0 => by simp [h0] at hnorm)
    have hsq :=
      (szegedyWalk_mulVec_of_step_eigen P h).symm.trans (szegedyWalk_mulVec_of_inert P ha hb)
    have hlam2 : lam ^ 2 = 1 := sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, one_smul, sq, hsq, sub_self])).resolve_right hψ)
    rcases sq_eq_one_iff.mp hlam2 with rfl | rfl <;> contradiction
  obtain ⟨v, hv, hveig⟩ := exists_real_eigenvector_of_discriminantC ha_ne hDeig
  obtain ⟨hre_le, hsq, hexp⟩ := unit_eq_exp_I_arccos hnorm
  have hre_lt : |lam.re| < 1 := lt_of_le_of_ne hre_le fun habs => by
    have him0 : lam.im = 0 := by nlinarith [sq_abs lam.re, habs]
    rcases eq_or_eq_neg_of_abs_eq habs with hre1 | hrem1
    · exact h1 (Complex.ext hre1 him0)
    · exact hm1 (Complex.ext (by simpa using hrem1) (by simpa using him0))
  exact ⟨lam.re, v, hv, hveig, hre_lt, hexp⟩

/-- Converse spectral exhaustion for `szegedyWalk P`: every eigenvalue `lam` is `1` or
`exp (± 2 * I * arccos μ)` for some real eigenvalue `μ` of `discriminant P` with `|μ| < 1`. -/
theorem szegedyWalk_spectrum_exhaustive (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (2 * Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(2 * Complex.I * Real.arccos μ))) := by
  by_cases h1 : lam = 1
  · exact Or.inl h1
  refine Or.inr ?_
  have hnorm := szegedyWalk_eigenvalue_norm_eq_one P hψ h
  let ζ : ℂ := Complex.exp (((lam.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hζsq : ζ * ζ = lam := by
    rw [← Complex.exp_add, show (((lam.arg / 2 : ℝ) : ℂ) * Complex.I) +
        (((lam.arg / 2 : ℝ) : ℂ) * Complex.I) = (lam.arg : ℂ) * Complex.I by
      push_cast
      ring]
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I lam
  have lift {z : ℂ} {φ : V × V → ℂ} (hzsq : z * z = lam) (hφ : φ ≠ 0)
      (hstep : (szegedyStep P).mulVec φ = z • φ) :
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (2 * Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(2 * Complex.I * Real.arccos μ))) := by
    rcases szegedyStep_spectrum_exhaustive P hφ hstep with
      rfl | rfl | ⟨μ, v, hv, hveig, hμlt, hz⟩
    · exact absurd (by simpa using hzsq.symm) h1
    · exact absurd (by simpa using hzsq.symm) h1
    · have hexp (c : ℂ) (hc : z = Complex.exp c) : lam = Complex.exp (2 * c) := by
        rw [← hzsq, hc, ← Complex.exp_add, two_mul]
      exact ⟨μ, v, hv, hveig, hμlt, hz.imp
        (fun hc => by simpa only [mul_assoc] using hexp _ hc)
        (fun hc => by simpa only [mul_neg, mul_assoc] using hexp _ hc)⟩
  let φ : V × V → ℂ := szegedyStep P *ᵥ ψ + ζ • ψ
  by_cases hφ : φ = 0
  · exact lift (by rw [neg_mul_neg, hζsq]) hψ
      ((eq_neg_of_add_eq_zero_left hφ).trans (neg_smul ζ ψ).symm)
  · refine lift hζsq hφ ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← szegedyWalk_eq_step_mul_step, h,
      Matrix.mulVec_smul, ← hζsq, smul_add, smul_smul, add_comm]

/-- Reconstruction `(1 - lam ^ 2) • ψ = 2 • (A *ᵥ a - lam • (B *ᵥ a))` for `a = Aᴴ *ᵥ ψ`. -/
theorem szegedyStep_eigenvec_formula (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    (1 - lam ^ 2) • ψ =
      (2 : ℂ) • (szegedyIsometryA P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ) -
        lam • (szegedyIsometryB P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ))) := by
  set a := (szegedyIsometryA P)ᴴ *ᵥ ψ
  have heq1 : ψ + lam • (szegedySwap V *ᵥ ψ) = (2 : ℂ) • (szegedyIsometryA P *ᵥ a) := by
    have hS : lam • (szegedySwap V *ᵥ ψ) = (2 : ℂ) • (szegedyIsometryA P *ᵥ a) - ψ := by
      rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, szegedyStep, ← Matrix.mul_assoc,
        szegedySwap_mul_self, Matrix.one_mul, szegedyRefA, szegedyProjA, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rw [hS, add_sub_cancel]
  have heq2 : szegedySwap V *ᵥ ψ + lam • ψ = (2 : ℂ) • (szegedyIsometryB P *ᵥ a) := by
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, szegedy_simps,
      Matrix.one_mulVec] using congrArg (szegedySwap V).mulVec heq1
  ext p
  have hp1 := congrFun heq1 p
  have hp2 := congrFun heq2 p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp1 hp2 ⊢
  linear_combination hp1 - lam * hp2

end SpectralCorrespondence

end Cslib.Quantum
