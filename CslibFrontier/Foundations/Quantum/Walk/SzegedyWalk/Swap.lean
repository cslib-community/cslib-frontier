/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Init
public import Mathlib.Analysis.Matrix.Hermitian
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Szegedy Quantum Walk: Register Swap and Hermitian Dot-Product Helpers

Provides the Markov-chain-independent foundations of Szegedy's quantum walk: Euclidean / Hermitian
dot-product helpers (`inner_toLp_eq_star_dotProduct`, `norm_sq_toLp_eq_star_dotProduct`,
`norm_toLp_eq_of_star_dotProduct`, `star_mulVec_dotProduct`, `star_exp_I_ofReal`), the unitary
register-swap involution `szegedySwap`, and the orthogonal swap-symmetry splitting
`szegedyInertPos` / `szegedyInertNeg`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix ComplexOrder

public section

namespace Cslib.Quantum

section EuclideanHelpers

/-- Euclidean inner product on `WithLp.toLp 2` expressed as `star u ⬝ᵥ w`. -/
theorem inner_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) = dotProduct (star u) w := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Squared Euclidean norm of `WithLp.toLp 2 u` lifted to `ℂ` equals `star u ⬝ᵥ u`. -/
theorem norm_sq_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) = dotProduct (star u) u := by
  rw [← inner_toLp_eq_star_dotProduct, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_pow]; rfl

/-- Equality of Euclidean norms from equality of Hermitian self-dot-products. -/
theorem norm_toLp_eq_of_star_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    {u : m → ℂ} {w : n → ℂ} (h : dotProduct (star u) u = dotProduct (star w) w) :
    ‖WithLp.toLp 2 u‖ = ‖WithLp.toLp 2 w‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| Complex.ofReal_inj.mp <| by
    rw [norm_sq_toLp_eq_star_dotProduct, norm_sq_toLp_eq_star_dotProduct, h]

/-- Adjoint identity `star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y)`. -/
theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : n → ℂ) (y : m → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

/-- Complex conjugation of `exp (I * θ)` for real `θ`. -/
theorem star_exp_I_ofReal (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

end EuclideanHelpers

section SwapOperator
variable {V : Type*}

/-- Swap matrix `S` on `V × V` exchanging registers `|x, y⟩ ↦ |y, x⟩`. -/
@[expose] def szegedySwap (V : Type*) [DecidableEq V] : Matrix (V × V) (V × V) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Entrywise evaluation of `szegedySwap V`. -/
theorem szegedySwap_apply [DecidableEq V] (p q : V × V) :
    szegedySwap V p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl

/-- `szegedySwap V` is Hermitian. -/
theorem szegedySwap_isHermitian [DecidableEq V] : (szegedySwap V).IsHermitian := by
  ext p q; simp only [Matrix.conjTranspose_apply, szegedySwap_apply]; split_ifs <;> grind

/-- Explicit conjugate transpose identity `(szegedySwap V)ᴴ = szegedySwap V`. -/
theorem szegedySwap_conjTranspose [DecidableEq V] : (szegedySwap V)ᴴ = szegedySwap V :=
  szegedySwap_isHermitian

section FiniteSwap
variable [Fintype V] [DecidableEq V]

private theorem sum_szegedySwap_mul (p : V × V) (f : V × V → ℂ) :
    ∑ q : V × V, szegedySwap V p q * f q = f (p.2, p.1) := by
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp only [szegedySwap_apply, and_self, ↓reduceIte, one_mul]
  · intro q _ hq
    have hne : ¬ (p.1 = q.2 ∧ p.2 = q.1) := fun ⟨h1, h2⟩ => hq (Prod.ext h2.symm h1.symm)
    simp only [szegedySwap_apply, hne, ↓reduceIte, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `szegedySwap V` is an involution: `S * S = 1`. -/
theorem szegedySwap_mul_self : szegedySwap V * szegedySwap V = 1 := by
  ext p r
  rw [Matrix.mul_apply, sum_szegedySwap_mul, szegedySwap_apply, Matrix.one_apply]
  split_ifs <;> grind

/-- `szegedySwap V` belongs to the unitary group. -/
theorem szegedySwap_mem_unitaryGroup : szegedySwap V ∈ Matrix.unitaryGroup (V × V) ℂ :=
  szegedySwap_isHermitian.mem_unitaryGroup_of_mul_self szegedySwap_mul_self

/-- Action of `szegedySwap V` on a vector swaps its coordinates. -/
theorem szegedySwap_mulVec (ψ : V × V → ℂ) (p : V × V) :
    (szegedySwap V).mulVec ψ p = ψ (p.2, p.1) :=
  sum_szegedySwap_mul p ψ

/-- `(+1)`-eigencomponent `(ψ - S ψ) / 2` of an inert vector under `szegedyStep P`. -/
@[expose] noncomputable def szegedyInertPos (V : Type*) [Fintype V] [DecidableEq V]
    (ψ : V × V → ℂ) : V × V → ℂ :=
  (2⁻¹ : ℂ) • (ψ - (szegedySwap V).mulVec ψ)

/-- `(-1)`-eigencomponent `(ψ + S ψ) / 2` of an inert vector under `szegedyStep P`. -/
@[expose] noncomputable def szegedyInertNeg (V : Type*) [Fintype V] [DecidableEq V]
    (ψ : V × V → ℂ) : V × V → ℂ :=
  (2⁻¹ : ℂ) • (ψ + (szegedySwap V).mulVec ψ)

/-- The `±1` swap splitting satisfies `szegedyInertPos V ψ + szegedyInertNeg V ψ = ψ`. -/
theorem szegedyInertPos_add_neg (ψ : V × V → ℂ) :
    szegedyInertPos V ψ + szegedyInertNeg V ψ = ψ := by
  ext p
  simp only [szegedyInertPos, szegedyInertNeg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]; ring

/-- `szegedyInertPos V ψ` and `szegedyInertNeg V ψ` are orthogonal for every `ψ`. -/
theorem inner_szegedyInertPos_inertNeg (ψ : V × V → ℂ) :
    inner ℂ (WithLp.toLp 2 (szegedyInertPos V ψ)) (WithLp.toLp 2 (szegedyInertNeg V ψ)) = 0 := by
  rw [inner_toLp_eq_star_dotProduct, szegedyInertPos, szegedyInertNeg, star_smul, star_sub,
    smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_add, dotProduct_add,
    smul_eq_mul, smul_eq_mul, star_mulVec_dotProduct, star_mulVec_dotProduct,
    Matrix.mulVec_mulVec, szegedySwap_conjTranspose, szegedySwap_mul_self, Matrix.one_mulVec]
  ring

end FiniteSwap
end SwapOperator

attribute [simp, scoped grind =, szegedy_simps]
  szegedySwap_apply szegedySwap_conjTranspose szegedySwap_mul_self szegedySwap_mulVec
  szegedyInertPos_add_neg

attribute [szegedy_simps]
  inner_toLp_eq_star_dotProduct norm_sq_toLp_eq_star_dotProduct star_exp_I_ofReal

end Cslib.Quantum
