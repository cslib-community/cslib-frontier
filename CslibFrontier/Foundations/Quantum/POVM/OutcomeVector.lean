/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2

/-!
# Square-root measurement branches

The square root of a POVM effect sends the input vector to an unnormalized branch vector.
Its squared norm is the Born weight. For a pair of local outcomes the square root is the
Kronecker product of the local square roots.

## Main definitions

* `Cslib.Quantum.POVM.sqrtEffect`, `Cslib.Quantum.POVM.outcomeVector`: square-root effects and
  unnormalized pure-state branches.
* `Cslib.Quantum.POVM.ofKraus`: build a POVM from sub-normalized Kraus factors
  `∑ a, (K a)ᴴ * K a ≤ 1` by absorbing the positive semidefinite slack into a designated outcome.

## Main results

* `Cslib.Quantum.POVM.norm_outcomeVector_sq`: the branch weight is the outcome probability for a
  unit input.
* `Cslib.Quantum.POVM.sqrtEffect_kronecker`: the square-root update for independent local
  measurements.
* `Cslib.Quantum.POVM.ofKraus_effect_ge`, `Cslib.Quantum.POVM.gram_kronecker_le_ofKraus_prob`:
  each `ofKraus` effect dominates `(K a)ᴴ * K a`, and joint Born probabilities dominate the
  Gram-matrix Kronecker expectations.
-/

public section

namespace Cslib.Quantum.POVM

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {A B ι κ : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- The square root `√E_a` of an effect. -/
@[expose] noncomputable def sqrtEffect (M : POVM A ι) (a : A) : Matrix ι ι ℂ :=
  CFC.sqrt (M.effect a)

theorem sqrtEffect_mul_self (M : POVM A ι) (a : A) : M.sqrtEffect a * M.sqrtEffect a = M.effect a :=
  CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef a))

theorem conjTranspose_sqrtEffect (M : POVM A ι) (a : A) : (M.sqrtEffect a)ᴴ = M.sqrtEffect a :=
  (CFC.sqrt_nonneg (M.effect a)).isSelfAdjoint.star_eq

/-- The unnormalized pure-state branch `√E_a ψ`. -/
@[expose] noncomputable def outcomeVector (M : POVM A ι) (ψ : EuclideanSpace ℂ ι)
    (a : A) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (M.sqrtEffect a *ᵥ ψ.ofLp)

/-- Its squared norm is the Born weight of the outcome, also for an unnormalized input. -/
theorem norm_outcomeVector_sq (M : POVM A ι) (ψ : EuclideanSpace ℂ ι) (a : A) :
    ‖M.outcomeVector ψ a‖ ^ 2 = M.prob ψ a := by
  apply Complex.ofReal_injective
  rw [ofReal_prob, Complex.ofReal_pow,
    ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq,
    outcomeVector, WithLp.ofLp_toLp, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    conjTranspose_sqrtEffect, sqrtEffect_mul_self]

variable [Fintype B] [Fintype κ] [DecidableEq κ]

/-- The positive square root of a product effect is the product of its local square roots. -/
theorem sqrtEffect_kronecker (M : POVM A ι) (N : POVM B κ) (a : A) (b : B) :
    (M.kronecker N).sqrtEffect (a, b) = M.sqrtEffect a ⊗ₖ N.sqrtEffect b := by
  apply (CFC.sqrt_eq_iff _ _ ((M.kronecker N).posSemidef (a, b)).nonneg
    (((CFC.sqrt_nonneg (M.effect a)).posSemidef.kronecker
      (CFC.sqrt_nonneg (N.effect b)).posSemidef).nonneg)).2
  change (M.sqrtEffect a ⊗ₖ N.sqrtEffect b) * (M.sqrtEffect a ⊗ₖ N.sqrtEffect b) =
    M.effect a ⊗ₖ N.effect b
  rw [← mul_kronecker_mul, sqrtEffect_mul_self, sqrtEffect_mul_self]

/-- Build a POVM from sub-normalized Kraus operators `K a` satisfying `∑ a, (K a)ᴴ * K a ≤ 1`,
absorbing the positive semidefinite remainder `1 - ∑ a, (K a)ᴴ * K a` into outcome `a₀`. -/
@[expose] noncomputable def ofKraus [DecidableEq A] (a₀ : A) (K : A → Matrix ι ι ℂ)
    (hrem : (1 - ∑ a, (K a)ᴴ * K a).PosSemidef) : POVM A ι where
  effect a := (K a)ᴴ * K a + if a = a₀ then 1 - ∑ a', (K a')ᴴ * K a' else 0
  posSemidef a := (Matrix.posSemidef_conjTranspose_mul_self (K a)).add <| by
    split_ifs
    · exact hrem
    · exact Matrix.PosSemidef.zero
  sum_effect := by simp [Finset.sum_add_distrib]

/-- Every effect of `POVM.ofKraus` dominates `(K a)ᴴ * K a` in the Loewner order. -/
theorem ofKraus_effect_ge [DecidableEq A] (a₀ : A) (K : A → Matrix ι ι ℂ)
    (hrem : (1 - ∑ a, (K a)ᴴ * K a).PosSemidef) (a : A) :
    ((ofKraus a₀ K hrem).effect a - (K a)ᴴ * K a).PosSemidef := by
  simp only [ofKraus, add_sub_cancel_left]
  split_ifs
  · exact hrem
  · exact Matrix.PosSemidef.zero

/-- Joint Born probabilities of `POVM.ofKraus` dominate the corresponding Gram-matrix Kronecker
expectations. -/
theorem gram_kronecker_le_ofKraus_prob [DecidableEq A] [DecidableEq B]
    (a₀ : A) (b₀ : B) (KA : A → Matrix ι ι ℂ) (KB : B → Matrix κ κ ℂ)
    (hA : (1 - ∑ a, (KA a)ᴴ * KA a).PosSemidef)
    (hB : (1 - ∑ b, (KB b)ᴴ * KB b).PosSemidef)
    (ψ : EuclideanSpace ℂ (ι × κ)) (a : A) (b : B) :
    (star ψ.ofLp ⬝ᵥ ((((KA a)ᴴ * KA a) ⊗ₖ ((KB b)ᴴ * KB b)) *ᵥ ψ.ofLp)).re ≤
      ((ofKraus a₀ KA hA).kronecker (ofKraus b₀ KB hB)).prob ψ (a, b) := by
  let MA := ofKraus a₀ KA hA
  let MB := ofKraus b₀ KB hB
  have hdecomp : MA.effect a ⊗ₖ MB.effect b - ((KA a)ᴴ * KA a) ⊗ₖ ((KB b)ᴴ * KB b) =
      (MA.effect a - (KA a)ᴴ * KA a) ⊗ₖ MB.effect b +
        ((KA a)ᴴ * KA a) ⊗ₖ (MB.effect b - (KB b)ᴴ * KB b) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
    ring
  have hdiff : (MA.effect a ⊗ₖ MB.effect b - ((KA a)ᴴ * KA a) ⊗ₖ ((KB b)ᴴ * KB b)).PosSemidef := by
    rw [hdecomp]
    exact ((ofKraus_effect_ge a₀ KA hA a).kronecker (MB.posSemidef b)).add
      ((Matrix.posSemidef_conjTranspose_mul_self (KA a)).kronecker (ofKraus_effect_ge b₀ KB hB b))
  have hnn : 0 ≤ (star ψ.ofLp ⬝ᵥ
      ((MA.effect a ⊗ₖ MB.effect b - ((KA a)ᴴ * KA a) ⊗ₖ ((KB b)ᴴ * KB b)) *ᵥ ψ.ofLp)).re :=
    (Complex.nonneg_iff.mp (hdiff.dotProduct_mulVec_nonneg ψ.ofLp)).1
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
  exact sub_nonneg.mp hnn

end Cslib.Quantum.POVM
