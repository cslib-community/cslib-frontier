/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity

/-!
# Noise stability with blocks of bits

The centered equality kernel on a block of bits is the sum of the nonconstant
Fourier characters paired at two inputs. Products of these kernels select exactly
the Fourier sets meeting the prescribed blocks and no others. We prove this by
subset Möbius inversion, using character orthogonality on the union of the blocks.

Each Fourier set contains at most the block size times the number of blocks it
meets. Thus a suitably weighted sum over blocks is bounded by the noise stability
of the original bit function. Applying hypercontractivity gives `blockNoise_le`.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The centered equality kernel on the bits of block `i`. -/
@[expose] noncomputable def blockKernel (x y : ι × κ → Bool) (i : ι) : ℝ :=
  (if (fun j => x (i, j)) = (fun j => y (i, j)) then (2 : ℝ) ^ Fintype.card κ else 0) - 1

private theorem prod_blockKernel_eq (x y : ι × κ → Bool) (S : Finset ι) :
    ∏ i ∈ S, blockKernel x y i =
      ∑ T : Finset (ι × κ) with T.image Prod.fst = S, chi ℝ T x * chi ℝ T y := by
  classical
  let g (U : Finset ι) := ∏ i ∈ U, blockKernel x y i
  let h (U : Finset ι) :=
    ∑ T : Finset (ι × κ) with T.image Prod.fst = U, chi ℝ T x * chi ℝ T y
  have he : subsetZeta g = subsetZeta h := by
    funext U
    have hf : univ.filter (fun T : Finset (ι × κ) => T.image Prod.fst ∈ U.powerset) =
        (U ×ˢ (univ : Finset κ)).powerset := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_powerset, image_subset_iff]
      simp only [Finset.subset_iff, mem_product, mem_univ, and_true]
    have heq : (∀ i ∈ U, (fun j => x (i, j)) = (fun j => y (i, j))) ↔
        ∀ p ∈ U ×ˢ (univ : Finset κ), x p = y p := by
      constructor
      · intro hxy p hp
        exact congrFun (hxy p.1 (mem_product.mp hp).1) p.2
      · intro hxy i hi
        exact funext fun j => hxy (i, j) (mem_product.mpr ⟨hi, mem_univ j⟩)
    unfold subsetZeta g h
    rw [← prod_add_one, sum_fiberwise_eq_sum_filter, hf, sum_powerset_chi_mul_chi]
    simp only [blockKernel, sub_add_cancel, prod_ite_zero, prod_const, ← pow_mul, card_product,
      card_univ, heq, Nat.mul_comm (Fintype.card κ)]
  exact congrFun ((subsetMobius_subsetZeta g).symm.trans
    ((congrArg subsetMobius he).trans (subsetMobius_subsetZeta h))) S

variable [DecidableEq κ]

private theorem expect_mul_blockKernel_eq (f : (ι × κ → Bool) → ℝ) (S : Finset ι) :
    (𝔼 x, 𝔼 y, f x * f y * ∏ i ∈ S, blockKernel x y i) =
      ∑ T : Finset (ι × κ) with T.image Prod.fst = S, fourierCoeff f T ^ 2 := by
  simp only [prod_blockKernel_eq, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [fourierCoeff, sq, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun y _ => by ring

/-- The block-weighted second moment is bounded by the hypercontractive power of
the mean whenever the block weight is at most the bit correlation raised to the
size of a block. -/
theorem blockNoise_le (f : (ι × κ → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    {θ a : ℝ} (hθ : θ ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 (θ ^ (2 * Fintype.card κ))) :
    (∑ S : Finset ι, a ^ #S * (𝔼 x, 𝔼 y, f x * f y * ∏ i ∈ S, blockKernel x y i)) ≤
      (𝔼 x, f x) ^ (2 / (1 + θ ^ 2) : ℝ) := by
  have hρ := pow_le_one₀ hθ.1 hθ.2 (n := 2)
  calc
    _ ≤ noiseStability (θ ^ 2) f := by
      rw [noiseStability_eq_sum, ← sum_fiberwise univ (fun T : Finset (ι × κ) => T.image Prod.fst)]
      refine sum_le_sum fun S _ => ?_
      rw [expect_mul_blockKernel_eq, mul_sum]
      refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub : T ⊆ S ×ˢ (univ : Finset κ) := by
        rw [← (mem_filter.mp hT).2]
        exact fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
      have hcard := card_le_card hsub
      rw [card_product, card_univ, Nat.mul_comm] at hcard
      refine (pow_le_pow_left₀ ha.1 ha.2 _).trans ?_
      rw [pow_mul, ← pow_mul]
      exact pow_le_pow_of_le_one (sq_nonneg _) hρ hcard
    _ ≤ lpNorm (1 + θ ^ 2) f ^ 2 := noiseStability_le_lpNorm_sq (sq_nonneg _) hρ f
    _ ≤ _ := by
      rw [lpNorm_of_nonneg _ fun x => (hf x).1, ← Real.rpow_mul_natCast (by
        exact expect_nonneg fun x _ => Real.rpow_nonneg (hf x).1 _),
        Nat.cast_ofNat, mul_comm _ (2 : ℝ), ← div_eq_mul_inv]
      exact Real.rpow_le_rpow (expect_nonneg fun x _ => Real.rpow_nonneg (hf x).1 _)
        (expect_le_expect fun x _ => Real.rpow_le_self_of_le_one (hf x).1 (hf x).2
          (by simp [sq_nonneg])) (by positivity)

end Cslib.Communication.Lifting
