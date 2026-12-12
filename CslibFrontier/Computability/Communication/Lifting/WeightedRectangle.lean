/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.BalancedCorrelation
public import CslibFrontier.Computability.Communication.Lifting.BlockNoise
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
import CslibFrontier.Computability.Communication.Lifting.OrthogonalEstimate
import CslibFrontier.Computability.Communication.Lifting.WeightedExpansion
import CslibFrontier.Computability.Communication.Lifting.WeightParameter

/-!
# The weighted Möbius rectangle lemma

Alice has one block of bits per coordinate and Bob has one balanced table per
coordinate. Project a rectangle onto the lookup bits by averaging over each fiber.
Under the uniform product distribution, multiplying by the number of output strings
normalizes this restriction to a conditional expectation.

For blocks of at least four bits the squarefree coefficients have a dimension-free
weighted ℓ₁ bound with a strict gain in the row density. The proof separates
orthogonality on Bob's side from hypercontractivity on Alice's side. The result also
holds for a product of two functions taking values in the unit interval.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The lookup bits with the coordinates of Alice's word grouped into blocks. -/
@[expose] def balancedLookup (x : ι × κ → Bool) (y : ι → BalancedTable (κ → Bool))
    (i : ι) : Bool :=
  decide ((fun j => x (i, j)) ∈ (y i).val)

private theorem correlation (hk : 0 < Fintype.card κ) (S T : Finset ι)
    (x x' : ι × κ → Bool) :
    (𝔼 y : ι → BalancedTable (κ → Bool),
      chi ℝ S (balancedLookup x y) * chi ℝ T (balancedLookup x' y)) =
    if S = T then (∏ i ∈ S, blockKernel x x' i) /
      ((2 : ℝ) ^ Fintype.card κ - 1) ^ S.card else 0 := by
  have he : Even (Fintype.card (κ → Bool)) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact even_two.pow_of_ne_zero (by omega)
  have h (U : Finset ι) (a : ι × κ → Bool) (b : ι → BalancedTable (κ → Bool)) :
      chi ℝ U (balancedLookup a b) = balancedChar U (fun i j => a (i, j)) b := by
    simp only [chi_eq_prod_signVal, signVal, balancedLookup, decide_eq_true_eq,
      balancedChar, balancedSign]
  simp only [h]
  rw [expect_balancedChar_mul he]
  simp only [prod_div_distrib, prod_const, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, blockKernel]

/-- Even with Alice's input fixed, every output string has mass `2 ^ (-n)` under
the uniform choice of Bob's balanced tables. Thus multiplication by `2 ^ n`
normalizes the weighted mass of each fiber in the rectangle lemma. -/
theorem expect_balancedLookup_eq (hk : 0 < Fintype.card κ)
    (x : ι × κ → Bool) (z : ι → Bool) :
    (𝔼 y, if balancedLookup x y = z then (1 : ℝ) else 0) = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  have h (S : Finset ι) :
      (𝔼 y, chi ℝ S (balancedLookup x y)) = if S = ∅ then 1 else 0 := by
    by_cases hs : S = ∅
    · subst S
      simpa using correlation hk ∅ ∅ x x
    simpa [hs] using correlation hk S ∅ x x
  apply eq_inv_of_mul_eq_one_left
  rw [expect_mul]
  simp only [ite_mul, one_mul, zero_mul, ← sum_chi_mul_chi, expect_sum_comm, ← expect_mul, h]
  simp

private theorem weighted_char_sum (hk : 4 ≤ Fintype.card κ)
    (f : (ι × κ → Bool) → ℝ) (b : (ι → BalancedTable (κ → Bool)) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hb : ∀ y, b y ∈ Set.Icc 0 1)
    {θ w : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hw : w ^ 2 / (2 ^ Fintype.card κ - 1) ≤ θ ^ (2 * Fintype.card κ)) :
    ∑ S : Finset ι, |𝔼 x, 𝔼 y, f x * b y * chi ℝ S (balancedLookup x y)| * w ^ S.card ≤
      (𝔼 x, f x) ^ (1 / (1 + θ ^ 2) : ℝ) * Real.sqrt (𝔼 y, b y) := by
  have hf' := expect_nonneg (s := univ) fun x _ => (hf x).1
  have hb' := expect_nonneg (s := univ) fun y _ => (hb y).1
  have hq : 0 ≤ (2 : ℝ) ^ Fintype.card κ - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h := sq_weighted_sum_le_of_orthogonal
    (fun S x y => chi ℝ S (balancedLookup x y))
    (fun S x x' => (∏ i ∈ S, blockKernel x x' i) / ((2 : ℝ) ^ Fintype.card κ - 1) ^ S.card)
    (correlation (by omega)) f b w
  apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hf' _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hb', ← Real.rpow_mul_natCast hf', mul_comm,
    show (1 : ℝ) / (1 + θ ^ 2) * ↑(2 : ℕ) = 2 / (1 + θ ^ 2) by push_cast; ring]
  refine h.trans ?_
  have hn := blockNoise_le f hf hθ ⟨div_nonneg (sq_nonneg w) hq, hw⟩
  simp only [mul_div_assoc', ← expect_div, div_pow, div_mul_eq_mul_div] at hn ⊢
  refine (mul_le_mul_of_nonneg_left hn (expect_nonneg fun y _ => sq_nonneg (b y))).trans ?_
  exact mul_le_mul_of_nonneg_right (expect_le_expect fun y _ => sq_le (hb y).1 (hb y).2)
    (Real.rpow_nonneg hf' _)

/-- There is an absolute exponent strictly above one half for Alice. At block size
`k ≥ 4` the radius is `(5/4)^(k/4)`. For indicators of two sets the two expectations
on the right are exactly the marginal densities of the rectangle. -/
theorem weighted_mobius_rectangle :
    ∃ η : ℝ, 1 / 2 < η ∧ ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι]
      [DecidableEq κ], 4 ≤ Fintype.card κ →
      ∀ (f : (ι × κ → Bool) → ℝ) (b : (ι → BalancedTable (κ → Bool)) → ℝ),
      (∀ x, f x ∈ Set.Icc 0 1) → (∀ y, b y ∈ Set.Icc 0 1) →
      ∃ c : Finset ι → ℝ,
        (∀ z : ι → Bool, evalMultilinear c z =
          𝔼 x, 𝔼 y, if balancedLookup x y = z then 2 ^ Fintype.card ι * f x * b y else 0) ∧
        ∑ S, |c S| * ((5 / 4 : ℝ) ^ ((Fintype.card κ : ℝ) / 4)) ^ S.card ≤
          (𝔼 x, f x) ^ η * Real.sqrt (𝔼 y, b y) := by
  obtain ⟨θ, hθ, hw⟩ := weighted_index_parameters
  refine ⟨1 / (1 + θ ^ 2), ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hθ.1, hθ.2]
  intro ι κ _ _ _ _ hk f b hf hb
  obtain ⟨c, hc, hle⟩ := exists_weighted_expansion
    (fun S => 𝔼 x, 𝔼 y, f x * b y * chi ℝ S (balancedLookup x y))
    (show 0 ≤ (5 / 4 : ℝ) ^ ((Fintype.card κ : ℝ) / 4) by positivity)
  exact ⟨c, fun z => (hc z).trans (sum_expect_mul_chi f b balancedLookup z),
    hle.trans (weighted_char_sum hk f b hf hb ⟨hθ.1.le, hθ.2.le⟩ (hw _ hk))⟩

end Cslib.Communication.Lifting
