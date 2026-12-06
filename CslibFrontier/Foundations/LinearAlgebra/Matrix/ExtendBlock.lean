/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, zero-extension of matrix blocks)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul

/-!
# Extension of a matrix block by zero

`Matrix.extendBlock` puts a matrix on specified rows and columns of a larger square matrix and
fills the remaining entries with zero. When the index maps are injective, this extension
preserves addition and subtraction, preserves multiplication along a shared middle map, and
restricts bilinear forms to the supported block.

## Main definitions

* `Matrix.extendBlock`: the extension of a block along its row and column maps.

## Main results

* `Matrix.submatrix_extendBlock` and `Matrix.extendBlock_eq_zero`: the entries of the extension.
* `Matrix.eq_extendBlock`: a matrix is determined by the block it extends and its zero entries.
* `Matrix.extendBlock_zero`, `Matrix.extendBlock_add`, `Matrix.extendBlock_sub` and
  `Matrix.extendBlock_mul`: extension commutes with the matrix operations.
* `Matrix.dotProduct_mulVec_eq_of_submatrix`: bilinear forms restrict to the supported block.
-/

public section

namespace Matrix

variable {ι κ κ' ν : Type*}

/-- The square matrix that carries `R` on the rows `f` and the columns `g`, and vanishes
elsewhere. -/
noncomputable def extendBlock {α : Type*} [Zero α] (f : κ → ι) (g : κ' → ι)
    (R : Matrix κ κ' α) : Matrix ι ι α :=
  Matrix.of (Function.extend f (fun a => Function.extend g (R a) 0) 0)

section ExtendBlock

variable {α : Type*} [Zero α] {f : κ → ι} {g : κ' → ι}

/-- For injective `f` and `g`, the entry of `extendBlock f g R` at `(f a, g b)` is `R a b`. -/
theorem extendBlock_apply_apply (hf : Function.Injective f) (hg : Function.Injective g)
    (R : Matrix κ κ' α) (a : κ) (b : κ') : extendBlock f g R (f a) (g b) = R a b := by
  simp only [extendBlock, of_apply, hf.extend_apply, hg.extend_apply]

/-- For injective `f` and `g`, the block of `extendBlock f g R` on the rows `f` and the columns
`g` is `R`. -/
theorem submatrix_extendBlock (hf : Function.Injective f) (hg : Function.Injective g)
    (R : Matrix κ κ' α) : (extendBlock f g R).submatrix f g = R :=
  Matrix.ext fun a b => extendBlock_apply_apply hf hg R a b

/-- `extendBlock f g R` vanishes at `(i, j)` when `i` is not in the range of `f` or `j` is not in
the range of `g`. -/
theorem extendBlock_eq_zero (R : Matrix κ κ' α) {i j : ι} (h : i ∉ Set.range f ∨ j ∉ Set.range g) :
    extendBlock f g R i j = 0 := by
  classical
  simp only [extendBlock, of_apply]
  rcases h with h | h
  · rw [Function.extend_apply' _ _ _ h]
    rfl
  · by_cases hi : ∃ a, f a = i
    · rw [Function.extend_def, dite_eq_left hi, Function.extend_apply' _ _ _ h]
      rfl
    · rw [Function.extend_apply' _ _ _ hi]
      rfl

/-- A matrix with the specified block and zero elsewhere is the extension of that block. -/
theorem eq_extendBlock (hf : Function.Injective f) (hg : Function.Injective g)
    {R : Matrix κ κ' α} {M : Matrix ι ι α} (h : ∀ a b, M (f a) (g b) = R a b)
    (hzero : ∀ i j, i ∉ Set.range f ∨ j ∉ Set.range g → M i j = 0) :
    M = extendBlock f g R := by
  ext i j
  by_cases hi : i ∈ Set.range f
  · by_cases hj : j ∈ Set.range g
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [h, extendBlock_apply_apply hf hg]
    · rw [hzero _ _ (Or.inr hj), extendBlock_eq_zero R (Or.inr hj)]
  · rw [hzero _ _ (Or.inl hi), extendBlock_eq_zero R (Or.inl hi)]

/-- Extending a zero block gives the zero matrix. -/
@[simp] theorem extendBlock_zero : extendBlock f g (0 : Matrix κ κ' α) = 0 := by
  change of (Function.extend f (fun _ => Function.extend g (fun _ => (0 : α)) (fun _ => 0))
    (fun _ _ => 0)) = 0
  simp only [Function.extend_const]
  rfl

end ExtendBlock

/-- Block extension along injective maps preserves addition. -/
theorem extendBlock_add {α : Type*} [AddZeroClass α] {f : κ → ι} {g : κ' → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (R S : Matrix κ κ' α) :
    extendBlock f g (R + S) = extendBlock f g R + extendBlock f g S :=
  (eq_extendBlock hf hg (fun a b => by simp only [Matrix.add_apply, extendBlock_apply_apply hf hg])
    fun i j hij => by simp only [Matrix.add_apply, extendBlock_eq_zero _ hij, add_zero]).symm

/-- Block extension along injective maps preserves subtraction. -/
theorem extendBlock_sub {α : Type*} [AddGroup α] {f : κ → ι} {g : κ' → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (R S : Matrix κ κ' α) :
    extendBlock f g (R - S) = extendBlock f g R - extendBlock f g S :=
  (eq_extendBlock hf hg (fun a b => by simp only [Matrix.sub_apply, extendBlock_apply_apply hf hg])
    fun i j hij => by simp only [Matrix.sub_apply, extendBlock_eq_zero _ hij, sub_zero]).symm

/-- Block extension preserves multiplication when the two blocks share the middle index map. -/
theorem extendBlock_mul {α : Type*} [NonUnitalNonAssocSemiring α] [Fintype κ'] [Fintype ι]
    {f : κ → ι} {g : κ' → ι} {h : ν → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hh : Function.Injective h)
    (R : Matrix κ κ' α) (S : Matrix κ' ν α) :
    extendBlock f h (R * S) = extendBlock f g R * extendBlock g h S := by
  refine (eq_extendBlock hf hh (fun a b => ?_) fun i j hij => ?_).symm
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    exact Fintype.sum_of_injective g hg _ _
      (fun z hz => by rw [extendBlock_eq_zero S (Or.inl hz), mul_zero])
      (fun z => by rw [extendBlock_apply_apply hf hg, extendBlock_apply_apply hg hh])
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases hij with hi | hj
    · rw [extendBlock_eq_zero R (Or.inl hi), zero_mul]
    · rw [extendBlock_eq_zero S (Or.inr hj), mul_zero]

/-- If `M` carries `R` on the rows `f` and the columns `g`, both injective, and vanishes elsewhere,
the bilinear form of `M` at `v` and `w` equals the bilinear form of `R` at `v ∘ f` and `w ∘ g`. -/
theorem dotProduct_mulVec_eq_of_submatrix {ι' α : Type*} [NonUnitalNonAssocSemiring α]
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {R : Matrix κ κ' α} {M : Matrix ι ι' α} {f : κ → ι} {g : κ' → ι'}
    (hf : Function.Injective f) (hg : Function.Injective g) (hMR : M.submatrix f g = R)
    (hM : ∀ i j, i ∉ Set.range f ∨ j ∉ Set.range g → M i j = 0) (v : ι → α) (w : ι' → α) :
    v ⬝ᵥ M *ᵥ w = (v ∘ f) ⬝ᵥ R *ᵥ (w ∘ g) := by
  simp only [dotProduct, mulVec, Function.comp_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun i hi => by simp [hM i _ (Or.inl hi)])
    fun a => congrArg (v (f a) * ·) ?_).symm
  exact Fintype.sum_of_injective g hg _ _ (fun j hj => by simp [hM _ j (Or.inr hj)])
    fun b => by rw [← hMR, submatrix_apply]

end Matrix
