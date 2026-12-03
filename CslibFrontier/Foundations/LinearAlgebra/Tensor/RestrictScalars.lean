/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, tensor rank under restriction of scalars)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descending a tensor rank decomposition

A rank decomposition over a finite extension of degree `d` gives one with at most `d²` times as
many terms over the base field. Expand the two input vectors in a basis and recover the output
with a linear functional sending one to one. This works when the characteristic divides `d`.

[OpenAI][OpenAI2026MatrixExponentNineFourths], §2.4, p. 10, powers a decomposition before
restricting scalars. Its proof expands three legs. The two-input expansion here adapts the
released Lean proof `MatrixExponent.Rectangle.descendWeighted` to arbitrary coefficient tensors.
-/

public section

namespace Cslib.Tensor

/-- Descending a rank witness costs at most the square of the extension degree, for any tensor
defined over the base field. -/
theorem Rank.restrictScalars {K L X Y Z : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] {T : Tensor K X Y Z} {r : ℕ} (h : Rank r (T.map (algebraMap K L))) :
    Rank (r * Module.finrank K L ^ 2) T := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  let d := Module.finrank K L
  let B := Module.finBasis K L
  have expand (u v w : L) :
      ∑ i : Fin d, ∑ j : Fin d, B.repr u i * B.repr v j * π (B i * B j * w) =
        π (u * v * w) := by
    conv_rhs => rw [← B.sum_repr u, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← B.sum_repr v, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [pow_two]
  let e : Fin r × Fin d × Fin d ≃ Fin (r * (d * d)) :=
    ((Equiv.refl (Fin r)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  refine ⟨Matrix.of (fun k x => B.repr (a (e.symm k).1 x) (e.symm k).2.1),
    Matrix.of (fun k y => B.repr (b (e.symm k).1 y) (e.symm k).2.2),
    Matrix.of (fun z k => π (B (e.symm k).2.1 * B (e.symm k).2.2 * c z (e.symm k).1)), ?_⟩
  funext x y z
  have hxyz := congrFun (congrFun (congrFun habc x) y) z
  rw [restrict_unit, Tensor.map_apply] at hxyz
  rw [restrict_unit, ← e.sum_comp]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type, expand, ← map_sum,
    hxyz, Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul, mul_one]

end Cslib.Tensor
