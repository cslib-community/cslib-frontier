/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.Field.ZMod

/-!
# Parity of an affine system with parameters

An expansion term in a witness parity test counts the solutions of a binary affine
system modulo two. The unknowns include both the mask input and the internal gate values.
The parameters may range over any vector space over the binary field.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.sum_prod_affine` eliminates the unknowns in one
  term. Either the parity vanishes identically or it is the product of exactly as many
  affine forms as there are equations in excess of the number of unknown bits.

This is an original lemma for witness projection.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

local notation "F" => ZMod 2

private theorem prod_eq_indicator_one {E : Type*} [Fintype E] (f : E → F) :
    (∏ i, f i) = if f = 1 then 1 else 0 := by
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ZMod.ne_one_iff_eq_zero.mp hi)

/-- Count the solutions in `y` of the equations `A i (x, y) = 1` modulo two. A rank defect
in the unknown columns makes every fiber even. At full column rank, the coordinates in the
quotient by the column space give the residual affine tests on `x`. -/
theorem sum_prod_affine {X Y E : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y]
    [Module F Y] [Fintype Y] [Fintype E] (A : E → (X × Y →ᵃ[F] F)) :
    (fun x => ∑ y : Y, ∏ i, A i (x, y)) = 0 ∨
      ∃ (p : ℕ) (B : Fin p → (X →ᵃ[F] F)), p + Module.finrank F Y = Fintype.card E ∧
        ∀ x, (∑ y : Y, ∏ i, A i (x, y)) = ∏ j, B j x := by
  classical
  let C : X × Y →ᵃ[F] (E → F) := AffineMap.pi A
  let M := C.linear.comp (LinearMap.inr F X Y)
  let b := AffineMap.const F X (1 : E → F) - C.comp (LinearMap.inl F X Y).toAffineMap
  -- The equations are M y = b x. Each nonempty fiber has as many elements as the kernel.
  have hcount (x : X) : (∑ y : Y, ∏ i, A i (x, y)) =
      if b x ∈ LinearMap.range M then
        (0 : F) ^ (Module.finrank F Y - Module.finrank F (LinearMap.range M)) else 0 := by
    have hsys (y : Y) : C (x, y) = 1 ↔ M y = b x := by
      have h : C (x, y) = M y + C (x, 0) := by
        simpa [vadd_eq_add, M] using C.map_vadd (x, 0) (0, y)
      rw [h]
      exact eq_sub_iff_add_eq.symm
    change (∑ y : Y, ∏ i, C (x, y) i) = _
    simp_rw [prod_eq_indicator_one, hsys]
    split
    · next h =>
      rw [Finset.sum_boole, M.card_filter_eq_card_ker h, M.card_ker_eq_pow_sub_finrank,
        ZMod.card, Nat.cast_pow, ZMod.natCast_self]
    · next h => exact Finset.sum_eq_zero fun y _ => ite_eq_right fun hy => h ⟨y, hy⟩
  by_cases hr : Module.finrank F (LinearMap.range M) = Module.finrank F Y
  · right
    let Q := (E → F) ⧸ LinearMap.range M
    let e := (Module.finBasis F Q).equivFun
    let D := e.toLinearMap.comp (LinearMap.range M).mkQ
    let B (j : Fin (Module.finrank F Q)) :=
      AffineMap.const F X (1 : F) - ((LinearMap.proj j).comp D).toAffineMap.comp b
    refine ⟨_, B, ?_, fun x => ?_⟩
    · rw [← hr, Submodule.finrank_quotient_add_finrank, Module.finrank_pi]
    · have hB : (fun j => B j x) = 1 ↔ b x ∈ LinearMap.range M := by
        change 1 - e ((LinearMap.range M).mkQ (b x)) = 1 ↔ _
        rw [sub_eq_self, map_eq_zero_iff e e.injective, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
      rw [hcount, hr, Nat.sub_self, pow_zero, prod_eq_indicator_one (fun j => B j x)]
      exact ite_cond_congr (propext hB.symm)
  · left
    have hlt := lt_of_le_of_ne M.finrank_range_le hr
    funext x
    simp [hcount, zero_pow (Nat.sub_pos_of_lt hlt).ne']

end Cslib.Circuits.Boolean.WitnessProjection
