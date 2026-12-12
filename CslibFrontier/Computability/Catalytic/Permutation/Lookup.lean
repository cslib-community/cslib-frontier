/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Tactic.Abel

/-!
# Catalytic lookup with two and three address blocks

A block may apply any permutation depending on just one party's input. The products
below act from right to left. Each identity holds for every initial state, including
an arbitrary output register. These are original bounds in this block model.

## Main results

* `exists_twoBlockIndex` uses a commutator to read a database of two equal halves.
* `exists_threeBlockQuadratic` evaluates any quadratic map using two arbitrary vectors
  as scratch space. Polarization avoids division by two.
* `exists_threeBlockIndex` looks up a bit in an `m` by `n` Boolean matrix with three
  data blocks and three address blocks on exactly `2 * (m + n) + 1` bits.
-/

public section

namespace Cslib.Catalytic

open Equiv QuadraticMap

universe u v

/-- On two halves of a database, a commutator implements INDEX within one bit of
the two-block lower bound. It restores each of its `Nat.card I` scratch bits. -/
theorem exists_twoBlockIndex (I : Type*) [Finite I] :
    ∃ (P : (I ⊕ I → Bool) → Perm ((I → Bool) × Bool)) (Q : I ⊕ I → Perm ((I → Bool) × Bool)),
      ∀ x y z t, (P x * Q y * (P x)⁻¹ * (Q y)⁻¹) (z, t) = (z, t ^^ x y) := by
  classical
  let _ := Fintype.ofFinite I
  let shift (a b : I → Bool) : Perm ((I → Bool) × Bool) :=
    prodShear (Equiv.addRight a) fun z => Equiv.addRight (b ⬝ᵥ z)
  let P (x : I ⊕ I → Bool) := shift (x ∘ Sum.inl) (x ∘ Sum.inr)
  let Q : I ⊕ I → Perm ((I → Bool) × Bool) :=
    Sum.elim (fun i => shift 0 (Pi.single i 1)) (fun i => shift (Pi.single i 1) 0)
  refine ⟨P, Q, fun x y z t => ?_⟩
  have he : P x * Q y * (P x)⁻¹ * (Q y)⁻¹ = Equiv.addRight (0, x y) := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply Perm.ext
    rintro ⟨u, b⟩
    cases y <;>
      simp [P, Q, shift, prodShear_apply, dotProduct_add, dotProduct_single,
        single_dotProduct, Bool.add_eq_xor, Bool.xor_comm, Bool.xor_left_comm, add_right_comm]
  rw [he]
  simp [Bool.add_eq_xor]

/-- With two arbitrary vectors `z,w`, three visits to each input suffice to add `Q v`
into the output. The data party knows only `Q` and the address party knows only `v`. -/
theorem exists_threeBlockQuadratic (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    ∃ (A C E : QuadraticMap R M N → Perm ((M × M) × N)) (B D F : M → Perm ((M × M) × N)),
      ∀ Q v, F v * E Q * D v * C Q * B v * A Q = Equiv.addRight ((0, 0), Q v) := by
  let data (f : M → M → N) : Perm ((M × M) × N) :=
    prodShear (Equiv.refl _) fun p => Equiv.addRight (f p.1 p.2)
  refine ⟨fun Q => data fun z w => polar Q z w - Q z,
    fun Q => data fun z _ => Q z,
    fun Q => data fun z w => -polar Q z w,
    fun v => Equiv.addRight ((v, 0), 0),
    fun v => Equiv.addRight ((-v, v), 0),
    fun v => Equiv.addRight ((0, -v), 0), ?_⟩
  intro Q v
  apply Perm.ext
  rintro ⟨⟨z, w⟩, t⟩
  simp only [Perm.mul_apply, data, prodShear_apply, refl_apply, coe_addRight, Prod.mk_add_mk,
    add_zero, add_neg_cancel_right]
  rw [polar_add_right]
  unfold polar
  congr 1
  abel

/-- Three address blocks implement INDEX on the full rectangle. The output bit is toggled
exactly when the addressed entry is set, independently of the initial scratch contents. -/
theorem exists_threeBlockIndex (I : Type u) (J : Type v) [Fintype I] [Fintype J] :
    ∃ (S : Type (max u v)) (_ : Fintype S),
      Fintype.card (S × Bool) = 2 ^ (2 * (Fintype.card I + Fintype.card J) + 1) ∧
      ∃ (A C E : (I × J → Bool) → Perm (S × Bool)) (B D F : I × J → Perm (S × Bool)),
        ∀ x y s t, (F y * E x * D y * C x * B y * A x) (s, t) = (s, t ^^ x y) := by
  classical
  let V := (I → Bool) × (J → Bool)
  let q (x : I × J → Bool) : QuadraticForm Bool V :=
    let b : (I → Bool) →ₗ[Bool] (J → Bool) →ₗ[Bool] Bool :=
      Matrix.toLinearMap₂' Bool (Matrix.of fun i j => x (i, j))
    LinearMap.BilinMap.toQuadraticMap
      (b.compl₁₂ (LinearMap.fst Bool _ _) (LinearMap.snd Bool _ _))
  let v (y : I × J) : V := (Pi.single y.1 1, Pi.single y.2 1)
  obtain ⟨A, C, E, B, D, F, h⟩ := exists_threeBlockQuadratic Bool V Bool
  refine ⟨V × V, inferInstance, ?_, A ∘ q, C ∘ q, E ∘ q, B ∘ v, D ∘ v, F ∘ v, ?_⟩
  · simp [V, two_mul, pow_add]
  · intro x y s t
    have eval : q x (v y) = x y :=
      Matrix.toLinearMap₂'Aux_single (RingHom.id Bool) (RingHom.id Bool)
        (Matrix.of fun i j => x (i, j)) y.1 y.2
    simp only [Function.comp_apply, h, eval, coe_addRight, Prod.mk_add_mk, Prod.mk_zero_zero,
      add_zero, Bool.add_eq_xor]

end Cslib.Catalytic
