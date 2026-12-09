/-
Copyright (c) 2026 Goran Zuzic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Goran Zuzic, Alexey Cherepanov
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Index

/-!
# Uniform Fiber Cardinality of Surjective Finite Additive Homomorphisms

`AddMonoidHom.card_fiber_mul_card_of_surjective`: for a surjective homomorphism `Ψ : V →+ W`
between finite additive commutative groups, every fiber `{v : V | Ψ v = w}` satisfies
`|fiber w| * |W| = |V|`.
-/

public section

/-- For any surjective additive group homomorphism `Ψ : V →+ W` between finite additive commutative
groups, every fiber `{v : V | Ψ v = w}` satisfies `|fiber w| * |W| = |V|`. -/
theorem AddMonoidHom.card_fiber_mul_card_of_surjective {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W] [DecidableEq W]
    (Ψ : V →+ W) (hSurj : Function.Surjective Ψ) (w : W) :
    (Finset.univ.filter (fun v : V => Ψ v = w)).card * Fintype.card W = Fintype.card V := by
  have hPart := Finset.card_eq_sum_card_fiberwise
    (f := fun v : V => Ψ v) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hSumEq : (∑ y : W, (Finset.univ.filter (fun v : V => Ψ v = y)).card) =
      (Finset.univ.filter (fun v : V => Ψ v = w)).card * Fintype.card W := by
    calc
      (∑ y : W, (Finset.univ.filter (fun v : V => Ψ v = y)).card)
          = ∑ _y : W, (Finset.univ.filter (fun v : V => Ψ v = w)).card :=
            Finset.sum_congr rfl fun y _ =>
              AddMonoidHom.card_fiber_eq_of_mem_range Ψ (hSurj y) (hSurj w)
      _ = (Finset.univ.filter (fun v : V => Ψ v = w)).card * Fintype.card W := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [← hSumEq, ← hPart, Finset.card_univ]
