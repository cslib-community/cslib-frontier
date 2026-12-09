/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent polynomial embedding, truncation, and base change for Laurent series

This module provides three foundational constructions on formal Laurent series `R⸨X⸩` over a
semiring `R`:

* Embedding Laurent polynomials `R[T;T⁻¹]` into formal Laurent series `R⸨X⸩` via the canonical
  ring homomorphism `Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial`, preserving every
  integer-indexed coefficient.
* Finite-prefix truncation (`Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt`):
  since the support of a formal Laurent series is bounded below in `ℤ`, every series agrees with
  some Laurent polynomial on all exponents strictly below any integer cutoff `n`.
* Coefficientwise base change (`Cslib.RingTheory.LaurentSeries.mapHom`): lifting any ring
  homomorphism `φ : K →+* L` to a ring homomorphism `K⸨X⸩ →+* L⸨X⸩`, which preserves injectivity.

## Main definitions

* `Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial`: the canonical ring homomorphism
  `R[T;T⁻¹] →+* R⸨X⸩`.
* `Cslib.RingTheory.LaurentSeries.mapHom`: the coefficientwise ring homomorphism
  `K⸨X⸩ →+* L⸨X⸩` induced by a ring homomorphism `φ : K →+* L`.

## Main results

* `Cslib.RingTheory.LaurentSeries.coeff_ofLaurentPolynomial`: coefficient formula for
  `ofLaurentPolynomial`.
* `Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt`: every Laurent series agrees
  with a Laurent polynomial on all exponents strictly below `n : ℤ`.
* `Cslib.RingTheory.LaurentSeries.coeff_mapHom`: coefficient formula for `mapHom`.
* `Cslib.RingTheory.LaurentSeries.mapHom_injective`: `mapHom φ` is injective whenever `φ` is
  injective.
-/

public section

open scoped LaurentPolynomial LaurentSeries

namespace Cslib.RingTheory.LaurentSeries

/-- The canonical ring homomorphism embedding Laurent polynomials `R[T;T⁻¹]` into formal Laurent
series `R⸨X⸩`, mapping each monomial `C r * T n` to `HahnSeries.single n r`. -/
noncomputable def ofLaurentPolynomial {R : Type*} [Semiring R] :
    R[T;T⁻¹] →+* R⸨X⸩ :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C
    { toFun := fun n => HahnSeries.single (Multiplicative.toAdd n) 1
      map_one' := rfl
      map_mul' := fun m n => by
        simp [HahnSeries.single_mul_single] }
    fun r n => show Commute _ _ by
      simp [Commute, SemiconjBy, HahnSeries.C_apply, HahnSeries.single_mul_single]

/-- The `i`-th coefficient of `ofLaurentPolynomial x` equals the `i`-th coefficient of `x`. -/
@[simp] theorem coeff_ofLaurentPolynomial {R : Type*} [Semiring R]
    (x : R[T;T⁻¹]) (i : ℤ) :
    (ofLaurentPolynomial x).coeff i = x.coeff i := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n r =>
    rw [ofLaurentPolynomial, AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.coeff_single]
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.coeff_single,
      Finsupp.single_apply, eq_comm]

/-- Every formal Laurent series agrees with some Laurent polynomial on all exponents strictly
below any integer cutoff `n : ℤ`. -/
theorem exists_laurentPolynomial_agree_lt {R : Type*} [Semiring R]
    (c : R⸨X⸩) (n : ℤ) :
    ∃ p : R[T;T⁻¹], ∀ i < n, (ofLaurentPolynomial p).coeff i = c.coeff i := by
  refine ⟨∑ k ∈ Finset.Ico c.order n, AddMonoidAlgebra.single k (c.coeff k), fun i hi => ?_⟩
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [coeff_ofLaurentPolynomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_Ico]
  split_ifs with h
  · rfl
  · exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm

/-- The ring homomorphism `K⸨X⸩ →+* L⸨X⸩` induced by applying a ring homomorphism `φ : K →+* L`
coefficientwise. -/
@[expose] noncomputable def mapHom {K L : Type*} [Semiring K] [Semiring L]
    (φ : K →+* L) : K⸨X⸩ →+* L⸨X⸩ where
  toFun s := s.map φ
  map_one' := HahnSeries.map_one (φ : K →*₀ L)
  map_mul' _ _ := HahnSeries.map_mul (φ : K →ₙ+* L)
  map_zero' := HahnSeries.map_zero (φ : ZeroHom K L)
  map_add' _ _ := HahnSeries.map_add (φ : K →+ L)

/-- The `i`-th coefficient of `mapHom φ s` equals `φ (s.coeff i)`. -/
@[simp] theorem coeff_mapHom {K L : Type*} [Semiring K] [Semiring L]
    (φ : K →+* L) (s : K⸨X⸩) (i : ℤ) :
    (mapHom φ s).coeff i = φ (s.coeff i) :=
  rfl

/-- Base change along an injective ring homomorphism induces an injective map on formal Laurent
series. -/
theorem mapHom_injective {K L : Type*} [Semiring K] [Semiring L]
    {φ : K →+* L} (hφ : Function.Injective φ) :
    Function.Injective (mapHom φ) := fun _ _ h =>
  HahnSeries.ext <| funext fun i => hφ <| congrArg (fun f : L⸨X⸩ => f.coeff i) h

end Cslib.RingTheory.LaurentSeries
