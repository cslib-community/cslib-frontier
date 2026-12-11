/-
Copyright (c) 2026 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent polynomials as Laurent series and base change

A Laurent polynomial in `T` is read as a Laurent series in `X` with the same coefficients
(`Cslib.ForMathlib.LaurentPolynomial.toLaurentSeries`, and over any semiring
`Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial`), every Laurent series agrees with a Laurent
polynomial below any given power (`LaurentSeries.exists_laurentPolynomial_coeff_eq`,
`Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt`), and any ring homomorphism
lifts coefficientwise to formal Laurent series while preserving injectivity
(`Cslib.RingTheory.LaurentSeries.mapHom`, `Cslib.RingTheory.LaurentSeries.mapHom_injective`).

## Main definitions

* `Cslib.ForMathlib.LaurentPolynomial.toLaurentSeries`: the ring homomorphism `R[T;T⁻¹] →+* R⸨X⸩`.
* `Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial`: the canonical ring homomorphism
  `R[T;T⁻¹] →+* R⸨X⸩` over any semiring.
* `Cslib.RingTheory.LaurentSeries.mapHom`: the coefficientwise ring homomorphism `K⸨X⸩ →+* L⸨X⸩`.

## Main results

* `Cslib.ForMathlib.LaurentPolynomial.coeff_toLaurentSeries`: it keeps the coefficients.
* `LaurentSeries.exists_laurentPolynomial_coeff_eq`: truncation of a Laurent series.
* `Cslib.RingTheory.LaurentSeries.coeff_ofLaurentPolynomial`,
  `Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt`.
* `Cslib.RingTheory.LaurentSeries.coeff_mapHom`,
  `Cslib.RingTheory.LaurentSeries.mapHom_injective`.
-/

public section

open scoped LaurentPolynomial LaurentSeries

namespace Cslib.ForMathlib.LaurentPolynomial

variable {R : Type*} [CommSemiring R]

/-- A Laurent polynomial, read as a Laurent series with the same coefficients. -/
noncomputable def toLaurentSeries : R[T;T⁻¹] →+* R⸨X⸩ :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C
    { toFun := fun n => HahnSeries.single n.toAdd 1
      map_one' := rfl
      map_mul' := fun a b => by rw [HahnSeries.single_mul_single, toAdd_mul, one_mul] }
    fun _ _ => Commute.all _ _

/-- The Laurent series of a Laurent polynomial has the same coefficients. -/
@[simp] theorem coeff_toLaurentSeries (x : R[T;T⁻¹]) (i : ℤ) :
    (toLaurentSeries x).coeff i = x.coeff i := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T n a =>
    classical
    rw [← LaurentPolynomial.single_eq_C_mul_T, toLaurentSeries,
      AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    change a * (HahnSeries.single n (1 : R)).coeff i = _
    rw [HahnSeries.coeff_single]
    by_cases h : i = n
    · simp [h]
    · simp [h, Ne.symm h]

end Cslib.ForMathlib.LaurentPolynomial

namespace LaurentSeries

variable {R : Type*} [CommRing R]

/-- Every Laurent series agrees below any given power with a Laurent polynomial. -/
theorem exists_laurentPolynomial_coeff_eq (c : R⸨X⸩) (n : ℤ) :
    ∃ c' : R[T;T⁻¹], ∀ i < n,
      (Cslib.ForMathlib.LaurentPolynomial.toLaurentSeries c').coeff i = c.coeff i := by
  classical
  refine ⟨.ofCoeff <| Finsupp.onFinset (Finset.Ico c.order n)
    (fun i => if i < n then c.coeff i else 0) fun i hi => ?_, fun i hi => ?_⟩
  · split_ifs at hi with h
    · exact Finset.mem_Ico.2 ⟨not_lt.1 fun h' => hi (HahnSeries.coeff_eq_zero_of_lt_order h'), h⟩
    · exact absurd rfl hi
  · rw [Cslib.ForMathlib.LaurentPolynomial.coeff_toLaurentSeries]
    simp [hi]

end LaurentSeries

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
