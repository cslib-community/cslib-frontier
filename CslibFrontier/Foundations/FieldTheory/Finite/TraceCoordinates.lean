/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.QDegree
public import Mathlib.FieldTheory.Finite.Trace
import CslibFrontier.Foundations.Data.Nat.DigitSum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Trace.Basic

/-!
# Linear forms on an extension of finite fields as trace polynomials

Let `K` be a finite extension of degree `m` of a field `F` with `q` elements. Every `F`-linear form
on `K` is `u ↦ Tr (c * u)` for some `c`, and is the evaluation map of the polynomial
`∑ j < m, c ^ q ^ j * X ^ q ^ j`. So an `F`-linear bijection `K ≃ F ^ m` has trace polynomials as
coordinates, with linearly independent coefficients, and every such choice of coefficients gives a
bijection.

## Main definitions

* `Cslib.tracePolynomial`: the polynomial of `u ↦ Tr (c * u)`.

## Main results

* `Cslib.eval_tracePolynomial`, `Cslib.natDegree_tracePolynomial`,
  `Cslib.qDegree_tracePolynomial_le`: values and degrees.
* `Cslib.exists_eq_trace_mul`: every linear form is a trace form.
* `Cslib.exists_linearIndependent_eq_trace`, `Cslib.exists_linearEquiv_eq_trace`: the coordinates
  of linear bijections.
* `Cslib.exists_ne_zero_forall_dotProduct_eq_zero`: a proper subspace satisfies a linear equation.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Section 13.3.1
-/

public section

namespace Cslib

open Polynomial Finset Module Cslib.ForMathlib.Polynomial

variable (F : Type*) {K : Type*} [Field F] [Field K] [Finite K] [Algebra F K]

/-- The polynomial `∑ j < m, c ^ q ^ j * X ^ q ^ j` over an extension `K` of degree `m` of a field
`F` with `q` elements. Its value at `u` is the trace of `c * u`. -/
@[expose] noncomputable def tracePolynomial (c : K) : K[X] :=
  ∑ j ∈ range (finrank F K), C (c ^ Nat.card F ^ j) * X ^ Nat.card F ^ j

/-- The values of a trace polynomial. -/
@[simp] theorem eval_tracePolynomial (c u : K) :
    (tracePolynomial F c).eval u = algebraMap F K (Algebra.trace F K (c * u)) := by
  simp [tracePolynomial, FiniteField.algebraMap_trace_eq_sum_pow, eval_finsetSum, mul_pow]

include K in
private theorem one_lt_card : 1 < Nat.card F :=
  have := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F K)
  Finite.one_lt_card

omit [Finite K] in
theorem coeff_tracePolynomial (c : K) (d : ℕ) :
    (tracePolynomial F c).coeff d =
      ∑ j ∈ range (finrank F K), if d = Nat.card F ^ j then c ^ Nat.card F ^ j else 0 := by
  simp only [tracePolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

omit [Finite K] in
/-- The exponents of a trace polynomial are powers of the size of the base field. -/
theorem exists_eq_pow_of_coeff_tracePolynomial_ne_zero {c : K} {d : ℕ}
    (h : (tracePolynomial F c).coeff d ≠ 0) : ∃ j < finrank F K, d = Nat.card F ^ j := by
  rw [coeff_tracePolynomial] at h
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, mem_range.mp hj, by by_contra hd; simp [hd] at hne⟩

/-- A trace polynomial has `q`-degree at most one. -/
theorem qDegree_tracePolynomial_le (c : K) : qDegree (Nat.card F) (tracePolynomial F c) ≤ 1 :=
  qDegree_le_iff.mpr fun d hd => by
    obtain ⟨j, -, rfl⟩ := exists_eq_pow_of_coeff_tracePolynomial_ne_zero F hd
    rw [Nat.sum_digits_pow (one_lt_card F (K := K)).le]

/-- A nonzero trace polynomial has degree `q ^ (m - 1)`. -/
theorem natDegree_tracePolynomial {c : K} (hc : c ≠ 0) :
    (tracePolynomial F c).natDegree = Nat.card F ^ (finrank F K - 1) := by
  have hq := one_lt_card F (K := K)
  have := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F K)
  have hm : 0 < finrank F K := finrank_pos
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_) ?_
  · by_contra h
    obtain ⟨j, hj, rfl⟩ := exists_eq_pow_of_coeff_tracePolynomial_ne_zero F h
    exact absurd (Nat.pow_le_pow_right hq.le (by omega : j ≤ finrank F K - 1)) (by omega)
  · rw [coeff_tracePolynomial, sum_eq_single_of_mem (finrank F K - 1) (mem_range.mpr (by omega))
      fun j _ hj => ite_eq_right fun h => hj (Nat.pow_right_injective hq h).symm]
    rw [ite_eq_left rfl]
    exact pow_ne_zero _ hc

/-- **Linear forms are trace forms.** Every `F`-linear form on a finite extension of `F` is
`u ↦ Tr (c * u)` for some `c`. -/
theorem exists_eq_trace_mul (φ : K →ₗ[F] F) : ∃ c, ∀ u, φ u = Algebra.trace F K (c * u) := by
  have := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F K)
  have hn := traceForm_nondegenerate F K
  refine ⟨((Algebra.traceForm F K).toDual hn).symm φ, fun u => ?_⟩
  rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]

/-- **The coordinates of a linear bijection** `K ≃ F ^ m` are the trace forms of a linearly
independent family of elements of `K` [GuruswamiRudraSudan2025, Proposition 13.3.2, p. 281]. -/
theorem exists_linearIndependent_eq_trace {m : ℕ} (Φ : K ≃ₗ[F] (Fin m → F)) :
    ∃ c : Fin m → K, LinearIndependent F c ∧ ∀ u i, Φ u i = Algebra.trace F K (c i * u) := by
  choose c hc using fun i => exists_eq_trace_mul F (LinearMap.proj i ∘ₗ Φ.toLinearMap)
  have hc' (u : K) (i : Fin m) : Φ u i = Algebra.trace F K (c i * u) := hc i u
  refine ⟨c, Fintype.linearIndependent_iff.mpr fun a ha i => ?_, hc'⟩
  have h : ∑ k, a k * Φ (Φ.symm (Pi.single i 1)) k = 0 := by
    have hsum (u : K) : ∑ k, a k * Algebra.trace F K (c k * u) =
        Algebra.trace F K ((∑ k, a k • c k) * u) := by
      rw [sum_mul, map_sum]
      exact sum_congr rfl fun k _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    simp_rw [hc']
    rw [hsum, ha, zero_mul, map_zero]
  simpa [Pi.single_apply] using h

/-- A nonzero combination of linearly independent elements has a nonzero trace polynomial, of degree
`q ^ (m - 1)` [GuruswamiRudraSudan2025, Exercise 13.15(1), p. 288]. -/
theorem tracePolynomial_sum_smul_ne_zero {m : ℕ} {c : Fin m → K} (hc : LinearIndependent F c)
    {a : Fin m → F} (ha : a ≠ 0) :
    tracePolynomial F (∑ i, a i • c i) ≠ 0 ∧
      (tracePolynomial F (∑ i, a i • c i)).natDegree = Nat.card F ^ (finrank F K - 1) := by
  have h0 : ∑ i, a i • c i ≠ 0 := fun h =>
    ha (funext (Fintype.linearIndependent_iff.mp hc a h))
  have := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F K)
  have hdeg := natDegree_tracePolynomial F h0
  refine ⟨fun h => ?_, hdeg⟩
  rw [h, natDegree_zero] at hdeg
  exact (pow_pos Nat.card_pos _).ne hdeg

/-- The trace polynomial of a combination takes the values of the combination of trace forms. So it
is zero on all of `K` when the trace forms satisfy the equation with coefficients `a`
[GuruswamiRudraSudan2025, Exercise 13.15(2), p. 288]. -/
theorem eval_tracePolynomial_sum_smul {m : ℕ} (c : Fin m → K) (a : Fin m → F) (u : K) :
    (tracePolynomial F (∑ i, a i • c i)).eval u =
      algebraMap F K (∑ i, a i * Algebra.trace F K (c i * u)) := by
  rw [eval_tracePolynomial, sum_mul, map_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul])

/-- A proper subspace of `F ^ m` satisfies a nontrivial linear equation
[GuruswamiRudraSudan2025, Exercise 13.14, p. 288]. -/
theorem exists_ne_zero_forall_dotProduct_eq_zero {F : Type*} [Field F] {m : ℕ}
    {S : Submodule F (Fin m → F)} (hS : finrank F S < m) :
    ∃ a : Fin m → F, a ≠ 0 ∧ ∀ b ∈ S, ∑ i, a i * b i = 0 := by
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr (by
    rintro rfl
    rw [finrank_top, finrank_fin_fun] at hS
    exact hS.false)
  obtain ⟨φ, hφ, hle⟩ := S.exists_le_ker_of_lt_top hlt
  have hval (b : Fin m → F) : φ b = ∑ i, φ (Pi.single i 1) * b i := by
    have hb : b = ∑ i, b i • Pi.single i 1 := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hb, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => φ (Pi.single i 1), fun h => hφ (LinearMap.ext fun b => ?_), fun b hb => ?_⟩
  · rw [hval, LinearMap.zero_apply]
    exact sum_eq_zero fun i _ => by rw [show φ (Pi.single i 1) = 0 from congrFun h i, zero_mul]
  · rw [← hval]
    exact hle hb

/-- **Independent trace forms give a linear bijection** `K ≃ F ^ m`
[GuruswamiRudraSudan2025, Proposition 13.3.2, p. 281]. -/
theorem exists_linearEquiv_eq_trace {m : ℕ} (hm : finrank F K = m) {c : Fin m → K}
    (hc : LinearIndependent F c) :
    ∃ Φ : K ≃ₗ[F] (Fin m → F), ∀ u i, Φ u i = Algebra.trace F K (c i * u) := by
  have := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F K)
  let L : K →ₗ[F] (Fin m → F) :=
    LinearMap.pi fun i => (Algebra.trace F K) ∘ₗ LinearMap.mulLeft F (c i)
  have hL (u : K) (i : Fin m) : L u i = Algebra.trace F K (c i * u) := rfl
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun u hu => ?_
    have hspan := hc.span_eq_top_of_card_eq_finrank' (by simpa using hm.symm)
    refine (traceForm_nondegenerate F K).2 u fun x => ?_
    have hx : x ∈ Submodule.span F (Set.range c) := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact congrFun hu i
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq L hinj (by simpa using hm), hL⟩

/-- A linear bijection `K ≃ F ^ m` exists when `K` has degree `m` over `F`
[GuruswamiRudraSudan2025, Proposition 13.3.2, p. 281]. -/
theorem nonempty_linearEquiv_pi {m : ℕ} (hm : finrank F K = m) :
    Nonempty (K ≃ₗ[F] (Fin m → F)) :=
  have := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F K)
  ⟨LinearEquiv.ofFinrankEq _ _ (by simpa using hm)⟩

end Cslib
