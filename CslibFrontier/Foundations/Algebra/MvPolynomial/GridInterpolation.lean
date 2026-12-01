/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Interpolation on a grid and Kronecker substitution

**Grid interpolation.** Let `w_0, …, w_D` be distinct points of a field and `L_a` the Lagrange
basis polynomials for them. A polynomial `P` in `N` variables of degree at most `D` in each
variable is determined by its values on the grid `{w_0, …, w_D}^N`:
`P(ξ) = ∑_a (∏_j L_{a_j}(ξ_j)) P(w_{a_1}, …, w_{a_N})`
(`Cslib.GridInterpolation.eval_eq_sum_grid`). The proof interpolates in the first variable and
inducts on the number of variables.

**Kronecker substitution** [OpenAI2026HamiltonianPermanent, proof of Theorem 11.2, "One binary
tensor for all Vandermonde matrices"]. For an integral polynomial `P` and the nodes `w_a = u₀^a`,
the value on the grid is `P(u₀^{a_1}, …, u₀^{a_N}) = ∑_s [u^s] P(u^{a_1}, …, u^{a_N}) u₀^s`.
Hence every value `P(ξ)` is a linear combination, with coefficients `∏_j L_{a_j}(ξ_j)` and `u₀^s`
that factor over the variables and the exponent, of the integers `[u^s] P(u^{a_1}, …, u^{a_N})`
(`Cslib.GridInterpolation.eval_eq_sum_kronecker`). This is the identity by which every
specialization of the symbolic minors is a rowwise restriction of one integer tensor.

## Main definitions

* `Cslib.GridInterpolation.lag`: the value `L_a(t)` of a Lagrange basis polynomial.
* `Cslib.GridInterpolation.kronecker`: the univariate polynomial `P(u^{a_1}, …, u^{a_N})`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 11.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.GridInterpolation

variable {F : Type} [Field F] {D : ℕ} (w : Fin (D + 1) → F)

/-- The value `L_a(t)` of the Lagrange basis polynomial of the node `w_a`. -/
@[expose] noncomputable def lag (a : Fin (D + 1)) (t : F) : F :=
  (Lagrange.basis univ w a).eval t

/-- **Univariate interpolation:** `f(t) = ∑_a L_a(t) f(w_a)` for `deg f ≤ D`. -/
theorem eval_eq_sum_lag (hw : Function.Injective w) (f : Polynomial F) (hf : f.natDegree ≤ D)
    (t : F) : f.eval t = ∑ a, lag w a t * f.eval (w a) := by
  have hdeg : f.degree < (univ : Finset (Fin (D + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf)
  conv_lhs => rw [Lagrange.eq_interpolate (hw.injOn) hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, lag, mul_comm]

/-- Substituting a constant for the first variable. -/
theorem eval_cons_eq {N : ℕ} (P : MvPolynomial (Fin (N + 1)) F) (c : F) (s : Fin N → F) :
    MvPolynomial.eval (Fin.cons c s : Fin (N + 1) → F) P =
      MvPolynomial.eval s ((MvPolynomial.finSuccEquiv F N P).eval (MvPolynomial.C c)) := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, Polynomial.eval_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp

theorem degreeOf_eval_C_le {N : ℕ} (P : MvPolynomial (Fin (N + 1)) F) (c : F) (j : Fin N) :
    MvPolynomial.degreeOf j ((MvPolynomial.finSuccEquiv F N P).eval (MvPolynomial.C c)) ≤
      MvPolynomial.degreeOf j.succ P := by
  classical
  rw [Polynomial.eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [← map_pow, MvPolynomial.degreeOf_C, add_zero]
  exact MvPolynomial.degreeOf_coeff_finSuccEquiv P j i

/-- **Interpolation on a grid:** a polynomial of degree at most `D` in each variable satisfies
`P(ξ) = ∑_a (∏_j L_{a_j}(ξ_j)) P(w_{a_1}, …, w_{a_N})`. -/
theorem eval_eq_sum_grid (hw : Function.Injective w) {N : ℕ} (P : MvPolynomial (Fin N) F)
    (hP : ∀ j, MvPolynomial.degreeOf j P ≤ D) (ξ : Fin N → F) :
    MvPolynomial.eval ξ P =
      ∑ a : Fin N → Fin (D + 1), (∏ j, lag w (a j) (ξ j)) * MvPolynomial.eval (w ∘ a) P := by
  induction N with
  | zero =>
    rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
    congr 2
    exact funext fun j => j.elim0
  | succ N ih =>
    have hξ : ξ = Fin.cons (ξ 0) (Fin.tail ξ) := (Fin.cons_self_tail ξ).symm
    -- interpolate in the first variable
    have h1 : MvPolynomial.eval ξ P = ∑ a₀, lag w a₀ (ξ 0) *
        MvPolynomial.eval (Fin.cons (w a₀) (Fin.tail ξ) : Fin (N + 1) → F) P := by
      rw [hξ, MvPolynomial.eval_eq_eval_mv_eval']
      rw [eval_eq_sum_lag w hw _ ?_ (ξ 0)]
      · refine sum_congr rfl fun a₀ _ => ?_
        rw [MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_zero, Fin.tail_cons]
      · refine (Polynomial.natDegree_map_le).trans ?_
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact hP 0
    rw [h1, ← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin (D + 1)) _ _ fun _ => rfl,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun a₀ _ => ?_
    rw [eval_cons_eq, ih _ (fun j => (degreeOf_eval_C_le P _ j).trans (hP j.succ)), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail]
    rw [← eval_cons_eq]
    have : (Fin.cons (w a₀) (w ∘ a) : Fin (N + 1) → F) = w ∘ Fin.cons a₀ a := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [this]
    ring

/-! ### Kronecker substitution -/

/-- The univariate polynomial `P(u^{a_1}, …, u^{a_N})`. -/
@[expose] noncomputable def kronecker {N : ℕ} (a : Fin N → ℕ) (P : MvPolynomial (Fin N) ℤ) :
    Polynomial ℤ :=
  MvPolynomial.aeval (fun j => (Polynomial.X : Polynomial ℤ) ^ a j) P

theorem eval_kronecker {N : ℕ} (a : Fin N → ℕ) (P : MvPolynomial (Fin N) ℤ) (u₀ : F) :
    Polynomial.eval₂ (Int.castRingHom F) u₀ (kronecker a P) =
      MvPolynomial.eval (fun j => u₀ ^ a j) (MvPolynomial.map (Int.castRingHom F) P) := by
  have h : (Polynomial.eval₂RingHom (Int.castRingHom F) u₀).comp
      (MvPolynomial.aeval (fun j => (Polynomial.X : Polynomial ℤ) ^ a j)).toRingHom =
      (MvPolynomial.eval fun j => u₀ ^ a j).comp (MvPolynomial.map (Int.castRingHom F)) :=
    MvPolynomial.ringHom_ext (fun n => by simp) (fun j => by simp)
  exact RingHom.congr_fun h P

theorem degreeOf_map_le {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (j : Fin N) :
    MvPolynomial.degreeOf j (MvPolynomial.map (Int.castRingHom F) P) ≤
      MvPolynomial.degreeOf j P :=
  MvPolynomial.degreeOf_le_iff.2 fun m hm =>
    MvPolynomial.degreeOf_le_iff.1 le_rfl m (MvPolynomial.support_map_subset _ _ hm)

/-- **Kronecker substitution and grid interpolation** [OpenAI2026HamiltonianPermanent, proof of
Theorem 11.2]: if `1, u₀, …, u₀^D` are distinct and `P` has degree at most `D` in each variable,
then `P(ξ) = ∑_a (∏_j L_{a_j}(ξ_j)) ∑_{s ≤ S} [u^s] P(u^{a_1}, …, u^{a_N}) u₀^s` whenever all the
substituted polynomials have degree at most `S`. -/
theorem eval_eq_sum_kronecker (u₀ : F) (hu : Function.Injective fun a : Fin (D + 1) => u₀ ^ (a : ℕ))
    {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (hP : ∀ j, MvPolynomial.degreeOf j P ≤ D) {S : ℕ}
    (hS : ∀ a : Fin N → Fin (D + 1), (kronecker (fun j => (a j : ℕ)) P).natDegree ≤ S)
    (ξ : Fin N → F) :
    MvPolynomial.eval ξ (MvPolynomial.map (Int.castRingHom F) P) =
      ∑ a : Fin N → Fin (D + 1), (∏ j, lag (fun b => u₀ ^ (b : ℕ)) (a j) (ξ j)) *
        ∑ s ∈ range (S + 1), ((kronecker (fun j => (a j : ℕ)) P).coeff s : F) * u₀ ^ s := by
  rw [eval_eq_sum_grid _ hu _ (fun j => (degreeOf_map_le P j).trans (hP j)) ξ]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  have h := Polynomial.eval₂_eq_sum_range' (Int.castRingHom F) (Nat.lt_succ_of_le (hS a)) u₀
  rw [eval_kronecker] at h
  exact h

end Cslib.GridInterpolation
