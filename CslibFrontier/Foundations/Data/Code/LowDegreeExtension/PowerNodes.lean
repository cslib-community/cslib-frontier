/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LowDegreeExtension

/-!
# Low-degree extensions at power nodes

Take distinct nodes `u₀^0, u₀^1, …, u₀^D` of a field `F` and an integral polynomial `P` in `N`
variables of degree at most `D` in each variable. At a grid point, the value
`P(u₀^{a_1}, …, u₀^{a_N})` is the univariate integral polynomial `P(t^{a_1}, …, t^{a_N})`, a
substitution of powers of one variable as in `MvPolynomial.coeff_aeval_X_pow`, evaluated at `u₀`.
Interpolating on the grid (`Cslib.Code.eval_eq_lowDegreeExtension`), every value `P(ξ)` is a linear
combination of the integers `[t^k] P(t^{a_1}, …, t^{a_N})`, with coefficients
`(∏_j L_{a_j}(ξ_j)) u₀^k` that factor over the variables and the exponent
(`Cslib.Code.eval_map_eq_lowDegreeExtension_powers`).

This is the identity behind "one binary tensor for all Vandermonde matrices" in the proof of
Theorem 11.2 of [OpenAI2026HamiltonianPermanent]: by it, every specialization of the symbolic
minors is a rowwise restriction of one integer tensor. The tensor, its binary encoding and the
rest of Theorem 11.2 are not formalized here.

## Main results

* `Cslib.Code.eval_map_eq_lowDegreeExtension_powers`: interpolation at the power nodes, through
  the coefficients of the power substitutions.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 11.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F : Type*} [Field F] {D N S : ℕ}

/-- **Interpolation at power nodes** [OpenAI2026HamiltonianPermanent, proof of Theorem 11.2]: if
`u₀^0, …, u₀^D` are distinct and the integral polynomial `P` has degree at most `D` in each
variable, then `P(ξ)` is the low-degree extension, along the nodes `u₀^a`, of the grid values
`∑_{k ≤ S} [t^k] P(t^{a_1}, …, t^{a_N}) u₀^k`, whenever all the substituted polynomials have
degree at most `S`. Unfolded,
`P(ξ) = ∑_a (∑_{k ≤ S} [t^k] P(t^{a_1}, …, t^{a_N}) u₀^k) ∏_j L_{a_j}(ξ_j)`. -/
theorem eval_map_eq_lowDegreeExtension_powers (u₀ : F)
    (hu : Function.Injective fun a : Fin (D + 1) => u₀ ^ (a : ℕ))
    {P : MvPolynomial (Fin N) ℤ} (hP : ∀ j, P.degreeOf j ≤ D)
    (hS : ∀ a : Fin N → Fin (D + 1),
      (MvPolynomial.aeval (fun j => (X : ℤ[X]) ^ (a j : ℕ)) P).natDegree ≤ S)
    (ξ : Fin N → F) :
    MvPolynomial.eval ξ (MvPolynomial.map (Int.castRingHom F) P) =
      lowDegreeExtension ⟨fun a : Fin (D + 1) => u₀ ^ (a : ℕ), hu⟩
        (fun a => ∑ k ∈ range (S + 1),
          ((MvPolynomial.aeval (fun j => (X : ℤ[X]) ^ (a j : ℕ)) P).coeff k : F) * u₀ ^ k) ξ := by
  have hdeg (j : Fin N) : (MvPolynomial.map (Int.castRingHom F) P).degreeOf j ≤
      Fintype.card (Fin (D + 1)) - 1 := by
    rw [Fintype.card_fin, Nat.add_sub_cancel]
    exact MvPolynomial.degreeOf_le_iff.2 fun μ hμ =>
      MvPolynomial.degreeOf_le_iff.1 (hP j) μ (MvPolynomial.support_map_subset _ _ hμ)
  rw [eval_eq_lowDegreeExtension _ hdeg ξ]
  refine congrFun (congrArg (lowDegreeExtension _) (funext fun a => ?_)) ξ
  have h : (eval₂RingHom (Int.castRingHom F) u₀).comp
      (MvPolynomial.aeval fun j => (X : ℤ[X]) ^ (a j : ℕ)).toRingHom =
      (MvPolynomial.eval fun j => u₀ ^ (a j : ℕ)).comp (MvPolynomial.map (Int.castRingHom F)) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun j => by simp)
  exact (RingHom.congr_fun h P).symm.trans
    (eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hS a)) u₀)

end Cslib.Code
