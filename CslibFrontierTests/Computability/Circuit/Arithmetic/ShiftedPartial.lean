/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.KayalLowerBound
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Concrete Witnesses and Boundary Tests for `ShiftedPartial`

This strict `module` client test exercises only the public API of the
`CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial` modules and verifies:

1. Characteristic-`2` shifted partial derivative witness:
   `shiftedPartialDim (ZMod 2) 2 0 (X 0 ^ 2) = 1` (using divided-power `mvHasseDeriv`, whereas
   ordinary iterated derivatives vanish over `ZMod 2`).
2. Non-vacuity of `kayal_sum_pow_lower_bound` over `ZMod 2`: `rsDesignPoly (ZMod 2) 11 11 1`
   cannot be written as a single scalar-weighted power `c • Q ^ m` of a degree-`≤ 1` polynomial.
3. Non-vacuity of the prime-interval condition `100 * d ≤ q ≤ 200 * d` in the asymptotic depth-four
   lower bounds via Bertrand's postulate for every `d ≥ 1`.
4. Concrete `SPFormula` formal degree and bottom product fan-in witness, and instantiation of the
   asymptotic subexponential border depth-four lower bound over `ZMod 2`.
-/

public section

namespace CslibFrontierTests.ShiftedPartial

open Cslib Cslib.Circuits.Arithmetic Cslib.Combinatorics.Kakeya MvPolynomial
open scoped LaurentSeries

/-- Characteristic-`2` witness: `shiftedPartialDim (ZMod 2) 2 0 (X 0 ^ 2) = 1` (since the
order-`2` Hasse derivative of `X 0 ^ 2` is `1` over `ZMod 2`, with no `2!` denominator). -/
theorem witness_shiftedPartialDim_char2 :
    shiftedPartialDim (ZMod 2) 2 0 ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 1 := by
  have h1 : (1 : MvPolynomial (Fin 1) (ZMod 2)) ∈
      shiftedPartialSpace (ZMod 2) 2 0 ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) := by
    have hmem := monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace
      (R := ZMod 2) (k := 2) (ℓ := 0) ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2)
      (α := Finsupp.single 0 2) (β := 0) (by simp) (by simp)
    have hderiv : mvHasseDeriv (Finsupp.single (0 : Fin 1) 2)
        ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, mvHasseDeriv_monomial, tsub_self,
        Finsupp.support_single (hb := by decide), Finset.prod_singleton]
      simp
    simpa [hderiv] using hmem
  have hge : 1 ≤ shiftedPartialDim (ZMod 2) 2 0 ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) := by
    have hne : (⟨1, h1⟩ : shiftedPartialSpace (ZMod 2) 2 0
        ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2)) ≠ 0 := by
      intro h
      exact one_ne_zero (congrArg Subtype.val h)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hne⟩
  have hle : shiftedPartialDim (ZMod 2) 2 0 ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) ≤ 1 := by
    have hdeg : ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
    have hbound := shiftedPartialDim_le_card_monomials (F := ZMod 2) 2 0
      ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2)
    have hsub : ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2).totalDegree - 2 = 0 := by omega
    rw [hsub] at hbound
    simpa using hbound
  omega

/-- Non-vacuity of `kayal_sum_pow_lower_bound` in characteristic `2`: `rsDesignPoly (ZMod 2) 11 11`
at `k = 1` requires at least `2` summands in any representation as a sum of powers of degree-`≤ 1`
polynomials (since `min (11 ^ 1) (2 ^ 10) = 11 ≤ 6 * s.card`). -/
theorem witness_kayal_sum_pow_not_one_term_char2 :
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∀ (c : ZMod 2) (Q : MvPolynomial (Fin (11 * 11)) (ZMod 2)) (m : ℕ),
      Q.totalDegree ≤ 1 → rsDesignPoly (ZMod 2) 11 11 1 ≠ c • Q ^ m := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro c Q m hQ hrep
  have hlb := kayal_sum_pow_lower_bound (F := ZMod 2) (q := 11) (d := 11) (k := 1) (t := 1)
    le_rfl le_rfl le_rfl (by decide) ({()} : Finset Unit) (fun _ => c) (fun _ => Q) (fun _ => m)
    (fun _ _ => hQ) (by simpa using hrep)
  norm_num at hlb

/-- Non-vacuity of the prime-interval condition `100 * d ≤ q ≤ 200 * d` for every `d ≥ 1` via
Bertrand's postulate. -/
theorem witness_prime_in_interval {d : ℕ} (hd : 1 ≤ d) :
    ∃ q : ℕ, q.Prime ∧ 100 * d ≤ q ∧ q ≤ 200 * d := by
  obtain ⟨q, hqp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (100 * d) (by omega)
  exact ⟨q, hqp, hlo.le, by omega⟩

/-- Concrete `SPFormula` formal degree and bottom product fan-in witness: `X_0 * X_1` has
`formalDegree = 2`, `productDepth = 1`, and `HasBottomProdFanInLe 2`. -/
theorem witness_spFormula_mul2 :
    let F : SPFormula ℚ 2 := SPFormula.mul ![.input 0, .input 1]
    SPFormula.formalDegree F = 2 ∧ SPFormula.productDepth F = 1 ∧
      SPFormula.HasBottomProdFanInLe 2 F := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simp [SPFormula.productDepth_mul]
  · refine ⟨fun _ => le_rfl, fun j => ?_⟩
    fin_cases j <;> trivial

/-- Asymptotic subexponential border depth-four lower bound instantiated over `ZMod 2` at constant
bottom fan-in `t = 2` (`ε = 0`, `δ = 1 / 4`). -/
theorem witness_subexp_border_char2 :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * 2 * (Nat.log 2 (6 * d) + 3))
      1 ≤ k ∧
      ∀ (q : ℕ) [Fact q.Prime], 100 * d ≤ q → q ≤ 200 * d →
        ∀ (C : SPFormula (ZMod 2)⸨X⸩ (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe 2 C →
          SPFormula.formalDegree C ≤ d →
          Approximates (SPFormula.polynomial C) (rsDesignPoly (ZMod 2) q d k) →
          (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤ (C.nodeCount : ℝ) :=
  eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly (F := ZMod 2)
    (ε := 0) (δ := 1 / 4) (C₀ := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 2) (fun _ => by decide) (Filter.Eventually.of_forall fun _ => by simp)

end CslibFrontierTests.ShiftedPartial
