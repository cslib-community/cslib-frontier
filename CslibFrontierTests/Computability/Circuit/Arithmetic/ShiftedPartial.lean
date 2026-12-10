/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.KayalLowerBound
import Mathlib.NumberTheory.Bertrand

/-!
# Concrete Witnesses and Boundary Tests for `ShiftedPartial`

This strict `module` client test exercises only the public API of the
`CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial` modules and verifies:

1. Characteristic-`2` shifted partial derivative witness:
   `shiftedPartialDim (ZMod 2) 2 0 (X 0 ^ 2) = 1` (using divided-power `mvHasseDeriv`, whereas
   ordinary iterated derivatives vanish over `ZMod 2`).
2. Public `rsDesignPoly` homogeneity/degree interface (`isHomogeneous_rsDesignPoly`,
   `totalDegree_rsDesignPoly_le`) and non-vacuity of `kayal_sum_pow_lower_bound` over `ZMod 2`:
   `rsDesignPoly (ZMod 2) 11 11 1` cannot be written as a single scalar-weighted power `c • Q ^ m`
   of a degree-`≤ 1` polynomial.
3. Concrete `SPFormula` formal degree and bottom product fan-in witnesses, including both a
   `productDepth = 1` product gate, a `productDepth = 2` `ΣΠΣΠ` formula, and a boundary witness
   where `HasBottomProdFanInLe 1` fails (`¬ HasBottomProdFanInLe 1`).
4. End-to-end instantiation of the asymptotic subexponential border depth-four lower bound over
   `ZMod 2` with an explicit prime `q ∈ [100 * d, 200 * d]` produced via Bertrand's postulate.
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

/-- Public homogeneity and degree interface for `rsDesignPoly` in characteristic `2`. -/
theorem witness_rsDesignPoly_homogeneous_char2 :
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    (rsDesignPoly (ZMod 2) 11 11 1).IsHomogeneous 11 ∧
      (rsDesignPoly (ZMod 2) 11 11 1).totalDegree ≤ 11 :=
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  ⟨isHomogeneous_rsDesignPoly le_rfl, totalDegree_rsDesignPoly_le le_rfl⟩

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

/-- Concrete `SPFormula` witnesses at `productDepth = 1` and `productDepth = 2` (`ΣΠΣΠ`), checking
both satisfaction of `HasBottomProdFanInLe 2` and failure of `HasBottomProdFanInLe 1`. -/
theorem witness_spFormula_depth4_and_fanin_boundary :
    let F₁ : SPFormula ℚ 2 := SPFormula.mul ![.input 0, .input 1]
    let F₂ : SPFormula ℚ 2 :=
      SPFormula.add ![1] ![SPFormula.mul ![F₁, SPFormula.add ![1, 1] ![.input 0, .input 1]]]
    SPFormula.formalDegree F₁ = 2 ∧ SPFormula.productDepth F₁ = 1 ∧
      SPFormula.HasBottomProdFanInLe 2 F₁ ∧ ¬ SPFormula.HasBottomProdFanInLe 1 F₁ ∧
    SPFormula.formalDegree F₂ = 3 ∧ SPFormula.productDepth F₂ = 2 ∧
      SPFormula.HasBottomProdFanInLe 2 F₂ ∧ ¬ SPFormula.HasBottomProdFanInLe 1 F₂ := by
  let F₁ : SPFormula ℚ 2 := SPFormula.mul ![.input 0, .input 1]
  let F₂ : SPFormula ℚ 2 :=
    SPFormula.add ![1] ![SPFormula.mul ![F₁, SPFormula.add ![1, 1] ![.input 0, .input 1]]]
  have hpd₁ : SPFormula.productDepth F₁ = 1 := by simp [F₁, SPFormula.productDepth_mul]
  have hbot₁_2 : SPFormula.HasBottomProdFanInLe 2 F₁ := by
    refine ⟨fun _ => le_rfl, fun j => ?_⟩
    fin_cases j <;> trivial
  have hbot₁_not1 : ¬ SPFormula.HasBottomProdFanInLe 1 F₁ := fun h => by
    have := h.1 hpd₁; omega
  have hpd_mul : SPFormula.productDepth
      (SPFormula.mul ![F₁, SPFormula.add ![1, 1] ![.input 0, .input 1]]) = 2 := by
    simp [SPFormula.productDepth_mul, Fin.univ_succ, hpd₁, SPFormula.productDepth_add]
  refine ⟨by decide, hpd₁, hbot₁_2, hbot₁_not1, by decide, ?_, ?_, ?_⟩
  · simp [SPFormula.productDepth_add, Fin.univ_succ]
  · intro i
    fin_cases i
    refine ⟨fun h => by omega, fun j => ?_⟩
    fin_cases j
    · exact hbot₁_2
    · intro k; fin_cases k <;> trivial
  · intro h
    exact hbot₁_not1 ((h 0).2 0)

/-- End-to-end asymptotic subexponential border depth-four lower bound instantiated over `ZMod 2`
at constant bottom fan-in `t = 2` (`ε = 0`, `δ = 1 / 4`), instantiating an actual prime
`q ∈ [100 * d, 200 * d]` via Bertrand's postulate. -/
theorem witness_subexp_border_char2 :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * 2 * (Nat.log 2 (6 * d) + 3))
      ∃ (q : ℕ) (_ : Fact q.Prime), 100 * d ≤ q ∧ q ≤ 200 * d ∧ 1 ≤ k ∧
        ∀ (C : SPFormula (ZMod 2)⸨X⸩ (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe 2 C →
          SPFormula.formalDegree C ≤ d →
          Approximates (SPFormula.polynomial C) (rsDesignPoly (ZMod 2) q d k) →
          (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤ (C.nodeCount : ℝ) := by
  have hmain := eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly (F := ZMod 2)
    (ε := 0) (δ := 1 / 4) (C₀ := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 2) (fun _ => by decide) (Filter.Eventually.of_forall fun _ => by simp)
  filter_upwards [hmain, Filter.eventually_ge_atTop 1] with d ⟨hk1, hq_all⟩ hd1
  obtain ⟨q, hqp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (100 * d) (by omega)
  have : Fact q.Prime := ⟨hqp⟩
  exact ⟨q, ⟨hqp⟩, hlo.le, by omega, hk1, fun C hdepth hbot hdeg happrox =>
    hq_all q hlo.le (by omega) C hdepth hbot hdeg happrox⟩

end CslibFrontierTests.ShiftedPartial
