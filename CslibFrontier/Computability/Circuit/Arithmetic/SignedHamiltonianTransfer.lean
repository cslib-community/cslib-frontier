/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SignedHamiltonianFamily
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.FormulaGraph
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance

/-!
# Padding the signed Hamiltonian-cycle reduction

Splitting a vertex pads the Section 19 projection of [OpenAI2026HamiltonianPermanent]
to every larger order. This permits a bound on exact circuits for the signed polynomial
to be applied at each sufficiently large Hamiltonian-cycle order.
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open Cslib Cslib.Circuits.Arithmetic MvPolynomial

/-- At every order above a single polynomial threshold the signed polynomial is a projection of
the generic Hamiltonian-cycle polynomial. The threshold is independent of the coefficient ring. -/
theorem exists_eventual_hc_projection :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n m, p n ≤ m → ∀ (R : Type*) [CommRing R],
      IsProjection (MvPolynomial.map (Int.castRingHom R) (polynomial n)) ((hcFamily R).poly m) := by
  obtain ⟨p, hp, h⟩ := exists_polynomial_hamiltonian_projection
  refine ⟨p, hp, fun n m hm R _ => ?_⟩
  obtain ⟨k, hk, lab, hu, heq⟩ := h n
  obtain ⟨q, _, _⟩ := hu none
  rw [← heq R]
  refine IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le ?_ q.1 (by simpa using hk.trans hm)
  intro i j
  simp only [Matrix.of_apply]
  rcases lab i j with (_ | v) | b
  · exact ⟨.inr (-1), by simp⟩
  · exact .X v
  · cases b <;> simp

open Filter Real

/-- Choose one growing signed order for every cycle order. The slack in the
exponents pays for rounding up the signed order and the cost of substitution. -/
private theorem exists_signed_order {p : ℕ → ℕ} (hp : PolynomiallyBounded p)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      ∀ᶠ m : ℕ in atTop, p (n m) ≤ m ∧
        5 * (2 : ℝ) ^ ((m : ℝ) ^ δ) < 2 ^ ((n m : ℝ) ^ ε) := by
  obtain ⟨d, hd⟩ := hp
  let r : ℝ := (↑(d + 1) : ℝ)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let a := r / 2
  have ha : 0 < a := half_pos hr
  let n (m : ℕ) := ⌈(m : ℝ) ^ a⌉₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have he : 0 < a * ε := mul_pos ha hε
  refine ⟨a * ε / 2, half_pos he, n, hn, ?_⟩
  filter_upwards [hn.eventually hd, hn.eventually_ge_atTop 1, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_mul_rpow_add_le_rpow (half_lt_self hr) hr 2 0),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_mul_rpow_add_le_rpow (half_lt_self he) he 1 3)]
    with m hpSize hn1 hm hround hcost
  rw [add_zero] at hround
  rw [one_mul] at hcost
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨hpSize.trans ((Nat.pow_le_pow_right hn1 (Nat.le_succ d)).trans ?_), ?_⟩
  · have hnle : (n m : ℝ) ≤ (m : ℝ) ^ r := by
      refine (Nat.ceil_lt_add_one (Real.rpow_nonneg hm0 a)).le.trans (le_trans ?_ hround)
      rw [two_mul]
      exact add_le_add_right (Real.one_le_rpow (by exact_mod_cast hm) ha.le) _
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hnle (d + 1)).trans_eq
      (Real.rpow_inv_natCast_pow hm0 (Nat.succ_ne_zero d))
  · have hfive : (5 : ℝ) < 2 ^ (3 : ℝ) := by norm_num
    refine (mul_lt_mul_of_pos_right hfive (Real.rpow_pos_of_pos zero_lt_two _)).trans_le ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm (3 : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    refine hcost.trans ?_
    rw [Real.rpow_mul hm0]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) (Nat.le_ceil _) hε.le

/-- The exact Hamiltonian-cycle bound can use any hard family with polynomial-order
projections. In particular, the verifier defining that family need not use the local signed
machine. The strict inequality in the choice of order absorbs the factor five in the
projection, even with a nonstrict source bound. -/
theorem exists_exact_hc_bound_of_projected_family {K : Type*} [CommSemiring K] {σ : ℕ → Type*}
    (P : ∀ n, MvPolynomial (σ n) K) {p : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (project : ∀ n m, p n ≤ m → IsProjection (P n) ((hcFamily K).poly m))
    {ε : ℝ} (hε : 0 < ε)
    (hard : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ComputedWithin (P n) s →
      (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
      ComputedWithin ((hcFamily K).poly m) s → (2 : ℝ) ^ ((m : ℝ) ^ δ) < s := by
  obtain ⟨δ, hδ, n, hn, orders⟩ := exists_signed_order hp hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hn.eventually hard, orders] with m lower ho
  intro s hs
  have small := hs.of_isAffineProjection (project (n m) m ho.1).isAffineProjection
  have large := ho.2.trans_le (lower _ small)
  push_cast at large
  exact lt_of_mul_lt_mul_left large (by norm_num)

end Turing.MultiTapeTM.Universal.Signed
