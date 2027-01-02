/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearStateMachineObservability
public import CslibFrontier.Foundations.Data.Code.LinearStateMachineReachability
public import CslibFrontier.Foundations.Data.Code.RationalSeries
public import CslibFrontier.Foundations.Data.Code.TrellisLinear
import CslibFrontier.Foundations.Data.Code.LinearStateMachineRank
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Linear state machines with a given response

Every matrix of quotients of polynomials, whose denominators have constant term one, is the response
of a linear state machine. If row `i` has the common denominator `σ i`, its part of the state is a
shift register of length `μ i`, and the feedback coefficients are those of `σ i`. Keeping only the
states reachable from zero, and then identifying states that are not distinguishable, gives an
irreducible and observable machine.

## Main definitions

* `Cslib.Code.LinearStateMachine.realization`: the machine with one shift register for each row.

## Main results

* `Cslib.Code.LinearStateMachine.coe_mul_response_realization`: its response.
* `Cslib.Code.LinearStateMachine.exists_irreducible_observable`: every machine has the response of
  an irreducible and observable one.
* `Cslib.Code.LinearStateMachine.exists_response_eq`: every matrix with full row rank and rational
  entries is the response of a lossless, irreducible and observable machine.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 14.17–14.19, pp. 509–511][Roth2006]
-/

public section

open Matrix PowerSeries Finset

namespace Cslib.Code.LinearStateMachine

variable {F : Type*} {k n m : ℕ}

section

variable [CommRing F]

/-- To compute the response it is enough to solve `R (I - xP) = xB`. -/
private theorem response_eq_of_mul_eq (G : LinearStateMachine F k n m)
    {R : Matrix (Fin k) (Fin m) (PowerSeries F)}
    (h : R * (1 - (X : PowerSeries F) • G.P.map C) = (X : PowerSeries F) • G.B.map C) :
    G.response = R * G.Q.map C + G.D.map C := by
  rw [response, ← h, mul_nonsing_inv_cancel_right _ _ G.isUnit_det]

/-- One shift register for each row, as in [Roth2006], Problems 14.17 and 14.18, pp. 509–511. The
register of row `i` has `μ i` cells, and its last cell receives the input. The matrix `P` has the
companion matrix of the reversed `σ i` as block `i`. -/
@[expose] def realization (σ : Fin k → Polynomial F) (ω : Fin k → Fin n → Polynomial F)
    (μ : Fin k → ℕ) : LinearStateMachine F k n (∑ i, μ i) where
  P := (Matrix.of fun a b : (i : Fin k) × Fin (μ i) =>
    if a.1 = b.1 then
      (if (a.2 : ℕ) = b.2 + 1 then 1 else 0) -
        if (b.2 : ℕ) + 1 = μ b.1 then (σ b.1).coeff (μ a.1 - a.2) else 0
    else 0).submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm
  B := (Matrix.of fun (i : Fin k) (b : (i : Fin k) × Fin (μ i)) =>
    if b.1 = i ∧ (b.2 : ℕ) + 1 = μ b.1 then 1 else 0).submatrix id finSigmaFinEquiv.symm
  Q := (Matrix.of fun (a : (i : Fin k) × Fin (μ i)) (j : Fin n) =>
    (ω a.1 j).coeff (μ a.1 - a.2) - (ω a.1 j).coeff 0 * (σ a.1).coeff (μ a.1 - a.2)).submatrix
      finSigmaFinEquiv.symm id
  D := Matrix.of fun i j => (ω i j).coeff 0

private theorem coe_eq_sum {p : Polynomial F} {m : ℕ} (h : p.natDegree ≤ m) :
    (p : PowerSeries F) = C (p.coeff 0) + ∑ r : Fin m, X ^ (m - r : ℕ) * C (p.coeff (m - r)) := by
  have e : p = ∑ r ∈ range (m + 1), Polynomial.C (p.coeff r) * Polynomial.X ^ r := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)]
  have e' := congrArg (Polynomial.coeToPowerSeries.ringHom (R := F)) e
  rw [map_sum, sum_range_succ'] at e'
  simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
    Polynomial.coe_X, pow_zero, mul_one] at e'
  rw [e', add_comm, ← Fin.sum_univ_eq_sum_range
    (fun r => C (p.coeff (r + 1)) * (X : PowerSeries F) ^ (r + 1)) m, ← Equiv.sum_comp Fin.revPerm]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.revPerm_apply, Fin.val_rev, show m - (r + 1 : ℕ) + 1 = m - r by omega, mul_comm]

/-- [Roth2006], Problems 14.17 and 14.18, pp. 509–511. Entry `(i, j)` of the response is the
quotient of `ω i j` by `σ i`. The case of one row and one column is Problem 14.17. Each `μ i` only
has to bound the degrees in row `i`. -/
theorem coe_mul_response_realization {σ : Fin k → Polynomial F} {ω : Fin k → Fin n → Polynomial F}
    {μ : Fin k → ℕ} (h₀ : ∀ i, (σ i).coeff 0 = 1) (hσ : ∀ i, (σ i).natDegree ≤ μ i)
    (hω : ∀ i j, (ω i j).natDegree ≤ μ i) (i : Fin k) (j : Fin n) :
    (σ i : PowerSeries F) * (realization σ ω μ).response i j = ω i j := by
  let τ (i : Fin k) : PowerSeries F := invOfUnit (σ i) 1
  have hτ (i : Fin k) : (σ i : PowerSeries F) * τ i = 1 :=
    mul_invOfUnit _ _ (by rw [Polynomial.constantCoeff_coe, h₀, Units.val_one])
  let R : Matrix (Fin k) (Fin (∑ i, μ i)) (PowerSeries F) :=
    (Matrix.of fun (i : Fin k) (b : (i : Fin k) × Fin (μ i)) =>
      if b.1 = i then X ^ (μ b.1 - b.2 : ℕ) * τ i else 0).submatrix id finSigmaFinEquiv.symm
  have hR : R * (1 - (X : PowerSeries F) • (realization σ ω μ).P.map C) =
      (X : PowerSeries F) • (realization σ ω μ).B.map C := by
    ext1 i q
    obtain ⟨⟨i', c⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    simp only [R, realization, Matrix.submatrix_apply, Matrix.of_apply, id,
      Matrix.smul_apply, Matrix.map_apply,
      Equiv.symm_apply_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single i fun a ha => sum_eq_zero fun r _ => by
      rw [ite_eq_right ha, zero_mul]]
    by_cases hi : i' = i
    swap
    · simp [hi, Ne.symm hi]
    subst hi
    simp only [↓reduceIte, true_and]
    have hc := c.isLt
    by_cases hlast : (c : ℕ) + 1 = μ i'
    · have hne (r : Fin (μ i')) : (r : ℕ) ≠ μ i' := by omega
      have hs := congrArg (· * τ i') (coe_eq_sum (hσ i'))
      simp only [hτ, h₀, map_one, add_mul, one_mul, sum_mul] at hs
      simp only [hlast, hne, ↓reduceIte, zero_sub, map_neg, map_one, mul_one]
      rw [show μ i' - (c : ℕ) = 1 by omega, pow_one]
      calc _ = X * (τ i' + ∑ r : Fin (μ i'), X ^ (μ i' - r : ℕ) * C ((σ i').coeff (μ i' - r)) *
            τ i') := by
            rw [mul_add, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
            congr 1
            exact sum_congr rfl fun r _ => by ring
        _ = X := by rw [← hs, mul_one]
    · simp only [hlast, ↓reduceIte, sub_zero, map_zero, mul_zero]
      rw [Fintype.sum_eq_single ⟨c + 1, by omega⟩ fun r hr => by
        rw [ite_eq_right fun h => hr (Fin.ext h)]; simp]
      simp only [↓reduceIte, map_one, mul_one]
      rw [show μ i' - (c : ℕ) = μ i' - (c + 1) + 1 by omega, pow_succ]
      ring
  rw [response_eq_of_mul_eq _ hR, Matrix.add_apply, Matrix.mul_apply, ← finSigmaFinEquiv.sum_comp,
    Fintype.sum_sigma, Fintype.sum_eq_single i fun a ha => sum_eq_zero fun r _ => by
      simp [R, ha]]
  simp only [R, realization, Matrix.submatrix_apply, Matrix.of_apply, id,
    Matrix.map_apply, Equiv.symm_apply_apply, ↓reduceIte]
  rw [coe_eq_sum (hω i j), mul_add, mul_sum]
  have h₁ (r : Fin (μ i)) : (σ i : PowerSeries F) * (X ^ (μ i - r : ℕ) * τ i *
      C ((ω i j).coeff (μ i - r) - (ω i j).coeff 0 * (σ i).coeff (μ i - r))) =
      X ^ (μ i - r : ℕ) * C ((ω i j).coeff (μ i - r)) -
        C ((ω i j).coeff 0) * (X ^ (μ i - r : ℕ) * C ((σ i).coeff (μ i - r))) := by
    rw [map_sub, map_mul]
    linear_combination (X ^ (μ i - r : ℕ) * (C ((ω i j).coeff (μ i - r)) -
      C ((ω i j).coeff 0) * C ((σ i).coeff (μ i - r)))) * hτ i
  simp only [h₁]
  rw [sum_sub_distrib, ← mul_sum]
  have hs := coe_eq_sum (hσ i)
  rw [h₀, map_one] at hs
  linear_combination C ((ω i j).coeff 0) * hs

end

variable [Field F]

/-- The states reachable from zero, up to distinguishability, form an irreducible and observable
machine with the same response. -/
theorem exists_irreducible_observable (G : LinearStateMachine F k n m) :
    ∃ (m' : ℕ) (H : LinearStateMachine F k n m'),
      H.response = G.response ∧ H.Irreducible ∧ H.Observable := by
  obtain ⟨H, X, hX, -, -, hH⟩ := G.exists_irreducible_isHom
  obtain ⟨K, Z, hZ, hs, hK⟩ := H.exists_observable_isHom
  exact ⟨_, K, hZ.response_eq_of_one.symm.trans hX.response_eq_of_one, hH.of_isHom hZ hs, hK⟩

/-- [Roth2006], Problem 14.19, p. 511. Let the entries of `A` be power series that are quotients of
polynomials, and let its rows be independent. Then `A` is the response of a lossless, irreducible
and observable machine. For such entries, independence over the power series is full rank over the
field of rational functions. -/
theorem exists_response_eq (A : Matrix (Fin k) (Fin n) (PowerSeries F))
    (hA : LinearIndependent (PowerSeries F) A.row)
    (hr : ∀ i j, A i j ∈ rationalSeries F) :
    ∃ (m : ℕ) (G : LinearStateMachine F k n m),
      G.response = A ∧ G.encoder.Lossless ∧ G.Irreducible ∧ G.Observable := by
  choose p q hq hpq using fun i j => mem_rationalSeries.mp (hr i j)
  have hq₀ (i j) : (q i j).coeff 0 ≠ 0 := by
    have := isUnit_iff_constantCoeff.mp (hq i j)
    rwa [Polynomial.constantCoeff_coe, isUnit_iff_ne_zero] at this
  let c (i : Fin k) : F := ∏ j, (q i j).coeff 0
  have hc (i) : c i ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hq₀ i j
  let σ (i : Fin k) : Polynomial F := Polynomial.C (c i)⁻¹ * ∏ j, q i j
  let ω (i : Fin k) (j : Fin n) : Polynomial F :=
    Polynomial.C (c i)⁻¹ * ((∏ l ∈ univ.erase j, q i l) * p i j)
  have h₀ (i) : (σ i).coeff 0 = 1 := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_prod, inv_mul_cancel₀ (hc i)]
  have hσA (i j) : (σ i : PowerSeries F) * A i j = ω i j := by
    simp only [σ, ω]
    rw [← mul_prod_erase univ (q i) (mem_univ j)]
    simp only [Polynomial.coe_mul, ← hpq]
    ring
  let μ (i : Fin k) : ℕ := (σ i).natDegree + ∑ j, (ω i j).natDegree
  have hres : (realization σ ω μ).response = A := by
    ext1 i j
    have hu : (σ i : PowerSeries F) ≠ 0 := fun h => by
      have := congrArg (coeff 0) h
      rw [Polynomial.coeff_coe, h₀, map_zero] at this
      exact one_ne_zero this
    refine mul_left_cancel₀ hu ((coe_mul_response_realization h₀ (fun i => Nat.le_add_right _ _)
      (fun i j => ?_) i j).trans (hσA i j).symm)
    exact (single_le_sum (f := fun j => (ω i j).natDegree) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans (Nat.le_add_left _ _)
  obtain ⟨m, H, hH, hirr, hobs⟩ := (realization σ ω μ).exists_irreducible_observable
  refine ⟨m, H, hH.trans hres, ?_, hirr, hobs⟩
  refine H.lossless_of_linearIndependent ?_
  rwa [hH, hres]

end Cslib.Code.LinearStateMachine
