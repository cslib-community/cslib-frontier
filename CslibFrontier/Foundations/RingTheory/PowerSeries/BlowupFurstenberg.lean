/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.Algebra.Ring.GeomSum -- shake: keep
import Mathlib.Data.Rat.Init -- shake: keep
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic.Ring

/-!
# Multivariate Blowup Form of Furstenberg's Diagonal Identity

This module establishes the multivariate polynomial blowup form of Furstenberg's diagonal identity
inside `namespace Cslib.RingTheory.PowerSeries`, inspired by [Burgisser2004] and [Furstenberg1967].
Internal theorem and page locators were not verified against the primary texts, and the explicit
multivariate polynomial blowup formulation is original.

For a polynomial $P(x, y)$ factoring in formal power series as $(y - \psi(x))^e Q(x, y)$ with
$\psi(0) = 0$, $\gamma = Q(0, 0) \neq 0$, and $(e : E) \neq 0$, applying the blowup substitution
$x_i \mapsto x_i t y$, $y \mapsto y$ divides out $y^e$ at the polynomial level from both
$P(x t y, y)$ and $y^2 (\partial_y P)(x t y, y)$, and the truncated geometric series in
$1 - \gamma^{-1} D$ extracts each homogeneous component of $\psi$ as a $[t^r y^r]$ coefficient.

## Main definitions

* `Cslib.RingTheory.PowerSeries.blowPoly`: the algebra homomorphism `x_i ↦ x_i * t * y`, `y ↦ y`.

## Main results

* `Cslib.RingTheory.PowerSeries.blowup_furstenberg_extract`: polynomial $y^e$-factorization and
  exact $[t^r y^r]$ extraction of the degree-$r$ homogeneous component of $\psi$ whenever
  `(e : E) ≠ 0`.

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset MvPolynomial

/-- Polynomial blowup algebra homomorphism `x_i ↦ x_i * t * y`, `y ↦ y`. -/
@[expose] noncomputable def blowPoly {E : Type*} [CommSemiring E] {n : ℕ} :
    MvPolynomial (Fin (n + 1)) E →ₐ[E] MvPolynomial (Fin (n + 2)) E :=
  aeval (Fin.lastCases (X (Fin.last (n + 1))) fun i =>
    X i.castSucc.castSucc * X (Fin.last n).castSucc * X (Fin.last (n + 1)))

@[simp] theorem blowPoly_X_last {E : Type*} [CommSemiring E] {n : ℕ} :
    blowPoly (E := E) (n := n) (X (Fin.last n)) = X (Fin.last (n + 1)) := by
  simp [blowPoly]

@[simp] theorem blowPoly_X_castSucc {E : Type*} [CommSemiring E] {n : ℕ} (i : Fin n) :
    blowPoly (E := E) (n := n) (X i.castSucc) =
      X i.castSucc.castSucc * X (Fin.last n).castSucc * X (Fin.last (n + 1)) := by
  simp [blowPoly]

/-! ### Power-series blowup and support invariants -/

private noncomputable def blowExp (n : ℕ) : (Fin (n + 1) →₀ ℕ) →+ (Fin (n + 2) →₀ ℕ) where
  toFun s := Finsupp.equivFunOnFinite.symm <|
    Fin.lastCases ((∑ i : Fin n, s i.castSucc) + s (Fin.last n))
      (Fin.lastCases (∑ i : Fin n, s i.castSucc) fun i => s i.castSucc)
  map_zero' := by
    ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k <;> simp
  map_add' s₁ s₂ := by
    ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
    · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm,
        Fin.lastCases_last, sum_add_distrib]
      omega
    · simp [sum_add_distrib]
    · simp

private theorem blowExp_last {n : ℕ} (s : Fin (n + 1) →₀ ℕ) :
    blowExp n s (Fin.last (n + 1)) = (∑ i : Fin n, s i.castSucc) + s (Fin.last n) := by
  simp [blowExp]

private theorem blowExp_t {n : ℕ} (s : Fin (n + 1) →₀ ℕ) :
    blowExp n s (Fin.last n).castSucc = ∑ i : Fin n, s i.castSucc := by
  simp [blowExp]

private theorem blowExp_castSucc {n : ℕ} (s : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    blowExp n s i.castSucc.castSucc = s i.castSucc := by
  simp [blowExp]

private theorem blowExp_injective (n : ℕ) : Function.Injective (blowExp n) := by
  intro s₁ s₂ h
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · have ht := DFunLike.congr_fun h (Fin.last n).castSucc
    have hy := DFunLike.congr_fun h (Fin.last (n + 1))
    rw [blowExp_t, blowExp_t] at ht
    rw [blowExp_last, blowExp_last] at hy
    omega
  · simpa [blowExp_castSucc] using DFunLike.congr_fun h i.castSucc.castSucc

private theorem blowExp_mem_iff {n : ℕ} (c : Fin (n + 2) →₀ ℕ) :
    (∃ s, blowExp n s = c) ↔
      c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
      c (Fin.last n).castSucc ≤ c (Fin.last (n + 1)) := by
  constructor
  · rintro ⟨s, rfl⟩
    simp [blowExp_t, blowExp_last, blowExp_castSucc]
  · rintro ⟨ht, hle⟩
    refine ⟨Finsupp.equivFunOnFinite.symm <|
      Fin.lastCases (c (Fin.last (n + 1)) - c (Fin.last n).castSucc)
        (fun i => c i.castSucc.castSucc), ?_⟩
    ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
    · rw [blowExp_last]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.lastCases_castSucc, Fin.lastCases_last]
      omega
    · simp [blowExp_t, ht]
    · simp [blowExp_castSucc]

private noncomputable def blowMap (E : Type*) [CommRing E] (n : ℕ) :
    Fin (n + 1) → MvPowerSeries (Fin (n + 2)) E :=
  Fin.lastCases (MvPowerSeries.X (Fin.last (n + 1))) fun i =>
    MvPowerSeries.X i.castSucc.castSucc * MvPowerSeries.X (Fin.last n).castSucc *
      MvPowerSeries.X (Fin.last (n + 1))

private theorem hasSubst_blowMap (E : Type*) [CommRing E] (n : ℕ) :
    MvPowerSeries.HasSubst (blowMap E n) :=
  ⟨fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [blowMap],
   fun _ => Set.toFinite _⟩

private noncomputable def blowPS {E : Type*} [CommRing E] {n : ℕ} :
    MvPowerSeries (Fin (n + 1)) E →ₐ[E] MvPowerSeries (Fin (n + 2)) E :=
  MvPowerSeries.substAlgHom (hasSubst_blowMap E n)

private theorem coe_blowPoly {E : Type*} [CommRing E] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) E) :
    (blowPoly P : MvPowerSeries (Fin (n + 2)) E) = blowPS (P : MvPowerSeries (Fin (n + 1)) E) := by
  rw [blowPS, MvPowerSeries.substAlgHom_coe]
  have hcoe : (blowPoly P : MvPowerSeries (Fin (n + 2)) E) =
      MvPolynomial.coeToMvPowerSeries.algHom E (blowPoly P) := by
    simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
  rw [hcoe, blowPoly, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun g => aeval g P)
    (funext (Fin.lastCases (by simp [blowMap, MvPolynomial.coeToMvPowerSeries.algHom_apply])
      fun _ => by simp [blowMap, MvPolynomial.coeToMvPowerSeries.algHom_apply]))

private theorem prod_blowMap_eq_monomial {E : Type*} [CommRing E] {n : ℕ}
    (s : Fin (n + 1) →₀ ℕ) :
    s.prod (fun k m => (blowMap E n k) ^ m) = MvPowerSeries.monomial (blowExp n s) 1 := by
  induction s using Finsupp.induction_linear with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      hf, hg, MvPowerSeries.monomial_mul_monomial, one_mul, map_add]
  | single k m =>
    rw [Finsupp.prod_single_index (h := fun k m => (blowMap E n k) ^ m) (pow_zero _)]
    have h1 : blowMap E n k = MvPowerSeries.monomial (blowExp n (Finsupp.single k 1)) 1 := by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [blowMap, Fin.lastCases_last]
        rw [← pow_one (MvPowerSeries.X (Fin.last (n + 1))), MvPowerSeries.X_pow_eq]
        refine congrArg (MvPowerSeries.monomial · 1) ?_
        ext j; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun _ => ?_) j <;>
          simp [blowExp_last, blowExp_t, blowExp_castSucc, Fin.castSucc_ne_last]
      · simp only [blowMap, Fin.lastCases_castSucc]
        rw [← pow_one (MvPowerSeries.X i.castSucc.castSucc),
          ← pow_one (MvPowerSeries.X (Fin.last n).castSucc),
          ← pow_one (MvPowerSeries.X (Fin.last (n + 1))),
          MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
          MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
          one_mul, one_mul]
        refine congrArg (MvPowerSeries.monomial · 1) ?_
        ext j; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun l => ?_) j
        · simp [blowExp_last, Finsupp.single_apply, Fin.castSucc_ne_last]
        · simp [blowExp_t, Finsupp.single_apply, Fin.castSucc_ne_last]
        · simp only [blowExp_castSucc, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          have hne1 : (Fin.last n).castSucc ≠ l.castSucc.castSucc :=
            fun h => Fin.castSucc_ne_last l (Fin.castSucc_injective _ h).symm
          have hne2 : Fin.last (n + 1) ≠ l.castSucc.castSucc := (Fin.castSucc_ne_last _).symm
          simp [hne1, hne2]
    rw [h1, MvPowerSeries.monomial_pow, one_pow, ← map_nsmul, Finsupp.smul_single, smul_eq_mul,
      mul_one]

private theorem coeff_blowPS_blowExp {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) (s : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff (blowExp n s) (blowPS S) = MvPowerSeries.coeff s S := by
  classical
  rw [blowPS, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst (hasSubst_blowMap E n),
    finsum_eq_single _ s fun t ht => by
      rw [prod_blowMap_eq_monomial, MvPowerSeries.coeff_monomial,
        ite_eq_right fun h => ht (blowExp_injective n h.symm), smul_zero],
    prod_blowMap_eq_monomial, MvPowerSeries.coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]

private theorem blowPS_support_mem {E : Type*} [CommRing E] {n : ℕ}
    (S : MvPowerSeries (Fin (n + 1)) E) (c : Fin (n + 2) →₀ ℕ)
    (hc : MvPowerSeries.coeff c (blowPS S) ≠ 0) :
    ∃ s, blowExp n s = c := by
  classical
  by_contra hnot
  apply hc
  rw [blowPS, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst (hasSubst_blowMap E n)]
  refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
  rw [prod_blowMap_eq_monomial, MvPowerSeries.coeff_monomial,
    ite_eq_right fun h => hnot ⟨s, h.symm⟩, smul_zero]

private theorem pderiv_last_rename {E : Type*} [CommRing E] {n : ℕ}
    (ψ : MvPowerSeries (Fin n) E) :
    MvPowerSeries.pderiv (R := E) (Fin.last n) (MvPowerSeries.rename Fin.castSucc ψ) = 0 := by
  ext s
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_zero, MvPowerSeries.coeff_rename_eq_zero,
    zero_mul]
  rintro ⟨u, hu⟩
  have := DFunLike.congr_fun hu (Fin.last n)
  simp [Finsupp.mapDomain_of_notMem_range] at this

private theorem coeff_mul_antidiag {E : Type*} [CommRing E] {n : ℕ}
    {A B : MvPowerSeries (Fin (n + 2)) E} {c : Fin (n + 2) →₀ ℕ}
    (hc : MvPowerSeries.coeff c (A * B) ≠ 0) :
    ∃ p q : Fin (n + 2) →₀ ℕ,
      p + q = c ∧ MvPowerSeries.coeff p A ≠ 0 ∧ MvPowerSeries.coeff q B ≠ 0 := by
  classical
  rw [MvPowerSeries.coeff_mul] at hc
  obtain ⟨⟨p, q⟩, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  exact ⟨p, q, HasAntidiagonal.mem_antidiagonal.mp hpq, left_ne_zero_of_mul hne,
    right_ne_zero_of_mul hne⟩

private theorem coeff_pow_mul_eq_zero_of_ty {E : Type*} [CommRing E] {n k : ℕ}
    {A B : MvPowerSeries (Fin (n + 2)) E} {c : Fin (n + 2) →₀ ℕ}
    (hA : ∀ d, MvPowerSeries.coeff d A ≠ 0 →
      1 ≤ d (Fin.last n).castSucc + d (Fin.last (n + 1)))
    (hc : c (Fin.last n).castSucc + c (Fin.last (n + 1)) < k) :
    MvPowerSeries.coeff c (A ^ k * B) = 0 := by
  let w : Fin (n + 2) → ℕ := Fin.lastCases 1 (Fin.lastCases 1 fun _ => 0)
  have hw (d : Fin (n + 2) →₀ ℕ) : Finsupp.weight w d =
      d (Fin.last n).castSucc + d (Fin.last (n + 1)) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [w]
  have h1 : (1 : ℕ∞) ≤ A.weightedOrder w :=
    MvPowerSeries.nat_le_weightedOrder w fun d hd => by_contra fun hne => by
      have := hA d hne
      rw [hw] at hd
      omega
  have hk : (k : ℕ∞) ≤ (A ^ k * B).weightedOrder w := by
    calc (k : ℕ∞) = k • (1 : ℕ∞) := by simp
      _ ≤ k • A.weightedOrder w := nsmul_le_nsmul_right h1 k
      _ ≤ (A ^ k).weightedOrder w := MvPowerSeries.le_weightedOrder_pow w k
      _ ≤ (A ^ k).weightedOrder w + B.weightedOrder w := le_self_add
      _ ≤ (A ^ k * B).weightedOrder w := MvPowerSeries.le_weightedOrder_mul w
  exact MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder w
    (lt_of_lt_of_le (Nat.cast_lt.mpr (hw c ▸ hc)) hk)

private theorem coeff_y_pow_mul_eq_zero {E : Type*} [CommRing E] {n m : ℕ}
    {S : MvPowerSeries (Fin (n + 2)) E} {c : Fin (n + 2) →₀ ℕ}
    (h : m ≤ c (Fin.last (n + 1)) →
      MvPowerSeries.coeff (c - Finsupp.single (Fin.last (n + 1)) m) S = 0) :
    MvPowerSeries.coeff c (MvPowerSeries.X (Fin.last (n + 1)) ^ m * S) = 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, h (Finsupp.single_le_iff.mp hle)]
  · rfl

private theorem exists_div_X_last_pow {E : Type*} [CommRing E] {n e : ℕ}
    {P : MvPolynomial (Fin (n + 2)) E} {S : MvPowerSeries (Fin (n + 2)) E}
    (h : (P : MvPowerSeries (Fin (n + 2)) E) = MvPowerSeries.X (Fin.last (n + 1)) ^ e * S) :
    ∃ D : MvPolynomial (Fin (n + 2)) E,
      P = MvPolynomial.X (Fin.last (n + 1)) ^ e * D ∧
      (D : MvPowerSeries (Fin (n + 2)) E) = S := by
  classical
  have hge : ∀ c, P.coeff c ≠ 0 → e ≤ c (Fin.last (n + 1)) := by
    intro c hc
    rw [← MvPolynomial.coeff_coe, h, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul] at hc
    by_contra hlt
    exact hc (ite_eq_right fun hle => hlt (Finsupp.single_le_iff.mp hle))
  let D : MvPolynomial (Fin (n + 2)) E :=
    ∑ c ∈ P.support, monomial (c - Finsupp.single (Fin.last (n + 1)) e) (P.coeff c)
  have hP : P = MvPolynomial.X (Fin.last (n + 1)) ^ e * D := by
    conv_lhs => rw [P.as_sum]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (hge c (Finsupp.mem_support_iff.mp hc)))]
  refine ⟨D, hP, ?_⟩
  ext u
  have hcoe : (MvPowerSeries.X (Fin.last (n + 1)) ^ e : MvPowerSeries (Fin (n + 2)) E) *
      (D : MvPowerSeries (Fin (n + 2)) E) =
      MvPowerSeries.X (Fin.last (n + 1)) ^ e * S := by
    conv_lhs => rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_pow, ← MvPolynomial.coe_mul, ← hP]
    exact h
  have h1 := congrArg (MvPowerSeries.coeff (u + Finsupp.single (Fin.last (n + 1)) e)) hcoe
  simpa only [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
    ite_eq_left le_add_self, one_mul, add_tsub_cancel_right] using h1

private theorem geom_sum_remainder {R : Type*} [CommRing R] (x w : R) (m : ℕ) :
    (1 - x) * w * ∑ k ∈ range m, x ^ k - w = -(x ^ m * w) := by
  rw [mul_right_comm, mul_comm (1 - x), geom_sum_mul_neg]
  ring

/-! ### Blowup shifted root and Furstenberg polynomial division -/

private noncomputable def blowShiftRoot {E : Type*} [CommRing E] {n : ℕ}
    (ψ : MvPowerSeries (Fin n) E) : MvPowerSeries (Fin (n + 2)) E := fun c =>
  if c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
      c (Fin.last n).castSucc = c (Fin.last (n + 1)) + 1 then
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin n => c i.castSucc.castSucc) ψ
  else 0

private theorem coeff_blowShiftRoot_ne_zero {E : Type*} [CommRing E] {n : ℕ}
    {ψ : MvPowerSeries (Fin n) E} {c : Fin (n + 2) →₀ ℕ}
    (hc : MvPowerSeries.coeff c (blowShiftRoot ψ) ≠ 0) :
    c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
      c (Fin.last n).castSucc = c (Fin.last (n + 1)) + 1 := by
  by_contra hnot
  exact hc (ite_eq_right hnot)

private theorem constantCoeff_blowShiftRoot {E : Type*} [CommRing E] {n : ℕ}
    (ψ : MvPowerSeries (Fin n) E) :
    MvPowerSeries.constantCoeff (blowShiftRoot ψ) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
  exact ite_eq_right (by simp)

private theorem y_mul_blowShiftRoot {E : Type*} [CommRing E] {n : ℕ}
    {ψ : MvPowerSeries (Fin n) E} (hψ0 : MvPowerSeries.constantCoeff ψ = 0) :
    MvPowerSeries.X (Fin.last (n + 1)) * blowShiftRoot ψ =
      blowPS (MvPowerSeries.rename Fin.castSucc ψ) := by
  ext c
  by_cases hcond : c (Fin.last n).castSucc = ∑ i : Fin n, c i.castSucc.castSucc ∧
      c (Fin.last n).castSucc = c (Fin.last (n + 1))
  · set u : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n => c i.castSucc.castSucc
    have hc_eq : c = blowExp n (Finsupp.embDomain Fin.castSuccEmb u) := by
      have hsum : ∑ i : Fin n, Finsupp.embDomain Fin.castSuccEmb u i.castSucc =
          ∑ i : Fin n, c i.castSucc.castSucc :=
        sum_congr rfl fun i _ => by simpa [u] using Finsupp.embDomain_apply_self Fin.castSuccEmb u i
      ext k
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k
      · rw [blowExp_last, hsum, Finsupp.embDomain_of_notMem_range _ _ _
          fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj, add_zero, ← hcond.1, hcond.2]
      · rw [blowExp_t, hsum, hcond.1]
      · simpa [u, blowExp_castSucc] using (Finsupp.embDomain_apply_self Fin.castSuccEmb u i).symm
    rw [← pow_one (MvPowerSeries.X (Fin.last (n + 1))), MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial_mul, hc_eq, coeff_blowPS_blowExp, ← hc_eq,
      show MvPowerSeries.rename Fin.castSucc ψ = MvPowerSeries.rename Fin.castSuccEmb ψ from rfl,
      MvPowerSeries.coeff_embDomain_rename]
    rcases Nat.eq_zero_or_pos (c (Fin.last (n + 1))) with hy0 | hy1
    · rw [ite_eq_right (Finsupp.single_le_iff.not.mpr (by omega))]
      have hu0 : u = 0 := by
        ext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j : Fin n =>
          c j.castSucc.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (by omega))
      rw [hu0, MvPowerSeries.coeff_zero_eq_constantCoeff, hψ0]
    · rw [ite_eq_left (Finsupp.single_le_iff.mpr hy1), one_mul]
      set c' : Fin (n + 2) →₀ ℕ := c - Finsupp.single (Fin.last (n + 1)) 1
      change (if c' (Fin.last n).castSucc = ∑ i : Fin n, c' i.castSucc.castSucc ∧
          c' (Fin.last n).castSucc = c' (Fin.last (n + 1)) + 1 then
        MvPowerSeries.coeff
          (Finsupp.equivFunOnFinite.symm fun i : Fin n => c' i.castSucc.castSucc) ψ
        else 0) = _
      have hx (i : Fin n) : c' i.castSucc.castSucc = u i := by
        simp [c', u, Fin.castSucc_ne_last]
      rw [ite_eq_left ⟨by simp [c', hx, u, Fin.castSucc_ne_last, hcond.1],
        by simp [c', Fin.castSucc_ne_last, Nat.sub_add_cancel hy1, hcond.2]⟩]
      exact congrArg (MvPowerSeries.coeff · ψ) <| Finsupp.ext fun i => by simp [hx]
  · have hrhs : MvPowerSeries.coeff c (blowPS (MvPowerSeries.rename Fin.castSucc ψ)) = 0 := by
      by_contra hne
      obtain ⟨s, rfl⟩ := blowPS_support_mem _ _ hne
      rw [coeff_blowPS_blowExp] at hne
      have hsl : s (Fin.last n) = 0 := by_contra fun hs0 => hne <|
        MvPowerSeries.coeff_rename_eq_zero Fin.castSucc ψ fun ⟨u, hu⟩ => hs0 <| by
          simpa [Finsupp.mapDomain_of_notMem_range, Fin.castSucc_ne_last] using
            (DFunLike.congr_fun hu (Fin.last n)).symm
      exact hcond ⟨by simp [blowExp_t, blowExp_castSucc], by simp [blowExp_t, blowExp_last, hsl]⟩
    rw [hrhs, ← pow_one (MvPowerSeries.X (Fin.last (n + 1)))]
    refine coeff_y_pow_mul_eq_zero fun h1 => ite_eq_right fun ⟨hc1, hc2⟩ => hcond ?_
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _),
      Finsupp.single_eq_same, tsub_zero] at hc1 hc2
    exact ⟨hc1, by omega⟩

private theorem blowup_furstenberg_poly_div {E : Type*} [CommRing E] {n e : ℕ}
    (he1 : 1 ≤ e) {P_sh : MvPolynomial (Fin (n + 1)) E}
    {ψ : MvPowerSeries (Fin n) E} {Q : MvPowerSeries (Fin (n + 1)) E}
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0)
    (hfac : (P_sh : MvPowerSeries (Fin (n + 1)) E) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ e * Q) :
    let y : MvPowerSeries (Fin (n + 2)) E := MvPowerSeries.X (Fin.last (n + 1))
    let U : MvPowerSeries (Fin (n + 2)) E := 1 - blowShiftRoot ψ
    let Q₁ : MvPowerSeries (Fin (n + 2)) E := blowPS Q
    ∃ D_poly N_poly : MvPolynomial (Fin (n + 2)) E,
      blowPoly P_sh = MvPolynomial.X (Fin.last (n + 1)) ^ e * D_poly ∧
      MvPolynomial.X (Fin.last (n + 1)) ^ 2 * blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh) =
        MvPolynomial.X (Fin.last (n + 1)) ^ e * N_poly ∧
      (D_poly : MvPowerSeries (Fin (n + 2)) E) = U ^ e * Q₁ ∧
      (N_poly : MvPowerSeries (Fin (n + 2)) E) =
        y * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁ +
          y * U ^ e * blowPS (MvPowerSeries.pderiv (R := E) (Fin.last n) Q)) := by
  intro y U Q₁
  have hyΨ₁ : y * blowShiftRoot ψ = blowPS (MvPowerSeries.rename Fin.castSucc ψ) :=
    y_mul_blowShiftRoot hψ0
  have hblow_X_last :
      blowPS (MvPowerSeries.X (Fin.last n) : MvPowerSeries (Fin (n + 1)) E) = y := by
    rw [blowPS, MvPowerSeries.substAlgHom_X]
    simp [blowMap, y]
  obtain ⟨D_poly, hD_poly, hD_coe⟩ := exists_div_X_last_pow (e := e) (P := blowPoly P_sh)
      (S := U ^ e * Q₁) <| by
    rw [coe_blowPoly, hfac, map_mul, map_pow, map_sub, hblow_X_last, ← hyΨ₁,
      show y - y * blowShiftRoot ψ = y * U by ring, mul_pow]
    ring
  obtain ⟨N_poly, hN_poly, hN_coe⟩ := exists_div_X_last_pow (e := e)
      (P := MvPolynomial.X (Fin.last (n + 1)) ^ 2 *
        blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh))
      (S := y * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁ +
        y * U ^ e * blowPS (MvPowerSeries.pderiv (R := E) (Fin.last n) Q))) <| by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X, coe_blowPoly,
      ← MvPowerSeries.pderiv_coe, hfac, Derivation.leibniz, MvPowerSeries.pderiv_pow, map_sub,
      MvPowerSeries.pderiv_X_self, pderiv_last_rename, sub_zero, mul_one, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, map_mul, map_natCast, map_pow, map_pow, map_sub,
      hblow_X_last, ← hyΨ₁, show y - y * blowShiftRoot ψ = y * U by ring, mul_pow, mul_pow]
    have hterm :
        y ^ 2 * (Q₁ * ((e : MvPowerSeries (Fin (n + 2)) E) * (y ^ (e - 1) * U ^ (e - 1)))) =
        y ^ e * (y * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁)) := by
      rw [show (e : MvPowerSeries (Fin (n + 2)) E) = MvPowerSeries.C (e : E) by simp,
        show y ^ 2 * (Q₁ * (MvPowerSeries.C (e : E) * (y ^ (e - 1) * U ^ (e - 1)))) =
          (y ^ 2 * y ^ (e - 1)) * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁) by ring,
        show y ^ 2 * y ^ (e - 1) = y ^ e * y by rw [← pow_add, ← pow_succ]; congr 1; omega]
      ring
    change y ^ 2 * (y ^ e * U ^ e * blowPS (MvPowerSeries.pderiv (R := E) (Fin.last n) Q) +
      Q₁ * ((e : MvPowerSeries (Fin (n + 2)) E) * (y ^ (e - 1) * U ^ (e - 1)))) = _
    rw [mul_add, hterm]
    ring
  exact ⟨D_poly, N_poly, hD_poly, hN_poly, hD_coe, hN_coe⟩

private theorem blowup_R_support {E : Type*} [Field E] {n e : ℕ}
    {ψ : MvPowerSeries (Fin n) E} {Q : MvPowerSeries (Fin (n + 1)) E}
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0) :
    let γ : E := MvPowerSeries.constantCoeff Q
    let R_ps : MvPowerSeries (Fin (n + 2)) E :=
      1 - MvPowerSeries.C γ⁻¹ * ((1 - blowShiftRoot ψ) ^ e * blowPS Q)
    ∀ c, MvPowerSeries.coeff c R_ps ≠ 0 →
      1 ≤ c (Fin.last n).castSucc + c (Fin.last (n + 1)) := by
  intro γ R_ps
  have hQ₁0 : MvPowerSeries.constantCoeff (blowPS Q) = γ := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,
      show (0 : Fin (n + 2) →₀ ℕ) = blowExp n 0 from (map_zero _).symm,
      coeff_blowPS_blowExp, MvPowerSeries.coeff_zero_eq_constantCoeff]
  have hR0 : MvPowerSeries.constantCoeff R_ps = 0 := by
    simp only [R_ps, map_sub, map_one, map_mul, map_pow, MvPowerSeries.constantCoeff_C,
      constantCoeff_blowShiftRoot, sub_zero, hQ₁0, one_pow, one_mul]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hQ0).symm
  let M : Submonoid (MvPowerSeries (Fin (n + 2)) E) :=
    { carrier := {A | ∀ c, MvPowerSeries.coeff c A ≠ 0 →
        c (Fin.last n).castSucc + c (Fin.last (n + 1)) = 0 → c = 0}
      one_mem' := fun c hc _ => by_contra fun hc0 =>
        hc (by rw [MvPowerSeries.coeff_one, ite_eq_right hc0])
      mul_mem' := fun hA hB c hc h0 => by
        obtain ⟨p, q, rfl, hp, hq⟩ := coeff_mul_antidiag hc
        simp only [Finsupp.coe_add, Pi.add_apply] at h0
        rw [hA p hp (by omega), hB q hq (by omega), add_zero] }
  have hU : 1 - blowShiftRoot ψ ∈ M := fun c hc h0 => by_contra fun hc0 => by
    rw [map_sub, MvPowerSeries.coeff_one, ite_eq_right hc0, zero_sub, neg_ne_zero] at hc
    have := (coeff_blowShiftRoot_ne_zero hc).2
    omega
  have hQ₁ : blowPS Q ∈ M := fun c hc h0 => by
    obtain ⟨s, rfl⟩ := blowPS_support_mem Q c hc
    rw [blowExp_t, blowExp_last] at h0
    have hs0 : s = 0 := by
      ext k
      refine Fin.lastCases (by simp; omega) (fun i => Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (f := fun j : Fin n => s j.castSucc)
          (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (by omega)) k
    rw [hs0, map_zero]
  intro c hc
  have hc0 : c ≠ 0 := fun h => hc (h ▸ hR0)
  rw [show R_ps = 1 - MvPowerSeries.C γ⁻¹ * ((1 - blowShiftRoot ψ) ^ e * blowPS Q) from rfl,
    map_sub, MvPowerSeries.coeff_one, ite_eq_right hc0, zero_sub, neg_ne_zero,
    MvPowerSeries.coeff_C_mul] at hc
  by_contra hlt
  exact hc0 (M.mul_mem (M.pow_mem hU e) hQ₁ c (right_ne_zero_of_mul hc) (by omega))

private theorem coeff_blowShiftRoot_pow_rel {E : Type*} [CommRing E] {n : ℕ}
    (ψ : MvPowerSeries (Fin n) E) :
    ∀ (k : ℕ) (c : Fin (n + 2) →₀ ℕ), MvPowerSeries.coeff c (blowShiftRoot ψ ^ k) ≠ 0 →
      c (Fin.last n).castSucc = c (Fin.last (n + 1)) + k := by
  intro k
  induction k with
  | zero =>
    intro c hc
    by_contra hne
    have hc0 : c ≠ 0 := fun h => hne (by simp [h])
    exact hc (by rw [pow_zero, MvPowerSeries.coeff_one, ite_eq_right hc0])
  | succ k ih =>
    intro c hc
    obtain ⟨p, q, rfl, hp, hq⟩ := coeff_mul_antidiag (pow_succ (blowShiftRoot ψ) k ▸ hc)
    have := ih p hp
    have := (coeff_blowShiftRoot_ne_zero hq).2
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

/-- Multivariate Furstenberg blowup kernel identity: for `ψ` with `ψ(0) = 0`, the `[t^r y^r]`
coefficient of `y * (1 - blowShiftRoot ψ)⁻¹` equals the degree-`r` homogeneous component of `ψ`
for every `r : ℕ`. -/
private theorem coeff_y_mul_inv_one_sub_blowShiftRoot {E : Type*} [CommRing E] {n : ℕ}
    {ψ : MvPowerSeries (Fin n) E} (hψ0 : MvPowerSeries.constantCoeff ψ = 0) (r : ℕ)
    (s : Fin n →₀ ℕ) :
    let y : MvPowerSeries (Fin (n + 2)) E := MvPowerSeries.X (Fin.last (n + 1))
    let V : MvPowerSeries (Fin (n + 2)) E := (1 - blowShiftRoot ψ).invOfUnit 1
    let c : Fin (n + 2) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm <| Fin.lastCases r (Fin.lastCases r fun i => s i)
    MvPowerSeries.coeff c (y * V) = if s.degree = r then MvPowerSeries.coeff s ψ else 0 := by
  intro y V c
  have hct : c (Fin.last n).castSucc = r := by simp [c]
  have hcy : c (Fin.last (n + 1)) = r := by simp [c]
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [← pow_one y, coeff_y_pow_mul_eq_zero (by omega)]
    split_ifs with hs0
    · have hs : s = 0 := by
        ext i
        exact Nat.eq_zero_of_le_zero ((Finsupp.le_degree i s).trans_eq hs0)
      rw [hs, MvPowerSeries.coeff_zero_eq_constantCoeff, hψ0]
    · rfl
  · set Ψ₁ : MvPowerSeries (Fin (n + 2)) E := blowShiftRoot ψ
    have hUV : (1 - Ψ₁) * V = 1 :=
      MvPowerSeries.mul_invOfUnit (1 - Ψ₁) 1 (by simp [Ψ₁, constantCoeff_blowShiftRoot])
    have hV_trunc : MvPowerSeries.coeff c (y * V) =
        MvPowerSeries.coeff c (y * ∑ k ∈ range (2 * r + 1), Ψ₁ ^ k) := by
      have hsub := geom_sum_remainder Ψ₁ V (2 * r + 1)
      rw [hUV, one_mul] at hsub
      refine (sub_eq_zero.mp ?_).symm
      rw [← map_sub, ← mul_sub, hsub, mul_neg, map_neg, neg_eq_zero, mul_left_comm]
      exact coeff_pow_mul_eq_zero_of_ty (fun d hd => by
        have := (coeff_blowShiftRoot_ne_zero hd).2
        omega) (by omega)
    rw [hV_trunc, Finset.mul_sum, map_sum, Finset.sum_eq_single 1]
    · rw [pow_one, ← pow_one y, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
        ite_eq_left (Finsupp.single_le_iff.mpr (hcy ▸ hr1)), one_mul]
      change (if _ then _ else (0 : E)) = _
      set c' : Fin (n + 2) →₀ ℕ := c - Finsupp.single (Fin.last (n + 1)) 1
      have hdeg : ∑ i : Fin n, s i = s.degree := by
        simpa [Finsupp.degree_apply, Finsupp.sum] using
          (Finsupp.sum_fintype s (fun _ v => v) (fun _ => rfl)).symm
      have hx (i : Fin n) : c' i.castSucc.castSucc = s i := by
        simp [c', c, Fin.castSucc_ne_last]
      simp only [hx, c', hdeg, Finsupp.coe_tsub, Pi.sub_apply, hct, hcy,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), Finsupp.single_eq_same, tsub_zero,
        Nat.sub_add_cancel hr1, and_true, eq_comm (a := r)]
      congr 1
      exact congrArg (MvPowerSeries.coeff · ψ) (by ext i; simp)
    · intro k _ hk1
      rw [← pow_one y]
      refine coeff_y_pow_mul_eq_zero fun h1 => by_contra fun hne => ?_
      have hrel := coeff_blowShiftRoot_pow_rel ψ k _ hne
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _),
        Finsupp.single_eq_same, tsub_zero] at hrel
      omega
    · exact fun h1 => False.elim (h1 (mem_range.mpr (by omega)))

/-- **Multivariate polynomial Furstenberg blowup extraction.**
Given `P_sh(x, y) = (y - ψ(x))^e * Q(x, y)` with `ψ(0) = 0`, `γ = Q(0, 0) ≠ 0`, and `(e : E) ≠ 0`
over a field `E`, there exist polynomials `D_poly, N_poly` with `blowPoly P_sh = y^e * D_poly` and
`y^2 * blowPoly (∂_y P_sh) = y^e * N_poly` such that for every `r : ℕ`, letting
`R_poly = 1 - γ⁻¹ * D_poly` and
`H_poly = (e * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k`, the `[t^r y^r]` coefficient
`bivarLastCoeff r r H_poly` equals the degree-`r` homogeneous part of `ψ`. -/
theorem blowup_furstenberg_extract {E : Type*} [Field E] {n e : ℕ}
    (he_ne : (e : E) ≠ 0) {P_sh : MvPolynomial (Fin (n + 1)) E}
    {ψ : MvPowerSeries (Fin n) E} {Q : MvPowerSeries (Fin (n + 1)) E}
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : (P_sh : MvPowerSeries (Fin (n + 1)) E) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ e * Q) :
    let γ : E := MvPowerSeries.constantCoeff Q
    ∃ D_poly N_poly : MvPolynomial (Fin (n + 2)) E,
      blowPoly P_sh = MvPolynomial.X (Fin.last (n + 1)) ^ e * D_poly ∧
      MvPolynomial.X (Fin.last (n + 1)) ^ 2 * blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh) =
        MvPolynomial.X (Fin.last (n + 1)) ^ e * N_poly ∧
      ∀ r : ℕ,
        let R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
        let H_poly : MvPolynomial (Fin (n + 2)) E :=
          MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
        ∀ s : Fin n →₀ ℕ,
          (bivarLastCoeff r r H_poly).coeff s =
            if s.degree = r then MvPowerSeries.coeff s ψ else 0 := by
  intro γ
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr fun h0 => he_ne (by simp [h0])
  set y : MvPowerSeries (Fin (n + 2)) E := MvPowerSeries.X (Fin.last (n + 1))
  set U : MvPowerSeries (Fin (n + 2)) E := 1 - blowShiftRoot ψ
  set Q₁ : MvPowerSeries (Fin (n + 2)) E := blowPS Q
  set D_ps : MvPowerSeries (Fin (n + 2)) E := U ^ e * Q₁
  set N_ps : MvPowerSeries (Fin (n + 2)) E :=
    y * (MvPowerSeries.C (e : E) * U ^ (e - 1) * Q₁ +
      y * U ^ e * blowPS (MvPowerSeries.pderiv (R := E) (Fin.last n) Q))
  obtain ⟨D_poly, N_poly, hD_poly, hN_poly, hD_coe, hN_coe⟩ :=
    blowup_furstenberg_poly_div he1 hψ0 hfac
  set R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
  set R_ps : MvPowerSeries (Fin (n + 2)) E := 1 - MvPowerSeries.C γ⁻¹ * D_ps
  set V : MvPowerSeries (Fin (n + 2)) E := U.invOfUnit 1
  have hUV : U * V = 1 :=
    MvPowerSeries.mul_invOfUnit U 1 (by simp [U, constantCoeff_blowShiftRoot])
  set Qinv : MvPowerSeries (Fin (n + 1)) E := Q.invOfUnit (Units.mk0 γ hQ0)
  have hQ₁inv : Q₁ * blowPS Qinv = 1 := by
    rw [show Q₁ = blowPS Q from rfl, ← map_mul,
      MvPowerSeries.mul_invOfUnit Q (Units.mk0 γ hQ0) rfl, map_one]
  set W_ps : MvPowerSeries (Fin (n + 2)) E :=
    y * V + MvPowerSeries.C (e : E)⁻¹ * y ^ 2 *
      blowPS (MvPowerSeries.pderiv (R := E) (Fin.last n) Q * Qinv)
  have hDW : D_ps * W_ps = MvPowerSeries.C (e : E)⁻¹ * N_ps := by
    have hUe : U ^ e * V = U ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_assoc, hUV, mul_one]
    have hinv : MvPowerSeries.C (e : E)⁻¹ * MvPowerSeries.C (e : E) =
        (1 : MvPowerSeries (Fin (n + 2)) E) := by
      rw [← map_mul, inv_mul_cancel₀ he_ne, map_one]
    have h1 : D_ps * W_ps = y * (U ^ e * V) * Q₁ + MvPowerSeries.C (e : E)⁻¹ * y ^ 2 * U ^ e *
        (Q₁ * blowPS Qinv) * blowPS (MvPowerSeries.pderiv (R := E) (Fin.last n) Q) := by
      simp only [D_ps, W_ps, map_mul]
      ring
    rw [h1, hUe, hQ₁inv, mul_one, ← one_mul (y * U ^ (e - 1) * Q₁), ← hinv]
    simp only [N_ps]
    ring
  have hR_coe : (R_poly : MvPowerSeries (Fin (n + 2)) E) = R_ps := by
    change MvPolynomial.coeToMvPowerSeries.ringHom R_poly = R_ps
    simp only [R_poly, R_ps, map_sub, map_one, map_mul,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, hD_coe]
    rfl
  have h1subR : MvPowerSeries.C ((e : E) * γ)⁻¹ * N_ps = (1 - R_ps) * W_ps := by
    rw [mul_inv, mul_comm (e : E)⁻¹, map_mul, mul_assoc, ← hDW, ← mul_assoc,
      show MvPowerSeries.C γ⁻¹ * D_ps = 1 - R_ps by simp [R_ps]]
  refine ⟨D_poly, N_poly, hD_poly, hN_poly, fun r s => ?_⟩
  set H_poly : MvPolynomial (Fin (n + 2)) E :=
    MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
  have hH_sub_W : (H_poly : MvPowerSeries (Fin (n + 2)) E) - W_ps =
      -(R_ps ^ (2 * r + 1) * W_ps) := by
    have hH_coe : (H_poly : MvPowerSeries (Fin (n + 2)) E) =
        MvPowerSeries.C ((e : E) * γ)⁻¹ * N_ps * ∑ k ∈ range (2 * r + 1), R_ps ^ k := by
      change MvPolynomial.coeToMvPowerSeries.ringHom H_poly = _
      simp only [H_poly, map_mul, map_sum, map_pow,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, hN_coe, hR_coe]
      rfl
    rw [hH_coe, h1subR, geom_sum_remainder]
  rw [coeff_bivarLastCoeff]
  set c : Fin (n + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm <| Fin.lastCases r (Fin.lastCases r fun i => s i)
  have hct : c (Fin.last n).castSucc = r := by simp [c]
  have hcy : c (Fin.last (n + 1)) = r := by simp [c]
  have hH_eq_W : H_poly.coeff c = MvPowerSeries.coeff c W_ps := by
    rw [← MvPolynomial.coeff_coe, ← sub_eq_zero, ← map_sub, hH_sub_W, map_neg, neg_eq_zero]
    exact coeff_pow_mul_eq_zero_of_ty (blowup_R_support (e := e) (ψ := ψ) hQ0) (by omega)
  have hQterm0 : MvPowerSeries.coeff c (MvPowerSeries.C (e : E)⁻¹ * y ^ 2 *
      blowPS (MvPowerSeries.pderiv (R := E) (Fin.last n) Q * Qinv)) = 0 := by
    rw [mul_assoc, MvPowerSeries.coeff_C_mul, coeff_y_pow_mul_eq_zero fun hle2 =>
      by_contra fun hne => by
        have hsup := ((blowExp_mem_iff _).mp (blowPS_support_mem _ _ hne)).2
        simp only [Finsupp.coe_tsub, Pi.sub_apply,
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), Finsupp.single_eq_same,
          tsub_zero] at hsup
        omega, mul_zero]
  rw [hH_eq_W, show W_ps = y * V + _ from rfl, map_add, hQterm0, add_zero]
  exact coeff_y_mul_inv_one_sub_blowShiftRoot hψ0 r s

section SanityChecks

/-- Concrete witness for `blowup_furstenberg_extract` at multiplicity `e = 2` with a non-constant
unit cofactor `Q = 1 + y`: for `P_sh(x, y) = (y - x)^2 * (1 + y)` (`ψ = x`, `γ = 1`), the
`r = 0` boundary vanishes and the `[t^1 y^1]` extraction recovers the coefficient of `x` in `ψ`
(`1`) while vanishing on degree-`0` monomials. -/
private example :
    let P_sh : MvPolynomial (Fin 2) ℚ :=
      (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 * (1 + MvPolynomial.X 1)
    ∃ D_poly N_poly : MvPolynomial (Fin 3) ℚ,
      blowPoly P_sh = MvPolynomial.X 2 ^ 2 * D_poly ∧
      MvPolynomial.X 2 ^ 2 * blowPoly (MvPolynomial.pderiv 1 P_sh) =
        MvPolynomial.X 2 ^ 2 * N_poly ∧
      let R_poly : MvPolynomial (Fin 3) ℚ := 1 - MvPolynomial.C (1 : ℚ)⁻¹ * D_poly
      let H_poly (r : ℕ) : MvPolynomial (Fin 3) ℚ :=
        MvPolynomial.C ((2 : ℚ) * 1)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
      (bivarLastCoeff 0 0 (H_poly 0)).coeff 0 = 0 ∧
      (bivarLastCoeff 1 1 (H_poly 1)).coeff (Finsupp.single 0 1) = 1 ∧
      (bivarLastCoeff 1 1 (H_poly 1)).coeff 0 = 0 := by
  intro P_sh
  let ψ : MvPowerSeries (Fin 1) ℚ := MvPowerSeries.X 0
  let Q : MvPowerSeries (Fin 2) ℚ := 1 + MvPowerSeries.X (Fin.last 1)
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := MvPowerSeries.constantCoeff_X 0
  have hQ0 : MvPowerSeries.constantCoeff Q = 1 := by simp [Q]
  have hfac : (P_sh : MvPowerSeries (Fin 2) ℚ) =
      (MvPowerSeries.X (Fin.last 1) - MvPowerSeries.rename Fin.castSucc ψ) ^ 2 * Q := by
    change MvPolynomial.coeToMvPowerSeries.ringHom P_sh = _
    dsimp only [P_sh, ψ, Q]
    simp only [map_mul, map_pow, map_sub, map_add, map_one, MvPowerSeries.rename_X]
    exact congrArg₂ (· * ·)
      (congrArg (· ^ 2)
        (congrArg₂ (· - ·) (MvPolynomial.coe_X (1 : Fin 2)) (MvPolynomial.coe_X (0 : Fin 2))))
      (congrArg (1 + ·) (MvPolynomial.coe_X (1 : Fin 2)))
  obtain ⟨D_poly, N_poly, hD, hN, hExt⟩ :=
    blowup_furstenberg_extract (e := 2) (by norm_num) hψ0 (by rw [hQ0]; exact one_ne_zero) hfac
  refine ⟨D_poly, N_poly, hD, hN, ?_, ?_, ?_⟩
  · simpa [hQ0, hψ0] using hExt 0 0
  · simpa [hQ0, ψ, MvPowerSeries.coeff_X] using hExt 1 (Finsupp.single 0 1)
  · simpa [hQ0] using hExt 1 0

end SanityChecks

end Cslib.RingTheory.PowerSeries
