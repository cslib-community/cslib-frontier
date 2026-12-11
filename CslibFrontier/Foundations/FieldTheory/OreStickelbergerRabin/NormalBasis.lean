/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.MooreAndLinearized
public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hensel–Ore Normal Bases and the Polynomial Euler Totient `Φ_q`

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of K. Hensel's
(1888) and Ø. Ore's (1933/1934) finite-field normal-basis existence and exact `Φ_q(X ^ n - 1)`
enumeration theorems, covering both separable and modular prime-power extensions via cyclic
Frobenius `F[X]`-modules [Ore1933], [LidlNiederreiter1997].

Cross-reference: `Mathlib.FieldTheory.Galois.NormalBasis` proves qualitative existence without
`Φ_q(X ^ n - 1)` enumeration.

## Main definitions

* `Cslib.FieldTheory.OreStickelberger.coeffVecToPoly`: polynomial of degree `< d` associated to a
  coefficient vector `Fin d → F`.
* `Cslib.FieldTheory.OreStickelberger.polyEulerTotient`: polynomial Euler totient `Φ_q(P)`.
* `Cslib.FieldTheory.OreStickelberger.IsFrobOrbitLinearIndependent`: `F`-linear independence of
  the `n`-step `|F|`-Frobenius orbit `{α, α^q, …, α^(q^(n-1))}`, with computable `Decidable`
  instance `instDecidableIsFrobOrbitLinearIndependent` via `oreMooreMatrix`.
* `Cslib.FieldTheory.OreStickelberger.IsNormalBasisElem`: normal-basis generator predicate for
  `E / F`, with `Decidable` instance `instDecidableIsNormalBasisElem`.

## Main results

* `Cslib.FieldTheory.OreStickelberger.polyEulerTotient_irred_pow`:
  `Φ_q(P ^ e) = q ^ (e * deg P) - q ^ ((e - 1) * deg P)` for irreducible `P`.
* `Cslib.FieldTheory.OreStickelberger.polyEulerTotient_mul_coprime`:
  multiplicativity `Φ_q(P * Q) = Φ_q(P) * Φ_q(Q)` for coprime `P, Q`.
* `Cslib.FieldTheory.OreStickelberger.isNormalBasisElem_iff_isFrobOrbitLinearIndependent`:
  characterization of normal-basis generators via linear independence of the Frobenius orbit.
* `Cslib.FieldTheory.OreStickelberger.card_normalBasisElems_eq_polyEulerTotient`:
  exact normal-basis generator count `Φ_q(X ^ n - 1) ≥ 1`.
* `Cslib.FieldTheory.OreStickelberger.card_normalBasisElems_char_pow`:
  modular specialization `q ^ (p ^ a) - q ^ (p ^ a - 1)` when `finrank F E = p ^ a`.

## Implementation notes

To avoid dependence on external structure theorems for PIDs, the cyclicity of `E` as an
`F[X]`-module under the `|F|`-Frobenius endomorphism `frobLinMap F E` is proved directly:
`exists_frobAct_ne_zero` uses a degree bound on `q`-linearized polynomials over `E` to rule out
annihilators of degree `< n`; `exists_elem_with_minFrobAnn_prime_pow` constructs elements of exact
prime-power order `P ^ e ∣ X ^ n - 1`; and `frobAct_ann_add_of_isCoprime` combines coprime orders
to obtain a generator `α₀` of exact order `X ^ n - 1`. The bijection
`c ↦ frobAct (coeffVecToPoly c) α₀` then identifies normal-basis elements with residues coprime to
`X ^ n - 1`.

## References

* [O. Ore, *On a Special Class of Polynomials*][Ore1933].
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997].
* K. Hensel, *Über die Darstellung der Zahlen eines Gattungsbereiches für einen beliebigen
  Primdivisor*, J. Reine Angew. Math. 103, 1888.
* Ø. Ore, *Contributions to the theory of finite fields*, Trans. Amer. Math. Soc. 36, 1934.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.OreStickelberger

open scoped BigOperators

universe u v

/-! ### Coefficient-vector polynomials and basic polynomial-field lemmas -/

/-- Polynomial `∑ i : Fin d, monomial i.val (c i)` associated to a coefficient tuple
`c : Fin d → F`. -/
@[expose] noncomputable def coeffVecToPoly {F : Type u} [Semiring F] {d : ℕ} (c : Fin d → F) :
    Polynomial F :=
  ∑ i : Fin d, Polynomial.monomial i.val (c i)

/-- Coefficient lookup for `coeffVecToPoly c`. -/
theorem coeff_coeffVecToPoly {F : Type u} [Semiring F] {d : ℕ} (c : Fin d → F) (k : ℕ) :
    (coeffVecToPoly c).coeff k = if h : k < d then c ⟨k, h⟩ else 0 := by
  unfold coeffVecToPoly
  rw [Polynomial.finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [Polynomial.coeff_monomial]
    · intro i _ hne
      have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
      simp [Polynomial.coeff_monomial, hne']
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.val ≠ k := by
      have hilt := i.isLt
      omega
    simp [Polynomial.coeff_monomial, hne]

private theorem coeffVecToPoly_injective {F : Type u} [Semiring F] {d : ℕ} :
    Function.Injective (coeffVecToPoly (F := F) (d := d)) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : Polynomial F => p.coeff i.val) h
  simpa [coeff_coeffVecToPoly, i.isLt] using hc

/-- Every nonzero `coeffVecToPoly c` for `c : Fin d → F` has `natDegree < d`. -/
theorem coeffVecToPoly_natDegree_lt {F : Type u} [Semiring F] {d : ℕ} (c : Fin d → F)
    (h0 : coeffVecToPoly c ≠ 0) : (coeffVecToPoly c).natDegree < d := by
  by_contra hge
  have hge' : d ≤ (coeffVecToPoly c).natDegree := not_lt.mp hge
  have hlead : (coeffVecToPoly c).coeff (coeffVecToPoly c).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr h0
  rw [coeff_coeffVecToPoly, dite_eq_right (not_lt.mpr hge')] at hlead
  exact hlead rfl

private theorem coeffVecToPoly_sub {F : Type u} [Ring F] {d : ℕ} (c₁ c₂ : Fin d → F) :
    coeffVecToPoly c₁ - coeffVecToPoly c₂ = coeffVecToPoly (fun i => c₁ i - c₂ i) := by
  ext k
  simp only [Polynomial.coeff_sub, coeff_coeffVecToPoly]
  split_ifs <;> simp

private theorem coeffVecToPoly_of_coeff {F : Type u} [Semiring F] {d : ℕ} {g : Polynomial F}
    (hg : ∀ k : ℕ, d ≤ k → g.coeff k = 0) :
    coeffVecToPoly (fun i : Fin d => g.coeff i.val) = g := by
  ext k
  rw [coeff_coeffVecToPoly]
  split_ifs with hk
  · rfl
  · exact (hg k (not_lt.mp hk)).symm

private theorem coeffVecToPoly_of_natDegree_lt {F : Type u} [Semiring F] {d : ℕ} {g : Polynomial F}
    (hg : g = 0 ∨ g.natDegree < d) :
    coeffVecToPoly (fun i : Fin d => g.coeff i.val) = g := by
  refine coeffVecToPoly_of_coeff fun k hk => ?_
  rcases hg with rfl | hlt
  · simp
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)

/-- A polynomial over a field `F` is a unit if and only if it has degree `0` and nonzero constant
term. -/
theorem isUnit_poly_iff_natDegree_zero {F : Type u} [Field F] (g : Polynomial F) :
    IsUnit g ↔ g.natDegree = 0 ∧ g.coeff 0 ≠ 0 := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Polynomial.natDegree_C r, by simpa using hr.ne_zero⟩
  · rintro ⟨hdeg, hc0⟩
    refine ⟨g.coeff 0, isUnit_iff_ne_zero.mpr hc0, (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm⟩

/-- Every non-unit polynomial over a field has a monic irreducible factor. -/
theorem exists_monic_irreducible_factor {F : Type u} [Field F] {f : Polynomial F}
    (hf_nu : ¬ IsUnit f) :
    ∃ r : Polynomial F, r.Monic ∧ Irreducible r ∧ r ∣ f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨Polynomial.X, Polynomial.monic_X, Polynomial.irreducible_X, dvd_zero _⟩
  obtain ⟨r₀, hr₀_irred, hr₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hf0
  let r : Polynomial F := Polynomial.C r₀.leadingCoeff⁻¹ * r₀
  have hlc_ne : r₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr₀_irred.ne_zero
  have hr_mon : r.Monic := by
    dsimp only [r]
    rw [mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hr₀_irred.ne_zero
  have hr_assoc : Associated r r₀ := by
    refine ⟨(Units.mk0 r₀.leadingCoeff hlc_ne).map
      (Polynomial.C : F →+* Polynomial F).toMonoidHom, ?_⟩
    dsimp only [r]
    change (Polynomial.C r₀.leadingCoeff⁻¹ * r₀) * Polynomial.C r₀.leadingCoeff = r₀
    rw [mul_comm (Polynomial.C r₀.leadingCoeff⁻¹) r₀, mul_assoc, ← map_mul,
      inv_mul_cancel₀ hlc_ne, map_one, mul_one]
  exact ⟨r, hr_mon, hr_assoc.symm.irreducible hr₀_irred, hr_assoc.dvd_iff_dvd_left.mpr hr₀_dvd⟩

/-! ### 1. Polynomial Euler totient `Φ_q(P)` -/

/-- Polynomial Euler totient `Φ_q(P)`: number of polynomials `g ∈ F[X]` of degree `< P.natDegree`
coprime to `P`. -/
@[expose] noncomputable def polyEulerTotient (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F) : ℕ :=
  (Finset.univ.filter fun c : Fin P.natDegree → F =>
    (EuclideanDomain.gcd (coeffVecToPoly c) P).natDegree = 0 ∧
      (EuclideanDomain.gcd (coeffVecToPoly c) P).coeff 0 ≠ 0).card

private theorem isCoprime_iff_gcd_isUnit {F : Type u} [Field F] [DecidableEq F]
    (g P : Polynomial F) :
    IsCoprime g P ↔ (EuclideanDomain.gcd g P).natDegree = 0 ∧
      (EuclideanDomain.gcd g P).coeff 0 ≠ 0 := by
  rw [← isUnit_poly_iff_natDegree_zero]
  constructor
  · rintro ⟨a, b, hab⟩
    have hd : EuclideanDomain.gcd g P ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left g P) a)
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right g P) b)
    exact isUnit_of_dvd_one hd
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hbez : (u : Polynomial F) =
        g * EuclideanDomain.gcdA g P + P * EuclideanDomain.gcdB g P := by
      rw [hu_eq]
      exact EuclideanDomain.gcd_eq_gcd_ab g P
    refine ⟨(u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdA g P,
      (u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdB g P, ?_⟩
    calc (↑u⁻¹ * EuclideanDomain.gcdA g P) * g + (↑u⁻¹ * EuclideanDomain.gcdB g P) * P
        = ↑u⁻¹ * (g * EuclideanDomain.gcdA g P + P * EuclideanDomain.gcdB g P) := by ring
      _ = ↑u⁻¹ * (u : Polynomial F) := by rw [← hbez]
      _ = 1 := Units.inv_mul u

/-- The filter predicate defining `polyEulerTotient F P` coincides with
`IsCoprime (coeffVecToPoly c) P`. -/
theorem polyEulerTotient_coeff_iff (F : Type u) [Field F] [DecidableEq F]
    (P : Polynomial F) (c : Fin P.natDegree → F) :
    ((EuclideanDomain.gcd (coeffVecToPoly c) P).natDegree = 0 ∧
        (EuclideanDomain.gcd (coeffVecToPoly c) P).coeff 0 ≠ 0) ↔
      IsCoprime (coeffVecToPoly c) P :=
  (isCoprime_iff_gcd_isUnit _ P).symm

/-- Prime-power polynomial Euler totient: `Φ_q(P ^ e) = q ^ (e * deg P) - q ^ ((e - 1) * deg P)`
for irreducible `P ∈ F[X]` and `1 ≤ e`. -/
theorem polyEulerTotient_irred_pow (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {P : Polynomial F} (hP : Irreducible P) {e : ℕ} (he : 1 ≤ e) :
    polyEulerTotient F (P ^ e) =
      Fintype.card F ^ (e * P.natDegree) - Fintype.card F ^ ((e - 1) * P.natDegree) := by
  classical
  have hP0 : P ≠ 0 := hP.ne_zero
  have hP_deg : (P ^ e).natDegree = e * P.natDegree := Polynomial.natDegree_pow P e
  have hPdeg_pos : 1 ≤ P.natDegree := hP.natDegree_pos
  unfold polyEulerTotient
  let pred (c : Fin (P ^ e).natDegree → F) : Prop :=
    (EuclideanDomain.gcd (coeffVecToPoly c) (P ^ e)).natDegree = 0 ∧
      (EuclideanDomain.gcd (coeffVecToPoly c) (P ^ e)).coeff 0 ≠ 0
  -- Step 1: complement counting splits degree-`< e * deg P` polynomials by divisibility by `P`.
  have hpred_iff : ∀ c : Fin (P ^ e).natDegree → F, pred c ↔ ¬ P ∣ coeffVecToPoly c := fun c => by
    dsimp only [pred]
    rw [← isCoprime_iff_gcd_isUnit, IsCoprime.pow_right_iff (by omega : 0 < e), isCoprime_comm]
    exact hP.coprime_iff_not_dvd
  have hcomp : (Finset.univ.filter pred).card +
      (Finset.univ.filter fun c : Fin (P ^ e).natDegree → F => P ∣ coeffVecToPoly c).card =
      Fintype.card F ^ (e * P.natDegree) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) pred
    have htot : (Finset.univ : Finset (Fin (P ^ e).natDegree → F)).card =
        Fintype.card F ^ (e * P.natDegree) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hP_deg]
    rw [htot] at hpart
    rw [← hpart]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred_iff, not_not]
  -- Step 2: multiples of `P` of degree `< e * deg P` correspond bijectively to quotients of
  -- degree `< (e - 1) * deg P`.
  have hdvd_card :
      (Finset.univ.filter fun c : Fin (P ^ e).natDegree → F => P ∣ coeffVecToPoly c).card =
        Fintype.card F ^ ((e - 1) * P.natDegree) := by
    have hcard_rhs : Fintype.card (Fin ((e - 1) * P.natDegree) → F) =
        Fintype.card F ^ ((e - 1) * P.natDegree) := by
      rw [Fintype.card_fun, Fintype.card_fin]
    have hdeg_add : P.natDegree + (e - 1) * P.natDegree = e * P.natDegree := by
      have heq : 1 + (e - 1) = e := by omega
      calc P.natDegree + (e - 1) * P.natDegree
          = (1 + (e - 1)) * P.natDegree := by ring
        _ = e * P.natDegree := by rw [heq]
    rw [← hcard_rhs, ← Finset.card_univ]
    have hmul_lt : ∀ a : Fin ((e - 1) * P.natDegree) → F,
        P * coeffVecToPoly a = 0 ∨ (P * coeffVecToPoly a).natDegree < (P ^ e).natDegree := by
      intro a
      by_cases ha0 : coeffVecToPoly a = 0
      · left
        simp [ha0]
      · right
        rw [Polynomial.natDegree_mul hP0 ha0, hP_deg]
        have hda := coeffVecToPoly_natDegree_lt a ha0
        omega
    symm
    refine Finset.card_bij
      (fun (a : Fin ((e - 1) * P.natDegree) → F) _ =>
        fun i : Fin (P ^ e).natDegree => (P * coeffVecToPoly a).coeff i.val)
      (fun a _ => ?_)
      (fun a₁ _ a₂ _ h => ?_)
      (fun c hc => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [coeffVecToPoly_of_natDegree_lt (hmul_lt a)]
      exact dvd_mul_right P _
    · have hmul_eq : P * coeffVecToPoly a₁ = P * coeffVecToPoly a₂ := by
        rw [← coeffVecToPoly_of_natDegree_lt (hmul_lt a₁),
          ← coeffVecToPoly_of_natDegree_lt (hmul_lt a₂)]
        congr 1
      exact coeffVecToPoly_injective (mul_left_cancel₀ hP0 hmul_eq)
    · obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hc).right
      have hq_lt : q = 0 ∨ q.natDegree < (e - 1) * P.natDegree := by
        by_cases hq0 : q = 0
        · left
          exact hq0
        · right
          have hc0 : coeffVecToPoly c ≠ 0 := by
            rw [hq]
            exact mul_ne_zero hP0 hq0
          have hdc := coeffVecToPoly_natDegree_lt c hc0
          rw [hq, Polynomial.natDegree_mul hP0 hq0, hP_deg] at hdc
          omega
      refine ⟨fun j => q.coeff j.val, Finset.mem_univ _, ?_⟩
      funext i
      rw [coeffVecToPoly_of_natDegree_lt hq_lt, ← hq, coeff_coeffVecToPoly, dite_eq_left i.isLt]
  change (Finset.univ.filter pred).card = _
  omega

private theorem modByMonic_eq_iff_dvd_sub {F : Type u} [Field F] {p q M : Polynomial F}
    (hM : M.Monic) : p %ₘ M = q %ₘ M ↔ M ∣ p - q := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hM, Polynomial.sub_modByMonic, sub_eq_zero]

private theorem isCoprime_modByMonic_iff {F : Type u} [Field F] (g M : Polynomial F) :
    IsCoprime g M ↔ IsCoprime (g %ₘ M) M := by
  have hdiv := Polynomial.modByMonic_add_div g M
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + a * (g /ₘ M), ?_⟩
    calc a * (g %ₘ M) + (b + a * (g /ₘ M)) * M
        = a * (g %ₘ M + M * (g /ₘ M)) + b * M := by ring
      _ = a * g + b * M := by rw [hdiv]
      _ = 1 := hab
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * (g /ₘ M), ?_⟩
    calc a * g + (b - a * (g /ₘ M)) * M
        = a * (g %ₘ M + M * (g /ₘ M)) + (b - a * (g /ₘ M)) * M := by rw [hdiv]
      _ = a * (g %ₘ M) + b * M := by ring
      _ = 1 := hab

private theorem modByMonic_natDegree_lt_or_zero {F : Type u} [Field F] (g M : Polynomial F)
    (hM : M.Monic) : g %ₘ M = 0 ∨ (g %ₘ M).natDegree < M.natDegree := by
  by_cases h0 : M.natDegree = 0
  · left
    have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM h0
    simp [hM1]
  · right
    exact Polynomial.natDegree_modByMonic_lt g hM
      (fun h => h0 (by rw [h, Polynomial.natDegree_one]))

private theorem crt_poly_modByMonic {F : Type u} [Field F] {P Q : Polynomial F}
    (hP : P.Monic) (hQ : Q.Monic) (hcop : IsCoprime P Q)
    (c₁ : Fin P.natDegree → F) (c₂ : Fin Q.natDegree → F) :
    ∃ g : Polynomial F, (g = 0 ∨ g.natDegree < (P * Q).natDegree) ∧
      g %ₘ P = coeffVecToPoly c₁ ∧ g %ₘ Q = coeffVecToPoly c₂ := by
  obtain ⟨u, v, huv⟩ := hcop
  let g₀ : Polynomial F := coeffVecToPoly c₁ * (v * Q) + coeffVecToPoly c₂ * (u * P)
  let g : Polynomial F := g₀ %ₘ (P * Q)
  have h1PQ : P * Q ∣ g - g₀ := by
    have hdiv := Polynomial.modByMonic_add_div g₀ (P * Q)
    refine ⟨-(g₀ /ₘ (P * Q)), ?_⟩
    dsimp only [g]
    linear_combination hdiv
  have hdivP : P ∣ g - coeffVecToPoly c₁ := by
    have h2 : P ∣ g₀ - coeffVecToPoly c₁ := by
      refine ⟨coeffVecToPoly c₂ * u - coeffVecToPoly c₁ * u, ?_⟩
      dsimp only [g₀]
      linear_combination coeffVecToPoly c₁ * huv
    simpa using dvd_add (dvd_trans (dvd_mul_right P Q) h1PQ) h2
  have hdivQ : Q ∣ g - coeffVecToPoly c₂ := by
    have h2 : Q ∣ g₀ - coeffVecToPoly c₂ := by
      refine ⟨coeffVecToPoly c₁ * v - coeffVecToPoly c₂ * v, ?_⟩
      dsimp only [g₀]
      linear_combination coeffVecToPoly c₂ * huv
    simpa using dvd_add (dvd_trans (dvd_mul_left Q P) h1PQ) h2
  have hmod_self : ∀ {M : Polynomial F} (hM : M.Monic) (a : Fin M.natDegree → F),
      coeffVecToPoly a %ₘ M = coeffVecToPoly a := fun hM a => by
    by_cases h0 : coeffVecToPoly a = 0
    · rw [h0, Polynomial.zero_modByMonic]
    · exact (Polynomial.modByMonic_eq_self_iff hM).mpr (by
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hM.ne_zero]
        exact_mod_cast coeffVecToPoly_natDegree_lt a h0)
  refine ⟨g, modByMonic_natDegree_lt_or_zero g₀ (P * Q) (hP.mul hQ), ?_, ?_⟩
  · rw [(modByMonic_eq_iff_dvd_sub hP).mpr hdivP, hmod_self hP c₁]
  · rw [(modByMonic_eq_iff_dvd_sub hQ).mpr hdivQ, hmod_self hQ c₂]

private theorem polyEulerTotient_mul_coprime_of_monic (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] {P Q : Polynomial F} (hP : P.Monic) (hQ : Q.Monic) (hcop : IsCoprime P Q) :
    polyEulerTotient F (P * Q) = polyEulerTotient F P * polyEulerTotient F Q := by
  classical
  unfold polyEulerTotient
  rw [← Finset.card_product]
  -- Chinese remainder bijection sending `c` to `(c %ₘ P, c %ₘ Q)`.
  refine Finset.card_bij
    (fun (c : Fin (P * Q).natDegree → F) _ =>
      (fun i : Fin P.natDegree => (coeffVecToPoly c %ₘ P).coeff i.val,
       fun j : Fin Q.natDegree => (coeffVecToPoly c %ₘ Q).coeff j.val))
    (fun c hc => ?_)
    (fun c₁ _ c₂ _ h => ?_)
    (fun p hp => ?_)
  · -- Well-definedness: reducing modulo `P` and `Q` preserves coprimality.
    have hc_cop : IsCoprime (coeffVecToPoly c) (P * Q) :=
      (isCoprime_iff_gcd_isUnit _ _).mpr (Finset.mem_filter.mp hc).right
    have hmem : ∀ {M : Polynomial F} (hM : M.Monic), IsCoprime (coeffVecToPoly c) M →
        (fun i : Fin M.natDegree => (coeffVecToPoly c %ₘ M).coeff i.val) ∈
          Finset.univ.filter fun a : Fin M.natDegree → F =>
            (EuclideanDomain.gcd (coeffVecToPoly a) M).natDegree = 0 ∧
              (EuclideanDomain.gcd (coeffVecToPoly a) M).coeff 0 ≠ 0 := by
      intro M hM hcM
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [coeffVecToPoly_of_natDegree_lt (modByMonic_natDegree_lt_or_zero _ M hM)]
      exact (isCoprime_iff_gcd_isUnit _ M).mp ((isCoprime_modByMonic_iff _ M).mp hcM)
    exact Finset.mem_product.mpr ⟨hmem hP (IsCoprime.of_mul_right_left hc_cop),
      hmem hQ (IsCoprime.of_mul_right_right hc_cop)⟩
  · -- Injectivity: equal remainders modulo `P` and `Q` force divisibility by `P * Q`.
    have hmod_eq : ∀ {M : Polynomial F} (hM : M.Monic) (a b : Polynomial F),
        (fun i : Fin M.natDegree => (a %ₘ M).coeff i.val) =
          (fun i : Fin M.natDegree => (b %ₘ M).coeff i.val) → a %ₘ M = b %ₘ M := by
      intro M hM a b heq
      rw [← coeffVecToPoly_of_natDegree_lt (modByMonic_natDegree_lt_or_zero a M hM),
        ← coeffVecToPoly_of_natDegree_lt (modByMonic_natDegree_lt_or_zero b M hM), heq]
    have hdPQ : P * Q ∣ coeffVecToPoly c₁ - coeffVecToPoly c₂ :=
      hcop.mul_dvd ((modByMonic_eq_iff_dvd_sub hP).mp (hmod_eq hP _ _ (congrArg Prod.fst h)))
        ((modByMonic_eq_iff_dvd_sub hQ).mp (hmod_eq hQ _ _ (congrArg Prod.snd h)))
    have hzero : coeffVecToPoly c₁ - coeffVecToPoly c₂ = 0 := by
      by_contra hne
      have hle : (P * Q).natDegree ≤ (coeffVecToPoly c₁ - coeffVecToPoly c₂).natDegree :=
        Polynomial.natDegree_le_of_dvd hdPQ hne
      have hlt := coeffVecToPoly_natDegree_lt (fun k => c₁ k - c₂ k)
        (coeffVecToPoly_sub c₁ c₂ ▸ hne)
      rw [← coeffVecToPoly_sub] at hlt
      omega
    exact coeffVecToPoly_injective (sub_eq_zero.mp hzero)
  · -- Surjectivity: lift a pair of coprime residues via `crt_poly_modByMonic`.
    rcases p with ⟨c₁, c₂⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    have hc₁ : IsCoprime (coeffVecToPoly c₁) P := (isCoprime_iff_gcd_isUnit _ P).mpr hp.left.right
    have hc₂ : IsCoprime (coeffVecToPoly c₂) Q := (isCoprime_iff_gcd_isUnit _ Q).mpr hp.right.right
    obtain ⟨g, hg_deg, hmodP, hmodQ⟩ := crt_poly_modByMonic hP hQ hcop c₁ c₂
    let c : Fin (P * Q).natDegree → F := fun k => g.coeff k.val
    have hcg : coeffVecToPoly c = g := coeffVecToPoly_of_natDegree_lt hg_deg
    have hg_cop : IsCoprime g (P * Q) :=
      IsCoprime.mul_right ((isCoprime_modByMonic_iff g P).mpr (hmodP ▸ hc₁))
        ((isCoprime_modByMonic_iff g Q).mpr (hmodQ ▸ hc₂))
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hcg]
      exact (isCoprime_iff_gcd_isUnit g (P * Q)).mp hg_cop
    · apply Prod.ext
      · funext i
        dsimp only
        rw [hcg, hmodP, coeff_coeffVecToPoly, dite_eq_left i.isLt]
      · funext j
        dsimp only
        rw [hcg, hmodQ, coeff_coeffVecToPoly, dite_eq_left j.isLt]

private theorem polyEulerTotient_zero (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    polyEulerTotient F 0 = 0 := by
  unfold polyEulerTotient
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _
  have hg : coeffVecToPoly c = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hi := i.isLt
      simp only [Polynomial.natDegree_zero, Nat.not_lt_zero] at hi
  simp only [hg, EuclideanDomain.gcd_zero_left, Polynomial.coeff_zero, ne_eq, not_true_eq_false,
    and_false, not_false_eq_true]

private theorem polyEulerTotient_C_mul (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (P : Polynomial F) :
    polyEulerTotient F (Polynomial.C a * P) = polyEulerTotient F P := by
  classical
  have hdeg : (Polynomial.C a * P).natDegree = P.natDegree := Polynomial.natDegree_C_mul ha
  have hcop_iff : ∀ g : Polynomial F, IsCoprime g (Polynomial.C a * P) ↔ IsCoprime g P := fun g =>
    ⟨IsCoprime.of_mul_right_right, fun h =>
      IsCoprime.mul_right
        ⟨0, Polynomial.C a⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ ha, map_one]⟩
        h⟩
  have hpoly : ∀ c : Fin (Polynomial.C a * P).natDegree → F,
      coeffVecToPoly (c ∘ (finCongr hdeg).symm) = coeffVecToPoly c := fun c => by
    unfold coeffVecToPoly
    exact Fintype.sum_equiv (finCongr hdeg).symm _ _ fun _ => rfl
  unfold polyEulerTotient
  refine Finset.card_bij
    (fun (c : Fin (Polynomial.C a * P).natDegree → F) _ => c ∘ (finCongr hdeg).symm)
    (fun c hc => ?_)
    (fun c₁ _ c₂ _ h => ?_)
    (fun c hc => ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc' : IsCoprime (coeffVecToPoly c) (Polynomial.C a * P) :=
      (isCoprime_iff_gcd_isUnit _ _).mpr (Finset.mem_filter.mp hc).right
    rw [hpoly c]
    exact (isCoprime_iff_gcd_isUnit _ P).mp ((hcop_iff _).mp hc')
  · funext i
    have hi := congrFun h (finCongr hdeg i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi
  · refine ⟨c ∘ finCongr hdeg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hc' : IsCoprime (coeffVecToPoly c) P :=
        (isCoprime_iff_gcd_isUnit _ P).mpr (Finset.mem_filter.mp hc).right
      have hpoly' : coeffVecToPoly (c ∘ finCongr hdeg) = coeffVecToPoly c := by
        unfold coeffVecToPoly
        exact Fintype.sum_equiv (finCongr hdeg) _ _ fun _ => rfl
      rw [hpoly']
      exact (isCoprime_iff_gcd_isUnit _ _).mp ((hcop_iff _).mpr hc')
    · funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- Multiplicativity of `polyEulerTotient` on coprime polynomials:
`Φ_q(P * Q) = Φ_q(P) * Φ_q(Q)`. -/
theorem polyEulerTotient_mul_coprime (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {P Q : Polynomial F} (hcop : IsCoprime P Q) :
    polyEulerTotient F (P * Q) = polyEulerTotient F P * polyEulerTotient F Q := by
  by_cases hP0 : P = 0
  · simp [hP0, polyEulerTotient_zero]
  by_cases hQ0 : Q = 0
  · simp [hQ0, polyEulerTotient_zero]
  -- Normalize `P` and `Q` to monic associates `P'` and `Q'`, then apply the monic case.
  set a := P.leadingCoeff
  set b := Q.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hb : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  set P' : Polynomial F := Polynomial.C a⁻¹ * P
  set Q' : Polynomial F := Polynomial.C b⁻¹ * Q
  have hP'_mon : P'.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ ha]
  have hQ'_mon : Q'.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hb]
  have hP_eq : P = Polynomial.C a * P' := by
    simp only [P', ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hQ_eq : Q = Polynomial.C b * Q' := by
    simp only [Q', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  have hPQ_eq : P * Q = Polynomial.C (a * b) * (P' * Q') := by
    rw [hP_eq, hQ_eq, map_mul]
    ring
  have hcop' : IsCoprime P' Q' := by
    rw [hP_eq, hQ_eq] at hcop
    exact hcop.of_mul_left_right.of_mul_right_right
  rw [hPQ_eq, polyEulerTotient_C_mul F (mul_ne_zero ha hb),
    polyEulerTotient_mul_coprime_of_monic F hP'_mon hQ'_mon hcop',
    hP_eq, hQ_eq, polyEulerTotient_C_mul F ha, polyEulerTotient_C_mul F hb]

/-! ### 2. Normal-basis predicates, Frobenius `F[X]`-module action, and Hensel–Ore count -/

/-- Predicate asserting that the `n`-step `|F|`-Frobenius orbit
`{α, α^q, …, α^(q^(n-1))}` of `α : E` is `F`-linearly independent. When `E / F` is
finite-dimensional and `n = Module.finrank F E`, this is equivalent to
`IsNormalBasisElem F α`. -/
@[expose] def IsFrobOrbitLinearIndependent (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (n : ℕ) (α : E) : Prop :=
  LinearIndependent F (fun i : Fin n => α ^ (Fintype.card F ^ i.val))

/-- Computable decidability of `IsFrobOrbitLinearIndependent` via the Moore determinant. -/
instance instDecidableIsFrobOrbitLinearIndependent (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (n : ℕ) (α : E) :
    Decidable (IsFrobOrbitLinearIndependent F n α) :=
  decidable_of_iff
    ((oreMooreMatrix F (fun i : Fin n => α ^ (Fintype.card F ^ i.val))).det ≠ 0)
    (linearIndependent_iff_det_oreMooreMatrix_ne_zero F _).symm

/-- Predicate asserting that `α : E` generates an `F`-normal basis
`{α, α^q, …, α^(q^(n-1))}` of `E / F` (where `n = Module.finrank F E`), i.e., its
`|F|`-Frobenius orbit of length `Module.finrank F E` is `F`-linearly independent and spans `E`. -/
@[expose] def IsNormalBasisElem (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (α : E) : Prop :=
  LinearIndependent F (fun i : Fin (Module.finrank F E) => α ^ (Fintype.card F ^ i.val)) ∧
  Submodule.span F
    (Set.range fun i : Fin (Module.finrank F E) => α ^ (Fintype.card F ^ i.val)) = ⊤

/-- Over a finite-dimensional extension `E / F`, `α : E` generates an `F`-normal basis if and
only if its `Module.finrank F E`-step `|F|`-Frobenius orbit is `F`-linearly independent. -/
theorem isNormalBasisElem_iff_isFrobOrbitLinearIndependent (F : Type u) {E : Type v}
    [Field F] [Fintype F] [Field E] [Algebra F E] [Module.Finite F E] (α : E) :
    IsNormalBasisElem F α ↔ IsFrobOrbitLinearIndependent F (Module.finrank F E) α := by
  constructor
  · exact And.left
  · intro hlin
    refine ⟨hlin, ?_⟩
    exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hlin).trans (Fintype.card_fin (Module.finrank F E)))

/-- Decidability of `IsNormalBasisElem` over a finite-dimensional extension via the Moore
determinant of the `Module.finrank F E`-step Frobenius orbit. -/
noncomputable instance instDecidableIsNormalBasisElem (F : Type u) {E : Type v} [Field F]
    [Fintype F] [Field E] [DecidableEq E] [Algebra F E] [Module.Finite F E] (α : E) :
    Decidable (IsNormalBasisElem F α) :=
  decidable_of_iff (IsFrobOrbitLinearIndependent F (Module.finrank F E) α)
    (isNormalBasisElem_iff_isFrobOrbitLinearIndependent F α).symm

/-- Frobenius `F`-linear endomorphism `x ↦ x ^ |F|` of `E`. -/
private def frobLinMap (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Algebra F E] :
    E →ₗ[F] E where
  toFun x := x ^ Fintype.card F
  map_add' x y := by simpa using frobPow_add F 1 x y
  map_smul' c x := by simpa using frobPow_smul F 1 c x

private theorem frobLinMap_pow_apply (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Algebra F E] (k : ℕ) (x : E) :
    ((frobLinMap F E) ^ k) x = x ^ (Fintype.card F ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (frobLinMap F E) (((frobLinMap F E) ^ k) x) = _
    rw [ih]
    change (x ^ (Fintype.card F ^ k)) ^ Fintype.card F = _
    rw [← pow_mul, ← pow_succ]

/-- Action of `F[X]` on `E` by evaluating at the `q`-Frobenius endomorphism `frobLinMap F E`. -/
private noncomputable def frobAct (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (g : Polynomial F) (x : E) : E :=
  (Polynomial.aeval (frobLinMap F E) g) x

section FrobActLemmas

variable (F : Type u) {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]

private theorem frobAct_zero (g : Polynomial F) : frobAct F g (0 : E) = 0 :=
  map_zero (Polynomial.aeval (frobLinMap F E) g)

private theorem frobAct_add (g h : Polynomial F) (x : E) :
    frobAct F (g + h) x = frobAct F g x + frobAct F h x := by
  simp [frobAct]

private theorem frobAct_add_right (g : Polynomial F) (x y : E) :
    frobAct F g (x + y) = frobAct F g x + frobAct F g y :=
  map_add (Polynomial.aeval (frobLinMap F E) g) x y

private theorem frobAct_mul (g h : Polynomial F) (x : E) :
    frobAct F (g * h) x = frobAct F g (frobAct F h x) := by
  simp [frobAct]

private theorem frobAct_monomial (k : ℕ) (c : F) (x : E) :
    frobAct F (Polynomial.monomial k c) x = c • x ^ (Fintype.card F ^ k) := by
  rw [frobAct, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X]
  change (algebraMap F (E →ₗ[F] E) c) (((frobLinMap F E) ^ k) x) = _
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, frobLinMap_pow_apply]
  rfl

private theorem frobAct_sum_range (g : Polynomial F) (x : E) :
    frobAct F g x =
      ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k • x ^ (Fintype.card F ^ k) := by
  conv_lhs => rw [Polynomial.as_sum_range g]
  simp only [frobAct, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => frobAct_monomial F k (g.coeff k) x

private theorem frobAct_coeffVecToPoly {n : ℕ} (c : Fin n → F) (x : E) :
    frobAct F (coeffVecToPoly c) x = ∑ i : Fin n, c i • x ^ (Fintype.card F ^ i.val) := by
  unfold coeffVecToPoly
  simp only [frobAct, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => frobAct_monomial F i.val (c i) x

end FrobActLemmas

private theorem frobAct_X_pow_sub_one (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x : E) :
    frobAct F ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) x = 0 := by
  let : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank (K := F) (V := E)
  rw [frobAct, map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply,
    frobLinMap_pow_apply, ← hcard]
  change x ^ Fintype.card E - x = 0
  rw [FiniteField.pow_card, sub_self]

private theorem exists_frobAct_ne_zero (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {g : Polynomial F} (hg0 : g ≠ 0)
    (hgdeg : g.natDegree < Module.finrank F E) :
    ∃ x : E, frobAct F g x ≠ 0 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Realize `x ↦ frobAct F g x` as evaluation of a nonzero polynomial `G ∈ E[X]` of degree
  -- at most `q ^ g.natDegree < |E|`.
  let G : Polynomial E :=
    ∑ k ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (algebraMap F E (g.coeff k)) * Polynomial.X ^ (q ^ k)
  have hG_eval : ∀ x : E, G.eval x = frobAct F g x := fun x => by
    rw [frobAct_sum_range]
    change (Polynomial.evalRingHom x) G = _
    dsimp only [G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      Algebra.smul_def]
  have hG_coeff_top : G.coeff (q ^ g.natDegree) = algebraMap F E g.leadingCoeff := by
    dsimp only [G]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single g.natDegree]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one,
        Polynomial.leadingCoeff]
    · intro k _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      intro hpow
      exact hne (Nat.pow_right_injective hq2 hpow).symm
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hG0 : G ≠ 0 := fun h0 => by
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have htop := hG_coeff_top
    rw [h0, Polynomial.coeff_zero] at htop
    exact hlc ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp htop.symm)
  have hG_deg : G.natDegree ≤ q ^ g.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    dsimp only [G]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_le : q ^ k ≤ q ^ g.natDegree := Nat.pow_le_pow_right (by omega) hk_le
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  -- Since `G.roots.card ≤ G.natDegree < |E|`, `G` cannot vanish on all of `E`.
  have hlt_card : G.roots.card < Fintype.card E := by
    have hcardE : Fintype.card E = q ^ Module.finrank F E :=
      Module.card_eq_pow_finrank (K := F) (V := E)
    have hpow_lt : q ^ g.natDegree < q ^ Module.finrank F E :=
      Nat.pow_lt_pow_right hq2 hgdeg
    calc G.roots.card ≤ G.natDegree := Polynomial.card_roots' G
      _ ≤ q ^ g.natDegree := hG_deg
      _ < q ^ Module.finrank F E := hpow_lt
      _ = Fintype.card E := hcardE.symm
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset E) ⊆ G.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG0, Polynomial.IsRoot, hG_eval]
    exact hall x
  have hle : Fintype.card E ≤ G.roots.card := by
    calc Fintype.card E = (Finset.univ : Finset E).card := rfl
      _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ G.roots.card := Multiset.toFinset_card_le G.roots
  omega

/-- Minimal monic `σ`-annihilator polynomial of `x : E`. -/
private theorem exists_minFrobAnn (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hn : 1 ≤ Module.finrank F E) (x : E) :
    ∃ m : Polynomial F, m.Monic ∧ ∀ g : Polynomial F, frobAct F g x = 0 ↔ m ∣ g := by
  classical
  let P_ann (d : ℕ) : Prop := ∃ g : Polynomial F, g.Monic ∧ g.natDegree = d ∧ frobAct F g x = 0
  have hex : ∃ d, P_ann d := by
    have hXn_monic : ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    exact ⟨_, _, hXn_monic, rfl, frobAct_X_pow_sub_one F E x⟩
  let d₀ := Nat.find hex
  obtain ⟨m, hm_monic, hm_deg, hm_ann⟩ := Nat.find_spec hex
  refine ⟨m, hm_monic, fun g => ⟨fun hg => ?_, fun ⟨q, hq⟩ => ?_⟩⟩
  · -- Euclidean division by `m` leaves a remainder that also annihilates `x`, hence vanishes.
    have hrem_ann : frobAct F (g %ₘ m) x = 0 := by
      have hdiv := Polynomial.modByMonic_add_div g m
      have h0 : frobAct F (g %ₘ m + m * (g /ₘ m)) x = 0 := by
        rw [hdiv]
        exact hg
      have hmul0 : frobAct F (m * (g /ₘ m)) x = 0 := by
        rw [mul_comm, frobAct_mul, hm_ann]
        exact map_zero _
      rw [frobAct_add, hmul0, add_zero] at h0
      exact h0
    have hrem0 : g %ₘ m = 0 := by
      by_contra hr0
      have hlt : (g %ₘ m).natDegree < d₀ := by
        dsimp only [d₀]
        rw [← hm_deg]
        exact Polynomial.natDegree_modByMonic_lt g hm_monic fun h1 => by
          rw [h1, Polynomial.modByMonic_one] at hr0
          exact hr0 rfl
      let r' := Polynomial.C (g %ₘ m).leadingCoeff⁻¹ * (g %ₘ m)
      have hr'_monic : r'.Monic := by
        dsimp only [r']
        rw [mul_comm]
        exact Polynomial.monic_mul_leadingCoeff_inv hr0
      have hr'_deg : r'.natDegree = (g %ₘ m).natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr0))
      have hr'_ann : frobAct F r' x = 0 := by
        dsimp only [r']
        rw [frobAct_mul, hrem_ann]
        exact map_zero _
      exact Nat.find_min hex hlt ⟨r', hr'_monic, hr'_deg, hr'_ann⟩
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hm_monic).mp hrem0
  · rw [hq, mul_comm, frobAct_mul, hm_ann]
    exact map_zero _

private theorem exists_max_pow_dvd {F : Type u} [Field F] {P Q : Polynomial F}
    (hP_deg : 1 ≤ P.natDegree) (hQ0 : Q ≠ 0) :
    ∃ e : ℕ, P ^ e ∣ Q ∧ ¬ P ^ (e + 1) ∣ Q := by
  classical
  have hfin : ∃ k : ℕ, ¬ P ^ k ∣ Q := by
    refine ⟨Q.natDegree + 1, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ0
    rw [Polynomial.natDegree_pow P] at hle
    nlinarith
  let k := Nat.find hfin
  have hkspec : ¬ P ^ k ∣ Q := Nat.find_spec hfin
  have hk0 : k ≠ 0 := fun h0 => hkspec (by
    rw [h0, pow_zero]
    exact one_dvd Q)
  have hprev : P ^ (k - 1) ∣ Q := by
    by_contra hnot
    exact Nat.find_min hfin (by omega : k - 1 < k) hnot
  refine ⟨k - 1, hprev, ?_⟩
  have heq : k - 1 + 1 = k := by omega
  rw [heq]
  exact hkspec

private theorem exists_elem_with_minFrobAnn_prime_pow (F : Type u) (E : Type v) [Field F]
    [Fintype F] [Field E] [Finite E] [Algebra F E] (hn : 1 ≤ Module.finrank F E)
    {P : Polynomial F} (hP_monic : P.Monic) (hP_irred : Irreducible P) {e : ℕ} (he1 : 1 ≤ e)
    (hPe_dvd_H : P ^ e ∣ (Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) :
    ∃ y₁ : E, ∀ g : Polynomial F, frobAct F g y₁ = 0 ↔ P ^ e ∣ g := by
  classical
  set n := Module.finrank F E
  set H : Polynomial F := (Polynomial.X : Polynomial F) ^ n - 1
  have hH_monic : H.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hH_deg : H.natDegree = n := by
    simpa [H] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
  have hP_deg_pos : 1 ≤ P.natDegree := hP_irred.natDegree_pos
  -- Step 1: pick `x : E` not annihilated by `H / P`; its minimal annihilator `mx` must be
  -- divisible by `P ^ e`.
  obtain ⟨H', hH_eq⟩ := dvd_trans (dvd_pow_self P (by omega)) hPe_dvd_H
  have hH'_ne : H' ≠ 0 := fun h0 => hH_monic.ne_zero (by rw [hH_eq, h0, mul_zero])
  have hH'_deg : H'.natDegree < n := by
    have hm := Polynomial.natDegree_mul hP_monic.ne_zero hH'_ne
    rw [← hH_eq, hH_deg] at hm
    omega
  obtain ⟨x, hx⟩ := exists_frobAct_ne_zero F E hH'_ne hH'_deg
  obtain ⟨mx, hmx_monic, hmx_iff⟩ := exists_minFrobAnn F E hn x
  have hmx_dvd_H : mx ∣ H := (hmx_iff H).mp (frobAct_X_pow_sub_one F E x)
  have hmx_ndvd_H' : ¬ mx ∣ H' := fun hd => hx ((hmx_iff H').mpr hd)
  have hPe_dvd_mx : P ^ e ∣ mx := by
    obtain ⟨a, hPa_dvd, hPa1_ndvd⟩ := exists_max_pow_dvd hP_deg_pos hmx_monic.ne_zero
    obtain ⟨mx', hmx_eq⟩ := hPa_dvd
    have hP_ndvd_mx' : ¬ P ∣ mx' := fun ⟨R, hR⟩ =>
      hPa1_ndvd ⟨R, by
        rw [hmx_eq, hR, pow_succ]
        ring⟩
    have hcop_mx' : IsCoprime P mx' := hP_irred.coprime_iff_not_dvd.mpr hP_ndvd_mx'
    have hmx'_dvd_H' : mx' ∣ H' := by
      have hd1 : mx' ∣ P * H' := by
        rw [← hH_eq]
        exact dvd_trans ⟨P ^ a, by rw [hmx_eq, mul_comm]⟩ hmx_dvd_H
      exact hcop_mx'.symm.dvd_of_dvd_mul_left hd1
    by_contra hnot_e
    have ha_lt_e : a < e := by
      by_contra hge
      exact hnot_e (dvd_trans (pow_dvd_pow P (not_lt.mp hge)) ⟨mx', hmx_eq⟩)
    have hPa_dvd_H' : P ^ a ∣ H' := by
      obtain ⟨R, hR⟩ := hPe_dvd_H
      have h1 : P * H' = P * (P ^ (e - 1) * R) := by
        rw [← hH_eq, hR, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
      exact dvd_trans (pow_dvd_pow P (by omega : a ≤ e - 1))
        ⟨R, mul_left_cancel₀ hP_monic.ne_zero h1⟩
    exact hmx_ndvd_H' (hmx_eq ▸ hcop_mx'.pow_left.mul_dvd hPa_dvd_H' hmx'_dvd_H')
  -- Step 2: act on `x` by the cofactor `R = mx / P ^ e` to obtain exact annihilator `P ^ e`.
  obtain ⟨R, hR⟩ := hPe_dvd_mx
  have hR0 : R ≠ 0 := fun h0 => hmx_monic.ne_zero (by rw [hR, h0, mul_zero])
  refine ⟨frobAct F R x, fun g => ?_⟩
  rw [← frobAct_mul, hmx_iff, hR]
  constructor
  · intro ⟨T, hT⟩
    refine ⟨T, mul_left_cancel₀ hR0 ?_⟩
    calc R * g = g * R := mul_comm _ _
      _ = P ^ e * R * T := hT
      _ = R * (P ^ e * T) := by ring
  · intro ⟨T, hT⟩
    refine ⟨T, ?_⟩
    rw [hT]
    ring

private theorem frobAct_ann_add_of_isCoprime {F : Type u} {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] {A B : Polynomial F} (hcop : IsCoprime A B) {y₁ y₂ : E}
    (hy₁ : ∀ g : Polynomial F, frobAct F g y₁ = 0 ↔ A ∣ g)
    (hy₂ : ∀ g : Polynomial F, frobAct F g y₂ = 0 ↔ B ∣ g) :
    ∀ g : Polynomial F, frobAct F g (y₁ + y₂) = 0 ↔ A * B ∣ g := by
  intro g
  constructor
  · intro hg
    have hproj : ∀ {C : Polynomial F} {u v : E},
        frobAct F g (u + v) = 0 → frobAct F C v = 0 → frobAct F (g * C) u = 0 := by
      intro C u v huv hv
      have h0 : frobAct F C (frobAct F g (u + v)) = 0 := by
        rw [huv]
        exact frobAct_zero F C
      have hv0 : frobAct F (g * C) v = 0 := by
        rw [frobAct_mul, hv, frobAct_zero]
      rw [← frobAct_mul, mul_comm C g, frobAct_add_right, hv0, add_zero] at h0
      exact h0
    have hd1 : A ∣ g :=
      hcop.dvd_of_dvd_mul_right ((hy₁ _).mp (hproj hg ((hy₂ B).mpr dvd_rfl)))
    have hd2 : B ∣ g :=
      hcop.symm.dvd_of_dvd_mul_right
        ((hy₂ _).mp (hproj (add_comm y₁ y₂ ▸ hg) ((hy₁ A).mpr dvd_rfl)))
    exact hcop.mul_dvd hd1 hd2
  · intro ⟨T, hT⟩
    rw [hT, frobAct_add_right, (hy₁ _).mpr ⟨B * T, by ring⟩,
      (hy₂ _).mpr ⟨A * T, by ring⟩, add_zero]

private theorem exists_elem_with_minFrobAnn (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hn : 1 ≤ Module.finrank F E) :
    ∀ Q : Polynomial F, Q.Monic → Q ∣ (Polynomial.X : Polynomial F) ^ Module.finrank F E - 1 →
      ∃ y : E, ∀ g : Polynomial F, frobAct F g y = 0 ↔ Q ∣ g := by
  classical
  intro Q
  induction hdegQ : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    intro hQ_monic hQ_dvd
    by_cases hd0 : d = 0
    · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic (hdegQ ▸ hd0)
      subst hQ1
      refine ⟨0, fun g => ?_⟩
      simp [frobAct]
    · -- Split off a maximal prime-power factor `P ^ e ∥ Q` and combine by induction.
      have hQ_nu : ¬ IsUnit Q := fun hu =>
        hd0 (hdegQ ▸ ((isUnit_poly_iff_natDegree_zero Q).mp hu).left)
      obtain ⟨P, hP_monic, hP_irred, hP_dvd⟩ :=
        exists_monic_irreducible_factor hQ_nu
      have hP_deg_pos : 1 ≤ P.natDegree := hP_irred.natDegree_pos
      obtain ⟨e, hPe_dvd_Q, hPe1_ndvd_Q⟩ := exists_max_pow_dvd hP_deg_pos hQ_monic.ne_zero
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0
        exact hPe1_ndvd_Q (by simpa using hP_dvd)
      obtain ⟨Q', hQ_eq⟩ := hPe_dvd_Q
      have hQ'_monic : Q'.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hQ_eq
        rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, (hP_monic.pow e).leadingCoeff,
          one_mul] at hlc
        exact hlc.symm
      have hP_ndvd_Q' : ¬ P ∣ Q' := fun ⟨R, hR⟩ =>
        hPe1_ndvd_Q ⟨R, by
          rw [hQ_eq, hR, pow_succ]
          ring⟩
      have hcop : IsCoprime (P ^ e) Q' :=
        (hP_irred.coprime_iff_not_dvd.mpr hP_ndvd_Q').pow_left
      obtain ⟨y₁, hy₁⟩ := exists_elem_with_minFrobAnn_prime_pow F E hn hP_monic hP_irred he1
        (dvd_trans ⟨Q', hQ_eq⟩ hQ_dvd)
      have hdegQ'_lt : Q'.natDegree < d := by
        have hm := Polynomial.natDegree_mul (hP_monic.pow e).ne_zero hQ'_monic.ne_zero
        rw [← hQ_eq, hdegQ, Polynomial.natDegree_pow P] at hm
        nlinarith
      obtain ⟨y₂, hy₂⟩ := ih Q'.natDegree hdegQ'_lt Q' rfl hQ'_monic
        (dvd_trans ⟨P ^ e, by rw [hQ_eq, mul_comm]⟩ hQ_dvd)
      exact ⟨y₁ + y₂, fun g => hQ_eq ▸ frobAct_ann_add_of_isCoprime hcop hy₁ hy₂ g⟩

private theorem isNormalBasisElem_frobAct_iff_isCoprime (F : Type u) {E : Type v}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {α₀ : E}
    (hα₀ : ∀ g : Polynomial F,
      frobAct F g α₀ = 0 ↔ ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) ∣ g)
    (c : Fin (Module.finrank F E) → F) :
    IsNormalBasisElem F (frobAct F (coeffVecToPoly c) α₀) ↔
      IsCoprime (coeffVecToPoly c) ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) := by
  classical
  let n := Module.finrank F E
  let H : Polynomial F := (Polynomial.X : Polynomial F) ^ n - 1
  have hn : 1 ≤ n := Module.finrank_pos
  have hH_monic : H.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hH_deg : H.natDegree = n := by
    simpa [H] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
  rw [isNormalBasisElem_iff_isFrobOrbitLinearIndependent]
  unfold IsFrobOrbitLinearIndependent
  rw [Fintype.linearIndependent_iff]
  constructor
  · -- Non-coprimality gives a proper divisor `h = H / gcd(c, H)` producing a linear relation.
    intro hlin
    by_contra hncop
    have hnu : ¬ IsUnit (EuclideanDomain.gcd (coeffVecToPoly c) H) := fun hu =>
      hncop ((isCoprime_iff_gcd_isUnit _ _).mpr ((isUnit_poly_iff_natDegree_zero _).mp hu))
    set d := EuclideanDomain.gcd (coeffVecToPoly c) H
    have hd0 : d ≠ 0 := fun h0 =>
      hH_monic.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
    have hd_deg : 1 ≤ d.natDegree := by
      by_contra hlt
      have h0 : d.natDegree = 0 := by omega
      have hc0 : d.coeff 0 ≠ 0 := fun h =>
        hd0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero])
      exact hnu ((isUnit_poly_iff_natDegree_zero d).mpr ⟨h0, hc0⟩)
    obtain ⟨h, hh⟩ := EuclideanDomain.gcd_dvd_right (coeffVecToPoly c) H
    have hh0 : h ≠ 0 := fun h0 => hH_monic.ne_zero (by rw [hh, h0, mul_zero])
    have hh_deg : h.natDegree < n := by
      have hm := Polynomial.natDegree_mul hd0 hh0
      rw [← hh, hH_deg] at hm
      omega
    let a : Fin n → F := fun i => h.coeff i.val
    have ha_poly : coeffVecToPoly a = h := coeffVecToPoly_of_natDegree_lt (Or.inr hh_deg)
    have ha_rel : ∑ i : Fin n,
        a i • (frobAct F (coeffVecToPoly c) α₀) ^ (Fintype.card F ^ i.val) = 0 := by
      rw [← frobAct_coeffVecToPoly, ha_poly, ← frobAct_mul, hα₀]
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (coeffVecToPoly c) H
      refine ⟨q, ?_⟩
      calc h * coeffVecToPoly c = h * (d * q) := by rw [hq]
        _ = (d * h) * q := by ring
        _ = H * q := by rw [← hh]
    have ha0 := hlin a ha_rel
    apply hh0
    rw [← ha_poly]
    have : a = 0 := funext ha0
    simp [coeffVecToPoly, this]
  · -- Conversely, coprimality forces any degree-`< n` annihilator `a` of `c · α₀` to vanish.
    intro hcop a ha_rel i
    rw [← frobAct_coeffVecToPoly] at ha_rel
    have hdvd : H ∣ coeffVecToPoly a * coeffVecToPoly c := by
      rw [← hα₀, frobAct_mul]
      exact ha_rel
    have hdvd_a : H ∣ coeffVecToPoly a := hcop.symm.dvd_of_dvd_mul_right hdvd
    have ha0 : coeffVecToPoly a = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_a hne
      have hlt := coeffVecToPoly_natDegree_lt a hne
      omega
    have hc := congrArg (fun p : Polynomial F => p.coeff i.val) ha0
    simpa [coeff_coeffVecToPoly, i.isLt] using hc

/-- Hensel–Ore exact normal-basis enumeration theorem: for every finite field extension `E / F`
of degree `n = finrank F E`, the number of normal-basis generators in `E` equals
`Φ_q(X ^ n - 1) ≥ 1`. -/
theorem card_normalBasisElems_eq_polyEulerTotient (F : Type u) (E : Type v)
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] :
    (Finset.univ.filter (IsNormalBasisElem F (E := E))).card =
      polyEulerTotient F ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) ∧
    1 ≤ polyEulerTotient F ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) := by
  classical
  have hn : 1 ≤ Module.finrank F E := Module.finrank_pos
  set n := Module.finrank F E
  set H : Polynomial F := (Polynomial.X : Polynomial F) ^ n - 1
  have hH_monic : H.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hH_deg : H.natDegree = n := by
    simpa [H] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
  -- Step 1: pick a cyclic `F[X]`-module generator `α₀` with minimal annihilator `H = X ^ n - 1`.
  obtain ⟨α₀, hα₀⟩ := exists_elem_with_minFrobAnn F E hn H hH_monic dvd_rfl
  let Φ : (Fin n → F) → E := fun c => frobAct F (coeffVecToPoly c) α₀
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ h
    have hdiff : frobAct F (coeffVecToPoly c₁ - coeffVecToPoly c₂) α₀ = 0 := by
      have := congrArg (fun x => x - frobAct F (coeffVecToPoly c₂) α₀) h
      simpa [Φ, frobAct] using this
    have hdvd : H ∣ coeffVecToPoly c₁ - coeffVecToPoly c₂ := (hα₀ _).mp hdiff
    have hzero : coeffVecToPoly c₁ - coeffVecToPoly c₂ = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt := coeffVecToPoly_natDegree_lt (fun i => c₁ i - c₂ i)
        (coeffVecToPoly_sub c₁ c₂ ▸ hne)
      rw [← coeffVecToPoly_sub] at hlt
      omega
    exact coeffVecToPoly_injective (sub_eq_zero.mp hzero)
  have hcard_eq : Fintype.card (Fin n → F) = Fintype.card E := by
    rw [Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := F) (V := E)]
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩
  have hΦ_nb_iff : ∀ c : Fin n → F, IsNormalBasisElem F (Φ c) ↔ IsCoprime (coeffVecToPoly c) H :=
    fun c => isNormalBasisElem_frobAct_iff_isCoprime F hα₀ c
  -- Step 2: transfer the normal-basis count across the bijection `Φ` to `polyEulerTotient F H`.
  have hcount : (Finset.univ.filter (IsNormalBasisElem F (E := E))).card =
      polyEulerTotient F H := by
    unfold polyEulerTotient
    symm
    refine Finset.card_bij
      (fun (c : Fin H.natDegree → F) _ => Φ (fun i => c (Fin.cast hH_deg.symm i)))
      (fun c hc => ?_)
      (fun c₁ _ c₂ _ h => ?_)
      (fun α hα => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hΦ_nb_iff _).mpr ?_⟩
      have hcop := (isCoprime_iff_gcd_isUnit _ H).mpr (Finset.mem_filter.mp hc).right
      have heq : coeffVecToPoly (fun i : Fin n => c (Fin.cast hH_deg.symm i)) =
          coeffVecToPoly c := by
        unfold coeffVecToPoly
        exact Fintype.sum_equiv (Fin.castOrderIso hH_deg).symm.toEquiv _ _ fun _ => rfl
      rwa [heq]
    · have hc' := hΦ_inj h
      funext i
      have hi := congrFun hc' (Fin.cast hH_deg i)
      simpa using hi
    · obtain ⟨c, rfl⟩ := hΦ_bij.surjective α
      have hcop := (hΦ_nb_iff c).mp (Finset.mem_filter.mp hα).right
      refine ⟨fun i : Fin H.natDegree => c (Fin.cast hH_deg i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : coeffVecToPoly (fun i : Fin H.natDegree => c (Fin.cast hH_deg i)) =
            coeffVecToPoly c := by
          unfold coeffVecToPoly
          exact Fintype.sum_equiv (Fin.castOrderIso hH_deg).toEquiv _ _ fun _ => rfl
        rw [heq]
        exact (isCoprime_iff_gcd_isUnit _ H).mp hcop
      · congr 1
  -- Step 3: `α₀ = Φ (1, 0, …, 0)` witnesses positivity `1 ≤ Φ_q(X ^ n - 1)`.
  have hpos : 1 ≤ (Finset.univ.filter (IsNormalBasisElem F (E := E))).card := by
    refine Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    let c1 : Fin n → F := fun i => if i.val = 0 then 1 else 0
    have hc1 : coeffVecToPoly c1 = 1 := by
      ext k
      rw [coeff_coeffVecToPoly, Polynomial.coeff_one]
      by_cases hk0 : k = 0
      · subst hk0
        have hn0 : 0 < n := by omega
        simp [c1, hn0]
      · by_cases hk : k < n
        · simp [c1, hk, hk0]
        · simp [hk, hk0]
    have hΦ1 : Φ c1 = α₀ := by
      change frobAct F (coeffVecToPoly c1) α₀ = α₀
      rw [hc1, frobAct, map_one]
      rfl
    rw [← hΦ1, hΦ_nb_iff, hc1]
    exact isCoprime_one_left
  exact ⟨hcount, hcount ▸ hpos⟩

/-- Modular prime-power specialization of Hensel–Ore normal-basis enumeration:
when `CharP F p` (`p` prime) and `finrank F E = p ^ a`, there are exactly
`|F| ^ (p ^ a) - |F| ^ (p ^ a - 1)` normal-basis generators in `E`. -/
theorem card_normalBasisElems_char_pow (F : Type u) (E : Type v)
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    {p a : ℕ} (hp : Nat.Prime p) [CharP F p] (hdeg : Module.finrank F E = p ^ a) :
    (Finset.univ.filter (IsNormalBasisElem F (E := E))).card =
      Fintype.card F ^ (p ^ a) - Fintype.card F ^ (p ^ a - 1) := by
  classical
  have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have hmain := (card_normalBasisElems_eq_polyEulerTotient F E).left
  rw [hmain, hdeg]
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (Polynomial.X : Polynomial F) ^ (p ^ a) - 1 = (Polynomial.X - 1) ^ (p ^ a) := by
    have hadd := add_pow_char_pow (R := Polynomial F) (p := p) (n := a) (Polynomial.X - 1) 1
    rw [sub_add_cancel, one_pow] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  have hX1 : (Polynomial.X - 1 : Polynomial F) = Polynomial.X - Polynomial.C 1 := by simp
  rw [hpow, hX1, polyEulerTotient_irred_pow F (Polynomial.irreducible_X_sub_C 1) hpa,
    Polynomial.natDegree_X_sub_C, mul_one, mul_one]

end Cslib.FieldTheory.OreStickelberger
