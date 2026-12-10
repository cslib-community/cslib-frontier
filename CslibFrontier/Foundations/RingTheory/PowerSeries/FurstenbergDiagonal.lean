/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate (Mathlib, Furstenberg diagonal formula for implicit power series)

public import CslibFrontier.Init
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Furstenberg's Diagonal Formula for Implicit Power Series

This module develops formal locally-finite summation of univariate power series, bivariate
coefficient extraction, diagonal and blowup operators, bivariate Hasse derivatives, and
Furstenberg's diagonal representation for implicit formal power series roots in arbitrary and
positive characteristic inside `namespace Cslib.RingTheory.PowerSeries`.

## Main definitions

* `Cslib.RingTheory.PowerSeries.SummableCoeff`, `Cslib.RingTheory.PowerSeries.formalSum`,
  `Cslib.RingTheory.PowerSeries.HasFormalSum`: algebraic coefficientwise local finiteness and formal
  summation of families of univariate formal power series over arbitrary semirings.
* `Cslib.RingTheory.PowerSeries.bivarIdx`, `Cslib.RingTheory.PowerSeries.bivarCoeffY`,
  `Cslib.RingTheory.PowerSeries.bivarCoeffYInt`: bivariate multi-index constructor and extraction of
  $y^k$-coefficients ($k \in \mathbb{N}$ or $k \in \mathbb{Z}$) from `MvPowerSeries (Fin 2) R`.
* `Cslib.RingTheory.PowerSeries.bivarDiag`, `Cslib.RingTheory.PowerSeries.bivarBlowup`,
  `Cslib.RingTheory.PowerSeries.bivarToLaurent`, `Cslib.RingTheory.PowerSeries.laurentDiag`:
  the diagonal operator, the blowup substitution $F(t y, y)$, and the iterated Laurent embedding.
* `Cslib.RingTheory.PowerSeries.bivarHasseDerivY`: the $i$-th formal Hasse derivative with respect
  to $y$.

## Main results

* `Cslib.RingTheory.PowerSeries.bivarHasseDerivY_mul`: Leibniz product rule for bivariate Hasse
  derivatives.
* `Cslib.RingTheory.PowerSeries.furstenberg_diagonal`: Furstenberg's diagonal formula for power
  series roots of invertible multiplicity $e \ge 1$ over arbitrary fields.
* `Cslib.RingTheory.PowerSeries.furstenberg_diagonal_charP`: positive-characteristic Furstenberg
  diagonal formula for $\varphi(t)^{p^\ell}$ at roots of multiplicity $p^\ell e$ with
  $\gcd(p, e) = 1$.

## References

* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset Polynomial
open scoped _root_.PowerSeries

/-! ### Bivariate `MvPowerSeries` substitution helpers -/

section SubstHelpers

/-- A pair `![a₀, a₁]` of substitutable multivariate power series satisfies
`MvPowerSeries.HasSubst`. -/
theorem hasSubst_finTwo {τ R : Type*} [CommRing R] {a₀ a₁ : MvPowerSeries τ R}
    (h₀ : _root_.PowerSeries.HasSubst a₀) (h₁ : _root_.PowerSeries.HasSubst a₁) :
    MvPowerSeries.HasSubst ![a₀, a₁] where
  const_coeff := Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  coeff_zero _ := Set.toFinite _

/-- Associativity of multivariate substitution after univariate power-series substitution. -/
theorem subst_powerSeriesSubst {σ τ R : Type*} [CommRing R]
    {b : σ → MvPowerSeries τ R} (hb : MvPowerSeries.HasSubst b)
    {a : MvPowerSeries σ R} (ha : _root_.PowerSeries.HasSubst a) (φ : R⟦X⟧) :
    (φ.subst a).subst b = φ.subst (a.subst b) := by
  rw [_root_.PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply ha.const hb]
  rfl

/-- Substituting power series with zero constant term preserves the constant coefficient. -/
theorem constantCoeff_subst_of_constantCoeff_zero {σ τ R : Type*} [CommRing R]
    {a : σ → MvPowerSeries τ R} (ha : MvPowerSeries.HasSubst a)
    (ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (F : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (F.subst a) = MvPowerSeries.constantCoeff F := by
  rw [MvPowerSeries.constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! h
      exact hd (Finsupp.ext h)
    have hprod : MvPowerSeries.constantCoeff (d.prod fun s e ↦ a s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
        (by rw [map_pow, ha0 i, zero_pow hi])
    simp [hprod]

private theorem coeff_subst_coe_pair {τ R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) (u v : MvPolynomial τ R)
    (hsub : MvPowerSeries.HasSubst ![(u : MvPowerSeries τ R), (v : MvPowerSeries τ R)])
    (e : τ →₀ ℕ) :
    MvPowerSeries.coeff e (F.subst ![(u : MvPowerSeries τ R), (v : MvPowerSeries τ R)]) =
      ∑ᶠ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d F * (u ^ d 0 * v ^ d 1).coeff e := by
  rw [MvPowerSeries.coeff_subst hsub]
  refine finsum_congr fun d ↦ ?_
  have hprod : (d.prod fun s k ↦ (![(u : MvPowerSeries τ R), (v : MvPowerSeries τ R)] s) ^ k) =
      ((u ^ d 0 * v ^ d 1 : MvPolynomial τ R) : MvPowerSeries τ R) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [hprod, MvPolynomial.coeff_coe, smul_eq_mul]

private theorem coeff_subst_X_X_add_X {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) (idx : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff idx
      (F.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R),
        MvPowerSeries.X 1 + MvPowerSeries.X 2]) =
      ((idx 1 + idx 2).choose (idx 1) : R) *
        MvPowerSeries.coeff
          (Finsupp.single (0 : Fin 2) (idx 0) + Finsupp.single 1 (idx 1 + idx 2)) F := by
  let u : MvPolynomial (Fin 3) R := MvPolynomial.X 0
  let v : MvPolynomial (Fin 3) R := MvPolynomial.X 1 + MvPolynomial.X 2
  have hsub :
      MvPowerSeries.HasSubst ![(u : MvPowerSeries (Fin 3) R), (v : MvPowerSeries (Fin 3) R)] := by
    simpa [u, v] using hasSubst_finTwo (_root_.PowerSeries.HasSubst.X (0 : Fin 3))
      ((_root_.PowerSeries.HasSubst.X (1 : Fin 3)).add (_root_.PowerSeries.HasSubst.X 2))
  have hcoe := coeff_subst_coe_pair F u v hsub idx
  simp only [u, v, MvPolynomial.coe_X, MvPolynomial.coe_add] at hcoe
  rw [hcoe]
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (idx 0) + Finsupp.single 1 (idx 1 + idx 2)
  have hmon (d : Fin 2 →₀ ℕ) :
      ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ d 0 *
        (MvPolynomial.X 1 + MvPolynomial.X 2) ^ d 1).coeff idx =
        if d = d₀ then ((idx 1 + idx 2).choose (idx 1) : R) else 0 := by
    rw [add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm (k : ℕ) :
        ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ d 0 *
          (MvPolynomial.X 1 ^ k * MvPolynomial.X 2 ^ (d 1 - k) *
            ((d 1).choose k : MvPolynomial (Fin 3) R))).coeff idx =
        if d 0 = idx 0 ∧ k = idx 1 ∧ d 1 - k = idx 2 then ((d 1).choose k : R) else 0 := by
      have hm : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ d 0 *
          (MvPolynomial.X 1 ^ k * MvPolynomial.X 2 ^ (d 1 - k) *
            ((d 1).choose k : MvPolynomial (Fin 3) R)) =
          MvPolynomial.monomial
            (Finsupp.single 0 (d 0) + Finsupp.single 1 k + Finsupp.single 2 (d 1 - k))
            ((d 1).choose k : R) := by
        rw [MvPolynomial.monomial_eq, map_natCast,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (by simp),
          Finsupp.prod_single_index (by simp),
          Finsupp.prod_single_index (by simp)]
        ring
      rw [hm, MvPolynomial.coeff_monomial]
      have heq : Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single 1 k +
          Finsupp.single 2 (d 1 - k) = idx ↔ d 0 = idx 0 ∧ k = idx 1 ∧ d 1 - k = idx 2 := by
        constructor
        · intro h
          refine ⟨by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h,
            by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h,
            by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h⟩
        · rintro ⟨h0, h1, h2⟩
          ext j
          fin_cases j <;> simp [h0, ← h1, h2]
      rw [if_congr heq rfl rfl]
    simp_rw [hterm]
    split_ifs with hd
    · subst hd
      rw [Finset.sum_eq_single (idx 1)]
      · simp [d₀]
      · intro k _ hk
        simp [hk]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_range.mpr (by simp [d₀]))
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_right_iff]
      rintro ⟨h0, h1, h2⟩
      exfalso
      apply hd
      ext j
      fin_cases j
      · simp [d₀, h0]
      · change d 1 = d₀ 1
        simp [d₀]
        omega
  simp_rw [hmon, mul_ite, mul_zero]
  rw [finsum_eq_single _ d₀]
  · simp only [↓reduceIte, d₀, mul_comm]
  · intro d hd
    simp [hd]

private theorem coeff_subst_X_zero_X_one {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) (c : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff c
      (F.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1]) =
      if c 2 = 0 then
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (c 0) + Finsupp.single 1 (c 1)) F
      else 0 := by
  have hsub : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1] :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0) (_root_.PowerSeries.HasSubst.X 1)
  rw [MvPowerSeries.coeff_subst hsub]
  have hterm (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff c (d.prod fun s k ↦
        (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1] s) ^ k) =
      if c 0 = d 0 ∧ c 1 = d 1 ∧ c 2 = 0 then 1 else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, one_mul, MvPowerSeries.coeff_monomial]
    have heq : c = Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single 1 (d 1) ↔
        c 0 = d 0 ∧ c 1 = d 1 ∧ c 2 = 0 := by
      constructor
      · intro h
        exact ⟨by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h,
          by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h,
          by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h⟩
      · rintro ⟨h0, h1, h2⟩
        ext j
        fin_cases j <;> simp [h0, h1, h2]
    rw [if_congr heq rfl rfl]
  simp_rw [hterm, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hc2
  · let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (c 0) + Finsupp.single 1 (c 1)
    rw [finsum_eq_single _ d₀]
    · simp [d₀, hc2]
    · intro d hd
      rw [ite_eq_right_iff]
      rintro ⟨h0, h1, _⟩
      exfalso
      apply hd
      ext j
      fin_cases j <;> simp [d₀, h0, h1]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    simp [hc2]

private theorem coeff_subst_single_X {R : Type*} [CommRing R]
    (k : Fin 2) (G : MvPowerSeries (Fin 2) R) (m : ℕ) :
    _root_.PowerSeries.coeff m (G.subst fun j : Fin 2 ↦
      if j = k then (_root_.PowerSeries.X : R⟦X⟧) else 0) =
      MvPowerSeries.coeff (Finsupp.single k m) G := by
  have hsub : MvPowerSeries.HasSubst (fun j : Fin 2 ↦
      if j = k then (_root_.PowerSeries.X : R⟦X⟧) else 0) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      split_ifs
      · exact _root_.PowerSeries.constantCoeff_X
      · exact map_zero _
  change MvPowerSeries.coeff (Finsupp.single () m) (G.subst _) = _
  rw [MvPowerSeries.coeff_subst hsub, finsum_eq_single _ (Finsupp.single k m)]
  · rw [Finsupp.prod_single_index (by simp)]
    simp only [↓reduceIte, _root_.PowerSeries.X, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial, smul_eq_mul, mul_one]
  · intro d hd
    by_cases hother : ∀ j : Fin 2, j ≠ k → d j = 0
    · have hd_eq : d = Finsupp.single k (d k) := by
        ext j
        by_cases hjk : j = k
        · subst hjk
          simp
        · simp [hother j hjk, hjk]
      rw [hd_eq, Finsupp.prod_single_index (by simp)]
      simp only [↓reduceIte, _root_.PowerSeries.X, MvPowerSeries.X_pow_eq,
        MvPowerSeries.coeff_monomial]
      have hne : m ≠ d k := fun h ↦ hd (hd_eq.trans (congrArg (Finsupp.single k) h.symm))
      rw [ite_eq_right (fun heq ↦ hne (by simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) heq)),
        smul_zero]
    · push Not at hother
      obtain ⟨j, hjk, hdj⟩ := hother
      have hprod : (d.prod fun s e ↦ (if s = k then (_root_.PowerSeries.X : R⟦X⟧) else 0) ^ e) =
          0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdj)
          (by simp [hjk, zero_pow hdj])
      rw [hprod, map_zero, smul_zero]

private theorem coeff_subst_zero_X {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (m : ℕ) :
    _root_.PowerSeries.coeff m (G.subst ![(0 : R⟦X⟧), _root_.PowerSeries.X]) =
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) m) G := by
  have hvec : ![(0 : R⟦X⟧), _root_.PowerSeries.X] =
      fun j : Fin 2 ↦ if j = 1 then _root_.PowerSeries.X else 0 := by
    ext j
    fin_cases j <;> simp
  rw [hvec]
  exact coeff_subst_single_X 1 G m

/-- Coefficient formula for substituting `![X, 0]` into a bivariate power series. -/
theorem coeff_subst_X_zero {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (a : ℕ) :
    _root_.PowerSeries.coeff a (G.subst ![(_root_.PowerSeries.X : R⟦X⟧), 0]) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) a) G := by
  have hvec : ![(_root_.PowerSeries.X : R⟦X⟧), 0] =
      fun j : Fin 2 ↦ if j = 0 then _root_.PowerSeries.X else 0 := by
    ext j
    fin_cases j <;> simp
  rw [hvec]
  exact coeff_subst_single_X 0 G a

end SubstHelpers

/-! ### Formal locally-finite summation of univariate power series -/

section FormalSum

variable {ι R : Type*} [Semiring R]

/-- A family `f : ι → R⟦X⟧` of univariate formal power series is *coefficientwise locally finite*
if for each degree `k : ℕ`, only finitely many indices `i : ι` have nonzero `X ^ k`-coefficient. -/
def SummableCoeff (f : ι → R⟦X⟧) : Prop :=
  ∀ k : ℕ, {i : ι | PowerSeries.coeff k (f i) ≠ 0}.Finite

/-- The formal coefficientwise sum of a family `f : ι → R⟦X⟧` of formal power series. -/
noncomputable def formalSum (f : ι → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ∑ᶠ i, PowerSeries.coeff k (f i)

/-- `HasFormalSum f g` asserts that `f` is coefficientwise locally finite and its formal sum is
`g`, avoiding any totalized junk value on non-locally-finite families. -/
def HasFormalSum (f : ι → R⟦X⟧) (g : R⟦X⟧) : Prop :=
  SummableCoeff f ∧ formalSum f = g

/-- The `k`-th coefficient of `formalSum f` is the `finsum` of the `k`-th coefficients. -/
@[simp]
theorem coeff_formalSum (f : ι → R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (formalSum f) = ∑ᶠ i, PowerSeries.coeff k (f i) := by
  exact PowerSeries.coeff_mk k _

/-- Extract local finiteness from `HasFormalSum`. -/
theorem HasFormalSum.summableCoeff {f : ι → R⟦X⟧} {g : R⟦X⟧} (h : HasFormalSum f g) :
    SummableCoeff f := by
  exact h.1

/-- Extract the formal sum identity from `HasFormalSum`. -/
theorem HasFormalSum.formalSum_eq {f : ι → R⟦X⟧} {g : R⟦X⟧} (h : HasFormalSum f g) :
    formalSum f = g := by
  exact h.2

/-- Uniqueness of formal sums. -/
theorem HasFormalSum.unique {f : ι → R⟦X⟧} {g₁ g₂ : R⟦X⟧}
    (h₁ : HasFormalSum f g₁) (h₂ : HasFormalSum f g₂) : g₁ = g₂ := by
  exact h₁.2.symm.trans h₂.2

/-- Criterion for `HasFormalSum` via explicit finite support bounds at each degree `k`. -/
theorem hasFormalSum_of_support_subset_finset {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (s : ℕ → Finset ι)
    (hsupp : ∀ k i, i ∉ s k → PowerSeries.coeff k (f i) = 0)
    (hsum : ∀ k, ∑ i ∈ s k, PowerSeries.coeff k (f i) = PowerSeries.coeff k g) :
    HasFormalSum f g := by
  refine ⟨fun k ↦ (s k).finite_toSet.subset fun i hi ↦ ?_, PowerSeries.ext fun k ↦ ?_⟩
  · by_contra hmem
    exact hi (hsupp k i hmem)
  · rw [coeff_formalSum, finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_, hsum k]
    by_contra hmem
    exact hi (hsupp k i hmem)

open scoped _root_.PowerSeries.WithPiTopology in
/-- Any `HasFormalSum` converges in Mathlib's product topology `PowerSeries.WithPiTopology` for any
topological structure on the coefficient semiring `R`. -/
theorem HasFormalSum.hasSum [TopologicalSpace R] {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (h : HasFormalSum f g) : HasSum f g := by
  rw [_root_.PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  let s := (h.1 d).toFinset
  have hzero : ∀ i ∉ s, PowerSeries.coeff d (f i) = 0 := by
    intro i hi
    by_contra hne
    exact hi ((h.1 d).mem_toFinset.mpr hne)
  have hval : ∑ i ∈ s, PowerSeries.coeff d (f i) = PowerSeries.coeff d g := by
    rw [← finsum_eq_sum_of_support_subset _ (fun i hi ↦ (h.1 d).mem_toFinset.mpr hi),
      ← coeff_formalSum, h.2]
  exact hval ▸ hasSum_sum_of_ne_finset_zero hzero

/-- Sharpness of `HasFormalSum`: a constant nonzero sequence is never formally summable. -/
private example [Nontrivial R] (g : R⟦X⟧) :
    ¬ HasFormalSum (fun _ : ℕ ↦ (1 : R⟦X⟧)) g := by
  intro h
  have hfin := h.1 0
  have huniv : {i : ℕ | PowerSeries.coeff 0 ((fun _ : ℕ ↦ (1 : R⟦X⟧)) i) ≠ 0} = Set.univ := by
    ext i
    simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end FormalSum

/-! ### Bivariate multi-indices, coefficient extraction, diagonal, and blowup -/

section BivariateAPI

/-- The bivariate multi-index `(a, b)` in `Fin 2 →₀ ℕ`, with variable `0` for `t` and `1` for
`y`. -/
noncomputable def bivarIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
theorem bivarIdx_zero_zero : bivarIdx 0 0 = 0 := by
  simp [bivarIdx]

@[simp]
theorem bivarIdx_apply_zero (a b : ℕ) : bivarIdx a b 0 = a := by
  simp [bivarIdx]

@[simp]
theorem bivarIdx_apply_one (a b : ℕ) : bivarIdx a b 1 = b := by
  simp [bivarIdx]

/-- Every `d : Fin 2 →₀ ℕ` decomposes as `bivarIdx (d 0) (d 1)`. -/
theorem eq_bivarIdx (d : Fin 2 →₀ ℕ) : d = bivarIdx (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp

/-- Addition of bivariate multi-indices is coordinatewise. -/
theorem bivarIdx_add (a₁ b₁ a₂ b₂ : ℕ) :
    bivarIdx (a₁ + a₂) (b₁ + b₂) = bivarIdx a₁ b₁ + bivarIdx a₂ b₂ := by
  ext i
  fin_cases i <;> simp [bivarIdx]

private theorem coeff_add_single_X_mul {σ R : Type*} [Semiring R] (d : σ →₀ ℕ) (s : σ)
    (φ : MvPowerSeries σ R) :
    MvPowerSeries.coeff (d + Finsupp.single s 1) (MvPowerSeries.X s * φ) =
      MvPowerSeries.coeff d φ := by
  rw [MvPowerSeries.X_def, add_comm, MvPowerSeries.coeff_add_monomial_mul, one_mul]

/-- Injectivity of `bivarIdx` in both coordinates. -/
theorem bivarIdx_inj {a₁ b₁ a₂ b₂ : ℕ} :
    bivarIdx a₁ b₁ = bivarIdx a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h

section Semiring

variable {R : Type*} [Semiring R]

/-- The coefficient `[y ^ b] F(t, y)` of a bivariate formal power series `F`, as a univariate
formal power series in `t`. -/
noncomputable def bivarCoeffY (b : ℕ) (F : MvPowerSeries (Fin 2) R) : R⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (bivarIdx a b) F

/-- The `a`-th `t`-coefficient of `bivarCoeffY b F` is the `(a, b)`-coefficient of `F`. -/
@[simp]
theorem coeff_bivarCoeffY (b : ℕ) (F : MvPowerSeries (Fin 2) R) (a : ℕ) :
    PowerSeries.coeff a (bivarCoeffY b F) = MvPowerSeries.coeff (bivarIdx a b) F := by
  exact PowerSeries.coeff_mk a _

@[simp]
theorem bivarCoeffY_zero_right (b : ℕ) : bivarCoeffY b (0 : MvPowerSeries (Fin 2) R) = 0 := by
  ext a
  simp

theorem bivarCoeffY_add (b : ℕ) (F G : MvPowerSeries (Fin 2) R) :
    bivarCoeffY b (F + G) = bivarCoeffY b F + bivarCoeffY b G := by
  ext a
  simp

theorem bivarCoeffY_smul (b : ℕ) (c : R) (F : MvPowerSeries (Fin 2) R) :
    bivarCoeffY b (c • F) = c • bivarCoeffY b F := by
  ext a
  simp

/-- Integer-indexed `y`-coefficient `[y ^ k] F(t, y)` (`0` for `k < 0`), matching Laurent-series
coefficient extraction on bivariate power series. -/
noncomputable def bivarCoeffYInt (k : ℤ) (F : MvPowerSeries (Fin 2) R) : R⟦X⟧ :=
  if k < 0 then 0 else bivarCoeffY k.toNat F

@[simp]
theorem bivarCoeffYInt_of_lt_zero {k : ℤ} (hk : k < 0) (F : MvPowerSeries (Fin 2) R) :
    bivarCoeffYInt k F = 0 := by
  exact ite_eq_left hk

@[simp]
theorem bivarCoeffYInt_natCast (b : ℕ) (F : MvPowerSeries (Fin 2) R) :
    bivarCoeffYInt (b : ℤ) F = bivarCoeffY b F := by
  simp [bivarCoeffYInt]

/-- The diagonal operator `𝒟(F)(t) = ∑_{n ≥ 0} F_{n, n} t ^ n` on bivariate formal power series. -/
noncomputable def bivarDiag (F : MvPowerSeries (Fin 2) R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ MvPowerSeries.coeff (bivarIdx n n) F

/-- The `n`-th coefficient of `bivarDiag F` is the `(n, n)`-coefficient of `F`. -/
@[simp]
theorem coeff_bivarDiag (F : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (bivarDiag F) = MvPowerSeries.coeff (bivarIdx n n) F := by
  exact PowerSeries.coeff_mk n _

@[simp]
theorem bivarDiag_zero : bivarDiag (0 : MvPowerSeries (Fin 2) R) = 0 := by
  ext n
  simp

theorem bivarDiag_add (F G : MvPowerSeries (Fin 2) R) :
    bivarDiag (F + G) = bivarDiag F + bivarDiag G := by
  ext n
  simp

theorem bivarDiag_smul (c : R) (F : MvPowerSeries (Fin 2) R) :
    bivarDiag (c • F) = c • bivarDiag F := by
  ext n
  simp

end Semiring

/-! ### Iterated Laurent embedding `(R⸨X⸩)⸨X⸩` and Laurent diagonal -/

section Laurent

open scoped LaurentSeries

/-- Canonical ring homomorphism from `MvPowerSeries (Fin 2) R` to `(R⟦X⟧)⟦X⟧`, sending variable `0`
(`t`) to the outer `PowerSeries.X` and variable `1` (`y`) to `PowerSeries.C PowerSeries.X`. -/
noncomputable def bivarToIterated {R : Type*} [CommSemiring R] :
    MvPowerSeries (Fin 2) R →+* (R⟦X⟧)⟦X⟧ :=
  (PowerSeries.map ((PowerSeries.map (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingHom).comp
    (MvPowerSeries.finSuccEquiv R 0).toRingHom)).comp
    (MvPowerSeries.finSuccEquiv R 1).toRingHom

/-- Coefficient formula for `bivarToIterated`. -/
@[simp]
theorem coeff_coeff_bivarToIterated {R : Type*} [CommSemiring R]
    (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    PowerSeries.coeff b (PowerSeries.coeff a (bivarToIterated F)) =
      MvPowerSeries.coeff (bivarIdx a b) F := by
  unfold bivarToIterated
  simp only [RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map]
  change (MvPowerSeries.isEmptyEquiv (Fin 0) R)
      (PowerSeries.coeff b ((MvPowerSeries.finSuccEquiv R 0)
        (PowerSeries.coeff a ((MvPowerSeries.finSuccEquiv R 1) F)))) =
      MvPowerSeries.coeff (bivarIdx a b) F
  rw [MvPowerSeries.isEmptyEquiv_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_coeff_finSuccEquiv, MvPowerSeries.coeff_coeff_finSuccEquiv]
  congr 2
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [bivarIdx], ?_⟩)
  change (Finsupp.cons a (Finsupp.cons b 0)) (Fin.succ 0) = (bivarIdx a b) 1
  rw [Finsupp.cons_succ, Finsupp.cons_zero, bivarIdx_apply_one]

private theorem ofPowerSeries_coeff_neg {S : Type*} [Semiring S] (f : S⟦X⟧) {i : ℤ}
    (hi : i < 0) : (HahnSeries.ofPowerSeries ℤ S f).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨n, -, hn⟩
  simp at hn
  omega

/-- Canonical ring homomorphism embedding `MvPowerSeries (Fin 2) R` into the iterated Laurent series
ring `(R⸨X⸩)⸨X⸩` (`R⸨y⸩⸨t⸩`). Over a field `F`, `(F⸨X⸩)⸨X⸩` is a field. -/
noncomputable def bivarToLaurent {R : Type*} [CommSemiring R] :
    MvPowerSeries (Fin 2) R →+* (R⸨X⸩)⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ (R⸨X⸩)).comp
    ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ R)).comp bivarToIterated)

/-- Nonnegative `(a, b)`-coefficients of `bivarToLaurent F` match `MvPowerSeries.coeff`. -/
@[simp]
theorem coeff_coeff_bivarToLaurent_nat {R : Type*} [CommSemiring R]
    (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    ((bivarToLaurent F).coeff (a : ℤ)).coeff (b : ℤ) =
      MvPowerSeries.coeff (bivarIdx a b) F := by
  simp [bivarToLaurent, HahnSeries.ofPowerSeries_apply_coeff]

/-- Negative outer `t`-coefficients of `bivarToLaurent F` vanish. -/
theorem coeff_bivarToLaurent_of_lt_zero {R : Type*} [CommSemiring R]
    (F : MvPowerSeries (Fin 2) R) {i : ℤ} (hi : i < 0) :
    (bivarToLaurent F).coeff i = 0 := by
  simp only [bivarToLaurent, RingHom.coe_comp, Function.comp_apply]
  exact ofPowerSeries_coeff_neg _ hi

/-- Negative inner `y`-coefficients of `bivarToLaurent F` vanish. -/
theorem coeff_coeff_bivarToLaurent_of_lt_zero {R : Type*} [CommSemiring R]
    (F : MvPowerSeries (Fin 2) R) (i : ℤ) {j : ℤ} (hj : j < 0) :
    ((bivarToLaurent F).coeff i).coeff j = 0 := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [coeff_bivarToLaurent_of_lt_zero F hi, HahnSeries.coeff_zero]
  · lift i to ℕ using hi
    simp only [bivarToLaurent, RingHom.coe_comp, Function.comp_apply,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
    exact ofPowerSeries_coeff_neg _ hj

/-- `bivarToLaurent` is injective. -/
theorem bivarToLaurent_injective {R : Type*} [CommSemiring R] :
    Function.Injective (bivarToLaurent (R := R)) := by
  intro F G hFG
  ext d
  rw [eq_bivarIdx d, ← coeff_coeff_bivarToLaurent_nat, ← coeff_coeff_bivarToLaurent_nat, hFG]

/-- `bivarToLaurent` maps scalar constants `C c` to iterated `HahnSeries.C`. -/
@[simp]
theorem bivarToLaurent_C {R : Type*} [CommSemiring R] (c : R) :
    bivarToLaurent (MvPowerSeries.C c) = HahnSeries.C (HahnSeries.C c) := by
  ext i j
  rcases lt_or_ge i 0 with hi | hi
  · rw [coeff_bivarToLaurent_of_lt_zero _ hi, HahnSeries.C_apply, HahnSeries.coeff_single,
      ite_eq_right hi.ne, HahnSeries.coeff_zero]
  · lift i to ℕ using hi
    rcases lt_or_ge j 0 with hj | hj
    · rw [coeff_coeff_bivarToLaurent_of_lt_zero _ _ hj, HahnSeries.C_apply,
        HahnSeries.coeff_single]
      split_ifs
      · rw [HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_right hj.ne]
      · simp
    · lift j to ℕ using hj
      rw [coeff_coeff_bivarToLaurent_nat, MvPowerSeries.coeff_C, ← bivarIdx_zero_zero]
      simp only [bivarIdx_inj]
      rcases eq_or_ne i 0 with rfl | hi0
      · rcases eq_or_ne j 0 with rfl | hj0
        · simp [HahnSeries.C_apply]
        · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (Int.natCast_ne_zero.mpr hj0),
            hj0]
      · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (Int.natCast_ne_zero.mpr hi0), hi0]

/-- `bivarToLaurent` maps `X 1` (`y`) to `C (single 1 1)`. -/
theorem bivarToLaurent_X_one {R : Type*} [CommSemiring R] :
    bivarToLaurent (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      HahnSeries.C (HahnSeries.single 1 1) := by
  ext i j
  rcases lt_or_ge i 0 with hi | hi
  · rw [coeff_bivarToLaurent_of_lt_zero _ hi, HahnSeries.C_apply, HahnSeries.coeff_single,
      ite_eq_right hi.ne, HahnSeries.coeff_zero]
  · lift i to ℕ using hi
    rcases lt_or_ge j 0 with hj | hj
    · rw [coeff_coeff_bivarToLaurent_of_lt_zero _ _ hj, HahnSeries.C_apply,
        HahnSeries.coeff_single]
      split_ifs
      · rw [HahnSeries.coeff_single_of_ne (by omega)]
      · simp
    · lift j to ℕ using hj
      rw [coeff_coeff_bivarToLaurent_nat, MvPowerSeries.coeff_X,
        show (Finsupp.single 1 1 : Fin 2 →₀ ℕ) = bivarIdx 0 1 by simp [bivarIdx]]
      simp only [bivarIdx_inj]
      rcases eq_or_ne i 0 with rfl | hi0
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [HahnSeries.C_apply]
        · have hj1' : (j : ℤ) ≠ 1 := by exact_mod_cast hj1
          simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hj1', hj1]
      · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (Int.natCast_ne_zero.mpr hi0), hi0]

/-- The diagonal operator `𝒟(H)(t) = ∑_{n ≥ 0} H_{n, n} t ^ n` on iterated Laurent series
`H : (R⸨X⸩)⸨X⸩`. -/
noncomputable def laurentDiag {R : Type*} [Semiring R] (H : (R⸨X⸩)⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (H.coeff (n : ℤ)).coeff (n : ℤ)

/-- The `n`-th coefficient of `laurentDiag H` is the `(n, n)`-coefficient of `H`. -/
@[simp]
theorem coeff_laurentDiag {R : Type*} [Semiring R] (H : (R⸨X⸩)⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (laurentDiag H) = (H.coeff (n : ℤ)).coeff (n : ℤ) := by
  exact PowerSeries.coeff_mk n _

/-- `laurentDiag` agrees with `bivarDiag` on embedded bivariate formal power series. -/
@[simp]
theorem laurentDiag_bivarToLaurent {R : Type*} [CommSemiring R] (F : MvPowerSeries (Fin 2) R) :
    laurentDiag (bivarToLaurent F) = bivarDiag F := by
  ext n
  simp

theorem laurentDiag_add {R : Type*} [Semiring R] (H₁ H₂ : (R⸨X⸩)⸨X⸩) :
    laurentDiag (H₁ + H₂) = laurentDiag H₁ + laurentDiag H₂ := by
  ext n
  simp

end Laurent

/-! ### Blowup substitution `F(t y, y)` and Hasse derivatives in `y` -/

section BlowupAndHasse

/-- `![X 0 * X 1, X 1]` satisfies `MvPowerSeries.HasSubst` over any commutative ring. -/
theorem hasSubst_blowupVec {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 1] := by
  exact hasSubst_finTwo
    ((_root_.PowerSeries.HasSubst.X 0).mul_left) (_root_.PowerSeries.HasSubst.X 1)

/-- The blowup substitution `F(t y, y)` on `MvPowerSeries (Fin 2) R`. -/
noncomputable def bivarBlowup {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  F.subst ![MvPowerSeries.X 0 * MvPowerSeries.X 1, MvPowerSeries.X 1]

/-- `bivarBlowup` as an `R`-algebra endomorphism of `MvPowerSeries (Fin 2) R`. -/
noncomputable def bivarBlowupAlgHom (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R →ₐ[R] MvPowerSeries (Fin 2) R :=
  MvPowerSeries.substAlgHom hasSubst_blowupVec

theorem bivarBlowup_eq_algHom {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) :
    bivarBlowup F = bivarBlowupAlgHom R F := by
  simp [bivarBlowup, bivarBlowupAlgHom]

@[simp]
theorem bivarBlowup_one {R : Type*} [CommRing R] :
    bivarBlowup (1 : MvPowerSeries (Fin 2) R) = 1 := by
  simp [bivarBlowup_eq_algHom]

theorem bivarBlowup_add {R : Type*} [CommRing R] (F G : MvPowerSeries (Fin 2) R) :
    bivarBlowup (F + G) = bivarBlowup F + bivarBlowup G := by
  simp [bivarBlowup_eq_algHom]

theorem bivarBlowup_sub {R : Type*} [CommRing R] (F G : MvPowerSeries (Fin 2) R) :
    bivarBlowup (F - G) = bivarBlowup F - bivarBlowup G := by
  simp [bivarBlowup_eq_algHom]

theorem bivarBlowup_mul {R : Type*} [CommRing R] (F G : MvPowerSeries (Fin 2) R) :
    bivarBlowup (F * G) = bivarBlowup F * bivarBlowup G := by
  simp [bivarBlowup_eq_algHom]

theorem bivarBlowup_pow {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) (n : ℕ) :
    bivarBlowup (F ^ n) = bivarBlowup F ^ n := by
  simp [bivarBlowup_eq_algHom]

@[simp]
theorem bivarBlowup_X_zero {R : Type*} [CommRing R] :
    bivarBlowup (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  simpa [bivarBlowup, bivarBlowupAlgHom] using
    MvPowerSeries.subst_X (a := ![MvPowerSeries.X 0 * MvPowerSeries.X 1, MvPowerSeries.X 1])
      hasSubst_blowupVec (0 : Fin 2)

@[simp]
theorem bivarBlowup_X_one {R : Type*} [CommRing R] :
    bivarBlowup (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = MvPowerSeries.X 1 := by
  simpa [bivarBlowup, bivarBlowupAlgHom] using
    MvPowerSeries.subst_X (a := ![MvPowerSeries.X 0 * MvPowerSeries.X 1, MvPowerSeries.X 1])
      hasSubst_blowupVec (1 : Fin 2)

/-- Exact coefficient formula for `bivarBlowup F`: `[t ^ a y ^ b] F(t y, y)` equals
`[t ^ a y ^ (b - a)] F(t, y)` if `a ≤ b`, and `0` if `b < a`. -/
theorem coeff_bivarBlowup {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b) (bivarBlowup F) =
      if a ≤ b then MvPowerSeries.coeff (bivarIdx a (b - a)) F else 0 := by
  let u : MvPolynomial (Fin 2) R := MvPolynomial.X 0 * MvPolynomial.X 1
  let v : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  have hu : (u : MvPowerSeries (Fin 2) R) = MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    simp [u]
  have hv : (v : MvPowerSeries (Fin 2) R) = MvPowerSeries.X 1 := by
    simp [v]
  have hvec : ![(u : MvPowerSeries (Fin 2) R), (v : MvPowerSeries (Fin 2) R)] =
      ![MvPowerSeries.X 0 * MvPowerSeries.X 1, MvPowerSeries.X 1] := by
    ext i
    fin_cases i <;> simp [hu, hv]
  have hc := coeff_subst_coe_pair F u v (hvec ▸ hasSubst_blowupVec) (bivarIdx a b)
  rw [hvec] at hc
  change MvPowerSeries.coeff (bivarIdx a b) (bivarBlowup F) = _ at hc
  rw [hc]
  have hmon (d : Fin 2 →₀ ℕ) :
      (u ^ d 0 * v ^ d 1).coeff (bivarIdx a b) =
        if d 0 = a ∧ d 0 + d 1 = b then 1 else 0 := by
    have h1 : u ^ d 0 * v ^ d 1 = MvPolynomial.monomial (bivarIdx (d 0) (d 0 + d 1)) 1 := by
      simp only [u, v, mul_pow, mul_assoc, ← pow_add, bivarIdx, MvPolynomial.monomial_eq, map_one,
        one_mul, Finsupp.prod_add_index', pow_zero, implies_true, Finsupp.prod_single_index]
    rw [h1, MvPolynomial.coeff_monomial]
    simp only [bivarIdx_inj]
  simp_rw [hmon, mul_boole]
  split_ifs with hab
  · rw [finsum_eq_single _ (bivarIdx a (b - a))]
    · simp [Nat.add_sub_of_le hab]
    · intro d hd
      rw [ite_eq_right]
      rintro ⟨hd0, hd1⟩
      apply hd
      rw [eq_bivarIdx d, hd0]
      congr 1
      omega
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [ite_eq_right]
    omega

/-- Constant coefficient of `bivarBlowup F` equals that of `F`. -/
@[simp]
theorem bivarBlowup_C {R : Type*} [CommRing R] (c : R) :
    bivarBlowup (MvPowerSeries.C c) = MvPowerSeries.C c := by
  ext d
  rw [eq_bivarIdx d, coeff_bivarBlowup]
  simp_rw [MvPowerSeries.coeff_C, ← bivarIdx_zero_zero, bivarIdx_inj]
  split_ifs <;> first | rfl | omega

/-- Constant coefficient of `bivarBlowup F` equals that of `F`. -/
@[simp]
theorem constantCoeff_bivarBlowup {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.constantCoeff (bivarBlowup F) = MvPowerSeries.constantCoeff F := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← bivarIdx_zero_zero, coeff_bivarBlowup]
  simp

/-- Multiplying any blowup `F(t y, y)` by `y ^ m` with `1 ≤ m` annihilates its diagonal. -/
theorem bivarDiag_X_one_pow_mul_bivarBlowup {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) {m : ℕ} (hm : 1 ≤ m) :
    bivarDiag (MvPowerSeries.X 1 ^ m * bivarBlowup F) = 0 := by
  ext n
  rw [coeff_bivarDiag, map_zero (PowerSeries.coeff n), MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hpq
  have hp : MvPowerSeries.coeff pq.1 (MvPowerSeries.X 1 ^ m : MvPowerSeries (Fin 2) R) =
      if pq.1 = bivarIdx 0 m then 1 else 0 := by
    have hx : (MvPowerSeries.X 1 ^ m : MvPowerSeries (Fin 2) R) =
        MvPowerSeries.monomial (bivarIdx 0 m) 1 := by
      simp [bivarIdx, ← MvPowerSeries.X_pow_eq]
    rw [hx, MvPowerSeries.coeff_monomial]
  rw [hp]
  split_ifs with hp1
  · have hq0 : pq.2 0 = n := by
      simpa [hp1, bivarIdx] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hpq
    have hq1 : m + pq.2 1 = n := by
      simpa [hp1, bivarIdx] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hpq
    rw [eq_bivarIdx pq.2, hq0, coeff_bivarBlowup, ite_eq_right (by omega), mul_zero]
  · exact zero_mul _

/-- The `i`-th formal Hasse derivative with respect to `y` (variable `1`) on bivariate formal power
series `F(t, y)`, defined as the coefficient of `z ^ i` in `F(t, y + z)`. -/
noncomputable def bivarHasseDerivY {R : Type*} [Semiring R] (i : ℕ)
    (F : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ (d 1 + i).choose i * MvPowerSeries.coeff (d + Finsupp.single 1 i) F

/-- Coefficient formula for `bivarHasseDerivY`. -/
@[simp]
theorem coeff_bivarHasseDerivY {R : Type*} [Semiring R] (i : ℕ)
    (F : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivarHasseDerivY i F) =
      (d 1 + i).choose i * MvPowerSeries.coeff (d + Finsupp.single 1 i) F := by
  rfl

/-- `bivarHasseDerivY i F` agrees with the `z ^ i`-coefficient of `F(t, y + z)` via
`MvPowerSeries.subst`. -/
theorem coeff_bivarHasseDerivY_eq_subst {R : Type*} [CommRing R] (i : ℕ)
    (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b) (bivarHasseDerivY i F) =
      MvPowerSeries.coeff
        (Finsupp.single (0 : Fin 3) a + Finsupp.single (1 : Fin 3) b +
          Finsupp.single (2 : Fin 3) i)
        (F.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R),
          MvPowerSeries.X 1 + MvPowerSeries.X 2]) := by
  set idx : Fin 3 →₀ ℕ :=
    Finsupp.single (0 : Fin 3) a + Finsupp.single (1 : Fin 3) b + Finsupp.single (2 : Fin 3) i
  have h := coeff_subst_X_X_add_X F idx
  have h0 : idx 0 = a := by simp [idx]
  have h1 : idx 1 = b := by simp [idx]
  have h2 : idx 2 = i := by simp [idx]
  rw [h, h0, h1, h2, Nat.choose_symm_add, coeff_bivarHasseDerivY, bivarIdx_apply_one]
  have hidx_eq : bivarIdx a b + Finsupp.single 1 i =
      Finsupp.single (0 : Fin 2) a + Finsupp.single 1 (b + i) := by
    ext j
    fin_cases j <;> simp [bivarIdx]
  rw [hidx_eq]

@[simp]
theorem bivarHasseDerivY_zero {R : Type*} [Semiring R] (F : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY 0 F = F := by
  ext d
  simp

/-- The first Hasse derivative in `y` equals `MvPowerSeries.pderiv 1`. -/
theorem bivarHasseDerivY_one {R : Type*} [CommSemiring R] (F : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY 1 F = MvPowerSeries.pderiv 1 F := by
  ext d
  rw [coeff_bivarHasseDerivY, MvPowerSeries.coeff_pderiv, Nat.choose_one_right]
  push_cast
  exact mul_comm _ _

theorem bivarHasseDerivY_add {R : Type*} [Semiring R] (i : ℕ)
    (F G : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY i (F + G) = bivarHasseDerivY i F + bivarHasseDerivY i G := by
  ext d
  simp [mul_add]

theorem bivarHasseDerivY_smul {R : Type*} [CommSemiring R] (i : ℕ) (c : R)
    (F : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY i (c • F) = c • bivarHasseDerivY i F := by
  ext d
  simp [mul_left_comm]

/-- **Product rule for bivariate Hasse derivatives.** -/
theorem bivarHasseDerivY_mul {R : Type*} [CommRing R] (k : ℕ)
    (G H : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY k (G * H) =
      ∑ ij ∈ antidiagonal k, bivarHasseDerivY ij.1 G * bivarHasseDerivY ij.2 H := by
  ext d
  rw [eq_bivarIdx d]
  set a := d 0
  set b := d 1
  have hsub : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1 + MvPowerSeries.X 2] :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0)
      ((_root_.PowerSeries.HasSubst.X 1).add (_root_.PowerSeries.HasSubst.X 2))
  have hmul : (G * H).subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R),
      MvPowerSeries.X 1 + MvPowerSeries.X 2] =
      G.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 + MvPowerSeries.X 2] *
        H.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 + MvPowerSeries.X 2] := by
    simpa only [MvPowerSeries.substAlgHom_apply] using map_mul (MvPowerSeries.substAlgHom hsub) G H
  rw [coeff_bivarHasseDerivY_eq_subst, hmul, MvPowerSeries.coeff_mul, map_sum]
  set target : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 k
  have hsplit : antidiagonal target =
      ((antidiagonal a ×ˢ antidiagonal b) ×ˢ antidiagonal k).map
        ⟨fun p ↦ (Finsupp.single 0 p.1.1.1 + Finsupp.single 1 p.1.2.1 + Finsupp.single 2 p.2.1,
          Finsupp.single 0 p.1.1.2 + Finsupp.single 1 p.1.2.2 + Finsupp.single 2 p.2.2), by
          rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨k₁, k₂⟩⟩ ⟨⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩, ⟨k₁', k₂'⟩⟩ heq
          simp only [Prod.mk.injEq] at heq
          have h01 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq.1
          have h11 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq.1
          have h21 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq.1
          have h02 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq.2
          have h12 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq.2
          have h22 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq.2
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero, zero_add] at h01 h11 h21 h02 h12 h22
          ext <;> assumption⟩ := by
    ext ⟨u, v⟩
    simp only [mem_map, mem_product, HasAntidiagonal.mem_antidiagonal]
    constructor
    · intro huv
      have hrec (w : Fin 3 →₀ ℕ) :
          Finsupp.single (0 : Fin 3) (w 0) + Finsupp.single (1 : Fin 3) (w 1) +
            Finsupp.single (2 : Fin 3) (w 2) = w := by
        ext j
        fin_cases j <;> simp
      refine ⟨(((u 0, v 0), (u 1, v 1)), (u 2, v 2)), ⟨⟨?_, ?_⟩, ?_⟩, Prod.ext (hrec u) (hrec v)⟩
      · simpa [target] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) huv
      · simpa [target] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) huv
      · simpa [target] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) huv
    · rintro ⟨⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨k₁, k₂⟩⟩, ⟨⟨ha, hb⟩, hk⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      ext j
      fin_cases j <;> simp [target, ha, hb, hk]
  rw [hsplit, sum_map, sum_product, sum_comm]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [MvPowerSeries.coeff_mul]
  have hsplit2 : antidiagonal (bivarIdx a b) =
      (antidiagonal a ×ˢ antidiagonal b).map
        ⟨fun p ↦ (bivarIdx p.1.1 p.2.1, bivarIdx p.1.2 p.2.2), by
          rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ heq
          simp only [Prod.mk.injEq, bivarIdx_inj] at heq
          ext <;> tauto⟩ := by
    ext ⟨u, v⟩
    simp only [mem_map, mem_product, HasAntidiagonal.mem_antidiagonal]
    constructor
    · intro huv
      refine ⟨((u 0, v 0), (u 1, v 1)), ⟨?_, ?_⟩,
        Prod.ext (eq_bivarIdx u).symm (eq_bivarIdx v).symm⟩
      · simpa [bivarIdx] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      · simpa [bivarIdx] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
    · rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨ha, hb⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rw [← bivarIdx_add, ha, hb]
  rw [hsplit2, sum_map]
  refine sum_congr rfl fun p _ ↦ ?_
  change MvPowerSeries.coeff
      (Finsupp.single (0 : Fin 3) p.1.1 + Finsupp.single 1 p.2.1 + Finsupp.single 2 ij.1) _ *
    MvPowerSeries.coeff
      (Finsupp.single (0 : Fin 3) p.1.2 + Finsupp.single 1 p.2.2 + Finsupp.single 2 ij.2) _ =
    MvPowerSeries.coeff (bivarIdx p.1.1 p.2.1) (bivarHasseDerivY ij.1 G) *
      MvPowerSeries.coeff (bivarIdx p.1.2 p.2.2) (bivarHasseDerivY ij.2 H)
  rw [coeff_bivarHasseDerivY_eq_subst, coeff_bivarHasseDerivY_eq_subst]

end BlowupAndHasse

end BivariateAPI

/-! ### Furstenberg's diagonal theorems (arbitrary characteristic and positive characteristic) -/

section Furstenberg

/-- Every univariate formal power series `φ` with `φ(0) = 0` factors uniquely as `X * ψ`. -/
theorem exists_eq_X_mul_of_constantCoeff_zero {R : Type*} [Semiring R] {φ : R⟦X⟧}
    (hφ0 : PowerSeries.constantCoeff φ = 0) :
    ∃ ψ : R⟦X⟧, φ = PowerSeries.X * ψ := by
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) φ, PowerSeries.ext fun n ↦ ?_⟩
  cases n with
  | zero => simpa using hφ0
  | succ n => simp

/-- Embedding `φ : R⟦X⟧` in variable `0` (`t`) has `(a, b)`-coefficient `coeff a φ` when `b = 0`
and `0` otherwise. -/
theorem coeff_toMvPowerSeries_zero {R : Type*} [CommRing R] (φ : R⟦X⟧) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b) (φ.toMvPowerSeries (0 : Fin 2)) =
      if b = 0 then PowerSeries.coeff a φ else 0 := by
  rw [PowerSeries.toMvPowerSeries_eq_subst,
    PowerSeries.coeff_subst (_root_.PowerSeries.HasSubst.X (0 : Fin 2) (S := R)) φ (bivarIdx a b)]
  have hpow (d : ℕ) :
      MvPowerSeries.coeff (bivarIdx a b) ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ d) =
        if d = a ∧ b = 0 then 1 else 0 := by
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    have heq : bivarIdx a b = Finsupp.single 0 d ↔ d = a ∧ b = 0 := by
      rw [show Finsupp.single (0 : Fin 2) d = bivarIdx d 0 by simp [bivarIdx], bivarIdx_inj]
      tauto
    split_ifs with h1 h2 <;> tauto
  simp_rw [smul_eq_mul, hpow, mul_boole]
  split_ifs with hb
  · rw [finsum_eq_single _ a]
    · simp [hb]
    · intro d hd
      simp [hd]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    simp [hb]

/-- Blowing up `φ(t)` (`φ.toMvPowerSeries (0 : Fin 2)`) with `φ(0) = 0` yields
`X 1 * (X 0 * ψ(X 0 * X 1))`. -/
theorem bivarBlowup_toMvPowerSeries_zero_eq {R : Type*} [CommRing R] {φ ψ : R⟦X⟧}
    (hφ : φ = PowerSeries.X * ψ) :
    bivarBlowup (φ.toMvPowerSeries (0 : Fin 2)) =
      MvPowerSeries.X 1 *
        (MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)) := by
  have hsub : PowerSeries.HasSubst
      (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
    (_root_.PowerSeries.HasSubst.X 0).mul_left
  have hcomp : bivarBlowup (φ.toMvPowerSeries (0 : Fin 2)) =
      φ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
    rw [bivarBlowup, PowerSeries.toMvPowerSeries_eq_subst,
      subst_powerSeriesSubst hasSubst_blowupVec
        (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ]
    simp [MvPowerSeries.subst_X hasSubst_blowupVec (0 : Fin 2)]
  rw [hcomp, hφ, PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub]
  ring

private lemma coeff_X_zero_mul_subst_mul {R : Type*} [CommRing R] (ψ : R⟦X⟧) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b)
      (MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)) =
      if a = b + 1 then PowerSeries.coeff b ψ else 0 := by
  have hcomp : MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1) =
      MvPowerSeries.X 0 * bivarBlowup (ψ.toMvPowerSeries (0 : Fin 2)) := by
    congr 1
    symm
    rw [bivarBlowup, PowerSeries.toMvPowerSeries_eq_subst,
      subst_powerSeriesSubst hasSubst_blowupVec
        (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) ψ,
      MvPowerSeries.subst_X hasSubst_blowupVec (0 : Fin 2)]
    rfl
  rw [hcomp]
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [ite_eq_right (Nat.succ_ne_zero b).symm, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have hu0 : uv.1 0 = 0 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      simp at this
      omega
    rw [MvPowerSeries.coeff_X, ite_eq_right (fun h ↦ by simp [h] at hu0), zero_mul]
  · have hidx : bivarIdx a b = bivarIdx (a - 1) b + Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp; omega
    rw [hidx, coeff_add_single_X_mul, coeff_bivarBlowup, coeff_toMvPowerSeries_zero]
    by_cases hab : a - 1 ≤ b
    · rw [ite_eq_left hab]
      by_cases heq : b - (a - 1) = 0
      · have hab' : a = b + 1 := by omega
        have hba : a - 1 = b := by omega
        rw [ite_eq_left heq, ite_eq_left hab', hba]
      · simp [heq, show a ≠ b + 1 by omega]
    · simp [hab, show a ≠ b + 1 by omega]

/-- Core diagonal evaluation: for `φ = X * ψ`, the bivariate series
`X 1 * (1 - X 0 * ψ(X 0 * X 1))⁻¹` has diagonal equal to `φ`. -/
theorem bivarDiag_X_one_mul_inv_one_sub {R : Type*} [CommRing R] (ψ : R⟦X⟧) :
    let W : MvPowerSeries (Fin 2) R :=
      MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
    let U : MvPowerSeries (Fin 2) R := 1 - W
    ∀ V : MvPowerSeries (Fin 2) R, U * V = 1 →
      bivarDiag (MvPowerSeries.X 1 * V) = PowerSeries.X * ψ := by
  intro W U V hUV
  have hW_coeff (a b : ℕ) :
      MvPowerSeries.coeff (bivarIdx a b) W = if a = b + 1 then PowerSeries.coeff b ψ else 0 :=
    coeff_X_zero_mul_subst_mul ψ a b
  have hW_vanish (a b : ℕ) (h : a ≤ b) : MvPowerSeries.coeff (bivarIdx a b) W = 0 := by
    rw [hW_coeff, ite_eq_right (by omega)]
  have hWV_zero (a b : ℕ)
      (hstep : ∀ a' b', a' < a → a' + b + 1 = a + b' →
        MvPowerSeries.coeff (bivarIdx a' b') V = 0) :
      MvPowerSeries.coeff (bivarIdx a b) (W * V) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hpq
    have ha_sum : pq.1 0 + pq.2 0 = a := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hpq
    have hb_sum : pq.1 1 + pq.2 1 = b := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hpq
    rw [eq_bivarIdx pq.1, eq_bivarIdx pq.2]
    by_cases hw : pq.1 0 = pq.1 1 + 1
    · rw [hstep (pq.2 0) (pq.2 1) (by omega) (by omega), mul_zero]
    · rw [hW_coeff, ite_eq_right hw, zero_mul]
  have hV_lt (a b : ℕ) (hab : a < b) : MvPowerSeries.coeff (bivarIdx a b) V = 0 := by
    induction a using Nat.strong_induction_on generalizing b with
    | ind a ih =>
      have hprod := congrArg (MvPowerSeries.coeff (bivarIdx a b)) hUV
      have hab0 : bivarIdx a b ≠ 0 := by
        intro h0
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h0
        simp at this
        omega
      rw [MvPowerSeries.coeff_one, ite_eq_right hab0, sub_mul, one_mul, map_sub] at hprod
      rw [hWV_zero a b (fun a' b' ha' hrel ↦ ih a' ha' b' (by omega)), sub_zero] at hprod
      exact hprod
  have hV_diag (b : ℕ) : MvPowerSeries.coeff (bivarIdx b b) V = if b = 0 then 1 else 0 := by
    rcases eq_or_ne b 0 with rfl | hb0
    · have hprod := congrArg MvPowerSeries.constantCoeff hUV
      have hU1 : MvPowerSeries.constantCoeff U = 1 := by
        simp only [U, map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← bivarIdx_zero_zero, hW_vanish 0 0 le_rfl, sub_zero]
      rw [map_mul, hU1, one_mul, map_one] at hprod
      rw [bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ite_eq_left rfl]
      exact hprod
    · have hprod := congrArg (MvPowerSeries.coeff (bivarIdx b b)) hUV
      have hne0 : bivarIdx b b ≠ 0 := by
        intro h0
        exact hb0 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0)
      rw [MvPowerSeries.coeff_one, ite_eq_right hne0, sub_mul, one_mul, map_sub,
        hWV_zero b b (fun a' b' _ hrel ↦ hV_lt a' b' (by omega)), sub_zero] at hprod
      rw [ite_eq_right hb0]
      exact hprod
  have hV_subdiag (b : ℕ) : MvPowerSeries.coeff (bivarIdx (b + 1) b) V = PowerSeries.coeff b ψ := by
    have hprod := congrArg (MvPowerSeries.coeff (bivarIdx (b + 1) b)) hUV
    have hne0 : bivarIdx (b + 1) b ≠ 0 := by
      intro h0
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
      simp at this
    rw [MvPowerSeries.coeff_one, ite_eq_right hne0, sub_mul, one_mul, map_sub] at hprod
    have hWV : MvPowerSeries.coeff (bivarIdx (b + 1) b) (W * V) = PowerSeries.coeff b ψ := by
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (bivarIdx (b + 1) b, bivarIdx 0 0)]
      · rw [hW_coeff, ite_eq_left rfl, hV_diag 0, ite_eq_left rfl, mul_one]
      · intro pq hpq hne
        rw [HasAntidiagonal.mem_antidiagonal] at hpq
        have ha_sum : pq.1 0 + pq.2 0 = b + 1 := by
          simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hpq
        have hb_sum : pq.1 1 + pq.2 1 = b := by
          simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hpq
        rw [eq_bivarIdx pq.1, eq_bivarIdx pq.2]
        by_cases hw : pq.1 0 = pq.1 1 + 1
        · have heq2 : pq.2 0 = pq.2 1 := by omega
          rw [heq2, hV_diag (pq.2 1)]
          rcases eq_or_ne (pq.2 1) 0 with h20 | h20
          · exfalso
            apply hne
            ext1
            · rw [eq_bivarIdx pq.1]
              congr 1 <;> omega
            · rw [eq_bivarIdx pq.2, heq2, h20]
          · rw [ite_eq_right h20, mul_zero]
        · rw [hW_coeff, ite_eq_right hw, zero_mul]
      · intro hmem
        exfalso
        apply hmem
        rw [HasAntidiagonal.mem_antidiagonal, ← bivarIdx_add]
        simp
    linear_combination hprod + hWV
  ext n
  rw [coeff_bivarDiag]
  cases n with
  | zero =>
    have h0 : MvPowerSeries.coeff (bivarIdx 0 0) (MvPowerSeries.X 1 * V) = 0 := by
      rw [bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        MvPowerSeries.constantCoeff_X, zero_mul]
    rw [h0]
    simp
  | succ b =>
    have hsucc : bivarIdx (b + 1) (b + 1) = bivarIdx (b + 1) b + Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hsucc, coeff_add_single_X_mul, hV_subdiag b, PowerSeries.coeff_succ_X_mul]

private theorem charP_of_ringHom_injective {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (hf : Function.Injective f) (p : ℕ) [CharP A p] : CharP B p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff A p x, ← map_natCast f, ← map_zero f, hf.eq_iff]

private theorem sum_pow_char_pow_aux {A ι : Type*} [CommSemiring A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (ℓ : ℕ) (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ (p ^ ℓ) = ∑ i ∈ s, (f i) ^ (p ^ ℓ) := by
  simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius A p ℓ) f s

private theorem sum_ite_pow_eq {α A : Type*} [Semiring A] [DecidableEq α]
    (s : Finset α) (c : α → A) (hc : ∀ x, c x ≠ 0 → x ∈ s) (x₀ : α) {m : ℕ} (hm : m ≠ 0) :
    (∑ x ∈ s, if x = x₀ then c x ^ m else 0) = c x₀ ^ m := by
  rw [Finset.sum_ite_eq' s x₀]
  by_cases h0 : c x₀ = 0
  · simp [h0, zero_pow hm]
  · exact ite_eq_left (hc x₀ h0)

/-- Frobenius compatibility of `bivarDiag` in characteristic `p`. -/
theorem bivarDiag_pow_char_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : MvPowerSeries (Fin 2) R) (ℓ : ℕ) :
    bivarDiag (F ^ (p ^ ℓ)) = (bivarDiag F) ^ (p ^ ℓ) := by
  have : CharP (MvPolynomial (Fin 2) R) p :=
    charP_of_ringHom_injective MvPolynomial.C (MvPolynomial.C_injective (Fin 2) R) p
  have : CharP R[X] p :=
    charP_of_ringHom_injective Polynomial.C Polynomial.C_injective p
  have : CharP R⟦X⟧ p :=
    charP_of_ringHom_injective PowerSeries.C PowerSeries.C_injective p
  ext n
  let N := 2 * n + 1
  have htr : MvPowerSeries.coeff (bivarIdx n n) (F ^ (p ^ ℓ)) =
      ((F.truncTotal N) ^ (p ^ ℓ)).coeff (bivarIdx n n) := by
    have hmem : (F ^ (p ^ ℓ)).truncTotal N - (F.truncTotal N) ^ (p ^ ℓ) ∈
        MvPolynomial.idealOfVars (Fin 2) R ^ N := by
      have hq := map_pow (MvPowerSeries.truncTotalAlgHom (Fin 2) R N) F (p ^ ℓ)
      rw [MvPowerSeries.truncTotalAlgHom_apply, MvPowerSeries.truncTotalAlgHom_apply,
        ← map_pow] at hq
      exact Ideal.Quotient.eq.mp hq
    have hdeg : (bivarIdx n n).degree < N := by
      have hd : (bivarIdx n n).degree = 2 * n := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, bivarIdx_apply_zero, bivarIdx_apply_one,
          two_mul]
      omega
    have hzero := (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hmem (bivarIdx n n) hdeg
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero,
      MvPowerSeries.coeff_truncTotal _ hdeg] at hzero
    exact hzero
  rw [coeff_bivarDiag, htr]
  generalize hq_def : F.truncTotal N = q
  rw [q.as_sum, sum_pow_char_pow_aux p ℓ]
  simp_rw [MvPolynomial.monomial_pow, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hgtr : PowerSeries.coeff n ((bivarDiag F) ^ (p ^ ℓ)) =
      ((PowerSeries.trunc (n + 1) (bivarDiag F)) ^ (p ^ ℓ)).coeff n := by
    let g₀ := PowerSeries.trunc (n + 1) (bivarDiag F)
    have h1 : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ (bivarDiag F - (g₀ : R⟦X⟧)) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simp [g₀, PowerSeries.coeff_trunc, hm]
    obtain ⟨rem, hrem⟩ := h1
    have hsplit : ((bivarDiag F) ^ (p ^ ℓ) : R⟦X⟧) =
        ((g₀ : R⟦X⟧) + ((bivarDiag F) - (g₀ : R⟦X⟧))) ^ (p ^ ℓ) := by ring
    rw [hsplit, hrem, add_pow_char_pow, mul_pow, ← pow_mul, map_add, ← Polynomial.coe_pow,
      Polynomial.coeff_coe]
    have hvan : PowerSeries.coeff n (PowerSeries.X ^ ((n + 1) * p ^ ℓ) * rem ^ p ^ ℓ) = 0 := by
      have hp1 : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p (Fact.out : p.Prime).pos
      exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
        (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_right _ hp1)) _)) n (Nat.lt_succ_self n)
    rw [hvan, add_zero]
  rw [hgtr]
  generalize hg_def : PowerSeries.trunc (n + 1) (bivarDiag F) = g
  rw [g.as_sum_support, sum_pow_char_pow_aux p ℓ]
  simp_rw [Polynomial.monomial_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  by_cases hdvd : p ^ ℓ ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hp0 : 0 < p ^ ℓ := pow_pos (Fact.out : p.Prime).pos ℓ
    have hkN : (bivarIdx k k).degree < N := by
      have hd : (bivarIdx k k).degree = 2 * k := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, bivarIdx_apply_zero, bivarIdx_apply_one,
          two_mul]
      have := Nat.le_mul_of_pos_left k hp0
      omega
    have hkn1 : k < p ^ ℓ * k + 1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left k hp0)
    have hsmul_eq (x : Fin 2 →₀ ℕ) : p ^ ℓ • x = bivarIdx (p ^ ℓ * k) (p ^ ℓ * k) ↔
        x = bivarIdx k k := by
      rw [eq_bivarIdx x]
      have hps : p ^ ℓ • bivarIdx (x 0) (x 1) = bivarIdx (p ^ ℓ * x 0) (p ^ ℓ * x 1) := by
        refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
      simp only [hps, bivarIdx_inj, mul_right_inj' hp0.ne']
    have hmul_eq (x : ℕ) : x * p ^ ℓ = p ^ ℓ * k ↔ x = k := by
      rw [mul_comm x, mul_right_inj' hp0.ne']
    simp_rw [hsmul_eq, hmul_eq]
    have hq_mem : ∀ x, q.coeff x ≠ 0 → x ∈ q.support := fun _ ↦ MvPolynomial.mem_support_iff.mpr
    have hg_mem : ∀ x, g.coeff x ≠ 0 → x ∈ g.support := fun _ ↦ Polynomial.mem_support_iff.mpr
    rw [sum_ite_pow_eq q.support q.coeff hq_mem (bivarIdx k k) hp0.ne',
      sum_ite_pow_eq g.support g.coeff hg_mem k hp0.ne']
    have hgk : g.coeff k = MvPowerSeries.coeff (bivarIdx k k) F := by
      rw [← hg_def, PowerSeries.coeff_trunc, ite_eq_left hkn1, coeff_bivarDiag]
    have hqk : q.coeff (bivarIdx k k) = MvPowerSeries.coeff (bivarIdx k k) F := by
      rw [← hq_def]
      exact MvPowerSeries.coeff_truncTotal F hkN
    rw [hqk, hgk]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x _
      rw [ite_eq_right]
      intro h
      exact hdvd ⟨x, by linarith⟩
    · intro x _
      rw [ite_eq_right]
      intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simp only [Finsupp.smul_apply, smul_eq_mul, bivarIdx_apply_zero] at h0
      exact hdvd ⟨x 0, h0.symm⟩

open scoped LaurentSeries in
/-- Non-vanishing of `(e : F) * P(t y, y)` in `(F⸨X⸩)⸨X⸩` when `P = (y - φ(t)) ^ m * Q`, `φ(0) = 0`,
`Q(0, 0) ≠ 0`, and `(e : F) ≠ 0`. -/
theorem bivarToLaurent_C_mul_bivarBlowup_ne_zero {F : Type*} [Field F]
    {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {m : ℕ} {c : F}
    (hc : c ≠ 0) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ m * Q) :
    bivarToLaurent (MvPowerSeries.C c * bivarBlowup P) ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun H : (F⸨X⸩)⸨X⸩ ↦ (H.coeff (0 : ℕ)).coeff (m : ℕ)) hzero
  simp only [HahnSeries.coeff_zero] at hcoeff
  rw [coeff_coeff_bivarToLaurent_nat, MvPowerSeries.coeff_C_mul, coeff_bivarBlowup,
    ite_eq_left (Nat.zero_le m), Nat.sub_zero, hfac] at hcoeff
  obtain ⟨ψ, hψ⟩ := exists_eq_X_mul_of_constantCoeff_zero hφ0
  -- Evaluate at `t = 0`: `(X 1 - φ(t)) ^ m * Q` at `(0, m)` has coefficient `Q(0, 0) ≠ 0`.
  have hsub0 : MvPowerSeries.coeff (bivarIdx 0 m)
      ((MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ m * Q) =
      MvPowerSeries.constantCoeff Q := by
    let hsub_z : MvPowerSeries.HasSubst ![(0 : F⟦X⟧), PowerSeries.X] :=
      hasSubst_finTwo _root_.PowerSeries.HasSubst.zero'
        _root_.PowerSeries.HasSubst.X'
    let ev0 := MvPowerSeries.substAlgHom (R := F) (S := F) hsub_z
    have hev : ∀ G : MvPowerSeries (Fin 2) F,
        PowerSeries.coeff m (ev0 G) = MvPowerSeries.coeff (bivarIdx 0 m) G := by
      intro G
      simpa [ev0, bivarIdx] using coeff_subst_zero_X G m
    rw [← hev, map_mul, map_pow, map_sub]
    have hx1 : ev0 (MvPowerSeries.X 1) = PowerSeries.X := by
      simpa [ev0] using MvPowerSeries.subst_X hsub_z (1 : Fin 2)
    have hφev : ev0 (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
      have h1 : ev0 (φ.toMvPowerSeries (0 : Fin 2)) = φ.subst (0 : F⟦X⟧) := by
        rw [show ev0 (φ.toMvPowerSeries (0 : Fin 2)) =
          (φ.toMvPowerSeries (0 : Fin 2)).subst ![(0 : F⟦X⟧), PowerSeries.X] from
            MvPowerSeries.substAlgHom_apply hsub_z _,
          PowerSeries.toMvPowerSeries_eq_subst,
          subst_powerSeriesSubst hsub_z (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ]
        simp [MvPowerSeries.subst_X hsub_z (0 : Fin 2)]
      rw [h1, hψ, PowerSeries.subst_mul _root_.PowerSeries.HasSubst.zero',
        PowerSeries.subst_X _root_.PowerSeries.HasSubst.zero', zero_mul]
    have hxm : PowerSeries.coeff m (PowerSeries.X ^ m * ev0 Q) = PowerSeries.coeff 0 (ev0 Q) := by
      simpa using PowerSeries.coeff_X_pow_mul (ev0 Q) m 0
    rw [hx1, hφev, sub_zero, hxm]
    simpa [ev0, bivarIdx, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
      coeff_subst_zero_X Q 0
  rw [hsub0] at hcoeff
  exact mul_ne_zero hc hQ0 hcoeff

/-- Blowup factorization of `y - φ(t)` when `φ = X * ψ`: setting `U = 1 - t * ψ(t y)` gives
`bivarBlowup (y - φ(t)) = y * U` with `U(0, 0) = 1` and `U * U⁻¹ = 1`. -/
theorem bivarBlowup_linear_factor_unit {R : Type*} [CommRing R] {φ ψ : R⟦X⟧}
    (hψ : φ = PowerSeries.X * ψ) :
    let U : MvPowerSeries (Fin 2) R :=
      1 - MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
    let V : MvPowerSeries (Fin 2) R := MvPowerSeries.invOfUnit U 1
    bivarBlowup (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) = MvPowerSeries.X 1 * U ∧
      MvPowerSeries.constantCoeff U = 1 ∧ U * V = 1 := by
  intro U V
  have hblow : bivarBlowup (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) =
      MvPowerSeries.X 1 * U := by
    rw [bivarBlowup_sub, bivarBlowup_X_one, bivarBlowup_toMvPowerSeries_zero_eq hψ]
    dsimp only [U]
    ring
  have hU1 : MvPowerSeries.constantCoeff U = 1 := by simp [U]
  exact ⟨hblow, hU1, MvPowerSeries.mul_invOfUnit U 1 (by simp [hU1])⟩

/-- Unified blowup quotient factorization underlying Furstenberg's diagonal formula in both
arbitrary and positive characteristic: given `P = (y - φ(t)) ^ (q * e) * Q` with `φ(0) = 0`,
`Q(0, 0) = α ≠ 0`, `c ≠ 0`, `1 ≤ q`, `1 ≤ e`, and a derivative `DP` satisfying
`DP = C c * (y - φ(t)) ^ (q * (e - 1)) * Q + (y - φ(t)) ^ (q * e) * DQ`, produces the blowup unit
factor `U_P` (with inverse `V_P`) and quotient power series `S` such that
`bivarBlowup P = y ^ (q * e) * U_P`, `y ^ (2 * q) * bivarBlowup DP = S * (C c * bivarBlowup P)`,
and `bivarDiag S = bivarDiag ((y * V) ^ q)`. -/
theorem exists_bivarBlowup_quotient_of_leibniz {F : Type*} [Field F]
    {P Q DP DQ : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {q e : ℕ} {c α : F}
    (hq : 1 ≤ q) (he1 : 1 ≤ e) (hc : c ≠ 0) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (q * e) * Q)
    (hDP : DP =
      MvPowerSeries.C c * (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (q * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (q * e) * DQ) :
    ∃ (V U_P V_P S : MvPowerSeries (Fin 2) F),
      bivarBlowup P = MvPowerSeries.X 1 ^ (q * e) * U_P ∧
      MvPowerSeries.constantCoeff U_P = α ∧
      U_P * V_P = 1 ∧
      MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup DP = S * (MvPowerSeries.C c * bivarBlowup P) ∧
      bivarDiag (MvPowerSeries.X 1 * V) = φ ∧
      bivarDiag S = bivarDiag ((MvPowerSeries.X 1 * V) ^ q) := by
  obtain ⟨ψ, hψ⟩ := exists_eq_X_mul_of_constantCoeff_zero hφ0
  set U : MvPowerSeries (Fin 2) F :=
    1 - MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
  let V : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U 1
  obtain ⟨hblowA, _, hUV⟩ := bivarBlowup_linear_factor_unit hψ
  have hVU : V * U = 1 := mul_comm V U ▸ hUV
  set U_P : MvPowerSeries (Fin 2) F := U ^ (q * e) * bivarBlowup Q
  have hUP : bivarBlowup P = MvPowerSeries.X 1 ^ (q * e) * U_P := by
    rw [hfac, bivarBlowup_mul, bivarBlowup_pow, hblowA, mul_pow, mul_assoc]
  have hUP0 : MvPowerSeries.constantCoeff U_P = α := by
    simp [U_P, U, constantCoeff_bivarBlowup, hQ0]
  let V_P : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U_P (Units.mk0 α hα)
  have hUV_P : U_P * V_P = 1 := MvPowerSeries.mul_invOfUnit U_P (Units.mk0 α hα) (by simp [hUP0])
  let Qinv : MvPowerSeries (Fin 2) F := Q.invOfUnit (Units.mk0 α hα)
  set S : MvPowerSeries (Fin 2) F :=
    (MvPowerSeries.X 1 * V) ^ q +
      MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup (DQ * Qinv))
  refine ⟨V, U_P, V_P, S, hUP, hUP0, hUV_P, ?_,
    (bivarDiag_X_one_mul_inv_one_sub ψ V hUV).trans hψ.symm, ?_⟩
  · have he_add : q * (e - 1) + q = q * e := by
      cases e with
      | zero => omega
      | succ e' => simp [Nat.mul_succ]
    have hQQinv : bivarBlowup Q * bivarBlowup Qinv = 1 := by
      rw [← bivarBlowup_mul, MvPowerSeries.mul_invOfUnit Q (Units.mk0 α hα) (by simp [hQ0]),
        bivarBlowup_one]
    have hU_pow : V ^ q * U ^ (q * e) = U ^ (q * (e - 1)) := by
      rw [← he_add, add_comm, pow_add, ← mul_assoc, ← mul_pow, hVU, one_pow, one_mul]
    have hX_pow : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) F) ^ q *
        MvPowerSeries.X 1 ^ (q * e) = MvPowerSeries.X 1 ^ (2 * q) *
          MvPowerSeries.X 1 ^ (q * (e - 1)) := by
      rw [← pow_add, ← pow_add, ← he_add]
      congr 1
      omega
    have hc_inv : (MvPowerSeries.C c⁻¹ : MvPowerSeries (Fin 2) F) * MvPowerSeries.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [hDP, bivarBlowup_add, bivarBlowup_mul, bivarBlowup_mul, bivarBlowup_C, bivarBlowup_pow,
      bivarBlowup_mul, bivarBlowup_pow, hblowA, mul_pow, mul_pow, hUP]
    simp only [S, U_P, mul_pow, bivarBlowup_mul]
    calc MvPowerSeries.X 1 ^ (2 * q) *
          (MvPowerSeries.C c * (MvPowerSeries.X 1 ^ (q * (e - 1)) * U ^ (q * (e - 1))) *
              bivarBlowup Q +
            MvPowerSeries.X 1 ^ (q * e) * U ^ (q * e) * bivarBlowup DQ)
        = MvPowerSeries.C c * (MvPowerSeries.X 1 ^ (2 * q) * MvPowerSeries.X 1 ^ (q * (e - 1))) *
            U ^ (q * (e - 1)) * bivarBlowup Q +
          (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c) * MvPowerSeries.X 1 ^ (2 * q) *
            MvPowerSeries.X 1 ^ (q * e) * U ^ (q * e) * bivarBlowup DQ *
            (bivarBlowup Qinv * bivarBlowup Q) := by
          rw [hc_inv, mul_comm (bivarBlowup Qinv), hQQinv]
          ring
      _ = (MvPowerSeries.X 1 ^ q * V ^ q + MvPowerSeries.C c⁻¹ *
            (MvPowerSeries.X 1 ^ (2 * q) * (bivarBlowup DQ * bivarBlowup Qinv))) *
          (MvPowerSeries.C c * (MvPowerSeries.X 1 ^ (q * e) * (U ^ (q * e) * bivarBlowup Q))) := by
          rw [← hX_pow, ← hU_pow]
          ring
  · rw [bivarDiag_add, ← MvPowerSeries.smul_eq_C_mul, bivarDiag_smul,
      bivarDiag_X_one_pow_mul_bivarBlowup _ (by omega : 1 ≤ 2 * q), smul_zero, add_zero]

/-- The `y`-partial derivative of `y - φ(t)` is `1`. -/
theorem pderiv_one_X_one_sub_toMvPowerSeries {R : Type*} [CommRing R] (φ : R⟦X⟧) :
    MvPowerSeries.pderiv 1 (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) = 1 := by
  have hφpderiv : MvPowerSeries.pderiv 1 (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    ext d
    rw [MvPowerSeries.coeff_pderiv, eq_bivarIdx (d + Finsupp.single 1 1),
      coeff_toMvPowerSeries_zero]
    simp
  simp [map_sub, hφpderiv]

open scoped LaurentSeries in
/-- **Furstenberg's diagonal theorem** (arbitrary field `F`, invertible multiplicity `e`).
If `P(t, y) = (y - φ(t)) ^ e * Q(t, y)` in `F⟦t, y⟧` with `φ(0) = 0`, `Q(0, 0) ≠ 0`, and
`(e : F) ≠ 0`, then `φ = 𝒟(y ^ 2 * (∂_y P)(t y, y) / (e * P(t y, y)))`. -/
theorem furstenberg_diagonal {F : Type*} [Field F]
    {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {e : ℕ}
    (he : (e : F) ≠ 0) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ e * Q) :
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ 2 * bivarBlowup (MvPowerSeries.pderiv 1 P)) /
        bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P)) = φ := by
  have he1 : 1 ≤ e := by
    rcases eq_or_ne e 0 with rfl | he0
    · simp at he
    · omega
  have hpderivP : MvPowerSeries.pderiv 1 P =
      MvPowerSeries.C (e : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * e) *
          MvPowerSeries.pderiv 1 Q := by
    rw [hfac, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_pow,
      pderiv_one_X_one_sub_toMvPowerSeries, mul_one, one_mul, one_mul]
    have hcast : (e : MvPowerSeries (Fin 2) F) = MvPowerSeries.C (e : F) := by simp
    rw [hcast]
    ring
  obtain ⟨V, _, _, S, _, _, _, hident, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz le_rfl he1 he hφ0 rfl hQ0
      (by simpa [one_mul] using hfac) hpderivP
  have hden_ne : bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) ≠ 0 :=
    bivarToLaurent_C_mul_bivarBlowup_ne_zero he hφ0 hQ0 hfac
  have hdiv : bivarToLaurent (MvPowerSeries.X 1 ^ 2 * bivarBlowup (MvPowerSeries.pderiv 1 P)) /
      bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) = bivarToLaurent S := by
    rw [mul_one] at hident
    rw [hident, map_mul, mul_div_cancel_right₀ _ hden_ne]
  rw [hdiv, laurentDiag_bivarToLaurent, hdiag, pow_one, hVdiag]

private lemma coeff_mul_X_two_pow_of_indep {R : Type*} [CommRing R]
    {B : MvPowerSeries (Fin 3) R} (hB : ∀ c : Fin 3 →₀ ℕ, c 2 ≠ 0 → MvPowerSeries.coeff c B = 0)
    (a b k m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 k)
      (B * (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) R) ^ m) =
      if k = m then MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) B else 0 := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left rfl, Finset.sum_eq_single
      (Finsupp.single 0 a + Finsupp.single 1 b, Finsupp.single 2 k)]
    · rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, ite_eq_left rfl, mul_one]
    · intro uv huv hne
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
      split_ifs with huv2
      · exfalso
        apply hne
        ext1
        · ext j
          have hj := congrArg (fun f : Fin 3 →₀ ℕ ↦ f j) huv
          rw [huv2] at hj
          fin_cases j <;> simp at hj ⊢ <;> omega
        · exact huv2
      · exact mul_zero _
    · exact fun hmem ↦ (hmem (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  · rw [ite_eq_right hkm]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have h2 : uv.1 2 + uv.2 2 = k := by
      simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) huv
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    split_ifs with huv2
    · have hv2 : uv.2 2 = m := by simp [huv2]
      rw [hB uv.1 (by omega), zero_mul]
    · exact mul_zero _

/-- Hasse derivatives of `(y - φ(t)) ^ (p ^ ℓ * e)` in characteristic `p` vanish for
`0 < j < p ^ ℓ` and equal `e • (y - φ(t)) ^ (p ^ ℓ * (e - 1))` at `j = p ^ ℓ`. -/
theorem bivarHasseDerivY_X_one_sub_pow_charP {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (φ : R⟦X⟧) (ℓ e : ℕ) :
    (∀ j, 0 < j → j < p ^ ℓ →
      bivarHasseDerivY j ((MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e)) = 0) ∧
    bivarHasseDerivY (p ^ ℓ)
        ((MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e)) =
      MvPowerSeries.C (e : R) *
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * (e - 1)) := by
  have : CharP (MvPowerSeries (Fin 3) R) p :=
    charP_of_ringHom_injective MvPowerSeries.C MvPowerSeries.C_injective p
  let vsub : Fin 2 → MvPowerSeries (Fin 3) R :=
    ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1 + MvPowerSeries.X 2]
  let vsub01 : Fin 2 → MvPowerSeries (Fin 3) R :=
    ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R), MvPowerSeries.X 1]
  have hsub : MvPowerSeries.HasSubst vsub :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0)
      ((_root_.PowerSeries.HasSubst.X 1).add (_root_.PowerSeries.HasSubst.X 2))
  have hsub01 : MvPowerSeries.HasSubst vsub01 :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0) (_root_.PowerSeries.HasSubst.X 1)
  let ev := MvPowerSeries.substAlgHom (R := R) (S := R) hsub
  set A : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)
  set B : MvPowerSeries (Fin 3) R := A.subst vsub01
  have hevA_eq : ev A = B + MvPowerSeries.X 2 := by
    have hx1 : ev (MvPowerSeries.X 1) = MvPowerSeries.X 1 + MvPowerSeries.X 2 := by
      simpa [ev, vsub] using MvPowerSeries.subst_X hsub (1 : Fin 2)
    have hφ_indep : ev (φ.toMvPowerSeries (0 : Fin 2)) =
        (φ.toMvPowerSeries (0 : Fin 2)).subst vsub01 := by
      rw [show ev (φ.toMvPowerSeries (0 : Fin 2)) =
          (φ.toMvPowerSeries (0 : Fin 2)).subst vsub from MvPowerSeries.substAlgHom_apply hsub _,
        PowerSeries.toMvPowerSeries_eq_subst,
        subst_powerSeriesSubst hsub (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ,
        subst_powerSeriesSubst hsub01 (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ]
      simp [vsub, vsub01, MvPowerSeries.subst_X hsub (0 : Fin 2),
        MvPowerSeries.subst_X hsub01 (0 : Fin 2)]
    have hA' : B = MvPowerSeries.X 1 - (φ.toMvPowerSeries (0 : Fin 2)).subst vsub01 := by
      rw [show B = MvPowerSeries.substAlgHom hsub01 A from
        (MvPowerSeries.substAlgHom_apply hsub01 _).symm]
      simpa [A, vsub01, MvPowerSeries.subst_X hsub01 (1 : Fin 2)] using
        map_sub (MvPowerSeries.substAlgHom hsub01) (MvPowerSeries.X 1)
          (φ.toMvPowerSeries (0 : Fin 2))
    rw [show ev A = ev (MvPowerSeries.X 1) - ev (φ.toMvPowerSeries (0 : Fin 2)) from
        map_sub ev _ _, hx1, hφ_indep, hA']
    ring
  have hB_pow (k : ℕ) : B ^ k = (A ^ k).subst vsub01 := by
    symm
    simpa only [MvPowerSeries.substAlgHom_apply] using
      map_pow (MvPowerSeries.substAlgHom hsub01) A k
  have hB_pow_z (k : ℕ) (c : Fin 3 →₀ ℕ) (hc : c 2 ≠ 0) : MvPowerSeries.coeff c (B ^ k) = 0 := by
    rw [hB_pow, coeff_subst_X_zero_X_one, ite_eq_right hc]
  have hev_pow : ev (A ^ (p ^ ℓ * e)) =
      ∑ r ∈ range (e + 1), (e.choose r : R) • (B ^ (p ^ ℓ * (e - r)) *
        (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) R) ^ (p ^ ℓ * r)) := by
    rw [map_pow, hevA_eq, pow_mul, add_pow_char_pow, add_comm (B ^ p ^ ℓ), add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, ← pow_mul, mul_comm (MvPowerSeries.X 2 ^ (p ^ ℓ * r)),
      mul_comm _ (e.choose r : MvPowerSeries (Fin 3) R)]
    simp [Algebra.smul_def]
  constructor
  · intro j hj0 hjlt
    ext d
    rw [eq_bivarIdx d, coeff_bivarHasseDerivY_eq_subst, map_zero (MvPowerSeries.coeff _)]
    change MvPowerSeries.coeff _ ((A ^ (p ^ ℓ * e)).subst vsub) = 0
    rw [← MvPowerSeries.substAlgHom_apply hsub, hev_pow, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [MvPowerSeries.coeff_smul, coeff_mul_X_two_pow_of_indep (hB_pow_z _)]
    have hne : j ≠ p ^ ℓ * r := by
      rcases eq_or_ne r 0 with rfl | hr0
      · omega
      · have := Nat.le_mul_of_pos_right (p ^ ℓ) (Nat.pos_of_ne_zero hr0); omega
    rw [ite_eq_right hne, mul_zero]
  · ext d
    rw [eq_bivarIdx d, coeff_bivarHasseDerivY_eq_subst]
    change MvPowerSeries.coeff _ ((A ^ (p ^ ℓ * e)).subst vsub) = _
    rw [← MvPowerSeries.substAlgHom_apply hsub]
    rcases eq_or_ne e 0 with rfl | he0
    · rw [mul_zero, pow_zero, map_one (MvPowerSeries.substAlgHom hsub), MvPowerSeries.coeff_one,
        ite_eq_right (fun h0 ↦ by
          have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h0
          simp [(Fact.out : p.Prime).ne_zero] at this)]
      simp
    · rw [hev_pow, map_sum, Finset.sum_eq_single 1]
      · rw [MvPowerSeries.coeff_smul, Nat.choose_one_right, mul_one,
          coeff_mul_X_two_pow_of_indep (hB_pow_z _), ite_eq_left rfl, hB_pow,
          coeff_subst_X_zero_X_one, MvPowerSeries.coeff_C_mul]
        simp [bivarIdx]
      · intro r _ hr1
        rw [MvPowerSeries.coeff_smul, coeff_mul_X_two_pow_of_indep (hB_pow_z _)]
        have hp_pos : 0 < p ^ ℓ := pow_pos (Fact.out : p.Prime).pos ℓ
        have hne : p ^ ℓ ≠ p ^ ℓ * r := by
          rcases eq_or_ne r 0 with rfl | hr0
          · omega
          · have := Nat.mul_le_mul_left (p ^ ℓ) (show 2 ≤ r by omega); omega
        rw [ite_eq_right hne, mul_zero]
      · exact fun h1 ↦ absurd (mem_range.mpr (by omega)) h1

/-- In prime characteristic `p`, the `p^ℓ`-th Hasse derivative in `y` of `(y - φ(t))^(p^ℓ * e) * Q`
equals `e * (y - φ(t))^(p^ℓ * (e - 1)) * Q + (y - φ(t))^(p^ℓ * e) * D_y^(p^ℓ) Q`. -/
theorem bivarHasseDerivY_pow_charP_mul {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : R⟦X⟧) (Q : MvPowerSeries (Fin 2) R) (ℓ e : ℕ) :
    let A : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)
    bivarHasseDerivY (p ^ ℓ) (A ^ (p ^ ℓ * e) * Q) =
      MvPowerSeries.C (e : R) * A ^ (p ^ ℓ * (e - 1)) * Q +
        A ^ (p ^ ℓ * e) * bivarHasseDerivY (p ^ ℓ) Q := by
  intro A
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p (Fact.out : p.Prime).pos
  obtain ⟨hA_low, hA_top⟩ := bivarHasseDerivY_X_one_sub_pow_charP p φ ℓ e
  rw [bivarHasseDerivY_mul]
  have hsplit : ∑ ij ∈ antidiagonal (p ^ ℓ),
      bivarHasseDerivY ij.1 (A ^ (p ^ ℓ * e)) * bivarHasseDerivY ij.2 Q =
      bivarHasseDerivY (p ^ ℓ) (A ^ (p ^ ℓ * e)) * bivarHasseDerivY 0 Q +
        bivarHasseDerivY 0 (A ^ (p ^ ℓ * e)) * bivarHasseDerivY (p ^ ℓ) Q := by
    have hmem1 : (p ^ ℓ, 0) ∈ antidiagonal (p ^ ℓ) :=
      HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)
    have hmem2 : (0, p ^ ℓ) ∈ antidiagonal (p ^ ℓ) :=
      HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)
    have hne12 : (p ^ ℓ, 0) ≠ (0, p ^ ℓ) := fun h ↦ by
      have := congrArg Prod.fst h
      dsimp at this
      omega
    rw [← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, hmem2⟩)]
    have hrest : ∑ x ∈ (antidiagonal (p ^ ℓ)).erase (p ^ ℓ, 0) |>.erase (0, p ^ ℓ),
        bivarHasseDerivY x.1 (A ^ (p ^ ℓ * e)) * bivarHasseDerivY x.2 Q = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase, HasAntidiagonal.mem_antidiagonal] at hx
      have hx1_pos : 0 < x.1 := by
        rcases eq_or_ne x.1 0 with h0 | h0
        · exfalso
          exact hx.1 (Prod.ext h0 (by omega))
        · omega
      have hx1_lt : x.1 < p ^ ℓ := by
        rcases eq_or_ne x.1 (p ^ ℓ) with hp' | hp'
        · exfalso
          exact hx.2.1 (Prod.ext hp' (by omega))
        · omega
      rw [hA_low x.1 hx1_pos hx1_lt, zero_mul]
    rw [hrest, add_zero]
  rw [hsplit, hA_top, bivarHasseDerivY_zero, bivarHasseDerivY_zero]

open scoped LaurentSeries in
/-- **Furstenberg's theorem over small-characteristic fields** (`CharP F p`, `0 < p`).
If `P(t, y) = (y - φ(t)) ^ (p ^ ℓ * e) * Q(t, y)` in `F⟦t, y⟧` with `φ(0) = 0`, `Q(0, 0) ≠ 0`,
`1 ≤ e`, and `Nat.Coprime p e`, then
`φ ^ (p ^ ℓ) = 𝒟(y ^ (2 * p ^ ℓ) * D_y^{(p ^ ℓ)}(P)(t y, y) / (e * P(t y, y)))`. -/
theorem furstenberg_diagonal_charP {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) :
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ (2 * p ^ ℓ) *
          bivarBlowup (bivarHasseDerivY (p ^ ℓ) P)) /
        bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P)) = φ ^ (p ^ ℓ) := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp.ne'
  have : Fact p.Prime := ⟨hp_prime⟩
  have he : (e : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    intro hdvd
    have hg := Nat.dvd_gcd dvd_rfl hdvd
    rw [hpe.gcd_eq_one] at hg
    exact hp_prime.ne_one (Nat.dvd_one.mp hg)
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp
  have hDP : bivarHasseDerivY (p ^ ℓ) P =
      MvPowerSeries.C (e : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) *
          bivarHasseDerivY (p ^ ℓ) Q :=
    hfac ▸ bivarHasseDerivY_pow_charP_mul p φ Q ℓ e
  obtain ⟨V, _, _, S, _, _, _, hident, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz hpℓ_pos he1 he hφ0 rfl hQ0 hfac hDP
  have hden_ne : bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) ≠ 0 :=
    bivarToLaurent_C_mul_bivarBlowup_ne_zero he hφ0 hQ0 hfac
  have hdiv : bivarToLaurent (MvPowerSeries.X 1 ^ (2 * p ^ ℓ) *
      bivarBlowup (bivarHasseDerivY (p ^ ℓ) P)) /
        bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) = bivarToLaurent S := by
    rw [hident, map_mul, mul_div_cancel_right₀ _ hden_ne]
  rw [hdiv, laurentDiag_bivarToLaurent, hdiag, bivarDiag_pow_char_pow p (MvPowerSeries.X 1 * V) ℓ,
    hVdiag]

/-- Non-degenerate concrete check: Furstenberg's diagonal formula over `ℚ` on the quadratic
`P(t, y) = (y - t) * (1 + y)` (`φ = X`, non-constant unit cofactor `Q = 1 + y`, `e = 1`). -/
private example :
    let P : MvPowerSeries (Fin 2) ℚ :=
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1)
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ 2 * bivarBlowup (MvPowerSeries.pderiv 1 P)) /
        bivarToLaurent (MvPowerSeries.C (1 : ℚ) * bivarBlowup P)) =
      (_root_.PowerSeries.X : ℚ⟦X⟧) := by
  intro P
  have hfac : P = (MvPowerSeries.X 1 -
      (_root_.PowerSeries.X : ℚ⟦X⟧).toMvPowerSeries (0 : Fin 2)) ^ 1 *
      (1 + MvPowerSeries.X 1) := by
    simp [P, _root_.PowerSeries.toMvPowerSeries_X]
  exact furstenberg_diagonal (e := 1) (Q := 1 + MvPowerSeries.X 1) one_ne_zero
    _root_.PowerSeries.constantCoeff_X (by simp) hfac

/-- Non-degenerate concrete check: positive-characteristic Furstenberg diagonal formula over any
field of characteristic `2` on `P(t, y) = (y - t)^2 * (1 + y)` (`φ = X`, non-constant unit
cofactor `Q = 1 + y`, `p = 2`, `ℓ = 1`, `e = 1`). -/
private example (F : Type*) [Field F] [CharP F 2] :
    let P : MvPowerSeries (Fin 2) F :=
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) ^ 2 * (1 + MvPowerSeries.X 1)
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ (2 * 2 ^ 1) * bivarBlowup (bivarHasseDerivY (2 ^ 1) P)) /
        bivarToLaurent (MvPowerSeries.C ((1 : ℕ) : F) * bivarBlowup P)) =
      (_root_.PowerSeries.X : F⟦X⟧) ^ (2 ^ 1) := by
  intro P
  have hfac : P = (MvPowerSeries.X 1 -
      (_root_.PowerSeries.X : F⟦X⟧).toMvPowerSeries (0 : Fin 2)) ^ (2 ^ 1 * 1) *
      (1 + MvPowerSeries.X 1) := by
    simp [P, _root_.PowerSeries.toMvPowerSeries_X]
  exact furstenberg_diagonal_charP (p := 2) (ℓ := 1) (e := 1) (Q := 1 + MvPowerSeries.X 1)
    (by decide) le_rfl (by decide) _root_.PowerSeries.constantCoeff_X (by simp) hfac

end Furstenberg

end Cslib.RingTheory.PowerSeries
