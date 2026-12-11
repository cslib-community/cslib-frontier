/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring

/-!
# Affine Monicization, Coprime Specialization, and Homogenization for Hensel Lifting

This module prepares a multivariate polynomial factorization $f = g^e h$ in $F[X_0, \dots, X_m]$
over an infinite field $F$ (with $\mathrm{IsRelPrime}\ g\ h$ and $\deg g \ge 1$) for
single-factor bivariate Hensel lifting:

1. A linear shear $X_{i+1} \mapsto X_{i+1} + \alpha_i X_0$ monicizes $g$ in $Y = X_0$ to degree
   $d = \deg g$ while giving $h$ a nonzero constant leading coefficient in $Y$.
2. Gauss's lemma over the UFD $F[X_1, \dots, X_m]$ and nonvanishing of the Sylvester resultant
   produce a translation point $\beta \in F^m$ where the specialized univariate factors
   $g_0(Y), h_0(Y) \in F[Y]$ remain coprime.
3. Homogenizing $X_i \mapsto \beta_i + t X_i$ yields bivariate polynomials $G, H \in (R[t])[Y]$
   with $G$ monic of $Y$-degree $d$, $t$-degree at most $d$, Bézout inverse $u_0 \in F[Y]$ modulo
   $(t, G)$, and explicit affine recovery of $g$ from $G|_{t=1}$.

## Main definitions

* `Cslib.Circuits.Arithmetic.affineShiftFwd`, `Cslib.Circuits.Arithmetic.affineShiftInv`: mutually
  inverse affine changes of variables $(Y, X_i) \leftrightarrow (Y, \beta_i + \alpha_i Y + X_i)$.
* `Cslib.Circuits.Arithmetic.bivarHomLift`: the $F$-algebra homomorphism
  $F[X_0, \dots, X_m] \to (F[X_1, \dots, X_m][t])[Y]$ sending $X_0 \mapsto Y$ and
  $X_{i+1} \mapsto \beta_i + \alpha_i Y + t X_i$.

## Main results

* `Cslib.Circuits.Arithmetic.isCoprime_fractionRing_of_isRelPrime`: Gauss's lemma transferring
  `IsRelPrime` in $R[Y]$ (over a UFD $R$) to `IsCoprime` over `FractionRing R`.
* `Cslib.Circuits.Arithmetic.exists_eval_isCoprime_of_isRelPrime`: Sylvester resultant coprime
  specialization over an infinite field.
* `Cslib.Circuits.Arithmetic.exists_bivar_hensel_prep`: existence of $(\alpha, \beta, c, G, H, u_0)$
  satisfying all monicity, degree, factorization, coprimality, and affine-recovery properties.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open scoped BigOperators

/-! ### Affine variable changes and bivariate homogenization map -/

/-- Forward affine change of variables on `Fin (m + 1)`:
`X 0 ↦ X 0` and `X i.succ ↦ C (β i) + C (α i) * X 0 + X i.succ`. -/
noncomputable def affineShiftFwd {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.C (β i) + MvPolynomial.C (α i) * MvPolynomial.X 0 + MvPolynomial.X i.succ

/-- `affineShiftFwd α β 0 = X 0`. -/
@[simp]
theorem affineShiftFwd_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    affineShiftFwd α β 0 = MvPolynomial.X 0 := by
  simp [affineShiftFwd]

/-- `affineShiftFwd α β i.succ = C (β i) + C (α i) * X 0 + X i.succ`. -/
@[simp]
theorem affineShiftFwd_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    affineShiftFwd α β i.succ =
      MvPolynomial.C (β i) + MvPolynomial.C (α i) * MvPolynomial.X 0 + MvPolynomial.X i.succ := by
  simp [affineShiftFwd]

/-- Inverse affine change of variables on `Fin (m + 1)`:
`X 0 ↦ X 0` and `X i.succ ↦ X i.succ - C (α i) * X 0 - C (β i)`. -/
noncomputable def affineShiftInv {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0 - MvPolynomial.C (β i)

/-- `affineShiftInv α β 0 = X 0`. -/
@[simp]
theorem affineShiftInv_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    affineShiftInv α β 0 = MvPolynomial.X 0 := by
  simp [affineShiftInv]

/-- `affineShiftInv α β i.succ = X i.succ - C (α i) * X 0 - C (β i)`. -/
@[simp]
theorem affineShiftInv_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    affineShiftInv α β i.succ =
      MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0 - MvPolynomial.C (β i) := by
  simp [affineShiftInv]

/-- `aeval (affineShiftInv α β)` is a left inverse to `aeval (affineShiftFwd α β)`. -/
theorem aeval_affineShiftInv_fwd {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    MvPolynomial.aeval (affineShiftInv α β) (MvPolynomial.aeval (affineShiftFwd α β) p) = p := by
  have hcomp :
      (MvPolynomial.aeval (affineShiftInv α β)).comp (MvPolynomial.aeval (affineShiftFwd α β)) =
        AlgHom.id F (MvPolynomial (Fin (m + 1)) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [affineShiftFwd, affineShiftInv]
    · intro j
      simp [affineShiftFwd, affineShiftInv]
      ring
  exact AlgHom.congr_fun hcomp p

/-- Bivariate homogenization homomorphism
`F[X₀, …, Xₘ] →ₐ[F] (F[X₁, …, Xₘ][t])[Y]` sending
`X 0 ↦ Y` and `X i.succ ↦ β i + α i * Y + t * X i`. -/
noncomputable def bivarHomLift {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) :
    MvPolynomial (Fin (m + 1)) F →ₐ[F] Polynomial (Polynomial (MvPolynomial (Fin m) F)) :=
  MvPolynomial.aeval (Fin.cases Polynomial.X fun i ↦
    Polynomial.C (Polynomial.C (MvPolynomial.C (β i)) + Polynomial.monomial 1 (MvPolynomial.X i)) +
      Polynomial.C (Polynomial.C (MvPolynomial.C (α i))) * Polynomial.X)

@[simp]
theorem bivarHomLift_X_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    bivarHomLift α β (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivarHomLift]

@[simp]
theorem bivarHomLift_X_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    bivarHomLift α β (MvPolynomial.X i.succ) =
      Polynomial.C (Polynomial.C (MvPolynomial.C (β i)) +
        Polynomial.monomial 1 (MvPolynomial.X i)) +
        Polynomial.C (Polynomial.C (MvPolynomial.C (α i))) * Polynomial.X := by
  simp [bivarHomLift]

/-- Evaluating `bivarHomLift α β p` at `t = 1` and `Y = X 0` recovers
`MvPolynomial.aeval (affineShiftFwd α β) p`, and when a bivariate polynomial `G` has `Y`-degree
and `t`-degree at most `d`, evaluating at `(t = 1, Y = X 0)` equals its double sum over `0..d`. -/
theorem eval₂_one_bivarHomLift {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F)
    (p : MvPolynomial (Fin (m + 1)) F) :
    Polynomial.eval₂RingHom
      ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
      (MvPolynomial.X 0) (bivarHomLift α β p) = MvPolynomial.aeval (affineShiftFwd α β) p := by
  let ev1Y : Polynomial (Polynomial (MvPolynomial (Fin m) F)) →+* MvPolynomial (Fin (m + 1)) F :=
    Polynomial.eval₂RingHom
      ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
      (MvPolynomial.X 0)
  exact RingHom.congr_fun (show ev1Y.comp (bivarHomLift α β).toRingHom =
      (MvPolynomial.aeval (affineShiftFwd α β)).toRingHom from
    MvPolynomial.ringHom_ext (fun _ ↦ by simp [ev1Y, bivarHomLift])
      (Fin.cases (by simp [ev1Y, bivarHomLift, affineShiftFwd])
        fun j ↦ by
          simp [ev1Y, bivarHomLift, affineShiftFwd, add_assoc, add_comm, add_left_comm])) p

/-- Expanding `eval₂` at `t = 1` and `Y = X 0` as a finite double sum for a bivariate polynomial
of `Y`-degree and `t`-degree at most `d`. -/
theorem eval₂_one_eq_double_sum {F : Type*} [CommRing F] {m d : ℕ}
    {G : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hY : ∀ j > d, G.coeff j = 0) (ht : ∀ j i, d < i → (G.coeff j).coeff i = 0) :
    Polynomial.eval₂RingHom
      ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
      (MvPolynomial.X 0) G =
      ∑ j ∈ Finset.range (d + 1),
        (∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)) *
          (MvPolynomial.X 0) ^ j := by
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hY))]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * MvPolynomial.X 0 ^ j) ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (ht j))),
    one_pow, mul_one, map_sum]

/-! ### Private shear helpers, Gauss's lemma, and resultant coprime specialization -/

private lemma exists_eval_ne_zero {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*}
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    ∃ x : σ → F, MvPolynomial.eval x p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)

private lemma exists_shear_top_ne_zero {F : Type*} [Field F] {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) F} (hp : p ≠ 0) :
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  set d := p.totalDegree
  have hmem : ∃ s ∈ p.support, s.sum (fun _ k ↦ k) = d := by
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image p.support (fun s ↦ s.sum fun _ k ↦ k) hne
    refine ⟨s, hs, le_antisymm ?_ ?_⟩
    · exact Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ ↦ s.sum fun _ k ↦ k) hs
    · exact Finset.sup_le fun t ht ↦ hmax t ht
  obtain ⟨s, hs, hsd⟩ := hmem
  let tail : (Fin (m + 1) →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun t ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ t i.succ)
  have htail_apply (t : Fin (m + 1) →₀ ℕ) (i : Fin m) : tail t i = t i.succ := by
    simp [tail]
  have hsum_split (t : Fin (m + 1) →₀ ℕ) :
      t.sum (fun _ k ↦ k) = t 0 + (tail t).sum (fun _ k ↦ k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    simp [htail_apply]
  have hev_mon (t : Fin (m + 1) →₀ ℕ) (a : F) :
      MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
        (MvPolynomial.monomial t a) = MvPolynomial.monomial (tail t) a := by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
    simp [htail_apply]
  set q := MvPolynomial.homogeneousComponent d p
  intro hzero
  have hcoeff := congrArg (fun r : MvPolynomial (Fin m) F ↦ r.coeff (tail s)) hzero
  rw [AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [q.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff
  have hsd' : Finsupp.degree s = d := hsd
  have hsingle : (∑ t ∈ q.support,
      (MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
        (MvPolynomial.monomial t (q.coeff t))).coeff (tail s)) = p.coeff s := by
    have hsq : s ∈ q.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left hsd']
      exact MvPolynomial.mem_support_iff.mp hs
    rw [Finset.sum_eq_single s]
    · rw [hev_mon, MvPolynomial.coeff_monomial, ite_eq_left rfl,
        MvPolynomial.coeff_homogeneousComponent, ite_eq_left hsd']
    · intro t ht hts
      rw [hev_mon, MvPolynomial.coeff_monomial]
      have htd : t.sum (fun _ k ↦ k) = d := by
        have hnz := MvPolynomial.mem_support_iff.mp ht
        rw [MvPolynomial.coeff_homogeneousComponent] at hnz
        by_contra hne
        exact hnz (ite_eq_right hne)
      have hne_tail : tail t ≠ tail s := by
        intro heq
        apply hts
        ext j
        refine Fin.cases ?_ ?_ j
        · have h1 := hsum_split t; have h2 := hsum_split s
          rw [heq] at h1; omega
        · intro i
          have := congrArg (fun f : Fin m →₀ ℕ ↦ f i) heq
          simpa [htail_apply] using this
      simp [hne_tail]
    · intro hnot; exact absurd hsq hnot
  rw [hsingle] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hs hcoeff

/-- Gauss's lemma transferring `IsRelPrime` in `R[Y]` (over a UFD `R`) to `IsCoprime` over
`FractionRing R`. -/
theorem isCoprime_fractionRing_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P Q : Polynomial R} (hrel : IsRelPrime P Q) :
    IsCoprime (P.map (algebraMap R (FractionRing R))) (Q.map (algebraMap R (FractionRing R))) := by
  classical
  let _ : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  by_cases hP0 : P = 0
  · subst hP0
    rw [Polynomial.map_zero]
    exact isCoprime_zero_left.mpr ((hrel (dvd_zero Q) dvd_rfl).map (Polynomial.mapRingHom ι))
  rw [← isRelPrime_iff_isCoprime]
  intro d hdP hdQ
  have hPK0 : P.map ι ≠ 0 := fun h0 ↦
    hP0 (Polynomial.map_injective ι (IsFractionRing.injective R K) (by simpa using h0))
  have hd0 : d ≠ 0 := fun h ↦ hPK0 (by simpa [h] using hdP)
  let r := IsLocalization.integerNormalization (nonZeroDivisors R) d
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) d
  have hcK0 : ι c ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hc0
    (IsFractionRing.injective R K (h0.trans (map_zero ι).symm))
  have hr_map : r.map ι = Polynomial.C (ι c) * d := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_apply, ι] using hc
  have hp_dvd_d : r.primPart.map ι ∣ d := by
    refine ⟨Polynomial.C ((ι c)⁻¹ * ι r.content),
      mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcK0) ?_⟩
    calc Polynomial.C (ι c) * d = r.map ι := hr_map.symm
      _ = Polynomial.C (ι r.content) * r.primPart.map ι := by
          rw [← Polynomial.map_C, ← Polynomial.map_mul, ← r.eq_C_content_mul_primPart]
      _ = Polynomial.C (ι c * ((ι c)⁻¹ * ι r.content)) * r.primPart.map ι := by
          rw [← mul_assoc, mul_inv_cancel₀ hcK0, one_mul]
      _ = Polynomial.C (ι c) * (r.primPart.map ι * Polynomial.C ((ι c)⁻¹ * ι r.content)) := by
          rw [Polynomial.C_mul]; ring
  have hp_prim : r.primPart.IsPrimitive := r.isPrimitive_primPart
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0
    (hrel (hp_prim.dvd_of_fraction_map_dvd_fraction_map (hp_dvd_d.trans hdP))
      (hp_prim.dvd_of_fraction_map_dvd_fraction_map (hp_dvd_d.trans hdQ)))

/-- Sylvester resultant coprime specialization over an infinite field: given relatively prime
polynomials `G₁, H₁ ∈ F[X₁, …, Xₘ][Y]` whose leading coefficients are nonzero scalars in `F`,
there exists a specialization point `β : Fin m → F` preserving both `Y`-degrees such that
`G₁(β, Y)` and `H₁(β, Y)` are coprime in `F[Y]`. -/
theorem exists_eval_isCoprime_of_isRelPrime {F : Type*} [Field F] [Infinite F] {m : ℕ}
    {G₁ H₁ : Polynomial (MvPolynomial (Fin m) F)} {aG aH : F}
    (hG_lc : G₁.leadingCoeff = MvPolynomial.C aG) (haG : aG ≠ 0)
    (hH_lc : H₁.leadingCoeff = MvPolynomial.C aH) (haH : aH ≠ 0)
    (hrel : IsRelPrime G₁ H₁) :
    ∃ β : Fin m → F,
      (G₁.map (MvPolynomial.eval β)).natDegree = G₁.natDegree ∧
      (H₁.map (MvPolynomial.eval β)).natDegree = H₁.natDegree ∧
      IsCoprime (G₁.map (MvPolynomial.eval β)) (H₁.map (MvPolynomial.eval β)) := by
  let R := MvPolynomial (Fin m) F
  let ι := algebraMap R (FractionRing R)
  have hres_map {S : Type _} [CommRing S] (φ : R →+* S)
      (hGφ : (G₁.map φ).natDegree = G₁.natDegree) (hHφ : (H₁.map φ).natDegree = H₁.natDegree) :
      Polynomial.resultant (G₁.map φ) (H₁.map φ) = φ (Polynomial.resultant G₁ H₁) := by
    rw [hGφ, hHφ, Polynomial.resultant_map_map]
  have hres_ne : Polynomial.resultant G₁ H₁ ≠ 0 := fun hzero ↦
    (Polynomial.resultant_eq_zero_iff.mp (by
      rw [hres_map ι
        (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)) G₁)
        (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)) H₁),
        hzero, map_zero])).2 (isCoprime_fractionRing_of_isRelPrime hrel)
  obtain ⟨β, hβ_res⟩ := exists_eval_ne_zero hres_ne
  have hmap_deg (P : Polynomial R) (hP : MvPolynomial.eval β P.leadingCoeff ≠ 0) :
      (P.map (MvPolynomial.eval β)).natDegree = P.natDegree :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rwa [Polynomial.coeff_map]))
  have hGβ_deg : (G₁.map (MvPolynomial.eval β)).natDegree = G₁.natDegree :=
    hmap_deg G₁ (by rwa [hG_lc, MvPolynomial.eval_C])
  have hHβ_deg : (H₁.map (MvPolynomial.eval β)).natDegree = H₁.natDegree :=
    hmap_deg H₁ (by rwa [hH_lc, MvPolynomial.eval_C])
  refine ⟨β, hGβ_deg, hHβ_deg, ?_⟩
  by_contra hnot
  exact hβ_res ((hres_map (MvPolynomial.eval β) hGβ_deg hHβ_deg).symm.trans
    (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl fun h0 ↦ haG (by
      have hlc := congrArg (fun p : Polynomial F ↦ p.coeff G₁.natDegree) h0
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff, hG_lc, MvPolynomial.eval_C,
        Polynomial.coeff_zero] at hlc
      exact hlc), hnot⟩))

private noncomputable def shearRingEquiv {F : Type*} [CommRing F] {m : ℕ}
    (α : Fin m → F) : MvPolynomial (Fin (m + 1)) F ≃+* MvPolynomial (Fin (m + 1)) F :=
  let sh : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
    Fin.cases (MvPolynomial.X 0) fun i ↦
      MvPolynomial.X i.succ + MvPolynomial.C (α i) * MvPolynomial.X 0
  let shInv : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
    Fin.cases (MvPolynomial.X 0) fun i ↦
      MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0
  have hlr : (MvPolynomial.aeval (R := F) shInv).toRingHom.comp
      (MvPolynomial.aeval (R := F) sh).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp)
      (Fin.cases (by simp [sh, shInv]) fun _ ↦ by simp [sh, shInv])
  have hrl : (MvPolynomial.aeval (R := F) sh).toRingHom.comp
      (MvPolynomial.aeval (R := F) shInv).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp)
      (Fin.cases (by simp [sh, shInv]) fun _ ↦ by simp [sh, shInv])
  { toFun := MvPolynomial.aeval sh
    invFun := MvPolynomial.aeval shInv
    left_inv := RingHom.congr_fun hlr
    right_inv := RingHom.congr_fun hrl
    map_mul' := map_mul _
    map_add' := map_add _ }

private lemma totalDegree_shearRingEquiv_le {F : Type*} [CommRing F] {m : ℕ}
    (α : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    (shearRingEquiv α p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_aeval_le
    (Fin.cases (by simp only [Fin.cases_zero]; total_degree) fun _ ↦ by
      simp only [Fin.cases_succ]; total_degree) p

private noncomputable def homShiftR {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F) :
    MvPolynomial (Fin m) F →+* Polynomial (MvPolynomial (Fin m) F) :=
  (MvPolynomial.aeval (fun i : Fin m ↦
    Polynomial.C (MvPolynomial.C (β i)) + Polynomial.monomial 1 (MvPolynomial.X i))).toRingHom

private lemma bivarHomLift_eq_map_finSuccEquiv {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    bivarHomLift α β p =
      (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).map (homShiftR β) := by
  have hfinC (a : F) : MvPolynomial.finSuccEquiv F m (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by simp [MvPolynomial.finSuccEquiv_apply]
  have hhomC (a : F) : homShiftR β (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) :=
    (MvPolynomial.aeval_C _ a).trans rfl
  exact RingHom.congr_fun (show (bivarHomLift α β).toRingHom =
      (Polynomial.mapRingHom (homShiftR β)).comp
        ((MvPolynomial.finSuccEquiv F m).toRingHom.comp (shearRingEquiv α).toRingHom) from
    MvPolynomial.ringHom_ext
      (fun a ↦ by simp [bivarHomLift, shearRingEquiv, hfinC, hhomC])
      (Fin.cases (by simp [bivarHomLift, shearRingEquiv, MvPolynomial.finSuccEquiv_X_zero])
        fun j ↦ by
          simp [bivarHomLift, shearRingEquiv, MvPolynomial.finSuccEquiv_X_succ,
            MvPolynomial.finSuccEquiv_X_zero, hfinC, homShiftR, MvPolynomial.aeval_X,
            MvPolynomial.algebraMap_eq])) p

private lemma eval_zero_comp_homShiftR {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F) :
    (Polynomial.evalRingHom 0).comp (homShiftR β) =
      (MvPolynomial.C : F →+* MvPolynomial (Fin m) F).comp (MvPolynomial.eval β) :=
  MvPolynomial.ringHom_ext
    (fun a ↦ by simp [homShiftR])
    (fun j ↦ by simp [homShiftR])

private lemma coeff_zero_map_homShiftR_eq_C {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F)
    (P₁ : Polynomial (MvPolynomial (Fin m) F)) (j : ℕ) :
    ((P₁.map (homShiftR β)).coeff j).coeff 0 =
      MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F)
        (((P₁.map (homShiftR β)).coeff j).coeff 0)) := by
  rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero,
    show Polynomial.eval 0 (homShiftR β (P₁.coeff j)) =
        MvPolynomial.C (MvPolynomial.eval β (P₁.coeff j))
      from RingHom.congr_fun (eval_zero_comp_homShiftR β) (P₁.coeff j), MvPolynomial.eval_C]

private lemma coeff_homShiftR_eq_zero_of_lt {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F)
    (p : MvPolynomial (Fin m) F) {i : ℕ} (hi : p.totalDegree < i) :
    (homShiftR β p).coeff i = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hi)
  have h1 : (homShiftR β p).natDegree ≤ p.totalDegree * 1 :=
    MvPolynomial.natDegree_aeval_le_mul (fun j ↦
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_monomial_le _))) p
  simpa using h1

private lemma coeff_top_shear {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff p.totalDegree =
      MvPolynomial.C (MvPolynomial.eval α
        (MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
          (MvPolynomial.homogeneousComponent p.totalDegree p))) := by
  classical
  set d := p.totalDegree
  have hdeg_shear : (shearRingEquiv α p).totalDegree ≤ d := totalDegree_shearRingEquiv_le α p
  set Q := MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)
  have hQ_const : (Q.coeff d).totalDegree = 0 := by
    by_cases h0 : Q.coeff d = 0
    · simp [h0]
    · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (shearRingEquiv α p) d h0
      change (Q.coeff d).totalDegree + d ≤ (shearRingEquiv α p).totalDegree at hle
      omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ_const]
  congr 1
  -- Evaluate `X_i = 0` to extract the constant coefficient of `Q.coeff d`
  have h0_eq : (Q.coeff d).coeff 0 =
      ((Q.map (MvPolynomial.eval (0 : Fin m → F))).coeff d) := by
    rw [Polynomial.coeff_map, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [h0_eq]
  have hmap_eq : Q.map (MvPolynomial.eval (0 : Fin m → F)) =
      MvPolynomial.aeval (Fin.cases (Polynomial.X : Polynomial F)
        fun i ↦ Polynomial.C (α i) * Polynomial.X) p := by
    have hfinC (a : F) : MvPolynomial.finSuccEquiv F m (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) := by
      simp [MvPolynomial.finSuccEquiv_apply]
    have hcomp :
        (Polynomial.mapRingHom (MvPolynomial.eval (0 : Fin m → F))).comp
          ((MvPolynomial.finSuccEquiv F m).toRingHom.comp (shearRingEquiv α).toRingHom) =
        (MvPolynomial.aeval (R := F) (Fin.cases (Polynomial.X : Polynomial F)
          fun i ↦ Polynomial.C (α i) * Polynomial.X)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [shearRingEquiv, hfinC, Polynomial.map_C]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [shearRingEquiv, MvPolynomial.finSuccEquiv_X_zero]
        · intro j
          simp [shearRingEquiv, hfinC, MvPolynomial.finSuccEquiv_X_succ,
            MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_C]
    exact RingHom.congr_fun hcomp p
  rw [hmap_eq]
  -- Expand `p = ∑ s ∈ p.support, monomial s (coeff s p)`
  have hev_mon (s : Fin (m + 1) →₀ ℕ) (a : F) :
      MvPolynomial.aeval (Fin.cases (Polynomial.X : Polynomial F)
          fun i ↦ Polynomial.C (α i) * Polynomial.X)
        (MvPolynomial.monomial s a) =
      Polynomial.monomial (s.sum fun _ k ↦ k)
        (a * ∏ i : Fin m, α i ^ s i.succ) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_pow, Finset.prod_mul_distrib,
      ← Polynomial.C_pow]
    have hprodC : (∏ i : Fin m, Polynomial.C (α i ^ s i.succ)) =
        Polynomial.C (∏ i : Fin m, α i ^ s i.succ) := by
      rw [map_prod]
    have hprodX : (∏ i : Fin m, (Polynomial.X : Polynomial F) ^ s i.succ) =
        Polynomial.X ^ (∑ i : Fin m, s i.succ) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprodC, hprodX, ← Polynomial.C_mul_X_pow_eq_monomial, pow_add, Polynomial.C_mul]
    change Polynomial.C a * (Polynomial.X ^ s 0 * (Polynomial.C (∏ i : Fin m, α i ^ s i.succ) *
      Polynomial.X ^ ∑ i : Fin m, s i.succ)) = _
    ring
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have hrhs : MvPolynomial.eval α
      (MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
        (MvPolynomial.homogeneousComponent d p)) =
      ∑ s ∈ p.support, if Finsupp.degree s = d then
        p.coeff s * ∏ i : Fin m, α i ^ s i.succ else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hsd
    · rw [MvPolynomial.aeval_monomial, map_mul,
        show algebraMap F (MvPolynomial (Fin m) F) (p.coeff s) =
          MvPolynomial.C (p.coeff s) from rfl,
        MvPolynomial.eval_C, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod,
        Fin.prod_univ_succ]
      simp [map_pow]
    · rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hev_mon, Polynomial.coeff_monomial, Finsupp.single_apply]; rfl

/-! ### Main preparation theorem for single-factor bivariate Hensel lifting -/

/-- For any `p`, `(bivarHomLift α β p).coeff j = 0` for `j > p.totalDegree` and
`((bivarHomLift α β p).coeff j).coeff i = 0` for `i > p.totalDegree`. -/
theorem coeff_bivarHomLift_eq_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F)
    (p : MvPolynomial (Fin (m + 1)) F) :
    (∀ j > p.totalDegree, (bivarHomLift α β p).coeff j = 0) ∧
    (∀ j i, p.totalDegree < i → ((bivarHomLift α β p).coeff j).coeff i = 0) := by
  have hdeg := totalDegree_shearRingEquiv_le α p
  refine ⟨fun j hj ↦ ?_, fun j i hi ↦ ?_⟩
  · rw [bivarHomLift_eq_map_finSuccEquiv, Polynomial.coeff_map]
    have h0 : (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff j = 0 := by
      by_contra hnz
      have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (shearRingEquiv α p) j hnz
      omega
    rw [h0, map_zero]
  · rw [bivarHomLift_eq_map_finSuccEquiv, Polynomial.coeff_map]
    by_cases h0 : (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff j = 0
    · simp [h0]
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (shearRingEquiv α p) j h0
      exact coeff_homShiftR_eq_zero_of_lt β _ (by omega)

private lemma finSuccEquiv_scaled_shear_props {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) {a : F} {p : MvPolynomial (Fin (m + 1)) F}
    (hab : a * MvPolynomial.eval α (MvPolynomial.aeval
      (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p)) ≠ 0) :
    let P := MvPolynomial.finSuccEquiv F m (MvPolynomial.C a * shearRingEquiv α p)
    P.coeff p.totalDegree = MvPolynomial.C (a * MvPolynomial.eval α (MvPolynomial.aeval
      (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p))) ∧
    P.natDegree = p.totalDegree ∧
    P.leadingCoeff = MvPolynomial.C (a * MvPolynomial.eval α (MvPolynomial.aeval
      (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p))) := by
  intro P
  have hP_eq : P = Polynomial.C (MvPolynomial.C a) *
      MvPolynomial.finSuccEquiv F m (shearRingEquiv α p) := by
    simp [P, MvPolynomial.finSuccEquiv_apply]
  have htop : P.coeff p.totalDegree = MvPolynomial.C (a * MvPolynomial.eval α (MvPolynomial.aeval
      (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p))) := by
    rw [hP_eq, Polynomial.coeff_C_mul, coeff_top_shear α p, map_mul]
  have hdeg : P.natDegree = p.totalDegree := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero (htop ▸ MvPolynomial.C_ne_zero.mpr hab))
    rw [hP_eq, Polynomial.coeff_C_mul]
    have h0 : (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff j = 0 := by
      by_contra hnz
      have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (shearRingEquiv α p) j hnz
      have := totalDegree_shearRingEquiv_le α p; omega
    rw [h0, mul_zero]
  exact ⟨htop, hdeg, by rw [Polynomial.leadingCoeff, hdeg, htop]⟩

/-- **Bivariate Hensel-lifting preparation**: over an infinite field `F`, given
`f = g ^ e * h` in `MvPolynomial (Fin (m + 1)) F` with `1 ≤ g.totalDegree`, `h ≠ 0`, and
`IsRelPrime g h`, there exist affine parameters `α β : Fin m → F`, a nonzero scalar `c : F`,
bivariate lifts `G H : Polynomial (Polynomial (MvPolynomial (Fin m) F))`, and a univariate
Bézout inverse `u₀ : Polynomial F` such that:
1. `bivarHomLift α β f = G ^ e * H`;
2. `G` is monic of `Y`-degree `d = g.totalDegree` (`G.coeff d = 1` and `∀ j > d, G.coeff j = 0`);
3. every `Y`-coefficient of `G` has `t`-degree `≤ d`;
4. `u₀` has degree `< d` and satisfies `u₀ * H|_{t=0} ≡ 1 (mod G|_{t=0})` in `F[Y]`;
5. `aeval (affineShiftFwd α β) g` is recovered from `G` by summing `t`-coefficients `0..d` and
   evaluating in `Y = X 0`. -/
theorem exists_bivar_hensel_prep {F : Type*} [Field F] [Infinite F] {m : ℕ}
    {f g h : MvPolynomial (Fin (m + 1)) F} {e : ℕ}
    (hg_deg : 1 ≤ g.totalDegree) (hh0 : h ≠ 0)
    (hrel : IsRelPrime g h) (hfe : f = g ^ e * h) :
    let d := g.totalDegree
    ∃ (α β : Fin m → F) (c : F)
      (G H : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (u₀ : Polynomial F),
      c ≠ 0 ∧
      bivarHomLift α β f = G ^ e * H ∧
      (∀ j > d, G.coeff j = 0) ∧
      G.coeff d = 1 ∧
      (∀ j i, d < i → (G.coeff j).coeff i = 0) ∧
      (∀ j, (G.coeff j).coeff 0 =
        MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F) ((G.coeff j).coeff 0))) ∧
      (∀ j, (H.coeff j).coeff 0 =
        MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F) ((H.coeff j).coeff 0))) ∧
      (∀ j ≥ d, u₀.coeff j = 0) ∧
      (∃ v₀ : Polynomial F,
        u₀ * H.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) +
        v₀ * G.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) = 1) ∧
      MvPolynomial.aeval (affineShiftFwd α β) g =
        MvPolynomial.C c * ∑ j ∈ Finset.range (d + 1),
          (∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)) *
            (MvPolynomial.X 0) ^ j := by
  classical
  intro d
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg_deg
  let evS : MvPolynomial (Fin (m + 1)) F →ₐ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
  obtain ⟨α, hα_prod⟩ := exists_eval_ne_zero
    (mul_ne_zero (exists_shear_top_ne_zero hg0) (exists_shear_top_ne_zero hh0))
  rw [map_mul] at hα_prod
  set c := MvPolynomial.eval α (evS (MvPolynomial.homogeneousComponent g.totalDegree g))
  set ch := MvPolynomial.eval α (evS (MvPolynomial.homogeneousComponent h.totalDegree h))
  obtain ⟨hc_ne, hch_ne⟩ := mul_ne_zero_iff.mp hα_prod
  let g₁ : MvPolynomial (Fin (m + 1)) F := MvPolynomial.C c⁻¹ * shearRingEquiv α g
  let h₁ : MvPolynomial (Fin (m + 1)) F := MvPolynomial.C (c ^ e) * shearRingEquiv α h
  let G₁ := MvPolynomial.finSuccEquiv F m g₁
  let H₁ := MvPolynomial.finSuccEquiv F m h₁
  have hG₁_top_ne : c⁻¹ * c ≠ 0 := by rw [inv_mul_cancel₀ hc_ne]; exact one_ne_zero
  have hH₁_top_ne : c ^ e * ch ≠ 0 := mul_ne_zero (pow_ne_zero e hc_ne) hch_ne
  obtain ⟨hG₁_top', hG₁_natDeg, hG₁_lc'⟩ := finSuccEquiv_scaled_shear_props α (a := c⁻¹) hG₁_top_ne
  obtain ⟨_, _, hH₁_lc⟩ := finSuccEquiv_scaled_shear_props α (a := c ^ e) hH₁_top_ne
  have hG₁_top : G₁.coeff d = 1 := by
    rw [show G₁.coeff d = MvPolynomial.C (c⁻¹ * c) from hG₁_top', inv_mul_cancel₀ hc_ne, map_one]
  have hG₁_lc : G₁.leadingCoeff = MvPolynomial.C 1 := by
    rw [show G₁.leadingCoeff = MvPolynomial.C (c⁻¹ * c) from hG₁_lc', inv_mul_cancel₀ hc_ne]
  have hG₁_monic : G₁.Monic := Polynomial.Monic.def.mpr (by simpa using hG₁_lc)
  have hrel₁ : IsRelPrime G₁ H₁ := fun x hxG hxH ↦ by
    let efs := (MvPolynomial.finSuccEquiv F m).toRingEquiv
    have hxG' : efs.symm x ∣ shearRingEquiv α g :=
      ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc_ne)).map MvPolynomial.C).dvd_mul_left.mp
        (show efs.symm x ∣ g₁ from efs.symm_apply_apply g₁ ▸ map_dvd efs.symm hxG)
    have hxH' : efs.symm x ∣ shearRingEquiv α h :=
      ((isUnit_iff_ne_zero.mpr (pow_ne_zero e hc_ne)).map MvPolynomial.C).dvd_mul_left.mp
        (show efs.symm x ∣ h₁ from efs.symm_apply_apply h₁ ▸ map_dvd efs.symm hxH)
    have hu := hrel (by simpa using map_dvd (shearRingEquiv α).symm hxG')
      (by simpa using map_dvd (shearRingEquiv α).symm hxH')
    simpa using (hu.map (shearRingEquiv α)).map efs
  obtain ⟨β, hGβ_deg, _, vRaw, uRaw, huv⟩ :=
    exists_eval_isCoprime_of_isRelPrime hG₁_lc one_ne_zero hH₁_lc hH₁_top_ne hrel₁
  let G := Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹)) * bivarHomLift α β g
  let H := Polynomial.C (Polynomial.C (MvPolynomial.C (c ^ e))) * bivarHomLift α β h
  have hmap_scaled (a : F) (p : MvPolynomial (Fin (m + 1)) F) :
      (MvPolynomial.finSuccEquiv F m (MvPolynomial.C a * shearRingEquiv α p)).map (homShiftR β) =
        Polynomial.C (Polynomial.C (MvPolynomial.C a)) * bivarHomLift α β p := by
    rw [map_mul, show MvPolynomial.finSuccEquiv F m (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) by simp [MvPolynomial.finSuccEquiv_apply],
      Polynomial.map_mul, Polynomial.map_C,
      show homShiftR β (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) from
        (MvPolynomial.aeval_C _ a).trans rfl, ← bivarHomLift_eq_map_finSuccEquiv]
  have hG_map : G = G₁.map (homShiftR β) := (hmap_scaled c⁻¹ g).symm
  have hH_map : H = H₁.map (homShiftR β) := (hmap_scaled (c ^ e) h).symm
  let G₀ : Polynomial F := G₁.map (MvPolynomial.eval β)
  let H₀ : Polynomial F := H₁.map (MvPolynomial.eval β)
  have hu₀_deg : ∀ j ≥ d, (uRaw %ₘ G₀).coeff j = 0 := fun j hj ↦ by
    have hlt := Polynomial.degree_modByMonic_lt uRaw (hG₁_monic.map (MvPolynomial.eval β))
    rw [Polynomial.degree_eq_natDegree (hG₁_monic.map (MvPolynomial.eval β)).ne_zero,
      hGβ_deg, hG₁_natDeg] at hlt
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))
  have hGY_deg : ∀ j > d, G.coeff j = 0 := fun j hj ↦ by
    simp [G, Polynomial.coeff_C_mul, (coeff_bivarHomLift_eq_zero α β g).1 j hj]
  have hGt_deg : ∀ j i, d < i → (G.coeff j).coeff i = 0 := fun j i hi ↦ by
    simp [G, Polynomial.coeff_C_mul, (coeff_bivarHomLift_eq_zero α β g).2 j i hi]
  refine ⟨α, β, c, G, H, uRaw %ₘ G₀, hc_ne, ?_, hGY_deg,
    by rw [hG_map, Polynomial.coeff_map, hG₁_top, map_one], hGt_deg,
    fun j ↦ hG_map ▸ coeff_zero_map_homShiftR_eq_C β G₁ j,
    fun j ↦ hH_map ▸ coeff_zero_map_homShiftR_eq_C β H₁ j, hu₀_deg,
    ⟨vRaw + (uRaw /ₘ G₀) * H₀, ?_⟩, ?_⟩
  · rw [hfe, map_mul, map_pow]
    dsimp only [G, H]
    calc bivarHomLift α β g ^ e * bivarHomLift α β h
        = ((Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹)) :
            Polynomial (Polynomial (MvPolynomial (Fin m) F))) ^ e *
            Polynomial.C (Polynomial.C (MvPolynomial.C (c ^ e)))) *
            (bivarHomLift α β g ^ e * bivarHomLift α β h) := by
          simp only [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero e hc_ne),
            map_one, one_mul]
      _ = _ := by ring
  · rw [hG_map, hH_map, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
      eval_zero_comp_homShiftR, ← RingHom.comp_assoc,
      show (MvPolynomial.eval (0 : Fin m → F)).comp MvPolynomial.C = RingHom.id F from
        RingHom.ext fun a ↦ MvPolynomial.eval_C a, RingHom.id_comp]
    have hdiv := Polynomial.modByMonic_add_div uRaw G₀
    calc (uRaw %ₘ G₀) * H₀ + (vRaw + (uRaw /ₘ G₀) * H₀) * G₀
        = (uRaw %ₘ G₀ + G₀ * (uRaw /ₘ G₀)) * H₀ + vRaw * G₀ := by ring
      _ = 1 := by rwa [hdiv, add_comm]
  · rw [← eval₂_one_bivarHomLift α β g, ← eval₂_one_eq_double_sum hGY_deg hGt_deg]
    dsimp only [G]
    rw [map_mul, show Polynomial.eval₂RingHom
        ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
        (MvPolynomial.X 0) (Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹))) =
      MvPolynomial.C c⁻¹ by simp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]

/-- Non-degenerate concrete check for `exists_bivar_hensel_prep`:
`g = X₁^2 - X₀` (total degree `2`, not already monic in `X₀`), `h = X₁^2 - X₀ + 1` (non-constant,
relatively prime to `g`), and `f = g^2 * h` over `ℚ`. -/
private example :
    let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
    let h : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1
    ∃ (α β : Fin 1 → ℚ) (c : ℚ)
      (G H : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))) (u₀ v₀ : Polynomial ℚ),
      c ≠ 0 ∧ bivarHomLift α β (g ^ 2 * h) = G ^ 2 * H ∧
      G.coeff 2 = 1 ∧ (∀ j > 2, G.coeff j = 0) ∧
      u₀ * H.map ((MvPolynomial.eval (0 : Fin 1 → ℚ)).comp (Polynomial.evalRingHom 0)) +
        v₀ * G.map ((MvPolynomial.eval (0 : Fin 1 → ℚ)).comp (Polynomial.evalRingHom 0)) = 1 := by
  intro g h
  have hg_deg : g.totalDegree = 2 := by
    refine le_antisymm (by dsimp only [g]; total_degree) ?_
    have hcoeff : g.coeff (Finsupp.single 1 2) = 1 := by
      simp [g, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_X,
        Finsupp.single_eq_single_iff]
    have hmem : Finsupp.single 1 2 ∈ g.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ one_ne_zero)
    simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
  have hh0 : h ≠ 0 := fun h0 ↦ by
    have := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) h0
    simp [h] at this
  have hrel : IsRelPrime g h := IsCoprime.isRelPrime ⟨-1, 1, by dsimp only [g, h]; ring⟩
  obtain ⟨α, β, c, G, H, u₀, hc, hfac, hgt, htop, _, _, _, _, ⟨v₀, hbez⟩, _⟩ :=
    exists_bivar_hensel_prep (f := g ^ 2 * h) (e := 2) (by omega : 1 ≤ g.totalDegree) hh0 hrel rfl
  exact ⟨α, β, c, G, H, u₀, v₀, hc, hfac, hg_deg ▸ htop, hg_deg ▸ hgt, hbez⟩

end Cslib.Circuits.Arithmetic
