/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi

import Mathlib.Tactic.Ring

/-!
# Algebraic Closure and Extension Descent for Border Circuits

This module develops reusable algebraic closure properties for border approximation
(`Approximates`), heterogeneous composition of unbounded-fan-in formulas (`SPFormula`) into
`ComputedWithin`, and finite-extension coordinate descent for arithmetic circuits over Laurent
series inside `namespace Cslib.Circuits.Arithmetic`.

## Main definitions

* `Cslib.Circuits.Arithmetic.mapLaurentLinear`: coefficientwise application of an
  `F`-linear map `E →ₗ[F] F` to Laurent series `E⸨X⸩ →ₗ[F] F⸨X⸩`.
* `Cslib.Circuits.Arithmetic.mapMvLinear`: coefficientwise application of an `F`-linear map
  to multivariate polynomials `MvPolynomial (Fin n) A → MvPolynomial (Fin n) B`.

## Main results

* `Cslib.Circuits.Arithmetic.approximates_C_scalar`,
  `Cslib.Circuits.Arithmetic.approximates_add`,
  `Cslib.Circuits.Arithmetic.approximates_mul`,
  `Cslib.Circuits.Arithmetic.approximates_sum`,
  `Cslib.Circuits.Arithmetic.approximates_prod`,
  `Cslib.Circuits.Arithmetic.approximates_aeval_map_C`,
  `Cslib.Circuits.Arithmetic.approximates_rename`,
  `Cslib.Circuits.Arithmetic.approximates_scale`: closure of border approximation under ring
  operations, polynomial composition, renaming, and scalar rescaling.
* `Cslib.Circuits.Arithmetic.computedWithin_aeval_spFormula`: node bound for evaluating an
  `SPFormula` on polynomials computed within `S` nodes.
* `Cslib.Circuits.Arithmetic.mapLaurentLinear_mul_basis`,
  `Cslib.Circuits.Arithmetic.mapMvLinear_mul_laurent`,
  `Cslib.Circuits.Arithmetic.approximates_mapMvLinear`,
  `Cslib.Circuits.Arithmetic.computedWithin_coord_descent`: basis-coordinate multiplication laws,
  coordinate projection of border approximation, and `ComputedWithin` descent across a finite field
  extension.

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Circuits
open scoped LaurentSeries

section ApproximatesClosure

private theorem ordGe_map_C {K : Type*} [CommRing K] {σ : Type*} (P : MvPolynomial σ K) :
    OrdGe 0 (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P) := fun d i hi => by
  rw [MvPolynomial.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single,
    ite_eq_right (ne_of_lt hi)]

private theorem approximates_iff_ordGe_sub {K : Type*} [CommRing K] {σ : Type*}
    {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K} :
    Approximates Q P ↔ OrdGe 1 (Q - MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P) := by
  constructor
  · intro h d i hi
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, HahnSeries.coeff_sub, MvPolynomial.coeff_map,
      HahnSeries.C_apply, HahnSeries.coeff_single, h d i (by omega)]
    split_ifs <;> simp
  · intro h d i hi
    have h0 := h d i (by omega)
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, HahnSeries.coeff_sub, MvPolynomial.coeff_map,
      HahnSeries.C_apply, HahnSeries.coeff_single] at h0
    split_ifs at h0 ⊢ <;> exact sub_eq_zero.mp h0

/-- A scalar constant over `K⸨X⸩` approximates the corresponding constant polynomial over `K`. -/
theorem approximates_C_scalar {K : Type*} [CommRing K] {σ : Type*} (c : K) :
    Approximates (MvPolynomial.C (HahnSeries.C c) : MvPolynomial σ K⸨X⸩) (MvPolynomial.C c) := by
  simpa only [MvPolynomial.map_C] using approximates_map_C (MvPolynomial.C c : MvPolynomial σ K)

/-- Border approximation is closed under addition. -/
theorem approximates_add {K : Type*} [CommRing K] {σ : Type*}
    {Q₁ Q₂ : MvPolynomial σ K⸨X⸩} {P₁ P₂ : MvPolynomial σ K}
    (h₁ : Approximates Q₁ P₁) (h₂ : Approximates Q₂ P₂) :
    Approximates (Q₁ + Q₂) (P₁ + P₂) := by
  rw [approximates_iff_ordGe_sub] at h₁ h₂ ⊢
  set M₁ := MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P₁
  set M₂ := MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P₂
  rw [map_add, show Q₁ + Q₂ - (M₁ + M₂) = (Q₁ - M₁) + (Q₂ - M₂) by ring]
  exact h₁.add h₂

/-- Border approximation is closed under multiplication. -/
theorem approximates_mul {K : Type*} [CommRing K] {σ : Type*}
    {Q₁ Q₂ : MvPolynomial σ K⸨X⸩} {P₁ P₂ : MvPolynomial σ K}
    (h₁ : Approximates Q₁ P₁) (h₂ : Approximates Q₂ P₂) :
    Approximates (Q₁ * Q₂) (P₁ * P₂) := by
  rw [approximates_iff_ordGe_sub] at h₁ h₂ ⊢
  set M₁ := MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P₁
  set M₂ := MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P₂
  have hsplit : Q₁ * Q₂ - MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (P₁ * P₂) =
      (Q₁ - M₁) * M₂ + M₁ * (Q₂ - M₂) + (Q₁ - M₁) * (Q₂ - M₂) := by
    rw [map_mul]
    ring
  rw [hsplit]
  have h1 := (h₁.mul (ordGe_map_C P₂)).mono (by omega : (1 : ℤ) ≤ 1 + 0)
  have h2 := ((ordGe_map_C P₁).mul h₂).mono (by omega : (1 : ℤ) ≤ 0 + 1)
  have h3 := (h₁.mul h₂).mono (by omega : (1 : ℤ) ≤ 1 + 1)
  exact (h1.add h2).add h3

/-- Border approximation is closed under finite sums. -/
theorem approximates_sum {K : Type*} [CommRing K] {σ ι : Type*} (s : Finset ι)
    {Q : ι → MvPolynomial σ K⸨X⸩} {P : ι → MvPolynomial σ K}
    (h : ∀ i ∈ s, Approximates (Q i) (P i)) :
    Approximates (∑ i ∈ s, Q i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approximates_C_scalar (σ := σ) (0 : K)
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact approximates_add (h a (mem_insert_self a s))
      (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Border approximation is closed under finite products. -/
theorem approximates_prod {K : Type*} [CommRing K] {σ ι : Type*} (s : Finset ι)
    {Q : ι → MvPolynomial σ K⸨X⸩} {P : ι → MvPolynomial σ K}
    (h : ∀ i ∈ s, Approximates (Q i) (P i)) :
    Approximates (∏ i ∈ s, Q i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approximates_C_scalar (σ := σ) (1 : K)
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact approximates_mul (h a (mem_insert_self a s))
      (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Border approximation is closed under polynomial composition (`aeval`). -/
theorem approximates_aeval_map_C {K : Type*} [CommRing K] {σ τ : Type*}
    {Q_in : τ → MvPolynomial σ K⸨X⸩} {P_in : τ → MvPolynomial σ K}
    (h : ∀ i, Approximates (Q_in i) (P_in i)) (T : MvPolynomial τ K) :
    Approximates (aeval Q_in (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) T))
      (aeval P_in T) := by
  induction T using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, aeval_C, aeval_C]
    exact approximates_C_scalar c
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact approximates_add hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, aeval_X, map_mul, aeval_X]
    exact approximates_mul hp (h i)

/-- Border approximation is closed under variable renaming. -/
theorem approximates_rename {K : Type*} [CommRing K] {σ τ : Type*}
    (f : σ → τ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K} (h : Approximates Q P) :
    Approximates (MvPolynomial.rename f Q) (MvPolynomial.rename f P) := by
  rw [approximates_iff_ordGe_sub] at h ⊢
  rw [map_rename, ← map_sub]
  classical
  set U := Q - MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P
  have hU : OrdGe 1 U := h
  rw [U.as_sum, map_sum]
  refine Finset.sum_induction _ (OrdGe 1) (fun _ _ => OrdGe.add)
    (fun d i _ => by simp) fun e _ => ?_
  rw [rename_monomial]
  intro d i hi
  rw [coeff_monomial]
  split_ifs
  · exact hU e i hi
  · rfl

/-- Border approximation is closed under uniform scalar rescaling `X i ↦ C c * X i`. -/
theorem approximates_scale {K : Type*} [CommRing K] {n : ℕ} (c : K)
    {Q : MvPolynomial (Fin n) K⸨X⸩} {P : MvPolynomial (Fin n) K} (h : Approximates Q P) :
    Approximates (aeval (fun i : Fin n => MvPolynomial.C (HahnSeries.C c) * X i) Q)
      (aeval (fun i : Fin n => MvPolynomial.C c * X i) P) := by
  have haff : ∀ i : Fin n,
      MvPolynomial.C (HahnSeries.C c) * (X i : MvPolynomial (Fin n) K⸨X⸩) =
        MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (MvPolynomial.C c * X i) := fun i => by simp
  simp_rw [haff]
  rw [approximates_iff_ordGe_sub] at h ⊢
  classical
  set ρ : Fin n → MvPolynomial (Fin n) K := fun i => MvPolynomial.C c * X i
  have hcomm : ∀ T : MvPolynomial (Fin n) K,
      MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (aeval ρ T) =
      aeval (fun i => MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (ρ i))
        (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) T) := by
    intro T
    induction T using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, aeval_X, aeval_X, hp]
  have hsub : aeval (fun i => MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (ρ i)) Q -
      MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (aeval ρ P) =
      aeval (fun i => MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (ρ i))
        (Q - MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P) := by
    rw [map_sub, hcomm P]
  rw [hsub]
  set U := Q - MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) P
  have hU : OrdGe 1 U := h
  rw [U.as_sum, map_sum]
  refine Finset.sum_induction _ (OrdGe 1) (fun _ _ => OrdGe.add)
    (fun d i _ => by simp) fun e _ => ?_
  rw [← mul_one (U.coeff e), ← C_mul_monomial, map_mul, aeval_C, algebraMap_eq]
  have hordC : OrdGe 1 (MvPolynomial.C (U.coeff e) : MvPolynomial (Fin n) K⸨X⸩) := fun d i hi => by
    rw [coeff_C]
    split_ifs
    · exact hU e i hi
    · rfl
  have hmon : aeval (fun i => MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (ρ i))
      (monomial e (1 : K⸨X⸩)) =
      MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (aeval ρ (monomial e (1 : K))) := by
    rw [aeval_monomial, aeval_monomial, map_one, map_one, one_mul, one_mul, map_finsuppProd]
    simp only [map_pow]
  rw [hmon]
  exact (hordC.mul (ordGe_map_C _)).mono (by omega : (1 : ℤ) ≤ 1 + 0)

private theorem computedWithin_sum_hetero {K : Type*} [CommRing K] {σ ι : Type*}
    (A : Finset ι) {f : ι → MvPolynomial σ K} {cost : ι → ℕ}
    (h : ∀ i ∈ A, ComputedWithin (f i) (cost i)) :
    ComputedWithin (∑ i ∈ A, f i) ((∑ i ∈ A, (cost i + 1)) + 1) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using computedWithin_C (σ := σ) (0 : K)
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact ((h a (mem_insert_self a s)).add
      (ih fun b hb => h b (mem_insert_of_mem hb))).mono (by omega)

private theorem computedWithin_prod_hetero {K : Type*} [CommRing K] {σ ι : Type*}
    (A : Finset ι) {f : ι → MvPolynomial σ K} {cost : ι → ℕ}
    (h : ∀ i ∈ A, ComputedWithin (f i) (cost i)) :
    ComputedWithin (∏ i ∈ A, f i) ((∑ i ∈ A, (cost i + 1)) + 1) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using computedWithin_C (σ := σ) (1 : K)
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact ((h a (mem_insert_self a s)).mul
      (ih fun b hb => h b (mem_insert_of_mem hb))).mono (by omega)

/-- Evaluating an `SPFormula` on polynomials computed within `S` nodes over `L` (with scalar
constants mapped via `φ : K →+* L`) costs at most `5 * F_sp.nodeCount * (S + 1) - 3` nodes. -/
theorem computedWithin_aeval_spFormula {K L : Type*} [CommRing K] [CommRing L]
    {M N S : ℕ} (φ : K →+* L) (F_sp : SPFormula K M) (P : Fin M → MvPolynomial (Fin N) L)
    (hP : ∀ i, ComputedWithin (P i) S) :
    ComputedWithin (aeval P (MvPolynomial.map φ F_sp.polynomial))
      (5 * F_sp.nodeCount * (S + 1) - 3) := by
  induction F_sp with
  | input i =>
    have hnc : (Formula.input i : SPFormula K M).nodeCount = 1 := rfl
    rw [hnc]
    simpa [SPFormula.polynomial] using (hP i).mono (by omega)
  | gate op args ih =>
    cases op with
    | const c =>
      have hnc : (Formula.gate (σ := sigmaPiSignature K) (.const c) args).nodeCount = 1 := by
        rw [Formula.nodeCount_gate]
        rfl
      rw [hnc]
      simpa [SPFormula.polynomial, Formula.eval_gate, sigmaPiInterpretationWith] using
        (computedWithin_C (σ := Fin N) (φ c)).mono (by omega)
    | add r c =>
      have hnc : (Formula.gate (σ := sigmaPiSignature K) (.add r c) args).nodeCount =
          (∑ j : Fin r, (args j).nodeCount) + 1 := by
        rw [Formula.nodeCount_gate]
      have hpoly : aeval P (MvPolynomial.map φ
          (SPFormula.polynomial (Formula.gate (σ := sigmaPiSignature K) (.add r c) args))) =
          ∑ j : Fin r, MvPolynomial.C (φ (c j)) *
            aeval P (MvPolynomial.map φ (SPFormula.polynomial (args j))) := by
        simp [SPFormula.polynomial, Formula.eval_gate, sigmaPiInterpretationWith, map_sum, map_mul]
      rw [hnc, hpoly]
      have hterm (j : Fin r) :
          ComputedWithin (MvPolynomial.C (φ (c j)) *
              aeval P (MvPolynomial.map φ (SPFormula.polynomial (args j))))
            (5 * (args j).nodeCount * (S + 1) - 1) := by
        have hpos : 1 ≤ (args j).nodeCount := Formula.nodeCount_pos (args j)
        have hge : 5 ≤ 5 * (args j).nodeCount * (S + 1) := by nlinarith
        exact ((computedWithin_C (φ (c j))).mul (ih j)).mono (by omega)
      refine (computedWithin_sum_hetero univ (fun j _ => hterm j)).mono ?_
      have hsum_eq : ∑ j : Fin r, (5 * (args j).nodeCount * (S + 1) - 1 + 1) =
          5 * (∑ j : Fin r, (args j).nodeCount) * (S + 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun j _ => ?_
        have hpos : 1 ≤ (args j).nodeCount := Formula.nodeCount_pos (args j)
        have hge : 5 ≤ 5 * (args j).nodeCount * (S + 1) := by nlinarith
        omega
      rw [hsum_eq]
      have h5 : 5 * (∑ j : Fin r, (args j).nodeCount + 1) * (S + 1) =
          (5 * ∑ j : Fin r, (args j).nodeCount) * (S + 1) + 5 * (S + 1) := by ring
      omega
    | mul r =>
      have hnc : (Formula.gate (σ := sigmaPiSignature K) (.mul r) args).nodeCount =
          (∑ j : Fin r, (args j).nodeCount) + 1 := by
        rw [Formula.nodeCount_gate]
      have hpoly : aeval P (MvPolynomial.map φ
          (SPFormula.polynomial (Formula.gate (σ := sigmaPiSignature K) (.mul r) args))) =
          ∏ j : Fin r, aeval P (MvPolynomial.map φ (SPFormula.polynomial (args j))) := by
        simp [SPFormula.polynomial, Formula.eval_gate, sigmaPiInterpretationWith, map_prod]
      rw [hnc, hpoly]
      refine (computedWithin_prod_hetero univ (fun j _ => ih j)).mono ?_
      have hsum_le : ∑ j : Fin r, (5 * (args j).nodeCount * (S + 1) - 3 + 1) ≤
          5 * (∑ j : Fin r, (args j).nodeCount) * (S + 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_le_sum fun j _ => ?_
        have hpos : 1 ≤ (args j).nodeCount := Formula.nodeCount_pos (args j)
        have hge : 5 ≤ 5 * (args j).nodeCount * (S + 1) := by nlinarith
        omega
      have h5 : 5 * (∑ j : Fin r, (args j).nodeCount + 1) * (S + 1) =
          (5 * ∑ j : Fin r, (args j).nodeCount) * (S + 1) + 5 * (S + 1) := by ring
      change (∑ j : Fin r, (5 * (args j).nodeCount * (S + 1) - 3 + 1)) + 1 ≤ _
      omega

end ApproximatesClosure

section ExtensionDescent

/-- Coefficientwise application of an `F`-linear map `E →ₗ[F] F` on Laurent series. -/
@[expose] noncomputable def mapLaurentLinear {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E →ₗ[F] F) : E⸨X⸩ →ₗ[F] F⸨X⸩ where
  toFun a :=
    { coeff := fun i => f (a.coeff i)
      isPWO_support' := a.isPWO_support'.mono fun i hi h0 => hi (by simp [h0]) }
  map_add' a b := by
    ext i
    simp
  map_smul' c a := by
    ext i
    simp

@[simp]
theorem coeff_mapLaurentLinear {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E →ₗ[F] F) (a : E⸨X⸩) (i : ℤ) :
    (mapLaurentLinear f a).coeff i = f (a.coeff i) := rfl

/-- Bilinear expansion of `mapLaurentLinear (B.coord c) (a * b)` along an `F`-basis `B` of `E`. -/
theorem mapLaurentLinear_mul_basis {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (B : Module.Basis (Fin m) F E) (c : Fin m) (a b : E⸨X⸩) :
    mapLaurentLinear (B.coord c) (a * b) =
      ∑ i : Fin m, ∑ j : Fin m,
        HahnSeries.C (B.coord c (B i * B j)) *
          (mapLaurentLinear (B.coord i) a * mapLaurentLinear (B.coord j) b) := by
  classical
  ext k
  rw [coeff_mapLaurentLinear, HahnSeries.coeff_mul, map_sum, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_sum]
  have hinner (i j : Fin m) :
      (HahnSeries.C (B.coord c (B i * B j)) *
        (mapLaurentLinear (B.coord i) a * mapLaurentLinear (B.coord j) b)).coeff k =
      ∑ pq ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support k,
        B.coord c (B i * B j) * (B.coord i (a.coeff pq.1) * B.coord j (b.coeff pq.2)) := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_mul,
      Finset.mul_sum]
    refine Finset.sum_subset ?_ ?_
    · intro pq hpq
      have h1 := Finset.mem_antidiagonal.mp hpq
      refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, h1.2.2⟩
      · intro h0
        exact h1.1 (by simp [mapLaurentLinear, h0])
      · intro h0
        exact h1.2.1 (by simp [mapLaurentLinear, h0])
    · intro pq hpq hnot
      have h1 := Finset.mem_antidiagonal.mp hpq
      have hzero : B.coord i (a.coeff pq.1) = 0 ∨ B.coord j (b.coeff pq.2) = 0 := by
        by_contra hne
        push Not at hne
        exact hnot (Finset.mem_antidiagonal.mpr ⟨hne.1, hne.2, h1.2.2⟩)
      rcases hzero with h0 | h0 <;> simp [h0]
  simp_rw [hinner]
  symm
  calc ∑ i : Fin m, ∑ j : Fin m,
          ∑ pq ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support k,
            B.coord c (B i * B j) * (B.coord i (a.coeff pq.1) * B.coord j (b.coeff pq.2))
      = ∑ i : Fin m, ∑ pq ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support k,
          ∑ j : Fin m,
            B.coord c (B i * B j) * (B.coord i (a.coeff pq.1) * B.coord j (b.coeff pq.2)) :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ pq ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support k,
          ∑ i : Fin m, ∑ j : Fin m,
            B.coord c (B i * B j) * (B.coord i (a.coeff pq.1) * B.coord j (b.coeff pq.2)) :=
        Finset.sum_comm
    _ = ∑ pq ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support k,
          B.coord c (a.coeff pq.1 * b.coeff pq.2) := ?_
  symm
  refine sum_congr rfl fun pq _ => ?_
  have hrepr : a.coeff pq.1 * b.coeff pq.2 =
      ∑ i : Fin m, ∑ j : Fin m,
        (B.coord i (a.coeff pq.1) • B i) * (B.coord j (b.coeff pq.2) • B j) := by
    conv_lhs => rw [← B.sum_repr (a.coeff pq.1), ← B.sum_repr (b.coeff pq.2)]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hrepr, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

/-- Coefficientwise application of an `F`-linear map on `MvPolynomial (Fin n)`. -/
@[expose] noncomputable def mapMvLinear {F A B : Type*} [Semiring F] [CommSemiring A]
    [CommSemiring B] [Module F A] [Module F B] {n : ℕ} (f : A →ₗ[F] B)
    (Q : MvPolynomial (Fin n) A) : MvPolynomial (Fin n) B :=
  ∑ e ∈ Q.support, MvPolynomial.monomial e (f (Q.coeff e))

@[simp]
theorem coeff_mapMvLinear {F A B : Type*} [Semiring F] [CommSemiring A] [CommSemiring B]
    [Module F A] [Module F B] {n : ℕ} (f : A →ₗ[F] B) (Q : MvPolynomial (Fin n) A)
    (e : Fin n →₀ ℕ) : (mapMvLinear f Q).coeff e = f (Q.coeff e) := by
  classical
  rw [mapMvLinear, MvPolynomial.coeff_sum]
  by_cases he : e ∈ Q.support
  · rw [Finset.sum_eq_single e
      (fun d _ hde => by rw [coeff_monomial, ite_eq_right hde])
      (fun h => False.elim (h he)), coeff_monomial, ite_eq_left rfl]
  · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    exact Finset.sum_eq_zero fun d hd => by
      rw [coeff_monomial, ite_eq_right (fun (h : d = e) => he (h ▸ hd))]

private theorem mapMvLinear_add {F A B : Type*} [Semiring F] [CommSemiring A] [CommSemiring B]
    [Module F A] [Module F B] {n : ℕ} (f : A →ₗ[F] B) (P Q : MvPolynomial (Fin n) A) :
    mapMvLinear f (P + Q) = mapMvLinear f P + mapMvLinear f Q := by
  ext e
  simp [coeff_mapMvLinear, AddMonoidAlgebra.coeff_add, map_add]

private theorem mapMvLinear_C {F A B : Type*} [Semiring F] [CommSemiring A] [CommSemiring B]
    [Module F A] [Module F B] {n : ℕ} (f : A →ₗ[F] B) (a : A) :
    mapMvLinear f (MvPolynomial.C a : MvPolynomial (Fin n) A) = MvPolynomial.C (f a) := by
  ext e
  rw [coeff_mapMvLinear, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem mapMvLinear_X {F A B : Type*} [Semiring F] [CommSemiring A] [CommSemiring B]
    [Module F A] [Module F B] {n : ℕ} (f : A →ₗ[F] B) (i : Fin n) :
    mapMvLinear f (MvPolynomial.X i : MvPolynomial (Fin n) A) = MvPolynomial.C (f 1) * X i := by
  ext e
  rw [coeff_mapMvLinear, coeff_C_mul, coeff_X, coeff_X]
  split_ifs <;> simp

/-- Bilinear expansion of `mapMvLinear (mapLaurentLinear (B.coord c)) (P * Q)` along an `F`-basis
`B` of `E`. -/
theorem mapMvLinear_mul_laurent {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n : ℕ} (B : Module.Basis (Fin m) F E) (c : Fin m)
    (P Q : MvPolynomial (Fin n) E⸨X⸩) :
    mapMvLinear (mapLaurentLinear (B.coord c)) (P * Q) =
      ∑ i : Fin m, ∑ j : Fin m,
        MvPolynomial.C (HahnSeries.C (B.coord c (B i * B j))) *
          (mapMvLinear (mapLaurentLinear (B.coord i)) P *
            mapMvLinear (mapLaurentLinear (B.coord j)) Q) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coeff_mapMvLinear, MvPolynomial.coeff_mul, map_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul, Finset.mul_sum,
    coeff_mapMvLinear]
  symm
  calc ∑ i : Fin m, ∑ j : Fin m,
          ∑ pq ∈ HasAntidiagonal.antidiagonal e,
            HahnSeries.C (B.coord c (B i * B j)) *
              ((mapLaurentLinear (B.coord i) (P.coeff pq.1)) *
                (mapLaurentLinear (B.coord j) (Q.coeff pq.2)))
      = ∑ i : Fin m, ∑ pq ∈ HasAntidiagonal.antidiagonal e,
          ∑ j : Fin m,
            HahnSeries.C (B.coord c (B i * B j)) *
              ((mapLaurentLinear (B.coord i) (P.coeff pq.1)) *
                (mapLaurentLinear (B.coord j) (Q.coeff pq.2))) :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ pq ∈ HasAntidiagonal.antidiagonal e,
          ∑ i : Fin m, ∑ j : Fin m,
            HahnSeries.C (B.coord c (B i * B j)) *
              ((mapLaurentLinear (B.coord i) (P.coeff pq.1)) *
                (mapLaurentLinear (B.coord j) (Q.coeff pq.2))) :=
        Finset.sum_comm
    _ = ∑ pq ∈ HasAntidiagonal.antidiagonal e,
          mapLaurentLinear (B.coord c) (P.coeff pq.1 * Q.coeff pq.2) := ?_
  refine sum_congr rfl fun pq _ => ?_
  exact (mapLaurentLinear_mul_basis B c (P.coeff pq.1) (Q.coeff pq.2)).symm

/-- Coefficientwise linear projection preserves border approximation (`Approximates`). -/
theorem approximates_mapMvLinear {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (f : E →ₗ[F] F) {Q : MvPolynomial (Fin n) E⸨X⸩} {P : MvPolynomial (Fin n) E}
    (h : Approximates Q P) :
    Approximates (mapMvLinear (mapLaurentLinear f) Q) (mapMvLinear f P) := by
  intro d i hi
  rw [coeff_mapMvLinear, coeff_mapLaurentLinear, h d i hi, coeff_mapMvLinear]
  split_ifs <;> simp

/-- Circuit descent from `E⸨X⸩` to `F⸨X⸩` along an `F`-basis of `E`. -/
theorem computedWithin_coord_descent {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n S : ℕ} (B : Module.Basis (Fin m) F E) {Q : MvPolynomial (Fin n) E⸨X⸩}
    (hQ : ComputedWithin Q S) (j₀ : Fin m) :
    ComputedWithin (mapMvLinear (mapLaurentLinear (B.coord j₀)) Q)
      (n + S * (m * (4 * m ^ 2 + 2))) := by
  classical
  obtain ⟨l, hl_steps, k₀, hk₀_lt, hk₀_eq⟩ := hQ.exists_steps
  let U := MvPolynomial (Fin n) F⸨X⸩
  let I : Interpretation (arithSignature F⸨X⸩) U := arithInterpretationWith F⸨X⸩ MvPolynomial.C
  let coordFn (k : ℕ) (j : Fin m) : (Fin n → U) → U :=
    fun z => aeval z (mapMvLinear (mapLaurentLinear (B.coord j)) (l k))
  let targets (t : ℕ) : Set ((Fin n → U) → U) := { f | ∃ k < t, ∃ j : Fin m, f = coordFn k j }
  have hadd_syn {s : Set ((Fin n → U) → U)} {f g : (Fin n → U) → U} {a b : ℕ}
      (hf : Synthesis I s {f} a) (hg : Synthesis I s {g} b) :=
    Synthesis.combine hf hg (Synthesis.arith_add (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hmul_syn {s : Set ((Fin n → U) → U)} {f g : (Fin n → U) → U} {a b : ℕ}
      (hf : Synthesis I s {f} a) (hg : Synthesis I s {g} b) :=
    Synthesis.combine hf hg (Synthesis.arith_mul (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hconst_syn (s : Set ((Fin n → U) → U)) (c : F⸨X⸩) :=
    Synthesis.arith_const (R := U) (constant := MvPolynomial.C) (s := s) c
  have hstep : ∀ t ≤ S, Synthesis I (inputs n) (targets t) (t * (m * (4 * m ^ 2 + 2))) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hemp : targets 0 = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨k, hk, _⟩ => Nat.not_lt_zero k hk
      rw [hemp, zero_mul]
      exact Synthesis.of_subset (Set.empty_subset _)
    | succ t ih =>
      intro htS
      have hsub : targets (t + 1) ⊆ targets t ∪ Set.range (coordFn t) := by
        rintro f ⟨k, hk, j, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, j, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      have hlayer : Synthesis I (inputs n ∪ targets t) (Set.range (coordFn t))
          (m * (4 * m ^ 2 + 2)) := by
        refine (Synthesis.family (coordFn t) (fun _ => 4 * m ^ 2 + 2) fun j => ?_).mono
          le_rfl le_rfl (by simp)
        rcases hl_steps t (Nat.lt_of_succ_le htS) with
          ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i₁, hi₁, i₂, hi₂, hadd⟩ | ⟨i₁, hi₁, i₂, hi₂, hmul⟩
        · have hone : mapLaurentLinear (B.coord j) 1 = HahnSeries.C (B.coord j 1) := by
            ext r
            rw [coeff_mapLaurentLinear, HahnSeries.coeff_one, HahnSeries.C_apply,
              HahnSeries.coeff_single]
            split_ifs <;> simp
          have heq : coordFn t j = fun z => MvPolynomial.C (HahnSeries.C (B.coord j 1)) * z i :=
            funext fun z => by simp [coordFn, U, hi, mapMvLinear_X, hone, algebraMap_eq]
          rw [heq]
          exact (hmul_syn (hconst_syn _ _)
            (Synthesis.of_mem (Or.inl (Set.mem_range_self i)))).mono le_rfl le_rfl (by omega)
        · have heq : coordFn t j = fun _ => MvPolynomial.C (mapLaurentLinear (B.coord j) a) :=
            funext fun z => by simp [coordFn, U, ha, mapMvLinear_C, algebraMap_eq]
          rw [heq]
          exact (hconst_syn _ _).mono le_rfl le_rfl (by omega)
        · have heq : coordFn t j = fun z => coordFn i₁ j z + coordFn i₂ j z :=
            funext fun z => by simp [coordFn, hadd, mapMvLinear_add]
          rw [heq]
          exact (hadd_syn (Synthesis.of_mem (Or.inr ⟨i₁, hi₁, j, rfl⟩))
            (Synthesis.of_mem (Or.inr ⟨i₂, hi₂, j, rfl⟩))).mono le_rfl le_rfl (by omega)
        · let term (ab : Fin m × Fin m) : (Fin n → U) → U := fun z =>
            MvPolynomial.C (HahnSeries.C (B.coord j (B ab.1 * B ab.2))) *
              (coordFn i₁ ab.1 z * coordFn i₂ ab.2 z)
          have heq : coordFn t j = fun z => ∑ ab : Fin m × Fin m, term ab z :=
            funext fun z => by
              simp only [coordFn, hmul, mapMvLinear_mul_laurent B j, map_sum, map_mul, aeval_C,
                Fintype.sum_prod_type, term]
              rfl
          have hterm (ab : Fin m × Fin m) : Synthesis I (inputs n ∪ targets t) {term ab} 3 :=
            (hmul_syn (hconst_syn _ _)
              (hmul_syn (Synthesis.of_mem (Or.inr ⟨i₁, hi₁, ab.1, rfl⟩))
                (Synthesis.of_mem (Or.inr ⟨i₂, hi₂, ab.2, rfl⟩)))).mono le_rfl le_rfl (by omega)
          have hsum_finset : ∀ s : Finset (Fin m × Fin m),
              Synthesis I (inputs n ∪ targets t) {fun z => ∑ ab ∈ s, term ab z} (4 * #s + 1) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using hconst_syn (inputs n ∪ targets t) (0 : F⸨X⸩)
            | insert ab s hab ih =>
              rw [show (fun z => ∑ x ∈ insert ab s, term x z) =
                  fun z => term ab z + ∑ x ∈ s, term x z from
                funext fun z => Finset.sum_insert hab, Finset.card_insert_of_notMem hab]
              exact (hadd_syn (hterm ab) ih).mono le_rfl le_rfl (by omega)
          rw [heq]
          exact (hsum_finset univ).mono le_rfl le_rfl (by
            simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
            ring_nf
            omega)
      exact ((ih (Nat.le_of_succ_le htS)).comp hlayer).mono le_rfl hsub (by
        ring_nf
        omega)
  have hS := (hstep S le_rfl).mono le_rfl
    (Set.singleton_subset_iff.mpr ⟨k₀, hk₀_lt, j₀, rfl⟩) le_rfl
  obtain ⟨c, hc_comp, hc_size⟩ := hS.exists_circuit
  refine ⟨n, id, c, Nat.add_le_add_left hc_size n, ?_⟩
  rw [rename_id, AlgHom.id_apply, Circuit.polynomial, hc_comp X]
  change aeval (X : Fin n → U) (mapMvLinear (mapLaurentLinear (B.coord j₀)) (l k₀)) = _
  rw [hk₀_eq, aeval_X_left_apply]

end ExtensionDescent

section SanityChecks

private example (Q₁ Q₂ : MvPolynomial (Fin 2) ℚ⸨X⸩) (P₁ P₂ : MvPolynomial (Fin 2) ℚ)
    (h₁ : Approximates Q₁ P₁) (h₂ : Approximates Q₂ P₂) :
    Approximates (Q₁ * Q₂ + MvPolynomial.C (HahnSeries.C (3 : ℚ)))
      (P₁ * P₂ + MvPolynomial.C 3) :=
  approximates_add (approximates_mul h₁ h₂) (approximates_C_scalar 3)

private example {E : Type*} [Field E] [Algebra ℚ E] {m n S : ℕ} (B : Module.Basis (Fin m) ℚ E)
    {Q : MvPolynomial (Fin n) E⸨X⸩} {P : MvPolynomial (Fin n) E}
    (hQ : ComputedWithin Q S) (hA : Approximates Q P) (j₀ : Fin m) :
    ComputedWithin (mapMvLinear (mapLaurentLinear (B.coord j₀)) Q)
        (n + S * (m * (4 * m ^ 2 + 2))) ∧
      Approximates (mapMvLinear (mapLaurentLinear (B.coord j₀)) Q)
        (mapMvLinear (B.coord j₀) P) :=
  ⟨computedWithin_coord_descent B hQ j₀, approximates_mapMvLinear (B.coord j₀) hA⟩

end SanityChecks

end Cslib.Circuits.Arithmetic
