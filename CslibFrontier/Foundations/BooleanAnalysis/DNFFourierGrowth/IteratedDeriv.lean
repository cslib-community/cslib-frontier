/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BiasedFourier
public import CslibFrontier.Foundations.BooleanAnalysis.DNFWidth
public import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
public import CslibFrontier.Foundations.BooleanAnalysis.FourierLevelL1
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated discrete derivatives and DNF one-step recurrence

This module introduces the uniform and `p`-biased iterated discrete derivative operators
(`Cslib.BitString.iteratedDeriv`, `Cslib.BitString.biasedIteratedDeriv`), the `k`-th order total
influence `Λ_k` (`Cslib.BitString.orderTotalInfluence`,
`Cslib.BitString.biasedOrderTotalInfluence`),
and its generating function `Φ(g; z)` (`Cslib.BitString.derivGenFun`,
`Cslib.BitString.biasedDerivGenFun`), together with syntactic DNF coordinate restriction
(`Cslib.BitString.dnfRestrict`).

It proves the master one-step term-deletion recurrence (Theorem 1) in both uniform and `p`-biased
forms, bypassing random restrictions and Håstad's Switching Lemma.

## Main definitions

* `Cslib.BitString.biasedIteratedDeriv`, `Cslib.BitString.iteratedDeriv`: the `p`-biased and
  uniform iterated discrete derivatives `D_S^{(p)} g` and `D_S g`.
* `Cslib.BitString.biasedFourierLevelL1`: the `p`-biased level-`k` Fourier `ℓ₁` weight.
* `Cslib.BitString.biasedOrderTotalInfluence`, `Cslib.BitString.orderTotalInfluence`: the `k`-th
  order total influence `Λ_k^{(p)}(g)` and `Λ_k(g)`.
* `Cslib.BitString.biasedDerivGenFun`, `Cslib.BitString.derivGenFun`: the generating functions
  `Φ_p(g; z)` and `Φ(g; z)`.
* `Cslib.BitString.termVars`, `Cslib.BitString.dnfRestrict`, `Cslib.BitString.DNF.IsMonotone`:
  variable sets, syntactic coordinate restriction, and monotonicity for `DNF` formulas.

## Main results

* `Cslib.BitString.fourierLevelL1_le_orderTotalInfluence`,
  `Cslib.BitString.biasedFourierLevelL1_le_biasedOrderTotalInfluence`: `L_{1,k} ≤ Λ_k`.
* `Cslib.BitString.orderTotalInfluence_subcube_mul_le`,
  `Cslib.BitString.derivGenFun_subcube_mul_le`,
  `Cslib.BitString.biasedDerivGenFun_subcube_mul_le`,
  `Cslib.BitString.biasedOrderTotalInfluence_monotone_subcube_mul_le`: the master one-step
  term-deletion recurrence in uniform and `p`-biased forms.
* `Cslib.BitString.orderTotalInfluence_dnf_cons_le`,
  `Cslib.BitString.derivGenFun_dnf_cons_le`: DNF `cons` specializations of the recurrence.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.BitString

open Finset Function Logic.PL
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bernoulli independence and piecewise helpers -/

/-- Splitting `bernoulliWeight` across a coordinate subset `A` and its complement. -/
private theorem bernoulliWeight_split_mem (p : ℝ) (A : Finset ι) (x : ι → Bool) :
    bernoulliWeight p x =
      bernoulliWeight p (fun i : {i // i ∈ A} => x i) *
      bernoulliWeight p (fun i : {i // i ∉ A} => x i) := by
  unfold bernoulliWeight
  convert (Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i ∈ A)
    (fun i => if x i then p else 1 - p)).symm

private theorem bernoulliWeight_piEquiv_symm (p : ℝ) (A : Finset ι)
    (a : {i // i ∈ A} → Bool) (b : {i // i ∉ A} → Bool) :
    bernoulliWeight p ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ A) (fun _ => Bool)).symm
        (a, b)) = bernoulliWeight p a * bernoulliWeight p b := by
  rw [bernoulliWeight_split_mem p A]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;>
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, i.property, dite_true, dite_false]

/-- Under the `p`-biased product distribution, the average of a product of two functions depending
on disjoint coordinate blocks `A` and `Aᶜ` factors as the product of their averages. -/
private theorem bernoulliAverage_mul_of_indep (p : ℝ) (A : Finset ι)
    {f g : (ι → Bool) → ℝ}
    (hf : ∀ x y : ι → Bool, (∀ i ∈ A, x i = y i) → f x = f y)
    (hg : ∀ x y : ι → Bool, (∀ i ∉ A, x i = y i) → g x = g y) :
    bernoulliAverage p (fun x => f x * g x) = bernoulliAverage p f * bernoulliAverage p g := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ A) (fun _ => Bool)
  have hprod {u v : (ι → Bool) → ℝ}
      (hu : ∀ x y : ι → Bool, (∀ i ∈ A, x i = y i) → u x = u y)
      (hv : ∀ x y : ι → Bool, (∀ i ∉ A, x i = y i) → v x = v y) :
      bernoulliAverage p (fun x => u x * v x) =
        (∑ a : {i // i ∈ A} → Bool, bernoulliWeight p a * u (e.symm (a, fun _ => false))) *
        (∑ b : {i // i ∉ A} → Bool, bernoulliWeight p b * v (e.symm (fun _ => false, b))) := by
    unfold bernoulliAverage
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have hu' : u (e.symm (a, b)) = u (e.symm (a, fun _ => false)) :=
      hu _ _ fun i hi => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi, dite_true]
    have hv' : v (e.symm (a, b)) = v (e.symm (fun _ => false, b)) :=
      hv _ _ fun i hi => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi, dite_false]
    dsimp only
    rw [bernoulliWeight_piEquiv_symm p A a b, hu', hv']; ring
  have hsum_one₁ : (∑ a : {i // i ∈ A} → Bool, bernoulliWeight p a * (1 : ℝ)) = 1 := by
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := {i // i ∈ A}) p 1
  have hsum_one₂ : (∑ b : {i // i ∉ A} → Bool, bernoulliWeight p b * (1 : ℝ)) = 1 := by
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := {i // i ∉ A}) p 1
  have h1 := hprod hf (v := fun _ => 1) (fun _ _ _ => rfl)
  have h2 := hprod (u := fun _ => 1) (fun _ _ _ => rfl) hg
  rw [hsum_one₂] at h1; rw [hsum_one₁] at h2
  simp only [mul_one, one_mul] at h1 h2
  rw [hprod hf hg, h1, h2]

/-- Averaging `H (A.piecewise τ x)` over independent `p`-biased `x` and `τ` equals averaging `H`
over a single `p`-biased string. -/
private theorem bernoulliAverage_piecewise (p : ℝ) (A : Finset ι) (H : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => bernoulliAverage p (fun τ => H (A.piecewise τ x))) =
      bernoulliAverage p H := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ A) (fun _ => Bool)
  have hpw (a₁ a₂ : {i // i ∈ A} → Bool) (b₁ b₂ : {i // i ∉ A} → Bool) :
      A.piecewise (e.symm (a₂, b₂)) (e.symm (a₁, b₁)) = e.symm (a₂, b₁) := by
    funext i
    by_cases hi : i ∈ A <;>
      simp only [Finset.piecewise, e, Equiv.piEquivPiSubtypeProd_symm_apply, hi, dite_true,
        dite_false, ite_true, ite_false]
  have hsum_one₁ : (∑ a : {i // i ∈ A} → Bool, bernoulliWeight p a) = 1 := by
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := {i // i ∈ A}) p 1
  have hsum_one₂ : (∑ b : {i // i ∉ A} → Bool, bernoulliWeight p b) = 1 := by
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := {i // i ∉ A}) p 1
  have hinner (a₁ : {i // i ∈ A} → Bool) (b₁ : {i // i ∉ A} → Bool) :
      bernoulliAverage p (fun τ => H (A.piecewise τ (e.symm (a₁, b₁)))) =
        ∑ a₂ : {i // i ∈ A} → Bool, ∑ b₂ : {i // i ∉ A} → Bool,
          bernoulliWeight p a₂ * bernoulliWeight p b₂ * H (e.symm (a₂, b₁)) := by
    unfold bernoulliAverage
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a₂ _ => sum_congr rfl fun b₂ _ => ?_
    dsimp only
    rw [bernoulliWeight_piEquiv_symm p A a₂ b₂, hpw]
  unfold bernoulliAverage
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  dsimp only [e]
  simp_rw [bernoulliWeight_piEquiv_symm p A]
  change ∑ a₁, ∑ b₁, bernoulliWeight p a₁ * bernoulliWeight p b₁ *
        bernoulliAverage p (fun τ => H (A.piecewise τ (e.symm (a₁, b₁)))) = _
  simp_rw [hinner]
  calc ∑ a₁, ∑ b₁, bernoulliWeight p a₁ * bernoulliWeight p b₁ *
        ∑ a₂, ∑ b₂, bernoulliWeight p a₂ * bernoulliWeight p b₂ * H (e.symm (a₂, b₁))
      = ∑ a₁, bernoulliWeight p a₁ *
          ∑ b₁, bernoulliWeight p b₁ *
            ∑ a₂, (bernoulliWeight p a₂ * H (e.symm (a₂, b₁))) * ∑ b₂, bernoulliWeight p b₂ := by
        refine sum_congr rfl fun a₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b₁ _ => ?_
        rw [mul_assoc]
        congr 1
        congr 1
        refine sum_congr rfl fun a₂ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b₂ _ => by ring
    _ = (∑ a₁, bernoulliWeight p a₁) *
          ∑ b₁, ∑ a₂, bernoulliWeight p a₂ * bernoulliWeight p b₁ * H (e.symm (a₂, b₁)) := by
        simp_rw [hsum_one₂, mul_one]
        rw [← sum_mul]
        congr 1
        refine sum_congr rfl fun b₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a₂ _ => by ring
    _ = ∑ a₂, ∑ b₁, bernoulliWeight p a₂ * bernoulliWeight p b₁ * H (e.symm (a₂, b₁)) := by
        rw [hsum_one₁, one_mul, sum_comm]

/-- The `p`-biased probability of agreeing with `σ₀` on a set `A` of coordinates. -/
private theorem bernoulliAverage_ite_agree (p : ℝ) (A : Finset ι) (σ₀ : ι → Bool) :
    bernoulliAverage p (fun x : ι → Bool => if ∀ i ∈ A, x i = σ₀ i then (1 : ℝ) else 0) =
      ∏ i ∈ A, if σ₀ i then p else 1 - p := by
  have hprod (x : ι → Bool) :
      (if ∀ i ∈ A, x i = σ₀ i then (1 : ℝ) else 0) =
        ∏ i : ι, if i ∈ A then (if x i = σ₀ i then 1 else 0) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_boole]
    convert rfl
  let g : ι → Bool → ℝ := fun i b => if i ∈ A then (if b = σ₀ i then (1 : ℝ) else 0) else 1
  have hfun : (fun x : ι → Bool => if ∀ i ∈ A, x i = σ₀ i then (1 : ℝ) else 0) =
      fun x => ∏ i : ι, g i (x i) := funext hprod
  rw [hfun, bernoulliAverage_prod p g]
  rw [← univ_inter A, ← prod_ite_mem univ A]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [g, hi, ite_true]
    cases σ₀ i <;> simp
  · simp only [g, hi, ite_false]
    ring

/-- The `p`-biased expectation of the subcube indicator on `A` against `biasedChi p A`. -/
private theorem bernoulliAverage_ite_agree_mul_biasedChi (p : ℝ) (A : Finset ι) (σ₀ : ι → Bool) :
    bernoulliAverage p (fun τ : ι → Bool =>
        (if ∀ i ∈ A, τ i = σ₀ i then (1 : ℝ) else 0) * biasedChi p A τ) =
      ∏ i ∈ A, (if σ₀ i then p else 1 - p) * biasedBasis p (σ₀ i) := by
  have hprod (τ : ι → Bool) :
      (if ∀ i ∈ A, τ i = σ₀ i then (1 : ℝ) else 0) * biasedChi p A τ =
        ∏ i : ι, if i ∈ A then (if τ i = σ₀ i then biasedBasis p (τ i) else 0) else 1 := by
    rw [prod_ite_mem, univ_inter]
    by_cases h : ∀ i ∈ A, τ i = σ₀ i
    · rw [ite_eq_left h, one_mul, biasedChi]
      refine prod_congr rfl fun i hi => by rw [ite_eq_left (h i hi)]
    · rw [ite_eq_right h, zero_mul]
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact (prod_eq_zero hi (ite_eq_right hne)).symm
  let g : ι → Bool → ℝ := fun i b =>
    if i ∈ A then (if b = σ₀ i then biasedBasis p b else 0) else 1
  have hfun : (fun τ : ι → Bool =>
        (if ∀ i ∈ A, τ i = σ₀ i then (1 : ℝ) else 0) * biasedChi p A τ) =
      fun τ => ∏ i : ι, g i (τ i) := funext hprod
  rw [hfun, bernoulliAverage_prod p g]
  rw [← univ_inter A, ← prod_ite_mem univ A]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [g, hi, ite_true]
    cases σ₀ i <;> simp
  · simp only [g, hi, ite_false]
    ring

/-- If `h` ignores a coordinate `i ∈ S`, then its `p`-biased Fourier coefficient on `S` is zero. -/
private theorem biasedFourierCoeff_eq_zero_of_update_eq (p : ℝ) {h : (ι → Bool) → ℝ} {i : ι}
    (hh : ∀ x b, h (update x i b) = h x) {S : Finset ι} (hi : i ∈ S) :
    biasedFourierCoeff p h S = 0 := by
  have hdep_f : ∀ x y : ι → Bool, (∀ j ∈ ({i} : Finset ι), x j = y j) →
      biasedBasis p (x i) = biasedBasis p (y i) := fun x y hxy => by
    rw [hxy i (mem_singleton_self i)]
  have hdep_g : ∀ x y : ι → Bool, (∀ j ∉ ({i} : Finset ι), x j = y j) →
      h x * biasedChi p (S.erase i) x = h y * biasedChi p (S.erase i) y := fun x y hxy => by
    have hx : h x = h y := by
      have heq : update x i (y i) = y := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [update_of_ne hj]; exact hxy j (by simpa using hj)
      rw [← hh x (y i), heq]
    have hc : biasedChi p (S.erase i) x = biasedChi p (S.erase i) y :=
      prod_congr rfl fun j hj => by
        obtain ⟨hji, _⟩ := mem_erase.1 hj
        rw [hxy j (by simpa using hji)]
    rw [hx, hc]
  have hrew (x : ι → Bool) :
      h x * biasedChi p S x = biasedBasis p (x i) * (h x * biasedChi p (S.erase i) x) := by
    rw [biasedChi, ← mul_prod_erase _ _ hi, ← biasedChi]
    ring
  rw [biasedFourierCoeff]
  simp_rw [hrew]
  rw [bernoulliAverage_mul_of_indep p {i} hdep_f hdep_g]
  have hzero : bernoulliAverage p (fun x : ι → Bool => biasedBasis p (x i)) = 0 := by
    rw [bernoulliAverage_eq_bernoulliAverage_update p i]
    simp only [update_self, biasedBasis_mean, bernoulliAverage_const]
  rw [hzero, zero_mul]

/-- The absolute value of `π_p(b) φ_p(b)` is `√(p (1 - p))` for `0 < p < 1`. -/
private theorem abs_ite_mul_biasedBasis {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (b : Bool) :
    |(if b then p else 1 - p) * biasedBasis p b| = √(p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  cases b
  · simp only [Bool.false_eq_true, ite_false, biasedBasis_false hp hp1, abs_mul,
      abs_of_pos hq, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
    have hsq : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    field_simp
    rw [Real.sq_sqrt hq.le]
  · simp only [ite_true, biasedBasis_true hp hp1, mul_neg, abs_neg, abs_mul,
      abs_of_pos hp, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_div hq.le, Real.sqrt_mul hp.le]
    have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp
    rw [Real.sq_sqrt hp.le]

/-- Triangle inequality for `bernoulliAverage` when `0 ≤ p ≤ 1`. -/
private theorem abs_bernoulliAverage_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → ℝ) :
    |bernoulliAverage p f| ≤ bernoulliAverage p (fun x => |f x|) := by
  unfold bernoulliAverage
  calc |∑ x, bernoulliWeight p x * f x|
      ≤ ∑ x, |bernoulliWeight p x * f x| := abs_sum_le_sum_abs _ _
    _ = ∑ x, bernoulliWeight p x * |f x| := by
        refine sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg]
        exact prod_nonneg fun i _ => by split_ifs <;> linarith

/-! ### Iterated discrete derivatives and generating functions -/

/-- The **`p`-biased iterated discrete derivative** `D_S^{(p)} g(x)`: the `p`-biased Fourier
coefficient on `S` of `g` as a function of the coordinates in `S` with the coordinates outside `S`
frozen to `x`. -/
@[expose] noncomputable def biasedIteratedDeriv (p : ℝ) (g : (ι → Bool) → ℝ) (S : Finset ι)
    (x : ι → Bool) : ℝ :=
  biasedFourierCoeff p (fun τ => g (S.piecewise τ x)) S

/-- The **uniform iterated discrete derivative** `D_S g(x)`: the Fourier coefficient on `S` of `g`
as a function of the coordinates in `S` with the coordinates outside `S` frozen to `x`. -/
@[expose] noncomputable def iteratedDeriv (g : (ι → Bool) → ℝ) (S : Finset ι)
    (x : ι → Bool) : ℝ :=
  fourierCoeff (fun τ => g (S.piecewise τ x)) S

/-- At `p = 1 / 2`, the `p`-biased iterated derivative is the uniform iterated derivative. -/
theorem biasedIteratedDeriv_one_half (g : (ι → Bool) → ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedIteratedDeriv (1 / 2) g S x = iteratedDeriv g S x :=
  biasedFourierCoeff_one_half _ S

/-- The `0`-th order biased iterated derivative is the function itself. -/
@[simp] theorem biasedIteratedDeriv_empty (p : ℝ) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedIteratedDeriv p g ∅ x = g x := by
  simp only [biasedIteratedDeriv, biasedFourierCoeff_empty, Finset.piecewise_empty,
    bernoulliAverage_const]

/-- The `0`-th order uniform iterated derivative is the function itself. -/
@[simp] theorem iteratedDeriv_empty (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    iteratedDeriv g ∅ x = g x := by
  rw [← biasedIteratedDeriv_one_half, biasedIteratedDeriv_empty]

/-- On a singleton `{i}`, the uniform iterated derivative is `Cslib.BitString.derivative i`. -/
theorem iteratedDeriv_singleton (g : (ι → Bool) → ℝ) (i : ι) (x : ι → Bool) :
    iteratedDeriv g {i} x = derivative i g x := by
  rw [← biasedIteratedDeriv_one_half, biasedIteratedDeriv,
    biasedFourierCoeff_singleton (by norm_num) (by norm_num)]
  have hstd : biasedStd (1 / 2) = 1 := by
    rw [biasedStd, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hder (τ : ι → Bool) :
      derivative i (fun τ => g (({i} : Finset ι).piecewise τ x)) τ = derivative i g x := by
    simp only [derivative]
    have h0 : ({i} : Finset ι).piecewise (update τ i false) x = update x i false := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [Finset.piecewise]
      · simp [Finset.piecewise, hj]
    have h1 : ({i} : Finset ι).piecewise (update τ i true) x = update x i true := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [Finset.piecewise]
      · simp [Finset.piecewise, hj]
    rw [h0, h1]
  rw [hstd, one_mul]
  change bernoulliAverage (1 / 2)
    (fun τ => derivative i (fun τ => g (({i} : Finset ι).piecewise τ x)) τ) = _
  simp_rw [hder]
  exact bernoulliAverage_const _ _

/-- The `p`-biased expectation of `D_S^{(p)} g` is the `p`-biased Fourier coefficient on `S`. -/
theorem bernoulliAverage_biasedIteratedDeriv (p : ℝ) (g : (ι → Bool) → ℝ) (S : Finset ι) :
    bernoulliAverage p (biasedIteratedDeriv p g S) = biasedFourierCoeff p g S := by
  have hchi (τ x : ι → Bool) : biasedChi p S τ = biasedChi p S (S.piecewise τ x) := by
    refine prod_congr rfl fun i hi => ?_
    simp only [Finset.piecewise, hi, ite_true]
  have heq : biasedIteratedDeriv p g S = fun x =>
      bernoulliAverage p (fun τ => g (S.piecewise τ x) * biasedChi p S (S.piecewise τ x)) := by
    funext x
    exact congrArg (bernoulliAverage p) (funext fun τ => by rw [hchi τ x])
  rw [heq]
  exact bernoulliAverage_piecewise p S (fun y => g y * biasedChi p S y)

/-- The uniform expectation of `D_S g` is the Fourier coefficient `ĝ(S)`. -/
theorem expect_iteratedDeriv (g : (ι → Bool) → ℝ) (S : Finset ι) :
    𝔼 x, iteratedDeriv g S x = fourierCoeff g S := by
  rw [← bernoulliAverage_one_half, ← biasedFourierCoeff_one_half]
  have hfun : iteratedDeriv g S = biasedIteratedDeriv (1 / 2) g S :=
    funext fun x => (biasedIteratedDeriv_one_half g S x).symm
  rw [hfun]
  exact bernoulliAverage_biasedIteratedDeriv (1 / 2) g S

/-- The `p`-biased iterated derivative is linear under subtraction. -/
theorem biasedIteratedDeriv_sub (p : ℝ) (f g : (ι → Bool) → ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedIteratedDeriv p (fun y => f y - g y) S x =
      biasedIteratedDeriv p f S x - biasedIteratedDeriv p g S x := by
  simp only [biasedIteratedDeriv, biasedFourierCoeff, sub_mul, bernoulliAverage_sub]

/-- The `p`-biased level-`k` Fourier `ℓ₁` weight `L_{1,k}^{(p)}(g) = ∑_{|S| = k} |ĝ^{(p)}(S)|`. -/
@[expose] noncomputable def biasedFourierLevelL1 (p : ℝ) (g : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset ι with #S = k, |biasedFourierCoeff p g S|

/-- At `p = 1 / 2`, `biasedFourierLevelL1` is `Cslib.BitString.fourierLevelL1`. -/
theorem biasedFourierLevelL1_one_half (g : (ι → Bool) → ℝ) (k : ℕ) :
    biasedFourierLevelL1 (1 / 2) g k = fourierLevelL1 g k := by
  simp only [biasedFourierLevelL1, fourierLevelL1, biasedFourierCoeff_one_half]

/-- Complementing a real-valued Boolean function preserves `fourierLevelL1` for every `k ≥ 1`. -/
theorem fourierLevelL1_one_sub (f : (ι → Bool) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => 1 - f x) k = fourierLevelL1 f k := by
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSne : S ≠ ∅ := by
    intro h0
    have hc := (Finset.mem_filter.1 hS).2
    rw [h0, Finset.card_empty] at hc
    omega
  rw [fourierCoeff_sub, fourierCoeff_const, ite_eq_right hSne, zero_sub, abs_neg]

/-- For every `k ≥ 1`, the level-`k` Fourier `ℓ₁` weight of `signVal ∘ f` is twice that of
`bitVal ℝ ∘ f`. -/
theorem fourierLevelL1_signVal_eq_two_mul_bitVal (f : (ι → Bool) → Bool) {k : ℕ}
    (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => signVal (f x)) k =
      2 * fourierLevelL1 (fun x => bitVal ℝ (f x)) k := by
  rw [fourierLevelL1, fourierLevelL1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSne : S ≠ ∅ := by
    intro h0
    have hc := (Finset.mem_filter.1 hS).2
    rw [h0, Finset.card_empty] at hc
    omega
  have hfun : (fun x => signVal (f x)) = fun x => 1 - 2 * bitVal ℝ (f x) := by
    funext x; cases f x <;> norm_num [signVal, bitVal]
  rw [hfun, fourierCoeff_sub, fourierCoeff_const, ite_eq_right hSne, zero_sub,
    fourierCoeff_const_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- The **`p`-biased `k`-th order total influence**
`Λ_k^{(p)}(g) = ∑_{|S| = k} 𝔼_p[|D_S^{(p)} g|]`. -/
@[expose] noncomputable def biasedOrderTotalInfluence (p : ℝ) (g : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset ι with #S = k, bernoulliAverage p (fun x => |biasedIteratedDeriv p g S x|)

/-- The **uniform `k`-th order total influence** `Λ_k(g) = ∑_{|S| = k} 𝔼[|D_S g|]`. -/
@[expose] noncomputable def orderTotalInfluence (g : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset ι with #S = k, 𝔼 x, |iteratedDeriv g S x|

/-- At `p = 1 / 2`, `biasedOrderTotalInfluence` is `orderTotalInfluence`. -/
theorem biasedOrderTotalInfluence_one_half (g : (ι → Bool) → ℝ) (k : ℕ) :
    biasedOrderTotalInfluence (1 / 2) g k = orderTotalInfluence g k := by
  simp only [biasedOrderTotalInfluence, orderTotalInfluence, biasedIteratedDeriv_one_half,
    bernoulliAverage_one_half]

/-- `Λ_k^{(p)}(g)` is nonnegative for `0 ≤ p ≤ 1`. -/
theorem biasedOrderTotalInfluence_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (g : (ι → Bool) → ℝ) (k : ℕ) : 0 ≤ biasedOrderTotalInfluence p g k :=
  sum_nonneg fun _ _ => by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp hp1 (f := fun _ => (0 : ℝ)) fun _ => abs_nonneg _

/-- `Λ_k(g)` is nonnegative. -/
theorem orderTotalInfluence_nonneg (g : (ι → Bool) → ℝ) (k : ℕ) :
    0 ≤ orderTotalInfluence g k := by
  rw [← biasedOrderTotalInfluence_one_half]
  exact biasedOrderTotalInfluence_nonneg (by norm_num) (by norm_num) g k

/-- `Λ_k^{(p)}(g) = 0` when `k > |ι|`. -/
theorem biasedOrderTotalInfluence_eq_zero_of_card_lt (p : ℝ) (g : (ι → Bool) → ℝ) {k : ℕ}
    (hk : Fintype.card ι < k) : biasedOrderTotalInfluence p g k = 0 := by
  refine sum_eq_zero fun S hS => ?_
  have := card_le_univ S
  have := (mem_filter.1 hS).2
  omega

/-- `Λ_k(g) = 0` when `k > |ι|`. -/
theorem orderTotalInfluence_eq_zero_of_card_lt (g : (ι → Bool) → ℝ) {k : ℕ}
    (hk : Fintype.card ι < k) : orderTotalInfluence g k = 0 := by
  rw [← biasedOrderTotalInfluence_one_half]
  exact biasedOrderTotalInfluence_eq_zero_of_card_lt (1 / 2) g hk

/-- **`L_{1,k}^{(p)}(g) ≤ Λ_k^{(p)}(g)`** for `0 ≤ p ≤ 1`. -/
theorem biasedFourierLevelL1_le_biasedOrderTotalInfluence {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (g : (ι → Bool) → ℝ) (k : ℕ) :
    biasedFourierLevelL1 p g k ≤ biasedOrderTotalInfluence p g k := by
  refine sum_le_sum fun S _ => ?_
  rw [← bernoulliAverage_biasedIteratedDeriv p g S]
  exact abs_bernoulliAverage_le hp hp1 _

/-- **`L_{1,k}(g) ≤ Λ_k(g)`**: the level-`k` Fourier `ℓ₁` weight is bounded by the `k`-th order
total influence. -/
theorem fourierLevelL1_le_orderTotalInfluence (g : (ι → Bool) → ℝ) (k : ℕ) :
    fourierLevelL1 g k ≤ orderTotalInfluence g k := by
  rw [← biasedFourierLevelL1_one_half, ← biasedOrderTotalInfluence_one_half]
  exact biasedFourierLevelL1_le_biasedOrderTotalInfluence (by norm_num) (by norm_num) g k

/-- At `k = 0`, `Λ_0^{(p)}(g) = 𝔼_p[g]` for nonnegative `g`. -/
theorem biasedOrderTotalInfluence_zero_of_nonneg (p : ℝ) {g : (ι → Bool) → ℝ}
    (hg : ∀ x, 0 ≤ g x) : biasedOrderTotalInfluence p g 0 = bernoulliAverage p g := by
  have h : (univ.filter fun S : Finset ι => #S = 0) = {∅} := by
    ext S; simp
  rw [biasedOrderTotalInfluence, h, sum_singleton]
  simp_rw [biasedIteratedDeriv_empty, fun x => abs_of_nonneg (hg x)]

/-- At `k = 0`, `Λ_0(g) = 𝔼[g]` for nonnegative `g`. -/
theorem orderTotalInfluence_zero_of_nonneg {g : (ι → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    orderTotalInfluence g 0 = 𝔼 x, g x := by
  rw [← biasedOrderTotalInfluence_one_half, ← bernoulliAverage_one_half]
  exact biasedOrderTotalInfluence_zero_of_nonneg (1 / 2) hg

/-- On a constant `c`, `Λ_k^{(p)}(c) = 0` for `1 ≤ k`. -/
theorem biasedOrderTotalInfluence_const {p : ℝ} (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    biasedOrderTotalInfluence p (fun _ : ι → Bool => c) k = 0 := by
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨i, hi⟩ := card_pos.1 (by have := (mem_filter.1 hS).2; omega : 0 < #S)
  have hzero (x : ι → Bool) : biasedIteratedDeriv p (fun _ : ι → Bool => c) S x = 0 :=
    biasedFourierCoeff_eq_zero_of_update_eq p (fun _ _ => rfl) hi
  simp only [hzero, abs_zero, bernoulliAverage_const]

/-- On `g = 1 - f` for a Boolean function `f`, `Λ_1(g) = I[f] / 2`. -/
theorem orderTotalInfluence_one_complement_bitVal (f : (ι → Bool) → Bool) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (f x)) 1 =
      totalInfluence (fun x => signVal (f x)) / 2 := by
  have hfilter : (univ.filter fun S : Finset ι => #S = 1) =
      univ.map ⟨fun i => {i}, singleton_injective⟩ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, card_eq_one]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [orderTotalInfluence, hfilter, sum_map, totalInfluence, sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, iteratedDeriv_singleton, influence]
  rw [expect_div]
  refine expect_congr rfl fun x _ => ?_
  rw [sq_derivative_signVal]
  simp only [derivative]
  cases f (update x i false) <;> cases f (update x i true) <;> norm_num [bitVal, signVal]

/-- The **`p`-biased generating function** `Φ_p(g; z) = ∑_{k=0}^{|ι|} Λ_k^{(p)}(g) z^k`. -/
@[expose] noncomputable def biasedDerivGenFun (p : ℝ) (g : (ι → Bool) → ℝ) (z : ℝ) : ℝ :=
  ∑ k ∈ range (Fintype.card ι + 1), biasedOrderTotalInfluence p g k * z ^ k

/-- The **uniform generating function** `Φ(g; z) = ∑_{k=0}^{|ι|} Λ_k(g) z^k`. -/
@[expose] noncomputable def derivGenFun (g : (ι → Bool) → ℝ) (z : ℝ) : ℝ :=
  ∑ k ∈ range (Fintype.card ι + 1), orderTotalInfluence g k * z ^ k

/-- At `p = 1 / 2`, `biasedDerivGenFun` is `derivGenFun`. -/
theorem biasedDerivGenFun_one_half (g : (ι → Bool) → ℝ) (z : ℝ) :
    biasedDerivGenFun (1 / 2) g z = derivGenFun g z := by
  simp only [biasedDerivGenFun, derivGenFun, biasedOrderTotalInfluence_one_half]

/-- `Φ_p(g; z) ≥ 0` for `0 ≤ p ≤ 1` and `0 ≤ z`. -/
theorem biasedDerivGenFun_nonneg {p z : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hz : 0 ≤ z)
    (g : (ι → Bool) → ℝ) : 0 ≤ biasedDerivGenFun p g z :=
  sum_nonneg fun k _ => mul_nonneg (biasedOrderTotalInfluence_nonneg hp hp1 g k) (pow_nonneg hz k)

/-- `Φ(g; z) ≥ 0` for `0 ≤ z`. -/
theorem derivGenFun_nonneg {z : ℝ} (hz : 0 ≤ z) (g : (ι → Bool) → ℝ) : 0 ≤ derivGenFun g z := by
  rw [← biasedDerivGenFun_one_half]
  exact biasedDerivGenFun_nonneg (by norm_num) (by norm_num) hz g

/-- `Φ_p(0; z) = 0`. -/
@[simp] theorem biasedDerivGenFun_zero (p z : ℝ) :
    biasedDerivGenFun p (fun _ : ι → Bool => (0 : ℝ)) z = 0 := by
  refine sum_eq_zero fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [biasedOrderTotalInfluence_zero_of_nonneg p (fun _ => le_rfl), bernoulliAverage_const,
      zero_mul]
  · rw [biasedOrderTotalInfluence_const 0 hk, zero_mul]

/-- `Φ_p(1; z) = 1`. -/
@[simp] theorem biasedDerivGenFun_one (p z : ℝ) :
    biasedDerivGenFun p (fun _ : ι → Bool => (1 : ℝ)) z = 1 := by
  rw [biasedDerivGenFun, sum_eq_single 0]
  · rw [biasedOrderTotalInfluence_zero_of_nonneg p (fun _ => zero_le_one), bernoulliAverage_const,
      pow_zero, mul_one]
  · intro k _ hk
    rw [biasedOrderTotalInfluence_const 1 (Nat.pos_of_ne_zero hk), zero_mul]
  · simp

/-- `Φ(1; z) = 1`. -/
@[simp] theorem derivGenFun_one (z : ℝ) :
    derivGenFun (fun _ : ι → Bool => (1 : ℝ)) z = 1 := by
  rw [← biasedDerivGenFun_one_half, biasedDerivGenFun_one]

/-- `Φ(0; z) = 0`. -/
@[simp] theorem derivGenFun_zero (z : ℝ) :
    derivGenFun (fun _ : ι → Bool => (0 : ℝ)) z = 0 := by
  rw [← biasedDerivGenFun_one_half, biasedDerivGenFun_zero]

/-- For `0 ≤ z`, the level-`k` Fourier `ℓ₁` generating polynomial is bounded by `Φ(g; z)`. -/
theorem sum_fourierLevelL1_mul_pow_le_derivGenFun (g : (ι → Bool) → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ k ∈ range (Fintype.card ι + 1), fourierLevelL1 g k * z ^ k ≤ derivGenFun g z :=
  sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (fourierLevelL1_le_orderTotalInfluence g k) (pow_nonneg hz k)

/-- The total Fourier spectral norm `‖ĝ‖₁` is bounded by `Φ(g; 1)`. -/
theorem sum_abs_fourierCoeff_le_derivGenFun_one (g : (ι → Bool) → ℝ) :
    ∑ S, |fourierCoeff g S| ≤ derivGenFun g 1 := by
  calc ∑ S, |fourierCoeff g S|
      = ∑ k ∈ range (Fintype.card ι + 1), fourierLevelL1 g k * (1 : ℝ) ^ k := by
        simp only [one_pow, mul_one, fourierLevelL1]
        exact (sum_fiberwise_of_maps_to (g := Finset.card)
          (fun S _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ S)))
          (fun S => |fourierCoeff g S|)).symm
    _ ≤ derivGenFun g 1 := sum_fourierLevelL1_mul_pow_le_derivGenFun g zero_le_one

/-! ### Master 1-step term-deletion recurrence (Theorem 1) -/

/-- Pointwise factorization of `D_S^{(p)}(T · g')` for a subcube indicator `T = 1_{x_Y = σ₀}`. -/
private theorem biasedIteratedDeriv_subcube_mul (p : ℝ) (Y : Finset ι) (σ₀ : ι → Bool)
    (g' : (ι → Bool) → ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedIteratedDeriv p
        (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (1 : ℝ) else 0) * g' y) S x =
      (if ∀ i ∈ Y \ (S ∩ Y), x i = σ₀ i then (1 : ℝ) else 0) *
      (∏ i ∈ S ∩ Y, (if σ₀ i then p else 1 - p) * biasedBasis p (σ₀ i)) *
      biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x := by
  set A := S ∩ Y
  set B := S \ Y
  have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hunion : A ∪ B = S := by rw [union_comm]; exact sdiff_union_inter S Y
  have hchi (τ : ι → Bool) : biasedChi p S τ = biasedChi p A τ * biasedChi p B τ := by
    rw [← hunion, biasedChi, prod_union hdisj]; rfl
  have hpw_agree (τ : ι → Bool) :
      (∀ i ∈ Y, S.piecewise τ x i = σ₀ i) ↔
        (∀ i ∈ Y \ A, x i = σ₀ i) ∧ (∀ i ∈ A, τ i = σ₀ i) := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨hiY, hiA⟩ := mem_sdiff.1 hi
        have hiS : i ∉ S := fun hS => hiA (mem_inter.2 ⟨hS, hiY⟩)
        simpa only [Finset.piecewise, hiS, ite_false] using h i hiY
      · obtain ⟨hiS, hiY⟩ := mem_inter.1 hi
        simpa only [Finset.piecewise, hiS, ite_true] using h i hiY
    · rintro ⟨hx, hτ⟩ i hiY
      by_cases hiS : i ∈ S
      · simpa only [Finset.piecewise, hiS, ite_true] using hτ i (mem_inter.2 ⟨hiS, hiY⟩)
      · simpa only [Finset.piecewise, hiS, ite_false] using
          hx i (mem_sdiff.2 ⟨hiY, fun hA => hiS (mem_inter.1 hA).1⟩)
  have hpw_eq (τ : ι → Bool) (hx : ∀ i ∈ Y \ A, x i = σ₀ i) (hτ : ∀ i ∈ A, τ i = σ₀ i) :
      S.piecewise τ x = Y.piecewise σ₀ (B.piecewise τ x) := by
    funext i
    by_cases hiY : i ∈ Y
    · rw [Finset.piecewise_eq_of_mem _ _ _ hiY]
      by_cases hiS : i ∈ S
      · rw [Finset.piecewise_eq_of_mem _ _ _ hiS]
        exact hτ i (mem_inter.2 ⟨hiS, hiY⟩)
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hiS]
        exact hx i (mem_sdiff.2 ⟨hiY, fun hA => hiS (mem_inter.1 hA).1⟩)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hiY]
      by_cases hiS : i ∈ S
      · have hiB : i ∈ B := mem_sdiff.2 ⟨hiS, hiY⟩
        rw [Finset.piecewise_eq_of_mem _ _ _ hiS, Finset.piecewise_eq_of_mem _ _ _ hiB]
      · have hiB : i ∉ B := fun hB => hiS (mem_sdiff.1 hB).1
        rw [Finset.piecewise_eq_of_notMem _ _ _ hiS, Finset.piecewise_eq_of_notMem _ _ _ hiB]
  by_cases hx : ∀ i ∈ Y \ A, x i = σ₀ i
  · rw [ite_eq_left hx, one_mul]
    have hfun (τ : ι → Bool) :
        ((if ∀ i ∈ Y, S.piecewise τ x i = σ₀ i then (1 : ℝ) else 0) * g' (S.piecewise τ x)) *
          biasedChi p S τ =
        ((if ∀ i ∈ A, τ i = σ₀ i then (1 : ℝ) else 0) * biasedChi p A τ) *
        (g' (Y.piecewise σ₀ (B.piecewise τ x)) * biasedChi p B τ) := by
      rw [hchi, if_congr (hpw_agree τ) rfl rfl]
      by_cases hτ : ∀ i ∈ A, τ i = σ₀ i
      · rw [ite_eq_left ⟨hx, hτ⟩, ite_eq_left hτ, hpw_eq τ hx hτ]
        ring
      · rw [ite_eq_right (fun h => hτ h.2), ite_eq_right hτ]
        ring
    simp only [biasedIteratedDeriv, biasedFourierCoeff]
    simp_rw [hfun]
    have hf_dep : ∀ τ₁ τ₂ : ι → Bool, (∀ i ∈ A, τ₁ i = τ₂ i) →
        (if ∀ i ∈ A, τ₁ i = σ₀ i then (1 : ℝ) else 0) * biasedChi p A τ₁ =
        (if ∀ i ∈ A, τ₂ i = σ₀ i then (1 : ℝ) else 0) * biasedChi p A τ₂ := fun τ₁ τ₂ h => by
      have h1 : (∀ i ∈ A, τ₁ i = σ₀ i) ↔ (∀ i ∈ A, τ₂ i = σ₀ i) :=
        forall₂_congr fun i hi => by rw [h i hi]
      have h2 : biasedChi p A τ₁ = biasedChi p A τ₂ :=
        prod_congr rfl fun i hi => by rw [h i hi]
      rw [if_congr h1 rfl rfl, h2]
    have hg_dep : ∀ τ₁ τ₂ : ι → Bool, (∀ i ∉ A, τ₁ i = τ₂ i) →
        g' (Y.piecewise σ₀ (B.piecewise τ₁ x)) * biasedChi p B τ₁ =
        g' (Y.piecewise σ₀ (B.piecewise τ₂ x)) * biasedChi p B τ₂ := fun τ₁ τ₂ h => by
      have h1 : B.piecewise τ₁ x = B.piecewise τ₂ x := by
        funext i
        by_cases hiB : i ∈ B
        · have hiA : i ∉ A := Finset.disjoint_right.1 hdisj hiB
          simp only [Finset.piecewise, hiB, ite_true, h i hiA]
        · simp only [Finset.piecewise, hiB, ite_false]
      have h2 : biasedChi p B τ₁ = biasedChi p B τ₂ :=
        prod_congr rfl fun i hiB => by rw [h i (Finset.disjoint_right.1 hdisj hiB)]
      rw [h1, h2]
    rw [bernoulliAverage_mul_of_indep p A hf_dep hg_dep,
      bernoulliAverage_ite_agree_mul_biasedChi]
  · rw [ite_eq_right hx, zero_mul, zero_mul]
    simp only [biasedIteratedDeriv, biasedFourierCoeff]
    have hzero (τ : ι → Bool) :
        ((if ∀ i ∈ Y, S.piecewise τ x i = σ₀ i then (1 : ℝ) else 0) * g' (S.piecewise τ x)) *
          biasedChi p S τ = 0 := by
      rw [ite_eq_right (fun h => hx ((hpw_agree τ).1 h).1), zero_mul, zero_mul]
    simp_rw [hzero]
    exact bernoulliAverage_const p 0

/-- Restricting `g'` on `Y` to `σ₀` kills every iterated derivative `D_B^{(p)}` when `B`
meets `Y`. -/
private theorem biasedIteratedDeriv_restrict_eq_zero_of_not_disjoint (p : ℝ) (Y : Finset ι)
    (σ₀ : ι → Bool) (g' : (ι → Bool) → ℝ) {B : Finset ι} (hB : ¬ Disjoint B Y) (x : ι → Bool) :
    biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) B x = 0 := by
  rw [Finset.not_disjoint_iff] at hB
  obtain ⟨i, hiB, hiY⟩ := hB
  refine biasedFourierCoeff_eq_zero_of_update_eq p (i := i) (fun τ b => ?_) hiB
  refine congrArg g' ?_
  funext j
  by_cases hjY : j ∈ Y
  · rw [Finset.piecewise_eq_of_mem _ _ _ hjY, Finset.piecewise_eq_of_mem _ _ _ hjY]
  · have hji : j ≠ i := fun h => hjY (h ▸ hiY)
    rw [Finset.piecewise_eq_of_notMem _ _ _ hjY, Finset.piecewise_eq_of_notMem _ _ _ hjY]
    by_cases hjB : j ∈ B
    · rw [Finset.piecewise_eq_of_mem _ _ _ hjB, Finset.piecewise_eq_of_mem _ _ _ hjB,
        update_of_ne hji]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hjB, Finset.piecewise_eq_of_notMem _ _ _ hjB]

/-- **Per-subset `p`-biased 1-step bound** for `g = (1 - 1_{x_Y = σ₀}) · g'`. -/
private theorem bernoulliAverage_abs_biasedIteratedDeriv_subcube_mul_le
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (Y : Finset ι) (σ₀ : ι → Bool)
    (g' : (ι → Bool) → ℝ) (S : Finset ι) :
    bernoulliAverage p (fun x =>
      |biasedIteratedDeriv p
        (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) S x|) ≤
      bernoulliAverage p (fun x => |biasedIteratedDeriv p g' S x|) +
        (if S ∩ Y = ∅ then -(∏ i ∈ Y, if σ₀ i then p else 1 - p)
          else (∏ i ∈ Y, if σ₀ i then p else 1 - p) *
            ∏ i ∈ S ∩ Y, √(p * (1 - p)) / (if σ₀ i then p else 1 - p)) *
        bernoulliAverage p (fun x =>
          |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x|) := by
  set q : ι → ℝ := fun i => if σ₀ i then p else 1 - p
  have hq_pos (i : ι) : 0 < q i := by
    simp only [q]; split_ifs <;> linarith
  have hfun : (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) =
      fun y => g' y - (if ∀ i ∈ Y, y i = σ₀ i then (1 : ℝ) else 0) * g' y := by
    funext y; split_ifs <;> ring
  have hgY_indep : ∀ x₁ x₂ : ι → Bool, (∀ i ∉ Y, x₁ i = x₂ i) →
      |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x₁| =
      |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x₂| := fun x₁ x₂ h => by
    congr 1
    simp only [biasedIteratedDeriv, biasedFourierCoeff]
    refine congrArg (bernoulliAverage p) (funext fun τ => congrArg (· * _) (congrArg g' ?_))
    funext i
    by_cases hiY : i ∈ Y
    · rw [Finset.piecewise_eq_of_mem _ _ _ hiY, Finset.piecewise_eq_of_mem _ _ _ hiY]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hiY, Finset.piecewise_eq_of_notMem _ _ _ hiY]
      by_cases hiB : i ∈ S \ Y
      · rw [Finset.piecewise_eq_of_mem _ _ _ hiB, Finset.piecewise_eq_of_mem _ _ _ hiB]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hiB, Finset.piecewise_eq_of_notMem _ _ _ hiB,
          h i hiY]
  have hind_indep (W : Finset ι) (hW : W ⊆ Y) : ∀ x₁ x₂ : ι → Bool, (∀ i ∈ Y, x₁ i = x₂ i) →
      (if ∀ i ∈ W, x₁ i = σ₀ i then (1 : ℝ) else 0) =
      (if ∀ i ∈ W, x₂ i = σ₀ i then (1 : ℝ) else 0) := fun x₁ x₂ h =>
    if_congr (forall₂_congr fun i hi => by rw [h i (hW hi)]) rfl rfl
  by_cases hA : S ∩ Y = ∅
  · rw [ite_eq_left hA]
    have hdisj : Disjoint S Y := disjoint_iff_inter_eq_empty.2 hA
    have hBY : S \ Y = S := sdiff_eq_self_of_disjoint hdisj
    have hYA : Y \ (S ∩ Y) = Y := by rw [hA, sdiff_empty]
    have hpt (x : ι → Bool) :
        |biasedIteratedDeriv p
            (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) S x| =
          |biasedIteratedDeriv p g' S x| -
            (if ∀ i ∈ Y, x i = σ₀ i then (1 : ℝ) else 0) *
              |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x| := by
      by_cases hx : ∀ i ∈ Y, x i = σ₀ i
      · rw [ite_eq_left hx, one_mul, hfun, biasedIteratedDeriv_sub,
          biasedIteratedDeriv_subcube_mul, hYA, hA, prod_empty, mul_one, ite_eq_left hx, one_mul]
        have heq : biasedIteratedDeriv p g' S x =
            biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x := by
          rw [hBY]
          simp only [biasedIteratedDeriv, biasedFourierCoeff]
          refine congrArg (bernoulliAverage p) (funext fun τ => congrArg (· * _) (congrArg g' ?_))
          funext i
          by_cases hiY : i ∈ Y
          · have hiS : i ∉ S := Finset.disjoint_right.1 hdisj hiY
            simp only [Finset.piecewise, hiY, hiS, ite_true, ite_false, hx i hiY]
          · simp only [Finset.piecewise, hiY, ite_false]
        rw [heq, sub_self, abs_zero, sub_self]
      · rw [ite_eq_right hx, zero_mul, sub_zero, hfun, biasedIteratedDeriv_sub,
          biasedIteratedDeriv_subcube_mul, hYA, ite_eq_right hx, zero_mul, zero_mul, sub_zero]
    simp_rw [hpt]
    rw [bernoulliAverage_sub, bernoulliAverage_mul_of_indep p Y (hind_indep Y Subset.rfl) hgY_indep,
      bernoulliAverage_ite_agree]
    linarith
  · rw [ite_eq_right hA]
    have hpt (x : ι → Bool) :
        |biasedIteratedDeriv p
            (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) S x| ≤
          |biasedIteratedDeriv p g' S x| +
            (if ∀ i ∈ Y \ (S ∩ Y), x i = σ₀ i then (1 : ℝ) else 0) *
            (∏ i ∈ S ∩ Y, √(p * (1 - p))) *
            |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x| := by
      rw [hfun, biasedIteratedDeriv_sub, biasedIteratedDeriv_subcube_mul]
      refine (abs_sub _ _).trans_eq ?_
      congr 1
      rw [abs_mul, abs_mul, Finset.abs_prod]
      have h1 : |if ∀ i ∈ Y \ (S ∩ Y), x i = σ₀ i then (1 : ℝ) else 0| =
          if ∀ i ∈ Y \ (S ∩ Y), x i = σ₀ i then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      have h2 : ∏ i ∈ S ∩ Y, |q i * biasedBasis p (σ₀ i)| = ∏ i ∈ S ∩ Y, √(p * (1 - p)) :=
        prod_congr rfl fun i _ => abs_ite_mul_biasedBasis hp hp1 (σ₀ i)
      rw [h1, h2]
    refine (bernoulliAverage_mono hp.le hp1.le hpt).trans_eq ?_
    rw [bernoulliAverage_add]
    congr 1
    have hrew (x : ι → Bool) :
        (if ∀ i ∈ Y \ (S ∩ Y), x i = σ₀ i then (1 : ℝ) else 0) *
            (∏ i ∈ S ∩ Y, √(p * (1 - p))) *
          |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x| =
        (∏ i ∈ S ∩ Y, √(p * (1 - p))) *
          ((if ∀ i ∈ Y \ (S ∩ Y), x i = σ₀ i then (1 : ℝ) else 0) *
            |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) (S \ Y) x|) := by ring
    simp_rw [hrew]
    rw [bernoulliAverage_const_mul,
      bernoulliAverage_mul_of_indep p Y (hind_indep (Y \ (S ∩ Y)) sdiff_subset) hgY_indep,
      bernoulliAverage_ite_agree]
    have hprod_eq :
        (∏ i ∈ S ∩ Y, √(p * (1 - p))) * (∏ i ∈ Y \ (S ∩ Y), q i) =
          (∏ i ∈ Y, q i) * ∏ i ∈ S ∩ Y, √(p * (1 - p)) / q i := by
      have hYA_union : (Y \ (S ∩ Y)) ∪ (S ∩ Y) = Y := sdiff_union_of_subset inter_subset_right
      have hsplitY : ∏ i ∈ Y, q i = (∏ i ∈ Y \ (S ∩ Y), q i) * ∏ i ∈ S ∩ Y, q i := by
        conv_lhs => rw [← hYA_union]
        exact prod_union disjoint_sdiff_self_left
      rw [hsplitY, mul_assoc, ← prod_mul_distrib, mul_comm (∏ i ∈ Y \ (S ∩ Y), q i)]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      have hqi : q i ≠ 0 := (hq_pos i).ne'
      field_simp
    rw [← mul_assoc, hprod_eq]

private theorem sum_finset_split_inter_sdiff (Y : Finset ι) (F : Finset ι → Finset ι → ℝ) :
    ∑ S : Finset ι, F (S ∩ Y) (S \ Y) =
      ∑ A ∈ Y.powerset, ∑ B ∈ (univ \ Y).powerset, F A B := by
  rw [← sum_product']
  refine Finset.sum_bij (fun S _ => (S ∩ Y, S \ Y)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S _
    exact mem_product.2 ⟨mem_powerset.2 inter_subset_right,
      mem_powerset.2 (sdiff_subset_sdiff (subset_univ S) Subset.rfl)⟩
  · intro S₁ _ S₂ _ h
    have h1 : S₁ ∩ Y = S₂ ∩ Y := congrArg Prod.fst h
    have h2 : S₁ \ Y = S₂ \ Y := congrArg Prod.snd h
    rw [← sdiff_union_inter S₁ Y, ← sdiff_union_inter S₂ Y, h1, h2]
  · intro AB hAB
    obtain ⟨hA, hB⟩ := mem_product.1 hAB
    have hAY : AB.fst ⊆ Y := mem_powerset.1 hA
    have hBY : Disjoint AB.snd Y :=
      disjoint_iff_inter_eq_empty.2 (eq_empty_of_forall_notMem fun i hi =>
        (mem_sdiff.1 (mem_powerset.1 hB (mem_inter.1 hi).1)).2 (mem_inter.1 hi).2)
    refine ⟨AB.fst ∪ AB.snd, mem_univ _, Prod.ext ?_ ?_⟩
    · rw [union_inter_distrib_right, inter_eq_left.2 hAY, disjoint_iff_inter_eq_empty.1 hBY,
        union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hAY, empty_union,
        sdiff_eq_self_of_disjoint hBY]

private theorem sqrt_mul_one_sub_div {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    √(p * (1 - p)) / p = √((1 - p) / p) ∧ √(p * (1 - p)) / (1 - p) = √(p / (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  constructor
  · rw [Real.sqrt_mul hp.le, Real.sqrt_div hq.le]
    have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp; rw [Real.sq_sqrt hp.le]
  · rw [Real.sqrt_mul hp.le, Real.sqrt_div hp.le]
    have hsq : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    field_simp; rw [Real.sq_sqrt hq.le]

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_bool_split (Y : Finset ι) (σ₀ : ι → Bool) (a b : ℝ) :
    ∏ i ∈ Y, (if σ₀ i then a else b) =
      a ^ #(Y.filter fun i => σ₀ i = true) * b ^ #(Y.filter fun i => σ₀ i = false) := by
  rw [← prod_filter_mul_prod_filter_not Y (fun i => σ₀ i = true)]
  have hfilt : (Y.filter fun i => ¬ σ₀ i = true) = Y.filter fun i => σ₀ i = false := by
    ext i; simp
  rw [hfilt]
  congr 1
  · exact (prod_congr rfl fun i hi => by simp [(mem_filter.1 hi).2]).trans (prod_const a)
  · exact (prod_congr rfl fun i hi => by simp [(mem_filter.1 hi).2]).trans (prod_const b)

omit [Fintype ι] in
private theorem sum_powerset_subcube_factor (Y : Finset ι) (q r : ι → ℝ) (z : ℝ) :
    ∑ A ∈ Y.powerset,
        (if A = ∅ then -(∏ i ∈ Y, q i) else (∏ i ∈ Y, q i) * ∏ i ∈ A, r i) * z ^ #A =
      (∏ i ∈ Y, q i) * ((∏ i ∈ Y, (1 + z * r i)) - 2) := by
  have hprod_add : ∏ i ∈ Y, (1 + z * r i) = ∑ A ∈ Y.powerset, (∏ i ∈ A, r i) * z ^ #A := by
    rw [prod_one_add]
    exact sum_congr rfl fun A _ => by rw [prod_mul_distrib, prod_const, mul_comm]
  rw [hprod_add, mul_sub, mul_sum, ← add_sum_erase _ _ (empty_mem_powerset Y),
    ← add_sum_erase (Y.powerset) (fun A => (∏ i ∈ Y, q i) * ((∏ i ∈ A, r i) * z ^ #A))
      (empty_mem_powerset Y)]
  simp only [↓reduceIte, card_empty, pow_zero, prod_empty, mul_one]
  have htail : ∑ A ∈ Y.powerset.erase ∅,
        (if A = ∅ then -(∏ i ∈ Y, q i) else (∏ i ∈ Y, q i) * ∏ i ∈ A, r i) * z ^ #A =
      ∑ A ∈ Y.powerset.erase ∅, (∏ i ∈ Y, q i) * ((∏ i ∈ A, r i) * z ^ #A) :=
    sum_congr rfl fun A hA => by rw [ite_eq_right (mem_erase.1 hA).1]; ring
  rw [htail]; ring

private theorem sum_disjoint_biasedIteratedDeriv_restrict (p : ℝ) (Y : Finset ι)
    (σ₀ : ι → Bool) (g' : (ι → Bool) → ℝ) (w : Finset ι → ℝ) :
    ∑ B ∈ (univ \ Y).powerset,
        bernoulliAverage p (fun x => |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) B x|) *
          w B =
      ∑ B : Finset ι,
        bernoulliAverage p (fun x => |biasedIteratedDeriv p (fun y => g' (Y.piecewise σ₀ y)) B x|) *
          w B := by
  refine sum_subset (subset_univ _) fun B _ hB => ?_
  have hnot : ¬ Disjoint B Y := fun hd => hB (mem_powerset.2 fun i hi =>
    mem_sdiff.2 ⟨mem_univ i, Finset.disjoint_left.1 hd hi⟩)
  simp only [biasedIteratedDeriv_restrict_eq_zero_of_not_disjoint p Y σ₀ g' hnot, abs_zero,
    bernoulliAverage_const, zero_mul]

/-- **Master `p`-biased 1-step generating-function recurrence** (Theorem 1, Part 2):
deleting a subcube `1_{x_Y = σ₀}` multiplies `Φ_p(g'_{Y ← σ₀}; z)` by
`p^{t₊} (1 - p)^{t₋} ((1 + z √((1 - p) / p))^{t₊} (1 + z √(p / (1 - p)))^{t₋} - 2)`. -/
theorem biasedDerivGenFun_subcube_mul_le {p z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z)
    (Y : Finset ι) (σ₀ : ι → Bool) (g' : (ι → Bool) → ℝ) :
    biasedDerivGenFun p
        (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) z ≤
      biasedDerivGenFun p g' z +
        p ^ #(Y.filter fun i => σ₀ i = true) * (1 - p) ^ #(Y.filter fun i => σ₀ i = false) *
          ((1 + z * √((1 - p) / p)) ^ #(Y.filter fun i => σ₀ i = true) *
            (1 + z * √(p / (1 - p))) ^ #(Y.filter fun i => σ₀ i = false) - 2) *
          biasedDerivGenFun p (fun y => g' (Y.piecewise σ₀ y)) z := by
  set g : (ι → Bool) → ℝ := fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y
  set gY : (ι → Bool) → ℝ := fun y => g' (Y.piecewise σ₀ y)
  set q : ι → ℝ := fun i => if σ₀ i then p else 1 - p
  set r : ι → ℝ := fun i => √(p * (1 - p)) / q i
  have hgen (h : (ι → Bool) → ℝ) :
      biasedDerivGenFun p h z =
        ∑ S : Finset ι, bernoulliAverage p (fun x => |biasedIteratedDeriv p h S x|) * z ^ #S := by
    rw [biasedDerivGenFun]
    simp_rw [biasedOrderTotalInfluence, sum_mul]
    rw [← sum_fiberwise_of_maps_to (g := Finset.card)
      (fun S _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ S)))
      (fun S => bernoulliAverage p (fun x => |biasedIteratedDeriv p h S x|) * z ^ #S)]
    exact sum_congr rfl fun k _ => sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]
  rw [hgen g, hgen g', hgen gY]
  have hstep :
      ∑ S : Finset ι, bernoulliAverage p (fun x => |biasedIteratedDeriv p g S x|) * z ^ #S ≤
        ∑ S : Finset ι, bernoulliAverage p (fun x => |biasedIteratedDeriv p g' S x|) * z ^ #S +
        ∑ S : Finset ι,
          ((if S ∩ Y = ∅ then -(∏ i ∈ Y, q i)
            else (∏ i ∈ Y, q i) * ∏ i ∈ S ∩ Y, r i) * z ^ #(S ∩ Y)) *
            (bernoulliAverage p (fun x => |biasedIteratedDeriv p gY (S \ Y) x|) *
              z ^ #(S \ Y)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    have hcard : z ^ #S = z ^ #(S ∩ Y) * z ^ #(S \ Y) := by
      rw [← pow_add, card_inter_add_card_sdiff]
    have hle := mul_le_mul_of_nonneg_right
      (bernoulliAverage_abs_biasedIteratedDeriv_subcube_mul_le hp hp1 Y σ₀ g' S)
      (pow_nonneg hz #S)
    rw [add_mul] at hle
    exact hle.trans_eq (by congr 1; rw [hcard]; ring)
  refine hstep.trans_eq ?_
  congr 1
  rw [sum_finset_split_inter_sdiff Y (fun A B =>
      ((if A = ∅ then -(∏ i ∈ Y, q i) else (∏ i ∈ Y, q i) * ∏ i ∈ A, r i) * z ^ #A) *
      (bernoulliAverage p (fun x => |biasedIteratedDeriv p gY B x|) * z ^ #B)),
    show (∑ A ∈ Y.powerset, ∑ B ∈ (univ \ Y).powerset,
      ((if A = ∅ then -(∏ i ∈ Y, q i) else (∏ i ∈ Y, q i) * ∏ i ∈ A, r i) * z ^ #A) *
      (bernoulliAverage p (fun x => |biasedIteratedDeriv p gY B x|) * z ^ #B)) =
      (∑ A ∈ Y.powerset,
        (if A = ∅ then -(∏ i ∈ Y, q i) else (∏ i ∈ Y, q i) * ∏ i ∈ A, r i) * z ^ #A) *
      (∑ B ∈ (univ \ Y).powerset,
        bernoulliAverage p (fun x => |biasedIteratedDeriv p gY B x|) * z ^ #B) by
      rw [sum_mul]; exact sum_congr rfl fun A _ => (mul_sum _ _ _).symm,
    sum_disjoint_biasedIteratedDeriv_restrict p Y σ₀ g' (fun B => z ^ #B),
    sum_powerset_subcube_factor Y q r z]
  congr 1
  have hr_if (i : ι) : 1 + z * r i =
      if σ₀ i then 1 + z * √((1 - p) / p) else 1 + z * √(p / (1 - p)) := by
    obtain ⟨ht, hf⟩ := sqrt_mul_one_sub_div hp hp1
    cases h : σ₀ i <;> simp [r, q, h, ht, hf]
  rw [prod_bool_split Y σ₀ p (1 - p), prod_congr rfl fun i _ => hr_if i,
    prod_bool_split Y σ₀ (1 + z * √((1 - p) / p)) (1 + z * √(p / (1 - p)))]

/-- **Master level-by-level `p`-biased 1-step recurrence for monotone (all-`true`) subcubes**. -/
theorem biasedOrderTotalInfluence_monotone_subcube_mul_le
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (Y : Finset ι)
    (g' : (ι → Bool) → ℝ) (k : ℕ) :
    biasedOrderTotalInfluence p
        (fun y => (if ∀ i ∈ Y, y i = true then (0 : ℝ) else 1) * g' y) k ≤
      biasedOrderTotalInfluence p g' k -
        p ^ #Y * biasedOrderTotalInfluence p (fun y => g' (Y.piecewise (fun _ => true) y)) k +
        p ^ #Y * ∑ a ∈ Icc 1 (min #Y k),
          (Nat.choose #Y a : ℝ) * (√((1 - p) / p)) ^ a *
            biasedOrderTotalInfluence p (fun y => g' (Y.piecewise (fun _ => true) y)) (k - a) := by
  set σ₀ : ι → Bool := fun _ => true
  set g : (ι → Bool) → ℝ := fun y => (if ∀ i ∈ Y, y i = true then (0 : ℝ) else 1) * g' y
  set gY : (ι → Bool) → ℝ := fun y => g' (Y.piecewise σ₀ y)
  have hq_prod : (∏ i ∈ Y, if σ₀ i then p else 1 - p) = p ^ #Y := by simp [σ₀]
  have hr_eq (A : Finset ι) :
      (∏ i ∈ A, √(p * (1 - p)) / (if σ₀ i then p else 1 - p)) = (√((1 - p) / p)) ^ #A := by
    simp only [σ₀, ite_true, (sqrt_mul_one_sub_div hp hp1).1, prod_const]
  have hstep :
      biasedOrderTotalInfluence p g k ≤
        biasedOrderTotalInfluence p g' k +
        ∑ S : Finset ι,
          if #(S ∩ Y) + #(S \ Y) = k then
            (if S ∩ Y = ∅ then -p ^ #Y else p ^ #Y * (√((1 - p) / p)) ^ #(S ∩ Y)) *
              bernoulliAverage p (fun x => |biasedIteratedDeriv p gY (S \ Y) x|)
          else 0 := by
    simp_rw [card_inter_add_card_sdiff]
    rw [biasedOrderTotalInfluence, biasedOrderTotalInfluence, ← sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    simpa only [hq_prod, hr_eq] using
      bernoulliAverage_abs_biasedIteratedDeriv_subcube_mul_le hp hp1 Y σ₀ g' S
  refine hstep.trans_eq ?_
  rw [sum_finset_split_inter_sdiff Y (fun A B =>
    if #A + #B = k then
      (if A = ∅ then -p ^ #Y else p ^ #Y * (√((1 - p) / p)) ^ #A) *
        bernoulliAverage p (fun x => |biasedIteratedDeriv p gY B x|)
    else 0)]
  have hB_inner (A : Finset ι) :
      ∑ B ∈ (univ \ Y).powerset,
        (if #A + #B = k then
          (if A = ∅ then -p ^ #Y else p ^ #Y * (√((1 - p) / p)) ^ #A) *
            bernoulliAverage p (fun x => |biasedIteratedDeriv p gY B x|)
        else 0) =
      if #A ≤ k then
        (if A = ∅ then -p ^ #Y else p ^ #Y * (√((1 - p) / p)) ^ #A) *
          biasedOrderTotalInfluence p gY (k - #A)
      else 0 := by
    by_cases hAk : #A ≤ k
    · rw [ite_eq_left hAk]
      have hrew : ∀ B ∈ (univ \ Y).powerset,
          (if #A + #B = k then
            (if A = ∅ then -p ^ #Y else p ^ #Y * (√((1 - p) / p)) ^ #A) *
              bernoulliAverage p (fun x => |biasedIteratedDeriv p gY B x|)
          else 0) =
          (if A = ∅ then -p ^ #Y else p ^ #Y * (√((1 - p) / p)) ^ #A) *
            (bernoulliAverage p (fun x => |biasedIteratedDeriv p gY B x|) *
              if #B = k - #A then (1 : ℝ) else 0) := fun B _ => by
        have hiff : (#A + #B = k) ↔ (#B = k - #A) := by omega
        by_cases hB : #B = k - #A
        · rw [ite_eq_left (hiff.2 hB), ite_eq_left hB, mul_one]
        · rw [ite_eq_right (mt hiff.1 hB), ite_eq_right hB, mul_zero, mul_zero]
      rw [sum_congr rfl hrew, ← mul_sum,
        sum_disjoint_biasedIteratedDeriv_restrict p Y σ₀ g' (fun B => if #B = k - #A then 1 else 0),
        biasedOrderTotalInfluence]
      congr 1; simp only [mul_ite, mul_one, mul_zero, sum_filter]; rfl
    · rw [ite_eq_right hAk]
      exact sum_eq_zero fun B _ => ite_eq_right (by omega)
  simp_rw [hB_inner]
  rw [← sum_filter, ← add_sum_erase _ _ (mem_filter.2 ⟨empty_mem_powerset Y, Nat.zero_le k⟩)]
  simp only [↓reduceIte, card_empty, Nat.sub_zero, neg_mul]
  have hnonempty :
      ∑ A ∈ (Y.powerset.filter (fun A => #A ≤ k)).erase ∅,
        (if A = ∅ then -p ^ #Y else p ^ #Y * (√((1 - p) / p)) ^ #A) *
          biasedOrderTotalInfluence p gY (k - #A) =
      p ^ #Y * ∑ a ∈ Icc 1 (min #Y k),
        (Nat.choose #Y a : ℝ) * (√((1 - p) / p)) ^ a *
          biasedOrderTotalInfluence p gY (k - a) := by
    rw [sum_congr rfl fun A hA => by rw [ite_eq_right (mem_erase.1 hA).1, mul_assoc], ← mul_sum]
    congr 1
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 (min #Y k))]
    · refine sum_congr rfl fun a ha => ?_
      have heq : (((Y.powerset.filter (fun A => #A ≤ k)).erase ∅).filter (fun A => #A = a)) =
          Y.powersetCard a := by
        ext A; simp only [mem_filter, mem_erase, mem_powerset, mem_powersetCard]
        refine ⟨fun ⟨⟨_, hAY, _⟩, h⟩ => ⟨hAY, h⟩, fun ⟨hAY, h⟩ => ?_⟩
        have ha1 := (mem_Icc.1 ha).1; have hak := (mem_Icc.1 ha).2.trans (min_le_right _ _)
        exact ⟨⟨(card_pos.1 (by omega)).ne_empty, hAY, by omega⟩, h⟩
      rw [heq, sum_congr rfl fun A hA => by rw [(mem_powersetCard.1 hA).2],
        sum_const, card_powersetCard, nsmul_eq_mul, mul_assoc]
    · intro A hA
      obtain ⟨hAne, hAfilt⟩ := mem_erase.1 hA; obtain ⟨hAY, hAk⟩ := mem_filter.1 hAfilt
      exact mem_Icc.2 ⟨card_pos.2 (ne_empty_iff_nonempty.1 hAne),
        le_min (card_le_card (mem_powerset.1 hAY)) hAk⟩
  rw [hnonempty]; ring

/-- **Master uniform level-by-level 1-step recurrence** (Theorem 1, Part 1):
for any subcube `1_{x_Y = σ₀}`,
`Λ_k(g) ≤ Λ_k(g') - 2^{-|Y|} Λ_k(g'_{Y ← σ₀}) +
2^{-|Y|} ∑_{a=1}^{min(|Y|, k)} C(|Y|, a) Λ_{k-a}(g'_{Y ← σ₀})`. -/
theorem orderTotalInfluence_subcube_mul_le (Y : Finset ι) (σ₀ : ι → Bool)
    (g' : (ι → Bool) → ℝ) (k : ℕ) :
    orderTotalInfluence
        (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) k ≤
      orderTotalInfluence g' k -
        (2⁻¹ : ℝ) ^ #Y * orderTotalInfluence (fun y => g' (Y.piecewise σ₀ y)) k +
        (2⁻¹ : ℝ) ^ #Y * ∑ a ∈ Icc 1 (min #Y k),
          (Nat.choose #Y a : ℝ) *
            orderTotalInfluence (fun y => g' (Y.piecewise σ₀ y)) (k - a) := by
  let flip : ι → Bool := fun i => !σ₀ i
  have hflip_order (h : (ι → Bool) → ℝ) (m : ℕ) :
      orderTotalInfluence (fun x => h (x + flip)) m = orderTotalInfluence h m := by
    simp only [orderTotalInfluence]
    refine sum_congr rfl fun S _ => ?_
    have hpt (x : ι → Bool) :
        |iteratedDeriv (fun y => h (y + flip)) S x| = |iteratedDeriv h S (x + flip)| := by
      have hderiv : iteratedDeriv (fun y => h (y + flip)) S x =
          chi ℝ S flip * iteratedDeriv h S (x + flip) := by
        simp only [iteratedDeriv]
        have hpw (τ : ι → Bool) :
            S.piecewise τ x + flip = S.piecewise (τ + flip) (x + flip) := by
          funext i
          by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi, Pi.add_apply]
        simp_rw [hpw]
        exact fourierCoeff_comp_add (fun τ => h (S.piecewise τ (x + flip))) flip S
      rw [hderiv, abs_mul, abs_chi, one_mul]
    simp_rw [hpt]
    exact Fintype.expect_equiv (Equiv.addRight flip) _ _ fun _ => rfl
  let g'_shift : (ι → Bool) → ℝ := fun y => g' (y + flip)
  have hmono := biasedOrderTotalInfluence_monotone_subcube_mul_le (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) Y g'_shift k
  simp only [biasedOrderTotalInfluence_one_half] at hmono
  have hsq1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  rw [hsq1, Real.sqrt_one] at hmono
  simp only [one_pow, mul_one, one_div] at hmono
  have hL :
      (fun y => (if ∀ i ∈ Y, y i = true then (0 : ℝ) else 1) * g'_shift y) =
      fun y => (if ∀ i ∈ Y, (y + flip) i = σ₀ i then (0 : ℝ) else 1) * g' (y + flip) := by
    funext y
    have hiff : (∀ i ∈ Y, y i = true) ↔ (∀ i ∈ Y, (y + flip) i = σ₀ i) :=
      forall₂_congr fun i _ => by
        simp only [Pi.add_apply, Bool.add_eq_xor, flip]
        cases y i <;> cases σ₀ i <;> decide
    rw [if_congr hiff rfl rfl]
  have hR :
      (fun y => g'_shift (Y.piecewise (fun _ => true) y)) =
      fun y => g' (Y.piecewise σ₀ (y + flip)) := by
    funext y
    change g' (Y.piecewise (fun _ => true) y + flip) = g' (Y.piecewise σ₀ (y + flip))
    congr 1
    funext i
    by_cases hi : i ∈ Y
    · simp only [Finset.piecewise, hi, ite_true, Pi.add_apply, Bool.add_eq_xor, flip]
      cases σ₀ i <;> decide
    · rw [Pi.add_apply, Finset.piecewise_eq_of_notMem _ _ _ hi,
        Finset.piecewise_eq_of_notMem _ _ _ hi, Pi.add_apply]
  have hR_ord (m : ℕ) :
      orderTotalInfluence (fun y => g' (Y.piecewise σ₀ (y + flip))) m =
        orderTotalInfluence (fun y => g' (Y.piecewise σ₀ y)) m :=
    hflip_order (fun y => g' (Y.piecewise σ₀ y)) m
  have hL_ord :
      orderTotalInfluence
          (fun y => (if ∀ i ∈ Y, (y + flip) i = σ₀ i then (0 : ℝ) else 1) * g' (y + flip)) k =
        orderTotalInfluence
          (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) k :=
    hflip_order (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) k
  have hg'_ord : orderTotalInfluence g'_shift k = orderTotalInfluence g' k := hflip_order g' k
  rw [hL, hR, hL_ord, hg'_ord] at hmono
  simp_rw [hR_ord] at hmono
  exact hmono

/-- **Master uniform 1-step generating-function recurrence** (Theorem 1, Part 1):
for every `z ≥ 0`,
`Φ(g; z) ≤ Φ(g'; z) + 2^{-|Y|} ((1 + z)^{|Y|} - 2) Φ(g'_{Y ← σ₀}; z)`. -/
theorem derivGenFun_subcube_mul_le {z : ℝ} (hz : 0 ≤ z) (Y : Finset ι) (σ₀ : ι → Bool)
    (g' : (ι → Bool) → ℝ) :
    derivGenFun
        (fun y => (if ∀ i ∈ Y, y i = σ₀ i then (0 : ℝ) else 1) * g' y) z ≤
      derivGenFun g' z +
        (2⁻¹ : ℝ) ^ #Y * ((1 + z) ^ #Y - 2) *
          derivGenFun (fun y => g' (Y.piecewise σ₀ y)) z := by
  have h := biasedDerivGenFun_subcube_mul_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hz
    Y σ₀ g'
  simp only [biasedDerivGenFun_one_half] at h
  refine h.trans_eq ?_
  have hcard : #(Y.filter fun i => σ₀ i = true) + #(Y.filter fun i => σ₀ i = false) = #Y := by
    have := card_filter_add_card_filter_not (s := Y) (fun i => σ₀ i = true)
    have hfilt : (Y.filter fun i => ¬ σ₀ i = true) = Y.filter fun i => σ₀ i = false := by
      ext i; simp
    rwa [hfilt] at this
  have hsqrt : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  have hsqrt' : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsqrt, hsqrt', Real.sqrt_one, mul_one, h12, one_div, ← pow_add, ← pow_add, hcard]

/-! ### DNF restriction and 1-step DNF `cons` recurrence -/

section DNFRestrict

omit [Fintype ι]

/-- The set of distinct variables appearing in a term. -/
@[expose] def termVars (t : Term ι) : Finset ι :=
  (t.map Prod.fst).toFinset

/-- `#(termVars t) = t.width`. -/
@[simp] theorem card_termVars (t : Term ι) : #(termVars t) = t.width := rfl

/-- Syntactic restriction of a `DNF` formula by fixing coordinates in `Y` to `σ₀`: drops terms
falsified by `σ₀` on `Y` and deletes satisfied literals in `Y` from surviving terms. -/
@[expose] def dnfRestrict (Y : Finset ι) (σ₀ : ι → Bool) (φ : DNF ι) : DNF ι :=
  (φ.filter fun t => t.all fun l => !(decide (l.1 ∈ Y)) || (l.2 == σ₀ l.1)).map
    fun t => t.filter fun l => !(decide (l.1 ∈ Y))

/-- A DNF formula is syntactically **monotone** if every literal in every term is positive. -/
@[expose] def DNF.IsMonotone (φ : DNF ι) : Prop :=
  ∀ t ∈ φ, ∀ l ∈ t, l.2 = true

/-- Restricting a DNF does not increase its number of terms. -/
theorem length_dnfRestrict_le (Y : Finset ι) (σ₀ : ι → Bool) (φ : DNF ι) :
    (dnfRestrict Y σ₀ φ).length ≤ φ.length :=
  (List.length_map _).trans_le (List.length_filter_le _ _)

/-- Every term of `dnfRestrict Y σ₀ φ` has width at most that of some original term of `φ`. -/
theorem width_le_of_mem_dnfRestrict {Y : Finset ι} {σ₀ : ι → Bool} {φ : DNF ι} {t' : Term ι}
    (ht' : t' ∈ dnfRestrict Y σ₀ φ) : ∃ t ∈ φ, t'.width ≤ t.width := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  refine ⟨t, (List.mem_filter.1 ht).1, Finset.card_le_card fun v hv => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨l, (List.mem_filter.1 hl).1, rfl⟩)

/-- Every literal of a term in `dnfRestrict Y σ₀ φ` comes from a term of `φ`. -/
theorem mem_of_mem_dnfRestrict {Y : Finset ι} {σ₀ : ι → Bool} {φ : DNF ι} {t' : Term ι}
    (ht' : t' ∈ dnfRestrict Y σ₀ φ) : ∃ t ∈ φ, ∀ l ∈ t', l ∈ t := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  exact ⟨t, (List.mem_filter.1 ht).1, fun l hl => (List.mem_filter.1 hl).1⟩

/-- Syntactic monotonicity is preserved under `dnfRestrict`. -/
theorem isMonotone_dnfRestrict {Y : Finset ι} {σ₀ : ι → Bool} {φ : DNF ι}
    (hm : DNF.IsMonotone φ) : DNF.IsMonotone (dnfRestrict Y σ₀ φ) := by
  intro t' ht' l hl
  obtain ⟨t, htφ, hsub⟩ := mem_of_mem_dnfRestrict ht'
  exact hm t htφ l (hsub l hl)

/-- Evaluating `dnfRestrict Y σ₀ φ` at `x` equals evaluating `φ` at `Y.piecewise σ₀ x`. -/
@[simp] theorem eval_dnfRestrict (Y : Finset ι) (σ₀ : ι → Bool) (φ : DNF ι) (x : ι → Bool) :
    DNF.eval x (dnfRestrict Y σ₀ φ) = DNF.eval (Y.piecewise σ₀ x) φ := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', htx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    obtain ⟨htφ, hcompat⟩ := List.mem_filter.1 ht
    refine ⟨t, htφ, (Term.eval_eq_true_iff _ _).2 fun l hl => ?_⟩
    by_cases hY : l.1 ∈ Y
    · rw [Finset.piecewise_eq_of_mem _ _ _ hY]
      have h := List.all_eq_true.1 hcompat l hl
      simp only [hY, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
      exact h.symm
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hY]
      exact (Term.eval_eq_true_iff _ _).1 htx l
        (List.mem_filter.2 ⟨hl, by simp [hY]⟩)
  · rintro ⟨t, htφ, htx⟩
    have hlit := (Term.eval_eq_true_iff _ _).1 htx
    have hcompat : (t.all fun l => !(decide (l.1 ∈ Y)) || (l.2 == σ₀ l.1)) = true := by
      refine List.all_eq_true.2 fun l hl => ?_
      by_cases hY : l.1 ∈ Y
      · have h := hlit l hl
        rw [Finset.piecewise_eq_of_mem _ _ _ hY] at h
        simp [hY, h]
      · simp [hY]
    refine ⟨t.filter fun l => !(decide (l.1 ∈ Y)),
      List.mem_map.2 ⟨t, List.mem_filter.2 ⟨htφ, hcompat⟩, rfl⟩,
      (Term.eval_eq_true_iff _ _).2 fun l hl => ?_⟩
    obtain ⟨hlt, hnotY⟩ := List.mem_filter.1 hl
    have hY : l.1 ∉ Y := by simpa using hnotY
    have h := hlit l hlt
    rwa [Finset.piecewise_eq_of_notMem _ _ _ hY] at h

/-- A consistent term `t` evaluates to `true` at `x` iff `x` agrees with `t.force (fun _ => false)`
on `termVars t`. -/
theorem term_eval_eq_true_iff_agree {t : Term ι} (hc : t.consistent = true) (x : ι → Bool) :
    Term.eval x t = true ↔ ∀ i ∈ termVars t, x i = t.force (fun _ => false) i := by
  rw [Term.eval_eq_true_iff]
  constructor
  · intro h i hi
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    rw [h l hl, Term.force_of_mem hl hc]
  · intro h l hl
    rw [h l.1 (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)), Term.force_of_mem hl hc]

end DNFRestrict

/-- Complement indicator of `t :: φ` in terms of `t` and `φ`. -/
theorem complement_bitVal_cons {t : Term ι} (hc : t.consistent = true) (φ : DNF ι)
    (x : ι → Bool) :
    1 - bitVal ℝ (DNF.eval x (t :: φ)) =
      (if ∀ i ∈ termVars t, x i = t.force (fun _ => false) i then (0 : ℝ) else 1) *
        (1 - bitVal ℝ (DNF.eval x φ)) := by
  rw [DNF.eval_cons]
  by_cases ht : Term.eval x t = true
  · rw [ite_eq_left ((term_eval_eq_true_iff_agree hc x).1 ht), ht, Bool.true_or, bitVal_true,
      sub_self, zero_mul]
  · have htf : Term.eval x t = false := Bool.eq_false_iff.2 ht
    rw [ite_eq_right (fun h => ht ((term_eval_eq_true_iff_agree hc x).2 h)), htf, Bool.false_or,
      one_mul]

omit [Fintype ι] in
private theorem complement_bitVal_dnfRestrict_eq (t : Term ι) (φ : DNF ι) :
    (fun x => 1 - bitVal ℝ
        (DNF.eval x (dnfRestrict (termVars t) (t.force (fun _ => false)) φ))) =
      fun x => 1 - bitVal ℝ (DNF.eval ((termVars t).piecewise (t.force (fun _ => false)) x) φ) :=
  funext fun x => by rw [eval_dnfRestrict]

/-- **DNF 1-step level-by-level recurrence** on `t :: φ` for a consistent term `t`. -/
theorem orderTotalInfluence_dnf_cons_le {t : Term ι} (hc : t.consistent = true) (φ : DNF ι)
    (k : ℕ) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x (t :: φ))) k ≤
      orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k -
        (2⁻¹ : ℝ) ^ t.width *
          orderTotalInfluence (fun x => 1 - bitVal ℝ
            (DNF.eval x (dnfRestrict (termVars t) (t.force (fun _ => false)) φ))) k +
        (2⁻¹ : ℝ) ^ t.width * ∑ a ∈ Icc 1 (min t.width k),
          (Nat.choose t.width a : ℝ) *
            orderTotalInfluence (fun x => 1 - bitVal ℝ
              (DNF.eval x (dnfRestrict (termVars t) (t.force (fun _ => false)) φ))) (k - a) := by
  rw [funext (complement_bitVal_cons hc φ), complement_bitVal_dnfRestrict_eq]
  simpa only [card_termVars] using
    orderTotalInfluence_subcube_mul_le (termVars t) (t.force (fun _ => false))
      (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k

/-- **DNF 1-step generating-function recurrence** on `t :: φ` for a consistent term `t`. -/
theorem derivGenFun_dnf_cons_le {t : Term ι} (hc : t.consistent = true) (φ : DNF ι)
    {z : ℝ} (hz : 0 ≤ z) :
    derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x (t :: φ))) z ≤
      derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) z +
        (2⁻¹ : ℝ) ^ t.width * ((1 + z) ^ t.width - 2) *
          derivGenFun (fun x => 1 - bitVal ℝ
            (DNF.eval x (dnfRestrict (termVars t) (t.force (fun _ => false)) φ))) z := by
  rw [funext (complement_bitVal_cons hc φ), complement_bitVal_dnfRestrict_eq]
  simpa only [card_termVars] using
    derivGenFun_subcube_mul_le hz (termVars t) (t.force (fun _ => false))
      (fun x => 1 - bitVal ℝ (DNF.eval x φ))

end Cslib.BitString
