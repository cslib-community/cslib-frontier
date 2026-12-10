/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.LinearAlgebra.Rank
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Card

/-!
# Shifted partial derivatives and border semicontinuity

This module defines the `(k, ℓ)`-shifted partial derivative subspace `shiftedPartialSpace R k ℓ f`
(`span_R { x^β · D^α(f) : |α| = k, |β| ≤ ℓ }`) and its dimension measure
`shiftedPartialDim F k ℓ f` over any field `F` of arbitrary characteristic (`0` or prime `p`),
built directly atop the characteristic-free multivariate Hasse derivative
`Cslib.Combinatorics.Kakeya.mvHasseDeriv` [KayalSaptharishi2014], [Saptharishi2026Survey].

1. **Shifted partial derivative dimension (`shiftedPartialSpace`, `shiftedPartialDim`):**
   subadditivity (`shiftedPartialDim_add_le`, `shiftedPartialDim_sum_le`), scalar monotonicity,
   vanishing above total degree, and the monomial-space upper bound via
   `card_biUnion_finsuppAntidiag`.
2. **Laurent-series border semicontinuity (`Approximates.shiftedPartialDim_le`):**
   `mvHasseDeriv` preserves `Approximates` (`mvHasseDeriv_approximates`), and clearing minimum
   pole orders lifts any `K`-linearly independent subset of `shiftedPartialSpace K k ℓ P` to
   `K⸨X⸩`-linearly independent elements of `shiftedPartialSpace K⸨X⸩ k ℓ Q`, giving
   `Γ_{k, ℓ}^K(P) ≤ Γ_{k, ℓ}^{K⸨X⸩}(Q)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.shiftedPartialSpace`: the `(k, ℓ)`-shifted partial derivative
  subspace of `f`.
* `Cslib.Circuits.Arithmetic.shiftedPartialDim`: `Module.finrank F (shiftedPartialSpace F k ℓ f)`.

## Main results

* `Cslib.Circuits.Arithmetic.shiftedPartialDim_add_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_le_card_monomials`: core structural bounds on
  `Γ_{k, ℓ}`.
* `Cslib.Circuits.Arithmetic.mvHasseDeriv_approximates`,
  `Cslib.Circuits.Arithmetic.Approximates.shiftedPartialDim_le`: border approximation preservation
  and `ε`-adic semicontinuity of `Γ_{k, ℓ}`.

## References

* [N. Kayal, R. Saptharishi, *A Selection of Lower Bounds for Arithmetic
  Circuits*][KayalSaptharishi2014]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Combinatorics.Kakeya
open scoped LaurentSeries

/-! ### 1. Shifted partial derivative spaces and dimension bounds -/

section ShiftedPartial

variable {R F : Type*} [CommSemiring R] [Field F] {σ : Type*}

/-- The `(k, ℓ)`-shifted partial derivative subspace
`span_R { x^β · D^α(f) : |α| = k, |β| ≤ ℓ }`, using characteristic-free Hasse derivatives
`mvHasseDeriv`. -/
@[expose] noncomputable def shiftedPartialSpace (R : Type*) [CommSemiring R] {σ : Type*}
    (k ℓ : ℕ) (f : MvPolynomial σ R) : Submodule R (MvPolynomial σ R) :=
  Submodule.span R
    { p | ∃ (α β : σ →₀ ℕ), α.degree = k ∧ β.degree ≤ ℓ ∧
      p = MvPolynomial.monomial β 1 * mvHasseDeriv α f }

/-- The shifted partial derivative dimension measure `Γ_{k, ℓ}(f) = finrank_F ⟨∂^{=k} f⟩_{≤ ℓ}`. -/
@[expose] noncomputable def shiftedPartialDim (F : Type*) [Field F] {σ : Type*}
    (k ℓ : ℕ) (f : MvPolynomial σ F) : ℕ :=
  Module.finrank F (shiftedPartialSpace F k ℓ f)

theorem monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace {k ℓ : ℕ} (f : MvPolynomial σ R)
    {α β : σ →₀ ℕ} (hα : α.degree = k) (hβ : β.degree ≤ ℓ) :
    MvPolynomial.monomial β 1 * mvHasseDeriv α f ∈ shiftedPartialSpace R k ℓ f :=
  Submodule.subset_span ⟨α, β, hα, hβ, rfl⟩

theorem shiftedPartialSpace_smul_le (k ℓ : ℕ) (c : R) (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ (c • f) ≤ shiftedPartialSpace R k ℓ f := by
  rw [shiftedPartialSpace, Submodule.span_le]
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  rw [mvHasseDeriv_smul, mul_smul_comm]
  exact Submodule.smul_mem _ c (monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace f hα hβ)

theorem shiftedPartialSpace_add_le (k ℓ : ℕ) (f g : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ (f + g) ≤
      shiftedPartialSpace R k ℓ f ⊔ shiftedPartialSpace R k ℓ g := by
  rw [shiftedPartialSpace, Submodule.span_le]
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  rw [mvHasseDeriv_add, mul_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace f hα hβ))
    (Submodule.mem_sup_right (monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace g hα hβ))

theorem shiftedPartialDim_eq_zero_of_totalDegree_lt {k ℓ : ℕ} {f : MvPolynomial σ F}
    (hf : f.totalDegree < k) : shiftedPartialDim F k ℓ f = 0 := by
  have hbot : shiftedPartialSpace F k ℓ f = ⊥ := by
    rw [eq_bot_iff, shiftedPartialSpace, Submodule.span_le]
    rintro _ ⟨α, β, hα, _, rfl⟩
    rw [mvHasseDeriv_eq_zero_of_totalDegree_lt
      (by change f.totalDegree < α.degree; rw [hα]; exact hf), mul_zero]
    exact Submodule.zero_mem _
  rw [shiftedPartialDim, hbot, finrank_bot]

/-- The number of `σ`-indexed multi-indices of total degree at most `d` equals
`choose (|σ| + d) |σ|`. -/
theorem card_biUnion_finsuppAntidiag [Fintype σ] [DecidableEq σ] (d : ℕ) :
    ((Finset.range (d + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)).card =
      Nat.choose (Fintype.card σ + d) (Fintype.card σ) := by
  rw [Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    rw [Nat.sum_range_multichoose, add_comm d (Fintype.card σ)]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun s ha hb => hab ?_
    rw [Finset.mem_finsuppAntidiag] at ha hb
    exact ha.1.symm.trans hb.1

private theorem shiftedPartialSpace_eq_span_finset [Fintype σ] [DecidableEq σ]
    (k ℓ : ℕ) (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ f =
      Submodule.span R
        ((fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => MvPolynomial.monomial p.2 1 * mvHasseDeriv p.1 f) ''
          (((Finset.univ : Finset σ).finsuppAntidiag k ×ˢ
            ((Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)) :
              Finset _) : Set _)) := by
  rw [shiftedPartialSpace]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_finsuppAntidiag, Finset.mem_biUnion, Finset.mem_range, Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact ⟨(α, β), ⟨⟨hα, Finset.subset_univ _⟩,
      ⟨∑ i : σ, β i, Nat.lt_succ_of_le hβ, rfl, Finset.subset_univ _⟩⟩, rfl⟩
  · rintro ⟨⟨α, β⟩, ⟨⟨hα, _⟩, ⟨d, hd, hβeq, _⟩⟩, rfl⟩
    exact ⟨α, β, hα, hβeq.symm ▸ Nat.lt_succ_iff.mp hd, rfl⟩

/-- `shiftedPartialSpace F k ℓ f` is finite-dimensional whenever the variable index type `σ`
is finite. -/
instance finiteDimensional_shiftedPartialSpace [Finite σ] (k ℓ : ℕ)
    (f : MvPolynomial σ F) : Module.Finite F (shiftedPartialSpace F k ℓ f) := by
  classical
  cases nonempty_fintype σ
  rw [shiftedPartialSpace_eq_span_finset]
  exact Module.Finite.span_of_finite F (Set.Finite.image _ (Finset.finite_toSet _))

/-- Subadditivity of `shiftedPartialDim`. -/
theorem shiftedPartialDim_add_le [Finite σ] (k ℓ : ℕ) (f g : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (f + g) ≤
      shiftedPartialDim F k ℓ f + shiftedPartialDim F k ℓ g := by
  have := finiteDimensional_shiftedPartialSpace k ℓ f
  have := finiteDimensional_shiftedPartialSpace k ℓ g
  calc
    shiftedPartialDim F k ℓ (f + g)
      ≤ Module.finrank F (↥(shiftedPartialSpace F k ℓ f ⊔ shiftedPartialSpace F k ℓ g)) :=
        Submodule.finrank_mono (shiftedPartialSpace_add_le k ℓ f g)
    _ ≤ shiftedPartialDim F k ℓ f + shiftedPartialDim F k ℓ g := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (shiftedPartialSpace F k ℓ f) (shiftedPartialSpace F k ℓ g)
        rw [shiftedPartialDim, shiftedPartialDim]
        omega

/-- Finite-sum subadditivity of `shiftedPartialDim`. -/
theorem shiftedPartialDim_sum_le [Finite σ] {ι : Type*} (s : Finset ι) (k ℓ : ℕ)
    (g : ι → MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, g i) ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hbot : shiftedPartialSpace F k ℓ (0 : MvPolynomial σ F) = ⊥ := by
      rw [eq_bot_iff, shiftedPartialSpace, Submodule.span_le]
      rintro _ ⟨α, β, _, _, rfl⟩
      simp
    rw [shiftedPartialDim, hbot, finrank_bot]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (shiftedPartialDim_add_le k ℓ _ _).trans (Nat.add_le_add_left ih _)

/-- Trivial monomial-space upper bound: `Γ_{k, ℓ}(f) ≤ choose (|σ| + ℓ + (deg f - k)) |σ|`. -/
theorem shiftedPartialDim_le_card_monomials [Fintype σ] (k ℓ : ℕ) (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ f ≤
      Nat.choose (Fintype.card σ + (ℓ + (f.totalDegree - k))) (Fintype.card σ) := by
  classical
  let M := ℓ + (f.totalDegree - k)
  let B : Finset (σ →₀ ℕ) :=
    (Finset.range (M + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
  let G : Finset (MvPolynomial σ F) := B.image fun d => MvPolynomial.monomial d (1 : F)
  have hsub : shiftedPartialSpace F k ℓ f ≤ Submodule.span F (G : Set (MvPolynomial σ F)) := by
    rw [shiftedPartialSpace, Submodule.span_le]
    rintro _ ⟨α, β, hα, hβ, rfl⟩
    set g := MvPolynomial.monomial β (1 : F) * mvHasseDeriv α f
    have hdeg : g.totalDegree ≤ M := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.monomial β (1 : F)).totalDegree ≤ ℓ := by
        rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
        exact hβ
      have h2 : (mvHasseDeriv α f).totalDegree ≤ f.totalDegree - k := by
        have := totalDegree_mvHasseDeriv_le (R := F) α f
        change _ ≤ f.totalDegree - α.degree at this
        rwa [hα] at this
      omega
    have hsum : g = ∑ d ∈ g.support, g.coeff d • MvPolynomial.monomial d (1 : F) := by
      conv_lhs => rw [g.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsum]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hd_deg : d.degree ≤ M := (MvPolynomial.le_totalDegree hd).trans hdeg
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, Finset.mem_biUnion.mpr
      ⟨d.degree, Finset.mem_range.mpr (Nat.lt_succ_of_le hd_deg),
        Finset.mem_finsuppAntidiag.mpr ⟨by rw [← Finsupp.degree_eq_sum], Finset.subset_univ _⟩⟩,
      rfl⟩)
  calc
    shiftedPartialDim F k ℓ f
      ≤ Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) :=
        Submodule.finrank_mono hsub
    _ ≤ G.card := by simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
    _ ≤ B.card := Finset.card_image_le
    _ = Nat.choose (Fintype.card σ + M) (Fintype.card σ) := card_biUnion_finsuppAntidiag M

end ShiftedPartial

/-! ### 2. Laurent-series border semicontinuity -/

section BorderSemicontinuity

private theorem coeff_mul_zero_of_nonneg {K : Type*} [CommRing K] {a b : K⸨X⸩}
    (ha : ∀ i : ℤ, i < 0 → a.coeff i = 0) (hb : ∀ i : ℤ, i < 0 → b.coeff i = 0) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  have hother : ∀ p ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support 0, p ≠ (0, 0) →
      a.coeff p.1 * b.coeff p.2 = 0 := by
    rintro ⟨x, y⟩ hxy hne
    have hsum : x + y = 0 := (Finset.mem_antidiagonal.mp hxy).2.2
    rcases lt_or_ge x 0 with hx | hx
    · rw [ha x hx, zero_mul]
    · rcases lt_or_ge y 0 with hy | hy
      · rw [hb y hy, mul_zero]
      · exact (hne (Prod.ext (by omega) (by omega))).elim
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support 0
  · exact Finset.sum_eq_single (0, 0) hother fun h => (h h0).elim
  · have hprod0 : a.coeff 0 * b.coeff 0 = 0 := by
      by_contra hne
      exact h0 (Finset.mem_antidiagonal.mpr
        ⟨(HahnSeries.mem_support a 0).mpr (left_ne_zero_of_mul hne),
          (HahnSeries.mem_support b 0).mpr (right_ne_zero_of_mul hne), add_zero 0⟩)
    rw [hprod0]
    exact Finset.sum_eq_zero fun p hp =>
      if hp0 : p = (0, 0) then hp0 ▸ hprod0 else hother p hp hp0

/-- `mvHasseDeriv α` preserves Laurent-series border approximation (`Approximates`). -/
theorem mvHasseDeriv_approximates {K : Type*} [CommRing K] {σ : Type*}
    (α : σ →₀ ℕ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (h : Approximates Q P) :
    Approximates (mvHasseDeriv α Q) (mvHasseDeriv α P) := by
  intro d i hi
  rw [coeff_mvHasseDeriv, coeff_mvHasseDeriv, ← nsmul_eq_mul, HahnSeries.coeff_nsmul,
    Pi.smul_apply, nsmul_eq_mul, h (d + α) i hi]
  split_ifs <;> simp

private theorem monomial_mul_approximates {K : Type*} [CommRing K] {σ : Type*}
    (β : σ →₀ ℕ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (h : Approximates Q P) :
    Approximates (MvPolynomial.monomial β 1 * Q) (MvPolynomial.monomial β 1 * P) := by
  classical
  intro d i hi
  simp only [MvPolynomial.coeff_monomial_mul', one_mul]
  by_cases hβ : β ≤ d
  · simp only [hβ, ↓reduceIte]
    exact h (d - β) i hi
  · simp [hβ]

private theorem linearIndependent_of_approximates {K : Type*} [Field K] {σ : Type*} {r : ℕ}
    {wQ : Fin r → MvPolynomial σ K⸨X⸩} {uP : Fin r → MvPolynomial σ K}
    (happrox : ∀ j : Fin r, Approximates (wQ j) (uP j))
    (hind : LinearIndependent K uP) :
    LinearIndependent K⸨X⸩ wQ := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨j₀, hj₀⟩ := hne
  let S : Finset (Fin r) := Finset.univ.filter fun j => c j ≠ 0
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  let S_ord : Finset ℤ := S.image fun j => (c j).order
  let m : ℤ := S_ord.min' (hS.image _)
  obtain ⟨j₁, hj₁S, hj₁m⟩ : ∃ j₁ ∈ S, (c j₁).order = m :=
    Finset.mem_image.mp (Finset.min'_mem S_ord (hS.image _))
  let t : K⸨X⸩ := HahnSeries.single (-m) (1 : K)
  let μ : Fin r → K⸨X⸩ := fun j => t * c j
  have hμ_nn : ∀ j (i : ℤ), i < 0 → (μ j).coeff i = 0 := fun j i hi => by
    by_cases hcj : c j = 0
    · simp [μ, hcj]
    · have hm : m ≤ (c j).order :=
        Finset.min'_le S_ord _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ j, hcj⟩))
      rw [show μ j = t * c j from rfl, show i = (i + m) + (-m) by omega,
        HahnSeries.coeff_single_mul_add, one_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hμ_j1 : (μ j₁).coeff 0 ≠ 0 := by
    rw [show μ j₁ = t * c j₁ from rfl, show (0 : ℤ) = m + (-m) by omega,
      HahnSeries.coeff_single_mul_add, one_mul, ← hj₁m, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hj₁S).2
  have hrel_t : ∑ j : Fin r, μ j • wQ j = 0 := by
    calc ∑ j : Fin r, μ j • wQ j = t • ∑ j : Fin r, c j • wQ j := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => (smul_smul ..).symm
      _ = 0 := by rw [hc, smul_zero]
  have hrel_P : ∑ j : Fin r, (μ j).coeff 0 • uP j = 0 := by
    ext d
    have h0 : ((∑ j : Fin r, μ j • wQ j).coeff d).coeff 0 = 0 := by rw [hrel_t]; simp
    rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum] at h0
    rw [MvPolynomial.coeff_sum, show (0 : MvPolynomial σ K).coeff d = 0 from rfl, ← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [coeff_mul_zero_of_nonneg (hμ_nn j) (fun i hi => by
      simpa [show i ≠ 0 by omega] using happrox j d i hi.le)]
    simpa using congrArg ((μ j).coeff 0 * ·) (happrox j d 0 le_rfl).symm
  exact hμ_j1 (Fintype.linearIndependent_iff.mp hind (fun j => (μ j).coeff 0) hrel_P j₁)

/-- **`ε`-adic border semicontinuity of `Γ_{k, ℓ}`**: if `Q ∈ K⸨X⸩[σ]` approximates `P ∈ K[σ]`
in the Laurent-series border sense (`Approximates Q P`), then
`shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K⸨X⸩ k ℓ Q`. -/
theorem Approximates.shiftedPartialDim_le {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (k ℓ : ℕ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (hQP : Approximates Q P) :
    shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K⸨X⸩ k ℓ Q := by
  classical
  cases nonempty_fintype σ
  have := finiteDimensional_shiftedPartialSpace k ℓ Q
  let genIdx :=
    (Finset.univ : Finset σ).finsuppAntidiag k ×ˢ
      ((Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·))
  let vP : genIdx → MvPolynomial σ K := fun p =>
    MvPolynomial.monomial p.val.2 1 * mvHasseDeriv p.val.1 P
  let vQ : genIdx → MvPolynomial σ K⸨X⸩ := fun p =>
    MvPolynomial.monomial p.val.2 1 * mvHasseDeriv p.val.1 Q
  have hvP_span : Submodule.span K (Set.range vP) = shiftedPartialSpace K k ℓ P := by
    rw [shiftedPartialSpace_eq_span_finset]
    congr 1
    ext x
    simp [vP, genIdx]
  let eIdx := Fintype.equivFin genIdx
  obtain ⟨r, a, _, hspan_sub, hind_sub⟩ :=
    Submodule.exists_linearIndependent_fin_comp K (vP ∘ eIdx.symm)
  have hfin_eq : shiftedPartialDim K k ℓ P = r := by
    rw [shiftedPartialDim, ← hvP_span, ← Set.image_univ, ← eIdx.symm.range_eq_univ,
      ← Set.range_comp, ← hspan_sub]
    exact (Module.finrank_eq_card_basis (Module.Basis.span hind_sub)).trans (Fintype.card_fin r)
  let wQ : Fin r → MvPolynomial σ K⸨X⸩ := (vQ ∘ eIdx.symm) ∘ a
  have hwQ_mem : ∀ j : Fin r, wQ j ∈ shiftedPartialSpace K⸨X⸩ k ℓ Q := fun j => by
    have hp := (eIdx.symm (a j)).property
    simp only [genIdx, Finset.mem_product, Finset.mem_finsuppAntidiag, Finset.mem_biUnion,
      Finset.mem_range] at hp
    obtain ⟨d, hd, hβeq, _⟩ := hp.2
    exact monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace Q
      (by rw [Finsupp.degree_eq_sum]; exact hp.1.1)
      (by rw [Finsupp.degree_eq_sum, hβeq]; exact Nat.lt_succ_iff.mp hd)
  have hind_Q : LinearIndependent K⸨X⸩ wQ := linearIndependent_of_approximates
    (fun j => monomial_mul_approximates _ (mvHasseDeriv_approximates _ hQP)) hind_sub
  rw [hfin_eq, shiftedPartialDim]
  exact (Fintype.card_fin r).symm ▸
    (LinearIndependent.of_comp (shiftedPartialSpace K⸨X⸩ k ℓ Q).subtype hind_Q :
      LinearIndependent K⸨X⸩ fun j : Fin r =>
        (⟨wQ j, hwQ_mem j⟩ : shiftedPartialSpace K⸨X⸩ k ℓ Q)).fintype_card_le_finrank

end BorderSemicontinuity

end Cslib.Circuits.Arithmetic
