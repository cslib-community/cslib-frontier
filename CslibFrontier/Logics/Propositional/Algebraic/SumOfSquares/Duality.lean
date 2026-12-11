/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converse pseudo-expectation duality for sum-of-squares and Positivstellensatz

Over `ℝ` in finitely many variables, the easy direction of sum-of-squares duality says that a
degree-`d` pseudo-expectation (`SOS.PseudoExpectation` or `SOS.Psatz.PseudoExpectation`) rules out
refutations of degree at most `d` (`SOS.PseudoExpectation.not_refutableInDegree`,
`SOS.Psatz.PseudoExpectation.not_refutableInDegree`). This module formalizes the **converse**
direction via Hahn–Banach hyperplane separation (`geometric_hahn_banach_closed_point`), using the
algebraic cone `SOS.Psatz.cone` from `SumOfSquares.Positivstellensatz`:

1. **General-domain closure duality:** For arbitrary inequality and equation constraints
   `I, E : Set (MvPolynomial σ ℝ)` over finitely many variables `σ`, the hyperplane-separation step
   underlying [Barak and Steurer, lecture "The sos algorithm over general domains", Theorem 8,
   pp. 4–5][BarakSteurer2016] characterizes pseudo-expectation feasibility and universal
   nonnegativity via the coefficient-wise closure of `SOS.Psatz.cone I E d`:
   - A degree-`d` pseudo-expectation exists iff `-1` lies outside the coefficient-wise closure of
     `cone I E d` (`SOS.Psatz.exists_pseudoExpectation_iff_not_approx_refutable`).
   - Whenever a degree-`d` pseudo-expectation exists, a degree-`≤ d` polynomial `p` satisfies
     `0 ≤ P p` for all degree-`d` pseudo-expectations `P` iff `p` lies in the closure of
     `cone I E d` (`SOS.Psatz.forall_pseudoExpectation_apply_nonneg_iff`).
   Without a boundedness/Archimedean condition, `-1` can lie in the closure of the cone without
   lying in the cone itself.

2. **Exact refutation duality and `+ ε` certifiability under order units and Archimedean/Boolean
   domains:** Following the Archimedean `+ ε` duality theorem
   [Barak and Steurer, lecture "The sos algorithm over general domains", Theorem 8,
   pp. 4–5][BarakSteurer2016] and the order-unit / squared-variable-bound route of
   [Atserias and Hakoniemi, Section 5, Theorem 19 and Lemmas 20–22,
   pp. 24:15–24:17][AtseriasHakoniemi2019], whenever a degree-`≤ d` subspace `W` contains
   `cone I E d` and `1` is an order unit for `cone I E d` in `W`
   (`∀ w ∈ W, ∃ M ≥ 0, C M - w ∈ cone I E d`), closure drops completely:
   - `Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d`
     (`SOS.Psatz.exists_pseudoExpectation_iff_of_orderUnit`), and
   - `(∀ P, 0 ≤ P p) ↔ ∀ ε > 0, p + C ε ∈ cone I E d` unconditionally (without needing a
     feasibility premise, `SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_orderUnit`).
   Concrete instantiations without external subspace hypotheses cover:
   - **CNF box constraints** `X v, 1 - X v ∈ I` for every degree `d : ℕ`, including
     `SOS.Psatz.cnfIneqs φ` (`SOS.Psatz.exists_pseudoExpectation_iff_of_box`,
     `SOS.Psatz.exists_pseudoExpectation_cnfIneqs_iff`);
   - **Archimedean squared-variable and ball bounds** `C R - X v ^ 2 ∈ cone I E 2` and
     `C R - ∑ v, X v ^ 2 ∈ I` whenever `Even d` or all `f ∈ I` have even total degree
     (`SOS.Psatz.exists_pseudoExpectation_iff_of_sq_bounded`,
     `SOS.Psatz.exists_pseudoExpectation_iff_of_ball`);
   - **Equations-only `SOS` refutation duality (`f = -1` case)** for every `d : ℕ` (even or odd)
     under squared-variable bounds, and specifically for `{0, 1}` Boolean axioms
     `X v ^ 2 - X v ∈ F`, `±1` axioms `X v ^ 2 - 1 ∈ F`, and `ParitySystem.toPolys ℝ P`
     (`SOS.exists_pseudoExpectation_iff_of_sq_bounded`,
     `SOS.exists_pseudoExpectation_iff_of_boolAxioms`,
     `SOS.exists_pseudoExpectation_iff_of_pmOne`,
     `ParitySystem.exists_pseudoExpectation_toPolys_iff`). Note that for the `{0, 1}` and `{±1}`
     hypercubes these prove the refutation case (`f = -1`), matching the duality gap noted in
     `SumOfSquares.Basic`, rather than the arbitrary-`f` exact (`ε = 0`) statement of
     [Barak and Steurer, lecture "Mathematical definitions", Theorem 19, p. 7][BarakSteurer2016].

## Main results

* `Cslib.Logic.PL.SOS.Psatz.convex_cone`: convexity of `cone I E d` over `ℝ`.
* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_not_approx_refutable`,
  `Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_not_approx_refutable`: general-domain closure
  duality for case `f = -1`.
* `Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_iff`,
  `Cslib.Logic.PL.SOS.forall_pseudoExpectation_apply_nonneg_iff`: general-domain closure duality
  for arbitrary degree-`≤ d` polynomials.
* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_orderUnit`,
  `Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_orderUnit`: exact refutation
  duality and `+ ε` certifiability under a degree-`≤ d` order unit.
* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_box`,
  `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_cnfIneqs_iff`: exact refutation duality for
  box and CNF Positivstellensatz in every degree.
* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_sq_bounded`,
  `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_ball`: exact Archimedean
  Positivstellensatz refutation duality ([Barak and Steurer, lecture "The sos algorithm over
  general domains", Theorem 8, pp. 4–5][BarakSteurer2016]; [Atserias and Hakoniemi, Section 5,
  Theorem 19, pp. 24:15–24:17][AtseriasHakoniemi2019]).
* `Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_of_boolAxioms`,
  `Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_of_pmOne`,
  `Cslib.Logic.PL.ParitySystem.exists_pseudoExpectation_toPolys_iff`: exact `SOS` refutation
  duality (`f = -1` case) in every degree on `{0, 1}^n` and `{±1}^n`.

## References

* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
* [A. Atserias, T. Hakoniemi, *Size-Degree Trade-Offs for Sums-of-Squares and Positivstellensatz
  Proofs*, CCC 2019][AtseriasHakoniemi2019]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset

namespace SOS.Psatz

/-- Over `ℝ`, `cone I E d` is convex. -/
theorem convex_cone {σ : Type*} (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Convex ℝ (cone I E d) := fun _ hx _ hy _ _ ha hb _ =>
  add_mem_cone (smul_mem_cone ha hx) (smul_mem_cone hb hy)

/-! ## General-domain duality via Hahn–Banach separation -/

section GeneralDomain

variable {σ : Type*}

/-- Master Hahn–Banach separation lemma on a finite-dimensional degree-`≤ d` subspace `W`:
if `w₀ : W` lies outside the closure of `cone I E d` inside `W` (in the finite basis `b`),
then there exists a linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` that is nonnegative on
`cone I E d`, vanishes on degree-`≤ d` multiples of `E`, and is strictly negative on `w₀`. -/
private theorem exists_linearMap_nonneg_of_notMem_closure {ι : Type*} [Finite ι]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ)) (b : Module.Basis ι ℝ W)
    (hW_le : W ≤ restrictTotalDegree σ ℝ d)
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    {w₀ : W}
    (hw₀ : b.equivFun w₀ ∉
      closure (b.equivFun '' {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d})) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      (∀ p ∈ cone I E d, 0 ≤ L p) ∧
      (∀ g ∈ E, ∀ q : MvPolynomial σ ℝ, (q * g).totalDegree ≤ d → L (q * g) = 0) ∧
      L w₀ < 0 := by
  have := Fintype.ofFinite ι
  let S : Set W := {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d}
  let C : Set (ι → ℝ) := b.equivFun '' S
  have hS_conv : Convex ℝ S := fun _ hx _ hy _ _ ha hb _ =>
    add_mem_cone (smul_mem_cone ha hx) (smul_mem_cone hb hy)
  have hC_conv : Convex ℝ C := hS_conv.linear_image b.equivFun.toLinearMap
  obtain ⟨f, s, hfC, hfw⟩ :=
    geometric_hahn_banach_closed_point hC_conv.closure isClosed_closure hw₀
  have hs_pos : 0 < s := by
    have h0f := hfC 0 (subset_closure ⟨0, zero_mem_cone, map_zero _⟩)
    rwa [map_zero] at h0f
  have hf_nonpos : ∀ y ∈ C, f y ≤ 0 := fun y hy => by
    by_contra hy_pos
    push Not at hy_pos
    rcases hy with ⟨w, hw, rfl⟩
    have hlt := hfC _ (subset_closure
      ⟨(s / f (b.equivFun w)) • w, smul_mem_cone (div_pos hs_pos hy_pos).le hw, map_smul _ _ _⟩)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy_pos.ne'] at hlt
    exact lt_irrefl s hlt
  let gW : W →ₗ[ℝ] ℝ := (-f.toLinearMap).comp b.equivFun.toLinearMap
  obtain ⟨LV, hLV⟩ := gW.exists_extend
  let L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ := LV.comp (truncateTotalDegreeₗ d)
  have hL_W (w : W) : L (w : MvPolynomial σ ℝ) = -f (b.equivFun w) := by
    have hdeg : (w : MvPolynomial σ ℝ).totalDegree ≤ d :=
      (mem_restrictTotalDegree σ d _).1 (hW_le w.property)
    dsimp only [L, LinearMap.comp_apply]
    rw [truncateTotalDegreeₗ_apply, truncateTotalDegree_eq_self hdeg]
    exact LinearMap.ext_iff.1 hLV w
  have hL_cone (p : MvPolynomial σ ℝ) (hp : p ∈ cone I E d) : 0 ≤ L p := by
    rw [show p = ((⟨p, hC_sub p hp⟩ : W) : MvPolynomial σ ℝ) from rfl, hL_W, neg_nonneg]
    exact hf_nonpos _ ⟨⟨p, hC_sub p hp⟩, hp, rfl⟩
  refine ⟨L, hL_cone, fun g hg q hqg => ?_, by rw [hL_W]; linarith⟩
  have h1 := hL_cone (q * g) (mul_mem_cone_of_mem_E hg hqg)
  have h2 := hL_cone (-(q * g)) (by
    rw [← neg_mul]
    exact mul_mem_cone_of_mem_E hg (by simpa [neg_mul] using hqg))
  rw [map_neg] at h2
  linarith

private noncomputable def scalePseudoExpectation
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL_cone : ∀ p ∈ cone I E d, 0 ≤ L p)
    (hL_eq : ∀ g ∈ E, ∀ q : MvPolynomial σ ℝ, (q * g).totalDegree ≤ d → L (q * g) = 0)
    (hL_one : 0 < L 1) : PseudoExpectation I E d where
  toLinearMap := (L 1)⁻¹ • L
  map_one := by simp [hL_one.ne']
  map_sq_mul_prod_nonneg S s hS hd := by
    classical
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 hL_one.le) (hL_cone _ ?_)
    simpa [Summand.toPoly_def] using
      summand_toPoly_mem_cone (I := I) (E := E) (t := ⟨S, 1, s⟩) hS zero_le_one
        (by simpa [Summand.degree_def] using hd)
  map_mul_eq_zero g hg q hqg := by simp [hL_eq g hg q hqg]

private theorem exists_shiftPseudoExpectation
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (P₀ : PseudoExpectation I E d)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL_cone : ∀ p ∈ cone I E d, 0 ≤ L p)
    (hL_eq : ∀ g ∈ E, ∀ q : MvPolynomial σ ℝ, (q * g).totalDegree ≤ d → L (q * g) = 0)
    {p : MvPolynomial σ ℝ} (hp : L p < 0) :
    ∃ P : PseudoExpectation I E d, P.toLinearMap p < 0 := by
  by_cases hL1 : 0 < L 1
  · refine ⟨scalePseudoExpectation L hL_cone hL_eq hL1, ?_⟩
    simp only [scalePseudoExpectation, LinearMap.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hL1) hp
  · have hL1_eq : L 1 = 0 := le_antisymm (not_lt.1 hL1) (hL_cone 1 one_mem_cone)
    let t : ℝ := (|P₀.toLinearMap p| + 1) / (-L p)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.2 hp)
    refine ⟨{
      toLinearMap := P₀.toLinearMap + t • L
      map_one := by simp [P₀.map_one, hL1_eq]
      map_sq_mul_prod_nonneg := fun S s hS hd => by
        classical
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have hp2 := hL_cone (s ^ 2 * ∏ f ∈ S, f) (by
          simpa [Summand.toPoly_def] using
            summand_toPoly_mem_cone (I := I) (E := E) (t := ⟨S, 1, s⟩) hS zero_le_one
              (by simpa [Summand.degree_def] using hd))
        exact add_nonneg (P₀.map_sq_mul_prod_nonneg S s hS hd) (mul_nonneg ht_pos.le hp2)
      map_mul_eq_zero := fun g hg q hqg => by
        simp [P₀.map_mul_eq_zero g hg q hqg, hL_eq g hg q hqg]
    }, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hmul : t * L p = -(|P₀.toLinearMap p| + 1) := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_pos.2 hp).ne']
      ring
    rw [hmul]
    linarith [le_abs_self (P₀.toLinearMap p)]

private theorem eq_sum_of_totalDegree_le (d : ℕ)
    [Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}]
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) :
    p = ∑ m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d},
      p.coeff m.val • monomial m.val 1 := by
  classical
  ext m
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  by_cases hm : m.sum (fun _ e => e) ≤ d
  · rw [Finset.sum_eq_single ⟨m, hm⟩
      (fun m' _ hm' => ite_eq_right (fun h : m'.val = m => absurd (Subtype.ext h) hm'))
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · rw [Finset.sum_eq_zero
        (fun m' _ => ite_eq_right (fun h : m'.val = m => absurd (h ▸ m'.property) hm)),
      coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hp (Nat.lt_of_not_le hm))]

private theorem abs_apply_lt_of_coeff_lt {d : ℕ}
    [Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}]
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {r : MvPolynomial σ ℝ} (hr : r.totalDegree ≤ d)
    {η : ℝ} (hη : 0 < η)
    (hcoeff : ∀ m, |r.coeff m| <
      η / ((∑ m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d},
        |L (monomial m.val 1)|) + 1)) :
    |L r| < η := by
  let S := ∑ m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}, |L (monomial m.val 1)|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [eq_sum_of_totalDegree_le d hr, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hterm : ∑ m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d},
      |L (r.coeff m.val • monomial m.val 1)| ≤
      ∑ m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d},
        (η / (S + 1)) * |L (monomial m.val 1)| :=
    Finset.sum_le_sum fun m _ => by
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hcoeff m.val).le (abs_nonneg _)
  have hsum_lt : (η / (S + 1)) * S < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  exact hterm.trans_lt (by rwa [← Finset.mul_sum])

private theorem nonneg_of_forall_approx_mem_cone [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (hL_cone : ∀ q ∈ cone I E d, 0 ≤ L q)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p - q).coeff m| < ε) :
    0 ≤ L p := by
  classical
  let b : Module.Basis {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} ℝ
      (restrictTotalDegree σ ℝ d) := basisRestrictSupport ℝ _
  have : Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Module.Finite.finite_basis b
  have : Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Fintype.ofFinite _
  let M : ℝ := (∑ m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}, |L (monomial m.val 1)|) + 1
  have hM_nn : 0 ≤ ∑ m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}, |L (monomial m.val 1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨q, hq_cone, hq_coeff⟩ := happrox (δ / M) (div_pos hδ (by linarith))
  have hpq_deg : (p - q).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le hp (totalDegree_le_of_mem_cone hq_cone))
  have hL_lt := abs_apply_lt_of_coeff_lt L hpq_deg hδ (by simpa [M] using hq_coeff)
  have hLq_nn : 0 ≤ L q := hL_cone q hq_cone
  rw [map_sub] at hL_lt
  linarith [(abs_lt.1 hL_lt).1]

private theorem equivFun_notMem_closure_of_far {d : ℕ}
    [Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}]
    {I E : Set (MvPolynomial σ ℝ)}
    {p₀ : MvPolynomial σ ℝ} (hp₀ : p₀.totalDegree ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hfar : ∀ q ∈ cone I E d, ∃ m, ε ≤ |(p₀ - q).coeff m|) :
    let b : Module.Basis {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} ℝ
        (restrictTotalDegree σ ℝ d) := basisRestrictSupport ℝ _
    b.equivFun ⟨p₀, (mem_restrictTotalDegree σ d _).2 hp₀⟩ ∉
      closure (b.equivFun '' {w : restrictTotalDegree σ ℝ d |
        (w : MvPolynomial σ ℝ) ∈ cone I E d}) := by
  have : Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Fintype.ofFinite _
  intro b hcl
  obtain ⟨y, ⟨w, hw_cone, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.1 hcl ε hε
  obtain ⟨m, hm⟩ := hfar (w : MvPolynomial σ ℝ) hw_cone
  have hw_deg : (w : MvPolynomial σ ℝ).totalDegree ≤ d :=
    (mem_restrictTotalDegree σ d _).1 w.property
  by_cases hmB : m ∈ {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}
  · have hpi : ‖b.equivFun ⟨p₀, (mem_restrictTotalDegree σ d _).2 hp₀⟩ - b.equivFun w‖ < ε := by
      simpa [dist_eq_norm] using hy_dist
    have hcoord := (pi_norm_lt_iff hε).1 hpi ⟨m, hmB⟩
    rw [Pi.sub_apply, Real.norm_eq_abs, Module.Basis.equivFun_apply,
      Module.Basis.equivFun_apply] at hcoord
    change |p₀.coeff m - w.val.coeff m| < ε at hcoord
    rw [← AddMonoidAlgebra.coeff_sub_apply] at hcoord
    linarith
  · have hlt : d < m.sum (fun _ e => e) := Nat.lt_of_not_le hmB
    have hm0 : (p₀ - w.val).coeff m = 0 := by
      rw [AddMonoidAlgebra.coeff_sub_apply, coeff_eq_zero_of_totalDegree_lt (hp₀.trans_lt hlt),
        coeff_eq_zero_of_totalDegree_lt (hw_deg.trans_lt hlt), sub_zero]
    rw [hm0, abs_zero] at hm
    linarith

/-- Over finitely many variables `σ`, **general-domain closure duality (case `f = -1`)**:
generalizing the hyperplane-separation step in [Barak and Steurer, lecture "The sos algorithm over
general domains", Theorem 8, pp. 4–5][BarakSteurer2016] to arbitrary constraints `(I, E)` without
an Archimedean bound, a degree-`d` Positivstellensatz pseudo-expectation exists iff `-1` does not
lie in the coefficient-wise closure of `cone I E d`. -/
theorem exists_pseudoExpectation_iff_not_approx_refutable [Finite σ]
    (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Nonempty (PseudoExpectation I E d) ↔
      ¬ ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(q + 1).coeff m| < ε := by
  classical
  let b : Module.Basis {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} ℝ
      (restrictTotalDegree σ ℝ d) := basisRestrictSupport ℝ _
  have : Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Module.Finite.finite_basis b
  have : Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Fintype.ofFinite _
  constructor
  · rintro ⟨P⟩ happrox
    have hneg1 : 0 ≤ P.toLinearMap (-1) := nonneg_of_forall_approx_mem_cone P.toLinearMap
      (fun _ hq => P.nonneg_of_mem_cone hq) (by simp) fun ε hε => by
        obtain ⟨q, hq, hqm⟩ := happrox ε hε
        refine ⟨q, hq, fun m => ?_⟩
        rw [show (-1 - q : MvPolynomial σ ℝ).coeff m = -(q + 1).coeff m by
          simp [sub_eq_add_neg, add_comm], abs_neg]
        exact hqm m
    rw [map_neg, P.map_one] at hneg1
    linarith
  · intro hnot
    push Not at hnot
    obtain ⟨ε, hε, hε_far⟩ := hnot
    have hfar : ∀ q ∈ cone I E d, ∃ m, ε ≤ |((-1 : MvPolynomial σ ℝ) - q).coeff m| := by
      intro q hq
      obtain ⟨m, hm⟩ := hε_far q hq
      refine ⟨m, ?_⟩
      rwa [show (-1 - q : MvPolynomial σ ℝ).coeff m = -(q + 1).coeff m by
        simp [sub_eq_add_neg, add_comm], abs_neg]
    have hw₀ := equivFun_notMem_closure_of_far (I := I) (E := E) (by simp) hε hfar
    obtain ⟨L, hL_cone, hL_eq, hLw₀⟩ :=
      exists_linearMap_nonneg_of_notMem_closure (restrictTotalDegree σ ℝ d) b le_rfl
        (fun _ hp => (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hp)) hw₀
    have hL1 : 0 < L 1 := by
      change L (-(1 : MvPolynomial σ ℝ)) < 0 at hLw₀
      rw [map_neg] at hLw₀
      linarith
    exact ⟨scalePseudoExpectation L hL_cone hL_eq hL1⟩

/-- Over finitely many variables `σ`, **general-domain closure duality (general `p`)**:
generalizing the hyperplane-separation step in [Barak and Steurer, lecture "The sos algorithm over
general domains", Theorem 8, pp. 4–5][BarakSteurer2016] to arbitrary constraints `(I, E)`, assuming
a degree-`d` Positivstellensatz pseudo-expectation exists, a polynomial `p` of degree at most `d`
satisfies `0 ≤ P p` for all degree-`d` pseudo-expectations `P` iff `p` lies in the coefficient-wise
closure of `cone I E d`. -/
theorem forall_pseudoExpectation_apply_nonneg_iff [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hfeas : Nonempty (PseudoExpectation I E d))
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) :
    (∀ P : PseudoExpectation I E d, 0 ≤ P.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p - q).coeff m| < ε := by
  classical
  let b : Module.Basis {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} ℝ
      (restrictTotalDegree σ ℝ d) := basisRestrictSupport ℝ _
  have : Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Module.Finite.finite_basis b
  have : Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Fintype.ofFinite _
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hε_far⟩ := hnot
    have hw₀ := equivFun_notMem_closure_of_far (I := I) (E := E) hp hε hε_far
    obtain ⟨L, hL_cone, hL_eq, hLw₀⟩ :=
      exists_linearMap_nonneg_of_notMem_closure (restrictTotalDegree σ ℝ d) b le_rfl
        (fun _ hq => (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hq)) hw₀
    obtain ⟨P₀⟩ := hfeas
    obtain ⟨P, hPp⟩ := exists_shiftPseudoExpectation P₀ L hL_cone hL_eq (p := p) hLw₀
    exact (not_lt_of_ge (hall P)) hPp
  · intro happrox P
    exact nonneg_of_forall_approx_mem_cone P.toLinearMap
      (fun _ hq => P.nonneg_of_mem_cone hq) hp happrox

end GeneralDomain

/-! ## Order-unit exact duality and interior/closure cone geometry -/

section OrderUnit

variable {σ : Type*}

private theorem unit_mem_interior_of_orderUnit {ι : Type*} [Finite ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis ι ℝ E) {C : Set E}
    (hC0 : (0 : E) ∈ C) (hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hC_smul : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C)
    {u : E} (hu : u ∈ C)
    (hbound : ∀ i : ι, ∃ M : ℝ, 0 ≤ M ∧ M • u + b i ∈ C ∧ M • u - b i ∈ C) :
    b.equivFun u ∈ interior (b.equivFun '' C) := by
  classical
  have := Fintype.ofFinite ι
  choose M hM_nn hM_pos hM_neg using hbound
  let S : ℝ := ∑ i : ι, M i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hM_nn i
  let δ : ℝ := 1 / (S + 1)
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  refine mem_interior.2 ⟨Metric.ball (b.equivFun u) δ, fun y hy => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hδ⟩
  let w : E := b.equivFun.symm y
  have hy_eq : b.equivFun w = y := b.equivFun.apply_symm_apply y
  refine ⟨w, ?_, hy_eq⟩
  let d : ι → ℝ := fun i => y i - b.equivFun u i
  have hd_lt (i : ι) : |d i| < δ := by
    have hpi : ‖y - b.equivFun u‖ < δ := by simpa [dist_eq_norm] using hy
    simpa [d, Pi.sub_apply, Real.norm_eq_abs] using (pi_norm_lt_iff hδ).1 hpi i
  let q : ι → E := fun i => if 0 ≤ d i then M i • u + b i else M i • u - b i
  have hqC (i : ι) : q i ∈ C := by dsimp only [q]; split_ifs <;> [exact hM_pos i; exact hM_neg i]
  have hw_eq : w = (1 - ∑ i : ι, |d i| * M i) • u + ∑ i : ι, |d i| • q i := by
    have hdiff : w - u = ∑ i : ι, d i • b i := by
      have hcoord (i : ι) : b.equivFun (w - u) i = d i := by rw [map_sub, Pi.sub_apply, hy_eq]
      simpa only [hcoord] using (b.sum_equivFun (w - u)).symm
    have hterm (i : ι) : |d i| • q i = (|d i| * M i) • u + d i • b i := by
      dsimp only [q]
      split_ifs with hdi
      · rw [abs_of_nonneg hdi, smul_add, smul_smul]
      · rw [abs_of_neg (lt_of_not_ge hdi), smul_sub, smul_smul]; module
    calc w = u + (w - u) := (add_sub_cancel u w).symm
      _ = (1 : ℝ) • u + ∑ i : ι, d i • b i := by rw [one_smul, hdiff]
      _ = (1 - ∑ i : ι, |d i| * M i) • u +
            ((∑ i : ι, |d i| * M i) • u + ∑ i : ι, d i • b i) := by module
      _ = (1 - ∑ i : ι, |d i| * M i) • u + ∑ i : ι, |d i| • q i := by
          congr 1
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  rw [hw_eq]
  have hcoeff_nn : 0 ≤ 1 - ∑ i : ι, |d i| * M i := by
    have hsum_le : ∑ i : ι, |d i| * M i ≤ δ * S :=
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd_lt i).le (hM_nn i)).trans_eq
        (Finset.mul_sum _ _ _).symm
    have hδS : δ * S ≤ 1 := by
      rw [show δ * S = S / (S + 1) by simp [δ, div_eq_mul_inv, mul_comm]]
      exact (div_le_one (by linarith)).2 (by linarith)
    linarith
  have hsumC : ∑ i : ι, |d i| • q i ∈ C := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [hC0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hC_add _ (hC_smul _ (abs_nonneg _) _ (hqC a)) _ ih
  exact hC_add _ (hC_smul _ hcoeff_nn _ hu) _ hsumC

private theorem neg_mem_of_mem_interior_of_neg_mem_closure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hC_smul : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C)
    {u : E} (hu : u ∈ interior C) (hneg : -u ∈ closure C) : -u ∈ C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu
  obtain ⟨r, hr, hball⟩ := hu
  obtain ⟨c, hcC, hdist⟩ := Metric.mem_closure_iff.1 hneg (r / 2) (half_pos hr)
  let w : E := u - (2 : ℝ) • (c + u)
  have hw_ball : w ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖w - u‖ = ‖-((2 : ℝ) • (c + u))‖ := by simp [w]
      _ = (2 : ℝ) * ‖-u - c‖ := by
          rw [norm_neg, norm_smul, Real.norm_ofNat,
            show c + u = -(-u - c) by abel, norm_neg]
      _ = 2 * dist (-u) c := by rw [dist_eq_norm]
      _ < 2 * (r / 2) := mul_lt_mul_of_pos_left hdist zero_lt_two
      _ = r := mul_div_cancel₀ r two_ne_zero
  have hneg_eq : (2 : ℝ) • c + w = -u := by dsimp only [w]; module
  rw [← hneg_eq]
  exact hC_add _ (hC_smul 2 zero_le_two _ hcC) _ (hball hw_ball)

private theorem add_mem_of_mem_closure_of_mem_interior
    {E : Type*} [NormedAddCommGroup E]
    {C : Set E} (hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    {x u : E} (hx : x ∈ closure C) (hu : u ∈ interior C) : x + u ∈ C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu
  obtain ⟨r, hr, hball⟩ := hu
  obtain ⟨c, hcC, hdist⟩ := Metric.mem_closure_iff.1 hx r hr
  have hsum_eq : c + (u + (x - c)) = x + u := by abel
  rw [← hsum_eq]
  exact hC_add _ hcC _ (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hdist))

private theorem smul_mem_interior_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_smul : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C)
    {u : E} (hu : u ∈ interior C) {c : ℝ} (hc : 0 < c) : c • u ∈ interior C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu
  obtain ⟨r, hr, hball⟩ := hu
  refine mem_interior.2 ⟨Metric.ball (c • u) (c * r), fun y hy => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos hc hr)⟩
  have hy' : c⁻¹ • y ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖c⁻¹ • y - u‖ = ‖c⁻¹ • (y - c • u)‖ := by rw [smul_sub, inv_smul_smul₀ hc.ne']
      _ = c⁻¹ * ‖y - c • u‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
      _ < c⁻¹ * (c * r) := mul_lt_mul_of_pos_left hy (inv_pos.2 hc)
      _ = r := inv_mul_cancel_left₀ hc.ne' r
  simpa [smul_inv_smul₀ hc.ne'] using hC_smul c hc.le _ (hball hy')

private theorem unit_mem_interior_in_subspace
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W)
    (h1W : (1 : MvPolynomial σ ℝ) ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, 0 ≤ M ∧ C M - w ∈ cone I E d) :
    b.equivFun (⟨1, h1W⟩ : W) ∈
      interior (b.equivFun '' {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d}) :=
  unit_mem_interior_of_orderUnit b zero_mem_cone (fun _ hx _ hy => add_mem_cone hx hy)
    (fun _ ht _ hx => smul_mem_cone ht hx) one_mem_cone fun i => by
      obtain ⟨M₁, hM₁, hpos⟩ := hunit (-(b i : MvPolynomial σ ℝ)) (W.neg_mem (b i).property)
      obtain ⟨M₂, hM₂, hneg⟩ := hunit (b i : MvPolynomial σ ℝ) (b i).property
      refine ⟨max M₁ M₂, le_max_of_le_left hM₁, ?_, ?_⟩
      · change max M₁ M₂ • (1 : MvPolynomial σ ℝ) + (b i : MvPolynomial σ ℝ) ∈ cone I E d
        have hsum : max M₁ M₂ • (1 : MvPolynomial σ ℝ) + (b i : MvPolynomial σ ℝ) =
            C (max M₁ M₂ - M₁) + (C M₁ - -(b i : MvPolynomial σ ℝ)) := by
          rw [smul_eq_C_mul, mul_one, map_sub]; ring
        rw [hsum]
        exact add_mem_cone (C_nonneg_mem_cone (sub_nonneg.2 (le_max_left _ _))) hpos
      · change max M₁ M₂ • (1 : MvPolynomial σ ℝ) - (b i : MvPolynomial σ ℝ) ∈ cone I E d
        have hsum : max M₁ M₂ • (1 : MvPolynomial σ ℝ) - (b i : MvPolynomial σ ℝ) =
            C (max M₁ M₂ - M₂) + (C M₂ - (b i : MvPolynomial σ ℝ)) := by
          rw [smul_eq_C_mul, mul_one, map_sub]; ring
        rw [hsum]
        exact add_mem_cone (C_nonneg_mem_cone (sub_nonneg.2 (le_max_right _ _))) hneg

/-- **Order-unit exact refutation duality:** over finitely many variables `σ`, if `W` is a
degree-`≤ d` subspace containing `cone I E d` on which `1` is an order unit
(`∀ w ∈ W, ∃ M ≥ 0, C M - w ∈ cone I E d`), then `cone I E d` is immune to closure gaps at `-1`:
a degree-`d` pseudo-expectation exists iff `(I, E)` has no Positivstellensatz refutation of degree
at most `d` (compare [Atserias and Hakoniemi, Section 5, Theorem 19 and Lemmas 20–22,
pp. 24:15–24:17][AtseriasHakoniemi2019]). -/
theorem exists_pseudoExpectation_iff_of_orderUnit [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (hW_le : W ≤ restrictTotalDegree σ ℝ d)
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, 0 ≤ M ∧ C M - w ∈ cone I E d) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d := by
  refine ⟨fun ⟨P⟩ => P.not_refutableInDegree, fun hnot => ?_⟩
  have : Module.Finite ℝ W :=
    Module.Finite.of_injective (W.inclusion hW_le) (Submodule.inclusion_injective hW_le)
  let b := Module.finBasis ℝ W
  have h1W : (1 : MvPolynomial σ ℝ) ∈ W := hC_sub 1 one_mem_cone
  let S : Set W := {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d}
  have hint := unit_mem_interior_in_subspace W b h1W hunit
  have hw0_not_C : -b.equivFun (⟨1, h1W⟩ : W) ∉ b.equivFun '' S := by
    rintro ⟨w, hw, hweq⟩
    have hw_neg : w = -(⟨1, h1W⟩ : W) := b.equivFun.injective (by simpa [map_neg] using hweq)
    rw [hw_neg] at hw
    exact hnot (neg_one_mem_cone_iff.1 hw)
  have hw0_not_cl : b.equivFun (-(⟨1, h1W⟩ : W)) ∉ closure (b.equivFun '' S) := by
    rw [map_neg]
    intro hcl
    exact hw0_not_C <| neg_mem_of_mem_interior_of_neg_mem_closure
      (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem_cone hx hy, map_add _ _ _⟩)
      (by rintro t ht _ ⟨x, hx, rfl⟩; exact ⟨t • x, smul_mem_cone ht hx, map_smul _ _ _⟩)
      hint hcl
  obtain ⟨L, hL_cone, hL_eq, hLw₀⟩ :=
    exists_linearMap_nonneg_of_notMem_closure W b hW_le hC_sub hw0_not_cl
  have hL1 : 0 < L 1 := by
    change L (-(1 : MvPolynomial σ ℝ)) < 0 at hLw₀
    rw [map_neg] at hLw₀
    linarith
  exact ⟨scalePseudoExpectation L hL_cone hL_eq hL1⟩

/-- **Order-unit `+ ε` certifiability duality** ([Barak and Steurer, lecture "The sos algorithm
over general domains", Theorem 8, pp. 4–5][BarakSteurer2016]; [Atserias and Hakoniemi, Section 5,
Theorem 19, pp. 24:15–24:17][AtseriasHakoniemi2019]): under the hypotheses of
`exists_pseudoExpectation_iff_of_orderUnit`, any `p ∈ W` is nonnegative under all degree-`d`
pseudo-expectations iff `p + C ε ∈ cone I E d` for every `ε > 0`. No feasibility hypothesis is
needed: when no pseudo-expectation exists, `-1 ∈ cone I E d` and the order unit yields
`p + C ε ∈ cone I E d` directly. -/
theorem forall_pseudoExpectation_apply_nonneg_of_orderUnit [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (hW_le : W ≤ restrictTotalDegree σ ℝ d)
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, 0 ≤ M ∧ C M - w ∈ cone I E d)
    {p : MvPolynomial σ ℝ} (hpW : p ∈ W) :
    (∀ P : PseudoExpectation I E d, 0 ≤ P.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε → p + C ε ∈ cone I E d := by
  have map_C_eq {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (h1 : L 1 = 1) (c : ℝ) : L (C c) = c := by
    rw [show C c = c • (1 : MvPolynomial σ ℝ) by rw [smul_eq_C_mul, mul_one],
      map_smul, h1, smul_eq_mul, mul_one]
  constructor
  · intro hall ε hε
    by_cases hfeas : Nonempty (PseudoExpectation I E d)
    · have : Module.Finite ℝ W :=
        Module.Finite.of_injective (W.inclusion hW_le) (Submodule.inclusion_injective hW_le)
      let b := Module.finBasis ℝ W
      have h1W : (1 : MvPolynomial σ ℝ) ∈ W := hC_sub 1 one_mem_cone
      let S : Set W := {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d}
      have hint_half : (ε / 2) • b.equivFun (⟨1, h1W⟩ : W) ∈ interior (b.equivFun '' S) :=
        smul_mem_interior_of_pos
          (by rintro t ht _ ⟨x, hx, rfl⟩; exact ⟨t • x, smul_mem_cone ht hx, map_smul _ _ _⟩)
          (unit_mem_interior_in_subspace W b h1W hunit) (half_pos hε)
      let w_half : W := ⟨p, hpW⟩ + (ε / 2) • ⟨1, h1W⟩
      have hcl_half : b.equivFun w_half ∈ closure (b.equivFun '' S) := by
        by_contra hnot_cl
        obtain ⟨L, hL_cone, hL_eq, hLw⟩ :=
          exists_linearMap_nonneg_of_notMem_closure W b hW_le hC_sub hnot_cl
        obtain ⟨P₀⟩ := hfeas
        obtain ⟨P, hP_neg⟩ := exists_shiftPseudoExpectation P₀ L hL_cone hL_eq (p := w_half.val) hLw
        have hw_val : (w_half : MvPolynomial σ ℝ) = p + C (ε / 2) := by
          simp [w_half, smul_eq_C_mul]
        rw [hw_val, map_add, map_C_eq P.map_one] at hP_neg
        linarith [hall P]
      obtain ⟨w_fin, hw_fin_S, hw_fin_eq⟩ := add_mem_of_mem_closure_of_mem_interior
        (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem_cone hx hy, map_add _ _ _⟩)
        hcl_half hint_half
      have hw_eq : w_half + (ε / 2) • (⟨1, h1W⟩ : W) = w_fin :=
        b.equivFun.injective (by rw [map_add, map_smul, hw_fin_eq])
      have hval : ((w_half + (ε / 2) • (⟨1, h1W⟩ : W) : W) : MvPolynomial σ ℝ) = p + C ε := by
        simp only [Submodule.coe_add, Submodule.coe_smul, w_half]
        rw [smul_eq_C_mul, mul_one, add_assoc, ← map_add, add_halves]
      change ((w_fin : W) : MvPolynomial σ ℝ) ∈ cone I E d at hw_fin_S
      rwa [← hw_eq, hval] at hw_fin_S
    · have hneg1 : (-1 : MvPolynomial σ ℝ) ∈ cone I E d :=
        neg_one_mem_cone_iff.2 (not_not.1 fun hn =>
          hfeas ((exists_pseudoExpectation_iff_of_orderUnit W hW_le hC_sub hunit).2 hn))
      obtain ⟨M, hM, hMp⟩ := hunit (-p) (W.neg_mem hpW)
      have hid : p + C ε = (C M - -p) + M • (-1 : MvPolynomial σ ℝ) + C ε := by
        rw [smul_eq_C_mul]; ring
      rw [hid]
      exact add_mem_cone (add_mem_cone hMp (smul_mem_cone hM hneg1)) (C_nonneg_mem_cone hε.le)
  · intro hcert P
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hP0 := P.nonneg_of_mem_cone (hcert (ε / 2) (half_pos hε))
    rw [map_add, map_C_eq P.map_one] at hP0
    linarith

end OrderUnit

/-! ## Concrete instantiations: CNF box, Archimedean domains, Boolean cube, and `±1` cube -/

section ConcreteDomains

variable {σ : Type*}

private noncomputable def eqSpan (E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ {p | ∃ g ∈ E, ∃ h : MvPolynomial σ ℝ, (h * g).totalDegree ≤ d ∧ h * g = p}

private theorem eqSpan_le_restrictTotalDegree (E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    eqSpan E d ≤ restrictTotalDegree σ ℝ d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, _, h, hdeg, rfl⟩
  exact (mem_restrictTotalDegree σ d _).2 hdeg

private theorem eqSpan_mem_cone (I : Set (MvPolynomial σ ℝ)) {E : Set (MvPolynomial σ ℝ)}
    {d : ℕ} {e : MvPolynomial σ ℝ} (he : e ∈ eqSpan E d) :
    e ∈ cone I E d ∧ -e ∈ cone I E d := by
  rw [eqSpan] at he
  induction he using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨g, hg, h, hdeg, rfl⟩
    refine ⟨mul_mem_cone_of_mem_E hg hdeg, ?_⟩
    rw [← neg_mul]
    exact mul_mem_cone_of_mem_E hg (by simpa [neg_mul] using hdeg)
  | zero => exact ⟨zero_mem_cone, by simpa using zero_mem_cone⟩
  | add _ _ _ _ ih₁ ih₂ =>
    exact ⟨add_mem_cone ih₁.1 ih₂.1, by rw [neg_add]; exact add_mem_cone ih₁.2 ih₂.2⟩
  | smul a x _ ih =>
    rcases le_total 0 a with ha | ha
    · exact ⟨smul_mem_cone ha ih.1, by rw [← smul_neg]; exact smul_mem_cone ha ih.2⟩
    · exact ⟨by rw [show a • x = (-a) • (-x) by simp]; exact smul_mem_cone (by linarith) ih.2,
        by rw [show -(a • x) = (-a) • x by simp]; exact smul_mem_cone (by linarith) ih.1⟩

private theorem orderUnit_of_monomial_two_sided {I E : Set (MvPolynomial σ ℝ)} {d d₀ : ℕ}
    (hmon : ∀ m : σ →₀ ℕ, m.sum (fun _ e => e) ≤ d₀ →
      ∃ M : ℝ, 0 ≤ M ∧ C M + monomial m 1 ∈ cone I E d ∧ C M - monomial m 1 ∈ cone I E d)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d₀) :
    ∃ M : ℝ, 0 ≤ M ∧ C M - p ∈ cone I E d := by
  classical
  have hterm (m : σ →₀ ℕ) (hm : m ∈ p.support) :
      ∃ M : ℝ, 0 ≤ M ∧ C M - p.coeff m • monomial m 1 ∈ cone I E d := by
    obtain ⟨M₀, hM₀, hpos, hneg⟩ := hmon m ((le_totalDegree hm).trans hp)
    refine ⟨|p.coeff m| * M₀, mul_nonneg (abs_nonneg _) hM₀, ?_⟩
    rcases le_total 0 (p.coeff m) with hc | hc
    · rw [abs_of_nonneg hc, show C (p.coeff m * M₀) - p.coeff m • monomial m 1 =
          p.coeff m • (C M₀ - monomial m 1) by simp only [smul_sub, smul_eq_C_mul, map_mul]]
      exact smul_mem_cone hc hneg
    · rw [abs_of_nonpos hc, show C (-p.coeff m * M₀) - p.coeff m • monomial m 1 =
          (-p.coeff m) • (C M₀ + monomial m 1) by
        simp only [smul_add, smul_eq_C_mul, map_mul, map_neg]; ring]
      exact smul_mem_cone (by linarith) hpos
  choose Mf hMf_nn hMf_cone using fun m : p.support => hterm m.val m.property
  refine ⟨∑ m ∈ p.support.attach, Mf m, Finset.sum_nonneg fun m _ => hMf_nn m, ?_⟩
  have hdiff : C (∑ m ∈ p.support.attach, Mf m) - p =
      ∑ m ∈ p.support.attach, (C (Mf m) - p.coeff m.val • monomial m.val 1) := by
    rw [Finset.sum_sub_distrib, map_sum]
    congr 1
    conv_lhs => rw [p.as_sum, ← Finset.sum_attach p.support fun m => monomial m (p.coeff m)]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hdiff]
  exact sum_mem_cone _ fun m _ => hMf_cone m

private theorem mem_cone_sup_of_even_factors {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hdeg : Even d ∨ ∀ f ∈ I, Even f.totalDegree) {p : MvPolynomial σ ℝ}
    (hp : p ∈ cone I E d) : p ∈ eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2)) := by
  rcases hdeg with hd_even | hI_even
  · rw [Nat.mul_div_cancel' (even_iff_two_dvd.1 hd_even)]
    exact Submodule.mem_sup_right
      ((mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hp))
  · obtain ⟨eqs, sums, rfl, heM, heD, hsF, _, hsD⟩ := hp
    refine Submodule.add_mem _ (list_sum_mem ?_) (list_sum_mem ?_)
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ q hq rfl
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨q.2, heM q hq, q.1, heD q hq, rfl⟩)
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ t ht rfl
      refine Submodule.mem_sup_right ((mem_restrictTotalDegree σ (2 * (d / 2)) _).2 ?_)
      have hsum_even : Even (∑ f ∈ t.factors, f.totalDegree) :=
        Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun f hf =>
          hI_even f (hsF t ht hf)
      have ht_even : Even t.degree := by
        rw [Summand.degree_def]
        exact Even.add (even_two_mul _) hsum_even
      obtain ⟨r, hr⟩ := ht_even
      exact t.totalDegree_toPoly_le.trans (by have := hsD t ht; omega)

private theorem eq_zero_of_sum_eq_zero {m : σ →₀ ℕ} (hm : m.sum (fun _ e => e) = 0) : m = 0 := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hne
  have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
  have hle : m v ≤ m.sum (fun _ e => e) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
  omega

private theorem exists_peel_of_sum_eq_succ {m : σ →₀ ℕ} {n : ℕ}
    (hm : m.sum (fun _ e => e) = n + 1) :
    ∃ (v : σ) (m' : σ →₀ ℕ), m = Finsupp.single v 1 + m' ∧ m'.sum (fun _ e => e) = n := by
  have hm_ne : m ≠ 0 := fun h => by simp [h] at hm
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hm_ne
  have hmv : 1 ≤ m v := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
  let m' : σ →₀ ℕ := m - Finsupp.single v 1
  have hm_split : m = Finsupp.single v 1 + m' := by
    ext w
    by_cases hw : w = v
    · subst hw; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, m']; omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw, m']; omega
  have hm'_sum : m'.sum (fun _ e => e) = n := by
    have hsum := congrArg (Finsupp.sum · (fun _ e => e)) hm_split
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at hsum
    omega
  exact ⟨v, m', hm_split, hm'_sum⟩

private theorem box_monomial_mem_cone {I E : Set (MvPolynomial σ ℝ)}
    (hbox : ∀ v : σ, X v ∈ I ∧ 1 - X v ∈ I) :
    ∀ n : ℕ, ∀ m : σ →₀ ℕ, m.sum (fun _ e => e) = n →
      monomial m 1 ∈ cone I E n ∧ 1 - monomial m 1 ∈ cone I E n
  | 0, m, hm => by
    obtain rfl := eq_zero_of_sum_eq_zero hm
    exact ⟨by simpa using one_mem_cone, by simpa using zero_mem_cone⟩
  | n + 1, m, hm => by
    obtain ⟨v, m', hm_split, hm'_sum⟩ := exists_peel_of_sum_eq_succ hm
    obtain ⟨hpos, hneg⟩ := box_monomial_mem_cone hbox n m' hm'_sum
    have hmon : monomial m (1 : ℝ) = X v * monomial m' 1 := by
      rw [hm_split, X, monomial_mul_monomial, one_mul]
    have hXdeg : (X v : MvPolynomial σ ℝ).totalDegree + n ≤ n + 1 := by
      have := totalDegree_X (R := ℝ) v; omega
    have h1Xdeg : (1 - X v : MvPolynomial σ ℝ).totalDegree ≤ n + 1 := by total_degree
    rw [hmon]
    refine ⟨cone_mono le_rfl le_rfl hXdeg (mul_mem_cone_of_mem_I (hbox v).1 hpos), ?_⟩
    rw [show (1 : MvPolynomial σ ℝ) - X v * monomial m' 1 =
        (1 - X v) + X v * (1 - monomial m' 1) by ring]
    exact add_mem_cone (mem_cone_of_mem_I (hbox v).2 h1Xdeg)
      (cone_mono le_rfl le_rfl hXdeg (mul_mem_cone_of_mem_I (hbox v).1 hneg))

/-- **Box-constraint exact Positivstellensatz refutation duality:** over finitely many variables
`σ`, if `X v ∈ I` and `1 - X v ∈ I` for every `v : σ`, then in every degree `d : ℕ`, a degree-`d`
Positivstellensatz pseudo-expectation exists iff `(I, E)` has no degree-`d` refutation. -/
theorem exists_pseudoExpectation_iff_of_box [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hbox : ∀ v : σ, X v ∈ I ∧ 1 - X v ∈ I) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d := by
  refine exists_pseudoExpectation_iff_of_orderUnit (restrictTotalDegree σ ℝ d) le_rfl
    (fun _ hp => (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hp))
    fun w hw => orderUnit_of_monomial_two_sided (fun m hm => ?_)
      ((mem_restrictTotalDegree σ d w).1 hw)
  obtain ⟨hpos, hneg⟩ := box_monomial_mem_cone (E := E) hbox (m.sum fun _ e => e) m rfl
  exact ⟨1, zero_le_one, by
    simpa only [map_one] using add_mem_cone one_mem_cone (cone_mono le_rfl le_rfl hm hpos),
    by simpa only [map_one] using cone_mono le_rfl le_rfl hm hneg⟩

/-- **CNF Positivstellensatz refutation duality:** over finitely many variables `σ`, for every CNF
`φ`, arbitrary equations `E` (such as `booleanAxioms σ ℝ`), and every degree `d : ℕ`, a degree-`d`
Positivstellensatz pseudo-expectation exists iff `(cnfIneqs φ, E)` has no degree-`d`
refutation. -/
theorem exists_pseudoExpectation_cnfIneqs_iff [Finite σ] [DecidableEq σ]
    (φ : CNF σ) (E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Nonempty (PseudoExpectation (cnfIneqs φ) E d) ↔ ¬ RefutableInDegree (cnfIneqs φ) E d :=
  exists_pseudoExpectation_iff_of_box fun v => ⟨X_mem_cnfIneqs φ v, one_sub_X_mem_cnfIneqs φ v⟩

private theorem exists_add_eq_of_sum_le_two_mul (k : ℕ) :
    ∀ n : ℕ, ∀ m : σ →₀ ℕ, m.sum (fun _ e => e) = n → n ≤ 2 * k →
      ∃ a b : σ →₀ ℕ, m = a + b ∧ a.sum (fun _ e => e) ≤ k ∧ b.sum (fun _ e => e) ≤ k
  | 0, m, hm, _ => by
    obtain rfl := eq_zero_of_sum_eq_zero hm
    exact ⟨0, 0, by simp, by simp, by simp⟩
  | n + 1, m, hm, hn => by
    obtain ⟨v, m', hm_split, hm'_sum⟩ := exists_peel_of_sum_eq_succ hm
    obtain ⟨a', b', hm'_eq, ha', hb'⟩ :=
      exists_add_eq_of_sum_le_two_mul k n m' hm'_sum (by omega)
    have hsum_ab : a'.sum (fun _ e => e) + b'.sum (fun _ e => e) = n := by
      rw [hm'_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hm'_sum
      exact hm'_sum
    by_cases ha_lt : a'.sum (fun _ e => e) < k
    · refine ⟨Finsupp.single v 1 + a', b', by rw [hm_split, hm'_eq, add_assoc], ?_, hb'⟩
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
      omega
    · refine ⟨a', Finsupp.single v 1 + b', by rw [hm_split, hm'_eq]; abel, ha', ?_⟩
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
      omega

private theorem sq_bounded_monomial_sq {I E : Set (MvPolynomial σ ℝ)} {d k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d)
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2) :
    ∀ n : ℕ, n ≤ k → ∀ s : σ →₀ ℕ, s.sum (fun _ e => e) = n →
      ∃ M : ℝ, 0 ≤ M ∧ C M - (monomial s 1) ^ 2 ∈ cone I E d
  | 0, _, s, hs => by
    obtain rfl := eq_zero_of_sum_eq_zero hs
    exact ⟨1, zero_le_one, by simpa using zero_mem_cone⟩
  | n + 1, hn, s, hs => by
    obtain ⟨v, s', hs_split, hs'_sum⟩ := exists_peel_of_sum_eq_succ hs
    obtain ⟨M', hM', hM'_cone⟩ := sq_bounded_monomial_sq hk1 hk2 hsq n (by omega) s' hs'_sum
    obtain ⟨R, hR_cone⟩ := hsq v
    let R' : ℝ := max R 0
    have hR'_nn : 0 ≤ R' := le_max_right R 0
    have hR'_cone : C R' - X v ^ 2 ∈ cone I E 2 := by
      rw [show C R' - X v ^ 2 = C (R' - R) + (C R - X v ^ 2) by rw [map_sub]; ring]
      exact add_mem_cone (C_nonneg_mem_cone (sub_nonneg.2 (le_max_left R 0))) hR_cone
    have hdeg_s' : (monomial s' (1 : ℝ)).totalDegree ≤ k - 1 := by
      have hle : (monomial s' (1 : ℝ)).totalDegree ≤ s'.sum (fun _ e => e) :=
        totalDegree_monomial_le s' 1
      omega
    have hmul_cone : (monomial s' 1) ^ 2 * (C R' - X v ^ 2) ∈ cone I E d :=
      cone_mono le_rfl le_rfl (by omega) (sq_mul_mem_cone hR'_cone)
    have hs_mon : (monomial s (1 : ℝ)) = X v * monomial s' 1 := by
      rw [hs_split, X, monomial_mul_monomial, one_mul]
    refine ⟨R' * M', mul_nonneg hR'_nn hM', ?_⟩
    rw [show C (R' * M') - (monomial s 1) ^ 2 =
        R' • (C M' - (monomial s' 1) ^ 2) + (monomial s' 1) ^ 2 * (C R' - X v ^ 2) by
      rw [hs_mon, map_mul, smul_eq_C_mul]; ring]
    exact add_mem_cone (smul_mem_cone hR'_nn hM'_cone) hmul_cone

private theorem sq_bounded_monomial_two_sided {I E : Set (MvPolynomial σ ℝ)} {d k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d)
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2)
    {m : σ →₀ ℕ} (hm : m.sum (fun _ e => e) ≤ 2 * k) :
    ∃ M : ℝ, 0 ≤ M ∧ C M + monomial m 1 ∈ cone I E d ∧ C M - monomial m 1 ∈ cone I E d := by
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_add_eq_of_sum_le_two_mul k (m.sum (fun _ e => e)) m rfl hm
  obtain ⟨Ma, hMa, hMa_cone⟩ :=
    sq_bounded_monomial_sq hk1 hk2 hsq (a.sum (fun _ e => e)) ha a rfl
  obtain ⟨Mb, hMb, hMb_cone⟩ :=
    sq_bounded_monomial_sq hk1 hk2 hsq (b.sum (fun _ e => e)) hb b rfl
  have hdeg_a : (monomial a (1 : ℝ)).totalDegree ≤ k := (totalDegree_monomial_le _ _).trans ha
  have hdeg_b : (monomial b (1 : ℝ)).totalDegree ≤ k := (totalDegree_monomial_le _ _).trans hb
  have hhalf : (C (1 / 2 : ℝ) * 2 : MvPolynomial σ ℝ) = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2, ← map_mul]; norm_num
  have hsign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      C ((Ma + Mb) / 2) + C ε * monomial (a + b) 1 ∈ cone I E d := by
    have hε2 : (C ε : MvPolynomial σ ℝ) ^ 2 = 1 := by
      rcases hε with rfl | rfl <;> simp
    have hsq_mem : (monomial a 1 + C ε * monomial b 1) ^ 2 ∈ cone I E d := by
      have hsum_deg : (monomial a 1 + C ε * monomial b (1 : ℝ)).totalDegree ≤ k := by
        total_degree [hdeg_a, hdeg_b]
      exact sq_mem_cone (by omega)
    have hid : C ((Ma + Mb) / 2) + C ε * monomial (a + b) 1 =
        (1 / 2 : ℝ) • ((monomial a 1 + C ε * monomial b 1) ^ 2 +
          (C Ma - (monomial a 1) ^ 2) + (C Mb - (monomial b 1) ^ 2)) := by
      have hC : (C ((Ma + Mb) / 2) : MvPolynomial σ ℝ) = C (1 / 2 : ℝ) * (C Ma + C Mb) := by
        rw [show (Ma + Mb) / 2 = (1 / 2 : ℝ) * (Ma + Mb) by ring, map_mul, map_add]
      rw [hC, smul_eq_C_mul, show monomial (a + b) (1 : ℝ) = monomial a 1 * monomial b 1 by simp]
      linear_combination -(C (1 / 2 : ℝ) * (monomial b 1) ^ 2) * hε2 -
        (C ε * (monomial a 1 * monomial b 1)) * hhalf
    rw [hid]
    exact smul_mem_cone (by norm_num) (add_mem_cone (add_mem_cone hsq_mem hMa_cone) hMb_cone)
  refine ⟨(Ma + Mb) / 2, by linarith, ?_, ?_⟩
  · simpa using hsign 1 (Or.inl rfl)
  · simpa [sub_eq_add_neg] using hsign (-1) (Or.inr rfl)

/-- **Archimedean Positivstellensatz refutation duality** ([Atserias and Hakoniemi, Section 5,
Theorem 19 and Lemmas 20–22, pp. 24:15–24:17][AtseriasHakoniemi2019]; compare [Barak and Steurer,
lecture "The sos algorithm over general domains", Theorem 8, pp. 4–5][BarakSteurer2016]): over
finitely many variables `σ`, if every variable satisfies `C R - X v ^ 2 ∈ cone I E 2` and either
`Even d` or every `f ∈ I` has even total degree, then a degree-`d` pseudo-expectation exists iff
`(I, E)` has no degree-`d` Positivstellensatz refutation. -/
theorem exists_pseudoExpectation_iff_of_sq_bounded [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2)
    (hdeg : Even d ∨ ∀ f ∈ I, Even f.totalDegree) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d := by
  let k : ℕ := d / 2
  let W : Submodule ℝ (MvPolynomial σ ℝ) := eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * k)
  have hW_le : W ≤ restrictTotalDegree σ ℝ d :=
    sup_le (eqSpan_le_restrictTotalDegree E d)
      (restrictSupport_mono ℝ fun _ hm => hm.trans (Nat.mul_div_le d 2))
  refine exists_pseudoExpectation_iff_of_orderUnit W hW_le
    (fun _ hp => mem_cone_sup_of_even_factors hdeg hp) fun w hw => ?_
  rcases Submodule.mem_sup.1 hw with ⟨e, he, p, hp, rfl⟩
  obtain ⟨M, hM, hMp⟩ : ∃ M : ℝ, 0 ≤ M ∧ C M - p ∈ cone I E d :=
    orderUnit_of_monomial_two_sided (fun m hm => by
      by_cases hk0 : k = 0
      · obtain rfl := eq_zero_of_sum_eq_zero (by omega : m.sum (fun _ e => e) = 0)
        exact ⟨1, zero_le_one, by simpa using add_mem_cone one_mem_cone one_mem_cone,
          by simpa using zero_mem_cone⟩
      · exact sq_bounded_monomial_two_sided (Nat.one_le_iff_ne_zero.2 hk0) (Nat.mul_div_le d 2)
          hsq hm) ((mem_restrictTotalDegree σ (2 * k) p).1 hp)
  exact ⟨M, hM, by
    rw [show C M - (e + p) = -e + (C M - p) by ring]
    exact add_mem_cone (eqSpan_mem_cone I he).2 hMp⟩

/-- **Ball-constrained Archimedean Positivstellensatz refutation duality** ([Barak and Steurer,
lecture "The sos algorithm over general domains", Theorem 8, case `f = -1`,
pp. 4–5][BarakSteurer2016]): over finitely many variables `σ`, if `C R - ∑ v, X v ^ 2 ∈ I` and
either `Even d` or every `f ∈ I` has even total degree, then a degree-`d` pseudo-expectation exists
iff `(I, E)` has no degree-`d` refutation. -/
theorem exists_pseudoExpectation_iff_of_ball [Fintype σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {R : ℝ}
    (hball : C R - ∑ v, X v ^ 2 ∈ I)
    (hdeg : Even d ∨ ∀ f ∈ I, Even f.totalDegree) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d := by
  classical
  refine exists_pseudoExpectation_iff_of_sq_bounded (fun v => ⟨R, ?_⟩) hdeg
  have hsum_deg : (C R - ∑ w, X w ^ 2 : MvPolynomial σ ℝ).totalDegree ≤ 2 := by total_degree
  have hrem : ∑ w ∈ Finset.univ.erase v, X w ^ 2 ∈ cone I E 2 :=
    sum_mem_cone _ fun w _ => sq_mem_cone (by simp)
  have hid : C R - X v ^ 2 = (C R - ∑ w, X w ^ 2) + ∑ w ∈ Finset.univ.erase v, X w ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun w : σ => (X w : MvPolynomial σ ℝ) ^ 2)
      (Finset.mem_univ v)]
    ring
  rw [hid]
  exact add_mem_cone (mem_cone_of_mem_I hball hsum_deg) hrem

end ConcreteDomains

end SOS.Psatz

namespace SOS

open MvPolynomial

variable {σ : Type*}

/-- A degree-`d` Positivstellensatz pseudo-expectation for equations `F` and empty inequalities
yields an equation-system `SOS.PseudoExpectation F d`. -/
@[expose] def _root_.Cslib.Logic.PL.SOS.Psatz.PseudoExpectation.sos {σ R : Type*} [CommRing R]
    [LinearOrder R] {F : List (MvPolynomial σ R)} {d : ℕ}
    (P : Psatz.PseudoExpectation ∅ {g | g ∈ F} d) : SOS.PseudoExpectation F d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_sq_nonneg s hs := by
    simpa using P.map_sq_mul_prod_nonneg ∅ s (by simp) (by simpa using hs)
  map_mul_eq_zero f hf q hq := P.map_mul_eq_zero f hf q hq

/-- Equation-only `SOS.PseudoExpectation F d` and `Psatz.PseudoExpectation ∅ {g | g ∈ F} d` are
equihabited. -/
theorem exists_pseudoExpectation_psatz_iff {σ R : Type*} [CommRing R] [LinearOrder R]
    {F : List (MvPolynomial σ R)} {d : ℕ} :
    Nonempty (PseudoExpectation F d) ↔ Nonempty (Psatz.PseudoExpectation ∅ {g | g ∈ F} d) :=
  ⟨fun ⟨P⟩ => ⟨P.psatz⟩, fun ⟨P⟩ => ⟨P.sos⟩⟩

/-- **General-domain closure duality (case `f = -1`) for `SOS` equation systems** (generalizing
the hyperplane-separation step of [Barak and Steurer, lecture "The sos algorithm over general
domains", Theorem 8, pp. 4–5][BarakSteurer2016]): over finitely many variables `σ`,
`SOS.PseudoExpectation F d` exists iff `-1` does not lie in the coefficient-wise closure of the
degree-`≤ d` SoS cone. -/
theorem exists_pseudoExpectation_iff_not_approx_refutable [Finite σ]
    (F : List (MvPolynomial σ ℝ)) (d : ℕ) :
    Nonempty (PseudoExpectation F d) ↔
      ¬ ∀ ε : ℝ, 0 < ε →
        ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} d, ∀ m, |(q + 1).coeff m| < ε :=
  exists_pseudoExpectation_psatz_iff.trans
    (Psatz.exists_pseudoExpectation_iff_not_approx_refutable ∅ {g | g ∈ F} d)

/-- **General-domain closure duality (general `p`) for `SOS` equation systems**: assuming a
degree-`d` pseudo-expectation exists, `0 ≤ E p` for all degree-`d` pseudo-expectations iff `p` lies
in the coefficient-wise closure of the degree-`≤ d` SoS cone. -/
theorem forall_pseudoExpectation_apply_nonneg_iff [Finite σ]
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hfeas : Nonempty (PseudoExpectation F d))
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) :
    (∀ E : PseudoExpectation F d, 0 ≤ E.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} d,
          ∀ m, |(p - q).coeff m| < ε := by
  have hiff := Psatz.forall_pseudoExpectation_apply_nonneg_iff
    (exists_pseudoExpectation_psatz_iff.1 hfeas) hp
  exact ⟨fun h => hiff.1 fun P => h P.sos, fun h E => by simpa using hiff.2 h E.psatz⟩

/-- **Squared-variable-bounded exact `SOS` refutation duality (every degree `d : ℕ`, even or odd):**
if `C R - X v ^ 2` lies in the degree-`2` SoS cone of `F` for every `v : σ`, then
`Nonempty (SOS.PseudoExpectation F d) ↔ ¬ SOS.RefutableInDegree F d`. -/
theorem exists_pseudoExpectation_iff_of_sq_bounded [Finite σ]
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ,
      C R - X v ^ 2 ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} 2) :
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d := by
  rw [exists_pseudoExpectation_psatz_iff, ← Psatz.refutableInDegree_empty_iff]
  exact Psatz.exists_pseudoExpectation_iff_of_sq_bounded hsq (Or.inr fun _ h => by simp at h)

/-- **Exact `SOS` refutation duality (`f = -1` case) on `{0, 1}^n`:** if `X v ^ 2 - X v ∈ F` for
every variable `v : σ`, then in every degree `d : ℕ`, a degree-`d` pseudo-expectation exists iff
`F` has no degree-`≤ d` SoS refutation (the refutation case matching `SumOfSquares.Basic`; compare
[Barak and Steurer, lecture "Mathematical definitions", Theorem 19, p. 7][BarakSteurer2016] for
arbitrary `f`). -/
theorem exists_pseudoExpectation_iff_of_boolAxioms [Finite σ]
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hbool : ∀ v : σ, (X v ^ 2 - X v : MvPolynomial σ ℝ) ∈ F) :
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d := by
  refine exists_pseudoExpectation_iff_of_sq_bounded fun v => ⟨1, ?_⟩
  have hid : (C 1 - X v ^ 2 : MvPolynomial σ ℝ) =
      C (-2) * (X v ^ 2 - X v) + (X v - 1) ^ 2 := by
    simp only [map_one, map_neg, map_ofNat]
    ring
  rw [hid]
  refine Psatz.add_mem_cone (Psatz.mul_mem_cone_of_mem_E (hbool v) ?_) (Psatz.sq_mem_cone ?_)
  · total_degree
  · have h : (X v - 1 : MvPolynomial σ ℝ).totalDegree ≤ 1 := by total_degree
    exact Nat.mul_le_mul_left 2 h

/-- **Exact `SOS` refutation duality (`f = -1` case) on `{±1}^n`:** if `X v ^ 2 - 1 ∈ F` for
every variable `v : σ`, then in every degree `d : ℕ`, a degree-`d` pseudo-expectation exists iff
`F` has no degree-`≤ d` SoS refutation (the refutation case matching `SumOfSquares.Basic`; compare
[Barak and Steurer, lecture "Mathematical definitions", Theorem 19, p. 7][BarakSteurer2016] for
arbitrary `f`). -/
theorem exists_pseudoExpectation_iff_of_pmOne [Finite σ]
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hpm : ∀ v : σ, (X v ^ 2 - 1 : MvPolynomial σ ℝ) ∈ F) :
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d := by
  refine exists_pseudoExpectation_iff_of_sq_bounded fun v => ⟨1, ?_⟩
  have hid : (C 1 - X v ^ 2 : MvPolynomial σ ℝ) = (-1) * (X v ^ 2 - 1) := by
    simp only [map_one]
    ring
  rw [hid]
  refine Psatz.mul_mem_cone_of_mem_E (hpm v) ?_
  total_degree

end SOS

/-- **Converse refutation duality for parity systems:** for every finite parity system `P`, in
every degree `d : ℕ`, `P.toPolys ℝ` admits a degree-`d` sum-of-squares pseudo-expectation iff it has
no sum-of-squares refutation of degree at most `d`. -/
theorem ParitySystem.exists_pseudoExpectation_toPolys_iff {σ : Type*} [Fintype σ]
    (P : ParitySystem σ) (d : ℕ) :
    Nonempty (SOS.PseudoExpectation (P.toPolys ℝ) d) ↔
      ¬ SOS.RefutableInDegree (P.toPolys ℝ) d :=
  SOS.exists_pseudoExpectation_iff_of_pmOne fun v =>
    (ParitySystem.mem_toPolys (R := ℝ)).2 (Or.inr ⟨v, rfl⟩)

end Cslib.Logic.PL
