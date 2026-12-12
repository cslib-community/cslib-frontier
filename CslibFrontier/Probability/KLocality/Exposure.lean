/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.KLocality.Energy
import CslibFrontier.Probability.KLocality.Support
import CslibFrontier.Probability.PMF.Simplex

/-!
# Eliminating the hidden bits of a local law

Center the low-degree monomials at their prescribed expectations. A nonnegative
linear dependence among the resulting rows normalizes to a law in the marginal
fiber. Its support is contained in that of the maximizer. Farkas' lemma therefore
gives a linear combination strictly negative off the support and nonpositive
everywhere. Its mean is zero, so its negative exposes the support.

## Main results

* `Cslib.BitString.IsKLocal.exists_support_energy` gives a nonnegative polynomial
  vanishing precisely on the support, without assuming full support.
* `Cslib.BitString.localizationComplexity_le_imp_exists_energy` multiplies its
  restrictions over all hidden strings. The resulting polynomial has degree at
  most `k * 2 ^ m` and is positive precisely outside the visible support.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], Corollary `cor:ground-state`
  (lines 578–592 of `main.tex` at revision `692eb639f66fabe12b3fac5b697db8b930d4a225`),
  nonnegative low-degree energy exposing the support of a `k`-local law, and
  Theorem `thm:witness-product` (lines 3265–3291), degree-`k * 2 ^ m` witness-product
  energy from an `m`-hidden-bit lift.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF Matrix

private theorem exists_nonpos_combination {α γ : Type*} [Fintype α] [Fintype γ]
    (p : PMF α) (A : Matrix α γ ℝ)
    (h : ∀ q : PMF α, (fun x => (q x).toReal) ᵥ* A = 0 → q.support ⊆ p.support) :
    ∃ c : γ → ℝ, A *ᵥ c ≤ fun x => if p x = 0 then -1 else 0 := by
  classical
  rw [Matrix.exists_mulVec_le_iff]
  intro y hy hA
  have hy' (x) : 0 ≤ y x := hy x
  by_cases ht : ∑ x, y x = 0
  · have hy0 : y = 0 := funext fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy' i)).mp ht x (Finset.mem_univ x)
    rw [hy0, zero_dotProduct]
  let t := ∑ x, y x
  have ht' : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hy' x) (Ne.symm ht)
  let hq : (∀ x, 0 ≤ y x / t) ∧ ∑ x, y x / t = 1 :=
    ⟨fun x => div_nonneg (hy' x) ht'.le, by rw [← Finset.sum_div, div_self ht]⟩
  have hsub : (ofRealWeights hq).support ⊆ p.support := by
    apply h
    funext i
    change ∑ x, (ofRealWeights hq x).toReal * A x i = 0
    simp only [ofRealWeights_toReal, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_eq_zero_iff.mpr (Or.inl (congrFun hA i))
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hx : p x = 0
  · have h0 : ¬ 0 < y x / t :=
      (mem_support_ofRealWeights_iff hq x).not.mp fun hmem => hsub hmem hx
    rw [le_antisymm (not_lt.mp fun hpos => h0 (div_pos hpos ht')) (hy' x), zero_mul]
  simp [hx]

variable {ι : Type*} {k m : ℕ} {p : PMF (ι → Bool)}

/-- A maximum-entropy law is supported exactly on the zeros of a nonnegative polynomial
of degree at most `k`. The polynomial can be taken to be at least one off the support. -/
theorem IsKLocal.exists_support_energy [Finite ι] (hp : IsKLocal k p) :
    ∃ E ∈ lowDegree ℝ ι k, (∀ x, 0 ≤ E x) ∧ (∀ x, E x = 0 ↔ x ∈ p.support) ∧
      ∀ x ∉ p.support, 1 ≤ E x := by
  classical
  let := Fintype.ofFinite ι
  let J := {s : Finset ι // s.card ≤ k}
  let μ (j : J) := ∑ x, (p x).toReal * monomial ℝ j.val x
  let A : Matrix (ι → Bool) J ℝ := Matrix.of fun x j => monomial ℝ j.val x - μ j
  have hcenter (q : PMF (ι → Bool)) (j : J) :
      ((fun x => (q x).toReal) ᵥ* A) j =
      (∑ x, (q x).toReal * monomial ℝ j.val x) - μ j := by
    simp only [vecMul, dotProduct, A, of_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_toReal, one_mul]
  obtain ⟨c, hc⟩ := exists_nonpos_combination p A fun q hq => by
    apply hp.support_subset
    rw [sameMarginals_iff_monomials]
    intro s hs
    have he := hcenter q ⟨s, hs⟩
    rw [hq, Pi.zero_apply] at he
    exact (sub_eq_zero.mp he.symm).symm
  let E := -(A *ᵥ c)
  have hn (x) : 0 ≤ E x := by
    apply neg_nonneg.mpr
    exact (hc x).trans (by by_cases hx : p x = 0 <;> simp [hx])
  have hpos (x) (hx : x ∉ p.support) : 1 ≤ E x := by
    exact le_neg.mpr (by simpa only [ite_eq_left ((p.apply_eq_zero_iff x).mpr hx)] using hc x)
  refine ⟨E, ?_, hn, ?_, hpos⟩
  · have he : E = -(∑ j, c j • (fun x => A x j)) := by
      funext x
      simp [E, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [he]
    refine Submodule.neg_mem _ (sum_mem_lowDegree _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.sub_mem _ (monomial_mem_lowDegree j.property) (const_mem_lowDegree k (μ j))
  · have hzero : (fun x => (p x).toReal) ᵥ* A = 0 := by
      funext j
      rw [hcenter, Pi.zero_apply, sub_eq_zero]
    have hsum : ∑ x, (p x).toReal * E x = 0 := by
      change (fun x => (p x).toReal) ⬝ᵥ (-(A *ᵥ c)) = 0
      rw [dotProduct_neg, dotProduct_mulVec, hzero, zero_dotProduct, neg_zero]
    intro x
    constructor
    · intro he
      by_contra hx
      exact (zero_lt_one.trans_le (hpos x hx)).ne' he
    intro hx
    have hm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (hn y)).mp hsum x (Finset.mem_univ x)
    exact (mul_eq_zero.mp hm).resolve_left (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne'

/-- A budget `m` forces a low-degree nonnegative witness for the complement of the
visible support. The target may have arbitrary nonzero masses on its support. -/
theorem localizationComplexity_le_imp_exists_energy [Finite ι]
    (h : localizationComplexity k p ≤ m) :
    ∃ E ∈ lowDegree ℝ ι (k * 2 ^ m), (∀ x, 0 ≤ E x) ∧
      ∀ x, E x = 0 ↔ x ∈ p.support := by
  classical
  obtain ⟨l, hl, r, hr, rfl⟩ := localizationComplexity_le_iff.mp h
  obtain ⟨E, hE, hn, hz, _⟩ := hr.exists_support_energy
  let f (y : BitString l) (x : ι → Bool) := E (Sum.elim x y)
  refine ⟨∏ y, f y, ?_, ?_, ?_⟩
  · have hs (y : BitString l) : f y ∈ lowDegree ℝ ι k := by
      apply comp_mem_lowDegree (φ := fun x => Sum.elim x y) _ hE
      rintro (i | i)
      · exact bitVal_mem_lowDegree i
      exact const_mem_lowDegree 1 (bitVal ℝ (y i))
    have hd := prod_mem_lowDegree Finset.univ fun y _ => hs y
    refine lowDegree_mono ?_ hd
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide) hl)
  · intro x
    rw [Finset.prod_apply]
    exact Finset.prod_nonneg fun _ _ => hn _
  · intro x
    rw [Finset.prod_apply, Finset.prod_eq_zero_iff, PMF.support_map]
    constructor
    · rintro ⟨y, _, hy⟩
      exact ⟨Sum.elim x y, (hz _).mp hy, rfl⟩
    · rintro ⟨z, hz', rfl⟩
      refine ⟨z ∘ Sum.inr, Finset.mem_univ _, (hz _).mpr ?_⟩
      rwa [Sum.elim_comp_inl_inr]

end Cslib.BitString
