/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import CslibFrontier.Foundations.Data.MvPolynomial.Support

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Shared Polynomial Calculus proof-extension combinators

Lightweight existential extension helpers for constructing explicit Polynomial Calculus / `PCR`
refutations while simultaneously tracking `PC.IsProof`, `PC.size`, `PC.degree`, and `List.length`.
Shared by `TuranClique.lean` and `LOPDynamicDegree.lean`.
-/

public section

namespace Cslib.Logic.PL.PC.BlockExclusion

open MvPolynomial

variable {W R : Type*} [CommRing R]

/-! ### Support cardinality and degree bounds -/

/-- Multiplying a polynomial by `X v` cannot increase its monomial support size. -/
theorem card_support_X_mul_le (v : W) (p : MvPolynomial W R) :
    (X v * p).support.card ≤ p.support.card := by
  classical
  have hsub : (X v * p).support ⊆ p.support.image (· + Finsupp.single v 1) := by
    intro μ hμ
    rw [p.as_sum, Finset.mul_sum] at hμ
    obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (support_sum hμ)
    have hmul : X v * monomial ν (p.coeff ν) = monomial (ν + Finsupp.single v 1) (p.coeff ν) := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    rw [hmul] at hμν
    exact Finset.mem_image.mpr ⟨ν, hν, (Finset.mem_singleton.mp (support_monomial_subset hμν)).symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Multiplying by a scalar `C a` cannot increase monomial support size. -/
theorem card_support_C_mul_le (a : R) (p : MvPolynomial W R) :
    (C a * p).support.card ≤ p.support.card := by
  classical
  have hsub : (C a * p).support ⊆ p.support := by
    intro μ hμ
    rw [mem_support_iff, coeff_C_mul] at hμ
    exact mem_support_iff.mpr fun h0 => hμ (by rw [h0, mul_zero])
  exact Finset.card_le_card hsub

/-- Subtracting two polynomials has support size at most the sum of their support sizes. -/
theorem card_support_sub_le (p q : MvPolynomial W R) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  rw [sub_eq_add_neg]
  refine (card_support_add_le p (-q)).trans (Nat.add_le_add_left ?_ _)
  have hneg : -q = C (-1 : R) * q := by simp
  rw [hneg]
  exact card_support_C_mul_le (-1) q

/-- Multiplying a polynomial by a list of variables cannot increase its support size. -/
theorem card_support_listProd_X_mul_le (vs : List W) (p : MvPolynomial W R) :
    ((vs.map X).prod * p).support.card ≤ p.support.card := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    exact (card_support_X_mul_le v _).trans ih

/-- A list product of variables has support size at most `1`. -/
theorem card_support_listProd_X_le_one (vs : List W) :
    ((vs.map X).prod : MvPolynomial W R).support.card ≤ 1 := by
  have h := card_support_listProd_X_mul_le (R := R) vs 1
  rw [mul_one] at h
  exact h.trans (by
    classical
    simpa only [show (1 : MvPolynomial W R) = monomial 0 1 from rfl] using
      card_support_monomial_le_one (0 : W →₀ ℕ) (1 : R))

/-- A finite product of variables has support size at most `1`. -/
theorem card_support_finsetProd_X_le_one (S : Finset W) :
    (∏ v ∈ S, (X v : MvPolynomial W R)).support.card ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, show (1 : MvPolynomial W R) = monomial 0 1 from rfl] using
      card_support_monomial_le_one (0 : W →₀ ℕ) (1 : R)
  | insert v S hv ih =>
    rw [Finset.prod_insert hv]
    exact (card_support_X_mul_le v _).trans ih

/-- Total degree of a list product of variables times `p` is at most `p.totalDegree + vs.length`. -/
theorem totalDegree_listProd_X_mul_le (vs : List W) (p : MvPolynomial W R) :
    ((vs.map X).prod * p).totalDegree ≤ p.totalDegree + vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, List.length_cons]
    have h1 := totalDegree_mul (X v) ((vs.map X).prod * p)
    have h2 := totalDegree_X_le (R := R) v
    omega

/-- Support cardinality of a finite sum is bounded by the sum of support cardinalities. -/
theorem card_support_finsetSum_le {α : Type*} (S : Finset α) (f : α → MvPolynomial W R) :
    (∑ a ∈ S, f a).support.card ≤ ∑ a ∈ S, (f a).support.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (card_support_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ### Atomic `PC.IsProof` step combinators -/

/-- Extend `ls` with `p + q` (`p, q ∈ ls`) in 1 line. -/
theorem isProof_add_cons {F ls : List (MvPolynomial W R)} {p q : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) (hq : q ∈ ls) :
    PC.IsProof F ((p + q) :: ls) := by
  have heq : p + q = C (1 : R) * p + C (1 : R) * q := by simp
  rw [heq]
  exact hls.linear 1 1 hp hq

/-- Extend `ls` with `p - q` (`p, q ∈ ls`) in 1 line. -/
theorem isProof_sub_cons {F ls : List (MvPolynomial W R)} {p q : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) (hq : q ∈ ls) :
    PC.IsProof F ((p - q) :: ls) := by
  have heq : p - q = C (1 : R) * p + C (-1 : R) * q := by
    rw [map_one, map_neg, map_one, one_mul, neg_one_mul, sub_eq_add_neg]
  rw [heq]
  exact hls.linear 1 (-1) hp hq

/-- Extend `ls` with `-p` (`p ∈ ls`) in 1 line. -/
theorem isProof_neg_cons {F ls : List (MvPolynomial W R)} {p : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) :
    PC.IsProof F ((-p) :: ls) := by
  have heq : -p = C (-1 : R) * p + C (0 : R) * p := by
    rw [map_neg, map_one, map_zero, zero_mul, add_zero, neg_one_mul]
  rw [heq]
  exact hls.linear (-1) 0 hp hp

/-- Extend `ls` by multiplying `p ∈ ls` sequentially by each variable in `vs : List W`.
Adds `vs.length` lines, at most `vs.length * p.support.card` monomials, and degree at most
`max (PC.degree ls) (p.totalDegree + vs.length)`. -/
theorem extend_mulList {F ls : List (MvPolynomial W R)} {p : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) (vs : List W) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ ((vs.map X).prod * p) ∈ ls' ∧
      ls'.length = ls.length + vs.length ∧
      PC.size ls' ≤ PC.size ls + vs.length * p.support.card ∧
      PC.degree ls' ≤ max (PC.degree ls) (p.totalDegree + vs.length) := by
  induction vs with
  | nil =>
    exact ⟨ls, List.Subset.refl _, hls, by simpa using hp, by simp, by simp, by simp⟩
  | cons v vs ih =>
    obtain ⟨ls₁, hsub₁, hpf₁, hmem₁, hlen₁, hsize₁, hdeg₁⟩ := ih
    let q := (vs.map X).prod * p
    have hq_mem : q ∈ ls₁ := hmem₁
    refine ⟨(X v * q) :: ls₁, List.Subset.trans hsub₁ (List.subset_cons_self _ _),
      hpf₁.mulVar v hq_mem, ?_, ?_, ?_, ?_⟩
    · simp [q, mul_assoc]
    · simp only [List.length_cons, hlen₁]; omega
    · rw [PC.size_cons]
      have hcard : (X v * q).support.card ≤ p.support.card :=
        (card_support_X_mul_le v q).trans (card_support_listProd_X_mul_le vs p)
      simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · rw [PC.degree_cons]
      have hdeg_q : (X v * q).totalDegree ≤ p.totalDegree + (v :: vs).length := by
        simpa [q, mul_assoc] using totalDegree_listProd_X_mul_le (v :: vs) p
      have hmax : max (PC.degree ls) (p.totalDegree + vs.length) ≤
          max (PC.degree ls) (p.totalDegree + (v :: vs).length) := by
        simp only [List.length_cons]; omega
      exact max_le (hdeg_q.trans (le_max_right _ _)) (hdeg₁.trans hmax)

/-- Generic list-fold proof extension: given a per-element extension step preserving a monotone
invariant, iterates over `xs : List α` accumulating size, length, and degree bounds cleanly. -/
theorem extend_for_list {α : Type*} {F : List (MvPolynomial W R)}
    (Q : α → List (MvPolynomial W R) → Prop)
    (hQ_mono : ∀ {a ls₁ ls₂}, ls₁ ⊆ ls₂ → Q a ls₁ → Q a ls₂)
    (c l : α → ℕ) (d : ℕ)
    (hstep : ∀ (a : α) (ls : List (MvPolynomial W R)), PC.IsProof F ls →
      ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ Q a ls' ∧
        ls'.length ≤ ls.length + l a ∧
        PC.size ls' ≤ PC.size ls + c a ∧
        PC.degree ls' ≤ max (PC.degree ls) d)
    (xs : List α) {ls₀ : List (MvPolynomial W R)} (hls₀ : PC.IsProof F ls₀) :
    ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof F ls' ∧ (∀ a ∈ xs, Q a ls') ∧
      ls'.length ≤ ls₀.length + (xs.map l).sum ∧
      PC.size ls' ≤ PC.size ls₀ + (xs.map c).sum ∧
      PC.degree ls' ≤ max (PC.degree ls₀) d := by
  induction xs generalizing ls₀ with
  | nil =>
    exact ⟨ls₀, List.Subset.refl _, hls₀, (fun _ h => by cases h), by simp, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨ls₁, hsub₁, hpf₁, hQa, hlen₁, hsize₁, hdeg₁⟩ := hstep a ls₀ hls₀
    obtain ⟨ls₂, hsub₂, hpf₂, hQxs, hlen₂, hsize₂, hdeg₂⟩ := ih hpf₁
    refine ⟨ls₂, List.Subset.trans hsub₁ hsub₂, hpf₂, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hQ_mono hsub₂ hQa
      · exact hQxs b hb'
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

end Cslib.Logic.PL.PC.BlockExclusion
