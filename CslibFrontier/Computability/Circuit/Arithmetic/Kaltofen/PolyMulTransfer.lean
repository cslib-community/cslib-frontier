/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Cslib.Computability.Circuit.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic

import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-!
# Polynomial Multiplication Circuit Transfer and Straight-Line Composition

This module develops the core algebraic-complexity transfer lemmas for univariate polynomial
multiplication `Cslib.Circuits.Arithmetic.polyMulComplexity` and sets up straight-line polynomial
lists (`Cslib.Circuits.Arithmetic.IsArithSLPFrom`) bridging
`Cslib.Circuits.Arithmetic.ComputedWithin` and multi-output arithmetic circuits.

## Main definitions

* `Cslib.Circuits.Arithmetic.polyMulTarget`, `Cslib.Circuits.Arithmetic.polyMulComplexity`:
  univariate degree-`m` polynomial multiplication target map and its minimal gate count `M(m)`.
* `Cslib.Circuits.Arithmetic.IsArithSLPFrom`: straight-line list of multivariate polynomials
  starting from `n` input variables.

## Main results

* `Cslib.Circuits.Arithmetic.two_mul_add_one_le_polyMulComplexity`: linear lower bound
  $2m + 1 \le M(m)$ over any nontrivial commutative semiring.
* `Cslib.Circuits.Arithmetic.exists_circuit_polyMulTarget_algebra`: algebra transfer of optimal
  degree-$m$ multiplication circuits over an infinite integral domain $F$ to every commutative
  $F$-algebra.
* `Cslib.Circuits.Arithmetic.IsArithSLPFrom.extend_circuit`,
  `Cslib.Circuits.Arithmetic.IsArithSLPFrom.toCircuit`,
  `Cslib.Circuits.Arithmetic.IsArithSLPFrom.extend_aeval_computedWithin`: prefix-preserving circuit
  composition and affine-evaluation transfer for straight-line polynomial lists.
* `Cslib.Circuits.Arithmetic.polyMulComplexity_le_add_one`,
  `Cslib.Circuits.Arithmetic.polyMulComplexity_two_mul_add_one`,
  `Cslib.Circuits.Arithmetic.polyMulComplexity_two_mul`: monotonicity and doubling bounds
  $M(m_1) \le M(m_2) + 1$, $M(2m + 1) \le 6 M(m)$, and $M(2m) \le 6 M(m)$ over any nontrivial
  commutative semiring.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits
open scoped BigOperators

/-! ### Univariate polynomial multiplication complexity -/

/-- Bilinear coefficient map multiplying two degree-`≤ m` univariate polynomials over `F`. -/
@[expose] def polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → F) : Fin (2 * m + 1) → F :=
  fun k ↦ ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p ↦ p.1.val + p.2.val = k.val),
    ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩

private theorem polyMulTarget_eq_sum (F : Type*) [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → F) (k : Fin (2 * m + 1)) : polyMulTarget F m ab k =
      ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p ↦ p.1.val + p.2.val = k.val),
      ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩ := rfl

private lemma exists_computes_polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size ≤ 2 * (m + 1) ^ 2 := by
  classical
  let I := arithInterpretation F
  let S (k : Fin (2 * m + 1)) : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter fun p ↦ p.1.val + p.2.val = k.val
  let prodF (p : Fin (m + 1) × Fin (m + 1)) : (Fin (2 * (m + 1)) → F) → F :=
    fun ab ↦ ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩
  have hprod (p : Fin (m + 1) × Fin (m + 1)) :
      Synthesis I (inputs (2 * (m + 1))) {prodF p} 1 :=
    Synthesis.arith_mul ⟨⟨p.1.val, by omega⟩, rfl⟩ ⟨⟨m + 1 + p.2.val, by omega⟩, rfl⟩
  have hout (k : Fin (2 * m + 1)) :
      Synthesis I (inputs (2 * (m + 1))) {fun ab ↦ polyMulTarget F m ab k} (2 * (S k).card) := by
    let p₀ : Fin (m + 1) × Fin (m + 1) :=
      if hkm : k.val ≤ m then (⟨k.val, by omega⟩, ⟨0, by omega⟩)
      else (⟨m, by omega⟩, ⟨k.val - m, by omega⟩)
    have hp₀ : p₀ ∈ S k := by
      dsimp only [p₀, S]
      split_ifs with hkm <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> omega
    let _ : Std.Commutative ((· + ·) : F → F → F) := ⟨add_comm⟩
    let _ : Std.Associative ((· + ·) : F → F → F) := ⟨add_assoc⟩
    have hfold := Synthesis.finset_fold (I := I) ((· + ·) : F → F → F) 1
      (fun f g ↦ Synthesis.arith_add (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl))
      ((S k).erase p₀) (f := prodF) (cost := fun _ ↦ 1) (hseed := hprod p₀)
      (fun p _ ↦ hprod p)
    have hfold_eq (t : Finset (Fin (m + 1) × Fin (m + 1))) (a : F) (ab : Fin (2 * (m + 1)) → F) :
        t.fold ((· + ·) : F → F → F) a (fun p ↦ prodF p ab) = (∑ p ∈ t, prodF p ab) + a := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => simp [Finset.fold_insert hx, Finset.sum_insert hx, ih, add_assoc]
    have hfun : (fun ab ↦ ((S k).erase p₀).fold ((· + ·) : F → F → F) (prodF p₀ ab)
        (fun p ↦ prodF p ab)) = fun ab ↦ polyMulTarget F m ab k := by
      funext ab
      rw [hfold_eq, add_comm, Finset.add_sum_erase (S k) (fun p ↦ prodF p ab) hp₀]
      rfl
    have hcost : (∑ _p ∈ (S k).erase p₀, (1 + 1)) + 1 ≤ 2 * (S k).card := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp₀]
      have hpos : 1 ≤ (S k).card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
      omega
    exact hfun ▸ hfold.mono Set.Subset.rfl Set.Subset.rfl hcost
  have hfam := Synthesis.family (fun k ab ↦ polyMulTarget F m ab k) (fun k ↦ 2 * (S k).card) hout
  obtain ⟨c, hc, hsz⟩ := hfam.exists_circuit_outputs
  refine ⟨c, hc, hsz.trans ?_⟩
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left 2 ?_
  have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin (2 * m + 1))),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin (2 * m + 1))), k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact hne (Fin.ext (by omega))
  have hunion : Finset.univ.biUnion S =
      (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S, iff_true]
    exact ⟨⟨p.1.val + p.2.val, by omega⟩, rfl⟩
  have hcard := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hunion)
  simpa [sq] using hcard.le

/-- Univariate degree-$m$ polynomial multiplication complexity $M(m)$ over `F`: the minimum gate
count of an arithmetic circuit over `F` computing `polyMulTarget F m`. -/
@[expose] noncomputable def polyMulComplexity (F : Type*) [CommSemiring F] (m : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}

private lemma exists_polyMulTarget_min (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size = polyMulComplexity F m := by
  obtain ⟨c₀, hc₀, _⟩ := exists_computes_polyMulTarget F m
  exact Nat.sInf_mem (s := {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}) ⟨c₀.size, c₀, hc₀, rfl⟩

/-- Schoolbook multiplication bounds `polyMulComplexity F m` by `2 * (m + 1) ^ 2 = O(m^2)`. -/
theorem polyMulComplexity_le (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F m ≤ 2 * (m + 1) ^ 2 := by
  obtain ⟨c, hc, hs⟩ := exists_computes_polyMulTarget F m
  exact (Nat.sInf_le (s := {s | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}) ⟨c, hc, rfl⟩).trans hs

/-! ### Linear lower bound and algebra transfer for `polyMulComplexity` -/

private lemma circuit_eval_eq {σ : Signature} {n q : ℕ} {U : Type*}
    (c : Circuit σ n q) (i : Interpretation σ U) (x : Fin n → U) (k : Fin q) :
    c.eval i x k = c.program.trace i x (c.outputs k) := rfl

/-- `polyMulTarget A m ab k` is the `k`-th coefficient of the product of the two degree-`≤ m`
polynomials encoded by `ab`. -/
theorem polyMulTarget_eq_coeff_mul {A : Type*} [CommSemiring A] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → A) (k : Fin (2 * m + 1)) :
    polyMulTarget A m ab k =
      ((∑ i : Fin (m + 1), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩)) *
       (∑ j : Fin (m + 1), Polynomial.monomial j.val (ab ⟨m + 1 + j.val, by omega⟩))).coeff
         k.val := by
  classical
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Polynomial.monomial_mul_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [← Finset.sum_product']
  rw [polyMulTarget_eq_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1.val + p.2.val = k.val <;> simp [h]

/-- Over any nontrivial commutative semiring `F`, multiplying two degree-`m` polynomials requires at
least `2 * m + 1` arithmetic gates (`2 * m + 1 ≤ polyMulComplexity F m`). -/
theorem two_mul_add_one_le_polyMulComplexity (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    2 * m + 1 ≤ polyMulComplexity F m := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  rw [← hsize]
  have hgate : ∀ k : Fin (2 * m + 1), ∃ j : Fin c.size, c.outputs k = .gate j := by
    intro k
    rcases hout : c.outputs k with r | j
    · exfalso
      have hbad (ab : Fin (2 * (m + 1)) → F) (h1 : ab r = 1)
          (h0 : ∀ p : Fin (m + 1) × Fin (m + 1),
            ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩ = 0) : False := by
        have hev := congrFun (hc ab) k
        rw [circuit_eval_eq, hout, Program.trace_input, h1, polyMulTarget_eq_sum,
          Finset.sum_eq_zero fun p _ ↦ h0 p] at hev
        exact one_ne_zero hev
      by_cases hr : r.val < m + 1
      · exact hbad (fun i ↦ if i.val < m + 1 then 1 else 0) (by simp [hr]) fun p ↦ by
          simp [show ¬ m + 1 + p.2.val < m + 1 by omega]
      · exact hbad (fun i ↦ if i.val < m + 1 then 0 else 1) (by simp [hr]) fun p ↦ by
          simp [p.1.isLt]
    · exact ⟨j, rfl⟩
  choose f hf using hgate
  have hinj : Function.Injective f := by
    intro k₁ k₂ hEq
    by_contra hne
    have hout_eq : c.outputs k₁ = c.outputs k₂ := by rw [hf k₁, hf k₂, hEq]
    let aIdx : ℕ := min k₁.val m
    let bIdx : ℕ := k₁.val - aIdx
    let ab : Fin (2 * (m + 1)) → F := fun i ↦
      if i.val = aIdx ∨ i.val = m + 1 + bIdx then 1 else 0
    have heq_val : polyMulTarget F m ab k₁ = polyMulTarget F m ab k₂ := by
      rw [← congrFun (hc ab) k₁, ← congrFun (hc ab) k₂, circuit_eval_eq, circuit_eval_eq, hout_eq]
    have hzero_of_ne (p : Fin (m + 1) × Fin (m + 1))
        (hnp : p.1.val ≠ aIdx ∨ p.2.val ≠ bIdx) :
        ab ⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt (Nat.le_mul_of_pos_left _ (by decide))⟩ *
          ab ⟨m + 1 + p.2.val, (two_mul (m + 1)).symm ▸ Nat.add_lt_add_left p.2.isLt (m + 1)⟩ =
          0 := by
      rcases hnp with h | h
      · rw [show ab ⟨p.1.val, _⟩ = 0 by dsimp only [ab]; rw [ite_eq_right (by omega)], zero_mul]
      · rw [show ab ⟨m + 1 + p.2.val, _⟩ = 0 by dsimp only [ab]; rw [ite_eq_right (by omega)],
          mul_zero]
    have hk1_val : polyMulTarget F m ab k₁ = 1 := by
      rw [polyMulTarget_eq_sum, Finset.sum_eq_single (⟨aIdx, by omega⟩, ⟨bIdx, by omega⟩)]
      · simp [ab]
      · intro p _ hne_p
        refine hzero_of_ne p ?_
        by_contra h
        push Not at h
        exact hne_p (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩) hnot
    have hk2_val : polyMulTarget F m ab k₂ = 0 := by
      rw [polyMulTarget_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ hzero_of_ne p ?_
      have hsum := (Finset.mem_filter.mp hp).2
      by_contra h
      push Not at h
      exact hne (Fin.ext (by omega))
    rw [hk1_val, hk2_val] at heq_val
    exact one_ne_zero heq_val
  simpa using Fintype.card_le_of_injective f hinj

/-- Over an infinite integral domain `F`, an optimal degree-`m` polynomial multiplication circuit
computes formal polynomial multiplication over every commutative `F`-algebra `A`. -/
theorem exists_circuit_polyMulTarget_algebra (F : Type*) [CommRing F] [IsDomain F] [Infinite F]
    (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.size = polyMulComplexity F m ∧
      ∀ {A : Type*} [CommSemiring A] [Algebra F A] (ab : Fin (2 * (m + 1)) → A),
        c.eval (arithInterpretationWith F (algebraMap F A)) ab = polyMulTarget A m ab := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  have hpoly : ∀ k : Fin (2 * m + 1),
      c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k =
        polyMulTarget (MvPolynomial (Fin (2 * (m + 1))) F) m MvPolynomial.X k := fun k ↦
    MvPolynomial.funext fun ab ↦ by
      have hP : MvPolynomial.eval ab
          (c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k) =
          c.eval (arithInterpretation F) ab k := by
        simpa [arithInterpretation] using c.eval_arithInterpretationWith_mvPolynomial id ab k
      have hQ : MvPolynomial.eval ab
          (polyMulTarget (MvPolynomial (Fin (2 * (m + 1))) F) m MvPolynomial.X k) =
          polyMulTarget F m ab k := by
        simp only [polyMulTarget_eq_sum, map_sum, map_mul, MvPolynomial.eval_X]
      rw [hP, hQ, congrFun (hc ab) k]
  refine ⟨c, hsize, fun {A} _ _ ab ↦ funext fun k ↦ ?_⟩
  have hmap := c.map_eval_arith (MvPolynomial.aeval ab).toRingHom MvPolynomial.C MvPolynomial.X k
  have hcompC : ((MvPolynomial.aeval ab).toRingHom ∘
      (MvPolynomial.C : F → MvPolynomial (Fin (2 * (m + 1))) F)) = algebraMap F A :=
    funext fun a ↦ by simp
  have hcompX : ((MvPolynomial.aeval ab).toRingHom ∘
      (MvPolynomial.X : Fin (2 * (m + 1)) → MvPolynomial (Fin (2 * (m + 1))) F)) = ab :=
    funext fun i ↦ by simp
  rw [hcompC, hcompX] at hmap
  rw [← hmap, hpoly k]
  simp only [polyMulTarget_eq_sum, map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X]

/-! ### Straight-line polynomial list builder (`IsArithSLPFrom`) -/

/-- `IsArithSLPFrom n x L` asserts that `L` is a straight-line list of polynomials in
`MvPolynomial σ F` whose first `n` entries are the input variables `X (x i)` and every subsequent
entry is a constant, sum, or product of two earlier entries. -/
@[expose] def IsArithSLPFrom {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) (L : List (MvPolynomial σ F)) : Prop :=
  n ≤ L.length ∧
  (∀ (i : Fin n) (hi : i.val < L.length), L[i.val] = MvPolynomial.X (x i)) ∧
  ∀ k (hk : k < L.length), n ≤ k →
    (∃ a : F, L[k] = MvPolynomial.C a) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) + L[j]'(hj.trans hk)) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) * L[j]'(hj.trans hk))

/-- Every prefix of input variables `(List.finRange n).map (fun i ↦ X (x i))` is a valid
`IsArithSLPFrom n x` of length `n`. -/
theorem isArithSLPFrom_inputs {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) :
    IsArithSLPFrom n x
      ((List.finRange n).map fun i ↦ (MvPolynomial.X (x i) : MvPolynomial σ F)) := by
  refine ⟨by simp, fun i _ ↦ by simp, fun k hk hge ↦ ?_⟩
  simp only [List.length_map, List.length_finRange] at hk
  omega

/-- Every variable `X (x i)` belongs to any `IsArithSLPFrom n x L`. -/
theorem mem_of_isArithSLPFrom_input {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (i : Fin n) :
    MvPolynomial.X (x i) ∈ L := by
  have hi : i.val < L.length := lt_of_lt_of_le i.isLt hL.1
  rw [← hL.2.1 i hi]
  exact List.getElem_mem hi

private lemma isArithSLPFrom_append_singleton {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (P : MvPolynomial σ F)
    (hP : (∃ a : F, P = MvPolynomial.C a) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] + L[j]) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] * L[j])) :
    IsArithSLPFrom n x (L ++ [P]) := by
  have hlen := hL.1
  refine ⟨by simp; omega, fun i _ ↦ ?_, fun k hk hge ↦ ?_⟩
  · have hi : i.val < L.length := lt_of_lt_of_le i.isLt hlen
    rw [List.getElem_append_left hi]
    exact hL.2.1 i hi
  · simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [List.getElem_append_left hlt]
      rcases hL.2.2 k hlt hge with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · refine Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]
        exact hij
      · refine Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]
        exact hij
    · rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rcases hP with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · refine Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hij
      · refine Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hij

/-- Append a constant `C a` to an `IsArithSLPFrom`. -/
theorem IsArithSLPFrom.extend_const {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (a : F) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧
      MvPolynomial.C a ∈ L' :=
  ⟨L ++ [MvPolynomial.C a], isArithSLPFrom_append_singleton hL _ (Or.inl ⟨a, rfl⟩),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the sum `P + Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_add {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P + Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] + L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the product `P * Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_mul {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P * Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] * L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the difference `P - Q` of two elements already in `L` (`3` gates over a ring). -/
theorem IsArithSLPFrom.extend_sub {F : Type*} [CommRing F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 3 ∧ P - Q ∈ L' := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := hL.extend_const (-1 : F)
  obtain ⟨L₂, hL₂, hp₂, hl₂, hneg⟩ := hL₁.extend_mul hm₁ (hp₁.subset hQ)
  obtain ⟨L₃, hL₃, hp₃, hl₃, hsum⟩ := hL₂.extend_add (hp₂.subset (hp₁.subset hP)) hneg
  have heq : P + MvPolynomial.C (-1 : F) * Q = P - Q := by simp [sub_eq_add_neg]
  exact ⟨L₃, hL₃, hp₁.trans (hp₂.trans hp₃), by omega, heq ▸ hsum⟩

/-- Append a family of `k` pointwise sums `a j + b j` to an SLP `L` in at most `k` gates. -/
theorem IsArithSLPFrom.extend_add_family {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {k : ℕ} (a b : Fin k → MvPolynomial σ F) (ha : ∀ j, a j ∈ L) (hb : ∀ j, b j ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + k ∧
      ∀ j : Fin k, a j + b j ∈ L' := by
  induction k with
  | zero => exact ⟨L, hL, List.prefix_refl L, by omega, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)
      (fun j ↦ ha j.castSucc) (fun j ↦ hb j.castSucc)
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ :=
      hLa.extend_add (hpa.subset (ha (Fin.last k))) (hpa.subset (hb (Fin.last k)))
    refine ⟨Lb, hLb, hpa.trans hpb, by omega, Fin.lastCases hmb fun j ↦ hpb.subset (hma j)⟩

/-- Execute an arbitrary arithmetic circuit `c : Circuit (arithSignature F) p q` on inputs
`inp : Fin p → MvPolynomial σ F` already present in `L`, appending exactly `c.size` entries. -/
theorem IsArithSLPFrom.extend_circuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n p q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (c : Circuit (arithSignature F) p q) (inp : Fin p → MvPolynomial σ F)
    (hinp : ∀ i, inp i ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + c.size ∧
      ∀ j : Fin q, c.eval (arithInterpretationWith F MvPolynomial.C) inp j ∈ L' := by
  have hprog : ∀ {g : ℕ} (prog : Program (arithSignature F) p g),
      ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + g ∧
        ∀ w : Wire p g, prog.trace (arithInterpretationWith F MvPolynomial.C) inp w ∈ L' := by
    intro g prog
    induction prog with
    | empty =>
      refine ⟨L, hL, List.prefix_refl L, by simp, fun w ↦ ?_⟩
      cases w with
      | input i => simpa using hinp i
      | gate j => exact j.elim0
    | @gate g prog line ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, htr₁⟩ := ih
      rcases line with ⟨op, wires⟩
      have hstep : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧ L₂.length = L₁.length + 1 ∧
          (Program.gate prog ⟨op, wires⟩).trace (arithInterpretationWith F MvPolynomial.C) inp
            (.gate (Fin.last g)) ∈ L₂ := by
        cases op with
        | const a =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          exact ⟨L₂, hL₂, hp₂, hl₂,
            by rw [Program.trace_gate_last]; simpa [arithInterpretationWith] using hca⟩
        | add =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (htr₁ (wires 0)) (htr₁ (wires 1))
          exact ⟨L₂, hL₂, hp₂, hl₂,
            by rw [Program.trace_gate_last]; simpa [arithInterpretationWith] using hadd⟩
        | mul =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (htr₁ (wires 0)) (htr₁ (wires 1))
          exact ⟨L₂, hL₂, hp₂, hl₂,
            by rw [Program.trace_gate_last]; simpa [arithInterpretationWith] using hmul⟩
      obtain ⟨L₂, hL₂, hp₂, hl₂, hlast⟩ := hstep
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
      cases w using Wire.lastCases with
      | castSucc w' => rw [Program.trace_gate_castSucc]; exact hp₂.subset (htr₁ w')
      | last => exact hlast
  obtain ⟨L', hL', hp, hl, htr⟩ := hprog c.program
  exact ⟨L', hL', hp, hl, fun j ↦ htr (c.outputs j)⟩

/-- Convert an `IsArithSLPFrom n x L` into a multi-output `Circuit (arithSignature F) n q` of
exact gate count `L.length - n` computing any `q` target polynomials in `L`. -/
theorem IsArithSLPFrom.toCircuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (out : Fin q → MvPolynomial σ F) (hout : ∀ j, out j ∈ L) :
    ∃ c : Circuit (arithSignature F) n q,
      c.size = L.length - n ∧
      ∀ j : Fin q, MvPolynomial.rename x (c.polynomial j) = out j := by
  classical
  have hL_len := hL.1
  have hbuild : ∀ (g : ℕ) (hg : n + g ≤ L.length),
      ∃ prog : Program (arithSignature F) n g,
        ∀ (k : ℕ) (hk : k < n + g),
          MvPolynomial.rename x (prog.trace (arithInterpretationWith F MvPolynomial.C)
            MvPolynomial.X (if h : k < n then .input ⟨k, h⟩ else .gate ⟨k - n, by omega⟩)) =
            L[k]'(lt_of_lt_of_le hk hg) := by
    intro g
    induction g with
    | zero =>
      intro hg
      refine ⟨Program.empty, fun k hk ↦ ?_⟩
      have hkn : k < n := by omega
      simp only [hkn, ↓reduceDIte, Program.trace_input, MvPolynomial.rename_X]
      exact (hL.2.1 ⟨k, hkn⟩ (lt_of_lt_of_le hk hg)).symm
    | succ g ih =>
      intro hg
      obtain ⟨prog, htr⟩ := ih (by omega)
      have hk_lt : n + g < L.length := by omega
      let mkWire (t : ℕ) (ht : t < n + g) : Wire n g :=
        if h : t < n then .input ⟨t, h⟩ else .gate ⟨t - n, by omega⟩
      have hline : ∃ line : Line (arithSignature F) n g,
          MvPolynomial.rename x
            ((Program.gate prog line).trace (arithInterpretationWith F MvPolynomial.C)
              MvPolynomial.X (.gate (Fin.last g))) = L[n + g]'hk_lt := by
        rcases hL.2.2 (n + g) hk_lt (by omega) with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
            ⟨i, hi, j, hj, hij⟩
        · refine ⟨⟨.const a, Fin.elim0⟩, ?_⟩
          rw [Program.trace_gate_last]
          change MvPolynomial.rename x (MvPolynomial.C a) = _
          rw [MvPolynomial.rename_C, ha]
        · refine ⟨⟨.add, ![mkWire i hi, mkWire j hj]⟩, ?_⟩
          rw [Program.trace_gate_last]
          change MvPolynomial.rename x
            (prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (mkWire i hi) +
             prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (mkWire j hj)) = _
          rw [map_add, htr i hi, htr j hj, hij]
        · refine ⟨⟨.mul, ![mkWire i hi, mkWire j hj]⟩, ?_⟩
          rw [Program.trace_gate_last]
          change MvPolynomial.rename x
            (prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (mkWire i hi) *
             prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (mkWire j hj)) = _
          rw [map_mul, htr i hi, htr j hj, hij]
      obtain ⟨line, hline_eq⟩ := hline
      refine ⟨Program.gate prog line, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < (n + g) + 1 by omega) with hlt | rfl
      · by_cases hkn : k < n
        · simp only [hkn, ↓reduceDIte]
          change MvPolynomial.rename x ((Program.gate prog line).trace _ _
            (Wire.input ⟨k, hkn⟩).castSucc) = _
          rw [Program.trace_gate_castSucc]
          simpa [hkn] using htr k hlt
        · simp only [hkn, ↓reduceDIte]
          have hcast : (Wire.gate ⟨k - n, by omega⟩ : Wire n (g + 1)) =
              (Wire.gate ⟨k - n, by omega⟩ : Wire n g).castSucc := rfl
          rw [hcast, Program.trace_gate_castSucc]
          simpa [hkn] using htr k hlt
      · have hnot : ¬ n + g < n := by omega
        simp only [hnot, ↓reduceDIte]
        have hlast : (Wire.gate ⟨n + g - n, by omega⟩ : Wire n (g + 1)) = .gate (Fin.last g) := by
          congr 1; apply Fin.ext; dsimp; omega
        rw [hlast]
        exact hline_eq
  obtain ⟨prog, htr⟩ := hbuild (L.length - n) (by omega)
  have hidx : ∀ j : Fin q, ∃ k : ℕ, ∃ hk : k < L.length, L[k] = out j := fun j ↦
    List.getElem_of_mem (hout j)
  choose idx hidx_lt hidx_eq using hidx
  let outWire : Fin q → Wire n (L.length - n) := fun j ↦
    if h : idx j < n then .input ⟨idx j, h⟩ else .gate ⟨idx j - n, by have := hidx_lt j; omega⟩
  refine ⟨⟨prog, outWire⟩, rfl, fun j ↦ ?_⟩
  have hlt' : idx j < n + (L.length - n) := by have := hidx_lt j; omega
  simpa [outWire, Circuit.polynomial, circuit_eval_eq, hidx_eq j] using htr (idx j) hlt'

/-- Every polynomial `P ∈ L` in an `IsArithSLPFrom n x L` satisfies `ComputedWithin P L.length`. -/
theorem IsArithSLPFrom.computedWithin {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial σ F} (hP : P ∈ L) :
    ComputedWithin P L.length := by
  obtain ⟨c, hsz, hc⟩ := hL.toCircuit (fun _ : Fin 1 ↦ P) (fun _ ↦ hP)
  exact ⟨n, x, c, by have := hL.1; omega, hc 0⟩

/-- Substituting polynomials already present in `L` into a `ComputedWithin P s` polynomial
on any variable type `τ` appends at most `s` entries to `L`. -/
theorem IsArithSLPFrom.extend_aeval_computedWithin {F : Type*} [CommSemiring F] {σ τ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial τ F} {s : ℕ} (hP : ComputedWithin P s)
    (sub : τ → MvPolynomial σ F) (hsub : ∀ j, sub j ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + s ∧
      MvPolynomial.aeval sub P ∈ L' := by
  obtain ⟨l, hl_steps, k₀, hk₀, hlk₀⟩ := hP.exists_steps
  have hrec : ∀ t ≤ s, ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + t ∧
      ∀ k < t, MvPolynomial.aeval sub (l k) ∈ L' := by
    intro t
    induction t with
    | zero => exact fun _ ↦ ⟨L, hL, List.prefix_refl L, le_rfl, fun _ h ↦ by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨L₁, hL₁, hp₁, hl₁, hmem₁⟩ := ih (by omega)
      have hnew : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧ L₂.length ≤ L₁.length + 1 ∧
          MvPolynomial.aeval sub (l t) ∈ L₂ := by
        rcases hl_steps t (by omega) with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
            ⟨i, hi, j, hj, hij⟩
        · exact ⟨L₁, hL₁, List.prefix_refl L₁, by omega,
            by rw [hi, MvPolynomial.aeval_X]; exact hp₁.subset (hsub i)⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [ha, MvPolynomial.aeval_C]; exact hca⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [hij, map_add]; exact hadd⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [hij, map_mul]; exact hmul⟩
      obtain ⟨L₂, hL₂, hp₂, hl₂, hmt⟩ := hnew
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hp₂.subset (hmem₁ k hlt)
      · exact hmt
  obtain ⟨L', hL', hp', hl', hmem'⟩ := hrec s le_rfl
  exact ⟨L', hL', hp', hl', hlk₀ ▸ hmem' k₀ hk₀⟩

/-! ### Monotonicity and doubling bounds for `polyMulComplexity` -/

/-- Monotonicity of `polyMulComplexity` up to one constant-zero gate:
`polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1` whenever `m₁ ≤ m₂`. -/
theorem polyMulComplexity_le_add_one (F : Type*) [CommSemiring F] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1 := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m₂
  let g0 : Circuit (arithSignature F) (2 * (m₁ + 1)) 1 :=
    Circuit.oneGate (σ := arithSignature F) (.const 0) Fin.elim0
  let pad : Circuit (arithSignature F) (2 * (m₁ + 1)) (2 * (m₂ + 1)) :=
    { program := g0.program
      outputs := fun j ↦
        if h1 : j.val < m₁ + 1 then .input ⟨j.val, by omega⟩
        else if h2 : m₂ + 1 ≤ j.val ∧ j.val < m₂ + 1 + (m₁ + 1) then
          .input ⟨m₁ + 1 + (j.val - (m₂ + 1)), by omega⟩
        else .gate ⟨0, by simp [g0]⟩ }
  let proj : Circuit (arithSignature F) (2 * m₂ + 1) (2 * m₁ + 1) :=
    Circuit.wiring (arithSignature F) (fun k : Fin (2 * m₁ + 1) ↦ ⟨k.val, by omega⟩)
  let c₁ : Circuit (arithSignature F) (2 * (m₁ + 1)) (2 * m₁ + 1) := proj.comp (c.comp pad)
  have hpad (ab : Fin (2 * (m₁ + 1)) → F) (j : Fin (2 * (m₂ + 1))) :
      pad.eval (arithInterpretation F) ab j =
        if h1 : j.val < m₁ + 1 then ab ⟨j.val, by omega⟩
        else if h2 : m₂ + 1 ≤ j.val ∧ j.val < m₂ + 1 + (m₁ + 1) then
          ab ⟨m₁ + 1 + (j.val - (m₂ + 1)), by omega⟩
        else 0 := by
    change g0.program.trace (arithInterpretation F) ab (pad.outputs j) = _
    dsimp only [pad]
    split_ifs with h1 h2
    · exact Program.trace_input _ _ _ _
    · exact Program.trace_input _ _ _ _
    · change (g0.eval (arithInterpretation F) ab 0) = 0
      simp [g0, Circuit.eval_oneGate, arithInterpretation]
  have hcomp : c₁.Computes (arithInterpretation F) (polyMulTarget F m₁) := by
    intro ab
    funext k
    simp only [c₁, Circuit.eval_comp, proj, Circuit.eval_wiring, Function.comp_apply]
    rw [hc]
    rw [polyMulTarget_eq_coeff_mul, polyMulTarget_eq_coeff_mul]
    have hsum (f₂ : Fin (m₂ + 1) → F) (f₁ : Fin (m₁ + 1) → F)
        (heq : ∀ i : Fin (m₂ + 1), f₂ i = if hi : i.val < m₁ + 1 then f₁ ⟨i.val, hi⟩ else 0) :
        (∑ i : Fin (m₂ + 1), Polynomial.monomial i.val (f₂ i)) =
          ∑ i : Fin (m₁ + 1), Polynomial.monomial i.val (f₁ i) := by
      ext d
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, heq]
      by_cases hd : d < m₁ + 1
      · rw [Finset.sum_eq_single ⟨d, by omega⟩, Finset.sum_eq_single ⟨d, hd⟩]
        · simp [hd]
        · exact fun b _ hb ↦ by simp [show b.val ≠ d from fun he ↦ hb (Fin.ext he)]
        · exact fun hn ↦ absurd (Finset.mem_univ _) hn
        · exact fun b _ hb ↦ by simp [show b.val ≠ d from fun he ↦ hb (Fin.ext he)]
        · exact fun hn ↦ absurd (Finset.mem_univ _) hn
      · rw [Finset.sum_eq_zero fun b _ ↦ by
            by_cases hbd : b.val = d
            · simp [hbd, hd]
            · simp [hbd],
          Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]]
    rw [hsum _ (fun i ↦ ab ⟨i.val, by omega⟩) fun i ↦ by
          rw [hpad]
          by_cases hi : i.val < m₁ + 1
          · simp [hi]
          · simp [hi, show ¬ m₂ + 1 ≤ i.val by omega],
        hsum _ (fun j ↦ ab ⟨m₁ + 1 + j.val, by omega⟩) fun j ↦ by
          rw [hpad]
          by_cases hj : j.val < m₁ + 1
          · simp [hj, show ¬ m₂ + 1 + j.val < m₁ + 1 by omega,
              show m₂ + 1 ≤ m₂ + 1 + j.val ∧ m₂ + 1 + j.val < m₂ + 1 + (m₁ + 1) by omega]
          · simp [hj, show ¬ m₂ + 1 + j.val < m₁ + 1 by omega]]
  refine Nat.sInf_le ⟨c₁, hcomp, ?_⟩
  simp only [c₁, Circuit.size_comp, proj, Circuit.size_wiring, hsize, pad, g0, Circuit.size_oneGate]
  omega

private lemma synthesis_of_circuit {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {n p q : ℕ} {s : Set ((Fin n → U) → U)}
    (c : Circuit σ p q) (args : Fin p → (Fin n → U) → U) (hargs : ∀ i, args i ∈ s) :
    Synthesis I s (Set.range fun j x ↦ c.eval I (fun i ↦ args i x) j) c.size := by
  have hprog : ∀ {g : ℕ} (prog : Program σ p g),
      Synthesis I s (Set.range fun w : Wire p g ↦ fun x ↦ prog.trace I (fun i ↦ args i x) w) g := by
    intro g prog
    induction prog with
    | empty =>
      refine Synthesis.of_subset ?_
      rintro _ ⟨w, rfl⟩
      cases w with
      | input i => simpa using hargs i
      | gate j => exact j.elim0
    | @gate g prog line ih =>
      rcases line with ⟨op, wires⟩
      have hgate := Synthesis.gate (I := I)
        (s := s ∪ Set.range fun w : Wire p g ↦ fun x ↦ prog.trace I (fun i ↦ args i x) w)
        op (fun r x ↦ prog.trace I (fun i ↦ args i x) (wires r))
        (fun r ↦ Set.mem_union_right _ ⟨wires r, rfl⟩)
      refine (ih.comp hgate).mono Set.Subset.rfl ?_ le_rfl
      rintro _ ⟨w, rfl⟩
      cases w using Wire.lastCases with
      | castSucc w' =>
        exact Set.mem_union_left _
          ⟨w', funext fun x ↦ (Program.trace_gate_castSucc _ _ _ _ _).symm⟩
      | last =>
        exact Set.mem_union_right _
          (Set.mem_singleton_iff.mpr (funext fun x ↦ Program.eval_gate_last _ _ _ _))
  refine (hprog c.program).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨j, rfl⟩
  exact ⟨c.outputs j, rfl⟩

private lemma polyMulTarget_split_coeff {F : Type*} [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (2 * m + 2)) → F) (k : Fin (2 * (2 * m + 1) + 1)) :
    let mkInp (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ 2 * (2 * m + 2))
        (hb : bOff + m + 1 ≤ 2 * (2 * m + 2)) : Fin (2 * (m + 1)) → F := fun i ↦
      if hi : i.val < m + 1 then ab ⟨aOff + i.val, by omega⟩
      else ab ⟨bOff + (i.val - (m + 1)), by omega⟩
    let P00 := polyMulTarget F m (mkInp 0 (2 * m + 2) (by omega) (by omega))
    let P01 := polyMulTarget F m (mkInp 0 (3 * m + 3) (by omega) (by omega))
    let P10 := polyMulTarget F m (mkInp (m + 1) (2 * m + 2) (by omega) (by omega))
    let P11 := polyMulTarget F m (mkInp (m + 1) (3 * m + 3) (by omega) (by omega))
    polyMulTarget F (2 * m + 1) ab k =
      if h1 : k.val ≤ m then P00 ⟨k.val, by omega⟩
      else if h2 : k.val ≤ 2 * m then
        P00 ⟨k.val, by omega⟩ + (P01 ⟨k.val - (m + 1), by omega⟩ + P10 ⟨k.val - (m + 1), by omega⟩)
      else if h3 : k.val = 2 * m + 1 then P01 ⟨m, by omega⟩ + P10 ⟨m, by omega⟩
      else if h4 : k.val ≤ 3 * m + 1 then
        (P01 ⟨k.val - (m + 1), by omega⟩ + P10 ⟨k.val - (m + 1), by omega⟩) +
          P11 ⟨k.val - (2 * m + 2), by omega⟩
      else P11 ⟨k.val - (2 * m + 2), by omega⟩ := by
  classical
  intro mkInp P00 P01 P10 P11
  let slice (off : ℕ) (h : off + m + 1 ≤ 2 * (2 * m + 2)) : Polynomial F :=
    ∑ i : Fin (m + 1), Polynomial.monomial i.val (ab ⟨off + i.val, by omega⟩)
  have hslice_coeff (off : ℕ) (h : off + m + 1 ≤ 2 * (2 * m + 2)) (d : ℕ) :
      (slice off h).coeff d = if hd : d < m + 1 then ab ⟨off + d, by omega⟩ else 0 := by
    simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hd : d < m + 1
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp [hd]
      · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · simp only [hd, ↓reduceDIte]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
  have hsplit (off : ℕ) (h : off + 2 * m + 2 ≤ 2 * (2 * m + 2)) :
      (∑ i : Fin (2 * m + 2), Polynomial.monomial i.val (ab ⟨off + i.val, by omega⟩)) =
      slice off (by omega) + Polynomial.X ^ (m + 1) * slice (off + m + 1) (by omega) := by
    ext d
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_monomial, hslice_coeff]
    by_cases hd : d < 2 * m + 2
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · by_cases hdm : d < m + 1
        · simp [hdm, show ¬ m + 1 ≤ d by omega]
        · simp [hdm, show m + 1 ≤ d by omega, show d - (m + 1) < m + 1 by omega,
            show off + m + 1 + (d - (m + 1)) = off + d by omega]
      · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]]
      simp [show ¬ d < m + 1 by omega, show ¬ d - (m + 1) < m + 1 by omega]
  have hcoeff_mk (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ 2 * (2 * m + 2))
      (hb : bOff + m + 1 ≤ 2 * (2 * m + 2)) (j : Fin (2 * m + 1)) :
      polyMulTarget F m (mkInp aOff bOff ha hb) j =
        (slice aOff ha * slice bOff hb).coeff j.val := by
    rw [polyMulTarget_eq_coeff_mul]
    refine congrArg (fun p : Polynomial F ↦ p.coeff j.val) (congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun i _ ↦ by dsimp only [mkInp]; rw [dite_eq_left i.isLt])
      (Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [mkInp]
        rw [dite_eq_right (show ¬ m + 1 + i.val < m + 1 by omega)]
        exact congrArg (Polynomial.monomial i.val) (congrArg ab (Fin.ext (by dsimp; omega)))))
  have hmul_zero (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ 2 * (2 * m + 2))
      (hb : bOff + m + 1 ≤ 2 * (2 * m + 2)) (d : ℕ) (hd : 2 * m < d) :
      (slice aOff ha * slice bOff hb).coeff d = 0 := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hs := Finset.mem_antidiagonal.mp hp
    by_cases h1 : m < p.1
    · rw [hslice_coeff aOff ha, dite_eq_right (by omega), zero_mul]
    · rw [hslice_coeff bOff hb, dite_eq_right (by omega), mul_zero]
  let Alo := slice 0 (by omega)
  let Ahi := slice (m + 1) (by omega)
  let Blo := slice (2 * m + 2) (by omega)
  let Bhi := slice (3 * m + 3) (by omega)
  have hexp :
      (Alo + Polynomial.X ^ (m + 1) * Ahi) * (Blo + Polynomial.X ^ (m + 1) * Bhi) =
      Alo * Blo + Polynomial.X ^ (m + 1) * (Alo * Bhi + Ahi * Blo) +
        Polynomial.X ^ (2 * m + 2) * (Ahi * Bhi) := by
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add]
    ring
  rw [polyMulTarget_eq_coeff_mul,
    show (∑ i : Fin (2 * m + 2), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩)) =
        Alo + Polynomial.X ^ (m + 1) * Ahi by
      simpa only [Nat.zero_add] using hsplit 0 (by omega),
    show (∑ j : Fin (2 * m + 2), Polynomial.monomial j.val (ab ⟨2 * m + 2 + j.val, by omega⟩)) =
        Blo + Polynomial.X ^ (m + 1) * Bhi by
      simpa only [show 2 * m + 2 + m + 1 = 3 * m + 3 by omega] using hsplit (2 * m + 2) (by omega),
    hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  by_cases h1 : k.val ≤ m
  · simp [h1, P00, Alo, Blo, hcoeff_mk, show ¬ m + 1 ≤ k.val by omega,
      show ¬ 2 * m + 2 ≤ k.val by omega]
  · by_cases h2 : k.val ≤ 2 * m
    · simp [h1, h2, P00, P01, P10, Alo, Ahi, Blo, Bhi, hcoeff_mk, show m + 1 ≤ k.val by omega,
        show ¬ 2 * m + 2 ≤ k.val by omega]
    · by_cases h3 : k.val = 2 * m + 1
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        simp [P01, P10, Alo, Ahi, Blo, Bhi, hcoeff_mk,
          hmul_zero 0 (2 * m + 2) _ _ k.val (by omega),
          show m + 1 ≤ k.val by omega, show ¬ 2 * m + 2 ≤ k.val by omega,
          show k.val - (m + 1) = m by omega]
      · by_cases h4 : k.val ≤ 3 * m + 1
        · simp [h1, h2, h3, h4, P01, P10, P11, Alo, Ahi, Blo, Bhi, hcoeff_mk,
            hmul_zero 0 (2 * m + 2) _ _ k.val (by omega),
            show m + 1 ≤ k.val by omega, show 2 * m + 2 ≤ k.val by omega]
        · simp [h1, h2, h3, h4, P11, Alo, Ahi, Blo, Bhi, hcoeff_mk,
            hmul_zero 0 (2 * m + 2) _ _ k.val (by omega),
            hmul_zero 0 (3 * m + 3) _ _ (k.val - (m + 1)) (by omega),
            hmul_zero (m + 1) (2 * m + 2) _ _ (k.val - (m + 1)) (by omega),
            show m + 1 ≤ k.val by omega, show 2 * m + 2 ≤ k.val by omega]

private lemma polyMulComplexity_two_mul_add_one_tight (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F (2 * m + 1) ≤ 4 * polyMulComplexity F m + 4 * m + 1 := by
  classical
  obtain ⟨c, hc, hc_sz⟩ := exists_polyMulTarget_min F m
  let N := 2 * (2 * m + 2)
  let I := arithInterpretation F
  let mkArgs (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N) :
      Fin (2 * (m + 1)) → (Fin N → F) → F := fun i ab ↦
    if hi : i.val < m + 1 then ab ⟨aOff + i.val, by omega⟩
    else ab ⟨bOff + (i.val - (m + 1)), by omega⟩
  have hmkArgs {aOff bOff : ℕ} {ha : aOff + m + 1 ≤ N} {hb : bOff + m + 1 ≤ N} (i) :
      mkArgs aOff bOff ha hb i ∈ inputs N := by
    dsimp only [mkArgs]
    split_ifs <;> exact ⟨_, rfl⟩
  let P (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N)
      (j : Fin (2 * m + 1)) (ab : Fin N → F) : F :=
    polyMulTarget F m (fun i ↦ mkArgs aOff bOff ha hb i ab) j
  have hblock {aOff bOff : ℕ} (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N) :
      Synthesis I (inputs N) (Set.range (P aOff bOff ha hb)) c.size := by
    have hfun : (fun j x ↦ c.eval I (fun i ↦ mkArgs aOff bOff ha hb i x) j) = P aOff bOff ha hb :=
      funext fun j ↦ funext fun x ↦ congrFun (hc (fun i ↦ mkArgs aOff bOff ha hb i x)) j
    exact hfun ▸ synthesis_of_circuit (I := I) c (mkArgs aOff bOff ha hb)
      (hmkArgs (ha := ha) (hb := hb))
  let P00 := P 0 (2 * m + 2) (by omega) (by omega)
  let P01 := P 0 (3 * m + 3) (by omega) (by omega)
  let P10 := P (m + 1) (2 * m + 2) (by omega) (by omega)
  let P11 := P (m + 1) (3 * m + 3) (by omega) (by omega)
  have h4 : Synthesis I (inputs N)
      ((Set.range P00 ∪ Set.range P01) ∪ (Set.range P10 ∪ Set.range P11)) (4 * c.size) := by
    simpa [show c.size + c.size + (c.size + c.size) = 4 * c.size by omega] using
      ((hblock (aOff := 0) (bOff := 2 * m + 2) (by omega) (by omega)).union
        (hblock (aOff := 0) (bOff := 3 * m + 3) (by omega) (by omega))).union
        ((hblock (aOff := m + 1) (bOff := 2 * m + 2) (by omega) (by omega)).union
          (hblock (aOff := m + 1) (bOff := 3 * m + 3) (by omega) (by omega)))
  let mid (j : Fin (2 * m + 1)) (ab : Fin N → F) : F := P01 j ab + P10 j ab
  let lo (j : Fin m) (ab : Fin N → F) : F :=
    P00 ⟨m + 1 + j.val, by omega⟩ ab + mid ⟨j.val, by omega⟩ ab
  let hi (j : Fin m) (ab : Fin N → F) : F :=
    mid ⟨m + 1 + j.val, by omega⟩ ab + P11 ⟨j.val, by omega⟩ ab
  have hmid : Synthesis I (inputs N ∪
      ((Set.range P00 ∪ Set.range P01) ∪ (Set.range P10 ∪ Set.range P11)))
      (Set.range mid) (2 * m + 1) := by
    simpa [Finset.sum_const, Fintype.card_fin] using
      Synthesis.family (I := I) mid (fun _ ↦ 1) fun j ↦
        Synthesis.arith_add (Set.mem_union_right _ (Or.inl (Or.inr ⟨j, rfl⟩)))
          (Set.mem_union_right _ (Or.inr (Or.inl ⟨j, rfl⟩)))
  have h4mid := h4.comp hmid
  have hlo : Synthesis I (inputs N ∪
      (((Set.range P00 ∪ Set.range P01) ∪ (Set.range P10 ∪ Set.range P11)) ∪ Set.range mid))
      (Set.range lo) m := by
    simpa [Finset.sum_const, Fintype.card_fin] using
      Synthesis.family (I := I) lo (fun _ ↦ 1) fun j ↦
        Synthesis.arith_add
          (Set.mem_union_right _ (Or.inl (Or.inl (Or.inl ⟨⟨m + 1 + j.val, by omega⟩, rfl⟩))))
          (Set.mem_union_right _ (Or.inr ⟨⟨j.val, by omega⟩, rfl⟩))
  have hhi : Synthesis I (inputs N ∪
      (((Set.range P00 ∪ Set.range P01) ∪ (Set.range P10 ∪ Set.range P11)) ∪ Set.range mid))
      (Set.range hi) m := by
    simpa [Finset.sum_const, Fintype.card_fin] using
      Synthesis.family (I := I) hi (fun _ ↦ 1) fun j ↦
        Synthesis.arith_add
          (Set.mem_union_right _ (Or.inr ⟨⟨m + 1 + j.val, by omega⟩, rfl⟩))
          (Set.mem_union_right _ (Or.inl (Or.inr (Or.inr ⟨⟨j.val, by omega⟩, rfl⟩))))
  have hall := h4mid.comp (hlo.union hhi)
  have hsub : Set.range (fun k ab ↦ polyMulTarget F (2 * m + 1) ab k) ⊆
      ((((Set.range P00 ∪ Set.range P01) ∪ (Set.range P10 ∪ Set.range P11)) ∪ Set.range mid) ∪
        (Set.range lo ∪ Set.range hi)) := by
    rintro _ ⟨k, rfl⟩
    by_cases h1 : k.val ≤ m
    · refine Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨k.val, by omega⟩, funext fun ab ↦ ?_⟩)))
      dsimp only
      rw [polyMulTarget_split_coeff m ab k, dite_eq_left h1]
    · by_cases h2 : k.val ≤ 2 * m
      · refine Or.inr (Or.inl ⟨⟨k.val - (m + 1), by omega⟩, funext fun ab ↦ ?_⟩)
        dsimp only
        rw [polyMulTarget_split_coeff m ab k, dite_eq_right h1, dite_eq_left h2]
        simp [lo, mid, P00, P01, P10, P, mkArgs, show m + 1 + (k.val - (m + 1)) = k.val by omega]
      · by_cases h3 : k.val = 2 * m + 1
        · refine Or.inl (Or.inr ⟨⟨m, by omega⟩, funext fun ab ↦ ?_⟩)
          dsimp only
          rw [polyMulTarget_split_coeff m ab k, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        · by_cases h4' : k.val ≤ 3 * m + 1
          · refine Or.inr (Or.inr ⟨⟨k.val - (2 * m + 2), by omega⟩, funext fun ab ↦ ?_⟩)
            dsimp only
            rw [polyMulTarget_split_coeff m ab k, dite_eq_right h1, dite_eq_right h2,
              dite_eq_right h3, dite_eq_left h4']
            simp [hi, mid, P01, P10, P11, P, mkArgs,
              show m + 1 + (k.val - (2 * m + 2)) = k.val - (m + 1) by omega]
          · refine Or.inl (Or.inl (Or.inr (Or.inr ⟨⟨k.val - (2 * m + 2), by omega⟩,
              funext fun ab ↦ ?_⟩)))
            dsimp only
            rw [polyMulTarget_split_coeff m ab k, dite_eq_right h1, dite_eq_right h2,
              dite_eq_right h3, dite_eq_right h4']
  obtain ⟨cBig, hcBig, hszBig⟩ := (hall.mono Set.Subset.rfl hsub le_rfl).exists_circuit_outputs
  exact (Nat.sInf_le (s := {s | ∃ c : Circuit (arithSignature F) (2 * (2 * m + 1 + 1))
      (2 * (2 * m + 1) + 1), c.Computes (arithInterpretation F) (polyMulTarget F (2 * m + 1)) ∧
      c.size = s}) ⟨cBig, hcBig, rfl⟩).trans (by omega)

/-- Doubling bound for polynomial multiplication over any nontrivial commutative semiring:
`polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul_add_one (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m := by
  have h1 := polyMulComplexity_two_mul_add_one_tight F m
  have h2 := two_mul_add_one_le_polyMulComplexity F m
  omega

/-- Doubling bound for polynomial multiplication over any nontrivial commutative semiring:
`polyMulComplexity F (2 * m) ≤ 6 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    polyMulComplexity F (2 * m) ≤ 6 * polyMulComplexity F m := by
  have h1 := polyMulComplexity_le_add_one F (show 2 * m ≤ 2 * m + 1 by omega)
  have h2 := polyMulComplexity_two_mul_add_one_tight F m
  have h3 := two_mul_add_one_le_polyMulComplexity F m
  omega

/-- Concrete non-vacuity checks over `ℕ` (nontrivial semiring, non-field) and `ℤ` (infinite
integral domain, non-field): linear lower bound, schoolbook upper bound, doubling bound
`M(4) ≤ 6 M(2)`, and algebra transfer to `Polynomial ℤ`. -/
private example :
    (5 ≤ polyMulComplexity ℕ 2 ∧ polyMulComplexity ℕ 2 ≤ 18) ∧
      polyMulComplexity ℕ 4 ≤ 6 * polyMulComplexity ℕ 2 ∧
      ∃ c : Circuit (arithSignature ℤ) 4 3,
        c.size = polyMulComplexity ℤ 1 ∧
        ∀ ab : Fin 4 → Polynomial ℤ,
          c.eval (arithInterpretationWith ℤ (algebraMap ℤ (Polynomial ℤ))) ab =
            polyMulTarget (Polynomial ℤ) 1 ab := by
  obtain ⟨c, hsz, halg⟩ := exists_circuit_polyMulTarget_algebra ℤ 1
  exact ⟨⟨two_mul_add_one_le_polyMulComplexity ℕ 2, polyMulComplexity_le ℕ 2⟩,
    polyMulComplexity_two_mul ℕ 2, c, hsz, fun ab ↦ halg ab⟩

end Cslib.Circuits.Arithmetic
