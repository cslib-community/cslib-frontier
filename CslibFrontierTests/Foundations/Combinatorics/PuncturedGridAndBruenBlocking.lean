/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs

/-!
# Client tests for `PuncturedGridAndBruenBlocking`

Concrete non-vacuous instantiations of all 13 public declarations in
`Cslib.CombinatorialNullstellensatz` across `ℤ`, `ℚ`, `ZMod 2`, and `ZMod 3` — including a
support-maximal denominator-cleared Schauz–Lasoń witness with `f.totalDegree > ∑ i, t i`, a
Ball–Serra subgrid puncture witness with `2 ≤ #(D i)`, trivial `0 = 0` hyperplane coverage edge
cases, tight punctured-origin hyperplane `t`-covers (`t = 1, 2`) with distinct hyperplane
point-sets, and Brouwer–Schrijver / Bruen point-set blocking sets.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.PuncturedGridAndBruenBlocking

open Cslib.CombinatorialNullstellensatz Cslib.Combinatorics.Kakeya Finset MvPolynomial
open scoped BigOperators

/-! ### 1. Product vanishing order and support-maximal Schauz–Lasoń grid formulas (`ℚ`, `ℤ`) -/

example :
    VanishesToOrder
      (∏ j : Fin 2, (X j - C ((![1, 2] : Fin 2 → ℤ) j)))
      ![1, 2] 2 := by
  have h := vanishesToOrder_prod_ge (Finset.univ : Finset (Fin 2))
    (fun j => (X j - C ((![1, 2] : Fin 2 → ℤ) j))) ![1, 2]
  have hcard : (Finset.univ.filter fun j : Fin 2 =>
      MvPolynomial.eval ![1, 2] (X j - C ((![1, 2] : Fin 2 → ℤ) j)) = 0).card = 2 := by
    have hall : (Finset.univ.filter fun j : Fin 2 =>
        MvPolynomial.eval ![1, 2] (X j - C ((![1, 2] : Fin 2 → ℤ) j)) = 0) = Finset.univ := by
      ext j; simp
    rw [hall]; decide
  rwa [hcard] at h

/-- Concrete denominator-cleared Schauz–Lasoń test over `ℤ` strictly beyond
`f.totalDegree ≤ ∑ t_i`: `f = X_0 X_1 + X_0^3` has `totalDegree = 3 > 2 = 1 + 1`, yet `(1, 1)` is
support-maximal. -/
example :
    let f : MvPolynomial (Fin 2) ℤ := X 0 * X 1 + X 0 ^ 3
    let S : Fin 2 → Finset ℤ := ![({0, 1} : Finset ℤ), ({0, 2} : Finset ℤ)]
    let D : Fin 2 → ℤ :=
      fun i => ∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd)
    (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) < f.totalDegree ∧
    f.coeff (Finsupp.equivFunOnFinite.symm ![1, 1]) * (∏ i : Fin 2, D i) =
      ∑ a ∈ Fintype.piFinset S,
        MvPolynomial.eval a f * ∏ i : Fin 2,
          ∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ a i),
            (p.fst - p.snd) := by
  let f : MvPolynomial (Fin 2) ℤ := X 0 * X 1 + X 0 ^ 3
  have hmon1 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hmon3 : (X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 3) 1 := by
    rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hne : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h
    have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
    simp at h0
  have hgtZ : (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) < f.totalDegree := by
    have hcoeff3 : f.coeff (Finsupp.single 0 3) = 1 := by
      simp only [f, hmon1, hmon3, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
        ite_true, ite_eq_right hne.symm, zero_add]
    have hmem3 : Finsupp.single (0 : Fin 2) 3 ∈ f.support := by
      rw [mem_support_iff, hcoeff3]; exact one_ne_zero
    have hle := MvPolynomial.le_totalDegree hmem3
    simp only [Finsupp.sum_single_index] at hle
    have hsum : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 2 := by decide
    omega
  have hmaxZ : ∀ m ∈ f.support, (∀ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i ≤ m i) →
      m = Finsupp.equivFunOnFinite.symm ![1, 1] := by
    intro m hm hle
    have hsub := Finset.mem_union.mp (MvPolynomial.support_add hm)
    rcases hsub with hm1 | hm3
    · rw [hmon1] at hm1
      have heq : m = Finsupp.single 0 1 + Finsupp.single 1 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm1)
      rw [heq]
      ext i
      fin_cases i <;> simp
    · rw [hmon3] at hm3
      have heq : m = Finsupp.single 0 3 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm3)
      have h1 := hle 1
      rw [heq] at h1
      simp at h1
  exact ⟨hgtZ, coeff_mul_prod_diff_eq_sum_grid (X 0 * X 1 + X 0 ^ 3) ![1, 1]
    ![({0, 1} : Finset ℤ), ({0, 2} : Finset ℤ)] hmaxZ
    (fun i => by fin_cases i <;> decide)⟩

/-! ### 2. Ball–Serra subgrid-punctured Hasse multiplicity bound over `ℤ` -/

example :
    3 ≤ ((X (0 : Fin 2) - 1) * (X 1 - 1) * (X 0 + X 1 - 1) :
      MvPolynomial (Fin 2) ℤ).totalDegree := by
  let f : Fin 3 → MvPolynomial (Fin 2) ℤ := ![X 0 - 1, X 1 - 1, X 0 + X 1 - 1]
  have hprod : ((X (0 : Fin 2) - 1) * (X 1 - 1) * (X 0 + X 1 - 1) : MvPolynomial (Fin 2) ℤ) =
      ∏ j : Fin 3, f j := by
    simp [f, Fin.prod_univ_three, mul_assoc]
  rw [hprod]
  have hlb := ballSerra_punctured_grid_totalDegree
    (R := ℤ) (n := 2) (t := 2) (s := 0) (P := ∏ j : Fin 3, f j)
    (fun _ : Fin 2 => ({0, 1} : Finset ℤ)) (fun _ : Fin 2 => ({0} : Finset ℤ))
    (fun _ => by decide) (u := ![0, 0])
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun a ha hnotD => ?_) (vanishesToOrder_zero _ _) ?_ (0 : Fin 2)
  · simpa [Fin.sum_univ_two] using hlb
  · have ha0 : a 0 = 0 ∨ a 0 = 1 := by simpa using ha 0
    have ha1 : a 1 = 0 ∨ a 1 = 1 := by simpa using ha 1
    have hau : a ≠ ![0, 0] := by
      intro h
      obtain ⟨k, hk⟩ := hnotD
      fin_cases k <;> simp [h] at hk
    have hcard : 2 ≤ (Finset.univ.filter fun j : Fin 3 => MvPolynomial.eval a (f j) = 0).card := by
      rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1
      · exfalso; apply hau; ext i; fin_cases i <;> simp [h0, h1]
      · have hsub : ({1, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 => MvPolynomial.eval a (f j) = 0 := by
          intro j hj; fin_cases j <;> simp [f, h0, h1] at hj ⊢
        calc 2 = ({1, 2} : Finset (Fin 3)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 => MvPolynomial.eval a (f j) = 0 := by
          intro j hj; fin_cases j <;> simp [f, h0, h1] at hj ⊢
        calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
      · have hsub : ({0, 1} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 => MvPolynomial.eval a (f j) = 0 := by
          intro j hj; fin_cases j <;> simp [f, h0, h1] at hj ⊢
        calc 2 = ({0, 1} : Finset (Fin 3)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
    exact vanishesToOrder_mono hcard (vanishesToOrder_prod_ge Finset.univ f a)
  · intro h1
    have h0 := h1 0 (by simp)
    rw [mvHasseDeriv_zero_order] at h0
    simp [f, Fin.prod_univ_three] at h0

/-- Concrete Ball–Serra Theorem 4.1 subgrid puncture witness with `2 ≤ #(D i)` (`S_i = {0,1,2}`,
`D_i = {0,1}`, `t = 2`, `s = 0`). -/
example :
    (∀ _ : Fin 2, 2 ≤ (({0, 1} : Finset ℤ)).card) ∧
    3 ≤ ((X (0 : Fin 2) - 2) * (X 0 - 2) * (X 1 - 2) * (X 1 - 2) :
      MvPolynomial (Fin 2) ℤ).totalDegree := by
  let f : Fin 4 → MvPolynomial (Fin 2) ℤ := ![X 0 - 2, X 0 - 2, X 1 - 2, X 1 - 2]
  have hprod : ((X (0 : Fin 2) - 2) * (X 0 - 2) * (X 1 - 2) * (X 1 - 2) :
      MvPolynomial (Fin 2) ℤ) = ∏ j : Fin 4, f j := by
    simp [f, Fin.prod_univ_four, mul_assoc]
  refine ⟨fun _ => by decide, ?_⟩
  rw [hprod]
  have hlb := ballSerra_punctured_grid_totalDegree
    (R := ℤ) (n := 2) (t := 2) (s := 0) (P := ∏ j : Fin 4, f j)
    (fun _ : Fin 2 => ({0, 1, 2} : Finset ℤ)) (fun _ : Fin 2 => ({0, 1} : Finset ℤ))
    (fun _ => by decide) (u := ![0, 0])
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun a ha hnotD => ?_) (vanishesToOrder_zero _ _) ?_ (0 : Fin 2)
  · simpa [Fin.sum_univ_two] using hlb
  · obtain ⟨k, hk⟩ := hnotD
    have hcard : 2 ≤ (Finset.univ.filter fun j : Fin 4 => MvPolynomial.eval a (f j) = 0).card := by
      fin_cases k
      · have ha0 : a 0 = 2 := by
          have hmem := ha 0
          have hnot : a 0 ∉ ({0, 1} : Finset ℤ) := hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hnot
          omega
        have hsub : ({0, 1} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun j : Fin 4 => MvPolynomial.eval a (f j) = 0 := by
          intro j hj; fin_cases j <;> simp [f, ha0] at hj ⊢
        calc 2 = ({0, 1} : Finset (Fin 4)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
      · have ha1 : a 1 = 2 := by
          have hmem := ha 1
          have hnot : a 1 ∉ ({0, 1} : Finset ℤ) := hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hnot
          omega
        have hsub : ({2, 3} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun j : Fin 4 => MvPolynomial.eval a (f j) = 0 := by
          intro j hj; fin_cases j <;> simp [f, ha1] at hj ⊢
        calc 2 = ({2, 3} : Finset (Fin 4)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
    exact vanishesToOrder_mono hcard (vanishesToOrder_prod_ge Finset.univ f a)
  · intro h1
    have h0 := h1 0 (by simp)
    rw [mvHasseDeriv_zero_order] at h0
    simp [f, Fin.prod_univ_four] at h0

/-! ### 3. `gridMinProd`, optimality/attainment, and uniform closed form -/

example :
    gridMinProd ![5, 2, 3] 2 = 10 ∧
    (∀ c : Fin 3 → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ (![5, 2, 3] : Fin 3 → ℕ) i) →
      (∑ i, ((![5, 2, 3] : Fin 3 → ℕ) i - c i)) ≤ 2 → 10 ≤ ∏ i, c i) ∧
    ∃ c : Fin 3 → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ (![5, 2, 3] : Fin 3 → ℕ) i) ∧
      (∑ i, ((![5, 2, 3] : Fin 3 → ℕ) i - c i)) ≤ 2 ∧ ∏ i, c i = 10 := by
  have h := gridMinProd_le_prod_and_attained ![5, 2, 3] (fun i => by fin_cases i <;> decide) 2
  have hval : gridMinProd ![5, 2, 3] 2 = 10 := by
    obtain ⟨hopt, c, hbd, hsum, hprod⟩ := h
    refine le_antisymm ?_ ?_
    · have hle := hopt ![5, 1, 2] (fun i => by fin_cases i <;> decide) (by decide)
      simpa [Fin.prod_univ_three] using hle
    · rw [← hprod, Fin.prod_univ_three]
      have h0 := hbd 0
      have h1 := hbd 1
      have h2 := hbd 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      rw [Fin.sum_univ_three] at hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
      rcases (by omega : c 0 = 3 ∨ c 0 = 4 ∨ c 0 = 5) with hc0 | hc0 | hc0 <;>
        rcases (by omega : c 1 = 1 ∨ c 1 = 2) with hc1 | hc1 <;>
        rcases (by omega : c 2 = 1 ∨ c 2 = 2 ∨ c 2 = 3) with hc2 | hc2 | hc2 <;>
        simp_all
  rw [hval] at h
  exact ⟨hval, h⟩

example : gridMinProd (fun _ : Fin 3 => 3) 3 = 6 := by
  rw [gridMinProd_const (by decide : 2 ≤ 3) 3]
  decide

/-! ### 4. Multiplicity nonzero-locus, hyperplane covers, punctured covers, and Bruen blocking -/

open scoped Classical in
example :
    2 ≤ ((Fintype.piFinset (fun _ : Fin 2 => ({0, 1} : Finset ℤ))).filter
      (fun a => ¬ VanishesToOrder ((X (0 : Fin 2) - 1) * (X 1 - 1)) a 2)).card := by
  let P : MvPolynomial (Fin 2) ℤ := (X 0 - 1) * (X 1 - 1)
  have hdeg : P.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : ∀ j : Fin 2, ((X j - 1 : MvPolynomial (Fin 2) ℤ)).totalDegree ≤ 1 := fun j =>
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp))
    exact Nat.add_le_add (h1 0) (h1 1)
  have hne : ∃ u ∈ Fintype.piFinset (fun _ : Fin 2 => ({0, 1} : Finset ℤ)),
      ¬ VanishesToOrder P u 2 := by
    refine ⟨![0, 0], Fintype.mem_piFinset.mpr (fun i => by fin_cases i <;> decide), fun h => ?_⟩
    have h0 := h 0 (by simp)
    rw [mvHasseDeriv_zero_order] at h0
    simp [P] at h0
  have hlb := gridMinProd_le_card_not_vanishesToOrder (R := ℤ) (n := 2) (t := 2)
    (fun _ => {0, 1}) P hne
  have hcard : (fun _ : Fin 2 => ({0, 1} : Finset ℤ).card) = fun _ => 2 :=
    funext fun _ => by decide
  rw [hcard, gridMinProd_const (by decide : 2 ≤ 2)] at hlb
  have h2le : 2 ≤ if P.totalDegree - (2 - 1) < 2 * (2 - 1) then
      (2 - (P.totalDegree - (2 - 1)) % (2 - 1)) *
        2 ^ (2 - 1 - (P.totalDegree - (2 - 1)) / (2 - 1))
      else 1 := by
    split_ifs with hlt
    · simp only [Nat.reduceSub, Nat.mod_one, tsub_zero, Nat.div_one]
      have : 1 ≤ 2 ^ (1 - (P.totalDegree - 1)) := Nat.one_le_pow _ _ (by decide)
      omega
    · exfalso; omega
  exact h2le.trans hlb

example :
    1 ≤ (Fintype.piFinset (fun _ : Fin 2 => ({0, 1} : Finset ℚ)) ∩ {![0, 0]}).card := by
  let coeff : Fin 3 → Fin 2 → ℚ := ![fun _ => 0, ![1, 0], ![0, 1]]
  let rhs : Fin 3 → ℚ := ![0, 1, 1]
  have h := alonFuredi_multiplicity_hyperplane_cover (K := ℚ) (n := 2) (m := 3) (t := 2)
    (fun _ => {0, 1}) {![0, 0]} coeff rhs ?_ ?_
  · have hv : gridMinProd (fun _ : Fin 2 => ({0, 1} : Finset ℚ).card) (3 - (2 - 1)) = 1 := by
      have hcard : (fun _ : Fin 2 => ({0, 1} : Finset ℚ).card) = fun _ => 2 :=
        funext fun _ => by decide
      rw [hcard, gridMinProd_const (by decide : 2 ≤ 2)]
      decide
    rwa [hv] at h
  · intro a ha haU
    have ha0 : a 0 = 0 ∨ a 0 = 1 := by simpa using Fintype.mem_piFinset.mp ha 0
    have ha1 : a 1 = 0 ∨ a 1 = 1 := by simpa using Fintype.mem_piFinset.mp ha 1
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1
    · exfalso; apply haU; rw [Finset.mem_singleton]; ext i; fin_cases i <;> simp [h0, h1]
    · have hsub : ({0, 2} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun j : Fin 3 => (∑ i : Fin 2, coeff j i * a i) = rhs j := by
        intro j hj; fin_cases j <;> simp [coeff, rhs, Fin.sum_univ_two, h0, h1] at hj ⊢
      calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
        _ ≤ _ := Finset.card_le_card hsub
    · have hsub : ({0, 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun j : Fin 3 => (∑ i : Fin 2, coeff j i * a i) = rhs j := by
        intro j hj; fin_cases j <;> simp [coeff, rhs, Fin.sum_univ_two, h0, h1] at hj ⊢
      calc 2 = ({0, 1} : Finset (Fin 3)).card := by decide
        _ ≤ _ := Finset.card_le_card hsub
    · have hsub : ({0, 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun j : Fin 3 => (∑ i : Fin 2, coeff j i * a i) = rhs j := by
        intro j hj; fin_cases j <;> simp [coeff, rhs, Fin.sum_univ_two, h0, h1] at hj ⊢
      calc 2 = ({0, 1} : Finset (Fin 3)).card := by decide
        _ ≤ _ := Finset.card_le_card hsub
  · refine ⟨![0, 0], Finset.mem_inter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => by fin_cases i <;> decide), Finset.mem_singleton_self _⟩, ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin 3 =>
        (∑ i : Fin 2, coeff j i * (![0, 0] : Fin 2 → ℚ) i) = rhs j) = {0} := by
      ext j; fin_cases j <;> simp [coeff, rhs, Fin.sum_univ_two]
    rw [hfilt]; decide

example :
    4 ≤ (Finset.univ.filter fun x : Fin 3 → Bool => x 0 = false).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U : Finset (Fin 3 → Bool) := Finset.univ.filter fun x => x 0 = false
  let coeff : Fin 1 → Fin 3 → ZMod 2 := fun _ => ![1, 0, 0]
  let rhs : Fin 1 → ZMod 2 := fun _ => 1
  have h := two_pow_le_card_booleanCube_uncovered (K := ZMod 2) (n := 3) (m := 1) (t := 1)
    U coeff rhs ?_ ?_
  · simpa using h
  · intro x hx
    have hx0 : x 0 = true := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases hxval : x 0
      · exact absurd hxval hx
      · rfl
    refine Finset.one_le_card.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [coeff, rhs, Fin.sum_univ_three, hx0]
  · refine ⟨![false, false, false], by simp [U], ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin 1 =>
        (∑ i : Fin 3, coeff j i * ((![false, false, false] : Fin 3 → Bool) i).toNat) = rhs j) =
        ∅ := by
      ext j; fin_cases j; simp [coeff, rhs, Fin.sum_univ_three]
    rw [hfilt]; decide

example :
    let coeff : Fin 6 → Fin 2 → ZMod 3 :=
      ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]]
    let rhs : Fin 6 → ZMod 3 := ![1, 2, 1, 2, 1, 2]
    (∀ j, rhs j ≠ 0) ∧
    (∀ x : Fin 2 → ZMod 3, x ≠ 0 →
      2 ≤ (Finset.univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card) ∧
    (2 + 2 - 1) * (Fintype.card (ZMod 3) - 1) ≤ 6 := by
  have hzero : ∀ j : Fin 6, (![1, 2, 1, 2, 1, 2] : Fin 6 → ZMod 3) j ≠ 0 := by decide
  have hcard : ∀ (a b : ZMod 3), (a, b) ≠ (0, 0) →
      2 ≤ (Finset.univ.filter fun j : Fin 6 =>
        (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] : Fin 6 → Fin 2 → ZMod 3) j 0 * a +
        (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] : Fin 6 → Fin 2 → ZMod 3) j 1 * b =
        (![1, 2, 1, 2, 1, 2] : Fin 6 → ZMod 3) j).card := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let coeff : Fin 6 → Fin 2 → ZMod 3 :=
    ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]]
  let rhs : Fin 6 → ZMod 3 := ![1, 2, 1, 2, 1, 2]
  have hcov : ∀ x : Fin 2 → ZMod 3, x ≠ 0 →
      2 ≤ (Finset.univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card := by
    intro x hx
    have h01 : (x 0, x 1) ≠ (0, 0) := by
      intro h; apply hx; ext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    simpa [coeff, rhs, Fin.sum_univ_two] using hcard (x 0) (x 1) h01
  exact ⟨hzero, hcov, bruen_punctured_hyperplane_cover (F := ZMod 3) (n := 2) (m := 6) (t := 2)
    (by decide) (by decide) coeff rhs hzero hcov⟩

example :
    (∃ (coeff : Fin 4 → Fin 2 → ZMod 3) (rhs : Fin 4 → ZMod 3),
      Function.Injective (fun j => {x : Fin 2 → ZMod 3 | (∑ i, coeff j i * x i) = rhs j}) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin 2 → ZMod 3, x ≠ 0 →
        1 ≤ (Finset.univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card) ∧
    (∃ (coeff : Fin 6 → Fin 2 → ZMod 3) (rhs : Fin 6 → ZMod 3),
      Function.Injective (fun j => {x : Fin 2 → ZMod 3 | (∑ i, coeff j i * x i) = rhs j}) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin 2 → ZMod 3, x ≠ 0 →
        2 ≤ (Finset.univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := exists_tight_punctured_hyperplane_cover_one_and_two (ZMod 3) (n := 2)
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  rw [hcard] at h
  obtain ⟨⟨c1, r1, hinj1, hz1, hcov1⟩, ⟨c2, r2, hinj2, hz2, hcov2⟩⟩ := h
  exact ⟨⟨c1, r1, hinj1, hz1, hcov1⟩, ⟨c2, r2, hinj2 (by decide), hz2, hcov2⟩⟩

/-- Concrete point-set Brouwer–Schrijver (`t = 1` in `AG(2, 3)`, tight `#B = 5`) and
Bruen (`t = 2` in `AG(2, 2)`, tight `#B = 4`) blocking-set witnesses. -/
example :
    (∃ B : Finset (Fin 2 → ZMod 3),
      B.card = 5 ∧
      (2 + 1 - 1) * (Fintype.card (ZMod 3) - 1) + 1 ≤ B.card ∧
      ∀ (a : Fin 2 → ZMod 3) (b : ZMod 3), a ≠ 0 →
        1 ≤ (B.filter fun x => (∑ i, a i * x i) = b).card) ∧
    ((2 + 2 - 1) * (Fintype.card (ZMod 2) - 1) + 1 ≤
      (Finset.univ : Finset (Fin 2 → ZMod 2)).card) := by
  have hdec : ∀ (a0 a1 b : ZMod 2), (a0, a1) ≠ (0, 0) →
      2 ≤ ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
        fun p => a0 * p.fst + a1 * p.snd = b).card := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨B, hBcard, hBblock⟩ := exists_tight_brouwerSchrijver_blocking_set (ZMod 3) 2
  have hB5 : B.card = 5 := by rw [hBcard, ZMod.card 3]
  have hB_lb := bruen_brouwerSchrijver_blocking_set (F := ZMod 3) (n := 2) (t := 1)
    (by decide) (by decide) B hBblock
  have h2_block : ∀ (a : Fin 2 → ZMod 2) (b : ZMod 2), a ≠ 0 →
      2 ≤ ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter fun x => (∑ i, a i * x i) = b).card := by
    intro a b ha
    have hne : (a 0, a 1) ≠ (0, 0) := by
      intro h; apply ha; ext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have hbij : ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
        fun p => a 0 * p.fst + a 1 * p.snd = b).card =
        ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter fun x => (∑ i, a i * x i) = b).card := by
      refine Finset.card_bij (fun p _ => ![p.fst, p.snd]) ?_ ?_ ?_
      · intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hp).right
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrFun heq 0) (congrFun heq 1)
      · intro x hx
        refine ⟨(x 0, x 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hx).right
        · ext i; fin_cases i <;> rfl
    rw [← hbij]
    exact hdec (a 0) (a 1) b hne
  have h2_lb := bruen_brouwerSchrijver_blocking_set (F := ZMod 2) (n := 2) (t := 2)
    (by decide) (by decide) Finset.univ h2_block
  exact ⟨⟨B, hB5, hB_lb, hBblock⟩, h2_lb⟩

end CslibFrontierTests.Foundations.Combinatorics.PuncturedGridAndBruenBlocking
