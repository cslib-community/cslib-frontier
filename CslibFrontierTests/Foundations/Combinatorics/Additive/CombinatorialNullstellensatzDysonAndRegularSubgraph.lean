/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Verification tests for `CombinatorialNullstellensatzDysonAndRegularSubgraph`

Ordinary-`import` client checks (`0 import all`, `0 native_decide`, `0 sorry`) exercising concrete
closed non-vacuous witnesses for all 17 public theorems of
`CombinatorialNullstellensatzDysonAndRegularSubgraph`, together with `assert_not_exists Real` and
`assert_not_exists Complex`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.CombinatorialNullstellensatz

open Cslib.Combinatorics.CombinatorialNullstellensatz

/-! ### 1. Alon's two-part Combinatorial Nullstellensatz & Schauz–Lasoń grid formula -/

/-- Concrete non-domain (`ZMod 4`) degree-bounded division via `mvPoly_grid_div_rem`. -/
example :
    let S : Fin 1 → Finset (ZMod 4) := fun _ => {0, 1}
    let f : MvPolynomial (Fin 1) (ZMod 4) :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 0
    ∃ (h : Fin 1 → MvPolynomial (Fin 1) (ZMod 4)) (rem : MvPolynomial (Fin 1) (ZMod 4)),
      f = (∑ i : Fin 1, h i * gridAxisPoly S i) + rem ∧
      (∀ i : Fin 1,
        (h i = 0 ∨ (h i).totalDegree + (S i).card ≤ f.totalDegree) ∧
        (h i * gridAxisPoly S i).totalDegree ≤ f.totalDegree) ∧
      rem.totalDegree ≤ f.totalDegree ∧
      ∀ i : Fin 1, rem.degreeOf i < (S i).card := by
  intro S f
  exact mvPoly_grid_div_rem f S (fun _ => ⟨0, by simp only [S, Finset.mem_insert,
    Finset.mem_singleton, true_or]⟩)

/-- Concrete `ZMod 5` grid vanishing ideal & bounded cofactor two-sided (`mp`/`mpr`) check via
`alon_nullstellensatz_ideal_iff`. -/
example :
    let S : Fin 2 → Finset (ZMod 5) := ![{1, 2}, {0, 3}]
    let f : MvPolynomial (Fin 2) (ZMod 5) :=
      (MvPolynomial.X 0 - MvPolynomial.C 1) * (MvPolynomial.X 0 - MvPolynomial.C 2) *
        MvPolynomial.X 1
    f ∈ gridVanishingIdeal S ∧
      (∃ h : Fin 2 → MvPolynomial (Fin 2) (ZMod 5),
        f = ∑ i : Fin 2, h i * gridAxisPoly S i ∧
        ∀ i : Fin 2,
          (h i = 0 ∨ (h i).totalDegree + (S i).card ≤ f.totalDegree) ∧
          (h i * gridAxisPoly S i).totalDegree ≤ f.totalDegree) ∧
      (∀ x : Fin 2 → ZMod 5, (∀ i : Fin 2, x i ∈ S i) →
        MvPolynomial.eval x (gridAxisPoly S 0) = 0) ∧
      MvPolynomial.eval ![2, 3] f = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro S f
  have hS : ∀ i : Fin 2, (S i).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨1, Finset.mem_insert_self 1 {2}⟩
    · exact ⟨0, Finset.mem_insert_self 0 {3}⟩
  have hvan : ∀ x : Fin 2 → ZMod 5, (∀ i : Fin 2, x i ∈ S i) → MvPolynomial.eval x f = 0 := by
    intro x hx
    have hx0 : x 0 ∈ ({1, 2} : Finset (ZMod 5)) := hx 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
    simp only [f, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rcases hx0 with h1 | h2
    · rw [h1, sub_self, zero_mul, zero_mul]
    · rw [h2, sub_self, mul_zero, zero_mul]
  have hiff := alon_nullstellensatz_ideal_iff f S hS
  have hexp := hiff.right.mp hvan
  have hiff0 := alon_nullstellensatz_ideal_iff (gridAxisPoly S 0) S hS
  have h23 : ∀ i : Fin 2, (![2, 3] : Fin 2 → ZMod 5) i ∈ S i := by
    intro i
    fin_cases i
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)
  exact ⟨hiff.left.mp hvan, hexp, hiff0.left.mpr (Ideal.subset_span ⟨0, rfl⟩),
    hiff.right.mpr hexp ![2, 3] h23⟩

/-- Concrete `ZMod 5` Schauz–Lasoń grid coefficient evaluation strictly beyond total degree
(`f = X_0 * X_1 + X_0 ^ 3` has `totalDegree = 3 > 2 = ∑ d_i`, yet `d = (1, 1)` is support-maximal)
via `schauz_lason_grid_coeff`. -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let S : Fin 2 → Finset (ZMod 5) := ![{0, 1}, {0, 2}]
    let f : MvPolynomial (Fin 2) (ZMod 5) :=
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    (∑ i : Fin 2, d i) < f.totalDegree ∧
    f.coeff d =
      ∑ x ∈ Fintype.piFinset S,
        MvPolynomial.eval x f / ∏ i : Fin 2, ∏ s ∈ (S i).erase (x i), (x i - s) := by
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h02 : (0 : ZMod 5) ≠ 2 := by decide
  intro _ S f d
  have hmon1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 5)) =
      MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hmon3 : (MvPolynomial.X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) (ZMod 5)) =
      MvPolynomial.monomial (Finsupp.single 0 3) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  have hne : Finsupp.single (0 : Fin 2) 3 ≠ d := by
    intro h
    have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
    simp only [d, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
    omega
  have hd_sum : ∑ i : Fin 2, d i = 2 := by
    rw [Fin.sum_univ_two]
    simp only [d, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  have hgt : (∑ i : Fin 2, d i) < f.totalDegree := by
    have hcoeff3 : f.coeff (Finsupp.single 0 3) = 1 := by
      simp only [f, hmon1, hmon3, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial, ↓reduceIte, ite_eq_right hne.symm, zero_add]
    have hmem3 : Finsupp.single (0 : Fin 2) 3 ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff3.symm ▸ one_ne_zero)
    have hle := MvPolynomial.le_totalDegree hmem3
    simp only [Finsupp.sum_single_index] at hle
    omega
  have hmax : ∀ m ∈ f.support, d ≤ m → m = d := by
    intro m hm hdm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm1 | hm3
    · rw [hmon1] at hm1
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm1)
    · rw [hmon3] at hm3
      have heq : m = Finsupp.single 0 3 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm3)
      have h1 : d 1 ≤ m 1 := hdm 1
      rw [heq] at h1
      simp only [d, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
      omega
  refine ⟨hgt, schauz_lason_grid_coeff f d S hmax ?_⟩
  intro i
  fin_cases i
  · change ({0, 1} : Finset (ZMod 5)).card = d 0 + 1
    have hd0 : d 0 = 1 := by
      simp only [d, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
    rw [hd0, Finset.card_pair h01]
  · change ({0, 2} : Finset (ZMod 5)).card = d 1 + 1
    have hd1 : d 1 = 1 := by
      simp only [d, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
    rw [hd1, Finset.card_pair h02]

/-! ### 2. Alon–Füredi punctured-grid covering (`iff`) & Permanent Lemma -/

/-- Concrete `3 × 2` punctured grid over `ZMod 3` cannot be covered by `2` hyperplanes via
`alon_furedi_punctured_grid_le`. -/
example :
    let S : Fin 2 → Finset (ZMod 3) := ![{0, 1, 2}, {0, 1}]
    ¬ ∃ (ℓ : Fin 2 → Fin 2 → ZMod 3) (c : Fin 2 → ZMod 3),
        IsPuncturedGridHyperplaneCover S ![0, 0] ℓ c := by
  intro S
  rintro ⟨ℓ, c, hcov⟩
  have hb : ∀ i : Fin 2, (![0, 0] : Fin 2 → ZMod 3) i ∈ S i := by
    intro i
    fin_cases i
    · change (0 : ZMod 3) ∈ ({0, 1, 2} : Finset (ZMod 3))
      decide
    · change (0 : ZMod 3) ∈ ({0, 1} : Finset (ZMod 3))
      decide
  have h3 : ∑ i : Fin 2, ((S i).card - 1) = 3 := by
    rw [Fin.sum_univ_two]
    change ({0, 1, 2} : Finset (ZMod 3)).card - 1 + (({0, 1} : Finset (ZMod 3)).card - 1) = 3
    decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle := alon_furedi_punctured_grid_le S hb hcov
  omega

/-- Concrete Boolean cube `{0, 1}^3` over `ZMod 2` plus `n = 0` boundary: exact `3`-hyperplane
pairwise-distinct coordinate cover exists, strict-excess `4`-hyperplane genuine cover exists
(`.left.mpr`), `2`-hyperplane cover fails, and at `n = 0` a `0`-cover exists while a `1`-cover
fails (`K ^ 0` admits no affine hyperplane) via `exists_puncturedGridHyperplaneCover_iff`. -/
example :
    let S : Fin 3 → Finset (ZMod 2) := fun _ => {0, 1}
    (∃ (ℓ : Fin 3 → Fin 3 → ZMod 2) (c : Fin 3 → ZMod 2),
      IsPuncturedGridHyperplaneCover S 0 ℓ c ∧
      Function.Injective (fun r : Fin 3 =>
        {x : Fin 3 → ZMod 2 | (∑ i : Fin 3, ℓ r i * x i) + c r = 0}) ∧
      ∀ r : Fin 3, ∃ (i : Fin 3) (s : ZMod 2),
        s ∈ S i ∧ s ≠ 0 ∧ ℓ r = (fun j => if j = i then 1 else 0) ∧ c r = -s) ∧
    (∃ (ℓ : Fin 4 → Fin 3 → ZMod 2) (c : Fin 4 → ZMod 2),
      IsPuncturedGridHyperplaneCover S 0 ℓ c) ∧
    (¬ ∃ (ℓ : Fin 2 → Fin 3 → ZMod 2) (c : Fin 2 → ZMod 2),
      IsPuncturedGridHyperplaneCover S 0 ℓ c) ∧
    (∃ (ℓ : Fin 0 → Fin 0 → ZMod 2) (c : Fin 0 → ZMod 2),
      IsPuncturedGridHyperplaneCover Fin.elim0 Fin.elim0 ℓ c) ∧
    ¬ ∃ (ℓ : Fin 1 → Fin 0 → ZMod 2) (c : Fin 1 → ZMod 2),
      IsPuncturedGridHyperplaneCover Fin.elim0 Fin.elim0 ℓ c := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro S
  have hb : ∀ i : Fin 3, (0 : Fin 3 → ZMod 2) i ∈ S i := fun _ => by
    simp only [S, Pi.zero_apply, Finset.mem_insert, true_or]
  have hb0 : ∀ i : Fin 0, (Fin.elim0 i : ZMod 2) ∈ (Fin.elim0 i : Finset (ZMod 2)) :=
    fun i => Fin.elim0 i
  refine ⟨(exists_puncturedGridHyperplaneCover_iff S hb).right (by decide),
    (exists_puncturedGridHyperplaneCover_iff S hb).left.mpr (by decide), ?_,
    (exists_puncturedGridHyperplaneCover_iff (K := ZMod 2) (n := 0) (m := 0)
      Fin.elim0 hb0).left.mpr (by decide), ?_⟩
  · rw [(exists_puncturedGridHyperplaneCover_iff S hb).left]
    decide
  · rw [(exists_puncturedGridHyperplaneCover_iff (K := ZMod 2) (n := 0) (m := 1)
      Fin.elim0 hb0).left]
    decide

/-- Concrete `Matrix.permanent` computation and `3 × 3` `ZMod 5` non-hitting vector via
`alon_permanent_lemma`. -/
example :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![0, 1, 1; 1, 0, 1; 1, 1, 0]
    let b : Fin 3 → ZMod 5 := ![1, 2, 3]
    let S : Fin 3 → Finset (ZMod 5) := ![{0, 1}, {1, 2}, {2, 3}]
    A.permanent = 2 ∧
      ∃ x : Fin 3 → ZMod 5, (∀ i : Fin 3, x i ∈ S i) ∧ ∀ j : Fin 3, A.mulVec x j ≠ b j := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro A b S
  refine ⟨by decide, alon_permanent_lemma (A := A) (by decide) b S ?_⟩
  intro i
  fin_cases i <;> decide

/-! ### 3. F. J. Dyson's constant-term theorem via Good's recurrence -/

/-- Concrete unequal-exponent (`a = ![2, 1, 1]`) Good recurrence via `good_dyson_recurrence`. -/
example :
    (dysonPoly ℤ ![2, 1, 1]).coeff (dysonTargetExp ![2, 1, 1]) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ (![2, 1, 1] : Fin 3 → ℕ) k),
        (dysonPoly ℤ (Function.update ![2, 1, 1] k ((![2, 1, 1] : Fin 3 → ℕ) k - 1))).coeff
          (dysonTargetExp (Function.update ![2, 1, 1] k ((![2, 1, 1] : Fin 3 → ℕ) k - 1))) :=
  good_dyson_recurrence ![2, 1, 1] (by decide)

/-- Concrete unequal-exponent Dyson constant terms (factorial divisibility, exact quotients
`![2, 1, 1] → 12`, `![2, 0, 2] → 6`, `![3, 2, 1] → 60`, and `Nat.multinomial`) via
`dyson_constant_term_int`. -/
example :
    (∏ i : Fin 3, ((![2, 1, 1] : Fin 3 → ℕ) i).factorial) ∣
      (∑ i : Fin 3, (![2, 1, 1] : Fin 3 → ℕ) i).factorial ∧
    (dysonPoly ℤ ![2, 1, 1]).coeff (dysonTargetExp ![2, 1, 1]) = 12 ∧
    (dysonPoly ℤ ![2, 1, 1]).coeff (dysonTargetExp ![2, 1, 1]) =
      (Nat.multinomial Finset.univ ![2, 1, 1] : ℤ) ∧
    (dysonPoly ℤ ![2, 0, 2]).coeff (dysonTargetExp ![2, 0, 2]) = 6 ∧
    (dysonPoly ℤ ![3, 2, 1]).coeff (dysonTargetExp ![3, 2, 1]) = 60 := by
  refine ⟨(dyson_constant_term_int ![2, 1, 1]).left, ?_,
    (dyson_constant_term_int ![2, 1, 1]).right.right, ?_, ?_⟩
  · rw [(dyson_constant_term_int ![2, 1, 1]).right.left]
    decide
  · rw [(dyson_constant_term_int ![2, 0, 2]).right.left]
    decide
  · rw [(dyson_constant_term_int ![3, 2, 1]).right.left]
    decide

/-- Concrete non-domain (`ZMod 4`) reindexed polynomial equality and coefficient plus odd-sign
(`![2, 1]` over `ℤ`) Dyson identities via `dyson_constant_term_commRing`. -/
example :
    dysonPoly (ZMod 4) ![2, 1, 1] =
      (∏ i : Fin 3, ∏ j ∈ Finset.univ.erase i,
        (MvPolynomial.X i - MvPolynomial.X j) ^ (![2, 1, 1] : Fin 3 → ℕ) j) ∧
    (dysonPoly (ZMod 4) ![2, 1, 1]).coeff (dysonTargetExp ![2, 1, 1]) = 0 ∧
    (∏ i : Fin 2, ∏ j ∈ Finset.univ.erase i,
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin 2) ℤ) ^
        (![2, 1] : Fin 2 → ℕ) i).coeff (dysonTargetExp ![2, 1]) = -3 := by
  refine ⟨(dyson_constant_term_commRing (ZMod 4) ![2, 1, 1]).left, ?_, ?_⟩
  · rw [(dyson_constant_term_commRing (ZMod 4) ![2, 1, 1]).right.left]
    decide
  · rw [(dyson_constant_term_commRing ℤ ![2, 1]).right.right]
    decide

/-- Concrete forbidden-difference avoidance strictly beating greedy (`a = ![2, 2, 2]`,
`B i j = {0, 1}`, `#(S j) = 5` over `ZMod 7`, where greedy prefix `(1, 4)` blocks all `5` elements
of `S 2`) and over the non-field integral domain `ℤ` with zero coordinate (`a0 = ![2, 0, 1]`) via
`dyson_grid_nonvanishing`. -/
example :
    let B : Fin 3 → Fin 3 → Finset (ZMod 7) := fun _ _ => {0, 1}
    let S : Fin 3 → Finset (ZMod 7) := fun _ => {0, 1, 2, 3, 4}
    let B0 : Fin 3 → Fin 3 → Finset ℤ := fun i _ =>
      if i = 0 then {0, 1} else if i = 1 then ∅ else {1}
    let S0 : Fin 3 → Finset ℤ := ![{0, 1}, {0, 1, 2, 3}, {0, 1, 2}]
    (∀ y ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 7)),
      y - 1 ∈ ({0, 1} : Finset (ZMod 7)) ∨ 1 - y ∈ ({0, 1} : Finset (ZMod 7)) ∨
      y - 4 ∈ ({0, 1} : Finset (ZMod 7)) ∨ 4 - y ∈ ({0, 1} : Finset (ZMod 7))) ∧
    (∃ x : Fin 3 → ZMod 7, (∀ j : Fin 3, x j ∈ S j) ∧
      ∀ i j : Fin 3, i ≠ j → ∀ c ∈ B i j, x j - x i ≠ c) ∧
    (∃ x : Fin 3 → ℤ, (∀ j : Fin 3, x j ∈ S0 j) ∧
      ∀ i j : Fin 3, i ≠ j → ∀ c ∈ B0 i j, x j - x i ≠ c) := by
  intro B S B0 S0
  let a : Fin 3 → ℕ := ![2, 2, 2]
  let a0 : Fin 3 → ℕ := ![2, 0, 1]
  refine ⟨by decide, ?_, ?_⟩
  · have hne : (((∑ i : Fin 3, a i).factorial / ∏ i : Fin 3, (a i).factorial : ℕ) : ZMod 7) ≠ 0 :=
      by decide
    have hB : ∀ i j : Fin 3, i ≠ j → (B i j).card = a i := by
      intro i j _
      fin_cases i <;> decide
    have hS : ∀ j : Fin 3, (∑ i : Fin 3, a i) - a j < (S j).card := by
      intro j
      fin_cases j <;> decide
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact dyson_grid_nonvanishing a hne B hB S hS
  · have hne :
        (((∑ i : Fin 3, a0 i).factorial / ∏ i : Fin 3, (a0 i).factorial : ℕ) : ℤ) ≠ 0 := by
      decide
    have hB0 : ∀ i j : Fin 3, i ≠ j → (B0 i j).card = a0 i := by
      intro i j _
      fin_cases i <;> decide
    have hS0 : ∀ j : Fin 3, (∑ i : Fin 3, a0 i) - a0 j < (S0 j).card := by
      intro j
      fin_cases j
      · change (∑ i : Fin 3, a0 i) - a0 0 < ({0, 1} : Finset ℤ).card
        decide
      · change (∑ i : Fin 3, a0 i) - a0 1 < ({0, 1, 2, 3} : Finset ℤ).card
        decide
      · change (∑ i : Fin 3, a0 i) - a0 2 < ({0, 1, 2} : Finset ℤ).card
        decide
    exact dyson_grid_nonvanishing a0 hne B0 hB0 S0 hS0

/-! ### 4. Chevalley–Warning sharpness & Alon–Friedland–Kalai regular subgraphs -/

/-- Concrete `ZMod 3` Chevalley–Warning lower bound (`3 ≤ card`) and nonzero solution via
`chevalley_exists_ne_common_zero`. -/
example :
    let f : Fin 1 → MvPolynomial (Fin 3) (ZMod 3) :=
      ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2]
    3 ≤ (Finset.univ.filter fun x : Fin 3 → ZMod 3 =>
          ∀ j : Fin 1, MvPolynomial.eval x (f j) = 0).card ∧
    ∃ x : Fin 3 → ZMod 3, x ≠ 0 ∧ ∀ j : Fin 1, MvPolynomial.eval x (f j) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro f
  have hdeg : ∑ j : Fin 1, (f j).totalDegree < 3 := by
    rw [Fin.sum_univ_one]
    have hX0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) (ZMod 3)).totalDegree ≤ 2 := by
      rw [MvPolynomial.totalDegree_X_pow]
    have hX1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) (ZMod 3)).totalDegree ≤ 2 := by
      rw [MvPolynomial.totalDegree_X_pow]
    have hle : (f 0).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le hX0 hX1)
    omega
  have h0 : ∀ j : Fin 1, MvPolynomial.eval (0 : Fin 3 → ZMod 3) (f j) = 0 := by
    intro j
    fin_cases j
    change MvPolynomial.eval (0 : Fin 3 → ZMod 3)
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = 0
    simp only [map_add, map_pow, MvPolynomial.eval_X, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hcw := chevalley_exists_ne_common_zero f hdeg 0 h0
  have hrc : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  rw [hrc] at hcw
  exact hcw

/-- Concrete homogeneous norm-form sharpness over `ZMod 2` (`n = 3`) and `ZMod 3` (`n = 2`) via
`chevalley_norm_form_sharp`. -/
example :
    (∃ f : MvPolynomial (Fin 3) (ZMod 2),
      f.IsHomogeneous 3 ∧ f.totalDegree = 3 ∧
      ∀ x : Fin 3 → ZMod 2, MvPolynomial.eval x f = 0 ↔ x = 0) ∧
    (∃ f : MvPolynomial (Fin 2) (ZMod 3),
      f.IsHomogeneous 2 ∧ f.totalDegree = 2 ∧
      ∀ x : Fin 2 → ZMod 3, MvPolynomial.eval x f = 0 ↔ x = 0) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨chevalley_norm_form_sharp (ZMod 2) (by decide),
    chevalley_norm_form_sharp (ZMod 3) (by decide)⟩

/-- Concrete `K_6` `3`-regular spanning subgraph (`.mp`) and `K_4` converse (`.mpr`) via
`afk_primePow_regular_subgraph` and `hasRegularSubgraph_iff_subgraph`. -/
example :
    (∃ (H : SimpleGraph (Fin 6)) (_ : DecidableRel H.Adj),
      H ≤ (⊤ : SimpleGraph (Fin 6)) ∧ H.edgeFinset.Nonempty ∧
      ∀ v : Fin 6, H.degree v = 0 ∨ H.degree v = 3) ∧
    HasRegularSubgraph (⊤ : SimpleGraph (Fin 4)) 3 := by
  have hreg : HasRegularSubgraph (⊤ : SimpleGraph (Fin 6)) 3 :=
    afk_primePow_regular_subgraph (p := 3) (k := 1) (⊤ : SimpleGraph (Fin 6)) (by decide)
      (by decide)
      (by
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        decide)
  refine ⟨(hasRegularSubgraph_iff_subgraph (⊤ : SimpleGraph (Fin 6)) 3).mp hreg, ?_⟩
  exact (hasRegularSubgraph_iff_subgraph (⊤ : SimpleGraph (Fin 4)) 3).mpr
    ⟨⊤, inferInstance, le_rfl, ⟨s(0, 1), by decide⟩, by decide⟩

/-- Concrete `K_8` prime-power `4`-regular subgraph via `afk_primePow_regular_subgraph`. -/
example : HasRegularSubgraph (⊤ : SimpleGraph (Fin 8)) 4 :=
  afk_primePow_regular_subgraph (p := 2) (k := 2) (⊤ : SimpleGraph (Fin 8)) (by decide)
    (by decide)
    (by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide)

/-- Concrete `5`-regular `K_6`, `4`-regular-plus-edge (`Fin 6`, `13` edges; Berge–Sauer companion
corollary), and almost-regular `maxDeg ≤ 7` with a degree-`5` vertex (`Fin 8`, `25` edges, degree
sequence `(5, 6, 6, 6, 6, 7, 7, 7)` — no spanning `6`-regular subgraph) via
`afk_odd_regular_and_plus_edge`. -/
example :
    HasRegularSubgraph (⊤ : SimpleGraph (Fin 6)) 3 ∧
    (∃ (G4 : SimpleGraph (Fin 6)) (_ : DecidableRel G4.Adj),
      (∀ v : Fin 6, G4.degree v ≤ 5) ∧ G4.edgeFinset.card = 13 ∧ HasRegularSubgraph G4 3) ∧
    (∃ (G7 : SimpleGraph (Fin 8)) (_ : DecidableRel G7.Adj),
      (∀ v : Fin 8, G7.degree v ≤ 7) ∧ (∃ v : Fin 8, G7.degree v = 5) ∧
      G7.edgeFinset.card = 25 ∧ HasRegularSubgraph G7 4) := by
  let adj4 : Fin 6 → Fin 6 → Bool := fun u v =>
    u != v && !((u == 0 && v == 1) || (u == 1 && v == 0) ||
      (u == 2 && v == 3) || (u == 3 && v == 2))
  let G4 : SimpleGraph (Fin 6) :=
    { Adj := fun u v => adj4 u v = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let _ : DecidableRel G4.Adj := fun u v => inferInstanceAs (Decidable (adj4 u v = true))
  let adj7 : Fin 8 → Fin 8 → Bool := fun u v =>
    u != v && !((u == 0 && v == 1) || (u == 1 && v == 0) ||
      (u == 0 && v == 2) || (u == 2 && v == 0) ||
      (u == 3 && v == 4) || (u == 4 && v == 3))
  let G7 : SimpleGraph (Fin 8) :=
    { Adj := fun u v => adj7 u v = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let _ : DecidableRel G7.Adj := fun u v => inferInstanceAs (Decidable (adj7 u v = true))
  refine ⟨?_, ?_, ?_⟩
  · exact (afk_odd_regular_and_plus_edge (⊤ : SimpleGraph (Fin 6))).left
      (p := 3) (k := 1) (by decide) (by decide) (by decide)
  · refine ⟨G4, inferInstance, by decide, by decide, ?_⟩
    exact (afk_odd_regular_and_plus_edge G4).right.left (by decide) (by decide)
  · refine ⟨G7, inferInstance, by decide, ⟨0, by decide⟩, by decide, ?_⟩
    exact (afk_odd_regular_and_plus_edge G7).right.right (by decide) (by decide)

/-- Concrete high-degree `K_8` (`maxDeg = 7 > 5`, `28 > 16 = 2 * 8`) `3`-divisible subgraph and
`K_9` (`maxDeg = 8 > 7`, `36 > 27 = 3 * 9`) `4`-divisible subgraph via sharp
`afk_divisible_subgraph_of_edges`. -/
example :
    HasDivisibleSubgraph (⊤ : SimpleGraph (Fin 8)) 3 ∧
    HasDivisibleSubgraph (⊤ : SimpleGraph (Fin 9)) 4 :=
  ⟨afk_divisible_subgraph_of_edges (p := 3) (k := 1) (⊤ : SimpleGraph (Fin 8)) (by decide) (by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide),
    afk_divisible_subgraph_of_edges (p := 2) (k := 2) (⊤ : SimpleGraph (Fin 9)) (by decide) (by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide)⟩

/-- Concrete `22`-vertex (`q = 3`) and wheel `W_6` sharpness witnesses via
`afk_sharpness_witnesses`. -/
example :
    (∃ (G : SimpleGraph (Fin 22)) (_ : DecidableRel G.Adj),
      44 < G.edgeFinset.card ∧ ¬ HasRegularSubgraph G 3) ∧
    (∃ (W : SimpleGraph (Fin 6)) (_ : DecidableRel W.Adj),
      (∀ v : Fin 6, W.degree v ≤ 5) ∧ (∃ v : Fin 6, W.degree v = 5) ∧
      W.edgeFinset.card = 10 ∧ ¬ HasRegularSubgraph W 3) :=
  ⟨afk_sharpness_witnesses.left (q := 3) (by decide), afk_sharpness_witnesses.right⟩

end CslibFrontierTests.Foundations.Combinatorics.Additive.CombinatorialNullstellensatz
