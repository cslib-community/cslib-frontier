/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Design.BruckRyserChowlaAndDeBruijnErdos
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `BruckRyserChowlaAndDeBruijnErdos`

Client-side `@[expose]` transparency checks, zero-`Real` verification (`assert_not_exists Real`),
and concrete non-vacuous instantiations across `PG(2, ZMod 2)` (Fano plane), Paley `p = 3` and
`p = 7` Hadamard designs, Schützenberger and Bruck–Ryser–Chowla exclusions, Davenport–Cassels
descent, Majumdar nonuniform Fisher, Fisher BIBD, and de Bruijn–Erdős near-pencil / projective
plane equality.
-/

assert_not_exists Real

namespace CslibFrontierTests.BruckRyserChowlaAndDeBruijnErdos

open Cslib.Combinatorics.Design

/-! ### 1. `@[expose]` Definitional Transparency Checks -/

/-- Definitional `@[expose]` check for `designIncMatrix`. -/
example {P B : Type} (inc : P → B → Bool) (p : P) (b : B) :
    designIncMatrix ℤ inc p b = if inc p b = true then 1 else 0 :=
  rfl

/-- Definitional `@[expose]` check for `pg2Vec` and `pg2Inc`. -/
example : pg2Vec (Sum.inr (Sum.inr ()) : PG2Coord (ZMod 2)) 2 = 1 :=
  rfl

/-! ### 2. Concrete Non-Vacuous Instantiations -/

/-- Concrete Fano plane `PG(2, ZMod 2)`: `(7, 3, 1)` projective plane achieving Reiman equality
`21² = 7 * (7 * 6 + 21)` and satisfying Ryser duality + exact Gram determinant `3² * 2⁶ = 576`. -/
example :
    IsProjectivePlaneDesign (pg2Inc (ZMod 2)) 2 ∧
      (designIncMatrix ℤ (pg2Inc (ZMod 2))).det ^ 2 = 576 := by
  have hpg := isProjectivePlaneDesign_pg2Inc (ZMod 2)
  have hD : IsProjectivePlaneDesign (pg2Inc (ZMod 2)) 2 := by
    simpa [ZMod.card] using hpg.left
  refine ⟨hD, ?_⟩
  have hdet := hD.det_designIncMatrix_sq (by decide) (by decide)
  simpa using hdet

/-- Concrete Paley `(3, 1, 0)` and `(7, 3, 1)` Hadamard designs and `4 × 4` / `8 × 8` Type-I
Hadamard matrix orthogonality. -/
example :
    IsSymmetricDesign (paleyDesignInc 3) 3 1 0 ∧
      paleyHadamardMatrix 3 * (paleyHadamardMatrix 3).transpose = (4 : ℤ) • 1 ∧
      IsSymmetricDesign (paleyDesignInc 7) 7 3 1 ∧
      paleyHadamardMatrix 7 * (paleyHadamardMatrix 7).transpose = (8 : ℤ) • 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3 := isSymmetricDesign_paleyDesignInc (p := 3) rfl
  have h7 := isSymmetricDesign_paleyDesignInc (p := 7) rfl
  exact ⟨h3.left, by simpa using h3.right, h7.left, by simpa using h7.right⟩

/-- Concrete Schützenberger `(22, 7, 2)` and BRC `(29, 8, 2)` + projective-plane `n = 6` exclusions.
-/
example :
    (∀ inc : Fin 22 → Fin 22 → Bool, ¬ IsSymmetricDesign inc 22 7 2) ∧
    (∀ inc : Fin 29 → Fin 29 → Bool, ¬ IsSymmetricDesign inc 29 8 2) ∧
    (∀ inc : Fin 43 → Fin 43 → Bool, ¬ IsProjectivePlaneDesign inc 6) := by
  refine ⟨fun inc => not_exists_isSymmetricDesign_schutzenberger_triples.left _ _ inc,
    fun inc => not_exists_isSymmetricDesign_29_8_2_and_43_15_5.left _ _ inc,
    fun inc => not_isProjectivePlaneDesign_small_orders inc (Or.inl rfl)⟩

/-- Concrete Davenport–Cassels descent on `1² + 7² = 5² * 2`. -/
example : ∃ u v : ℕ, 2 = u ^ 2 + v ^ 2 :=
  exists_nat_sq_add_sq_of_int_sq_eq (a := 1) (b := 7) (c := 5) (by decide) (by decide)

/-- Concrete de Bruijn–Erdős equality on the `3`-point triangle near-pencil `Fin 3`. -/
example :
    let L : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
    Fintype.card (Fin 3) ≤ L.card ∧ (IsNearPencil L ∨ IsProjectivePlaneSpace L) := by
  intro L
  have hL : IsFiniteLinearSpace L := by
    refine ⟨?_, ?_, ?_⟩
    · intro ℓ hℓ; fin_cases hℓ <;> decide
    · intro ℓ hℓ; fin_cases hℓ <;> decide
    · intro p q hpq
      fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
      all_goals first
        | exact ⟨{0, 1}, by decide, fun ℓ ⟨h1, h2, h3⟩ => by
            simp only [L, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl | rfl <;> simp_all⟩
        | exact ⟨{0, 2}, by decide, fun ℓ ⟨h1, h2, h3⟩ => by
            simp only [L, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl | rfl <;> simp_all⟩
        | exact ⟨{1, 2}, by decide, fun ℓ ⟨h1, h2, h3⟩ => by
            simp only [L, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl | rfl <;> simp_all⟩
  have hdbe := de_bruijn_erdos_le_and_eq_iff (by decide) hL
  exact ⟨hdbe.left, hdbe.right.right.mp (by decide)⟩

/-- Concrete Reiman equality, odd-`v` BRC conic witness, and projective-plane BRC sum-of-two-squares
witness on the Fano plane `PG(2, ZMod 2)` (`v = 7, k = 3, λ = 1, n = 2`). -/
example :
    (let E := (Finset.univ.filter fun pb : PG2Coord (ZMod 2) × PG2Coord (ZMod 2) =>
        pg2Inc (ZMod 2) pb.fst pb.snd = true).card;
      E ^ 2 ≤ 7 * (7 * 6 + E) ∧ E ^ 2 = 7 * (7 * 6 + E)) ∧
    (∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ Int.gcd x (Int.gcd y z : ℤ) = 1 ∧
      x ^ 2 = (2 : ℤ) * y ^ 2 + (-1 : ℤ) ^ 3 * (1 : ℤ) * z ^ 2) ∧
    (∃ a b : ℕ, 2 = a ^ 2 + b ^ 2) := by
  have hpg := isProjectivePlaneDesign_pg2Inc (ZMod 2)
  have hD : IsProjectivePlaneDesign (pg2Inc (ZMod 2)) 2 := by
    simpa [ZMod.card] using hpg.left
  have hreim := reiman_sq_card_inc_le_and_eq_iff (pg2Inc (ZMod 2)) hD.card_points hD.card_blocks
    fun b₁ b₂ hne => (hD.card_inter b₁ b₂ hne).le
  have hEpos : 1 ≤ (Finset.univ.filter fun pb : PG2Coord (ZMod 2) × PG2Coord (ZMod 2) =>
      pg2Inc (ZMod 2) pb.fst pb.snd = true).card := by decide
  refine ⟨⟨hreim.left, (hreim.right ⟨by decide, hEpos⟩).mpr ⟨2, le_rfl, rfl, hD⟩⟩, ?_, ?_⟩
  · simpa using bruck_ryser_chowla_odd hD (by decide) ⟨3, rfl⟩
  · exact bruck_ryser_projective_plane hD (Or.inr rfl)

/-- Concrete Majumdar nonuniform Fisher witness on `3` pairwise `1`-intersecting subsets of `Fin 3`,
and non-symmetric `(4, 6, 3, 2, 1)` `K₄` BIBD witness for Fisher's inequality `4 ≤ 6`. -/
example :
    Fintype.card (Fin 3) ≤ Fintype.card (Fin 3) ∧
    (4 * 3 = 6 * 2 ∧ 3 * (2 - 1) = 1 * (4 - 1) ∧ 4 ≤ 6) := by
  let A : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]
  have hmaj : Fintype.card (Fin 3) ≤ Fintype.card (Fin 3) :=
    majumdar_card_le_of_card_inter_eq A (lam := 1)
      (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
      (by intro i; fin_cases i <;> decide)
      (by intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
  let incK4 : Fin 4 → Fin 6 → Bool := fun p b =>
    match b.val with
    | 0 => p == 0 || p == 1
    | 1 => p == 0 || p == 2
    | 2 => p == 0 || p == 3
    | 3 => p == 1 || p == 2
    | 4 => p == 1 || p == 3
    | _ => p == 2 || p == 3
  have hbibd : IsBIBD incK4 4 6 3 2 1 :=
    ⟨by decide, by decide, by intro bl; fin_cases bl <;> decide,
     by intro p; fin_cases p <;> decide,
     by intro p₁ p₂ h; fin_cases p₁ <;> fin_cases p₂ <;> first | exact absurd rfl h | decide⟩
  exact ⟨hmaj, hbibd.params_and_fisher_le (by decide) le_rfl (by decide)⟩

end CslibFrontierTests.BruckRyserChowlaAndDeBruijnErdos
