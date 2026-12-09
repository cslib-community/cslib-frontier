/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct
import Mathlib.GroupTheory.Perm.Fin

assert_not_exists Real

set_option linter.privateModule false

/-!
# Downstream tests for `FiniteFieldSumProduct`

Strictly zero-`Real` (`assert_not_exists Real`) concrete non-vacuity witnesses and
`#guard_msgs (whitespace := lax) in #print axioms` audits covering all `30` public theorems
(`23` declarations plus `7` `@[to_additive]` companions) in
`CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct`:

* Non-abelian `Equiv.Perm (Fin 3)` witnesses for `ruzsa_triangle_div` and `ruzsa_covering_div`,
  plus commutative/additive witnesses on `(ZMod 7)ˣ` and `ZMod 7` for `ruzsa_triangle_mul`,
  `petridis_mul`, `plunnecke_ruzsa_mul`, `card_mul_self_le_sq_card_div`,
  `petridis_katz_shen_subset_mul`, and all `7` `@[to_additive]` companions;
* Concrete finite-field witnesses on `ZMod 5`, `ZMod 7`, and `ZMod 11` for
  `sarkozy_card_add_eq_mul_sq_le`, `sarkozy_exists_add_eq_mul`, `sarkozy_exists_no_add_eq_mul`,
  `card_add_mul_gt_half_and_two_eq_univ`, `exists_card_eq_half_not_zero_mem_add_mul`,
  `garaev_sum_product_exact`, `garaev_sum_product_all`, and `garaev_exists_extremal_sum_product`;
* Concrete witnesses on `ZMod 7` and `ZMod 11` for `katz_shen_sum_product_ne_zero`,
  `katz_shen_sum_product`, `katz_shen_diff_product`, `katz_shen_pow_fourteen_le`,
  `sum_product_pow_fifteen_le`, `max_card_add_card_mul_eq_iff`,
  `max_card_add_card_mul_eq_iff_zmod`, and `bourgain_katz_tao_finiteField_sum_product`;
* Standard-axiom `#guard_msgs` checks on all `30 / 30` public theorems.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.FiniteFieldSumProduct

open Cslib.Combinatorics.Additive Finset
open scoped BigOperators Pointwise

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Part A witnesses (non-abelian `S₃` and abelian `(ZMod 7)ˣ` / `ZMod 7`) -/

private def s3Pair : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 1 2}

example :
    #s3Pair * #(s3Pair / s3Pair) ≤ #(s3Pair / s3Pair) * #(s3Pair / s3Pair) :=
  ruzsa_triangle_div s3Pair s3Pair s3Pair

example :
    ∃ Y : Finset (Equiv.Perm (Fin 3)), Y ⊆ s3Pair ∧ (s3Pair.Nonempty → Y.Nonempty) ∧
      s3Pair ⊆ Y * (s3Pair / s3Pair) ∧ #Y * #s3Pair ≤ #(s3Pair * s3Pair) :=
  ruzsa_covering_div s3Pair s3Pair ⟨Equiv.swap 0 1, by simp [s3Pair]⟩

private def z7Sub : Finset (ZMod 7) := {1, 2, 4}
private def z7UnitsSub : Finset (ZMod 7)ˣ := {1, Units.mk0 (2 : ZMod 7) (by decide)}

example : #z7Sub * #(z7Sub - z7Sub) ≤ #(z7Sub - z7Sub) * #(z7Sub - z7Sub) :=
  ruzsa_triangle_sub z7Sub z7Sub z7Sub

example : #z7UnitsSub * #(z7UnitsSub * z7UnitsSub) ≤
    #(z7UnitsSub * z7UnitsSub) * #(z7UnitsSub / z7UnitsSub) :=
  ruzsa_triangle_mul z7UnitsSub z7UnitsSub z7UnitsSub

example : #z7Sub * #(z7Sub + z7Sub) ≤ #(z7Sub + z7Sub) * #(z7Sub - z7Sub) :=
  ruzsa_triangle_add z7Sub z7Sub z7Sub

example :
    ∃ Y : Finset (ZMod 7), Y ⊆ z7Sub ∧ (z7Sub.Nonempty → Y.Nonempty) ∧
      z7Sub ⊆ Y + (z7Sub - z7Sub) ∧ #Y * #z7Sub ≤ #(z7Sub + z7Sub) :=
  ruzsa_covering_sub z7Sub z7Sub ⟨1, by simp [z7Sub]⟩

example :
    ∃ X : Finset (ZMod 7)ˣ, X ⊆ z7UnitsSub ∧ X.Nonempty ∧
      #(X * z7UnitsSub) * #z7UnitsSub ≤ #(z7UnitsSub * z7UnitsSub) * #X ∧
      (∀ C : Finset (ZMod 7)ˣ, #(X * z7UnitsSub * C) * #X ≤ #(X * z7UnitsSub) * #(X * C)) ∧
      (∀ h : ℕ, #(X * z7UnitsSub ^ h) * #z7UnitsSub ^ h ≤ #(z7UnitsSub * z7UnitsSub) ^ h * #X) :=
  petridis_mul ⟨1, by simp [z7UnitsSub]⟩ z7UnitsSub

example :
    ∃ X : Finset (ZMod 7), X ⊆ z7Sub ∧ X.Nonempty ∧
      #(X + z7Sub) * #z7Sub ≤ #(z7Sub + z7Sub) * #X ∧
      (∀ C : Finset (ZMod 7), #(X + z7Sub + C) * #X ≤ #(X + z7Sub) * #(X + C)) ∧
      (∀ h : ℕ, #(X + h • z7Sub) * #z7Sub ^ h ≤ #(z7Sub + z7Sub) ^ h * #X) :=
  petridis_add ⟨1, by simp [z7Sub]⟩ z7Sub

example :
    #(z7UnitsSub ^ 2 / z7UnitsSub ^ 1) * #z7UnitsSub ^ 3 ≤
      #(z7UnitsSub * z7UnitsSub) ^ 3 * #z7UnitsSub ∧
      (1 ≤ 2 + 1 → #(z7UnitsSub ^ 2 / z7UnitsSub ^ 1) * #z7UnitsSub ^ 2 ≤
        #(z7UnitsSub * z7UnitsSub) ^ 3) :=
  plunnecke_ruzsa_mul ⟨1, by simp [z7UnitsSub]⟩ z7UnitsSub 2 1

example :
    #(2 • z7Sub - 1 • z7Sub) * #z7Sub ^ 3 ≤ #(z7Sub + z7Sub) ^ 3 * #z7Sub ∧
      (1 ≤ 2 + 1 → #(2 • z7Sub - 1 • z7Sub) * #z7Sub ^ 2 ≤ #(z7Sub + z7Sub) ^ 3) :=
  plunnecke_ruzsa_add ⟨1, by simp [z7Sub]⟩ z7Sub 2 1

example : #z7UnitsSub * #(z7UnitsSub * z7UnitsSub) ≤ #(z7UnitsSub / z7UnitsSub) ^ 2 :=
  card_mul_self_le_sq_card_div z7UnitsSub

example : #z7Sub * #(z7Sub + z7Sub) ≤ #(z7Sub - z7Sub) ^ 2 :=
  card_add_self_le_sq_card_sub z7Sub

example :
    ∃ X' : Finset (ZMod 7)ˣ, X' ⊆ z7UnitsSub ∧ (2 - 1) * #z7UnitsSub ≤ 2 * #X' ∧
      1 * #z7UnitsSub * #(X' * z7UnitsSub * z7UnitsSub) ≤
        2 * #(z7UnitsSub * z7UnitsSub) * #(z7UnitsSub * z7UnitsSub) :=
  petridis_katz_shen_subset_mul z7UnitsSub z7UnitsSub z7UnitsSub (r := 1) (s := 2)

example :
    ∃ X' : Finset (ZMod 7), X' ⊆ z7Sub ∧ (2 - 1) * #z7Sub ≤ 2 * #X' ∧
      1 * #z7Sub * #(X' + z7Sub + z7Sub) ≤ 2 * #(z7Sub + z7Sub) * #(z7Sub + z7Sub) :=
  petridis_katz_shen_subset_add z7Sub z7Sub z7Sub (r := 1) (s := 2)

/-! ### Part B witnesses (Sárközy discrepancy, solvability, QR barrier, Garaev pincer) -/

example :
    let u : ZMod 7 → ℤ := fun x => if x ∈ z7Sub then 4 else -3
    ∑ c ∈ (univ : Finset (ZMod 7)).erase 0, ∑ x : ZMod 7, (∑ d ∈ z7Sub, u (x - c * d)) ^ 2 =
      (#z7Sub : ℤ) * ((Fintype.card (ZMod 7) - #z7Sub : ℕ) : ℤ) * ∑ y : ZMod 7, u y ^ 2 :=
  sum_erase_zero_sq_sum_sub_mul_eq (ZMod 7) z7Sub (fun x => if x ∈ z7Sub then 4 else -3) (by decide)

example :
    (((Fintype.card (ZMod 7) *
        ∑ ab ∈ z7Sub ×ˢ z7Sub, #{cd ∈ z7Sub ×ˢ z7Sub | ab.fst + ab.snd = cd.fst * cd.snd} : ℕ) :
          ℤ) -
      (#z7Sub * #z7Sub * #z7Sub * #z7Sub : ℤ)) ^ 2 ≤
      ((#z7Sub * (Fintype.card (ZMod 7) - #z7Sub) * #z7Sub * (Fintype.card (ZMod 7) - #z7Sub) *
        #z7Sub * #z7Sub * (Fintype.card (ZMod 7) - #z7Sub) : ℕ) : ℤ) :=
  sarkozy_card_add_eq_mul_sq_le (ZMod 7) z7Sub z7Sub z7Sub z7Sub (by decide)

example :
    ∃ a ∈ ({0, 1, 2, 3} : Finset (ZMod 5)), ∃ b ∈ ({0, 1, 2, 3} : Finset (ZMod 5)),
      ∃ c ∈ ({0, 1, 2, 3} : Finset (ZMod 5)), ∃ d ∈ ({0, 1, 2, 3} : Finset (ZMod 5)),
        a + b = c * d := by
  refine sarkozy_exists_add_eq_mul (ZMod 5) ?_
  rw [ZMod.card]
  decide

example :
    ∃ A B C D : Finset (ZMod 7),
      8 * (#A * #B * #C * #D) = (7 - 1) ^ 2 * (7 + 1) ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d := by
  have hchar : ringChar (ZMod 7) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  simpa [ZMod.card] using sarkozy_exists_no_add_eq_mul (ZMod 7) hchar

example :
    5 < 2 * #(({0, 1, 2} : Finset (ZMod 5)) + ({0, 1, 2} : Finset (ZMod 5)) *
        ({0, 1, 2} : Finset (ZMod 5))) ∧
      (({0, 1, 2} : Finset (ZMod 5)) + ({0, 1, 2} : Finset (ZMod 5)) *
        ({0, 1, 2} : Finset (ZMod 5))) +
        (({0, 1, 2} : Finset (ZMod 5)) + ({0, 1, 2} : Finset (ZMod 5)) *
        ({0, 1, 2} : Finset (ZMod 5))) = univ ∧
      (({0, 1, 2} : Finset (ZMod 5)) + ({0, 1, 2} : Finset (ZMod 5)) *
        ({0, 1, 2} : Finset (ZMod 5))) -
        (({0, 1, 2} : Finset (ZMod 5)) + ({0, 1, 2} : Finset (ZMod 5)) *
        ({0, 1, 2} : Finset (ZMod 5))) = univ := by
  have hcard : Fintype.card (ZMod 5) ^ 2 <
      #({0, 1, 2} : Finset (ZMod 5)) * #({0, 1, 2} : Finset (ZMod 5)) *
        #({0, 1, 2} : Finset (ZMod 5)) := by
    rw [ZMod.card]; decide
  simpa [ZMod.card] using card_add_mul_gt_half_and_two_eq_univ (ZMod 5) hcard

example :
    ∃ H : Finset (ZMod 7), 2 * #H = 6 ∧ (0 : ZMod 7) ∉ H + H * H := by
  have hmod : Fintype.card (ZMod 7) % 4 = 3 := by rw [ZMod.card]
  simpa [ZMod.card] using exists_card_eq_half_not_zero_mem_add_mul (ZMod 7) hmod

example :
    #({1, 2} : Finset (ZMod 11)) ^ 2 *
        (11 * #({1, 2} : Finset (ZMod 11)) -
          #(({1, 2} : Finset (ZMod 11)) + {1, 2}) * #(({1, 2} : Finset (ZMod 11)) * {1, 2})) ^ 2 ≤
      (11 - #({1, 2} : Finset (ZMod 11))) * #(({1, 2} : Finset (ZMod 11)) + {1, 2}) *
        (11 - #(({1, 2} : Finset (ZMod 11)) + {1, 2})) *
        #(({1, 2} : Finset (ZMod 11)) * {1, 2}) *
        (11 - #(({1, 2} : Finset (ZMod 11)) * {1, 2})) := by
  have hlt : #(({1, 2} : Finset (ZMod 11)) + {1, 2}) * #(({1, 2} : Finset (ZMod 11)) * {1, 2}) <
      Fintype.card (ZMod 11) * #({1, 2} : Finset (ZMod 11)) := by
    rw [ZMod.card]; decide
  simpa [ZMod.card] using garaev_sum_product_exact (ZMod 11) {1, 2} (by decide) hlt

example :
    7 * #z7Sub ≤ 3 * #(z7Sub + z7Sub) * #(z7Sub * z7Sub) ∨
      #z7Sub ^ 4 ≤ 9 * 7 * #(z7Sub + z7Sub) * #(z7Sub * z7Sub) := by
  simpa [ZMod.card] using garaev_sum_product_all (ZMod 7) z7Sub

example :
    ∃ A : Finset (ZMod 11), #A = 5 ∧ (5 < 11 → (0 : ZMod 11) ∉ A) ∧
      max (#(A + A)) (#(A * A)) ^ 2 < 4 * 11 * 5 :=
  garaev_exists_extremal_sum_product (p := 11) (N := 5) (by decide) (by decide)

/-! ### Part C witnesses (Katz–Shen `ZMod p`, subfield rigidity, Bourgain–Katz–Tao `25 / 24`) -/

example :
    #z7Sub ^ 14 ≤ 3456000 * max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) ^ 13 ∨
      7 * #z7Sub ^ 11 ≤ 864000 * max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) ^ 12 :=
  katz_shen_sum_product_ne_zero z7Sub (by decide)

example :
    (#z7Sub ^ 14 ≤ 6000000 * max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) ^ 13 ∨
      7 * #z7Sub ^ 11 ≤ 1500000 * max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) ^ 12) ∧
      min (#z7Sub ^ 14) (7 * #z7Sub ^ 12) ≤
        6000000 * max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) ^ 13 :=
  katz_shen_sum_product z7Sub

example :
    min (#z7Sub ^ 14) (7 * #z7Sub ^ 12) ≤
      6000000 * max (#(z7Sub - z7Sub)) (#(z7Sub * z7Sub)) ^ 13 :=
  katz_shen_diff_product z7Sub

example :
    #({1, 2} : Finset (ZMod 11)) ^ 14 ≤
      6000000 *
        max (#(({1, 2} : Finset (ZMod 11)) + {1, 2})) (#(({1, 2} : Finset (ZMod 11)) * {1, 2})) ^
          13 :=
  katz_shen_pow_fourteen_le ({1, 2} : Finset (ZMod 11)) (Or.inl (by decide))

example :
    #({0, 1, 2, 3} : Finset (ZMod 11)) ^ 14 ≤
      6000000 *
        max (#(({0, 1, 2, 3} : Finset (ZMod 11)) + {0, 1, 2, 3}))
          (#(({0, 1, 2, 3} : Finset (ZMod 11)) * {0, 1, 2, 3})) ^ 13 :=
  katz_shen_pow_fourteen_le ({0, 1, 2, 3} : Finset (ZMod 11)) (Or.inr ⟨by decide, by decide⟩)

example :
    #z7Sub ^ 15 ≤ 17000000 * max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) ^ 14 :=
  sum_product_pow_fifteen_le z7Sub (by decide)

example :
    max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) = #z7Sub ↔
      #z7Sub ≤ 1 ∨
        ∃ (K : Subfield (ZMod 7)) (u : ZMod 7),
          u ≠ 0 ∧ ∀ x : ZMod 7, x ∈ z7Sub ↔ ∃ y : ZMod 7, y ∈ K ∧ u * y = x :=
  max_card_add_card_mul_eq_iff (ZMod 7) z7Sub

example : max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub)) ≠ #z7Sub := by
  rw [ne_eq, max_card_add_card_mul_eq_iff_zmod]
  decide

example :
    let M := max (#(z7Sub + z7Sub)) (#(z7Sub * z7Sub))
    #z7Sub ^ 25 ≤ 3000000000 * M ^ 24 ∨
      ∃ (K : Subfield (ZMod 7)) (B : Finset (ZMod 7)) (u v : ZMod 7),
        (K : Set (ZMod 7)).Finite ∧
        u ≠ 0 ∧ B ⊆ z7Sub ∧ (∀ x ∈ B, ∃ y : ZMod 7, y ∈ K ∧ x = u * y + v) ∧
        (K : Set (ZMod 7)).ncard * #z7Sub ^ 11 ≤ 1500000 * M ^ 12 ∧
        #z7Sub ^ 7 ≤ 20000 * M ^ 4 * #B ^ 3 :=
  bourgain_katz_tao_finiteField_sum_product (ZMod 7) z7Sub

example :
    let A : Finset ℚ := {1, 2, 4}
    let M := max (#(A + A)) (#(A * A))
    #A ^ 25 ≤ 3000000000 * M ^ 24 ∨
      ∃ (K : Subfield ℚ) (B : Finset ℚ) (u v : ℚ),
        (K : Set ℚ).Finite ∧
        u ≠ 0 ∧ B ⊆ A ∧ (∀ x ∈ B, ∃ y : ℚ, y ∈ K ∧ x = u * y + v) ∧
        (K : Set ℚ).ncard * #A ^ 11 ≤ 1500000 * M ^ 12 ∧
        #A ^ 7 ≤ 20000 * M ^ 4 * #B ^ 3 :=
  bourgain_katz_tao_finiteField_sum_product ℚ ({1, 2, 4} : Finset ℚ)

/-! ### Standard-axiom audits (`#guard_msgs in #print axioms`) on all 30 / 30 public theorems -/

/--
info: 'Cslib.Combinatorics.Additive.ruzsa_triangle_div' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ruzsa_triangle_div

/--
info: 'Cslib.Combinatorics.Additive.ruzsa_triangle_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ruzsa_triangle_sub

/--
info: 'Cslib.Combinatorics.Additive.ruzsa_triangle_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ruzsa_triangle_mul

/--
info: 'Cslib.Combinatorics.Additive.ruzsa_triangle_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ruzsa_triangle_add

/--
info: 'Cslib.Combinatorics.Additive.ruzsa_covering_div' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ruzsa_covering_div

/--
info: 'Cslib.Combinatorics.Additive.ruzsa_covering_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ruzsa_covering_sub

/--
info: 'Cslib.Combinatorics.Additive.petridis_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms petridis_mul

/--
info: 'Cslib.Combinatorics.Additive.petridis_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms petridis_add

/--
info: 'Cslib.Combinatorics.Additive.plunnecke_ruzsa_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plunnecke_ruzsa_mul

/--
info: 'Cslib.Combinatorics.Additive.plunnecke_ruzsa_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plunnecke_ruzsa_add

/--
info: 'Cslib.Combinatorics.Additive.card_mul_self_le_sq_card_div' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_mul_self_le_sq_card_div

/--
info: 'Cslib.Combinatorics.Additive.card_add_self_le_sq_card_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_add_self_le_sq_card_sub

/--
info: 'Cslib.Combinatorics.Additive.petridis_katz_shen_subset_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms petridis_katz_shen_subset_mul

/--
info: 'Cslib.Combinatorics.Additive.petridis_katz_shen_subset_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms petridis_katz_shen_subset_add

/--
info: 'Cslib.Combinatorics.Additive.sarkozy_card_add_eq_mul_sq_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sarkozy_card_add_eq_mul_sq_le

/--
info: 'Cslib.Combinatorics.Additive.sarkozy_exists_add_eq_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sarkozy_exists_add_eq_mul

/--
info: 'Cslib.Combinatorics.Additive.sarkozy_exists_no_add_eq_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sarkozy_exists_no_add_eq_mul

/--
info: 'Cslib.Combinatorics.Additive.card_add_mul_gt_half_and_two_eq_univ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_add_mul_gt_half_and_two_eq_univ

/--
info: 'Cslib.Combinatorics.Additive.exists_card_eq_half_not_zero_mem_add_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_card_eq_half_not_zero_mem_add_mul

/--
info: 'Cslib.Combinatorics.Additive.garaev_sum_product_exact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms garaev_sum_product_exact

/--
info: 'Cslib.Combinatorics.Additive.garaev_sum_product_all' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms garaev_sum_product_all

/--
info: 'Cslib.Combinatorics.Additive.garaev_exists_extremal_sum_product' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms garaev_exists_extremal_sum_product

/--
info: 'Cslib.Combinatorics.Additive.katz_shen_sum_product_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katz_shen_sum_product_ne_zero

/--
info: 'Cslib.Combinatorics.Additive.katz_shen_sum_product' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katz_shen_sum_product

/--
info: 'Cslib.Combinatorics.Additive.katz_shen_diff_product' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katz_shen_diff_product

/--
info: 'Cslib.Combinatorics.Additive.katz_shen_pow_fourteen_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katz_shen_pow_fourteen_le

/--
info: 'Cslib.Combinatorics.Additive.sum_product_pow_fifteen_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_product_pow_fifteen_le

/--
info: 'Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms max_card_add_card_mul_eq_iff

/--
info: 'Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff_zmod' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms max_card_add_card_mul_eq_iff_zmod

/--
info: 'Cslib.Combinatorics.Additive.sum_erase_zero_sq_sum_sub_mul_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_erase_zero_sq_sum_sub_mul_eq

/--
info: 'Cslib.Combinatorics.Additive.bourgain_katz_tao_finiteField_sum_product' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bourgain_katz_tao_finiteField_sum_product

end CslibFrontierTests.Foundations.Combinatorics.Additive.FiniteFieldSumProduct
