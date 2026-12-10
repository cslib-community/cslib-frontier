/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz
import Mathlib.Data.Fin.VecNotation

/-!
# Tests and Axiom Guards for `ErdosGinzburgZivAndReiherKemnitz`

Ordinary-`import` client checks (`0 import all`, `0 native_decide`, `0 sorry`) covering:
1. Direct unfolding and exact small-parameter evaluations of `zeroSumSubsetsOfCard` and
   `IsExactDavenportConst`.
2. Concrete closed non-vacuous witnesses for all 19 public theorems across prime, composite,
   asymmetric, short-sum, `p`-group (including `r = 0`, `e_i = 0`, and `p = 2`), and rank-2
   regimes, plus divisibility-necessity boundary checks.
3. Zero-`Real` and zero-`Complex` import closure (`assert_not_exists Real`,
   `assert_not_exists Complex`).
4. `#guard_msgs (whitespace := lax) in #print axioms` on all 19 public theorems strictly within
   `{propext, Classical.choice, Quot.sound}`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz

open Finset Cslib.Combinatorics.Additive
open scoped BigOperators

/-! ### 1. Computable evaluation of `zeroSumSubsetsOfCard` and Part 1 witnesses -/

example : #(zeroSumSubsetsOfCard 2 (![(0 : ZMod 2), 0, 1] : Fin 3 → ZMod 2)) = 1 := by decide

example : #(zeroSumSubsetsOfCard 3 (![(0 : ZMod 3), 1, 2, 0] : Fin 4 → ZMod 3)) = 2 := by decide

/-- Concrete EGZ witness at `n = 1` and composite `n = 4` (`2 * 4 - 1 = 7`). -/
example : ∃ I : Finset (Fin 1), #I = 1 ∧ ∑ i ∈ I, (fun _ => (0 : ZMod 1)) i = 0 :=
  erdos_ginzburg_ziv (by decide : 1 ≤ 1) (fun _ => 0)

example :
    ∃ I : Finset (Fin 7), #I = 4 ∧
      ∑ i ∈ I, (![(0 : ZMod 4), 1, 2, 3, 1, 1, 2] : Fin 7 → ZMod 4) i = 0 :=
  erdos_ginzburg_ziv (by decide : 1 ≤ 4) ![0, 1, 2, 3, 1, 1, 2]

/-- Concrete unit-exact EGZ sharpness witness at `n = 4`. -/
example : ∃ s : Fin 6 → ZMod 4, ∀ I : Finset (Fin 6), #I = 4 → ∑ i ∈ I, s i ≠ 0 :=
  exists_no_card_zero_sum_zmod (by decide : 2 ≤ 4)

/-- Composite inverse EGZ witness (`n = 4`): `(0,0,0,1,1,1)` avoids 4-zero-sums, while
`(0,0,0,2,2,2)` fails because `2 - 0 = 2` is not a unit in `ZMod 4`. -/
example :
    (∀ I : Finset (Fin 6), #I = 4 →
      ∑ i ∈ I, (![(0 : ZMod 4), 0, 0, 1, 1, 1] : Fin 6 → ZMod 4) i ≠ 0) ∧
    ¬ (∀ I : Finset (Fin 6), #I = 4 →
      ∑ i ∈ I, (![(0 : ZMod 4), 0, 0, 2, 2, 2] : Fin 6 → ZMod 4) i ≠ 0) := by
  constructor
  · exact (erdos_ginzburg_ziv_inverse_iff (by decide : 2 ≤ 4) ![0, 0, 0, 1, 1, 1]).mpr
      ⟨0, 1, by rw [sub_zero]; exact isUnit_one, by decide, by decide⟩
  · intro hno
    exact hno {0, 1, 3, 4} (by decide) (by decide)

/-- Prime inverse EGZ witness (`n = 3`) exercising the forward direction. -/
example :
    ∃ a b : ZMod 3, IsUnit (b - a) ∧
      #{i : Fin 4 | (![(1 : ZMod 3), 1, 2, 2] : Fin 4 → ZMod 3) i = a} = 2 ∧
      #{i : Fin 4 | (![(1 : ZMod 3), 1, 2, 2] : Fin 4 → ZMod 3) i = b} = 2 :=
  (erdos_ginzburg_ziv_inverse_iff (by decide : 2 ≤ 3) ![1, 1, 2, 2]).mp (by decide)

/-- Composite inverse cyclic Davenport witness (`n = 4`): `![3, 3, 3]` is zero-sum-free since `3`
is a unit in `ZMod 4`, whereas `![2, 2, 2]` is not. -/
example :
    (∀ I : Finset (Fin 3), I.Nonempty →
      ∑ i ∈ I, (![(3 : ZMod 4), 3, 3] : Fin 3 → ZMod 4) i ≠ 0) ∧
    (∃ u : ZMod 4, IsUnit u ∧ ∀ i : Fin 3, (![(3 : ZMod 4), 3, 3] : Fin 3 → ZMod 4) i = u) := by
  have hfree : ∀ I : Finset (Fin 3), I.Nonempty →
      ∑ i ∈ I, (![(3 : ZMod 4), 3, 3] : Fin 3 → ZMod 4) i ≠ 0 := by decide
  exact ⟨hfree, (inverse_davenport_zmod_iff (by decide : 2 ≤ 4) ![3, 3, 3]).mp hfree⟩

/-! ### 2. Part 2 witnesses: Reiher–Kemnitz, asymmetric rank-2 EGZ, and short zero-sums -/

/-- Reiher's two Chevalley–Warning congruences at `p = 3` (`4 * 3 - 3 = 9`) and `p = 5`. -/
example :
    let s : Fin 9 → ZMod 3 × ZMod 3 := fun i => ((i.val : ZMod 3), ((i.val / 3 : ℕ) : ZMod 3))
    (1 : ZMod 3) - (#(zeroSumSubsetsOfCard 3 s) : ZMod 3) +
      (#(zeroSumSubsetsOfCard 6 s) : ZMod 3) -
      (#(zeroSumSubsetsOfCard 9 s) : ZMod 3) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact reiher_chevalley_congruence_zero (by decide : 3 ≠ 2)
    (fun i : Fin 9 => ((i.val : ZMod 3), ((i.val / 3 : ℕ) : ZMod 3)))

example :
    let s : Fin 9 → ZMod 3 × ZMod 3 := fun i => ((i.val : ZMod 3), ((i.val / 3 : ℕ) : ZMod 3))
    (#(zeroSumSubsetsOfCard 2 s) : ZMod 3) -
      (#(zeroSumSubsetsOfCard 5 s) : ZMod 3) +
      (#(zeroSumSubsetsOfCard 8 s) : ZMod 3) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact reiher_chevalley_congruence_pred (by decide : 3 ≠ 2)
    (fun i : Fin 9 => ((i.val : ZMod 3), ((i.val / 3 : ℕ) : ZMod 3)))

example :
    let s : Fin 17 → ZMod 5 × ZMod 5 := fun i => ((i.val : ZMod 5), ((i.val * 2 : ℕ) : ZMod 5))
    (1 : ZMod 5) - (#(zeroSumSubsetsOfCard 5 s) : ZMod 5) +
      (#(zeroSumSubsetsOfCard 10 s) : ZMod 5) -
      (#(zeroSumSubsetsOfCard 15 s) : ZMod 5) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact reiher_chevalley_congruence_zero (by decide : 5 ≠ 2)
    (fun i : Fin 17 => ((i.val : ZMod 5), ((i.val * 2 : ℕ) : ZMod 5)))

/-- Reiher–Kemnitz witnesses at `n = 2` (`4 * 2 - 3 = 5`), `n = 3` (`4 * 3 - 3 = 9`), and
composite `n = 4` (`4 * 4 - 3 = 13`), plus the sharp `4 * 3 - 4 = 8` lower bound. -/
example :
    ∃ I : Finset (Fin 5), #I = 2 ∧
      ∑ i ∈ I, (fun j : Fin 5 => ((j.val : ZMod 2), ((j.val / 2 : ℕ) : ZMod 2))) i = 0 :=
  reiher_kemnitz (by decide : 1 ≤ 2)
    (fun j : Fin 5 => ((j.val : ZMod 2), ((j.val / 2 : ℕ) : ZMod 2)))

example :
    ∃ I : Finset (Fin 9), #I = 3 ∧
      ∑ i ∈ I, (fun j : Fin 9 => ((j.val : ZMod 3), ((j.val / 3 : ℕ) : ZMod 3))) i = 0 :=
  reiher_kemnitz (by decide : 1 ≤ 3)
    (fun j : Fin 9 => ((j.val : ZMod 3), ((j.val / 3 : ℕ) : ZMod 3)))

example :
    ∃ I : Finset (Fin 13), #I = 4 ∧
      ∑ i ∈ I, (fun j : Fin 13 => ((j.val : ZMod 4), ((j.val / 4 : ℕ) : ZMod 4))) i = 0 :=
  reiher_kemnitz (by decide : 1 ≤ 4)
    (fun j : Fin 13 => ((j.val : ZMod 4), ((j.val / 4 : ℕ) : ZMod 4)))

example :
    ∃ s : Fin 8 → ZMod 3 × ZMod 3,
      ∀ I : Finset (Fin 8), #I = 3 → ∑ i ∈ I, s i ≠ 0 :=
  exists_no_kemnitz_zero_sum (by decide : 2 ≤ 3)

/-- Asymmetric Kemnitz witnesses at `(m, n) = (2, 4)` (`2*2 + 2*4 - 3 = 9` vs `8`), `(3, 2)`
without `m ∣ n` (`2*3 + 2*2 - 4 = 6`), and necessity of `m ∣ n` in the upper bound at `(2, 3)`. -/
example :
    ∃ I : Finset (Fin 9), #I = 4 ∧
      ∑ i ∈ I, (fun j : Fin 9 => ((j.val : ZMod 2), (j.val : ZMod 4))) i = 0 :=
  reiher_kemnitz_asymmetric (by decide : 1 ≤ 2) (by decide : 1 ≤ 4) (by decide : 2 ∣ 4)
    (fun j : Fin 9 => ((j.val : ZMod 2), (j.val : ZMod 4)))

example :
    ∃ s : Fin 8 → ZMod 2 × ZMod 4,
      ∀ I : Finset (Fin 8), #I = 4 → ∑ i ∈ I, s i ≠ 0 :=
  exists_no_asymmetric_kemnitz_zero_sum (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)

example :
    ∃ s : Fin 6 → ZMod 3 × ZMod 2,
      ∀ I : Finset (Fin 6), #I = 2 → ∑ i ∈ I, s i ≠ 0 :=
  exists_no_asymmetric_kemnitz_zero_sum (by decide : 1 ≤ 3) (by decide : 2 ≤ 2)

example :
    ∀ I : Finset (Fin 7), #I = 3 →
      ∑ i ∈ I, (fun _ : Fin 7 => ((1 : ZMod 2), (1 : ZMod 3))) i ≠ 0 := by
  intro I hI hsum
  rw [sum_const, hI] at hsum
  exact absurd hsum (by decide)

/-- Short zero-sum witnesses at `n = 3` (`3 * 3 - 2 = 7` vs `3 * 3 - 3 = 6`). -/
example :
    ∃ I : Finset (Fin 7), I.Nonempty ∧ #I ≤ 3 ∧
      ∑ i ∈ I, (fun j : Fin 7 => ((j.val : ZMod 3), ((j.val + 1 : ℕ) : ZMod 3))) i = 0 :=
  short_zero_sum_zmod_prod (by decide : 1 ≤ 3)
    (fun j : Fin 7 => ((j.val : ZMod 3), ((j.val + 1 : ℕ) : ZMod 3)))

example :
    ∃ s : Fin 6 → ZMod 3 × ZMod 3,
      ∀ I : Finset (Fin 6), I.Nonempty → #I ≤ 3 → ∑ i ∈ I, s i ≠ 0 :=
  exists_no_short_zero_sum_zmod_prod (by decide : 2 ≤ 3)

/-! ### 3. Part 3 witnesses: Olson's `p`-group and rank-2 exact Davenport constants -/

/-- Edge case `r = 0` (`D = 1`) and `p = 2, e = ![1, 2]` (`ZMod 2 × ZMod 4`, `D = 5`). -/
example :
    IsExactDavenportConst (∀ i : Fin 0, ZMod (3 ^ (Fin.elim0 i))) 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h0 : 1 + ∑ i : Fin 0, (3 ^ (Fin.elim0 i) - 1) = 1 := rfl
  rw [← h0]
  exact isExactDavenportConst_pGroup (p := 3) (r := 0) Fin.elim0

example :
    let e : Fin 2 → ℕ := ![1, 2]
    let s : Fin 5 → ∀ i : Fin 2, ZMod (2 ^ e i) := fun _ _ => 1
    (∑ I ∈ (univ : Finset (Fin 5)).powerset.filter (fun I : Finset (Fin 5) => ∑ j ∈ I, s j = 0),
      (-1 : ZMod 2) ^ #I) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact olson_pGroup_zero_sum_alt_congruence (p := 2) ![1, 2] (by decide) (fun _ _ => 1)

example :
    let e : Fin 2 → ℕ := ![1, 1]
    let s : Fin 5 → ∀ i : Fin 2, ZMod (3 ^ e i) := fun j i => if i = 0 then j.val else 1
    (∑ I ∈ (univ : Finset (Fin 5)).powerset.filter (fun I : Finset (Fin 5) => ∑ j ∈ I, s j = 0),
      (-1 : ZMod 3) ^ #I) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact olson_pGroup_zero_sum_alt_congruence (p := 3) ![1, 1] (by decide)
    (fun j i => if i = 0 then j.val else 1)

example :
    let e : Fin 2 → ℕ := ![1, 2]
    let s : Fin (1 + ∑ i : Fin 2, (2 ^ e i - 1)) → ∀ i : Fin 2, ZMod (2 ^ e i) := fun _ _ => 1
    ∃ I : Finset (Fin (1 + ∑ i : Fin 2, (2 ^ e i - 1))), I.Nonempty ∧ ∑ j ∈ I, s j = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact olson_pGroup_davenport_exists (p := 2) ![1, 2] (fun _ _ => 1)

example :
    let e : Fin 2 → ℕ := ![1, 2]
    ∃ s : Fin (∑ i : Fin 2, (2 ^ e i - 1)) → ∀ i : Fin 2, ZMod (2 ^ e i),
      ∀ I : Finset (Fin (∑ i : Fin 2, (2 ^ e i - 1))), I.Nonempty → ∑ j ∈ I, s j ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact olson_pGroup_davenport_sharp (p := 2) ![1, 2]

example :
    IsExactDavenportConst (∀ i : Fin 2, ZMod (2 ^ ((![1, 2] : Fin 2 → ℕ) i))) 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [show 1 + ∑ i : Fin 2, (2 ^ ((![1, 2] : Fin 2 → ℕ) i) - 1) = 5 by decide] using
    isExactDavenportConst_pGroup (p := 2) (![1, 2] : Fin 2 → ℕ)

/-- Edge case `e 0 = 0` (`ZMod 1 × ZMod 3`, `D = 3`). -/
example :
    IsExactDavenportConst (∀ i : Fin 2, ZMod (3 ^ ((![0, 1] : Fin 2 → ℕ) i))) 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa only [show 1 + ∑ i : Fin 2, (3 ^ ((![0, 1] : Fin 2 → ℕ) i) - 1) = 3 by decide] using
    isExactDavenportConst_pGroup (p := 3) (![0, 1] : Fin 2 → ℕ)

/-- Rank-2 Davenport witnesses for multi-prime composite `(m, n) = (2, 6)` (`D = 7` vs `6`). -/
example :
    ∃ I : Finset (Fin 7), I.Nonempty ∧
      ∑ i ∈ I, (fun j : Fin 7 => ((j.val : ZMod 2), (j.val : ZMod 6))) i = 0 :=
  olson_rankTwo_davenport_exists (by decide : 1 ≤ 2) (by decide : 1 ≤ 6) (by decide : 2 ∣ 6)
    (fun j : Fin 7 => ((j.val : ZMod 2), (j.val : ZMod 6)))

example :
    ∃ s : Fin 6 → ZMod 2 × ZMod 6,
      ∀ I : Finset (Fin 6), I.Nonempty → ∑ i ∈ I, s i ≠ 0 :=
  olson_rankTwo_davenport_sharp (by decide : 1 ≤ 2) (by decide : 1 ≤ 6)

example : IsExactDavenportConst (ZMod 2 × ZMod 6) 7 :=
  isExactDavenportConst_zmod_prod (by decide : 1 ≤ 2) (by decide : 1 ≤ 6) (by decide : 2 ∣ 6)

/-! ### 4. Standard-axiom `#print axioms` guards on all 19 public theorems -/

/-- info: 'Cslib.Combinatorics.Additive.erdos_ginzburg_ziv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.erdos_ginzburg_ziv

/-- info: 'Cslib.Combinatorics.Additive.exists_no_card_zero_sum_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.exists_no_card_zero_sum_zmod

/-- info: 'Cslib.Combinatorics.Additive.erdos_ginzburg_ziv_inverse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.erdos_ginzburg_ziv_inverse_iff

/-- info: 'Cslib.Combinatorics.Additive.inverse_davenport_zmod_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.inverse_davenport_zmod_iff

/-- info: 'Cslib.Combinatorics.Additive.reiher_chevalley_congruence_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.reiher_chevalley_congruence_zero

/-- info: 'Cslib.Combinatorics.Additive.reiher_chevalley_congruence_pred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.reiher_chevalley_congruence_pred

/-- info: 'Cslib.Combinatorics.Additive.reiher_kemnitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.reiher_kemnitz

/-- info: 'Cslib.Combinatorics.Additive.exists_no_kemnitz_zero_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.exists_no_kemnitz_zero_sum

/-- info: 'Cslib.Combinatorics.Additive.reiher_kemnitz_asymmetric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.reiher_kemnitz_asymmetric

/-- info: 'Cslib.Combinatorics.Additive.exists_no_asymmetric_kemnitz_zero_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.exists_no_asymmetric_kemnitz_zero_sum

/-- info: 'Cslib.Combinatorics.Additive.short_zero_sum_zmod_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.short_zero_sum_zmod_prod

/-- info: 'Cslib.Combinatorics.Additive.exists_no_short_zero_sum_zmod_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.exists_no_short_zero_sum_zmod_prod

/-- info: 'Cslib.Combinatorics.Additive.olson_pGroup_zero_sum_alt_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.olson_pGroup_zero_sum_alt_congruence

/-- info: 'Cslib.Combinatorics.Additive.olson_pGroup_davenport_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.olson_pGroup_davenport_exists

/-- info: 'Cslib.Combinatorics.Additive.olson_pGroup_davenport_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.olson_pGroup_davenport_sharp

/-- info: 'Cslib.Combinatorics.Additive.isExactDavenportConst_pGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.isExactDavenportConst_pGroup

/-- info: 'Cslib.Combinatorics.Additive.olson_rankTwo_davenport_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.olson_rankTwo_davenport_exists

/-- info: 'Cslib.Combinatorics.Additive.olson_rankTwo_davenport_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.olson_rankTwo_davenport_sharp

/-- info: 'Cslib.Combinatorics.Additive.isExactDavenportConst_zmod_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.isExactDavenportConst_zmod_prod

end CslibFrontierTests.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz
