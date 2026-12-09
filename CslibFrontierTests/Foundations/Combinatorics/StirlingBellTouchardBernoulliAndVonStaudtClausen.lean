/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen
import Mathlib.Data.Finset.Insert

assert_not_exists Real
assert_not_exists Complex

/-!
# Tests for Stirling Numbers, Bell & Touchard, Bernoulli, von Staudt–Clausen, and Kummer

Concrete binder-free kernel-checked witnesses and exhaustive axiom audits across all 26 public
declarations in `Cslib.Combinatorics.StirlingBellBernoulli`, strictly zero-`Real` and
zero-`Complex`.
-/

namespace Cslib.Combinatorics.StirlingBellBernoulli.Tests

open scoped BigOperators

/-! ### Part 1: Stirling numbers, cycles, surjections, partitions, inversion, & log-concavity -/

example :
    (List.range 5).map (Nat.stirlingFirst 4) = [0, 6, 11, 6, 1] ∧
    (List.range 5).map (signedStirlingFirst 4) = [0, -6, 11, -6, 1] ∧
    (List.range 5).map (Nat.stirlingSecond 4) = [0, 1, 7, 6, 1] := by
  decide

example :
    1 ≤ Nat.stirlingFirst 4 2 ∧
    1 ≤ Nat.stirlingSecond 4 2 ∧
    ∑ k ∈ Finset.range 5, Nat.stirlingFirst 4 k = Nat.factorial 4 :=
  ⟨(stirling_pos_and_rowSum.left (by decide) (by decide)).left,
   (stirling_pos_and_rowSum.left (by decide) (by decide)).right,
   stirling_pos_and_rowSum.right 4⟩

example :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => stirlingCycleCount σ = 2).card = 3 ∧
    (Finset.univ.filter fun f : Fin 4 → Fin 2 => Function.Surjective f).card = 14 ∧
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin 4)) =>
      P.parts.card = 2).card = 7 := by
  rw [card_perm_cycleCount_eq_stirlingFirst, card_surjective_eq_factorial_mul_stirlingSecond,
    card_finpartition_eq_stirlingSecond]
  decide

example :
    ((Nat.factorial 3 * Nat.stirlingSecond 4 3 : ℕ) : ℤ) =
      ∑ j ∈ Finset.range 4, (-1 : ℤ) ^ (3 - j) * (Nat.choose 3 j : ℤ) * (j : ℤ) ^ 4 :=
  factorial_mul_stirlingSecond_eq_alternating_sum 4 3

example :
    ascPochhammer ℤ 3 =
      ∑ k ∈ Finset.range 4, Polynomial.C (Nat.stirlingFirst 3 k : ℤ) * Polynomial.X ^ k ∧
    descPochhammer ℤ 3 =
      ∑ k ∈ Finset.range 4, Polynomial.C (signedStirlingFirst 3 k) * Polynomial.X ^ k ∧
    (Polynomial.X : Polynomial ℤ) ^ 3 =
      ∑ k ∈ Finset.range 4, Polynomial.C (Nat.stirlingSecond 3 k : ℤ) * descPochhammer ℤ k :=
  stirling_pochhammer_expansions ℤ 3

example :
    (∑ k ∈ Finset.range 5, signedStirlingFirst 3 k * (Nat.stirlingSecond k 3 : ℤ) = 1) ∧
    (∑ k ∈ Finset.range 5, (Nat.stirlingSecond 2 k : ℤ) * signedStirlingFirst k 4 = 0) :=
  ⟨by simpa using (stirling_matrix_inversion (n := 3) (m := 3) (N := 4)
      (by decide) (by decide)).left,
   by simpa using (stirling_matrix_inversion (n := 2) (m := 4) (N := 4)
      (by decide) (by decide)).right⟩

example :
    Nat.stirlingFirst 5 1 * Nat.stirlingFirst 5 3 < Nat.stirlingFirst 5 2 ^ 2 ∧
    Nat.stirlingSecond 5 1 * Nat.stirlingSecond 5 3 < Nat.stirlingSecond 5 2 ^ 2 :=
  stirling_strict_logConcave (n := 5) (k := 2) (by decide) (by decide)

/-! ### Part 2: Bell numbers and Touchard–Williams congruences -/

example :
    Nat.bell 4 = 15 ∧
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 4))) = 15 := by
  obtain ⟨hsum, hcard⟩ := bell_eq_sum_stirlingSecond_and_card_finpartition 4
  have h15 : Nat.bell 4 = 15 := by rw [hsum]; decide
  exact ⟨h15, hcard.trans h15⟩

example :
    (Nat.bell (2 + 3) : ZMod 3) = (Nat.bell 2 : ZMod 3) + (Nat.bell 3 : ZMod 3) ∧
    (Nat.bell (3 + 5 ^ 2) : ZMod 5) = 2 * (Nat.bell 3 : ZMod 5) + (Nat.bell 4 : ZMod 5) ∧
    (Nat.bell (1 + 3) : ZMod 2) = (Nat.bell 1 : ZMod 2) ∧
    (Nat.bell (2 + 13) : ZMod 3) = (Nat.bell 2 : ZMod 3) := by
  refine ⟨touchard_congruence (by decide) 2, ?_, ?_, ?_⟩
  · simpa using touchard_prime_pow_congruence (p := 5) (by decide) 3 2
  · simpa using touchard_period_congruence (p := 2) (by decide) 1
  · simpa using touchard_period_congruence (p := 3) (by decide) 2

/-! ### Part 3: Bernoulli, Faulhaber, von Staudt–Clausen, Voronoi–Adams, & Kummer -/

example :
    bernoulliQ 0 = 1 ∧
    bernoulliQ 1 = -1 / 2 ∧
    ∑ j ∈ Finset.range 3, (Nat.choose 3 j : ℚ) * bernoulliQ j = 0 ∧
    bernoulliQ 7 = 0 :=
  ⟨bernoulliQ_zero_one_and_recurrence.left,
   bernoulliQ_zero_one_and_recurrence.right.left,
   bernoulliQ_zero_one_and_recurrence.right.right (n := 2) (by decide),
   bernoulliQ_odd_eq_zero (k := 3) (by decide)⟩

example :
    (bernoulliPolyQ 2).eval 0 = bernoulliQ 2 ∧
    (bernoulliPolyQ 2).eval 1 = bernoulliQ 2 ∧
    Polynomial.derivative (bernoulliPolyQ 3) = Polynomial.C (3 : ℚ) * bernoulliPolyQ 2 ∧
    (bernoulliPolyQ 3).comp (Polynomial.X + 1) - bernoulliPolyQ 3 =
      Polynomial.C (3 : ℚ) * Polynomial.X ^ 2 ∧
    (bernoulliPolyQ 2).comp (1 - Polynomial.X) = Polynomial.C (1 : ℚ) * bernoulliPolyQ 2 := by
  simpa using bernoulliPolyQ_appell_diff_and_refl 2

example :
    ((3 : ℕ) : ℚ) * (∑ k ∈ Finset.range 4, (k : ℚ) ^ 2) =
      ∑ j ∈ Finset.range 3, (Nat.choose 3 j : ℚ) * bernoulliQ j * (4 : ℚ) ^ (3 - j) ∧
    bernoulliQ 2 =
      ∑ k ∈ Finset.range 3,
        (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond 2 k : ℚ) /
          ((k + 1 : ℕ) : ℚ) :=
  ⟨faulhaber_sum_pow 2 4, bernoulliQ_eq_sum_stirlingSecond 2⟩

example :
    vonStaudtPrimes 12 = {2, 3, 5, 7, 13} ∧
    (bernoulliQ 12).den = 2730 ∧
    Squarefree (bernoulliQ 12).den ∧
    6 ∣ (bernoulliQ 12).den ∧
    bernoulliQ 12 = -691 / 2730 ∧
    Nat.Prime 691 := by
  have hvsc := von_staudt_clausen (k := 6) (by decide)
  have hsmall := bernoulliQ_small_and_ramanujan_691
  have hprimes : vonStaudtPrimes 12 = {2, 3, 5, 7, 13} := by decide
  refine ⟨hprimes, ?_, hvsc.right.right.left, hvsc.right.right.right,
    hsmall.right.right.right.right.right.left,
    hsmall.right.right.right.right.right.right.left⟩
  rw [hvsc.right.left, hprimes]
  decide

example :
    ((5 : ℕ) : ℤ) ∣ (bernoulliQ 10).num ∧
    ¬ 5 ∣ (bernoulliQ 10 / 10).den ∧
    (5 : ℤ) ∣
      (((2 : ℚ) ^ 10 - 1) * (bernoulliQ 10 / 10) -
        (2 : ℚ) ^ 9 *
          ∑ x ∈ Finset.Icc (1 : ℕ) 4, (x : ℚ) ^ 9 * (((2 * x) / 5 : ℕ) : ℚ)).num ∧
    ¬ 5 ∣
      (((2 : ℚ) ^ 10 - 1) * (bernoulliQ 10 / 10) -
        (2 : ℚ) ^ 9 *
          ∑ x ∈ Finset.Icc (1 : ℕ) 4, (x : ℚ) ^ 9 * (((2 * x) / 5 : ℕ) : ℚ)).den ∧
    (5 : ℤ) ∣ (bernoulliQ 10 / 10 - bernoulliQ 2 / 2).num ∧
    ¬ 5 ∣ (bernoulliQ 10 / 10 - bernoulliQ 2 / 2).den := by
  obtain ⟨hden10, hadams, hvnum, hvden⟩ :=
    adams_and_voronoi_mod_prime_bernoulli_congruence (p := 5) (k := 5) (a := 2)
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, hknum, hkden⟩ :=
    kummer_bernoulli_congruence (p := 5) (k := 5) (m := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_num : ((5 : ℕ) : ℤ) ∣ (bernoulliQ 10).num := by
    simpa using hadams 1 (by decide)
  exact ⟨h5_num, by simpa using hden10, by simpa using hvnum, by simpa using hvden,
    by simpa using hknum, by simpa using hkden⟩

/-! ### Exhaustive Axiom Audit (all 26 public declarations, std-3 only) -/

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.signedStirlingFirst' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedStirlingFirst

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.stirling_pos_and_rowSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stirling_pos_and_rowSum

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.stirlingCycleCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stirlingCycleCount

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.card_perm_cycleCount_eq_stirlingFirst' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_perm_cycleCount_eq_stirlingFirst

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.card_surjective_eq_factorial_mul_stirlingSecond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_surjective_eq_factorial_mul_stirlingSecond

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.card_finpartition_eq_stirlingSecond' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_finpartition_eq_stirlingSecond

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.factorial_mul_stirlingSecond_eq_alternating_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms factorial_mul_stirlingSecond_eq_alternating_sum

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.stirling_pochhammer_expansions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stirling_pochhammer_expansions

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.stirling_matrix_inversion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stirling_matrix_inversion

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.stirling_strict_logConcave' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stirling_strict_logConcave

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bell_eq_sum_stirlingSecond_and_card_finpartition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bell_eq_sum_stirlingSecond_and_card_finpartition

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.touchard_prime_pow_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms touchard_prime_pow_congruence

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.touchard_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms touchard_congruence

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.touchard_period_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms touchard_period_congruence

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bernoulliQ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulliQ

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bernoulliQ_zero_one_and_recurrence' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulliQ_zero_one_and_recurrence

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bernoulliPolyQ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulliPolyQ

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bernoulliPolyQ_appell_diff_and_refl' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulliPolyQ_appell_diff_and_refl

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bernoulliQ_odd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulliQ_odd_eq_zero

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.faulhaber_sum_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms faulhaber_sum_pow

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bernoulliQ_eq_sum_stirlingSecond' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulliQ_eq_sum_stirlingSecond

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.vonStaudtPrimes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vonStaudtPrimes

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.von_staudt_clausen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms von_staudt_clausen

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.bernoulliQ_small_and_ramanujan_691' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulliQ_small_and_ramanujan_691

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.adams_and_voronoi_mod_prime_bernoulli_congruence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adams_and_voronoi_mod_prime_bernoulli_congruence

/--
info: 'Cslib.Combinatorics.StirlingBellBernoulli.kummer_bernoulli_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kummer_bernoulli_congruence

end Cslib.Combinatorics.StirlingBellBernoulli.Tests
