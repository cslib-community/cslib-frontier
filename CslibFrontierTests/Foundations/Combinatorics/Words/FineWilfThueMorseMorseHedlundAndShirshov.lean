/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov

/-!
# Tests for Fine–Wilf, Thue–Morse–Prouhet, Morse–Hedlund & Fibonacci Sturmian Words, and Shirshov

Kernel-checked binder-free concrete witnesses (zero `native_decide`, zero `noncomputable`, strictly
zero `Real` and zero `Complex`) and `#guard_msgs #print axioms` checks covering all 30 public
declarations of `Cslib.Combinatorics.Words`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace
  CslibFrontierTests.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov

open Cslib.Combinatorics.Words
open scoped BigOperators

/-! ### 1. Concrete binder-free witnesses -/

/-- Fine–Wilf extremal words at `(2, 3)`, `(3, 5)`, and `(4, 6)` achieve exact lengths `3`, `6`,
`7`, have periods `p` and `q`, and fail period `Nat.gcd p q`. -/
example :
    (fineWilfExtremalWord 2 3).length = 3 ∧
    (fineWilfExtremalWord 3 5).length = 6 ∧
    (fineWilfExtremalWord 4 6).length = 7 ∧
    IsWordPeriod (fineWilfExtremalWord 3 5) 3 ∧
    IsWordPeriod (fineWilfExtremalWord 3 5) 5 ∧
    ¬ IsWordPeriod (fineWilfExtremalWord 3 5) 1 ∧
    IsWordPeriod (fineWilfExtremalWord 4 6) 4 ∧
    IsWordPeriod (fineWilfExtremalWord 4 6) 6 ∧
    ¬ IsWordPeriod (fineWilfExtremalWord 4 6) 2 := by
  have h35 := (fineWilfExtremalWord_spec_and_iff (p := 3) (q := 5) (by decide) (by decide)).left
    (by decide) (by decide)
  have h46 := (fineWilfExtremalWord_spec_and_iff (p := 4) (q := 6) (by decide) (by decide)).left
    (by decide) (by decide)
  exact ⟨by decide, by decide, by decide, h35.right.left, h35.right.right.left,
    h35.right.right.right, h46.right.left, h46.right.right.left, h46.right.right.right⟩

/-- Fine–Wilf positive check on a length-`4` word with periods `2` and `3`: period `1` follows. -/
example : IsWordPeriod ([true, true, true, true] : List Bool) 1 :=
  fine_wilf_isWordPeriod (p := 2) (q := 3) (by decide) (by decide)
    (fun i j hi hj hji => by
      have hi' : i < 4 := hi; have hj' : j < 4 := hj
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> subst hji <;> rfl)
    (fun i j hi hj hji => by
      have hi' : i < 4 := hi; have hj' : j < 4 := hj
      have hi0 : i = 0 := by omega
      subst hi0; subst hji; rfl)
    (by decide)

/-- Prouhet–Tarry–Escott at `m = 3`: equal `k = 0, 1, 2` sums and exact signed difference `-48` at
`k = 3`. -/
example :
    (∑ n ∈ (Finset.range 8).filter (fun n => thueMorse n = false), n ^ 2) =
      (∑ n ∈ (Finset.range 8).filter (fun n => thueMorse n = true), n ^ 2) ∧
    ((∑ n ∈ (Finset.range 8).filter (fun n => thueMorse n = false), (n : ℤ) ^ 3) -
      ∑ n ∈ (Finset.range 8).filter (fun n => thueMorse n = true), (n : ℤ) ^ 3) = -48 :=
  ⟨(prouhet_thueMorse_power_sums 3).left 2 (by decide),
    (prouhet_thueMorse_power_sums 3).right.left⟩

/-- Thue–Morse overlap-freeness, ternary square-freeness, and binary threshold `4` vs. `3`. -/
example :
    thueMorse 0 = false ∧ thueMorse 1 = true ∧ thueMorse 2 = true ∧ thueMorse 3 = false ∧
    thueTernary 0 = 0 ∧ thueTernary 1 = 1 ∧ thueTernary 2 = 2 ∧
    ¬ IsInfWordFactor thueMorse [false, true, false, true, false] ∧
    ¬ IsInfWordFactor thueTernary [0, 1, 0, 1] ∧
    (∃ u : List Bool, u ≠ [] ∧ (u ++ u) <:+: ([false, true, false, true] : List Bool)) ∧
    ([false, true, false] : List Bool).length = 3 ∧
    ¬ ((wordPow [false] 2) <:+: ([false, true, false] : List Bool)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    thueMorse_overlapFree_and_cubeFree.left false [true],
    thueTernary_surjective_and_squareFree.right [0, 1] (by decide),
    binary_square_threshold_four.left [false, true, false, true] (by decide),
    binary_square_threshold_four.right.left,
    binary_square_threshold_four.right.right [false] (by decide)⟩

/-- Fibonacci Sturmian factor counts `n + 1` and Droubay–Pirillo palindrome counts `1, 2, 1, 2, 1`
for `n = 0..4`. -/
example :
    (fibFactors 0).card = 1 ∧ (fibFactors 1).card = 2 ∧ (fibFactors 2).card = 3 ∧
    (fibFactors 3).card = 4 ∧ (fibFactors 4).card = 5 ∧
    ((fibFactors 0).filter fun u => u.reverse = u).card = 1 ∧
    ((fibFactors 1).filter fun u => u.reverse = u).card = 2 ∧
    ((fibFactors 2).filter fun u => u.reverse = u).card = 1 ∧
    ((fibFactors 3).filter fun u => u.reverse = u).card = 2 ∧
    ((fibFactors 4).filter fun u => u.reverse = u).card = 1 ∧
    ¬ IsEventuallyPeriodic fibWord :=
  ⟨(fibFactors_mem_and_card 0).right.right.right,
   (fibFactors_mem_and_card 1).right.right.right,
   (fibFactors_mem_and_card 2).right.right.right,
   (fibFactors_mem_and_card 3).right.right.right,
   (fibFactors_mem_and_card 4).right.right.right,
   fibFactors_palindrome_card 0,
   fibFactors_palindrome_card 1,
   fibFactors_palindrome_card 2,
   fibFactors_palindrome_card 3,
   fibFactors_palindrome_card 4,
   fibWord_not_eventuallyPeriodic_and_balanced.left⟩

/-- Shirshov threshold values, decidability of `IsWordPeriod`/`IsShirshovDivided`, recurrence,
Morse–Hedlund, Fibonacci morphism/balance, and direct `shirshov_unavoidability` witnesses. -/
example :
    IsWordPeriod ([false, true, false, true] : List Bool) 2 ∧
    ¬ IsWordPeriod ([false, true, false, true] : List Bool) 3 ∧
    thueMorse (2 * 5) = thueMorse 5 ∧
    thueMorse (2 * 5 + 1) = !(thueMorse 5) ∧
    thueMorse (2 ^ 3 + 5) = !(thueMorse 5) ∧
    (∃ n : ℕ, thueTernary n = 2) ∧
    (∃ (n : ℕ) (S : Finset (List Bool)),
      S.card ≤ n ∧ ∀ i : ℕ, wordSlice (fun k => decide (k % 2 = 0)) i n ∈ S) ∧
    (∀ S : Finset (List Bool), (∀ i : ℕ, wordSlice fibWord i 4 ∈ S) → 5 ≤ S.card) ∧
    (fibFinite 4).length = Nat.fib 5 ∧
    ((fibFinite 3).flatMap fun b => if b then [false] else [false, true]) = fibFinite 4 ∧
    (fibFinite 4).dropLast.dropLast.reverse = (fibFinite 4).dropLast.dropLast ∧
    ¬ IsEventuallyPeriodic thueMorse ∧
    ¬ IsEventuallyPeriodic thueTernary ∧
    (∀ u ∈ fibFactors 4, ∀ v ∈ fibFactors 4,
      u.count true ≤ v.count true + 1 ∧ u.count false ≤ v.count false + 1) ∧
    IsShirshovDivided 2 ([true, false] : List Bool) ∧
    ¬ IsShirshovDivided 2 ([false, true] : List Bool) ∧
    IsShirshovDivided 3 ([2, 1, 0] : List (Fin 3)) ∧
    ((∃ u : List (Fin 2), u ≠ [] ∧
        wordPow u 2 <:+: ([0, 1, 0, 1, 1, 0, 1, 0, 0, 1] : List (Fin 2))) ∨
      ∃ v : List (Fin 2),
        v <:+: ([0, 1, 0, 1, 1, 0, 1, 0, 0, 1] : List (Fin 2)) ∧ IsShirshovDivided 2 v) := by
  have hper2 : IsEventuallyPeriodic (fun k : ℕ => decide (k % 2 = 0)) :=
    ⟨0, 2, by decide, fun i _ => by simp⟩
  have hmh_pos := (morse_hedlund_eventuallyPeriodic_iff _).left.mp hper2
  have hmh_neg := (morse_hedlund_eventuallyPeriodic_iff fibWord).right
    fibWord_not_eventuallyPeriodic_and_balanced.left 4
  have hfib4 := fibFinite_and_fibWord_spec.left 4 (by decide)
  have hsh10 := shirshov_unavoidability (k := 2) (p := 2) (ℓ := 2)
    (by decide) (by decide) (by decide) ([0, 1, 0, 1, 1, 0, 1, 0, 0, 1] : List (Fin 2)) (by decide)
  exact ⟨by decide, by decide, thueMorse_recurrence.right.left 5,
    thueMorse_recurrence.right.right.left 5, thueMorse_recurrence.right.right.right 3 5 (by decide),
    thueTernary_surjective_and_squareFree.left 2, hmh_pos, hmh_neg, hfib4.left,
    fibFinite_and_fibWord_spec.right.left 3, fibFinite_and_fibWord_spec.right.right 4 (by decide),
    fibWord_not_eventuallyPeriodic_and_balanced.right.left,
    fibWord_not_eventuallyPeriodic_and_balanced.right.right.left,
    fun u hu v hv => fibWord_not_eventuallyPeriodic_and_balanced.right.right.right 4 hu hv,
    by decide, by decide, by decide, hsh10⟩

/-- Shirshov threshold values and concrete `ℓ = 2` existence in `thueMorse` and `thueTernary`. -/
example :
    shirshovThreshold 2 1 3 = 1 ∧
    shirshovThreshold 1 3 2 = 3 ∧
    shirshovThreshold 2 2 2 = 10 ∧
    shirshovThreshold 2 2 3 = 14 ∧
    shirshovThreshold 2 3 2 = 15 ∧
    shirshovThreshold 3 2 2 = 34 ∧
    (∃ v : List Bool, IsInfWordFactor thueMorse v ∧ IsShirshovDivided 2 v) ∧
    (∃ v : List (Fin 3), IsInfWordFactor thueTernary v ∧ IsShirshovDivided 2 v) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    (shirshov_sharpness_and_thue_corollaries.right.right.right.right 2 (by decide)).left,
    (shirshov_sharpness_and_thue_corollaries.right.right.right.right 2 (by decide)).right⟩

/-! ### 2. Axiom hygiene guards for all 30 public declarations -/

/-- info: 'Cslib.Combinatorics.Words.IsWordPeriod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IsWordPeriod

/--
info: 'Cslib.Combinatorics.Words.instDecidableIsWordPeriod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsWordPeriod

/-- info: 'Cslib.Combinatorics.Words.fineWilfExtremalWord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms fineWilfExtremalWord

/--
info: 'Cslib.Combinatorics.Words.fine_wilf_isWordPeriod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fine_wilf_isWordPeriod

/--
info: 'Cslib.Combinatorics.Words.fineWilfExtremalWord_spec_and_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fineWilfExtremalWord_spec_and_iff

/-- info: 'Cslib.Combinatorics.Words.wordSlice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms wordSlice

/-- info: 'Cslib.Combinatorics.Words.IsInfWordFactor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IsInfWordFactor

/-- info: 'Cslib.Combinatorics.Words.wordPow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms wordPow

/--
info: 'Cslib.Combinatorics.Words.thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thueMorse

/--
info: 'Cslib.Combinatorics.Words.thueTernary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thueTernary

/--
info: 'Cslib.Combinatorics.Words.thueMorse_recurrence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thueMorse_recurrence

/--
info: 'Cslib.Combinatorics.Words.prouhet_thueMorse_power_sums' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prouhet_thueMorse_power_sums

/--
info: 'Cslib.Combinatorics.Words.thueMorse_overlapFree_and_cubeFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thueMorse_overlapFree_and_cubeFree

/--
info: 'Cslib.Combinatorics.Words.binary_square_threshold_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binary_square_threshold_four

/--
info: 'Cslib.Combinatorics.Words.thueTernary_surjective_and_squareFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thueTernary_surjective_and_squareFree

/-- info: 'Cslib.Combinatorics.Words.IsEventuallyPeriodic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IsEventuallyPeriodic

/-- info: 'Cslib.Combinatorics.Words.fibFinite' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms fibFinite

/--
info: 'Cslib.Combinatorics.Words.fibWord' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms fibWord

/--
info: 'Cslib.Combinatorics.Words.fibFactors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fibFactors

/--
info: 'Cslib.Combinatorics.Words.morse_hedlund_eventuallyPeriodic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms morse_hedlund_eventuallyPeriodic_iff

/--
info: 'Cslib.Combinatorics.Words.fibFinite_and_fibWord_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fibFinite_and_fibWord_spec

/--
info: 'Cslib.Combinatorics.Words.fibFactors_mem_and_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fibFactors_mem_and_card

/--
info: 'Cslib.Combinatorics.Words.fibWord_not_eventuallyPeriodic_and_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fibWord_not_eventuallyPeriodic_and_balanced

/--
info: 'Cslib.Combinatorics.Words.fibFactors_palindrome_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fibFactors_palindrome_card

/--
info: 'Cslib.Combinatorics.Words.IsShirshovDivided' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsShirshovDivided

/--
info: 'Cslib.Combinatorics.Words.instDecidableIsShirshovDivided' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsShirshovDivided

/--
info: 'Cslib.Combinatorics.Words.shirshovStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shirshovStep

/--
info: 'Cslib.Combinatorics.Words.shirshovThreshold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shirshovThreshold

/--
info: 'Cslib.Combinatorics.Words.shirshov_unavoidability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shirshov_unavoidability

/--
info: 'Cslib.Combinatorics.Words.shirshov_sharpness_and_thue_corollaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shirshov_sharpness_and_thue_corollaries

end CslibFrontierTests.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov
