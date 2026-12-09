/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.Data.BitString.List.Parity)

import CslibFrontier.Foundations.Data.BitString.List.Parity

/-! # Unit tests for `Cslib.BitString.WordParity`

Concrete behavioral, definitional, `@[simp]`, and boundary witnesses for all six public
declarations in `CslibFrontier.Foundations.Data.BitString.List.Parity`, checked as an ordinary
`module` client without `import all`, together with standard-axiom guards.
-/

namespace CslibFrontierTests.Foundations.Data.BitString.List.Parity

open Cslib Cslib.BitString.WordParity

-- 1. Definitional `rfl` evaluation and unfolding contracts across the `module` boundary.
example : bitListParity [] = false := rfl
example : bitListParity [true] = true := rfl
example : bitListParity [false, true] = true := rfl
example : bitListParity [true, false, true] = false := rfl
example : bitListParity ([] ++ [true]) = true := rfl
example (b : Bool) (w : List Bool) : bitListParity (b :: w) = (b ^^ bitListParity w) := rfl

example (w : List Bool) : bitListParity w = w.foldl Bool.xor false := by
  simp only [bitListParity, List.foldr_eq_foldl]

-- 2. `@[simp]` normalization of empty, cons, and padded unit words.
example : bitListParity [] = false := by simp
example (w : List Bool) : bitListParity (false :: w) = bitListParity w := by simp
example (w : List Bool) : bitListParity (true :: true :: w) = bitListParity w := by simp

example (k : ℕ) : bitListParity (List.replicate k false ++ [true]) = true := by
  induction k with
  | zero => rfl
  | succ _ ih => simpa [List.replicate_succ] using ih

-- 3. `bitListParity_eq_sum`: concrete lists of lengths 0 and 3.
example : bitListParity [] = ([] : List Bool).sum ∧ ([] : List Bool).sum = false := by
  rw [← bitListParity_eq_sum]
  exact ⟨rfl, rfl⟩

example : bitListParity [true, false, true] = ([true, false, true] : List Bool).sum ∧
    ([true, false, true] : List Bool).sum = false := by
  rw [← bitListParity_eq_sum]
  exact ⟨rfl, rfl⟩

example : bitListParity [true, true, true] = ([true, true, true] : List Bool).sum ∧
    ([true, true, true] : List Bool).sum = true := by
  rw [← bitListParity_eq_sum]
  exact ⟨rfl, rfl⟩

-- 4. `bitListParity_ofFn`: boundary `Fin 0` and concrete `Fin 3` bit strings.
example : bitListParity (List.ofFn (Fin.elim0 : Fin 0 → Bool)) = false := by
  rw [bitListParity_ofFn]
  decide

example : parityOn Finset.univ (fun i : Fin 3 => [true, false, true][i]) = false := by
  rw [← bitListParity_ofFn]
  rfl

example : parityOn Finset.univ (fun i : Fin 3 => [true, true, true][i]) = true := by
  rw [← bitListParity_ofFn]
  rfl

-- 5. `foldl_xor_finsetSort_eq_sum`: empty set and `{0, 2, 5}` boundary witnesses.
example : ((∅ : Finset ℕ).sort (· ≤ ·)).foldl (fun acc y => acc ^^ decide (y % 2 = 0)) false =
    false := by
  rw [foldl_xor_finsetSort_eq_sum]
  decide

example :
    (({0, 2, 5} : Finset ℕ).sort (· ≤ ·)).foldl (fun acc y => acc ^^ decide (y < 5)) false =
      false := by
  rw [foldl_xor_finsetSort_eq_sum]
  decide

example :
    (({0, 2, 5} : Finset ℕ).sort (· ≤ ·)).foldl (fun acc y => acc ^^ decide (y % 2 = 1)) false =
      true := by
  rw [foldl_xor_finsetSort_eq_sum]
  decide

/-! ### Standard-axiom guards -/

/--
info: 'Cslib.BitString.WordParity.bitListParity' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms bitListParity

/--
info: 'Cslib.BitString.WordParity.bitListParity_nil' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms bitListParity_nil

/--
info: 'Cslib.BitString.WordParity.bitListParity_cons' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms bitListParity_cons

/--
info: 'Cslib.BitString.WordParity.bitListParity_eq_sum' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms bitListParity_eq_sum

/--
info: 'Cslib.BitString.WordParity.bitListParity_ofFn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bitListParity_ofFn

/--
info: 'Cslib.BitString.WordParity.foldl_xor_finsetSort_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms foldl_xor_finsetSort_eq_sum

end CslibFrontierTests.Foundations.Data.BitString.List.Parity
