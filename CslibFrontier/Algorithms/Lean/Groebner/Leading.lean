/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Groebner.Remainder
import Mathlib.Data.List.MinMax

/-!
# Lexicographic leading terms of sparse rational polynomials

This original library algorithm compares powers starting with variable zero.
It searches the support after cancellation, so a zero polynomial contributes no
head while a nonzero constant contributes the all-zero exponent.

## Main results

* `leading?_eq` identifies both fields of the returned term with Mathlib's
  lexicographic degree and leading coefficient.
* `mem_leadingPowers_iff` supplies the input condition of `findReducible?_spec`
  directly from a list of sparse divisors.
-/

public section

namespace Cslib.Algorithms.Lean.Groebner

open MonomialOrder

variable {n : ℕ}

/-- Decide the existing lexicographic relation by searching the finite coordinates. -/
private local instance : DecidableLT (Lex (Exponent n)) := fun a b =>
  inferInstanceAs (Decidable (∃ i, (∀ j, j < i → ofLex a j = ofLex b j) ∧ ofLex a i < ofLex b i))

/-- Return the largest surviving term in lexicographic order, or none for zero. -/
def leading? (ts : List (Term n)) : Option (Term n) :=
  ((support ts).argmax toLex).map fun a => ⟨a, coefficient a ts⟩

/-- The selected term has exactly the lexicographic degree and leading coefficient. -/
theorem leading?_eq (ts : List (Term n)) :
    leading? ts = if denote ts = 0 then none else
      some ⟨lex.degree (denote ts), lex.leadingCoeff (denote ts)⟩ := by
  unfold leading?
  cases hm : (support ts).argmax toLex with
  | none =>
    have hz : denote ts = 0 := by
      by_contra hn
      have h := (mem_support_iff _ ts).mpr ((lex.degree_mem_support_iff _).mpr hn)
      rw [List.argmax_eq_none.mp hm] at h
      exact List.not_mem_nil h
    simp [hz]
  | some a =>
    have ha := (mem_support_iff (Finsupp.equivFunOnFinite.symm a) ts).mp
      (List.argmax_mem hm)
    have hn : denote ts ≠ 0 := by
      intro hz
      simp [hz] at ha
    have hd := (mem_support_iff _ ts).mpr ((lex.degree_mem_support_iff _).mpr hn)
    have hmax := List.not_lt_of_mem_argmax hd hm
    have he : Finsupp.equivFunOnFinite.symm a = lex.degree (denote ts) := by
      apply lex.toSyn.injective
      exact le_antisymm (lex.le_degree ha) (le_of_not_gt hmax)
    have he' : a = ⇑(lex.degree (denote ts)) := congrArg DFunLike.coe he
    simp only [he', Option.map_some, coefficient_eq, hn, ↓reduceIte]
    rfl

/-- Compute the leading powers for a remainder check, skipping zero divisors. -/
def leadingPowers (gs : List (List (Term n))) : List (Exponent n) :=
  gs.filterMap fun g => (leading? g).map Term.powers

/-- The computed list includes exactly the heads of the nonzero input polynomials. -/
theorem mem_leadingPowers_iff (gs : List (List (Term n))) (b : Exponent n) :
    b ∈ leadingPowers gs ↔
      ∃ g ∈ (gs.map denote).toFinset, g ≠ 0 ∧ ⇑(lex.degree g) = b := by
  simp only [leadingPowers, List.mem_filterMap, leading?_eq, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨ts, ht, h⟩
    split at h
    · contradiction
    · exact ⟨_, ⟨ts, ht, rfl⟩, by assumption, Option.some.inj h⟩
  · rintro ⟨_, ⟨ts, ht, rfl⟩, hn, rfl⟩
    exact ⟨ts, ht, by simp [hn]⟩

end Cslib.Algorithms.Lean.Groebner
