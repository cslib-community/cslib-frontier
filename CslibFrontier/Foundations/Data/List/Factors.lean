/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Infix.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.List.Infix

/-!
# Contiguous factors of a finite word

This module provides the shared enumeration `List.factorList` and finite set `List.factors` of all
contiguous factors (`List.IsInfix`, `<:+:`) of a list, used across palindromic factor counting
(`CslibFrontier.Foundations.Data.List.Palindrome`), approximate pattern matching
(`CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching`), and suffix/factor automata
(`CslibFrontier.Algorithms.Lean.SuffixAutomaton.Basic`).

## Main definitions

* `List.factorList`: list enumerating all contiguous factors of `w` via
  `w.tails.flatMap List.inits`.
* `List.factors`: `Finset (List α)` of all distinct contiguous factors of `w`.

## Main results

* `List.mem_factorList`: `u ∈ w.factorList ↔ u <:+: w`.
* `List.mem_factors`: `u ∈ w.factors ↔ u <:+: w`.
* `List.append_singleton_isSuffix_iff`: `u ++ [a] <:+ t ++ [c] ↔ u <:+ t ∧ a = c`.
-/

public section

namespace List

variable {α : Type*}

/-- List of all contiguous factors (`List.IsInfix`) of `w`, generated as prefixes of suffixes. -/
@[expose] def factorList (w : List α) : List (List α) :=
  w.tails.flatMap inits

@[simp]
theorem mem_factorList {u w : List α} : u ∈ w.factorList ↔ u <:+: w := by
  simp only [factorList, mem_flatMap, mem_tails, mem_inits, infix_iff_prefix_suffix, and_comm]

theorem nil_mem_factorList (w : List α) : [] ∈ w.factorList :=
  mem_factorList.mpr nil_infix

/-- Finite set of all distinct contiguous factors (`List.IsInfix`) of `w`. -/
@[expose] def factors [DecidableEq α] (w : List α) : Finset (List α) :=
  w.factorList.toFinset

@[simp]
theorem mem_factors [DecidableEq α] {u w : List α} : u ∈ w.factors ↔ u <:+: w := by
  simp only [factors, mem_toFinset, mem_factorList]

/-- Appending a single element preserves suffixes iff the base lists are suffixes and the appended
elements agree. -/
theorem append_singleton_isSuffix_iff {u t : List α} {a c : α} :
    u ++ [a] <:+ t ++ [c] ↔ u <:+ t ∧ a = c := by
  simp only [← reverse_prefix, reverse_append, reverse_singleton, singleton_append,
    cons_prefix_cons, and_comm]

end List
