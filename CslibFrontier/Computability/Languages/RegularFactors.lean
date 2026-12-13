/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Mathlib.Computability.DFA
public import CslibFrontier.Init

import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Prefixes, suffixes and infixes of regular languages

Yu [Yu1997, §4.2, Theorem 4.3 (1)–(3)] states that the regular languages are closed under taking
all prefixes, all suffixes and all infixes (factors) of their words.

## Main definitions

* `Language.prefixes L`, `Language.suffixes L`, `Language.infixes L`.

## Main results

* `Language.IsRegular.prefixes`, `Language.IsRegular.suffixes`, `Language.IsRegular.infixes`
  [Yu1997, §4.2, Theorem 4.3 (1)–(3)].

## Implementation notes

Yu realizes each operation by a finite transducer. Here the prefixes are the right quotient of
`L` by all words and the suffixes its left quotient by all words, so regularity follows from the
quotient closure in `RegularLanguage.lean`; the infixes are the suffixes of the prefixes.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.2][Yu1997]
-/

@[expose] public section

namespace Language

variable {α : Type*} {L : Language α}

/-- The prefixes of the words of `L`. -/
def prefixes (L : Language α) : Language α :=
  {x | ∃ y, x ++ y ∈ L}

/-- The suffixes of the words of `L`. -/
def suffixes (L : Language α) : Language α :=
  {y | ∃ x, x ++ y ∈ L}

/-- The infixes (factors) of the words of `L`. -/
def infixes (L : Language α) : Language α :=
  {y | ∃ x z, x ++ y ++ z ∈ L}

@[simp] theorem mem_prefixes {x : List α} : x ∈ L.prefixes ↔ ∃ y, x ++ y ∈ L :=
  Iff.rfl

@[simp] theorem mem_suffixes {y : List α} : y ∈ L.suffixes ↔ ∃ x, x ++ y ∈ L :=
  Iff.rfl

@[simp] theorem mem_infixes {y : List α} : y ∈ L.infixes ↔ ∃ x z, x ++ y ++ z ∈ L :=
  Iff.rfl

theorem infixes_eq_suffixes_prefixes (L : Language α) : L.infixes = L.prefixes.suffixes := by
  ext y
  simp only [mem_infixes, mem_suffixes, mem_prefixes]

/-- **Prefix closure** [Yu1997, §4.2, Theorem 4.3 (1)]. -/
theorem IsRegular.prefixes (h : L.IsRegular) : L.prefixes.IsRegular := by
  have e : L.prefixes = ({x | ∃ y ∈ (⊤ : Language α), x ++ y ∈ L} : Language α) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, trivial, hy⟩, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩
  rw [e]
  exact Cslib.Language.IsRegular.rightQuotient ⊤ h

/-- **Suffix closure** [Yu1997, §4.2, Theorem 4.3 (2)]. -/
theorem IsRegular.suffixes (h : L.IsRegular) : L.suffixes.IsRegular := by
  have e : L.suffixes = ({y | ∃ x ∈ (⊤ : Language α), x ++ y ∈ L} : Language α) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x, trivial, hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩
  rw [e]
  exact Cslib.Language.IsRegular.leftQuotient ⊤ h

/-- **Infix closure** [Yu1997, §4.2, Theorem 4.3 (3)]. -/
theorem IsRegular.infixes (h : L.IsRegular) : L.infixes.IsRegular := by
  rw [infixes_eq_suffixes_prefixes]
  exact h.prefixes.suffixes

end Language

end
