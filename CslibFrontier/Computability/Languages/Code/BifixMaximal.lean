/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Computability.Languages.Code.KraftMaximal

/-!
# Maximal bifix codes

Within a class `𝓛` of codes, a code is `𝓛`-maximal when no nonempty word can be added to it
without leaving `𝓛`. This file adds maximal suffix codes and maximal bifix (biprefix) codes
next to the maximal prefix codes and maximal codes of `KraftMaximal`, and proves the following
results of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §10]:

* Lemma 10.1 for the inclusions `𝓛_b ⊆ 𝓛_p`, `𝓛_b ⊆ 𝓛_s` and `𝓛_b ⊆ 𝓛_code`: a bifix code
  that is maximal as a prefix code, as a suffix code or as a code is a maximal bifix code
  (`IsMaximalPrefixCode.isMaximalBifixCode`, `IsMaximalSuffixCode.isMaximalBifixCode`,
  `IsMaximalCode.isMaximalBifixCode`); in particular (d3) ⇒ (d1) of Theorem 10.1 holds without
  the thinness hypothesis.
* Theorem 10.3(j): a maximal bifix code is a maximal prefix code or a maximal suffix code
  (`IsMaximalBifixCode.isMaximalPrefixCode_or_isMaximalSuffixCode`). If a nonempty word `u`
  can be added keeping prefix-freeness and a nonempty word `v` keeping suffix-freeness, then
  `u v` can be added keeping both.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

/-- A suffix-free code `C` (not containing `[]`) is *maximal as a suffix code* if no nonempty
word outside `C` can be added while preserving suffix-freeness. -/
def IsMaximalSuffixCode (C : Set (List α)) : Prop :=
  IsSuffixFree C ∧ [] ∉ C ∧ ∀ w ∉ C, w ≠ [] → ¬IsSuffixFree (insert w C)

/-- A bifix (biprefix) code `C` (not containing `[]`) is *maximal as a bifix code* if no
nonempty word outside `C` can be added while preserving both prefix- and suffix-freeness. -/
def IsMaximalBifixCode (C : Set (List α)) : Prop :=
  IsBiprefix C ∧ [] ∉ C ∧ ∀ w ∉ C, w ≠ [] → ¬IsBiprefix (insert w C)

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A bifix code which is a maximal prefix code
is a maximal bifix code. -/
theorem IsMaximalPrefixCode.isMaximalBifixCode {C : Set (List α)} (h : IsMaximalPrefixCode C)
    (hs : IsSuffixFree C) : IsMaximalBifixCode C :=
  ⟨⟨h.1, hs⟩, h.2.1, fun w hw hne hb => h.2.2 w hw hne hb.1⟩

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A bifix code which is a maximal suffix code
is a maximal bifix code. -/
theorem IsMaximalSuffixCode.isMaximalBifixCode {C : Set (List α)} (h : IsMaximalSuffixCode C)
    (hp : IsPrefixFree C) : IsMaximalBifixCode C :=
  ⟨⟨hp, h.1⟩, h.2.1, fun w hw hne hb => h.2.2 w hw hne hb.2⟩

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A bifix code which is a maximal code is a
maximal bifix code. -/
theorem IsMaximalCode.isMaximalBifixCode {C : Set (List α)} (h : IsMaximalCode C)
    (hb : IsBiprefix C) : IsMaximalBifixCode C :=
  ⟨hb, h.1.epsilon_notMem, fun w hw hne hb' =>
    h.2 w hw (hb'.1.isUniquelyDecodable (by
      rintro (h0 | h0)
      exacts [hne h0.symm, h.1.epsilon_notMem h0]))⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.1 (d3) ⇒ (d1)]** A code that is both a maximal
prefix code and a maximal suffix code is a maximal bifix code. -/
theorem IsMaximalPrefixCode.isMaximalBifixCode_of_isMaximalSuffixCode {C : Set (List α)}
    (hp : IsMaximalPrefixCode C) (hs : IsMaximalSuffixCode C) : IsMaximalBifixCode C :=
  hp.isMaximalBifixCode hs.1

/-- If `u` can be added to the prefix code `C`, then so can every extension `u ++ v`. -/
theorem IsPrefixFree.insert_append {C : Set (List α)} {u : List α} (v : List α)
    (hu : IsPrefixFree (insert u C)) (huC : u ∉ C) : IsPrefixFree (insert (u ++ v) C) := by
  have hC : IsPrefixFree C := fun x hx y hy => hu x (Or.inr hx) y (Or.inr hy)
  rintro x (rfl | hx) y (rfl | hy) hxy
  · rfl
  · exact absurd (hu u (Or.inl rfl) y (Or.inr hy)
      ((List.prefix_append u v).trans hxy) ▸ hy) huC
  · rcases List.prefix_or_prefix_of_prefix hxy (List.prefix_append u v) with h | h
    · exact absurd (hu x (Or.inr hx) u (Or.inl rfl) h ▸ hx) huC
    · exact absurd ((hu u (Or.inl rfl) x (Or.inr hx) h).symm ▸ hx) huC
  · exact hC x hx y hy hxy

/-- If `v` can be added to the suffix code `C`, then so can every extension `u ++ v`. -/
theorem IsSuffixFree.insert_append {C : Set (List α)} {v : List α} (u : List α)
    (hv : IsSuffixFree (insert v C)) (hvC : v ∉ C) : IsSuffixFree (insert (u ++ v) C) := by
  have hC : IsSuffixFree C := fun x hx y hy => hv x (Or.inr hx) y (Or.inr hy)
  rintro x (rfl | hx) y (rfl | hy) hxy
  · rfl
  · exact absurd (hv v (Or.inl rfl) y (Or.inr hy)
      ((List.suffix_append u v).trans hxy) ▸ hy) hvC
  · rcases List.suffix_or_suffix_of_suffix hxy (List.suffix_append u v) with h | h
    · exact absurd (hv x (Or.inr hx) v (Or.inl rfl) h ▸ hx) hvC
    · exact absurd ((hv v (Or.inl rfl) x (Or.inr hx) h).symm ▸ hx) hvC
  · exact hC x hx y hy hxy

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(j)]** A maximal bifix code is a maximal prefix
code or a maximal suffix code. -/
theorem IsMaximalBifixCode.isMaximalPrefixCode_or_isMaximalSuffixCode {C : Set (List α)}
    (h : IsMaximalBifixCode C) : IsMaximalPrefixCode C ∨ IsMaximalSuffixCode C := by
  obtain ⟨⟨hp, hs⟩, hnil, hmax⟩ := h
  by_contra hcon
  simp only [not_or, IsMaximalPrefixCode, IsMaximalSuffixCode, hp, hs, hnil, not_false_eq_true,
    true_and, not_forall, not_not] at hcon
  obtain ⟨⟨u, huC, hu0, hu⟩, ⟨v, hvC, -, hv⟩⟩ := hcon
  refine hmax (u ++ v) (fun huv => huC ?_) (by simp [hu0])
    ⟨IsPrefixFree.insert_append v hu huC, IsSuffixFree.insert_append u hv hvC⟩
  rwa [hu u (Or.inl rfl) (u ++ v) (Or.inr huv) (List.prefix_append u v)]

end Cslib.Language
