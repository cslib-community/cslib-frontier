/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
import Mathlib.Data.Set.Finite.Basic

/-!
# Boolean operations and concatenation of external contextual languages with choice

Two entries of the `ECC` column of the closure table of
[Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3, Figure 2][EhrenfeuchtPaunRozenberg1997],
derived from the EBS characterization (Lemma 2.1).

## Main results

* `Cslib.IsContextualLanguage.external_add`: `ECC` is closed under union.
* `Cslib.Language.not_isContextualLanguage_external_mul`: `ECC` is not closed under
  concatenation: `ab⁺` and `{a}` are in `ECC`, but `ab⁺a` is not.
* `Cslib.Language.not_isContextualLanguage_external_inf`: `ECC` is not closed under
  intersection: `ab⁺ ∪ ab⁺a` and its mirror image are in `ECC`, their intersection `ab⁺a` is not.
* `Cslib.Language.not_isContextualLanguage_external_compl`: `ECC` is not closed under
  complement: the complement of `ab⁺a` is in `ECC`.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- The EBS property is preserved by union. -/
theorem HasExternalBoundedStep.add {L₁ L₂ : _root_.Language T} (h₁ : HasExternalBoundedStep L₁)
    (h₂ : HasExternalBoundedStep L₂) : HasExternalBoundedStep (L₁ + L₂) := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  refine ⟨max p₁ p₂, fun x hx hlen => ?_⟩
  rcases (_root_.Language.mem_add _ _ _).mp hx with hx | hx
  · obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp₁ _ hx (by omega)
    exact ⟨y, (_root_.Language.mem_add _ _ _).mpr (.inl hy), u, v, rfl, hpos, by omega⟩
  · obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp₂ _ hx (by omega)
    exact ⟨y, (_root_.Language.mem_add _ _ _).mpr (.inr hy), u, v, rfl, hpos, by omega⟩

/-- **Theorem 2.3, Figure 2** (union, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over a finite
alphabet, external contextual languages with arbitrary choice are closed under union. -/
theorem IsContextualLanguage.external_add [Finite T] {L₁ L₂ : _root_.Language T}
    (h₁ : IsContextualLanguage .external (fun _ => True) L₁)
    (h₂ : IsContextualLanguage .external (fun _ => True) L₂) :
    IsContextualLanguage .external (fun _ => True) (L₁ + L₂) :=
  isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    (h₁.hasExternalBoundedStep.add h₂.hasExternalBoundedStep)

namespace Language

/-- `ab⁺`. -/
def abPlus (a b : T) : _root_.Language T := {w | ∃ n, w = a :: List.replicate (n + 1) b}

theorem hasExternalBoundedStep_abPlus (a b : T) : HasExternalBoundedStep (abPlus a b) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨n, rfl⟩ hlen
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hlen; omega⟩
  exact ⟨_, ⟨n, rfl⟩, [], [b], by simp [List.replicate_succ' (n := n + 1)], by simp, by simp⟩

theorem abPlus_mul_singleton (a b : T) : abPlus a b * {[a]} = abPlusA a b := by
  ext w
  simp only [abPlus, abPlusA]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, _, hy, rfl⟩
    rw [show _ = [a] from hy]
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, [a], rfl, rfl⟩

/-- **Theorem 2.3, Figure 2** (concatenation, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over a
finite alphabet with letters `a ≠ b`, the languages `ab⁺` and `{a}` are external contextual
languages with choice, but their concatenation `ab⁺a` is not. -/
theorem not_isContextualLanguage_external_mul [Finite T] {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (fun _ => True) (abPlus a b) ∧
      IsContextualLanguage .external (fun _ => True) ({[a]} : _root_.Language T) ∧
      ¬ IsContextualLanguage .external (fun _ => True) (abPlus a b * {[a]}) := by
  refine ⟨isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    (hasExternalBoundedStep_abPlus a b), IsContextualLanguage.of_finite ?_, ?_⟩
  · exact Set.finite_singleton _
  · rw [abPlus_mul_singleton]
    exact not_isContextualLanguage_external_abPlusA hab

/-- The complement of `ab⁺a` has the EBS property with constant `1`: drop the last letter, or,
if that gives a word of `ab⁺a`, drop the first letter instead. -/
theorem hasExternalBoundedStep_compl_abPlusA {a b : T} (hab : a ≠ b) :
    HasExternalBoundedStep (abPlusA a b)ᶜ := by
  refine ⟨1, fun x _ hlen => ?_⟩
  obtain ⟨x', d, rfl⟩ : ∃ x' d, x = x' ++ [d] := by
    rcases List.eq_nil_or_concat x with rfl | ⟨x', d, rfl⟩
    · simp at hlen
    · exact ⟨x', d, List.concat_eq_append ..⟩
  by_cases hx' : x' ∈ abPlusA a b
  · obtain ⟨n, rfl⟩ := hx'
    refine ⟨List.replicate (n + 1) b ++ [a] ++ [d], ?_, [a], [], by simp, by simp, by simp⟩
    rintro ⟨m, hm⟩
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hm
    exact hab hm.1.symm
  · exact ⟨x', hx', [], [d], by simp, by simp, by simp⟩

/-- **Theorem 2.3, Figure 2** (complement, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over a finite
alphabet with letters `a ≠ b`, the complement of `ab⁺a` is an external contextual language with
choice, but its complement `ab⁺a` is not. -/
theorem not_isContextualLanguage_external_compl [Finite T] {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (fun _ => True) (abPlusA a b)ᶜ ∧
      ¬ IsContextualLanguage .external (fun _ => True) (abPlusA a b)ᶜᶜ := by
  refine ⟨isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    (hasExternalBoundedStep_compl_abPlusA hab), ?_⟩
  rw [compl_compl]
  exact not_isContextualLanguage_external_abPlusA hab

/-- `ab⁺ ∪ ab⁺a` has the EBS property with constant `2`: drop the last letter. -/
theorem hasExternalBoundedStep_abPlus_add_abPlusA (a b : T) :
    HasExternalBoundedStep (abPlus a b + abPlusA a b) := by
  refine ⟨2, ?_⟩
  rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩) hlen
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hlen; omega⟩
    exact ⟨_, Or.inl ⟨n, rfl⟩, [], [b], by simp [List.replicate_succ' (n := n + 1)], by simp,
      by simp⟩
  · exact ⟨_, Or.inl ⟨n, rfl⟩, [], [a], by simp, by simp, by simp⟩

/-- `(ab⁺ ∪ ab⁺a) ∩ (ab⁺ ∪ ab⁺a)ᴿ = ab⁺a` for `a ≠ b`. -/
theorem abPlus_add_abPlusA_inf_reverse {a b : T} (hab : a ≠ b) :
    (abPlus a b + abPlusA a b) ⊓ (abPlus a b + abPlusA a b).reverse = abPlusA a b := by
  have hrevA : ∀ w ∈ abPlusA a b, w.reverse ∈ abPlusA a b := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp [List.reverse_replicate]⟩
  ext w
  constructor
  · rintro ⟨hw | hw, hwr⟩
    · exfalso
      obtain ⟨n, rfl⟩ := hw
      change (a :: List.replicate (n + 1) b).reverse ∈ abPlus a b + abPlusA a b at hwr
      rw [List.reverse_cons, List.reverse_replicate, List.replicate_succ, List.cons_append]
        at hwr
      rcases hwr with ⟨m, hm⟩ | ⟨m, hm⟩ <;> exact hab (List.head_eq_of_cons_eq hm).symm
    · exact hw
  · intro hw
    exact ⟨Or.inr hw, Or.inr (hrevA w hw)⟩

/-- **Theorem 2.3, Figure 2** (intersection, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over a
finite alphabet with letters `a ≠ b`, `ab⁺ ∪ ab⁺a` and its mirror image `b⁺a ∪ ab⁺a` are
external contextual languages with choice, but their intersection `ab⁺a` is not. -/
theorem not_isContextualLanguage_external_inf [Finite T] {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (fun _ => True) (abPlus a b + abPlusA a b) ∧
      IsContextualLanguage .external (fun _ => True) (abPlus a b + abPlusA a b).reverse ∧
      ¬ IsContextualLanguage .external (fun _ => True)
        ((abPlus a b + abPlusA a b) ⊓ (abPlus a b + abPlusA a b).reverse) := by
  have h₁ := isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    (hasExternalBoundedStep_abPlus_add_abPlusA a b)
  refine ⟨h₁, h₁.reverse fun _ _ => trivial, ?_⟩
  rw [abPlus_add_abPlusA_inf_reverse hab]
  exact not_isContextualLanguage_external_abPlusA hab

end Language

end Cslib
