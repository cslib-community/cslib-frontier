/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Contextual languages under intersection with regular languages

By [Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3, Figure 2][EhrenfeuchtPaunRozenberg1997],
none of the families `IC`, `EC`, `ICC`, `ECC` is closed under intersection with regular
languages. Over a finite alphabet the language of all words is generated without choice in
either mode, so it suffices to exhibit regular languages outside each family.

## Main results

* `Cslib.ContextualGrammar.isContextualLanguage_withoutChoice_top`: `V*` is in `IC` and `EC`.
* `Cslib.Language.not_isContextualLanguage_withoutChoice_inf_isRegular`: `IC` and `EC` are not
  closed under intersection with regular languages (witness `a⁺ ∪ b⁺`).
* `Cslib.Language.not_isContextualLanguage_external_inf_isRegular`: neither is `ECC`
  (witness `ab⁺a`).
-/

public section

namespace Cslib

variable {T : Type*}

namespace ContextualGrammar

/-- Over a finite alphabet, the language of all words is a contextual language without choice in
either derivation mode: start from the empty word and adjoin one letter on the left at a time. -/
theorem isContextualLanguage_withoutChoice_top [Finite T] (m : ContextualMode) :
    IsContextualLanguage m (· = ⊤) (⊤ : _root_.Language T) := by
  classical
  have := Fintype.ofFinite T
  let G := withoutChoice [[]] ((Finset.univ : Finset T).toList.map fun x => ⟨[x], []⟩)
  refine ⟨G, hasSelectorFamily_withoutChoice _ _,
    Language.ext fun w => ⟨fun _ => trivial, fun hw => ?_⟩⟩
  clear hw
  refine ⟨[], List.mem_singleton_self _, ?_⟩
  induction w with
  | nil => exact .refl
  | cons x w ih =>
    refine ih.tail ?_
    have hr : ContextualRule.unrestricted ⟨[x], []⟩ ∈ G.rules :=
      List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ x)))
    have hext : G.ExternalStep w (x :: w) :=
      ⟨_, hr, trivial, by simp [ContextualRule.unrestricted, WordContext.adjoin]⟩
    cases m
    exacts [hext, hext.internalStep]

end ContextualGrammar

namespace Language

theorem isRegular_abPlusA (a b : T) : (abPlusA a b).IsRegular := by
  have : abPlusA a b = {[a]} * (positivePower b * {[a]}) := by
    ext w
    simp only [abPlusA, positivePower, _root_.Language.mem_mul]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨[a], rfl, _, ⟨_, ⟨n, rfl⟩, [a], rfl, rfl⟩, rfl⟩
    · rintro ⟨_, hx, _, ⟨_, ⟨n, rfl⟩, _, hz, rfl⟩, rfl⟩
      rw [show _ = [a] from hx, show _ = [a] from hz]
      exact ⟨n, rfl⟩
  rw [this]
  exact IsRegular.mul (IsRegular.char a) (IsRegular.mul (isRegular_positivePower b)
    (IsRegular.char a))

/-- **Theorem 2.3, Figure 2** (intersection with regular sets, `IC`, `EC`)
[EhrenfeuchtPaunRozenberg1997]: over a finite alphabet with letters `a ≠ b`, in either mode,
`V*` is a contextual language without choice and `a⁺ ∪ b⁺` is regular, but their intersection is
not a contextual language without choice. -/
theorem not_isContextualLanguage_withoutChoice_inf_isRegular [Finite T] (m : ContextualMode)
    {a b : T} (hab : a ≠ b) :
    IsContextualLanguage m (· = ⊤) (⊤ : _root_.Language T) ∧
      (positivePower a + positivePower b).IsRegular ∧
      ¬ IsContextualLanguage m (· = ⊤) (⊤ ⊓ (positivePower a + positivePower b)) := by
  refine ⟨ContextualGrammar.isContextualLanguage_withoutChoice_top m,
    (isRegular_positivePower a).add (isRegular_positivePower b), ?_⟩
  rw [top_inf_eq]
  exact not_isContextualLanguage_withoutChoice_positivePower_add hab m

/-- **Theorem 2.3, Figure 2** (intersection with regular sets, `ECC`)
[EhrenfeuchtPaunRozenberg1997]: over a finite alphabet with letters `a ≠ b`, `V*` is an external
contextual language (even without choice) and `ab⁺a` is regular, but their intersection is not
an external contextual language with any choice. -/
theorem not_isContextualLanguage_external_inf_isRegular [Finite T] {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (· = ⊤) (⊤ : _root_.Language T) ∧ (abPlusA a b).IsRegular ∧
      ∀ F : _root_.Language T → Prop,
        ¬ IsContextualLanguage .external F (⊤ ⊓ abPlusA a b) := by
  refine ⟨ContextualGrammar.isContextualLanguage_withoutChoice_top .external,
    isRegular_abPlusA a b, fun F => ?_⟩
  rw [top_inf_eq]
  exact not_isContextualLanguage_external_abPlusA hab

end Language

end Cslib
