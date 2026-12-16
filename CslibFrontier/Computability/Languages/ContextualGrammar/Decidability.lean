/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Emptiness and finiteness of contextual languages

[Ehrenfeucht, Păun, and Rozenberg, Section 2.7][EhrenfeuchtPaunRozenberg1997] decide emptiness
and finiteness of contextual languages by simple syntactic criteria.

## Main results

* `Cslib.ContextualGrammar.language_nonempty_iff`: a contextual grammar generates a nonempty
  language iff it has an axiom (Lemma 2.14).
* `Cslib.ContextualGrammar.language_withoutChoice_infinite_iff`: a contextual grammar without
  choice generates an infinite language, in either mode, iff it has an axiom and a nonempty
  context (Lemma 2.15).
* `Cslib.ContextualGrammar.language_internal_infinite_iff`: an internal contextual language
  (with choice) is infinite iff some rule with a nonempty context selects a factor of an axiom
  (Lemma 2.15).
-/

public section

namespace Cslib

namespace ContextualGrammar

variable {T : Type*}

/-- **Lemma 2.14** [EhrenfeuchtPaunRozenberg1997]: the language of a contextual grammar is
nonempty iff the grammar has an axiom. -/
theorem language_nonempty_iff (G : ContextualGrammar T) (m : ContextualMode) :
    (G.language m).Nonempty ↔ G.axioms ≠ [] := by
  constructor
  · rintro ⟨w, a, ha, -⟩
    exact List.ne_nil_of_mem ha
  · intro h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨a, G.mem_language_of_mem_axioms ha⟩

/-- **Lemma 2.15** (`IC`, `EC`) [EhrenfeuchtPaunRozenberg1997]: a contextual grammar without
choice generates an infinite language, in either derivation mode, iff it has an axiom and a
nonempty context. -/
theorem language_withoutChoice_infinite_iff (B : List (List T)) (C : List (WordContext T))
    (m : ContextualMode) :
    ((withoutChoice B C).language m).Infinite ↔
      B ≠ [] ∧ ∃ c ∈ C, c.left ++ c.right ≠ [] := by
  set G := withoutChoice B C with hGdef
  constructor
  · intro hinf
    refine ⟨fun hB => ?_, ?_⟩
    · have : ¬ (G.language m).Nonempty := by
        rw [language_nonempty_iff]
        simpa [hGdef, withoutChoice] using hB
      exact this hinf.nonempty
    · by_contra hcon
      push Not at hcon
      refine hinf ((List.finite_toSet B).subset fun w hw => ?_)
      rcases G.mem_axioms_or_exists_context hw with hax | ⟨r, hr, hne, -⟩
      · exact hax
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
        exact absurd (hcon c hc) hne
  · rintro ⟨hB, c, hc, hne⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hB
    have hr : ContextualRule.unrestricted c ∈ G.rules := List.mem_map_of_mem hc
    have hstep : ∀ u, G.Step m u (c.adjoin u) := by
      intro u
      have hext : G.ExternalStep u (c.adjoin u) := ⟨_, hr, trivial, rfl⟩
      cases m
      exacts [hext, hext.internalStep]
    let f : ℕ → List T := fun n => c.adjoin^[n] a
    have hmem : ∀ n, f n ∈ G.language m := by
      intro n
      induction n with
      | zero => exact G.mem_language_of_mem_axioms ha
      | succ n ih =>
        simp only [f, Function.iterate_succ_apply']
        exact G.mem_language_of_step ih (hstep _)
    have hlen : ∀ n, (f n).length = a.length + n * (c.left ++ c.right).length := by
      intro n
      induction n with
      | zero => simp [f]
      | succ n ih =>
        simp only [f, Function.iterate_succ_apply'] at ih ⊢
        simp only [WordContext.adjoin, List.length_append] at ih ⊢
        rw [ih, Nat.succ_mul]
        omega
    have hpos := List.length_pos_iff.mpr hne
    refine Set.infinite_of_injective_forall_mem (f := f) (fun n k hnk => ?_) hmem
    have := congrArg List.length hnk
    rw [hlen, hlen] at this
    exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

/-- **Lemma 2.15** (internal grammars with choice) [EhrenfeuchtPaunRozenberg1997]: the internal
language of a contextual grammar is infinite iff some rule with a nonempty context selects a
factor of some axiom. -/
theorem language_internal_infinite_iff (G : ContextualGrammar T) :
    (G.language .internal).Infinite ↔ ∃ a ∈ G.axioms, ∃ r ∈ G.rules,
      r.context.left ++ r.context.right ≠ [] ∧ ∃ x ∈ r.selector, x <:+: a := by
  constructor
  · intro hinf
    by_contra hcon
    push Not at hcon
    refine hinf ((List.finite_toSet G.axioms).subset fun w hw => ?_)
    refine G.language_ind (P := fun w => w ∈ G.axioms) (fun a ha => ha) ?_ hw
    intro u v _ hstep hu
    obtain ⟨p, x, s, rfl, r, hr, hx, rfl⟩ := G.internalStep_iff.mp hstep
    by_cases he : r.context.left ++ r.context.right = []
    · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
      simpa [WordContext.adjoin, hl, hr'] using hu
    · exact absurd ⟨p, s, rfl⟩ (hcon _ hu r hr he x hx)
  · rintro ⟨_, ha, r, hr, hne, x, hx, p, s, rfl⟩
    let f : ℕ → List T := fun n => p ++ (List.replicate n r.context.left).flatten ++ x ++
      (List.replicate n r.context.right).flatten ++ s
    have hL : ∀ n, (List.replicate (n + 1) r.context.left).flatten =
        (List.replicate n r.context.left).flatten ++ r.context.left := by
      intro n
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    have hR : ∀ n, (List.replicate (n + 1) r.context.right).flatten =
        r.context.right ++ (List.replicate n r.context.right).flatten := by
      intro n
      rw [List.replicate_succ, List.flatten_cons]
    have hmem : ∀ n, f n ∈ G.language .internal := by
      intro n
      induction n with
      | zero => simpa [f] using G.mem_language_of_mem_axioms ha
      | succ n ih =>
        refine G.mem_language_of_step ih (G.internalStep_iff.mpr
          ⟨p ++ (List.replicate n r.context.left).flatten, x,
            (List.replicate n r.context.right).flatten ++ s, by simp [f], r, hr, hx, ?_⟩)
        simp only [f, hL, hR, WordContext.adjoin, List.append_assoc]
    have hlen : ∀ n,
        (f (n + 1)).length = (f n).length + (r.context.left ++ r.context.right).length := by
      intro n
      simp only [f, hL, hR, List.length_append]
      omega
    have hpos := List.length_pos_iff.mpr hne
    have hmono : StrictMono fun n => (f n).length :=
      strictMono_nat_of_lt_succ fun n => by rw [hlen]; omega
    refine Set.infinite_of_injective_forall_mem (f := f) (fun n k hnk => ?_) hmem
    exact hmono.injective (congrArg List.length hnk)

end ContextualGrammar

end Cslib
