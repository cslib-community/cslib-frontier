/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The mix property of contextual languages without choice

A language `L` has the *mix property* [Ehrenfeucht, Păun, and Rozenberg, Section 2.4]
[EhrenfeuchtPaunRozenberg1997] if there is a constant `p` such that whenever some word of `L` has
more than `p` occurrences of `a` and some word of `L` has more than `p` occurrences of `b`, then
`L` contains, for each `n`, a word with at least `n` occurrences of both `a` and `b`.

## Main results

* `Cslib.IsContextualLanguage.hasMixProperty`: every contextual language without choice, in
  either mode, has the mix property (Lemma 2.3).
* `Cslib.Language.not_hasMixProperty_plusUnion`: `a⁺ ∪ b⁺` lacks the mix property, which gives
  Corollary 2.3 again.
* `Cslib.Language.not_isContextualLanguage_internal_withoutChoice_mul`: `IC` is not closed under
  concatenation (`a⁺ · b⁺`), using the same counting argument.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- The *mix property* of a language. -/
def HasMixProperty [DecidableEq T] (L : _root_.Language T) : Prop :=
  ∃ p : ℕ, ∀ a b : T, ∀ x ∈ L, ∀ y ∈ L, p < x.count a → p < y.count b →
    ∀ n, ∃ z ∈ L, n ≤ z.count a ∧ n ≤ z.count b

namespace ContextualGrammar

variable [DecidableEq T]

private theorem count_adjoin (c : WordContext T) (a : T) (x : List T) :
    (c.adjoin x).count a = x.count a + (c.left ++ c.right).count a := by
  simp only [WordContext.adjoin, List.count_append]
  omega

/-- A generated word with more occurrences of `a` than the total length of the axioms was
derived using a context containing `a`. -/
theorem count_le_or_exists_context (G : ContextualGrammar T) {m : ContextualMode} (a : T)
    {w : List T} (hw : w ∈ G.language m) :
    w.count a ≤ (G.axioms.map List.length).sum ∨
      ∃ r ∈ G.rules, a ∈ r.context.left ++ r.context.right := by
  refine G.language_ind (P := fun w => w.count a ≤ (G.axioms.map List.length).sum ∨
      ∃ r ∈ G.rules, a ∈ r.context.left ++ r.context.right) ?_ ?_ hw
  · intro x hx
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hx)
    exact .inl ((List.count_le_length).trans this)
  · intro u v _ hstep ih
    have key : ∀ r ∈ G.rules, ∀ p x s, u = p ++ x ++ s → v = p ++ r.context.adjoin x ++ s →
        (v.count a ≤ (G.axioms.map List.length).sum ∨
          ∃ r ∈ G.rules, a ∈ r.context.left ++ r.context.right) := by
      intro r hr p x s hu hv
      by_cases ha : a ∈ r.context.left ++ r.context.right
      · exact .inr ⟨r, hr, ha⟩
      · rcases ih with ih | ih
        · left
          have h0 := List.count_eq_zero.mpr ha
          rw [hv]
          rw [hu] at ih
          simp only [List.count_append, count_adjoin] at ih h0 ⊢
          omega
        · exact .inr ih
    cases m with
    | external =>
      obtain ⟨r, hr, -, rfl⟩ := hstep
      exact key r hr [] u [] (by simp) (by simp)
    | internal =>
      obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := G.internalStep_iff.mp hstep
      exact key r hr p x s rfl rfl

end ContextualGrammar

/-- **Lemma 2.3** [EhrenfeuchtPaunRozenberg1997]: every contextual language without choice
(`EC ∪ IC`) has the mix property. -/
theorem IsContextualLanguage.hasMixProperty [DecidableEq T] {m : ContextualMode}
    {L : _root_.Language T} (hL : IsContextualLanguage m (· = ⊤) L) : HasMixProperty L := by
  obtain ⟨G, hG, rfl⟩ := hL
  refine ⟨(G.axioms.map List.length).sum, fun a b x hx y hy hxa hyb n => ?_⟩
  obtain ⟨ra, hra, ha⟩ := (G.count_le_or_exists_context a hx).resolve_left (by omega)
  obtain ⟨rb, hrb, hb⟩ := (G.count_le_or_exists_context b hy).resolve_left (by omega)
  have hstep : ∀ r ∈ G.rules, ∀ u, G.Step m u (r.context.adjoin u) := by
    intro r hr u
    have hext : G.ExternalStep u (r.context.adjoin u) := ⟨r, hr, by rw [hG r hr]; trivial, rfl⟩
    cases m
    exacts [hext, hext.internalStep]
  have hca := List.count_pos_iff.mpr ha
  have hcb := List.count_pos_iff.mpr hb
  induction n with
  | zero => exact ⟨x, hx, Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨z, hz, h1, h2⟩ := ih
    refine ⟨rb.context.adjoin (ra.context.adjoin z),
      G.mem_language_of_step (G.mem_language_of_step hz (hstep ra hra z)) (hstep rb hrb _), ?_, ?_⟩
    · simp only [ContextualGrammar.count_adjoin]
      omega
    · simp only [ContextualGrammar.count_adjoin]
      omega

namespace Language

/-- **Theorem 2.3, Figure 2** (concatenation, `IC`) [EhrenfeuchtPaunRozenberg1997]: for
`a ≠ b`, `a⁺` and `b⁺` are internal contextual languages without choice, but `a⁺b⁺` is not: a
context containing `a` is needed for the words `aᴺb`, and inserting it at the end of `aᴺb` puts
an `a` after a `b`. -/
theorem not_isContextualLanguage_internal_withoutChoice_mul {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .internal (· = ⊤) (positivePower a) ∧
      IsContextualLanguage .internal (· = ⊤) (positivePower b) ∧
      ¬ IsContextualLanguage .internal (· = ⊤) (positivePower a * positivePower b) := by
  classical
  refine ⟨isContextualLanguage_withoutChoice_positivePower a .internal,
    isContextualLanguage_withoutChoice_positivePower b .internal, ?_⟩
  rintro ⟨G, hG, hL⟩
  set N := (G.axioms.map List.length).sum with hN
  have hw : List.replicate (N + 1) a ++ [b] ∈ G.language .internal := by
    rw [hL]
    exact ⟨_, ⟨N, rfl⟩, [b], ⟨0, rfl⟩, rfl⟩
  obtain ⟨r, hr, ha⟩ := (G.count_le_or_exists_context a hw).resolve_left (by
    simp only [List.count_append, List.count_replicate_self]
    omega)
  have hv := G.mem_language_of_step hw ((G.internalStep_iff).mpr
    ⟨List.replicate (N + 1) a ++ [b], [], [], by simp, r, hr, by rw [hG r hr]; trivial, rfl⟩)
  rw [hL] at hv
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hv⟩ := hv
  have hd := congrArg (List.drop (N + 1)) hv
  simp only [WordContext.adjoin, List.append_nil, List.append_assoc] at hd
  have hR : List.drop (N + 1) (List.replicate (N + 1) a ++ ([b] ++ (r.context.left ++
      r.context.right))) = b :: (r.context.left ++ r.context.right) :=
    List.drop_left' (by simp)
  rw [hR] at hd
  -- `hd : drop (N + 1) (aⁱ⁺¹ bʲ⁺¹) = b :: (context)`, which contains `a`.
  have hmem : a ∈ List.drop (N + 1) (List.replicate (i + 1) a ++ List.replicate (j + 1) b) := by
    rw [hd]
    exact List.mem_cons_of_mem _ ha
  by_cases hi : i + 1 ≤ N + 1
  · rw [List.drop_append, List.drop_replicate, List.drop_replicate, List.length_replicate] at hmem
    have : i + 1 - (N + 1) = 0 := by omega
    rw [this, List.replicate_zero, List.nil_append] at hmem
    exact hab (List.eq_of_mem_replicate hmem)
  · rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate] at hd
    obtain ⟨k, hk⟩ : ∃ k, i + 1 - (N + 1) = k + 1 := ⟨i + 1 - (N + 1) - 1, by omega⟩
    rw [hk, List.replicate_succ, List.cons_append] at hd
    exact hab (List.head_eq_of_cons_eq hd)

/-- For `a ≠ b`, `a⁺ ∪ b⁺` lacks the mix property. -/
theorem not_hasMixProperty_plusUnion [DecidableEq T] {a b : T} (hab : a ≠ b) :
    ¬ HasMixProperty ((positivePower a + positivePower b)) := by
  rintro ⟨p, hp⟩
  obtain ⟨z, hz, h₁, h₂⟩ := hp a b (List.replicate (p + 1) a) (.inl ⟨p, rfl⟩)
    (List.replicate (p + 1) b) (.inr ⟨p, rfl⟩) (by simp) (by simp) 1
  rcases hz with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    simp [List.count_replicate, hab, hab.symm] at h₁ h₂

end Language

end Cslib
