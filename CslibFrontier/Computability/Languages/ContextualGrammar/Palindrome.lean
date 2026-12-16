/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Even palindromes are not internal contextual languages

Lemma 2.8 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997]: the language
`{x mi(x) | x ∈ {a, b}*}` is not an internal contextual language, whatever the selectors. It is
an external contextual language without choice (axiom `λ`, contexts `a$a` and `b$b`), so it
separates `EC` from `ICC`.

## Main results

* `Cslib.ContextualGrammar.exists_useful_internal_context`: a long word of an internal contextual
  language witnesses a rule with a nonempty context that is applicable to a factor of a word of
  the language.
* `Cslib.Language.not_isContextualLanguage_internal_evenPalindromes`: Lemma 2.8.
* `Cslib.Language.evenPalindromes_mem_ec_not_mem_icc`: with the grammar `({a, b}, {λ}, {a$a, b$b})`
  this witnesses `EC ⊄ ICC` (Theorem 2.1).

## Proof

The printed proof applies a useful context `u$v ∈ φ(x)` to `x` inside the word `xbᵏbᵏmi(x)`. Here
the context is applied at the start of both `x aᵈ aᵈ mi(x)` and `x bᵈ bᵈ mi(x)`, with
`d = |uv| > 0`. Comparing the first `|x| + d` letters of each result with those of its mirror
image gives `uxv = x aᵈ` and `uxv = x bᵈ`, which is impossible for `a ≠ b`.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace ContextualGrammar

/-- If an internal contextual language contains a word longer than the total length of the
axioms, then some rule with a nonempty context selects a factor of a word of the language. -/
theorem exists_useful_internal_context (G : ContextualGrammar T) {w : List T}
    (hw : w ∈ G.language .internal) (hlen : (G.axioms.map List.length).sum < w.length) :
    ∃ y ∈ G.language .internal, ∃ p x s, y = p ++ x ++ s ∧ ∃ r ∈ G.rules, x ∈ r.selector ∧
      r.context.left ++ r.context.right ≠ [] := by
  refine G.language_ind (P := fun w => (G.axioms.map List.length).sum < w.length →
    ∃ y ∈ G.language .internal, ∃ p x s, y = p ++ x ++ s ∧ ∃ r ∈ G.rules, x ∈ r.selector ∧
      r.context.left ++ r.context.right ≠ []) ?_ ?_ hw hlen
  · intro a ha hlt
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) ha)
    omega
  · intro u v hu hstep ih hlt
    obtain ⟨p, x, s, rfl, r, hr, hx, rfl⟩ := G.internalStep_iff.mp hstep
    by_cases he : r.context.left ++ r.context.right = []
    · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
      refine ih ?_
      simpa [WordContext.adjoin, hl, hr'] using hlt
    · exact ⟨_, hu, p, x, s, rfl, r, hr, hx, he⟩

end ContextualGrammar

namespace Language

/-- The even palindromes `{x mi(x) | x ∈ {a, b}*}` over the letters `a, b`. -/
def evenPalindromes (a b : T) : _root_.Language T :=
  {w | ∃ y : List T, (∀ t ∈ y, t = a ∨ t = b) ∧ w = y ++ y.reverse}

private theorem reverse_eq_of_mem_evenPalindromes {a b : T} {w : List T}
    (hw : w ∈ evenPalindromes a b) : w.reverse = w := by
  obtain ⟨y, -, rfl⟩ := hw
  simp

/-- If `l x r cᵈ cᵈ mi(x)` is a palindrome and `d = |lr|`, then `l x r = x cᵈ`. -/
private theorem palindrome_prefix {l x r : List T} {c : T} {d : ℕ}
    (hd : (l ++ r).length = d)
    (h : (l ++ x ++ r ++ List.replicate (d + d) c ++ x.reverse).reverse =
      l ++ x ++ r ++ List.replicate (d + d) c ++ x.reverse) :
    l ++ x ++ r = x ++ List.replicate d c := by
  have ht := congrArg (List.take (x.length + d)) h
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_replicate] at ht
  have h1 : List.take (x.length + d) (x ++ (List.replicate (d + d) c ++ (r.reverse ++
      (x.reverse ++ l.reverse)))) = x ++ List.replicate d c := by
    simp [List.take_append, List.take_replicate,
      List.take_of_length_le (Nat.le_add_right x.length d)]
  have h2 : List.take (x.length + d) ((l ++ x ++ r) ++ (List.replicate (d + d) c ++ x.reverse)) =
      l ++ x ++ r :=
    List.take_left' (by simp only [List.length_append] at hd ⊢; omega)
  simp only [List.append_assoc] at ht h2 ⊢
  rw [ht] at h1
  rw [← h2]
  exact h1

/-- **Lemma 2.8** [EhrenfeuchtPaunRozenberg1997]: for distinct letters `a, b`, the language
`{x mi(x) | x ∈ {a, b}*}` is not an internal contextual language with any choice. -/
theorem not_isContextualLanguage_internal_evenPalindromes {a b : T} (hab : a ≠ b)
    (F : _root_.Language T → Prop) :
    ¬ IsContextualLanguage .internal F (evenPalindromes a b) := by
  rintro ⟨G, -, hL⟩
  set S := (G.axioms.map List.length).sum
  have hw : List.replicate (S + 1) a ++ (List.replicate (S + 1) a).reverse ∈
      G.language .internal :=
    hL ▸ ⟨_, fun t ht => .inl (List.eq_of_mem_replicate ht), rfl⟩
  obtain ⟨y, hy, p, x, s, rfl, r, hr, hx, hne⟩ :=
    G.exists_useful_internal_context hw (by simp; omega)
  have hxab : ∀ t ∈ x, t = a ∨ t = b := by
    obtain ⟨z, hz, hzeq⟩ := hL ▸ hy
    intro t ht
    have : t ∈ z ++ z.reverse := hzeq ▸ List.mem_append_left _ (List.mem_append_right _ ht)
    rcases List.mem_append.mp this with h | h
    · exact hz t h
    · exact hz t (List.mem_reverse.mp h)
  set d := (r.context.left ++ r.context.right).length
  have hd : 0 < d := List.length_pos_iff.mpr hne
  have key : ∀ c, (c = a ∨ c = b) →
      r.context.left ++ x ++ r.context.right = x ++ List.replicate d c := by
    intro c hc
    have hW : x ++ List.replicate (d + d) c ++ x.reverse ∈
        G.language .internal := by
      rw [hL]
      refine ⟨x ++ List.replicate d c, ?_, by
        simp only [List.replicate_add, List.reverse_append, List.reverse_replicate,
          List.append_assoc]⟩
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hxab t h
      · exact List.eq_of_mem_replicate h ▸ hc
    have hW' := G.mem_language_of_step (m := .internal) hW
      (G.internalStep_iff.mpr ⟨[], x, List.replicate (d + d) c ++ x.reverse,
        by simp [List.append_assoc], r, hr, hx, rfl⟩)
    rw [hL] at hW'
    have hrev := reverse_eq_of_mem_evenPalindromes hW'
    refine palindrome_prefix rfl ?_
    simpa [WordContext.adjoin, List.append_assoc] using hrev
  have h := (key a (.inl rfl)).symm.trans (key b (.inr rfl))
  have hrep := List.append_cancel_left h
  have := congrArg List.head? hrep
  simp only [List.head?_replicate, Nat.ne_of_gt hd, ite_false, Option.some.injEq] at this
  exact hab this

/-- The even palindromes over `a, b` are an external contextual language without choice: the
grammar with axiom `λ` and contexts `a$a`, `b$b` generates them. -/
theorem isContextualLanguage_external_withoutChoice_evenPalindromes (a b : T) :
    IsContextualLanguage .external (· = ⊤) (evenPalindromes a b) := by
  let G := ContextualGrammar.withoutChoice [[]] [⟨[a], [a]⟩, ⟨[b], [b]⟩]
  refine ⟨G, ContextualGrammar.hasSelectorFamily_withoutChoice _ _, ?_⟩
  ext w
  constructor
  · intro hw
    refine G.language_ind (P := fun w => w ∈ evenPalindromes a b) ?_ ?_ hw
    · intro x hx
      simp only [G, ContextualGrammar.withoutChoice, List.mem_singleton] at hx
      exact ⟨[], by simp, by simp [hx]⟩
    · rintro u v - ⟨cr, hcr, -, rfl⟩ ⟨y, hy, rfl⟩
      simp only [G, ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hcr
      rcases hcr with rfl | rfl
      · refine ⟨a :: y, ?_, ?_⟩
        · simpa using hy
        · simp [ContextualRule.unrestricted, WordContext.adjoin]
      · refine ⟨b :: y, ?_, ?_⟩
        · simpa using hy
        · simp [ContextualRule.unrestricted, WordContext.adjoin]
  · rintro ⟨y, hy, rfl⟩
    induction y with
    | nil =>
      exact G.mem_language_of_mem_axioms (by simp [G, ContextualGrammar.withoutChoice])
    | cons t y ih =>
      have ih := ih fun t' ht' => hy t' (List.mem_cons_of_mem _ ht')
      have hctx : ContextualRule.unrestricted ⟨[t], [t]⟩ ∈ G.rules := by
        rcases hy t (List.mem_cons_self ..) with rfl | rfl <;>
          simp [G, ContextualGrammar.withoutChoice]
      refine G.mem_language_of_step ih ⟨_, hctx, trivial, ?_⟩
      simp [ContextualRule.unrestricted, WordContext.adjoin]

/-- **Theorem 2.1** (`EC ⊄ ICC`, via Lemma 2.8) [EhrenfeuchtPaunRozenberg1997]: for distinct
letters `a, b`, the even palindromes over `a, b` are in `EC` but in no internal contextual
family. -/
theorem evenPalindromes_mem_ec_not_mem_icc {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (· = ⊤) (evenPalindromes a b) ∧
      ∀ F, ¬ IsContextualLanguage .internal F (evenPalindromes a b) :=
  ⟨isContextualLanguage_external_withoutChoice_evenPalindromes a b,
    not_isContextualLanguage_internal_evenPalindromes hab⟩

end Language

end Cslib
