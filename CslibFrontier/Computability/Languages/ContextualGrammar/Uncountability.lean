/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
public import Mathlib.Data.Set.Countable
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Uncountability of unrestricted contextual languages and separation from context-free languages

Formalized directly in the Marcus contextual-grammar framework of
[Ehrenfeucht, Păun and Rozenberg][EhrenfeuchtPaunRozenberg1997] and [Marcus][Marcus1969]
(without claiming specific internal chapter theorem or section locators), this module shows that
contextual grammars with unrestricted choice generate uncountably many languages—already on words
drawn from a fixed one- or two-letter subalphabet—and therefore are not contained in the
context-free languages over any alphabet:

* in `external` mode, over any nonempty alphabet `a : T`, any set `P : Set ℕ` is encoded by
  adjoining `⟨[a, a], []⟩` on all even powers of `a` and `⟨[a], []⟩` on `a^(2n)` iff `n ∈ P`;
* in `internal` mode, over any alphabet with two distinct letters `a ≠ b`, any set `P : Set ℕ`
  is encoded by growing `a b a^(n+1) b` via selector `[a, b, a]` and inserting `b` before
  `a^(n+1) b` iff `n ∈ P` (producing `a b b a^(n+1) b`, which no longer contains `[a, b, a]`).

Combining these encodings with `Language.countable_isContextFree_of_subset` yields `ECC ⊈ CF` and
`ICC ⊈ CF` over arbitrary alphabets `T : Type*` without any countability hypothesis on `T`.

## Main results

* `Cslib.not_countable_isContextualLanguage_external_subset`,
  `Cslib.not_countable_isContextualLanguage_external`: unrestricted external contextual languages
  are uncountable over any nonempty alphabet (already on words over `{a}`).
* `Cslib.not_countable_isContextualLanguage_internal_subset`,
  `Cslib.not_countable_isContextualLanguage_internal`: unrestricted internal contextual languages
  are uncountable over any alphabet with two distinct letters (already on words over `{a, b}`).
* `Cslib.exists_isContextualLanguage_external_not_isContextFree`,
  `Cslib.exists_isContextualLanguage_internal_not_isContextFree`: `ECC ⊈ CF` and `ICC ⊈ CF` over
  any alphabet `T : Type*`.

## References

* [A. Ehrenfeucht, G. Păun and G. Rozenberg, *Contextual Grammars and Formal
  Languages*][EhrenfeuchtPaunRozenberg1997]
* [S. Marcus, *Contextual Grammars*][Marcus1969]
-/

public section

namespace Cslib

variable {T : Type*}

/-! ### Shared Cantor diagonalization and subalphabet helpers -/

private theorem mem_alphabet_of_mem_language {m : ContextualMode} {S : Set T}
    {G : ContextualGrammar T}
    (hax : ∀ a ∈ G.axioms, ∀ t ∈ a, t ∈ S)
    (hctx : ∀ r ∈ G.rules, (∀ t ∈ r.context.left, t ∈ S) ∧ ∀ t ∈ r.context.right, t ∈ S)
    {w : List T} (hw : w ∈ G.language m) : ∀ t ∈ w, t ∈ S := by
  refine G.language_ind hax (fun u v _ hstep ih => ?_) hw
  have hint : G.InternalStep u v := match m, hstep with
    | .external, h => h.internalStep
    | .internal, h => h
  obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := G.internalStep_iff.mp hint
  intro t ht
  simp only [WordContext.adjoin, List.mem_append] at ht
  rcases ht with (hp | (hl | hx) | hr') | hs
  · exact ih t (by simp [hp])
  · exact (hctx r hr).1 t hl
  · exact ih t (by simp [hx])
  · exact (hctx r hr).2 t hr'
  · exact ih t (by simp [hs])

private theorem not_countable_isContextualLanguage_of_decode {m : ContextualMode} {S : Set T}
    (G : Set ℕ → ContextualGrammar T) (code : ℕ → List T)
    (hax : ∀ P, ∀ a ∈ (G P).axioms, ∀ t ∈ a, t ∈ S)
    (hctx : ∀ P, ∀ r ∈ (G P).rules,
      (∀ t ∈ r.context.left, t ∈ S) ∧ ∀ t ∈ r.context.right, t ∈ S)
    (hmem : ∀ P n, code n ∈ (G P).language m ↔ n ∈ P) :
    ¬ Set.Countable {L : _root_.Language T |
      IsContextualLanguage m (fun _ => True) L ∧ ∀ w ∈ L, ∀ t ∈ w, t ∈ S} := by
  intro hcnt
  have := hcnt.to_subtype
  have hinj : Function.Injective (fun P : Set ℕ =>
      (⟨(G P).language m, ⟨⟨G P, fun _ _ => trivial, rfl⟩,
        fun _ hw => mem_alphabet_of_mem_language (hax P) (hctx P) hw⟩⟩ :
        {L : _root_.Language T |
          IsContextualLanguage m (fun _ => True) L ∧ ∀ w ∈ L, ∀ t ∈ w, t ∈ S})) :=
    fun P Q hPQ => Set.ext fun n => by
      have hEq : (G P).language m = (G Q).language m := congrArg Subtype.val hPQ
      exact (hmem P n).symm.trans (hEq ▸ hmem Q n)
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-! ### Uncountability of `ECC` over any nonempty alphabet -/

/-- Unrestricted external contextual languages over words drawn from `{a}` already form an
uncountable set, for any letter `a : T`. -/
theorem not_countable_isContextualLanguage_external_subset (a : T) :
    ¬ Set.Countable {L : _root_.Language T |
      IsContextualLanguage .external (fun _ => True) L ∧ ∀ w ∈ L, ∀ t ∈ w, t ∈ ({a} : Set T)} := by
  let G : Set ℕ → ContextualGrammar T := fun P =>
    { axioms := [[]]
      rules :=
        [ ⟨{w | ∃ k, w = List.replicate (2 * k) a}, ⟨[a, a], []⟩⟩,
          ⟨{w | ∃ k ∈ P, w = List.replicate (2 * k) a}, ⟨[a], []⟩⟩ ] }
  refine not_countable_isContextualLanguage_of_decode G
    (fun n => List.replicate (2 * n + 1) a)
    (fun _ u hu => by simp only [G, List.mem_singleton] at hu; simp [hu])
    (fun _ r hr => by
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp)
    (fun P n => ?_)
  constructor
  · rintro ⟨u, hu, hder⟩
    have hu' : u = [] := List.mem_singleton.mp hu
    subst hu'
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hder with hnil | ⟨v, -, hstep⟩
    · have := congrArg List.length hnil
      simp at this
    · obtain ⟨r, hr, hsel, hwrap⟩ := hstep
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨k, rfl⟩ := hsel
        have := congrArg List.length hwrap
        simp only [WordContext.adjoin, List.length_append, List.length_cons, List.length_nil,
          List.length_replicate] at this
        omega
      · obtain ⟨k, hkP, rfl⟩ := hsel
        have hlen := congrArg List.length hwrap
        simp only [WordContext.adjoin, List.length_append, List.length_cons, List.length_nil,
          List.length_replicate] at hlen
        exact (show k = n by omega) ▸ hkP
  · intro hnP
    have heven : ∀ k, (G P).Derives .external [] (List.replicate (2 * k) a) := fun k => by
      induction k with
      | zero => exact .refl
      | succ k ih =>
        refine ih.tail ⟨_, List.mem_cons_self, ⟨k, rfl⟩, ?_⟩
        simp only [WordContext.adjoin, List.append_nil]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
        rfl
    refine ⟨[], List.mem_singleton_self _, (heven n).tail
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ⟨n, hnP, rfl⟩,
        by simp [WordContext.adjoin, List.replicate_succ]⟩⟩

/-- Unrestricted external contextual languages are uncountable over any nonempty alphabet. -/
theorem not_countable_isContextualLanguage_external (a : T) :
    ¬ Set.Countable {L : _root_.Language T | IsContextualLanguage .external (fun _ => True) L} :=
  fun h => not_countable_isContextualLanguage_external_subset a (h.mono fun _ hL => hL.1)

/-! ### Uncountability of `ICC` over any alphabet with two distinct letters -/

/-- Unrestricted internal contextual languages over words drawn from `{a, b}` already form an
uncountable set whenever `a ≠ b`. -/
theorem not_countable_isContextualLanguage_internal_subset {a b : T} (hab : a ≠ b) :
    ¬ Set.Countable {L : _root_.Language T |
      IsContextualLanguage .internal (fun _ => True) L ∧
        ∀ w ∈ L, ∀ t ∈ w, t ∈ ({a, b} : Set T)} := by
  let G : Set ℕ → ContextualGrammar T := fun P =>
    ⟨[[a, b, a, b]],
      [⟨{[a, b, a]}, ⟨[], [a]⟩⟩,
       ⟨{w | ∃ k ∈ P, w = List.replicate (k + 1) a ++ [b]}, ⟨[b], []⟩⟩]⟩
  refine not_countable_isContextualLanguage_of_decode G
    (fun n => a :: b :: b :: List.replicate (n + 1) a ++ [b])
    (fun _ _ hu t ht => by
      rw [List.mem_singleton.mp hu] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp)
    (fun _ r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ ⟨by simp, by simp⟩)
      (fun h => (List.mem_singleton.mp h) ▸ ⟨by simp, by simp⟩))
    (fun P n => ⟨fun ⟨_, hu, hder⟩ => ?_, fun hnP => ?_⟩)
  · rw [List.mem_singleton.mp hu] at hder
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hder with hax | ⟨_, -, hstep⟩
    · simp [hab.symm] at hax
    · obtain ⟨p, x, s, -, r, hr, hsel, hwrap⟩ := (G P).internalStep_iff.mp hstep
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hr
      have hdrop_ne : ∀ {l₁ l₂ : List T}, b ∈ l₁ → l₂ ≠ [] →
          List.replicate (n + 1) a ++ [b] ≠ l₁ ++ l₂ := fun hb hne heq =>
        hab.symm (List.eq_of_mem_replicate (by
          rw [show List.replicate (n + 1) a = (List.replicate (n + 1) a ++ [b]).dropLast by simp,
            heq, List.dropLast_append_of_ne_nil hne]
          exact List.mem_append_left _ hb))
      rcases hr with rfl | rfl
      · obtain rfl : x = [a, b, a] := hsel
        rcases p with _ | ⟨_, _ | ⟨_, _ | ⟨_, ps⟩⟩⟩
        case cons.cons.cons =>
          simp only [WordContext.adjoin, List.nil_append, List.cons_append,
            List.cons.injEq] at hwrap
          exact (hdrop_ne (l₁ := ps ++ [a, b]) (l₂ := a :: a :: s) (by simp) (List.cons_ne_nil _ _)
            (by simpa [List.append_assoc] using hwrap.2.2.2)).elim
        all_goals simp [WordContext.adjoin, hab.symm] at hwrap
      · obtain ⟨k, hkP, rfl⟩ := hsel
        rcases p with _ | ⟨_, _ | ⟨_, _ | ⟨_, ps⟩⟩⟩ <;>
          simp only [WordContext.adjoin, List.nil_append, List.append_nil, List.cons_append,
            List.cons.injEq] at hwrap
        · exact (hab hwrap.1).elim
        · simp [List.replicate_succ, hab.symm] at hwrap
        · cases s with
          | nil =>
            have hlen : n + 2 = k + 2 := by
              simpa only [List.append_nil, List.length_append, List.length_replicate,
                List.length_singleton] using congrArg List.length hwrap.2.2.2
            exact (show k = n by omega) ▸ hkP
          | cons z zs =>
            exact (hdrop_ne (by simp) (List.cons_ne_nil z zs) hwrap.2.2.2).elim
        · exact (hdrop_ne (l₁ := ps ++ [b]) (l₂ := List.replicate (k + 1) a ++ [b] ++ s) (by simp)
            (by simp) (by simpa [List.append_assoc] using hwrap.2.2.2)).elim
  · have hgrow : ∀ k, (G P).Derives .internal [a, b, a, b]
        (a :: b :: List.replicate (k + 1) a ++ [b]) :=
      Nat.rec .refl fun k ih => ih.tail ((G P).internalStep_iff.mpr
        ⟨[], [a, b, a], List.replicate k a ++ [b], by simp [List.replicate_succ],
          _, List.mem_cons_self, rfl, by simp [WordContext.adjoin, List.replicate_succ]⟩)
    exact ⟨[a, b, a, b], List.mem_singleton_self _, (hgrow n).tail
      ((G P).internalStep_iff.mpr
        ⟨[a, b], List.replicate (n + 1) a ++ [b], [], by simp,
          _, List.mem_cons_of_mem _ List.mem_cons_self, ⟨n, hnP, rfl⟩,
          by simp [WordContext.adjoin]⟩)⟩

/-- Unrestricted internal contextual languages are uncountable over any alphabet with two distinct
letters. -/
theorem not_countable_isContextualLanguage_internal {a b : T} (hab : a ≠ b) :
    ¬ Set.Countable {L : _root_.Language T | IsContextualLanguage .internal (fun _ => True) L} :=
  fun h => not_countable_isContextualLanguage_internal_subset hab (h.mono fun _ hL => hL.1)

/-! ### Separation from context-free languages (`ECC ⊈ CF` and `ICC ⊈ CF`) -/

/-- Over any nonempty alphabet (without countability assumptions), there is an unrestricted
external contextual language that is not context-free (`ECC ⊈ CF`). -/
theorem exists_isContextualLanguage_external_not_isContextFree (a : T) :
    ∃ L : _root_.Language T,
      IsContextualLanguage .external (fun _ => True) L ∧ ¬ L.IsContextFree := by
  by_contra h
  push Not at h
  refine not_countable_isContextualLanguage_external_subset a
    (Set.Countable.mono ?_
      (_root_.Language.countable_isContextFree_of_subset (Set.countable_singleton a)))
  rintro L ⟨hctx, hsub⟩
  exact ⟨h L hctx, hsub⟩

/-- Over any alphabet with two distinct letters (without countability assumptions), there is an
unrestricted internal contextual language that is not context-free (`ICC ⊈ CF`). -/
theorem exists_isContextualLanguage_internal_not_isContextFree {a b : T} (hab : a ≠ b) :
    ∃ L : _root_.Language T,
      IsContextualLanguage .internal (fun _ => True) L ∧ ¬ L.IsContextFree := by
  by_contra h
  push Not at h
  refine not_countable_isContextualLanguage_internal_subset hab
    (Set.Countable.mono ?_
      (_root_.Language.countable_isContextFree_of_subset
        ((Set.countable_singleton b).insert a)))
  rintro L ⟨hctx, hsub⟩
  exact ⟨h L hctx, hsub⟩

end Cslib
