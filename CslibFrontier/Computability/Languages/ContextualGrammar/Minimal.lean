/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.List

/-!
# Factor-minimal words of external contextual languages

For a language `L`, `Min₀(L)` [Ehrenfeucht, Păun, and Rozenberg, Section 2.4]
[EhrenfeuchtPaunRozenberg1997] is the set of words of `L` none of whose proper factors (subwords)
belongs to `L`.

## Main results

* `Cslib.ContextualGrammar.mem_axioms_or_exists_properFactor`: every word of an external
  contextual language is an axiom or has a proper factor in the language.
* `Cslib.IsContextualLanguage.finite_minLevel`: all the sets `Minᵢ(L)` are finite (Lemma 2.6).
* `Cslib.Language.infinite_minZero_twoB`: the factor-minimal words of `a*ba*ba*` are infinite.
* `Cslib.Language.twoB_mem_ic_not_mem_ecc`: on the other hand `a*ba*ba* ∈ IC`, so `IC ⊄ ECC`
  (Theorem 2.1).
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- `Min₀(L)`: the words of `L` without a proper factor in `L`. -/
def Language.minZero (L : _root_.Language T) : _root_.Language T :=
  {x | x ∈ L ∧ ∀ y ∈ L, y <:+: x → y = x}

namespace ContextualGrammar

/-- Every word generated externally is an axiom or has a proper factor that is also generated. -/
theorem mem_axioms_or_exists_properFactor (G : ContextualGrammar T) {w : List T}
    (hw : w ∈ G.language .external) :
    w ∈ G.axioms ∨ ∃ y ∈ G.language .external, y <:+: w ∧ y ≠ w := by
  refine G.language_ind (P := fun w => w ∈ G.axioms ∨
    ∃ y ∈ G.language .external, y <:+: w ∧ y ≠ w) (fun a ha => .inl ha) ?_ hw
  rintro u v hu ⟨r, hr, -, rfl⟩ ih
  by_cases he : r.context.left ++ r.context.right = []
  · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
    have : r.context.adjoin u = u := by simp [WordContext.adjoin, hl, hr']
    rw [this]
    exact ih
  · refine .inr ⟨u, hu, ⟨r.context.left, r.context.right, rfl⟩, fun h => he ?_⟩
    have := congrArg List.length h
    simp only [WordContext.adjoin, List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by simp only [List.length_append]; omega)

end ContextualGrammar

/-- `Minᵢ(L)`: `Min₀(L) = minZero L` and `Minᵢ₊₁(L) = Minᵢ(L) ∪ Min₀(L - Minᵢ(L))`. -/
def Language.minLevel (L : _root_.Language T) : ℕ → _root_.Language T
  | 0 => Language.minZero L
  | i + 1 => Language.minLevel L i +
      Language.minZero {x | x ∈ L ∧ x ∉ Language.minLevel L i}

namespace ContextualGrammar

/-- Every word generated externally is an axiom or arises in one step with a nonempty context
from a generated word. -/
theorem mem_axioms_or_exists_step (G : ContextualGrammar T) {w : List T}
    (hw : w ∈ G.language .external) :
    w ∈ G.axioms ∨ ∃ y ∈ G.language .external, ∃ r ∈ G.rules,
      r.context.left ++ r.context.right ≠ [] ∧ w = r.context.adjoin y := by
  refine G.language_ind (P := fun w => w ∈ G.axioms ∨ ∃ y ∈ G.language .external, ∃ r ∈ G.rules,
    r.context.left ++ r.context.right ≠ [] ∧ w = r.context.adjoin y) (fun a ha => .inl ha) ?_ hw
  rintro u v hu ⟨r, hr, -, rfl⟩ ih
  by_cases he : r.context.left ++ r.context.right = []
  · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
    have : r.context.adjoin u = u := by simp [WordContext.adjoin, hl, hr']
    rw [this]
    exact ih
  · exact .inr ⟨u, hu, r, hr, he, rfl⟩

/-- The words obtained from the axioms by at most `i` context adjunctions, ignoring selectors. -/
def boundedSteps (G : ContextualGrammar T) : ℕ → Set (List T)
  | 0 => {x | x ∈ G.axioms}
  | i + 1 => G.boundedSteps i ∪
      Set.image2 (fun r y => r.context.adjoin y) {r | r ∈ G.rules} (G.boundedSteps i)

theorem finite_boundedSteps (G : ContextualGrammar T) (i : ℕ) : (G.boundedSteps i).Finite := by
  induction i with
  | zero => exact List.finite_toSet G.axioms
  | succ i ih => exact ih.union (Set.Finite.image2 _ (List.finite_toSet G.rules) ih)

theorem boundedSteps_mono (G : ContextualGrammar T) {i j : ℕ} (hij : i ≤ j) :
    G.boundedSteps i ⊆ G.boundedSteps j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

end ContextualGrammar

/-- **Lemma 2.6** [EhrenfeuchtPaunRozenberg1997]: for every external contextual language with
choice, all the sets `Minᵢ(L)`, `i ≥ 0`, are finite. `Minᵢ(L)` is contained in the set `Kᵢ(G)` of
words obtained from the axioms by at most `i` context adjunctions. -/
theorem IsContextualLanguage.finite_minLevel {F : _root_.Language T → Prop}
    {L : _root_.Language T} (hL : IsContextualLanguage .external F L) (i : ℕ) :
    Set.Finite (α := List T) (Language.minLevel L i) := by
  obtain ⟨G, -, rfl⟩ := hL
  refine (G.finite_boundedSteps i).subset ?_
  induction i with
  | zero =>
    intro x ⟨hx, hmin⟩
    rcases G.mem_axioms_or_exists_properFactor hx with hax | ⟨y, hy, hyx, hne⟩
    · exact hax
    · exact absurd (hmin y hy hyx) hne
  | succ i ih =>
    intro x hx
    rcases (_root_.Language.mem_add _ _ _).mp hx with hx | ⟨⟨hxL, hxM⟩, hmin⟩
    · exact Set.subset_union_left (ih hx)
    rcases G.mem_axioms_or_exists_step hxL with hax | ⟨y, hyL, r, hr, hne, rfl⟩
    · exact G.boundedSteps_mono (Nat.zero_le _) hax
    by_cases hyM : y ∈ Language.minLevel (G.language .external) i
    · exact Set.subset_union_right ⟨r, hr, y, ih hyM, rfl⟩
    · have hfac : y <:+: r.context.adjoin y :=
        ⟨r.context.left, r.context.right, rfl⟩
      have := congrArg List.length (hmin y ⟨hyL, hyM⟩ hfac)
      simp only [WordContext.adjoin, List.length_append] at this
      exact absurd (List.append_eq_nil_iff.mpr ⟨List.eq_nil_of_length_eq_zero (by omega),
        List.eq_nil_of_length_eq_zero (by omega)⟩) hne

namespace Language

/-- For `a ≠ b`, the words `baⁿb` have no proper factor in `a*ba*ba*`, so `Min₀(a*ba*ba*)` is
infinite. -/
theorem infinite_minZero_twoB {a b : T} (hab : a ≠ b) :
    Set.Infinite (α := List T) (minZero (twoB a b)) := by
  classical
  let f : ℕ → List T := fun n => b :: List.replicate n a ++ [b]
  have hcount : ∀ y ∈ twoB a b, y.count b = 2 := by
    rintro _ ⟨i, j, k, rfl⟩
    simp [List.count_replicate, hab]
  have hmem : ∀ n, f n ∈ minZero (twoB a b) := by
    intro n
    have hfn : f n ∈ twoB a b := ⟨0, n, 0, by simp [f]⟩
    refine ⟨hfn, fun y hy ⟨s, t, hst⟩ => ?_⟩
    have h2 := hcount _ hfn
    rw [← hst, List.count_append, List.count_append, hcount y hy] at h2
    have hs : s = [] := by
      rcases s with _ | ⟨d, s⟩
      · rfl
      · have : d = b := by
          have := congrArg List.head? hst
          simpa [f] using this
        subst this
        simp only [List.count_cons_self] at h2
        omega
    have ht : t = [] := by
      by_contra ht
      obtain ⟨t', e, rfl⟩ : ∃ t' e, t = t' ++ [e] := by
        rcases List.eq_nil_or_concat t with h | ⟨t', e, h⟩
        · exact absurd h ht
        · exact ⟨t', e, by rw [h, List.concat_eq_append]⟩
      have : e = b := by
        have h3 : (s ++ y ++ t') ++ [e] = (b :: List.replicate n a) ++ [b] := by
          simpa only [List.append_assoc] using hst
        exact List.head_eq_of_cons_eq (List.append_inj' h3 rfl).2
      subst this
      simp only [List.count_append, List.count_singleton_self] at h2
      omega
    simpa [hs, ht] using hst
  refine Set.infinite_of_injective_forall_mem (f := f) (fun n k hnk => ?_) hmem
  simpa [f] using congrArg List.length hnk

/-- Over the letters `a ≠ b`, the words with zero, one or two occurrences of `b` and otherwise
only `a` are `a*`, `a*ba*` and `a*ba*ba*`. -/
private theorem twoB_shapes [DecidableEq T] {a b : T} (hab : a ≠ b) (w : List T)
    (hw : ∀ t ∈ w, t = a ∨ t = b) :
    (w.count b = 0 → ∃ i, w = List.replicate i a) ∧
    (w.count b = 1 → ∃ i j, w = List.replicate i a ++ b :: List.replicate j a) ∧
    (w.count b = 2 → w ∈ twoB a b) := by
  induction w with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, by simp, by simp⟩
  | cons t w ih =>
    obtain ⟨h0, h1, h2⟩ := ih fun t' ht' => hw t' (List.mem_cons_of_mem _ ht')
    rcases hw t (List.mem_cons_self ..) with hta | rfl
    · have htb : t ≠ b := fun h => hab (hta.symm.trans h)
      rw [hta] at htb ⊢
      simp only [List.count_cons, beq_iff_eq, htb, ite_false, Nat.add_zero]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨i, rfl⟩ := h0 h
        exact ⟨i + 1, rfl⟩
      · obtain ⟨i, j, rfl⟩ := h1 h
        exact ⟨i + 1, j, rfl⟩
      · obtain ⟨i, j, k, rfl⟩ := h2 h
        exact ⟨i + 1, j, k, rfl⟩
    · simp only [List.count_cons_self]
      refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, rfl⟩ := h0 (by omega)
        exact ⟨0, j, rfl⟩
      · obtain ⟨i, j, rfl⟩ := h1 (by omega)
        exact ⟨0, i, j, rfl⟩

/-- **Theorem 2.1** (proof) [EhrenfeuchtPaunRozenberg1997]: for `a ≠ b`, `a*ba*ba*` is an
internal contextual language without choice, generated by the grammar with axiom `bb` and the
single context `$a`, which inserts `a` anywhere. -/
theorem isContextualLanguage_internal_withoutChoice_twoB {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .internal (· = ⊤) (twoB a b) := by
  classical
  let G := ContextualGrammar.withoutChoice [[b, b]] [⟨[], [a]⟩]
  have hrule : ContextualRule.unrestricted ⟨[], [a]⟩ ∈ G.rules := by
    simp [G, ContextualGrammar.withoutChoice]
  have ins : ∀ l r : List T, l ++ r ∈ G.language .internal →
      l ++ a :: r ∈ G.language .internal := by
    intro l r h
    refine G.mem_language_of_step (m := .internal) h
      (G.internalStep_iff.mpr ⟨l, [], r, by simp, _, hrule, trivial, ?_⟩)
    simp [ContextualRule.unrestricted, WordContext.adjoin]
  refine ⟨G, ContextualGrammar.hasSelectorFamily_withoutChoice _ _, ?_⟩
  ext w
  constructor
  · intro hw
    have key : (∀ t ∈ w, t = a ∨ t = b) ∧ w.count b = 2 := by
      refine G.language_ind (P := fun w => (∀ t ∈ w, t = a ∨ t = b) ∧ w.count b = 2) ?_ ?_ hw
      · intro x hx
        simp only [G, ContextualGrammar.withoutChoice, List.mem_singleton] at hx
        subst hx
        refine ⟨by simp, ?_⟩
        simp
      · intro u v _ hstep ⟨ih1, ih2⟩
        obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := G.internalStep_iff.mp hstep
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
        simp only [List.mem_singleton] at hc
        subst hc
        simp only [ContextualRule.unrestricted, WordContext.adjoin, List.nil_append]
        refine ⟨fun t ht => ?_, ?_⟩
        · by_cases hta : t = a
          · exact .inl hta
          · refine ih1 t ?_
            simp only [List.mem_append, List.mem_singleton] at ht ⊢
            tauto
        · simp only [List.count_append] at ih2 ⊢
          simp [hab]
          omega
    exact (twoB_shapes hab w key.1).2.2 key.2
  · rintro ⟨i, j, k, rfl⟩
    have hk : ∀ k, b :: b :: List.replicate k a ∈ G.language .internal := by
      intro k
      induction k with
      | zero => exact G.mem_language_of_mem_axioms (by simp [G, ContextualGrammar.withoutChoice])
      | succ k ih => simpa [List.replicate_succ] using ins [b, b] _ ih
    have hj : ∀ j, b :: List.replicate j a ++ b :: List.replicate k a ∈
        G.language .internal := by
      intro j
      induction j with
      | zero => simpa using hk k
      | succ j ih => simpa [List.replicate_succ] using ins [b] _ ih
    induction i with
    | zero => simpa using hj j
    | succ i ih => simpa [List.replicate_succ] using ins [] _ ih

/-- **Theorem 2.1** (`IC ⊄ ECC`) [EhrenfeuchtPaunRozenberg1997]: for `a ≠ b`, `a*ba*ba*` is an
internal contextual language without choice but not an external one with any choice. -/
theorem twoB_mem_ic_not_mem_ecc {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .internal (· = ⊤) (twoB a b) ∧
      ∀ F, ¬ IsContextualLanguage .external F (twoB a b) :=
  ⟨isContextualLanguage_internal_withoutChoice_twoB hab,
    fun _ => not_isContextualLanguage_external_twoB hab⟩

end Language

end Cslib
