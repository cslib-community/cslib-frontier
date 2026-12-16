/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.Total

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Total contextual grammars with one-sided contexts

Section 4.2 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997] considers total
contextual grammars whose contexts are all right contexts `$v` (family `rTC`), or each a left
context `u$` or a right context `$v` (family `rlTC`). Theorem 4.3 is stated there without proofs.

## Main results

* `Cslib.TotalContextualGrammar.exists_isRightSided_language_eq`: `rlTC = rTC` (Theorem 4.3,
  item 7). A left context `u$` around `x₂` in `x₁x₂x₃` inserts `u` at the same place as the right
  context `$u` around the empty word in `x₁ · λ · x₂x₃`, so the choice mapping can be adjusted.
* `Cslib.TotalContextualGrammar.IsOneSided.hasOneSidedBoundedStep`: every `rlTC` language has the
  one-sided bounded step property stated in the Handbook before Theorem 4.3.
* `Cslib.Language.wrapCenter_mem_withoutChoice_not_oneSidedTotal`: `EC - rlTC ≠ ∅` and
  `IC - rlTC ≠ ∅` (Theorem 4.3, item 1). The grammar with axiom `c` and context `a$b`, used
  externally or internally, generates a language containing `aⁿcbⁿ` in which every word has as
  many `a` as `b` and exactly one `c`. Then no contiguous factor can be deleted from `aⁿcbⁿ`.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace TotalContextualGrammar

variable (G : TotalContextualGrammar T)

/-- Every context of `G` is a left context `u$` or a right context `$v`. -/
def IsOneSided : Prop :=
  ∀ c ∈ G.contexts, c.left = [] ∨ c.right = []

/-- Every context of `G` is a right context `$v`. -/
def IsRightSided : Prop :=
  ∀ c ∈ G.contexts, c.left = []

/-- The right-sided grammar replacing each one-sided context `u$v` by `$uv`. A left context `u$`
chosen for `x₁x₂x₃` becomes `$u` chosen for `x₁ · λ · x₂x₃`. -/
def toRightSided : TotalContextualGrammar T :=
  ⟨G.axioms, G.contexts.map fun c => ⟨[], c.left ++ c.right⟩, fun x₁ x₂ x₃ =>
    {c' | ∃ c ∈ G.contexts, c' = ⟨[], c.left ++ c.right⟩ ∧
      ((c.left = [] ∧ c ∈ G.choice x₁ x₂ x₃) ∨
        (c.right = [] ∧ x₂ = [] ∧ ∃ y z, x₃ = y ++ z ∧ c ∈ G.choice x₁ y z))}⟩

theorem isRightSided_toRightSided : G.toRightSided.IsRightSided := by
  intro c hc
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  rfl

variable {G} in
theorem step_toRightSided_iff (hG : G.IsOneSided) {u v : List T} :
    G.toRightSided.Step u v ↔ G.Step u v := by
  constructor
  · rintro ⟨x₁, x₂, x₃, c', rfl, -, ⟨c, hc, rfl, h⟩, rfl⟩
    rcases h with ⟨hl, hch⟩ | ⟨hr, rfl, y, z, rfl, hch⟩
    · exact ⟨x₁, x₂, x₃, c, rfl, hc, hch, by simp [hl]⟩
    · exact ⟨x₁, y, z, c, by simp, hc, hch, by simp [hr]⟩
  · rintro ⟨x₁, x₂, x₃, c, rfl, hc, hch, rfl⟩
    rcases hG c hc with hl | hr
    · exact ⟨x₁, x₂, x₃, _, rfl, List.mem_map_of_mem hc, ⟨c, hc, rfl, .inl ⟨hl, hch⟩⟩,
        by simp [hl]⟩
    · exact ⟨x₁, [], x₂ ++ x₃, _, by simp, List.mem_map_of_mem hc,
        ⟨c, hc, rfl, .inr ⟨hr, rfl, x₂, x₃, rfl, hch⟩⟩, by simp [hr]⟩

variable {G} in
theorem language_toRightSided (hG : G.IsOneSided) : G.toRightSided.language = G.language := by
  have h : G.toRightSided.Step = G.Step :=
    funext fun _ => funext fun _ => propext (step_toRightSided_iff hG)
  change {w | ∃ a ∈ G.axioms, Relation.ReflTransGen G.toRightSided.Step a w} = G.language
  rw [h]
  rfl

/-- **Theorem 4.3, item 7** (`rlTC = rTC`) [EhrenfeuchtPaunRozenberg1997]: every total contextual
grammar with one-sided contexts has a total contextual grammar with right contexts only that
generates the same language. -/
theorem exists_isRightSided_language_eq (hG : G.IsOneSided) :
    ∃ G' : TotalContextualGrammar T, G'.IsRightSided ∧ G'.language = G.language :=
  ⟨G.toRightSided, G.isRightSided_toRightSided, language_toRightSided hG⟩

end TotalContextualGrammar

/-- The *one-sided bounded step* property of a language: some bound `p` such that every word
longer than `p` arises from a word of the language by inserting one factor of length between `1`
and `p`. -/
def HasOneSidedBoundedStep (L : _root_.Language T) : Prop :=
  ∃ p : ℕ, ∀ x ∈ L, p < x.length → ∃ x₁ u x₂ : List T,
    x = x₁ ++ u ++ x₂ ∧ x₁ ++ x₂ ∈ L ∧ 0 < u.length ∧ u.length ≤ p

namespace TotalContextualGrammar

variable {G : TotalContextualGrammar T}

/-- [EhrenfeuchtPaunRozenberg1997, Section 4.2]: every language of a total contextual grammar
with one-sided contexts has the one-sided bounded step property. -/
theorem IsOneSided.hasOneSidedBoundedStep (hG : G.IsOneSided) :
    HasOneSidedBoundedStep G.language := by
  set p := (G.axioms.map List.length).sum +
    (G.contexts.map fun c => (c.left ++ c.right).length).sum with hp
  refine ⟨p, fun x hx => ?_⟩
  refine G.language_ind (P := fun x => p < x.length → ∃ x₁ u x₂ : List T,
    x = x₁ ++ u ++ x₂ ∧ x₁ ++ x₂ ∈ G.language ∧ 0 < u.length ∧ u.length ≤ p) ?_ ?_ hx
  · intro a ha hlen
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) ha)
    omega
  · intro u v hu hstep ih hlen
    obtain ⟨x₁, x₂, x₃, c, rfl, hc, -, rfl⟩ := hstep
    have hle := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun c : WordContext T => (c.left ++ c.right).length) hc)
    by_cases he : c.left ++ c.right = []
    · obtain ⟨hl, hr⟩ := List.append_eq_nil_iff.mp he
      simp only [hl, hr, List.append_nil] at hlen ⊢
      exact ih hlen
    · rcases hG c hc with hl | hr
      · rw [hl, List.nil_append] at he hle
        refine ⟨x₁ ++ x₂, c.right, x₃, by simp [hl], hu, List.length_pos_iff.mpr he, ?_⟩
        omega
      · rw [hr, List.append_nil] at he hle
        refine ⟨x₁, c.left, x₂ ++ x₃, by simp [hr], by simpa using hu,
          List.length_pos_iff.mpr he, ?_⟩
        omega

end TotalContextualGrammar

namespace Language

/-- A factor of `l₁ ++ c :: l₂` avoiding `c` is a factor of `l₁` or of `l₂`. -/
private theorem infix_of_append_cons {l₁ l₂ x₁ u x₂ : List T} {c : T}
    (h : x₁ ++ u ++ x₂ = l₁ ++ c :: l₂) (hc : c ∉ u) : u <:+: l₁ ∨ u <:+: l₂ := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · rcases List.append_eq_append_iff.mp h2 with ⟨e, rfl, -⟩ | ⟨d, rfl, h3⟩
    · exact .inl ⟨x₁, e, by simp⟩
    · cases d with
      | nil => exact .inl ⟨x₁, [], by simp⟩
      | cons d₀ ds =>
        obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp (h3.trans (List.cons_append ..))
        exact absurd (List.mem_append_right _ List.mem_cons_self) hc
  · cases c' with
    | nil =>
      cases u with
      | nil => exact .inr List.nil_infix
      | cons u₀ us =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        exact absurd (h2.1 ▸ List.mem_cons_self) hc
    | cons c₀ cs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact .inr ⟨cs, x₂, by rw [h2.2, List.append_assoc]⟩

/-- A language containing every `aⁿcbⁿ`, all of whose words have as many `a` as `b` and exactly
one `c`, lacks the one-sided bounded step property. -/
theorem not_hasOneSidedBoundedStep_of_wrapCenter [DecidableEq T] {a b c : T} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {L : _root_.Language T}
    (hmem : ∀ n, List.replicate n a ++ c :: List.replicate n b ∈ L)
    (hinv : ∀ w ∈ L, w.count a = w.count b ∧ w.count c = 1) :
    ¬ HasOneSidedBoundedStep L := by
  rintro ⟨p, hp⟩
  obtain ⟨x₁, u, x₂, hx, hL, hpos, -⟩ := hp _ (hmem (p + 1)) (by simp; omega)
  have hcL := hinv _ hL
  simp only [List.count_append] at hcL
  have hca := congrArg (List.count a) hx
  have hcb := congrArg (List.count b) hx
  have hcc := congrArg (List.count c) hx
  simp [List.count_append, List.count_replicate, hab, hac, hbc, hab.symm,
    hac.symm, hbc.symm] at hca hcb hcc
  have hcu : u.count c = 0 := by omega
  have hab' : u.count a = u.count b := by omega
  rcases infix_of_append_cons hx.symm (List.count_eq_zero.mp hcu) with h | h
  · have h1 : u.count b = 0 := List.count_eq_zero.mpr fun hb =>
      hab (List.eq_of_mem_replicate (h.subset hb)).symm
    have h2 : u.count a = u.length := List.count_eq_length.mpr fun x hx =>
      (List.eq_of_mem_replicate (h.subset hx)).symm
    omega
  · have h1 : u.count a = 0 := List.count_eq_zero.mpr fun ha =>
      hab (List.eq_of_mem_replicate (h.subset ha))
    have h2 : u.count b = u.length := List.count_eq_length.mpr fun x hx =>
      (List.eq_of_mem_replicate (h.subset hx)).symm
    omega

/-- The grammar without choice with axiom `c` and context `a$b`. -/
def wrapCenterGrammar (a b c : T) : ContextualGrammar T :=
  ContextualGrammar.withoutChoice [[c]] [⟨[a], [b]⟩]

theorem replicate_mem_wrapCenterGrammar (m : ContextualMode) (a b c : T) (n : ℕ) :
    List.replicate n a ++ c :: List.replicate n b ∈ (wrapCenterGrammar a b c).language m := by
  induction n with
  | zero => exact ContextualGrammar.mem_language_of_mem_axioms _ (by simp [wrapCenterGrammar,
      ContextualGrammar.withoutChoice])
  | succ n ih =>
    have hext : (wrapCenterGrammar a b c).ExternalStep
        (List.replicate n a ++ c :: List.replicate n b)
        (List.replicate (n + 1) a ++ c :: List.replicate (n + 1) b) :=
      ⟨_, List.mem_singleton_self _, trivial, by
        simp only [WordContext.adjoin, ContextualRule.unrestricted, List.replicate_succ,
          List.cons_append, List.nil_append, List.append_assoc]
        rw [← List.replicate_succ, List.replicate_succ']⟩
    refine (wrapCenterGrammar a b c).mem_language_of_step ih ?_
    cases m
    · exact hext
    · exact hext.internalStep

theorem count_of_mem_wrapCenterGrammar [DecidableEq T] {m : ContextualMode} {a b c : T}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {w : List T}
    (hw : w ∈ (wrapCenterGrammar a b c).language m) : w.count a = w.count b ∧ w.count c = 1 := by
  refine (wrapCenterGrammar a b c).language_ind
    (P := fun w => w.count a = w.count b ∧ w.count c = 1) (fun u hu => ?_)
    (fun u v _ hstep ih => ?_) hw
  · simp only [wrapCenterGrammar, ContextualGrammar.withoutChoice, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    subst hu
    simp [hac.symm, hbc.symm]
  · have hctx : ∀ r ∈ (wrapCenterGrammar a b c).rules, r.context = ⟨[a], [b]⟩ := by
      intro r hr
      simp only [wrapCenterGrammar, ContextualGrammar.withoutChoice, List.map_cons,
        List.map_nil, List.mem_singleton] at hr
      subst hr
      rfl
    cases m
    · obtain ⟨r, hr, -, rfl⟩ := hstep
      rw [hctx r hr]
      simp only [WordContext.adjoin, List.count_append] at ih ⊢
      simp [hab, hac, hbc, hab.symm]
      omega
    · obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ :=
        (ContextualGrammar.internalStep_iff _).mp hstep
      rw [hctx r hr]
      simp only [WordContext.adjoin, List.count_append] at ih ⊢
      simp [hab, hac, hbc, hab.symm]
      omega

/-- **Theorem 4.3, item 1** (`EC - rlTC ≠ ∅`, `IC - rlTC ≠ ∅`) [EhrenfeuchtPaunRozenberg1997]:
for pairwise distinct letters `a, b, c`, the grammar without choice with axiom `c` and context
`a$b` generates, in either mode, a language that is not generated by any total contextual grammar
with one-sided contexts. -/
theorem wrapCenter_mem_withoutChoice_not_oneSidedTotal (m : ContextualMode) {a b c : T}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsContextualLanguage m (· = ⊤) ((wrapCenterGrammar a b c).language m) ∧
      ∀ G : TotalContextualGrammar T, G.IsOneSided →
        G.language ≠ (wrapCenterGrammar a b c).language m := by
  classical
  refine ⟨⟨wrapCenterGrammar a b c, fun r hr => ?_, rfl⟩, fun G hG hL => ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    rfl
  · have h := hG.hasOneSidedBoundedStep
    rw [hL] at h
    exact not_hasOneSidedBoundedStep_of_wrapCenter hab hac hbc
      (replicate_mem_wrapCenterGrammar m a b c)
      (fun w hw => count_of_mem_wrapCenterGrammar hab hac hbc hw) h

end Language

end Cslib
