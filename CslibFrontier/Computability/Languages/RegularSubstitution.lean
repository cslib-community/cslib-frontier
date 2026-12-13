/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.LanguageHom
public import Mathlib.Computability.DFA

import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Regular substitutions

A substitution `τ : α → Language β` is *regular* if every `τ a` is regular [Yu1997, §4.2].
Yu's Theorem 4.4 states that the regular languages are closed under regular substitution and
inverse regular substitution.

## Main definitions

* `Language.substPreimage τ L`: the inverse substitution, the words `u` such that some word of
  `substWord τ u` lies in `L`.

## Main results

* `Language.IsRegular.subst`: over a finite alphabet, the image of a regular language under a
  regular substitution is regular [Yu1997, §4.2, Theorem 4.4].
* `Language.IsRegular.subst_of_finite`: the case of finite substitutions [Yu1997, §4.2,
  Theorem 4.3 (5)].
* `Language.IsRegular.substPreimage`: the inverse image of a regular language under any
  substitution is regular [Yu1997, §4.2, Theorem 4.4]. Regularity of `τ` is not needed, so this
  also covers inverse finite substitution (Theorem 4.3 (7)).

## Implementation notes

Yu realizes regular substitutions by finite transductions. For the image, we build an `εNFA` that
simulates a DFA `M` for `L` and, on each letter `a` of a word of `L`, runs a DFA for `τ a` on the
corresponding factor of the output: from a state `q` of `M` it guesses `a` by an ε-move, reads a
word of `τ a`, and returns by an ε-move to `M.step q a`. For the inverse image, a DFA on sets of
states of `M` tracks all states that `M` reaches on some word of `substWord τ u`.
-/

@[expose] public section

namespace Language

variable {α β : Type*}

/-- The inverse of a substitution `τ` applied to `L`: the words `u` such that some word of
`substWord τ u` lies in `L`. -/
def substPreimage (τ : α → Language β) (L : Language β) : Language α :=
  {u | ∃ v ∈ substWord τ u, v ∈ L}

theorem mem_substPreimage {τ : α → Language β} {L : Language β} {u : List α} :
    u ∈ substPreimage τ L ↔ ∃ v ∈ substWord τ u, v ∈ L :=
  Iff.rfl

/-- **Closure under inverse substitution** [Yu1997, §4.2, Theorem 4.4]: the inverse image of a
regular language under any substitution is regular. -/
theorem IsRegular.substPreimage (τ : α → Language β) {L : Language β} (hL : L.IsRegular) :
    (Language.substPreimage τ L).IsRegular := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  let D : DFA α (Set σ) :=
    { step := fun S a => {q | ∃ p ∈ S, ∃ w ∈ τ a, M.evalFrom p w = q}
      start := {M.start}
      accept := {S | ∃ q ∈ S, q ∈ M.accept} }
  have key : ∀ u, D.eval u = {q | ∃ v ∈ substWord τ u, M.eval v = q} := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      ext q
      simp [D, mem_one, eq_comm]
    | append_singleton u a ih =>
      ext q
      rw [DFA.eval_append_singleton, ih, substWord_append, substWord_singleton]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩
        exact ⟨v ++ w, append_mem_mul hv hw, by rw [DFA.eval, DFA.evalFrom_of_append]⟩
      · rintro ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, w, hw, by rw [DFA.eval, DFA.evalFrom_of_append]⟩
  refine ⟨Set σ, inferInstance, D, ?_⟩
  ext u
  rw [DFA.mem_accepts, key, mem_substPreimage]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hacc⟩
    exact ⟨v, hv, hacc⟩
  · rintro ⟨v, hv, hacc⟩
    exact ⟨_, ⟨v, hv, rfl⟩, hacc⟩

section Image

variable {σ : Type*} {τs : α → Type*} (M : DFA α σ) (D : ∀ a, DFA β (τs a))

/-- The εNFA for the image of `L(M)` under the substitution `a ↦ L(D a)`. In state `inl q` it
simulates `M` in state `q`; in state `inr (q, a, r)` it reads a word of `L(D a)`, with `D a` in
state `r`, before returning to `inl (M.step q a)`. -/
private def substENFA : εNFA β (σ ⊕ (σ × Σ a, τs a)) where
  step
    | .inl q, none => Set.range fun a => .inr (q, ⟨a, (D a).start⟩)
    | .inl _, some _ => ∅
    | .inr (q, ⟨a, r⟩), none => {s | r ∈ (D a).accept ∧ s = .inl (M.step q a)}
    | .inr (q, ⟨a, r⟩), some b => {.inr (q, ⟨a, (D a).step r b⟩)}
  start := {.inl M.start}
  accept := {s | ∃ q ∈ M.accept, s = .inl q}

private theorem isPath_inner (q : σ) (a : α) (w : List β) (r : τs a) :
    (substENFA M D).IsPath (.inr (q, ⟨a, r⟩)) (.inr (q, ⟨a, (D a).evalFrom r w⟩))
      (w.map some) := by
  induction w generalizing r with
  | nil => exact .nil _
  | cons b w ih => exact .cons _ _ _ _ _ rfl (ih ((D a).step r b))

variable {M D} {τ : α → Language β}

private theorem exists_isPath (hD : ∀ a, (D a).accepts = τ a) (u : List α) (q : σ) (v : List β)
    (hv : v ∈ substWord τ u) :
    ∃ x : List (Option β), x.reduceOption = v ∧
      (substENFA M D).IsPath (.inl q) (.inl (M.evalFrom q u)) x := by
  induction u generalizing q v with
  | nil =>
    rw [substWord_nil, mem_one] at hv
    exact ⟨[], by rw [hv]; rfl, .nil _⟩
  | cons a u ih =>
    rw [substWord_cons, mem_mul] at hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
    obtain ⟨x, hx, hpath⟩ := ih (M.step q a) v₂ hv₂
    rw [← hD a] at hv₁
    refine ⟨none :: (v₁.map some ++ none :: x), ?_, ?_⟩
    · have hmap : (v₁.map some).reduceOption = v₁ := by
        simp [List.reduceOption, List.filterMap_map]
      rw [List.reduceOption_cons_of_none, List.reduceOption_append, List.reduceOption_cons_of_none,
        hx, hmap]
    · refine .cons _ _ _ _ _ ⟨a, rfl⟩ ?_
      refine (εNFA.isPath_append _).mpr ⟨_, isPath_inner M D q a v₁ (D a).start, ?_⟩
      exact .cons _ _ _ _ _ ⟨hv₁, rfl⟩ hpath

/-- What a path of `substENFA M D` ending in `inl qf` says about its start and its label. -/
private def PathSpec (M : DFA α σ) (D : ∀ a, DFA β (τs a)) (τ : α → Language β) (qf : σ) :
    σ ⊕ (σ × Σ a, τs a) → List (Option β) → Prop
  | .inl q, x => ∃ u, M.evalFrom q u = qf ∧ x.reduceOption ∈ substWord τ u
  | .inr (q, ⟨a, r⟩), x => ∃ u w v, M.evalFrom (M.step q a) u = qf ∧
      (D a).evalFrom r w ∈ (D a).accept ∧ v ∈ substWord τ u ∧ x.reduceOption = w ++ v

private theorem pathSpec_of_isPath (hD : ∀ a, (D a).accepts = τ a) {s t : σ ⊕ (σ × Σ a, τs a)}
    {x : List (Option β)} (h : (substENFA M D).IsPath s t x) {qf : σ} (ht : t = .inl qf) :
    PathSpec M D τ qf s x := by
  induction h with
  | nil s =>
    subst ht
    exact ⟨[], rfl, by rw [substWord_nil, mem_one]; rfl⟩
  | cons t s _ c x hstep _ ih =>
    have ih := ih ht
    rcases s with q | ⟨q, a, r⟩ <;> rcases c with _ | b
    · obtain ⟨a, rfl⟩ := hstep
      obtain ⟨u, w, v, hu, hw, hv, hx⟩ := ih
      refine ⟨a :: u, hu, ?_⟩
      rw [List.reduceOption_cons_of_none, hx, substWord_cons]
      exact append_mem_mul (by rw [← hD a]; exact hw) hv
    · exact hstep.elim
    · obtain ⟨hr, rfl⟩ := hstep
      obtain ⟨u, hu, hx⟩ := ih
      exact ⟨u, [], _, hu, hr, hx, by rw [List.reduceOption_cons_of_none]; rfl⟩
    · obtain rfl := hstep
      obtain ⟨u, w, v, hu, hw, hv, hx⟩ := ih
      exact ⟨u, b :: w, v, hu, hw, hv, by rw [List.reduceOption_cons_of_some, hx]; rfl⟩

private theorem accepts_substENFA (hD : ∀ a, (D a).accepts = τ a) :
    (substENFA M D).accepts = subst τ M.accepts := by
  ext v
  rw [εNFA.mem_accepts_iff_exists_path, mem_subst]
  constructor
  · rintro ⟨s₁, s₂, x, hs₁, ⟨qf, hqf, rfl⟩, rfl, hpath⟩
    obtain rfl : s₁ = .inl M.start := hs₁
    obtain ⟨u, hu, hx⟩ := pathSpec_of_isPath hD hpath rfl
    exact ⟨u, by rw [DFA.mem_accepts, DFA.eval, hu]; exact hqf, hx⟩
  · rintro ⟨u, hu, hv⟩
    obtain ⟨x, hx, hpath⟩ := exists_isPath hD u M.start v hv
    exact ⟨_, _, x, rfl, ⟨_, hu, rfl⟩, hx, hpath⟩

end Image

/-- **Closure under regular substitution** [Yu1997, §4.2, Theorem 4.4]: over a finite alphabet,
the image of a regular language under a substitution whose images of letters are regular is
regular. -/
theorem IsRegular.subst [Finite α] {τ : α → Language β} (hτ : ∀ a, (τ a).IsRegular)
    {L : Language α} (hL : L.IsRegular) : (Language.subst τ L).IsRegular := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨σ, _, M, rfl⟩ := hL
  choose τs hfin D hD using hτ
  rw [← accepts_substENFA hD, ← εNFA.toNFA_correct, ← NFA.toDFA_correct]
  exact isRegular_iff.mpr ⟨_, inferInstance, _, rfl⟩

/-- **Closure under finite substitution** [Yu1997, §4.2, Theorem 4.3 (5)]: over a finite alphabet,
the image of a regular language under a substitution whose images of letters are finite is
regular. -/
theorem IsRegular.subst_of_finite [Finite α] {τ : α → Language β} (hτ : ∀ a, (τ a).Finite)
    {L : Language α} (hL : L.IsRegular) : (Language.subst τ L).IsRegular :=
  hL.subst fun a => Cslib.Language.IsRegular.of_finite (hτ a)

end Language

end
