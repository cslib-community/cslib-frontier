/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.Shuffle
import Mathlib.Data.Set.Finite.Lattice

import CslibFrontier.Foundations.Data.List.Append

public import CslibFrontier.Computability.Languages.LanguageHom

/-!
# External contextual languages with choice under finite substitution

Lemma 2.13 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997] states closure of
the contextual families under finite substitution. For `ECC` this follows from the EBS
characterization (Lemma 2.1): if every letter is replaced by words of length at most `M`, the EBS
constant `p` becomes `M · p`.

## Main results

* `Cslib.HasExternalBoundedStep.substImage`: finite substitutions on a finite alphabet preserve
  the external bounded step property.
* `Cslib.IsContextualLanguage.external_substImage`: `ECC` is closed under finite (even erasing)
  substitution.
* `Cslib.IsContextualLanguage.external_withoutChoice_substImage`: so is `EC`, by substituting in
  the axioms and contexts of a grammar without choice.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

private theorem length_flatten_le {σ : T → _root_.Language T} {M : ℕ}
    (hM : ∀ t, ∀ w ∈ σ t, w.length ≤ M) {x : List T} {ws : List (List T)}
    (h : List.Forall₂ (fun t u => u ∈ σ t) x ws) : ws.flatten.length ≤ M * x.length := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    have := hM _ _ hab
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- Finite substitutions on a finite alphabet preserve the external bounded step property. A
reduction step whose removed letters are all replaced by the empty word is repeated on the shorter
preimage. -/
theorem HasExternalBoundedStep.substImage [Finite T] {L : _root_.Language T}
    (hL : HasExternalBoundedStep L) (σ : T → _root_.Language T) (hσ : ∀ t, (σ t).Finite) :
    HasExternalBoundedStep (_root_.Language.subst σ L) := by
  obtain ⟨M, hM⟩ := ((Set.finite_iUnion hσ).image List.length).bddAbove
  have hM' : ∀ t, ∀ w ∈ σ t, w.length ≤ M :=
    fun t w hw => hM ⟨w, Set.mem_iUnion.mpr ⟨t, hw⟩, rfl⟩
  obtain ⟨p, hp⟩ := hL
  refine ⟨M * p, ?_⟩
  suffices key : ∀ n, ∀ x ∈ L, x.length = n → ∀ ws : List (List T),
      List.Forall₂ (fun t u => u ∈ σ t) x ws → M * p < ws.flatten.length →
      ∃ y ∈ _root_.Language.subst σ L, ∃ u v : List T, ws.flatten = u ++ y ++ v ∧
        0 < (u ++ v).length ∧ (u ++ v).length ≤ M * p by
    intro w hw hlen
    simp only [_root_.Language.mem_subst, _root_.Language.mem_substWord_iff] at hw
    obtain ⟨x, hx, ws, hws, rfl⟩ := hw
    exact key _ x hx rfl ws hws hlen
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn ws hws hlen
  have hxlen : p < x.length := by
    by_contra hcon
    have := length_flatten_le hM' hws
    have := Nat.mul_le_mul_left M (Nat.le_of_not_lt hcon)
    omega
  obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp x hx hxlen
  obtain ⟨wuy, wv, rfl, huy, hv⟩ := List.Forall₂.exists_append_right hws
  obtain ⟨wu, wy, rfl, hu, hy'⟩ := List.Forall₂.exists_append_right huy
  have hlu := length_flatten_le hM' hu
  have hlv := length_flatten_le hM' hv
  simp only [List.flatten_append] at hlen ⊢
  by_cases hz : (wu.flatten ++ wv.flatten).length = 0
  · rw [List.length_append] at hz
    have h1 : wu.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : wv.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [h1, h2, List.nil_append, List.append_nil] at hlen ⊢
    simp only [List.length_append] at hpos hn
    exact ih y.length (by omega) y hy rfl wy hy' hlen
  · refine ⟨wy.flatten, _root_.Language.mem_subst.mpr ⟨y, hy,
      _root_.Language.mem_substWord_iff.mpr ⟨wy, hy', rfl⟩⟩, wu.flatten, wv.flatten,
      rfl, by omega, ?_⟩
    have := Nat.mul_le_mul_left M hle
    simp only [List.length_append, Nat.mul_add] at this ⊢
    omega

/-- **Lemma 2.13** (finite substitution, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over a finite
alphabet, external contextual languages with arbitrary choice are closed under finite (even
erasing) substitution. The proof goes through the EBS characterization (Lemma 2.1). -/
theorem IsContextualLanguage.external_substImage [Finite T] {L : _root_.Language T}
    (hL : IsContextualLanguage .external (fun _ => True) L) (σ : T → _root_.Language T)
    (hσ : ∀ t, (σ t).Finite) :
    IsContextualLanguage .external (fun _ => True) (_root_.Language.subst σ L) :=
  isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    ((isContextualLanguage_external_iff_hasExternalBoundedStep.mp hL).substImage σ hσ)

/-- All words obtained from `x` by replacing every letter `t` by a word of the list `σ t`. -/
def substWords (σ : T → List (List T)) : List T → List (List T)
  | [] => [[]]
  | a :: x => (σ a).flatMap fun w => (substWords σ x).map (w ++ ·)

theorem mem_substWords {σ : T → List (List T)} {x z : List T} :
    z ∈ substWords σ x ↔
      ∃ ws : List (List T), List.Forall₂ (fun t u => u ∈ σ t) x ws ∧ z = ws.flatten := by
  induction x generalizing z with
  | nil =>
    simp only [substWords, List.mem_singleton, List.forall₂_nil_left_iff, exists_eq_left,
      List.flatten_nil]
  | cons a x ih =>
    simp only [substWords, List.mem_flatMap, List.mem_map, ih, List.forall₂_cons_left_iff]
    constructor
    · rintro ⟨w, hw, z', ⟨ws, hws, rfl⟩, rfl⟩
      exact ⟨w :: ws, ⟨w, ws, hw, hws, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, ws, hw, hws, rfl⟩, rfl⟩
      exact ⟨w, hw, _, ⟨ws, hws, rfl⟩, rfl⟩

/-- The image of a contextual grammar under the finite substitution given by `σ`: substitute in
every axiom and on both sides of every context, in all possible ways. -/
def ContextualGrammar.substGrammar (G : ContextualGrammar T) (σ : T → List (List T)) :
    ContextualGrammar T :=
  ⟨G.axioms.flatMap (substWords σ),
    G.rules.flatMap fun r => (substWords σ r.context.left).flatMap fun l =>
      (substWords σ r.context.right).map fun r' => ⟨⊤, ⟨l, r'⟩⟩⟩

theorem ContextualGrammar.hasSelectorFamily_substGrammar (G : ContextualGrammar T)
    (σ : T → List (List T)) : (G.substGrammar σ).HasSelectorFamily (· = ⊤) := by
  intro r hr
  simp only [substGrammar, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
  rfl

/-- For a grammar without choice, the external language of the substituted grammar is the
substitution image of the external language. -/
theorem ContextualGrammar.language_external_substGrammar {G : ContextualGrammar T}
    (hG : G.HasSelectorFamily (· = ⊤)) (σ : T → List (List T)) :
    (G.substGrammar σ).language .external =
      _root_.Language.subst (fun t => {w | w ∈ σ t}) (G.language .external) := by
  let τ : T → _root_.Language T := fun t => {w | w ∈ σ t}
  refine _root_.Language.ext fun z => ?_
  change z ∈ (G.substGrammar σ).language .external ↔
    z ∈ _root_.Language.subst τ (G.language .external)
  rw [_root_.Language.mem_subst (τ := τ) (L := G.language .external) (v := z)]
  simp only [_root_.Language.mem_substWord_iff]
  constructor
  · intro hz
    refine (G.substGrammar σ).language_ind
      (P := fun z => ∃ x ∈ G.language .external, ∃ ws : List (List T),
        List.Forall₂ (fun t w => w ∈ σ t) x ws ∧ ws.flatten = z)
      ?_ ?_ hz
    · intro a' ha'
      obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp ha'
      obtain ⟨ws, hws, rfl⟩ := mem_substWords.mp hz
      exact ⟨a, G.mem_language_of_mem_axioms ha, ws, hws, rfl⟩
    · rintro u v - ⟨r', hr', -, rfl⟩ ⟨x, hx, ws, hws, rfl⟩
      simp only [substGrammar, List.mem_flatMap, List.mem_map] at hr'
      obtain ⟨r, hr, l, hl, rr, hrr, rfl⟩ := hr'
      obtain ⟨wl, hwl, rfl⟩ := mem_substWords.mp hl
      obtain ⟨wr, hwr, rfl⟩ := mem_substWords.mp hrr
      refine ⟨r.context.adjoin x, G.mem_language_of_step hx
        ⟨r, hr, by rw [hG r hr]; trivial, rfl⟩, wl ++ ws ++ wr,
        List.rel_append (List.rel_append hwl hws) hwr, ?_⟩
      simp [WordContext.adjoin]
  · rintro ⟨x, hx, ws, hws, rfl⟩
    refine G.language_ind (P := fun x => ∀ ws : List (List T),
      List.Forall₂ (fun t u => u ∈ {w | w ∈ σ t}) x ws →
        ws.flatten ∈ (G.substGrammar σ).language .external) ?_ ?_ hx ws hws
    · intro a ha ws hws
      exact (G.substGrammar σ).mem_language_of_mem_axioms
        (List.mem_flatMap.mpr ⟨a, ha, mem_substWords.mpr ⟨ws, hws, rfl⟩⟩)
    · rintro u v - ⟨r, hr, -, rfl⟩ ih ws hws
      obtain ⟨wlu, wr, rfl, hlu, hwr⟩ := List.Forall₂.exists_append_right hws
      obtain ⟨wl, wu, rfl, hwl, hwu⟩ := List.Forall₂.exists_append_right hlu
      refine (G.substGrammar σ).mem_language_of_step (ih wu hwu)
        ⟨⟨⊤, ⟨wl.flatten, wr.flatten⟩⟩, ?_, trivial, by simp [WordContext.adjoin]⟩
      simp only [substGrammar, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, _, mem_substWords.mpr ⟨wl, hwl, rfl⟩, _,
        mem_substWords.mpr ⟨wr, hwr, rfl⟩, rfl⟩

/-- **Lemma 2.13** (finite substitution, `EC`) [EhrenfeuchtPaunRozenberg1997]: external
contextual languages without choice are closed under finite (even erasing) substitution. -/
theorem IsContextualLanguage.external_withoutChoice_substImage {L : _root_.Language T}
    (hL : IsContextualLanguage .external (· = ⊤) L) (σ : T → _root_.Language T)
    (hσ : ∀ t, (σ t).Finite) :
    IsContextualLanguage .external (· = ⊤) (_root_.Language.subst σ L) := by
  obtain ⟨G, hG, rfl⟩ := hL
  let σ' : T → List (List T) := fun t => (hσ t).toFinset.toList
  have hσ' : (fun t => {w | w ∈ σ' t}) = σ := by
    funext t
    ext w
    simp only [σ', Finset.mem_toList, Set.mem_ofPred_eq]
    exact (hσ t).mem_toFinset
  refine ⟨G.substGrammar σ', G.hasSelectorFamily_substGrammar σ', ?_⟩
  rw [G.language_external_substGrammar hG σ', hσ']

end Cslib
