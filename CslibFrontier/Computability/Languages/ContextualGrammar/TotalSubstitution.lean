/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.Total
public import CslibFrontier.Computability.Languages.ContextualGrammar.Shuffle
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

import CslibFrontier.Foundations.Data.List.Append

public import CslibFrontier.Computability.Languages.LanguageHom

/-!
# Total contextual languages are closed under substitution

Lemma 2.12 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997]: over a finite
alphabet, substituting total contextual languages for the letters of a total contextual language
gives a total contextual language. The proof goes through the IBS characterization (Lemma 2.2).

## Main results

* `Cslib.HasInternalBoundedStep.substImage`: substitution of languages with the IBS property
  preserves the IBS property.
* `Cslib.IsTotalContextualLanguage.substImage`: Lemma 2.12.

## Proof

Let `p₀` and `pₜ` be IBS constants of `L` and of the languages `σ(t)`, and `q ≥ pₜ` for all `t`.
A word `x ∈ σ(y)`, `y ∈ L`, longer than `p₀ q + q` either contains the image of a letter `t` of
length more than `pₜ`, which can be shortened inside `σ(t)`, or `|y| > p₀`, and a reduction step
of `y` is mapped to one of `x`. If the latter removes only letters substituted by the empty word,
the argument is repeated on the shorter preimage (the printed proof overlooks this case).
-/

public section

namespace Cslib

variable {T : Type*}

/-- Either some substituted word is longer than the bound for its letter, or all of them are
within their bounds. -/
private theorem long_or_bounded {σ : T → _root_.Language T} {P : T → ℕ} {y : List T}
    {ws : List (List T)} (h : List.Forall₂ (fun t u => u ∈ σ t) y ws) :
    (∃ y₁ t y₂ A w B, y = y₁ ++ t :: y₂ ∧ ws = A ++ w :: B ∧
        List.Forall₂ (fun t u => u ∈ σ t) y₁ A ∧ w ∈ σ t ∧
        List.Forall₂ (fun t u => u ∈ σ t) y₂ B ∧ P t < w.length) ∨
      List.Forall₂ (fun t u => u ∈ σ t ∧ u.length ≤ P t) y ws := by
  induction h with
  | nil => exact .inr .nil
  | @cons t w y ws htw hrest ih =>
    by_cases hlong : P t < w.length
    · exact .inl ⟨[], t, y, [], w, ws, rfl, rfl, .nil, htw, hrest, hlong⟩
    · rcases ih with ⟨y₁, t', y₂, A, w', B, rfl, rfl, h₁, hw', h₂, hl⟩ | hb
      · exact .inl ⟨t :: y₁, t', y₂, w :: A, w', B, rfl, rfl, .cons htw h₁, hw', h₂, hl⟩
      · exact .inr (.cons ⟨htw, by omega⟩ hb)

private theorem length_flatten_le' {σ : T → _root_.Language T} {P : T → ℕ} {q : ℕ}
    (hq : ∀ t, P t ≤ q) {y : List T} {ws : List (List T)}
    (h : List.Forall₂ (fun t u => u ∈ σ t ∧ u.length ≤ P t) y ws) :
    ws.flatten.length ≤ q * y.length := by
  induction h with
  | nil => simp
  | cons htw _ ih =>
    have := htw.2.trans (hq _)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

private theorem forall₂_weaken {σ : T → _root_.Language T} {P : T → ℕ} {y : List T}
    {ws : List (List T)} (h : List.Forall₂ (fun t u => u ∈ σ t ∧ u.length ≤ P t) y ws) :
    List.Forall₂ (fun t u => u ∈ σ t) y ws :=
  h.imp fun _ _ h => h.1

/-- Substituting languages with the IBS property, over a finite alphabet, for the letters of a
language with the IBS property gives a language with the IBS property. -/
theorem HasInternalBoundedStep.substImage [Finite T] {L : _root_.Language T}
    (hL : HasInternalBoundedStep L) (σ : T → _root_.Language T)
    (hσ : ∀ t, HasInternalBoundedStep (σ t)) :
    HasInternalBoundedStep (_root_.Language.subst σ L) := by
  classical
  choose P hP using hσ
  obtain ⟨q, hq⟩ := (Set.finite_range P).bddAbove
  have hq' : ∀ t, P t ≤ q := fun t => hq ⟨t, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hL
  refine ⟨p₀ * q + q, ?_⟩
  suffices key : ∀ n, ∀ y ∈ L, y.length = n → ∀ ws : List (List T),
      List.Forall₂ (fun t u => u ∈ σ t) y ws → p₀ * q + q < ws.flatten.length →
      ∃ x₁ u x₂ v x₃ : List T, ws.flatten = x₁ ++ u ++ x₂ ++ v ++ x₃ ∧
        x₁ ++ x₂ ++ x₃ ∈ _root_.Language.subst σ L ∧ 0 < (u ++ v).length ∧
          (u ++ v).length ≤ p₀ * q + q by
    intro w hw hlen
    simp only [_root_.Language.mem_subst, _root_.Language.mem_substWord_iff] at hw
    obtain ⟨y, hy, ws, hws, rfl⟩ := hw
    exact key _ y hy rfl ws hws hlen
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy hn ws hws hlen
  rcases long_or_bounded (P := P) hws with
    ⟨y₁, t, y₂, A, w, B, rfl, rfl, hA, hw, hB, hlong⟩ | hbound
  · -- shorten the image of one letter inside `σ t`
    obtain ⟨z₁, u, z₂, v, z₃, rfl, hz, hpos, hle⟩ := hP t w hw hlong
    refine ⟨A.flatten ++ z₁, u, z₂, v, z₃ ++ B.flatten, by simp,
      _root_.Language.mem_subst.mpr ⟨_, hy, _root_.Language.mem_substWord_iff.mpr
        ⟨A ++ (z₁ ++ z₂ ++ z₃) :: B, List.rel_append hA (.cons hz hB), by simp⟩⟩, hpos, ?_⟩
    have := hq' t
    have := Nat.le_mul_of_pos_left q (show 0 < p₀ + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · -- reduce the preimage
    have hyp : p₀ < y.length := by
      by_contra hcon
      have := length_flatten_le' hq' hbound
      have := Nat.mul_le_mul_left q (Nat.le_of_not_lt hcon)
      rw [Nat.mul_comm q p₀] at this
      omega
    obtain ⟨y₁, u, y₂, v, y₃, rfl, hy', hpos, hle⟩ := hp₀ y hy hyp
    obtain ⟨W₁uy₂v, W₃, rfl, h₁, h₃⟩ := List.Forall₂.exists_append_right hbound
    obtain ⟨W₁uy₂, V, rfl, h₂, hV⟩ := List.Forall₂.exists_append_right h₁
    obtain ⟨W₁u, W₂, rfl, h₄, hW₂⟩ := List.Forall₂.exists_append_right h₂
    obtain ⟨W₁, U, rfl, hW₁, hU⟩ := List.Forall₂.exists_append_right h₄
    have hlU := length_flatten_le' hq' hU
    have hlV := length_flatten_le' hq' hV
    have hmem : (W₁ ++ W₂ ++ W₃).flatten ∈ _root_.Language.subst σ L :=
      _root_.Language.mem_subst.mpr ⟨_, hy', _root_.Language.mem_substWord_iff.mpr
        ⟨W₁ ++ W₂ ++ W₃, List.rel_append (List.rel_append (forall₂_weaken hW₁)
          (forall₂_weaken hW₂)) (forall₂_weaken h₃), rfl⟩⟩
    simp only [List.flatten_append] at hlen hmem ⊢
    by_cases hz : (U.flatten ++ V.flatten).length = 0
    · rw [List.length_append] at hz
      have hU0 : U.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hV0 : V.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [hU0, hV0, List.append_nil] at hlen ⊢
      simp only [List.length_append] at hpos hn
      have := ih (y₁ ++ y₂ ++ y₃).length (by simp only [List.length_append]; omega) _ hy' rfl
        (W₁ ++ W₂ ++ W₃) (List.rel_append (List.rel_append (forall₂_weaken hW₁)
          (forall₂_weaken hW₂)) (forall₂_weaken h₃)) (by simpa using hlen)
      simpa only [List.flatten_append] using this
    · refine ⟨W₁.flatten, U.flatten, W₂.flatten, V.flatten, W₃.flatten, by simp,
        by simpa [List.append_assoc] using hmem, by omega, ?_⟩
      have := Nat.mul_le_mul_left q hle
      simp only [List.length_append, Nat.mul_add] at this ⊢
      rw [Nat.mul_comm q p₀] at this
      omega

/-- **Lemma 2.12** [EhrenfeuchtPaunRozenberg1997]: over a finite alphabet, `TC` is closed under
substitution by total contextual languages. -/
theorem IsTotalContextualLanguage.substImage [Finite T] {L : _root_.Language T}
    (hL : IsTotalContextualLanguage L) (σ : T → _root_.Language T)
    (hσ : ∀ t, IsTotalContextualLanguage (σ t)) :
    IsTotalContextualLanguage (_root_.Language.subst σ L) :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr
    (hL.hasInternalBoundedStep.substImage σ fun t => (hσ t).hasInternalBoundedStep)

end Cslib
