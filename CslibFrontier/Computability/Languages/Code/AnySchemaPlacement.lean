/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaDeletion
public import CslibFrontier.Computability.Languages.Code.AnySchemaFlatten
import Mathlib.Order.Int.LeastGreatest

/-!
# Placements of factorizations

Condition `𝒫₁` of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, p. 523] asks for a
factorization of an output that matches a given factorization of the input. This file gives the
bookkeeping for such factorizations on word schemata of all index sets: where the factors of a
factorization sit in its concatenation. It contains no result of the source; the proofs are ours.

* `AnySchema.IsPlacement w I c F`: the partial map `F` is the concatenation of the words `w k`,
  `k ∈ I` (`I` convex), the word `w k` starting at the position `c k`. Placements can be shifted,
  reindexed, mirrored, restricted to a convex set of indices
  (`AnySchema.IsPlacement.restrict`) and glued (`AnySchema.IsPlacement.exists_glue`); two
  placements of the same words are shifts of each other (`AnySchema.IsPlacement.eq_shift`).
* `AnySchema.Block.start`, `AnySchema.Block.dom`: the translation and the index set of the index
  mapping described by a block.

## Main results

* `AnySchema.exists_isPlacement_flatten`: the concatenation `[φ]` of a factorization `φ` of any
  index set is, at some time, a placement of the factors of `φ`. Factors may be empty.
* `AnySchema.IsPlacement.segment`: restricting a placement of the factors of `φ` to a block gives
  a placement of the factors of the segment `φψ`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §3.
-/

@[expose] public section

namespace Cslib.Language.AnySchema

open Cslib.ωSequence

variable {α : Type*}

/-- The partial map `F` places the words `w k`, `k ∈ I`, one after the other: the word `w k`
occupies the positions `c k, …, c k + |w k| - 1`, and these are all positions of `F`. -/
structure IsPlacement (w : ℤ → List α) (I : Set ℤ) (c : ℤ → ℤ) (F : ℤ → Option α) : Prop where
  ordConnected : I.OrdConnected
  succ : ∀ k ∈ I, k + 1 ∈ I → c (k + 1) = c k + (w k).length
  get : ∀ k ∈ I, ∀ (t : ℕ) (ht : t < (w k).length), F (c k + t) = some (w k)[t]
  exists_of_isSome : ∀ p, (F p).isSome → ∃ k ∈ I, c k ≤ p ∧ p < c k + (w k).length

namespace IsPlacement

variable {w w' : ℤ → List α} {I J : Set ℤ} {c c' : ℤ → ℤ} {F G : ℤ → Option α}

theorem congr (h : IsPlacement w I c F) (hw : ∀ k ∈ I, w k = w' k) : IsPlacement w' I c F where
  ordConnected := h.ordConnected
  succ k hk hk' := hw k hk ▸ h.succ k hk hk'
  get k hk t ht := by
    have := h.get k hk t (by rwa [hw k hk])
    simp only [hw k hk] at this
    exact this
  exists_of_isSome p hp := by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome p hp
    exact ⟨k, hk, h₁, hw k hk ▸ h₂⟩

theorem shift (h : IsPlacement w I c F) (s : ℤ) :
    IsPlacement w I (fun k => c k - s) (fun p => F (p + s)) where
  ordConnected := h.ordConnected
  succ k hk hk' := by
    have := h.succ k hk hk'
    omega
  get k hk t ht := by
    rw [show c k - s + (t : ℤ) + s = c k + t by omega]
    exact h.get k hk t ht
  exists_of_isSome p hp := by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome _ hp
    exact ⟨k, hk, by omega, by omega⟩

theorem reindex (h : IsPlacement w I c F) (s : ℤ) :
    IsPlacement (fun j => w (s + j)) ((s + ·) ⁻¹' I) (fun j => c (s + j)) F where
  ordConnected := ⟨fun a ha b hb x hx => h.ordConnected.out ha hb ⟨by
    simpa using hx.1, by simpa using hx.2⟩⟩
  succ k hk hk' := by
    have := h.succ (s + k) hk (by simpa [add_assoc] using hk')
    simpa [add_assoc] using this
  get k hk t ht := h.get (s + k) hk t ht
  exists_of_isSome p hp := by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome p hp
    exact ⟨k - s, by simpa using hk, by simpa using h₁, by simpa using h₂⟩

/-- Dropping indices of empty words. -/
theorem of_subset (h : IsPlacement w I c F) (hJ : J.OrdConnected) (hJI : J ⊆ I)
    (hnil : ∀ k ∈ I, k ∉ J → w k = []) : IsPlacement w J c F where
  ordConnected := hJ
  succ k hk hk' := h.succ k (hJI hk) (hJI hk')
  get k hk := h.get k (hJI hk)
  exists_of_isSome p hp := by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome p hp
    by_cases hkJ : k ∈ J
    · exact ⟨k, hkJ, h₁, h₂⟩
    · simp only [hnil k hk hkJ, List.length_nil, Nat.cast_zero, add_zero] at h₂
      omega

/-- Two placements of the same words agree at one index, then at all of them. -/
theorem cut_eq (h : IsPlacement w I c F) (h' : IsPlacement w I c' G) {k₀ : ℤ} (hk₀ : k₀ ∈ I) :
    ∀ k ∈ I, c k = c' k + (c k₀ - c' k₀) := by
  have up : ∀ n : ℕ, k₀ + n ∈ I → c (k₀ + n) = c' (k₀ + n) + (c k₀ - c' k₀) := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      have e : k₀ + ((n + 1 : ℕ) : ℤ) = k₀ + n + 1 := by omega
      rw [e] at hn ⊢
      have hn' : k₀ + n ∈ I := h.ordConnected.out hk₀ hn ⟨by omega, by omega⟩
      rw [h.succ _ hn' hn, h'.succ _ hn' hn, ih hn']
      omega
  have down : ∀ n : ℕ, k₀ - n ∈ I → c (k₀ - n) = c' (k₀ - n) + (c k₀ - c' k₀) := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      have e : k₀ - ((n + 1 : ℕ) : ℤ) + 1 = k₀ - n := by omega
      have hn' : k₀ - n ∈ I := h.ordConnected.out hn hk₀ ⟨by omega, by omega⟩
      have h₁ := h.succ _ hn (by rwa [e])
      have h₂ := h'.succ _ hn (by rwa [e])
      rw [e, ih hn'] at h₁
      rw [e] at h₂
      omega
  intro k hk
  rcases le_total k₀ k with hle | hle
  · have := up (k - k₀).toNat (by rwa [show k₀ + ((k - k₀).toNat : ℤ) = k by omega])
    rwa [show k₀ + ((k - k₀).toNat : ℤ) = k by omega] at this
  · have := down (k₀ - k).toNat (by rwa [show k₀ - ((k₀ - k).toNat : ℤ) = k by omega])
    rwa [show k₀ - ((k₀ - k).toNat : ℤ) = k by omega] at this

/-- Two placements of the same words are shifts of each other. -/
theorem eq_shift (h : IsPlacement w I c F) (h' : IsPlacement w I c' G) {k₀ : ℤ} (hk₀ : k₀ ∈ I)
    (p : ℤ) : F p = G (p - (c k₀ - c' k₀)) := by
  have hc := h.cut_eq h' hk₀
  by_cases hp : (F p).isSome
  · obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome p hp
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, p = c k + t := ⟨(p - c k).toNat, by omega⟩
    have e₂ : c k + (t : ℤ) - (c k₀ - c' k₀) = c' k + t := by rw [hc k hk]; omega
    rw [e₂, h'.get k hk t (by omega), h.get k hk t (by omega)]
  · rw [Option.not_isSome_iff_eq_none.mp hp]
    refine (Option.not_isSome_iff_eq_none.mp fun hG => hp ?_).symm
    obtain ⟨k, hk, h₁, h₂⟩ := h'.exists_of_isSome _ hG
    obtain ⟨t, ht⟩ : ∃ t : ℕ, p - (c k₀ - c' k₀) = c' k + t :=
      ⟨(p - (c k₀ - c' k₀) - c' k).toNat, by omega⟩
    rw [show p = c k + t by rw [hc k hk]; omega, h.get k hk t (by omega)]
    rfl

open Classical in
/-- The restriction of `F` to the positions of the words `w k`, `k ∈ J`. -/
noncomputable def restrictTo (w : ℤ → List α) (J : Set ℤ) (c : ℤ → ℤ) (F : ℤ → Option α) :
    ℤ → Option α :=
  fun p => if ∃ k ∈ J, c k ≤ p ∧ p < c k + (w k).length then F p else none

theorem restrict (h : IsPlacement w I c F) (hJ : J.OrdConnected) (hJI : J ⊆ I) :
    IsPlacement w J c (restrictTo w J c F) where
  ordConnected := hJ
  succ k hk hk' := h.succ k (hJI hk) (hJI hk')
  get k hk t ht := by
    simp only [restrictTo]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨k, hk, by omega, by omega⟩)]
    exact h.get k (hJI hk) t ht
  exists_of_isSome p hp := by
    unfold restrictTo at hp
    split_ifs at hp with hc
    · exact hc
    · simp at hp

theorem mirror (h : IsPlacement w I c F) :
    IsPlacement (fun k => (w (-k)).reverse) (Neg.neg ⁻¹' I)
      (fun k => -(c (-k) + (w (-k)).length) + 1) (fun p => F (-p)) where
  ordConnected := ⟨fun a ha b hb x hx => h.ordConnected.out hb ha
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩⟩
  succ k hk hk' := by
    have := h.succ (-(k + 1)) hk' (by simpa [show -(k + 1) + 1 = -k by omega] using hk)
    rw [show -(k + 1) + 1 = -k by omega] at this
    simp only [List.length_reverse]
    omega
  get k hk t ht := by
    simp only [List.length_reverse] at ht
    have := h.get (-k) hk ((w (-k)).length - 1 - t) (by omega)
    rw [show -(-(c (-k) + ((w (-k)).length : ℤ)) + 1 + t) =
      c (-k) + (((w (-k)).length - 1 - t : ℕ) : ℤ) by omega, this, List.getElem_reverse]
  exists_of_isSome p hp := by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome _ hp
    exact ⟨-k, by simpa using hk, by simp only [neg_neg]; omega,
      by simp only [neg_neg, List.length_reverse]; omega⟩

theorem cut_mono (h : IsPlacement w I c F) {k k' : ℤ} (hk : k ∈ I) (hk' : k' ∈ I)
    (hle : k ≤ k') : c k ≤ c k' := by
  have : ∀ n : ℕ, k + n ∈ I → c k ≤ c (k + n) := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      rw [show k + ((n + 1 : ℕ) : ℤ) = k + n + 1 by omega] at hn ⊢
      have hn' : k + n ∈ I := h.ordConnected.out hk hn ⟨by omega, by omega⟩
      rw [h.succ _ hn' hn]
      have := ih hn'
      omega
  have := this (k' - k).toNat (by rwa [show k + ((k' - k).toNat : ℤ) = k' by omega])
  rwa [show k + ((k' - k).toNat : ℤ) = k' by omega] at this

/-- Empty words have the empty placement with constant cuts. -/
theorem of_forall_nil (hI : I.OrdConnected) (hw : ∀ k ∈ I, w k = []) (a : ℤ) :
    IsPlacement w I (fun _ => a) (fun _ => none) where
  ordConnected := hI
  succ k hk _ := by simp [hw k hk]
  get k hk t ht := by simp [hw k hk] at ht
  exists_of_isSome p hp := by simp at hp

/-- Gluing placements of the words before and from index `m` that meet. -/
theorem glue {m : ℤ} {c₁ c₂ : ℤ → ℤ} {F₁ F₂ : ℤ → Option α}
    (h₁ : IsPlacement w {k | k < m} c₁ F₁) (h₂ : IsPlacement w {k | m ≤ k} c₂ F₂)
    (hF : FullChannel.IsOrdSum F F₁ F₂) (hc : c₂ m = c₁ (m - 1) + (w (m - 1)).length) :
    IsPlacement w Set.univ (fun k => if k < m then c₁ k else c₂ k) F where
  ordConnected := Set.ordConnected_univ
  succ k _ _ := by
    by_cases hk : k + 1 < m
    · simp only [hk, show k < m by omega, ite_true]
      exact h₁.succ k (show k < m by omega) hk
    · by_cases hk' : k < m
      · simp only [hk, hk', ite_true, ite_false]
        rw [show k = m - 1 by omega, sub_add_cancel]
        exact hc
      · simp only [hk, hk', ite_false]
        exact h₂.succ k (show m ≤ k by omega) (show m ≤ k + 1 by omega)
  get k _ t ht := by
    by_cases hk : k < m
    · simp only [hk, ite_true, hF.2]
      have := h₁.get k hk t ht
      rw [this]
      rfl
    · simp only [hk, ite_false, hF.2]
      have := h₂.get k (show m ≤ k by omega) t ht
      have hn : F₁ (c₂ k + t) = none := Option.not_isSome_iff_eq_none.mp fun h' =>
        lt_irrefl _ (hF.1 _ _ h' (by rw [this]; rfl))
      rw [hn, this]
      rfl
  exists_of_isSome p hp := by
    rw [hF.2] at hp
    by_cases hp₁ : (F₁ p).isSome
    · obtain ⟨k, hk, hk₁, hk₂⟩ := h₁.exists_of_isSome p hp₁
      exact ⟨k, trivial, by simpa [show k < m from hk] using hk₁,
        by simpa [show k < m from hk] using hk₂⟩
    · have hp₂ : (F₂ p).isSome := by
        rw [Option.not_isSome_iff_eq_none.mp hp₁] at hp
        simpa using hp
      obtain ⟨k, hk, hk₁, hk₂⟩ := h₂.exists_of_isSome p hp₂
      have : ¬k < m := by simpa using hk
      exact ⟨k, trivial, by simpa [this] using hk₁, by simpa [this] using hk₂⟩

/-- Across empty words the cuts stay the same. -/
theorem cut_eq_of_nil (h : IsPlacement w I c F) {k k' : ℤ} (hk : k ∈ I) (hk' : k' ∈ I)
    (hle : k ≤ k') (hnil : ∀ j, k ≤ j → j < k' → w j = []) : c k' = c k := by
  have : ∀ n : ℕ, k + n ≤ k' → c (k + n) = c k := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      rw [show k + ((n + 1 : ℕ) : ℤ) = k + n + 1 by omega] at hn ⊢
      have hn' : k + n ∈ I := h.ordConnected.out hk hk' ⟨by omega, by omega⟩
      rw [h.succ _ hn' (h.ordConnected.out hk hk' ⟨by omega, hn⟩), ih (by omega),
        hnil _ (by omega) (by omega)]
      simp
  have := this (k' - k).toNat (by omega)
  rwa [show k + ((k' - k).toNat : ℤ) = k' by omega] at this

theorem eq_none_of_forall_nil (h : IsPlacement w I c F) (hw : ∀ k ∈ I, w k = []) :
    F = fun _ => none :=
  funext fun p => Option.not_isSome_iff_eq_none.mp fun hp => by
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome p hp
    simp only [hw k hk, List.length_nil, Nat.cast_zero, add_zero] at h₂
    omega

private theorem isSome_of_left {F F₁ F₂ : ℤ → Option α} (hF : FullChannel.IsOrdSum F F₁ F₂)
    {p : ℤ} (hp : (F₁ p).isSome) : (F p).isSome := by
  rw [hF.2]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp
  simp [ha]

private theorem isSome_of_right {F F₁ F₂ : ℤ → Option α} (hF : FullChannel.IsOrdSum F F₁ F₂)
    {p : ℤ} (hp : (F₂ p).isSome) : (F p).isSome := by
  rw [hF.2]
  cases F₁ p with
  | none => simpa using hp
  | some a => simp

/-- Across empty words before `m`, the end of a word is the end of the word at `m - 1`. -/
theorem cut_add_length_eq {m : ℤ} (h : IsPlacement w {k | k < m} c F) {k : ℤ} (hk : k < m)
    (hnil : ∀ j, k < j → j < m → w j = []) :
    c k + (w k).length = c (m - 1) + (w (m - 1)).length := by
  rcases eq_or_lt_of_le (show k ≤ m - 1 by omega) with h' | h'
  · rw [h']
  rw [hnil (m - 1) (by omega) (by omega), h.cut_eq_of_nil (show k + 1 < m by omega)
    (show m - 1 < m by omega) (by omega) fun j hj hj' => hnil j (by omega) (by omega),
    h.succ k hk (show k + 1 < m by omega)]
  simp

/-- Placements of the words before and from index `m` whose ordered union has convex domain
glue to a placement of all words. -/
theorem exists_glue {m : ℤ} {c₁ c₂ : ℤ → ℤ} {F₁ F₂ : ℤ → Option α}
    (h₁ : IsPlacement w {k | k < m} c₁ F₁) (h₂ : IsPlacement w {k | m ≤ k} c₂ F₂)
    (hF : FullChannel.IsOrdSum F F₁ F₂) (hconv : {p | (F p).isSome}.OrdConnected) :
    ∃ c, IsPlacement w Set.univ c F := by
  by_cases hn₁ : ∃ k, k < m ∧ w k ≠ []
  swap
  · push Not at hn₁
    have h₁' := of_forall_nil (w := w) (Set.ordConnected_Iio (a := m)) (fun k hk => hn₁ k hk)
      (c₂ m)
    rw [h₁.eq_none_of_forall_nil fun k hk => hn₁ k hk] at hF
    exact ⟨_, h₁'.glue h₂ hF (by simp [hn₁ (m - 1) (by omega)])⟩
  by_cases hn₂ : ∃ k, m ≤ k ∧ w k ≠ []
  swap
  · push Not at hn₂
    have h₂' := of_forall_nil (w := w) (Set.ordConnected_Ici (a := m)) (fun k hk => hn₂ k hk)
      (c₁ (m - 1) + (w (m - 1)).length)
    rw [h₂.eq_none_of_forall_nil fun k hk => hn₂ k hk] at hF
    exact ⟨_, h₁.glue h₂' hF rfl⟩
  obtain ⟨k₂, ⟨hk₂m, hk₂⟩, hk₂min⟩ := Int.exists_least_of_bdd (P := fun k => m ≤ k ∧ w k ≠ [])
    ⟨m, fun z hz => hz.1⟩ hn₂
  obtain ⟨k₁, ⟨hk₁m, hk₁⟩, hk₁max⟩ := Int.exists_greatest_of_bdd
    (P := fun k => k < m ∧ w k ≠ []) ⟨m - 1, fun z hz => by omega⟩ hn₁
  have hc₂ : c₂ k₂ = c₂ m := h₂.cut_eq_of_nil (show m ≤ m from le_rfl) hk₂m hk₂m
    fun j hj hj' => by_contra fun hne => absurd (hk₂min j ⟨hj, hne⟩) (by omega)
  set E := c₁ (m - 1) + ((w (m - 1)).length : ℤ) with hE
  have hE₁ : c₁ k₁ + (w k₁).length = E := h₁.cut_add_length_eq hk₁m fun j hj hj' =>
    by_contra fun hne => absurd (hk₁max j ⟨hj', hne⟩) (by omega)
  have hlen := List.length_pos_iff.mpr hk₁
  have hp₁ : (F₁ (E - 1)).isSome := by
    have := h₁.get k₁ hk₁m ((w k₁).length - 1) (by omega)
    rw [show E - 1 = c₁ k₁ + (((w k₁).length - 1 : ℕ) : ℤ) by omega, this]
    rfl
  have hp₂ : (F₂ (c₂ m)).isSome := by
    have := h₂.get k₂ hk₂m 0 (List.length_pos_iff.mpr hk₂)
    rw [← hc₂, show c₂ k₂ = c₂ k₂ + ((0 : ℕ) : ℤ) by simp, this]
    rfl
  have hlt := hF.1 _ _ hp₁ hp₂
  refine ⟨_, h₁.glue h₂ hF (le_antisymm (by_contra fun hgt => ?_) (by omega))⟩
  push Not at hgt
  have hx : (F E).isSome := hconv.out (isSome_of_left hF hp₁) (isSome_of_right hF hp₂)
    ⟨by omega, by omega⟩
  rw [hF.2] at hx
  by_cases hx₁ : (F₁ E).isSome
  · obtain ⟨k, hk, hk₁, hk₂⟩ := h₁.exists_of_isSome E hx₁
    have hk' : k < m := hk
    have : c₁ k + (w k).length ≤ E := by
      rcases eq_or_lt_of_le (show k ≤ m - 1 by omega) with h | h
      · rw [h]
      · rw [← h₁.succ k hk' (show k + 1 < m by omega)]
        have := h₁.cut_mono (show k + 1 < m by omega) (show m - 1 < m by omega) (by omega)
        omega
    omega
  · rw [Option.not_isSome_iff_eq_none.mp hx₁] at hx
    obtain ⟨k, hk, hk₁, hk₂⟩ := h₂.exists_of_isSome E (by simpa using hx)
    have := h₂.cut_mono (show m ≤ m from le_rfl) hk hk
    omega

end IsPlacement

/-! ### The concatenation of a factorization is a placement of its factors -/

variable [Inhabited α]

omit [Inhabited α] in
private theorem exists_factor (f : ωSequence (List α)) :
    ∀ (N : ℕ) (p : ℕ), p < (f.take N).flatten.length →
      ∃ k < N, (f.take k).flatten.length ≤ p ∧ p < (f.take k).flatten.length + (f k).length
  | 0, p, hp => by simp at hp
  | N + 1, p, hp => by
    rw [take_succ', List.flatten_append, List.length_append, List.flatten_singleton] at hp
    by_cases h : p < (f.take N).flatten.length
    · obtain ⟨k, hk, h₁, h₂⟩ := exists_factor f N p h
      exact ⟨k, by omega, h₁, h₂⟩
    · exact ⟨N, by omega, by omega, by omega⟩

/-- The concatenation of an ω-sequence of words places its words at the lengths of the prefix
concatenations. -/
theorem isPlacement_flatten_inf (f : ωSequence (List α)) :
    IsPlacement (fun k => f k.toNat) {k | 0 ≤ k} (fun k => (f.take k.toNat).flatten.length)
      ((ofSchema (WordSchema.flatten (.inf f))).toInst 0) where
  ordConnected := Set.ordConnected_Ici
  succ k hk _ := by
    have hk : (0 : ℤ) ≤ k := hk
    rw [show (k + 1).toNat = k.toNat + 1 by omega, take_succ', List.flatten_append,
      List.length_append, List.flatten_singleton]
    push_cast
    rfl
  get k _ t ht := by
    have := toInst_flatten_inf_factor f k.toNat ht
    push_cast at this
    rw [this, List.getElem?_eq_getElem ht]
  exists_of_isSome p hp := by
    obtain ⟨hp₀, N, hN⟩ := (inDom_flatten_inf_iff f p).mp ((isSome_toInst _ _ _).mp hp)
    obtain ⟨k, -, h₁, h₂⟩ := exists_factor f N p.toNat (by omega)
    exact ⟨k, show (0 : ℤ) ≤ k by omega, by simp only [Int.toNat_natCast]; omega,
      by simp only [Int.toNat_natCast]; omega⟩

theorem isPlacement_flatten_fin (L : List (List α)) :
    IsPlacement (ofSchema (.fin L)).get {k | (ofSchema (.fin L)).InDom 0 k}
      (fun k => ((L ++ω ωSequence.const []).take k.toNat).flatten.length)
      ((ofSchema (.fin L)).flatten.toInst 0) := by
  have hf : WordSchema.flatten (.inf (L ++ω ωSequence.const [])) = .fin L.flatten := by
    rw [WordSchema.flatten_inf_of_forall_nil (N := L.length) fun k hk => by
      rw [get_append_right' hk, get_const], take_append_of_le_length (h := le_rfl),
      List.take_length]
  have h := isPlacement_flatten_inf (L ++ω ωSequence.const [])
  rw [hf] at h
  refine (h.of_subset ?_ ?_ ?_).congr ?_
  · exact ordConnected_inDom _ 0
  · exact fun k hk => hk.1
  · intro k hk hkL
    simp only [InDom, zero_add, Set.mem_ofPred_eq, not_and, not_lt] at hkL
    rw [get_append_right' (by have : (0 : ℤ) ≤ k := hk; omega), get_const]
  · intro k hk
    simp only [InDom, zero_add, Set.mem_ofPred_eq] at hk
    simp only [get, toInst, sub_zero, hk.1, ite_true]
    rw [get_append_left (h := by omega), List.getElem?_eq_getElem (by omega)]
    rfl

theorem isPlacement_flatten_neg (f : ωSequence (List α)) :
    IsPlacement (neg f).get {k | (neg f).InDom 0 k}
      (fun k => -(((⟨fun k => (f k).reverse⟩ : ωSequence (List α)).take (-k).toNat).flatten.length
        + ((f (-k).toNat).reverse.length : ℤ)) + 1)
      ((neg f).flatten.toInst (negFlattenTime f)) := by
  have h := (isPlacement_flatten_inf (⟨fun k => (f k).reverse⟩ : ωSequence (List α))).mirror
  have hF : (fun p => (ofSchema (WordSchema.flatten (.inf ⟨fun k => (f k).reverse⟩))).toInst 0
      (-p)) = (neg f).flatten.toInst (negFlattenTime f) := by
    funext p
    rw [show (neg f).flatten = negFlatten f from rfl, toInst_reverse]
  have hI : Neg.neg ⁻¹' {k : ℤ | 0 ≤ k} = {k | (neg f).InDom 0 k} := by
    ext k
    simp [InDom]
  rw [hF, hI] at h
  refine h.congr fun k hk => ?_
  have hk : k ≤ 0 := hk
  simp only [get, toInst, hk, ite_true, zero_sub, Option.getD_some]
  exact List.reverse_reverse _

omit [Inhabited α] in
/-- Shifting the positions of an instance shifts its time. -/
theorem toInst_shift (y : AnySchema α) (n m : ℤ) :
    (fun p => y.toInst n (p + (n - m))) = y.toInst m :=
  funext fun p => by rw [toInst_eq_toInst_zero y n, toInst_eq_toInst_zero y m]; congr 1; omega

theorem exists_isPlacement_flatten_bi (ψ : ℤ → List α) :
    ∃ c, IsPlacement (bi ψ).get Set.univ c ((bi ψ).flatten.toInst 0) := by
  set fL : ωSequence (List α) := ⟨fun k => ψ (-1 - k)⟩
  set fR : ωSequence (List α) := ⟨fun k => ψ k⟩
  set R : AnySchema α := ofSchema (WordSchema.flatten (.inf fR)) with hR
  obtain ⟨x, hx⟩ : ∃ x, (negFlatten fL).append R = some x := by
    unfold negFlatten
    generalize WordSchema.flatten (.inf ⟨fun k => (fL k).reverse⟩) = A
    rw [hR]
    generalize WordSchema.flatten (.inf fR) = B
    rcases A with ((_ | ⟨a, A⟩) | s) <;> rcases B with ((_ | ⟨b, B⟩) | t) <;>
      simp [reverse, append]
  have hflat : (bi ψ).flatten = x := by
    change ((negFlatten fL).append R).getD nil = x
    rw [hx]
    rfl
  obtain ⟨a, b, hab⟩ := FullChannel.exists_isOrdSum_of_append hx 0
  have hL := ((isPlacement_flatten_neg fL).shift (negFlattenTime fL - a)).reindex 1
  rw [show (neg fL).flatten = negFlatten fL from rfl, toInst_shift] at hL
  have hI : (1 + ·) ⁻¹' {k | (neg fL).InDom 0 k} = {k : ℤ | k < 0} := by
    ext k
    simp only [InDom, Set.mem_preimage, Set.mem_ofPred_eq]
    omega
  rw [hI] at hL
  have hL' := hL.congr (w' := (bi ψ).get) fun k hk => by
    have hk : k < 0 := hk
    simp only [get, toInst, show 1 + k ≤ 0 by omega, ite_true, Option.getD_some, sub_zero]
    change ψ (-1 - ((0 - (1 + k)).toNat : ℤ)) = ψ k
    congr 1
    omega
  have hR' := ((isPlacement_flatten_inf fR).shift (-b)).congr (w' := (bi ψ).get) fun k hk => by
    have hk : (0 : ℤ) ≤ k := hk
    simp only [get, toInst, Option.getD_some, sub_zero]
    change ψ (k.toNat : ℤ) = ψ k
    rw [Int.toNat_of_nonneg hk]
  rw [show (fun p => R.toInst 0 (p + -b)) = R.toInst b by
    simpa using toInst_shift R 0 b] at hR'
  rw [hflat]
  exact hL'.exists_glue (m := 0) hR' hab (by
    have := ordConnected_inDom x 0
    rwa [show {i | x.InDom 0 i} = {p | (x.toInst 0 p).isSome} from
      Set.ext fun i => (isSome_toInst x 0 i).symm] at this)

/-- The concatenation of a factorization with any index set is, at some time, a placement of its
factors. -/
theorem exists_isPlacement_flatten (φ : AnySchema (List α)) :
    ∃ c t, IsPlacement φ.get {k | φ.InDom 0 k} c (φ.flatten.toInst t) := by
  rcases φ with (L | f) | f | ψ
  · exact ⟨_, 0, isPlacement_flatten_fin L⟩
  · refine ⟨_, 0, (isPlacement_flatten_inf f).congr fun k hk => ?_⟩
    have hk : (0 : ℤ) ≤ k := hk
    simp only [get, toInst, sub_zero, hk, ite_true, Option.getD_some]
  · exact ⟨_, _, isPlacement_flatten_neg f⟩
  · obtain ⟨c, hc⟩ := exists_isPlacement_flatten_bi ψ
    exact ⟨c, 0, by simpa [InDom] using hc⟩

/-! ### Segments -/

/-- The first index of the image of the index mapping described by a block. -/
def Block.start : Block → ℤ
  | .fin s _ => s
  | .right s => s
  | .left s => s
  | .all c => c

/-- The index set of the segment described by a block. -/
def Block.dom : Block → Set ℤ
  | .fin _ p => {j | 0 ≤ j ∧ j < p}
  | .right _ => {j | 0 ≤ j}
  | .left _ => {j | j ≤ 0}
  | .all _ => Set.univ

theorem Block.ordConnected_dom (b : Block) : b.dom.OrdConnected := by
  rcases b with ⟨s, p⟩ | s | s | c
  · exact ⟨fun x hx y hy z hz => ⟨by have := hx.1; have := hz.1; omega,
      by have := hy.2; have := hz.2; omega⟩⟩
  · exact Set.ordConnected_Ici
  · exact Set.ordConnected_Iic
  · exact Set.ordConnected_univ

theorem inDom_segment {β : Type*} [Inhabited β] (φ : AnySchema β) (b : Block) (j : ℤ) :
    (φ.segment b).InDom 0 j ↔ j ∈ b.dom := by
  rcases b with ⟨s, p⟩ | s | s | c <;> simp [segment, InDom, Block.dom]

private theorem flatMap_natCast (l : List ℕ) :
    List.flatMap (fun a : ℕ => [(a : ℤ)]) l = l.map Nat.cast := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg _ ih

theorem get_segment {β : Type*} [Inhabited β] (φ : AnySchema β) {b : Block} {j : ℤ}
    (hj : j ∈ b.dom) : (φ.segment b).get j = φ.get (b.start + j) := by
  rcases b with ⟨s, p⟩ | s | s | c <;>
    simp only [Block.dom, Set.mem_ofPred_eq, Set.mem_univ] at hj <;>
    simp only [segment, get, toInst, Block.start, sub_zero, zero_sub]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj.1)]
    simp only [List.pure_def, List.bind_eq_flatMap, flatMap_natCast, List.getElem?_map,
      List.getElem?_range (show j.toNat < p by omega), Option.map_some, Int.toNat_of_nonneg hj.1,
      Option.getD_some]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
    simp only [Option.getD_some]
    change φ.get (s + (j.toNat : ℤ)) = _
    rw [Int.toNat_of_nonneg hj]
    rfl
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
    simp only [Option.getD_some]
    change φ.get (s - ((-j).toNat : ℤ)) = _
    rw [show s - ((-j).toNat : ℤ) = s + j by omega]
    rfl
  · rfl

theorem IsBlock.inDom {β : Type*} {φ : AnySchema β} {b : Block} (hb : φ.IsBlock b) {j : ℤ}
    (hj : j ∈ b.dom) : φ.InDom 0 (b.start + j) := by
  rcases b with ⟨s, p⟩ | s | s | c <;> simp only [Block.dom, Set.mem_ofPred_eq] at hj
  · simpa [Block.start, show ((j.toNat : ℕ) : ℤ) = j by omega] using hb.2 j.toNat (by omega)
  · simpa [Block.start, show ((j.toNat : ℕ) : ℤ) = j by omega] using hb j.toNat
  · have := hb (-j).toNat
    rwa [show s - (((-j).toNat : ℕ) : ℤ) = s + j by omega] at this
  · exact hb _

omit [Inhabited α] in
/-- Restricting a placement of the factors of `φ` to a block gives a placement of the factors
of the segment. -/
theorem IsPlacement.segment {φ : AnySchema (List α)} {c : ℤ → ℤ} {F : ℤ → Option α}
    (h : IsPlacement φ.get {k | φ.InDom 0 k} c F) {b : Block} (hb : φ.IsBlock b) :
    IsPlacement (φ.segment b).get b.dom (fun j => c (b.start + j))
      (IsPlacement.restrictTo (fun j => φ.get (b.start + j)) b.dom (fun j => c (b.start + j))
        F) :=
  ((h.reindex b.start).restrict b.ordConnected_dom fun _ hj => hb.inDom hj).congr
    fun _ hj => (get_segment φ hj).symm

end Cslib.Language.AnySchema
