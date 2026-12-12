/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Closure
public import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Strict Hierarchy and Non-Closure Theorems for Picture Languages

This module proves the foundational separation and non-closure theorems of two-dimensional
language theory [Giammarresi and Restivo][GiammarresiRestivo1997]:

* **Strict inclusion `LOC ⊊ REC`**: the language `evenCols α` of nonempty pictures with an even
  number of columns is recognizable over any finite alphabet (`isRecognizable_evenCols`) but is
  not local over any nonempty alphabet (`not_isLocalLanguage_evenCols`), since every `2 × 2`
  window of a `1 × 3` constant picture already occurs in the `1 × 4` constant picture.
* **Non-closure of `LOC` under union**: over any alphabet with at least two distinct symbols,
  the union of two local languages (`a b*` and `b* a` of height `1`) is not local
  (`exists_isLocalLanguage_not_isLocalLanguage_union`).
* **Non-closure of `REC` under complementation**: over any finite alphabet with at least two
  symbols, the language `doubleSquare α` of `n × 2n` pictures `Q ⊘ Q` consisting of two identical
  nonempty `n × n` squares is not recognizable (`not_isRecognizable_doubleSquare`, via a
  pigeonhole counting argument across the middle two-column seam), whereas both its complement in
  `α⁺⁺` (`isRecognizable_complInNonempty_doubleSquare`) and its full complement in `α**`
  (`isRecognizable_compl_doubleSquare`) are recognizable.

## Main definitions

* `Cslib.Picture.evenCols`: nonempty pictures with an even number of columns.
* `Cslib.Picture.squares`: nonempty square pictures (`rows = cols`).
* `Cslib.Picture.doubleSquare`: `n × 2n` pictures of the form `Q ⊘ Q` for a nonempty `n × n`
  square `Q`.

## Main results

* `Cslib.Picture.isRecognizable_evenCols`, `Cslib.Picture.not_isLocalLanguage_evenCols`,
  `Cslib.Picture.exists_isRecognizable_not_isLocalLanguage`: strict inclusion `LOC ⊊ REC`.
* `Cslib.Picture.exists_isLocalLanguage_not_isLocalLanguage_union`: `LOC` is not closed under
  union.
* `Cslib.Picture.isRecognizable_squares`: the language of nonempty squares belongs to `REC`.
* `Cslib.Picture.not_isRecognizable_doubleSquare`: `doubleSquare α` is not in `REC` over any
  nontrivial alphabet.
* `Cslib.Picture.isRecognizable_complInNonempty_doubleSquare`,
  `Cslib.Picture.isRecognizable_compl_doubleSquare`: the complement of `doubleSquare α` (both in
  `α⁺⁺` and in `α**`) belongs to `REC` over any finite alphabet.
* `Cslib.Picture.exists_isRecognizable_not_isRecognizable_complInNonempty`,
  `Cslib.Picture.exists_isRecognizable_not_isRecognizable_compl`: `REC` is not closed under
  complementation.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997]
-/

public section

universe u v

namespace Cslib.Picture

variable {α : Type u}

private theorem isRecognizable_of_tilingOnNonempty {Γ : Type v} [Finite Γ]
    (Θ : Set (Tile Γ)) (proj : Γ → α) {L : Set (Picture α)}
    (hpos : ∀ p : Picture α, p.IsNonempty →
      ((∃ q : Picture Γ, q.IsLocal Θ ∧ q.map proj = p) ↔ p ∈ L)) :
    IsRecognizable L :=
  ({ tiles := Θ, proj := proj } : TilingSystem α Γ).isRecognizable.of_eq_on_isNonempty
    fun p hp => by simpa [TilingSystem.language, localLanguage] using hpos p hp

private theorem rows_eq_one_of_no_vert_adj {p : Picture α} (hp : p.IsNonempty)
    (hno : ∀ (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)),
      ¬ ((p.window r c).topRight.isSome ∧ (p.window r c).bottomRight.isSome)) :
    p.rows = 1 := by
  by_contra h
  have h2 : 1 < p.rows := by have := hp.1; omega
  have htr : (p.window ⟨1, by omega⟩ ⟨0, by omega⟩).topRight =
      some (p.entry ⟨0, hp.1⟩ ⟨0, hp.2⟩) := p.bordered_interior ⟨0, hp.1⟩ ⟨0, hp.2⟩
  have hbr : (p.window ⟨1, by omega⟩ ⟨0, by omega⟩).bottomRight =
      some (p.entry ⟨1, h2⟩ ⟨0, hp.2⟩) := p.bordered_interior ⟨1, h2⟩ ⟨0, hp.2⟩
  exact hno ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨by rw [htr]; rfl, by rw [hbr]; rfl⟩

/-! ### Strict inclusion `LOC ⊊ REC` via even-width pictures -/

/-- The language of nonempty pictures with an even number of columns. -/
@[expose] def evenCols (α : Type u) : Set (Picture α) :=
  {p | p.IsNonempty ∧ Even p.cols}

/-- Over any finite alphabet, `evenCols α` is recognizable (`REC`). -/
theorem isRecognizable_evenCols (α : Type u) [Finite α] : IsRecognizable (evenCols α) := by
  let Γ := α × Bool
  let valid (t : Tile Γ) : Prop :=
    (t.topLeft = none → ∀ x, t.topRight = some x → x.2 = false) ∧
    (t.bottomLeft = none → ∀ x, t.bottomRight = some x → x.2 = false) ∧
    (t.topRight = none → ∀ x, t.topLeft = some x → x.2 = true) ∧
    (t.bottomRight = none → ∀ x, t.bottomLeft = some x → x.2 = true) ∧
    (∀ x y, t.topLeft = some x → t.topRight = some y → y.2 = !x.2) ∧
    (∀ x y, t.bottomLeft = some x → t.bottomRight = some y → y.2 = !x.2)
  refine isRecognizable_of_tilingOnNonempty {t | valid t} Prod.fst fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    refine ⟨⟨hqr, hqc⟩, ?_⟩
    have h0 : (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).2 = false :=
      (hqw ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 (q.bordered_left ⟨1, by omega⟩) _
        (q.bordered_interior ⟨0, hqr⟩ ⟨0, hqc⟩)
    have hstep (c : ℕ) (hc : c + 1 < q.cols) :
        (q.entry ⟨0, hqr⟩ ⟨c + 1, hc⟩).2 = !(q.entry ⟨0, hqr⟩ ⟨c, by omega⟩).2 :=
      (hqw ⟨0, by omega⟩ ⟨c + 1, by omega⟩).2.2.2.2.2 _ _
        (q.bordered_interior ⟨0, hqr⟩ ⟨c, by omega⟩) (q.bordered_interior ⟨0, hqr⟩ ⟨c + 1, hc⟩)
    have hparity : ∀ c (hc : c < q.cols),
        (q.entry ⟨0, hqr⟩ ⟨c, hc⟩).2 = decide (c % 2 = 1) := by
      intro c
      induction c with
      | zero => intro _; simpa using h0
      | succ c ih =>
        intro hc
        rw [hstep c hc, ih (by omega)]
        rcases Nat.mod_two_eq_zero_or_one c with hmod | hmod <;> simp [hmod, Nat.add_mod]
    have hlast : (q.entry ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩).2 = true :=
      (hqw ⟨0, by omega⟩ ⟨q.cols, by omega⟩).2.2.2.1 (q.bordered_right ⟨1, by omega⟩) _
        (bordered_of_mem q (r := ⟨1, by omega⟩) (c := ⟨q.cols, by omega⟩)
          Nat.zero_lt_one hqr hqc le_rfl)
    have hmod : (q.cols - 1) % 2 = 1 := by
      simpa using (hparity (q.cols - 1) (by omega)).symm.trans hlast
    exact ⟨q.cols / 2, by simp only [map_cols]; omega⟩
  · rintro ⟨⟨hpr, hpc⟩, ⟨k, hk⟩⟩
    let q : Picture Γ :=
      ⟨p.rows, p.cols, p.empty_iff, fun r c => (p.entry r c, decide (c.val % 2 = 1))⟩
    have hqr : q.rows = p.rows := rfl
    have hqc : q.cols = p.cols := rfl
    have hpair (i : Fin (p.rows + 2)) (j : Fin (p.cols + 1)) :
        (q.bordered i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = none →
          ∀ x, q.bordered i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = some x → x.2 = false) ∧
        (q.bordered i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = none →
          ∀ x, q.bordered i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = some x → x.2 = true) ∧
        (∀ x y, q.bordered i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = some x →
          q.bordered i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = some y → y.2 = !x.2) := by
      refine ⟨?_, ?_, ?_⟩
      · intro h1 x h2
        rw [bordered_eq_none_iff] at h1
        obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 h2
        dsimp only [q] at h1 hr hc ⊢
        simp only [decide_eq_false_iff_not]; omega
      · intro h1 x h2
        rw [bordered_eq_none_iff] at h1
        obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 h2
        dsimp only [q] at h1 hr hc ⊢
        simp only [decide_eq_true_eq]; omega
      · intro x y h1 h2
        obtain ⟨hr, hc1, hc2, rfl, rfl⟩ := bordered_pair_horiz h1 h2
        dsimp only [q] at hr hc1 hc2 ⊢
        rcases Nat.mod_two_eq_zero_or_one (j.val - 1) with hmod | hmod
        · have hmod' : j.val % 2 = 1 := by omega
          simp [hmod, hmod']
        · have hmod' : j.val % 2 = 0 := by omega
          simp [hmod, hmod']
    refine ⟨q, fun r c => ?_, rfl⟩
    have ht := hpair ⟨r.val, by omega⟩ c
    have hb := hpair ⟨r.val + 1, by omega⟩ c
    exact ⟨ht.1, hb.1, ht.2.1, hb.2.1, ht.2.2, hb.2.2⟩

/-- Over any nonempty alphabet, `evenCols α` is not a local picture language (`∉ LOC`). -/
theorem not_isLocalLanguage_evenCols (α : Type u) [Nonempty α] :
    ¬ IsLocalLanguage (evenCols α) := by
  rintro ⟨Θ, hEq⟩
  let a : α := Classical.arbitrary α
  let p₃ : Picture α := Picture.const 1 3 (by decide) a
  let p₄ : Picture α := Picture.const 1 4 (by decide) a
  have hp3r : p₃.rows = 1 := rfl
  have hp3c : p₃.cols = 3 := rfl
  have hp4r : p₄.rows = 1 := rfl
  have hp4c : p₄.cols = 4 := rfl
  have hp₄ : p₄ ∈ localLanguage Θ := by
    rw [hEq]; exact ⟨⟨Nat.zero_lt_one, Nat.zero_lt_succ 3⟩, ⟨2, rfl⟩⟩
  have hp₃ : p₃ ∈ localLanguage Θ := by
    intro r c
    have hrlt : r.val < 2 := r.isLt
    have hclt : c.val < 4 := c.isLt
    by_cases hcle : c.val ≤ 2
    · have hb (i : Fin 3) (j : Fin 5) (hj : j.val ≤ 3) :
          p₃.bordered i j = p₄.bordered i ⟨j.val, by omega⟩ := by
        unfold bordered
        by_cases h1 : 0 < i.val <;> by_cases h2 : i.val ≤ 1 <;>
          by_cases h3 : 0 < j.val <;> by_cases h4 : j.val ≤ 3
        · have h4' : j.val ≤ 4 := by omega
          simp [p₃, p₄, Picture.const, h1, h2, h3, h4, h4']
        · have h4' : ¬ (j.val ≤ 4) := by omega
          simp [p₃, p₄, h1, h2, h3, h4, h4']
        · simp [p₃, p₄, h1, h2, h3]
        · simp [p₃, p₄, h1, h2, h3]
        · simp [p₃, p₄, h1, h2]
        · simp [p₃, p₄, h1, h2]
        · simp [p₃, p₄, h1, h2]
        · simp [p₃, p₄, h1, h2]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
      have hwin : p₃.window r c = p₄.window r ⟨c.val, by rw [hp4c]; omega⟩ :=
        Tile.ext
          (hb ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ (by dsimp; omega))
          (hb ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ (by dsimp; omega))
          (hb ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ (by dsimp; omega))
          (hb ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ (by dsimp; omega))
      rw [hwin]; exact hp₄ r ⟨c.val, by rw [hp4c]; omega⟩
    · have hc3 : c.val = 3 := by omega
      have hb (i : Fin 3) (j : Fin 5) (hj : j.val = 3 ∨ j.val = 4) :
          p₃.bordered i j = p₄.bordered i ⟨j.val + 1, by omega⟩ := by
        unfold bordered
        by_cases h1 : 0 < i.val <;> by_cases h2 : i.val ≤ 1
        · rcases hj with hj3 | hj4
          · simp [p₃, p₄, Picture.const, h1, h2, hj3]
          · simp [p₃, p₄, Picture.const, h1, h2, hj4]
        · simp [p₃, p₄, h1, h2]
        · simp [p₃, p₄, h1]
        · simp [p₃, p₄, h1]
      have hwin : p₃.window r c = p₄.window r ⟨4, by rw [hp4c]; decide⟩ :=
        Tile.ext
          ((congrArg (p₃.bordered ⟨r.val, by omega⟩) (Fin.ext hc3)).trans
            ((hb ⟨r.val, by omega⟩ ⟨3, by decide⟩ (Or.inl rfl)).trans
              (congrArg (p₄.bordered ⟨r.val, by omega⟩) (Fin.ext rfl))))
          ((congrArg (p₃.bordered ⟨r.val, by omega⟩) (Fin.ext (by dsimp only; omega))).trans
            ((hb ⟨r.val, by omega⟩ ⟨4, by decide⟩ (Or.inr rfl)).trans
              (congrArg (p₄.bordered ⟨r.val, by omega⟩) (Fin.ext rfl))))
          ((congrArg (p₃.bordered ⟨r.val + 1, by omega⟩) (Fin.ext hc3)).trans
            ((hb ⟨r.val + 1, by omega⟩ ⟨3, by decide⟩ (Or.inl rfl)).trans
              (congrArg (p₄.bordered ⟨r.val + 1, by omega⟩) (Fin.ext rfl))))
          ((congrArg (p₃.bordered ⟨r.val + 1, by omega⟩) (Fin.ext (by dsimp only; omega))).trans
            ((hb ⟨r.val + 1, by omega⟩ ⟨4, by decide⟩ (Or.inr rfl)).trans
              (congrArg (p₄.bordered ⟨r.val + 1, by omega⟩) (Fin.ext rfl))))
      rw [hwin]; exact hp₄ r ⟨4, by rw [hp4c]; decide⟩
  rw [hEq] at hp₃
  rcases hp₃.2 with ⟨k, hk⟩
  simp only [p₃, const_cols] at hk; omega

/-- Strict inclusion `LOC ⊊ REC` over any nonempty finite alphabet [GiammarresiRestivo1997]. -/
theorem exists_isRecognizable_not_isLocalLanguage (α : Type u) [Finite α] [Nonempty α] :
    ∃ L : Set (Picture α), IsRecognizable L ∧ ¬ IsLocalLanguage L :=
  ⟨evenCols α, isRecognizable_evenCols α, not_isLocalLanguage_evenCols α⟩

/-! ### Non-closure of `LOC` under union -/

/-- The class `LOC` of local picture languages is not closed under union over any alphabet with
at least two distinct symbols [GiammarresiRestivo1997]. -/
theorem exists_isLocalLanguage_not_isLocalLanguage_union (α : Type u) [Nontrivial α] :
    ∃ L₁ L₂ : Set (Picture α), IsLocalLanguage L₁ ∧ IsLocalLanguage L₂ ∧
      ¬ IsLocalLanguage (L₁ ∪ L₂) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let L₁ : Set (Picture α) :=
    {p | ∃ hr : p.rows = 1, ∃ hc : 0 < p.cols,
      p.entry ⟨0, by omega⟩ ⟨0, hc⟩ = a ∧
      ∀ c : Fin p.cols, 0 < c.val → p.entry ⟨0, by omega⟩ c = b}
  let L₂ : Set (Picture α) := Picture.reverseCols '' L₁
  let Θ₁ : Set (Tile α) :=
    {t | ¬ (t.topLeft.isSome ∧ t.bottomLeft.isSome) ∧ ¬ (t.topRight.isSome ∧ t.bottomRight.isSome) ∧
      (t.topLeft = none → t.topRight = none → t.bottomLeft = none →
        ∀ x, t.bottomRight = some x → x = a) ∧
      (t.bottomLeft.isSome → ∀ x, t.bottomRight = some x → x = b) ∧
      (t.topLeft.isSome → ∀ x, t.topRight = some x → x = b)}
  have hL₁_local : IsLocalLanguage L₁ := by
    refine IsLocalLanguage.of_eq_on_isNonempty ⟨Θ₁, rfl⟩ fun p hp => ?_
    constructor
    · intro hpw
      have hrows1 : p.rows = 1 := rows_eq_one_of_no_vert_adj hp fun r c => (hpw r c).2.1
      have h0 : p.entry ⟨0, by omega⟩ ⟨0, hp.2⟩ = a :=
        (hpw ⟨0, by omega⟩ ⟨0, by omega⟩).2.2.1 (p.bordered_top ⟨0, by omega⟩)
          (p.bordered_top ⟨1, by omega⟩) (p.bordered_left ⟨1, by omega⟩) _
          (p.bordered_interior ⟨0, hp.1⟩ ⟨0, hp.2⟩)
      have htail (c : Fin p.cols) (hc : 0 < c.val) : p.entry ⟨0, by omega⟩ c = b :=
        (hpw ⟨0, by omega⟩ ⟨c.val, by omega⟩).2.2.2.1
          (by
            have h := bordered_of_mem p (r := ⟨1, by have := hp.1; omega⟩)
              (c := ⟨c.val, by have := c.isLt; omega⟩)
              Nat.zero_lt_one hp.1 hc (Nat.le_of_lt c.isLt)
            rw [window]; dsimp only; rw [h]; rfl) _
          (p.bordered_interior ⟨0, hp.1⟩ c)
      exact ⟨hrows1, hp.2, h0, htail⟩
    · rintro ⟨hr, hc, h0, htail⟩ r c
      have hno_vert (j : Fin (p.cols + 2)) :
          ¬ ((p.bordered ⟨r.val, by omega⟩ j).isSome ∧
            (p.bordered ⟨r.val + 1, by omega⟩ j).isSome) := by
        rintro ⟨h1, h2⟩
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h2
        obtain ⟨hr1, hr2, _, _, _⟩ := bordered_pair_vert hx hy
        omega
      have hafter (i : Fin (p.rows + 2)) :
          (p.bordered i ⟨c.val, by omega⟩).isSome →
            ∀ x, p.bordered i ⟨c.val + 1, by omega⟩ = some x → x = b := by
        intro h1 x h2
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
        obtain ⟨_, hc1, hc2, _, rfl⟩ := bordered_pair_horiz hy h2
        have hr0 : (⟨i.val - 1, by omega⟩ : Fin p.rows) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hr0]
        exact htail ⟨c.val, hc2⟩ hc1
      refine ⟨hno_vert ⟨c.val, by omega⟩, hno_vert ⟨c.val + 1, by omega⟩, ?_,
        hafter ⟨r.val + 1, by omega⟩, hafter ⟨r.val, by omega⟩⟩
      intro htl _ hbl x hbr
      simp only [window, bordered_eq_none_iff] at htl hbl
      simp only [window] at hbr
      obtain ⟨hrb, hcb, rfl⟩ := bordered_eq_some_iff.1 hbr
      dsimp only at hrb hcb
      have hr0_val : r.val = 0 := by
        by_contra hne
        exact htl ⟨by omega, by omega, by omega, by omega⟩
      have hc0_val : c.val = 0 := by
        by_contra hne
        exact hbl ⟨by omega, by omega, by omega, by omega⟩
      have hr0 : (⟨r.val + 1 - 1, by omega⟩ : Fin p.rows) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hc0 : (⟨c.val + 1 - 1, by omega⟩ : Fin p.cols) = ⟨0, hc⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hr0, hc0, h0]
  have hL₂_local : IsLocalLanguage L₂ := hL₁_local.reverseCols
  refine ⟨L₁, L₂, hL₁_local, hL₂_local, ?_⟩
  rintro ⟨Θ, hEq⟩
  let p₁ : Picture α := ⟨1, 3, by decide, fun _ c => if c.val = 0 then a else b⟩
  let p₂ : Picture α := p₁.reverseCols
  let p₃ : Picture α := ⟨1, 4, by decide, fun _ c => if c.val = 0 ∨ c.val = 3 then a else b⟩
  have hp1c : p₁.cols = 3 := rfl
  have hp2c : p₂.cols = 3 := rfl
  have hp3c : p₃.cols = 4 := rfl
  have hp₁ : p₁ ∈ localLanguage Θ := by
    rw [hEq]; left
    exact ⟨rfl, Nat.zero_lt_succ 2, rfl, fun c hc => by simp [p₁, Nat.ne_of_gt hc]⟩
  have hp₂ : p₂ ∈ localLanguage Θ := by
    rw [hEq]; right
    exact ⟨p₁, ⟨rfl, Nat.zero_lt_succ 2, rfl, fun c hc => by simp [p₁, Nat.ne_of_gt hc]⟩, rfl⟩
  have hp₃ : p₃ ∈ localLanguage Θ := by
    intro r c
    have hclt : c.val < 5 := c.isLt
    by_cases hle : c.val ≤ 2
    · have hwin : p₃.window r c = p₁.window r ⟨c.val, by rw [hp1c]; omega⟩ := by
        change Fin 2 at r; change Fin 5 at c
        fin_cases r <;> fin_cases c <;>
          first | (dsimp only at hle; omega) | simp [window, bordered, p₃, p₁]
      rw [hwin]; exact hp₁ r ⟨c.val, by rw [hp1c]; omega⟩
    · have hwin : p₃.window r c = p₂.window r ⟨c.val - 1, by rw [hp2c]; omega⟩ := by
        change Fin 2 at r; change Fin 5 at c
        fin_cases r <;> fin_cases c <;>
          first | (dsimp only at hle; omega) | simp [window, bordered, p₃, p₂, p₁, reverseCols]
      rw [hwin]; exact hp₂ r ⟨c.val - 1, by rw [hp2c]; omega⟩
  rw [hEq] at hp₃
  rcases hp₃ with ⟨_, _, _, htail⟩ | ⟨q, ⟨hr, _, _, htail⟩, hq⟩
  · exact hab (by simpa [p₃] using htail ⟨3, Nat.lt_succ_self 3⟩ (Nat.zero_lt_succ 2))
  · have hcols : q.cols = 4 := congrArg Picture.cols hq
    have hcell := entry_eq_of_eq hq ⟨0, by simp only [reverseCols_rows, hr]; exact Nat.zero_lt_one⟩
      ⟨0, by simp only [reverseCols_cols, hcols]; exact Nat.zero_lt_succ 3⟩
    simp only [reverseCols, p₃] at hcell
    have hidx : (⟨0, by omega⟩ : Fin q.cols).rev = ⟨3, by omega⟩ := by
      ext; simp only [Fin.val_rev, hcols]
    rw [hidx] at hcell
    have h := htail ⟨3, by omega⟩ (by dsimp only; omega)
    exact hab (hcell.symm.trans h)

/-! ### Squares and non-closure of `REC` under complementation -/

/-- The language of nonempty square pictures (`rows = cols ≥ 1`). -/
@[expose] def squares (α : Type u) : Set (Picture α) :=
  {p | p.IsNonempty ∧ p.rows = p.cols}

/-- The language of `n × 2n` pictures `Q ⊘ Q` consisting of two identical nonempty `n × n`
squares placed side by side. -/
@[expose] def doubleSquare (α : Type u) : Set (Picture α) :=
  {p | ∃ q : Picture α, q.IsNonempty ∧ q.rows = q.cols ∧ p = q.colConcat q rfl}

theorem doubleSquare_subset_nonemptyUniv (α : Type u) :
    doubleSquare α ⊆ nonemptyUniv α := by
  rintro _ ⟨q, hq, _, rfl⟩
  exact isNonempty_colConcat rfl hq

/-- Over any finite alphabet, the language `squares α` of nonempty squares is recognizable
(`REC`) [GiammarresiRestivo1997]. -/
theorem isRecognizable_squares (α : Type u) [Finite α] : IsRecognizable (squares α) := by
  let Γ := α × Bool
  let valid (t : Tile Γ) : Prop :=
    (t.topLeft = none → t.topRight = none → t.bottomLeft = none →
      ∀ x, t.bottomRight = some x → x.2 = true) ∧
    (t.topLeft = none → t.topRight = none →
      ∀ x y, t.bottomLeft = some x → t.bottomRight = some y → y.2 = false) ∧
    (t.topLeft = none → t.bottomLeft = none →
      ∀ x y, t.topRight = some x → t.bottomRight = some y → y.2 = false) ∧
    (∀ x y, t.topLeft = some x → t.bottomRight = some y → x.2 = y.2) ∧
    (t.topRight = none → t.bottomLeft = none → t.bottomRight = none →
      ∀ x, t.topLeft = some x → x.2 = true)
  refine isRecognizable_of_tilingOnNonempty {t | valid t} Prod.fst fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have hdiag : ∀ r (hr : r < q.rows) c (hc : c < q.cols),
        (q.entry ⟨r, hr⟩ ⟨c, hc⟩).2 = decide (r = c) := by
      intro r
      induction r with
      | zero =>
        intro hr c
        cases c with
        | zero =>
          intro hc
          simpa using (hqw ⟨0, by omega⟩ ⟨0, by omega⟩).1 (q.bordered_top ⟨0, by omega⟩)
            (q.bordered_top ⟨1, by omega⟩) (q.bordered_left ⟨1, by omega⟩) _
            (q.bordered_interior ⟨0, hr⟩ ⟨0, hc⟩)
        | succ c =>
          intro hc
          simpa using (hqw ⟨0, by omega⟩ ⟨c + 1, by omega⟩).2.1
            (q.bordered_top ⟨c + 1, by omega⟩) (q.bordered_top ⟨c + 2, by omega⟩) _ _
            (q.bordered_interior ⟨0, hr⟩ ⟨c, by omega⟩) (q.bordered_interior ⟨0, hr⟩ ⟨c + 1, hc⟩)
      | succ r ih =>
        intro hr c
        cases c with
        | zero =>
          intro hc
          simpa using (hqw ⟨r + 1, by omega⟩ ⟨0, by omega⟩).2.2.1
            (q.bordered_left ⟨r + 1, by omega⟩) (q.bordered_left ⟨r + 2, by omega⟩) _ _
            (q.bordered_interior ⟨r, by omega⟩ ⟨0, hc⟩) (q.bordered_interior ⟨r + 1, hr⟩ ⟨0, hc⟩)
        | succ c =>
          intro hc
          have hstep := (hqw ⟨r + 1, by omega⟩ ⟨c + 1, by omega⟩).2.2.2.1 _ _
            (q.bordered_interior ⟨r, by omega⟩ ⟨c, by omega⟩)
            (q.bordered_interior ⟨r + 1, hr⟩ ⟨c + 1, hc⟩)
          rw [← hstep, ih (by omega) c (by omega)]; simp
    have hbr_true : (q.entry ⟨q.rows - 1, by omega⟩ ⟨q.cols - 1, by omega⟩).2 = true :=
      (hqw ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩).2.2.2.2
        (q.bordered_right ⟨q.rows, by omega⟩) (q.bordered_bottom ⟨q.cols, by omega⟩)
        (q.bordered_bottom ⟨q.cols + 1, by omega⟩) _
        (bordered_of_mem q (r := ⟨q.rows, by omega⟩) (c := ⟨q.cols, by omega⟩)
          hqr le_rfl hqc le_rfl)
    have hrc := (hdiag (q.rows - 1) (by omega) (q.cols - 1) (by omega)).symm.trans hbr_true
    simp only [decide_eq_true_eq] at hrc
    exact ⟨⟨hqr, hqc⟩, by simp only [map_rows, map_cols]; omega⟩
  · rintro ⟨⟨hpr, hpc⟩, hsq⟩
    let q : Picture Γ :=
      ⟨p.rows, p.cols, p.empty_iff, fun r c => (p.entry r c, decide (r.val = c.val))⟩
    refine ⟨q, fun r c => ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro htl htr hbl x hbr
      simp only [window, bordered_eq_none_iff] at htl htr hbl
      simp only [window] at hbr
      obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 hbr
      dsimp only [q] at htl htr hbl hr hc ⊢
      simp only [decide_eq_true_eq]; omega
    · intro htl htr x y hbl hbr
      simp only [window, bordered_eq_none_iff] at htl htr
      simp only [window] at hbl hbr
      obtain ⟨hr, hc1, hc2, rfl, rfl⟩ := bordered_pair_horiz hbl hbr
      dsimp only [q] at htl htr hr hc1 hc2 ⊢
      simp only [decide_eq_false_iff_not]; omega
    · intro htl hbl x y htr hbr
      simp only [window, bordered_eq_none_iff] at htl hbl
      simp only [window] at htr hbr
      obtain ⟨hr1, hr2, hc, rfl, rfl⟩ := bordered_pair_vert htr hbr
      dsimp only [q] at htl hbl hr1 hr2 hc ⊢
      simp only [decide_eq_false_iff_not]; omega
    · intro x y htl hbr
      simp only [window] at htl hbr
      obtain ⟨hr1, hc1, rfl⟩ := bordered_eq_some_iff.1 htl
      obtain ⟨hr2, hc2, rfl⟩ := bordered_eq_some_iff.1 hbr
      dsimp only [q] at hr1 hc1 hr2 hc2 ⊢
      simp only [decide_eq_decide]; exact ⟨fun h => by omega, fun h => by omega⟩
    · intro htr hbl hbr x htl
      simp only [window, bordered_eq_none_iff] at htr hbl hbr
      simp only [window] at htl
      obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 htl
      dsimp only [q] at htr hbl hbr hr hc ⊢
      simp only [decide_eq_true_eq]; omega

/-- Over any alphabet with at least two distinct symbols, `doubleSquare α` is not recognizable
(`∉ REC`), proved by a pigeonhole seam-splicing argument [GiammarresiRestivo1997]. -/
theorem not_isRecognizable_doubleSquare (α : Type u) [Nontrivial α] :
    ¬ IsRecognizable (doubleSquare α) := by
  classical
  rintro ⟨Γ, T, hT⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have := T.finite
  have : Fintype Γ := Fintype.ofFinite Γ
  let k := Fintype.card Γ
  let n := 2 * k + 1
  have hn_pos : 0 < n := by omega
  have hcard_lt : k ^ (2 * n) < 2 ^ (n * n) := by
    have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    have hk2 : k ^ 2 < 2 ^ n := by
      calc k ^ 2 < (2 ^ k) ^ 2 := Nat.pow_lt_pow_left hk_lt (by decide)
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (2 * k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    calc k ^ (2 * n) = (k ^ 2) ^ n := by rw [← pow_mul]
      _ < (2 ^ n) ^ n := Nat.pow_lt_pow_left hk2 (by omega)
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  let sq (f : Fin n → Fin n → Bool) : Picture α :=
    ⟨n, n, by omega, fun r c => if f r c then b else a⟩
  have hsq_mem (f : Fin n → Fin n → Bool) : (sq f).colConcat (sq f) rfl ∈ T.language := by
    rw [hT]; exact ⟨sq f, ⟨hn_pos, hn_pos⟩, rfl, rfl⟩
  choose til htil_loc htil_map using hsq_mem
  have htil_rows (f : Fin n → Fin n → Bool) : (til f).rows = n :=
    by simpa only [map_rows, colConcat_rows] using congrArg Picture.rows (htil_map f)
  have htil_cols (f : Fin n → Fin n → Bool) : (til f).cols = n + n :=
    by simpa only [map_cols, colConcat_cols] using congrArg Picture.cols (htil_map f)
  let seam (f : Fin n → Fin n → Bool) : Fin n → Fin 2 → Γ :=
    fun r j => (til f).entry (r.cast (htil_rows f).symm) ⟨n - 1 + j.val, by rw [htil_cols f]; omega⟩
  have hdom_card : Fintype.card (Fin n → Fin n → Bool) = 2 ^ (n * n) := by
    simp [← pow_mul]
  have hcod_card : Fintype.card (Fin n → Fin 2 → Γ) = k ^ (2 * n) := by
    simp [k, ← pow_mul]
  obtain ⟨f, g, hfg, hseam⟩ := Fintype.exists_ne_map_eq_of_card_lt seam (by
    rw [hdom_card, hcod_card]; exact hcard_lt)
  let tS : Picture Γ := {
    rows := n
    cols := n + n
    empty_iff := by omega
    entry := fun r c =>
      if hc : c.val < n then
        (til f).entry ⟨r.val, by rw [htil_rows f]; exact r.isLt⟩
          ⟨c.val, by rw [htil_cols f]; omega⟩
      else
        (til g).entry ⟨r.val, by rw [htil_rows g]; exact r.isLt⟩
          ⟨c.val, by rw [htil_cols g]; omega⟩ }
  have htSr : tS.rows = n := rfl
  have htSc : tS.cols = n + n := rfl
  have hborder_side (u : Fin n → Fin n → Bool) (i : Fin (n + 2)) (j : Fin (n + n + 2))
      (hcell : ∀ (hr : 0 < i.val ∧ i.val ≤ n) (hc : 0 < j.val ∧ j.val ≤ n + n),
        tS.entry ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ =
          (til u).entry ⟨i.val - 1, by rw [htil_rows u]; omega⟩
            ⟨j.val - 1, by rw [htil_cols u]; omega⟩) :
      tS.bordered i j =
        (til u).bordered (i.cast (by rw [htil_rows u])) (j.cast (by rw [htil_cols u])) := by
    by_cases hr : 0 < i.val ∧ i.val ≤ n
    · have hru : 0 < i.val ∧ i.val ≤ (til u).rows := by rw [htil_rows u]; exact hr
      by_cases hc : 0 < j.val ∧ j.val ≤ n + n
      · have hcu : 0 < j.val ∧ j.val ≤ (til u).cols := by rw [htil_cols u]; exact hc
        rw [bordered_of_mem tS hr.1 hr.2 hc.1 hc.2,
          bordered_of_mem (til u) hru.1 hru.2 hcu.1 hcu.2]
        exact congrArg some (hcell hr hc)
      · have hcu : ¬ (0 < j.val ∧ j.val ≤ (til u).cols) := by rw [htil_cols u]; exact hc
        exact (bordered_eq_none_iff (p := tS) |>.2 (fun h => hc ⟨h.2.2.1, h.2.2.2⟩)).trans
          (bordered_eq_none_iff (p := til u) |>.2 (fun h => hcu ⟨h.2.2.1, h.2.2.2⟩)).symm
    · have hru : ¬ (0 < i.val ∧ i.val ≤ (til u).rows) := by rw [htil_rows u]; exact hr
      exact (bordered_eq_none_iff (p := tS) |>.2 (fun h => hr ⟨h.1, h.2.1⟩)).trans
        (bordered_eq_none_iff (p := til u) |>.2 (fun h => hru ⟨h.1, h.2.1⟩)).symm
  have hborder_left (i : Fin (n + 2)) (j : Fin (n + n + 2)) (hj : j.val ≤ n) :
      tS.bordered i j =
        (til f).bordered (i.cast (by rw [htil_rows f])) (j.cast (by rw [htil_cols f])) :=
    hborder_side f i j fun _ _ => by
      have hlt : j.val - 1 < n := by omega
      simp [tS, hlt]
  have hborder_right (i : Fin (n + 2)) (j : Fin (n + n + 2)) (hj : n + 1 ≤ j.val) :
      tS.bordered i j =
        (til g).bordered (i.cast (by rw [htil_rows g])) (j.cast (by rw [htil_cols g])) :=
    hborder_side g i j fun _ _ => by
      have hnlt : ¬ (j.val - 1 < n) := by omega
      simp [tS, hnlt]
  have hborder_seam (i : Fin (n + 2)) :
      tS.bordered i ⟨n + 1, by omega⟩ =
        (til f).bordered (i.cast (by rw [htil_rows f]))
          ⟨n + 1, by rw [htil_cols f]; omega⟩ := by
    rw [hborder_right i ⟨n + 1, by omega⟩ le_rfl]
    by_cases hr : 0 < i.val ∧ i.val ≤ n
    · have hrf : 0 < i.val ∧ i.val ≤ (til f).rows := by rw [htil_rows f]; exact hr
      have hrg : 0 < i.val ∧ i.val ≤ (til g).rows := by rw [htil_rows g]; exact hr
      have hcf : 0 < n + 1 ∧ n + 1 ≤ (til f).cols := by rw [htil_cols f]; omega
      have hcg : 0 < n + 1 ∧ n + 1 ≤ (til g).cols := by rw [htil_cols g]; omega
      rw [bordered_of_mem (til g) hrg.1 hrg.2 hcg.1 hcg.2,
        bordered_of_mem (til f) hrf.1 hrf.2 hcf.1 hcf.2]
      congr 1
      have hs := congrFun (congrFun hseam ⟨i.val - 1, by omega⟩) 1
      simp only [seam, Fin.val_one] at hs
      have hc1 : (⟨n + 1 - 1, by rw [htil_cols g]; omega⟩ : Fin (til g).cols) =
          ⟨n - 1 + 1, by rw [htil_cols g]; omega⟩ := Fin.ext (by dsimp only; omega)
      have hc2 : (⟨n + 1 - 1, by rw [htil_cols f]; omega⟩ : Fin (til f).cols) =
          ⟨n - 1 + 1, by rw [htil_cols f]; omega⟩ := Fin.ext (by dsimp only; omega)
      exact (congrArg ((til g).entry ⟨i.val - 1, by rw [htil_rows g]; omega⟩) hc1).trans
        (hs.symm.trans (congrArg ((til f).entry ⟨i.val - 1, by rw [htil_rows f]; omega⟩) hc2.symm))
    · have hrf : ¬ (0 < i.val ∧ i.val ≤ (til f).rows) := by rw [htil_rows f]; exact hr
      have hrg : ¬ (0 < i.val ∧ i.val ≤ (til g).rows) := by rw [htil_rows g]; exact hr
      exact (bordered_eq_none_iff (p := til g) |>.2 (fun h => hrg ⟨h.1, h.2.1⟩)).trans
        (bordered_eq_none_iff (p := til f) |>.2 (fun h => hrf ⟨h.1, h.2.1⟩)).symm
  have htS_loc : tS.IsLocal T.tiles := by
    intro r c
    have hrl : r.val < n + 1 := r.isLt
    have hcl : c.val < n + n + 1 := c.isLt
    have hwin_side (u : Fin n → Fin n → Bool)
        (hb : ∀ (i : Fin (n + 2)) (j : Fin (n + n + 2)),
          j.val = c.val ∨ j.val = c.val + 1 →
            tS.bordered i j =
              (til u).bordered (i.cast (by rw [htil_rows u]))
                (j.cast (by rw [htil_cols u]))) :
        tS.window r c ∈ T.tiles := by
      have hweq : tS.window r c =
          (til u).window (r.cast (by rw [htil_rows u])) (c.cast (by rw [htil_cols u])) :=
        Tile.ext
          ((hb ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ (Or.inl rfl)).trans
            (congrArg₂ (til u).bordered (Fin.ext rfl) (Fin.ext rfl)))
          ((hb ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ (Or.inr rfl)).trans
            (congrArg₂ (til u).bordered (Fin.ext rfl) (Fin.ext rfl)))
          ((hb ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ (Or.inl rfl)).trans
            (congrArg₂ (til u).bordered (Fin.ext rfl) (Fin.ext rfl)))
          ((hb ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ (Or.inr rfl)).trans
            (congrArg₂ (til u).bordered (Fin.ext rfl) (Fin.ext rfl)))
      rw [hweq]; exact htil_loc u _ _
    by_cases hclt : c.val < n
    · exact hwin_side f fun i j hj => hborder_left i j (by omega)
    · by_cases hceq : c.val = n
      · have hc_eq : c = ⟨n, by omega⟩ := Fin.ext hceq
        rw [hc_eq]
        have hweq : tS.window r ⟨n, by omega⟩ =
            (til f).window (r.cast (by rw [htil_rows f])) ⟨n, by rw [htil_cols f]; omega⟩ :=
          Tile.ext
            ((hborder_left ⟨r.val, by omega⟩ ⟨n, by omega⟩ le_rfl).trans
              (congrArg₂ (til f).bordered (Fin.ext rfl) (Fin.ext rfl)))
            ((hborder_seam ⟨r.val, by omega⟩).trans
              (congrArg₂ (til f).bordered (Fin.ext rfl) (Fin.ext rfl)))
            ((hborder_left ⟨r.val + 1, by omega⟩ ⟨n, by omega⟩ le_rfl).trans
              (congrArg₂ (til f).bordered (Fin.ext rfl) (Fin.ext rfl)))
            ((hborder_seam ⟨r.val + 1, by omega⟩).trans
              (congrArg₂ (til f).bordered (Fin.ext rfl) (Fin.ext rfl)))
        rw [hweq]; exact htil_loc f _ _
      · exact hwin_side g fun i j hj => hborder_right i j (by omega)
  have hcell_til (u : Fin n → Fin n → Bool) (r c : ℕ) (hr : r < n) (hc : c < n + n) :
      T.proj ((til u).entry ⟨r, by rw [htil_rows u]; exact hr⟩ ⟨c, by rw [htil_cols u]; exact hc⟩) =
        ((sq u).colConcat (sq u) rfl).entry ⟨r, hr⟩ ⟨c, hc⟩ := by
    have h := entry_eq_of_eq (htil_map u) ⟨r, by simp only [map_rows, htil_rows]; exact hr⟩
      ⟨c, by simp only [map_cols, htil_cols]; exact hc⟩
    exact h.trans (congrArg₂ ((sq u).colConcat (sq u) rfl).entry (Fin.ext rfl) (Fin.ext rfl))
  have htS_map : tS.map T.proj = (sq f).colConcat (sq g) rfl := by
    refine ext_nat rfl rfl fun r c hr hc => ?_
    by_cases hlt : c < n
    · simp only [Picture.map, tS, hlt, ↓reduceDIte]
      simpa [colConcat, sq, hlt] using hcell_til f r c hr hc
    · simp only [Picture.map, tS, hlt, ↓reduceDIte]
      simpa [colConcat, sq, hlt] using hcell_til g r c hr hc
  have hmem : (sq f).colConcat (sq g) rfl ∈ doubleSquare α := by
    rw [← hT, ← htS_map]; exact ⟨tS, htS_loc, rfl⟩
  rcases hmem with ⟨q, _, hqsq, hqeq⟩
  have hqr : q.rows = n := by simpa only [colConcat_rows] using (congrArg Picture.rows hqeq).symm
  have hqc : q.cols = n := hqsq.symm.trans hqr
  obtain ⟨h1, h2⟩ :=
    colConcat_inj_of_cols_eq (p₁ := sq f) (q₁ := sq g) rfl rfl hqc.symm hqeq
  have hsq_eq : sq f = sq g := h1.trans h2.symm
  apply hfg
  funext r c
  have hcell : (sq f).entry r c = (sq g).entry r c :=
    (entry_eq_of_eq hsq_eq r c).trans
      (congrArg₂ (sq g).entry (Fin.ext rfl) (Fin.ext rfl))
  simp only [sq] at hcell
  cases hfr : f r c <;> cases hgr : g r c <;>
    simp only [hfr, hgr, Bool.false_eq_true, ↓reduceIte] at hcell ⊢
  · exact (hab hcell).elim
  · exact (hab hcell.symm).elim

/-! ### Complement of `doubleSquare α` belongs to `REC` -/

private inductive Band
  | before | here | after
  deriving DecidableEq

private def Band.equivFin : Band ≃ Fin 3 where
  toFun | .before => 0 | .here => 1 | .after => 2
  invFun | ⟨0, _⟩ => .before | ⟨1, _⟩ => .here | ⟨2, _⟩ => .after
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Finite Band := Finite.of_equiv _ Band.equivFin.symm

private def Band.ofOrd : Ordering → Band
  | .lt => .before | .eq => .here | .gt => .after

private def Band.step : Band → Band → Prop
  | .before, .before => True | .before, .here => True
  | .here, .after => True | .after, .after => True | _, _ => False

private def RowBandTile (t : Tile Band) : Prop :=
  (∀ x y, t.topLeft = some x → t.topRight = some y → x = y) ∧
  (∀ x y, t.bottomLeft = some x → t.bottomRight = some y → x = y) ∧
  (t.topLeft = none → ∀ y, t.bottomLeft = some y → y ≠ .after) ∧
  (t.topRight = none → ∀ y, t.bottomRight = some y → y ≠ .after) ∧
  (t.bottomLeft = none → ∀ x, t.topLeft = some x → x ≠ .before) ∧
  (t.bottomRight = none → ∀ x, t.topRight = some x → x ≠ .before) ∧
  (∀ x y, t.topLeft = some x → t.bottomLeft = some y → Band.step x y) ∧
  (∀ x y, t.topRight = some x → t.bottomRight = some y → Band.step x y)

private theorem isLocal_rowBand_iff {q : Picture Band} (hqne : q.IsNonempty) :
    q.IsLocal {t | RowBandTile t} ↔
      ∃ i : Fin q.rows, ∀ r c, q.entry r c = Band.ofOrd (compare r.val i.val) := by
  obtain ⟨hqr, hqc⟩ := hqne
  constructor
  · intro hqw
    have hrow_const (r : Fin q.rows) (c : Fin q.cols) : q.entry r c = q.entry r ⟨0, hqc⟩ := by
      have h : ∀ k (hk : k < q.cols), q.entry r ⟨k, hk⟩ = q.entry r ⟨0, hqc⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hstep := (hqw ⟨r.val, by omega⟩ ⟨k + 1, by omega⟩).2.1 _ _
            (q.bordered_interior r ⟨k, by omega⟩) (q.bordered_interior r ⟨k + 1, hk⟩)
          exact hstep.symm.trans (ih (by omega))
      exact h c.val c.isLt
    have hvert (r : ℕ) (hr : r + 1 < q.rows) :
        Band.step (q.entry ⟨r, by omega⟩ ⟨0, hqc⟩) (q.entry ⟨r + 1, hr⟩ ⟨0, hqc⟩) :=
      (hqw ⟨r + 1, by omega⟩ ⟨0, by omega⟩).2.2.2.2.2.2.2 _ _
        (q.bordered_interior ⟨r, by omega⟩ ⟨0, hqc⟩) (q.bordered_interior ⟨r + 1, hr⟩ ⟨0, hqc⟩)
    have htop : q.entry ⟨0, hqr⟩ ⟨0, hqc⟩ ≠ .after :=
      (hqw ⟨0, by omega⟩ ⟨0, by omega⟩).2.2.2.1 (q.bordered_top ⟨1, by omega⟩) _
        (q.bordered_interior ⟨0, hqr⟩ ⟨0, hqc⟩)
    have hbot : q.entry ⟨q.rows - 1, by omega⟩ ⟨0, hqc⟩ ≠ .before :=
      (hqw ⟨q.rows, by omega⟩ ⟨0, by omega⟩).2.2.2.2.2.1 (q.bordered_bottom ⟨1, by omega⟩) _
        (bordered_of_mem q (r := ⟨q.rows, by omega⟩) (c := ⟨1, by omega⟩)
          hqr le_rfl Nat.zero_lt_one hqc)
    have hex : ∃ i, ∃ hi : i < q.rows, q.entry ⟨i, hi⟩ ⟨0, hqc⟩ ≠ .before :=
      ⟨q.rows - 1, by omega, hbot⟩
    classical
    let i := Nat.find hex
    obtain ⟨hi_lt, hi_ne⟩ := Nat.find_spec hex
    have hi_here : q.entry ⟨i, hi_lt⟩ ⟨0, hqc⟩ = .here := by
      by_cases hi0 : i = 0
      · have hidx : (⟨i, hi_lt⟩ : Fin q.rows) = ⟨0, hqr⟩ := Fin.ext hi0
        rw [hidx] at hi_ne ⊢
        cases h0 : q.entry ⟨0, hqr⟩ ⟨0, hqc⟩ with
        | before => exact (hi_ne h0).elim
        | here => rfl
        | after => exact (htop h0).elim
      · have hprev : q.entry ⟨i - 1, by omega⟩ ⟨0, hqc⟩ = .before := by
          by_contra hne; exact Nat.find_min hex (by omega : i - 1 < i) ⟨by omega, hne⟩
        have hs := hvert (i - 1) (by omega)
        rw [hprev] at hs
        have hidx : (⟨i - 1 + 1, by omega⟩ : Fin q.rows) = ⟨i, hi_lt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hs
        cases hcur : q.entry ⟨i, hi_lt⟩ ⟨0, hqc⟩ with
        | before => exact (hi_ne hcur).elim
        | here => rfl
        | after => rw [hcur] at hs; exact hs.elim
    have hafter : ∀ r (hr : r < q.rows), i < r → q.entry ⟨r, hr⟩ ⟨0, hqc⟩ = .after := by
      intro r
      induction r with
      | zero => intro _ h; omega
      | succ r ih =>
        intro hr hir
        have hs := hvert r hr
        by_cases heq : r = i
        · subst heq; rw [hi_here] at hs
          cases hcur : q.entry ⟨i + 1, hr⟩ ⟨0, hqc⟩ <;> simp [Band.step, hcur] at hs ⊢
        · rw [ih (by omega) (by omega)] at hs
          cases hcur : q.entry ⟨r + 1, hr⟩ ⟨0, hqc⟩ <;> simp [Band.step, hcur] at hs ⊢
    refine ⟨⟨i, hi_lt⟩, fun r c => ?_⟩
    rw [hrow_const r c]
    rcases lt_trichotomy r.val i with hlt | heq | hgt
    · have hbef : q.entry r ⟨0, hqc⟩ = .before := by
        by_contra hne; exact Nat.find_min hex hlt ⟨r.isLt, hne⟩
      simp [hbef, compare_lt_iff_lt.mpr hlt, Band.ofOrd]
    · have hr_eq : r = ⟨i, hi_lt⟩ := Fin.ext heq
      simp [hr_eq, hi_here, Band.ofOrd]
    · simp [hafter r.val r.isLt hgt, compare_gt_iff_gt.mpr hgt, Band.ofOrd]
  · rintro ⟨i, hi⟩ r c
    have hhor (row : Fin (q.rows + 2)) (col : Fin (q.cols + 1)) :
        ∀ x y, q.bordered row ⟨col.val, Nat.lt_succ_of_lt col.isLt⟩ = some x →
          q.bordered row ⟨col.val + 1, Nat.succ_lt_succ col.isLt⟩ = some y → x = y := by
      intro x y h1 h2
      obtain ⟨_, _, _, rfl, rfl⟩ := bordered_pair_horiz h1 h2
      rw [hi, hi]
    have hver (row : Fin (q.rows + 1)) (col : Fin (q.cols + 2)) :
        (q.bordered ⟨row.val, Nat.lt_succ_of_lt row.isLt⟩ col = none →
          ∀ y, q.bordered ⟨row.val + 1, Nat.succ_lt_succ row.isLt⟩ col = some y → y ≠ .after) ∧
        (q.bordered ⟨row.val + 1, Nat.succ_lt_succ row.isLt⟩ col = none →
          ∀ x, q.bordered ⟨row.val, Nat.lt_succ_of_lt row.isLt⟩ col = some x → x ≠ .before) ∧
        (∀ x y, q.bordered ⟨row.val, Nat.lt_succ_of_lt row.isLt⟩ col = some x →
          q.bordered ⟨row.val + 1, Nat.succ_lt_succ row.isLt⟩ col = some y → Band.step x y) := by
      refine ⟨?_, ?_, ?_⟩
      · intro h1 y h2
        rw [bordered_eq_none_iff] at h1
        obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 h2
        rw [hi]
        have hrow0 : row.val = 0 := by
          by_contra hne; exact h1 ⟨by dsimp only; omega, by dsimp only; omega, hc.1, hc.2⟩
        have h0 : row.val + 1 - 1 = 0 := by omega
        simp only [h0]
        rcases lt_or_eq_of_le (Nat.zero_le i.val) with hlt | heq
        · simp [compare_lt_iff_lt.mpr hlt, Band.ofOrd]
        · simp [compare_eq_iff_eq.mpr heq, Band.ofOrd]
      · intro h1 x h2
        rw [bordered_eq_none_iff] at h1
        obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 h2
        rw [hi]
        have hrowl : row.val = q.rows := by
          by_contra hne; exact h1 ⟨by dsimp only; omega, by dsimp only; omega, hc.1, hc.2⟩
        have hlast : row.val - 1 = q.rows - 1 := by omega
        simp only [hlast]
        rcases lt_or_eq_of_le (show i.val ≤ q.rows - 1 by omega) with hlt | heq
        · simp [compare_gt_iff_gt.mpr hlt, Band.ofOrd]
        · simp [compare_eq_iff_eq.mpr heq.symm, Band.ofOrd]
      · intro x y h1 h2
        obtain ⟨hr1, hr2, _, rfl, rfl⟩ := bordered_pair_vert h1 h2
        rw [hi, hi]
        rcases lt_trichotomy (row.val - 1) i.val with hlt | heq | hgt
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt2 | heq2
          · simp [compare_lt_iff_lt.mpr hlt, compare_lt_iff_lt.mpr (by omega : row.val < i.val),
              Band.ofOrd, Band.step]
          · simp [compare_lt_iff_lt.mpr hlt, compare_eq_iff_eq.mpr (by omega : row.val = i.val),
              Band.ofOrd, Band.step]
        · simp [compare_eq_iff_eq.mpr heq, compare_gt_iff_gt.mpr (by omega : i.val < row.val),
            Band.ofOrd, Band.step]
        · simp [compare_gt_iff_gt.mpr hgt, compare_gt_iff_gt.mpr (by omega : i.val < row.val),
            Band.ofOrd, Band.step]
    have hl := hver r ⟨c.val, by omega⟩
    have hr := hver r ⟨c.val + 1, by omega⟩
    exact ⟨hhor ⟨r.val, by omega⟩ c, hhor ⟨r.val + 1, by omega⟩ c,
      hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2, hr.2.2⟩

private def ColBandTile (t : Tile Band) : Prop := RowBandTile t.transpose

private theorem isLocal_colBand_iff {q : Picture Band} (hqne : q.IsNonempty) :
    q.IsLocal {t | ColBandTile t} ↔
      ∃ j : Fin q.cols, ∀ r c, q.entry r c = Band.ofOrd (compare c.val j.val) := by
  have htr : q.IsLocal {t | ColBandTile t} ↔ q.transpose.IsLocal {t | RowBandTile t} := by
    constructor
    · intro hqw r c; exact (window_transpose q r c).symm ▸ hqw c r
    · intro hqw r c
      have hw := window_transpose q c r
      have h := hqw c r
      rw [hw] at h
      exact h
  rw [htr, isLocal_rowBand_iff ((isNonempty_transpose q).2 hqne)]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, fun r c => hj c r⟩, fun ⟨j, hj⟩ => ⟨j, fun r c => hj c r⟩⟩

private theorem band_ofOrd_eq_here_iff (x y : ℕ) :
    Band.ofOrd (compare x y) = .here ↔ x = y := by
  rcases lt_trichotomy x y with h | h | h
  · simp only [compare_lt_iff_lt.mpr h, Band.ofOrd, reduceCtorEq, false_iff]; omega
  · simp only [compare_eq_iff_eq.mpr h, Band.ofOrd, true_iff]; exact h
  · simp only [compare_gt_iff_gt.mpr h, Band.ofOrd, reduceCtorEq, false_iff]; omega

private structure MismatchState (α : Type u) where
  sym : α
  row : Band
  colL : Band
  colR : Band
  diag : Bool

private def MismatchState.equivProd (α : Type u) :
    MismatchState α ≃ α × Band × Band × Band × Bool where
  toFun s := (s.sym, s.row, s.colL, s.colR, s.diag)
  invFun := fun (sym, row, colL, colR, diag) => ⟨sym, row, colL, colR, diag⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance [Finite α] : Finite (MismatchState α) :=
  Finite.of_equiv _ (MismatchState.equivProd α).symm

private theorem isRecognizable_shiftMismatch (α : Type u) [Finite α] (a b : α) :
    IsRecognizable {p : Picture α | p.IsNonempty ∧
      ∃ (r : Fin p.rows) (c : ℕ) (hc : c + p.rows < p.cols),
        p.entry r ⟨c, by omega⟩ = a ∧ p.entry r ⟨c + p.rows, hc⟩ = b} := by
  let pin (s : MismatchState α) : Prop :=
    (s.row = .here ∧ s.colL = .here → s.sym = a) ∧ (s.row = .here ∧ s.colR = .here → s.sym = b)
  let valid (t : Tile (MismatchState α)) : Prop :=
    RowBandTile (t.map MismatchState.row) ∧
    ColBandTile (t.map MismatchState.colL) ∧
    ColBandTile (t.map MismatchState.colR) ∧
    (t.topLeft = none → ∀ s, t.bottomLeft = some s → (s.diag = true ↔ s.colL = .here)) ∧
    (t.topRight = none → ∀ s, t.bottomRight = some s → (s.diag = true ↔ s.colL = .here)) ∧
    (t.topLeft = none → t.bottomLeft = none →
      ∀ s₁ s₂, t.topRight = some s₁ → t.bottomRight = some s₂ → s₂.diag = false) ∧
    (∀ s₁ s₂, t.topLeft = some s₁ → t.bottomRight = some s₂ → s₁.diag = s₂.diag) ∧
    (t.topLeft = none → t.bottomLeft = none → t.bottomRight = none →
      ∀ s, t.topRight = some s → s.colR ≠ .here) ∧
    (t.topRight = none → t.bottomLeft = none → t.bottomRight = none →
      ∀ s, t.topLeft = some s → s.diag = false) ∧
    (t.bottomLeft = none → t.bottomRight = none →
      ∀ s₁ s₂, t.topLeft = some s₁ → t.topRight = some s₂ →
        (s₁.diag = true ↔ s₂.colR = .here)) ∧
    (∀ s, t.topLeft = some s ∨ t.topRight = some s ∨
      t.bottomLeft = some s ∨ t.bottomRight = some s → pin s)
  refine isRecognizable_of_tilingOnNonempty {t | valid t} MismatchState.sym fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    obtain ⟨r₀, hr₀⟩ := (isLocal_rowBand_iff (q := q.map MismatchState.row) ⟨hqr, hqc⟩).1
      fun r c => (window_map MismatchState.row q r c).symm ▸ (hqw r c).1
    obtain ⟨c₁, hc₁⟩ := (isLocal_colBand_iff (q := q.map MismatchState.colL) ⟨hqr, hqc⟩).1
      fun r c => (window_map MismatchState.colL q r c).symm ▸ (hqw r c).2.1
    obtain ⟨c₂, hc₂⟩ := (isLocal_colBand_iff (q := q.map MismatchState.colR) ⟨hqr, hqc⟩).1
      fun r c => (window_map MismatchState.colR q r c).symm ▸ (hqw r c).2.2.1
    let r₀' : Fin q.rows := r₀
    let c₁' : Fin q.cols := c₁
    let c₂' : Fin q.cols := c₂
    have hdiag : ∀ r (hr : r < q.rows) c (hc : c < q.cols),
        (q.entry ⟨r, hr⟩ ⟨c, hc⟩).diag = true ↔ c = c₁'.val + r := by
      intro r
      induction r with
      | zero =>
        intro hr c hc
        have h0 := (hqw ⟨0, by omega⟩ ⟨c, by omega⟩).2.2.2.2.1
          (q.bordered_top ⟨c + 1, by omega⟩) _ (q.bordered_interior ⟨0, hr⟩ ⟨c, hc⟩)
        have hcl : (q.entry ⟨0, hr⟩ ⟨c, hc⟩).colL = Band.ofOrd (compare c c₁'.val) :=
          hc₁ ⟨0, hr⟩ ⟨c, hc⟩
        rw [h0, hcl, band_ofOrd_eq_here_iff]; omega
      | succ r ih =>
        intro hr c
        cases c with
        | zero =>
          intro hc
          have hf := (hqw ⟨r + 1, by omega⟩ ⟨0, by omega⟩).2.2.2.2.2.1
            (q.bordered_left ⟨r + 1, by omega⟩) (q.bordered_left ⟨r + 2, by omega⟩) _ _
            (q.bordered_interior ⟨r, by omega⟩ ⟨0, hc⟩) (q.bordered_interior ⟨r + 1, hr⟩ ⟨0, hc⟩)
          simp [hf]
        | succ c =>
          intro hc
          have hstep := (hqw ⟨r + 1, by omega⟩ ⟨c + 1, by omega⟩).2.2.2.2.2.2.1 _ _
            (q.bordered_interior ⟨r, by omega⟩ ⟨c, by omega⟩)
            (q.bordered_interior ⟨r + 1, hr⟩ ⟨c + 1, hc⟩)
          rw [← hstep, ih (by omega) c (by omega)]; omega
    have hcr_all (r : Fin q.rows) (c : Fin q.cols) :
        (q.entry r c).colR = Band.ofOrd (compare c.val c₂'.val) := hc₂ r c
    have hc₂_pos : 0 < c₂'.val := by
      by_contra h0
      have hc20 : c₂'.val = 0 := by omega
      have hne := (hqw ⟨q.rows, by omega⟩ ⟨0, by omega⟩).2.2.2.2.2.2.2.1
        (q.bordered_left ⟨q.rows, by omega⟩) (q.bordered_left ⟨q.rows + 1, by omega⟩)
        (q.bordered_bottom ⟨1, by omega⟩) _
        (bordered_of_mem q (r := ⟨q.rows, by omega⟩) (c := ⟨1, by omega⟩)
          hqr le_rfl Nat.zero_lt_one hqc)
      have hcr : (q.entry ⟨q.rows - 1, by omega⟩ ⟨0, hqc⟩).colR = .here := by
        rw [hcr_all ⟨q.rows - 1, by omega⟩ ⟨0, hqc⟩, hc20, band_ofOrd_eq_here_iff]
      exact hne hcr
    have hc₂_eq : c₂'.val = c₁'.val + q.rows := by
      have hcr : (q.entry ⟨q.rows - 1, by omega⟩ c₂').colR = .here := by
        rw [hcr_all ⟨q.rows - 1, by omega⟩ c₂', band_ofOrd_eq_here_iff]
      have hd := ((hqw ⟨q.rows, by omega⟩ ⟨c₂'.val, by omega⟩).2.2.2.2.2.2.2.2.2.1
        (q.bordered_bottom ⟨c₂'.val, by omega⟩) (q.bordered_bottom ⟨c₂'.val + 1, by omega⟩) _ _
        (bordered_of_mem q (r := ⟨q.rows, by omega⟩) (c := ⟨c₂'.val, by omega⟩)
          hqr le_rfl hc₂_pos (Nat.le_of_lt c₂'.isLt))
        (bordered_of_mem q (r := ⟨q.rows, by omega⟩) (c := ⟨c₂'.val + 1, by omega⟩)
          hqr le_rfl (by dsimp; omega) c₂'.isLt)).2 hcr
      have hd' := (hdiag (q.rows - 1) (by omega) (c₂'.val - 1) (by omega)).1 hd
      omega
    have hpin_at (c : Fin q.cols) : pin (q.entry r₀' c) :=
      (hqw ⟨r₀'.val, by omega⟩ ⟨c.val, by omega⟩).2.2.2.2.2.2.2.2.2.2 _
        (Or.inr (Or.inr (Or.inr (q.bordered_interior r₀' c))))
    have ha : (q.entry r₀' c₁').sym = a := (hpin_at c₁').1
      ⟨(hr₀ r₀' c₁').trans ((band_ofOrd_eq_here_iff _ _).2 rfl),
       (hc₁ r₀' c₁').trans ((band_ofOrd_eq_here_iff _ _).2 rfl)⟩
    have hb : (q.entry r₀' c₂').sym = b := (hpin_at c₂').2
      ⟨(hr₀ r₀' c₂').trans ((band_ofOrd_eq_here_iff _ _).2 rfl),
       (hc₂ r₀' c₂').trans ((band_ofOrd_eq_here_iff _ _).2 rfl)⟩
    have hc2_lt : c₁'.val + q.rows < q.cols := by rw [← hc₂_eq]; exact c₂'.isLt
    refine ⟨⟨hqr, hqc⟩, r₀', c₁'.val, hc2_lt, ?_, ?_⟩
    · have hidx : (⟨c₁'.val, by omega⟩ : Fin q.cols) = c₁' := Fin.eta c₁' _
      simpa [Picture.map, hidx] using ha
    · have hidx : (⟨c₁'.val + q.rows, hc2_lt⟩ : Fin q.cols) = c₂' := Fin.ext hc₂_eq.symm
      simpa [Picture.map, hidx] using hb
  · rintro ⟨⟨hpr, hpc⟩, r₀, c₁, hc₁_lt, ha, hb⟩
    let c₁' : Fin p.cols := ⟨c₁, by omega⟩
    let c₂' : Fin p.cols := ⟨c₁ + p.rows, hc₁_lt⟩
    let q : Picture (MismatchState α) := {
      rows := p.rows, cols := p.cols, empty_iff := p.empty_iff
      entry := fun r c => ⟨p.entry r c, Band.ofOrd (compare r.val r₀.val),
        Band.ofOrd (compare c.val c₁'.val), Band.ofOrd (compare c.val c₂'.val),
        decide (c.val = c₁ + r.val)⟩ }
    have hqr : q.rows = p.rows := rfl
    have hqc : q.cols = p.cols := rfl
    have hrow := (isLocal_rowBand_iff (q := q.map MismatchState.row) ⟨hpr, hpc⟩).2
      ⟨r₀, fun _ _ => rfl⟩
    have hcolL := (isLocal_colBand_iff (q := q.map MismatchState.colL) ⟨hpr, hpc⟩).2
      ⟨c₁', fun _ _ => rfl⟩
    have hcolR := (isLocal_colBand_iff (q := q.map MismatchState.colR) ⟨hpr, hpc⟩).2
      ⟨c₂', fun _ _ => rfl⟩
    have hpin_cell (r : Fin p.rows) (c : Fin p.cols) : pin (q.entry r c) := by
      constructor
      · rintro ⟨hr, hc⟩
        have hr_eq : r = r₀ := Fin.ext ((band_ofOrd_eq_here_iff r.val r₀.val).1 hr)
        have hc_eq : c = c₁' := Fin.ext ((band_ofOrd_eq_here_iff c.val c₁'.val).1 hc)
        subst hr_eq; subst hc_eq; exact ha
      · rintro ⟨hr, hc⟩
        have hr_eq : r = r₀ := Fin.ext ((band_ofOrd_eq_here_iff r.val r₀.val).1 hr)
        have hc_eq : c = c₂' := Fin.ext ((band_ofOrd_eq_here_iff c.val c₂'.val).1 hc)
        subst hr_eq; subst hc_eq; exact hb
    have htop_init (r : Fin (p.rows + 1)) (col : Fin (p.cols + 2)) :
        q.bordered ⟨r.val, by omega⟩ col = none →
          ∀ s, q.bordered ⟨r.val + 1, by omega⟩ col = some s →
            (s.diag = true ↔ s.colL = .here) := by
      intro h1 s h2
      rw [bordered_eq_none_iff] at h1
      obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 h2
      have hr0 : r.val + 1 - 1 = 0 := by dsimp [q] at h1 hr hc; omega
      simp only [q, c₁', hr0, Nat.add_zero, decide_eq_true_eq, band_ofOrd_eq_here_iff]
    refine ⟨q, fun r c =>
      ⟨by simpa [window_map] using hrow r c,
       by simpa [window_map] using hcolL r c,
       by simpa [window_map] using hcolR r c,
       htop_init r ⟨c.val, by omega⟩, htop_init r ⟨c.val + 1, by omega⟩,
       ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro htl hbl s₁ s₂ htr hbr
      simp only [window, bordered_eq_none_iff] at htl hbl
      obtain ⟨hr1, hr2, hc, rfl, rfl⟩ := bordered_pair_vert htr hbr
      dsimp only [q] at htl hbl hr1 hr2 hc ⊢
      simp only [decide_eq_false_iff_not]; omega
    · intro s₁ s₂ htl hbr
      simp only [window] at htl hbr
      obtain ⟨hr1, hc1, rfl⟩ := bordered_eq_some_iff.1 htl
      obtain ⟨hr2, hc2, rfl⟩ := bordered_eq_some_iff.1 hbr
      dsimp only [q] at hr1 hc1 hr2 hc2 ⊢
      simp only [decide_eq_decide]; exact ⟨fun h => by omega, fun h => by omega⟩
    · intro htl hbl hbr s htr
      simp only [window, bordered_eq_none_iff] at htl hbl hbr
      simp only [window] at htr
      obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 htr
      dsimp only [q, c₂'] at htl hbl hbr hr hc ⊢
      simp only [ne_eq, band_ofOrd_eq_here_iff]; omega
    · intro htr hbl hbr s htl
      simp only [window, bordered_eq_none_iff] at htr hbl hbr
      simp only [window] at htl
      obtain ⟨hr, hc, rfl⟩ := bordered_eq_some_iff.1 htl
      dsimp only [q] at htr hbl hbr hr hc ⊢
      simp only [decide_eq_false_iff_not]; omega
    · intro hbl hbr s₁ s₂ htl htr
      simp only [window, bordered_eq_none_iff] at hbl hbr
      simp only [window] at htl htr
      obtain ⟨hr, hc1, hc2, rfl, rfl⟩ := bordered_pair_horiz htl htr
      dsimp only [q, c₂'] at hbl hbr hr hc1 hc2 ⊢
      simp only [decide_eq_true_eq, band_ofOrd_eq_here_iff]; omega
    · intro s hs
      have hmem_border {i : Fin (q.rows + 2)} {j : Fin (q.cols + 2)} (h : q.bordered i j = some s) :
          pin s := by
        obtain ⟨_, _, rfl⟩ := bordered_eq_some_iff.1 h
        exact hpin_cell _ _
      rcases hs with h | h | h | h <;> (simp only [window] at h; exact hmem_border h)

private theorem isRecognizable_colOne (α : Type u) [Finite α] :
    IsRecognizable {p : Picture α | p.IsNonempty ∧ p.cols = 1} := by
  let Θ : Set (Tile α) :=
    {t | ¬ (t.topLeft.isSome ∧ t.topRight.isSome) ∧ ¬ (t.bottomLeft.isSome ∧ t.bottomRight.isSome)}
  refine (IsRecognizable.of_local ⟨Θ, rfl⟩).of_eq_on_isNonempty fun p hp => ?_
  constructor
  · intro hpw
    refine ⟨hp, ?_⟩
    have htr : p.transpose.rows = 1 := rows_eq_one_of_no_vert_adj ((isNonempty_transpose p).2 hp)
      fun r c => by
        have hw := window_transpose p r c
        rw [hw]
        exact (hpw c r).2
    exact htr
  · rintro ⟨_, hc1⟩ r c
    have hno (i : Fin (p.rows + 2)) :
        ¬ ((p.bordered i ⟨c.val, by omega⟩).isSome ∧
          (p.bordered i ⟨c.val + 1, by omega⟩).isSome) := by
      rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h2
      obtain ⟨_, hc1', hc2', _, _⟩ := bordered_pair_horiz hx hy
      omega
    exact ⟨hno ⟨r.val, by omega⟩, hno ⟨r.val + 1, by omega⟩⟩

/-- Over any finite alphabet, the complement of `doubleSquare α` in `α⁺⁺` is recognizable
(`REC`) [GiammarresiRestivo1997]. -/
theorem isRecognizable_complInNonempty_doubleSquare (α : Type u) [Finite α] :
    IsRecognizable (complInNonempty (doubleSquare α)) := by
  let L_sq : Set (Picture α) := squares α
  let L_2 : Set (Picture α) := colConcatLang L_sq L_sq
  let L_1 : Set (Picture α) := {p : Picture α | p.IsNonempty ∧ p.cols = 1}
  let L_gt : Set (Picture α) := colConcatLang L_2 (nonemptyUniv α)
  let L_lt : Set (Picture α) := L_1 ∪ rowConcatLang L_2 (nonemptyUniv α) ∪
    rowConcatLang (colConcatLang L_2 L_1) (nonemptyUniv α)
  let L_diff : Set (Picture α) := L_2 ∩ ⋃ ab : {x : α × α // x.1 ≠ x.2},
    {p : Picture α | p.IsNonempty ∧
      ∃ (r : Fin p.rows) (c : ℕ) (hc : c + p.rows < p.cols),
        p.entry r ⟨c, by omega⟩ = ab.val.1 ∧ p.entry r ⟨c + p.rows, hc⟩ = ab.val.2}
  have hL2_eq : L_2 = {p : Picture α | p.IsNonempty ∧ p.cols = 2 * p.rows} := by
    ext p
    constructor
    · rintro ⟨p₁, ⟨hp₁, hs₁⟩, p₂, ⟨_, hs₂⟩, hr, rfl⟩
      exact ⟨isNonempty_colConcat hr hp₁, by simp only [colConcat_rows, colConcat_cols]; omega⟩
    · rintro ⟨⟨hpr, hpc⟩, hcols⟩
      let q₁ : Picture α := ⟨p.rows, p.rows, by omega, fun r c => p.entry r ⟨c.val, by omega⟩⟩
      let q₂ : Picture α :=
        ⟨p.rows, p.rows, by omega, fun r c => p.entry r ⟨p.rows + c.val, by omega⟩⟩
      refine ⟨q₁, ⟨⟨hpr, hpr⟩, rfl⟩, q₂, ⟨⟨hpr, hpr⟩, rfl⟩, rfl,
        ext_nat rfl (by simp only [q₁, q₂, colConcat_cols]; omega) fun r c hr hc => ?_⟩
      by_cases hlt : c < p.rows
      · simp [q₁, colConcat, hlt]
      · simp only [q₁, q₂, colConcat, hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
  have hLgt_eq : L_gt = {p : Picture α | p.IsNonempty ∧ 2 * p.rows < p.cols} := by
    ext p
    constructor
    · rintro ⟨p₁, hp₁, p₂, hp₂, hr, rfl⟩
      rw [hL2_eq] at hp₁
      rcases hp₁ with ⟨hp₁ne, hp₁c⟩
      exact ⟨isNonempty_colConcat hr hp₁ne, by
        simp only [colConcat_rows, colConcat_cols]; have := hp₂.2; omega⟩
    · rintro ⟨⟨hpr, hpc⟩, hgt⟩
      let q₁ : Picture α := ⟨p.rows, 2 * p.rows, by omega, fun r c => p.entry r ⟨c.val, by omega⟩⟩
      let q₂ : Picture α := ⟨p.rows, p.cols - 2 * p.rows, by omega,
        fun r c => p.entry r ⟨2 * p.rows + c.val, by omega⟩⟩
      refine ⟨q₁, by rw [hL2_eq]; exact ⟨⟨hpr, by dsimp only [q₁]; omega⟩, rfl⟩,
        q₂, ⟨hpr, by dsimp only [q₂]; omega⟩, rfl,
        ext_nat rfl (by simp only [q₁, q₂, colConcat_cols]; omega) fun r c hr hc => ?_⟩
      by_cases hlt : c < 2 * p.rows
      · simp [q₁, colConcat, hlt]
      · simp only [q₁, q₂, colConcat, hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
  have hL21_eq : colConcatLang L_2 L_1 =
      {p : Picture α | p.IsNonempty ∧ p.cols = 2 * p.rows + 1} := by
    ext p
    constructor
    · rintro ⟨p₁, hp₁, p₂, ⟨_, hc2⟩, hr, rfl⟩
      rw [hL2_eq] at hp₁
      rcases hp₁ with ⟨hp₁ne, hp₁c⟩
      exact ⟨isNonempty_colConcat hr hp₁ne, by simp only [colConcat_rows, colConcat_cols]; omega⟩
    · rintro ⟨⟨hpr, hpc⟩, hcols⟩
      let q₁ : Picture α := ⟨p.rows, 2 * p.rows, by omega, fun r c => p.entry r ⟨c.val, by omega⟩⟩
      let q₂ : Picture α := ⟨p.rows, 1, by omega, fun r _ => p.entry r ⟨2 * p.rows, by omega⟩⟩
      refine ⟨q₁, by rw [hL2_eq]; exact ⟨⟨hpr, by dsimp only [q₁]; omega⟩, rfl⟩, q₂,
        ⟨⟨hpr, Nat.zero_lt_one⟩, rfl⟩, rfl,
        ext_nat rfl (by simp only [q₁, q₂, colConcat_cols]; omega) fun r c hr hc => ?_⟩
      by_cases hlt : c < 2 * p.rows
      · simp [q₁, colConcat, hlt]
      · simp only [q₁, q₂, colConcat, hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
  have hLlt_eq : L_lt = {p : Picture α | p.IsNonempty ∧ p.cols < 2 * p.rows} := by
    ext p
    constructor
    · rintro ((⟨hpne, hc1⟩ | ⟨p₁, hp₁, p₂, hp₂, hc, rfl⟩) | ⟨p₁, hp₁, p₂, hp₂, hc, rfl⟩)
      · exact ⟨hpne, by have := hpne.1; omega⟩
      · rw [hL2_eq] at hp₁
        rcases hp₁ with ⟨hp₁ne, hp₁c⟩
        exact ⟨isNonempty_rowConcat hc hp₁ne, by
          simp only [rowConcat_rows, rowConcat_cols]; have := hp₂.1; omega⟩
      · rw [hL21_eq] at hp₁
        rcases hp₁ with ⟨hp₁ne, hp₁c⟩
        exact ⟨isNonempty_rowConcat hc hp₁ne, by
          simp only [rowConcat_rows, rowConcat_cols]; have := hp₂.1; omega⟩
    · rintro ⟨⟨hpr, hpc⟩, hlt⟩
      by_cases hc1 : p.cols = 1
      · exact Or.inl (Or.inl ⟨⟨hpr, hpc⟩, hc1⟩)
      · let k := p.cols / 2
        have hk_pos : 0 < k := by omega
        let q₁ : Picture α := ⟨k, p.cols, by omega, fun r c => p.entry ⟨r.val, by omega⟩ c⟩
        let q₂ : Picture α :=
          ⟨p.rows - k, p.cols, by omega, fun r c => p.entry ⟨k + r.val, by omega⟩ c⟩
        have hcat : p = q₁.rowConcat q₂ rfl := by
          refine ext_nat (by simp only [q₁, q₂, rowConcat_rows]; omega) rfl fun r c hr hc => ?_
          by_cases hrl : r < k
          · simp [q₁, rowConcat, hrl]
          · simp only [q₁, q₂, rowConcat, hrl, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
        by_cases hmod : p.cols % 2 = 0
        · left; right
          exact ⟨q₁, by rw [hL2_eq]; exact ⟨⟨hk_pos, hpc⟩, by simp only [q₁]; omega⟩,
            q₂, ⟨by dsimp only [q₂, k]; omega, hpc⟩, rfl, hcat⟩
        · right
          exact ⟨q₁, by rw [hL21_eq]; exact ⟨⟨hk_pos, hpc⟩, by simp only [q₁]; omega⟩,
            q₂, ⟨by dsimp only [q₂, k]; omega, hpc⟩, rfl, hcat⟩
  have hcompl_eq : complInNonempty (doubleSquare α) = L_lt ∪ L_gt ∪ L_diff := by
    ext p
    rw [hLlt_eq, hLgt_eq]
    dsimp only [L_diff]
    rw [hL2_eq]
    simp only [complInNonempty, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hpne, hnot⟩
      rcases lt_trichotomy p.cols (2 * p.rows) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hpne, hlt⟩)
      · right
        refine ⟨⟨hpne, heq⟩, ?_⟩
        by_contra hall
        push Not at hall
        apply hnot
        let q : Picture α :=
          ⟨p.rows, p.rows, by have := hpne.1; omega, fun r c => p.entry r ⟨c.val, by omega⟩⟩
        refine ⟨q, ⟨hpne.1, hpne.1⟩, rfl,
          ext_nat rfl (by simp only [q, colConcat_cols]; omega) fun r c hr hc => ?_⟩
        by_cases hlt : c < p.rows
        · simp [q, colConcat, hlt]
        · simp only [q, colConcat, hlt, ↓reduceDIte, Fin.cast_refl]
          have hsub : c - p.rows + p.rows < p.cols := by omega
          by_contra hne
          have h := hall ⟨(p.entry ⟨r, hr⟩ ⟨c - p.rows, by omega⟩, p.entry ⟨r, hr⟩ ⟨c, hc⟩),
            fun h' => hne h'.symm⟩ hpne ⟨r, hr⟩ (c - p.rows) hsub rfl
          have hidx : (⟨c - p.rows + p.rows, hsub⟩ : Fin p.cols) = ⟨c, hc⟩ :=
            Fin.ext (by dsimp only; omega)
          exact h (by rw [hidx])
      · exact Or.inl (Or.inr ⟨hpne, hgt⟩)
    · rintro ((⟨hpne, hlt⟩ | ⟨hpne, hgt⟩) | ⟨⟨hpne, _⟩, ⟨⟨⟨a, b⟩, hab⟩, _, r, c, hc, ha, hb⟩⟩)
      · exact ⟨hpne, fun ⟨q, _, hsq, hq⟩ => by
          rw [hq] at hlt; simp only [colConcat_rows, colConcat_cols] at hlt; omega⟩
      · exact ⟨hpne, fun ⟨q, _, hsq, hq⟩ => by
          rw [hq] at hgt; simp only [colConcat_rows, colConcat_cols] at hgt; omega⟩
      · refine ⟨hpne, ?_⟩
        rintro ⟨q, _, hsq, rfl⟩
        have hc_lt : c < q.cols := by simp only [colConcat_rows, colConcat_cols] at hc; omega
        have ha' : q.entry r ⟨c, hc_lt⟩ = a := by simpa [colConcat, hc_lt] using ha
        have hb' : q.entry r ⟨c, hc_lt⟩ = b := by
          have hnlt : ¬ (c + q.rows < q.cols) := by omega
          have hidx : (⟨c + q.rows - q.cols, by omega⟩ : Fin q.cols) = ⟨c, hc_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          simpa [colConcat, hnlt, hidx] using hb
        exact hab (ha'.symm.trans hb')
  have hsq_rec : IsRecognizable L_sq := isRecognizable_squares α
  have h2_rec : IsRecognizable L_2 := hsq_rec.colConcat hsq_rec
  have h1_rec : IsRecognizable L_1 := isRecognizable_colOne α
  have huniv_rec : IsRecognizable (nonemptyUniv α) := isRecognizable_nonemptyUniv_iff.2 ‹_›
  have hlt_rec : IsRecognizable L_lt :=
    (h1_rec.union (h2_rec.rowConcat huniv_rec)).union
      ((h2_rec.colConcat h1_rec).rowConcat huniv_rec)
  have hgt_rec : IsRecognizable L_gt := h2_rec.colConcat huniv_rec
  have hdiff_rec : IsRecognizable L_diff :=
    h2_rec.inter (IsRecognizable.iUnion fun ab => isRecognizable_shiftMismatch α ab.val.1 ab.val.2)
  rw [hcompl_eq]
  exact (hlt_rec.union hgt_rec).union hdiff_rec

/-- Over any finite alphabet, the full complement `(doubleSquare α)ᶜ` in `α**` is recognizable
(`REC`) [GiammarresiRestivo1997]. -/
theorem isRecognizable_compl_doubleSquare (α : Type u) [Finite α] :
    IsRecognizable (doubleSquare α)ᶜ :=
  (isRecognizable_complInNonempty_doubleSquare α).of_eq_on_isNonempty fun _ hp => by
    simp [complInNonempty, hp]

/-- The class `REC` of recognizable picture languages is not closed under complementation
within `α⁺⁺` over any finite alphabet with at least two symbols [GiammarresiRestivo1997]. -/
theorem exists_isRecognizable_not_isRecognizable_complInNonempty
    (α : Type u) [Finite α] [Nontrivial α] :
    ∃ L : Set (Picture α), IsRecognizable L ∧ ¬ IsRecognizable (complInNonempty L) :=
  ⟨complInNonempty (doubleSquare α), isRecognizable_complInNonempty_doubleSquare α, by
    simpa [complInNonempty_complInNonempty_of_subset (doubleSquare_subset_nonemptyUniv α)]
      using not_isRecognizable_doubleSquare α⟩

/-- The class `REC` of recognizable picture languages is not closed under set complementation
over any finite alphabet with at least two symbols [GiammarresiRestivo1997]. -/
theorem exists_isRecognizable_not_isRecognizable_compl
    (α : Type u) [Finite α] [Nontrivial α] :
    ∃ L : Set (Picture α), IsRecognizable L ∧ ¬ IsRecognizable Lᶜ :=
  ⟨(doubleSquare α)ᶜ, isRecognizable_compl_doubleSquare α, by
    simpa using not_isRecognizable_doubleSquare α⟩

end Cslib.Picture
