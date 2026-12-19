/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Terms

/-!
# Hirsch construction: `PathSlack`

Formalizes the `PathSlack` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Mode`, `weight`, `entry`, `slack`, `dictionary`, `states`.

## Main results

* `entry_le`, `attained`, `slack_nonneg`, `slack_zero`, `slack_pos`, `slack_merge`, and 6 further
  entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.PathSlack` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer.World

variable {X : Type*} {n V : ℕ} (w : World X n) (D : ℕ) (ok : Fin V → X → Prop)

/-- Definition `Mode` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
abbrev Mode (D : ℕ) := Bool × Fin (D + 1)

/-- Definition `weight` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
def weight (n j : ℕ) (p : Mode D) := (1 / 4 : ℝ) ^ cost n j p.1 p.2

/-- Definition `entry` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
def entry (x : X) (l : Fin V) (p : Mode D) : ℝ :=
  open Classical in
  if w.Escape (ok l) x p.1 p.2 then weight D n (w.layer x) p else 0

/-- Definition `slack` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
def slack (x : X) (l : Fin V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p => w.entry D ok x l p)

/-- Theorem `entry_le` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem entry_le (x : X) (l : Fin V) (p : Mode D) : w.entry D ok x l p ≤ w.slack D ok x l :=
  Finset.le_sup' (f := fun p => w.entry D ok x l p) (Finset.mem_univ p)

/-- Theorem `attained` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem attained (x : X) (l : Fin V) : ∃ p, w.slack D ok x l = w.entry D ok x l p := by
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p => w.entry D ok x l p)
  exact ⟨p, hp⟩

/-- Theorem `slack_nonneg` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem slack_nonneg (x : X) : 0 ≤ w.slack D ok x := by
  intro l
  obtain ⟨p, hp⟩ := w.attained D ok x l
  rw [hp]
  change 0 ≤ _
  unfold entry weight
  split <;> positivity

/-- Theorem `slack_zero` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem slack_zero {x : X} {l : Fin V} (hn : ¬ok l x) : w.slack D ok x l = 0 := by
  obtain ⟨p, hp⟩ := w.attained D ok x l
  have hh : ¬w.Escape (ok l) x p.1 p.2 := fun he => hn he.good
  simp [hp, entry, hh]

/-- Theorem `slack_pos` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem slack_pos {x : X} {l : Fin V} {d : Bool} (hw : w.Escape (ok l) x d D) :
    0 < w.slack D ok x l := by
  apply lt_of_lt_of_le _ (w.entry_le D ok x l (d, ⟨D, by omega⟩))
  simp only [entry, hw, ↓reduceIte, weight]
  positivity

/-- Theorem `slack_merge` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem slack_merge {x : X} (hx : w.live x) (l : Fin V) :
    w.slack D ok x l ≤ (1 / 4 : ℝ) *
      max (w.slack D ok (w.step x false) l) (w.slack D ok (w.step x true) l) := by
  obtain ⟨⟨d, k⟩, he⟩ := w.attained D ok x l
  rw [he, entry]
  split
  · rename_i hw
    cases hw with
    | done _ hh => contradiction
    | @go _ _ e _ m _ _ hb ht =>
      have hm : m < D + 1 := by have := k.isLt; omega
      let p : Mode D := (e, ⟨m, hm⟩)
      have hs : weight D n (w.layer (w.step x e)) p ≤ w.slack D ok (w.step x e) l := by
        simpa [entry, p, ht] using w.entry_le D ok (w.step x e) l p
      have hc := cost_step hx hb
      calc
        _ ≤ (1 / 4 : ℝ) ^ (cost n (w.layer (w.step x e)) e m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
        _ = (1 / 4 : ℝ) * weight D n (w.layer (w.step x e)) p := pow_succ' ..
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (hs.trans ?_) (by norm_num)
          cases e
          · exact le_max_left ..
          · exact le_max_right ..
  · exact mul_nonneg (by norm_num) ((w.slack_nonneg D ok _ l).trans (le_max_left ..))

/-- Definition `dictionary` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
def dictionary (V D n j : ℕ) : Finset (Values V) :=
  Finset.univ.image (fun f : Fin V → Option (Mode D) => fun l => (f l).elim 0 (weight D n j))

/-- Theorem `slack_mem` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem slack_mem (x : X) : w.slack D ok x ∈ dictionary V D n (w.layer x) := by
  classical
  have hh : ∀ l, ∃ m : Option (Mode D), m.elim 0 (weight D n (w.layer x)) = w.slack D ok x l := by
    intro l
    obtain ⟨p, hp⟩ := w.attained D ok x l
    rw [hp, entry]
    split
    · exact ⟨some p, rfl⟩
    · exact ⟨none, rfl⟩
  choose f hf using hh
  exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, funext hf⟩

/-- Definition `states` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
def states (j : ℕ) : Finset (Values V) :=
  open Classical in
  (dictionary V D n j).filter
    (fun y => n ≤ j ∧ y = 0 ∨ ∃ x, w.layer x = j ∧ w.slack D ok x = y)

/-- Theorem `state_mem` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem state_mem (x : X) : w.slack D ok x ∈ w.states D ok (w.layer x) := by
  classical
  exact Finset.mem_filter.mpr ⟨w.slack_mem D ok x,.inr ⟨x, rfl, rfl⟩⟩

/-- Theorem `state_cases` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem state_cases {j : ℕ} {y : Values V} (hy : y ∈ w.states D ok j) :
    n ≤ j ∧ y = 0 ∨ ∃ x, w.layer x = j ∧ w.slack D ok x = y := by
  classical
  exact (Finset.mem_filter.mp hy).2

/-- Theorem `state_count` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem state_count (j : ℕ) : (w.states D ok j).card ≤ (2 * (D + 1) + 1) ^ V := by
  classical
  unfold states
  apply (Finset.card_filter_le ..).trans
  unfold dictionary
  apply Finset.card_image_le.trans
  simp [Mode]

/-- Theorem `state_nonempty` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem state_nonempty (hf : w.Full) (j : ℕ) : (w.states D ok j).Nonempty := by
  classical
  by_cases hh : j < n
  · obtain ⟨x, rfl⟩ := hf.1 j hh
    exact ⟨_, w.state_mem D ok x⟩
  · refine ⟨0, Finset.mem_filter.mpr ⟨?_,.inl ⟨by omega, rfl⟩⟩⟩
    exact Finset.mem_image.mpr ⟨fun _ => none, Finset.mem_univ _, rfl⟩

/-- Theorem `sequence` in the `PathSlack` stage of [OpenAI2026Hirsch]. -/
theorem sequence {L k : ℕ} {code : Bundles L V} (w : World X (L * (k + 2))) (hf : w.Full)
    (hi : ∀ s (i : Fin k) x, w.layer x = micro s i → code.Identifies s (w.slack D ok x)) :
    Nonempty (StateSequence code ((2 * (D + 1) + 1) ^ V) k (1 / 4)) := by
  refine ⟨⟨w.states D ok, w.state_count D ok, w.state_nonempty D ok hf, ?_, ?_, ?_⟩⟩
  · intro j y hy
    rcases w.state_cases D ok hy with ⟨_, rfl⟩ | ⟨x, _, rfl⟩
    · rfl
    · exact w.slack_nonneg D ok x
  · intro s i y hy
    rcases w.state_cases D ok hy with ⟨he, _⟩ | ⟨x, hx, rfl⟩
    · exact ((micro_bound s i).not_ge he).elim
    · exact hi _ _ _ hx
  · intro j hj u hu v hv
    obtain ⟨x, hx, rfl⟩ := (w.state_cases D ok hu).resolve_left (fun h => by omega)
    obtain ⟨y, hy, rfl⟩ := (w.state_cases D ok hv).resolve_left (fun h => by omega)
    obtain ⟨z, hz, h₁, h₂⟩ := hf.2 x y (by omega)
    have he : w.layer z = j + 1 := by rw [← w.west z hz, h₁, hx]
    exact ⟨_, he ▸ w.state_mem D ok z, fun l => by simpa [h₁, h₂] using w.slack_merge D ok hz l⟩

end Cslib.Polyhedra.Hirsch.Layer.World
