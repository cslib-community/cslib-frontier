/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.RowFunction
import Mathlib.Tactic.Linarith

/-!
# Clamping the states of a compression does not change its outputs

After every group, the default and the entries of a state can be clamped to a range that covers a
level `L` and all later increments. The outputs of a row function that saturates in the entry and
in the second signal at `L` do not change. A machine can so work with entries whose integer part is
bounded by the slack of the group, and the accuracy of the unclamped compression transfers without
a new estimate.

Two values correspond if they are equal, or if both are at least the bound, or both at most its
negative. Corresponding rows have the same thresholds and defaults below `L`, and compression keeps
large entries.

## Main definitions

* `Cslib.RowCompression.clampedIterate`: the iteration with clamped states.

## Main results

* `Cslib.RowCompression.RowFunction.clamped_eq`: the outputs agree.

## References

* [OpenAI2026LogSpace], revision `7ef5c0cc`, Section 8.5, Lemma 8.6, pp. 50–51. The output
  equality uses an explicit bound on each common increment and a clamp radius covering their
  remaining sum. The two signals have separate saturation hypotheses.
-/

public section

namespace Cslib.RowCompression

open Finset
open scoped BigOperators

variable {ι : Type*}

/-- Cap the default at `R` and clamp the entries of a state to `[-R, R]`. -/
@[expose] noncomputable def clampState (R : ℝ) (a : State ι) : State ι where
  defaultValue := min R a.defaultValue
  row y ν := max (-R) (min R (a.row y ν))

/-- The iteration of the compression in which the state after group `j` is clamped to `R j`. -/
@[expose] noncomputable def clampedIterate (s : Finset ι) (n K : ℕ → ℕ) (ρ R : ℕ → ℝ)
    (Δ : ℕ → ι → Fin 2 → ℝ) (a : State ι) : ℕ → State ι
  | 0 => a
  | j + 1 => clampState (R j)
      (advance s (n j) (K j) (ρ j) (Δ j) (clampedIterate s n K ρ R Δ a j))

/-- Two values are equal or beyond the bound `B` on the same side. -/
private def Corr (B x x' : ℝ) : Prop := x = x' ∨ (B ≤ x ∧ B ≤ x') ∨ (x ≤ -B ∧ x' ≤ -B)

private theorem Corr.add {B t x x' δ : ℝ} (h : Corr (B + t) x x') (hδ : |δ| ≤ t) :
    Corr B (x + δ) (x' + δ) := by
  have := abs_le.1 hδ
  rcases h with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · exact .inr (.inr ⟨by linarith, by linarith⟩)

private theorem Corr.clamp {B R x x' : ℝ} (h : Corr B x x') (hB : 0 ≤ B) (hR : B ≤ R) :
    Corr B x (max (-R) (min R x')) := by
  rcases h with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases le_total R x with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      exact .inr (.inl ⟨by linarith, hR⟩)
    · rw [min_eq_right h]
      rcases le_total x (-R) with h' | h'
      · rw [max_eq_left h']
        exact .inr (.inr ⟨by linarith, by linarith⟩)
      · rw [max_eq_right h']
        exact .inl rfl
  · exact .inr (.inl ⟨h₁, le_max_of_le_right (le_min hR h₂)⟩)
  · exact .inr (.inr ⟨h₁, max_le (by linarith) ((min_le_right _ _).trans h₂)⟩)

private theorem Corr.mono {B B' x x' : ℝ} (h : Corr B x x') (hB : B' ≤ B) : Corr B' x x' := by
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl h
  · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · exact .inr (.inr ⟨by linarith, by linarith⟩)

private theorem Corr.lt_iff {L x x' a : ℝ} (h : Corr L x x') (ha : 0 ≤ a) (haL : a < L) :
    a < x ↔ a < x' := by
  rcases h with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rfl
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

private theorem Corr.lt_abs_iff {L x x' a : ℝ} (h : Corr L x x') (ha : 0 ≤ a) (haL : a < L) :
    a < |x| ↔ a < |x'| := by
  rcases h with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rfl
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- Order statistics agree below a level if the values do. -/
private theorem min_kthLargest_congr {s : Finset ι} {k : ℕ} (hk : 0 < k) {L : ℝ} {f f' : ι → ℝ}
    (h : ∀ y ∈ s, ∀ a, 0 ≤ a → a < L → (a < f y ↔ a < f' y)) :
    min L (kthLargest k s f) = min L (kthLargest k s f') := by
  refine eq_of_forall_lt_iff fun t => ?_
  simp only [lt_min_iff]
  refine and_congr_right fun htL => ?_
  rcases lt_or_ge t 0 with ht | ht
  · exact iff_of_true (ht.trans_le kthLargest_nonneg) (ht.trans_le kthLargest_nonneg)
  · rw [lt_kthLargest_iff hk ht, lt_kthLargest_iff hk ht, filter_congr fun y hy => h y hy t ht htL]

section Step

variable {s : Finset ι} {n K : ℕ} {ρ z L : ℝ} {w w' : ι → Fin 2 → ℝ}

private theorem min_max_congr {a x x' : ℝ} (h : min L x = min L x') :
    min L (max a x) = min L (max a x') := by
  rw [min_max_distrib_left, min_max_distrib_left, h]

private theorem min_threshold_congr (hn : 0 < n) (h : ∀ y ∈ s, ∀ ν, Corr L (w y ν) (w' y ν)) :
    min L (threshold s n ρ z w) = min L (threshold s n ρ z w') := by
  refine min_max_congr (min_max_congr (min_kthLargest_congr hn fun y hy a ha haL => ?_))
  simp only [entrySize, lt_max_iff]
  rw [(h y hy 0).lt_abs_iff ha haL, (h y hy 1).lt_abs_iff ha haL]

private theorem eq_of_min_eq {x x' : ℝ} (h : min L x = min L x') (hx : x < L) : x' = x := by
  rw [min_eq_right hx.le] at h
  rcases le_total L x' with h' | h'
  · rw [min_eq_left h'] at h
    linarith
  · rw [min_eq_right h'] at h
    exact h.symm

/-- One group of two corresponding rows: both defaults are at least `G`, or they agree and the rows
correspond. -/
private theorem step_corr (hn : 0 < n) (hK : 0 < K) {G B : ℝ} (hG : 0 < G) (hL : 3 * G ≤ L)
    (hB : L ≤ B) (h : ∀ y ∈ s, ∀ ν, Corr B (w y ν) (w' y ν)) :
    (G ≤ newDefault s n K ρ z w ∧ G ≤ newDefault s n K ρ z w') ∨
      (newDefault s n K ρ z w = newDefault s n K ρ z w' ∧ newDefault s n K ρ z w < G ∧
        ∀ y ∈ s, ∀ ν, Corr B (update s n K ρ z w y ν) (update s n K ρ z w' y ν)) := by
  have hu := min_threshold_congr (ρ := ρ) (z := z) hn fun y hy ν => (h y hy ν).mono hB
  by_cases hGu : G ≤ threshold s n ρ z w
  · have : G ≤ min L (threshold s n ρ z w') := hu ▸ le_min (by linarith) hGu
    exact .inl ⟨hGu.trans threshold_le_newDefault,
      (this.trans (min_le_right _ _)).trans threshold_le_newDefault⟩
  push Not at hGu
  have heq : threshold s n ρ z w' = threshold s n ρ z w := eq_of_min_eq hu (by linarith)
  have hq : min L (max z (kthLargest K s fun y => w y 0)) =
      min L (max z (kthLargest K s fun y => w' y 0)) :=
    min_max_congr (min_kthLargest_congr hK fun y hy a ha haL =>
      ((h y hy 0).mono hB).lt_iff ha haL)
  have hb : newDefault s n K ρ z w = newDefault s n K ρ z w' := by
    have h3 : 3 * threshold s n ρ z w ≤ L := by linarith
    have hcap (x : ℝ) : min x (3 * threshold s n ρ z w) =
        min (min L x) (3 * threshold s n ρ z w) := by
      rw [min_comm L x, min_assoc, min_eq_right h3]
    rw [newDefault, newDefault, heq, hcap, hq, ← hcap]
  by_cases hGb : G ≤ newDefault s n K ρ z w
  · exact .inl ⟨hGb, hb ▸ hGb⟩
  push Not at hGb
  refine .inr ⟨hb, hGb, fun y hy ν => ?_⟩
  by_cases hy' : w y = w' y
  · left
    rw [update, update, heq, ← hb, hy']
  · have hsize : B ≤ entrySize (w y) ∧ B ≤ entrySize (w' y) := by
      obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hy'
      have hB₀ : 0 ≤ B := by linarith
      have h₁ := abs_apply_le_entrySize (w y) μ
      have h₂ := abs_apply_le_entrySize (w' y) μ
      rcases h y hy μ with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact absurd h hμ
      · exact ⟨h.trans ((le_abs_self _).trans h₁), h'.trans ((le_abs_self _).trans h₂)⟩
      · exact ⟨(by linarith [neg_le_abs (w y μ)]), (by linarith [neg_le_abs (w' y μ)])⟩
    rw [update_eq_self_of_three_mul_le (by linarith [hsize.1]),
      update_eq_self_of_three_mul_le (by rw [heq]; linarith [hsize.2])]
    exact h y hy ν

end Step

variable {s : Finset ι} {n K : ℕ → ℕ} {ρ R δ : ℕ → ℝ} {Δ : ℕ → ι → Fin 2 → ℝ} {a : State ι}
  {m : ℕ} {G L : ℝ}

/-- The two iterations: both defaults are at least `G`, or they agree and the rows correspond beyond
`L` and the increments still to come. -/
private theorem iterate_corr (hn : ∀ j < m, 0 < n j) (hK : ∀ j < m, 0 < K j) (hG : 0 < G)
    (hL : 3 * G ≤ L) (hδ : ∀ j < m, ∀ y ∈ s, ∀ ν, |Δ j y ν| ≤ δ j)
    (hR : ∀ j < m, L + ∑ i ∈ Ico (j + 1) m, δ i ≤ R j) (hδ0 : ∀ j < m, 0 ≤ δ j) :
    ∀ j ≤ m, (G ≤ (iterate s n K ρ Δ a j).defaultValue ∧
        G ≤ (clampedIterate s n K ρ R Δ a j).defaultValue) ∨
      ((iterate s n K ρ Δ a j).defaultValue = (clampedIterate s n K ρ R Δ a j).defaultValue ∧
        ∀ y ∈ s, ∀ ν, Corr (L + ∑ i ∈ Ico j m, δ i) ((iterate s n K ρ Δ a j).row y ν)
          ((clampedIterate s n K ρ R Δ a j).row y ν)) := by
  intro j
  induction j with
  | zero => exact fun _ => .inr ⟨rfl, fun _ _ _ => .inl rfl⟩
  | succ j ih =>
    intro hj
    have htail : 0 ≤ ∑ i ∈ Ico (j + 1) m, δ i :=
      sum_nonneg fun i hi => hδ0 i (mem_Ico.1 hi).2
    have hRj := hR j hj
    rw [iterate_succ, clampedIterate]
    rcases ih (by omega) with ⟨h₁, h₂⟩ | ⟨hz, hrow⟩
    · exact .inl ⟨h₁.trans le_newDefault,
        le_min (by linarith) (h₂.trans le_newDefault)⟩
    · have hsplit : ∑ i ∈ Ico j m, δ i = δ j + ∑ i ∈ Ico (j + 1) m, δ i :=
        sum_eq_sum_Ico_succ_bot hj δ
      have hstep := step_corr (ρ := ρ j) (z := (iterate s n K ρ Δ a j).defaultValue)
        (w := (iterate s n K ρ Δ a j).row + Δ j)
        (w' := (clampedIterate s n K ρ R Δ a j).row + Δ j) (hn j hj) (hK j hj) hG hL
        (B := L + ∑ i ∈ Ico (j + 1) m, δ i) (by linarith) fun y hy ν =>
          Corr.add (t := δ j) ((hrow y hy ν).mono (by linarith)) (hδ j hj y hy ν)
      dsimp only [advance, clampState]
      rw [← hz]
      rcases hstep with ⟨h₁, h₂⟩ | ⟨hb, hlt, hup⟩
      · exact .inl ⟨h₁, le_min (by linarith) h₂⟩
      · refine .inr ⟨?_, fun y hy ν => (hup y hy ν).clamp (by linarith) hRj⟩
        rw [← hb, min_eq_right (by linarith)]

/-- **Clamping does not change the outputs.** Let a row function saturate in the second signal from
`L` on and up to `-L`, and let `R j` be at least `L` plus the increments after group `j`. Then the
iterations with and without clamped states have the same outputs. -/
theorem RowFunction.clamped_eq {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip : ℝ}
    (h : RowFunction H e g η₀ T R₀ Lip) (hTL : T ≤ L)
    (hsat : ∀ x v v' q, (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L) → H x v q = H x v' q)
    (hn : ∀ j < m, 0 < n j) (hK : ∀ j < m, 0 < K j) (hδ0 : ∀ j < m, 0 ≤ δ j)
    (hδ : ∀ j < m, ∀ y ∈ s, ∀ ν, |Δ j y ν| ≤ δ j)
    (hR : ∀ j < m, L + ∑ i ∈ Ico (j + 1) m, δ i ≤ R j) {k : ℕ} (hk : 0 < k) {y : ι} (hy : y ∈ s) :
    let b := iterate s n K ρ Δ a m
    let c := clampedIterate s n K ρ R Δ a m
    H (c.row y 0) (c.row y 1) (firstRank s k c.defaultValue c.row) =
      H (b.row y 0) (b.row y 1) (firstRank s k b.defaultValue b.row) := by
  have hg : 0 < g := h.flat_pos.trans h.flat_lt
  have he : 0 < e := by linarith [h.margin]
  have hgL : 3 * g ≤ L := h.margin.le.trans (h.entry_le.trans hTL)
  intro b c
  rcases iterate_corr (ρ := ρ) (a := a) hn hK hg hgL hδ hR hδ0 m le_rfl with
    ⟨h₁, h₂⟩ | ⟨hz, hrow⟩
  · rw [h.gate_zero (show g ≤ firstRank s k c.defaultValue c.row from h₂.trans (le_max_left _ _)),
      h.gate_zero (show g ≤ firstRank s k b.defaultValue b.row from h₁.trans (le_max_left _ _))]
  · rw [Ico_self, sum_empty, add_zero] at hrow
    have hrank : min L (firstRank s k b.defaultValue b.row) =
        min L (firstRank s k c.defaultValue c.row) := by
      unfold firstRank
      rw [show c.defaultValue = b.defaultValue from hz.symm]
      exact min_max_congr (min_kthLargest_congr hk fun y hy a ha haL =>
        (hrow y hy 0).lt_iff ha haL)
    by_cases hr : firstRank s k b.defaultValue b.row < g
    · rw [eq_of_min_eq hrank (by linarith)]
      have h0 : H (c.row y 0) (c.row y 1) (firstRank s k b.defaultValue b.row) =
          H (b.row y 0) (c.row y 1) (firstRank s k b.defaultValue b.row) := by
        rcases hrow y hy 0 with h' | ⟨h', h''⟩ | ⟨h', h''⟩
        · rw [← h']
        · exact h.saturates (hTL.trans h'') (hTL.trans h')
        · rw [h.entry_zero (by linarith), h.entry_zero (by linarith)]
      rw [h0]
      rcases hrow y hy 1 with h' | h'
      · rw [← h']
      · exact (hsat _ _ _ _ h').symm
    · push Not at hr
      have hc : g ≤ firstRank s k c.defaultValue c.row :=
        (hrank ▸ le_min (by linarith) hr : g ≤ min L _).trans (min_le_right _ _)
      rw [h.gate_zero hc, h.gate_zero hr]

end Cslib.RowCompression
