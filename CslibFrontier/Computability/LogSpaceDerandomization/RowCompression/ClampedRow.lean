/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Clamp
import Mathlib.Tactic.Linarith

/-!
# Clamped rows with increments on a mask

If all increments vanish outside a mask, then the clamped iteration has the outputs of the iteration
at all positions, also outside the mask.

## Main results

* `Cslib.RowCompression.RowFunction.clamped_eq_all`: the outputs agree everywhere.
* `Cslib.RowCompression.abs_clampedIterate_le`: the range of the clamped states.
-/

public section

namespace Cslib.RowCompression

open Finset

variable {ι : Type*} {s : Finset ι} {n K : ℕ → ℕ} {ρ R δ : ℕ → ℝ} {Δ : ℕ → ι → Fin 2 → ℝ}

/-- A clamp preserves default entries when the default and range are nonnegative. -/
theorem clampState_row_eq_default {a : State ι} {r : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a.defaultValue) {y : ι} (hrow : a.row y = defaultEntry a.defaultValue) :
    (clampState r a).row y = defaultEntry (clampState r a).defaultValue := by
  funext ν
  simp only [clampState, hrow]
  fin_cases ν
  · simp only [defaultEntry]
    exact max_eq_right ((neg_nonpos.mpr hr).trans (le_min hr ha))
  · simp [defaultEntry, hr]

/-- A nonnegative initial default stays nonnegative under nonnegative clamp radii. -/
theorem clampedIterate_default_nonneg {a : State ι} (ha : 0 ≤ a.defaultValue)
    {j : ℕ} (hR : ∀ i < j, 0 ≤ R i) : 0 ≤ (clampedIterate s n K ρ R Δ a j).defaultValue := by
  cases j with
  | zero => exact ha
  | succ j => exact le_min (hR j j.lt_succ_self) newDefault_nonneg

private theorem advance_eq_default {s : Finset ι} {n K : ℕ} {ρ : ℝ} {a : State ι}
    {Δ : ι → Fin 2 → ℝ} {y : ι} (hz : 0 ≤ a.defaultValue)
    (hrow : a.row y = defaultEntry a.defaultValue) (hΔ : Δ y = 0) :
    (advance s n K ρ Δ a).row y = defaultEntry (advance s n K ρ Δ a).defaultValue := by
  refine update_eq_default_of_size_le ?_
  rw [Pi.add_apply, hrow, hΔ, add_zero, entrySize_defaultEntry hz]
  exact le_trans le_threshold (le_mul_of_one_le_left threshold_nonneg (by norm_num))

/-- A row that starts at zero and receives no increments stays at its current default. -/
theorem iterate_off {y : ι} {j : ℕ} (hΔ : ∀ i < j, Δ i y = 0) :
    (iterate s n K ρ Δ ⟨0, 0⟩ j).row y =
      defaultEntry (iterate s n K ρ Δ ⟨0, 0⟩ j).defaultValue := by
  induction j with
  | zero =>
    funext ν
    simp [iterate, defaultEntry]
  | succ j ih =>
    exact advance_eq_default (iterate_defaultValue_nonneg le_rfl j)
      (ih fun i hi => hΔ i (hi.trans j.lt_succ_self)) (hΔ j j.lt_succ_self)

private theorem clampedIterate_off {j : ℕ} (hR : ∀ i < j, 0 ≤ R i) {y : ι}
    (hΔ : ∀ i < j, Δ i y = 0) :
    (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).row y =
      defaultEntry (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).defaultValue := by
  induction j with
  | zero => simpa only [clampedIterate, iterate_zero] using
      iterate_off (s := s) (n := n) (K := K) (ρ := ρ) hΔ
  | succ j ih =>
    have hprevious i (hi : i < j) : 0 ≤ R i := hR i (hi.trans j.lt_succ_self)
    exact clampState_row_eq_default (hR j j.lt_succ_self) newDefault_nonneg
      (advance_eq_default (clampedIterate_default_nonneg le_rfl hprevious)
        (ih hprevious fun i hi => hΔ i (hi.trans j.lt_succ_self)) (hΔ j j.lt_succ_self))

/-- Where the row is the default, a row function vanishes. -/
theorem RowFunction.default_eq_zero {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip : ℝ}
    (h : RowFunction H e g η₀ T R₀ Lip) {z v q : ℝ} (hq : z ≤ q) : H z v q = 0 := by
  have hg : 0 < g := h.flat_pos.trans h.flat_lt
  rcases lt_or_ge q g with hqg | hqg
  · exact h.entry_zero (by linarith [h.margin])
  · exact h.gate_zero hqg

/-- **Clamping does not change the outputs**, at any position: see
`Cslib.RowCompression.RowFunction.clamped_eq`. -/
theorem RowFunction.clamped_eq_all {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip L : ℝ} {m : ℕ}
    (h : RowFunction H e g η₀ T R₀ Lip) (hTL : T ≤ L)
    (hsat : ∀ x v v' q, (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L) → H x v q = H x v' q)
    (hn : ∀ j < m, 0 < n j) (hK : ∀ j < m, 0 < K j) (hδ0 : ∀ j < m, 0 ≤ δ j)
    (hδ : ∀ j < m, ∀ y ∈ s, ∀ ν, |Δ j y ν| ≤ δ j)
    (hR : ∀ j < m, L + ∑ i ∈ Ico (j + 1) m, δ i ≤ R j)
    (hΔ : ∀ j < m, ∀ y ∉ s, Δ j y = 0) {k : ℕ} (hk : 0 < k) (y : ι) :
    let b := iterate s n K ρ Δ ⟨0, 0⟩ m
    let c := clampedIterate s n K ρ R Δ ⟨0, 0⟩ m
    H (c.row y 0) (c.row y 1) (firstRank s k c.defaultValue c.row) =
      H (b.row y 0) (b.row y 1) (firstRank s k b.defaultValue b.row) := by
  intro b c
  by_cases hy : y ∈ s
  · exact h.clamped_eq hTL hsat hn hK hδ0 hδ hR hk hy
  · have hL : 0 ≤ L := by linarith [h.flat_pos, h.flat_lt, h.margin, h.entry_le]
    have hR0 j (hj : j < m) : 0 ≤ R j :=
      (add_nonneg hL (sum_nonneg fun i hi => hδ0 i (mem_Ico.mp hi).2)).trans (hR j hj)
    have hb : b.row y = defaultEntry b.defaultValue := iterate_off (fun j hj => hΔ j hj y hy)
    have hc : c.row y = defaultEntry c.defaultValue :=
      clampedIterate_off hR0 (fun j hj => hΔ j hj y hy)
    rw [hb, hc]
    simp only [defaultEntry, ↓reduceIte]
    rw [h.default_eq_zero default_le_firstRank, h.default_eq_zero default_le_firstRank]

/-- The entries of a clamped state are in its range. -/
theorem abs_clampedIterate_le (a : State ι) (j : ℕ) (hR : 0 ≤ R j) (y : ι) (ν : Fin 2) :
    |(clampedIterate s n K ρ R Δ a (j + 1)).row y ν| ≤ R j :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The default is bounded above by the most recent clamp radius. -/
theorem clampedIterate_default_le (a : State ι) (j : ℕ) :
    (clampedIterate s n K ρ R Δ a (j + 1)).defaultValue ≤ R j := min_le_left _ _

end Cslib.RowCompression
