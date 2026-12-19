/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Overlay
import CslibFrontier.Tactic.LinarithCast
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Nesting

/-!
# Hirsch construction: `Windows`

Formalizes the `Windows` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Kind`, `Kind.position`, `center`, `place`, `atPos`, `start`, `stop`, `work`,
  and 2 further definitions.

## Main results

* `Kind.bounds`, `separated`, `disjoint`, `increasing`, `axis_at`, `start_gt`, `stop_lt`, `bounds`,
  and 3 further theorems.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Windows` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

/-- Definition `Kind` in the `Windows` stage of [OpenAI2026Hirsch]. -/
abbrev Kind := Option Bool

/-- Definition `Kind.position` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def Kind.position : Kind → ℝ
  | some false => 2
  | some true => 6
  | none => 10

/-- Theorem `Kind.bounds` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem Kind.bounds (kind : Kind) : 2 ≤ kind.position ∧ kind.position ≤ 10 := by
  rcases kind with _ | (_ | _) <;> norm_num [position]

namespace Windows

variable {count : ℕ} (hc : 0 < count)

/-- Definition `center` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def center (kind : Kind) (idx : Fin count) := 16 * (idx.val : ℝ) + kind.position

/-- Theorem `separated` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem separated {kind other : Kind} {idx pos : Fin count} (hn : (kind, idx) ≠ (other, pos)) :
    4 ≤ |center kind idx - center other pos| := by
  unfold center
  obtain ⟨hl, hu⟩ := kind.bounds
  obtain ⟨hl', hu'⟩ := other.bounds
  rcases lt_trichotomy idx pos with hh | rfl | hh
  · rw [le_abs]
    right
    cast_linarith [Fin.lt_def.mp hh]
  · rcases kind with _ | (_ | _) <;> rcases other with _ | (_ | _) <;>
      simp_all [Kind.position] <;> norm_num
  · rw [le_abs]
    left
    cast_linarith [Fin.lt_def.mp hh]

/-- Definition `place` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def place (kind : Kind) : Placement (Fin count) where
  speed := 32 * count
  positive := by positivity
  center := center kind
  separated := fun hn => separated (fun he => hn (Prod.mk.inj he).2)

/-- Theorem `disjoint` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem disjoint {kind other : Kind} {idx pos : Fin count} {time : ℝ}
    (hf : time ∈ (place hc kind).influence idx) (hl : time ∈ (place hc other).influence pos) :
    (kind, idx) = (other, pos) := by
  by_contra hn
  have he := separated hn
  change |32 * (count : ℝ) * (time - 1 / 4) - center kind idx| < 1 at hf
  change |32 * (count : ℝ) * (time - 1 / 4) - center other pos| < 1 at hl
  rw [abs_lt] at hf hl
  rcases le_abs.mp he <;> linarith

/-- Definition `atPos` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def atPos (count : ℕ) (pos : ℝ) := 1 / 4 + pos / (32 * count)

include hc in
/-- Theorem `increasing` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem increasing : StrictMono (atPos count) := by
  intro first last hh
  unfold atPos
  gcongr

/-- Theorem `axis_at` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem axis_at (kind : Kind) (pos : ℝ) : (place hc kind).axis (atPos count pos) = pos := by
  unfold Placement.axis atPos place
  dsimp only
  field_simp
  ring

/-- Definition `start` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def start (idx : Fin count) := atPos count (16 * idx.val + 1)
/-- Definition `stop` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def stop (idx : Fin count) := atPos count (16 * idx.val + 13)

/-- Theorem `start_gt` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem start_gt (idx : Fin count) : 1 / 4 < start idx := by
  have hp := idx.isLt
  unfold start atPos
  have : 0 < count := by omega
  exact lt_add_of_pos_right _ (by positivity)

/-- Theorem `stop_lt` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem stop_lt (idx : Fin count) : stop idx < 3 / 4 := by
  have hp : (idx.val : ℝ) + 1 ≤ count := by exact_mod_cast idx.isLt
  have hh : 0 < (count : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) idx.val]
  unfold stop atPos
  have he : (16 * (idx.val : ℝ) + 13) / (32 * count) < 1 / 2 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- Definition `work` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def work : Episodes count where
  left := start
  right := stop
  positive idx := lt_trans (by norm_num) (start_gt idx)
  interior idx := lt_trans (stop_lt idx) (by norm_num)
  width idx := increasing hc (by linarith)
  ordered := by
    intro first last hh
    have he : (first.val : ℝ) + 1 ≤ last.val := by exact_mod_cast hh
    exact increasing hc (by linarith)

variable (kind : Kind) (idx : Fin count)

/-- Definition `left` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def left := atPos count (center kind idx - 1 / 4)
/-- Definition `right` in the `Windows` stage of [OpenAI2026Hirsch]. -/
def right := atPos count (center kind idx + 1 / 4)

include hc in
/-- Theorem `bounds` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem bounds : start idx ≤ left kind idx ∧ left kind idx < right kind idx ∧
    right kind idx ≤ stop idx := by
  obtain ⟨hl, hu⟩ := kind.bounds
  exact ⟨(increasing hc (by unfold center; linarith)).le, increasing hc (by linarith),
    (increasing hc (by unfold center; linarith)).le⟩

/-- Theorem `local_left` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem local_left : (place hc kind).localTime idx (left kind idx) = 0 := by
  rw [Placement.localTime, left, axis_at]
  change 2 * (center kind idx - 1 / 4 - center kind idx) + 1 / 2 = 0
  ring

/-- Theorem `local_right` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem local_right : (place hc kind).localTime idx (right kind idx) = 1 := by
  rw [Placement.localTime, right, axis_at]
  change 2 * (center kind idx + 1 / 4 - center kind idx) + 1 / 2 = 1
  ring

/-- Theorem `in_window` in the `Windows` stage of [OpenAI2026Hirsch]. -/
theorem in_window {time : ℝ} (ht : time ∈ Icc (left kind idx) (right kind idx)) :
    time ∈ (place hc kind).window idx := by
  have hm : Monotone (place hc kind).axis := by
    intro first last hh
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (place hc kind).positive.le
  have hl := hm ht.1
  have hr := hm ht.2
  rw [left, axis_at] at hl
  rw [right, axis_at] at hr
  change |(place hc kind).axis time - center kind idx| ≤ 1 / 4
  rw [abs_le]
  constructor <;> linarith

end Windows
end Cslib.Polyhedra.Hirsch
