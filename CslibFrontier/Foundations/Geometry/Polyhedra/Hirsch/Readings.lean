/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Lattice

/-!
# Finite envelopes, implicit clocks, and slope elimination

Provides the finite-minimum/maximum envelope operations and the implicit fixed-point clock used to
track resource readings in the blocking construction of [OpenAI2026Hirsch]:

* `Cslib.Polyhedra.Hirsch.least`, `Cslib.Polyhedra.Hirsch.peak`: minimum and maximum of a finite
  nonempty real-valued family, with attainment, concavity, and continuity.
* `Cslib.Polyhedra.Hirsch.Readings.Upper`, `Cslib.Polyhedra.Hirsch.Readings.clock`: an upper
  envelope of affine lines with slopes in `(-1/4, 1/4)` and the unique fixed point
  `t = early(t) - late(t)` (`fixed_point`, `bounded`, `continuous_clock`).
* `Cslib.Polyhedra.Hirsch.Readings.weight`, `Cslib.Polyhedra.Hirsch.Readings.weights`,
  `Cslib.Polyhedra.Hirsch.Readings.eliminate`: positive weights eliminating the clock drift term
  `(s - u)` from linear combinations of early, late, and resource inequalities.

## Main definitions

* `Cslib.Polyhedra.Hirsch.least`, `Cslib.Polyhedra.Hirsch.peak`: finite min and max over `ℝ`.
* `Cslib.Polyhedra.Hirsch.Readings.Upper`, `Cslib.Polyhedra.Hirsch.Readings.Upper.line`,
  `Cslib.Polyhedra.Hirsch.Readings.Upper.bound`: affine upper-envelope families.
* `Cslib.Polyhedra.Hirsch.Readings.root`, `Cslib.Polyhedra.Hirsch.Readings.clock`,
  `Cslib.Polyhedra.Hirsch.Readings.weight`: pairwise intersection roots, minimax fixed-point clock,
  and slope-elimination weights.

## Main results

* `Cslib.Polyhedra.Hirsch.least_concave`, `Cslib.Polyhedra.Hirsch.continuous_least`,
  `Cslib.Polyhedra.Hirsch.continuous_peak`: midpoint concavity and continuity of finite envelopes.
* `Cslib.Polyhedra.Hirsch.Readings.fixed_point`, `Cslib.Polyhedra.Hirsch.Readings.bounded`,
  `Cslib.Polyhedra.Hirsch.Readings.continuous_clock`: uniqueness, range bound, and continuity of
  the implicit clock.
* `Cslib.Polyhedra.Hirsch.Readings.weights`, `Cslib.Polyhedra.Hirsch.Readings.eliminate`: weight
  bounds in `(0, 2)` and the exact linear elimination identity.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Readings` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal pairwise root inequalities (`le_root`, `root_le`) are `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Index : Type*} [Fintype Index] [Nonempty Index]

/-- Minimum value of a finite nonempty real-valued family. -/
def least (values : Index → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty values

/-- `least values` is at most every entry `values idx`. -/
theorem least_le (values : Index → ℝ) (idx : Index) : least values ≤ values idx :=
  Finset.inf'_le values (Finset.mem_univ idx)

/-- A lower bound on every entry bounds `least values` from below. -/
theorem le_least {values : Index → ℝ} {lower : ℝ} (hh : ∀ idx, lower ≤ values idx) :
    lower ≤ least values :=
  Finset.le_inf' _ _ (fun idx _ => hh idx)

/-- `least values` is attained at some index. -/
theorem least_attained (values : Index → ℝ) : ∃ idx, least values = values idx := by
  obtain ⟨idx, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty values
  exact ⟨idx, he⟩

/-- Pointwise `least` of finitely many continuous real functions is continuous. -/
theorem continuous_least {Space : Type*} [TopologicalSpace Space] {values : Index → Space → ℝ}
    (hc : ∀ idx, Continuous (values idx)) :
    Continuous (fun pt => least (fun idx => values idx pt)) :=
  Continuous.finset_inf'_apply _ (fun idx _ => hc idx)

/-- Midpoint concavity of `least`. -/
theorem least_concave {first mid last : Index → ℝ}
    (hh : ∀ idx, (first idx + last idx) / 2 ≤ mid idx) :
    (least first + least last) / 2 ≤ least mid := by
  apply le_least
  intro idx
  linarith [hh idx, least_le first idx, least_le last idx]

/-- Maximum value of a finite nonempty real-valued family. -/
def peak (values : Index → ℝ) : ℝ := -least (-values)

/-- Every entry `values idx` is at most `peak values`. -/
theorem le_peak (values : Index → ℝ) (idx : Index) : values idx ≤ peak values := by
  simpa [peak] using neg_le_neg (least_le (-values) idx)

/-- `peak values` is attained at some index. -/
theorem peak_attained (values : Index → ℝ) : ∃ idx, peak values = values idx := by
  obtain ⟨idx, hh⟩ := least_attained (-values)
  exact ⟨idx, by simp [peak, hh]⟩

/-- Pointwise `peak` of finitely many continuous real functions is continuous. -/
theorem continuous_peak {Space : Type*} [TopologicalSpace Space] {values : Index → Space → ℝ}
    (hc : ∀ idx, Continuous (values idx)) :
    Continuous (fun pt => peak (fun idx => values idx pt)) :=
  (continuous_least fun idx => (hc idx).neg).neg

namespace Readings

/-- A family of affine upper bounds `intercept i - slope i * t` with slopes `|slope i| < 1/4`. -/
structure Upper (Index : Type*) where
  /-- Time slope of each affine bound. -/
  slope : Index → ℝ
  /-- Value at `t = 0` of each affine bound. -/
  intercept : Index → ℝ
  /-- Every slope has magnitude strictly less than `1/4`. -/
  small : ∀ idx, |slope idx| < 1 / 4

/-- Value of the `idx`-th affine line of `upper` at `time`. -/
def Upper.line (upper : Upper Index) (time : ℝ) (idx : Index) : ℝ :=
  upper.intercept idx - upper.slope idx * time

/-- Lower envelope (pointwise minimum) of the affine bounds in `upper` at `time`. -/
def Upper.bound (upper : Upper Index) (time : ℝ) : ℝ := least (upper.line time)

variable {Left Right : Type*} [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right]
  (early : Upper Left) (late : Upper Right)

/-- Pairwise fixed point solving `t = early.line t left - late.line t right`. -/
def root (left : Left) (right : Right) : ℝ :=
  (early.intercept left - late.intercept right) / (1 + early.slope left - late.slope right)

/-- Implicit clock defined as the minimax `min_left max_right root early late left right`. -/
def clock : ℝ := least fun left => peak (root early late left)

omit [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right] in
/-- The denominator `1 + early.slope left - late.slope right` is strictly positive. -/
theorem denom_pos (left : Left) (right : Right) :
    0 < 1 + early.slope left - late.slope right := by
  linarith [(abs_lt.mp (early.small left)).1, (abs_lt.mp (late.small right)).2]

omit [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right] in
private theorem le_root (time : ℝ) (left : Left) (right : Right) :
    time ≤ root early late left right ↔ time ≤ early.line time left - late.line time right := by
  rw [root, le_div_iff₀ (denom_pos early late left right)]
  unfold Upper.line
  constructor <;> intro hh <;> linarith

omit [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right] in
private theorem root_le (time : ℝ) (left : Left) (right : Right) :
    root early late left right ≤ time ↔ early.line time left - late.line time right ≤ time := by
  rw [root, div_le_iff₀ (denom_pos early late left right)]
  unfold Upper.line
  constructor <;> intro hh <;> linarith

/-- Characterization of `time ≤ clock early late` via the envelope difference. -/
theorem le_clock (time : ℝ) :
    time ≤ clock early late ↔ time ≤ early.bound time - late.bound time := by
  unfold clock Upper.bound
  constructor
  · intro hh
    obtain ⟨left, hl⟩ := least_attained (early.line time)
    obtain ⟨right, hr⟩ := peak_attained (root early late left)
    have he := (le_root early late time left right).mp
      ((hh.trans (least_le _ left)).trans_eq hr)
    linarith [least_le (late.line time) right]
  · intro hh
    obtain ⟨right, hr⟩ := least_attained (late.line time)
    refine le_least fun left => le_trans ?_ (le_peak _ right)
    apply (le_root early late time left right).mpr
    linarith [least_le (early.line time) left]

/-- Characterization of `clock early late ≤ time` via the envelope difference. -/
theorem clock_le (time : ℝ) :
    clock early late ≤ time ↔ early.bound time - late.bound time ≤ time := by
  unfold clock Upper.bound
  constructor
  · intro hh
    obtain ⟨left, hl⟩ := least_attained (fun left => peak (root early late left))
    obtain ⟨right, hr⟩ := least_attained (late.line time)
    rw [hl] at hh
    have he := (root_le early late time left right).mp ((le_peak _ right).trans hh)
    linarith [least_le (early.line time) left]
  · intro hh
    obtain ⟨left, hl⟩ := least_attained (early.line time)
    obtain ⟨right, hr⟩ := peak_attained (root early late left)
    apply (least_le _ left).trans
    rw [hr]
    apply (root_le early late time left right).mpr
    linarith [least_le (late.line time) right]

/-- `clock early late` is the unique fixed point of `t ↦ early.bound t - late.bound t`. -/
theorem fixed_point (time : ℝ) :
    time = clock early late ↔ time = early.bound time - late.bound time := by
  simp only [le_antisymm_iff, le_clock, clock_le]

/-- If both envelopes map `[-cap, cap]` into `[0, cap]`, then `clock early late ∈ [-cap, cap]`. -/
theorem bounded {cap : ℝ} (hc : 0 ≤ cap)
    (he : ∀ time ∈ Icc (-cap) cap, early.bound time ∈ Icc 0 cap)
    (hl : ∀ time ∈ Icc (-cap) cap, late.bound time ∈ Icc 0 cap) :
    clock early late ∈ Icc (-cap) cap := by
  have hh : -cap ≤ cap := by linarith
  refine ⟨(le_clock ..).mpr ?_, (clock_le ..).mpr ?_⟩
  · linarith [(he _ ⟨le_rfl, hh⟩).1, (hl _ ⟨le_rfl, hh⟩).2]
  · linarith [(he _ ⟨hh, le_rfl⟩).2, (hl _ ⟨hh, le_rfl⟩).1]

/-- The implicit clock depends continuously on the slopes and intercepts of `early` and `late`. -/
theorem continuous_clock {Space : Type*} [TopologicalSpace Space]
    {early : Space → Upper Left} {late : Space → Upper Right}
    (he : ∀ idx, Continuous (fun pt => (early pt).intercept idx))
    (hl : ∀ idx, Continuous (fun pt => (late pt).intercept idx))
    (he' : ∀ idx, Continuous (fun pt => (early pt).slope idx))
    (hl' : ∀ idx, Continuous (fun pt => (late pt).slope idx)) :
    Continuous (fun pt => clock (early pt) (late pt)) := by
  apply continuous_least
  intro left
  apply continuous_peak
  intro right
  exact ((he left).sub (hl right)).div ((continuous_const.add (he' left)).sub (hl' right))
    (fun pt => (denom_pos _ _ _ _).ne')

/-- Positive weight eliminating the `(s - u)` drift term from a three-way combination of slopes
`early`, `late`, and `res`. -/
def weight (early late res : ℝ) : ℝ := (1 - res - 2 * late) / (1 + early - late)

/-- For slopes in `(-1/4, 1/4)`, `weight early late res` lies in `(0, 2)` and satisfies the exact
elimination equation. -/
theorem weights {early late res : ℝ} (he : |early| < 1 / 4) (hl : |late| < 1 / 4)
    (hr : |res| < 1 / 4) :
    0 < weight early late res ∧ weight early late res < 2 ∧
    weight early late res * (1 + early - late) = 1 - res - 2 * late := by
  rw [abs_lt] at he hl hr
  have hh : 0 < 1 + early - late := by linarith
  exact ⟨div_pos (by linarith) hh, (div_lt_iff₀ hh).mpr (by linarith), div_mul_cancel₀ _ hh.ne'⟩

/-- Exact linear identity eliminating `(s - u)` using `weight early late res`. -/
theorem eliminate {early late res : ℝ} (he : |early| < 1 / 4) (hl : |late| < 1 / 4)
    (hr : |res| < 1 / 4) (first last resource s u : ℝ) :
    let factor := weight early late res
    factor * first + (2 - factor) * last + resource =
      factor * (first - early * (s - u) - s) + (2 - factor) * (last - late * (s - u) - u) +
        (resource - res * (s - u) + s + u) := by
  dsimp only
  linear_combination (s - u) * (weights he hl hr).2.2

end Readings
end Cslib.Polyhedra.Hirsch
