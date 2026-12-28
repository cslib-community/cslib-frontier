/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.Uniform.Preference
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A marker rule for list update with uniform swap cost, with ratio `2 + 2 cos (2π/7)`

Every item has a marker in the list, which is where the front of the list was at its last request.
At a request to `z` the rule either leaves `z` in its place or moves `z` to its marker, and then
puts the marker of `z` at the front. It counts the items `y` in front of `z` in three groups: `N`,
those whose marker is behind the marker of `z`, and `A` and `B`, those that stand behind the marker
of `z` with their own marker in front of it, and that are preferred over `z` (`A`) or tied with `z`
(`B`). The item moves if `u * N ≥ (2 + p) * A + B`, where `u = 2 cos (2π/7)` and `p = 1 / u`.

The ratio `2 + u < 3.24698` holds for every number of items and every request sequence, with no
additive constant from a common start. The previous best ratio for this model was
`(23 + √17) / 8 = 3.3904...` [BasiakEtAl2025].

## Proof outline

A potential that is a sum over pairs, with five states of a pair, bounds the cost of each of the
two actions (`stay_le`, `move_le`). The two resulting bounds are multiples of
`u * N - (2 + p) * A - B` with opposite signs exactly because `u ^ 3 + u ^ 2 - 2 * u - 1 = 0`, so
the rule always has an action within the bound (`step_le`). `costFrom_add_le` adds up the steps.

## Main definitions

* `Uniform.marker`: the rule as an `Online.DetStrategy`.

## Main results

* `marker_cost_add_le`: the bound against every offline schedule, from any two initial lists.
* `marker_cost_le`: ratio `2 + 2 cos (2π/7)` from a common initial list, no additive constant.
* `two_add_two_cos_lt`: the ratio is below `3.24698`.

## References

* [M. Basiak et al., *A 3.3904-Competitive Online Algorithm for List Update with Uniform
  Costs*][BasiakEtAl2025]
-/

@[expose] public section

namespace Cslib.DataStructure.ListUpdate.Uniform

open Finset Cslib.DataStructure.Online

variable {α : Type}

/-- State of the marker rule: integer keys of the items and of their markers, where a smaller key
is further in front, and the preferences. -/
structure Data (α : Type) where
  /-- Key of an item. -/
  it : α → ℤ
  /-- Key of the marker of an item. -/
  mr : α → ℤ
  /-- Preference between two items. -/
  pf : α → α → ℤ

/-- Potential of a pair with `x` in front of `y`, from the keys of the two items and the two
markers and the preference; 0 if `x` is behind `y`. -/
noncomputable def pot (u p : ℝ) (ix mx iy my a : ℤ) : ℝ :=
  if ix < iy then (if ix < my then 0 else if a = 0 ∧ mx < my then 2 + u + p else 1 + u) else 0

/-- What is known about a pair in the list of the rule: the markers are in front of their items,
and a pair with `x` in front is in one of five states. -/
def PairOK (ix mx iy my a : ℤ) : Prop :=
  ix ≠ iy ∧ mx ≠ my ∧ mx ≠ iy ∧ my ≠ ix ∧ mx < ix ∧ my < iy ∧
  (ix < iy → (ix < my → a = 1) ∧ (mx < my → 0 ≤ a) ∧ (my < mx → a ≤ 0)) ∧
  (iy < ix → (iy < mx → a = -1) ∧ (my < mx → a ≤ 0) ∧ (mx < my → 0 ≤ a))

theorem PairOK.symm {ix mx iy my a : ℤ} (h : PairOK ix mx iy my a) : PairOK iy my ix mx (-a) := by
  unfold PairOK at *; omega

/-- Request to `z` with new item key `iz'` (the old one or that of the marker) and new marker key
`L` in front of everything. -/
theorem PairOK.next {iz mz iy my a L iz' : ℤ} (h : PairOK iz mz iy my a) (hl : -1 ≤ a) (hu : a ≤ 1)
    (_h1 : L < iz) (_h2 : L < mz) (h3 : L < iy) (h4 : L < my) (hz : iz' = iz ∨ iz' = mz) :
    PairOK iz' L iy my (min 1 (a + 1)) := by
  unfold PairOK at *; rcases hz with rfl | rfl <;> omega

/-- Pair cost plus change of the potential minus `R` times the growth of the pair optimum. -/
noncomputable def pairVal (u p : ℝ) (iz mz iy my a L iz' : ℤ) : ℝ :=
  (if iy < iz then 1 else 0)
  + ((if iz < iy ∧ iy < iz' then 1 else 0) + (if iy < iz ∧ iz' < iy then 1 else 0))
  + (pot u p iz' L iy my (min 1 (a + 1)) - pot u p iz mz iy my a)
  + (pot u p iy my iz' L (-(min 1 (a + 1))) - pot u p iy my iz mz (-a))
  - (2 + u) * (if -a = 1 then 1 else 0)

/-- `y` is in front of the requested item `z`, and its marker behind the marker of `z`. -/
def isN (iz mz iy my : ℤ) : Prop := iy < iz ∧ mz < my
/-- `y` in front of `z`, its marker in front of the marker of `z`, and `y` preferred. -/
def isA (iz mz iy my a : ℤ) : Prop := iy < iz ∧ my < mz ∧ mz < iy ∧ -a = 1
/-- As `isA`, with a tie between `y` and `z`. -/
def isB (iz mz iy my a : ℤ) : Prop := iy < iz ∧ my < mz ∧ mz < iy ∧ -a = 0

instance (iz mz iy my : ℤ) : Decidable (isN iz mz iy my) := by unfold isN; infer_instance
instance (iz mz iy my a : ℤ) : Decidable (isA iz mz iy my a) := by unfold isA; infer_instance
instance (iz mz iy my a : ℤ) : Decidable (isB iz mz iy my a) := by unfold isB; infer_instance

theorem stay_le {u p : ℝ} (hp0 : 0 < p) (hu1 : 1 < u) (hp1 : p < 1)
    {iz mz iy my a L : ℤ} (h : PairOK iz mz iy my a) (hl : -1 ≤ a) (hu : a ≤ 1)
    (_h1 : L < iz) (_h2 : L < mz) (h3 : L < iy) (h4 : L < my) :
    pairVal u p iz mz iy my a L iz ≤ (if isN iz mz iy my then 1 else 0)
      - (1 + u) * (if isA iz mz iy my a then 1 else 0)
      - p * (if isB iz mz iy my a then 1 else 0) := by
  have hc : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  unfold PairOK at h
  unfold pairVal pot isN isA isB
  by_cases c1 : iy < iz <;> by_cases c2 : mz < my <;> by_cases c3 : iz < my <;>
    by_cases c4 : iy < mz <;> rcases hc with rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | (have d1 : (iz < iy) = ¬ (iy < iz) := by apply propext; omega
       have d2 : (my < mz) = ¬ (mz < my) := by apply propext; omega
       have d3 : (mz < iy) = ¬ (iy < mz) := by apply propext; omega
       have d5 : ¬ iy < L := by omega
       have d6 : ¬ my < L := by omega
       first
       | (simp [d1, d2, d3, d5, d6, c1, c2, c3, c4, h4]; done)
       | (simp [d1, d2, d3, d5, d6, c1, c2, c3, c4, h4]; linarith))

theorem move_le {u p : ℝ} (hp0 : 0 < p) (hu1 : 1 < u) (hp1 : p < 1)
    {iz mz iy my a L : ℤ} (h : PairOK iz mz iy my a) (hl : -1 ≤ a) (hu : a ≤ 1)
    (_h1 : L < iz) (_h2 : L < mz) (h3 : L < iy) (h4 : L < my) :
    pairVal u p iz mz iy my a L mz ≤ (1 - u) * (if isN iz mz iy my then 1 else 0)
      + (1 + p - u) * (if isA iz mz iy my a then 1 else 0)
      + (1 - p) * (if isB iz mz iy my a then 1 else 0) := by
  have hc : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  unfold PairOK at h
  unfold pairVal pot isN isA isB
  by_cases c1 : iy < iz <;> by_cases c2 : mz < my <;> by_cases c3 : iz < my <;>
    by_cases c4 : iy < mz <;> rcases hc with rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | (have d1 : (iz < iy) = ¬ (iy < iz) := by apply propext; omega
       have d2 : (my < mz) = ¬ (mz < my) := by apply propext; omega
       have d3 : (mz < iy) = ¬ (iy < mz) := by apply propext; omega
       have d5 : ¬ iy < L := by omega
       have d6 : ¬ my < L := by omega
       first
       | (simp [d1, d2, d3, d5, d6, c1, c2, c3, c4, h4]; done)
       | (simp [d1, d2, d3, d5, d6, c1, c2, c3, c4, h4]; linarith))

/-! ### The rule -/

/-- The invariant of the rule. -/
structure Good (d : Data α) : Prop where
  /-- The preferences are well formed. -/
  pf : PfGood d.pf
  /-- Every pair is in one of the possible states. -/
  ok : ∀ x y, x ≠ y → PairOK (d.it x) (d.mr x) (d.it y) (d.mr y) (d.pf x y)
  /-- Every marker is in front of its item. -/
  mlt : ∀ x, d.mr x < d.it x

theorem Good.inj {d : Data α} (h : Good d) : Function.Injective d.it := by
  intro x y hxy
  by_contra hne
  exact (h.ok x y hne).1 hxy

/-- A key in front of all items and markers. -/
def front [Fintype α] (d : Data α) : ℤ := -(1 + ∑ y, (|d.it y| + |d.mr y|))

theorem front_lt [Fintype α] (d : Data α) (x : α) : front d < d.it x ∧ front d < d.mr x := by
  have h : |d.it x| + |d.mr x| ≤ ∑ y, (|d.it y| + |d.mr y|) :=
    Finset.single_le_sum (f := fun y => |d.it y| + |d.mr y|) (fun y _ => by positivity) (mem_univ x)
  have h1 := neg_abs_le (d.it x)
  have h2 := neg_abs_le (d.mr x)
  have h3 := abs_nonneg (d.it x)
  have h4 := abs_nonneg (d.mr x)
  unfold front
  constructor <;> linarith

/-- One request to `z`: with `mv` the item goes to the place of its marker, otherwise it stays;
then its marker goes to the front. -/
def step [Fintype α] [DecidableEq α] (d : Data α) (z : α) (mv : Prop) [Decidable mv] : Data α where
  it := Function.update d.it z (if mv then d.mr z else d.it z)
  mr := Function.update d.mr z (front d)
  pf := pfNext d.pf z

theorem Good.step [Fintype α] [DecidableEq α] {d : Data α}
    (h : Good d) (z : α) (mv : Prop) [Decidable mv] :
    Good (step d z mv) := by
  have hz : (if mv then d.mr z else d.it z) = d.it z ∨
      (if mv then d.mr z else d.it z) = d.mr z := by
    split_ifs <;> simp
  have key : ∀ y, y ≠ z → PairOK (if mv then d.mr z else d.it z) (front d) (d.it y) (d.mr y)
      (min 1 (d.pf z y + 1)) := by
    intro y hy
    have h1 := h.pf.anti z y
    have h2 := h.pf.ub y z
    exact (h.ok z y hy.symm).next (by omega) (h.pf.ub z y) (front_lt d z).1 (front_lt d z).2
      (front_lt d y).1 (front_lt d y).2 hz
  refine ⟨h.pf.next z, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = z
    · subst hx
      have hy : y ≠ x := fun e => hxy e.symm
      simpa [Uniform.step, pfNext, hy] using key y hy
    · by_cases hy : y = z
      · subst hy
        have := (key x hx).symm
        have e : -(min 1 (d.pf y x + 1)) = max (-1) (d.pf x y - 1) := by
          have := h.pf.anti y x; omega
        rw [e] at this
        simpa [Uniform.step, pfNext, hx] using this
      · simpa [Uniform.step, pfNext, hx, hy] using h.ok x y hxy
  · intro x
    by_cases hx : x = z
    · subst hx
      have h1 := front_lt d x
      simp only [Uniform.step, Function.update_self]
      split_ifs <;> omega
    · simpa [Uniform.step, hx] using h.mlt x

/-- The potential. -/
noncomputable def Phi [Fintype α] (u p : ℝ) (d : Data α) : ℝ :=
  ∑ x, ∑ y, pot u p (d.it x) (d.mr x) (d.it y) (d.mr y) (d.pf x y)

theorem Phi_nonneg [Fintype α] {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (d : Data α) :
    0 ≤ Phi u p d := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  unfold pot
  split_ifs <;> linarith

/-- Cost of a step plus change of the potential, as a sum over the other items. -/
theorem step_eq [Fintype α] [DecidableEq α] (u p : ℝ) {d : Data α} (h : Good d)
    (z : α) (mv : Prop) [Decidable mv] :
    (((byKey d.it).idxOf z : ℕ) : ℝ) + inversions (byKey d.it) (byKey (step d z mv).it)
      + (Phi u p (step d z mv) - Phi u p d) - (2 + u) * inc d.pf z
    = ∑ y, if y = z then 0 else pairVal u p (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
        (front d) (if mv then d.mr z else d.it z) := by
  have hzz : d.pf z z = 0 := by have := h.pf.anti z z; omega
  have h1 := sum_cross (fun x y => if d.it x < d.it y ∧ (step d z mv).it y < (step d z mv).it x
      then (1 : ℝ) else 0) z
    (by
      intro x y hx hy
      have : ¬ (d.it x < d.it y ∧ d.it y < d.it x) := by omega
      simp only [step, Function.update_of_ne hx, Function.update_of_ne hy, this, ↓reduceIte])
    (by simp)
  have h2 := sum_cross (fun x y =>
      pot u p ((step d z mv).it x) ((step d z mv).mr x) ((step d z mv).it y) ((step d z mv).mr y)
        ((step d z mv).pf x y) - pot u p (d.it x) (d.mr x) (d.it y) (d.mr y) (d.pf x y)) z
    (by intro x y hx hy; simp [step, pfNext, hx, hy]) (by simp [pot])
  simp only [Finset.sum_sub_distrib] at h2
  rw [idxOf_eq_sum (isArrangement_byKey _), inversions_eq_sum]
  simp only [idxOf_byKey_lt h.inj, idxOf_byKey_lt (h.step z mv).inj]
  unfold Phi inc
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = z
  · subst hy; simp [hzz, pot]
  · have e : d.pf y z = -d.pf z y := h.pf.anti z y
    have e' : max (-1) (-d.pf z y - 1) = -(min 1 (d.pf z y + 1)) := by omega
    simp only [hy, ite_false, step, pfNext, Function.update_self, Function.update_of_ne hy,
      ite_true,       pairVal, e, e']
    ring

/-- `N`: items in front of `z` whose marker is behind that of `z`. -/
def cN [Fintype α] (d : Data α) (z : α) : ℕ :=
  (univ.filter fun y => isN (d.it z) (d.mr z) (d.it y) (d.mr y)).card
/-- `A`: items `y` with the order `m(y), m(z), y, z` that were preferred over `z`. -/
def cA [Fintype α] (d : Data α) (z : α) : ℕ :=
  (univ.filter fun y => isA (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)).card
/-- `B`: items `y` with the order `m(y), m(z), y, z` that were tied with `z`. -/
def cB [Fintype α] (d : Data α) (z : α) : ℕ :=
  (univ.filter fun y => isB (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)).card

/-- The rule: move `z` to its marker if `u N ≥ (2 + p) A + B`. -/
def Moves [Fintype α] (u p : ℝ) (d : Data α) (z : α) : Prop :=
  (2 + p) * (cA d z : ℝ) + cB d z ≤ u * cN d z

/-- The step inequality for the rule. -/
theorem step_le [Fintype α] [DecidableEq α] {u p : ℝ} (hp0 : 0 < p) (hu1 : 1 < u) (hpu : p * u = 1)
    (hu3 : u ^ 3 + u ^ 2 - 2 * u - 1 = 0) {d : Data α} (h : Good d) (z : α)
    [Decidable (Moves u p d z)] :
    (((byKey d.it).idxOf z : ℕ) : ℝ)
      + inversions (byKey d.it) (byKey (step d z (Moves u p d z)).it)
      + Phi u p (step d z (Moves u p d z)) ≤ Phi u p d + (2 + u) * inc d.pf z := by
  have hp1 : p < 1 := by nlinarith
  have hp3 : (1 + p) ^ 2 = 2 + u := by
    have hu0 : u ≠ 0 := by linarith
    have e : p = 1 / u := by field_simp; linarith
    rw [e]; field_simp; linarith
  have hS := step_eq u p h z (Moves u p d z)
  have hcN : ((cN d z : ℕ) : ℝ) =
      ∑ y, if isN (d.it z) (d.mr z) (d.it y) (d.mr y) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]; rfl
  have hcA : ((cA d z : ℕ) : ℝ) = ∑ y, if isA (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
      then (1 : ℝ) else 0 := by rw [Finset.sum_boole]; rfl
  have hcB : ((cB d z : ℕ) : ℝ) = ∑ y, if isB (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
      then (1 : ℝ) else 0 := by rw [Finset.sum_boole]; rfl
  have hl : ∀ y, -1 ≤ d.pf z y := fun y => by
    have h1 := h.pf.anti z y
    have h2 := h.pf.ub y z
    omega
  have hF := front_lt d
  have hNz : ¬ isN (d.it z) (d.mr z) (d.it z) (d.mr z) := fun h => lt_irrefl _ h.1
  have hAz : ¬ isA (d.it z) (d.mr z) (d.it z) (d.mr z) (d.pf z z) := fun h => lt_irrefl _ h.1
  have hBz : ¬ isB (d.it z) (d.mr z) (d.it z) (d.mr z) (d.pf z z) := fun h => lt_irrefl _ h.1
  by_cases hm : Moves u p d z
  · have hle : (∑ y, if y = z then 0 else pairVal u p (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
        (front d) (d.mr z)) ≤ (1 - u) * cN d z + (1 + p - u) * cA d z + (1 - p) * cB d z := by
      rw [hcN, hcA, hcB, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y = z
      · subst hy; simp [hNz, hAz, hBz]
      · simp only [hy, ↓reduceIte]
        exact move_le hp0 hu1 hp1 (h.ok z y (Ne.symm hy)) (hl y) (h.pf.ub z y) (hF z).1 (hF z).2
          (hF y).1 (hF y).2
    simp only [hm, ite_true] at hS hle ⊢
    have hm' : (2 + p) * (cA d z : ℝ) + cB d z ≤ u * cN d z := hm
    have h0 : (1 - u) * (cN d z : ℝ) + (1 + p - u) * cA d z + (1 - p) * cB d z
        = (1 - p) * ((2 + p) * (cA d z : ℝ) + cB d z - u * cN d z) := by
      linear_combination (-(cN d z : ℝ)) * hpu + (cA d z : ℝ) * hp3
    have h1 := mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 hm')
    linarith
  · have hle : (∑ y, if y = z then 0 else pairVal u p (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
        (front d) (d.it z)) ≤ (cN d z : ℝ) - (1 + u) * cA d z - p * cB d z := by
      rw [hcN, hcA, hcB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y = z
      · subst hy; simp [hNz, hAz, hBz]
      · simp only [hy, ↓reduceIte]
        exact stay_le hp0 hu1 hp1 (h.ok z y (Ne.symm hy)) (hl y) (h.pf.ub z y) (hF z).1 (hF z).2
          (hF y).1 (hF y).2
    simp only [hm, ite_false] at hS hle ⊢
    have hm' : u * (cN d z : ℝ) < (2 + p) * (cA d z : ℝ) + cB d z := not_le.1 hm
    have h0 : (cN d z : ℝ) - (1 + u) * cA d z - p * cB d z
        = p * (u * cN d z - ((2 + p) * (cA d z : ℝ) + cB d z)) := by
      linear_combination (-(cN d z : ℝ)) * hpu + (cA d z : ℝ) * hp3
    have h1 := mul_nonneg hp0.le (sub_nonneg.2 hm'.le)
    linarith

/-! ### The strategy -/

/-- The start: every marker directly in front of its item. -/
def startData [DecidableEq α] (l : List α) : Data α where
  it x := 2 * ((l.idxOf x : ℕ) : ℤ) + 1
  mr x := 2 * ((l.idxOf x : ℕ) : ℤ)
  pf := startPf l

theorem startData_good [DecidableEq α] {l : List α} (hl : IsArrangement l) :
    Good (startData l) := by
  refine ⟨startPf_good hl, ?_, ?_⟩
  · intro x y h
    have h₁ : l.idxOf x ≠ l.idxOf y := fun e => h (hl.idxOf_inj.1 e)
    simp only [startData, startPf, h, ite_false]
    unfold PairOK
    split_ifs <;> omega
  · intro x; simp only [startData]; omega

theorem Phi_startData [Fintype α] [DecidableEq α] (u p : ℝ) (l : List α) :
    Phi u p (startData l) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  simp only [startData]
  unfold pot
  by_cases h : l.idxOf x < l.idxOf y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem byKey_startData [Fintype α] [DecidableEq α] {l : List α} (hl : IsArrangement l) :
    byKey (startData l).it = l :=
  byKey_eq hl (startData_good hl).inj fun x y => by simp only [startData]; omega

open Classical in
/-- The marker rule with parameters `u` and `p` as a deterministic online strategy. -/
noncomputable def markerStrategy (α : Type) [Fintype α] [DecidableEq α] (u p : ℝ) :
    DetStrategy (uniformProblem α) where
  Mem := Data α
  ValidMem := Good
  project d := byKey d.it
  init := startData
  step d z := step d z (Moves u p d z)
  valid_init hs := ⟨startData_good hs, byKey_startData hs⟩
  valid_step z hd := ⟨hd.step z _, isArrangement_byKey _, isArrangement_byKey _⟩

/-- The marker rule for `u = 2 cos (2π/7)` and `p = 1 / u`. -/
noncomputable def marker (α : Type) [Fintype α] [DecidableEq α] :
    DetStrategy (uniformProblem α) :=
  markerStrategy α (2 * Real.cos (2 * Real.pi / 7)) (1 / (2 * Real.cos (2 * Real.pi / 7)))

/-- The number `u = 2 cos (2π/7)` lies above 1 and is a root of `u³ + u² - 2u - 1`. -/
theorem cos_cubic : 1 < 2 * Real.cos (2 * Real.pi / 7) ∧
    (2 * Real.cos (2 * Real.pi / 7)) ^ 3 + (2 * Real.cos (2 * Real.pi / 7)) ^ 2
      - 2 * (2 * Real.cos (2 * Real.pi / 7)) - 1 = 0 := by
  have hπ := Real.pi_pos
  set c := Real.cos (2 * Real.pi / 7) with hc
  have h1 : 1 / 2 < c := by
    rw [← Real.cos_pi_div_three, hc]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith) (by linarith)
  have h2 : c < 1 := by
    rw [← Real.cos_zero, hc]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) (by positivity)
  have h3 : Real.cos (4 * (2 * Real.pi / 7)) = Real.cos (3 * (2 * Real.pi / 7)) := by
    rw [← Real.cos_two_pi_sub]; congr 1; ring
  have h4 : Real.cos (4 * (2 * Real.pi / 7)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * (2 * Real.pi / 7) = 2 * (2 * (2 * Real.pi / 7)) by ring, Real.cos_two_mul,
      Real.cos_two_mul]
  rw [h4, Real.cos_three_mul, ← hc] at h3
  refine ⟨by linarith, ?_⟩
  have h5 : (c - 1) * ((2 * c) ^ 3 + (2 * c) ^ 2 - 2 * (2 * c) - 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h5 with h | h
  · linarith
  · exact h

/-- The marker rule against every offline schedule, where the two lists may start differently. The
term with `reqs.length` says that the ratio also holds when a request costs the number of items in
front of the requested one. -/
theorem marker_cost_add_le [Fintype α] [DecidableEq α] {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (uniformProblem α).ValidSchedule s₀ reqs states) :
    ((marker α).cost m₀ reqs : ℝ) + (1 + 2 * Real.cos (2 * Real.pi / 7)) * reqs.length
      ≤ (2 + 2 * Real.cos (2 * Real.pi / 7))
        * ((uniformProblem α).scheduleCost s₀ reqs states + inversions m₀ s₀) := by
  classical
  obtain ⟨hu1, hu3⟩ := cos_cubic
  rw [DetStrategy.cost_eq_costFrom (marker α) hm₀]
  unfold marker
  set u := 2 * Real.cos (2 * Real.pi / 7) with hu
  have hu0 : u ≠ 0 := by linarith
  have hp0 : 0 < 1 / u := by positivity
  have h₁ := costFrom_add_le (markerStrategy α u (1 / u)) (c := 2 + u) (by linarith)
    (Φ := fun d : Data α => Phi u (1 / u) d) (pf := fun d : Data α => d.pf)
    (fun d _ => Phi_nonneg (by linarith) hp0 d) (fun _ hd => hd.pf) (fun _ _ => rfl)
    (fun d z hd => step_le hp0 hu1 (by field_simp) hu3 hd z) hs₀ hv (startData_good hm₀)
  have h₂ := lag_move hm₀ s₀ (startPf m₀)
  rw [lag_startPf, zero_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : (0 : ℝ) ≤ 2 + u)
  change _ ≤ Phi u (1 / u) (startData m₀) + (2 + u) * (_ + lag s₀ (startPf m₀)) at h₁
  rw [Phi_startData] at h₁
  change ((markerStrategy α u (1 / u)).costFrom (startData m₀) reqs : ℝ) + _ ≤ _
  linarith

/-- **Main theorem.** From a common initial list the marker rule pays at most `2 + 2 cos (2π/7)`
times the cost of every offline schedule, for every request sequence, with no additive constant. -/
theorem marker_cost_le [Fintype α] [DecidableEq α] {s₀ : List α} (hs₀ : IsArrangement s₀)
    {reqs : List α} {states : List (List α)}
    (hv : (uniformProblem α).ValidSchedule s₀ reqs states) :
    ((marker α).cost s₀ reqs : ℝ)
      ≤ (2 + 2 * Real.cos (2 * Real.pi / 7)) * (uniformProblem α).scheduleCost s₀ reqs states := by
  have h₁ := marker_cost_add_le hs₀ hs₀ hv
  have h₂ : (0 : ℝ) ≤ (1 + 2 * Real.cos (2 * Real.pi / 7)) * reqs.length :=
    mul_nonneg (by linarith [cos_cubic.1]) (Nat.cast_nonneg _)
  rw [inversions_self, Nat.cast_zero, add_zero] at h₁
  linarith

/-- The ratio is below 3.24698. -/
theorem two_add_two_cos_lt : 2 + 2 * Real.cos (2 * Real.pi / 7) < 3.24698 := by
  obtain ⟨h1, h3⟩ := cos_cubic
  by_contra h
  have h4 : (1.24698 : ℝ) ≤ 2 * Real.cos (2 * Real.pi / 7) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4), mul_nonneg
    (mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4)) (sub_nonneg.2 h4)]

end Cslib.DataStructure.ListUpdate.Uniform
