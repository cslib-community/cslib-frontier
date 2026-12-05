/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.Calibration.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two-point calibration of gain and offset

A converter or sensor with unknown gain `a ≠ 0` and offset `b` reads the value `x` as `a x + b`.
These instruments form the affine group of a field `K` (`Cslib.Calibration.GainOffset`), acting
on `K`. Two references of known, distinct values identify the instrument; this file is the
affine instance of `CslibFrontier.Foundations.GroupTheory.Calibration.Basic`.

* `GainOffset.twoPoint r m`: the **two-point solve**, the instrument with gain
  `(m₁ - m₀) / (r₁ - r₀)` taking the references `r` to the readings `m`. It is computable, so
  clients run it in the kernel. `GainOffset.isSolver_twoPoint`: it is a solver for any two
  distinct references, so exact recovery (`Cslib.Calibration.IsSolver.inv_smul_smul`) and
  instrument-independence (`Cslib.Calibration.IsSolver.inv_smul_smul_eq_smul`) apply.
* `GainOffset.fixingSubgroup_range_eq_bot_iff`: two references identify the instrument iff they
  are distinct (when `K` has an element other than `0` and `1`); with the instance
  `IsMultiplyPretransitive (GainOffset K) K 2`, the action is sharply 2-transitive.
* **Sensitivity to mis-stated references.** If the references' true values are `x` but they are
  stated as `x'`, the corrected value of `z` is `twoPoint x x' • z`, whatever the instrument, and
  `GainOffset.twoPoint_smul_sub` gives its error in closed form,
  `(x'₀ - x₀) (x₁ - z) / (x₁ - x₀) + (x'₁ - x₁) (z - x₀) / (x₁ - x₀)`: the linear interpolation
  of the reference errors. `GainOffset.abs_sub_correct_le` bounds it a posteriori, from the
  stated references and the corrected value only.

`GainOffset K` is a computable two-field structure rather than Mathlib's `AffineEquiv K K K`, so
that the solve and the correction reduce in the kernel to field arithmetic on the two fields.

## Main definitions

* `Cslib.Calibration.GainOffset`, `GainOffset.twoPoint`.

## Main results

* `GainOffset.twoPoint_smul`, `GainOffset.isSolver_twoPoint`,
  `GainOffset.fixingSubgroup_range_eq_bot_iff`.
* `GainOffset.twoPoint_smul_sub`, `GainOffset.abs_twoPoint_smul_sub_le`,
  `GainOffset.abs_sub_correct_le`.

## References

Two-point (gain and offset) calibration is standard practice; the statements and proofs here are
original.
-/

@[expose] public section

namespace Cslib.Calibration

open MulAction

/-- A **gain-and-offset instrument** over a field `K`: it reads the value `x` as
`gain * x + offset`, with a nonzero gain. -/
@[ext]
structure GainOffset (K : Type*) [Field K] where
  /-- The gain, a unit. -/
  gain : Kˣ
  /-- The offset. -/
  offset : K

namespace GainOffset

variable {K : Type*} [Field K]

/-- Composition: `(g * h) • x = g • (h • x)`. -/
instance : Mul (GainOffset K) := ⟨fun g h => ⟨g.gain * h.gain, g.gain * h.offset + g.offset⟩⟩

/-- The ideal instrument: unit gain, zero offset. -/
instance : One (GainOffset K) := ⟨⟨1, 0⟩⟩

/-- The inverse instrument, `x ↦ (x - b) / a`. -/
instance : Inv (GainOffset K) := ⟨fun g => ⟨g.gain⁻¹, -(↑g.gain⁻¹ * g.offset)⟩⟩

/-- The gain of a composition is the product of the gains. -/
@[simp] theorem mul_gain (g h : GainOffset K) : (g * h).gain = g.gain * h.gain := rfl
/-- The offset of a composition. -/
@[simp] theorem mul_offset (g h : GainOffset K) :
    (g * h).offset = g.gain * h.offset + g.offset := rfl
/-- The ideal instrument has unit gain. -/
@[simp] theorem one_gain : (1 : GainOffset K).gain = 1 := rfl
/-- The ideal instrument has zero offset. -/
@[simp] theorem one_offset : (1 : GainOffset K).offset = 0 := rfl
/-- The inverse instrument has the inverse gain. -/
@[simp] theorem inv_gain (g : GainOffset K) : g⁻¹.gain = g.gain⁻¹ := rfl
/-- The offset of the inverse instrument. -/
@[simp] theorem inv_offset (g : GainOffset K) : g⁻¹.offset = -(↑g.gain⁻¹ * g.offset) := rfl

instance : Group (GainOffset K) where
  mul_assoc a b c := by ext <;> simp only [mul_gain, mul_offset, Units.val_mul] <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- The instrument reads `x` as `gain * x + offset`. -/
instance : MulAction (GainOffset K) K where
  smul g x := g.gain * x + g.offset
  one_smul x := by simp [HSMul.hSMul, SMul.smul]
  mul_smul g h x := by simp only [HSMul.hSMul, SMul.smul, mul_gain, mul_offset, Units.val_mul]; ring

/-- The reading of `x` through `g`. -/
theorem smul_def (g : GainOffset K) (x : K) : g • x = g.gain * x + g.offset := rfl

/-- Two distinct references are fixed only by the ideal instrument. -/
private theorem eq_one_of_smul_eq {r₀ r₁ : K} (hr : r₀ ≠ r₁) {g : GainOffset K}
    (h₀ : g • r₀ = r₀) (h₁ : g • r₁ = r₁) : g = 1 := by
  rw [smul_def] at h₀ h₁
  have ha : (g.gain : K) = 1 := by
    have : (g.gain : K) * (r₁ - r₀) = 1 * (r₁ - r₀) := by linear_combination h₁ - h₀
    exact mul_right_cancel₀ (sub_ne_zero.2 hr.symm) this
  ext
  · simp [ha]
  · simpa [ha] using h₀

/-- Two distinct references identify a gain-and-offset instrument. -/
theorem fixingSubgroup_range_eq_bot {r : Fin 2 → K} (hr : r 0 ≠ r 1) :
    fixingSubgroup (GainOffset K) (Set.range r) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hg => eq_one_of_smul_eq hr
    (((mem_fixingSubgroup_iff _).1 hg) _ ⟨0, rfl⟩) (((mem_fixingSubgroup_iff _).1 hg) _ ⟨1, rfl⟩)

/-- **Two references identify iff they are distinct**, when `K` has an element other than `0`
and `1` (over the field with two elements, one point already identifies). -/
theorem fixingSubgroup_range_eq_bot_iff (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {r : Fin 2 → K} :
    fixingSubgroup (GainOffset K) (Set.range r) = ⊥ ↔ r 0 ≠ r 1 := by
  refine ⟨fun h hr => ?_, fixingSubgroup_range_eq_bot⟩
  obtain ⟨a, ha0, ha1⟩ := hK
  let g : GainOffset K := ⟨Units.mk0 a ha0, r 0 - a * r 0⟩
  have hg : g ∈ fixingSubgroup (GainOffset K) (Set.range r) := by
    rw [mem_fixingSubgroup_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [g, smul_def, ← hr]
  rw [h, Subgroup.mem_bot] at hg
  exact ha1 (by simpa [g] using congrArg (fun g : GainOffset K => (g.gain : K)) hg)

/-- **The two-point solve**: the instrument with gain `(m₁ - m₀) / (r₁ - r₀)` and offset
`m₀ - gain * r₀`, taking the references `r` to the readings `m`; the ideal instrument when that
gain is zero. -/
def twoPoint [DecidableEq K] (r m : Fin 2 → K) : GainOffset K :=
  if h : (m 1 - m 0) / (r 1 - r 0) ≠ 0 then
    ⟨Units.mk0 _ h, m 0 - (m 1 - m 0) / (r 1 - r 0) * r 0⟩
  else 1

section TwoPoint

variable [DecidableEq K]

/-- The two-point solve takes distinct references to distinct readings. -/
theorem twoPoint_smul {r m : Fin 2 → K} (hr : r 0 ≠ r 1) (hm : m 0 ≠ m 1) (i : Fin 2) :
    twoPoint r m • r i = m i := by
  have hr' := sub_ne_zero.2 hr.symm
  have h : (m 1 - m 0) / (r 1 - r 0) ≠ 0 := div_ne_zero (sub_ne_zero.2 hm.symm) hr'
  rw [twoPoint, dite_eq_left h, smul_def]
  fin_cases i
  · simp
  · simp only [Units.val_mk0, Fin.mk_one]
    field_simp
    ring

/-- **The two-point solve is a solver** for any two distinct references: from the readings of
the references through any instrument it returns that instrument. -/
theorem isSolver_twoPoint {r : Fin 2 → K} (hr : r 0 ≠ r 1) : IsSolver r (twoPoint r) :=
  isSolver_of_smul_eq (fixingSubgroup_range_eq_bot hr) fun g i =>
    twoPoint_smul hr (fun h => hr (smul_left_cancel g h)) i

/-- **The error of mis-stated references in closed form.** If the references' true values are
`x` but they are stated as `x'`, the corrected value of `z` is `twoPoint x x' • z`
(`Cslib.Calibration.IsSolver.inv_smul_smul_eq_smul`), and its error is the linear interpolation
of the reference errors `x'ᵢ - xᵢ`. -/
theorem twoPoint_smul_sub {x x' : Fin 2 → K} (hx : x 0 ≠ x 1) (hx' : x' 0 ≠ x' 1) (z : K) :
    twoPoint x x' • z - z =
      (x' 0 - x 0) * ((x 1 - z) / (x 1 - x 0)) + (x' 1 - x 1) * ((z - x 0) / (x 1 - x 0)) := by
  have hx'' := sub_ne_zero.2 hx.symm
  have h : (x' 1 - x' 0) / (x 1 - x 0) ≠ 0 := div_ne_zero (sub_ne_zero.2 hx'.symm) hx''
  rw [twoPoint, dite_eq_left h, smul_def, Units.val_mk0]
  field_simp
  ring

end TwoPoint

/-- **Sharp 2-transitivity** (existence part): any two distinct values are the readings of any
two distinct references through some instrument. -/
instance : IsMultiplyPretransitive (GainOffset K) K 2 := by
  classical
  exact ⟨fun r m => ⟨twoPoint r m, DFunLike.ext _ _ fun i =>
    twoPoint_smul (r.injective.ne (by decide)) (m.injective.ne (by decide)) i⟩⟩

section Bound

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]

/-- **Closed-form bound**: if the reference errors satisfy `|x'ᵢ - xᵢ| ≤ rᵢ`, the corrected value
of `z` is within `r₀ |(x₁ - z) / (x₁ - x₀)| + r₁ |(z - x₀) / (x₁ - x₀)|` of `z`. Between the
references the two weights are nonnegative and sum to `1`, so the bound is then at most
`max r₀ r₁`. -/
theorem abs_twoPoint_smul_sub_le {x x' : Fin 2 → K} (hx : x 0 ≠ x 1) (hx' : x' 0 ≠ x' 1)
    {r : Fin 2 → K} (hε : ∀ i, |x' i - x i| ≤ r i) (z : K) :
    |twoPoint x x' • z - z| ≤
      r 0 * |(x 1 - z) / (x 1 - x 0)| + r 1 * |(z - x 0) / (x 1 - x 0)| := by
  rw [twoPoint_smul_sub hx hx']
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    exact mul_le_mul_of_nonneg_right (hε _) (abs_nonneg _)

/-- **A posteriori bound.** References with true values `x` are stated as `x'`, with
`|xᵢ - x'ᵢ| ≤ rᵢ`. Through any instrument `g`, the two-point solve on the stated references and
the readings `g • x` corrects the reading `g • z` to a value `c` within
`r₀ |(x'₁ - c) / (x'₁ - x'₀)| + r₁ |(c - x'₀) / (x'₁ - x'₀)|` of the true `z`. Everything in the
bound is known after calibration. -/
theorem abs_sub_correct_le {x x' : Fin 2 → K} (hx : x 0 ≠ x 1) (hx' : x' 0 ≠ x' 1)
    {r : Fin 2 → K} (hε : ∀ i, |x i - x' i| ≤ r i) (g : GainOffset K) (z : K) :
    |z - (twoPoint x' (g • x))⁻¹ • g • z| ≤
      r 0 * |(x' 1 - (twoPoint x' (g • x))⁻¹ • g • z) / (x' 1 - x' 0)| +
        r 1 * |((twoPoint x' (g • x))⁻¹ • g • z - x' 0) / (x' 1 - x' 0)| := by
  have hk := twoPoint_smul hx hx'
  rw [(isSolver_twoPoint hx').inv_smul_smul_eq_smul hk]
  -- The inverse of the misdefinition map is the two-point map back.
  have hinv : (twoPoint x x')⁻¹ = twoPoint x' x :=
    eq_of_smul_eq (fixingSubgroup_range_eq_bot hx') fun i => by
      rw [twoPoint_smul hx' hx, ← hk i, inv_smul_smul]
  have hz : z = twoPoint x' x • twoPoint x x' • z := by rw [← hinv, inv_smul_smul]
  generalize twoPoint x x' • z = c at hz ⊢
  subst hz
  exact abs_twoPoint_smul_sub_le hx' hx hε c

end Bound

end GainOffset

end Cslib.Calibration
