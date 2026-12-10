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
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two-point calibration of gain and offset

A converter or sensor with unknown gain `a ≠ 0` and offset `b` reads the value `x` as `a x + b`.
These instruments are Mathlib's affine group `K ≃ᵃ[K] K` of a field `K` (`AffineEquiv.group`),
acting on `K` by evaluation (`Cslib.Calibration.Affine.applyMulAction`, a scoped instance, since
it is on Mathlib's types: `open Cslib.Calibration.Affine` to use it). Two references of known,
distinct values identify the instrument; this file is the affine instance of
`CslibFrontier.Foundations.GroupTheory.Calibration.Basic`.

* `Affine.gain`, `Affine.offset`, `Affine.smul_eq_gain_mul_add`: an instrument reads `x` as
  `gain * x + offset`. `Affine.gainOffset a b` is the instrument `x ↦ a x + b`, built from
  Mathlib's homothety (`AffineEquiv.homothetyUnitsMulHom`) and translation
  (`AffineEquiv.constVAdd`).
* `Affine.twoPoint r m`: the **two-point solve**, the instrument with gain
  `(m₁ - m₀) / (r₁ - r₀)` taking the references `r` to the readings `m`. It is computable, and
  the kernel reduces it, its inverse and their readings to field arithmetic, so clients run it
  in the kernel. `Affine.isSolver_twoPoint`: it is a solver for any two distinct references, so
  exact recovery (`Cslib.Calibration.IsSolver.inv_smul_smul`) and instrument-independence
  (`Cslib.Calibration.IsSolver.inv_smul_smul_eq_smul`) apply.
* `Affine.fixingSubgroup_range_eq_bot`: two distinct references identify the instrument.
  `Affine.fixingSubgroup_range_eq_bot_iff`: when `K` has an element other than `0` and `1`, two
  references identify **iff** they are distinct. Over the field with two elements the only gain
  is `1`, so one reference already identifies and the converse fails. With the (scoped)
  instance `IsMultiplyPretransitive (K ≃ᵃ[K] K) K 2`, the action is sharply 2-transitive.
* **Sensitivity to mis-stated references.** If the references' true values are `x` but they are
  stated as `x'`, the corrected value of `z` is `twoPoint x x' • z`, whatever the instrument, and
  `Affine.twoPoint_smul_sub` gives its error in closed form,
  `(x'₀ - x₀) (x₁ - z) / (x₁ - x₀) + (x'₁ - x₁) (z - x₀) / (x₁ - x₀)`: the linear interpolation
  of the reference errors. `Affine.abs_sub_correct_le` bounds it a posteriori, from the stated
  references and the corrected value only.

## Main definitions

* `Cslib.Calibration.Affine.applyMulAction`, `Affine.gain`, `Affine.offset`,
  `Affine.gainOffset`, `Affine.twoPoint`.

## Main results

* `Affine.smul_eq_gain_mul_add`, `Affine.twoPoint_smul`, `Affine.isSolver_twoPoint`,
  `Affine.fixingSubgroup_range_eq_bot`, `Affine.fixingSubgroup_range_eq_bot_iff`.
* `Affine.twoPoint_smul_sub`, `Affine.abs_twoPoint_smul_sub_le`, `Affine.abs_sub_correct_le`.

## References

Two-point (gain and offset) calibration is standard practice; the statements and proofs here are
original.
-/

@[expose] public section

namespace Cslib.Calibration

open MulAction

namespace Affine

/-- An affine automorphism of an affine space acts on its points by evaluation; the product of
`AffineEquiv.group` is composition, so `(e * e') • p = e • e' • p`. The instance is scoped to
`Cslib.Calibration.Affine`, since it is on Mathlib's types: clients `open Cslib.Calibration.Affine`
(or `open scoped`). -/
scoped instance applyMulAction {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] : MulAction (P ≃ᵃ[k] P) P where
  smul e p := e p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action of an affine automorphism is evaluation. -/
theorem smul_def {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] (e : P ≃ᵃ[k] P) (p : P) : e • p = e p :=
  rfl

variable {K : Type*} [Field K]

/-- The **gain** of an affine instrument `g` of the line: the slope of its linear part. -/
def gain (g : K ≃ᵃ[K] K) : K := g.linear 1

/-- The **offset** of an affine instrument `g` of the line: its reading of `0`. -/
def offset (g : K ≃ᵃ[K] K) : K := g 0

/-- An affine instrument of the line reads `x` as `gain * x + offset`. -/
theorem smul_eq_gain_mul_add (g : K ≃ᵃ[K] K) (x : K) : g • x = gain g * x + offset g := by
  have h := g.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  rw [smul_def, h, gain, offset, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul,
    mul_one]

/-- The gain of an affine instrument is nonzero. -/
theorem gain_ne_zero (g : K ≃ᵃ[K] K) : gain g ≠ 0 := fun h =>
  one_ne_zero (g.linear.injective (by rw [gain] at h; rw [h, map_zero]))

/-- The instrument with gain `a` and offset `b`, `x ↦ a x + b`: the homothety of ratio `a`
about `0` (`AffineEquiv.homothetyUnitsMulHom`) followed by the translation by `b`
(`AffineEquiv.constVAdd`). -/
def gainOffset (a : Kˣ) (b : K) : K ≃ᵃ[K] K :=
  AffineEquiv.constVAdd K K b * AffineEquiv.homothetyUnitsMulHom (0 : K) a

/-- The instrument with gain `a` and offset `b` reads `x` as `a x + b`. -/
@[simp]
theorem gainOffset_smul (a : Kˣ) (b : K) (x : K) : gainOffset a b • x = a * x + b := by
  simp [gainOffset, smul_def, AffineMap.homothety_apply, add_comm]

/-- The gain is the difference of the readings of `1` and `0`. -/
theorem gain_eq_sub (g : K ≃ᵃ[K] K) : gain g = g • 1 - g • 0 := by
  rw [smul_eq_gain_mul_add, smul_eq_gain_mul_add]
  ring

/-- The instrument with gain `a` and offset `b` has gain `a`. -/
@[simp]
theorem gain_gainOffset (a : Kˣ) (b : K) : gain (gainOffset a b) = a := by
  simp [gain_eq_sub]

/-- The ideal instrument has unit gain. -/
@[simp]
theorem gain_one : gain (1 : K ≃ᵃ[K] K) = 1 := by
  simp [gain_eq_sub]

/-- Two distinct references are fixed only by the ideal instrument. -/
private theorem eq_one_of_smul_eq {r₀ r₁ : K} (hr : r₀ ≠ r₁) {g : K ≃ᵃ[K] K}
    (h₀ : g • r₀ = r₀) (h₁ : g • r₁ = r₁) : g = 1 := by
  rw [smul_eq_gain_mul_add] at h₀ h₁
  have ha : gain g = 1 := by
    have : gain g * (r₁ - r₀) = 1 * (r₁ - r₀) := by linear_combination h₁ - h₀
    exact mul_right_cancel₀ (sub_ne_zero.2 hr.symm) this
  have hb : offset g = 0 := by linear_combination h₀ - ha * r₀
  refine AffineEquiv.ext fun x => ?_
  rw [← smul_def, smul_eq_gain_mul_add, ha, hb, AffineEquiv.coe_one, id, one_mul, add_zero]

/-- Two distinct references identify an affine instrument. -/
theorem fixingSubgroup_range_eq_bot {r : Fin 2 → K} (hr : r 0 ≠ r 1) :
    fixingSubgroup (K ≃ᵃ[K] K) (Set.range r) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hg => eq_one_of_smul_eq hr
    (((mem_fixingSubgroup_iff _).1 hg) _ ⟨0, rfl⟩) (((mem_fixingSubgroup_iff _).1 hg) _ ⟨1, rfl⟩)

/-- **Two references identify iff they are distinct**, when `K` has an element other than `0`
and `1` (over the field with two elements, one point already identifies). -/
theorem fixingSubgroup_range_eq_bot_iff (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {r : Fin 2 → K} :
    fixingSubgroup (K ≃ᵃ[K] K) (Set.range r) = ⊥ ↔ r 0 ≠ r 1 := by
  refine ⟨fun h hr => ?_, fixingSubgroup_range_eq_bot⟩
  obtain ⟨a, ha0, ha1⟩ := hK
  let g : K ≃ᵃ[K] K := gainOffset (Units.mk0 a ha0) (r 0 - a * r 0)
  have hg : g ∈ fixingSubgroup (K ≃ᵃ[K] K) (Set.range r) := by
    rw [mem_fixingSubgroup_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [g, ← hr]
  rw [h, Subgroup.mem_bot] at hg
  exact ha1 (by simpa [g] using congrArg gain hg)

/-- **The two-point solve**: the instrument with gain `(m₁ - m₀) / (r₁ - r₀)` and offset
`m₀ - gain * r₀`, taking the references `r` to the readings `m`; the ideal instrument when that
gain is zero. -/
def twoPoint [DecidableEq K] (r m : Fin 2 → K) : K ≃ᵃ[K] K :=
  let a := (m 1 - m 0) / (r 1 - r 0)
  if h : a ≠ 0 then gainOffset (Units.mk0 a h) (m 0 - a * r 0) else 1

section TwoPoint

variable [DecidableEq K]

/-- The two-point solve takes distinct references to distinct readings. -/
theorem twoPoint_smul {r m : Fin 2 → K} (hr : r 0 ≠ r 1) (hm : m 0 ≠ m 1) (i : Fin 2) :
    twoPoint r m • r i = m i := by
  have hr' := sub_ne_zero.2 hr.symm
  have h : (m 1 - m 0) / (r 1 - r 0) ≠ 0 := div_ne_zero (sub_ne_zero.2 hm.symm) hr'
  rw [twoPoint]
  dsimp only
  rw [dite_eq_left h, gainOffset_smul]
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
  rw [twoPoint]
  dsimp only
  rw [dite_eq_left h, gainOffset_smul, Units.val_mk0]
  field_simp
  ring

end TwoPoint

/-- **Sharp 2-transitivity** (existence part): any two distinct values are the readings of any
two distinct references through some instrument. Scoped, like the action. -/
scoped instance : IsMultiplyPretransitive (K ≃ᵃ[K] K) K 2 := by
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
    {r : Fin 2 → K} (hε : ∀ i, |x i - x' i| ≤ r i) (g : K ≃ᵃ[K] K) (z : K) :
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

end Affine

end Cslib.Calibration
