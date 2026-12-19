/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Envelopes

/-!
# Hirsch construction: `Carriers`

Formalizes the `Carriers` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `val`, `lift`, `extend`, `Shift`, `val`, `line`.

## Main results

* `support`, `supported`, `extend_touch`, `extend_le`, `extend_lt`, `patch`, and 4 further
  entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Carriers` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch.Layer

variable {T : Type*} {time : T → ℝ} {block : T → ℕ}

namespace Carrier

variable (c : Carrier time block)

/-- Definition `val` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
def val (t : T) := c.line (block t) (time t)

/-- Theorem `support` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem support : Supported time c.val := by
  refine fun t => ⟨c.line (block t), rfl, fun s => ?_⟩
  by_cases he : block t = block s
  · rw [he]
    rfl
  · exact (c.highest s _ he).le

/-- Definition `lift` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
def lift (scale bend : ℝ) (t : T) := scale * c.val t + bend * (time t) ^ 2

/-- Theorem `supported` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem supported {a R : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) : Supported time (c.lift a R) :=
  (c.support.scale ha).add ((Supported.square time).scale hr)

/-- Definition `extend` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
def extend (a R w : ℝ) (t : T) (f : Line) :=
  f + w • (a • c.line (block t) + R • tangent (time t))

/-- Theorem `extend_touch` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem extend_touch (a R w : ℝ) (t : T) (f : Line) :
    c.extend a R w t f (time t) = f (time t) + w * c.lift a R t := by
  simp [extend, lift, val]

/-- Theorem `extend_le` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem extend_le {a R w : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) (hw : 0 ≤ w) (t s : T) (f : Line) :
    c.extend a R w t f (time s) ≤ f (time s) + w * c.lift a R s := by
  simp only [extend, Line.add_apply, Line.smul_apply, lift, val]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ ha) (mul_le_mul_of_nonneg_left ?_ hr)) hw) _
  · by_cases he : block t = block s
    · rw [he]
    · exact (c.highest s _ he).le
  · exact tangent_le ..

/-- Theorem `extend_lt` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem extend_lt {R w : ℝ} (hr : 0 ≤ R) (hw : 0 < w) {t s : T} (hn : block t ≠ block s)
    (f : Line) (v : ℝ) :
    ∀ᶠ a : ℝ in atTop, c.extend a R w t f (time s) < v + w * c.lift a R s := by
  have hh := mul_pos hw (sub_pos.mpr (c.highest s _ hn))
  filter_upwards [eventually_big (b := f (time s) - v) hh] with a ha
  simp only [extend, Line.add_apply, Line.smul_apply, lift, val]
  linarith [mul_le_mul_of_nonneg_left (tangent_le (time t) (time s)) (mul_nonneg hw.le hr)]

/-- Theorem `patch` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem patch [Finite T] {R w : ℝ} (hr : 0 ≤ R) (hw : 0 < w) (value : T → ℝ)
    (hs : ∀ t, ∃ f : Line, f (time t) = value t ∧ ∀ s, block s = block t → f (time s) ≤ value s) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => value t + w * c.lift a R t) := by
  apply eventually_all.mpr
  intro t
  obtain ⟨f, hf, hl⟩ := hs t
  have ev : ∀ᶠ a : ℝ in atTop, ∀ s, c.extend a R w t f (time s) ≤ value s + w * c.lift a R s := by
    apply eventually_all.mpr
    intro s
    by_cases he : block s = block t
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
      exact (c.extend_le ha hr hw.le t s f).trans (add_le_add_left (hl s he) _)
    · exact (c.extend_lt hr hw (Ne.symm he) f (value s)).mono (fun _ h => h.le)
  filter_upwards [ev] with a ha
  exact ⟨c.extend a R w t f, (c.extend_touch a R w t f).trans (by rw [hf]), ha⟩

end Carrier

/-- `Shift` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
structure Shift (time : T → ℝ) (block : T → ℕ) (size : ℝ) where
  /-- Field `carrier` of `Shift`. -/
  carrier : Carrier time block
  /-- Field `scale` of `Shift`. -/
  scale : ℝ
  /-- Field `bend` of `Shift`. -/
  bend : ℝ
  /-- Field `scalePos` of `Shift`. -/
  scalePos : 0 < scale
  /-- Field `bendPos` of `Shift`. -/
  bendPos : 0 ≤ bend
  /-- Field `small` of `Shift`. -/
  small : bend ≤ size / 200

namespace Shift

variable {size : ℝ} (s : Shift time block size)

/-- Definition `val` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
def val := s.carrier.lift s.scale s.bend

/-- Definition `line` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
def line (n : ℕ) := s.scale • s.carrier.line n

/-- Theorem `value` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem value (t : T) : s.val t = s.line (block t) (time t) + s.bend * (time t) ^ 2 := by
  simp [val, Carrier.lift, Carrier.val, line]

/-- Theorem `supported` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem supported : Supported time s.val := s.carrier.supported s.scalePos.le s.bendPos

/-- Theorem `zero` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem zero (hz : s.bend = 0) (t : T) (ht : block t = 0) : s.val t = 0 := by
  simp [value, hz, ht, line, s.carrier.zero]

/-- Theorem `perturb` in the `Carriers` stage of [OpenAI2026Hirsch]. -/
theorem perturb [Finite T] (hi : Function.Injective time) (hb : 0 < s.bend) (f : T → ℝ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), Supported time (fun t => s.val t + a * f t) := by
  filter_upwards [perturb_square hi hb f] with a ha
  simpa only [val, Carrier.lift, add_assoc] using (s.carrier.support.scale s.scalePos.le).add ha

end Shift
end Cslib.Polyhedra.Hirsch.Layer
