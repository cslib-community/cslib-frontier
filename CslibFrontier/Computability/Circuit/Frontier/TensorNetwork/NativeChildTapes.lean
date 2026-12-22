/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena

/-!
# Retaining the numbered child tapes

After the two dart passes, the first pass's departure ordinals and the
two scattered arrays are all available below the end of the route tape.
A later stage can overwrite the rest of memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep NativeChildDartTable

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}

local notation "a" => arena n j r out
local notation "positions" => n * 2 ^ tagBits (2 ^ j) * 2 ^ r

/-- The child outputs retained by a shrinking step, indexed by the initial workspace base. -/
structure ChildTapes (step : ShrinkVertexStep A B) (base : ℕ)
    (width : Arc (n * 2 ^ tagBits (2 ^ j)) out r → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Scattered child widths. -/
  widths : ∀ e, mem ((a base).widths + (arcNumber _ _ _ e).val) = width e
  /-- Scattered child destinations. -/
  routes : ∀ e, mem ((a base).routes + (arcNumber _ _ _ e).val) =
    (arcNumber _ _ _ (B.route e)).val
  /-- The source dart of each physical slot. -/
  departures : ∀ i, mem (dartBase (a base).rankBase positions (a base).count + i.val) =
    (arcNumber _ _ _ (step.sourceDart i)).val

/-- Writes beyond the route tape preserve the three child arrays. -/
theorem ChildTapes.of_frame {step : ShrinkVertexStep A B} {base : ℕ}
    {width : Arc (n * 2 ^ tagBits (2 ^ j)) out r → ℕ} {mem next : ℕ → ℕ}
    (tapes : ChildTapes step base width mem)
    (keep : ∀ k < (a base).routes + (a base).count, next k = mem k) :
    ChildTapes step base width next := by
  have dep : dartBase (a base).rankBase positions (a base).count + (a base).count ≤
      (a base).widths :=
    base_le_dart_end _ positions (a base).count
  have adj : (a base).widths + (a base).count = (a base).routes := rfl
  have within (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) :
      (arcNumber _ _ _ e).val < (a base).count :=
    (arcNumber _ _ _ e).isLt
  refine ⟨fun e => ?_, fun e => ?_, fun i => ?_⟩
  · have bound := Nat.add_lt_add_left (within e) (a base).widths
    exact (keep _ (by omega)).trans (tapes.widths e)
  · exact (keep _ (Nat.add_lt_add_left (within e) _)).trans (tapes.routes e)
  · have bound : i.val < (a base).count := i.isLt.trans_le (slotRow_count n j r out step.layout).le
    exact (keep _ (by omega)).trans (tapes.departures i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
