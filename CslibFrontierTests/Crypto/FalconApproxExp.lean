/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Falcon.ApproxExp

/-!
# Tests for Falcon v1.2 ApproxExp

These ordinary-import clients check the literal coefficient table, rounded-input endpoints, an
interior fixed-point evaluation, positive and negative arithmetic-safety boundaries, the tight
`2^126` final scaling boundary versus the strict `< 2^126` Horner product bound, the structurally
linked operation ledger, and occurrence-aware retained table size.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.FalconApproxExp

open Cslib.Crypto.Falcon

private abbrev zeroExponent : ApproxExpExponentInput := ⟨0, by decide⟩
private abbrev halfExponent : ApproxExpExponentInput := ⟨2 ^ 62, by decide⟩
private abbrev maxExponent : ApproxExpExponentInput := ⟨2 ^ 63 - 1, by decide⟩
private abbrev zeroScaling : ApproxExpScalingInput := 0
private abbrev halfScaling : ApproxExpScalingInput := ⟨2 ^ 62, by decide⟩
private abbrev oneScaling : ApproxExpScalingInput := ⟨2 ^ 63, by decide⟩

/-- The literal coefficient table has length 13 with the published first and last entries. -/
example : approxExpCoefficients.length = 13 ∧
    approxExpCoefficients.head? = some 0x00000004741183A3 ∧
    approxExpCoefficients.getLast? = some 0x8000000000000000 := by
  decide

/-- At `x = 0`, Algorithm 13 returns the rounded scaling factor, including `ccs = 1`. -/
example : approxExpFixedPoint zeroExponent halfScaling = 2 ^ 62 ∧
    approxExpFixedPoint zeroExponent oneScaling = 0x8000000000000000 := by
  constructor
  · exact approxExpFixedPoint_zero_x halfScaling
  · exact approxExpFixedPoint_zero_x oneScaling

/-- A zero scaling factor returns zero independently of the Horner input. -/
example : approxExpFixedPoint halfExponent zeroScaling = 0 ∧
    approxExpFixedPoint maxExponent zeroScaling = 0 := by
  constructor
  · exact approxExpFixedPoint_zero_ccs halfExponent
  · exact approxExpFixedPoint_zero_ccs maxExponent

/-- The Horner product is strictly below `2^126` even at the maximal exponent `2^63 - 1`, whereas
the final scaling product attains equality `2^126` at `x = 0`, `ccs = 1` (so `<` fails there). -/
example : maxExponent.val * approxExpScale < 2 ^ 126 ∧
    oneScaling.val * approxExpHorner zeroExponent (approxExpCoefficients.headD 0)
      approxExpCoefficients.tail = 2 ^ 126 ∧
    ¬ (oneScaling.val * approxExpScale < 2 ^ 126) := by
  refine ⟨approxExp_hornerProduct_lt_twoPow126 maxExponent (Nat.le_refl _), ?_, ?_⟩ <;> decide

/-- Independent integer evaluation and complete ledger at interior input `x63 = ccs63 = 2^62`. -/
example : approxExpRun halfExponent halfScaling =
      ⟨2797128963144290736, 13, 12, 0, 0, 0⟩ ∧
    approxExpFixedPoint halfExponent halfScaling = 2797128963144290736 ∧
    approxExpFixedPoint halfExponent halfScaling < approxExpScale :=
  ⟨rfl, rfl, by decide⟩

/-- Negative boundaries for `ApproxExpHornerSafe`: states above `2^63` and underflowing
subtractions are rejected. -/
example : ¬ ApproxExpHornerSafe halfExponent (approxExpScale + 1) [] ∧
    ¬ ApproxExpHornerSafe halfExponent approxExpScale [0] := by
  constructor
  · simp [ApproxExpHornerSafe]
  · intro h
    have hmul : approxExpMulShift63 halfExponent.val approxExpScale ≤ 0 := h.2.1
    exact absurd hmul (by decide)

/-- Table-derived counts and occurrence-aware retained-size arithmetic. -/
example : approxExpHornerRounds = 12 ∧
    approxExpMulShiftCount = 13 ∧
    approxExpSubtractionCount = 12 ∧
    approxExpTablePayloadBits = 832 ∧
    approxExpRetainedBits 100 0 = 100 ∧
    approxExpRetainedBits 100 1 = 932 ∧
    approxExpRetainedBits 100 2 = 1764 ∧
    approxExpRetainedBits 100 1 ≠ approxExpRetainedBits 100 2 := by
  decide

end CslibFrontierTests.Crypto.FalconApproxExp
