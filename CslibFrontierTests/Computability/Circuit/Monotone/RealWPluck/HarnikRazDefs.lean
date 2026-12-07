/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs

/-!
# Tests for `RealWPluck.HarnikRazDefs`

Concrete checks for the Harnik–Raz integer parameter schedule, `padToN`, `hrColElem`, `hrPolyEval`,
and `hrPolyProb` on concrete boundary instances.
-/

public section

namespace CslibFrontierTests.RealWPluckHarnikRazDefs

open Cslib.Circuits.Monotone.RealWPluck

/-- Concrete evaluation of the Harnik–Raz integer parameter schedule at `k = 2, ℓ = 1`. -/
example :
    hrL 1 = 0 ∧ hrM 2 1 = 14 ∧ hrB 2 1 = 3 ∧ hrR 2 1 = 408 ∧
      hrBits 2 1 = 12 ∧ hrQ 2 1 = 4096 ∧ hrD 2 1 = 2 ∧
      hrCol 2 1 = 24 ∧ hrN 2 1 = 98304 ∧ hrEll 2 0 = 10 := by
  decide

/-- `padToN` embeds `(i, j)` at `i * q + j`, drops out-of-range indices when `m * q > N`, and
`hrColElem` preserves small indices. -/
example :
    padToN (m := 2) (q := 3) 6 {(0, 1), (1, 2)} = ({1, 5} : Finset (Fin 6)) ∧
      padToN (m := 2) (q := 3) 4 {(0, 1), (1, 2)} = ({1} : Finset (Fin 4)) ∧
      (hrColElem 2 1 ⟨5, by decide⟩).val = 5 := by
  decide

/-- Degree-`0` boundary (`k = 0, ℓ = 1`): `hrPolyEval` is constant across all inputs and
`hrPolyProb 0 1` assigns probability `1` to the empty polynomial graph. -/
example (P Q : Fin (hrD 0 1) → Fin (hrQ 0 1)) (x y : Fin (hrQ 0 1)) :
    hrPolyEval 0 1 P x = hrPolyEval 0 1 Q y ∧
      hrPolyProb 0 1 (fun R => hrGraph 0 1 R = ∅) = 1 := by
  constructor
  · unfold hrPolyEval
    have hzero (f : Fin (hrD 0 1) → GaloisField 2 (hrBits 0 1)) : (∑ j, f j) = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 j
    simp only [hzero]
    rfl
  · have htrue : (fun R : Fin (hrD 0 1) → Fin (hrQ 0 1) => hrGraph 0 1 R = ∅) = fun _ => True := by
      funext R
      apply propext
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      unfold hrGraph
      refine Finset.image_eq_empty.mpr ?_
      ext i
      exact absurd i.isLt (by unfold hrCol; omega)
    rw [htrue, hrPolyProb_true]

end CslibFrontierTests.RealWPluckHarnikRazDefs
