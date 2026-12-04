/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.KServer.DoubleCoverage
public import CslibFrontier.DataStructure.KServer.GeneralLowerBound
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the general `(k, h)` `k`-server lower bound

Instantiates `CslibFrontier.DataStructure.KServer.GeneralLowerBound` at `(k, h) = (3, 2)`,
`(4, 2)`, `(3, 1)`, and `(2, 2)`, exercises `DoubleCoverage`, and exhibits a witness showing why
`h ≤ k` is sharp (`h = k + 1` offline servers can achieve cost `0` on every request sequence).
-/

@[expose] public section

namespace CslibFrontierTests.KServerGeneralLowerBound

open Cslib.DataStructure.Online Cslib.DataStructure.KServer

/-! ### Positive lower-bound instantiations -/

/-- `(k, h) = (3, 2)` on the 4-point uniform metric: no deterministic `3`-server algorithm is
`4/3`-competitive (`p/q = 4/3 < 3/2`) against `2` offline servers. -/
example (A : DetStrategy (problem (NatMetric.uniform (Fin 4)) 3)) (b : Nat) :
    ∃ reqs offStates,
      (problem (NatMetric.uniform (Fin 4)) 2).ValidSchedule ![0, 1] reqs offStates ∧
        4 * (problem (NatMetric.uniform (Fin 4)) 2).scheduleCost ![0, 1] reqs offStates + b <
          3 * A.cost ![0, 1, 2] reqs :=
  exists_ratio_violation_kh (NatMetric.uniform (Fin 4)) (s₀ := ![0, 1, 2]) (z := 3)
    (by decide) (by decide) (by omega) (by omega) ![0, 1] A (p := 4) (q := 3) (by omega) b

/-- `(k, h) = (3, 2)` with `DoubleCoverage` on the line: `doubleCoverage 2` (`3` servers) is not
`(1, b)`-competitive against `2` offline servers (`1 * (3 - 2 + 1) = 2 < 3`). -/
example (b : Nat) :
    ¬ ∀ reqs offStates, (problem NatMetric.line 2).ValidSchedule ![0, 1] reqs offStates →
      (doubleCoverage 2).cost ![0, 1, 2] reqs ≤
        1 * (problem NatMetric.line 2).scheduleCost ![0, 1] reqs offStates + b :=
  not_competitive_kh_of_lt NatMetric.line (s₀ := ![0, 1, 2]) (z := 3)
    (by decide) (by decide) (by omega) (by omega) ![0, 1] (doubleCoverage 2) (c := 1) (by omega) b

/-- `(k, h) = (4, 2)` on the line: no deterministic `4`-server algorithm achieves ratio
`p/q = 5/4 < 4/3` against `2` offline servers, nor integer ratio `1`. -/
example (A : DetStrategy (problem NatMetric.line 4)) (b : Nat) :
    ∃ reqs offStates, (problem NatMetric.line 2).ValidSchedule ![0, 1] reqs offStates ∧
      5 * (problem NatMetric.line 2).scheduleCost ![0, 1] reqs offStates + b <
        4 * A.cost ![0, 1, 2, 3] reqs :=
  exists_ratio_violation_kh NatMetric.line (s₀ := ![0, 1, 2, 3]) (z := 4)
    (by decide) (by decide) (by omega) (by omega) ![0, 1] A (p := 5) (q := 4) (by omega) b

example (b : Nat) :
    ¬ ∀ s₀ t₀ reqs offStates, (problem NatMetric.line 2).ValidSchedule t₀ reqs offStates →
      (doubleCoverage 3).cost s₀ reqs ≤
        1 * (problem NatMetric.line 2).scheduleCost t₀ reqs offStates + b :=
  not_isCompetitiveAnyInit_kh_of_lt NatMetric.line (s := ![0, 1, 2, 3, 4]) (by decide)
    (h := 2) (by omega) (by omega) (doubleCoverage 3) (c := 1) (by omega) b

/-- `(k, h) = (3, 1)` on the 4-point uniform metric: ratio `3 / (3 - 1 + 1) = 1`, so `p/q = 2/3 < 1`
is violated against `1` offline server. -/
example (A : DetStrategy (problem (NatMetric.uniform (Fin 4)) 3)) (b : Nat) :
    ∃ reqs offStates,
      (problem (NatMetric.uniform (Fin 4)) 1).ValidSchedule ![0] reqs offStates ∧
        2 * (problem (NatMetric.uniform (Fin 4)) 1).scheduleCost ![0] reqs offStates + b <
          3 * A.cost ![0, 1, 2] reqs :=
  exists_ratio_violation_kh (NatMetric.uniform (Fin 4)) (s₀ := ![0, 1, 2]) (z := 3)
    (by decide) (by decide) (by omega) (by omega) ![0] A (p := 2) (q := 3) (by omega) b

/-- `(k, h) = (2, 2)` on the line: recovers the `h = k` bound `p/q = 3/2 < 2` and integer `< 2`. -/
example (A : DetStrategy (problem NatMetric.line 2)) (b : Nat) :
    ∃ reqs offStates, (problem NatMetric.line 2).ValidSchedule ![0, 1] reqs offStates ∧
      3 * (problem NatMetric.line 2).scheduleCost ![0, 1] reqs offStates + b <
        2 * A.cost ![0, 1] reqs :=
  exists_ratio_violation_kh NatMetric.line (s₀ := ![0, 1]) (z := 2)
    (by decide) (by decide) (by omega) (by omega) ![0, 1] A (p := 3) (q := 2) (by omega) b

/-! ### Sharpness witness for `h ≤ k` -/

/-- When `h = k + 1` (here `k = 2, h = 3` on `Fin 3`), an offline schedule starting at `![0, 1, 2]`
serves every request sequence at cost `0`, so no positive competitive lower bound can hold. -/
example (reqs : List (Fin 3)) :
    ∃ offStates, (problem (NatMetric.uniform (Fin 3)) 3).ValidSchedule ![0, 1, 2] reqs offStates ∧
      (problem (NatMetric.uniform (Fin 3)) 3).scheduleCost ![0, 1, 2] reqs offStates = 0 := by
  refine ⟨List.replicate reqs.length ![0, 1, 2], ?_, ?_⟩
  · induction reqs with
    | nil => exact trivial
    | cons r rs ih =>
      refine ⟨⟨r, ?_⟩, ih⟩
      rcases r with ⟨_ | _ | _ | _, _⟩ <;> first | rfl | omega
  · induction reqs with
    | nil => rfl
    | cons r rs ih =>
      change moveCost (NatMetric.uniform (Fin 3)) ![0, 1, 2] ![0, 1, 2] +
        (problem (NatMetric.uniform (Fin 3)) 3).scheduleCost ![0, 1, 2] rs
          (List.replicate rs.length ![0, 1, 2]) = 0
      rw [moveCost_self, Nat.zero_add]
      exact ih

end CslibFrontierTests.KServerGeneralLowerBound
