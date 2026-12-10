/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Automata.Timed.Reachability

/-! # Timed automata reachability tests and boundary witnesses

Client checks under module encapsulation exercising `TimedAutomaton`, `RegionState`,
`configRegionEquiv_isBisimulation`, and `decideReachable`:

1. Strict vs. non-strict guard boundary under a location invariant (`x ≤ 1` allows `x ≥ 1`,
   blocks `x > 1`).
2. Multi-clock fractional-part ordering boundary: resetting clock `x` while `0 < y < 1` forces
   `y` to reach `1` strictly before `x` reaches `1` (`y = 1 ∧ x < 1` is reachable; `x = 1 ∧ y < 1`
   is unreachable).
3. Unsatisfiable initial location invariant (`x ≥ 1` at initial location blocks even the initial
   location itself).
4. Invariant-free Alur–Dill automaton (`inv _ := .tt`) with reset and delayed transition.
5. Non-downward-closed interval invariant (`1 ≤ x ∧ x ≤ 2`) checking both lower-bound entry
   blocking (`x = 0`) and upper-bound delay blocking (`x > 2`).
6. `ConfigRegionEquiv` bisimulation sanity check and standalone `Cslib.Reachability.worklistBFS`
   multi-source check.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Automata.Timed

open Cslib.Automata

/-! ### 1. Strict vs. non-strict guard boundary under an invariant -/

private def strictBoundaryTA : TimedAutomaton (Fin 3) Unit (Fin 1) where
  init := [0]
  inv
    | 0 => .atom 0 .le 1
    | _ => .tt
  edges :=
    [ { src := 0, act := (), guard := .atom 0 .ge 1, resets := ∅, dst := 1 }
    , { src := 0, act := (), guard := .atom 0 .gt 1, resets := ∅, dst := 2 } ]

example : strictBoundaryTA.ReachableLoc 1 := by decide

example : ¬ strictBoundaryTA.ReachableLoc 2 := by decide

/-! ### 2. Multi-clock fractional ordering boundary

At location `0`, the only outgoing edge fires when `0 < y < 1` and resets clock `x := 0`
(leaving `y` untouched). In location `1`, `0 = x < y < 1`, so as time elapses `y` reaches `1`
strictly before `x` reaches `1`. Hence `2` (guarded by `y = 1 ∧ x < 1`) is reachable, whereas
`3` (guarded by `x = 1 ∧ y < 1`) is unreachable. -/

private def fractionalOrderTA : TimedAutomaton (Fin 4) Unit (Fin 2) where
  init := [0]
  inv
    | 0 => .atom 1 .lt 1
    | 1 => .and (.atom 0 .le 1) (.atom 1 .le 1)
    | _ => .tt
  edges :=
    [ { src := 0, act := (), guard := .and (.atom 1 .gt 0) (.atom 1 .lt 1),
        resets := {0}, dst := 1 }
    , { src := 1, act := (), guard := .and (.atom 1 .eq 1) (.atom 0 .lt 1),
        resets := ∅, dst := 2 }
    , { src := 1, act := (), guard := .and (.atom 0 .eq 1) (.atom 1 .lt 1),
        resets := ∅, dst := 3 } ]

example : fractionalOrderTA.ReachableLoc 2 := by decide

example : ¬ fractionalOrderTA.ReachableLoc 3 := by decide

/-! ### 3. Unsatisfiable initial invariant blocks reachability of the initial location -/

private def blockedInitTA : TimedAutomaton (Fin 2) Unit (Fin 1) where
  init := [0]
  inv
    | 0 => .atom 0 .ge 1
    | _ => .tt
  edges :=
    [ { src := 0, act := (), guard := .tt, resets := ∅, dst := 1 } ]

example : ¬ blockedInitTA.ReachableLoc 0 := by decide

example : ¬ blockedInitTA.ReachableLoc 1 := by decide

/-! ### 4. Invariant-free Alur–Dill timed automaton with clock reset -/

private def invariantFreeTA : TimedAutomaton (Fin 3) Unit (Fin 1) where
  init := [0]
  inv _ := .tt
  edges :=
    [ { src := 0, act := (), guard := .atom 0 .ge 2, resets := {0}, dst := 1 }
    , { src := 1, act := (), guard := .and (.atom 0 .ge 1) (.atom 0 .lt 2),
        resets := ∅, dst := 2 } ]

example : invariantFreeTA.ReachableLoc 2 := by decide

/-! ### 5. Non-downward-closed interval invariant (`1 ≤ x ∧ x ≤ 2`) -/

private def nonMonotoneInvTA : TimedAutomaton (Fin 5) Unit (Fin 1) where
  init := [0]
  inv
    | 1 => .and (.atom 0 .ge 1) (.atom 0 .le 2)
    | 4 => .and (.atom 0 .ge 1) (.atom 0 .le 2)
    | _ => .tt
  edges :=
    [ { src := 0, act := (), guard := .atom 0 .eq 1, resets := ∅, dst := 1 }
    , { src := 1, act := (), guard := .atom 0 .eq 2, resets := ∅, dst := 2 }
    , { src := 1, act := (), guard := .atom 0 .gt 2, resets := ∅, dst := 3 }
    , { src := 0, act := (), guard := .atom 0 .eq 0, resets := ∅, dst := 4 } ]

example : nonMonotoneInvTA.ReachableLoc 1 := by decide

example : nonMonotoneInvTA.ReachableLoc 2 := by decide

example : ¬ nonMonotoneInvTA.ReachableLoc 3 := by decide

example : ¬ nonMonotoneInvTA.ReachableLoc 4 := by decide

/-! ### 6. Time-abstract bisimulation and worklist BFS client checks -/

example :
    Cslib.LTS.IsBisimulation
      fractionalOrderTA.toAbstractLTS
      fractionalOrderTA.toAbstractLTS
      (ConfigRegionEquiv fractionalOrderTA.maxConst) :=
  fractionalOrderTA.configRegionEquiv_isBisimulation fractionalOrderTA.boundedBy_maxConst

example :
    2 ∈ Cslib.Reachability.worklistBFS
      (fun n : Fin 3 => if n = 0 then [1] else if n = 1 then [2] else []) 3 [0] [0] := by
  decide

end CslibFrontierTests.Computability.Automata.Timed
