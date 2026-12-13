/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MarkovChain.CoverTime

/-!
# Tests for Cover Time and Commute Time

Concrete random-walk commute-time, cover-time, and visit-time evaluations on complete graphs
`K₂ = completeGraph (Fin 2)` and `K₃ = completeGraph (Fin 3)`.
-/

namespace CslibFrontierTests.Probability.MarkovChain.CoverTime

open Cslib.Probability Cslib.Probability.MarkovChain Finset
open scoped ENNReal

/-- On `K₂` (`completeGraph (Fin 2)`), `edgeFinset` has cardinality `1`, so both the commute time
between `0` and `1` and the cover time from `0` are bounded by `2`. -/
example :
    commuteTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) 0 1 ≤ 2 ∧
      coverTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) 0 ≤ 2 := by
  have hconn : (SimpleGraph.completeGraph (Fin 2)).Connected :=
    SimpleGraph.connected_top
  have hedge : #(SimpleGraph.completeGraph (Fin 2)).edgeFinset = 1 := by decide
  refine ⟨?_, ?_⟩
  · have h := commuteTime_randomWalk_le_of_adj hconn (u := (0 : Fin 2)) (v := 1) (by decide)
    rw [hedge] at h
    simpa using h
  · have h := coverTime_randomWalk_le hconn (0 : Fin 2)
    rw [hedge] at h
    simpa using h

/-- On `K₃` (`completeGraph (Fin 3)`), `edgeFinset` has cardinality `3`, so the commute time
between `0` and `1` is at most `6`, the cover time from `0` is at most `12`, and Markov's
inequality bounds `5 * coverSurvival (randomWalk K₃) 4 0 ≤ 12`. -/
example :
    commuteTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 1 ≤ 6 ∧
      coverTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 ≤ 12 ∧
      5 * coverSurvival (randomWalk (SimpleGraph.completeGraph (Fin 3))) 4 0 ≤ 12 := by
  have hconn : (SimpleGraph.completeGraph (Fin 3)).Connected :=
    SimpleGraph.connected_top
  have hedge : #(SimpleGraph.completeGraph (Fin 3)).edgeFinset = 3 := by decide
  have hcomm : commuteTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 1 ≤ 6 := by
    have h := commuteTime_randomWalk_le_of_adj hconn (u := (0 : Fin 3)) (v := 1) (by decide)
    rw [hedge] at h
    simpa using h.trans (by norm_num : (2 : ℝ≥0∞) * (3 : ℕ) ≤ 6)
  have hcov : coverTime (randomWalk (SimpleGraph.completeGraph (Fin 3))) 0 ≤ 12 := by
    have h := coverTime_randomWalk_le hconn (0 : Fin 3)
    rw [hedge, Fintype.card_fin] at h
    simpa using h.trans (by norm_num : (2 : ℝ≥0∞) * (3 : ℕ) * (2 : ℕ) ≤ 12)
  refine ⟨hcomm, hcov, ?_⟩
  have hsurv := (mul_coverSurvival_le_coverTime
    (P := randomWalk (SimpleGraph.completeGraph (Fin 3))) 4 0).trans hcov
  rw [show ((4 : ℕ) : ℝ≥0∞) + 1 = 5 by norm_num] at hsurv
  exact hsurv

/-- Concrete boundary identities for `visitTime` on `K₂`: visiting `∅` or `{0}` from `0` takes
time `0`, and inserting the starting state `0` does not change `visitTime`. -/
example :
    visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) ∅ 0 = 0 ∧
      visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) {0} 0 = 0 ∧
      visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) {0, 1} 0 =
        visitTime (randomWalk (SimpleGraph.completeGraph (Fin 2))) {1} 0 :=
  ⟨visitTime_empty (P := randomWalk (SimpleGraph.completeGraph (Fin 2))) 0,
    visitTime_singleton_self (P := randomWalk (SimpleGraph.completeGraph (Fin 2))) 0,
    visitTime_insert_self (P := randomWalk (SimpleGraph.completeGraph (Fin 2))) {1} 0⟩

end CslibFrontierTests.Probability.MarkovChain.CoverTime
