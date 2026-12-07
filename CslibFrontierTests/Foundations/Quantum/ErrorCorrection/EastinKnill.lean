/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.ErrorCorrection.EastinKnill

/-!
# Client Witnesses for `EastinKnill`

Concrete finite-dimensional witnesses exercising `trivialLogicalSubgroup`,
`connectedTransversalSet`, and related Eastin-Knill definitions and
helper properties.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.ErrorCorrection.EastinKnill

open Cslib.Quantum.ErrorCorrection Matrix

/-- `trivialLogicalSubgroup` on a 1-dim qubit code projector contains 1. -/
theorem trivialLogicalSubgroup_contains_one :
    (1 : unitaryGroup (Fin 2) ℂ) ∈
      trivialLogicalSubgroup
        (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) :=
  (trivialLogicalSubgroup _).one_mem

end CslibFrontierTests.Foundations.Quantum.ErrorCorrection.EastinKnill
