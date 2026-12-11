/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- The regression unfolds the reader's addresses, the polynomial fold, and the comparison.
import all CslibFrontier.Computability.PCP.AffineLabelReads
import all CslibFrontier.Computability.PCP.AffineWordComparison
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial

/-! A checked accepting and rejecting affine comparison on function oracles. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPAffineWordComparison

open Cslib PCP BinaryField

private def input : AffineWordComparison where
  modulusTail := [true, true]
  table := powerMulTable [true, true, true]
  slots := [⟨[true], [true]⟩]
  terms := [⟨[true], [0]⟩, ⟨[true], [1]⟩]
  point := [false, true]

private def reply (corrupt : Bool) (request : Bool × List Bool) : List Bool :=
  if request.1 then
    if request.2 = [true, true] then [true, true, true] else []
  else if request.2 = [false, true] ∧ corrupt = false then [true] else []

-- The label at X + 1 is returned with an extra bit. Its sum with the point X is 1.
-- The comparison accepts a short encoding of 1 and rejects the zero reply.
example (corrupt : Bool) :
    (input.check true false).run (fun request => pure (reply corrupt request)) =
      pure !corrupt := by
  simp only [AffineWordComparison.check, ProbOracleComp.run_bind, run_readAffineLabels, pure_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
  cases corrupt <;> rfl

end CslibFrontierTests.PCPAffineWordComparison
