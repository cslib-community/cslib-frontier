/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- Kernel evaluation needs the bodies of the packed decoder and coefficient compiler.
import all CslibFrontier.Computability.PCP.WrappedDeBruijnVertexTerms
import all CslibFrontier.Computability.PCP.WrappedDeBruijnColoring
import all CslibFrontier.Computability.PCP.WrappedDeBruijn
import all CslibFrontier.Computability.PCP.TernaryPredicateTable
import all CslibFrontier.Computability.PCP.BinaryTernaryConstraint
import all CslibFrontier.Computability.PolyTime.BinaryFieldAddressTerms
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import all CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation

/-! Check vertex terms over GF(4) on both layers of the two-layer clock. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijnVertexTerms

open Cslib Cslib.PCP Cslib.BinaryField

private def accepts (layer : ℕ) (payload : List Bool) (colors : Fin 3 → ℕ) : Bool :=
  !(layer == 1 && payload == [true] && colors 1 == 1 && colors 2 == 0)

private def evalSlice (layer : ℕ) (bit : Bool) (oneSlot : ℕ) : List Bool :=
  let packed := wrappedDeBruijnVertexWord [true] layer [bit]
  let terms := wrappedDeBruijnVertexTerms [true] [true, true] 1 [[], [true]] packed accepts
  evalPolynomialWords (powerMulTable [true, true, true]) terms
    ((List.range 18).map fun i => if i == oneSlot then [true] else [])

-- At layer one and payload one, slots 17 and 13 hold the zero and one successors.
-- Giving color one to the first successor rejects, while giving it to the second accepts.
example : evalSlice 1 true 17 = [true, false] ∧ evalSlice 1 true 13 = [false, false] := by
  decide +kernel

-- With the same colors in successor order, changing either the layer or payload accepts.
example : evalSlice 0 true 15 = [false, false] ∧ evalSlice 1 false 5 = [false, false] := by
  decide +kernel

end CslibFrontierTests.PCPWrappedDeBruijnVertexTerms
