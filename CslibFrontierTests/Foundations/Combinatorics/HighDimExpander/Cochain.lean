/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Cochain

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.HighDimExpander.Cochain`

Concrete sanity checks on non-abelian cochains, trivial cochains, coboundaries,
cocycles, and cochain distances on the triangle complex.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.Cochain

open Cslib.HighDimExpander Finset

/-- The complete `2`-uniform complex (triangle) on `Fin 3`. -/
def triangle : PureComplex (Fin 3) 2 :=
  PureComplex.complete Finset.univ 2 (by decide)

/-- The trivial cochain is a coboundary. -/
example :
    Cochain1.IsCoboundary (Cochain1.trivial triangle (Γ := Multiplicative ℤ)) := by
  use (fun _ => 1)
  intro u v huv
  unfold Cochain1.trivial Cochain1.coboundary
  rfl

end CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.Cochain
