/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint

/-!
# Encoding word-equality tests for `NormalizePoint.Args`

Checks that the `enc_structure` migration of `NormalizePoint.Args` preserves the exact
right-nested `encProd` word layout of the former `ℕ × List ℕ` tuple encoding.
-/

public section

namespace CslibFrontierTests.NormalizePointArgs

open Turing.MultiTapeTM Turing.MultiTapePTM.BlockComputation.NormalizePoint

example (a : Args) :
    encArgs a = encProd encNat (encList encNat) (a.modulus, a.point) :=
  rfl

end CslibFrontierTests.NormalizePointArgs
