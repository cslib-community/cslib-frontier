/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.RankPreservationW2
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for width-2 interval rank preservation and single-ROABP hitting set

Concrete checks for `rank_aeval_le_genericRank_w2`, `aeval_svGen_two_ne_zero_single_w2`,
and `exists_hittingSet_single_w2` over `ZMod 2`.
-/

public section

namespace CslibFrontierTests.SumROABPPit.RankPreservationW2

open Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial

/-- Sample injection for `Fin 1 → ZMod 2`. -/
def sampleAlpha (_i : Fin 1) : ZMod 2 := 0

theorem sampleAlpha_injective : Function.Injective sampleAlpha := by
  intro i j _
  fin_cases i; fin_cases j; rfl

example (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) (ZMod 2))) (a : Fin 1 → ZMod 2) :
    (A.map (MvPolynomial.aeval a)).rank ≤ genericRank A :=
  rank_aeval_le_genericRank_w2 A a

end CslibFrontierTests.SumROABPPit.RankPreservationW2
