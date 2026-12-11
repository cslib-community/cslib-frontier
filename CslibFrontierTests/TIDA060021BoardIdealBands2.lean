/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021BoardCore

/-! # TIDA-060021 flattened board (ideal source at J4): gain-band Sturm checks (bands 12–23)

Nonnegativity Sturm checks for bands 12–23 of `idealBands`, split into small kernel evaluations so
that each check releases its kernel reduction cache immediately.
-/

namespace CslibFrontierTests.TIDA060021Board

private theorem ideal_bands_nonneg_2_a :
    (((idealBands.drop 12).take 12).take 3).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

private theorem ideal_bands_nonneg_2_b :
    ((((idealBands.drop 12).take 12).drop 3).take 3).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

private theorem ideal_bands_nonneg_2_c :
    ((((idealBands.drop 12).take 12).drop 6).take 3).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

private theorem ideal_bands_nonneg_2_d :
    (((idealBands.drop 12).take 12).drop 9).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

/-- Nonnegativity Sturm checks for bands 12–23 of `idealBands`. -/
public theorem ideal_bands_nonneg_2 :
    ((idealBands.drop 12).take 12).all (bandNonnegOk idealGainNum idealGainDen) = true :=
  list_all_of_four_triples ideal_bands_nonneg_2_a ideal_bands_nonneg_2_b
    ideal_bands_nonneg_2_c ideal_bands_nonneg_2_d

end CslibFrontierTests.TIDA060021Board
