/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021BoardCore

/-! # TIDA-060021 flattened board (ideal source at J4): gain-band Sturm checks (bands 24–35)

Nonnegativity Sturm checks for bands 24–35 of `idealBands`, split into small kernel evaluations so
that each check releases its kernel reduction cache immediately.
-/

namespace CslibFrontierTests.TIDA060021Board

private theorem ideal_bands_nonneg_3_a :
    ((idealBands.drop 24).take 3).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

private theorem ideal_bands_nonneg_3_b :
    (((idealBands.drop 24).drop 3).take 3).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

private theorem ideal_bands_nonneg_3_c :
    (((idealBands.drop 24).drop 6).take 3).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

private theorem ideal_bands_nonneg_3_d :
    ((idealBands.drop 24).drop 9).all
      (bandNonnegOk idealGainNum idealGainDen) = true := by
  decide +kernel

/-- Nonnegativity Sturm checks for bands 24–35 of `idealBands`. -/
public theorem ideal_bands_nonneg_3 :
    (idealBands.drop 24).all (bandNonnegOk idealGainNum idealGainDen) = true :=
  list_all_of_four_triples ideal_bands_nonneg_3_a ideal_bands_nonneg_3_b
    ideal_bands_nonneg_3_c ideal_bands_nonneg_3_d

end CslibFrontierTests.TIDA060021Board
