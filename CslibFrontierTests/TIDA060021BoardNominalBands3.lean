/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021BoardCore

/-! # TIDA-060021 flattened board (`50 Ω` generator): gain-band Sturm checks (bands 24–35)

Nonnegativity Sturm checks for bands 24–35 of `boardBands`, split into small kernel evaluations so
that each check releases its kernel reduction cache immediately.
-/

namespace CslibFrontierTests.TIDA060021Board

private theorem board_bands_nonneg_3_a :
    ((boardBands.drop 24).take 3).all
      (bandNonnegOk boardGainNum boardGainDen) = true := by
  decide +kernel

private theorem board_bands_nonneg_3_b :
    (((boardBands.drop 24).drop 3).take 3).all
      (bandNonnegOk boardGainNum boardGainDen) = true := by
  decide +kernel

private theorem board_bands_nonneg_3_c :
    (((boardBands.drop 24).drop 6).take 3).all
      (bandNonnegOk boardGainNum boardGainDen) = true := by
  decide +kernel

private theorem board_bands_nonneg_3_d :
    ((boardBands.drop 24).drop 9).all
      (bandNonnegOk boardGainNum boardGainDen) = true := by
  decide +kernel

/-- Nonnegativity Sturm checks for bands 24–35 of `boardBands`. -/
public theorem board_bands_nonneg_3 :
    (boardBands.drop 24).all (bandNonnegOk boardGainNum boardGainDen) = true :=
  list_all_of_four_triples board_bands_nonneg_3_a board_bands_nonneg_3_b
    board_bands_nonneg_3_c board_bands_nonneg_3_d

end CslibFrontierTests.TIDA060021Board
