/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `game_norm`

Declares the simp set `game_norm` in a file of its own because a simp attribute cannot be applied
in the file that declares it. `CslibFrontier.Crypto.Game.Automation` populates `game_norm` and
registers the companion `scoped grind` rules for `Game`, `CloseTo`, and `Negligible`.

## Main definitions

* `game_norm`: simplifies `Game.advantage`, `Game.succProbability`, `Game.failProbability`,
  `Game.Indistinguishable`, `Game.IndistinguishableWithError`, `CloseTo`, and `Negligible`
  expressions into confluent normal forms.
-/

public meta section

/-- The simp set `game_norm` normalizes security-game expressions (`Game.advantage`,
`Game.succProbability`, `Game.failProbability`, `Game.Indistinguishable`,
`Game.IndistinguishableWithError`, `CloseTo`, and `Negligible`) via confluent, strictly simplifying
rules: self-advantage to `0`, comparison against `PMF.pure false` / `PMF.pure true`, `Bool.not`
complementation, complementary probability sums, and reflexive closeness and negligibility. -/
register_simp_attr game_norm

end
