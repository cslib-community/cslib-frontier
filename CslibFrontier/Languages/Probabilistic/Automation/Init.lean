/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `ro_simps`

Declares the simp set `ro_simps` in a file of its own because a simp attribute cannot be applied in
the file that declares it. `CslibFrontier.Languages.Probabilistic.Automation` populates `ro_simps`
and registers the companion `scoped grind` rules covering `Pr[e]` notation, `IdenticalUntilBad`,
`RandomOracle`, and `RandomPermutation`.

## Main definitions

* `ro_simps`: normalizes probability notation (`Pr[e]`, `Pr[μ, s]`), random-oracle cache and
  memoization steps, identical-until-bad flag combinators, and bidirectional random-permutation
  queries and caches without colliding with `pmf_norm` or `runWith_norm`.
-/

public meta section

/-- The simp set `ro_simps` normalizes `Pr[e]` / `Pr[μ, s]` probability notation,
`IdenticalUntilBad` flag combinators, `RandomOracle` cache/memoization lookups and completions, and
`RandomPermutation` bidirectional queries, caches, and fresh-answer sets, complementing `pmf_norm`
and `runWith_norm` without overlapping or looping with them. -/
register_simp_attr ro_simps

end
