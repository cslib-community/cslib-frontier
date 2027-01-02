/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Defs
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Diagonal
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Hierarchy

/-!
# Native `i.o.` time hierarchy theorem with `n + α(n)` advice via local `Missing-String`

This module re-exports a dyadic variant of the advice hierarchy of [Vyas and
Williams][VyasWilliams2023], Theorem 1, on the native `MultiTapeTM` model.

* `AdviceTime.Defs`: input-first advice encoding `Cslib.Complexity.encWithAdvice`, exact-length
  advice class `Cslib.Complexity.DTIMEWithAdvice`, advice-ignoring and zero-advice inclusions, and
  candidate-evaluation primitives `AdviceTime.decodePaddedDesc`, `AdviceTime.universalAccepts`, and
  `AdviceTime.candEval`.
* `AdviceTime.Round`: internal dyadic greedy minority-bit round machine, single-candidate universal
  simulation, and geometric-sum native `MultiTapeTM` block-run complexity.
* `AdviceTime.Diagonal`: dyadic-block local `Missing-String` diagonal
  `Cslib.Complexity.adviceTimeDiagonal`, its equational interface, and its native `MultiTapeTM`
  complexity upper bound.
* `AdviceTime.Hierarchy`: infinitely-often diagonalization and the `i.o.` time hierarchy theorem
  with `n + α(n)` advice.

## Scope note

The construction needs `dyadicBlockExp (α n) (β n) ≤ n` for all sufficiently large `n`.
At any length where this fails, the block has more than `2 ^ n` positions, so the diagonal
returns `false` on every input of that length. For example, `α n = 2 ^ (n - 1)` forces the
exponent above `n` for every positive `n`, regardless of `β`. The full unrelativized version
of Theorem 1 remains open here.
Input-first `encWithAdvice` matches a separate advice-tape model in the standard regime `n ≤ t n`.
The native `MultiTapeTM` universal interpreter charges an explicit absolute polynomial factor
`(β n + 1) ^ k` in description length and `(α n + β n + 2) ^ k` in per-candidate bit-width.

## Main definitions

* `Cslib.Complexity.encWithAdvice`: input encoding pairing `x` with `advice x.length`.
* `Cslib.Complexity.DTIMEWithAdvice`: deterministic time `t(n)` with `length(n)` bits of advice.
* `Cslib.Complexity.adviceTimeDiagonal`: dyadic-block local `Missing-String` diagonal function.

## Main results

* `Cslib.Complexity.DTIME_subset_DTIMEWithAdvice`,
  `Cslib.Complexity.DTIMEWithAdvice_zero_eq_DTIME`: basic `DTIMEWithAdvice` properties.
* `Cslib.Complexity.exists_adviceTimeDiagonal_mem_DTIME`: native `MultiTapeTM` upper bound.
* `Cslib.Complexity.adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice`: `i.o.` separation.
* `Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`: dyadic `i.o.`
  time hierarchy with `n + α(n)` advice.

## References

* [N. Vyas, R. R. Williams, *On Oracles and Algorithmic Methods for Proving Lower Bounds*,
  ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26][VyasWilliams2023]
-/
