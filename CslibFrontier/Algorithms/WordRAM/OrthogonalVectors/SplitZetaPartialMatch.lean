/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.OVYates
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Program

/-!
# Canonical Partial Match, `OV` Dimension-Doubling Bridge, and Native Split-Zeta Word-RAM Solvers

Umbrella module re-exporting the canonical batch wildcard `PartialMatch` decision and per-query
counting problems, the `2 * pmDataDim I`-coordinate `MultiTapeTM` reduction `pmToOV` into
`Cslib.Complexity.OV` (running in time and output-inclusive space
`O(|encPartialMatchInstance I| + (|db| + |queries| + 1) * (pmDataDim I + 1) ^ e)` for some `e : ℕ`,
hence quasilinear when `pmDataDim I = polylog N`), and the width-blind deterministic
`Basis.standard` Word-RAM solvers for `#OV` and `#PartialMatch`:

* `CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic`:
  wildcard alphabet (`WildcardSym`), `PartialMatchInstance`, `PartialMatch`, `sharpPartialMatch`,
  `sharpOV`, the `pmToOV` embedding definitions, flat Word-RAM encodings (`encodeFlat`,
  `encodeAutoFlat`, `encodeOVFlat`), and width envelopes.
* `CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.OVYates`:
  native `Basis.standard` Word-RAM `#OV` solver (`exists_sharpOV_zeta_program`) reusing the
  binary Yates butterfly from `CslibFrontier.Algorithms.WordRAM.Yates` and its quantitative
  subquadratic bound (`sharpOV_zeta_time_le_rpow`).
* `CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Program`:
  `pmToOV` exactness and streaming `MultiTapeTM` complexity (`sharpPartialMatch_eq_sharpOV_pmToOV`,
  `exists_computableInO_pmToOV`), native `Basis.standard` Word-RAM split-ternary-zeta
  `#PartialMatch` solvers (`exists_sharpPartialMatch_splitZeta_program`,
  `exists_sharpPartialMatch_subquad_program`), and the quantitative subquadratic bounds
  (`splitZeta_optimal_time_le_rpow`, `splitZeta_exponent_lt_two`), built atop the private internal
  modules `Radix`, `TernaryYates`, and `QueryExpand`.

## Main definitions

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.WildcardSym`, `encWildcardSym`,
  `encWildcardQueries`: ternary query alphabet `{0, 1, ⋆}` and its 2-bit framed encodings.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.MatchesWildcard`: coordinatewise wildcard matching
  on potentially ragged `List Bool` and `List WildcardSym` inputs.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance`, `encPartialMatchInstance`,
  `PartialMatch`, `sharpPartialMatch`, `sharpOV`: canonical decision and per-query counting
  formulations.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.pmDataDim`, `pmEffectiveDim`, `pmEmbedPoint`,
  `pmEmbedQuery`, `pmToOV`: dimension-doubling reduction from `PartialMatch` to `OV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.encodeFlat`,
  `PartialMatchInstance.wordBound`, `PartialMatchInstance.FitsWidth`: flat Word-RAM layout and
  word-size admissibility parameterized by an external split threshold `splitDim : ℕ`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.optimalSplitDim`,
  `PartialMatchInstance.encodeAutoFlat`, `PartialMatchInstance.autoWordBound`,
  `PartialMatchInstance.AutoFitsWidth`: autonomous split selection `min d ⌊log_3 (max 1 q)⌋` and
  its flat Word-RAM layout.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.encodeOVFlat`, `ovZetaWordBound`, `OVFitsWidth`:
  flat Word-RAM layout and word-size admissibility for `#OV`.

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.orthogonal_pmEmbed_iff`,
  `sharpPartialMatch_eq_sharpOV_pmToOV`, `pmToOV_mem_OV_iff`, `dim_pmToOV_le`: exactness and
  dimension bound of `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_computableInO_pmToOV`: streaming
  `MultiTapeTM` (`ComputableInOWithOutput`) time and output-inclusive space bound
  `O(|encPartialMatchInstance I| + (|db| + |queries| + 1) * (pmDataDim I + 1) ^ e)` for `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.inputFits`,
  `PartialMatchInstance.autoInputFits`, `ovInputFits`: `FitsWidth` implies `InputFits`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_splitZeta_program`:
  width-blind deterministic `Program .standard` computing `sharpPartialMatch` on `encodeFlat`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_subquad_program`:
  autonomous width-blind deterministic `Program .standard` computing `sharpPartialMatch` on
  `encodeAutoFlat` with on-chip optimal split selection.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_optimal_time_le_rpow`,
  `splitZeta_exponent_lt_two`: explicit `O((d + 2) · N ^ max 1 (1 + c - log_3 2))` subquadratic
  bound for `c < log_3 6`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpOV_zeta_program`,
  `sharpOV_zeta_time_le_rpow`: width-blind deterministic `Program .standard` computing `sharpOV`
  in `O(n(d + 1) + (d + 1) 2^d + q(d + 1))` instructions, subquadratic for `c < 2`.

## Implementation notes

* The internal realization modules (`Radix`, `TernaryYates`, `QueryExpand`) live in the
  `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal` namespace and are imported privately so
  only the clean mathematical interface and top-level Word-RAM solver theorems are re-exported
  here.
* All multi-conjunct Word-RAM safety invariants and the ternary pass invariant `MatchesSplitPass`
  are modeled as `Prop`-valued `structure`s with named fields.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
* [R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its
  implications*][Williams2005]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/
