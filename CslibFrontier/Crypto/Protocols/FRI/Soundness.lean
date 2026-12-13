/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.Weights
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.RoundByRound
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.Composition

/-!
# Smooth FRI Round-by-Round Soundness, Summed IOP Soundness, and BCS ROM Composition

Umbrella module re-exporting the smooth multi-round `l⁽ⁱ⁾ = 2 ^ stepLog i ≥ 2` FRI soundness
development for `Cslib.Crypto.Protocols.FRI.friSmoothIOP` (including fixed 2-to-1 schedules via
`Cslib.Crypto.Protocols.FRI.FRISmoothParams.binary`; [BenSassonBentovHoreshRiabzev2018];
[BenSassonCarmonIshaiKoppartySaraf2020]; [BenSassonChiesaSpooner2016]; [ChiesaYogev2024]).

## Submodule layout

* `CslibFrontier.Crypto.Protocols.FRI.Soundness.Weights`: smooth domain/dimension scaling helpers,
  transcript prefix accessors, target words, pushed-forward integer fiber weights, weight bounds,
  filtered weighted-agreement monotonicity, and exact starting-point counting
  (`card_filter_friSmoothPrefixPasses_eq`, `card_filter_friSmoothFinalPasses_le`).
* `CslibFrontier.Crypto.Protocols.FRI.Soundness.RoundByRound`: round-by-round doomed/good-step
  predicates, per-round/summed/uniform escape error budgets, `friSmoothCommitGame`, polymorphic
  weighted curve proximity-gap and escape contracts (`WeightedCurveGapPerRound`,
  `WeightedCurveGapBound`, `WeightedCurveEscapePerRound`, `UniqueCurveGapHypothesis`), the
  unconditional round-by-round invariant (`friSmoothIOP_rbrSound`) and query-round escape bound
  (`friSmoothQueryRound_escape_le`), and conditional commit-round escape reductions.
* `CslibFrontier.Crypto.Protocols.FRI.Soundness.Composition`: multi-round commit-phase union
  bounds, summed interactive IOP soundness, adaptive two-channel BCS random-oracle composition
  steps, and the unsigned little-endian `ZMod` symbol codec (`encZMod`, `decZMod`).

## Implementation notes

Downstream callers (`BatchSoundness`, `JohnsonSoundness`, and tests) import this umbrella module,
while focused developments needing only the combinatorial fiber weights or per-round escape bounds
can import the corresponding submodule directly.
-/
