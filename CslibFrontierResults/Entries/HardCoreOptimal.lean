/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.HardCore.Optimal

/-! # Collected results: Holenstein's hard-core lemma with optimal density -/

register_result "holenstein-hard-core-optimal-density" where
  title := "Hardness δ/2 against circuits gives a hard-core set and measure of density δ"
  topic := "average-case complexity"
  sources := [
    { paper := Holenstein2005, theorem := "Lemma 2.1",
      locator := "Section 2.1, with Section 2.1.1, Lemma 2.2 (choosing a set according to a \
        measure); author PDF Holens05.pdf" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_isHardCoreSet_optimal,
    Cslib.Circuits.Boolean.exists_isHardCoreSet_optimal_of_le,
    Cslib.Circuits.Boolean.exists_isHardCoreMeasure_optimal,
    Cslib.Circuits.Boolean.exists_isHardCoreMeasure_optimal_of_le
  ]
  review := .recorded
  scope := "Nonuniform De Morgan circuits on n input bits, sizes counted by \
    Cslib.Circuits.complexity (AND, OR, NOT and constant gates); the hard-core measure and set \
    are only shown to exist. Hardness and agreement are fractions of all 2^n inputs, and a \
    hard-core measure has weights in [0, 1] and mass at least δ 2^n, for the same function f. \
    For 0 < δ ≤ 1, ε > 0 and any k with 4 ε² δ² k ≥ 1: if every function of complexity at most \
    k s + 2 + 2 k (k + 2) agrees with f on at most a 1 - δ/2 fraction of the inputs, then f has \
    a hard-core measure of density δ against size s on whose mass every function of complexity \
    at most s agrees with f on at most a 1/2 + ε fraction (the _of_le forms start from hardness \
    at a given size S ≥ 2 + 2 k (k + 2)). The only assumption is this hardness. The set forms \
    (δ < 1) round the measure (Lemma 2.2) under the counting condition \
    (C + 1) exp(-2 (γ δ (1 - δ))² 2^n) < 1 for the number C of functions of complexity at most s, \
    and give a set of at least δ 2^n inputs with advantage ε + 2 γ. Deviations: the size loss \
    s ↦ k s + 2 + 2 k (k + 2) is this library's explicit bound, independent of n, and the \
    source's own parameters are not reproduced; advantage is the agreement bound 1/2 + ε of \
    IsHardCoreMeasure; the set forms add 2 γ to the advantage and need the counting condition. \
    The proof is a min-max argument over orderings of the inputs followed by sampled thresholds \
    of a clamped linear response. IsHardCoreMeasure.mul_le_card_ne shows the density is optimal \
    up to the advantage."
