/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.SlepianWolf

/-!
# Collected results: two-source Slepian-Wolf coding region

Registers the two-source Slepian-Wolf coding theorem and closed rate-region characterization for
correlated i.i.d. finite sources (`original := true`, `sources := []`). The statement and
random-binning / Fano-converse proof follow the classical distributed source coding literature
(SlepianWolf1973, Cover1975, CoverThomas2006); the scope credits the literature and records the
exact `PMF`, conditional-entropy, and `EReal`-limsup conventions of this library.
-/

register_result "slepian-wolf-coding-region" where
  title := "Two-source Slepian-Wolf coding region for correlated i.i.d. finite sources"
  topic := "probability"
  original := true
  sources := []
  theorems := [
    Cslib.Probability.Coding.slepianWolfAchievable_iff,
    Cslib.Probability.Coding.slepianWolfAchievableRegion_eq
  ]
  corollaries := [
    Cslib.Probability.Coding.exists_binning_code,
    Cslib.Probability.Coding.SlepianWolfAchievable.mem_slepianWolfRegion,
    Cslib.Probability.Coding.slepianWolfAchievable_of_strict,
    Cslib.Probability.Coding.isClosed_slepianWolfAchievableRegion,
    Cslib.Probability.Coding.slepianWolfAchievable_map_graph_iff,
    Cslib.Probability.Coding.slepianWolfAchievable_identicalFairBits_iff,
    Cslib.Probability.Coding.slepianWolfAchievable_independentFairBits_iff
  ]
  review := .recorded
  scope := "Library-original statement over Cslib.Probability.PMF and Cslib.Probability.Coding. \
    Correlated i.i.d. draws from a joint distribution p : PMF (α × β) on finite types \
    (nonempty via p.support_nonempty), with deterministic separate encoders into Fin (M n) and \
    Fin (N n) of positive message counts and a joint decoder reconstructing both length-n blocks. \
    All entropies and coding rates are in base-2 bits, with H(Y | X) = conditionalEntropy p and \
    H(X | Y) = conditionalEntropy (p.map Prod.swap) matching Frontier's (observation, hidden) \
    convention. Achievability uses extended-real limsups of (1/n) log₂ (M n) and (1/n) log₂ (N n) \
    so unbounded message-count sequences and negative rates cannot produce degenerate bounds, \
    together with average pair error tending to 0. Diagonalization from strict-slack random \
    binning makes slepianWolfAchievableRegion p directly closed and equal to slepianWolfRegion p \
    without a closure wrapper. Literature credit: the two-source distributed coding theorem \
    originates in SlepianWolf1973, the random-binning achievability argument follows Cover1975, \
    and the textbook presentation follows CoverThomas2006, Section 15.4."
