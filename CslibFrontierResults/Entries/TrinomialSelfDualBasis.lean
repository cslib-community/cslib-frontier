/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.TrinomialSelfDualBasis

/-!
# Collected results: explicit self-dual normal basis for `Cslib.TrinomialField`

Registers the independent explicit closed-form self-dual normal basis construction for
`Cslib.TrinomialField t` (`original := true`, `sources := []`).

## References

* [F. Arnault, E. J. Pickett, S. Vinatier,
  *Construction of self-dual normal bases and their complexity*,
  Theorem 1 and Sections 1.2-1.3][ArnaultPickettVinatier2012]
* [A. Lempel, M. J. Weinberger,
  *Self-Complementary Normal Bases in Finite Fields*][LempelWeinberger1988]
* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "trinomial-field-explicit-self-dual-normal-basis" where
  title := "Explicit closed-form self-dual normal basis for binary cyclotomic trinomial fields"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [
    Cslib.TrinomialField.isSelfDualNormalElem_selfDualNormalGen,
    Cslib.TrinomialField.isSelfDualBasis_selfDualNormalBasis,
    Cslib.TrinomialField.val_equivFin_selfDualNormalGen
  ]
  corollaries := [
    Cslib.TrinomialField.selfDualNormalGenCode_lt
  ]
  review := .recorded
  reviewNote := "Independent library-original construction (original := true, sources := []); no \
    specific numbered theorem endpoint in ArnaultPickettVinatier2012 or LempelWeinberger1988 is \
    claimed. Awaiting separate-context non-author review (not human review)."
  scope := "Explicit closed-form self-dual normal generator selfDualNormalGen t = α^(3^t) + \
    ∑ s < t, (α^(3^t - 3^s) + α^(3^t + 3^s)) for every binary cyclotomic trinomial field \
    TrinomialField t = AdjoinRoot (X^(2*3^t) + X^(3^t) + 1) of degree 2 * 3^t over ZMod 2, \
    together with its sparse (2*t + 1)-bit power-basis coordinate code selfDualNormalGenCode t \
    under equivFin t. Independent construction with no claimed endpoint in \
    ArnaultPickettVinatier2012 or LempelWeinberger1988."
