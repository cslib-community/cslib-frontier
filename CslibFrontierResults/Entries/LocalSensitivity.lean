/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.LocalSensitivity

/-!
# Collected results: local sensitivity, Propose-Test-Release, and stability-based mechanisms
-/

register_result "vadhan2016-local-sensitivity-and-stability" where
  title := "Local sensitivity lower bound, Propose-Test-Release, releasing stable values, and \
    stability-based mode"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 3 Proposition 3.1, Section 3.2 Proposition 3.2, and Section 3.3 \
        Propositions 3.3–3.4",
      locator := "August 9, 2016 tutorial manuscript, §§3, 3.2–3.3, printed pp. 21–24 \
        (PDF pp. 22–25)" }
  ]
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.localSensitivity_pair_lower_bound,
    Cslib.Privacy.DifferentiallyPrivate.localSensitivity_lower_bound,
    Cslib.Privacy.differentiallyPrivate_proposeTestRelease,
    Cslib.Privacy.differentiallyPrivate_stableValueMechanism,
    Cslib.Privacy.exists_differentiallyPrivate_mode
  ]
  corollaries := [
    Cslib.Privacy.proposeTestRelease_toOuterMeasure_none_le,
    Cslib.Privacy.stableValueMechanism_toOuterMeasure_some_ge,
    Cslib.Privacy.stableValueMechanism_mode_accuracy
  ]
  review := .recorded
  scope := "Discrete PMF mechanisms under HammingAdjacent (with arbitrary dataset/adjacency types \
    for Proposition 3.1). Proposition 3.1 proves the sharper (exp ε + δ) / (1 + exp ε) bound \
    (which for 0 ≤ ε equals (1 + exp (-ε) · δ) / (1 + exp (-ε)) ≤ (1 + δ) / (1 + exp (-ε))). \
    Propositions 3.2–3.4 use discreteLaplace noise and ℕ∞-valued Hamming distance hammingDistSet \
    so empty bad sets (globally bounded sensitivity or constant queries) bypass abort cleanly; \
    Propositions 3.2–3.4 require ε > 0, δ > 0 (and β > 0 for PTR) rather than the manuscript's \
    informal ≥ 0, and work over arbitrary (possibly infinite) data universes X."
