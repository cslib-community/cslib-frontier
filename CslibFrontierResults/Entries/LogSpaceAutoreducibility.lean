/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility.Transfer

/-!
# Collected results: local logspace self-reducibility transfer
-/

open Cslib.Complexity in
register_result "glasser-local-self-reducibility-transfer" where
  title := "Glaßer–Nguyen–Reitwießner–Selman–Witek: transfer of local logspace \
    self-reducibility to logspace autoreducibility"
  topic := "structural complexity"
  sources := [
    { paper := GlasserNguyenReitwiessnerSelmanWitek2013,
      theorem := "Lemma 3.3 (transfer of local logspace self-reducibility to \
        logspace autoreducibility)",
      locator := "ECCC TR13-047 (18 March 2013), Lemma 3.3, pp. 6–7" }
  ]
  theorems := [
    LogSpaceTruthTableSelfReducible.logSpaceTruthTableAutoreducible_of_reducible,
    LogSpaceKTruthTableSelfReducible.logSpaceKTruthTableAutoreducible_of_reducible,
    LogSpaceDTTSelfReducible.logSpaceDTTAutoreducible_of_reducible,
    LogSpaceKDTTSelfReducible.logSpaceKDTTAutoreducible_of_reducible
  ]
  corollaries := [
    LogSpaceCTTSelfReducible.logSpaceCTTAutoreducible_of_reducible,
    LogSpaceKCTTSelfReducible.logSpaceKCTTAutoreducible_of_reducible
  ]
  review := .recorded
  reviewNote := "Not yet checked against the primary source by a non-author."
  scope := "Uses the library's indexed logspace truth-table reductions with L-evaluators on \
    arbitrary injective encodings encA for A, and bitstring languages (encBits) for the \
    intermediate locally self-reducible language B. Clauses (2) and (4) are proved at their \
    natural k-query generality (arbitrary k for k-tt, and sharp 1 ≤ k with arbitrary l for \
    kl-dtt/kl-ctt), specializing directly to the paper's k = 2 clauses. Clauses (3) and (4) \
    require the sharp non-singleton hypothesis (∀ a ∈ A, ∃ y ∈ A, y ≠ a) for pure-OR \
    autoreductions (whose empty OR is false); conjunctive duals require the symmetric \
    non-co-singleton hypothesis. Concrete complete self-reducible sets (Lemma 3.4, Theorem 3.5) \
    and Sections 4–5 remain open."
