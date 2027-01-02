/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Padding.HartmanisImmermanSewelson

/-!
# Hartmanis–Immerman–Sewelson sparse equivalence (`E = NE ↔ SPARSE ∩ NP ⊆ P`)

Result registry entry for `HartmanisImmermanSewelson.lean`.
-/

register_result "his-sparse-np-e-ne" where
  title := "E = NE if and only if every sparse language in NP is in P"
  topic := "complexity classes"
  sources := [
    { paper := HartmanisImmermanSewelson1985,
      theorem := "Theorem 1",
      locator := "Information and Control 65(2–3), 1985, printed p. 163 / author-hosted PDF p. 6" }
  ]
  theorems := [
    Cslib.Complexity.E_eq_NE_iff_sparse_inter_NP_subset_P
  ]
  corollaries := [
    Cslib.Complexity.sparse_inter_NP_subset_P_of_E_eq_NE_of_decoder
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by source-his-57d4b500: 1985 journal Theorem 1 \
    (printed p. 163), checked head 57d4b500051ffdb3b2cf36f35ff5d87a1f9f7925; not human review. \
    Receipt: https://github.com/cslib-community/cslib-frontier/pull/26079#issuecomment-8302179730"
  scope := "Theorem 1 states that a sparse language in NP outside P exists iff E differs from \
    NE. Negating both sides gives the unrelativized binary-word collapse form: E encBits = \
    NE encBits iff every sparse NP language is in P. The source defines EXPTIME and NEXPTIME \
    with single-exponential bounds (printed p. 162), hence E and NE here. \
    The decoder corollary extends only the forward implication to encodings with a total \
    polynomial-time decoder. The Lean proof uses a conjunctive truth-table reduction to \
    Tally.fingerprints; Arvind–Köbler–Mundhenk (UIB TR92-01, §3, Lemma 3.2) recall the \
    sparse-to-tally inclusion in their proof of a set-ring result, not the equivalence itself."
