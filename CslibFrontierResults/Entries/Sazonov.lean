/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.BoundedArithmetic.Sazonov

/-!
# Collected results on exponentiation in bounded arithmetic
-/

register_result "sazonov-det-exponentiation" where
  title := "Unary indexing of every word does not imply exponentiation over the universal theory"
  topic := "bounded arithmetic"
  sources := [
    { paper := Sazonov1980, theorem := "Theorem 3.8",
      locator := "MFCS 1980, LNCS 88, p. 568 (definitions on pp. 563–567)" }
  ]
  theorems := [Cslib.Logic.BoundedArithmetic.Sazonov.not_models_exp]
  review := .agentReviewed
  reviewNote := "Independent Codex agent sazonov_source checked not_models_exp and its definitions \
    against the author's MFCS 1980 scan, pp. 563–568, including (2.2.2), DET and Theorem 3.8. \
    That source check did not cover the 1981 correction or the separate SAT application."
  scope := "Semantic non-entailment for the universal closure of the true quantifier-free \
    axioms. The language has all polynomial-time word functions and allows extra relations. \
    It suffices to assume the unary reindexing property (2.2.2), with repetitions allowed. \
    The countermodel rules out even the non-strict exponential length requirement."
