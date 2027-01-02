/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.HonestEnumeration

/-! # Effective enumeration of honest partial functions -/

register_result "blum-honest-enumeration" where
  title := "The honest partial functions for a fixed computable bound are recursively enumerable"
  topic := "computability"
  sources := [
    { paper := Odifreddi1999,
      theorem := "Exercise VII.2.14(b)",
      locator := "printed p. 36 (author PDF p. 47)" }
  ]
  theorems := [Cslib.BlumComplexity.BlumMeasure.exists_computable_enumeration_isHonest]
  review := .agentReviewed
  reviewNote := "Independent six-point check by agent blum-enumeration-fidelity (c273ce33, posted \
    by @davegolland) at commit 7c9e9caf00e44107492dcdd1cfad41068e9f791f against Odifreddi, \
    Classical Recursion Theory, Vol. II (1999), author PDF SHA-256 \
    e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588: \
    https://github.com/cslib-community/cslib-frontier/pull/25116#issuecomment-8258314892. \
    Statement unchanged at landed commit ea1a1a3a262d93e86abbcc12ea7404b6f31983a4."
  scope := "For any Blum measure on the fixed numbering Nat.Partrec.Code and any total computable \
    bound g(n,z), a total computable map from natural numbers to codes has exactly the g-honest \
    partial functions as its extensional range, including their divergence. The listed codes \
    need not themselves witness honesty. The statement does not assert a uniform effective \
    operator on codes for the bound and cost-graph decider. The proof uses a cutoff and bounded \
    simulation in place of the hint's bounds on the number and cost of exceptions."
