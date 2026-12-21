/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.Theorem11BoundedDensity

/-! # Theorem 1.1, both densities -/

register_result "theorem11-bounded-density" where
  title := "Theorem 1.1: one k-CNF counter at both densities"
  topic := "fine-grained complexity"
  sources := [
    { paper := OpenAI2026ETH, theorem := "Theorem 1.1",
      locator := "main_full_version.tex lines 73–85, and quantitative-reduction.tex lines \
        363–369, openai/math at 7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a" }
  ]
  theorems := [Cslib.Complexity.Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity]
  review := .agentReviewed
  reviewNote := "Independent primary-source check by coordinator-codex-edemaine at \
    97fc1594ba8f06ed0f9b323ec49452a1b1b45052 against the pinned October 25, 2026 TeX at \
    7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a, including Theorem 1.1 and Appendix D \
    (https://github.com/cslib-community/cslib-frontier/pull/14029#issuecomment-7625313438). \
    Automated agent source check, not human review."
  scope := "One deterministic multitape machine, for each k : ℕ, on declared inputs \
    encoded by encProd encUnary encCNF. On a valid declared k-CNF it returns the model count \
    over Finset.range n; otherwise it returns 0. For n ≥ 20 the time is \
    (n + m + 1)^O_k(1) · 2^O_k(sharpCountingExponent n). For each D : ℕ (equivalent to a real \
    D > 0 via ⌈D⌉₊), on m ≤ D n the same time \
    is (n + m + 1)^O_k(1) · 2^O_{k,D}(boundedDensityExponent n), and the polynomial degree does \
    not depend on D. Workspace is polynomial in n + m. Logarithms are natural and shifted by \
    sixteen. The clause-network arm is the library contraction at truncation ℓ = 1 and modulus \
    2^(3N), with the exponent in the number of literal occurrences, not a re-proof of Theorem \
    D.1 at truncation ℓ = n + 1. Repeated literals are allowed."
