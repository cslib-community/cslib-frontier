/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.NFAMatrix

/-! # Collected results: matrix representation of NFA -/

register_result "nfa-matrix-representation" where
  title := "Matrix representation of NFA: w ∈ L(A) iff π h(w) ζ is nonzero"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.5",
      locator := "Vol. 1, Ch. 2, §2.2, p. 54" }
  ]
  theorems := [
    NFA.mem_accepts_iff_matrix
  ]
  corollaries := [
    NFA.wordMatrix_ne_zero_iff
  ]
  review := .recorded
  scope := "NNFA (NFA with a set of start states) are Mathlib's NFA over a finite state type. \
    The transition matrices h(a), the word matrices h(w) = h(a₁)⋯h(aₙ) (h(λ) = I), the start \
    vector π and the final vector ζ are as in the chapter, but with entries in ℕ instead of the \
    Boolean semiring: a product of 0/1 matrices over ℕ is nonzero exactly where the Boolean \
    product is 1, so the chapter's π h(w) ζ = 1 becomes π h(w) ζ ≠ 0. The entry (i, j) of h(w) \
    is nonzero iff j is reachable from i on w (NFA.wordMatrix_ne_zero_iff). The chapter cites \
    [107] without proof."
