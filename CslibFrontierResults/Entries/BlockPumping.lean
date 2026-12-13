/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.BlockPumping

/-! # Collected results: the block pumping lemma -/

register_result "block-pumping-lemma" where
  title := "Block pumping lemma: regularity iff block pumping (or block cancellation)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Lemma 4.4 and the remark after Example 4.5",
      locator := "Vol. 1, Ch. 2, §4.1, p. 87" }
  ]
  theorems := [
    Language.isRegular_iff_hasBlockPumping,
    Language.isRegular_iff_hasBlockCancellation
  ]
  corollaries := [
    Language.IsRegular.hasBlockPumping,
    Language.HasBlockCancellation.isRegular,
    Language.HasBlockCancellation.eq
  ]
  review := .recorded
  scope := "Language.HasBlockPumping L k states Yu's condition: for all u, v and every division of \
    a word into k blocks w₁, …, w_k (a list of length k), there are 1 ≤ m < n ≤ k such that, with \
    x = w₁⋯wₘ, y = wₘ₊₁⋯wₙ and z = wₙ₊₁⋯w_k, u w v ∈ L ↔ u x yⁱ z v ∈ L for all i ≥ 0. \
    Language.HasBlockCancellation L k is the case i = 0. Over a finite alphabet ([Finite α]) \
    regularity is equivalent to each property for some k > 0. Necessity holds over every alphabet \
    with k = (number of DFA states) + 1. The chapter states the lemma without proof and cites \
    Ehrenfeucht, Parikh and Rozenberg. Sufficiency is proved via the Erdős–Szekeres bound: a \
    language with the cancellation property for k is determined by its words of length less than \
    C(2k, k) (Language.HasBlockCancellation.eq), and left quotients keep the property."
