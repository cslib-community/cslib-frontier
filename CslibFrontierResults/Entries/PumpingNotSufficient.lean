/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.PumpingNotSufficient

/-! # Collected results: the classical pumping condition does not imply regularity -/

register_result "pumping-not-sufficient-hash-pad" where
  title := "L# = #⁺L ∪ Σ* satisfies the classical pumping condition and is regular only if L is"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Example 4.1 and the remark after Lemma 4.2",
      locator := "Vol. 1, Ch. 2, §4.1, pp. 83–85" }
  ]
  theorems := [
    Language.satisfiesPumping_hashPad,
    Language.IsRegular.of_hashPad
  ]
  corollaries := [
    Language.exists_satisfiesPumping_not_isRegular,
    Language.not_pumping_in_context_hashPad_anbn
  ]
  scope := "For any language L over an alphabet type α, L# is the language over Option α (with \
    none as the fresh letter #) of the words #ⁿ⁺¹ u with u ∈ L together with all #-free words. \
    SatisfiesPumping L k is Lemma 4.1's condition: every w ∈ L with |w| ≥ k is xyz with \
    |xy| ≤ k, y ≠ [] and x yᵗ z ∈ L for all t ≥ 0. We prove that L# satisfies it with k = 1 and \
    that L# regular implies L regular, so a nonregular L gives a nonregular L# that pumps. Yu \
    derives the second part from L = h(L# ∩ #⁺Σ*) for the #-erasing morphism; we instead build \
    a DFA for L from one for L# by starting after one #. For the remark after Lemma 4.2 we \
    show that, for L = {aⁿbⁿ} with letters a ≠ b, L# violates Lemma 4.2's pumping-in-context \
    condition (stated inline, with the context u = #, v = bᵏ and factor w = aᵏ; Yu uses \
    u = #, v = λ, w = aᵏbᵏ). Example 4.3 (L_$) is not formalized here."
