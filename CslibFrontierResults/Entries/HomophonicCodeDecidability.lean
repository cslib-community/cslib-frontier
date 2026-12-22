/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Homophonic

/-!
# Collected results: decidability of unique decodability for finite homophonic codes
-/

register_result "finite-homophonic-unique-decodability" where
  title := "Unique *-decodability of homophonic encodings with finite codeword sets is decidable"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 5.3 (citing [117]), with Definitions 5.1 and 5.3 for finite words",
      locator := "Vol. 1, Ch. 8, §5, pp. 541, 543 and 545" }
  ]
  theorems := [
    Cslib.Language.Homophonic.isUniquelyDecodable_iff_reachConfigs,
    Cslib.Language.Homophonic.isUniquelyDecodable_iff_length_lt
  ]
  corollaries := [
    Cslib.Language.Homophonic.mem_reachConfigs_iff
  ]
  review := .recorded
  scope := "Defines the f-encoding relation of Definition 5.1 for finite words \
    (Cslib.Language.Homophonic.IsEncoding: y = w₁ ⋯ wₙ with wᵢ ∈ f xᵢ) for an arbitrary relation \
    f ⊆ X × Y*, given as a set-valued map, and unique *-decodability of Definition 5.3 \
    (Cslib.Language.Homophonic.IsUniquelyDecodable). For f : X → Finset (List Y) over a finite \
    alphabet X with decidable equality on X and Y, the computable instance \
    instDecidableIsUniquelyDecodable decides the property; this is Theorem 5.3. The chapter \
    gives no proof, so the procedure is original: a product automaton reads two labelled \
    factorizations of one word, short runs suffice by a delay argument \
    (isUniquelyDecodable_iff_length_lt: it suffices to check words shorter than \
    2·(|prefixes| + 1)²), and the check is a saturation over states and normalized output delays \
    (isUniquelyDecodable_iff_reachConfigs). Kernel decide examples cover both outcomes, \
    including f(a) = {0, 01}, f(b) = {12, 2}, which is uniquely decodable although its codeword \
    set is not a code. Deviations: the hypotheses f(x) ≠ ∅ and f(x) ⊆ Y⁺ and the finiteness of Y \
    are dropped (an empty codeword makes the answer negative), and |X| > 1 is not needed. The \
    ω-, (−ω)- and ζ-variants of Definition 5.3, delay and synchronizability of homophonic codes \
    ([12], [15]) and the channel γ_{g,f} of Definition 5.2 are not formalized."
