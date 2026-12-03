/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EXPEqMA
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer

/-! # Collapses of exponential time with polynomial-size circuits -/

register_result "exp-eq-sigma-two-of-exp-subset-ppoly" where
  title := "If EXP is contained in P/poly, then EXP equals Σ₂ᵖ (Meyer)"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Theorem 6.14",
      locator := "web draft dated 2007-01-08, printed p. 107 (PDF p. 123); the proof is left as \
        Chapter 6, Exercise 3" },
    { paper := KarpLipton1980, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Complexity.EXP_eq_SigmaP_two_of_EXP_subset_PPoly]
  scope := "For languages of bit strings (`encBits`): if every language in EXP is in P/poly \
    (nonuniform De Morgan circuit families of polynomial gate count), then EXP equals the \
    quantified-verifier class Σ₂ᵖ. No version for other instance encodings is stated. The proof \
    uses the succinct tableau of a multi-tape machine on exponentially padded instances."

register_result "exp-eq-ma-of-exp-subset-ppoly" where
  title := "If EXP is contained in P/poly, then EXP equals MA"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Lemma 16.24",
      locator := "web draft dated 2007-01-08, printed p. 294 (PDF p. 310)" },
    { paper := BabaiFortnowLund1991, theorem := "the strengthening of Theorem 6.8 for C = EXP",
      locator := "Section 6.5 of the author's version at lance.fortnow.com/papers/files/mip2.pdf" },
    { paper := BabaiFortnowNisanWigderson1993, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Complexity.EXP_eq_MA_of_EXP_subset_PPoly]
  scope := "For languages of bit strings (`encBits`): if every language in EXP is in P/poly \
    (nonuniform De Morgan circuit families of polynomial gate count), then EXP equals MA. No \
    version for other instance encodings is stated. Nothing is claimed about NEXP."
