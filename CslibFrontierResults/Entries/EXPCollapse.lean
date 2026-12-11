/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EXPEqMA
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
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

register_result "exp-not-subset-ppoly-of-p-eq-np" where
  title := "If P equals NP, then EXP is not contained in P/poly"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "the consequence stated after Theorem 6.14",
      locator := "web draft dated 2007-01-08, printed p. 107 (PDF p. 123)" }
  ]
  theorems := [Cslib.Complexity.exists_mem_EXP_notMem_PPoly_of_P_eq_NP]
  scope := "For languages of bit strings (`encBits`): if P equals NP, then some language in EXP \
    is not in P/poly (nonuniform De Morgan circuit families of polynomial gate count). Nothing is \
    claimed without that hypothesis. The proof combines Meyer's theorem with the collapse of the \
    polynomial hierarchy under P = NP and with the strict inclusion of P in EXP, the consequence \
    of the time hierarchy theorem used here."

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

register_result "nexp-eq-exp-of-nexp-subset-ppoly" where
  title := "If NEXP is contained in P/poly, then NEXP equals EXP and MA \
    (Impagliazzo–Kabanets–Wigderson)"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Lemma 16.26",
      locator := "web draft dated 2007-01-08, printed p. 295 (PDF p. 311)" },
    { paper := ImpagliazzoKabanetsWigderson2002, theorem := "Theorem 24 and Corollary 25",
      locator := "authors' version dated May 22, 2002, Section 4.1, p. 12" }
  ]
  theorems := [Cslib.Complexity.NEXP_eq_EXP_of_NEXP_subset_PPoly]
  corollaries := [Cslib.Complexity.NEXP_eq_MA_of_NEXP_subset_PPoly]
  scope := "Hypothesis: every language of bit strings in NEXP is in P/poly (nonuniform De Morgan \
    circuit families of polynomial gate count). Then NEXP equals EXP for every instance encoding, \
    and for bit strings (`encBits`) NEXP equals MA. The converse, that NEXP equal to MA puts NEXP \
    in P/poly, is not proved here."
