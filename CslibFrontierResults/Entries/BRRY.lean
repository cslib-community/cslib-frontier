/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.PRG.BRRY

/-!
# Collected results: BRRY / KNP PRG for regular and permutation ROBPs
-/

register_result "brry-knp-regular-permutation-prg" where
  title := "BRRY/KNP pseudorandom generator for regular and permutation ROBPs"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := BRRY2014,
      theorem := "Lemma 4, Theorem 5, and Theorem 6",
      locator := "ECCC TR10-035, Section 4, Lemma 4 (p. 6), Theorem 5 (p. 7), and Theorem 6 \
        (p. 9)" },
    { paper := KNP2011,
      theorem := "Sections 1.1 and 1.3 (regular and permutation ROBPs)",
      locator := "ECCC TR10-113, Sections 1.1 and 1.3, pp. 3 and 5" }
  ]
  theorems := [
    Cslib.Crypto.PRG.BRRY.seedLen_brryParam_le,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular_of_brryParam,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_permutation_of_brryParam
  ]
  review := .recorded
  scope := "Constructs the computable recursive small-bias Cayley-step PRG brryGenerator of \
    Braverman–Rao–Raz–Yehudayoff using AGHP powering, bounds its seed length by \
    1 + k * (8 * d + 24 * ⌈log₂(w + 1)⌉ + 14 * ⌈log₂(k + 2)⌉ + 10) (seedLen_brryParam_le), and \
    proves its distributional security (Generator.Secure) at error (2 ^ d)⁻¹ against ordered \
    regular and permutation read-once branching programs of width w and length 2 ^ k. Scope is \
    distributional PRG security (makes no claim about uniform logspace or MultiTapeTM evaluation \
    complexity, matching PRG/INW.lean)."
