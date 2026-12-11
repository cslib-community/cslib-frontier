/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.PRG.BRRY

/-!
# Collected results: distributional BRRY PRG for regular ROBPs
-/

register_result "brry-regular-robp-prg" where
  title := "Distributional BRRY pseudorandom generator for regular read-once branching programs"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := BRRY2014,
      theorem := "Theorem 5 and Theorem 6 (distributional PRG bound)",
      locator := "ECCC TR10-035, Section 4, Theorem 5 (p. 7) and Theorem 6 (p. 9)" }
  ]
  theorems := [
    Cslib.Crypto.PRG.BRRY.seedLen_brryParam_le,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular_of_brryParam
  ]
  review := .recorded
  scope := "Constructs the computable recursive small-bias Cayley-step PRG brryGenerator of \
    Braverman–Rao–Raz–Yehudayoff using AGHP powering, bounds its seed length by \
    1 + k * (8 * d + 24 * ⌈log₂(w + 1)⌉ + 14 * ⌈log₂(k + 2)⌉ + 10) (seedLen_brryParam_le), and \
    proves its distributional security (Generator.Secure) at error (2 ^ d)⁻¹ against ordered \
    regular read-once branching programs of width w and length 2 ^ k (using \
    Regular.totalWeight_le_half_sq from BranchingProgram/Regular.lean for BRRY Lemma 4). Scope is \
    distributional PRG security only (makes no claim about uniform logspace or MultiTapeTM \
    evaluation complexity, matching PRG/INW.lean)."
