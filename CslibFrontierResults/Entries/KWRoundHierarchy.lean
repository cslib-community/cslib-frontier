/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.TopDown.RoundHierarchy

/-!
# Collected results: Karchmer–Wigderson round hierarchy and `AC⁰` depth equivalence
-/

register_result "karchmer-wigderson-round-hierarchy-ac0" where
  title := "RoundKWPoly d = AC0Depth d and strict (d + 1)-vs-d Karchmer–Wigderson round hierarchy"
  topic := "communication complexity"
  sources := [
    { paper := KarchmerWigderson1990, theorem := unverified, locator := unverified },
    { paper := Sipser1983Borel, theorem := unverified, locator := unverified },
    { paper := Hastad1986, theorem := unverified, locator := unverified },
    { paper := Korten2026, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Communication.RoundKWPoly_eq_AC0Depth,
    Cslib.Communication.exists_kwRoundProtocol_sipser_succ,
    Cslib.Communication.two_rpow_le_card_alphabet_of_solvesKW_sipser,
    Cslib.Communication.RoundKWPoly_ssubset_succ,
    Cslib.Communication.RoundKWPoly_ssubset_of_lt
  ]
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification and independent statement-to-source check pending."
  scope := "Unconditional, nonuniform. Identifies `RoundKWPoly d` (languages admitting `d`-round \
    Karchmer–Wigderson protocols over polynomial-size message alphabets) with `AC0Depth d` for \
    all `d ≥ 1`, and proves the strict hierarchy `RoundKWPoly d ⊂ RoundKWPoly (d + 1)` via \
    explicit `(d + 1)`-round protocols and exponential `d`-round alphabet lower bounds on Sipser \
    trees."
