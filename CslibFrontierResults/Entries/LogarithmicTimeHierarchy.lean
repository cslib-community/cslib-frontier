/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime

/-!
# Collected results: `LH = ATIME_{O(1)}(O(log n))` (`BoundedAltLogTime = LH`)
-/

register_result "bounded-alt-log-time-eq-lh" where
  title := "Logarithmic-time hierarchy equals FO(≤, BIT): BoundedAltLogTime = LH"
  topic := "descriptive complexity"
  sources := [
    { paper := Immerman1999,
      theorem := "Theorem 5.30",
      locator := "Section 5.5, printed p. 112 / PDF p. 24 of ch5.pdf" }
  ]
  theorems := [
    Cslib.Complexity.BoundedAltLogTime_eq_LH
  ]
  review := .recorded
  scope := "Binary-word case (wordLanguage Bool) matching Cslib.Complexity.LH and the \
    Barrington–Immerman–Straubing (1990) language-class characterization (historical credit: \
    BarringtonImmermanStraubing1990, not verified at item level here). Proves \
    BoundedAltLogTime enc = LH enc for every injective binary encoding enc : α ↪ List Bool, where \
    BoundedAltLogTime uses finite-state random-access alternating Turing machines with k work \
    tapes and a little-endian binary index tape running in time c₁ * (Nat.log2 |enc a| + 1) + c₂ \
    and at most alt alternations along every computation path. Immerman (1999) Theorem 5.30 is \
    stated more generally over arbitrary finite relational vocabularies τ via bin(A)."
