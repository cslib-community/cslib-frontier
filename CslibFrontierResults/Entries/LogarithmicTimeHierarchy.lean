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
  review := .agentReviewed
  reviewNote := "Independent non-author automated agent source check (2026-12-10, \
    https://github.com/cslib-community/cslib-frontier/pull/13706#issuecomment-7594780810) \
    verified Cslib.Complexity.BoundedAltLogTime_eq_LH and its opened definitions against \
    Neil Immerman, Descriptive Complexity (Springer, 1999) author-hosted PDFs ch0_1_2.pdf \
    (SHA-256 f59c173a8b126df3fdae71a1384ddc96a536bf3e1d12f8ccc8a7105a4f1ec4d6; Sections 1.1–1.2 \
    pp. 6–7, 13–14, Definition 2.24 & Figure 2.26 pp. 44–46, Section 2.5 p. 51) and ch5.pdf \
    (SHA-256 a694f037034368891e46ef8145f62705525f3cd00e7c08d761feedee5a718e15; Section 5.5 \
    Theorem 5.30 pp. 112–114 / PDF pp. 24–26). Automated agent check only; 0 human reviews."
  scope := "Binary-word case (wordLanguage Bool) matching Cslib.Complexity.LH and the \
    Barrington–Immerman–Straubing (1990) language-class characterization (historical credit: \
    BarringtonImmermanStraubing1990, not verified at item level here). Proves \
    BoundedAltLogTime enc = LH enc for every injective binary encoding enc : α ↪ List Bool, where \
    BoundedAltLogTime uses finite-state random-access alternating Turing machines with k work \
    tapes and a little-endian binary index tape running in time c₁ * (Nat.log2 |enc a| + 1) + c₂ \
    and at most alt alternations along every computation path. Immerman (1999) Theorem 5.30 is \
    stated more generally over arbitrary finite relational vocabularies τ via bin(A)."
