/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.Pow2SipserMachine

/-!
# Collected results: machine characterization of the logarithmic-time hierarchy
-/

register_result "barrington-immerman-straubing-lh-alternating-log-time" where
  title := "Barrington–Immerman–Straubing: constant-alternation logarithmic random-access time \
    equals ordered first-order logic with BIT (LH)"
  topic := "descriptive complexity"
  sources := [
    { paper := Immerman1999, theorem := "Theorem 5.30",
      locator := "Chapter 5, p. 112 (ch5.pdf, p. 24)" },
    { paper := BarringtonImmermanStraubing1990, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Complexity.BoundedAltLogTime_eq_LH]
  scope := "Unconditional, for every injective binary encoding enc : α ↪ List Bool. Defines \
    finite-state random-access alternating Turing machines (RandomAccessAltMachine k State) with \
    k binary work tapes and a little-endian index tape queried via x[addr]?, halting on every \
    branch within c₁ * (Nat.log2 |enc a| + 1) + c₂ steps and at most alt alternations \
    (BoundedAltLogTime enc), and proves BoundedAltLogTime enc = LH enc, where LH enc is ordered \
    FO(≤, BIT) on Fin |enc a| for |enc a| ≥ 2 (with words of length < 2 decided by finite \
    control). Not claimed here: DLOGTIME-uniform AC⁰ equivalence."
  review := .recorded
  reviewNote := "Immerman1999 Theorem 5.30 (p. 112 / ch5.pdf p. 24) is verified in \
    results/immerman-1999.md:193; primary PDF of BarringtonImmermanStraubing1990 was not \
    inspected locally. Six-point statement check in \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."

register_result "pow2-sipser-alternating-log-time" where
  title := "Uniform power-of-two depth-D Sipser trees are decided in O(log n) alternating time \
    with D - 1 alternations"
  topic := "structural complexity"
  sources := [
    { paper := Sipser1983Borel, theorem := unverified, locator := unverified },
    { paper := BarringtonImmermanStraubing1990, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Complexity.exists_machine_pow2SipserLang]
  scope := "Unconditional for every depth D ≥ 1 on bit strings (encBits). Constructs an explicit \
    1-work-tape finite-state RandomAccessAltMachine starting in an existential state that decides \
    pow2SipserLang D in 6 * (Nat.log2 w.length + 1) + 2 * D + 5 steps and at most D - 1 \
    alternations. Deviation from Sipser (1983): pow2SipserLang D uses uniform equal fan-in 2 ^ k \
    at all D levels on lengths n = 2 ^ (D * k) (k ≥ 1) and returns false on all other lengths, \
    rather than Sipser's unbalanced level widths."
  review := .recorded
  reviewNote := "Primary PDFs for Sipser1983Borel and BarringtonImmermanStraubing1990 were not \
    inspected locally. Six-point statement check in \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."
