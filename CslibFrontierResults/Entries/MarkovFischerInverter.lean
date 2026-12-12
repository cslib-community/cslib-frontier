/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter

/-! # Windowed Markov–Fischer inverters and negation-limited circuit compilation -/

register_result "markov-fischer-windowed-inverter" where
  title := "Windowed truncated Markov–Fischer inverter, Berkowitz single-slice inverter, and \
    Markov pigeonhole sharpness"
  topic := "circuit complexity"
  sources := [
    { paper := Markov1958,
      theorem := unverified,
      locator := unverified },
    { paper := Fischer1975,
      theorem := unverified,
      locator := unverified },
    { paper := Berkowitz1982,
      theorem := unverified,
      locator := unverified },
    { paper := Jukna2012,
      theorem := "§10.1.1 eq. (10.1), Theorem 10.5, Remark 10.6, and Theorem 10.18",
      locator := "§10.1 pp. 280–281, §10.2 pp. 283–284, §10.4 pp. 289–290 (bool-V7.pdf pp. \
        287–288, 290–291, 296–297)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.MarkovFischer.windowedInverterBundle_spec,
    Cslib.Circuits.Boolean.MarkovFischer.windowedInverter_spec,
    Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_invertsOn,
    Cslib.Circuits.Boolean.MarkovFischer.berkowitz_slice_inverter,
    Cslib.Circuits.Boolean.MarkovFischer.one_le_deMorgan_notCost_of_inverts_const,
    Cslib.Circuits.Boolean.MarkovFischer.markovFischer_inverter
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Jukna 2012 (bool-V7.pdf); \
    Markov 1958, Fischer 1975, and Berkowitz 1982 primary PDFs remain unverified; not human \
    review."
  scope := "Over the canonical De Morgan basis with constants (Circuit Boolean.signature, where \
    constants are free in binaryCost and notCost and counted in size), constructs the explicit \
    windowed truncated inverter windowedInverter n t₁ t₂ inverting all n input bits on any \
    Hamming-weight window [t₁, t₂) (0 ≤ t₁ < t₂ ≤ n + 1, width w = t₂ - t₁) with exact \
    notCost = Nat.clog 2 w, O(n log² n) binary gates, at most two shared constant gates, and \
    O(log² n) depth using a monotone Batcher odd-even merge sorting network. Specializes to the \
    full [0, n + 1) inverter with exact Nat.clog 2 (n + 1) NOT gates (markovFischer_inverter; \
    improving on Fischer 1975's O(n² log² n) size while AKS-based O(n log n) size / O(log n) \
    depth of Beals–Nishino–Tanaka 1998 is not formalized) and single-slice 0-NOT inversion \
    (berkowitz_slice_inverter), alongside exact Markov pigeonhole sharpness \
    (clog_le_notCost_of_invertsOn) and the constant-free De Morgan caveat \
    (one_le_deMorgan_notCost_of_inverts_const)."

register_result "fischer-negation-limited-compilation" where
  title := "Fischer dual-rail negation-limited circuit compilation and Hamming-weight band \
    compilation"
  topic := "circuit complexity"
  sources := [
    { paper := Fischer1975,
      theorem := unverified,
      locator := unverified },
    { paper := Markov1958,
      theorem := unverified,
      locator := unverified },
    { paper := Jukna2012,
      theorem := "Theorem 10.18",
      locator := "§10.4, pp. 289–290 (bool-V7.pdf pp. 296–297)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.MarkovFischer.fischerCompile_spec,
    Cslib.Circuits.Boolean.MarkovFischer.compileBand_spec,
    Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_maskedBandInverter
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Jukna 2012 (bool-V7.pdf); \
    Fischer 1975 and Markov 1958 primary PDFs remain unverified; not human review."
  scope := "Compiles any n-input m-output canonical De Morgan circuit c (including n = 0) into \
    an equivalent circuit fischerCompile c using exactly Nat.clog 2 (n + 1) NOT gates, at most \
    2 * c.size + O(n log² n) size and binary cost, and depth c.depth + O(log² n), combining \
    Fischer's dual-rail translation (Monotone.dualRail) with this library's monotone \
    Batcher-network inverter (windowedInverter). Also proves Hamming-weight band compilation \
    across all four boundary polarities (compileBand_spec) and matching Markov pigeonhole \
    sharpness for masked band inverters (clog_le_notCost_of_maskedBandInverter). AKS-based \
    O(n log n) additive size and O(log n) additive depth (Beals–Nishino–Tanaka 1998) are not \
    formalized."
