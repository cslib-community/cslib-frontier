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
    { paper := Jukna2012,
      theorem := "Section 10.1.1 eq. (10.1) (Berkowitz single-slice inversion), Section 10.2 \
        Theorem 10.5, Remark 10.6 & Lemma 10.7 (Markov multi-output decrease lower bound, with \
        author erratum p. 290), and Section 10.4 Theorem 10.18 & Remark 10.20 (Fischer \
        ⌈log₂(n + 1)⌉-negation inverter and Tanaka–Nishino O(n log² n)-size, O(log² n)-depth \
        refinement)",
      locator := "bool-V7.pdf (SHA-256 c8eef126), §10.1.1 eq. (10.1) printed pp. 280–281 (PDF \
        pp. 287–288), §10.2 Thm. 10.5 / Rem. 10.6 / Lem. 10.7 printed pp. 283–284 (PDF \
        pp. 290–291), §10.4 Thm. 10.18 & Rem. 10.20 printed pp. 289–290 (PDF pp. 296–297)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.MarkovFischer.windowedInverterBundle_spec,
    Cslib.Circuits.Boolean.MarkovFischer.windowedInverter_spec,
    Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_invertsOn,
    Cslib.Circuits.Boolean.MarkovFischer.berkowitz_slice_inverter,
    Cslib.Circuits.Boolean.MarkovFischer.one_le_deMorgan_notCost_of_inverts_const,
    Cslib.Circuits.Boolean.MarkovFischer.markovFischer_inverter
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-wave2b on 2026-12-11 at \
    commit 8af21ca6d5a (not human review). Checked all 6 theorems in WindowedInverter.lean \
    against Jukna2012 author draft bool-V7.pdf \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, 587 pp., SHA-256 c8eef126): §10.1.1 \
    eq. (10.1) pp. 280–281 (PDF pp. 287–288), §10.2 Thm. 10.5 / Rem. 10.6 / Lem. 10.7 \
    pp. 283–284 (PDF pp. 290–291; official erratum p. 290), and §10.4 Thm. 10.18 & Rem. 10.20 \
    pp. 289–290 (PDF pp. 296–297). Moved uninspected historical originals (Markov1958, \
    Fischer1975, Berkowitz1982) to scope."
  scope := "Over the canonical De Morgan basis with constants (Circuit Boolean.signature, where \
    constants are free in binaryCost and notCost and counted in size), constructs the explicit \
    windowed truncated inverter windowedInverter n t₁ t₂ inverting all n input bits on any \
    Hamming-weight window [t₁, t₂) (0 ≤ t₁ < t₂ ≤ n + 1, width w = t₂ - t₁) with exact \
    notCost = Nat.clog 2 w, O(n log² n) binary gates, at most two shared constant gates, and \
    O(log² n) depth using a monotone Batcher odd-even merge sorting network. Specializes to the \
    full [0, n + 1) inverter with exact Nat.clog 2 (n + 1) NOT gates (markovFischer_inverter; \
    matching Tanaka–Nishino 1994's O(n log² n) size and O(log² n) depth noted in Jukna2012 \
    Remark 10.20, improving on Fischer 1975's O(n² log² n) size, while AKS-based O(n log n) \
    size / O(log n) depth of Beals–Nishino–Tanaka 1998 is not formalized) and single-slice \
    0-NOT inversion (berkowitz_slice_inverter), alongside exact Markov pigeonhole sharpness \
    (clog_le_notCost_of_invertsOn) and the library-original constant-free De Morgan caveat \
    (one_le_deMorgan_notCost_of_inverts_const) and arbitrary-window [t₁, t₂) generalization. \
    Historical credits (paywalled/uninspected): Markov (1958), Fischer (1975), and Berkowitz \
    (1982)."

register_result "fischer-negation-limited-compilation" where
  title := "Fischer dual-rail negation-limited circuit compilation and Hamming-weight band \
    compilation"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Section 10.4 Theorem 10.18 & Remark 10.20 (Fischer negation-limited circuit \
        compilation with ⌈log₂(n + 1)⌉ NOT gates and Tanaka–Nishino O(n log² n) additive size \
        / O(log² n) additive depth) and Section 10.2 Theorem 10.5, Remark 10.6 & Lemma 10.7 \
        (Markov multi-output decrease lower bound)",
      locator := "bool-V7.pdf (SHA-256 c8eef126), §10.2 Thm. 10.5 / Rem. 10.6 / Lem. 10.7 \
        printed pp. 283–284 (PDF pp. 290–291) and §10.4 Thm. 10.18 & Rem. 10.20 printed \
        pp. 289–290 (PDF pp. 296–297)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.MarkovFischer.fischerCompile_spec,
    Cslib.Circuits.Boolean.MarkovFischer.compileBand_spec,
    Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_maskedBandInverter
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-wave2b on 2026-12-11 at \
    commit 8af21ca6d5a (not human review). Checked fischerCompile_spec, compileBand_spec, and \
    clog_le_notCost_of_maskedBandInverter in MarkovFischer.lean against Jukna2012 author draft \
    bool-V7.pdf (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, 587 pp., SHA-256 c8eef126): \
    §10.2 Thm. 10.5 / Rem. 10.6 / Lem. 10.7 pp. 283–284 (PDF pp. 290–291) and §10.4 Thm. 10.18 \
    & Rem. 10.20 pp. 289–290 (PDF pp. 296–297). Moved uninspected historical originals \
    (Fischer1975, Markov1958) to scope."
  scope := "Compiles any n-input m-output canonical De Morgan circuit c (including n = 0) into \
    an equivalent circuit fischerCompile c using exactly Nat.clog 2 (n + 1) NOT gates, at most \
    2 * c.size + O(n log² n) size and binary cost, and depth c.depth + O(log² n), combining \
    Fischer's dual-rail translation (Monotone.dualRail) with this library's monotone \
    Batcher-network inverter (windowedInverter, matching Remark 10.20's Tanaka–Nishino O(n \
    log² n) / O(log² n) bounds). Also proves library-original four-polarity Hamming-weight band \
    compilation (compileBand_spec) and matching Markov pigeonhole sharpness for masked band \
    inverters (clog_le_notCost_of_maskedBandInverter). AKS-based O(n log n) additive size and \
    O(log n) additive depth (Beals–Nishino–Tanaka 1998) are not formalized. Historical credits \
    (paywalled/uninspected): Fischer (1975) and Markov (1958)."
