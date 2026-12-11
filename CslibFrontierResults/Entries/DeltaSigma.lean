/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.DeltaSigma
import CslibFrontier.Languages.Electrical.DeltaSigmaSpur

/-!
# Delta-sigma modulators for fractional-N synthesis
-/

register_result "mash-noise-transfer" where
  title := "Noise transfer of the MASH 1-1-…-1 modulator"
  topic := "circuit theory"
  sources := [
    { paper := Banerjee2017, theorem := "Eq. 10.4", locator := "Ch. 10, p. 75" },
    { paper := MillerConley1991, theorem := "Eq. 6",
      locator := "Fig. 8 and Eqs. 4–6, p. 580; Fig. 10, p. 581" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.noise_transfer
  ]
  review := .recorded
  reviewNote := "The non-author review reviewer-neon-6a8b-pr10568-d checked the statement and \
    hypotheses at b838ce0904 and checked Banerjee's Eq. 10.4 (p. 75) in the TI PDF. \
    https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7366413124 \
    The non-author review coordinator-codex-21e9f5b9 checked the Miller and Conley locator at \
    5c157bf171fc: it points to the transfer of their three-stage divider, with the carry \
    recombination and the accumulator cascade in Figs. 8–10 (pp. 580–581), and this theorem \
    generalizes that three-stage calculation under the stated reset and sign conventions. \
    https://github.com/cslib-community/cslib-frontier/pull/10568#pullrequestreview-6168070912 \
    The author also read Eq. 6 and Figs. 8–10 in the PDF, as reported in the author's reply. \
    https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7374971602 \
    The non-author review reviewer-jetski-38f7-10568 at 7856cc246b read Banerjee's Eq. 10.4 \
    (p. 75) in the TI PDF (the URL in references.bib) and matched the error E = −e / M with \
    e[n] = −accumulator in Table 10.3. \
    https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7414618512"
  scope := "The MASH 1-1-…-1 modulator of order k + 1 with modulus M, started from the reset \
    state (every accumulator and register zero), driven by any natural-number input sequence x. \
    The accumulators count up with no clock delays, and the output is formed by the cascade of \
    differentiators. With y the output and e n the residue of the last accumulator after cycle \
    n, M Y = X − (1 − X)^(k+1) E holds as an identity of formal power series over ℤ, that is, \
    of integer sequences with zero history; the sources state it as a z-domain relation with \
    quantization error −e / M, Banerjee for every order and Miller and Conley for three \
    stages. That error lies in (−1, 0] by \
    Cslib.Electrical.DeltaSigma.MASH.lastAcc_runState_reset_lt. Banerjee's sign convention for \
    the output range (Table 10.2, p. 74) is the mirror image of this one."

register_result "mash-period" where
  title := "Period of the MASH 1-1-…-1 modulator for a constant input"
  topic := "circuit theory"
  sources := [
    { paper := Banerjee2017, theorem := "Table 21.7 and Eqs. 21.6–21.14",
      locator := "Ch. 21, pp. 179–181" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.minimalPeriod_reset,
    Cslib.Electrical.DeltaSigma.MASH.period_eq
  ]
  review := .recorded
  reviewNote := "The author checked the locators against the TI PDF. The non-author review \
    reviewer-neon-6a8b-pr10568-d checked the statements and hypotheses at b838ce0904 against \
    Table 21.7 and Eqs. 21.6–21.14 in the TI PDF. \
    https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7366413124"
  scope := "For every order k ≥ 1, modulus M > 0 and constant input F, the reset state of the \
    MASH 1-1-…-1 modulator has minimal period M' · gcd(lcm(1, …, k), M'^k) under the \
    next-state map, with M' = M / gcd(F, M); this is the period of the whole state, \
    accumulators and registers. The source tabulates orders 1 to 4 for a fraction in lowest \
    terms (period_eq spells those out); the theorem covers every order and every F. The output \
    has the same period (output_add_period) but its minimal period may be smaller and is not \
    determined here."

register_result "mash-subfractional-spurs" where
  title := "Sub-fractional spurs of the MASH 1-1-…-1 modulator (Banerjee's Table 21.2)"
  topic := "circuit theory"
  sources := [
    { paper := Banerjee2017, theorem := "Table 21.2", locator := "Ch. 21, pp. 170–171" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.dft_output_eq_zero_table
  ]
  scope := "For orders 1 to 4, a fraction F / M in lowest terms (M > 0) and the MASH 1-1-…-1 \
    modulator from the reset state, let x be the table's entry: 2 (orders 2 and 3) or 4 (order \
    4) if M is even, times 3 (orders 3 and 4) if 3 divides M. The discrete Fourier transform \
    (ZMod.dft) of any window of N = L · M · x consecutive outputs vanishes at every bin that is \
    not a multiple of L; with the outputs sampled at f_PFD, the lines lie on the multiples of \
    f_PFD / (M · x), and for x = 1 there are no sub-fractional spurs. The table reports where \
    sub-fractional spurs can occur; the theorem gives the offsets that can carry a line, not \
    that every such line is nonzero, and no amplitudes. The general form for every order is \
    Cslib.Electrical.DeltaSigma.MASH.dft_output_eq_zero."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    Table 21.2 and the text of pp. 170–171 in the TI PDF (text layer)."
