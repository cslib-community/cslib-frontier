/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.ToneConversion

/-!
# Conversion of tone frames from the half-rate to the full-rate vocoder of Project 25
-/

register_result "half-rate-tone-conversion" where
  title := "Project 25 tones converted to full rate: accuracy, and a conflict of the two standards"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA1,
      theorem := "The tones and the parameters of the converted frames (definitions)",
      locator := "Section 7, p. 20 (Table 9); Section 8, pp. 22-23 (equations (65) and (66)); \
        Annex J, p. 42" },
    { paper := TIA102BABA,
      theorem := "The pitch code and the number of harmonics (definitions)",
      locator := "Section 6.1, pp. 23-24" }
  ]
  theorems := [
    Cslib.HalfRate.abs_toneParams_sub_le,
    Cslib.HalfRate.abs_decodePitch_toneOmega_sub_le,
    Cslib.HalfRate.toneHarmonicCount_mem_Icc,
    Cslib.HalfRate.card_toneHarmonicCount_ne,
    Cslib.HalfRate.harmonicCount_lt_iff
  ]
  corollaries := [
    Cslib.HalfRate.abs_toneParams_sub_le_of_single,
    Cslib.HalfRate.encodePitch_toneOmega_le,
    Cslib.HalfRate.le_toneHarmonicCount
  ]
  scope := "The tables are Table 9 and Annex J of the half-rate standard, with one correction: \
    for the single tones 65 to 76 the factor of the fundamental frequency is 5.2083 and not the \
    printed 5.2803, which does not fit the tones. The standards do not state the results. The \
    first theorem says that the harmonics of Annex J are within 20 Hz of the frequencies of the \
    tone. The second says that they are within 43 Hz if the fundamental frequency is that of the \
    full-rate decoder, after the pitch code. The third says that the number of harmonics of \
    equation (66) is at least the number that the full-rate vocoder computes from the same \
    frequency, and at most two more. The fourth says that there are 154 tones with a frequency \
    and that the two numbers differ for 70 of them. The fifth says that the harmonic of Annex J \
    is above the number of the full-rate vocoder exactly for the tones 120 to 122. The \
    corollaries say that the harmonics of single tones are within 0.05 Hz, that each tone has a \
    valid pitch code, and that equation (66) gives enough harmonics for each tone. The voicing \
    decisions, the amplitudes, their quantization and the synthesis of the tones are not \
    included. The computations are with exact numbers."
