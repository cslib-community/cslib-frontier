/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.LadderTermination

/-!
# The equal-termination obstruction for series-inductor-first even-order LC low-pass ladders
-/

register_result "lc-ladder-equal-termination" where
  title :=
    "An equally terminated series-inductor-first even-order LC low-pass ladder has no loss at DC"
  topic := "circuit theory"
  sources := [
    { paper := Daniels1974,
      theorem := "DC loss of a lossless low-pass coupling network; even-order Chebyshev filters",
      locator := "§16.3, pp. 296–297; end of Ch. 3, p. 41" }
  ]
  theorems := [
    Cslib.Electrical.Netlist.lowPassLadder_norm_sq_dc,
    Cslib.Electrical.Netlist.not_transducerGain_le_of_ladderDCRefutes
  ]
  review := .recorded
  reviewNote := "The author checked the locators against the book. Not yet reviewed by a \
    non-author."
  scope := "For the even-order low-pass LC ladder of series inductors and shunt capacitors (first \
    element a series inductor, one shunt capacitor per section; odd-order and \
    shunt-capacitor-first ladders are not covered) between a source E with internal \
    resistance R_S and a load R_L, every DC phasor solution has |E|² = (R_S + R_L)²|J₁|², so the \
    transducer gain at DC is 4 R_S R_L / (R_S + R_L)², which is 1 for equal terminations. The \
    book states the DC loss 10 log((R₁ + R₂)²/(4R₁R₂)) for any lossless low-pass coupling \
    network and concludes that even-order Chebyshev or elliptic filters cannot have equal \
    terminations; here the network is the ladder, and the conclusion is the certificate \
    ladderDCRefutes."
