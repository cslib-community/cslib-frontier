/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.LosslessTwoPort

/-!
# Lossless two-ports between resistive terminations
-/

register_result "lossless-two-port-transducer-gain" where
  title := "A lossless two-port delivers at most the available power: |Γ_in|² + G_T = 1"
  topic := "circuit theory"
  sources := [
    { paper := Daniels1974,
      theorem := "Available power and the nonnegative attenuation of a passive coupling network",
      locator := "§16.2–§16.3, pp. 294–296, Eqs. (16.4), (16.11)" }
  ]
  theorems := [
    Cslib.Electrical.Netlist.PhasorPortBehavior.feldtkeller,
    Cslib.Electrical.Netlist.PhasorPortBehavior.transducerGain_le
  ]
  review := .recorded
  reviewNote := "The author checked the locators against the book. Not yet reviewed by a \
    non-author. The name Feldtkeller's equation is cited from memory."
  scope := "For an LC netlist with two driven ports at s = iω, driven at port 0 by a source E \
    with internal resistance R_S and loaded at port 1 by R_L: |E - 2R_S J₀|² + 4R_S R_L|J₁|² = \
    |E|², i.e. |Γ_in|² + G_T = 1 with G_T = 4R_S R_L|J₁|²/|E|², and hence G_T ≤ 1. The book \
    states for a passive coupling network that the load power is at most the available power \
    |V₀|²/(4R₁), so the attenuation is nonnegative; here the network is lossless and the \
    equality is proved."
