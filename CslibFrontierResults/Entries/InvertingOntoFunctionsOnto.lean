/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Onto

/-! # Fenner, Fortnow, Naik and Rogers: inverting onto functions -/

register_result "ffnr-onto-functions" where
  title := "Q and Q′ as the invertibility of honest onto functions and of their first bit"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_onto,
    Cslib.Complexity.propositionQ'_iff_onto
  ]
  review := .recorded
  scope := "Theorem 1, (1) ⇔ (2), and Theorem 3, (1) ⇔ (2), of the 6 Nov 1995 version of the \
    paper (the journal version's numbering is not yet checked), stated relative to every oracle \
    language; the source is unrelativized, which is the case of an oracle in P. The functions are \
    assumed honest, as the paper's introduction requires; its statements of the two items omit \
    the word."
