/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Omega.McNaughton

/-!
# Collected results: McNaughton's theorem and Safra determinization
-/

register_result "mcnaughton-determinization" where
  title := "McNaughton's theorem and Safra's determinization of Büchi automata"
  topic := "automata theory"
  sources := [
    { paper := McNaughton1966, theorem := unverified, locator := unverified },
    { paper := Safra1988, theorem := unverified, locator := unverified },
    { paper := Thomas1990, theorem := unverified, locator := unverified },
    { paper := Thomas1997, theorem := "Theorem 5.1 (McNaughton) and Proposition 5.2 (Safra)",
      locator := "Vol. 3, Ch. 7, §5.2, pp. 419–422" }
  ]
  theorems := [
    Cslib.ωLanguage.IsRegular.iff_da_muller,
    Cslib.ωLanguage.IsRegular.iff_da_rabin,
    Cslib.ωLanguage.IsRegular.iff_fin_iSup_omegaLim_inf_compl
  ]
  corollaries := [
    Cslib.Automata.DA.Rabin.toMuller_language_eq,
    Cslib.Automata.DA.Muller.toNAMuller_language_eq,
    Cslib.Automata.DA.Muller.compl_language_eq,
    Cslib.Automata.DA.Buchi.toMuller_language_eq
  ]
  review := .recorded
  scope := "Over any alphabet Symbol : Type* (without finiteness or nonemptiness assumptions), an \
    ω-language is ω-regular (accepted by a finite-state nondeterministic Büchi automaton) iff it \
    is accepted by a finite-state deterministic Rabin automaton (Safra's construction on 2n-node \
    Safra trees), iff it is accepted by a finite-state deterministic Muller automaton \
    (McNaughton's theorem), iff it is a finite union of intersections Lᵢ↗ω ⊓ (Mᵢ↗ω)ᶜ of regular \
    ω-limits and complements of regular ω-limits. Resolves the upstream CSLib proof_wanted \
    IsRegular.iff_da_muller. The Thomas1997 locator was checked against the printed Handbook; the \
    finite-union characterization is not stated there, and the other sources' locators remain \
    unverified."
