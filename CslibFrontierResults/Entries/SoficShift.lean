/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.SymbolicDynamics.SoficShift

/-!
# Collected results: Sofic shifts and regular block languages
-/

register_result "sofic-shift-iff-regular-block-language" where
  title := "A two-sided subshift is sofic if and only if its finite block language is regular"
  topic := "automata theory"
  sources := [
    { paper := BealPerrin1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [Cslib.SymbolicDynamics.Subshift.isSofic_iff_isRegular]
  corollaries := [Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_isEssential]
  review := .recorded
  scope := "Establishes that a two-sided subshift `S : Subshift A` (closed, two-sided \
    shift-invariant subset of `ℤ → A`, equivalently determined by forbidden blocks) is sofic \
    (the set of bi-infinite label sequences of a finite-state `Cslib.LTS`) if and only if its \
    finite block language `S.language` is regular (`Language.IsRegular`). Follows the \
    essential-core (bi-extensible) and trim-automaton reductions together with compactness via \
    Rado's selection lemma on finite state sets. Allows an arbitrary alphabet `A` (matching \
    `Language.IsRegular`; over `[Finite A]` every finite-state `LTS` also has finitely many \
    transitions). Exact theorem number, section, and pagination in Béal and Perrin (1997, \
    DOI 10.1007/978-3-662-07675-0_10) are marked unverified pending direct inspection of the \
    published chapter."
