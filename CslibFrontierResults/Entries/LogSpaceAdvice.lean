/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Advice.LogSpace

/-!
# Collected results: logarithmic space with advice (`L/poly`, `NL/poly = coNL/poly`)
-/

register_result "nl-poly-eq-conl-poly" where
  title := "Logspace advice: L/poly ⊆ NL/poly, NL/length ⊆ P/length, and NL/poly = coNL/poly"
  topic := "space complexity"
  sources := [
    { paper := Immerman1988,
      theorem := "Theorem 1 (NSPACE[s(n)] = co-NSPACE[s(n)], applied to logspace with advice)",
      locator := "Author PDF space.pdf, Results, p. 2" },
    { paper := AroraBarak07,
      theorem := "Definition 6.9 and Theorem 6.11 (Turing machines with advice)",
      locator := "Web draft 2007-01-08, Section 6.1.1, printed pp. 105–106 / PDF pp. 121–122" }
  ]
  theorems := [
    Cslib.Complexity.LPoly_subset_NLPoly,
    Cslib.Complexity.NLWithAdvice_subset_PWithAdvice,
    Cslib.Complexity.NLWithAdvice_eq_coNLWithAdvice,
    Cslib.Complexity.NLPoly_eq_coNLPoly
  ]
  corollaries := [
    Cslib.Complexity.LWithAdvice_zero_eq_L,
    Cslib.Complexity.NLWithAdvice_zero_eq_NL,
    Cslib.Complexity.compl_mem_LPoly,
    Cslib.Complexity.compl_mem_NLWithAdvice,
    Cslib.Complexity.compl_mem_NLPoly
  ]
  review := .recorded
  scope := "Native multi-tape deterministic and nondeterministic logarithmic-space classes with \
    exact-length advice schedules advice : ℕ → List Bool, reading encProd encBits encBits \
    (advice x.length, x) with work-tape space logarithmic in the complete encoded pair length \
    (mirroring Cslib.Complexity.PWithAdvice). Establishes zero-advice recovery, L/poly ⊆ NL/poly, \
    NL/length ⊆ P/length, and complement closure NL/length = coNL/length and NL/poly = coNL/poly \
    via Immerman–Szelepcsényi (compl_mem_NL; historical credit: Szelepcsenyi1987, unverified; \
    also cf. AroraBarak09 §6.3 and Sipser2013 §§8.4, 8.6)."
