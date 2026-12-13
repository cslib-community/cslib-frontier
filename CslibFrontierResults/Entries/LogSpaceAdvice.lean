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
      theorem := "Theorem 1 (NSPACE[s(n)] = co-NSPACE[s(n)], instantiated for logspace with \
        advice)",
      locator := "Author PDF (https://people.cs.umass.edu/~immerman/pub/space.pdf, \
        SHA-256 c4c9cbff), Results, p. 2" }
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
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked LWithAdvice, LPoly, NLWithAdvice, \
    NLPoly, coNLWithAdvice, coNLPoly, PWithAdvice, all four primary theorems, and all five \
    corollaries against Immerman1988 author PDF \
    (https://people.cs.umass.edu/~immerman/pub/space.pdf, 7 pp., SHA-256 c4c9cbff, Results \
    Theorem 1 p. 2). Advice-class definition background AroraBarak07 (§6.1.1 Def. 6.9, printed \
    p. 105 / PDF p. 121; Theorem 6.11 on P/poly circuits is not proved here) is cited in scope \
    rather than sources. SIAM 17(5) and historical credit Szelepcsenyi1987 were not inspected."
  scope := "Native multi-tape deterministic and nondeterministic logarithmic-space classes with \
    exact-length advice schedules advice : ℕ → List Bool (following the advice-machine definition \
    AroraBarak07 §6.1.1 Definition 6.9; AroraBarak07 Theorem 6.11 on circuit equivalence is not \
    proved here), reading encProd encBits encBits (advice x.length, x) with work-tape space \
    logarithmic in the complete encoded pair length (mirroring Cslib.Complexity.PWithAdvice). \
    Establishes zero-advice recovery, L/poly ⊆ NL/poly, NL/length ⊆ P/length, and complement \
    closure NL/length = coNL/length and NL/poly = coNL/poly via Immerman–Szelepcsényi \
    (compl_mem_NL, instantiating Immerman1988 Theorem 1 at logarithmic space with advice rather \
    than general s(n); historical credit: Szelepcsenyi1987, not inspected locally; also cf. \
    AroraBarak09 §6.3 and Sipser2013 §§8.4, 8.6)."
