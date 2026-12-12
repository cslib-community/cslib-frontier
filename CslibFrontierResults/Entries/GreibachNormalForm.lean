/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.GreibachNormalForm

/-! # Collected results: Quadratic Greibach normal form for proper grammars -/

register_result "quadratic-greibach-normal-form" where
  title := "Quadratic Greibach normal form for proper context-free grammars"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := "§3.2, Theorem 3.2 (quadratic Greibach normal form for proper context-free \
        grammars)",
      locator := "Author chapter copy (1997CFLPDA.pdf, SHA-256 937f794b), §1.1 p. 4 and \
        §3.2 pp. 16–17" }
  ]
  theorems := [ContextFreeGrammar.exists_quadraticGreibach_of_isProper]
  corollaries := [
    Cslib.ChomskyNormalFormGrammar.language_toQuadraticGreibach,
    ContextFreeGrammar.exists_quadraticGreibach_of_nil_notMem,
    ContextFreeGrammar.exists_quadraticGreibach_withNil
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent primary-source check by sc-rev-7 on 2026-12-12 \
    at cd0ba4912a33 (automated agent check, not human review; \
    https://github.com/cslib-community/cslib-frontier/pull/15093#issuecomment-7650933071). \
    Verified Theorem 3.2 and opened definitions against author chapter copy 1997CFLPDA.pdf \
    (SHA-256 937f794b), §1.1 p. 4 and §3.2 pp. 16–20; printed Springer Vol. 1 pagination \
    (pp. 111–174) not inspected directly."
  scope := "Over any terminal type T : Type*, proves Theorem 3.2 of Autebert, Berstel and Boasson \
    (1997, §3.2): every proper context-free grammar (no ε-rules and no unit rules, §1.1) admits an \
    equivalent QuadraticGreibachGrammar whose productions all have the form A → a, A → a B, or \
    A → a B C. Follows Rosenkrantz's (1967) matrix construction via ChomskyNormalFormGrammar: \
    properRulesToCNF converts proper rules to CNF with nilRule = false, and \
    ChomskyNormalFormGrammar.toQuadraticGreibach computably constructs the equivalent quadratic \
    Greibach grammar (generating G.toCFG.language \\ {[]} in general, and G.toCFG.language when \
    nilRule = false). Also formalizes effective ε-rule and unit-rule elimination (toProper) for \
    arbitrary grammars and separate empty-word handling via QuadraticGreibachGrammar.withNil. \
    Double Greibach normal form (Theorems 3.3–3.4) is out of scope."
