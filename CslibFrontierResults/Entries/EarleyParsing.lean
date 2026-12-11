/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Parsing.Earley

/-! # Collected results: Parsing schemata, CYK compatibility, and Earley recognition -/

register_result "earley-parsing-schema" where
  title := "Earley recognition and derivation from CYK via parsing schemata"
  topic := "algorithms"
  sources := [
    { paper := Earley1970, theorem := unverified, locator := unverified },
    { paper := SikkelNijholt1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Parsing.language_earleySchema,
    Cslib.Algorithms.Lean.Parsing.derivable_earley_dotted_iff,
    Cslib.Algorithms.Lean.Parsing.isFiltering_earleySchema_buEarleySchema,
    Cslib.Algorithms.Lean.Parsing.simulates_cykSchema_buEarleySchema
  ]
  corollaries := [
    Cslib.Algorithms.Lean.Parsing.language_buEarleySchema,
    Cslib.Algorithms.Lean.Parsing.mem_earleyChart_iff_derivable,
    Cslib.Algorithms.Lean.Parsing.earleyRecognize_eq_true_iff,
    Cslib.Algorithms.Lean.Parsing.recognizes_earleySchema_iff_cyk
  ]
  review := .recorded
  scope := "Proves exact dotted-item invariance (derivable_earley_dotted_iff) and language \
    correctness (language_earleySchema) for the canonical Earley parsing schema on arbitrary \
    ContextFreeGrammar instances (including nullable, left-recursive, and cyclic rules), the \
    top-down filtering relation from bottom-up Earley (isFiltering_earleySchema_buEarleySchema), \
    the CYK-to-bottom-up-Earley simulation on ChomskyNormalFormGrammar \
    (simulates_cykSchema_buEarleySchema), and termination and exactness of the computable finite \
    chart recognizer (mem_earleyChart_iff_derivable, earleyRecognize_eq_true_iff). Primary \
    paywalled full texts (Earley1970, SikkelNijholt1997) were not inspected locally; citations \
    are recorded at paper level awaiting independent primary-source verification."
