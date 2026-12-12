/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.KleeneSchutzenberger

/-! # Collected results: Kleene–Schützenberger equivalence for weighted formal power series -/

register_result "kleene-schutzenberger-weighted-series" where
  title := "Kleene–Schützenberger equivalence for rational and recognizable formal power series"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997, theorem := unverified, locator := unverified },
    { paper := Schutzenberger1961, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Weighted.Series.isRational_iff_isRecognizable,
    Cslib.Automata.Weighted.Series.isRecognizable_iff_exists_ratExpr
  ]
  corollaries := [
    Cslib.Automata.Weighted.Rep.isRational_series_of_finite_support,
    Cslib.Automata.Weighted.Series.isRecognizable_proper_iff_normalized,
    Cslib.Automata.Weighted.Series.isRegular_iff_isRecognizable_ofLanguage,
    Cslib.Automata.Weighted.Series.eq_mul_add_iff,
    Cslib.Automata.Weighted.Series.kstar_eq_sum_pow
  ]
  review := .recorded
  scope := "Over any semiring F (neither commutativity nor negation required) and any finite \
    alphabet Ω, proves that a formal power series f : List Ω → F is rational (in the smallest \
    class containing scalar multiples of 1 and single-letter indicators and closed under addition, \
    Cauchy product, and proper star, equivalently denoted by a well-formed RatExpr whose star \
    subexpressions evaluate to proper series) if and only if f is recognizable by a finite linear \
    representation Rep F Ω Q. Also proves the finite-support generalization for arbitrary \
    alphabets, Kuich's normalized finite linear representation characterization for proper series, \
    Arden's fixed-point lemma and locally finite geometric-series expansion for proper star, and \
    specialization over BoolSemiring to Mathlib/CSLib regular languages. Algebraic formal power \
    series from later sections of Kuich (Handbook of Formal Languages, Vol. 1, Ch. 9, pp. \
    609–677) are scoped separately. Publisher PDFs for Kuich 1997 and Schützenberger 1961 were \
    not inspected locally, so sources are recorded at paper/chapter level."
