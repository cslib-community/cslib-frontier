/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.OmegaContinuous
import CslibFrontier.Computability.Automata.Weighted.KleeneSchutzenberger

/-! # Collected results: Kleene–Schützenberger and normalized weighted automata (Handbook 1.9) -/

register_result "kleene-schutzenberger-normalized-omega-continuous" where
  title := "Kleene–Schützenberger equivalence, full-star rational closure, and normalized finite \
    weighted automata over ω-continuous semirings"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997, theorem := unverified, locator := unverified },
    { paper := Schutzenberger1961, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Weighted.Series.fullStar_eq_mul_kstar,
    Cslib.Automata.Weighted.Series.isFullRational_iff_isRational,
    Cslib.Automata.Weighted.Series.isFullRational_iff_isRecognizable,
    Cslib.Automata.Weighted.EpsRep.series_eq_elimEps,
    Cslib.Automata.Weighted.Rep.normalizeWithNil_series,
    Cslib.Automata.Weighted.Series.isFullRational_iff_exists_normalized_epsRep
  ]
  corollaries := [
    Cslib.Automata.Weighted.Series.isRational_iff_isRecognizable,
    Cslib.Automata.Weighted.Series.isRecognizable_iff_exists_ratExpr,
    Cslib.Automata.Weighted.Series.isRecognizable_proper_iff_normalized,
    Cslib.Automata.Weighted.Series.isRecognizable_iff_exists_normalized_epsRep,
    Cslib.Automata.Weighted.RatLe.normal_eps,
    Cslib.Automata.Weighted.Series.isRegular_iff_isRecognizable_ofLanguage
  ]
  review := .recorded
  scope := "Over any ω-continuous semiring F (with instances for ℕ∞, ℝ≥0∞, and BoolSemiring) \
    and finite alphabet Ω, establishes full-star rational closure Series.IsFullRational (p. 624 \
    of Kuich1997), reduces Series.fullStar to proper star Series.kstar via Conway's sum-star \
    identity and scalarStar (f []), proves ε-elimination EpsRep.series_eq_elimEps for finite \
    weighted automata with ε-transitions, and proves Kuich's normalization equivalence \
    Series.isFullRational_iff_exists_normalized_epsRep (Ch. 9, §4, Corollary 4.14, p. 631) \
    including exact equality at the empty word ε. Also records the general-semiring proper-star \
    Kleene–Schützenberger theorem Series.isRational_iff_isRecognizable and Boolean specialization. \
    Primary Springer PDF pagination and internal theorem numbering of Kuich1997 (Vol. 1, Ch. 9, \
    pp. 609–677) and Schutzenberger1961 were not locally inspected, so source theorem/locator \
    fields remain unverified."
