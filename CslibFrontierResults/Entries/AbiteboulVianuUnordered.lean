/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Pullback
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Quotient

/-! # Unordered Abiteboul–Vianu quotient engine -/

register_result "abiteboul-vianu-quotient-pullback" where
  title := "Quotient-tuple pullback of ordered FO(LFP) and FO(PFP) formulas"
  topic := "descriptive complexity"
  sources := [
    { paper := AbiteboulVianu1995, theorem := unverified, locator := unverified },
    { paper := Immerman1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.FO.Unordered.Pullback.realize_eqvF,
    Cslib.Logic.FO.Unordered.Pullback.realize_bitF,
    Cslib.Logic.FO.Unordered.Pullback.wellFormed_onFormula,
    Cslib.Logic.FO.Unordered.Pullback.realize_onLFPSentence,
    Cslib.Logic.FO.Unordered.Pullback.realize_onPFPSentence
  ]
  review := .recorded
  scope := "Pullback component of the unordered Abiteboul–Vianu framework: given a closed \
    checked FO(LFP) strict weak order ltF on Fin k → M with surjective quotient ranking \
    rank : (Fin k → M) → Fin q (2 ≤ q) and closed FO(LFP) relation pullbacks, synthesizes \
    checked FO(LFP) equality and BIT predicates and pulls back ordered FO(LFP) and FO(PFP) \
    sentences preserving exact truth on all finite structures. This is the quotient pullback step \
    rather than the full P = PSPACE ↔ LFP = PFP equivalence (tracked in #12319)."

register_result "abiteboul-vianu-canonical-pebble-quotient" where
  title := "Canonical k-pebble ordered quotient structure I_k(M) and FO(PFP) sentence translation"
  topic := "descriptive complexity"
  sources := [
    { paper := AbiteboulVianu1995, theorem := unverified, locator := unverified },
    { paper := GurevichShelah1986, theorem := unverified, locator := unverified },
    { paper := Libkin2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.FO.Unordered.Quotient.ltInf_isStrictWeakOrder,
    Cslib.Logic.FO.Unordered.Quotient.exists_quotRank,
    Cslib.Logic.FO.Unordered.Quotient.eqvInf_iff_pebbleWinsForever,
    Cslib.Logic.FO.Unordered.Quotient.exists_lfp_ltInf,
    Cslib.Logic.FO.Unordered.Quotient.realize_quotRelF,
    Cslib.Logic.FO.Unordered.Quotient.realize_translatePFPSentence
  ]
  review := .recorded
  scope := "Core structural engine of the unordered Abiteboul–Vianu theorem over any finite \
    relational vocabulary v : Vocabulary L: constructs the inflationary k-pebble refinement \
    strict weak order ltInf (satisfying Mathlib's IsStrictWeakOrder) whose incomparability \
    relation equals infinite k-pebble equivalence, proves uniform checked FO(LFP) definability \
    via Gurevich–Shelah (IFP.toLFP), builds the canonical ordered quotient I_k(M) on Fin q \
    (2 ≤ q whenever 2 ≤ k and 2 ≤ |M|), and proves exact FO(PFP) sentence translation between M \
    and I_k(M). Combining this quotient engine with ordered P = PSPACE ↔ LFP = PFP to obtain \
    the full unordered Abiteboul–Vianu theorem is tracked in #12319."
