/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.DA.CoBuchi
import CslibFrontier.Computability.Languages.OmegaLanguage
import CslibFrontier.Computability.Languages.OmegaRegularLanguage

/-! # Collected results: ω-languages, deterministic hierarchy, and NBA decision procedures -/

register_result "landweber-gdelta-da-buchi-hierarchy" where
  title := "Landweber topological and deterministic Büchi/co-Büchi hierarchy for ω-languages"
  topic := "automata theory"
  sources := [
    { paper := Landweber1969,
      theorem := unverified,
      locator := unverified },
    { paper := Staiger1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.ωLanguage.isGδ_iff_exists_da_buchi,
    Cslib.ωLanguage.exists_da_buchi_iff_exists_regular_omegaLim,
    Cslib.ωLanguage.IsRegular.isOpen_iff_exists_regular_hmul_top,
    Cslib.ωLanguage.IsRegular.isOpen_exists_da_buchi,
    Cslib.ωLanguage.IsRegular.isClosed_exists_da_buchi_and_da_coBuchi,
    Cslib.ωLanguage.exists_isRegular_not_da_buchi_not_na_coBuchi
  ]
  corollaries := [
    Cslib.ωLanguage.isOpen_iff_exists_hmul_top,
    Cslib.ωLanguage.isClosed_iff_eq_prefixes_omegaLim,
    Cslib.ωLanguage.isGδ_iff_exists_omegaLim
  ]
  review := .recorded
  reviewNote := "Recorded on authoring from Landweber 1969 and Staiger 1997 (Handbook of Formal \
    Languages Vol. 3 Ch. 6); exact theorem/page locators await independent primary-source check."
  scope := "Over arbitrary alphabets (with universe-matched State for the unrestricted G_δ theorem \
    and Bool for the separation witness), characterizes Cantor-topology open, closed, and G_δ \
    ω-languages via l * ⊤, prefix ω-limits, and unrestricted deterministic Büchi automata; \
    characterizes finite DA.Buchi as ω-limits of regular languages; places open and closed \
    ω-regular languages in the deterministic Büchi/co-Büchi levels; and exhibits an explicit \
    ω-regular language over Bool outside DA.Buchi ∪ NA.CoBuchi."

register_result "miyano-hayashi-cobuchi-determinization" where
  title := "Miyano–Hayashi breakpoint determinization for nondeterministic co-Büchi automata"
  topic := "automata theory"
  sources := [
    { paper := MiyanoHayashi1984,
      theorem := unverified,
      locator := unverified },
    { paper := Staiger1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Automata.NA.CoBuchi.toDACoBuchi_language_eq,
    Cslib.Automata.DA.CoBuchi.compl_language_eq,
    Cslib.Automata.DA.Buchi.compl_language_eq
  ]
  corollaries := [
    Cslib.ωLanguage.exists_na_coBuchi_iff_exists_da_coBuchi,
    Cslib.ωLanguage.exists_na_coBuchi_iff_compl_da_buchi
  ]
  review := .recorded
  reviewNote := "Recorded on authoring from Miyano–Hayashi 1984 and Staiger 1997 (Handbook of \
    Formal Languages Vol. 3 Ch. 6); exact theorem/page locators await independent primary-source \
    check."
  scope := "Over arbitrary alphabets (no finiteness or nonemptiness hypothesis on Symbol), gives a \
    computable breakpoint determinization NA.CoBuchi.toDACoBuchi on Finset State × Finset State \
    (at most 4^|Q| states; reachable pairs satisfy O ⊆ S giving at most 3^|Q|) preserving the \
    accepted ω-language exactly, together with complementation duality between DA.Buchi and \
    DA.CoBuchi. Determinization of full NA.Buchi to DA.Muller (McNaughton/Safra) is outside scope."

register_result "buchi-staiger-nba-decidability-and-quotients" where
  title := "Effective NBA decision procedures, idempotent ω-power normal forms, and left quotients"
  topic := "automata theory"
  sources := [
    { paper := Buchi1962,
      theorem := unverified,
      locator := unverified },
    { paper := Staiger1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Automata.NA.Buchi.decideUniv_eq_true_iff,
    Cslib.Automata.NA.Buchi.decideSubset_eq_true_iff,
    Cslib.Automata.NA.Buchi.decideEq_eq_true_iff,
    Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow_idem,
    Cslib.ωLanguage.IsRegular.iff_fin_iSup_factorization,
    Cslib.ωLanguage.IsRegular.eq_iff_lasso,
    Cslib.ωLanguage.IsRegular.finite_range_leftQuot,
    Cslib.ωLanguage.exists_finite_range_leftQuot_not_isRegular
  ]
  corollaries := [
    Cslib.Automata.NA.Buchi.union_language_eq,
    Cslib.Automata.NA.Buchi.interBuchi_language_eq,
    Cslib.ωLanguage.IsRegular.map,
    Cslib.ωLanguage.IsRegular.preimage,
    Cslib.ωLanguage.IsRegular.leftQuot,
    Cslib.ωLanguage.IsRegular.prefixes,
    Cslib.ωLanguage.IsRegular.closure,
    Cslib.ωLanguage.IsRegular.interior
  ]
  review := .recorded
  reviewNote := "Recorded on authoring from Büchi 1962 and Staiger 1997 (Handbook of Formal \
    Languages Vol. 3 Ch. 6); exact theorem/page locators await independent primary-source check."
  scope := "Gives computable universality, inclusion, and equivalence decision procedures for \
    finite NBAs over finite alphabets [Fintype Symbol] (combining computable intersection, \
    Kupferman–Vardi complementation, and bounded-lasso emptiness); alphabet-unrestricted closure, \
    lasso extensionality, and factorization ω-power characterization (with idempotent normal form \
    U_i * V_i ≤ U_i, V_i * V_i ≤ V_i over inhabited alphabets); and proves that finite left \
    quotients are necessary but not sufficient for ω-regularity over Bool."
