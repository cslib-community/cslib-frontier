/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPDependenceGrammar

/-!
# Collected results: undecidable independence of regular languages given by right-linear grammars
-/

register_result "pcp-dependence-right-linear-undecidability" where
  title := "Dependence system with decidable support whose independence is undecidable for \
    regular languages given by right-linear grammars"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 9.1 (attributed to reference [114])",
      locator := "Section 9, p. 577" }
  ]
  theorems := [
    Cslib.Language.PCPDependence.exists_isNDependenceSystem_not_exists_computablePred_rightLinear,
    Cslib.Language.PCPDependence.not_exists_computablePred_notMem_pcpDependence_language
  ]
  corollaries := [
    Cslib.Language.PCPDependence.language_pcpLanguageGrammar,
    Cslib.Language.PCPDependence.isRightLinear_pcpLanguageGrammar,
    Cslib.Language.PCPDependence.primrec_pcpLanguageGrammar
  ]
  review := .recorded
  scope := "Formalizes Theorem 9.1 with `n = 4` and the system `D = pcpDependence` of entry \
    `pcp-dependence-system-undecidability` (the union over all PCP instances of the systems \
    `D_{U,V}` of the proof), with part (b) taking the regular language as input. A regular \
    language is given by a right-linear grammar presented as a `Cslib.Language.ListGrammar` \
    (initial nonterminal and list of rules over the nonterminals `ℕ`), through its `Primcodable` \
    instance; over a finite alphabet right-linear grammars generate exactly the regular \
    languages (`Cslib.ForMathlib.Language.isRegular_iff_exists_rightLinear`). Part (b) states \
    that no computable predicate `p` on grammars satisfies `p G ↔ L(G) ∉ D` for every \
    right-linear `G`; `p` may behave arbitrarily on grammars that are not right-linear. The \
    proof builds, primitive recursively in the PCP instance, a right-linear grammar generating \
    `L_{U,V}` and reduces from `not_computablePred_solvable`. The alphabet is `X = α ⊕ {¢, $, @}` \
    for a finite `Primcodable` type `α` with two distinct letters (for `α = Bool` this is the \
    proof's `X = {0, 1, ¢, $, @}`); finiteness is needed, since `L_{U,V}` contains all words \
    over `α`. Part (a) is the computable membership of every finite set given as a list of \
    words, stronger than the sets with fewer than `4` elements of the statement. The ambient \
    set is `X*`, not the statement's `X⁺`, as in the proof. Not covered: other presentations of \
    regular languages (DFAs, regular expressions), which have no `Primcodable` encoding in the \
    library; any computable translation from such a presentation to right-linear grammars \
    transfers the result."
