<!-- Authors: Christian Reitwiessner -->

# Handbook of Formal Languages, Vol. 2, Ch. 6: Contextual Grammars and Formal Languages

Chapter-level formalization map for Andrzej Ehrenfeucht, Gheorghe Păun, and Grzegorz Rozenberg,
*"Contextual Grammars and Formal Languages"*, in Grzegorz Rozenberg and Arto Salomaa (eds.),
*Handbook of Formal Languages, Volume 2: Linear Modeling: Background and Application*, Chapter 6,
pp. 237–293, Springer, 1997 (bibliography key `EhrenfeuchtPaunRozenberg1997`, DOI
`10.1007/978-3-662-07675-0_6`; tracking issue
[#9974](https://github.com/cslib-community/cslib-frontier/issues/9974)).

**Source-inspection note.** Theorem numbers and page locators in the registry entries listed below
were checked against the Volume 2 scan linked from the
[Handbook coverage audit](rozenberg-salomaa-1997.md). The entries remain at `.recorded` pending an
independent non-author source check. Where a formal proof departs from the printed one (a different
witness, a characterization used in place of a grammar construction, or a gap in the printed
argument), the entry's `scope` says so.

**Conventions.** A contextual grammar is `Cslib.ContextualGrammar` in
[ContextualGrammar.lean](../CslibFrontier/Computability/Languages/ContextualGrammar.lean): finitely
many axioms and rules, each rule a selector language with a context. The chapter's families are
instances of `Cslib.IsContextualLanguage m F`, where `m` is the derivation mode (`.external` or
`.internal`) and `F` restricts the selectors: `IC`/`EC` take `F = (· = ⊤)`, `ICC`/`ECC` take any
`F`, and `ICC(FIN)`, `ICC(REG)`, `ECC(REG)` take finite or regular selectors. Total contextual
grammars (`TC`) are `Cslib.TotalContextualGrammar` in
[Total.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/Total.lean). The
registry groups cited below are in the files under
[CslibFrontierResults/Entries](../CslibFrontierResults/Entries) whose names start with
`Contextual`.

## Section-by-Section Coverage Map

| Section | Topic | Status | Registry groups and main Lean references |
|---|---|---|---|
| §2.1–§2.3 | Preliminaries, definitions, examples | **Covered** | `contextual-language-families-separations` (Theorem 2.1 witnesses, Corollaries 2.2–2.3), `contextual-languages-with-arbitrary-choice-not-context-free`, `two-b-language-internal-not-external-contextual`, `even-palindromes-not-internal-contextual` (EC ⊄ ICC), `total-contextual-languages-internal-bounded-step` (Definitions 2.1–2.2). |
| §2.4 | Necessary conditions: bounded steps, pumping, mix property, `Min` sets, slenderness, palindromes | **Covered** | Lemma 2.1 (`Cslib.isContextualLanguage_external_iff_hasExternalBoundedStep`), Lemma 2.2 (`Cslib.isTotalContextualLanguage_iff_hasInternalBoundedStep`), Corollary 2.2 (`L₁`, `L₂`, `L₃`, including `Cslib.Language.not_isTotalContextualLanguage_threeBlocks`), Lemma 2.3 (mix property), Lemmas 2.4–2.5 (`Cslib.IsContextualLanguage.internal_pumping`, `…external_pumping`), Lemma 2.6 (`Cslib.IsContextualLanguage.finite_minLevel`), Lemma 2.7 (`Cslib.IsContextualLanguage.not_isSlender_internal_withoutChoice`), Lemma 2.8 (`Cslib.Language.not_isContextualLanguage_internal_evenPalindromes`). |
| §2.5 | Position in the Chomsky hierarchy | **Partial** | Lemma 2.9 in both directions (`EC = LIN₁`: `Cslib.isContextualLanguage_external_withoutChoice_iff_exists_isLinOneGrammar`). The derivation-class inclusions `REG ⊆ ICC` and `CF ⊆ TC` follow from the constructions for Lemmas 2.10–2.11. The computable-choice inclusions `REG ⊆ ICCc` and `CF ⊆ TCc` are open in [#14868](https://github.com/cslib-community/cslib-frontier/issues/14868). Theorem 2.2 is covered by `Cslib.isRegular_iff_isContextualLanguage_internal_of_unary`. |
| §2.6 | Closure properties (Figure 2, Lemmas 2.12–2.13, Theorem 2.4) | **Partial** | Lemma 2.12 (`TC` and substitution), Lemma 2.13 (finite substitution for `EC` and `ECC`), Theorem 2.4 for all five families (right prolongation; the `ICC` part with a different witness). Figure 2: most cells of the `ECC` column; the `TC` column except inverse morphisms and shuffle; several cells of the `IC` and `EC` columns; union for `ICC`. Mirror image for `IC`, `EC`, `ICC` and `ECC` follows from `Cslib.IsContextualLanguage.reverse` in [ContextualGrammar.lean](../CslibFrontier/Computability/Languages/ContextualGrammar.lean). |
| §2.7 | Decision problems | **Partial** | Lemmas 2.14–2.15 (emptiness and finiteness criteria), Lemma 2.16 (`Cslib.ContextualGrammar.memDecide_eq_true_iff`, decidable membership with a decidable choice). The undecidability results, Lemmas 2.17–2.20, are not covered. |
| §3.1 | Grammars with restricted choice | **Partial** | Lemma 3.1 (`Cslib.IsContextualLanguage.internal_pumping_finite`), Lemma 3.3 (`IC ⊆ ICC(REG)`, `EC ⊆ ECC(REG)`, by `Cslib.IsContextualLanguage.mono_family` and regularity of the all-words selector), Lemma 3.4 first strict inclusion (`Cslib.Language.crossSerial_mem_iccReg_not_mem_iccFin`), `FIN = ECC(FIN)`, Definition 3.2 and Theorem 3.2 (`EC = ECC(0) ⊊ ECC(1)`, `ECC(k) ⊆ ECC(REG)`, in [BoundedChoice.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/BoundedChoice.lean)). Lemma 3.6 with its strictness (`ECC(REG) ⊊ LIN`: `Cslib.IsContextualLanguage.exists_isLinear_of_isRegular`, `Cslib.Language.abPlusA_isLinear_not_mem_eccReg`, in [RegularChoiceLinear.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/RegularChoiceLinear.lean)). Not covered: Lemma 3.2 (`ICC(CS) ⊆ CS`, `ICC(RE) ⊆ RE`) and the remaining strict inclusions of Lemmas 3.4–3.5 and Theorem 3.2. |
| §3.2–§3.3 | Internal grammars with finite choice (anti-AFL, representations of RE languages), external grammars with regular choice | **Not covered** | — |
| §4.1 | Deterministic contextual grammars | **Partial** | Theorem 4.1 (`Cslib.ContextualGrammar.IsDeterministic.isSlender_external`) and the remark that `a⁺b⁺` is a deterministic internal language that is not slender (`Cslib.ContextualGrammar.not_isSlender_language_plusPlus`). |
| §4.2 | One-sided contexts | **Partial** | In [OneSided.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/OneSided.lean): Theorem 4.3, item 2, `rEC ⊂ rlEC ⊆ REG ∩ EC` (the Handbook does not claim the last inclusion strict) (`Cslib.ContextualGrammar.isRegular_language_external_of_isOneSided`, `Cslib.Language.starThen_mem_oneSided_not_mem_rightSided`), and item 4: `rECC(REG) ⊊ REG` (`Cslib.ContextualGrammar.isRegular_language_external_of_isRightSided`) and `rlECC(REG) ⊊ LIN` (`Cslib.IsContextualLanguage.exists_isLinear_of_isRegular`, `Cslib.Language.abPlusA_isLinear_not_mem_eccReg`). Item 5: `rECC - CF ≠ ∅` (`Cslib.Language.prefixesMarkedTriples_mem_rightSided_not_isContextFree`, in [RightSidedChoice.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/RightSidedChoice.lean)) and `rlECC(REG) - REG ≠ ∅` (`Cslib.Language.parityStaircase_mem_oneSided_not_isRegular`, each with a witness of our own; the latter is in [OneSidedLinear.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/OneSidedLinear.lean)). In [TotalOneSided.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/TotalOneSided.lean): item 7, `rlTC = rTC` (`Cslib.TotalContextualGrammar.exists_isRightSided_language_eq`), the one-sided IBS property of `rlTC` (`Cslib.TotalContextualGrammar.IsOneSided.hasOneSidedBoundedStep`), and item 1, `EC - rlTC ≠ ∅` and `IC - rlTC ≠ ∅` (`Cslib.Language.wrapCenter_mem_withoutChoice_not_oneSidedTotal`, with a witness of our own). From item 3, `rlIC = rIC` (`Cslib.ContextualGrammar.language_internal_withoutChoice_rightSided`), `rlIC ⊆ CF` (`Cslib.ContextualGrammar.isContextFree_language_internal_withoutChoice_of_oneSided`, in [RightSidedInternal.lean](../CslibFrontier/Computability/Languages/ContextualGrammar/RightSidedInternal.lean)), and `rlIC - LIN ≠ ∅` (`Cslib.Language.insertAB_mem_rightSided_not_isLinear`, the Dyck language, with a witness of our own, via the pumping lemma for linear grammars `ContextFreeGrammar.IsLinear.pumping` in [LinearPumping.lean](../CslibFrontier/Computability/Languages/LinearPumping.lean)). From item 6, `REG ⊊ rICC` (`Cslib.exists_rightSided_internal_of_isRegular`, `Cslib.Language.insertAB_mem_rightSided_not_isRegular`). The strictness of `rlIC ⊂ CF ∩ IC`, the rest of item 6, and Theorem 4.4 are not covered. |
| §4.3–§4.5 | Leftmost derivation, parallel derivation, maximal and minimal use of selectors | **Not covered** | — |
