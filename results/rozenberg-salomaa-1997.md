<!-- Authors: Christian Reitwiessner -->

# Handbook of Formal Languages (1997) coverage audit

Grzegorz Rozenberg and Arto Salomaa, eds., *Handbook of Formal Languages*, first edition,
Springer, 1997 (`RozenbergSalomaa1997`). Page locators below use the printed numbering in each volume.

- [Volume I, Word, Language, Grammar](https://link.springer.com/book/10.1007/978-3-642-59136-5) ([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/1.pdf), SHA-256 `10c9ada5ed1f981a5dd3b0ca85f84686d797216ffa54a1b6e1cb3768e2a83bab`).
- [Volume II, Linear Modeling: Background and Application](https://link.springer.com/book/10.1007/978-3-662-07675-0) ([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/2.pdf), SHA-256 `cf68ad2a00723dffa55e8b7d2751b98070aadc240e6a49ae2f91bd49d40242bd`).
- [Volume III, Beyond Words](https://link.springer.com/book/10.1007/978-3-642-59126-6) ([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/3.pdf), SHA-256 `fdcae6e1b4dca4350dd03f02290f678899c84de4428fa8851eb9248f8597f4fa`).

**Scope.** This initial audit counts selected reusable statements from the three volumes,
including existing matches and open targets. The Books statistics count these audited rows.
The combined statistics pool audited rows from each registered audit, and the Handbook percentage
uses only this selected set. For the chapter charts, the three volumes are numbered consecutively
(I: 1–12, II: 13–23, III: 24–33). Each heading also gives the original volume and chapter. The [Handbook project issue](https://github.com/cslib-community/cslib-frontier/issues/9974)
tracks all 33 chapters and further work.

**Library snapshot.** Source inspection of Frontier `c55411079bb22b01a2785c9e9fbde0b0d79918cd`
and the pinned CSLib and Mathlib revisions in [lake-manifest.json](../lake-manifest.json).
`Not located` records the outcome of that search. `Partial` identifies the covered portion or
weaker model. The mapping is based on reading statements, without a new Lean build for the audit.

## Chapter 2: I.2 Regular Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 2 Theorem 4.1, Closure properties of regular languages | Theorem | 88 | **Covered.** Pinned CSLib proves `IsRegular.add`, `IsRegular.inf`, `IsRegular.compl`, `IsRegular.mul`, `IsRegular.kstar`, and `IsRegular.reverse` in `Cslib.Computability.Languages.RegularLanguage`. |
| I ch. 2 Theorem 4.7, Myhill–Nerode characterization of regularity | Theorem | 93 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.iff_finite_nerodeQuotient` in `Cslib.Computability.Languages.MyhillNerode`. |
| I ch. 2 Theorem 4.8, Minimum number of DFA states | Theorem | 93 | **Covered.** Pinned CSLib's `Cslib.Language.dfa_num_state_min` gives the Nerode quotient size as a lower bound for any accepting DFA. `Cslib.Language.nerodeCongruenceDA_language_eq` attains that size using the quotient as the state type, which is finite by `Cslib.Language.IsRegular.finite_nerodeQuotient`. |

## Chapter 3: I.3 Context-Free Languages and Pushdown Automata

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 3 Theorem 2.6, Parikh's theorem for context-free languages | Theorem | 123 | **Not located.** The target is semilinearity for arbitrary context-free languages over finite alphabets. The [regular-language milestone](https://github.com/cslib-community/cslib-frontier/pull/14920) addresses a strict subclass. [Context-free target](https://github.com/cslib-community/cslib-frontier/issues/14837). |
| I ch. 3 Theorem 3.1, Effective Chomsky normal form conversion | Theorem | 124 | **Partial.** [ChomskyNormalForm.lean](../CslibFrontier/Computability/Languages/ChomskyNormalForm.lean) gives `ChomskyNormalFormGrammar.toCFG` and its semantics. The effective normalization of an arbitrary CFG is [open](https://github.com/cslib-community/cslib-frontier/issues/14911). |
| I ch. 3 Theorem 3.2, Effective quadratic Greibach normal form conversion | Theorem | 126 | **Not located.** [Tracked construction](https://github.com/cslib-community/cslib-frontier/issues/14885). |
| I ch. 3 Theorem 4.2, Chomsky–Schützenberger characterization via Dyck languages | Theorem | 135 | **Not located.** The characterization in both directions is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14882). |
| I ch. 3 Theorem 5.1, CFG and nondeterministic PDA equivalence | Theorem | 141 | **Partial.** [MPDA/Basic.lean](../CslibFrontier/Computability/Automata/MPDA/Basic.lean) supplies nondeterministic stack semantics. The chapter's single-stack model with silent steps and both CFG translations are [tracked](https://github.com/cslib-community/cslib-frontier/issues/14883). |
| I ch. 3 Theorem 5.2, Deterministic context-free languages are closed under complement | Theorem | 145 | **Not located.** [DeterministicContextFree.lean](../CslibFrontier/Computability/Languages/DeterministicContextFree.lean) defines the class. [Closure target](https://github.com/cslib-community/cslib-frontier/issues/14886). |
| I ch. 3 Theorem 5.3, Regularity of stack contents along accepting PDA runs | Theorem | 151 | **Not located.** The theorem for regular acceptance conditions is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14889). |

## Chapter 4: I.4 Aspects of Classical Language Theory

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 4 Theorem 2.8, Context-sensitive grammars and linear-bounded automata | Theorem | 193 | **Not located.** The bidirectional equivalence with nondeterministic linear-bounded automata is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14887). |

## Chapter 5: I.5 L Systems

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 5 Theorem 4.5, Decidability of morphic equivalence on a D0L language | Theorem | 287 | **Not located.** The decision theorem and its application to sequence equivalence are [tracked](https://github.com/cslib-community/cslib-frontier/issues/14906). |

## Chapter 6: I.6 Combinatorics of Words

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 6 Theorem 6.2, Critical Factorization Theorem | Theorem | 382 | **Source issue.** A nonempty proper prefix cannot have length less than the period for period-one words. The printed strict bound needs a boundary qualification, discussed in the [result issue](https://github.com/cslib-community/cslib-frontier/issues/14888). |

## Chapter 7: I.7 Morphisms

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 7 Theorem 6.1, Ehrenfeucht's finite test-set theorem | Theorem | 478 | **Not located.** [Finite test-set target](https://github.com/cslib-community/cslib-frontier/issues/14890). |

## Chapter 9: I.9 Semirings and Formal Power Series

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 9 Corollary 4.14, Rational series and finite weighted automata | Corollary | 631 | **Partial.** [Weighted/Rep.lean](../CslibFrontier/Computability/Automata/Weighted/Rep.lean) gives `Rep` and closure under proper star. The source's full star over an ω-continuous semiring and the normalized-automaton characterization are [tracked](https://github.com/cslib-community/cslib-frontier/issues/14891). |

## Chapter 10: I.10 Syntactic Semigroups

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 10 Corollary 4.8, Eilenberg's variety correspondence | Corollary | 696 | **Not located.** CSLib has syntactic monoids and finite recognition. The correspondence between language varieties and varieties of finite semigroups is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14892). |

## Chapter 14: II.2 Parsing of Context-Free Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| II ch. 2 Schema 3.9, CYK recognition in Chomsky normal form | Algorithm | 71 | **Covered.** [CYK/Basic.lean](../CslibFrontier/Algorithms/Lean/CYK/Basic.lean) gives executable `cyk` and `cyk_eq_true_iff` for grammars provided in CNF. |
| II ch. 2 Schema 3.11, Canonical Earley parsing schema | Algorithm | 72–74 | **Not located.** [Earley recognition and correctness](https://github.com/cslib-community/cslib-frontier/issues/14898) is tracked separately from CYK. |

## Chapter 21: II.9 Automata for Matching Patterns

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| II ch. 9 Corollary 7.4, State bound for partial suffix automata | Corollary | 439 | **Not located.** Existing KMP and Aho–Corasick implementations concern different automata. [Suffix automaton target](https://github.com/cslib-community/cslib-frontier/issues/14896). |

## Chapter 22: II.10 Symbolic Dynamics and Finite Automata

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| II ch. 10 Proposition 2.2, Sofic shifts and recognizable block languages | Proposition | 467–468 | **Not located.** The two-sided shift and recognizable-block-language correspondence is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14897). |
| II ch. 10 Theorem 12.2, Krieger embedding theorem | Theorem | 503 | **Source issue.** The printed statement omits mixing of the target shift of finite type. The [corrected target](https://github.com/cslib-community/cslib-frontier/issues/14907) follows [Krieger's original Theorem 3](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/on-the-subsystems-of-topological-markov-chains/1A63D60F432986459082642274B03DB3). |

## Chapter 24: III.1 Tree Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 1 Proposition 6.2, Regular tree grammars generate exactly the recognizable tree languages | Proposition | 15 | **Partial.** [Tree/Basic.lean](../CslibFrontier/Computability/Automata/Tree/Basic.lean) provides the ranked trees and bottom-up recognizers. The regular tree grammar equivalence is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14899). |
| III ch. 1 Propositions 14.2–14.3, Context-free languages as yields of recognizable tree languages | Proposition | 33 | **Not located.** The two yield constructions share the [production-tree work](https://github.com/cslib-community/cslib-frontier/issues/14913) and are [tracked together](https://github.com/cslib-community/cslib-frontier/issues/14909). |

## Chapter 27: III.4 Two-Dimensional Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 4 Theorem 8.2, Tiling recognition and existential MSO on finite pictures | Theorem | 249 | **Not located.** Existing whole-plane Wang tilings and general monadic logic lack this finite rectangular recognition equivalence. [Tracked result](https://github.com/cslib-community/cslib-frontier/issues/14908). |

## Chapter 28: III.5 Basics of Term Rewriting

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 5 Theorem 3.1, Critical Pair Lemma | Lemma | 280 | **Not located.** The term-rewriting local-confluence criterion is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14902). |

## Chapter 29: III.6 ω-Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 6 Theorem 4.1, Closure of the ω-Kleene closure of a language family | Theorem | 369 | **Partial.** Pinned CSLib's `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow` and regular ω-language closure lemmas cover the regular setting. The result for general abstract families is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14901). |

## Chapter 30: III.7 Languages, Automata, and Logic

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 7 Theorem 3.1, MSO on finite words and regular languages | Theorem | 396 | **Partial.** `Cslib.Logic.WordMSO.definable_iff_isRegular` in [OfRegular.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/OfRegular.lean) gives the equivalence on finite alphabets. The source also requires effective conversions, while `dfaSentence` is noncomputable. |
| III ch. 7 Theorem 3.6, MSO on finite trees and finite tree automata | Theorem | 402 | **Partial.** [Tree/Basic.lean](../CslibFrontier/Computability/Automata/Tree/Basic.lean) provides the recognizers and their Boolean closure. The MSO correspondence is [tracked](https://github.com/cslib-community/cslib-frontier/issues/14912). |
| III ch. 7 Theorem 4.4, McNaughton–Papert equivalence | Theorem | 412 | **Covered.** `Cslib.Logic.WordMSO.foDefinable_iff_isStarFree` in [McNaughtonPapert.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/McNaughtonPapert.lean) gives the equivalence for first-order logic with order and letter predicates. |
| III ch. 7 Theorem 5.4, Effective Büchi and MSO equivalence on infinite words | Theorem | 425 | **Partial.** [BuchiOmega.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/BuchiOmega.lean) proves `omegaDefinable_iff_isRegular` and gives executable `sentenceToFinBuchi`. The construction `buchiSentence` in the reverse direction is noncomputable. |
| III ch. 7 Theorem 6.8, Decidability of S2S | Theorem | 446 | **Not located.** The finite parity-game solver and the S1S decision procedure do not establish S2S. [Infinite-tree result](https://github.com/cslib-community/cslib-frontier/issues/14900). |

## Chapter 31: III.8 Partial Commutation and Traces

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 8 Proposition 2.5, Unique Foata normal form for traces | Proposition | 464 | **Not located.** [Trace quotient and normal-form target](https://github.com/cslib-community/cslib-frontier/issues/14903). |
