/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Omega.LAR
import CslibFrontier.Computability.Automata.Tree.Infinite

/-! # Collected results: LAR ω-automata conversions and infinite-tree automata (Handbook 3.7) -/

register_result "gurevich-harrington-lar-parity" where
  title := "Latest appearance records for ω-words: equivalence of deterministic Muller, \
    max-parity, and Streett ω-automata"
  topic := "automata theory"
  original := true
  sources := [
    { paper := GurevichHarrington1982,
      theorem := "Definition of Exposure and the later appearance record",
      locator := "STOC 1982, Section 2, p. 62" },
    { paper := Thomas1996Kiel,
      theorem := "Definition 5.1 and Theorem 5.4 (ω-words); Definition 6.4, Theorem 6.5, \
        and Remark 6.6 (tree parity and order-vectors with hit)",
      locator := "Kiel Bericht 9607 (May 1996), Sections 5.1–5.2 pp. 28–31 and 6.1 pp. 45–47" }
  ]
  theorems := [
    Cslib.Automata.DA.Muller.toParity_language_eq,
    Cslib.Automata.DA.exists_muller_iff_parity,
    Cslib.Automata.DA.exists_muller_iff_streett,
    Cslib.ωLanguage.IsRegular.iff_da_parity,
    Cslib.ωLanguage.IsRegular.iff_da_streett
  ]
  corollaries := [
    Cslib.Automata.DA.Parity.compl_language_eq,
    Cslib.Automata.DA.Parity.toRabin_language_eq,
    Cslib.Automata.DA.Parity.toStreett_language_eq,
    Cslib.Automata.DA.Streett.toMuller_language_eq
  ]
  review := .recorded
  reviewNote := "Attribution and versions: see manual/sources/omega-lar.md. The cited passages \
    are background; the published Handbook chapters and Büchi's original paper were not checked."
  scope := "Independent deterministic word adaptation, not a claim of historical novelty. \
    The record update comes from Gurevich–Harrington, the hit index from Büchi via Thomas. \
    DA.Muller.toParity is noncomputable and uses move-to-front and max-even parity. \
    It preserves ω-languages over any Symbol : Type* with finite state, not tree languages. \
    Acceptance recodings and complementation are separate; the ω-regularity characterizations \
    compose the conversions with McNaughton's theorem. Related Handbook 3.7 word-MSO and S1S \
    decidability are covered by Cslib.Logic.WordMSO.sentenceToFinBuchi and \
    Cslib.Logic.WordMSO.decidableS1SValid; finite ranked-tree MSO (Theorem 3.6) is proved as \
    Cslib.Logic.TreeMSO.definable_iff_isRegular, and Rabin infinite-tree complementation and \
    S2S decidability as Cslib.Automata.Tree.ParityTreeAutomaton.language_compl and \
    Cslib.Logic.S2S.s2sValidTest_eq_true_iff."

register_result "rabin-infinite-tree-automata" where
  title := "Infinite binary tree automata: parity-game emptiness, Rabin's regular-tree basis \
    theorem, non-determinizability, and Büchi vs. parity separation"
  topic := "automata theory"
  sources := [
    { paper := Rabin1969,
      theorem := "Theorem 1.3 (union), Theorem 1.4 (projection), and Theorem 1.6 (decidability \
        of emptiness)",
      locator := "Trans. AMS 141 (1969), Section 1.4 pp. 6-7 and Section 3.12 pp. 32-34" },
    { paper := Thomas1997,
      theorem := "Examples 6.2-6.3 (Buchi tree non-closure and strict weakness), Example 6.12 \
        (emptiness game), Definition 6.17 (regular tree), and Theorem 6.18 (Rabin Basis Theorem \
        and emptiness decidability)",
      locator := "Kiel Bericht 9607 (May 1996 preprint of Handbook Vol. 3 Ch. 7), Section 6.1 \
        pp. 44-45, Section 6.2 pp. 51 and 56-57 (PDF pp. 47-48, 54, 59-60)" }
  ]
  theorems := [
    Cslib.Automata.Tree.ParityTreeAutomaton.nonempty_iff_mem_winEven,
    Cslib.Automata.Tree.ParityTreeAutomaton.exists_regularTree_of_nonempty,
    Cslib.Automata.Tree.ParityTreeAutomaton.decideNonempty_eq_true_iff,
    Cslib.Automata.Tree.exists_buchiTree_not_detTree,
    Cslib.Automata.Tree.not_buchiTree_finTrue,
    Cslib.Automata.Tree.buchiTree_not_closed_compl,
    Cslib.Automata.Tree.buchiTree_strictly_weaker_parityTree
  ]
  corollaries := [
    Cslib.Automata.Tree.ParityTreeAutomaton.language_union,
    Cslib.Automata.Tree.ParityTreeAutomaton.language_map,
    Cslib.Automata.Tree.BuchiTreeAutomaton.language_toParity,
    Cslib.Automata.Tree.InfTree.isRegularTree_ofGenerator
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Rabin1969 \
    (Trans. AMS 141:1-35, 35 pp., Wayback archive \
    https://web.archive.org/web/2020if_/https://www.ams.org/journals/tran/1969-141-00/\
    S0002-9947-1969-0246760-1/S0002-9947-1969-0246760-1.pdf, SHA-256 b1dda0bfffd56b65; real DOI \
    10.1090/S0002-9947-1969-0246760-1) and Thomas1997 Kiel Bericht 9607 preprint (May 1996, \
    75 pp., Wayback archive \
    https://web.archive.org/web/20060518014755if_/http://www.cs.uiuc.edu:80/class/fa05/\
    cs598mp/LangAutomataLogic.pdf, SHA-256 d700728fc5d5c282; published Springer Handbook \
    pagination not checked): verified all 7 theorems and 4 corollaries; populated verified \
    Rabin1969 and Thomas1997 locators and moved unretrieved Rabin1970 and EmersonJutla1991 out \
    of sources into scope. Follow-ups outside registry files: dead 404 DOIs in references.bib \
    for Rabin1969/Rabin1970 and Rabin1969 vs Rabin 1972 regular-tree basis docstrings in \
    Infinite.lean."
  scope := "Automata on infinite full binary trees InfTree α := List Bool → α, kept separate from \
    finite ranked trees RTree. Proves emptiness reduction to parity games over arbitrary state and \
    alphabet types (nonempty_iff_mem_winEven) and computable decidability via \
    ParityGame.zielonkaEven, Rabin's regular-tree basis theorem (originally Rabin 1972, cited via \
    Thomas1997 Theorem 6.18 / Handbook Theorem 6.6; not proved in Rabin1969, which proves \
    emptiness decidability via WS2S) for finite-state parity tree automata over arbitrary \
    alphabets (exists_regularTree_of_nonempty, stated existentially/noncomputably over arbitrary \
    α rather than effectively as in Thomas1997 Theorem 6.18), non-determinizability against \
    arbitrary deterministic top-down tree automata (exists_buchiTree_not_detTree, standard \
    example absent from Section 6 of the May 1996 Bericht 9607 preprint), and Rabin's separation \
    showing nondeterministic Büchi tree automata are not complement-closed and are strictly \
    weaker than parity tree automata. Handbook 3.7 word-MSO / S1S coverage is provided by \
    Cslib.Logic.WordMSO.sentenceToFinBuchi and Cslib.Logic.WordMSO.decidableS1SValid, and \
    McNaughton-Safra determinization is covered by \
    CslibFrontier.Computability.Automata.Omega.McNaughton (#15169); Rabin complementation 6.3 \
    (Cslib.Automata.Tree.ParityTreeAutomaton.language_compl), tree MSO 6.7 \
    (Cslib.Logic.S2S.definable_iff_isRabinTreeRegular), S2S decidability 6.8 \
    (Cslib.Logic.S2S.s2sValidTest_eq_true_iff) and finite ranked-tree MSO Theorem 3.6 \
    (Cslib.Logic.TreeMSO.definable_iff_isRegular) are proved in separate modules. Historical \
    credits Rabin1970 and EmersonJutla1991 (and published Springer Handbook pagination of \
    Thomas1997) were not directly retrieved and are excluded from sources."
