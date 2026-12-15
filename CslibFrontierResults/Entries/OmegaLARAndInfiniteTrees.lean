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
  title := "Gurevich–Harrington Latest Appearance Record: equivalence of deterministic Muller, \
    max-parity, and Streett ω-automata"
  topic := "automata theory"
  sources := [
    { paper := GurevichHarrington1982, theorem := unverified, locator := unverified },
    { paper := Thomas1990, theorem := unverified, locator := unverified },
    { paper := Thomas1997,
      theorem := "Theorem 6.1 (LAR / order-vector with hit, stated for Muller tree automata) \
        and Proposition 5.1",
      locator := "Vol. 3, Ch. 7, §5.1, p. 417 and §6.1, pp. 433–434" }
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
  scope := "Over any alphabet Type*, compiles any finite-state deterministic Muller automaton to \
    an equivalent deterministic max-parity automaton on the structured Latest Appearance Record \
    state space DA.LARState State (DA.Muller.toParity), and proves language-exact complementation \
    and conversions across deterministic max-parity, Rabin, Streett, and Muller ω-automata \
    (DA.exists_muller_iff_parity, DA.exists_muller_iff_streett), composing with McNaughton's \
    theorem (Cslib.ωLanguage.IsRegular.iff_da_muller in Omega/McNaughton.lean, #15169) to obtain \
    IsRegular.iff_da_parity and IsRegular.iff_da_streett. Handbook 3.7 word-MSO and S1S \
    decidability are already covered by Cslib.Logic.WordMSO.sentenceToFinBuchi and \
    Cslib.Logic.WordMSO.decidableS1SValid; finite ranked-tree MSO (Theorem 3.6) is tracked in \
    #14912, and Rabin infinite-tree complementation and S2S decidability in #14900. The \
    Thomas1997 locators were checked against the printed Handbook (Theorem 6.1 there is the tree \
    version of the same LAR construction); other primary-source theorem numbers and page \
    locators remain unverified."

register_result "rabin-infinite-tree-automata" where
  title := "Infinite binary tree automata: parity-game emptiness, Rabin's regular-tree basis \
    theorem, non-determinizability, and Büchi vs. parity separation"
  topic := "automata theory"
  sources := [
    { paper := Rabin1969, theorem := unverified, locator := unverified },
    { paper := Rabin1970, theorem := unverified, locator := unverified },
    { paper := EmersonJutla1991, theorem := unverified, locator := unverified },
    { paper := Thomas1997,
      theorem := "Theorem 6.6 (Rabin Basis Theorem), Example 6.4, and Examples 6.1–6.2",
      locator := "Vol. 3, Ch. 7, §6.1, p. 432 and §6.2, pp. 438, 444" }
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
  review := .recorded
  scope := "Automata on infinite full binary trees InfTree α := List Bool → α, kept separate from \
    finite ranked trees RTree. Proves emptiness reduction to parity games over arbitrary state and \
    alphabet types (nonempty_iff_mem_winEven) and computable decidability via \
    ParityGame.zielonkaEven, Rabin's regular-tree basis theorem for finite-state parity tree \
    automata over arbitrary alphabets (exists_regularTree_of_nonempty), non-determinizability \
    against arbitrary deterministic top-down tree automata, and Rabin's separation showing \
    nondeterministic Büchi tree automata are not complement-closed and are strictly weaker than \
    parity tree automata. Handbook 3.7 word-MSO / S1S coverage is provided by \
    Cslib.Logic.WordMSO.sentenceToFinBuchi and Cslib.Logic.WordMSO.decidableS1SValid, and \
    McNaughton–Safra determinization is covered by \
    CslibFrontier.Computability.Automata.Omega.McNaughton (#15169); deferred targets are tracked \
    in #14900 (Rabin complementation 6.3, tree MSO 6.7, S2S decidability 6.8) and #14912 (finite \
    ranked-tree MSO Theorem 3.6). The Thomas1997 locators were checked \
    against the printed Handbook; the chapter does not treat non-determinizability, which rests on \
    the other sources, whose theorem numbers and locators remain unverified."
