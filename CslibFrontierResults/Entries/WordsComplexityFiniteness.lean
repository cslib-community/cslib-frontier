/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.MorseHedlund
import CslibFrontier.Foundations.Combinatorics.Words.PatternSeparation
import CslibFrontier.Computability.Languages.RelationOrder

/-!
# Collected results: subword complexity of ultimately periodic words, separating patterns, and
the relation ordering on finite sets of words
-/

register_result "ultimately-periodic-iff-bounded-complexity" where
  title := "An infinite word is ultimately periodic iff its subword complexity is bounded"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Corollary 9.1",
      locator := "Section 9.1, p. 425; g_w defined pp. 423–424" }
  ]
  theorems := [Cslib.Combinatorics.Words.isEventuallyPeriodic_iff_factorComplexity_bounded]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-edemaine-source-25576 at commit 9cec681937 against ChoffrutKarhumaki1997 (first edition, \
    Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab), printed pp. 332, 376 and 423–425: SOURCE PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#pullrequestreview-6583246865). \
    Separate-context authoring-fleet check (Claude Code) by claude-source-25576 at commit \
    9cec681937, printed pp. 376 and 423–425 read from rendered page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#issuecomment-8280343715). Merged \
    as commit 1762fa56b9 (#25576). This entry file and the three modules of #25576 are \
    byte-identical between commit 9cec681937 and main at commit fd63ddd5c2 except for the later \
    wording-only commit f5bd39bab0, which rewrote the scope of relation-order-well-founded and the \
    docstring of wellFounded_relationsLT and does not touch this entry or its module. Within their \
    CslibFrontier import closure, main differs from the check heads only by new lemmas added to \
    Power.lean and Period.lean before the merge, with no existing line changed."
  scope := "g_w bounded is stated as: there is B such that for every n all factors \
    wordSlice w i n of length n lie in a Finset of at most B words; over a finite alphabet this \
    is g_w(n) ≤ B for all n. The source assumes a finite alphabet with at least two letters; the \
    Lean statement holds over every alphabet. Ultimately periodic is IsEventuallyPeriodic \
    (preperiod N, period p ≥ 1). The bounded-to-periodic direction uses the existing \
    morse_hedlund_eventuallyPeriodic_iff; the other direction (factors of length n start \
    below N + p) is new."

register_result "morse-hedlund-unbounded-complexity" where
  title := "Unbounded subword complexity is at least n + 1 (Morse–Hedlund)"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 9.1",
      locator := "Section 9.1, p. 425" }
  ]
  theorems := [Cslib.Combinatorics.Words.succ_le_card_of_factorComplexity_unbounded]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-edemaine-source-25576 at commit 9cec681937 against ChoffrutKarhumaki1997 (first edition, \
    Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab), printed pp. 332, 376 and 423–425: SOURCE PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#pullrequestreview-6583246865). \
    Separate-context authoring-fleet check (Claude Code) by claude-source-25576 at commit \
    9cec681937, printed pp. 423–425 read from rendered page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#issuecomment-8280343715). Merged \
    as commit 1762fa56b9 (#25576). This entry file and the three modules of #25576 are \
    byte-identical between commit 9cec681937 and main at commit fd63ddd5c2 except for the later \
    wording-only commit f5bd39bab0, which rewrote the scope of relation-order-well-founded and the \
    docstring of wellFounded_relationsLT and does not touch this entry or its module. Within their \
    CslibFrontier import closure, main differs from the check heads only by new lemmas added to \
    Power.lean and Period.lean before the merge, with no existing line changed."
  scope := "Hypothesis: g_w is not bounded, in the Finset-cover form of \
    ultimately-periodic-iff-bounded-complexity. Conclusion: every Finset containing all factors \
    of length n has at least n + 1 elements, for every n (the source states n ≥ 1), over every \
    alphabet (the source assumes a finite alphabet with at least two letters). The proof combines \
    Corollary 9.1 with the existing morse_hedlund_eventuallyPeriodic_iff, as the source's proof \
    does (a plateau g_w(n + 1) = g_w(n) forces ultimate periodicity)."

register_result "patterns-separating-alphabets-one-two" where
  title := "xxx separates the 1- and 2-letter alphabets, xx the 2- and 3-letter alphabets"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Proposition 8.8, cases i = 1 and i = 2 only",
      locator := "Section 8.6, p. 422; avoidability defined p. 338" }
  ]
  theorems := [Cslib.Word.exists_pattern_separating_fin_succ]
  corollaries := [
    Cslib.Word.isUnavoidableFor_fin_one_cube,
    Cslib.Word.not_isUnavoidableFor_fin_two_cube,
    Cslib.Word.isUnavoidableFor_fin_two_square,
    Cslib.Word.not_isUnavoidableFor_fin_three_square
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-edemaine-source-25576 at commit 9cec681937 against ChoffrutKarhumaki1997 (first edition, \
    Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab), printed pp. 337–338, 413 and 422: SOURCE PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#pullrequestreview-6583246865). \
    Separate-context authoring-fleet check (Claude Code) by claude-source-25576 at commit \
    9cec681937, printed pp. 337–338 and 422 read from rendered page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#issuecomment-8280343715). Merged \
    as commit 1762fa56b9 (#25576). This entry file and the three modules of #25576 are \
    byte-identical between commit 9cec681937 and main at commit fd63ddd5c2 except for the later \
    wording-only commit f5bd39bab0, which rewrote the scope of relation-order-well-founded and the \
    docstring of wellFounded_relationsLT and does not touch this entry or its module. Within their \
    CslibFrontier import closure, main differs from the check heads only by new lemmas added to \
    Power.lean and Period.lean before the merge, with no existing line changed."
  scope := "Covers Proposition 8.8 for i = 1 (P₁ = xxx) and i = 2 (P₂ = xx, named on p. 422) \
    only; the case i = 3 (the pattern ABwBCxCAyBAzAC of [BMT], which needs the bound 131293 and a \
    morphic word avoiding it) is NOT covered. The source does not name P₁; xxx is our choice. \
    Unavoidable over k letters is IsUnavoidableFor on all words over Fin k (only finitely many \
    words fail to reflect the pattern under a non-erasing morphism); by the equivalence noted \
    on p. 338 this is the negation of avoidance by an infinite word. Avoidance of xxx over two \
    letters uses the prefixes of the Thue–Morse word (thueMorse_overlapFree_and_cubeFree), \
    avoidance of xx over three letters the ternary square-free words of SquareFree.lean, and \
    unavoidability of xx over two letters binary_square_threshold_four."

register_result "relation-order-well-founded" where
  title := "The strict part of the relation quasi-ordering ≼_r on finite sets of words is \
    well-founded"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 7.8, descending half only (no infinite strictly descending chain)",
      locator := "Section 7.8, p. 405" }
  ]
  theorems := [Cslib.Language.wellFounded_relationsLT]
  corollaries := [
    Cslib.Language.RelationsLE.refl,
    Cslib.Language.RelationsLE.trans,
    Cslib.Language.exists_wordRelations_succ_subset
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-edemaine-source-25576 against ChoffrutKarhumaki1997 (first edition, Vol. 1, Ch. 6; scan \
    SHA-256 10c9ada5…a83bab), printed pp. 340–341, 390–391, 400 and 405: SOURCE OBJECTION at \
    commit 9cec681937 on the scope and docstring wording only, with the Lean statement matching \
    the descending result \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#pullrequestreview-6583246865); \
    after the wording fix in commit f5bd39bab0, SOURCE PASS at commit f5bd39bab0 \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#issuecomment-8304153528). \
    Separate-context authoring-fleet check (Claude Code) by claude-source-25576 at commit \
    9cec681937, printed pp. 340–341, 390–391 and 404–405 read from rendered page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/25576#issuecomment-8280343715). Commit \
    f5bd39bab0 changed only this scope and the docstring of wellFounded_relationsLT, no Lean \
    statement or proof. Merged as commit 1762fa56b9 (#25576). This entry file and the three \
    modules of #25576 are byte-identical between commit f5bd39bab0 and main at commit fd63ddd5c2. \
    Within their CslibFrontier import closure, main differs from the check heads only by new \
    lemmas added to Power.lean and Period.lean before the merge, with no existing line changed."
  scope := "RelationsLE X Y is X ≼_r Y: a bijection φ : X ≃ Y such that every equation over \
    the unknowns X satisfied by φ(X) is satisfied by X (R_φ(X) ⊆ R_X). Theorem 7.8 says every \
    ≼_r-chain is finite, which the text after it reads as: ≼_r and its reverse are \
    well-founded. Read literally for a quasi-order it is false (e.g. {aᵏ, bᵏ}, k ≥ 1, are \
    pairwise ≼_r-equivalent), so chains are taken strictly. Only the descending half is proved: \
    there is no infinite strictly descending chain, by the Noetherian argument from Theorem 7.5 \
    (exists_finite_equivalent_subsystem). The ascending half (no infinite strictly ascending \
    chain) is NOT covered: it does not follow by the same argument and the chapter gives no \
    proof. The source defines ≼_r on Fin(Σ*) (Section 7.1, p. 391), which already admits the \
    empty word, and Theorem 7.8 uses that quasi-order; the restriction to nonempty words \
    (X ⊆ Σ⁺) appears only in the ordered-set preliminaries on p. 341. The only generalization is \
    to arbitrary alphabets (the source takes Σ finite)."
