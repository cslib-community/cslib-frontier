/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ShuffleCodes

/-!
# Collected results: shuffle codes of index `n`
-/

register_result "shuffle-codes-of-index-n" where
  title := "Shuffle codes of index n: inclusions, hypercodes, and finiteness of regular and \
    context-free codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions (C_in), (C_on), (C_pn), (C_sn), (C_h); Fig. 6.1; Theorem 6.2(b)–(d)",
      locator := "Section 6, pp. 552–554" }
  ]
  theorems := [
    Cslib.Language.isHypercode_iff_forall_isShuffleFree_iShuffle,
    Cslib.Language.IsShuffleFree.finite_of_pShuffle_of_isRegular,
    Cslib.Language.IsShuffleFree.finite_of_sShuffle_of_isRegular,
    Cslib.Language.IsShuffleFree.finite_of_iShuffle_of_isRegular,
    Cslib.Language.IsShuffleFree.finite_of_oShuffle_of_isRegular,
    Cslib.Language.IsShuffleFree.finite_of_oShuffle_two_of_isContextFree,
    Cslib.Language.IsShuffleFree.finite_of_pShuffle_of_isContextFree,
    Cslib.Language.IsShuffleFree.finite_of_sShuffle_of_isContextFree,
    Cslib.Language.IsShuffleFree.finite_of_iShuffle_of_isContextFree,
    Cslib.Language.IsShuffleFree.finite_of_oShuffle_of_isContextFree
  ]
  corollaries := [
    Cslib.Language.isShuffleFree_pShuffle_one_iff,
    Cslib.Language.isShuffleFree_sShuffle_one_iff,
    Cslib.Language.isShuffleFree_iShuffle_one_iff,
    Cslib.Language.isShuffleFree_oShuffle_one_iff,
    Cslib.Language.IsShuffleFree.pShuffle_of_succ,
    Cslib.Language.IsShuffleFree.sShuffle_of_succ,
    Cslib.Language.IsShuffleFree.iShuffle_of_succ,
    Cslib.Language.IsShuffleFree.oShuffle_of_succ,
    Cslib.Language.IsShuffleFree.pShuffle_of_iShuffle,
    Cslib.Language.IsShuffleFree.sShuffle_of_iShuffle,
    Cslib.Language.IsShuffleFree.pShuffle_of_oShuffle,
    Cslib.Language.IsShuffleFree.sShuffle_of_oShuffle,
    Cslib.Language.IsShuffleFree.iShuffle_of_oShuffle_succ,
    Cslib.Language.IsShuffleFree.oShuffle_of_iShuffle_succ,
    Cslib.Language.IsShuffleFree.iShuffle_of_pShuffle_succ,
    Cslib.Language.IsShuffleFree.iShuffle_of_sShuffle_succ,
    Cslib.Language.IsShuffleFree.oShuffle_of_pShuffle_succ,
    Cslib.Language.IsShuffleFree.oShuffle_of_sShuffle_succ,
    Cslib.Language.IsShuffleFree.isOutfixFree_of_pShuffle,
    Cslib.Language.IsShuffleFree.isOutfixFree_of_sShuffle,
    Cslib.Language.IsShuffleFree.isOutfixFree_of_iShuffle,
    Cslib.Language.IsShuffleFree.isOutfixFree_of_oShuffle,
    Cslib.Language.IsShuffleFree.oShuffle_two_of_pShuffle,
    Cslib.Language.IsShuffleFree.oShuffle_two_of_sShuffle,
    Cslib.Language.IsShuffleFree.oShuffle_two_of_iShuffle,
    Cslib.Language.sublist_iff_exists_iShuffle
  ]
  review := .recorded
  scope := "Defines the four insertion relations of index `n` (`IShuffle`, `OShuffle`, \
    `PShuffle`, `SShuffle`) through lists of interleaved pairs, and the corresponding classes \
    of `iₙ`-, `oₙ`-, `pₙ`- and `sₙ`-codes as `IsShuffleFree`. Like the repository's \
    `IsPrefixFree`, these predicates do not exclude the empty word. Proves that index `1` gives \
    the prefix, suffix, infix and outfix codes, and all non-strict inclusions of the full \
    Fig. 6.1 diagram (each class decreasing in `n`, `iₙ ∪ oₙ ⊆ pₙ ∩ sₙ`, \
    `iₙ₊₁ ∪ oₙ₊₁ ⊆ iₙ ∩ oₙ`, `pₙ₊₁ ∪ sₙ₊₁ ⊆ iₙ ∩ oₙ`), that \
    shuffle codes of index `n ≥ 2` are outfix codes, hence Theorem 6.2(b) over finite \
    alphabets via Theorem 6.2(a), that shuffle codes of index `n ≥ 3` are `o₂`-codes, \
    Theorem 6.2(c), (d) via the Bar-Hillel pumping lemma, and that \
    hypercodes are the languages that are `iₙ`-codes for all `n`. Properness of the \
    inclusions (the separating languages of the source) is not formalized. Deviation: the \
    context-free finiteness theorems drop the source's standing finite-alphabet assumption, \
    which is not needed because a Mathlib `ContextFreeGrammar` has finitely many rules and \
    hence generates words over a finite set of terminals; the regular ones keep it, where it \
    is necessary. Extensions: the source assumes an alphabet with more than one letter \
    (p. 522) and indices starting at `1` (p. 516); the Lean statements admit empty and unary \
    alphabets and index `0`. Index `0` is harmless: freeness at index `1` implies freeness at \
    index `0` (`*_of_succ`)."
