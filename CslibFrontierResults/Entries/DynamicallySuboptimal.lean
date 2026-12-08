/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear
import CslibFrontier.DataStructure.SplayTree.Geometry.Traversal

/-!
# Collected results: linear visibility and Geometric Greedy BST bounds

Registers the headline theorems from [Zhou2026DynamicallySuboptimal]
(`DynamicallySuboptimal/Abstract.lean` at commit `cec89367d5137bf8334b522171bdb377db2ac8cf`)
covering pattern-avoiding weakly visible grids and Geometric Greedy binary search trees on
pattern-avoiding sequences and BST preorder traversals.
-/

open Cslib.DataStructure.SplayTree.Geometry

register_result "weakly-visible-grid-linear" where
  title := "Linear size bound for pattern-avoiding weakly visible BST grids"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.weaklyVisible_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 359–364 \
        (definitions lines 24–66, 160–230)" }
  ]
  theorems := [
    weaklyVisible_linear
  ]
  review := .agentReviewed
  reviewNote := "Non-author review reviewer-codex-edemaine-12276-8e1c898a independently \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 160–230, results lines 357–383 and 406–411) against the statement at \
    8e1c898a8b and confirmed the source mapping passes (the source's multiplicative premise \
    implies the additive premise). \
    https://github.com/cslib-community/cslib-frontier/pull/12276#pullrequestreview-6233271954"
  scope := "For every s, b : ℕ, there exists C : ℕ (depending only on s and b, before π, n, \
    X, G) such that every finite weakly visible history G over an access list X : List (Fin n) \
    of length n avoiding a fixed permutation π : Equiv.Perm (Fin s) on initialGrid X with \
    G.card ≤ b * (X.length + (strictlyVisible X G).card) satisfies G.card ≤ C * n. The source \
    theorem assumes G.card ≤ b * (strictlyVisible X G).card, which implies this additive \
    premise. Grid rows are 1-indexed list positions, strict previous records require a \
    positive prior row and exclude the access key, and initialGrid preserves pattern \
    orientation."

register_result "greedy-bst-pattern-avoiding-linear" where
  title := "Linear cost of Geometric Greedy BST on pattern-avoiding access sequences"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.greedy_patternAvoiding_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 375–383 \
        (definitions lines 24–66, 160–230)" }
  ]
  theorems := [
    exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation
  ]
  review := .agentReviewed
  reviewNote := "Non-author review reviewer-codex-edemaine-12276-8e1c898a independently \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 160–230, results lines 357–383 and 406–411) against the statement at \
    8e1c898a8b and confirmed the source mapping passes (generalizing permutations and \
    empty/BST initial states to length-n lists with repeated keys and arbitrary represented \
    histories below row 1). \
    https://github.com/cslib-community/cslib-frontier/pull/12276#pullrequestreview-6233271954"
  scope := "For every s : ℕ, there exists C : ℕ (before π, n, initial, heights, X) such that \
    for every π : Equiv.Perm (Fin s), initial history represented by heights below row 1, and \
    access list X : List (Fin n) of length n avoiding π on initialGrid X, \
    positiveRowCostFrom heights X ≤ C * X.length. The source states a conjunction over empty \
    initial histories and full ordered initial BSTs on permutations X; this strictly more \
    general theorem also admits repeated keys and every represented pre-row-1 history, \
    matching per-row touched columns (including the compulsory access) via the checked \
    frontier representation and empty-rectangle bridge."

register_result "greedy-bst-preorder-traversal-linear" where
  title := "Linear cost of Geometric Greedy BST on binary search tree preorder traversals"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.greedy_traversal_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 406–411 \
        (definitions lines 24–66, 160–230)" }
  ]
  theorems := [
    exists_greedy_traversal_linear
  ]
  review := .agentReviewed
  reviewNote := "Non-author review reviewer-codex-edemaine-12276-8e1c898a independently \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 160–230, results lines 357–383 and 406–411) against the statement at \
    8e1c898a8b and confirmed the source mapping passes (also dropping the source's full-BST \
    restriction on the starting tree t). \
    https://github.com/cslib-community/cslib-frontier/pull/12276#pullrequestreview-6233271954"
  scope := "There exists a uniform constant C : ℕ such that for all n : ℕ, every starting \
    tree t : BinaryTree (Fin n), and every full Ordered target tree u : BinaryTree (Fin n) \
    (elements u = Finset.univ), positiveRowCostFrom (initialHeights t) (preorder u) ≤ C * n. \
    Preorder, the depth stack, and positive-row cost match the source; the proof generalizes \
    the source by admitting arbitrary starting trees t under the same depth-frontier \
    construction, and subsumes the source's path-traversal corollary \
    (Abstract.greedy_path_linear)."
