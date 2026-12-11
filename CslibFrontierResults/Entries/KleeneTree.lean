/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Computability.KleeneTree

/-! # Collected results: Kleene's computable tree without a computable path -/

register_result "kleene-tree" where
  title := "There is a computable infinite binary tree with no computable infinite path \
    (failure of the recursive König's lemma)"
  topic := "computability"
  sources := [
    { paper := Odifreddi1989,
      theorem := "Proposition V.5.25 (with Definition V.5.24)",
      locator := "printed p. 506 (page number as printed in the book; author PDF page not \
        recorded)" },
    { paper := Kleene1952, theorem := unverified, locator := unverified }
  ]
  theorems := [Nat.Partrec.Code.exists_computable_tree_without_computable_path]
  review := .recorded
  reviewNote := "Not yet checked against the source itself by a non-author. The non-author \
    agent review reviewer-neon-6a8b-pr9937 of PR #9937 at 7cde22cd confirmed that the statement \
    matches Odifreddi Proposition V.5.25 against public bibliographic/text summaries; it did not \
    read the book."
  scope := "A tree is a set T : Set (List Bool) of finite Boolean strings. The theorem gives T \
    with ComputablePred (· ∈ T), closed under prefixes (σ <+: τ → τ ∈ T → σ ∈ T), with a node \
    of every length (Odifreddi's 'infinite'), such that every computable x : ℕ → Bool has a \
    prefix List.ofFn (fun i : Fin k => x i) outside T, i.e. no computable infinite branch. The \
    witness kleeneTree is Odifreddi's T_{A,B} for the recursively inseparable r.e. sets \
    A = {e | φ_e(e) = 0} and B = {e | φ_e(e) = 1} (Mathlib's Nat.Partrec.Code with evaln as \
    stage approximation); the proof diagonalizes directly instead of quoting recursive \
    inseparability. The classical existence of an infinite branch (König's lemma), and hence \
    that the corresponding Π⁰₁ class of Definition V.5.24 is nonempty, is stated in prose only \
    and not formally proved. Odifreddi1989 locators were read on the authoring side in \
    Odifreddi's author-hosted CRT1.pdf on 2026-12-01 (not an independent check); Kleene1952 \
    internal locators were not inspected."
