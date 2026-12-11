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
      theorem := "Proposition V.5.25",
      locator := "Author open PDF CRT1.pdf (SHA-256 f5962054), §V.5 (with Definition V.5.24), \
        printed pp. 506–507 / PDF pp. 519–520" }
  ]
  theorems := [Nat.Partrec.Code.exists_computable_tree_without_computable_path]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Odifreddi1989 author PDF CRT1.pdf \
    (https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT1.pdf, SHA-256 \
    f5962054, Definition V.5.24 & Proposition V.5.25, printed pp. 506–507 / PDF pp. 519–520). \
    Opened kleeneTree and exists_computable_tree_without_computable_path. Historical credit \
    Kleene1952 moved out of sources into scope (not inspected directly)."
  scope := "A tree is a set T : Set (List Bool) of finite Boolean strings. The theorem gives T \
    with ComputablePred (· ∈ T), closed under prefixes (σ <+: τ → τ ∈ T → σ ∈ T), with a node \
    of every length (Odifreddi's 'infinite'), such that every computable x : ℕ → Bool has a \
    prefix List.ofFn (fun i : Fin k => x i) outside T, i.e. no computable infinite branch. The \
    witness kleeneTree is Odifreddi's T_{A,B} for the recursively inseparable r.e. sets \
    A = {e | φ_e(e) = 0} and B = {e | φ_e(e) = 1} (Mathlib's Nat.Partrec.Code with evaln as \
    stage approximation); the proof diagonalizes directly instead of quoting recursive \
    inseparability. The classical existence of an infinite branch (König's lemma), and hence \
    that the corresponding Π⁰₁ class of Definition V.5.24 is nonempty, is stated in prose only \
    and not formally proved. Historical credit: Kleene1952 (cited by Odifreddi in Proposition \
    V.5.25; original book not inspected directly)."
