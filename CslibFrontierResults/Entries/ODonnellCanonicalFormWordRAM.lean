/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.CanonicalForm

/-!
# Collected results: `Õ(2^n)` Word-RAM algorithm for Fourier-lexicographic canonical form
-/

register_result "odonnell-canonical-form-wordram" where
  title := "Computing the Fourier-lexicographic canonical form in O((n + 1) 2^n) Word-RAM time"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.30(d)",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 39" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.CanonicalForm.existsUnique_max_deg1_perm,
    Cslib.Algorithms.WordRAM.CanonicalForm.Instance.canonicalFun_eq_of_perm,
    Cslib.Algorithms.WordRAM.CanonicalForm.exists_canonicalForm_program
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check PASS by codex-source-edemaine-19117 \
    (under edemaine) at head 43404ba63d against O'Donnell (arXiv:2105.10386v1, §1.7, p. 39): \
    https://github.com/cslib-community/cslib-frontier/pull/19117#pullrequestreview-6428441586"
  scope := "Given the complete 0/1 truth table of a Boolean function f : BitString n → Bool whose \
    degree-1 Fourier coefficients f̂({0}), …, f̂({n - 1}) are pairwise distinct \
    (Instance.DistinctDeg1), for n > 0 step 1 of O'Donnell's iterative lexicographic \
    canonicalization already determines a unique coordinate permutation π (the unique \
    lexicographic maximizer of the degree-1 Fourier profile, equivalently placing (f^π)^({j}) in \
    strictly decreasing order), so P_1 = {π} = P_n and can(f)(x) = f(x ∘ π) (at n = 0, π is the \
    identity); this module characterizes can(f) directly via that unique degree-1 maximizer (on \
    which the general k ≥ 2 refinement collapses trivially) rather than defining general P_k for \
    k ≥ 2. The flat input encoding I.encode = I.n :: truthTable I.f and width predicate \
    I.FitsWidth w are defined on the general Boolean-function instance (n, f), with \
    I.DistinctDeg1 as a precondition of correctness. A uniform width-blind deterministic \
    standard-basis Word-RAM program computes the truth table of can(f) in \
    C * ((n + 1) * 2^n) = Õ(2^n) instructions at every word width w satisfying \
    Fits w (8 * (2^n + n + 16)) (O(n + 1) bits suffice, e.g. w = n + 8, and all larger widths \
    are admitted)."
