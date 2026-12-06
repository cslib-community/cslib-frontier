/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum

/-! # Collected results: subset-sum degree upper bound in polynomial calculus -/

register_result "polynomial-calculus-subset-sum" where
  title := "Impagliazzo–Pudlák–Sgall: degree upper bound for subset sum in polynomial calculus"
  topic := "proof complexity"
  sources := [
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Manuscript §4 Theorem 4.2 (ECCC TR97-042 §3 Theorem 3.2)",
      locator := "Computational Complexity 8(2), 1999, 127–144; author manuscript pcalc.ps, \
        §4 Theorem 4.2, p. 10; ECCC TR97-042, §3 Theorem 3.2, pp. 7–8" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet statement and source check by reviewer-codex-edemaine-11365 at \
    b60c3c2545b5e928867a9f28a727a550933b29bb against the author manuscript §4, Theorem 4.2, \
    p. 10 (pcalc.ps) and ECCC TR97-042 §3, Theorem 3.2, pp. 7–8 in \
    https://github.com/cslib-community/cslib-frontier/pull/11365#pullrequestreview-6208148576."
  scope := "Arbitrary-field extension of the Impagliazzo–Pudlák–Sgall variable-splitting \
    polynomial calculus upper bound for unit-weight subset sum \
    [subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F over an arbitrary field F and finite \
    variable type ι of cardinality n: PC.refutableInDegree_subsetSumPoly_one states the \
    unsatisfiability hypothesis directly as ∀ j ≤ n, (j : F) ≠ m for an arbitrary field element m \
    (avoiding the literal characteristic reading that admits satisfiable instances such as \
    m = 4, n = 1 in 𝔽₃), treats the empty case n = 0 in degree 0, and handles repeated roots \
    (such as finite fields of small characteristic) via coprimality and degree-bounded Euclidean \
    reduction inside PC.derivable, yielding a polynomial calculus refutation of degree at most \
    ⌈n/2⌉ + 1 over every field F."
