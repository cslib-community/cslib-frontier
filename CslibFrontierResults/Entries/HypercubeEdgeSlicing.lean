/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing

/-! # Collected result: hypercube edge slicing needs `Ω(n / log n)` hyperplanes -/

register_result "hypercube-edge-slicing-wang-zhang" where
  title := "Hypercube edge slicing needs n / (20⌊log₃ n⌋ + 8) hyperplanes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := WangZhang2026,
      theorem := "Theorem 1.1, inequality (2)",
      locator := "§1.1, p. 2 (statement); §2, pp. 2–7 (proof, assembled in §2.4, p. 7) \
        (arXiv:2612.20555v1)" }
  ]
  theorems := [
    Cslib.BitString.EdgeSlicing.slicing_bound
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement check (Claude Code, at the PR author's \
    request, in a separate context that saw only the paper and the public statements; not human \
    review), 2026-12-18, against arXiv:2612.20555v1 (only version): Theorem 1.1, inequality (2), \
    §1.1, p. 2; definitions of the cube, the affine forms and the strict cut; the quantifier \
    n ≥ 1; the constant and the division-free form; non-vacuity. Report posted on PR #17837. \
    The source is an unrefereed preprint whose main result and proofs the authors state were \
    produced by AI models and verified by the human author (§3, p. 7)."
  scope := "For real offsets b : Fin m → ℝ and coefficients a : Fin m → Fin n → ℝ such that the \
    affine forms L_j(x) = b_j + Σ_k a_jk · signVal (x k) slice every edge of the cube strictly \
    (for every x and every coordinate i some j has L_j(x) · L_j(update x i (!x i)) < 0), proves \
    n ≤ (20 · Nat.log 3 n + 8) · m, the division-free form of S(n) ≥ n / (20⌊log₃ n⌋ + 8); the \
    source states it for n ≥ 1, and for n = 0 it is trivial. Only inequality (2) is formalized; \
    inequality (1) (general a > 1, k ≥ 1), n = O(m log(2h)) and (3) are not stated. Proof \
    deviations: expectations are replaced by unnormalized sums; Lemma 2.1 is proved by finite \
    sums over the cube (splitting into coordExpect and derivative) instead of by Fourier \
    analysis; Lemma 2.3 is summed over all rows instead of the support of each column, which \
    gives the same final constant since that support has size at most m."
