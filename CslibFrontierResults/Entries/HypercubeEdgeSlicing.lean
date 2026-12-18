/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing.Main

/-! # Collected result: hypercube edge slicing needs `Ω(n / log n)` hyperplanes -/

register_result "hypercube-edge-slicing-wang-zhang" where
  title := "Hypercube edge slicing needs n / (20⌊log₃ n⌋ + 8) hyperplanes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := WangZhang2026,
      theorem := "Theorem 1.1, inequality (2)",
      locator := "§1, p. 2 (statement); §2.4, p. 7 (proof), using Lemmas 2.1–2.3, pp. 3–6 \
        (arXiv:2612.20555v1)" }
  ]
  theorems := [
    Cslib.EdgeSlicing.slicing_bound
  ]
  review := .recorded
  reviewNote := "Awaiting an independent non-author source check. The source is an unrefereed \
    arXiv preprint whose proof the authors describe as AI-assisted; not human review."
  scope := "For real offsets b : Fin m → ℝ and coefficients a : Fin m → Fin n → ℝ such that the \
    affine forms L_j(x) = b_j + Σ_k a_jk · signVal (x k) slice every edge of the cube strictly \
    (for every x and every coordinate i some j has L_j(x) · L_j(flip i x) < 0), proves \
    n ≤ (20 · Nat.log 3 n + 8) · m. Deviations: the source's general inequality (1) with \
    parameters a > 1, k ≥ 1 is only proved for a = 3, k = ⌊log₃ n⌋; expectations are replaced \
    by unnormalized sums; Lemma 2.1 is proved elementarily (even and odd parts) instead of by \
    Fourier analysis; Lemma 2.3 is summed over all rows instead of the support of each column, \
    which gives the same final constant since that support has size at most m."
