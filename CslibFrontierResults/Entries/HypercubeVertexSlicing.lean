/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing

/-! # Collected result: some vertex of the cube lies on `O(m log m)` sliced edges -/

register_result "hypercube-vertex-few-sliced-edges" where
  title := "For any m hyperplanes, some vertex of the cube lies on at most 49 m ⌈log₂ 64m⌉ \
    sliced edges"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := AnthropicCryptoNotes2026HypercubeSlicing,
      theorem := "Theorem 1.1(a)",
      locator := "note 000217 at crypto-notes commit a9d52cd52, §1 (statement, tex/intro.tex); \
        proved in §3 (tex/proof.tex); Lean statement VertexOnFewSlicedEdges in \
        lean/HypercubeSlicing/Statements.lean" }
  ]
  theorems := [
    Cslib.BitString.EdgeSlicing.exists_slicedEdgesAt_le
  ]
  review := .recorded
  reviewNote := "Author-recorded; awaiting an independent source check."
  scope := "SOURCE: for n ≥ 3 and m ≥ 1 hyperplanes ⟨w, x⟩ = c in ℝⁿ, some vertex of {0,1}ⁿ is \
    incident to at most 49 m ⌈log₂(64 m)⌉ edges sliced (endpoints strictly on opposite sides) by \
    at least one of them. LEAN: for every n, m and affine forms affineForm (b j) (a j) on \
    Fin n → Bool (bit false read as +1, true as -1), some x has slicedEdgesAt b a x ≤ \
    49 * m * Nat.clog 2 (64 * m), where an edge {x, x^i} is Sliced when some form has \
    L_j(x) · L_j(x^i) < 0. The hyperplane ⟨w, x⟩ - c on {0,1}ⁿ is affineForm b a with a = -w/2 \
    and b = Σ w/2 - c, a bijection, so the models agree; Nat.clog 2 (64 m) = ⌈log₂(64 m)⌉ \
    (Real.natCeil_logb_natCast). The hypotheses n ≥ 3 and m ≥ 1 are dropped, as in the note's own \
    Lean. PROOF DEVIATION: the note's argument (Lemmas 3.1–3.2, coin-toss exponents) is not \
    ported; the statement is proved by the argument of WangZhang2026 §2 (Lemmas 2.1–2.3) \
    restricted to the sliced edges and averaged over the states with all exponents positive, \
    which yields (40 ⌊log₃ 4m⌋ + 12) m. NOT COVERED: Theorem 1.1(b), which slicing_bound \
    (WangZhang2026) implies with a better constant, the admissible-exponent statements and \
    Section 5 of the note, and the parity corollaries of Section 4."
