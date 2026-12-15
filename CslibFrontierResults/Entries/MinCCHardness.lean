/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MinCC.Hardness

/-! # `NP`-completeness of deterministic communication complexity -/

register_result "mincc-np-complete" where
  title := "Deterministic communication complexity is NP-complete (Hirahara–Ilango–Loff)"
  topic := "communication complexity"
  sources := [
    { paper := HiraharaIlangoLoff2025, theorem := "main result (unnumbered)",
      locator := "arXiv:2507.10426v1, Sections 1–2 and 7 (pp. 1, 6)" }
  ]
  theorems := [Cslib.Complexity.MinCC_npComplete]
  corollaries := [Cslib.Complexity.MinCC_npHard,
    Cslib.Complexity.polyTimeReducible_VertexCover_MinCC]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-jetski-a29a-12999-r1 at \
    80b5fb9101 of arXiv:2507.10426v1 (the extracted text; figures not viewed), opening the \
    problem, encoding, protocol and reduction definitions, in \
    https://github.com/cslib-community/cslib-frontier/pull/12999#issuecomment-7539697574. \
    Not a human review."
  scope := "The problem is MinCC of the entry mincc-mem-np: a Boolean matrix listed row by row \
    and a bound in binary, a member when it is rectangular and its deterministic communication \
    complexity (protocol-tree depth) is at most the bound. NP-hardness is by a polynomial-time \
    many-one reduction from Vertex Cover through the block-diagonal matrix \
    Cslib.Complexity.MinCC.reducedMatrix, which pads the graph block differently from Section 5 of \
    the paper; membership in NP is that of mincc-mem-np. Only exact computation is covered: \
    nothing is claimed about approximating the communication complexity or about other cost \
    measures such as the number of leaves."
