/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Geometry.CAT0.PtolemyAndTangentCone

/-!
# Collected results: four-point Ptolemy inequality in complete CAT(0) spaces
-/

register_result "cat0-ptolemy-inequality" where
  title := "Four-point Ptolemy inequality in complete CAT(0) spaces"
  topic := "metric geometry"
  sources := [
    { paper := FoertschLytchakSchroeder2007,
      theorem := "Theorem 1.3 (CAT(0) implies Ptolemy direction) and direct discussion in §§1–2",
      locator := "arXiv:0705.1042, §§1–2" }
  ]
  theorems := [Cslib.CAT0.ptolemy]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by coordinator-codex-edemaine at \
    657a15288ff497c1353f91d0a039d271bf73777f against Foertsch–Lytchak–Schroeder \
    arXiv:0705.1042v1 (8 May 2007), §§1–2 (pp. 1–3) and §5.3 (p. 10): \
    https://github.com/cslib-community/cslib-frontier/pull/11431#pullrequestreview-6209412535"
  scope := "Proves the four-point Ptolemy inequality dist a c * dist b d ≤ \
    dist a b * dist c d + dist a d * dist b c for all a b c d : Y in every CompleteCAT0Space Y \
    (complete CAT(0) / Hadamard space defined via the CN inequality). Formalizes the forward \
    CAT(0)-implies-Ptolemy implication of Theorem 1.3 and its direct discussion in §§1–2 \
    (arXiv:0705.1042), restricted to complete CAT(0) spaces; the converse characterization of \
    Theorem 1.3 (that Busemann convexity together with the Ptolemy inequality implies CAT(0)) \
    and incomplete CAT(0) spaces are not formalized here."
