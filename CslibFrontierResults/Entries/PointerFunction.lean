/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.PointerFunction

/-! # Pointer-function quadratic deterministic vs. unambiguous certificate separation -/

register_result "gpw-pointer-function-unambiguous-certificate-separation" where
  title := "Göös–Pitassi–Watson quadratic separation D = Ω̃(UP₁²) and D = Ω̃(C²) via a grid \
    pointer function"
  topic := "query complexity"
  sources := [
    { paper := GoosPitassiWatson2018,
      theorem := "Theorem 5 and Section 2.1",
      locator := "ECCC TR15-050, Theorem 5 (p. 3) and Section 2.1 (pp. 4–5)" },
    { paper := AmbainisBalodisBelovsLeeSanthaSmotrovs2017,
      theorem := "Section 1.2 (Göös–Pitassi–Watson pointer function)",
      locator := "arXiv:1506.04719v3, Section 1.2 (pp. 4–5)" }
  ]
  theorems := [
    Cslib.QueryComplexity.le_complexity_pointerFn,
    Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le,
    Cslib.QueryComplexity.certificateComplexity_pointerFn_le,
    Cslib.QueryComplexity.exists_unambiguousCertificateComplexityFor_lt_complexity_rpow,
    Cslib.QueryComplexity.exists_certificateComplexity_lt_complexity_rpow
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author source verification against ECCC TR15-050 and \
    arXiv:1506.04719v3; not human review."
  scope := "Total Boolean functions pointerFn m : BitString (pointerBits m) → Bool on an m × \
    (m + 1) grid of cells, each holding 1 value bit, ⌈log₂ m⌉ row-pointer bits, and ⌈log₂ (m + 1)⌉ \
    column-pointer bits (little-endian BitString.equivFin reduced modulo m and m + 1). Proves \
    m * (m + 3) / 2 ≤ DecisionTree.complexity (pointerFn m), \
    unambiguousCertificateComplexityFor (pointerFn m) true ≤ m * cellBits m + m, \
    certificateComplexity (pointerFn m) ≤ 2 * (m + 1) * cellBits m, and for every α > 1 / 2 \
    there exists m with both UP₁(pointerFn m) < D(pointerFn m)^α and C(pointerFn m) < \
    D(pointerFn m)^α. Uses a direct-pointer (fan-out) grid variant rather than the sequential \
    pointer-chain variant of ECCC TR15-050 §2.1; communication-complexity lifting and the \
    two-sided 2UPdt separation (Theorem 4) are not included."
