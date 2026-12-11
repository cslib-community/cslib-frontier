/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.PointerFunction

/-! # Pointer-function quadratic deterministic vs. unambiguous certificate separation -/

register_result "gpw-pointer-function-unambiguous-certificate-separation" where
  title := "Göös–Pitassi–Watson quadratic separation D = Ω̃(UP₁²) and D = Ω̃(C²) via a grid \
    pointer function"
  topic := "query complexity"
  sources := [
    { paper := AmbainisBalodisBelovsLeeSanthaSmotrovs2017,
      theorem := "Section 1.2 (Göös–Pitassi–Watson pointer function: symbol-query UP_1 = n + m \
        - 1 and D = mn, with ⌈log |Σ|⌉-bit booleanization)",
      locator := "arXiv:1506.04719v3 (26 Oct 2015, 25 pp., SHA-256 1b780348), Section 1.2, \
        pp. 3–5 (footnote 3 on p. 3)" }
  ]
  theorems := [
    Cslib.QueryComplexity.le_complexity_pointerFn,
    Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le,
    Cslib.QueryComplexity.certificateComplexity_pointerFn_le,
    Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_sq_le,
    Cslib.QueryComplexity.certificateComplexity_pointerFn_sq_le,
    Cslib.QueryComplexity.eventually_unambiguousCertificateComplexityFor_lt_complexity_rpow,
    Cslib.QueryComplexity.eventually_certificateComplexity_lt_complexity_rpow
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against AmbainisBalodisBelovsLeeSanthaSmotrovs2017 https://arxiv.org/pdf/1506.04719v3 \
    (25 pp., SHA-256 1b780348, §1.2 pp. 3–5, footnote 3 p. 3). GoosPitassiWatson2018 moved out \
    of sources because SICOMP 2018 is paywalled and ECCC TR15-050 was unreachable (credited in \
    scope and via ABB §1.2). Verified pointerFn, unambiguousCertificateComplexityFor, \
    certificateComplexity, DecisionTree.complexity, and all 7 registered theorems."
  scope := "Total Boolean functions pointerFn m : BitString (pointerBits m) → Bool on an m × \
    (m + 1) grid of cells, each holding 1 value bit, ⌈log₂ m⌉ row-pointer bits, and ⌈log₂ (m + 1)⌉ \
    column-pointer bits (little-endian BitString.equivFin reduced modulo m and m + 1; booleanizing \
    the alphabet-symbol model of ABB §1.2 p. 4). Proves \
    m * (m + 3) / 2 ≤ DecisionTree.complexity (pointerFn m), \
    unambiguousCertificateComplexityFor (pointerFn m) true ≤ m * cellBits m + m, \
    certificateComplexity (pointerFn m) ≤ 2 * (m + 1) * cellBits m, explicit polylogarithmic \
    quadratic bounds UP₁² ≤ 32 * D * (Nat.log 2 D + 1)² and C² ≤ 288 * D * (Nat.log 2 D + 1)² \
    for all m : ℕ, and eventually (∀ᶠ m in Filter.atTop) UP₁(pointerFn m) < D(pointerFn m)^α \
    and C(pointerFn m) < D(pointerFn m)^α for every α > 1 / 2. Uses a direct-pointer (fan-out) \
    grid variant rather than the sequential pointer-chain variant of ECCC TR15-050 §2.1; \
    communication-complexity lifting and the two-sided 2UPdt separation (Theorem 4) are not \
    included. Original credit: Göös–Pitassi–Watson (ECCC TR15-050 / SICOMP 2018), summarized in \
    Ambainis et al. §1.2."
