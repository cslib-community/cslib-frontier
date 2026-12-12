/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.DirectSumInfo

/-! # Mixed public+private-coin information-cost direct sum theorems -/

register_result "mixed-protocol-information-direct-sum" where
  title := "Information-cost direct sum for mixed public- and private-coin communication protocols"
  topic := "communication complexity"
  sources := [
    { paper := BravermanRao2011,
      theorem := "Theorem 3.17 (subsuming Theorem 3.15) and Section 1 \
        (internal = external on independent inputs)",
      locator := "arXiv:1106.3595v1, Section 3 pp. 9--10 (Theorem 3.15 p. 9, \
        Theorem 3.17 pp. 9--10) and Section 1 p. 2" }
  ]
  theorems := [
    Cslib.Communication.sum_externalInfoCost_coordMarginal_le,
    Cslib.Communication.sum_condInternalInfoCostPrefixSuffix_le,
    Cslib.Communication.sum_mixedInfoComplexity_le_piProd,
    Cslib.Communication.directSum_mixedInfoComplexity,
    Cslib.Communication.mul_mixedInfoComplexity_le_ecomplexity_simul,
    Cslib.Communication.MixedProtocol.externalInfoComplexity_eq_infoComplexity,
    Cslib.Communication.MixedProtocol.directSum_externalInfoComplexity
  ]
  review := .recorded
  reviewNote := "Primary open-access arXiv:1106.3595v1 PDF for BravermanRao2011 \
    (https://arxiv.org/pdf/1106.3595v1.pdf, SHA-256 3cf501a6) inspected by author for locator \
    recording; FOCS 2011 conference pagination unverified; awaits independent non-author 6-point \
    source check."
  scope := "Establishes internal and external information-cost superadditivity and direct-sum \
    theorems for k independent (possibly per-coordinate correlated) instances of a communication \
    search relation R under MixedProtocol (public coins plus arbitrary finite private-coin \
    distributions over Fin n, avoiding dyadic rounding when sampling conditional prefix/suffix \
    coordinates) with worst-case error ≤ ε on A × B and μ supported on A × B (whereas \
    BravermanRao2011 Theorem 3.17 uses per-coordinate distributional error on inputs from μ and \
    Theorem 3.15 uses simultaneous distributional error), together with the communication \
    corollary k * IC^{mix}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k) and internal/external equality on \
    independent inputs (mutualInfo μ = 0). No bridge from uniform-bitstring PrivateCoin \
    protocols is included."
