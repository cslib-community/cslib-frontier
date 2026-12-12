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
      theorem := "Theorems 3.15 and 3.17 (prefix/suffix internal information direct sum under \
        simultaneous error, without CC(τ) = CC(π)) and Section 2 (internal = external on \
        independent inputs)",
      locator := "arXiv:1106.3595v1, Section 3 pp. 9--10 (Theorem 3.15 p. 9, \
        Theorem 3.17 pp. 9--10) and Section 2 p. 2" }
  ]
  theorems := [
    Cslib.Communication.sum_condInternalInfoCostPrefixSuffix_le,
    Cslib.Communication.sum_mixedInfoComplexity_le_piProd,
    Cslib.Communication.directSum_mixedInfoComplexity,
    Cslib.Communication.mul_mixedInfoComplexity_le_ecomplexity_simul,
    Cslib.Communication.MixedProtocol.externalInfoComplexity_eq_infoComplexity,
    Cslib.Communication.MixedProtocol.directSum_externalInfoComplexity
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent 6-point source check by rev-cold-15081-a17c51 on \
    PR #15081 (comment 7643971517) against open-access arXiv:1106.3595v1 \
    (https://arxiv.org/pdf/1106.3595v1.pdf, SHA-256 3cf501a6); FOCS 2011 conference pagination \
    not checked; not human review."
  scope := "Establishes internal information-cost superadditivity and direct-sum theorems for k \
    independent (possibly per-coordinate correlated) instances of a communication search relation \
    R under MixedProtocol (public coins plus arbitrary finite private-coin distributions over \
    Fin n, avoiding dyadic rounding when sampling conditional prefix/suffix coordinates), \
    together with the communication corollary k * IC^{mix}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k) and \
    internal/external equality on independent inputs (mutualInfo μ = 0). Companion module theorem \
    sum_externalInfoCost_coordMarginal_le in DirectSumInfo.lean is not attributed to \
    BravermanRao2011 and is excluded from theorems. Material deviations from BravermanRao2011: \
    (a) worst-case error ≤ ε on A × B (MixedProtocol.Solves) with μ supported on A × B, versus \
    distributional error on μ in Theorems 3.15/3.17; (b) simultaneous error across all k \
    coordinates (SimulRel R k, matching Theorem 3.15's simultaneous event) rather than Theorem \
    3.17's per-coordinate multi-copy error D^ρ_{μ, n}(f) (so Theorem 3.17's prefix/suffix \
    IC^i_{μ^k}-to-IC^i_μ bound is formalized without its per-coordinate error strengthening); \
    (c) MixedProtocol does not carry protocol depth, so Theorem 3.17's CC(τ) = CC(π) \
    preservation is omitted (only the infimum inequalities \
    k * IC^{mix}_{μ, ε}(R) ≤ IC^{mix}_{μ^k, ε}(R^k) ≤ CC^{pub}_ε(R^k) are proved); \
    (d) arbitrary finite private-coin PMFs over Fin n without a bridge from uniform-bitstring \
    PrivateCoin protocols; (e) FOCS 2011 conference pagination was not checked (only \
    arXiv:1106.3595v1 was inspected)."
