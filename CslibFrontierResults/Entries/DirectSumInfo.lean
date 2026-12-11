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
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Communication.sum_externalInfoCost_coordMarginal_le,
    Cslib.Communication.sum_condInternalInfoCostPrefixSuffix_le,
    Cslib.Communication.sum_mixedInfoComplexity_le_piProd,
    Cslib.Communication.directSum_mixedInfoComplexity,
    Cslib.Communication.mul_mixedInfoComplexity_le_ecomplexity_simul,
    Cslib.Communication.MixedProtocol.externalInfoComplexity_eq_infoComplexity_of_prod,
    Cslib.Communication.MixedProtocol.directSum_externalInfoComplexity_prod
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review; BravermanRao2011 primary source was \
    not inspected locally (theorem/locator left unverified); not human review."
  scope := "Establishes internal and external information-cost superadditivity and direct-sum \
    theorems for k independent (possibly per-coordinate correlated) instances of a communication \
    search relation R under MixedProtocol (public coins plus arbitrary finite private-coin \
    distributions over Fin n, avoiding dyadic rounding when sampling conditional prefix/suffix \
    coordinates) with worst-case error ≤ ε on A × B and μ supported on A × B, together with the \
    communication corollary k * IC^{mix}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k) and internal/external \
    equality on product distributions. No bridge from uniform-bitstring PrivateCoin protocols is \
    included."
