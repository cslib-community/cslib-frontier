/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.ChopMD

/-!
# Collected results: Chop-MD query-bounded indifferentiability
-/

register_result "chop-md-indifferentiability" where
  title := "Query-bounded indifferentiability of output-truncated Merkle-Damgard (Chop-MD)"
  topic := "cryptography"
  original := false
  sources := [
    { paper := CoronDodisMalinaudPuniya2005, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.indiffAdvantage_chopMD_le,
    Cslib.Crypto.indiffAdvantage_chopMD_unpadded_le
  ]
  corollaries := [
    Cslib.Crypto.simChopMD_queryBounded
  ]
  review := .recorded
  scope := "Information-theoretic query-bounded indifferentiability of output-truncated \
    Merkle-Damgard (Chop-MD, after Coron-Dodis-Malinaud-Puniya 2005) over a random \
    compression function f : (O * C) * B -> O * C whose output is truncated to the first \
    component in O while dropping the suffix in C. Chaining values are modeled as product pairs \
    O * C (isomorphic to (n + s)-bit strings with |O| = 2^n and |C| = 2^s). \
    indiffAdvantage_chopMD_le holds for any decodable nonempty encoding enc : M -> List B \
    (not required to be prefix-free) and proves advantage at most Q^2 / |C| against \
    distinguishers of compression-call cost at most Q (IndiffDistinguisher.CostBounded). \
    indiffAdvantage_chopMD_unpadded_le instantiates this on all nonempty block sequences \
    {bs : List B // bs != []} with bound (qH * L + qF)^2 / |C| for qH hash queries of at most \
    L blocks each and qF compression queries. The simulator simChopMD is noncomputable with no \
    computational runtime bound; simChopMD_queryBounded certifies only QueryBounded 1 (at most 1 \
    ideal-functionality F-query per primitive P-call, ignoring private uniform draws). The \
    bound Q^2 / |C| is non-vacuous when Q^2 < |C|. The primary PDF was not inspected locally, so \
    exact theorem and page locators are marked unverified."
