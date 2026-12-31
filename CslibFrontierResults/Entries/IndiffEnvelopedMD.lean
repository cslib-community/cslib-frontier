/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMD

/-!
# Collected results: Enveloped Merkle-Damgard indifferentiability
-/

register_result "indiff-enveloped-md" where
  title := "Query-bounded indifferentiability of Enveloped Merkle-Damgard"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.simEMD_queryBounded,
    Cslib.Crypto.indiffAdvantage_emd_le,
    Cslib.Crypto.indiffAdvantage_emd_bitString_le,
    Cslib.Crypto.le_indiffAdvantage_emdSameIV
  ]
  scope := "Independent query-bounded information-theoretic formalization of Enveloped \
    Merkle-Damgard (EMD) indifferentiability with two distinct initialization vectors `iv1 != iv2` \
    (background credit: Bellare and Ristenpart, ASIACRYPT 2006; no primary-PDF locator or \
    bibliography key claimed). The compression oracle `P : H x B -> H` splits blocks via an \
    equivalence `env : B ~= H x T`, and `emdConstruction` runs unpadded `mdIter iv1` on \
    `(enc m).1` followed by a single outer enveloping call at `iv2` on `env.symm (h, (enc m).2)`, \
    without requiring prefix-free encoding or nonempty inner block lists. Proves the per-call \
    ideal-oracle query bound `QueryBounded 1` for the explicit `noncomputable` simulator `simEMD` \
    (no computational runtime bound on `D`, `simEMD`, or `encInv`), the general advantage bound \
    `Q * (Q + 1) / |H|` against distinguishers of compression-call cost at most `Q` \
    (`indiffAdvantage_emd_le`), the bit-string instantiation `Q * (Q + 1) / 2 ^ c` on \
    `H = BitString c`, `B = BitString (c + d)`, `T = BitString d` with \
    `(Fin.appendEquiv c d).symm` (`indiffAdvantage_emd_bitString_le`), and a universal same-IV \
    length-extension lower bound `1 - qS / |T| - 1 / |H|` against every `qS`-query simulator when \
    `iv1 = iv2` (`le_indiffAdvantage_emdSameIV`). No computational runtime bounds or multi-stage \
    composition guarantees are claimed."
  review := .recorded
