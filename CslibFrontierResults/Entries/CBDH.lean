/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Pairing.CBDH

/-!
# Collected results: Computational Bilinear Diffie–Hellman reductions
-/

register_result "cbdh-hardness-reductions" where
  title := "Computational Bilinear Diffie–Hellman reductions between DBDH and Co-CDH, CDH, and DLog"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Attack Game 15.8 and Definition 15.12 (computational counterpart)",
      locator := "Version 0.6, Jan. 2023 (1130 PDF pp., SHA-256 67bc4507), Section 15.6.3.2, \
        printed pp. 649–650 (PDF pp. 665–666)" },
    { paper := BonehFranklin2003,
      theorem := "Section 3.1 (Bilinear Diffie–Hellman Problem and Assumption; symmetric \
        predecessor)",
      locator := "Author full version bfibe.pdf (31 pp., SHA-256 1e4445a6), Section 3.1, pp. 8–9" }
  ]
  theorems := [
    Cslib.Crypto.PairingGroupFamily.DecisionBDH.cbdh,
    Cslib.Crypto.PairingGroupFamily.CBDH.coCdh,
    Cslib.Crypto.PairingGroupFamily.CBDH.cdh,
    Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog,
    Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog_target,
    Cslib.Crypto.PairingGroupFamily.CBDH.cdh_sourceOne,
    Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog_sourceOne
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against BonehShoup2023 v0.6 Jan. 2023 \
    https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf (1130 pp., SHA-256 67bc4507, \
    §15.6.3.2 Attack Game 15.8 printed p. 649 / PDF p. 665, Def. 15.12 printed p. 650 / PDF \
    p. 666) and BonehFranklin2003 https://crypto.stanford.edu/~dabo/papers/bfibe.pdf (31 pp., \
    SHA-256 1e4445a6, §3.1 pp. 8–9). Verified PairingGroupFamily.CBDH, DecisionBDH, and all 7 \
    uniform PPT reductions."
  scope := "Defines the asymmetric Computational Bilinear Diffie–Hellman (CBDH) game and \
    assumption over PairingGroupFamily (arbitrary caller setup law, descriptor-supplied \
    generators, and uniform ZMod q exponents including 0, matching Boneh–Shoup Attack Game 15.8 \
    and Pairing/Assumptions.lean; Boneh–Franklin §3.1 states the symmetric-pairing Z_q^* \
    predecessor) and proves uniform strict PPT reductions showing DecisionBDH unconditionally \
    implies CBDH (via DecisionBDH.negligible_expected_inv_order) and CBDH implies Co-CDH, \
    source-group CDH, and source/target DiscreteLog."
