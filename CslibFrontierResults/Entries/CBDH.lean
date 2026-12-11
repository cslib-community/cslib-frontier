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
      locator := "Section 15.6.3.2, pp. 649–650 (Version 0.6)" },
    { paper := BonehFranklin2003,
      theorem := "Section 3.1 (Bilinear Diffie–Hellman Problem and Assumption)",
      locator := "Section 3.1, pp. 8–9 (author full version bfibe.pdf)" }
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
  review := .recorded
  scope := "Defines the asymmetric Computational Bilinear Diffie–Hellman (CBDH) game and \
    assumption over PairingGroupFamily (arbitrary caller setup law, descriptor-supplied \
    generators, and uniform ZMod q exponents including 0, matching Pairing/Assumptions.lean) and \
    proves uniform strict PPT reductions showing DecisionBDH unconditionally implies CBDH (via \
    DecisionBDH.negligible_expected_inv_order) and CBDH implies Co-CDH, source-group CDH, and \
    source/target DiscreteLog."
