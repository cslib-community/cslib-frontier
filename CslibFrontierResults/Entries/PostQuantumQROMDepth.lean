/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight

/-!
# Collected results: Tight Semi-Classical O2H FO-notbot QROM Bound

Checked result registry entry accompanying
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`.
-/

open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM

register_result "fo-notbot-qrom-tight" where
  title := "Semi-classical O2H QROM IND-CCA query bound for implicit-rejection FO-notbot"
  topic := "cryptography"
  original := true
  sources := [
    { paper := HofheinzHoevelmannsKiltz2017,
      theorem := unverified,
      locator := unverified },
    { paper := AHU2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    advantage_foQrom_le_semiclassical
  ]
  corollaries := [
    advantage_foQrom_keyless_real_ideal_le,
    foQromFindProb_le_keylessCpaGame_advantage,
    foQromFindProb_le_cpaAdvantage_of_approx,
    foQromFindProb_le_cpaAdvantage_dyadic,
    advantage_foQromBrokenConst_eq_one,
    advantage_foQrom_singletonMsg
  ]
  review := .recorded
  scope := "Self-contained query-complexity QROM theorem proving the concrete composite bound \
    Adv(foQromRealGame, foQromIdealGame) <= 4q / sqrt(|M|) + 8q * sqrt(delta) + \
    2 * sqrt(q * foQromFindProb) in canonical Game.advantage (ℝ≥0) spelling for the \
    implicit-rejection Fujisaki-Okamoto transform FO-notbot over finite delta-correct \
    ExplicitCoinPKE schemes (marked original := true for this exact composite four-hop \
    formulation after HofheinzHoevelmannsKiltz2017 and AHU2019, avoiding the loose q^2 \
    extraction penalty). Models sequential single-query unitary QROM adversaries \
    (FOQromAdversary built on QuantumOracleAlg) making at most q coherent post-challenge queries \
    to the joint oracle (G, H, Decaps_{!=c*}) where Decaps_{!=c*} is punctured at the challenge \
    ciphertext c*; pre-challenge adaptive oracle queries and quantum-circuit or PPT runtime \
    bounds are out of scope. Companion corollaries bound foQromFindProb via the exact keyless \
    IND-CPA game and via the noncomputable, computationally unbounded dyadic-precision two-stage \
    ProbComp adversary foQromCpaAdversary (not an executable or quantum-circuit reduction), \
    together with two checked failure witnesses (constant-key advantage 1 and singleton-message \
    advantage 1 - |K|^-1). Internal theorem numbers and page locators in \
    HofheinzHoevelmannsKiltz2017 and AHU2019 are marked unverified pending firsthand PDF \
    inspection."
