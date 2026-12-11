/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram

/-!
# Collected results: Measure-and-Reprogram in the QROM

Result registry entry accompanying `CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram`.
-/

open Cslib.Crypto.QROM

register_result "dfms2019-measure-and-reprogram" where
  title := "Measure-and-reprogram bound and non-adaptive single-round Fiat–Shamir QROM soundness"
  topic := "cryptography"
  sources := [
    { paper := DFMS2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    dfms19_measure_and_reprogram
  ]
  corollaries := [
    dfms19_pointwise_le,
    dfms19_fiat_shamir_soundness
  ]
  review := .recorded
  scope := "Proves the exact 2q+1 single-point reprogramming telescoping identity \
    (dfms19_telescope_runAt, dfms19_telescope), the pointwise (2q + 1)^2 Cauchy-Schwarz bound \
    (dfms19_pointwise_le), the expected real-QROM measure-and-reprogram bound over uniform \
    H : ι -> α for nonempty finite α (dfms19_measure_and_reprogram), and the non-adaptive \
    single-round Fiat-Shamir false-statement soundness corollary (2q + 1)^2 * ε from statistical \
    challenge soundness (dfms19_fiat_shamir_soundness). Model scope relative to DFMS2019: \
    formalizes purely unitary sequential single-query oracle algorithms QuantumOracleAlg over \
    finite ι, V, W and nonempty finite α with a single final classical readout (outX, outZ) (no \
    intermediate measurements, parallel query rounds, or adaptive multi-round online witness \
    extraction); mrSimProb is an algebraic average over the 2q + 1 reprogramming branches rather \
    than a packaged two-stage interactive quantum simulator. Internal theorem numbers and page \
    locators in ePrint 2019/190 / LNCS 11693 are unverified pending firsthand PDF inspection."
