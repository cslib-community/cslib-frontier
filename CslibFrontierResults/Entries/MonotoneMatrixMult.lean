/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.LowerBound

/-!
# Collected results: exact monotone circuit complexity of Boolean matrix multiplication
-/

register_result "paterson-mehlhorn-galil-monotone-matrix-multiplication" where
  title := "Paterson / Mehlhorn–Galil: exact monotone circuit complexity of Boolean matrix \
    multiplication"
  topic := "circuit complexity"
  sources := [
    { paper := Paterson1975, theorem := unverified, locator := unverified },
    { paper := MehlhornGalil1976, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Monotone.MatrixMult.le_andCost_of_computes_boolMatMul,
    Cslib.Circuits.Monotone.MatrixMult.le_orCost_of_computes_boolMatMul,
    Cslib.Circuits.Monotone.MatrixMult.le_binaryCost_of_computes_boolMatMul,
    Cslib.Circuits.Monotone.MatrixMult.le_size_of_computes_boolMatMul,
    Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn,
    Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn_square
  ]
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification and independent statement-to-source check pending."
  scope := "Unconditional, nonuniform fan-in-2 monotone Boolean circuits (`Monotone.signature`, \
    binary AND/OR plus free Boolean constants) computing `m × p × q` Boolean matrix \
    multiplication (`boolMatMulFn m p q`). Proves exact lower bounds of `m * p * q` AND gates \
    and `m * q * (p - 1)` OR gates, matching the schoolbook upper bound in `MatrixMult/Basic.lean` \
    for `m * q * (2 * p - 1)` gates (and `2 * n^3 - n^2` for `n × n` with `0 < n`)."
