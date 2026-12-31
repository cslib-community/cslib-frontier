/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.Salted

/-!
# Collected results: Salted random oracle preimage and OWF inversion in `AI-ROM`
-/

section
open Cslib.Crypto.AIROM

register_result "airom-salted-preimage-and-owf-inversion-bounds" where
  title := "Salted random oracle preimage and OWF inversion bounds in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bfrom_saltedRoPreimage_slice_le,
    bfrom_saltedRoPreimage_le,
    bfrom_saltedRoInvert_slice_le,
    bfrom_saltedRoInvert_le,
    airom_saltedRoPreimage_le,
    airom_saltedRoPreimage_le_defeat,
    airom_saltedRoInvert_le,
    airom_saltedRoInvert_le_defeat,
    negligible_airom_saltedRoPreimage,
    negligible_airom_saltedRoInvert,
    saltedRoPreimageGame_liftUnitSalt,
    saltedRoInvertGame_liftUnitSalt,
    succProbability_saltedRoInvertGame_fullTable
  ]
  corollaries := [
    cylinderAcc_saltedHitTarget_le,
    expected_saltedPointUpdate_sensitivity_le,
    saltedRoPreimage_bound_lt_unsalted,
    saltedRoInvert_bound_lt_unsalted
  ]
  scope := "Library-original formalization extending `CslibFrontier.Crypto.Models.AIROM` \
    (background: Coretti-Dodis-Guo-Steinberger 2018 on salting defeating preprocessing; locator \
    not verified). Over a finite oracle `K x D -> R` (`K` and `R` nonempty; `D` nonempty for OWF \
    inversion), the offline preprocessing stage compresses the entire oracle `H : K x D -> R` into \
    `S` advice bits, while the online stage receives a fresh uniform salt `k <- $t K` alongside \
    the challenge (`y <- $t R` for preimage search or `y = H (k, x)` with `x <- $t D` for \
    inversion) and makes at most `T` queries across all of `K x D` (cross-salt queries are \
    permitted). \
    In the `(P, T)`-`BF-ROM`, partitioning `O.fixed` into salt slices `O.sliceFixed k` yields \
    per-salt bounds `(|O.sliceFixed k| + T + 1) / |R|` and \
    `(|O.sliceFixed k| + T + 1) / |D| + (|O.sliceFixed k| + T + 1) / |R|`, averaging over \
    uniform `k : K` to `(P / |K| + T + 1) / |R|` and \
    `(P / |K| + T + 1) / |D| + (P / |K| + T + 1) / |R|`. Lifting through `AIROM.Core`'s \
    presampling theorem gives concrete `(S, T)`-`AI-ROM` bounds and, whenever `S + slack <= |K|`, \
    eliminates the `S * T` preprocessing factor (`4 * (T + 2) / |R| + 2 ^ (-slack)` and \
    `4 * ((T + 2) / |D| + (T + 2) / |R|) + 2 ^ (-slack)`). The asymptotic `Negligible` bridges \
    require only `PolynomiallyBounded T`, `S n + (n + 1) <= |K n|`, and `2 ^ n <= |R n|` (plus \
    `2 ^ n <= |D n|` for inversion), with no polynomial upper bound on `S`. Sharpness results \
    embed unsalted adversaries at `K = Unit` with exact game equality and break salted inversion \
    with probability `1` at `T = 0` when `|K x R -> D| <= 2 ^ S`. Does not cover multi-challenge \
    games, adaptive salt choice by the adversary, or quantum/QROM adversaries."
  review := .recorded

end
