/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Separation

/-!
# Salted Random-Oracle Hybrid KEM-DEM PKE in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the domain-separated, salted random-oracle hybrid KEM-DEM
public-key encryption scheme (`SaltedHybridPKE.Defs`), its explicit `2 * T`-query inversion
reduction (`SaltedHybridPKE.Slice`), its concrete `BF-ROM` reductions and conditional `AI-ROM`
presampling steps (`SaltedHybridPKE.Security`), its conditional asymptotic `Negligible` reduction
steps using polynomial-factor presampling budgets (`SaltedHybridPKE.Asymptotic`), and its
salted-vs-unsalted separation witness (`SaltedHybridPKE.Separation`).
-/
