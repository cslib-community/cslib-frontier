/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.SimTable

/-!
# Salted Random-Oracle FROST Threshold Schnorr Signatures (Checkpoint)

Umbrella module re-exporting the verified checkpoint of the Komlo-Goldberg salted random-oracle
`t`-out-of-`n` threshold Schnorr signature (**FROST**) formalization over an additive `F`-module
`(G, g)` with Shamir-shared signing key (`params : Shamir.Params F Party`, quorum size
`t = params.threshold + 1`, static `< t` corruptions `I.card <= params.threshold`), salted binding
factor `H_rho(a, (i, m, B))`, and salted signature challenge `H_sig(a, (pk, R, m))`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs`: protocol operations, share verification
  soundness and extraction, unconditional robustness, single-fault identifiable abort, exact
  coalition-independent verification correctness, adaptive `EUF-CMA` and key-only `EUF-KOA`
  experiments/games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery`: unconditional `T = 0` `(P, 0)`-`BF-ROM`
  bounds (`P / |Salt| + 1 / |F|`, with zero discrete-log term).
* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.SimTable`: lazy random-oracle table and session
  collision infrastructure used by the Real-to-Sim hop.
-/
