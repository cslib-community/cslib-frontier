/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.TargetGames
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Separation

/-!
# Salted Random-Oracle FROST Threshold Schnorr Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the Komlo-Goldberg salted random-oracle `t`-out-of-`n` threshold
Schnorr signature (**FROST**) formalization over an additive `F`-module `(G, g)` with Shamir-shared
signing key (`params : Shamir.Params F Party`, quorum size `t = params.threshold + 1`, static `< t`
corruptions `I.card <= params.threshold`), salted binding factor `H_rho(a, (i, m, B))`, and salted
signature challenge `H_sig(a, (pk, R, m))`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs`: protocol operations, share verification
  soundness and extraction, unconditional robustness, single-fault identifiable abort, exact
  coalition-independent verification correctness, adaptive `EUF-CMA` and key-only `EUF-KOA`
  experiments/games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery`: unconditional `T = 0`
  `(P, 0)`-`BF-ROM` bounds `P / |Salt| + 1 / |F|` with no discrete-log term.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.TargetGames`: trapdoor-free Bellare-Rogaway
  forking discrete-log target games `frostDLogGame` / `frostKoaDLogGame` and exact `1 / |F|`
  `T = 1` guessing witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Reduction`: concrete `(P, T)`-`BF-ROM` reductions
  to the target games via a lazy-table Real-to-Sim hop and the general forking lemma.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Bounds`: concrete `(S, T)`-`AI-ROM` bounds,
  pure-ROM (`S = 0`) corollaries, and `Filter.Eventually` `Negligible` lifts along the
  polynomial-factor budget family of `Cslib.Crypto.AIROM.negligible_of_airom_poly`, conditioned on
  the proof-built target games (standalone computational DLog security remains open, see #25914).
* `CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Separation`: zero-query unsalted (`Salt = Unit`)
  preprocessing forgers and a concrete 2-out-of-3 `ZMod 17` salted-vs-unsalted separation.

The simulator, lazy-table, and extraction machinery lives in the
`CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal` modules (namespace
`Cslib.Crypto.AIROM.SaltedFROST.Internal`).
-/
