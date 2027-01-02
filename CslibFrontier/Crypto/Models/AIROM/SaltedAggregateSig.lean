/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Correctness
public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.RogueKey
public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Separation

/-!
# Salted Random-Oracle Multi-Message Aggregate Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the Boneh-Gentry-Lynn-Shacham (`BGLS`) salted random-oracle
multi-message aggregate signature formalization over a finite field `F` and abstract bilinear
pairing `pair : G0 ->_l[F] G1 ->_l[F] Gt` with `(pk, m)` domain separation and distinct-entry
verification (hiding internal proof scaffolding in `SaltedAggregateSig.Adapter` and
`SaltedAggregateSig.SimAdapter`):

* `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs`: domain records, signing,
  list/incremental/multiset aggregation, aggregate pairing verification, adaptive `q`-signing-query
  aggregate `EUF-CMA` and key-only `EUF-KOA` experiments/games, experiment query bounds, and
  trapdoor-free Bellare-Rogaway co-CDH target games (`saltedAggCDHGame`, `saltedAggKoaCDHGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Correctness`: exact single-signature,
  permutation-invariant, incremental re-aggregation, hierarchical list, multi-signer honest, and
  multiset aggregation correctness, plus aggregate signature uniqueness.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.RogueKey`: probability-`1` zero-advice,
  zero-RO-query rogue-key break when `pk` is omitted from `H`, plus characteristic-`2` forgery and
  malleability witnesses when `items.Nodup` is omitted.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction`: concrete `(P, T)`-`BF-ROM`
  aggregate `EUF-CMA` and `EUF-KOA` reductions via `SaltedFDH.bfrom_saltedFdh_le`
  (`bfrom_saltedAgg_le`, `bfrom_saltedAggKoa_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Bounds`: concrete `(S, T)`-`AI-ROM`
  presampling reduction steps, junk-free `S = 0` pure-ROM corollaries, and sharp `Filter.Eventually`
  `Negligible` lifts at a single balanced budget `P*` conditioned on the proof-built co-CDH target
  games (standalone computational co-CDH aggregate security remains open; see #25914), plus closed
  `T = 1` non-vacuity and cheating/forgery witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing forgery adversaries and concrete `ZMod 11` salted-vs-unsalted
  separation witness (`salted_vs_unsalted_aggregate_sig_separation`).
-/
