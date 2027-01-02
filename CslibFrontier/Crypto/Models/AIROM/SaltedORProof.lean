/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.ZeroKnowledge
public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Soundness
public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Separation

/-!
# Salted Random-Oracle 1-out-of-2 Schnorr OR-Proofs in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted Fiat-Shamir Cramer-Damgard-Schoenmakers 1-out-of-2 Schnorr
OR-proof formalization over a finite field `F` and additive `F`-module `(G, g)`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Defs`: transcript/hash structures, prover,
  verifier, special-HVZK simulator, exact completeness for both witness branches (`b = false` and
  `b = true`), fixed- and adaptive-statement soundness experiments/games, and `(T + 1)`-query
  bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedORProof.ZeroKnowledge`: unconditional exact witness
  indistinguishability and exact special HVZK via explicit randomness bijections on `F x F x F`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Soundness`: unique bad challenge on false
  statements and unconditional `(P, T)`-`BF-ROM` adaptive and fixed-statement soundness bounds
  `P / |Salt| + (T + 1) / |F|`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Bounds`: concrete `(S, T)`-`AI-ROM` soundness
  lifts (including `airom_to_bfrom_search_two_of_le`), junk-free `S = 0` pure-ROM corollaries,
  sharp `Filter.Eventually` `Negligible` lifts via `AIROM.PolyLift`, and closed `T = 1` concrete
  and asymptotic non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Separation`: zero-RO-query preprocessing
  soundness breakers for unsalted (`Salt = Unit`) OR-proofs with exact forging probability
  `1 - (1 - 1 / |F|) ^ |F|` and concrete `ZMod 17` salted-vs-unsalted separation.
-/
