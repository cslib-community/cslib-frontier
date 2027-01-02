/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.OmInv
public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.PartialBlindness
public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Separation

/-!
# Salted Random-Oracle Partially Blind Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle partially blind signature formalization over
tag-indexed homomorphic trapdoor permutation families `f : PK -> Info -> (G ~+ G)`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Defs`: domain-separated salted hash
  inputs, blind/sign/unblind/verify algorithms, exact correctness and signature uniqueness, and
  tag-isolated OMUF / KOA experiments and games.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.OmInv`: lazy challenge-vector one-more
  inversion games (`saltedPbsOmInvGame`, `saltedPbsPureRomOmInvGame`, `saltedPbsZeroSignInvGame`,
  `saltedPbsPureRomZeroSignInvGame`), soundness of `saltedPbsOmInvCheck`, and the genuine
  1-RO-query witness `oneQueryConstOnline`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.PartialBlindness`: unconditional
  two-session partial blindness across equal-`info` messages (fixed-oracle and `AI-ROM`; for this
  2-move protocol, concurrent joint signers subsume adaptive sequential malicious signers) and
  exact advantage-`1` distinct-`info` refutation.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Reduction`: tight `(P, T)`-`BF-ROM`
  tag-isolated OMUF and KOA reductions (`P / |Salt| + 1 / |G| + Pr[OM-INV]`, zero guessing loss).
* `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Bounds`: concrete `(S, T)`-`AI-ROM`
  reduction steps, unconditional `T = 0` square-root bound, junk-free `S = 0` pure-ROM corollaries,
  sharp `Filter.Eventually` `Negligible` lifts, and closed non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Separation`: unsalted vs. salted
  separation witness, cross-tag permutation-sharing attack showing tag-isolation necessity, and
  the concrete `ZMod 7` tag-isolated family.
-/
