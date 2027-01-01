/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacy
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacyAIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.DelegatorUnforge
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.ProxyUnforge
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Separation

/-!
# Salted Random-Oracle Unidirectional Proxy Re-Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle unidirectional proxy re-signature
formalization over an abstract bilinear pairing group `PrsPairing SK PK X GT`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Defs`: domain-separated salted RO tags
  `ReSigTag` (`tagSign (pk, m)`, `tagDeleg (pkA, pkB)`), scheme algorithms (`sign`,
  `verifyDirect`, `reKeyGen`, `reSign`, `verifyReSigned`), exact verification and re-signing
  correctness, uniqueness, and algebraic extraction lemmas.
* `CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacy`: unknown-PK re-signing
  key-privacy specs (where the hidden party's entire keypair `(sk, G.pkOf sk)` is unrevealed)
  across delegatee, delegator, and two-party proxy modes, experiments, and the unconditional
  `(P, T)`-`BF-ROM` bound.
* `CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacyAIROM`: concrete `(S, T)`-
  `AI-ROM`, balanced square-root, junk-free `S = 0` pure-ROM, named-mode, and asymptotic
  `Negligible` unknown-PK key-privacy bounds with a closed `T = 1` non-vacuity witness.
* `CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.DelegatorUnforge`: adaptive delegator
  unforgeability & non-transferability (`delegatorExp`, `delegatorGame`), exact bridge to
  `SaltedFDH`, and `delegatorCoCdhGame`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.ProxyUnforge`: adaptive limited-proxy /
  delegatee unforgeability (`proxyExp`, `proxyGame`), pointwise bridge to `SaltedFDH`, and
  `proxyCoCdhGame`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Bounds`: concrete `(P, T)`-`BF-ROM`,
  `(S, T)`-`AI-ROM`, junk-free `S = 0` pure-ROM, and sharp `Filter.Eventually` `Negligible`
  unforgeability & non-transferability reduction steps with closed `T = 1` non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing attacks and concrete salted-vs-unsalted separation witnesses for
  both unforgeability and key-privacy.
-/
