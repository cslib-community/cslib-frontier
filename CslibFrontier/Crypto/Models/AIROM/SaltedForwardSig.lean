/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Fresh
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Slice
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Step
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.KeyRecovery
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Separation

/-!
# Salted Random-Oracle Forward-Secure Symmetric Signatures (MACs) in `BF-ROM` and `AI-ROM`

Formalization of a salted random-oracle forward-secure key-evolving symmetric signature (MAC-style
authentication) scheme: verification (`fsVerify`) takes the epoch secret key `sk_e` directly and
recomputes `fsSign` (there is no asymmetric public verification key).

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Defs`: epoch key evolution
  `sk_{e+1} = H (a, tagEvolve (e, sk_e))`, symmetric epoch signing (MAC tag)
  `H (a, tagSign (e, sk_e, m))`, exact secret-key verification correctness, the honest `L`-epoch
  oracle run, and the past-epoch forgery and key-recovery experiments under state compromise at
  epoch `L`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Fresh`: fresh-point averages of a uniform
  random function.
* `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Slice`,
  `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Step`: the epoch-slice view and the
  single-epoch hybrid step.
* `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.BFROM`: past-epoch symmetric unforgeability
  in `BF-ROM`, pure `ROM`, and zero-advice `AI-ROM`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.KeyRecovery`: epoch-key forward secrecy
  via a reduction to symmetric forgery.
* `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.AIROM`: `(S, T)`-`AI-ROM` bounds and
  asymptotic `Negligible` corollaries.
* `CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Separation`: unsalted preprocessing break,
  concrete salted-vs-unsalted separation witness, and closed non-vacuity examples.
-/
