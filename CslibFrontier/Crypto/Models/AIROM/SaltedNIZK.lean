/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Examples

/-!
# Salted Random-Oracle Fiat-Shamir NIZK in the `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted Fiat-Shamir compilation `c = H (a, (x, com))` of an
abstract Sigma protocol (`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs`), with exact
completeness, and adaptive soundness for false statements under a unique bad challenge:
`(P, T)`-`BF-ROM` bound `P / |Salt| + (T + 1) / |Chal|`, `(S, T)`-`AI-ROM` bound via bit-fixing
presampling, junk-free `S = 0` pure-ROM bound `(T + 1) / |Chal|`
(`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness`), and asymptotic `Negligible`
soundness (`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Asymptotic`), plus a closed `T = 1`
non-vacuity example (`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Examples`).
-/
