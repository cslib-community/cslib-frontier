/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Separation

/-!
# Salted Hashed-Diffie-Hellman Key Exchange in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the definitions, concrete and asymptotic `BF-ROM` / `AI-ROM`
session-key indistinguishability bounds, and unsalted-vs-salted separation witness for salted
hashed-Diffie-Hellman key exchange (`K = H(a, x * g, y * g, (x * y) * g)`) from:

* `CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Defs`
* `CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Security`
* `CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Separation`
-/
