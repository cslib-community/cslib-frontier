/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Engine
public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Separation

/-!
# Salted 1-Round Even-Mansour PRF Bounds and Separation in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Defs`: single-key (`H(a, x + k) + k`) and
  two-key (`H(a, x + k1) + k2`) salted Even-Mansour evaluation, adaptive PRF experiments, `AI-ROM`
  games, and query-budget bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Engine`: concrete `(P, T)`-`BF-ROM`
  adaptive PRF coupling bound (`bfrom_saltedEM_le`), using internal cylinder and trace helpers in
  `CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Coupling`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Bounds`: concrete `(S, T)`-`AI-ROM`
  bounds (general `P >= 1` and balanced square-root forms), two-key reduction, and asymptotic
  `Negligible` corollaries.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Separation`: zero-online-RO-query unsalted
  preprocessing attack (`Adv >= 1 / 2`) and concrete salted-vs-unsalted separation witness.
-/
