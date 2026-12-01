/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (checked client for CslibFrontier.Computability.MCSP.SuperTwoN)

import CslibFrontier.Computability.MCSP.SuperTwoN

set_option linter.privateModule false

namespace Cslib.MCSP.Tests.SuperTwoN

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.SuperTwoN

example (m : ℕ) (hm : 13 ≤ m) (a : BitString m) (b0 : Bool) (c d : BitString m) :
    mcspSquare m (MCSP.truthTable m (rankOneQuad a b0 c d)) = true :=
  mcspSquare_accepts_rankOneQuad m hm a b0 c d

example (m : ℕ) (hm : 13 ≤ m) :
    210 * (2 * 2 ^ m) + 2 * 2 ^ m ≤
      210 * (complexity interpretation (single (mcspSquare m)) +
        2 * descriptionBitBound m + 1) + 17 * descriptionBitBound m :=
  mcspSquare_quad_super_twoN_ports m hm

example : 8630785718 ≤ complexity interpretation (single (mcspSquare 32)) :=
  mcspSquare_32_super_twoN

end Cslib.MCSP.Tests.SuperTwoN
