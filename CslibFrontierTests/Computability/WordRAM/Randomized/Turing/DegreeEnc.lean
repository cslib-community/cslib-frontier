/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encOptCfgPayload` (`OptCfgPayload`) and `encLoopCoins` (`LoopCoins`) in
-- `Computability.WordRAM.Randomized.Turing.Degree`.
import all CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree

/-!
# Encoding layout tests for `Computability.WordRAM.Randomized.Turing.Degree`

Checked equalities verifying that `encOptCfgPayload` (`OptCfgPayload`) and `encLoopCoins`
(`LoopCoins`) match their former `encProd` layouts bit-for-bit.
-/

namespace Cslib.WordRAM

open Turing.MultiTapeTM Cslib.GenericRAM

example (B : Basis) (r : ℕ) (haltVal : Option ℕ) (fs : FiniteState B.genericModel r) :
    encOptCfgPayload B r ⟨haltVal, fs⟩ =
      encProd (encSilentOption encNat) (FiniteState.encoding B.encoding) (haltVal, fs) := rfl

example (B : Basis) (r : ℕ) (st : LoopState B r) (coins : List Bool) :
    encLoopCoins B r ⟨st, coins⟩ = encProd (loopStateEnc B r) encBits (st, coins) := rfl

end Cslib.WordRAM
