/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Basic
import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.RingArithmetic
import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Convolution
import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.GarnerCRT
import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Multiplication

/-!
# Strict-`module` tests for `Boolean.FermatNegacyclicB2`

Client-level strict-`module` tests exercising:

1. Sharp Garner CRT boundary (`N = 1` fails `(2 ^ 2 + 1) % 2 ^ 3 = 5 ≠ 1`, while `N = 2, 4` hold)
   and exact stage parameters at `N = 4`.
2. Exceptional Fermat residue `2 ^ m ≡ -1 (mod 2 ^ m + 1)` witnesses for `canonicalFermatBits`,
   `fermatWordMod`, `fermatAddBits`, `fermatSubBits`, and `fermatMulPow2Bits` at `m ∈ {2, 4}`.
3. Existential `B₂` circuit-size witness `exists_b2Circuit_fermatMul 2` paired with
   mathematical specification evaluation (`16 * 16 ≡ 1 (mod 17)`) on `canonicalFermatBits 4 16`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.FermatNegacyclicB2

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.FermatNegacyclicB2

/-- Sharp lower threshold for Garner CRT: at `N = 1`, `2 ^ (2 ^ 1) + 1 = 5 ≢ 1 (mod 8)`, whereas
`N = 2` and `N = 4` satisfy `(2 ^ m + 1) % 2 ^ (k + 2) = 1`. -/
example :
    (2 ^ (2 ^ (FermatStageParams.ofExp 1).subFermatExp) + 1) %
      2 ^ ((FermatStageParams.ofExp 1).fftLogLen + 2) = 5 ∧
    (2 ^ (2 ^ (FermatStageParams.ofExp 2).subFermatExp) + 1) %
      2 ^ ((FermatStageParams.ofExp 2).fftLogLen + 2) = 1 ∧
    (FermatStageParams.ofExp 4).fftLogLen = 2 ∧
    (FermatStageParams.ofExp 4).limbLogWidth = 2 ∧
    (FermatStageParams.ofExp 4).subFermatExp = 3 := by
  decide

/-- Exceptional residue arithmetic in `ZMod 5` (`m = 2`):
`4 + 4 ≡ 3`, `0 - 4 ≡ 1`, `4 * 2 ^ 1 ≡ 3`, and `4 * 2 ^ 2 ≡ 1 (mod 5)`. -/
example :
    fermatWordMod 2 (fermatAddBits 2 (Fin.append (canonicalFermatBits 2 4)
      (canonicalFermatBits 2 4))) = 3 ∧
    fermatWordMod 2 (fermatSubBits 2 (Fin.append (canonicalFermatBits 2 0)
      (canonicalFermatBits 2 4))) = 1 ∧
    fermatWordMod 2 (fermatMulPow2Bits 2 1 (canonicalFermatBits 2 4)) = 3 ∧
    fermatWordMod 2 (fermatMulPow2Bits 2 2 (canonicalFermatBits 2 4)) = 1 := by
  decide

/-- Exceptional residue arithmetic in `ZMod 17` (`m = 4`):
`16 + 16 ≡ 15`, `0 - 16 ≡ 1`, `16 * 2 ^ 3 ≡ 9`, and `16 * 2 ^ 4 ≡ 1 (mod 17)`. -/
example :
    fermatWordMod 4 (fermatAddBits 4 (Fin.append (canonicalFermatBits 4 16)
      (canonicalFermatBits 4 16))) = 15 ∧
    fermatWordMod 4 (fermatSubBits 4 (Fin.append (canonicalFermatBits 4 0)
      (canonicalFermatBits 4 16))) = 1 ∧
    fermatWordMod 4 (fermatMulPow2Bits 4 3 (canonicalFermatBits 4 16)) = 9 ∧
    fermatWordMod 4 (fermatMulPow2Bits 4 4 (canonicalFermatBits 4 16)) = 1 := by
  decide

/-- Non-uniform existential `B₂` circuit-size witness from `exists_b2Circuit_fermatMul 2`
(`ZMod 17`) paired with specification evaluation `16 * 16 = 1 (mod 17)` on
`canonicalFermatBits 4 16`. -/
example :
    ∃ c : Circuit (fullSignature 2 Bool) ((2 ^ 2 + 1) + (2 ^ 2 + 1)) (2 ^ 2 + 1),
      fermatWordMod 4 (c.eval B2Interp (Fin.append (canonicalFermatBits 4 16)
        (canonicalFermatBits 4 16))) = 1 ∧
      c.size ≤ ssFermatGates 2 + 16 * 2 ^ 2 + 20 := by
  obtain ⟨c, hc, hsz⟩ := exists_b2Circuit_fermatMul 2
  refine ⟨c, ?_, hsz⟩
  rw [hc]
  decide

end CslibFrontierTests.Computability.Circuit.Boolean.FermatNegacyclicB2
