/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization

/-!
# Degree-(1, 1) certificates for MSB binary decoding

This low-fan-out module provides the `ComputableInDegree` certificate for
`Cslib.BitString.binaryValue` (most-significant-first binary word decoding, via private
`bitsToNat` for little-endian `ofBits`) without modifying high-fan-out encoding or polytime hubs.

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.binaryValue`: degree-`(1, 1)` MSB decoding.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

private theorem bitsToNat : ComputableInDegree ofBits encBits encNat 1 1 :=
  ComputableInO.bitsToNat.computableInDegree
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl

/-- Decode arbitrary most-significant-first bit words to binary naturals with degree `(1, 1)`. -/
theorem binaryValue : ComputableInDegree Cslib.BitString.binaryValue encBits encNat 1 1 :=
  (bitsToNat.comp bitsReverse).of_enc_eq fun w => by
    simp only [Function.comp_apply, ofBits_eq_lsbValue,
      Cslib.BitString.lsbValue_eq_binaryValue_reverse, List.reverse_reverse]

end Turing.MultiTapeTM.ComputableInDegree
