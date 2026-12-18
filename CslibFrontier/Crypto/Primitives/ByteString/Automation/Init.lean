/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `byte_simps`

Declares the simp set `byte_simps` in a file of its own because a simp attribute cannot be applied
in the file that declares it. `CslibFrontier.Crypto.Primitives.ByteString.Automation` populates
`byte_simps` and registers the companion `scoped grind` rules for byte strings, endian codecs,
block slicing, and XOR operations.

## Main definitions

* `byte_simps`: simplifies fixed-length byte string lengths, big-endian and little-endian integer
  round-trips, slice/append/block-splitting equations, and pointwise XOR normal forms.
-/

public meta section

/-- The simp set `byte_simps` normalizes byte-string and bit-block expressions across
`Byte`, `FixedBytes`, `bytesToBitsBE`/`bitsToFixedBytesBE`, big-endian (`i2osp`/`os2ip`,
`natToFixedBytesBE`) and little-endian (`natToFixedBytesLE`/`fixedBytesToNatLE`) codecs,
block pairing/slicing (`FixedBytes.pairBlocks`, `BitString.blocksEquiv`, `BitString.listBlock`),
and pointwise XOR involutions and lengths. -/
register_simp_attr byte_simps

end
