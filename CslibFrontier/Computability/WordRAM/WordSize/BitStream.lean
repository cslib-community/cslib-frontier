/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.BitStream.Layout
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream.Programs

/-!
# Tight unaligned bit-stream load, store, and packed-boundary helpers

This module re-exports the pure tight bit-stream layout and invariants
(`WordSize.BitStream.Layout`) together with the runtime-width `Basis.exact` slice, single-word,
multi-limb, and packed-boundary Word-RAM programs (`WordSize.BitStream.Programs`).

## Main definitions

* `Cslib.WordRAM.WordSize.packedWords`, `readBit`, `readWord`, `writeWord`, `TrailingZero`,
  `PackedMem`, `packMemPrefix` (from `WordSize.BitStream.Layout`).
* `Cslib.WordRAM.WordSize.readSliceCode`, `writeSliceCode`, `readWordSingleCode`,
  `writeWordSingleCode`, `limbRegs`, `readWordLimbsCode`, `writeWordLimbsCode`, `packedEndCode`,
  `maskTailCode`, `clearTailMem` (from `WordSize.BitStream.Programs`).

## Main results

* Tight sizing, continuous bit-stream, `PackedMem`, and `packMemPrefix` laws in
  `WordSize.BitStream.Layout`.
* Store-free and frontier-bounded `ExecBounded` specifications for guarded slices, single-register
  words, multi-limb words, packed-end, and tail-masking routines in `WordSize.BitStream.Programs`.
-/
