/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Exact.AddSub
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.CmpBitwise
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.Mul
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.ShiftRightPow2
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.ShiftLeft
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.DivMod

/-!
# Runtime-width multiword arithmetic over the exact basis

Umbrella module re-exporting uniform, register-only `Cslib.WordRAM.Code .exact` routines for
fixed-width multiword unsigned arithmetic in half-word little-endian radix
`β = Multiword.radix w = 2 ^ (w / 2)`:

* `CslibFrontier.Computability.WordRAM.Multiword.Exact.Core`: workspace setup (`setupCode`),
  register-list zeroing/copying/padding (`clearCode`, `copyCode`, `copyPadCode`), and shared
  high-to-low scalar division (`divScalarCell`, `divScalarDigits`).
* `CslibFrontier.Computability.WordRAM.Multiword.Exact.AddSub`: `d`-limb addition with carry
  (`addCode`), subtraction with borrow (`subCode`), and truncating subtraction (`truncSubCode`).
* `CslibFrontier.Computability.WordRAM.Multiword.Exact.CmpBitwise`: zero test (`isZeroCode`),
  equality (`eqCode`), strict comparison (`ltCode`), and limbwise bitwise operations
  (`bitwiseCode`).
* `CslibFrontier.Computability.WordRAM.Multiword.Exact.Mul`: scalar-by-multiword multiplication
  (`mulScalarCode`) and schoolbook `m`-by-`n`-limb multiplication (`mulCode`).
* `CslibFrontier.Computability.WordRAM.Multiword.Exact.ShiftRightPow2`: variable right shift
  (`shiftRightCode`) and runtime `(d + 1)`-limb power-of-two builder (`pow2Code`).
* `CslibFrontier.Computability.WordRAM.Multiword.Exact.ShiftLeft`: overflow-checked variable left
  shift (`shiftLeftCode`).
* `CslibFrontier.Computability.WordRAM.Multiword.Exact.DivStep`, `DivNorm`, `DivMod`: normalized
  multiword long division and remainder (`divModCode`).
-/
