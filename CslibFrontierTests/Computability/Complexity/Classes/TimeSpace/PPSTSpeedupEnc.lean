/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` `enc_structure` layouts of private
-- `ScanPrevQuery` / `encScanPrevQuery`, `TableLookupIn` / `encTableLookupIn`,
-- `ProviderLookupIn` / `encProviderLookupIn`, and `ExtractXWinIn` / `encExtractXWinIn` in
-- `TimeSpace.PPSTSpeedup` without exposing private declarations.
import all CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup

/-!
# Encoding-word regression test for `TimeSpace.PPSTSpeedup`

Checks by `rfl` that:
* private `encTableLookupIn` on `TableLookupIn` agrees bit-for-bit with the former
  `encProd encNat (encProd (encList encBits) (encList encBits))` tuple encoding;
* private `encExtractXWinIn` on `ExtractXWinIn` agrees bit-for-bit with the former
  `encProd encBits (encProd encNat encIntBin)` tuple encoding;
* private flattened `encScanPrevQuery` (on `ScanPrevQuery`) and `encProviderLookupIn`
  (on `ProviderLookupIn`) match their expected right-nested `encProd` layouts.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.PPSTSpeedupEnc

open Cslib.Complexity.PPST Turing.MultiTapeTM

example {k : ℕ} (x : ScanPrevQuery k) :
    encScanPrevQuery k x =
      encProd encNat (encProd (encPi encIntBin) (encList encBits))
        (x.target, x.base, x.stream) := rfl

example (x : TableLookupIn) :
    encTableLookupIn x =
      encProd encNat (encProd (encList encBits) (encList encBits))
        (x.target, x.idx, x.views) := rfl

example (x : ProviderLookupIn) :
    encProviderLookupIn x =
      encProd encNat (encProd (encList encBits)
        (encProd (encList encBits) (encProd (encList encBits) (encList encBits))))
        (x.target, x.jIdx, x.jViews, x.aIdx, x.aViews) := rfl

example (x : ExtractXWinIn) :
    encExtractXWinIn x =
      encProd encBits (encProd encNat encIntBin)
        (x.raw, x.blockWidth, x.blockIdx) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.PPSTSpeedupEnc
