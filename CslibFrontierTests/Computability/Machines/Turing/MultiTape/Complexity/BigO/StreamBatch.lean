/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Tests for `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch`

Module-boundary checks for parameterized streaming `List.map`, `List.range`,
radix-sort-backed batch indexed lookup (`List.map (table.getD · dflt)`), and
linear-times-polylog `List.zipWith`.
-/

namespace CslibFrontierTests.StreamBatch

open Cslib Turing.MultiTapeTM ComputableInPolyTime

example :
    ∃ d, ComputableInO (fun q : ℕ × List ℕ => q.2.map fun a => q.1 + a)
      (encProd encNat (encList encNat)) (encList encNat)
      (fun q => (encProd encNat (encList encNat) q).length +
        (q.2.length + 1) * ((encNat q.1).length + listMax (fun a => (encNat a).length) q.2 + 1) ^ d)
      (fun q => (encProd encNat (encList encNat) q).length +
        (q.2.length + 1) *
          ((encNat q.1).length + listMax (fun a => (encNat a).length) q.2 + 1) ^ d) :=
  computableInO_streamMapWith (fun q : ℕ × ℕ => q.1 + q.2) binary_add

example :
    ∃ d, ComputableInO List.range encNat (encList encNat)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d) :=
  computableInO_listRange

example :
    ∃ d, ComputableInO (fun q : (ℕ × List ℕ) × List ℕ => q.2.map fun idx => q.1.2.getD idx q.1.1)
      (encProd (encProd encNat (encList encNat)) (encList encNat)) (encList encNat)
      (fun q => (encProd (encProd encNat (encList encNat)) (encList encNat) q).length +
        (q.1.2.length + q.2.length + 1) *
          (Nat.log2 (q.1.2.length + q.2.length + 1) + (encNat q.1.1).length +
            listMax (fun b => (encNat b).length) q.1.2 +
            listMax (fun i => (encNat i).length) q.2 + 1) ^ d)
      (fun q => (encProd (encProd encNat (encList encNat)) (encList encNat) q).length +
        (q.1.2.length + q.2.length + 1) *
          (Nat.log2 (q.1.2.length + q.2.length + 1) + (encNat q.1.1).length +
            listMax (fun b => (encNat b).length) q.1.2 +
            listMax (fun i => (encNat i).length) q.2 + 1) ^ d) :=
  computableInO_listMap_getD encNat

example :
    ∃ d, ComputableInO (fun q : List ℕ × List ℕ => List.zipWith (· + ·) q.1 q.2)
      (encProd (encList encNat) (encList encNat)) (encList encNat)
      (fun q => (encProd (encList encNat) (encList encNat) q).length +
        (q.1.length + q.2.length + 1) *
          (Nat.log2 (q.1.length + q.2.length + 1) +
            listMax (fun a => (encNat a).length) q.1 +
            listMax (fun b => (encNat b).length) q.2 + 1) ^ d)
      (fun q => (encProd (encList encNat) (encList encNat) q).length +
        (q.1.length + q.2.length + 1) *
          (Nat.log2 (q.1.length + q.2.length + 1) +
            listMax (fun a => (encNat a).length) q.1 +
            listMax (fun b => (encNat b).length) q.2 + 1) ^ d) :=
  computableInO_listZipWith (fun p : ℕ × ℕ => p.1 + p.2) binary_add

example : ([10, 20, 30] : List ℕ).getD 1 99 = 20 ∧
    ([10, 20, 30] : List ℕ).getD 5 99 = 99 := by
  decide

example : List.zipWith (· + ·) [1, 2, 3] [10, 20] = [11, 22] := by decide

end CslibFrontierTests.StreamBatch
