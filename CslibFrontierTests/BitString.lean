/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Probability.BitString.List

/-!
# Core bit-string, projection, and padded-row boundary tests

Consolidated kernel-checked examples for `Cslib.BitString` core operations, bitwise
projections, and padded rows.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BitString

namespace CslibFrontierTests.BitString

open Cslib Cslib.BitString Finset

/-! ### Reading bits as numbers -/

-- `equivFin` and `lsbValue` read the first bit as the least significant digit; `binaryValue`
-- reads the first bit as the most significant digit; `lowBits` writes least significant first;
-- and the numeral bridges connect `equivFin`, `lsbValue`, `binaryValue`, `Nat.ofBits`, and
-- `Nat.testBit`.
example :
    (equivFin 3 ![true, false, true] : ℕ) = 5 ∧
      (equivFin 3 ![false, true, true] : ℕ) = 6 ∧
      lsbValue [false, true, true] = 6 ∧
      binaryValue [false, true, true] = 3 ∧
      binaryValue [true, true, false] = 6 ∧
      lowBits 4 6 = [false, true, true, false] ∧
      lsbValue [true, false, true] = [true, false, true].foldr Nat.bit 0 ∧
      lsbValue (List.ofFn ![true, false, true]) = equivFin 3 ![true, false, true] ∧
      (equivFin 3 ![true, false, true] : ℕ) = Nat.ofBits ![true, false, true] ∧
      (equivFin 3).symm 5 2 = (5 : ℕ).testBit 2 ∧
      binaryValue (List.ofFn ![true, false, true]).reverse = equivFin 3 ![true, false, true] ∧
      Fintype.card (BitString 5) = 32 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    lsbValue_eq_foldr_bit [true, false, true],
    lsbValue_ofFn ![true, false, true],
    val_equivFin_eq_ofBits ![true, false, true],
    equivFin_symm_apply 5 2,
    binaryValue_reverse_ofFn ![true, false, true],
    by rw [BitString.card]; rfl⟩

/-! ### Weight, parity and thresholds -/

example :
    weight ![true, false, true, true] = 3 ∧
      parity 4 ![true, false, true, true] = true ∧
      parity 4 ![true, false, true, false] = false ∧
      threshold 4 3 ![true, false, true, true] = true ∧
      threshold 4 4 ![true, false, true, true] = false ∧
      majority 3 ![true, false, true] = true ∧
      strictMajority 4 ![true, false, true, false] = false ∧
      (weightLayer 5 2).Nonempty ∧
      (weightLayer 5 2).card = 10 ∧
      #{x : BitString 4 | parity 4 x = true} = 8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    weightLayer_nonempty (by decide),
    by rw [card_weightLayer]; rfl,
    card_filter_parity_eq_true (by decide)⟩

/-! ### Blocks and list encodings -/

example :
    List.ofFn (block (m := 2) (k := 4)
        ![true, false, true, true, false, true, true, false] 1) = [false, true, true, false] ∧
      List.ofFn (ofList 4 [true, true]) = [true, true, false, false] ∧
      List.ofFn (ofList 2 [true, false, true]) = [true, false] ∧
      listRow 2 1 [true, false, false, true, true] = [false, true] ∧
      listRow 2 2 [true, false, false, true, true] = [true, false] ∧
      (enum 3).length = 8 ∧
      (enumList 2).Nodup ∧
      flipOn ({0, 2} : Finset (Fin 3)) ![true, false, false] 2 = true ∧
      flipOn ({0, 2} : Finset (Fin 3)) (fun _ => false) 1 = false ∧
      flipOn {i | (![true, false, false] : BitString 3) i ≠ ![false, false, true] i}
        ![true, false, false] = ![false, false, true] :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by rw [flipOn_apply]; decide,
    by rw [flipOn_false]; decide,
    flipOn_filter_ne ![true, false, false] ![false, false, true]⟩

end CslibFrontierTests.BitString

end CslibFrontierTests.Merged.BitString

namespace CslibFrontierTests.Merged.BitStringProjection

open Cslib.BitString

namespace BitStringProjectionTests

/-- Empty widths, equal words, least/most significant differing bits, projections on empty,
repeated, and unsorted position lists, and prefix boundaries. -/
example :
    (differingBits 0 1 2 = ∅ ∧ highestDiff 0 1 2 = 0 ∧ highestDiff 4 9 9 = 0) ∧
    (highestDiff 4 8 9 = 0 ∧ highestDiff 4 1 8 = 3 ∧ highestDiff 4 5 13 = 3) ∧
    (projectBits [] 9 = 0 ∧ projectBits [0, 0] 1 = 3 ∧
      projectBits [3, 0] 1 = 2 ∧ projectBits [3, 0] 8 = 1) ∧
    (lowerBoundary 13 2 = 11 ∧ upperBoundary 13 2 = 12) := by
  decide

/-- Monotone sketch comparison, `highestDiff_spec` on `5 ≠ 13 < 2 ^ 4`, `projectBits_ofFn_eq_sum`
on `![3, 0]`, and `boundary_prefix` on `(13, 2)`. -/
example :
    sketch {0, 1, 3} 16 < sketch {0, 1, 3} 27 ∧
    (highestDiff 4 5 13 < 4 ∧
      (5 : ℕ).testBit (highestDiff 4 5 13) ≠ (13 : ℕ).testBit (highestDiff 4 5 13) ∧
      ∀ i, highestDiff 4 5 13 < i → (5 : ℕ).testBit i = (13 : ℕ).testBit i) ∧
    projectBits (List.ofFn (![3, 0] : Fin 2 → ℕ)) 9 =
      ∑ i : Fin 2, ((9 : ℕ).testBit (![3, 0] i)).toNat * 2 ^ i.val ∧
    (lowerBoundary 13 2 >>> (2 + 1) = 13 >>> (2 + 1) ∧
      upperBoundary 13 2 >>> (2 + 1) = 13 >>> (2 + 1)) :=
  ⟨sketch_lt_of_highestDiff_mem (w := 5) (by decide) (by decide) (by decide) (by decide),
    highestDiff_spec (w := 4) (x := 5) (y := 13) (by decide) (by decide) (by decide),
    projectBits_ofFn_eq_sum (![3, 0] : Fin 2 → ℕ) 9,
    boundary_prefix 13 2⟩

end BitStringProjectionTests

end CslibFrontierTests.Merged.BitStringProjection

namespace CslibFrontierTests.Merged.BitStringRows

namespace CslibFrontierTests.BitStringRows

open Cslib

-- Row indexing, zero-padding on short words, suffix invariance for `listRow_flatMap_append`,
-- zero-width rows, and row replacement (`replaceRow` and `uniformList_replaceRow`).
example (word suffix Z : List Bool) (row : ℕ) :
    (BitString.listRow 3 row word).getD 2 false = word.getD (row * 3 + 2) false ∧
      (BitString.listRow 3 0 [true]).getD 2 false = false ∧
      (BitString.listRow 2 3 [true]).getD 1 false = false ∧
      BitString.listRow 2 1 ([[true, false], [false, true]].flatten ++ suffix) = [false, true] ∧
      BitString.listRow 0 1 ([[], []].flatten ++ suffix) = [] ∧
      BitString.listRow 0 0 word = [] ∧
      BitString.replaceRow 2 3 1 [true, false] [false, false, false, false, true, true] =
        [false, false, true, false, true, true] ∧
      BitString.listRow 2 1 (BitString.replaceRow 2 3 1 [true, false] Z) = [true, false] ∧
      (BitString.uniformList 2).bind (fun x =>
        (BitString.uniformList (3 * 2)).map (BitString.replaceRow 2 3 (1 : Fin 3).val x)) =
        BitString.uniformList (3 * 2) ∧
      (1 - (1 / 2 : ℝ)) ^ 4 ≤ 1 / (1 + (4 : ℝ) * (1 / 2)) :=
  ⟨BitString.getD_listRow (by decide),
    by rw [BitString.getD_listRow (by decide)]; rfl,
    by rw [BitString.getD_listRow (by decide)]; rfl,
    BitString.listRow_flatMap_append (width := 2) id [[true, false], [false, true]]
      (by simp) suffix 1 (by decide),
    BitString.listRow_flatMap_append (width := 0) id [[], []] (by simp) suffix 1 (by decide),
    by rw [BitString.listRow_zero]; rfl,
    by decide,
    by simpa using
      BitString.listRow_replaceRow (j := 1) (x := [true, false]) rfl Z (i := 1) (by decide),
    BitString.uniformList_replaceRow 2 3 1,
    Real.one_sub_pow_le_one_div_one_add_mul (by norm_num) (by norm_num) 4⟩

-- Pointwise XOR cancellation, `uniformList` invariance under one-time-pad masking, point-mass
-- bound `1 / 2 ^ n`, finite-set union bound, and finite-cache lookup union bound.
example :
    List.zipWith Bool.xor [true, false, true]
        (List.zipWith Bool.xor [true, false, true] [false, true, true]) =
      [false, true, true] ∧
    (BitString.uniformList 3).map (fun pad => List.zipWith Bool.xor pad [true, false, true]) =
      BitString.uniformList 3 ∧
    ((BitString.uniformList 3).map
        (fun pad => List.zipWith Bool.xor pad [true, false, true])) [false, false, false] ≤
      (1 : ENNReal) / 2 ^ 3 ∧
    (BitString.uniformList 3).map
        (fun pad => List.zipWith Bool.xor (pad.take 3) [true, false, true]) =
      BitString.uniformList 3 ∧
    BitString.uniformList 3 [true, false, true] ≤ (1 : ENNReal) / 2 ^ 3 ∧
    (BitString.uniformList 3).toOuterMeasure ({[true, false, true], [false, true, false]} :
        Finset (List Bool)) ≤
      (({[true, false, true], [false, true, false]} : Finset (List Bool)).card : ENNReal) *
        ((1 : ENNReal) / 2 ^ 3) ∧
    (BitString.uniformList 3).toOuterMeasure
        {r | ([([true, false, true], [false])] : List (List Bool × List Bool)).lookup r |>.isSome} ≤
      (([([true, false, true], [false])] : List (List Bool × List Bool)).length : ENNReal) *
        ((1 : ENNReal) / 2 ^ 3) :=
  ⟨BitString.zipWith_xor_self_left [true, false, true] [false, true, true] rfl,
    BitString.uniformList_map_zipWith_xor [true, false, true],
    by rw [show (3 : ℕ) = [true, false, true].length from rfl,
         BitString.uniformList_map_zipWith_xor [true, false, true]]
       exact BitString.uniformList_apply_le 3 [false, false, false],
    BitString.uniformList_map_take_zipWith_xor rfl,
    BitString.uniformList_apply_le 3 [true, false, true],
    BitString.toOuterMeasure_uniformList_finset_le 3 {[true, false, true], [false, true, false]},
    BitString.toOuterMeasure_lookup_uniformList_le 3 [([true, false, true], [false])]⟩

end CslibFrontierTests.BitStringRows

end CslibFrontierTests.Merged.BitStringRows
