/-
Copyright (c) 2026 Samuel Schlesinger, Aviv Bar Natan, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Aviv Bar Natan, Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.BitString.FunctionTables
import CslibFrontier.Foundations.Data.BitString.Pad10Star
import CslibFrontier.Foundations.Data.BitString.Support
import CslibFrontier.Foundations.Data.BitString.WordOps

set_option linter.privateModule false

/-!
# Concrete boundary-witness tests for `Cslib.BitString.WordOps`

Exercises `CslibFrontier.Foundations.Data.BitString.WordOps` using plain `import` (no `import all`)
via concrete `w = 4` and `w = 8` witnesses and boundary separations (XOR vs. modular `+`,
`BitVec.ofNat` wrap-around at `k ≥ 2 ^ w`, `Fin.append` vs. MSB-first `BitVec.append`,
out-of-range zero-padding in `sliceBits`, necessity of `lo₂ + len₂ ≤ len₁` in
`sliceBits_sliceBits`, coordinatewise vs. numeric order, and truncation weight drop).
-/

namespace CslibFrontierTests.BitString.WordOps

open Cslib Cslib.BitString

/-! ### 1. Bitwise algebra across `equivBitVec` (`w = 4, 8`) -/

-- Concrete 4-bit and 8-bit witnesses for XOR (`+`), AND (`*`), OR (`⊔`), `1`/`allOnes`, and
-- separation between `BooleanRing` `+` (XOR: `11 ⊕ 6 = 13`) and modular `BitVec` `+`
-- (`11 + 6 = 1`).
example :
    let x4 : BitString 4 := ![true, true, false, true]   -- 11#4
    let y4 : BitString 4 := ![false, true, true, false]  -- 6#4
    let x8 : BitString 8 := equivBitVec.symm 0xA5#8
    let y8 : BitString 8 := equivBitVec.symm 0x3C#8
    equivBitVec (x4 + y4) = 13#4 ∧
    equivBitVec (x4 * y4) = 2#4 ∧
    equivBitVec (x4 ⊔ y4) = 15#4 ∧
    equivBitVec (1 : BitString 4) = BitVec.allOnes 4 ∧
    equivBitVec (x4 + y4) ≠ equivBitVec x4 + equivBitVec y4 ∧
    equivBitVec (x8 + y8) = 0x99#8 ∧
    equivBitVec (x8 * y8) = 0x24#8 ∧
    equivBitVec (x8 ⊔ y8) = 0xBD#8 := by
  decide

/-! ### 2. `BitVec.ofNat`, `equivFin`, and `Nat.testBit` round-trips -/

-- Round-trips at `w = 4` and `w = 8`, including wrap-around at `k = 21 ≥ 2 ^ 4` (`21 % 16 = 5`).
example :
    equivBitVec.symm (BitVec.ofNat 4 21) = (fun i : Fin 4 => (21 : ℕ).testBit i.val) ∧
    equivBitVec (fun i : Fin 4 => (21 : ℕ).testBit i.val) = 5#4 ∧
    (equivFin 8 (equivBitVec.symm 0xCA#8) : ℕ) = 0xCA ∧
    equivBitVec (equivBitVec.symm 0xCA#8) = BitVec.ofFin (equivFin 8 (equivBitVec.symm 0xCA#8)) :=
  ⟨equivBitVec_symm_ofNat 4 21, by rw [equivBitVec_of_testBit]; decide,
    by rw [val_equivFin_equivBitVec_symm]; decide,
    equivBitVec_eq_ofFin (equivBitVec.symm 0xCA#8)⟩

/-! ### 3. Structural word operations (`Fin.append`, `fstBits`, `sndBits`, `zeroExtend`, `single`)
-/

-- Endianness of `Fin.append`: `u = 5#3` (low 3 bits) appended with `v = 0x12#5` (high 5 bits)
-- gives `(0x12 << 3) | 5 = 0x95#8`, distinct from `(5 << 5) | 0x12 = 0xB2#8`.
example :
    let u : BitString 3 := ![true, false, true]                   -- 5#3
    let v : BitString 5 := ![false, true, false, false, true]     -- 18#5 = 0x12#5
    equivBitVec (Fin.append u v) = 0x95#8 ∧
    equivBitVec (Fin.append u v) = (equivBitVec v ++ equivBitVec u).cast (Nat.add_comm 5 3) ∧
    equivBitVec (fstBits (Fin.append u v)) = 5#3 ∧
    equivBitVec (sndBits (Fin.append u v)) = 0x12#5 ∧
    equivBitVec (zeroExtend (d' := 8) u) = 5#8 ∧
    equivBitVec (zeroExtend (d' := 2) u) = 1#2 ∧
    equivBitVec (Pi.single (⟨5, by decide⟩ : Fin 8) true : BitString 8) = 32#8 := by
  decide

/-! ### 4. Contiguous subword slicing (`sliceBits`) and boundary witnesses -/

-- Concrete 8-bit slicing (`0xD6 = 0b1101_0110`):
-- - in-range slice `[2, 6)` gives `0b0101 = 5#4` (`0xD6 / 4 % 16 = 5`);
-- - out-of-range slice `[6, 10)` zero-pads the top two bits to `0b0011 = 3#4`;
-- - adjacent slices `[1, 4)` and `[4, 7)` concatenate back to `[1, 7)`.
-- Boundary necessity: at `n = 4, x = 1, lo₁ = 0, len₁ = 2, lo₂ = 1, len₂ = 2`
-- (`lo₂ + len₂ > len₁`), nested slicing returns `![true, false]` whereas direct slicing returns
-- `![true, true]`.
example :
    let x : BitString 8 := equivBitVec.symm 0xD6#8
    equivBitVec (sliceBits x 2 4) = 5#4 ∧
    (equivFin 4 (sliceBits x 2 4) : ℕ) = 0xD6 / 2 ^ 2 % 2 ^ 4 ∧
    equivBitVec (sliceBits x 6 4) = 3#4 ∧
    Fin.append (sliceBits x 1 3) (sliceBits x 4 3) = sliceBits x 1 6 ∧
    sliceBits (sliceBits (1 : BitString 4) 0 2) 1 2 ≠ sliceBits (1 : BitString 4) 1 2 := by
  refine ⟨by decide, by rw [val_equivFin_sliceBits, val_equivFin_equivBitVec_symm]; decide,
    by decide, append_sliceBits _, ?_⟩
  intro h
  have h1 := congrFun h ⟨1, by decide⟩
  simp [sliceBits] at h1

/-! ### 5. Coordinatewise order, Hamming weight algebra, `BitVec` popcount, and `𝔽₂` inner products
-/

-- Concrete 4-bit and 8-bit witnesses:
-- - `1#4 ≤ 2#4` numerically as `BitVec`, yet `¬ (equivBitVec.symm 1#4 ≤ equivBitVec.symm 2#4)`;
-- - `0xA5#8` (weight 4) and `0x3C#8` (weight 4): `AND = 0x24#8` (weight 2), `XOR = 0x99#8`
--   (weight 4), `OR = 0xBD#8` (weight 6), `4 + 2*2 = 4 + 4`, `2 + 6 = 4 + 4`, inner product `0`;
-- - truncation `setWidth 4` on `0xA5#8` drops weight from `4` to `2` (`w' < w` boundary).
example :
    (1#4 ≤ 2#4) ∧
    ¬ (equivBitVec.symm 1#4 ≤ equivBitVec.symm 2#4) ∧
    weight (equivBitVec.symm 0xA5#8) = 4 ∧
    weight (equivBitVec.symm 0x3C#8) = 4 ∧
    hammingDist (equivBitVec.symm 0xA5#8) (equivBitVec.symm 0x3C#8) = 4 ∧
    equivBitVec.symm 0xA5#8 ⬝ᵥ equivBitVec.symm 0x3C#8 = false ∧
    toZModSpace (Fin 8) (equivBitVec.symm 0xA5#8) ⬝ᵥ
      toZModSpace (Fin 8) (equivBitVec.symm 0x3C#8) = (0 : ZMod 2) ∧
    weight (equivBitVec.symm ((0xA5#8).setWidth 4)) < weight (equivBitVec.symm 0xA5#8) := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · intro h
    have h0 := h 0
    simp only [equivBitVec_symm_apply] at h0
    exact absurd h0 (by decide)
  · rw [hammingDist_equivBitVec_symm]
    decide
  · rw [dotProduct_equivBitVec_symm]
    decide
  · rw [toZModSpace_dotProduct_eq_weight_mul, ← equivBitVec_symm_and]
    decide

end CslibFrontierTests.BitString.WordOps

/-! ## Consolidated tests from `Data/BitString/FunctionTables.lean` -/

/-! # Tests for `Cslib.BitString.decodeTables` -/

namespace CslibFrontierTests.BitString.FunctionTables

open Cslib Cslib.BitString Finset

-- 1. Block layout: with blocks of width 2, the table of the second function starts at bit 2.
example : decodeTables 2 (fun _ : Fin 2 => 1) [false, true, true, false] 1 ![false] = true := by
  rw [decodeTables_apply]
  decide

example : decodeTables 2 (fun _ : Fin 2 => 1) [false, true, true, false] 1 ![true] = false := by
  rw [decodeTables_apply]
  decide

-- 2. Missing bits read `false`: a one-bit list leaves the second table all `false`.
example (y : BitString 2) : decodeTables 4 (fun _ : Fin 2 => 2) [true] 1 y = false := by
  rw [decodeTables_apply]
  revert y
  decide

-- 3. Uniformity: one family of a single 1-input function is decoded from exactly two of the
-- `2 ^ 3` strings, since bit 2 is never read.
example : #{r : Fin 3 → Bool | decodeTables 2 (fun _ => 1) (List.ofFn r) ∈
    ({fun _ _ => true} : Finset ((v : Fin 1) → BooleanFunction 1))} = 2 := by
  have h := card_filter_decodeTables_mem_mul (n := 1) (B := 2) (p := 3) (ℓ := fun _ => 1)
    (by decide) (by decide) {fun _ _ => true}
  simp only [Finset.card_singleton, Finset.univ_unique, Finset.sum_singleton] at h
  omega

-- 4. The counting form a randomized reduction uses: if at most a third of the families are bad,
-- at most a third of the random strings decode to a bad family.
example {n B p : ℕ} {ℓ : Fin n → ℕ} (hℓ : ∀ v, 2 ^ ℓ v ≤ B) (hp : n * B ≤ p)
    (S : Finset ((v : Fin n) → BooleanFunction (ℓ v)))
    (hS : 3 * #S ≤ Fintype.card ((v : Fin n) → BooleanFunction (ℓ v))) :
    3 * #{r : Fin p → Bool | decodeTables B ℓ (List.ofFn r) ∈ S} ≤ 2 ^ p := by
  simpa using mul_card_filter_decodeTables_mem_le (b := 1) hℓ hp (by simpa using hS)

end CslibFrontierTests.BitString.FunctionTables

/-! ## Consolidated tests from `Data/BitString/Pad10Star.lean` -/

/-! # Tests for `Cslib.BitString.pad10star` and `Cslib.BitString.toBlocks` -/

namespace CslibFrontierTests.BitString.Pad10Star

open Cslib Cslib.BitString

-- 1. Padding: a `1`, then zeros up to the next multiple of the block length; a list of whole
-- blocks gets one more block.
example : pad10star 3 [true] = [true, true, false] := rfl

example : pad10star 2 [false, true] = [false, true, true, false] := rfl

example : (pad10star 3 [false, true, true, false]).length = 6 := length_pad10star (by decide) _

-- 2. Cutting drops an incomplete last block, and there are no blocks of width `0`.
example : toBlocks 2 [true, false, false, true, true] = [![true, false], ![false, true]] := by
  decide

example (l : List Bool) : toBlocks 0 l = [] := List.eq_nil_of_length_eq_zero (by simp)

-- 3. Block `k` of the padded list, read from the list itself: there are `L.length / r + 1`
-- blocks, and the zeros of the padding are the default of `getD`.
example {r : ℕ} (hr : 0 < r) (L : List Bool) (k : ℕ) :
    (toBlocks r (pad10star r L))[k]? =
      if k < L.length / r + 1 then some fun i : Fin r => (L ++ [true]).getD (k * r + i) false
      else none := by
  simp only [getElem?_toBlocks, length_pad10star_div hr, getD_pad10star]

-- 4. The padded list is the concatenation of its blocks, and it determines the list.
example {r : ℕ} (hr : 0 < r) (L : List Bool) :
    (toBlocks r (pad10star r L)).flatMap List.ofFn = pad10star r L :=
  flatMap_ofFn_toBlocks (dvd_length_pad10star hr L)

example : toBlocks 2 (pad10star 2 [true]) ≠ toBlocks 2 (pad10star 2 [true, true]) :=
  fun h => by simpa using toBlocks_pad10star_injective (by decide) h

end CslibFrontierTests.BitString.Pad10Star

/-! ## Consolidated tests from `Data/BitString/Support.lean` -/

/-! # Unit tests for `Cslib.BitString.supportOfList` and `Cslib.BitString.indicatorList` -/

namespace CslibFrontierTests.BitString.Support

open Cslib.BitString

-- 1. Empty, exact-length, padded-short, and truncated-long words, plus `mem_supportOfList`.
example : supportOfList 0 [true, false] = ∅ ∧
    supportOfList 4 [true, false, true, false] = ({0, 2} : Finset (Fin 4)) ∧
    supportOfList 4 [true] = ({0} : Finset (Fin 4)) ∧
    supportOfList 2 [false, true, true, true] = ({1} : Finset (Fin 2)) ∧
    ((⟨2, by decide⟩ : Fin 4) ∈ supportOfList 4 [true, false, true, false]) ∧
    ((⟨1, by decide⟩ : Fin 4) ∉ supportOfList 4 [true, false, true, false]) :=
  ⟨by decide, by decide, by decide, by decide, mem_supportOfList.mpr rfl,
    mt mem_supportOfList.mp (by decide)⟩

-- 2. Round-trips `supportOfList_ofFn_decide` and `ofFn_decide_mem_supportOfList` + length control.
example :
    supportOfList 4 (List.ofFn fun i : Fin 4 => decide (i ∈ ({1, 3} : Finset (Fin 4)))) = {1, 3} ∧
    (List.ofFn fun i : Fin 3 => decide (i ∈ supportOfList 3 [false, true, true])) =
      [false, true, true] ∧
    (List.ofFn fun i : Fin 2 => decide (i ∈ supportOfList 2 [true])) ≠ [true] :=
  ⟨supportOfList_ofFn_decide {1, 3}, ofFn_decide_mem_supportOfList rfl, by decide⟩

-- 3. `supportOfList_injective_of_length` and `card_supportOfList_of_length` + length controls.
example {w : List Bool} (hw : w.length = 3)
    (h : supportOfList 3 w = supportOfList 3 [true, false, true]) :
    w = [true, false, true] ∧ (supportOfList 3 w).card = 2 ∧
      (supportOfList 2 [true] = supportOfList 2 [true, false] ∧ [true] ≠ [true, false]) ∧
      (supportOfList 2 [true, true, true]).card ≠ [true, true, true].count true :=
  ⟨supportOfList_injective_of_length hw rfl h,
    by rw [card_supportOfList_of_length hw, supportOfList_injective_of_length hw rfl h]; rfl,
    by decide, by decide⟩

-- 4. `indicatorList` inverts `supportOfList`, counts the subset, and sets bits on `insert`.
example : indicatorList ({1, 3} : Finset (Fin 4)) = [false, true, false, true] ∧
    supportOfList 4 (indicatorList ({1, 3} : Finset (Fin 4))) = {1, 3} ∧
    (indicatorList ({1, 3} : Finset (Fin 4))).count true = 2 ∧
    indicatorList (insert 0 ({1, 3} : Finset (Fin 4))) = [true, true, false, true] :=
  ⟨by decide, supportOfList_indicatorList _, count_true_indicatorList _,
    by rw [indicatorList_insert]; decide⟩

end CslibFrontierTests.BitString.Support
