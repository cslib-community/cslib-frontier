/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.Data.BitString.WordOps)

import CslibFrontier.Foundations.Data.BitString.WordOps

/-!
# Concrete boundary-witness tests for `Cslib.BitString.WordOps`

Exercises `CslibFrontier.Foundations.Data.BitString.WordOps` using plain `import` (no `import all`)
via concrete `w = 4` and `w = 8` witnesses and boundary separations (XOR vs. modular `+`,
`BitVec.ofNat` wrap-around at `k ≥ 2 ^ w`, `Fin.append` vs. MSB-first `BitVec.append`,
out-of-range zero-padding in `sliceBits`, necessity of `lo₂ + len₂ ≤ len₁` in
`sliceBits_sliceBits`, coordinatewise vs. numeric order, and truncation weight drop).
-/

set_option linter.privateModule false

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
