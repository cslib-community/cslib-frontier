/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.NisanSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.SaksZhouSeed
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON

/-! # Nisan's generator and log-squared space simulation tests -/

namespace CslibFrontierTests.NisanGenerator

open Cslib Cslib.BranchingPrograms Cslib.Crypto.PRG Cslib.Crypto.PRG.Nisan

/-- Parity of `L` bits as a read-once branching program of width `2`. -/
private def parity (L : ℕ) : ReadOnceProgram L (Fin 2) Bool where
  start := 0
  step _ s a := if a then s + 1 else s
  accept s := s = 1

example : (parity 3).eval ![true, false, true] = false := by decide

example : (parity 4).eval ![true, true, false, true] = true := by decide

-- The `i`-th instruction from the end of the monoid program reads position `i`.
example : (parity 3).toMonoidProgram.eval ![true, false, false] (parity 3).start = 1 := by
  rw [ReadOnceProgram.eval_toMonoidProgram]
  decide

-- Regrouping `2 * 2` bits into two blocks of two bits keeps the output.
example : (parity (2 * 2)).blocks.eval ![![true, false], ![true, true]] = true := by
  rw [ReadOnceProgram.eval_blocks]
  decide

-- Parity is a read-once test of width `2`: the admissibility predicate is inhabited.
example (L : ℕ) : IsReadOnceTest 2 (fun x : Fin L → Bool => PMF.pure ((parity L).eval x)) :=
  ⟨parity L, rfl⟩

-- A program of width `1` has a constant output, so the test reading one bit is not a read-once
-- test of width `1`: the admissibility predicate is not trivial.
example : ¬IsReadOnceTest 1 (fun x : Fin 1 → Bool => PMF.pure (x 0)) := by
  rintro ⟨P, hP⟩
  have hconst : P.eval ![true] = P.eval ![false] := by
    simp only [ReadOnceProgram.eval,
      Subsingleton.elim (P.finalState ![true]) (P.finalState ![false])]
  have h := congrArg (fun p : PMF Bool => p true)
    ((congrFun hP ![true]).trans ((congrArg PMF.pure hconst).trans (congrFun hP ![false]).symm))
  simp at h

-- The first seed acts first and chooses the most significant bit of the block index:
-- the blocks for the seeds `(1, 2)` are `x`, `h 2 x`, `h 1 x`, `h 2 (h 1 x)`.
example : blocks (fun i x : ℕ => 10 * x + i) 2 0 ![1, 2] = ![0, 2, 1, 12] := by decide

-- With no hash seeds the generator outputs its block: the error bound is `0`.
example : (bitGenerator 3 0).Secure (IsReadOnceTest 5) 0 := by
  simpa using secure_bitGenerator 3 0 5

-- The generator on bit strings stretches: `48` seed bits into `64` output bits.
example : Fintype.card (BitSeed 4 4) = 2 ^ 48 ∧ 2 ^ 4 * 4 = 64 := by
  rw [card_bitSeed]
  decide

-- The parameters of Nisan's theorem: width up to `2 ^ 1` and error `1 / 2` with `k = 10` and
-- `n = 2 (10 + 1 + 1) = 24`. The generator stretches `734` seed bits into `24576` output bits.
example : (bitGenerator 24 10).Secure (IsReadOnceTest 2) 2⁻¹ ∧
    Fintype.card (BitSeed 24 10) = 2 ^ 734 ∧ 2 ^ 10 * 24 = 24576 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h := secure_bitGenerator_of_le 10 1 1 2 (by norm_num)
    rwa [pow_one] at h
  · rw [card_bitSeed]

end CslibFrontierTests.NisanGenerator

namespace CslibFrontierTests.NisanGeneratorSpace

open Cslib.Probability Cslib.Crypto.PRG.Nisan Cslib.Complexity

-- Orientation of the Toeplitz matrix, with blocks of `n = 2` bits: the diagonals are bits `0, 1, 2`
-- of the seed and the offset bits `3, 4`, and `toeplitz a i j = a (i + 1 - j)`. With only diagonal
-- `2` set (`z = 4`), the block `x = 1` (only `x₀`) hashes to `(a 1, a 2) = (0, 1)`, that is `2`,
-- while `x = 2` (only `x₁`) hashes to `(a 0, a 1) = (0, 0)`. A transposed matrix would swap them.
example : toeplitzHashNat 2 4 0 1 = 2 := by decide
example : toeplitzHashNat 2 4 0 2 = 0 := by decide
-- The offset is added: setting offset bit `0` (seed bit `3`) flips output bit `0`.
example : toeplitzHashNat 2 (4 + 8) 0 1 = 3 := by decide
-- The seed is read from the offset `o`: shifting the seed by one bit and reading from `1` agrees.
example : toeplitzHashNat 2 8 1 1 = 2 := by decide

-- The packed bits agree with `Cslib.Probability.toeplitzHash` on every block of two bits for a seed
-- with every diagonal and offset bit set.
example : ∀ x : Fin 4, ∀ i : Fin 2, (toeplitzHashNat 2 31 0 x).testBit i =
    toeplitzHash (hashSeedOfNat 2 31 0) (fun j : Fin 2 => (x : ℕ).testBit j) i := by
  decide

-- The on-demand bits of the generator with blocks of `2` bits and one hash seed (`2 ^ 1 * 2 = 4`
-- output bits, seeds of `2 + 1 * 5 = 7` bits) stream the output of `bitGenerator`, for every seed.
example : ∀ z : Fin (2 ^ 7), (List.ofFn fun j : Fin (2 ^ 1 * 2) => bitGeneratorNat 2 1 z j) =
    List.ofFn (bitGenerator 2 1 (seedOfNat 2 1 z)) := by
  decide

-- With two hash seeds the last block applies both hashes, in order: the block index `3 = 0b11`
-- selects both levels, on seeds of `2 + 2 * 5 = 12` bits.
example : ∀ j : Fin (2 ^ 2 * 2),
    bitGeneratorNat 2 2 2741 j = bitGenerator 2 2 (seedOfNat 2 2 2741) j := by
  decide
example : ∀ j : Fin (2 ^ 2 * 2),
    bitGeneratorNat 2 2 1234 j = bitGenerator 2 2 (seedOfNat 2 2 1234) j := by
  decide

-- Boundary `k = 0`: the generator outputs its seed block.
example (z : ℕ) : bitGeneratorNat 3 0 z 1 = z.testBit 1 := by
  simp [bitGeneratorNat, blockNat]

-- Bits 0 and 1 carry the one-bit Toeplitz diagonal and offset. The following four bits
-- encode shifts 2 and 1, least significant bit first in each two-bit field.
example :
    let s := SaksZhou.nisanShiftSeedOfNat 1 1 2 2 25
    (s.1 0).1 0 = true ∧ (s.1 0).2 0 = false ∧ s.2 0 = 2 ∧ s.2 1 = 1 := by
  decide

-- The first Nisan block bypasses the affine hash. Even though high bits of the counter
-- remain in the register, its numeric letter is just the low input bit. The next block uses
-- the affine hash with zero diagonal and unit offset.
example : SaksZhou.nisanBlockValue 1 1 26 0 0 = 0 ∧
    SaksZhou.nisanBlockValue 1 1 26 0 1 = 1 := by decide

-- Zero-width hashes consume no counter bits. With zero-width shifts as well, there is
-- exactly one counter value, even when several rounds have been requested.
example :
    (List.range (2 ^ (2 * (3 * 0 - 1) + 3 * 0))).countP
      (fun z => (SaksZhou.nisanShiftSeedOfNat 0 2 3 0 z).2 2 == 0) = 1 := by decide

-- `BPL ⊆ DSPACE(log² n)` has only class membership as hypothesis, and it is met: undirected
-- connectivity is in `L ⊆ BPL`, so it is decided within `O(log² n)` work cells.
example : USTCON ∈ DSPACE encUSTCON fun n => Nat.log2 n ^ 2 :=
  BPL_subset_DSPACE_log2_sq (L_subset_BPL USTCON_mem_L)

end CslibFrontierTests.NisanGeneratorSpace
