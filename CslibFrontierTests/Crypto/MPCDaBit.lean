/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.DaBit

/-!
# Concrete and Boundary Tests for `CslibFrontier.Crypto.Protocols.MPC.DaBit`

Concrete `ZMod 17` (`k = 4`, `m = 3`) and `ZMod 16` boundary witnesses for `DaBit`, `b2aAuthShare`,
`EdaBit`, and `a2bMasked`:
1. Positive support membership (`d17`, `e17`) and negative support exclusion (`badDaBit`,
   `badEdaBit`).
2. `b2aAuthShare` MAC invariant preservation and concrete secret recovery on `sb17`.
3. Direct `decide` checks of `a2bMasked` on no-wrap (`ZMod 17`, `x = 9`), wrap-around failure
   (`ZMod 17`, `x = 14`), and exact ring wrap recovery (`ZMod 16`, `x = 14`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCDaBit

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.BitString
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ

/-- Helper constructing a zero-shift `AuthShare` test witness. -/
def testMkShare {p n : ℕ} (s : Fin n → ZMod p) (m : Fin n → ZMod p) : AuthShare p n where
  delta := 0
  valShares := s
  macShares := m

private theorem testMkShare_valid {p n : ℕ} (s : Fin n → ZMod p) (alpha : ZMod p) :
    (testMkShare s (fun i => alpha * s i)).Valid alpha := by
  simp only [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, testMkShare, add_zero]
  rw [Finset.mul_sum]

section DaBitAndB2ABoundary

/-- Consistent 3-party `daBit` over `ZMod 17` sharing bit `true`. -/
def d17 : DaBit 17 3 where
  arithShares := ![5, 6, 7]
  boolShares := ![1, 1, 1]

/-- `d17` lies in the support of `sampleDaBit 17 3`. -/
theorem d17_mem_support : d17 ∈ (ProbComp.eval (sampleDaBit 17 3)).support := by
  rw [mem_support_sampleDaBit_iff]
  refine ⟨true, ?_, ?_⟩
  · simp only [DaBit.arithSecret, d17, Fin.sum_univ_three]; decide
  · simp only [DaBit.boolSecret, d17, Fin.sum_univ_three]; decide

/-- Inconsistent 3-party `daBit` (`arithSecret = 0`, `bit = true`). -/
def badDaBit : DaBit 17 3 where
  arithShares := ![0, 0, 0]
  boolShares := ![1, 0, 0]

/-- `badDaBit` lies outside the support of `sampleDaBit 17 3`. -/
theorem badDaBit_not_mem_support : badDaBit ∉ (ProbComp.eval (sampleDaBit 17 3)).support := by
  rw [mem_support_sampleDaBit_iff, DaBit.consistent_iff]
  have hbit : badDaBit.bit = true := by
    simp only [DaBit.bit, DaBit.boolSecret, badDaBit, Fin.sum_univ_three]; decide
  have ha : badDaBit.arithSecret = 0 := by
    simp only [DaBit.arithSecret, badDaBit, Fin.sum_univ_three]; decide
  rw [hbit, ha]
  decide

/-- Concrete `ZMod 17` MAC key for `b2aAuthShare` boundary tests. -/
def alpha17 : ZMod 17 := 9

/-- Authenticated `daBit` share constructed from `d17`. -/
def sb17 : AuthShare 17 3 :=
  testMkShare d17.arithShares (fun i => alpha17 * d17.arithShares i)

/-- `b2aAuthShare` on `sb17` preserves `Valid alpha17` and recovers secret `0`. -/
theorem b2aAuthShare_sb17_valid_secret :
    (b2aAuthShare (xor false true) sb17).Valid alpha17 ∧
      (b2aAuthShare (xor false true) sb17).secret = 0 := by
  refine ⟨valid_b2aAuthShare _ (testMkShare_valid _ alpha17), ?_⟩
  exact secret_b2aAuthShare_eq false true
    (by simp only [sb17, testMkShare, AuthShare.secret, d17, Fin.sum_univ_three]; decide)

/-- Concrete `b2aLocalShare` sum for input `false` masked by `d17`. -/
theorem b2aLocalShare_d17_sum :
    ∑ i : Fin 3, b2aLocalShare (xor false true) i (d17.arithShares i) = (0 : ZMod 17) := by
  simp only [b2aLocalShare, d17, Fin.sum_univ_three]; decide

end DaBitAndB2ABoundary

section EdaBitAndA2BBoundary

/-- Concrete 4-bit mask representing `5`. -/
def r4Bits : BitString 4 := ![true, false, true, false]

/-- Consistent 3-party, 4-bit `edaBit` over `ZMod 17` for `r4Bits`. -/
def e17 : EdaBit 17 4 3 where
  arithShares := ![10, 12, 0]
  bitShares j := if r4Bits j then ![1, 0, 0] else ![0, 0, 0]

private theorem e17_bits_eq : e17.bits = r4Bits := by
  ext j
  simp only [EdaBit.bits, e17, r4Bits, Fin.sum_univ_three]
  fin_cases j <;> decide

/-- `e17` satisfies `EdaBit.Consistent`. -/
theorem e17_consistent : e17.Consistent := by
  rw [EdaBit.Consistent, bitsToZMod_eq_sum, e17_bits_eq]
  simp only [EdaBit.arithSecret, e17, r4Bits, Fin.sum_univ_three, Fin.sum_univ_four]
  decide

/-- Inconsistent `edaBit` (`arithSecret = 6 ≠ 5`). -/
def badEdaBit : EdaBit 17 4 3 where
  arithShares := ![6, 0, 0]
  bitShares j := if r4Bits j then ![1, 0, 0] else ![0, 0, 0]

/-- `badEdaBit` lies outside the support of `sampleEdaBit 17 4 3`. -/
theorem badEdaBit_not_mem_support :
    badEdaBit ∉ (ProbComp.eval (sampleEdaBit 17 4 3)).support := by
  refine mt consistent_of_mem_support_sampleEdaBit ?_
  have hbits : badEdaBit.bits = r4Bits := e17_bits_eq
  rw [EdaBit.Consistent, bitsToZMod_eq_sum, hbits]
  simp only [EdaBit.arithSecret, badEdaBit, r4Bits, Fin.sum_univ_three, Fin.sum_univ_four]
  decide

/-- No-wrap recovery check for `a2bMasked` in `ZMod 17` (`9 + 5 = 14 < 17`). -/
theorem a2bMasked_zmod17_noWrap :
    a2bMasked ((9 : ZMod 17) + bitsToZMod 17 r4Bits) r4Bits = (equivFin 4).symm 9 := by
  decide

/-- Wrap-around failure check for `a2bMasked` in `ZMod 17` (`14 + 5 = 19 ≥ 17`). -/
theorem a2bMasked_zmod17_wrap_ne :
    a2bMasked ((14 : ZMod 17) + bitsToZMod 17 r4Bits) r4Bits ≠ (equivFin 4).symm 14 := by
  decide

/-- Unconditional ring-wrap recovery check for `a2bMasked` in `ZMod 16` (`q = 2 ^ 4`). -/
theorem a2bMasked_zmod16_wrap_eq :
    a2bMasked ((14 : ZMod 16) + bitsToZMod 16 r4Bits) r4Bits = (equivFin 4).symm 14 := by
  decide

end EdaBitAndA2BBoundary

end CslibFrontierTests.Crypto.MPCDaBit
