/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.BigOperators.Fin

/-!
# Kernel-checked minimal polynomials of periodic binary sequences

A periodic sequence over `𝔽₂ = ZMod 2` with period `N` is given by its period word `w`: term `n`
is bit `n % N` of `w` (`Cslib.LinearRecurringSeq.periodicSeq`). A claimed minimal polynomial is a
binary polynomial code `m` (`Cslib.polyOfCode`), of degree `d = m.log2`.

A certificate `Cslib.LinearRecurringSeq.PeriodicMinpolyCert` carries `N`, `w`, `m` and the rows
of a `d × d` matrix `G` over `𝔽₂`, as codes. Its check (`PeriodicMinpolyCert.check`) tests two
things on the first `2N` terms, with bit operations that `decide +kernel` evaluates quickly:

* `m` annihilates the first `N` windows of the sequence, so it annihilates the whole sequence
  (`Cslib.LinearRecurringSeq.aeval_shift_eq_zero_of_periodic`);
* `G` is a left inverse of the `d × d` Hankel matrix `(u (j + k))`, so no polynomial of lower
  degree annihilates the sequence (`Cslib.LinearRecurringSeq.minpoly_eq_of_hankel`).

Then `m` is the minimal polynomial and `d` the linear complexity
(`Cslib.LinearRecurringSeq.PeriodicMinpolyCert.minpoly_eq`). The certificate is produced by an
untrusted tool, for example the Berlekamp–Massey algorithm for `m` and Gaussian elimination for
`G` [Lidl and Niederreiter, Ch. 8, §6][LidlNiederreiter1997]; the check does not trust it. Every
periodic sequence has a certificate, since the Hankel matrix of the size of the linear complexity
is invertible [Lidl and Niederreiter, Theorems 8.74–8.75][LidlNiederreiter1997]; that converse is
not proved here.

## Main definitions

* `Cslib.LinearRecurringSeq.periodicSeq`: the periodic binary sequence with a given period word.
* `Cslib.LinearRecurringSeq.dotCode`: the inner product over `𝔽₂` of the low bits of two codes.
* `Cslib.LinearRecurringSeq.PeriodicMinpolyCert`: a minimal-polynomial certificate, and its
  check.

## Main results

* `Cslib.LinearRecurringSeq.periodicSeq_add`: periodic sequences add by `xor` of their words.
* `Cslib.LinearRecurringSeq.PeriodicMinpolyCert.minpoly_eq`,
  `Cslib.LinearRecurringSeq.PeriodicMinpolyCert.linearComplexity_eq`: soundness of the check.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8.
-/

@[expose] public section

namespace Cslib.LinearRecurringSeq

open Polynomial
open Cslib.BitString (bitEquiv)

/-- The periodic binary sequence with period `N` and period word `w`: term `n` is bit `n % N` of
`w`. -/
def periodicSeq (N w : ℕ) : ℕ → ZMod 2 := fun n => bitEquiv.symm (w.testBit (n % N))

theorem periodicSeq_periodic (N w : ℕ) : Function.Periodic (periodicSeq N w) N := fun n => by
  rw [periodicSeq, periodicSeq, Nat.add_mod_right]

/-- Periodic sequences with one period add by `xor` of their period words. -/
theorem periodicSeq_add (N a b : ℕ) :
    periodicSeq N a + periodicSeq N b = periodicSeq N (a ^^^ b) := funext fun n => by
  rw [Pi.add_apply, periodicSeq, periodicSeq, periodicSeq, Nat.testBit_xor, ← map_add,
    Bool.add_eq_xor]

/-- The inner product over `𝔽₂` of the low `d` bits of `a` and `b`, by structural recursion so
that the kernel evaluates it. -/
def dotCode : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d + 1, a, b => (a.testBit 0 && b.testBit 0) ^^ dotCode d (a / 2) (b / 2)

/-- `dotCode d a b` is `∑_{j < d} aⱼ bⱼ` in `𝔽₂`. -/
theorem bitEquiv_symm_dotCode (d a b : ℕ) :
    bitEquiv.symm (dotCode d a b) =
      ∑ j ∈ Finset.range d, bitEquiv.symm (a.testBit j) * bitEquiv.symm (b.testBit j) := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    simp only [dotCode, Finset.sum_range_succ', Nat.testBit_succ, ← ih]
    generalize a.testBit 0 = x
    generalize b.testBit 0 = y
    generalize dotCode d (a / 2) (b / 2) = z
    cases x <;> cases y <;> cases z <;> rfl

/-- Bits below `2N` of a word `w < 2 ^ N` followed by a copy of itself. -/
private theorem testBit_or_shiftLeft {N w i : ℕ} (hw : w < 2 ^ N) (hi : i < 2 * N) :
    (w ||| w <<< N).testBit i = w.testBit (i % N) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < N
  · rw [Nat.mod_eq_of_lt h]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [show N ≤ i by omega]

/-- A nonzero binary polynomial code is monic. -/
theorem monic_polyOfCode {m : ℕ} (hm : m ≠ 0) : (polyOfCode m).Monic :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _
    (leadingCoeff_ne_zero.2 (polyOfCode_ne_zero_and_natDegree hm).1)

/-- **A minimal-polynomial certificate** for a periodic binary sequence. -/
structure PeriodicMinpolyCert where
  /-- The period `N`. -/
  period : ℕ
  /-- The period word: term `n` of the sequence is bit `n % N`. -/
  word : ℕ
  /-- The code of the claimed minimal polynomial. -/
  poly : ℕ
  /-- The rows of a left inverse of the Hankel matrix, as codes (bit `j` of row `i` is entry
  `(i, j)`). -/
  rows : List ℕ

namespace PeriodicMinpolyCert

/-- The sequence that the certificate is about. -/
abbrev seq (c : PeriodicMinpolyCert) : ℕ → ZMod 2 := periodicSeq c.period c.word

/-- **The check**: the period is positive, the word fits in it, the polynomial is nonzero of
degree `d ≤ N`, it annihilates the windows at `0, …, N - 1`, and the rows are a left inverse of
the `d × d` Hankel matrix. Both tests read the first `2N` terms of the sequence from the bits
of the doubled word `w₂ = w ||| w <<< N`. -/
def check (c : PeriodicMinpolyCert) : Bool :=
  let w₂ := c.word ||| c.word <<< c.period
  decide (0 < c.period) && decide (c.word < 2 ^ c.period) && decide (c.poly ≠ 0) &&
    decide (c.poly.log2 ≤ c.period) &&
    (List.range c.period).all (fun n => !dotCode (c.poly.log2 + 1) c.poly (w₂ >>> n)) &&
    (List.range c.poly.log2).all fun i => (List.range c.poly.log2).all fun k =>
      dotCode c.poly.log2 (c.rows.getD i 0) (w₂ >>> k) == decide (i = k)

/-- **Soundness of the check**: the claimed polynomial is the minimal polynomial. -/
theorem minpoly_eq {c : PeriodicMinpolyCert} (h : c.check = true) :
    minpoly c.seq = polyOfCode c.poly := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hN, hw⟩, hp⟩, hd⟩, hrec⟩, hhank⟩ := h
  have hdeg : (polyOfCode c.poly).natDegree = c.poly.log2 := by
    rw [natDegree_polyOfCode hp, Nat.log2_eq_log_two]
  have hwin (k j : ℕ) (hkj : k + j < 2 * c.period) :
      periodicSeq c.period c.word (k + j) =
        bitEquiv.symm (((c.word ||| c.word <<< c.period) >>> k).testBit j) := by
    rw [Nat.testBit_shiftRight, testBit_or_shiftLeft hw hkj]
    rfl
  have hmu : aeval shift (polyOfCode c.poly) c.seq = 0 := by
    refine aeval_shift_eq_zero_of_periodic hN (periodicSeq_periodic _ _) fun n hn => ?_
    have := congrArg bitEquiv.symm (hrec n hn)
    rw [bitEquiv_symm_dotCode, Cslib.BitString.bitEquiv_symm_false] at this
    rw [aeval_shift_apply, hdeg]
    refine (Finset.sum_congr rfl fun j hj => ?_).trans this
    rw [Finset.mem_range] at hj
    rw [coeff_polyOfCode, hwin n j (by omega)]
  refine minpoly_eq_of_hankel (monic_polyOfCode hp) hmu
    (G := Matrix.of fun i j => bitEquiv.symm ((c.rows.getD i 0).testBit j)) ?_
  ext i k
  have hi : (i : ℕ) < c.poly.log2 := hdeg ▸ i.isLt
  have hk : (k : ℕ) < c.poly.log2 := hdeg ▸ k.isLt
  have := congrArg bitEquiv.symm (hhank i hi k hk)
  rw [bitEquiv_symm_dotCode, ← hdeg] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hankel, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => bitEquiv.symm ((c.rows.getD i 0).testBit j) * periodicSeq c.period c.word (j + k))]
  refine (Finset.sum_congr rfl fun j hj => ?_).trans (this.trans ?_)
  · rw [Finset.mem_range, hdeg] at hj
    rw [add_comm, hwin k j (by omega)]
  by_cases hik : i = k
  · simp [hik]
  · simp [hik, Fin.val_injective.ne hik]

/-- **Soundness of the check**: the linear complexity is the degree `m.log2` of the claimed
polynomial. -/
theorem linearComplexity_eq {c : PeriodicMinpolyCert} (h : c.check = true) :
    linearComplexity c.seq = c.poly.log2 := by
  rw [linearComplexity, minpoly_eq h, natDegree_polyOfCode, Nat.log2_eq_log_two]
  intro h0
  simp [check, h0] at h

end PeriodicMinpolyCert

end Cslib.LinearRecurringSeq
