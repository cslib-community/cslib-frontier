/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Fixed-width binary words

The Kraft construction and the Word-RAM job stream use the same most-significant-bit-first
encoding. This module gives both clients the arithmetic of binary headers without requiring
the code trees or the Kraft inequality.

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.bitsOfNat` writes a number at a prescribed width.
* `Cslib.Algorithms.Lean.Huffman.natOfBits` reads a list of bits as a natural number.

## Main results

* `natOfBits_append` evaluates the concatenation of two binary words.
* `natOfBits_bitsOfNat` recovers each number that fits in the designated width.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

/-- Most-significant-bit-first `k`-bit binary representation of `q % 2 ^ k`. -/
@[expose] def bitsOfNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, q => bitsOfNat k (q / 2) ++ [decide (q % 2 = 1)]

@[simp] theorem bitsOfNat_zero (q : ℕ) : bitsOfNat 0 q = [] := rfl

theorem bitsOfNat_succ (k q : ℕ) :
    bitsOfNat (k + 1) q = bitsOfNat k (q / 2) ++ [decide (q % 2 = 1)] := rfl

/-- Natural number represented by a most-significant-bit-first list of bits. -/
@[expose] def natOfBits (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + cond b 1 0) 0

@[simp] theorem natOfBits_nil : natOfBits [] = 0 := rfl

@[simp] theorem length_bitsOfNat (k q : ℕ) : (bitsOfNat k q).length = k := by
  fun_induction bitsOfNat k q <;> simp_all

private theorem foldl_bitStep_eq (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun a b => 2 * a + cond b 1 0) acc = acc * 2 ^ bs.length + natOfBits bs := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    have h0 : natOfBits (b :: bs) = cond b 1 0 * 2 ^ bs.length + natOfBits bs := by
      simpa [natOfBits] using ih (cond b 1 0)
    rw [List.foldl_cons, ih, h0, List.length_cons, Nat.pow_succ', Nat.add_mul, Nat.mul_comm 2,
      Nat.mul_assoc, Nat.add_assoc]

theorem natOfBits_cons (b : Bool) (bs : List Bool) :
    natOfBits (b :: bs) = cond b 1 0 * 2 ^ bs.length + natOfBits bs := by
  simpa [natOfBits] using foldl_bitStep_eq bs (cond b 1 0)

theorem natOfBits_append (u v : List Bool) :
    natOfBits (u ++ v) = natOfBits u * 2 ^ v.length + natOfBits v := by
  rw [natOfBits, List.foldl_append, foldl_bitStep_eq, ← natOfBits]

theorem natOfBits_lt_two_pow (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp only [natOfBits_cons, List.length_cons, Nat.pow_succ, cond] <;> omega

theorem natOfBits_bitsOfNat {k q : ℕ} (hq : q < 2 ^ k) :
    natOfBits (bitsOfNat k q) = q := by
  induction k generalizing q with
  | zero => simp_all
  | succ k ih =>
    rw [bitsOfNat, natOfBits_append,
      ih (Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ']))]
    grind [natOfBits]

end Cslib.Algorithms.Lean.Huffman
