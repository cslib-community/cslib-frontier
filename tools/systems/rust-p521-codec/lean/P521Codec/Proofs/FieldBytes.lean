/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import Aeneas
public import P521Codec.Generated.P521Sec1Codec
public import P521Codec.Spec.Params
public import P521Codec.Spec.Field
public import P521Codec.Proofs.FieldBase

@[expose] public section

namespace P521Codec

open Aeneas Aeneas.Std Result WP
open p521_sec1_codec p521_sec1_codec.field
open NistP521

set_option maxHeartbeats 400000
set_option exponentiation.threshold 1024

/-! ## Big-Endian 66-Byte Serialization (`fe_from_bytes_be` & `fe_to_bytes_be`) -/

/-- Convert an Aeneas fixed-length byte array into a Lean `List UInt8` (matching `NistP521`). -/
def aeneasBytesToList {n : Std.Usize} (bs : Std.Array Std.U8 n) : List UInt8 :=
  bs.val.map (fun b => UInt8.ofBitVec b.bv)

theorem aeneasBytesToList_length {n : Std.Usize} (bs : Std.Array Std.U8 n) :
    (aeneasBytesToList bs).length = n.val := by
  simp [aeneasBytesToList]

theorem aeneasBytesToList_injective {n : Std.Usize} {a b : Std.Array Std.U8 n}
    (h : aeneasBytesToList a = aeneasBytesToList b) : a = b := by
  apply Std.Array.ext
  have hinj : Function.Injective (fun x : Std.U8 => UInt8.ofBitVec x.bv) := by
    intro x y hxy
    have hbv : x.bv = y.bv := congrArg UInt8.toBitVec hxy
    cases x; cases y; congr 1
  exact List.map_injective_iff.mpr hinj h

/-- 8-byte big-endian block starting at offset `off` inside a 66-byte Aeneas array. -/
def be64Block (bs : Std.Array Std.U8 66#usize) (off : Nat) : Nat :=
  (bs[off]!).val * 2 ^ 56 + (bs[off + 1]!).val * 2 ^ 48 +
  (bs[off + 2]!).val * 2 ^ 40 + (bs[off + 3]!).val * 2 ^ 32 +
  (bs[off + 4]!).val * 2 ^ 24 + (bs[off + 5]!).val * 2 ^ 16 +
  (bs[off + 6]!).val * 2 ^ 8 + (bs[off + 7]!).val

private theorem bytesToNatBE_8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bytesToNatBE [b0, b1, b2, b3, b4, b5, b6, b7] =
      b0.toNat * 2 ^ 56 + b1.toNat * 2 ^ 48 + b2.toNat * 2 ^ 40 + b3.toNat * 2 ^ 32 +
      b4.toNat * 2 ^ 24 + b5.toNat * 2 ^ 16 + b6.toNat * 2 ^ 8 + b7.toNat := by
  simp only [bytesToNatBE, List.foldl]
  ring

private theorem list_take_drop_8 {α : Type} [Inhabited α] (l : List α) (off : Nat)
    (hlen : off + 8 ≤ l.length) :
    (l.drop off).take 8 = [l[off]!, l[off + 1]!, l[off + 2]!, l[off + 3]!,
                          l[off + 4]!, l[off + 5]!, l[off + 6]!, l[off + 7]!] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    have hi : i < 8 := by omega
    simp only [List.getElem_take, List.getElem_drop]
    have hget : ∀ k, (hk : k < l.length) → l[k]'hk = l[k]! := by
      intro k hk; simp [getElem!_pos, hk]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
      exact hget _ (by omega)

/-- Exact equivalence between `NistP521.bytesToNatBE` on a 66-byte Aeneas array and its 9 `u64` words. -/
theorem bytesToNatBE_66_eq (bs : Std.Array Std.U8 66#usize) :
    bytesToNatBE (aeneasBytesToList bs) =
      limbs64ToNat [be64Block bs 58, be64Block bs 50, be64Block bs 42, be64Block bs 34,
                    be64Block bs 26, be64Block bs 18, be64Block bs 10, be64Block bs 2,
                    (bs[0]!).val * 2 ^ 8 + (bs[1]!).val] := by
  set l := aeneasBytesToList bs
  have hlen : l.length = 66 := aeneasBytesToList_length bs
  have hget : ∀ k, k < 66 → (l[k]!).toNat = (bs[k]!).val := by
    intro k hk
    have hk' : k < bs.val.length := by simp; omega
    have hkl : k < l.length := by omega
    rw [getElem!_pos l k hkl, Std.Array.getElem!_Nat_eq, getElem!_pos bs.val k hk']
    simp only [l, aeneasBytesToList, List.getElem_map]
    rfl
  have hblk : ∀ off, off + 8 ≤ 66 → bytesToNatBE ((l.drop off).take 8) = be64Block bs off := by
    intro off hoff
    rw [list_take_drop_8 l off (by omega), bytesToNatBE_8]
    unfold be64Block
    rw [hget off (by omega), hget (off + 1) (by omega), hget (off + 2) (by omega),
        hget (off + 3) (by omega), hget (off + 4) (by omega), hget (off + 5) (by omega),
        hget (off + 6) (by omega), hget (off + 7) (by omega)]
  have hsplit : ∀ (xs : List UInt8) (k : Nat),
      bytesToNatBE xs = bytesToNatBE (xs.take k) * 256 ^ (xs.drop k).length + bytesToNatBE (xs.drop k) := by
    intro xs k
    conv => lhs; rw [← List.take_append_drop k xs]
    exact bytesToNatBE_append (xs.take k) (xs.drop k)
  have htop : l.take 2 = [l[0]!, l[1]!] := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have hi : i = 0 ∨ i = 1 := by simp at h2; omega
      rcases hi with rfl | rfl
      · simp [getElem!_pos, show 0 < l.length by omega]
      · simp [getElem!_pos, show 1 < l.length by omega]
  have htopV : bytesToNatBE (l.take 2) = (bs[0]!).val * 2 ^ 8 + (bs[1]!).val := by
    rw [htop]
    simp only [bytesToNatBE, List.foldl]
    rw [hget 0 (by omega), hget 1 (by omega)]; ring
  have hdrop : ∀ m n, (l.drop m).drop n = l.drop (m + n) := fun m n => by simp [List.drop_drop]
  have h0 := hsplit l 2
  have h1 := hsplit (l.drop 2) 8
  have h2 := hsplit (l.drop 10) 8
  have h3 := hsplit (l.drop 18) 8
  have h4 := hsplit (l.drop 26) 8
  have h5 := hsplit (l.drop 34) 8
  have h6 := hsplit (l.drop 42) 8
  have h7 := hsplit (l.drop 50) 8
  have h8 : l.drop 58 = (l.drop 58).take 8 := by
    rw [List.take_of_length_le]; simp [hlen]
  rw [hdrop] at h1 h2 h3 h4 h5 h6 h7
  simp only [List.length_drop, hlen] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, htopV,
      hblk 2 (by omega), hblk 10 (by omega), hblk 18 (by omega), hblk 26 (by omega),
      hblk 34 (by omega), hblk 42 (by omega), hblk 50 (by omega), hblk 58 (by omega)]
  simp only [limbs64ToNat_9]
  ring

/-- Exact bit-repacking from 9 radix-`2^58` limbs to 9 radix-`2^64` words. -/
theorem limbs64_of_limbs58 (l0 l1 l2 l3 l4 l5 l6 l7 l8 : Nat) :
    let w0 := l0 + (l1 % 2 ^ 6) * 2 ^ 58
    let w1 := l1 / 2 ^ 6 + (l2 % 2 ^ 12) * 2 ^ 52
    let w2 := l2 / 2 ^ 12 + (l3 % 2 ^ 18) * 2 ^ 46
    let w3 := l3 / 2 ^ 18 + (l4 % 2 ^ 24) * 2 ^ 40
    let w4 := l4 / 2 ^ 24 + (l5 % 2 ^ 30) * 2 ^ 34
    let w5 := l5 / 2 ^ 30 + (l6 % 2 ^ 36) * 2 ^ 28
    let w6 := l6 / 2 ^ 36 + (l7 % 2 ^ 42) * 2 ^ 22
    let w7 := l7 / 2 ^ 42 + (l8 % 2 ^ 48) * 2 ^ 16
    let w8 := l8 / 2 ^ 48
    limbs64ToNat [w0, w1, w2, w3, w4, w5, w6, w7, w8] =
      limbs58ToNat [l0, l1, l2, l3, l4, l5, l6, l7, l8] := by
  dsimp only
  simp only [limbs64ToNat_9, limbs58ToNat_9]
  have d1 : l1 = l1 % 2 ^ 6 + 2 ^ 6 * (l1 / 2 ^ 6) := by have := Nat.div_add_mod l1 (2 ^ 6); omega
  have d2 : l2 = l2 % 2 ^ 12 + 2 ^ 12 * (l2 / 2 ^ 12) := by have := Nat.div_add_mod l2 (2 ^ 12); omega
  have d3 : l3 = l3 % 2 ^ 18 + 2 ^ 18 * (l3 / 2 ^ 18) := by have := Nat.div_add_mod l3 (2 ^ 18); omega
  have d4 : l4 = l4 % 2 ^ 24 + 2 ^ 24 * (l4 / 2 ^ 24) := by have := Nat.div_add_mod l4 (2 ^ 24); omega
  have d5 : l5 = l5 % 2 ^ 30 + 2 ^ 30 * (l5 / 2 ^ 30) := by have := Nat.div_add_mod l5 (2 ^ 30); omega
  have d6 : l6 = l6 % 2 ^ 36 + 2 ^ 36 * (l6 / 2 ^ 36) := by have := Nat.div_add_mod l6 (2 ^ 36); omega
  have d7 : l7 = l7 % 2 ^ 42 + 2 ^ 42 * (l7 / 2 ^ 42) := by have := Nat.div_add_mod l7 (2 ^ 42); omega
  have d8 : l8 = l8 % 2 ^ 48 + 2 ^ 48 * (l8 / 2 ^ 48) := by have := Nat.div_add_mod l8 (2 ^ 48); omega
  conv => rhs; rw [d1, d2, d3, d4, d5, d6, d7, d8]
  ring

/-- Exact bit-repacking from 9 radix-`2^64` words (with `w8 < 2^9`) to 9 radix-`2^58` limbs. -/
theorem limbs58_of_limbs64 (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Nat)
    (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64) (h3 : w3 < 2 ^ 64)
    (h4 : w4 < 2 ^ 64) (h5 : w5 < 2 ^ 64) (h6 : w6 < 2 ^ 64) (h7 : w7 < 2 ^ 64)
    (h8 : w8 < 2 ^ 9) :
    let l0 := w0 % 2 ^ 58
    let l1 := (w0 / 2 ^ 58 + (w1 % 2 ^ 52) * 2 ^ 6) % 2 ^ 58
    let l2 := (w1 / 2 ^ 52 + (w2 % 2 ^ 46) * 2 ^ 12) % 2 ^ 58
    let l3 := (w2 / 2 ^ 46 + (w3 % 2 ^ 40) * 2 ^ 18) % 2 ^ 58
    let l4 := (w3 / 2 ^ 40 + (w4 % 2 ^ 34) * 2 ^ 24) % 2 ^ 58
    let l5 := (w4 / 2 ^ 34 + (w5 % 2 ^ 28) * 2 ^ 30) % 2 ^ 58
    let l6 := (w5 / 2 ^ 28 + (w6 % 2 ^ 22) * 2 ^ 36) % 2 ^ 58
    let l7 := (w6 / 2 ^ 22 + (w7 % 2 ^ 16) * 2 ^ 42) % 2 ^ 58
    let l8 := (w7 / 2 ^ 16 + w8 * 2 ^ 48) % 2 ^ 57
    limbs58ToNat [l0, l1, l2, l3, l4, l5, l6, l7, l8] =
      limbs64ToNat [w0, w1, w2, w3, w4, w5, w6, w7, w8] := by
  dsimp only
  have m1 : (w0 / 2 ^ 58 + (w1 % 2 ^ 52) * 2 ^ 6) % 2 ^ 58 = w0 / 2 ^ 58 + (w1 % 2 ^ 52) * 2 ^ 6 :=
    Nat.mod_eq_of_lt (by omega)
  have m2 : (w1 / 2 ^ 52 + (w2 % 2 ^ 46) * 2 ^ 12) % 2 ^ 58 = w1 / 2 ^ 52 + (w2 % 2 ^ 46) * 2 ^ 12 :=
    Nat.mod_eq_of_lt (by omega)
  have m3 : (w2 / 2 ^ 46 + (w3 % 2 ^ 40) * 2 ^ 18) % 2 ^ 58 = w2 / 2 ^ 46 + (w3 % 2 ^ 40) * 2 ^ 18 :=
    Nat.mod_eq_of_lt (by omega)
  have m4 : (w3 / 2 ^ 40 + (w4 % 2 ^ 34) * 2 ^ 24) % 2 ^ 58 = w3 / 2 ^ 40 + (w4 % 2 ^ 34) * 2 ^ 24 :=
    Nat.mod_eq_of_lt (by omega)
  have m5 : (w4 / 2 ^ 34 + (w5 % 2 ^ 28) * 2 ^ 30) % 2 ^ 58 = w4 / 2 ^ 34 + (w5 % 2 ^ 28) * 2 ^ 30 :=
    Nat.mod_eq_of_lt (by omega)
  have m6 : (w5 / 2 ^ 28 + (w6 % 2 ^ 22) * 2 ^ 36) % 2 ^ 58 = w5 / 2 ^ 28 + (w6 % 2 ^ 22) * 2 ^ 36 :=
    Nat.mod_eq_of_lt (by omega)
  have m7 : (w6 / 2 ^ 22 + (w7 % 2 ^ 16) * 2 ^ 42) % 2 ^ 58 = w6 / 2 ^ 22 + (w7 % 2 ^ 16) * 2 ^ 42 :=
    Nat.mod_eq_of_lt (by omega)
  have m8 : (w7 / 2 ^ 16 + w8 * 2 ^ 48) % 2 ^ 57 = w7 / 2 ^ 16 + w8 * 2 ^ 48 :=
    Nat.mod_eq_of_lt (by omega)
  rw [m1, m2, m3, m4, m5, m6, m7, m8]
  simp only [limbs58ToNat_9, limbs64ToNat_9]
  have d0 : w0 = w0 % 2 ^ 58 + 2 ^ 58 * (w0 / 2 ^ 58) := by have := Nat.div_add_mod w0 (2 ^ 58); omega
  have d1 : w1 = w1 % 2 ^ 52 + 2 ^ 52 * (w1 / 2 ^ 52) := by have := Nat.div_add_mod w1 (2 ^ 52); omega
  have d2 : w2 = w2 % 2 ^ 46 + 2 ^ 46 * (w2 / 2 ^ 46) := by have := Nat.div_add_mod w2 (2 ^ 46); omega
  have d3 : w3 = w3 % 2 ^ 40 + 2 ^ 40 * (w3 / 2 ^ 40) := by have := Nat.div_add_mod w3 (2 ^ 40); omega
  have d4 : w4 = w4 % 2 ^ 34 + 2 ^ 34 * (w4 / 2 ^ 34) := by have := Nat.div_add_mod w4 (2 ^ 34); omega
  have d5 : w5 = w5 % 2 ^ 28 + 2 ^ 28 * (w5 / 2 ^ 28) := by have := Nat.div_add_mod w5 (2 ^ 28); omega
  have d6 : w6 = w6 % 2 ^ 22 + 2 ^ 22 * (w6 / 2 ^ 22) := by have := Nat.div_add_mod w6 (2 ^ 22); omega
  have d7 : w7 = w7 % 2 ^ 16 + 2 ^ 16 * (w7 / 2 ^ 16) := by have := Nat.div_add_mod w7 (2 ^ 16); omega
  conv => rhs; rw [d0, d1, d2, d3, d4, d5, d6, d7]
  ring

theorem getElem_eq_getElem!_66 (bs : Std.Array Std.U8 66#usize) (k : Nat) (hk : k < 66) :
    bs.val[k]'(by simp; omega) = bs[k]! := by
  have hk' : k < bs.val.length := by simp; omega
  rw [Std.Array.getElem!_Nat_eq, getElem!_pos bs.val k hk']

theorem array_getElem!_set_eq {α : Type} [Inhabited α] {n : Std.Usize}
    (a : Std.Array α n) (i : Std.Usize) (x : α) (j : Nat)
    (hj : j < n.val) (heq : i.val = j) : (a.set i x)[j]! = x := by
  subst heq
  have hj' : i.val < (a.val.set i.val x).length := by rw [List.length_set, Std.Array.length_eq]; exact hj
  rw [Std.Array.getElem!_Nat_eq, Std.Array.set, Std.Array.from_val, getElem!_pos _ i.val hj',
      List.getElem_set_self]

theorem array_getElem!_set_ne {α : Type} [Inhabited α] {n : Std.Usize}
    (a : Std.Array α n) (i : Std.Usize) (x : α) (j : Nat)
    (hne : i.val ≠ j) : (a.set i x)[j]! = a[j]! := by
  simp only [Std.Array.set, Std.Array.getElem!_Nat_eq, Std.Array.from_val]
  by_cases hj : j < a.val.length
  · have hj' : j < (a.val.set i.val x).length := by rw [List.length_set]; exact hj
    rw [getElem!_pos _ j hj', getElem!_pos _ j hj, List.getElem_set_ne hne]
  · have hj' : ¬ (j < (a.val.set i.val x).length) := by rw [List.length_set]; exact hj
    rw [getElem!_neg _ j hj', getElem!_neg _ j hj]

private theorem limbs58_le_p521_of_lt {l0 l1 l2 l3 l4 l5 l6 l7 l8 : Nat}
    (h0 : l0 < 2 ^ 58) (h1 : l1 < 2 ^ 58) (h2 : l2 < 2 ^ 58) (h3 : l3 < 2 ^ 58)
    (h4 : l4 < 2 ^ 58) (h5 : l5 < 2 ^ 58) (h6 : l6 < 2 ^ 58) (h7 : l7 < 2 ^ 58)
    (h8 : l8 < 2 ^ 57) :
    limbs58ToNat [l0, l1, l2, l3, l4, l5, l6, l7, l8] ≤ p521 ∧
    (limbs58ToNat [l0, l1, l2, l3, l4, l5, l6, l7, l8] = p521 ↔
      l0 = 2 ^ 58 - 1 ∧ l1 = 2 ^ 58 - 1 ∧ l2 = 2 ^ 58 - 1 ∧ l3 = 2 ^ 58 - 1 ∧
      l4 = 2 ^ 58 - 1 ∧ l5 = 2 ^ 58 - 1 ∧ l6 = 2 ^ 58 - 1 ∧ l7 = 2 ^ 58 - 1 ∧
      l8 = 2 ^ 57 - 1) := by
  have hp : p521 = limbs58ToNat [2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1,
      2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 57 - 1] := by
    unfold p521; decide
  have hstep : ∀ {a b m c d : Nat}, a ≤ b → c ≤ d → a + m * c ≤ b + m * d :=
    fun h1 h2 => Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
  have hstep_eq : ∀ {a b m c d : Nat}, 0 < m → a ≤ b → c ≤ d →
      (a + m * c = b + m * d ↔ a = b ∧ c = d) := by
    intro a b m c d hm hab hcd
    constructor
    · intro h
      have h1 : m * c ≤ m * d := Nat.mul_le_mul_left m hcd
      have ha : a = b := by omega
      have hmc : m * c = m * d := by omega
      exact ⟨ha, Nat.eq_of_mul_eq_mul_left hm hmc⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hm : (0 : Nat) < 2 ^ 58 := by decide
  rw [hp]; simp only [limbs58ToNat_9]
  have b0 : l0 ≤ 2 ^ 58 - 1 := by omega
  have b1 : l1 ≤ 2 ^ 58 - 1 := by omega
  have b2 : l2 ≤ 2 ^ 58 - 1 := by omega
  have b3 : l3 ≤ 2 ^ 58 - 1 := by omega
  have b4 : l4 ≤ 2 ^ 58 - 1 := by omega
  have b5 : l5 ≤ 2 ^ 58 - 1 := by omega
  have b6 : l6 ≤ 2 ^ 58 - 1 := by omega
  have b7 : l7 ≤ 2 ^ 58 - 1 := by omega
  have e8 : l8 ≤ 2 ^ 57 - 1 := by omega
  have e7 := hstep (m := 2 ^ 58) b7 e8
  have e6 := hstep (m := 2 ^ 58) b6 e7
  have e5 := hstep (m := 2 ^ 58) b5 e6
  have e4 := hstep (m := 2 ^ 58) b4 e5
  have e3 := hstep (m := 2 ^ 58) b3 e4
  have e2 := hstep (m := 2 ^ 58) b2 e3
  have e1 := hstep (m := 2 ^ 58) b1 e2
  have e0 := hstep (m := 2 ^ 58) b0 e1
  refine ⟨e0, ?_⟩
  exact (hstep_eq hm b0 e1).trans (and_congr_right fun _ =>
    (hstep_eq hm b1 e2).trans (and_congr_right fun _ =>
    (hstep_eq hm b2 e3).trans (and_congr_right fun _ =>
    (hstep_eq hm b3 e4).trans (and_congr_right fun _ =>
    (hstep_eq hm b4 e5).trans (and_congr_right fun _ =>
    (hstep_eq hm b5 e6).trans (and_congr_right fun _ =>
    (hstep_eq hm b6 e7).trans (and_congr_right fun _ =>
    (hstep_eq hm b7 e8))))))))

private theorem limbs64_top_lt_of_lt_p521 {w0 w1 w2 w3 w4 w5 w6 w7 w8 : Nat}
    (hlt : limbs64ToNat [w0, w1, w2, w3, w4, w5, w6, w7, w8] < p521) : w8 < 2 ^ 9 := by
  by_contra hge
  have hge' : 2 ^ 9 ≤ w8 := by omega
  have h1 : 2 ^ 9 * 2 ^ 512 ≤ w8 * 2 ^ 512 := Nat.mul_le_mul_right _ hge'
  have h2 : w8 * 2 ^ 512 ≤ limbs64ToNat [w0, w1, w2, w3, w4, w5, w6, w7, w8] := by
    simp only [limbs64ToNat_9]
    have hpow : 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * w8))))))) =
        w8 * 2 ^ 512 := by ring
    rw [← hpow]
    have hle : ∀ (a b c : Nat), b ≤ c → 2 ^ 64 * b ≤ a + 2 ^ 64 * c := fun a b c h =>
      le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)
    have s7 : 2 ^ 64 * w8 ≤ w7 + 2 ^ 64 * w8 := Nat.le_add_left _ _
    have s6 := hle w6 _ _ s7
    have s5 := hle w5 _ _ s6
    have s4 := hle w4 _ _ s5
    have s3 := hle w3 _ _ s4
    have s2 := hle w2 _ _ s3
    have s1 := hle w1 _ _ s2
    exact hle w0 _ _ s1
  have h3 : p521 < 2 ^ 9 * 2 ^ 512 := by unfold p521; decide
  omega

@[step]
theorem read_be_u64_spec (bytes : Std.Array Std.U8 66#usize) (offset : Std.Usize)
    (hoff : offset.val + 7 < 66) :
    read_be_u64 bytes offset ⦃ r => r.val = be64Block bytes offset.val ⦄ := by
  unfold read_be_u64
  have h64sz := u64_size_eq
  step*
  simp only [h64sz, Nat.shiftLeft_eq] at *
  have hb0 : (bytes[offset.val]!).val < 256 := (bytes[offset.val]!).bv.isLt
  have hb1 : (bytes[offset.val + 1]!).val < 256 := (bytes[offset.val + 1]!).bv.isLt
  have hb2 : (bytes[offset.val + 2]!).val < 256 := (bytes[offset.val + 2]!).bv.isLt
  have hb3 : (bytes[offset.val + 3]!).val < 256 := (bytes[offset.val + 3]!).bv.isLt
  have hb4 : (bytes[offset.val + 4]!).val < 256 := (bytes[offset.val + 4]!).bv.isLt
  have hb5 : (bytes[offset.val + 5]!).val < 256 := (bytes[offset.val + 5]!).bv.isLt
  have hb6 : (bytes[offset.val + 6]!).val < 256 := (bytes[offset.val + 6]!).bv.isLt
  have hb7 : (bytes[offset.val + 7]!).val < 256 := (bytes[offset.val + 7]!).bv.isLt
  have h1v : i1.val = (bytes[offset.val]!).val := by
    rw [i1_post, u8_cast_u64_val, i_post, getElem_eq_getElem!_66 bytes offset.val (by omega)]
  have h5v : i5.val = (bytes[offset.val + 1]!).val := by
    rw [i5_post, u8_cast_u64_val, i4_post, getElem_eq_getElem!_66 bytes i3.val (by omega), i3_post]
  have h10v : i10.val = (bytes[offset.val + 2]!).val := by
    rw [i10_post, u8_cast_u64_val, i9_post, getElem_eq_getElem!_66 bytes i8.val (by omega), i8_post]
  have h15v : i15.val = (bytes[offset.val + 3]!).val := by
    rw [i15_post, u8_cast_u64_val, i14_post, getElem_eq_getElem!_66 bytes i13.val (by omega), i13_post]
  have h20v : i20.val = (bytes[offset.val + 4]!).val := by
    rw [i20_post, u8_cast_u64_val, i19_post, getElem_eq_getElem!_66 bytes i18.val (by omega), i18_post]
  have h25v : i25.val = (bytes[offset.val + 5]!).val := by
    rw [i25_post, u8_cast_u64_val, i24_post, getElem_eq_getElem!_66 bytes i23.val (by omega), i23_post]
  have h30v : i30.val = (bytes[offset.val + 6]!).val := by
    rw [i30_post, u8_cast_u64_val, i29_post, getElem_eq_getElem!_66 bytes i28.val (by omega), i28_post]
  have h35 : i35.val = (bytes[offset.val + 7]!).val := by
    rw [i35_post, u8_cast_u64_val, i34_post, getElem_eq_getElem!_66 bytes i33.val (by omega), i33_post]
  have h2 : i2.val = (bytes[offset.val]!).val * 2 ^ 56 := by
    rw [i2_post, h1v, Nat.mod_eq_of_lt (by omega)]
  have h6 : i6.val = (bytes[offset.val + 1]!).val * 2 ^ 48 := by
    rw [i6_post, h5v, Nat.mod_eq_of_lt (by omega)]
  have h11 : i11.val = (bytes[offset.val + 2]!).val * 2 ^ 40 := by
    rw [i11_post, h10v, Nat.mod_eq_of_lt (by omega)]
  have h16 : i16.val = (bytes[offset.val + 3]!).val * 2 ^ 32 := by
    rw [i16_post, h15v, Nat.mod_eq_of_lt (by omega)]
  have h21 : i21.val = (bytes[offset.val + 4]!).val * 2 ^ 24 := by
    rw [i21_post, h20v, Nat.mod_eq_of_lt (by omega)]
  have h26 : i26.val = (bytes[offset.val + 5]!).val * 2 ^ 16 := by
    rw [i26_post, h25v, Nat.mod_eq_of_lt (by omega)]
  have h31 : i31.val = (bytes[offset.val + 6]!).val * 2 ^ 8 := by
    rw [i31_post, h30v, Nat.mod_eq_of_lt (by omega)]
  have h7 : i7.val = (bytes[offset.val]!).val * 2 ^ 56 + (bytes[offset.val + 1]!).val * 2 ^ 48 := by
    rw [i7_post, UScalar.val_or, h2, h6]
    exact nat_or_shift_eq_add _ _ 56 (by omega)
  have h12 : i12.val = i7.val + (bytes[offset.val + 2]!).val * 2 ^ 40 := by
    rw [i12_post, UScalar.val_or, h7, h11]
    have hmul : (bytes[offset.val]!).val * 2 ^ 56 + (bytes[offset.val + 1]!).val * 2 ^ 48 =
        ((bytes[offset.val]!).val * 2 ^ 8 + (bytes[offset.val + 1]!).val) * 2 ^ 48 := by ring
    rw [hmul, nat_or_shift_eq_add _ _ 48 (by omega), ← hmul]
  have h17 : i17.val = i12.val + (bytes[offset.val + 3]!).val * 2 ^ 32 := by
    rw [i17_post, UScalar.val_or, h12, h7, h16]
    have hmul : (bytes[offset.val]!).val * 2 ^ 56 + (bytes[offset.val + 1]!).val * 2 ^ 48 +
        (bytes[offset.val + 2]!).val * 2 ^ 40 =
        ((bytes[offset.val]!).val * 2 ^ 16 + (bytes[offset.val + 1]!).val * 2 ^ 8 +
         (bytes[offset.val + 2]!).val) * 2 ^ 40 := by ring
    rw [hmul, nat_or_shift_eq_add _ _ 40 (by omega), ← hmul]
  have h22 : i22.val = i17.val + (bytes[offset.val + 4]!).val * 2 ^ 24 := by
    rw [i22_post, UScalar.val_or, h17, h12, h7, h21]
    have hmul : (bytes[offset.val]!).val * 2 ^ 56 + (bytes[offset.val + 1]!).val * 2 ^ 48 +
        (bytes[offset.val + 2]!).val * 2 ^ 40 + (bytes[offset.val + 3]!).val * 2 ^ 32 =
        ((bytes[offset.val]!).val * 2 ^ 24 + (bytes[offset.val + 1]!).val * 2 ^ 16 +
         (bytes[offset.val + 2]!).val * 2 ^ 8 + (bytes[offset.val + 3]!).val) * 2 ^ 32 := by ring
    rw [hmul, nat_or_shift_eq_add _ _ 32 (by omega), ← hmul]
  have h27 : i27.val = i22.val + (bytes[offset.val + 5]!).val * 2 ^ 16 := by
    rw [i27_post, UScalar.val_or, h22, h17, h12, h7, h26]
    have hmul : (bytes[offset.val]!).val * 2 ^ 56 + (bytes[offset.val + 1]!).val * 2 ^ 48 +
        (bytes[offset.val + 2]!).val * 2 ^ 40 + (bytes[offset.val + 3]!).val * 2 ^ 32 +
        (bytes[offset.val + 4]!).val * 2 ^ 24 =
        ((bytes[offset.val]!).val * 2 ^ 32 + (bytes[offset.val + 1]!).val * 2 ^ 24 +
         (bytes[offset.val + 2]!).val * 2 ^ 16 + (bytes[offset.val + 3]!).val * 2 ^ 8 +
         (bytes[offset.val + 4]!).val) * 2 ^ 24 := by ring
    rw [hmul, nat_or_shift_eq_add _ _ 24 (by omega), ← hmul]
  have h32 : i32.val = i27.val + (bytes[offset.val + 6]!).val * 2 ^ 8 := by
    rw [i32_post, UScalar.val_or, h27, h22, h17, h12, h7, h31]
    have hmul : (bytes[offset.val]!).val * 2 ^ 56 + (bytes[offset.val + 1]!).val * 2 ^ 48 +
        (bytes[offset.val + 2]!).val * 2 ^ 40 + (bytes[offset.val + 3]!).val * 2 ^ 32 +
        (bytes[offset.val + 4]!).val * 2 ^ 24 + (bytes[offset.val + 5]!).val * 2 ^ 16 =
        ((bytes[offset.val]!).val * 2 ^ 40 + (bytes[offset.val + 1]!).val * 2 ^ 32 +
         (bytes[offset.val + 2]!).val * 2 ^ 24 + (bytes[offset.val + 3]!).val * 2 ^ 16 +
         (bytes[offset.val + 4]!).val * 2 ^ 8 + (bytes[offset.val + 5]!).val) * 2 ^ 16 := by ring
    rw [hmul, nat_or_shift_eq_add _ _ 16 (by omega), ← hmul]
  rw [UScalar.val_or, h32, h27, h22, h17, h12, h7, h35]
  have hmul : (bytes[offset.val]!).val * 2 ^ 56 + (bytes[offset.val + 1]!).val * 2 ^ 48 +
      (bytes[offset.val + 2]!).val * 2 ^ 40 + (bytes[offset.val + 3]!).val * 2 ^ 32 +
      (bytes[offset.val + 4]!).val * 2 ^ 24 + (bytes[offset.val + 5]!).val * 2 ^ 16 +
      (bytes[offset.val + 6]!).val * 2 ^ 8 =
      ((bytes[offset.val]!).val * 2 ^ 48 + (bytes[offset.val + 1]!).val * 2 ^ 40 +
       (bytes[offset.val + 2]!).val * 2 ^ 32 + (bytes[offset.val + 3]!).val * 2 ^ 24 +
       (bytes[offset.val + 4]!).val * 2 ^ 16 + (bytes[offset.val + 5]!).val * 2 ^ 8 +
       (bytes[offset.val + 6]!).val) * 2 ^ 8 := by ring
  rw [hmul, nat_or_shift_eq_add _ _ 8 hb7, ← hmul]
  unfold be64Block; rfl

@[step]
theorem write_be_u64_spec (out : Std.Array Std.U8 66#usize) (offset : Std.Usize) (val : Std.U64)
    (hoff : offset.val + 7 < 66) :
    write_be_u64 out offset val ⦃ out' =>
      be64Block out' offset.val = val.val ∧
      (∀ j, j < 66 → (j < offset.val ∨ offset.val + 8 ≤ j) → out'[j]! = out[j]!) ⦄ := by
  have h66 : (66#usize).val = 66 := rfl
  unfold write_be_u64
  step*
  simp only [Nat.shiftRight_eq_div_pow] at *
  have hvlt : val.val < 2 ^ 64 := val.bv.isLt
  constructor
  · unfold be64Block
    have h0 : (out'[offset.val]!).val = val.val / 2 ^ 56 % 256 := by
      rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out7_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out6_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out5_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out4_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out3_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out2_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out1_post, array_getElem!_set_eq _ _ _ _ (by omega) rfl,
          i1_post, u64_cast_u8_val, i_post]
    have h1 : (out'[offset.val + 1]!).val = val.val / 2 ^ 48 % 256 := by
      rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out7_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out6_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out5_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out4_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out3_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out2_post, array_getElem!_set_eq _ _ _ _ (by omega) (by omega),
          i4_post, u64_cast_u8_val, i2_post]
    have h2 : (out'[offset.val + 2]!).val = val.val / 2 ^ 40 % 256 := by
      rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out7_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out6_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out5_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out4_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out3_post, array_getElem!_set_eq _ _ _ _ (by omega) (by omega),
          i7_post, u64_cast_u8_val, i5_post]
    have h3 : (out'[offset.val + 3]!).val = val.val / 2 ^ 32 % 256 := by
      rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out7_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out6_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out5_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out4_post, array_getElem!_set_eq _ _ _ _ (by omega) (by omega),
          i10_post, u64_cast_u8_val, i8_post]
    have h4 : (out'[offset.val + 4]!).val = val.val / 2 ^ 24 % 256 := by
      rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out7_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out6_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out5_post, array_getElem!_set_eq _ _ _ _ (by omega) (by omega),
          i13_post, u64_cast_u8_val, i11_post]
    have h5 : (out'[offset.val + 5]!).val = val.val / 2 ^ 16 % 256 := by
      rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out7_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out6_post, array_getElem!_set_eq _ _ _ _ (by omega) (by omega),
          i16_post, u64_cast_u8_val, i14_post]
    have h6 : (out'[offset.val + 6]!).val = val.val / 2 ^ 8 % 256 := by
      rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
          out7_post, array_getElem!_set_eq _ _ _ _ (by omega) (by omega),
          i19_post, u64_cast_u8_val, i17_post]
    have h7 : (out'[offset.val + 7]!).val = val.val % 256 := by
      rw [out'_post, array_getElem!_set_eq _ _ _ _ (by omega) (by omega), i21_post, u64_cast_u8_val]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    omega
  · intro j hj hjout
    rw [out'_post, array_getElem!_set_ne _ _ _ _ (by omega),
        out7_post, array_getElem!_set_ne _ _ _ _ (by omega),
        out6_post, array_getElem!_set_ne _ _ _ _ (by omega),
        out5_post, array_getElem!_set_ne _ _ _ _ (by omega),
        out4_post, array_getElem!_set_ne _ _ _ _ (by omega),
        out3_post, array_getElem!_set_ne _ _ _ _ (by omega),
        out2_post, array_getElem!_set_ne _ _ _ _ (by omega),
        out1_post, array_getElem!_set_ne _ _ _ _ (by omega)]

/-- Big-endian 66-byte deserialization `fe_from_bytes_be`:
    panic-free; returns `valid = 1` iff `bytesToNatBE < p521`, producing canonical `fe` with
    exact value `bytesToNatBE`, or `FE_ZERO` when invalid. -/
@[step]
theorem fe_from_bytes_be_spec (bytes : Std.Array Std.U8 66#usize) :
    fe_from_bytes_be bytes ⦃ fe valid =>
      (valid.val = 0 ∨ valid.val = 1) ∧
      (valid.val = 1 ↔ bytesToNatBE (aeneasBytesToList bytes) < p521) ∧
      (valid.val = 1 → FeCanonical fe ∧ feToNat fe = bytesToNatBE (aeneasBytesToList bytes)) ∧
      (valid.val = 0 → fe = FE_ZERO) ⦄ := by
  unfold fe_from_bytes_be
  have h64sz := u64_size_eq
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2, _⟩
  step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨w8, hw8, _⟩
  step as ⟨w7, hw7⟩; step as ⟨w6, hw6⟩; step as ⟨w5, hw5⟩; step as ⟨w4, hw4⟩
  step as ⟨w3, hw3⟩; step as ⟨w2, hw2⟩; step as ⟨w1, hw1⟩; step as ⟨w0, hw0⟩
  step as ⟨i5, hi5, _⟩
  step as ⟨top_ok, htop_bit, htop_1, htop_0⟩
  step as ⟨l0, hl0, _⟩
  step as ⟨i6, hi6, _⟩; step as ⟨i7, hi7, _⟩; step as ⟨i8, hi8, _⟩; step as ⟨l1, hl1, _⟩
  step as ⟨i9, hi9, _⟩; step as ⟨i10, hi10, _⟩; step as ⟨i11, hi11, _⟩; step as ⟨l2, hl2, _⟩
  step as ⟨i12, hi12, _⟩; step as ⟨i13, hi13, _⟩; step as ⟨i14, hi14, _⟩; step as ⟨l3, hl3, _⟩
  step as ⟨i15, hi15, _⟩; step as ⟨i16, hi16, _⟩; step as ⟨i17, hi17, _⟩; step as ⟨l4, hl4, _⟩
  step as ⟨i18, hi18, _⟩; step as ⟨i19, hi19, _⟩; step as ⟨i20, hi20, _⟩; step as ⟨l5, hl5, _⟩
  step as ⟨i21, hi21, _⟩; step as ⟨i22, hi22, _⟩; step as ⟨i23, hi23, _⟩; step as ⟨l6, hl6, _⟩
  step as ⟨i24, hi24, _⟩; step as ⟨i25, hi25, _⟩; step as ⟨i26, hi26, _⟩; step as ⟨l7, hl7, _⟩
  step as ⟨i27, hi27, _⟩; step as ⟨i28, hi28, _⟩; step as ⟨i29, hi29, _⟩; step as ⟨l8, hl8, _⟩
  step as ⟨i30, hi30, _⟩; step as ⟨i31, hi31, _⟩; step as ⟨i32, hi32, _⟩; step as ⟨i33, hi33, _⟩
  step as ⟨i34, hi34, _⟩; step as ⟨i35, hi35, _⟩; step as ⟨i36, hi36, _⟩
  step as ⟨i37, hi37, _⟩; step as ⟨i38, hi38, _⟩; step as ⟨all, hall, _⟩
  step as ⟨i39, hi39⟩; step as ⟨is_p, his_p, _⟩
  step as ⟨i40, hi40, _⟩; step as ⟨valid, hvalid, _⟩
  simp only [u64_and_mask58_val, u64_and_mask57_val, h64sz, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at hi2 hi5 hl0 hi6 hi7 hl1 hi9 hi10 hl2 hi12 hi13 hl3 hi15 hi16 hl4 hi18 hi19 hl5 hi21 hi22 hl6 hi24 hi25 hl7 hi27 hi28 hl8 hi37 his_p
  have hb0 : (bytes[0]!).val < 256 := (bytes[0]!).bv.isLt
  have hb1 : (bytes[1]!).val < 256 := (bytes[1]!).bv.isLt
  have hi1v : i1.val = (bytes[0]!).val := by
    rw [hi1, u8_cast_u64_val, hi, getElem_eq_getElem!_66 bytes 0 (by decide)]
  have hi4v : i4.val = (bytes[1]!).val := by
    rw [hi4, u8_cast_u64_val, hi3, getElem_eq_getElem!_66 bytes 1 (by decide)]
  have hw8_val : w8.val = (bytes[0]!).val * 2 ^ 8 + (bytes[1]!).val := by
    rw [hw8, UScalar.val_or, hi2, hi1v, hi4v, Nat.mod_eq_of_lt (by omega)]
    exact nat_or_shift_eq_add _ _ 8 hb1
  have hbytes : bytesToNatBE (aeneasBytesToList bytes) =
      limbs64ToNat [w0.val, w1.val, w2.val, w3.val, w4.val, w5.val, w6.val, w7.val, w8.val] := by
    rw [bytesToNatBE_66_eq, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8_val]
  have hw0lt : w0.val < 2 ^ 64 := w0.bv.isLt
  have hw1lt : w1.val < 2 ^ 64 := w1.bv.isLt
  have hw2lt : w2.val < 2 ^ 64 := w2.bv.isLt
  have hw3lt : w3.val < 2 ^ 64 := w3.bv.isLt
  have hw4lt : w4.val < 2 ^ 64 := w4.bv.isLt
  have hw5lt : w5.val < 2 ^ 64 := w5.bv.isLt
  have hw6lt : w6.val < 2 ^ 64 := w6.bv.isLt
  have hw7lt : w7.val < 2 ^ 64 := w7.bv.isLt
  have hl0v : l0.val = w0.val % 2 ^ 58 := hl0
  have hl1v : l1.val = (w0.val / 2 ^ 58 + (w1.val % 2 ^ 52) * 2 ^ 6) % 2 ^ 58 := by
    rw [hl1, hi8, UScalar.val_or, hi6, hi7]
    have hmod : w1.val * 2 ^ 6 % 2 ^ 64 = (w1.val % 2 ^ 58) * 2 ^ 6 := by
      have := Nat.div_add_mod w1.val (2 ^ 58); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 6 (by omega)]
    have := Nat.div_add_mod w1.val (2 ^ 52); omega
  have hl2v : l2.val = (w1.val / 2 ^ 52 + (w2.val % 2 ^ 46) * 2 ^ 12) % 2 ^ 58 := by
    rw [hl2, hi11, UScalar.val_or, hi9, hi10]
    have hmod : w2.val * 2 ^ 12 % 2 ^ 64 = (w2.val % 2 ^ 52) * 2 ^ 12 := by
      have := Nat.div_add_mod w2.val (2 ^ 52); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 12 (by omega)]
    have := Nat.div_add_mod w2.val (2 ^ 46); omega
  have hl3v : l3.val = (w2.val / 2 ^ 46 + (w3.val % 2 ^ 40) * 2 ^ 18) % 2 ^ 58 := by
    rw [hl3, hi14, UScalar.val_or, hi12, hi13]
    have hmod : w3.val * 2 ^ 18 % 2 ^ 64 = (w3.val % 2 ^ 46) * 2 ^ 18 := by
      have := Nat.div_add_mod w3.val (2 ^ 46); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 18 (by omega)]
    have := Nat.div_add_mod w3.val (2 ^ 40); omega
  have hl4v : l4.val = (w3.val / 2 ^ 40 + (w4.val % 2 ^ 34) * 2 ^ 24) % 2 ^ 58 := by
    rw [hl4, hi17, UScalar.val_or, hi15, hi16]
    have hmod : w4.val * 2 ^ 24 % 2 ^ 64 = (w4.val % 2 ^ 40) * 2 ^ 24 := by
      have := Nat.div_add_mod w4.val (2 ^ 40); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 24 (by omega)]
    have := Nat.div_add_mod w4.val (2 ^ 34); omega
  have hl5v : l5.val = (w4.val / 2 ^ 34 + (w5.val % 2 ^ 28) * 2 ^ 30) % 2 ^ 58 := by
    rw [hl5, hi20, UScalar.val_or, hi18, hi19]
    have hmod : w5.val * 2 ^ 30 % 2 ^ 64 = (w5.val % 2 ^ 34) * 2 ^ 30 := by
      have := Nat.div_add_mod w5.val (2 ^ 34); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 30 (by omega)]
    have := Nat.div_add_mod w5.val (2 ^ 28); omega
  have hl6v : l6.val = (w5.val / 2 ^ 28 + (w6.val % 2 ^ 22) * 2 ^ 36) % 2 ^ 58 := by
    rw [hl6, hi23, UScalar.val_or, hi21, hi22]
    have hmod : w6.val * 2 ^ 36 % 2 ^ 64 = (w6.val % 2 ^ 28) * 2 ^ 36 := by
      have := Nat.div_add_mod w6.val (2 ^ 28); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 36 (by omega)]
    have := Nat.div_add_mod w6.val (2 ^ 22); omega
  have hl7v : l7.val = (w6.val / 2 ^ 22 + (w7.val % 2 ^ 16) * 2 ^ 42) % 2 ^ 58 := by
    rw [hl7, hi26, UScalar.val_or, hi24, hi25]
    have hmod : w7.val * 2 ^ 42 % 2 ^ 64 = (w7.val % 2 ^ 22) * 2 ^ 42 := by
      have := Nat.div_add_mod w7.val (2 ^ 22); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 42 (by omega)]
    have := Nat.div_add_mod w7.val (2 ^ 16); omega
  have hl8v : l8.val = (w7.val / 2 ^ 16 + (w8.val % 2 ^ 16) * 2 ^ 48) % 2 ^ 57 := by
    rw [hl8, hi29, UScalar.val_or, hi27, hi28]
    have hmod : w8.val * 2 ^ 48 % 2 ^ 64 = (w8.val % 2 ^ 16) * 2 ^ 48 := by
      have := Nat.div_add_mod w8.val (2 ^ 16); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 48 (by omega)]
  have hl0_lt : l0.val < 2 ^ 58 := by rw [hl0]; exact Nat.mod_lt _ (by decide)
  have hl1_lt : l1.val < 2 ^ 58 := by rw [hl1]; exact Nat.mod_lt _ (by decide)
  have hl2_lt : l2.val < 2 ^ 58 := by rw [hl2]; exact Nat.mod_lt _ (by decide)
  have hl3_lt : l3.val < 2 ^ 58 := by rw [hl3]; exact Nat.mod_lt _ (by decide)
  have hl4_lt : l4.val < 2 ^ 58 := by rw [hl4]; exact Nat.mod_lt _ (by decide)
  have hl5_lt : l5.val < 2 ^ 58 := by rw [hl5]; exact Nat.mod_lt _ (by decide)
  have hl6_lt : l6.val < 2 ^ 58 := by rw [hl6]; exact Nat.mod_lt _ (by decide)
  have hl7_lt : l7.val < 2 ^ 58 := by rw [hl7]; exact Nat.mod_lt _ (by decide)
  have hl8_lt : l8.val < 2 ^ 57 := by rw [hl8]; exact Nat.mod_lt _ (by decide)
  have hi37_val : i37.val = 2 ^ 57 := by rw [hi37]; decide
  have hi38_val : i38.val = l8.val + 2 ^ 57 := by
    rw [hi38, UScalar.val_or, hi37_val]
    exact nat_or_pow57_eq_add hl8_lt
  have h30 := nat_and_eq_pow_sub_one_iff 58 l0.val l1.val hl0_lt hl1_lt
  have h31 := nat_and_eq_pow_sub_one_iff 58 _ l2.val h30.1 hl2_lt
  have h32 := nat_and_eq_pow_sub_one_iff 58 _ l3.val h31.1 hl3_lt
  have h33 := nat_and_eq_pow_sub_one_iff 58 _ l4.val h32.1 hl4_lt
  have h34 := nat_and_eq_pow_sub_one_iff 58 _ l5.val h33.1 hl5_lt
  have h35 := nat_and_eq_pow_sub_one_iff 58 _ l6.val h34.1 hl6_lt
  have h36 := nat_and_eq_pow_sub_one_iff 58 _ l7.val h35.1 hl7_lt
  have hall_and := nat_and_eq_pow_sub_one_iff 58 _ i38.val h36.1 (by omega)
  have hall_eq : all.val = (((((((l0.val &&& l1.val) &&& l2.val) &&& l3.val) &&& l4.val) &&& l5.val) &&& l6.val) &&& l7.val) &&& i38.val := by
    simp only [hall, hi36, hi35, hi34, hi33, hi32, hi31, hi30, UScalar.val_and]
  have hall_lt : all.val < 2 ^ 58 := by rw [hall_eq]; exact hall_and.1
  have hi39_val : i39.val = all.val + 1 := by
    rw [hi39, core.num.U64.wrapping_add_val_eq]
    have hsz := uscalar_u64_size_eq
    have h1 : (1#u64).val = 1 := rfl
    rw [hsz, h1]; exact Nat.mod_eq_of_lt (by omega)
  have his_p_val : is_p.val = (all.val + 1) / 2 ^ 58 := by rw [his_p, hi39_val]
  have his_p_bit : is_p.val = 0 ∨ is_p.val = 1 := by omega
  have ⟨hV_le, hV_eq_p⟩ := limbs58_le_p521_of_lt hl0_lt hl1_lt hl2_lt hl3_lt hl4_lt hl5_lt hl6_lt hl7_lt hl8_lt
  have his_p_iff : is_p.val = 1 ↔
      limbs58ToNat [l0.val, l1.val, l2.val, l3.val, l4.val, l5.val, l6.val, l7.val, l8.val] = p521 := by
    have h1 : is_p.val = 1 ↔ all.val = 2 ^ 58 - 1 := by omega
    rw [h1, hall_eq, hall_and.2, h36.2, h35.2, h34.2, h33.2, h32.2, h31.2, h30.2, hV_eq_p]
    omega
  have hi40_val : i40.val = 1 - is_p.val := by
    rw [hi40, UScalar.val_xor]
    rcases his_p_bit with h | h <;> (rw [h]; decide)
  have hvalid_val : valid.val = if top_ok.val = 1 ∧ is_p.val = 0 then 1 else 0 := by
    rw [hvalid, UScalar.val_and, hi40_val]
    rcases htop_bit with ht | ht <;> rcases his_p_bit with hp | hp <;>
      simp [ht, hp]
  have hvalid_bit : valid.val = 0 ∨ valid.val = 1 := by
    rw [hvalid_val]; split <;> simp
  have htop_iff : top_ok.val = 1 ↔ w8.val < 2 ^ 9 := by
    rw [htop_1, hi5]; omega
  have hvalid_iff : valid.val = 1 ↔ bytesToNatBE (aeneasBytesToList bytes) < p521 := by
    rw [hbytes, hvalid_val]
    constructor
    · intro hv
      have hcond : top_ok.val = 1 ∧ is_p.val = 0 := by split at hv <;> omega
      have hw8lt : w8.val < 2 ^ 9 := htop_iff.mp hcond.1
      have hrepack := limbs58_of_limbs64 w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val w8.val
        hw0lt hw1lt hw2lt hw3lt hw4lt hw5lt hw6lt hw7lt hw8lt
      dsimp only at hrepack
      have hl8' : l8.val = (w7.val / 2 ^ 16 + w8.val * 2 ^ 48) % 2 ^ 57 := by
        rw [hl8v, Nat.mod_eq_of_lt (show w8.val < 2 ^ 16 by omega)]
      rw [← hl0v, ← hl1v, ← hl2v, ← hl3v, ← hl4v, ← hl5v, ← hl6v, ← hl7v, ← hl8'] at hrepack
      rw [← hrepack]
      have hne : limbs58ToNat [l0.val, l1.val, l2.val, l3.val, l4.val, l5.val, l6.val, l7.val, l8.val] ≠ p521 := by
        intro heq; have := his_p_iff.mpr heq; omega
      omega
    · intro hlt
      have hw8lt : w8.val < 2 ^ 9 := limbs64_top_lt_of_lt_p521 hlt
      have htok : top_ok.val = 1 := htop_iff.mpr hw8lt
      have hrepack := limbs58_of_limbs64 w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val w8.val
        hw0lt hw1lt hw2lt hw3lt hw4lt hw5lt hw6lt hw7lt hw8lt
      dsimp only at hrepack
      have hl8' : l8.val = (w7.val / 2 ^ 16 + w8.val * 2 ^ 48) % 2 ^ 57 := by
        rw [hl8v, Nat.mod_eq_of_lt (show w8.val < 2 ^ 16 by omega)]
      rw [← hl0v, ← hl1v, ← hl2v, ← hl3v, ← hl4v, ← hl5v, ← hl6v, ← hl7v, ← hl8'] at hrepack
      have hne : is_p.val = 0 := by
        rcases his_p_bit with h0 | h1
        · exact h0
        · have heq := his_p_iff.mp h1; omega
      simp [htok, hne]
  step as ⟨mask, hmask0, hmask1⟩
  step as ⟨i41, hi41, _⟩; step as ⟨i42, hi42, _⟩; step as ⟨i43, hi43, _⟩
  step as ⟨i44, hi44, _⟩; step as ⟨i45, hi45, _⟩; step as ⟨i46, hi46, _⟩
  step as ⟨i47, hi47, _⟩; step as ⟨i48, hi48, _⟩; step as ⟨i49, hi49, _⟩
  refine ⟨hvalid_bit, hvalid_iff, ?_, ?_⟩
  · intro hv1
    have hlt := hvalid_iff.mp hv1
    have hw8lt : w8.val < 2 ^ 9 := limbs64_top_lt_of_lt_p521 (hbytes ▸ hlt)
    have hm : mask.bv = BitVec.allOnes 64 := hmask1 hv1
    have hmask : ∀ x : Std.U64, (x &&& mask).val = x.val := by
      intro x; change (x.bv &&& mask.bv).toNat = x.bv.toNat; rw [hm, bv64_and_allOnes]
    have hrepack := limbs58_of_limbs64 w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val w8.val
      hw0lt hw1lt hw2lt hw3lt hw4lt hw5lt hw6lt hw7lt hw8lt
    dsimp only at hrepack
    have hl8' : l8.val = (w7.val / 2 ^ 16 + w8.val * 2 ^ 48) % 2 ^ 57 := by
      rw [hl8v, Nat.mod_eq_of_lt (show w8.val < 2 ^ 16 by omega)]
    rw [← hl0v, ← hl1v, ← hl2v, ← hl3v, ← hl4v, ← hl5v, ← hl6v, ← hl7v, ← hl8'] at hrepack
    have hfe : feToNat { limbs := Std.Array.make 9#usize [i41, i42, i43, i44, i45, i46, i47, i48, i49] } =
        bytesToNatBE (aeneasBytesToList bytes) := by
      rw [feToNat_mk, hi41, hi42, hi43, hi44, hi45, hi46, hi47, hi48, hi49]
      simp only [hmask]
      rw [hbytes, hrepack]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfe⟩
    · simp only [Std.Array.make_val, List.getElem_cons_zero, hi41, hmask]; exact hl0_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi42, hmask]; exact hl1_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi43, hmask]; exact hl2_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi44, hmask]; exact hl3_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi45, hmask]; exact hl4_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi46, hmask]; exact hl5_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi47, hmask]; exact hl6_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi48, hmask]; exact hl7_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi49, hmask]; exact hl8_lt
    · rw [hfe]; exact hlt
  · intro hv0
    have hm : mask.bv = 0#64 := (hmask0 hv0).2
    have hmask : ∀ x : Std.U64, (x &&& mask) = 0#u64 := by
      intro x; apply u64_eq_of_bv; change x.bv &&& mask.bv = 0#64; rw [hm, bv64_and_zero]
    have h41 : i41 = 0#u64 := u64_eq_of_val (by rw [hi41, hmask])
    have h42 : i42 = 0#u64 := u64_eq_of_val (by rw [hi42, hmask])
    have h43 : i43 = 0#u64 := u64_eq_of_val (by rw [hi43, hmask])
    have h44 : i44 = 0#u64 := u64_eq_of_val (by rw [hi44, hmask])
    have h45 : i45 = 0#u64 := u64_eq_of_val (by rw [hi45, hmask])
    have h46 : i46 = 0#u64 := u64_eq_of_val (by rw [hi46, hmask])
    have h47 : i47 = 0#u64 := u64_eq_of_val (by rw [hi47, hmask])
    have h48 : i48 = 0#u64 := u64_eq_of_val (by rw [hi48, hmask])
    have h49 : i49 = 0#u64 := u64_eq_of_val (by rw [hi49, hmask])
    apply fe_ext <;>
    · simp only [FE_ZERO, Std.Array.make_val, Std.Array.repeat_val, List.getElem_replicate,
        List.getElem_cons_zero, List.getElem_cons_succ, h41, h42, h43, h44, h45, h46, h47, h48, h49]

/-- Big-endian 66-byte canonical serialization `fe_to_bytes_be`:
    panic-free for `FeBound 32 a`; produces exact `NistP521.natToBytesBE 66 (feToNat a % p521)`. -/
@[step]
theorem fe_to_bytes_be_spec (a : Fe) (ha : FeBound 32 a) :
    fe_to_bytes_be a ⦃ out =>
      aeneasBytesToList out = natToBytesBE 66 (feToNat a % p521) ∧
      bytesToNatBE (aeneasBytesToList out) = feToNat a % p521 ⦄ := by
  unfold fe_to_bytes_be
  step as ⟨c, hcCan, hcVal⟩
  rcases hcCan with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _⟩
  have h64sz := u64_size_eq
  step*
  simp only [h64sz, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at *
  have hw0v : w0.val = (c.limbs.val[0]'(by simp)).val + ((c.limbs.val[1]'(by simp)).val % 2 ^ 6) * 2 ^ 58 := by
    rw [w0_post, UScalar.val_or, i_post, i2_post, i1_post]
    have hmod : (c.limbs.val[1]'(by simp)).val * 2 ^ 58 % 2 ^ 64 = ((c.limbs.val[1]'(by simp)).val % 2 ^ 6) * 2 ^ 58 := by
      have := Nat.div_add_mod (c.limbs.val[1]'(by simp)).val (2 ^ 6); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 58 hc0]
  have hw1v : w1.val = (c.limbs.val[1]'(by simp)).val / 2 ^ 6 + ((c.limbs.val[2]'(by simp)).val % 2 ^ 12) * 2 ^ 52 := by
    rw [w1_post, UScalar.val_or, i3_post, i1_post, i5_post, i4_post]
    have hmod : (c.limbs.val[2]'(by simp)).val * 2 ^ 52 % 2 ^ 64 = ((c.limbs.val[2]'(by simp)).val % 2 ^ 12) * 2 ^ 52 := by
      have := Nat.div_add_mod (c.limbs.val[2]'(by simp)).val (2 ^ 12); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 52 (by omega)]
  have hw2v : w2.val = (c.limbs.val[2]'(by simp)).val / 2 ^ 12 + ((c.limbs.val[3]'(by simp)).val % 2 ^ 18) * 2 ^ 46 := by
    rw [w2_post, UScalar.val_or, i6_post, i4_post, i8_post, i7_post]
    have hmod : (c.limbs.val[3]'(by simp)).val * 2 ^ 46 % 2 ^ 64 = ((c.limbs.val[3]'(by simp)).val % 2 ^ 18) * 2 ^ 46 := by
      have := Nat.div_add_mod (c.limbs.val[3]'(by simp)).val (2 ^ 18); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 46 (by omega)]
  have hw3v : w3.val = (c.limbs.val[3]'(by simp)).val / 2 ^ 18 + ((c.limbs.val[4]'(by simp)).val % 2 ^ 24) * 2 ^ 40 := by
    rw [w3_post, UScalar.val_or, i9_post, i7_post, i11_post, i10_post]
    have hmod : (c.limbs.val[4]'(by simp)).val * 2 ^ 40 % 2 ^ 64 = ((c.limbs.val[4]'(by simp)).val % 2 ^ 24) * 2 ^ 40 := by
      have := Nat.div_add_mod (c.limbs.val[4]'(by simp)).val (2 ^ 24); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 40 (by omega)]
  have hw4v : w4.val = (c.limbs.val[4]'(by simp)).val / 2 ^ 24 + ((c.limbs.val[5]'(by simp)).val % 2 ^ 30) * 2 ^ 34 := by
    rw [w4_post, UScalar.val_or, i12_post, i10_post, i14_post, i13_post]
    have hmod : (c.limbs.val[5]'(by simp)).val * 2 ^ 34 % 2 ^ 64 = ((c.limbs.val[5]'(by simp)).val % 2 ^ 30) * 2 ^ 34 := by
      have := Nat.div_add_mod (c.limbs.val[5]'(by simp)).val (2 ^ 30); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 34 (by omega)]
  have hw5v : w5.val = (c.limbs.val[5]'(by simp)).val / 2 ^ 30 + ((c.limbs.val[6]'(by simp)).val % 2 ^ 36) * 2 ^ 28 := by
    rw [w5_post, UScalar.val_or, i15_post, i13_post, i17_post, i16_post]
    have hmod : (c.limbs.val[6]'(by simp)).val * 2 ^ 28 % 2 ^ 64 = ((c.limbs.val[6]'(by simp)).val % 2 ^ 36) * 2 ^ 28 := by
      have := Nat.div_add_mod (c.limbs.val[6]'(by simp)).val (2 ^ 36); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 28 (by omega)]
  have hw6v : w6.val = (c.limbs.val[6]'(by simp)).val / 2 ^ 36 + ((c.limbs.val[7]'(by simp)).val % 2 ^ 42) * 2 ^ 22 := by
    rw [w6_post, UScalar.val_or, i18_post, i16_post, i20_post, i19_post]
    have hmod : (c.limbs.val[7]'(by simp)).val * 2 ^ 22 % 2 ^ 64 = ((c.limbs.val[7]'(by simp)).val % 2 ^ 42) * 2 ^ 22 := by
      have := Nat.div_add_mod (c.limbs.val[7]'(by simp)).val (2 ^ 42); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 22 (by omega)]
  have hw7v : w7.val = (c.limbs.val[7]'(by simp)).val / 2 ^ 42 + ((c.limbs.val[8]'(by simp)).val % 2 ^ 48) * 2 ^ 16 := by
    rw [w7_post, UScalar.val_or, i21_post, i19_post, i23_post, i22_post]
    have hmod : (c.limbs.val[8]'(by simp)).val * 2 ^ 16 % 2 ^ 64 = ((c.limbs.val[8]'(by simp)).val % 2 ^ 48) * 2 ^ 16 := by
      have := Nat.div_add_mod (c.limbs.val[8]'(by simp)).val (2 ^ 48); omega
    rw [hmod, nat_or_shift_eq_add_comm _ _ 16 (by omega)]
  have hw8v : w8.val = (c.limbs.val[8]'(by simp)).val / 2 ^ 48 := by
    rw [w8_post, i22_post]
  have hblk_pres : ∀ (bs1 bs2 : Std.Array Std.U8 66#usize) (off : Nat),
      (∀ j, off ≤ j → j < off + 8 → bs1[j]! = bs2[j]!) → be64Block bs1 off = be64Block bs2 off := by
    intro bs1 bs2 off h
    unfold be64Block
    rw [h off (by omega) (by omega), h (off + 1) (by omega) (by omega),
        h (off + 2) (by omega) (by omega), h (off + 3) (by omega) (by omega),
        h (off + 4) (by omega) (by omega), h (off + 5) (by omega) (by omega),
        h (off + 6) (by omega) (by omega), h (off + 7) (by omega) (by omega)]
  have hb0 : out[0]! = out2[0]! := by
    rw [out_post1 0 (by omega) (by omega), out9_post1 0 (by omega) (by omega),
        out8_post1 0 (by omega) (by omega), out7_post1 0 (by omega) (by omega),
        out6_post1 0 (by omega) (by omega), out5_post1 0 (by omega) (by omega),
        out4_post1 0 (by omega) (by omega), out3_post1 0 (by omega) (by omega)]
  have hb1 : out[1]! = out2[1]! := by
    rw [out_post1 1 (by omega) (by omega), out9_post1 1 (by omega) (by omega),
        out8_post1 1 (by omega) (by omega), out7_post1 1 (by omega) (by omega),
        out6_post1 1 (by omega) (by omega), out5_post1 1 (by omega) (by omega),
        out4_post1 1 (by omega) (by omega), out3_post1 1 (by omega) (by omega)]
  have htop : (out[0]!).val * 2 ^ 8 + (out[1]!).val = w8.val := by
    rw [hb0, hb1]
    have h0 : (out2[0]!).val = w8.val / 256 % 256 := by
      rw [out2_post, array_getElem!_set_ne out1 1#usize i26 0 (by decide), out1_post,
          array_getElem!_set_eq (Std.Array.repeat 66#usize 0#u8) 0#usize i25 0 (by decide) rfl,
          i25_post, u64_cast_u8_val, i24_post]
    have h1 : (out2[1]!).val = w8.val % 256 := by
      rw [out2_post, array_getElem!_set_eq out1 1#usize i26 1 (by decide) rfl,
          i26_post, u64_cast_u8_val]
    rw [h0, h1]; omega
  have h58 : be64Block out 58 = w0.val := out_post
  have h50 : be64Block out 50 = w1.val := by
    rw [hblk_pres out out9 50 (fun j h1 h2 => out_post1 j (by omega) (by omega))]
    exact out9_post
  have h42 : be64Block out 42 = w2.val := by
    rw [hblk_pres out out8 42 (fun j h1 h2 => by rw [out_post1 j (by omega) (by omega), out9_post1 j (by omega) (by omega)])]
    exact out8_post
  have h34 : be64Block out 34 = w3.val := by
    rw [hblk_pres out out7 34 (fun j h1 h2 => by
      rw [out_post1 j (by omega) (by omega), out9_post1 j (by omega) (by omega), out8_post1 j (by omega) (by omega)])]
    exact out7_post
  have h26 : be64Block out 26 = w4.val := by
    rw [hblk_pres out out6 26 (fun j h1 h2 => by
      rw [out_post1 j (by omega) (by omega), out9_post1 j (by omega) (by omega),
          out8_post1 j (by omega) (by omega), out7_post1 j (by omega) (by omega)])]
    exact out6_post
  have h18 : be64Block out 18 = w5.val := by
    rw [hblk_pres out out5 18 (fun j h1 h2 => by
      rw [out_post1 j (by omega) (by omega), out9_post1 j (by omega) (by omega),
          out8_post1 j (by omega) (by omega), out7_post1 j (by omega) (by omega),
          out6_post1 j (by omega) (by omega)])]
    exact out5_post
  have h10 : be64Block out 10 = w6.val := by
    rw [hblk_pres out out4 10 (fun j h1 h2 => by
      rw [out_post1 j (by omega) (by omega), out9_post1 j (by omega) (by omega),
          out8_post1 j (by omega) (by omega), out7_post1 j (by omega) (by omega),
          out6_post1 j (by omega) (by omega), out5_post1 j (by omega) (by omega)])]
    exact out4_post
  have h2 : be64Block out 2 = w7.val := by
    rw [hblk_pres out out3 2 (fun j h1 h2 => by
      rw [out_post1 j (by omega) (by omega), out9_post1 j (by omega) (by omega),
          out8_post1 j (by omega) (by omega), out7_post1 j (by omega) (by omega),
          out6_post1 j (by omega) (by omega), out5_post1 j (by omega) (by omega),
          out4_post1 j (by omega) (by omega)])]
    exact out3_post
  have hnat : bytesToNatBE (aeneasBytesToList out) = feToNat a % p521 := by
    rw [bytesToNatBE_66_eq, h58, h50, h42, h34, h26, h18, h10, h2, htop,
        hw0v, hw1v, hw2v, hw3v, hw4v, hw5v, hw6v, hw7v, hw8v]
    rw [limbs64_of_limbs58, ← feToNat_eq, hcVal]
  refine ⟨?_, hnat⟩
  rw [← hnat]
  have hlen : (aeneasBytesToList out).length = 66 := aeneasBytesToList_length out
  conv => rhs; arg 1; rw [← hlen]
  exact (natToBytesBE_bytesToNatBE (aeneasBytesToList out)).symm

end P521Codec
