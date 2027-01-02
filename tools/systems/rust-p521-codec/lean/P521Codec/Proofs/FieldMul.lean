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

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option exponentiation.threshold 1024

/-! ## Field Multiplication (3×3 Karatsuba + Mersenne Fold) & Squaring (45-mul Symmetric) -/

/-- Exact folded schoolbook identity modulo `p521 = 2^521 - 1` (`(2^58)^9 = 2^522 = 2 + 2*p521`). -/
theorem schoolbook_fold_p521
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) :
    let t0 := a0 * b0 + 2 * (a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3 + a7 * b2 + a8 * b1)
    let t1 := a0 * b1 + a1 * b0 + 2 * (a2 * b8 + a3 * b7 + a4 * b6 + a5 * b5 + a6 * b4 + a7 * b3 + a8 * b2)
    let t2 := a0 * b2 + a1 * b1 + a2 * b0 + 2 * (a3 * b8 + a4 * b7 + a5 * b6 + a6 * b5 + a7 * b4 + a8 * b3)
    let t3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 2 * (a4 * b8 + a5 * b7 + a6 * b6 + a7 * b5 + a8 * b4)
    let t4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + 2 * (a5 * b8 + a6 * b7 + a7 * b6 + a8 * b5)
    let t5 := a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 + 2 * (a6 * b8 + a7 * b7 + a8 * b6)
    let t6 := a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0 + 2 * (a7 * b8 + a8 * b7)
    let t7 := a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1 + a7 * b0 + 2 * (a8 * b8)
    let t8 := a0 * b8 + a1 * b7 + a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3 + a6 * b2 + a7 * b1 + a8 * b0
    limbs58ToNat [t0, t1, t2, t3, t4, t5, t6, t7, t8] % p521 =
      (limbs58ToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8] *
       limbs58ToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8]) % p521 := by
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8
  let s9  := a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3 + a7 * b2 + a8 * b1
  let s10 := a2 * b8 + a3 * b7 + a4 * b6 + a5 * b5 + a6 * b4 + a7 * b3 + a8 * b2
  let s11 := a3 * b8 + a4 * b7 + a5 * b6 + a6 * b5 + a7 * b4 + a8 * b3
  let s12 := a4 * b8 + a5 * b7 + a6 * b6 + a7 * b5 + a8 * b4
  let s13 := a5 * b8 + a6 * b7 + a7 * b6 + a8 * b5
  let s14 := a6 * b8 + a7 * b7 + a8 * b6
  let s15 := a7 * b8 + a8 * b7
  let s16 := a8 * b8
  have hpoly : ∀ B : Nat,
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * a8)))))))) *
      (b0 + B * (b1 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * (b7 + B * b8)))))))) +
      2 * (s9 + B * (s10 + B * (s11 + B * (s12 + B * (s13 + B * (s14 + B * (s15 + B * s16))))))) =
      (t0 + B * (t1 + B * (t2 + B * (t3 + B * (t4 + B * (t5 + B * (t6 + B * (t7 + B * t8)))))))) +
      B ^ 9 * (s9 + B * (s10 + B * (s11 + B * (s12 + B * (s13 + B * (s14 + B * (s15 + B * s16))))))) := by
    intro B
    dsimp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, s9, s10, s11, s12, s13, s14, s15, s16]
    ring
  have hB : (2 ^ 58 : Nat) ^ 9 = 2 + 2 * p521 := by
    unfold p521; decide
  have hinst := hpoly (2 ^ 58)
  rw [hB] at hinst
  set hi := s9 + 2 ^ 58 * (s10 + 2 ^ 58 * (s11 + 2 ^ 58 * (s12 + 2 ^ 58 * (s13 + 2 ^ 58 * (s14 + 2 ^ 58 * (s15 + 2 ^ 58 * s16))))))
  set lhs := a0 + 2 ^ 58 * (a1 + 2 ^ 58 * (a2 + 2 ^ 58 * (a3 + 2 ^ 58 * (a4 + 2 ^ 58 * (a5 + 2 ^ 58 * (a6 + 2 ^ 58 * (a7 + 2 ^ 58 * a8)))))))
  set rhs := b0 + 2 ^ 58 * (b1 + 2 ^ 58 * (b2 + 2 ^ 58 * (b3 + 2 ^ 58 * (b4 + 2 ^ 58 * (b5 + 2 ^ 58 * (b6 + 2 ^ 58 * (b7 + 2 ^ 58 * b8)))))))
  set fold := t0 + 2 ^ 58 * (t1 + 2 ^ 58 * (t2 + 2 ^ 58 * (t3 + 2 ^ 58 * (t4 + 2 ^ 58 * (t5 + 2 ^ 58 * (t6 + 2 ^ 58 * (t7 + 2 ^ 58 * t8)))))))
  have hprod :
      limbs58ToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8] *
      limbs58ToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8] =
      limbs58ToNat [t0, t1, t2, t3, t4, t5, t6, t7, t8] + p521 * (2 * hi) := by
    simp only [limbs58ToNat_9]
    change lhs * rhs = fold + p521 * (2 * hi)
    have hinst' : lhs * rhs + 2 * hi = fold + (2 + 2 * p521) * hi := hinst
    have heq : fold + (2 + 2 * p521) * hi = fold + p521 * (2 * hi) + 2 * hi := by ring
    exact Nat.add_right_cancel (hinst'.trans heq)
  rw [hprod, Nat.add_mul_mod_self_left]

private theorem nat_mul_le_pow124 {x y : Nat} (hx : x ≤ 2 ^ 62) (hy : y ≤ 2 ^ 62) :
    x * y ≤ 2 ^ 124 := by
  calc x * y ≤ 2 ^ 62 * 2 ^ 62 := Nat.mul_le_mul hx hy
    _ = 2 ^ 124 := by decide

private theorem nat_mul_le_pow122 {x y : Nat} (hx : x ≤ 8 * 2 ^ 58) (hy : y ≤ 8 * 2 ^ 58) :
    x * y ≤ 2 ^ 122 := by
  calc x * y ≤ (8 * 2 ^ 58) * (8 * 2 ^ 58) := Nat.mul_le_mul hx hy
    _ = 2 ^ 122 := by decide

private theorem nat_mul_le_pow124_63_61 {x y : Nat} (hx : x ≤ 2 ^ 63) (hy : y ≤ 2 ^ 61) :
    x * y ≤ 2 ^ 124 := by
  calc x * y ≤ 2 ^ 63 * 2 ^ 61 := Nat.mul_le_mul hx hy
    _ = 2 ^ 124 := by decide

private theorem karatsuba3_cross (x0 x1 x2 y0 y1 y2 u0 u1 u2 v0 v1 v2 : Nat) :
    (x0 + y0) * (u0 + v0) = x0 * u0 + y0 * v0 + (x0 * v0 + y0 * u0) ∧
    (x0 + y0) * (u1 + v1) + (x1 + y1) * (u0 + v0) =
      (x0 * u1 + x1 * u0) + (y0 * v1 + y1 * v0) + (x0 * v1 + y0 * u1 + x1 * v0 + y1 * u0) ∧
    (x0 + y0) * (u2 + v2) + (x1 + y1) * (u1 + v1) + (x2 + y2) * (u0 + v0) =
      (x0 * u2 + x1 * u1 + x2 * u0) + (y0 * v2 + y1 * v1 + y2 * v0) +
      (x0 * v2 + y0 * u2 + x1 * v1 + y1 * u1 + x2 * v0 + y2 * u0) ∧
    (x1 + y1) * (u2 + v2) + (x2 + y2) * (u1 + v1) =
      (x1 * u2 + x2 * u1) + (y1 * v2 + y2 * v1) + (x1 * v2 + y1 * u2 + x2 * v1 + y2 * u1) ∧
    (x2 + y2) * (u2 + v2) = x2 * u2 + y2 * v2 + (x2 * v2 + y2 * u2) := by
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem karatsuba3_cross_bounds {x0 x1 x2 y0 y1 y2 u0 u1 u2 v0 v1 v2 : Nat}
    (hx0 : x0 ≤ 8 * 2 ^ 58) (hx1 : x1 ≤ 8 * 2 ^ 58) (hx2 : x2 ≤ 8 * 2 ^ 58)
    (hy0 : y0 ≤ 8 * 2 ^ 58) (hy1 : y1 ≤ 8 * 2 ^ 58) (hy2 : y2 ≤ 8 * 2 ^ 58)
    (hu0 : u0 ≤ 8 * 2 ^ 58) (hu1 : u1 ≤ 8 * 2 ^ 58) (hu2 : u2 ≤ 8 * 2 ^ 58)
    (hv0 : v0 ≤ 8 * 2 ^ 58) (hv1 : v1 ≤ 8 * 2 ^ 58) (hv2 : v2 ≤ 8 * 2 ^ 58) :
    x0 * v0 + y0 * u0 ≤ 2 * 2 ^ 122 ∧
    x0 * v1 + y0 * u1 + x1 * v0 + y1 * u0 ≤ 4 * 2 ^ 122 ∧
    x0 * v2 + y0 * u2 + x1 * v1 + y1 * u1 + x2 * v0 + y2 * u0 ≤ 6 * 2 ^ 122 ∧
    x1 * v2 + y1 * u2 + x2 * v1 + y2 * u1 ≤ 4 * 2 ^ 122 ∧
    x2 * v2 + y2 * u2 ≤ 2 * 2 ^ 122 := by
  have h1 := nat_mul_le_pow122 hx0 hv0; have h2 := nat_mul_le_pow122 hy0 hu0
  have h3 := nat_mul_le_pow122 hx0 hv1; have h4 := nat_mul_le_pow122 hy0 hu1
  have h5 := nat_mul_le_pow122 hx1 hv0; have h6 := nat_mul_le_pow122 hy1 hu0
  have h7 := nat_mul_le_pow122 hx0 hv2; have h8 := nat_mul_le_pow122 hy0 hu2
  have h9 := nat_mul_le_pow122 hx1 hv1; have h10 := nat_mul_le_pow122 hy1 hu1
  have h11 := nat_mul_le_pow122 hx2 hv0; have h12 := nat_mul_le_pow122 hy2 hu0
  have h13 := nat_mul_le_pow122 hx1 hv2; have h14 := nat_mul_le_pow122 hy1 hu2
  have h15 := nat_mul_le_pow122 hx2 hv1; have h16 := nat_mul_le_pow122 hy2 hu1
  have h17 := nat_mul_le_pow122 hx2 hv2; have h18 := nat_mul_le_pow122 hy2 hu2
  omega

/-- 3-limb schoolbook sub-multiplier `mul3`: panic-free for inputs `≤ 2^62`, exact polynomial product. -/
@[step]
theorem mul3_spec (a0 a1 a2 b0 b1 b2 : Std.U64)
    (ha0 : a0.val ≤ 2 ^ 62) (ha1 : a1.val ≤ 2 ^ 62) (ha2 : a2.val ≤ 2 ^ 62)
    (hb0 : b0.val ≤ 2 ^ 62) (hb1 : b1.val ≤ 2 ^ 62) (hb2 : b2.val ≤ 2 ^ 62) :
    mul3 a0 a1 a2 b0 b1 b2 ⦃ p =>
      (p.val[0]'(by simp)).val = a0.val * b0.val ∧
      (p.val[1]'(by simp)).val = a0.val * b1.val + a1.val * b0.val ∧
      (p.val[2]'(by simp)).val = a0.val * b2.val + a1.val * b1.val + a2.val * b0.val ∧
      (p.val[3]'(by simp)).val = a1.val * b2.val + a2.val * b1.val ∧
      (p.val[4]'(by simp)).val = a2.val * b2.val ⦄ := by
  have h128max := u128_max_eq_pow
  unfold mul3
  step as ⟨a01, ha01⟩; step as ⟨a11, ha11⟩; step as ⟨a21, ha21⟩
  step as ⟨b01, hb01⟩; step as ⟨b11, hb11⟩; step as ⟨b21, hb21⟩
  have ha01v : a01.val = a0.val := by rw [ha01, u64_cast_u128_val]
  have ha11v : a11.val = a1.val := by rw [ha11, u64_cast_u128_val]
  have ha21v : a21.val = a2.val := by rw [ha21, u64_cast_u128_val]
  have hb01v : b01.val = b0.val := by rw [hb01, u64_cast_u128_val]
  have hb11v : b11.val = b1.val := by rw [hb11, u64_cast_u128_val]
  have hb21v : b21.val = b2.val := by rw [hb21, u64_cast_u128_val]
  have hm00 : a01.val * b01.val ≤ 2 ^ 124 := by rw [ha01v, hb01v]; exact nat_mul_le_pow124 ha0 hb0
  have hm01 : a01.val * b11.val ≤ 2 ^ 124 := by rw [ha01v, hb11v]; exact nat_mul_le_pow124 ha0 hb1
  have hm10 : a11.val * b01.val ≤ 2 ^ 124 := by rw [ha11v, hb01v]; exact nat_mul_le_pow124 ha1 hb0
  have hm02 : a01.val * b21.val ≤ 2 ^ 124 := by rw [ha01v, hb21v]; exact nat_mul_le_pow124 ha0 hb2
  have hm11 : a11.val * b11.val ≤ 2 ^ 124 := by rw [ha11v, hb11v]; exact nat_mul_le_pow124 ha1 hb1
  have hm20 : a21.val * b01.val ≤ 2 ^ 124 := by rw [ha21v, hb01v]; exact nat_mul_le_pow124 ha2 hb0
  have hm12 : a11.val * b21.val ≤ 2 ^ 124 := by rw [ha11v, hb21v]; exact nat_mul_le_pow124 ha1 hb2
  have hm21 : a21.val * b11.val ≤ 2 ^ 124 := by rw [ha21v, hb11v]; exact nat_mul_le_pow124 ha2 hb1
  have hm22 : a21.val * b21.val ≤ 2 ^ 124 := by rw [ha21v, hb21v]; exact nat_mul_le_pow124 ha2 hb2
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  simp only [Std.Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ,
    hi, hi3, hi8, hi11, hi12, hi1, hi2, hi6, hi4, hi5, hi7, hi9, hi10,
    ha01v, ha11v, ha21v, hb01v, hb11v, hb21v, and_self]

private theorem u128_add_le_bound {x y a b : Nat} (hx : x ≤ a * 2 ^ 122) (hy : y ≤ b * 2 ^ 122) :
    x + y ≤ (a + b) * 2 ^ 122 := by
  have : (a + b) * 2 ^ 122 = a * 2 ^ 122 + b * 2 ^ 122 := Nat.add_mul a b (2 ^ 122)
  omega

private theorem u128_mul2_le_bound {x a : Nat} (hx : x ≤ a * 2 ^ 122) :
    2 * x ≤ (2 * a) * 2 ^ 122 := by
  have : (2 * a) * 2 ^ 122 = 2 * (a * 2 ^ 122) := Nat.mul_assoc 2 a (2 ^ 122)
  omega

private theorem pow122_mul_le_u128_max {c : Nat} (hc : c ≤ 63) :
    c * 2 ^ 122 ≤ U128.max := by
  have h128max := u128_max_eq_pow
  have h63 : 63 * 2 ^ 122 ≤ 2 ^ 128 - 1 := by decide
  have hle : c * 2 ^ 122 ≤ 63 * 2 ^ 122 := Nat.mul_le_mul_right (2 ^ 122) hc
  rw [h128max]; exact le_trans hle h63

private theorem u128_shl1_add_cps {α : Type}
    (pA pB : Std.Array Std.U128 5#usize) (kA kB : Std.Usize)
    (nA nB : Nat) (hkA : kA.val = nA) (hkB : kB.val = nB)
    (hnA : nA < 5) (hnB : nB < 5) (cA cB cOut : Nat)
    (hA : (pA.val[nA]'(by simp; omega)).val ≤ cA * 2 ^ 122)
    (hB : (pB.val[nB]'(by simp; omega)).val ≤ cB * 2 ^ 122)
    (hcOut : cA + 2 * cB = cOut) (hc : cOut ≤ 63)
    (cont : Std.U128 → Std.U128 → Std.U128 → Result α) (P : α → Prop)
    (hcont : ∀ x y t : Std.U128,
      x.val = (pA.val[nA]'(by simp; omega)).val →
      y.val = (pB.val[nB]'(by simp; omega)).val →
      t.val = x.val + 2 * y.val →
      t.val ≤ cOut * 2 ^ 122 →
      cont x y t ⦃ P ⦄) :
    (do let x ← Array.index_usize pA kA
        let y ← Array.index_usize pB kB
        let s ← y <<< 1#i32
        let t ← x + s
        cont x y t) ⦃ P ⦄ := by
  have h128sz := u128_size_eq
  have h128max := u128_max_eq_pow
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hxv : x.val = (pA.val[nA]'(by simp; omega)).val := by simp only [hx, hkA]
  have hyv : y.val = (pB.val[nB]'(by simp; omega)).val := by simp only [hy, hkB]
  have hxb : x.val ≤ cA * 2 ^ 122 := hxv ▸ hA
  have hyb : y.val ≤ cB * 2 ^ 122 := hyv ▸ hB
  have h2y : 2 * y.val ≤ (2 * cB) * 2 ^ 122 := u128_mul2_le_bound hyb
  have h2y_lt : 2 * y.val < 2 ^ 128 := by
    have h1 := pow122_mul_le_u128_max (c := 2 * cB) (by omega)
    have h2 : 2 * y.val ≤ U128.max := le_trans h2y h1
    omega
  step as ⟨s, hs, _⟩
  have hsv : s.val = 2 * y.val := by
    rw [hs, h128sz, Nat.shiftLeft_eq]
    have hpow : 2 ^ 1 = 2 := rfl
    rw [hpow, Nat.mul_comm, Nat.mod_eq_of_lt h2y_lt]
  have hsum_b : x.val + s.val ≤ cOut * 2 ^ 122 := by
    rw [hsv, ← hcOut]; exact u128_add_le_bound hxb h2y
  have hsum_max : x.val + s.val ≤ U128.max :=
    le_trans hsum_b (pow122_mul_le_u128_max hc)
  step as ⟨t, ht⟩
  exact hcont x y t hxv hyv (by rw [ht, hsv]) (by rw [ht]; exact hsum_b)

private theorem karatsuba_sub2_add_cps {α : Type}
    (p : Std.Array Std.U128 5#usize) (k : Std.Usize) (n : Nat) (hk : k.val = n) (hn : n < 5)
    (d1 d2 t : Std.U128) (diff cT cD cOut : Nat)
    (heq : (p.val[n]'(by simp; omega)).val = d1.val + d2.val + diff)
    (htB : t.val ≤ cT * 2 ^ 122) (hdB : diff ≤ cD * 2 ^ 122)
    (hcOut : cT + cD = cOut) (hc : cOut ≤ 63)
    (cont : Std.U128 → Result α) (P : α → Prop)
    (hcont : ∀ t' : Std.U128, t'.val = t.val + diff → t'.val ≤ cOut * 2 ^ 122 → cont t' ⦃ P ⦄) :
    (do let x ← Array.index_usize p k
        let y ← x - d1
        let z ← y - d2
        let t' ← t + z
        cont t') ⦃ P ⦄ := by
  step as ⟨x, hx⟩
  have hxv : x.val = d1.val + d2.val + diff := by simp only [hx, hk]; exact heq
  step as ⟨y, hy⟩
  have hyv : y.val = d2.val + diff := by omega
  step as ⟨z, hz⟩
  have hzv : z.val = diff := by omega
  have hsum_b : t.val + z.val ≤ cOut * 2 ^ 122 := by
    rw [hzv, ← hcOut]; exact u128_add_le_bound htB hdB
  have hsum_max : t.val + z.val ≤ U128.max := le_trans hsum_b (pow122_mul_le_u128_max hc)
  step as ⟨t', ht'⟩
  exact hcont t' (by rw [ht', hzv]) (by rw [ht']; exact hsum_b)

private theorem karatsuba_sub2_shl1_add_cps {α : Type}
    (p : Std.Array Std.U128 5#usize) (k : Std.Usize) (n : Nat) (hk : k.val = n) (hn : n < 5)
    (d1 d2 t : Std.U128) (diff cT cD cOut : Nat)
    (heq : (p.val[n]'(by simp; omega)).val = d1.val + d2.val + diff)
    (htB : t.val ≤ cT * 2 ^ 122) (hdB : diff ≤ cD * 2 ^ 122)
    (hcOut : cT + 2 * cD = cOut) (hc : cOut ≤ 63)
    (cont : Std.U128 → Result α) (P : α → Prop)
    (hcont : ∀ t' : Std.U128, t'.val = t.val + 2 * diff → t'.val ≤ cOut * 2 ^ 122 → cont t' ⦃ P ⦄) :
    (do let x ← Array.index_usize p k
        let y ← x - d1
        let z ← y - d2
        let s ← z <<< 1#i32
        let t' ← t + s
        cont t') ⦃ P ⦄ := by
  have h128sz := u128_size_eq
  have h128max := u128_max_eq_pow
  step as ⟨x, hx⟩
  have hxv : x.val = d1.val + d2.val + diff := by simp only [hx, hk]; exact heq
  step as ⟨y, hy⟩
  have hyv : y.val = d2.val + diff := by omega
  step as ⟨z, hz⟩
  have hzv : z.val = diff := by omega
  have h2z : 2 * z.val ≤ (2 * cD) * 2 ^ 122 := by rw [hzv]; exact u128_mul2_le_bound hdB
  have h2z_lt : 2 * z.val < 2 ^ 128 := by
    have h1 := pow122_mul_le_u128_max (c := 2 * cD) (by omega)
    have h2 : 2 * z.val ≤ U128.max := le_trans h2z h1
    omega
  step as ⟨s, hs, _⟩
  have hsv : s.val = 2 * diff := by
    rw [hs, h128sz, Nat.shiftLeft_eq]
    have hpow : 2 ^ 1 = 2 := rfl
    rw [hpow, Nat.mul_comm, Nat.mod_eq_of_lt h2z_lt, hzv]
  have hsum_b : t.val + s.val ≤ cOut * 2 ^ 122 := by
    rw [hsv, ← hcOut]; exact u128_add_le_bound htB (u128_mul2_le_bound hdB)
  have hsum_max : t.val + s.val ≤ U128.max := le_trans hsum_b (pow122_mul_le_u128_max hc)
  step as ⟨t', ht'⟩
  exact hcont t' (by rw [ht', hsv]) (by rw [ht']; exact hsum_b)

private theorem fe_mul_carry_tail_spec
    (t02 t12 t21 t32 t42 t5 t62 t72 t81 : Std.U128)
    (hb0 : t02.val ≤ 17 * 2 ^ 122) (hb1 : t12.val ≤ 16 * 2 ^ 122) (hb2 : t21.val ≤ 15 * 2 ^ 122)
    (hb3 : t32.val ≤ 14 * 2 ^ 122) (hb4 : t42.val ≤ 13 * 2 ^ 122) (hb5 : t5.val ≤ 12 * 2 ^ 122)
    (hb6 : t62.val ≤ 11 * 2 ^ 122) (hb7 : t72.val ≤ 10 * 2 ^ 122) (hb8 : t81.val ≤ 9 * 2 ^ 122) :
    (do
      let i107 ← lift (t81 &&& field.MASK57_128)
      let r8_init ← lift (UScalar.cast .U64 i107)
      let c ← t81 >>> 57#i32
      let t03 ← t02 + c
      let i108 ← lift (UScalar.cast .U64 t03)
      let r0 ← lift (i108 &&& field.MASK58)
      let c1 ← t03 >>> 58#i32
      let t13 ← t12 + c1
      let i109 ← lift (UScalar.cast .U64 t13)
      let r1 ← lift (i109 &&& field.MASK58)
      let c2 ← t13 >>> 58#i32
      let t22 ← t21 + c2
      let i110 ← lift (UScalar.cast .U64 t22)
      let r2 ← lift (i110 &&& field.MASK58)
      let c3 ← t22 >>> 58#i32
      let t33 ← t32 + c3
      let i111 ← lift (UScalar.cast .U64 t33)
      let r3 ← lift (i111 &&& field.MASK58)
      let c4 ← t33 >>> 58#i32
      let t43 ← t42 + c4
      let i112 ← lift (UScalar.cast .U64 t43)
      let r4 ← lift (i112 &&& field.MASK58)
      let c5 ← t43 >>> 58#i32
      let t51 ← t5 + c5
      let i113 ← lift (UScalar.cast .U64 t51)
      let r5 ← lift (i113 &&& field.MASK58)
      let c6 ← t51 >>> 58#i32
      let t63 ← t62 + c6
      let i114 ← lift (UScalar.cast .U64 t63)
      let r6 ← lift (i114 &&& field.MASK58)
      let c7 ← t63 >>> 58#i32
      let t73 ← t72 + c7
      let i115 ← lift (UScalar.cast .U64 t73)
      let r7 ← lift (i115 &&& field.MASK58)
      let c8 ← t73 >>> 58#i32
      let i116 ← lift (UScalar.cast .U128 r8_init)
      let t8_final ← i116 + c8
      let i117 ← lift (UScalar.cast .U64 t8_final)
      let r8 ← lift (i117 &&& field.MASK57)
      let i118 ← t8_final >>> 57#i32
      let c8_2 ← lift (UScalar.cast .U64 i118)
      let s0 ← r0 + c8_2
      let out0 ← lift (s0 &&& field.MASK58)
      let i119 ← s0 >>> 58#i32
      let out1 ← r1 + i119
      ok ({ limbs := (Array.make 9#usize [ out0, out1, r2, r3, r4, r5, r6, r7, r8 ]) } : Fe)) ⦃ r =>
        FeWeak r ∧
        feToNat r % p521 =
          limbs58ToNat [t02.val, t12.val, t21.val, t32.val, t42.val, t5.val, t62.val, t72.val, t81.val] % p521 ⦄ := by
  have h128max := u128_max_eq_pow
  have h64max := u64_max_eq_pow
  step as ⟨i107, hi107, _⟩; rw [u128_and_mask57_val] at hi107
  step as ⟨r8_init, hr8_init⟩
  have hr8_init' : r8_init.val = t81.val % 2 ^ 57 := by
    rw [hr8_init, u128_cast_u64_val, hi107, Nat.mod_eq_of_lt (by omega)]
  have hbr8i : r8_init.val < 2 ^ 57 := by omega
  step as ⟨c, hc, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc
  have hbc : c.val ≤ 2 ^ 69 := by omega
  step as ⟨t03, ht03⟩
  step as ⟨i108, hi108⟩; step as ⟨r0, hr0, _⟩
  have hr0' : r0.val = t03.val % 2 ^ 58 := by rw [hr0, hi108, u128_cast_u64_and_mask58_val]
  have hbr0 : r0.val < 2 ^ 58 := by omega
  step as ⟨c1, hc1, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc1
  have hbc1 : c1.val ≤ 2 ^ 69 := by omega
  step as ⟨t13, ht13⟩
  step as ⟨i109, hi109⟩; step as ⟨r1, hr1, _⟩
  have hr1' : r1.val = t13.val % 2 ^ 58 := by rw [hr1, hi109, u128_cast_u64_and_mask58_val]
  have hbr1 : r1.val < 2 ^ 58 := by omega
  step as ⟨c2, hc2, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc2
  have hbc2 : c2.val ≤ 2 ^ 69 := by omega
  step as ⟨t22, ht22⟩
  step as ⟨i110, hi110⟩; step as ⟨r2, hr2, _⟩
  have hr2' : r2.val = t22.val % 2 ^ 58 := by rw [hr2, hi110, u128_cast_u64_and_mask58_val]
  have hbr2 : r2.val < 2 ^ 58 := by omega
  step as ⟨c3, hc3, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc3
  have hbc3 : c3.val ≤ 2 ^ 69 := by omega
  step as ⟨t33, ht33⟩
  step as ⟨i111, hi111⟩; step as ⟨r3, hr3, _⟩
  have hr3' : r3.val = t33.val % 2 ^ 58 := by rw [hr3, hi111, u128_cast_u64_and_mask58_val]
  have hbr3 : r3.val < 2 ^ 58 := by omega
  step as ⟨c4, hc4, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc4
  have hbc4 : c4.val ≤ 2 ^ 69 := by omega
  step as ⟨t43, ht43⟩
  step as ⟨i112, hi112⟩; step as ⟨r4, hr4, _⟩
  have hr4' : r4.val = t43.val % 2 ^ 58 := by rw [hr4, hi112, u128_cast_u64_and_mask58_val]
  have hbr4 : r4.val < 2 ^ 58 := by omega
  step as ⟨c5, hc5, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc5
  have hbc5 : c5.val ≤ 2 ^ 69 := by omega
  step as ⟨t51, ht51⟩
  step as ⟨i113, hi113⟩; step as ⟨r5, hr5, _⟩
  have hr5' : r5.val = t51.val % 2 ^ 58 := by rw [hr5, hi113, u128_cast_u64_and_mask58_val]
  have hbr5 : r5.val < 2 ^ 58 := by omega
  step as ⟨c6, hc6, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc6
  have hbc6 : c6.val ≤ 2 ^ 69 := by omega
  step as ⟨t63, ht63⟩
  step as ⟨i114, hi114⟩; step as ⟨r6, hr6, _⟩
  have hr6' : r6.val = t63.val % 2 ^ 58 := by rw [hr6, hi114, u128_cast_u64_and_mask58_val]
  have hbr6 : r6.val < 2 ^ 58 := by omega
  step as ⟨c7, hc7, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc7
  have hbc7 : c7.val ≤ 2 ^ 69 := by omega
  step as ⟨t73, ht73⟩
  step as ⟨i115, hi115⟩; step as ⟨r7, hr7, _⟩
  have hr7' : r7.val = t73.val % 2 ^ 58 := by rw [hr7, hi115, u128_cast_u64_and_mask58_val]
  have hbr7 : r7.val < 2 ^ 58 := by omega
  step as ⟨c8, hc8, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc8
  have hbc8 : c8.val ≤ 2 ^ 69 := by omega
  step as ⟨i116, hi116⟩
  have hi116v : i116.val = r8_init.val := by rw [hi116, u64_cast_u128_val]
  step as ⟨t8_final, ht8_final⟩
  have ht8f_eq : t8_final.val = r8_init.val + c8.val := by rw [ht8_final, hi116v]
  have hbt8f : t8_final.val < 2 ^ 70 := by omega
  step as ⟨i117, hi117⟩; step as ⟨r8, hr8, _⟩
  have hr8' : r8.val = t8_final.val % 2 ^ 57 := by rw [hr8, hi117, u128_cast_u64_and_mask57_val]
  have hbr8 : r8.val < 2 ^ 57 := by omega
  step as ⟨i118, hi118, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi118
  step as ⟨c8_2, hc8_2⟩
  have hc8_2' : c8_2.val = t8_final.val / 2 ^ 57 := by
    rw [hc8_2, u128_cast_u64_val, hi118, Nat.mod_eq_of_lt (by omega)]
  have hbc82 : c8_2.val < 2 ^ 13 := by omega
  step as ⟨s0, hs0⟩
  step as ⟨out0, hout0, _⟩; rw [u64_and_mask58_val] at hout0
  have hbout0 : out0.val < 2 ^ 58 := by omega
  step as ⟨i119, hi119, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi119
  have hbi119 : i119.val ≤ 1 := by omega
  step as ⟨out1, hout1⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Std.Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ]
      omega
  · rw [feToNat_mk]
    exact carry_fold_from_eqs hc hr8_init' ht03 hr0' hc1 ht13 hr1' hc2 ht22 hr2' hc3 ht33 hr3' hc4
      ht43 hr4' hc5 ht51 hr5' hc6 ht63 hr6' hc7 ht73 hr7' hc8 ht8f_eq hr8' hc8_2' hs0 hout0 hi119 hout1

/-- Field multiplication `fe_mul` (3×3 Karatsuba + Mersenne fold):
    panic-free for `FeBound 8 a`, `FeBound 8 b`, returns weak-reduced `Fe` matching `NistP521.fmul p521`. -/
@[step]
theorem fe_mul_spec (a b : Fe) (ha : FeBound 8 a) (hb : FeBound 8 b) :
    fe_mul a b ⦃ r =>
      FeWeak r ∧ feToNat r % p521 = fmul p521 (feToNat a) (feToNat b) ⦄ := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  have h128sz := u128_size_eq
  have h64max := u64_max_eq_pow
  unfold fe_mul
  -- Read limbs & compute p0, p1, p2
  step as ⟨i, hi⟩; have hbi : i.val ≤ 8 * 2 ^ 58 := hi ▸ ha0
  step as ⟨i1, hi1⟩; have hbi1 : i1.val ≤ 8 * 2 ^ 58 := hi1 ▸ ha1
  step as ⟨i2, hi2⟩; have hbi2 : i2.val ≤ 8 * 2 ^ 58 := hi2 ▸ ha2
  step as ⟨i3, hi3⟩; have hbi3 : i3.val ≤ 8 * 2 ^ 58 := hi3 ▸ hb0
  step as ⟨i4, hi4⟩; have hbi4 : i4.val ≤ 8 * 2 ^ 58 := hi4 ▸ hb1
  step as ⟨i5, hi5⟩; have hbi5 : i5.val ≤ 8 * 2 ^ 58 := hi5 ▸ hb2
  step as ⟨p0, hp0_0, hp0_1, hp0_2, hp0_3, hp0_4⟩
  step as ⟨i6, hi6⟩; have hbi6 : i6.val ≤ 8 * 2 ^ 58 := hi6 ▸ ha3
  step as ⟨i7, hi7⟩; have hbi7 : i7.val ≤ 8 * 2 ^ 58 := hi7 ▸ ha4
  step as ⟨i8, hi8⟩; have hbi8 : i8.val ≤ 8 * 2 ^ 58 := hi8 ▸ ha5
  step as ⟨i9, hi9⟩; have hbi9 : i9.val ≤ 8 * 2 ^ 58 := hi9 ▸ hb3
  step as ⟨i10, hi10⟩; have hbi10 : i10.val ≤ 8 * 2 ^ 58 := hi10 ▸ hb4
  step as ⟨i11, hi11⟩; have hbi11 : i11.val ≤ 8 * 2 ^ 58 := hi11 ▸ hb5
  step as ⟨p1, hp1_0, hp1_1, hp1_2, hp1_3, hp1_4⟩
  step as ⟨i12, hi12⟩; have hbi12 : i12.val ≤ 8 * 2 ^ 58 := hi12 ▸ ha6
  step as ⟨i13, hi13⟩; have hbi13 : i13.val ≤ 8 * 2 ^ 58 := hi13 ▸ ha7
  step as ⟨i14, hi14⟩; have hbi14 : i14.val ≤ 8 * 2 ^ 58 := by rw [hi14]; omega
  step as ⟨i15, hi15⟩; have hbi15 : i15.val ≤ 8 * 2 ^ 58 := hi15 ▸ hb6
  step as ⟨i16, hi16⟩; have hbi16 : i16.val ≤ 8 * 2 ^ 58 := hi16 ▸ hb7
  step as ⟨i17, hi17⟩; have hbi17 : i17.val ≤ 8 * 2 ^ 58 := by rw [hi17]; omega
  step as ⟨p2, hp2_0, hp2_1, hp2_2, hp2_3, hp2_4⟩
  -- Bounds on p0, p1, p2 entries (1 * 2^122, 2 * 2^122, 3 * 2^122)
  have hp0b0 : (p0.val[0]'(by simp)).val ≤ 1 * 2 ^ 122 := by rw [hp0_0, Nat.one_mul]; exact nat_mul_le_pow122 hbi hbi3
  have hp0b1 : (p0.val[1]'(by simp)).val ≤ 2 * 2 ^ 122 := by
    rw [hp0_1]; exact u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi hbi4) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi1 hbi3)
  have hp0b2 : (p0.val[2]'(by simp)).val ≤ 3 * 2 ^ 122 := by
    rw [hp0_2]; exact u128_add_le_bound (a := 2) (b := 1)
      (u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi hbi5) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi1 hbi4))
      (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi2 hbi3)
  have hp0b3 : (p0.val[3]'(by simp)).val ≤ 2 * 2 ^ 122 := by
    rw [hp0_3]; exact u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi1 hbi5) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi2 hbi4)
  have hp0b4 : (p0.val[4]'(by simp)).val ≤ 1 * 2 ^ 122 := by rw [hp0_4, Nat.one_mul]; exact nat_mul_le_pow122 hbi2 hbi5
  have hp1b0 : (p1.val[0]'(by simp)).val ≤ 1 * 2 ^ 122 := by rw [hp1_0, Nat.one_mul]; exact nat_mul_le_pow122 hbi6 hbi9
  have hp1b1 : (p1.val[1]'(by simp)).val ≤ 2 * 2 ^ 122 := by
    rw [hp1_1]; exact u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi6 hbi10) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi7 hbi9)
  have hp1b2 : (p1.val[2]'(by simp)).val ≤ 3 * 2 ^ 122 := by
    rw [hp1_2]; exact u128_add_le_bound (a := 2) (b := 1)
      (u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi6 hbi11) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi7 hbi10))
      (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi8 hbi9)
  have hp1b3 : (p1.val[3]'(by simp)).val ≤ 2 * 2 ^ 122 := by
    rw [hp1_3]; exact u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi7 hbi11) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi8 hbi10)
  have hp1b4 : (p1.val[4]'(by simp)).val ≤ 1 * 2 ^ 122 := by rw [hp1_4, Nat.one_mul]; exact nat_mul_le_pow122 hbi8 hbi11
  have hp2b0 : (p2.val[0]'(by simp)).val ≤ 1 * 2 ^ 122 := by rw [hp2_0, Nat.one_mul]; exact nat_mul_le_pow122 hbi12 hbi15
  have hp2b1 : (p2.val[1]'(by simp)).val ≤ 2 * 2 ^ 122 := by
    rw [hp2_1]; exact u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi12 hbi16) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi13 hbi15)
  have hp2b2 : (p2.val[2]'(by simp)).val ≤ 3 * 2 ^ 122 := by
    rw [hp2_2]; exact u128_add_le_bound (a := 2) (b := 1)
      (u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi12 hbi17) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi13 hbi16))
      (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi14 hbi15)
  have hp2b3 : (p2.val[3]'(by simp)).val ≤ 2 * 2 ^ 122 := by
    rw [hp2_3]; exact u128_add_le_bound (a := 1) (b := 1) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi13 hbi17) (by rw [Nat.one_mul]; exact nat_mul_le_pow122 hbi14 hbi16)
  have hp2b4 : (p2.val[4]'(by simp)).val ≤ 1 * 2 ^ 122 := by rw [hp2_4, Nat.one_mul]; exact nat_mul_le_pow122 hbi14 hbi17
  -- Initial t0..t8 assembly via O(1) CPS helpers
  refine u128_shl1_add_cps p0 p1 0#usize 3#usize 0 3 rfl rfl (by decide) (by decide) 1 2 5 hp0b0 hp1b3 rfl (by decide) _ _ fun i18 i19 t0 hi18 hi19 ht0 hbt0 => ?_
  refine u128_shl1_add_cps p0 p1 1#usize 4#usize 1 4 rfl rfl (by decide) (by decide) 2 1 4 hp0b1 hp1b4 rfl (by decide) _ _ fun i21 i22 t1 hi21 hi22 ht1 hbt1 => ?_
  step as ⟨t2, ht2⟩; have hbt2 : t2.val ≤ 3 * 2 ^ 122 := ht2 ▸ hp0b2
  refine u128_shl1_add_cps p0 p2 3#usize 0#usize 3 0 rfl rfl (by decide) (by decide) 2 1 4 hp0b3 hp2b0 rfl (by decide) _ _ fun i24 i25 t3 hi24 hi25 ht3 hbt3 => ?_
  refine u128_shl1_add_cps p0 p2 4#usize 1#usize 4 1 rfl rfl (by decide) (by decide) 1 2 5 hp0b4 hp2b1 rfl (by decide) _ _ fun i27 i28 t4 hi27 hi28 ht4 hbt4 => ?_
  step as ⟨i30, hi30⟩; have hbi30 : i30.val ≤ 3 * 2 ^ 122 := hi30 ▸ hp2b2
  step as ⟨t5_init, ht5_init, _⟩
  have h2i30_b : 2 * i30.val ≤ 6 * 2 ^ 122 := by
    have h23 : 2 * 3 = 6 := rfl
    rw [← h23]; exact u128_mul2_le_bound hbi30
  have h2i30_lt : 2 * i30.val < 2 ^ 128 := by
    have h2 : 2 * i30.val ≤ U128.max := le_trans h2i30_b (pow122_mul_le_u128_max (c := 6) (by decide))
    have h128max := u128_max_eq_pow; omega
  have ht5_init' : t5_init.val = 2 * i30.val := by
    rw [ht5_init, h128sz, Nat.shiftLeft_eq]
    have hpow : 2 ^ 1 = 2 := rfl
    rw [hpow, Nat.mul_comm, Nat.mod_eq_of_lt h2i30_lt]
  have hbt5i : t5_init.val ≤ 6 * 2 ^ 122 := by rw [ht5_init']; exact h2i30_b
  refine u128_shl1_add_cps p1 p2 0#usize 3#usize 0 3 rfl rfl (by decide) (by decide) 1 2 5 hp1b0 hp2b3 rfl (by decide) _ _ fun i31 i32 t6 hi31 hi32 ht6 hbt6 => ?_
  refine u128_shl1_add_cps p1 p2 1#usize 4#usize 1 4 rfl rfl (by decide) (by decide) 2 1 4 hp1b1 hp2b4 rfl (by decide) _ _ fun i34 i35 t7 hi34 hi35 ht7 hbt7 => ?_
  step as ⟨t8, ht8⟩; have hbt8 : t8.val ≤ 3 * 2 ^ 122 := ht8 ▸ hp1b2
  clear ht5_init h2i30_b h2i30_lt hbi30
    hp0b0 hp0b1 hp0b2 hp0b3 hp0b4 hp1b0 hp1b1 hp1b2 hp1b3 hp1b4 hp2b0 hp2b1 hp2b2 hp2b3 hp2b4
  -- Karatsuba cross block p01
  step as ⟨i37, hi37⟩; step as ⟨i38, hi38⟩; step as ⟨i39, hi39⟩
  step as ⟨i40, hi40⟩; step as ⟨i41, hi41⟩; step as ⟨i42, hi42⟩
  step as ⟨p01, hp01_0, hp01_1, hp01_2, hp01_3, hp01_4⟩
  have ⟨hk01_0, hk01_1, hk01_2, hk01_3, hk01_4⟩ :=
    karatsuba3_cross i.val i1.val i2.val i6.val i7.val i8.val i3.val i4.val i5.val i9.val i10.val i11.val
  have ⟨hb01_0, hb01_1, hb01_2, hb01_3, hb01_4⟩ :=
    karatsuba3_cross_bounds hbi hbi1 hbi2 hbi6 hbi7 hbi8 hbi3 hbi4 hbi5 hbi9 hbi10 hbi11
  have h01_0 : (p01.val[0]'(by simp)).val = i18.val + i31.val + (i.val * i9.val + i6.val * i3.val) := by
    rw [hp01_0, hi37, hi40, hk01_0, ← hp0_0, ← hp1_0, ← hi18, ← hi31]
  have h01_1 : (p01.val[1]'(by simp)).val = i21.val + i34.val + (i.val * i10.val + i6.val * i4.val + i1.val * i9.val + i7.val * i3.val) := by
    rw [hp01_1, hi37, hi41, hi38, hi40, hk01_1, ← hp0_1, ← hp1_1, ← hi21, ← hi34]
  have h01_2 : (p01.val[2]'(by simp)).val = t2.val + t8.val + (i.val * i11.val + i6.val * i5.val + i1.val * i10.val + i7.val * i4.val + i2.val * i9.val + i8.val * i3.val) := by
    rw [hp01_2, hi37, hi42, hi38, hi41, hi39, hi40, hk01_2, ← hp0_2, ← hp1_2, ht2, ht8]
  have h01_3 : (p01.val[3]'(by simp)).val = i24.val + i19.val + (i1.val * i11.val + i7.val * i5.val + i2.val * i10.val + i8.val * i4.val) := by
    rw [hp01_3, hi38, hi42, hi39, hi41, hk01_3, ← hp0_3, ← hp1_3, ← hi24, ← hi19]
  have h01_4 : (p01.val[4]'(by simp)).val = i27.val + i22.val + (i2.val * i11.val + i8.val * i5.val) := by
    rw [hp01_4, hi39, hi42, hk01_4, ← hp0_4, ← hp1_4, ← hi27, ← hi22]
  clear hi37 hi38 hi39 hi40 hi41 hi42 hp01_0 hp01_1 hp01_2 hp01_3 hp01_4 hk01_0 hk01_1 hk01_2 hk01_3 hk01_4
  refine karatsuba_sub2_add_cps p01 0#usize 0 rfl (by decide) i18 i31 t3 _ 4 2 6 h01_0 hbt3 hb01_0 rfl (by decide) _ _ fun t31 ht31 hbt31 => ?_
  refine karatsuba_sub2_add_cps p01 1#usize 1 rfl (by decide) i21 i34 t4 _ 5 4 9 h01_1 hbt4 hb01_1 rfl (by decide) _ _ fun t41 ht41 hbt41 => ?_
  refine karatsuba_sub2_add_cps p01 2#usize 2 rfl (by decide) t2 t8 t5_init _ 6 6 12 h01_2 hbt5i hb01_2 rfl (by decide) _ _ fun t5 ht5 hbt5 => ?_
  refine karatsuba_sub2_add_cps p01 3#usize 3 rfl (by decide) i24 i19 t6 _ 5 4 9 h01_3 hbt6 hb01_3 rfl (by decide) _ _ fun t61 ht61 hbt61 => ?_
  refine karatsuba_sub2_add_cps p01 4#usize 4 rfl (by decide) i27 i22 t7 _ 4 2 6 h01_4 hbt7 hb01_4 rfl (by decide) _ _ fun t71 ht71 hbt71 => ?_
  clear h01_0 h01_1 h01_2 h01_3 h01_4 hb01_0 hb01_1 hb01_2 hb01_3 hb01_4
  -- Karatsuba cross block p02
  step as ⟨i58, hi58⟩; step as ⟨i59, hi59⟩; step as ⟨i60, hi60⟩
  step as ⟨i61, hi61⟩; step as ⟨i62, hi62⟩; step as ⟨i63, hi63⟩
  step as ⟨p02, hp02_0, hp02_1, hp02_2, hp02_3, hp02_4⟩
  have ⟨hk02_0, hk02_1, hk02_2, hk02_3, hk02_4⟩ :=
    karatsuba3_cross i.val i1.val i2.val i12.val i13.val i14.val i3.val i4.val i5.val i15.val i16.val i17.val
  have ⟨hb02_0, hb02_1, hb02_2, hb02_3, hb02_4⟩ :=
    karatsuba3_cross_bounds hbi hbi1 hbi2 hbi12 hbi13 hbi14 hbi3 hbi4 hbi5 hbi15 hbi16 hbi17
  have h02_0 : (p02.val[0]'(by simp)).val = i18.val + i25.val + (i.val * i15.val + i12.val * i3.val) := by
    rw [hp02_0, hi58, hi61, hk02_0, ← hp0_0, ← hp2_0, ← hi18, ← hi25]
  have h02_1 : (p02.val[1]'(by simp)).val = i21.val + i28.val + (i.val * i16.val + i12.val * i4.val + i1.val * i15.val + i13.val * i3.val) := by
    rw [hp02_1, hi58, hi62, hi59, hi61, hk02_1, ← hp0_1, ← hp2_1, ← hi21, ← hi28]
  have h02_2 : (p02.val[2]'(by simp)).val = t2.val + i30.val + (i.val * i17.val + i12.val * i5.val + i1.val * i16.val + i13.val * i4.val + i2.val * i15.val + i14.val * i3.val) := by
    rw [hp02_2, hi58, hi63, hi59, hi62, hi60, hi61, hk02_2, ← hp0_2, ← hp2_2, ht2, hi30]
  have h02_3 : (p02.val[3]'(by simp)).val = i24.val + i32.val + (i1.val * i17.val + i13.val * i5.val + i2.val * i16.val + i14.val * i4.val) := by
    rw [hp02_3, hi59, hi63, hi60, hi62, hk02_3, ← hp0_3, ← hp2_3, ← hi24, ← hi32]
  have h02_4 : (p02.val[4]'(by simp)).val = i27.val + i35.val + (i2.val * i17.val + i14.val * i5.val) := by
    rw [hp02_4, hi60, hi63, hk02_4, ← hp0_4, ← hp2_4, ← hi27, ← hi35]
  clear hi58 hi59 hi60 hi61 hi62 hi63 hp02_0 hp02_1 hp02_2 hp02_3 hp02_4 hk02_0 hk02_1 hk02_2 hk02_3 hk02_4
  refine karatsuba_sub2_add_cps p02 0#usize 0 rfl (by decide) i18 i25 t61 _ 9 2 11 h02_0 hbt61 hb02_0 rfl (by decide) _ _ fun t62 ht62 hbt62 => ?_
  refine karatsuba_sub2_add_cps p02 1#usize 1 rfl (by decide) i21 i28 t71 _ 6 4 10 h02_1 hbt71 hb02_1 rfl (by decide) _ _ fun t72 ht72 hbt72 => ?_
  refine karatsuba_sub2_add_cps p02 2#usize 2 rfl (by decide) t2 i30 t8 _ 3 6 9 h02_2 hbt8 hb02_2 rfl (by decide) _ _ fun t81 ht81 hbt81 => ?_
  refine karatsuba_sub2_shl1_add_cps p02 3#usize 3 rfl (by decide) i24 i32 t0 _ 5 4 13 h02_3 hbt0 hb02_3 rfl (by decide) _ _ fun t01 ht01 hbt01 => ?_
  refine karatsuba_sub2_shl1_add_cps p02 4#usize 4 rfl (by decide) i27 i35 t1 _ 4 2 8 h02_4 hbt1 hb02_4 rfl (by decide) _ _ fun t11 ht11 hbt11 => ?_
  clear h02_0 h02_1 h02_2 h02_3 h02_4 hb02_0 hb02_1 hb02_2 hb02_3 hb02_4
  -- Karatsuba cross block p12
  step as ⟨i81, hi81⟩; step as ⟨i82, hi82⟩; step as ⟨i83, hi83⟩
  step as ⟨i84, hi84⟩; step as ⟨i85, hi85⟩; step as ⟨i86, hi86⟩
  step as ⟨p12, hp12_0, hp12_1, hp12_2, hp12_3, hp12_4⟩
  have ⟨hk12_0, hk12_1, hk12_2, hk12_3, hk12_4⟩ :=
    karatsuba3_cross i6.val i7.val i8.val i12.val i13.val i14.val i9.val i10.val i11.val i15.val i16.val i17.val
  have ⟨hb12_0, hb12_1, hb12_2, hb12_3, hb12_4⟩ :=
    karatsuba3_cross_bounds hbi6 hbi7 hbi8 hbi12 hbi13 hbi14 hbi9 hbi10 hbi11 hbi15 hbi16 hbi17
  have h12_0 : (p12.val[0]'(by simp)).val = i31.val + i25.val + (i6.val * i15.val + i12.val * i9.val) := by
    rw [hp12_0, hi81, hi84, hk12_0, ← hp1_0, ← hp2_0, ← hi31, ← hi25]
  have h12_1 : (p12.val[1]'(by simp)).val = i34.val + i28.val + (i6.val * i16.val + i12.val * i10.val + i7.val * i15.val + i13.val * i9.val) := by
    rw [hp12_1, hi81, hi85, hi82, hi84, hk12_1, ← hp1_1, ← hp2_1, ← hi34, ← hi28]
  have h12_2 : (p12.val[2]'(by simp)).val = t8.val + i30.val + (i6.val * i17.val + i12.val * i11.val + i7.val * i16.val + i13.val * i10.val + i8.val * i15.val + i14.val * i9.val) := by
    rw [hp12_2, hi81, hi86, hi82, hi85, hi83, hi84, hk12_2, ← hp1_2, ← hp2_2, ht8, hi30]
  have h12_3 : (p12.val[3]'(by simp)).val = i19.val + i32.val + (i7.val * i17.val + i13.val * i11.val + i8.val * i16.val + i14.val * i10.val) := by
    rw [hp12_3, hi82, hi86, hi83, hi85, hk12_3, ← hp1_3, ← hp2_3, ← hi19, ← hi32]
  have h12_4 : (p12.val[4]'(by simp)).val = i22.val + i35.val + (i8.val * i17.val + i14.val * i11.val) := by
    rw [hp12_4, hi83, hi86, hk12_4, ← hp1_4, ← hp2_4, ← hi22, ← hi35]
  clear hi81 hi82 hi83 hi84 hi85 hi86 hp12_0 hp12_1 hp12_2 hp12_3 hp12_4 hk12_0 hk12_1 hk12_2 hk12_3 hk12_4
  refine karatsuba_sub2_shl1_add_cps p12 0#usize 0 rfl (by decide) i31 i25 t01 _ 13 2 17 h12_0 hbt01 hb12_0 rfl (by decide) _ _ fun t02 ht02 hbt02 => ?_
  refine karatsuba_sub2_shl1_add_cps p12 1#usize 1 rfl (by decide) i34 i28 t11 _ 8 4 16 h12_1 hbt11 hb12_1 rfl (by decide) _ _ fun t12 ht12 hbt12 => ?_
  refine karatsuba_sub2_shl1_add_cps p12 2#usize 2 rfl (by decide) t8 i30 t2 _ 3 6 15 h12_2 hbt2 hb12_2 rfl (by decide) _ _ fun t21 ht21 hbt21 => ?_
  refine karatsuba_sub2_shl1_add_cps p12 3#usize 3 rfl (by decide) i19 i32 t31 _ 6 4 14 h12_3 hbt31 hb12_3 rfl (by decide) _ _ fun t32 ht32 hbt32 => ?_
  refine karatsuba_sub2_shl1_add_cps p12 4#usize 4 rfl (by decide) i22 i35 t41 _ 9 2 13 h12_4 hbt41 hb12_4 rfl (by decide) _ _ fun t42 ht42 hbt42 => ?_
  clear h12_0 h12_1 h12_2 h12_3 h12_4 hb12_0 hb12_1 hb12_2 hb12_3 hb12_4
  -- Exact schoolbook equality for t02..t81 via O(1) `rw` + `ring`!
  have hsb :
      limbs58ToNat [t02.val, t12.val, t21.val, t32.val, t42.val, t5.val, t62.val, t72.val, t81.val] % p521 =
        (feToNat a * feToNat b) % p521 := by
    rw [feToNat_eq a, feToNat_eq b]
    have hfold := schoolbook_fold_p521
      i.val i1.val i2.val i6.val i7.val i8.val i12.val i13.val i14.val
      i3.val i4.val i5.val i9.val i10.val i11.val i15.val i16.val i17.val
    dsimp only at hfold
    have he0 : t02.val = i.val * i3.val + 2 * (i1.val * i17.val + i2.val * i16.val + i6.val * i15.val + i7.val * i11.val + i8.val * i10.val + i12.val * i9.val + i13.val * i5.val + i14.val * i4.val) := by
      rw [ht02, ht01, ht0, hi18, hi19, hp0_0, hp1_3]; ring
    have he1 : t12.val = i.val * i4.val + i1.val * i3.val + 2 * (i2.val * i17.val + i6.val * i16.val + i7.val * i15.val + i8.val * i11.val + i12.val * i10.val + i13.val * i9.val + i14.val * i5.val) := by
      rw [ht12, ht11, ht1, hi21, hi22, hp0_1, hp1_4]; ring
    have he2 : t21.val = i.val * i5.val + i1.val * i4.val + i2.val * i3.val + 2 * (i6.val * i17.val + i7.val * i16.val + i8.val * i15.val + i12.val * i11.val + i13.val * i10.val + i14.val * i9.val) := by
      rw [ht21, ht2, hp0_2]; ring
    have he3 : t32.val = i.val * i9.val + i1.val * i5.val + i2.val * i4.val + i6.val * i3.val + 2 * (i7.val * i17.val + i8.val * i16.val + i12.val * i15.val + i13.val * i11.val + i14.val * i10.val) := by
      rw [ht32, ht31, ht3, hi24, hi25, hp0_3, hp2_0]; ring
    have he4 : t42.val = i.val * i10.val + i1.val * i9.val + i2.val * i5.val + i6.val * i4.val + i7.val * i3.val + 2 * (i8.val * i17.val + i12.val * i16.val + i13.val * i15.val + i14.val * i11.val) := by
      rw [ht42, ht41, ht4, hi27, hi28, hp0_4, hp2_1]; ring
    have he5 : t5.val = i.val * i11.val + i1.val * i10.val + i2.val * i9.val + i6.val * i5.val + i7.val * i4.val + i8.val * i3.val + 2 * (i12.val * i17.val + i13.val * i16.val + i14.val * i15.val) := by
      rw [ht5, ht5_init', hi30, hp2_2]; ring
    have he6 : t62.val = i.val * i15.val + i1.val * i11.val + i2.val * i10.val + i6.val * i9.val + i7.val * i5.val + i8.val * i4.val + i12.val * i3.val + 2 * (i13.val * i17.val + i14.val * i16.val) := by
      rw [ht62, ht61, ht6, hi31, hi32, hp1_0, hp2_3]; ring
    have he7 : t72.val = i.val * i16.val + i1.val * i15.val + i2.val * i11.val + i6.val * i10.val + i7.val * i9.val + i8.val * i5.val + i12.val * i4.val + i13.val * i3.val + 2 * (i14.val * i17.val) := by
      rw [ht72, ht71, ht7, hi34, hi35, hp1_1, hp2_4]; ring
    have he8 : t81.val = i.val * i17.val + i1.val * i16.val + i2.val * i15.val + i6.val * i11.val + i7.val * i10.val + i8.val * i9.val + i12.val * i5.val + i13.val * i4.val + i14.val * i3.val := by
      rw [ht81, ht8, hp1_2]; ring
    rw [he0, he1, he2, he3, he4, he5, he6, he7, he8, hfold,
        hi, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15, hi16, hi17]
  -- Finish via O(1) tail lemma!
  exact WP.spec_mono (fe_mul_carry_tail_spec t02 t12 t21 t32 t42 t5 t62 t72 t81
      hbt02 hbt12 hbt21 hbt32 hbt42 hbt5 hbt62 hbt72 hbt81)
    fun r ⟨hw, hmod⟩ => ⟨hw, by rw [hmod, hsb]; rfl⟩

/-- Field squaring `fe_sqr` (45-mul symmetric schoolbook + Mersenne fold):
    panic-free for `FeBound 8 a`, returns weak-reduced `Fe` matching `NistP521.fsqr p521`. -/
@[step]
theorem fe_sqr_spec (a : Fe) (ha : FeBound 8 a) :
    fe_sqr a ⦃ r =>
      FeWeak r ∧ feToNat r % p521 = fsqr p521 (feToNat a) ⦄ := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  have h64sz := u64_size_eq
  have h64max := u64_max_eq_pow
  have h128max := u128_max_eq_pow
  unfold fe_sqr
  -- Read & cast limbs
  step as ⟨i, hi⟩; step as ⟨a0, ha0'⟩
  step as ⟨i1, hi1⟩; step as ⟨a1, ha1'⟩
  step as ⟨i2, hi2⟩; step as ⟨a2, ha2'⟩
  step as ⟨i3, hi3⟩; step as ⟨a3, ha3'⟩
  step as ⟨i4, hi4⟩; step as ⟨a4, ha4'⟩
  step as ⟨i5, hi5⟩; step as ⟨a5, ha5'⟩
  step as ⟨i6, hi6⟩; step as ⟨a6, ha6'⟩
  step as ⟨i7, hi7⟩; step as ⟨a7, ha7'⟩
  step as ⟨i8, hi8⟩; step as ⟨a8, ha8''⟩
  have ha0v : a0.val = i.val := by rw [ha0', u64_cast_u128_val]
  have ha1v : a1.val = i1.val := by rw [ha1', u64_cast_u128_val]
  have ha2v : a2.val = i2.val := by rw [ha2', u64_cast_u128_val]
  have ha3v : a3.val = i3.val := by rw [ha3', u64_cast_u128_val]
  have ha4v : a4.val = i4.val := by rw [ha4', u64_cast_u128_val]
  have ha5v : a5.val = i5.val := by rw [ha5', u64_cast_u128_val]
  have ha6v : a6.val = i6.val := by rw [ha6', u64_cast_u128_val]
  have ha7v : a7.val = i7.val := by rw [ha7', u64_cast_u128_val]
  have ha8v : a8.val = i8.val := by rw [ha8'', u64_cast_u128_val]
  have ha0b : a0.val ≤ 2 ^ 61 := by rw [ha0v, hi]; omega
  have ha1b : a1.val ≤ 2 ^ 61 := by rw [ha1v, hi1]; omega
  have ha2b : a2.val ≤ 2 ^ 61 := by rw [ha2v, hi2]; omega
  have ha3b : a3.val ≤ 2 ^ 61 := by rw [ha3v, hi3]; omega
  have ha4b : a4.val ≤ 2 ^ 61 := by rw [ha4v, hi4]; omega
  have ha5b : a5.val ≤ 2 ^ 61 := by rw [ha5v, hi5]; omega
  have ha6b : a6.val ≤ 2 ^ 61 := by rw [ha6v, hi6]; omega
  have ha7b : a7.val ≤ 2 ^ 61 := by rw [ha7v, hi7]; omega
  have ha8b : a8.val ≤ 2 ^ 61 := by rw [ha8v, hi8]; omega
  -- 2x limbs
  step as ⟨i9, hi9, _⟩; step as ⟨a0_2, ha0_2⟩
  step as ⟨i10, hi10, _⟩; step as ⟨a1_2, ha1_2⟩
  step as ⟨i11, hi11, _⟩; step as ⟨a2_2, ha2_2⟩
  step as ⟨i12, hi12, _⟩; step as ⟨a3_2, ha3_2⟩
  step as ⟨i13, hi13, _⟩; step as ⟨a5_2, ha5_2⟩
  step as ⟨i14, hi14, _⟩; step as ⟨a6_2, ha6_2⟩
  step as ⟨i15, hi15, _⟩; step as ⟨a7_2, ha7_2⟩
  step as ⟨i16, hi16, _⟩; step as ⟨a8_2, ha8_2⟩
  -- 4x limbs
  step as ⟨i17, hi17, _⟩; step as ⟨a1_4, ha1_4⟩
  step as ⟨i18, hi18, _⟩; step as ⟨a2_4, ha2_4⟩
  step as ⟨i19, hi19, _⟩; step as ⟨a3_4, ha3_4⟩
  step as ⟨i20, hi20, _⟩; step as ⟨a4_4, ha4_4⟩
  step as ⟨i21, hi21, _⟩; step as ⟨a5_4, ha5_4⟩
  step as ⟨i22, hi22, _⟩; step as ⟨a6_4, ha6_4⟩
  step as ⟨i23, hi23, _⟩; step as ⟨a7_4, ha7_4⟩
  simp only [h64sz, Nat.shiftLeft_eq] at hi9 hi10 hi11 hi12 hi13 hi14 hi15 hi16 hi17 hi18 hi19 hi20 hi21 hi22 hi23
  have ha0_2v : a0_2.val = 2 * a0.val := by rw [ha0_2, u64_cast_u128_val, hi9, Nat.mod_eq_of_lt (by omega)]; omega
  have ha1_2v : a1_2.val = 2 * a1.val := by rw [ha1_2, u64_cast_u128_val, hi10, Nat.mod_eq_of_lt (by omega)]; omega
  have ha2_2v : a2_2.val = 2 * a2.val := by rw [ha2_2, u64_cast_u128_val, hi11, Nat.mod_eq_of_lt (by omega)]; omega
  have ha3_2v : a3_2.val = 2 * a3.val := by rw [ha3_2, u64_cast_u128_val, hi12, Nat.mod_eq_of_lt (by omega)]; omega
  have ha5_2v : a5_2.val = 2 * a5.val := by rw [ha5_2, u64_cast_u128_val, hi13, Nat.mod_eq_of_lt (by omega)]; omega
  have ha6_2v : a6_2.val = 2 * a6.val := by rw [ha6_2, u64_cast_u128_val, hi14, Nat.mod_eq_of_lt (by omega)]; omega
  have ha7_2v : a7_2.val = 2 * a7.val := by rw [ha7_2, u64_cast_u128_val, hi15, Nat.mod_eq_of_lt (by omega)]; omega
  have ha8_2v : a8_2.val = 2 * a8.val := by rw [ha8_2, u64_cast_u128_val, hi16, Nat.mod_eq_of_lt (by omega)]; omega
  have ha1_4v : a1_4.val = 4 * a1.val := by rw [ha1_4, u64_cast_u128_val, hi17, Nat.mod_eq_of_lt (by omega)]; omega
  have ha2_4v : a2_4.val = 4 * a2.val := by rw [ha2_4, u64_cast_u128_val, hi18, Nat.mod_eq_of_lt (by omega)]; omega
  have ha3_4v : a3_4.val = 4 * a3.val := by rw [ha3_4, u64_cast_u128_val, hi19, Nat.mod_eq_of_lt (by omega)]; omega
  have ha4_4v : a4_4.val = 4 * a4.val := by rw [ha4_4, u64_cast_u128_val, hi20, Nat.mod_eq_of_lt (by omega)]; omega
  have ha5_4v : a5_4.val = 4 * a5.val := by rw [ha5_4, u64_cast_u128_val, hi21, Nat.mod_eq_of_lt (by omega)]; omega
  have ha6_4v : a6_4.val = 4 * a6.val := by rw [ha6_4, u64_cast_u128_val, hi22, Nat.mod_eq_of_lt (by omega)]; omega
  have ha7_4v : a7_4.val = 4 * a7.val := by rw [ha7_4, u64_cast_u128_val, hi23, Nat.mod_eq_of_lt (by omega)]; omega
  clear ha0_2 ha1_2 ha2_2 ha3_2 ha5_2 ha6_2 ha7_2 ha8_2 ha1_4 ha2_4 ha3_4 ha4_4 ha5_4 ha6_4 ha7_4
    hi9 hi10 hi11 hi12 hi13 hi14 hi15 hi16 hi17 hi18 hi19 hi20 hi21 hi22 hi23
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8
  -- Set schoolbook targets S0..S8 using a0.val..a8.val
  set S0 := a0.val * a0.val + 2 * (a1.val * a8.val + a2.val * a7.val + a3.val * a6.val + a4.val * a5.val + a5.val * a4.val + a6.val * a3.val + a7.val * a2.val + a8.val * a1.val)
  set S1 := a0.val * a1.val + a1.val * a0.val + 2 * (a2.val * a8.val + a3.val * a7.val + a4.val * a6.val + a5.val * a5.val + a6.val * a4.val + a7.val * a3.val + a8.val * a2.val)
  set S2 := a0.val * a2.val + a1.val * a1.val + a2.val * a0.val + 2 * (a3.val * a8.val + a4.val * a7.val + a5.val * a6.val + a6.val * a5.val + a7.val * a4.val + a8.val * a3.val)
  set S3 := a0.val * a3.val + a1.val * a2.val + a2.val * a1.val + a3.val * a0.val + 2 * (a4.val * a8.val + a5.val * a7.val + a6.val * a6.val + a7.val * a5.val + a8.val * a4.val)
  set S4 := a0.val * a4.val + a1.val * a3.val + a2.val * a2.val + a3.val * a1.val + a4.val * a0.val + 2 * (a5.val * a8.val + a6.val * a7.val + a7.val * a6.val + a8.val * a5.val)
  set S5 := a0.val * a5.val + a1.val * a4.val + a2.val * a3.val + a3.val * a2.val + a4.val * a1.val + a5.val * a0.val + 2 * (a6.val * a8.val + a7.val * a7.val + a8.val * a6.val)
  set S6 := a0.val * a6.val + a1.val * a5.val + a2.val * a4.val + a3.val * a3.val + a4.val * a2.val + a5.val * a1.val + a6.val * a0.val + 2 * (a7.val * a8.val + a8.val * a7.val)
  set S7 := a0.val * a7.val + a1.val * a6.val + a2.val * a5.val + a3.val * a4.val + a4.val * a3.val + a5.val * a2.val + a6.val * a1.val + a7.val * a0.val + 2 * (a8.val * a8.val)
  set S8 := a0.val * a8.val + a1.val * a7.val + a2.val * a6.val + a3.val * a5.val + a4.val * a4.val + a5.val * a3.val + a6.val * a2.val + a7.val * a1.val + a8.val * a0.val
  have hmulB : ∀ (x y : Std.U128), x.val ≤ 2 ^ 63 → y.val ≤ 2 ^ 61 → x.val * y.val ≤ 2 ^ 124 :=
    fun _ _ hx hy => nat_mul_le_pow124_63_61 hx hy
  -- t8
  have hb24 : a0_2.val * a8.val ≤ 2 ^ 124 := hmulB a0_2 a8 (by omega) ha8b
  step as ⟨i24, hi24⟩
  have hb25 : a1_2.val * a7.val ≤ 2 ^ 124 := hmulB a1_2 a7 (by omega) ha7b
  step as ⟨i25, hi25⟩
  step as ⟨i26, hi26⟩
  have hb27 : a2_2.val * a6.val ≤ 2 ^ 124 := hmulB a2_2 a6 (by omega) ha6b
  step as ⟨i27, hi27⟩
  step as ⟨i28, hi28⟩
  have hb29 : a3_2.val * a5.val ≤ 2 ^ 124 := hmulB a3_2 a5 (by omega) ha5b
  step as ⟨i29, hi29⟩
  step as ⟨i30, hi30⟩
  have hb31 : a4.val * a4.val ≤ 2 ^ 124 := hmulB a4 a4 (by omega) ha4b
  step as ⟨i31, hi31⟩
  step as ⟨t8, ht8⟩
  have hT8 : t8.val = S8 := by
    rw [ht8, hi30, hi28, hi26, hi24, hi25, hi27, hi29, hi31, ha0_2v, ha1_2v, ha2_2v, ha3_2v]
    dsimp only [S8]; ring
  have hbt8 : t8.val ≤ 5 * 2 ^ 124 := by omega
  clear hb24 hi24 hb25 hi25 hi26 hb27 hi27 hi28 hb29 hi29 hi30 hb31 hi31 ht8
  step as ⟨i32, hi32, _⟩; rw [u128_and_mask57_val] at hi32
  step as ⟨r8_init, hr8_init⟩
  have hr8_init' : r8_init.val = S8 % 2 ^ 57 := by
    rw [hr8_init, u128_cast_u64_val, hi32, hT8, Nat.mod_eq_of_lt (by omega)]
  have hbr8i : r8_init.val < 2 ^ 57 := by omega
  step as ⟨c, hc, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc
  have hc' : c.val = S8 / 2 ^ 57 := by rw [hc, hT8]
  have hbc : c.val ≤ 2 ^ 70 := by omega
  clear hi32 hr8_init hc hT8 hbt8
  -- t0
  have hb33 : a0.val * a0.val ≤ 2 ^ 124 := hmulB a0 a0 (by omega) ha0b
  step as ⟨i33, hi33⟩
  step as ⟨i34, hi34⟩
  have hb35 : a1_4.val * a8.val ≤ 2 ^ 124 := hmulB a1_4 a8 (by omega) ha8b
  step as ⟨i35, hi35⟩
  step as ⟨i36, hi36⟩
  have hb37 : a2_4.val * a7.val ≤ 2 ^ 124 := hmulB a2_4 a7 (by omega) ha7b
  step as ⟨i37, hi37⟩
  step as ⟨i38, hi38⟩
  have hb39 : a3_4.val * a6.val ≤ 2 ^ 124 := hmulB a3_4 a6 (by omega) ha6b
  step as ⟨i39, hi39⟩
  step as ⟨i40, hi40⟩
  have hb41 : a4_4.val * a5.val ≤ 2 ^ 124 := hmulB a4_4 a5 (by omega) ha5b
  step as ⟨i41, hi41⟩
  step as ⟨t0, ht0⟩
  have hT0 : t0.val = S0 + c.val := by
    rw [ht0, hi40, hi38, hi36, hi34, hi33, hi35, hi37, hi39, hi41, ha1_4v, ha2_4v, ha3_4v, ha4_4v]
    dsimp only [S0]; ring
  have hbt0 : t0.val ≤ 6 * 2 ^ 124 := by omega
  clear hb33 hi33 hi34 hb35 hi35 hi36 hb37 hi37 hi38 hb39 hi39 hi40 hb41 hi41 ht0
  step as ⟨i42, hi42⟩; step as ⟨r0, hr0, _⟩
  have hr0' : r0.val = t0.val % 2 ^ 58 := by rw [hr0, hi42, u128_cast_u64_and_mask58_val]
  have hbr0 : r0.val < 2 ^ 58 := by omega
  step as ⟨c1, hc1, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc1
  have hbc1 : c1.val ≤ 2 ^ 70 := by omega
  clear hi42 hr0 hbt0
  -- t1
  have hb43 : a0_2.val * a1.val ≤ 2 ^ 124 := hmulB a0_2 a1 (by omega) ha1b
  step as ⟨i43, hi43⟩
  step as ⟨i44, hi44⟩
  have hb45 : a2_4.val * a8.val ≤ 2 ^ 124 := hmulB a2_4 a8 (by omega) ha8b
  step as ⟨i45, hi45⟩
  step as ⟨i46, hi46⟩
  have hb47 : a3_4.val * a7.val ≤ 2 ^ 124 := hmulB a3_4 a7 (by omega) ha7b
  step as ⟨i47, hi47⟩
  step as ⟨i48, hi48⟩
  have hb49 : a4_4.val * a6.val ≤ 2 ^ 124 := hmulB a4_4 a6 (by omega) ha6b
  step as ⟨i49, hi49⟩
  step as ⟨i50, hi50⟩
  have hb51 : a5_2.val * a5.val ≤ 2 ^ 124 := hmulB a5_2 a5 (by omega) ha5b
  step as ⟨i51, hi51⟩
  step as ⟨t1, ht1⟩
  have hT1 : t1.val = S1 + c1.val := by
    rw [ht1, hi50, hi48, hi46, hi44, hi43, hi45, hi47, hi49, hi51, ha0_2v, ha2_4v, ha3_4v, ha4_4v, ha5_2v]
    dsimp only [S1]; ring
  have hbt1 : t1.val ≤ 6 * 2 ^ 124 := by omega
  clear hb43 hi43 hi44 hb45 hi45 hi46 hb47 hi47 hi48 hb49 hi49 hi50 hb51 hi51 ht1
  step as ⟨i52, hi52⟩; step as ⟨r1, hr1, _⟩
  have hr1' : r1.val = t1.val % 2 ^ 58 := by rw [hr1, hi52, u128_cast_u64_and_mask58_val]
  have hbr1 : r1.val < 2 ^ 58 := by omega
  step as ⟨c2, hc2, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc2
  have hbc2 : c2.val ≤ 2 ^ 70 := by omega
  clear hi52 hr1 hbt1
  -- t2
  have hb53 : a0_2.val * a2.val ≤ 2 ^ 124 := hmulB a0_2 a2 (by omega) ha2b
  step as ⟨i53, hi53⟩
  step as ⟨i54, hi54⟩
  have hb55 : a1.val * a1.val ≤ 2 ^ 124 := hmulB a1 a1 (by omega) ha1b
  step as ⟨i55, hi55⟩
  step as ⟨i56, hi56⟩
  have hb57 : a3_4.val * a8.val ≤ 2 ^ 124 := hmulB a3_4 a8 (by omega) ha8b
  step as ⟨i57, hi57⟩
  step as ⟨i58, hi58⟩
  have hb59 : a4_4.val * a7.val ≤ 2 ^ 124 := hmulB a4_4 a7 (by omega) ha7b
  step as ⟨i59, hi59⟩
  step as ⟨i60, hi60⟩
  have hb61 : a5_4.val * a6.val ≤ 2 ^ 124 := hmulB a5_4 a6 (by omega) ha6b
  step as ⟨i61, hi61⟩
  step as ⟨t2, ht2⟩
  have hT2 : t2.val = S2 + c2.val := by
    rw [ht2, hi60, hi58, hi56, hi54, hi53, hi55, hi57, hi59, hi61, ha0_2v, ha3_4v, ha4_4v, ha5_4v]
    dsimp only [S2]; ring
  have hbt2 : t2.val ≤ 6 * 2 ^ 124 := by omega
  clear hb53 hi53 hi54 hb55 hi55 hi56 hb57 hi57 hi58 hb59 hi59 hi60 hb61 hi61 ht2
  step as ⟨i62, hi62⟩; step as ⟨r2, hr2, _⟩
  have hr2' : r2.val = t2.val % 2 ^ 58 := by rw [hr2, hi62, u128_cast_u64_and_mask58_val]
  have hbr2 : r2.val < 2 ^ 58 := by omega
  step as ⟨c3, hc3, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc3
  have hbc3 : c3.val ≤ 2 ^ 70 := by omega
  clear hi62 hr2 hbt2
  -- t3
  have hb63 : a0_2.val * a3.val ≤ 2 ^ 124 := hmulB a0_2 a3 (by omega) ha3b
  step as ⟨i63, hi63⟩
  step as ⟨i64, hi64⟩
  have hb65 : a1_2.val * a2.val ≤ 2 ^ 124 := hmulB a1_2 a2 (by omega) ha2b
  step as ⟨i65, hi65⟩
  step as ⟨i66, hi66⟩
  have hb67 : a4_4.val * a8.val ≤ 2 ^ 124 := hmulB a4_4 a8 (by omega) ha8b
  step as ⟨i67, hi67⟩
  step as ⟨i68, hi68⟩
  have hb69 : a5_4.val * a7.val ≤ 2 ^ 124 := hmulB a5_4 a7 (by omega) ha7b
  step as ⟨i69, hi69⟩
  step as ⟨i70, hi70⟩
  have hb71 : a6_2.val * a6.val ≤ 2 ^ 124 := hmulB a6_2 a6 (by omega) ha6b
  step as ⟨i71, hi71⟩
  step as ⟨t3, ht3⟩
  have hT3 : t3.val = S3 + c3.val := by
    rw [ht3, hi70, hi68, hi66, hi64, hi63, hi65, hi67, hi69, hi71, ha0_2v, ha1_2v, ha4_4v, ha5_4v, ha6_2v]
    dsimp only [S3]; ring
  have hbt3 : t3.val ≤ 6 * 2 ^ 124 := by omega
  clear hb63 hi63 hi64 hb65 hi65 hi66 hb67 hi67 hi68 hb69 hi69 hi70 hb71 hi71 ht3
  step as ⟨i72, hi72⟩; step as ⟨r3, hr3, _⟩
  have hr3' : r3.val = t3.val % 2 ^ 58 := by rw [hr3, hi72, u128_cast_u64_and_mask58_val]
  have hbr3 : r3.val < 2 ^ 58 := by omega
  step as ⟨c4, hc4, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc4
  have hbc4 : c4.val ≤ 2 ^ 70 := by omega
  clear hi72 hr3 hbt3
  -- t4
  have hb73 : a0_2.val * a4.val ≤ 2 ^ 124 := hmulB a0_2 a4 (by omega) ha4b
  step as ⟨i73, hi73⟩
  step as ⟨i74, hi74⟩
  have hb75 : a1_2.val * a3.val ≤ 2 ^ 124 := hmulB a1_2 a3 (by omega) ha3b
  step as ⟨i75, hi75⟩
  step as ⟨i76, hi76⟩
  have hb77 : a2.val * a2.val ≤ 2 ^ 124 := hmulB a2 a2 (by omega) ha2b
  step as ⟨i77, hi77⟩
  step as ⟨i78, hi78⟩
  have hb79 : a5_4.val * a8.val ≤ 2 ^ 124 := hmulB a5_4 a8 (by omega) ha8b
  step as ⟨i79, hi79⟩
  step as ⟨i80, hi80⟩
  have hb81 : a6_4.val * a7.val ≤ 2 ^ 124 := hmulB a6_4 a7 (by omega) ha7b
  step as ⟨i81, hi81⟩
  step as ⟨t4, ht4⟩
  have hT4 : t4.val = S4 + c4.val := by
    rw [ht4, hi80, hi78, hi76, hi74, hi73, hi75, hi77, hi79, hi81, ha0_2v, ha1_2v, ha5_4v, ha6_4v]
    dsimp only [S4]; ring
  have hbt4 : t4.val ≤ 6 * 2 ^ 124 := by omega
  clear hb73 hi73 hi74 hb75 hi75 hi76 hb77 hi77 hi78 hb79 hi79 hi80 hb81 hi81 ht4
  step as ⟨i82, hi82⟩; step as ⟨r4, hr4, _⟩
  have hr4' : r4.val = t4.val % 2 ^ 58 := by rw [hr4, hi82, u128_cast_u64_and_mask58_val]
  have hbr4 : r4.val < 2 ^ 58 := by omega
  step as ⟨c5, hc5, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc5
  have hbc5 : c5.val ≤ 2 ^ 70 := by omega
  clear hi82 hr4 hbt4
  -- t5
  have hb83 : a0_2.val * a5.val ≤ 2 ^ 124 := hmulB a0_2 a5 (by omega) ha5b
  step as ⟨i83, hi83⟩
  step as ⟨i84, hi84⟩
  have hb85 : a1_2.val * a4.val ≤ 2 ^ 124 := hmulB a1_2 a4 (by omega) ha4b
  step as ⟨i85, hi85⟩
  step as ⟨i86, hi86⟩
  have hb87 : a2_2.val * a3.val ≤ 2 ^ 124 := hmulB a2_2 a3 (by omega) ha3b
  step as ⟨i87, hi87⟩
  step as ⟨i88, hi88⟩
  have hb89 : a6_4.val * a8.val ≤ 2 ^ 124 := hmulB a6_4 a8 (by omega) ha8b
  step as ⟨i89, hi89⟩
  step as ⟨i90, hi90⟩
  have hb91 : a7_2.val * a7.val ≤ 2 ^ 124 := hmulB a7_2 a7 (by omega) ha7b
  step as ⟨i91, hi91⟩
  step as ⟨t5, ht5⟩
  have hT5 : t5.val = S5 + c5.val := by
    rw [ht5, hi90, hi88, hi86, hi84, hi83, hi85, hi87, hi89, hi91, ha0_2v, ha1_2v, ha2_2v, ha6_4v, ha7_2v]
    dsimp only [S5]; ring
  have hbt5 : t5.val ≤ 6 * 2 ^ 124 := by omega
  clear hb83 hi83 hi84 hb85 hi85 hi86 hb87 hi87 hi88 hb89 hi89 hi90 hb91 hi91 ht5
  step as ⟨i92, hi92⟩; step as ⟨r5, hr5, _⟩
  have hr5' : r5.val = t5.val % 2 ^ 58 := by rw [hr5, hi92, u128_cast_u64_and_mask58_val]
  have hbr5 : r5.val < 2 ^ 58 := by omega
  step as ⟨c6, hc6, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc6
  have hbc6 : c6.val ≤ 2 ^ 70 := by omega
  clear hi92 hr5 hbt5
  -- t6
  have hb93 : a0_2.val * a6.val ≤ 2 ^ 124 := hmulB a0_2 a6 (by omega) ha6b
  step as ⟨i93, hi93⟩
  step as ⟨i94, hi94⟩
  have hb95 : a1_2.val * a5.val ≤ 2 ^ 124 := hmulB a1_2 a5 (by omega) ha5b
  step as ⟨i95, hi95⟩
  step as ⟨i96, hi96⟩
  have hb97 : a2_2.val * a4.val ≤ 2 ^ 124 := hmulB a2_2 a4 (by omega) ha4b
  step as ⟨i97, hi97⟩
  step as ⟨i98, hi98⟩
  have hb99 : a3.val * a3.val ≤ 2 ^ 124 := hmulB a3 a3 (by omega) ha3b
  step as ⟨i99, hi99⟩
  step as ⟨i100, hi100⟩
  have hb101 : a7_4.val * a8.val ≤ 2 ^ 124 := hmulB a7_4 a8 (by omega) ha8b
  step as ⟨i101, hi101⟩
  step as ⟨t6, ht6⟩
  have hT6 : t6.val = S6 + c6.val := by
    rw [ht6, hi100, hi98, hi96, hi94, hi93, hi95, hi97, hi99, hi101, ha0_2v, ha1_2v, ha2_2v, ha7_4v]
    dsimp only [S6]; ring
  have hbt6 : t6.val ≤ 6 * 2 ^ 124 := by omega
  clear hb93 hi93 hi94 hb95 hi95 hi96 hb97 hi97 hi98 hb99 hi99 hi100 hb101 hi101 ht6
  step as ⟨i102, hi102⟩; step as ⟨r6, hr6, _⟩
  have hr6' : r6.val = t6.val % 2 ^ 58 := by rw [hr6, hi102, u128_cast_u64_and_mask58_val]
  have hbr6 : r6.val < 2 ^ 58 := by omega
  step as ⟨c7, hc7, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc7
  have hbc7 : c7.val ≤ 2 ^ 70 := by omega
  clear hi102 hr6 hbt6
  -- t7
  have hb103 : a0_2.val * a7.val ≤ 2 ^ 124 := hmulB a0_2 a7 (by omega) ha7b
  step as ⟨i103, hi103⟩
  step as ⟨i104, hi104⟩
  have hb105 : a1_2.val * a6.val ≤ 2 ^ 124 := hmulB a1_2 a6 (by omega) ha6b
  step as ⟨i105, hi105⟩
  step as ⟨i106, hi106⟩
  have hb107 : a2_2.val * a5.val ≤ 2 ^ 124 := hmulB a2_2 a5 (by omega) ha5b
  step as ⟨i107, hi107⟩
  step as ⟨i108, hi108⟩
  have hb109 : a3_2.val * a4.val ≤ 2 ^ 124 := hmulB a3_2 a4 (by omega) ha4b
  step as ⟨i109, hi109⟩
  step as ⟨i110, hi110⟩
  have hb111 : a8_2.val * a8.val ≤ 2 ^ 124 := hmulB a8_2 a8 (by omega) ha8b
  step as ⟨i111, hi111⟩
  step as ⟨t7, ht7⟩
  have hT7 : t7.val = S7 + c7.val := by
    rw [ht7, hi110, hi108, hi106, hi104, hi103, hi105, hi107, hi109, hi111, ha0_2v, ha1_2v, ha2_2v, ha3_2v, ha8_2v]
    dsimp only [S7]; ring
  have hbt7 : t7.val ≤ 6 * 2 ^ 124 := by omega
  clear hb103 hi103 hi104 hb105 hi105 hi106 hb107 hi107 hi108 hb109 hi109 hi110 hb111 hi111 ht7
  step as ⟨i112, hi112⟩; step as ⟨r7, hr7, _⟩
  have hr7' : r7.val = t7.val % 2 ^ 58 := by rw [hr7, hi112, u128_cast_u64_and_mask58_val]
  have hbr7 : r7.val < 2 ^ 58 := by omega
  step as ⟨c8, hc8, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc8
  have hbc8 : c8.val ≤ 2 ^ 70 := by omega
  clear hi112 hr7 hbt7
  -- Final wrap
  step as ⟨i113, hi113⟩
  have hi113v : i113.val = r8_init.val := by rw [hi113, u64_cast_u128_val]
  step as ⟨t8_final, ht8_final⟩
  have ht8f_eq : t8_final.val = r8_init.val + c8.val := by rw [ht8_final, hi113v]
  have hbt8f : t8_final.val < 2 ^ 71 := by omega
  step as ⟨i114, hi114⟩; step as ⟨r8, hr8, _⟩
  have hr8' : r8.val = t8_final.val % 2 ^ 57 := by rw [hr8, hi114, u128_cast_u64_and_mask57_val]
  have hbr8 : r8.val < 2 ^ 57 := by omega
  step as ⟨i115, hi115, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi115
  step as ⟨c8_2, hc8_2⟩
  have hc8_2' : c8_2.val = t8_final.val / 2 ^ 57 := by
    rw [hc8_2, u128_cast_u64_val, hi115, Nat.mod_eq_of_lt (by omega)]
  have hbc82 : c8_2.val < 2 ^ 14 := by omega
  step as ⟨s0, hs0⟩
  step as ⟨out0, hout0, _⟩; rw [u64_and_mask58_val] at hout0
  have hbout0 : out0.val < 2 ^ 58 := by omega
  step as ⟨i116, hi116, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi116
  have hbi116 : i116.val ≤ 1 := by omega
  step as ⟨out1, hout1⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Std.Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ]
      omega
  · rw [feToNat_mk, fsqr, feToNat_eq a]
    rw [carry_fold_from_eqs hc' hr8_init' hT0 hr0' hc1 hT1 hr1' hc2 hT2 hr2' hc3 hT3 hr3' hc4
      hT4 hr4' hc5 hT5 hr5' hc6 hT6 hr6' hc7 hT7 hr7' hc8 ht8f_eq hr8' hc8_2' hs0 hout0 hi116 hout1]
    have hfold := schoolbook_fold_p521 a0.val a1.val a2.val a3.val a4.val a5.val a6.val a7.val a8.val
      a0.val a1.val a2.val a3.val a4.val a5.val a6.val a7.val a8.val
    dsimp only at hfold
    rw [hfold, ha0v, ha1v, ha2v, ha3v, ha4v, ha5v, ha6v, ha7v, ha8v,
        hi, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8]

end P521Codec
