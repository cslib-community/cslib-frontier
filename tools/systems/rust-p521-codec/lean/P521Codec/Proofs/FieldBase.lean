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

@[expose] public section

namespace P521Codec

open Aeneas Aeneas.Std Result WP
open p521_sec1_codec p521_sec1_codec.field
open NistP521

set_option maxHeartbeats 400000
set_option exponentiation.threshold 1024

/-! ## Field Representation, Constants, and Invariants -/

/-- Extract the 9 radix-`2^58` limbs of `Fe` as natural numbers. -/
def feLimbsNat (a : Fe) : List Nat :=
  a.limbs.val.map (fun x => x.val)

/-- Abstraction function from Aeneas-extracted Rust `Fe` to `Nat` via `NistP521.limbs58ToNat`. -/
def feToNat (a : Fe) : Nat :=
  limbs58ToNat (feLimbsNat a)

/-- Limb scale invariant: limbs `0..7` are `≤ k * 2^58` and limb `8` is `≤ k * 2^57`. -/
def FeBound (k : Nat) (a : Fe) : Prop :=
  (a.limbs.val[0]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[1]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[2]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[3]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[4]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[5]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[6]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[7]'(by simp)).val ≤ k * 2 ^ 58 ∧
  (a.limbs.val[8]'(by simp)).val ≤ k * 2 ^ 57

/-- Weak-reduced field element invariant (`fe_reduce_weak` / `fe_mul` / `fe_sqr` output):
    `limbs[0], limbs[2..7] < 2^58`, `limbs[1] ≤ 2^58`, `limbs[8] < 2^57`. -/
def FeWeak (a : Fe) : Prop :=
  (a.limbs.val[0]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[1]'(by simp)).val ≤ 2 ^ 58 ∧
  (a.limbs.val[2]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[3]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[4]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[5]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[6]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[7]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[8]'(by simp)).val < 2 ^ 57

/-- Canonical field element invariant (`fe_canonicalize` output):
    strict radix-`[58×8, 57]` limb bounds AND `feToNat a < p521`. -/
def FeCanonical (a : Fe) : Prop :=
  (a.limbs.val[0]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[1]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[2]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[3]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[4]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[5]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[6]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[7]'(by simp)).val < 2 ^ 58 ∧
  (a.limbs.val[8]'(by simp)).val < 2 ^ 57 ∧
  feToNat a < p521

theorem FeBound.mono {k1 k2 : Nat} {a : Fe} (hk : k1 ≤ k2) (ha : FeBound k1 a) : FeBound k2 a := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact le_trans (by assumption) (Nat.mul_le_mul_right _ hk)

theorem FeWeak.toBound1 {a : Fe} (ha : FeWeak a) : FeBound 1 a := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem FeWeak.toBound {k : Nat} {a : Fe} (hk : 1 ≤ k) (ha : FeWeak a) : FeBound k a :=
  ha.toBound1.mono hk

theorem FeCanonical.toWeak {a : Fe} (ha : FeCanonical a) : FeWeak a := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  exact ⟨h0, Nat.le_of_lt h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem FeCanonical.toBound {k : Nat} {a : Fe} (hk : 1 ≤ k) (ha : FeCanonical a) : FeBound k a :=
  ha.toWeak.toBound hk

/-! ### Array-of-9 Decomposition & `feToNat` Lemmas -/

private theorem list_eq_nine {α : Type} (l : List α) (h : l.length = 9) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega), l[3]'(by omega), l[4]'(by omega),
         l[5]'(by omega), l[6]'(by omega), l[7]'(by omega), l[8]'(by omega)] := by
  rcases l with _ | ⟨x0, l⟩; · simp at h
  rcases l with _ | ⟨x1, l⟩; · simp at h
  rcases l with _ | ⟨x2, l⟩; · simp at h
  rcases l with _ | ⟨x3, l⟩; · simp at h
  rcases l with _ | ⟨x4, l⟩; · simp at h
  rcases l with _ | ⟨x5, l⟩; · simp at h
  rcases l with _ | ⟨x6, l⟩; · simp at h
  rcases l with _ | ⟨x7, l⟩; · simp at h
  rcases l with _ | ⟨x8, l⟩; · simp at h
  rcases l with _ | ⟨_, _⟩
  · rfl
  · simp at h

theorem fe_limbs_val_eq (a : Fe) :
    a.limbs.val = [a.limbs.val[0]'(by simp), a.limbs.val[1]'(by simp), a.limbs.val[2]'(by simp),
                   a.limbs.val[3]'(by simp), a.limbs.val[4]'(by simp), a.limbs.val[5]'(by simp),
                   a.limbs.val[6]'(by simp), a.limbs.val[7]'(by simp), a.limbs.val[8]'(by simp)] :=
  list_eq_nine a.limbs.val (by simp)

theorem feLimbsNat_eq (a : Fe) :
    feLimbsNat a = [(a.limbs.val[0]'(by simp)).val, (a.limbs.val[1]'(by simp)).val,
                    (a.limbs.val[2]'(by simp)).val, (a.limbs.val[3]'(by simp)).val,
                    (a.limbs.val[4]'(by simp)).val, (a.limbs.val[5]'(by simp)).val,
                    (a.limbs.val[6]'(by simp)).val, (a.limbs.val[7]'(by simp)).val,
                    (a.limbs.val[8]'(by simp)).val] := by
  unfold feLimbsNat
  conv => lhs; rw [fe_limbs_val_eq a]
  rfl

theorem feToNat_eq (a : Fe) :
    feToNat a =
      limbs58ToNat [(a.limbs.val[0]'(by simp)).val, (a.limbs.val[1]'(by simp)).val,
                    (a.limbs.val[2]'(by simp)).val, (a.limbs.val[3]'(by simp)).val,
                    (a.limbs.val[4]'(by simp)).val, (a.limbs.val[5]'(by simp)).val,
                    (a.limbs.val[6]'(by simp)).val, (a.limbs.val[7]'(by simp)).val,
                    (a.limbs.val[8]'(by simp)).val] := by
  rw [feToNat, feLimbsNat_eq]

theorem feToNat_mk (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Std.U64) :
    feToNat { limbs := Std.Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] } =
      limbs58ToNat [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val] := by
  simp [feToNat, feLimbsNat]

theorem u64_eq_of_val {x y : Std.U64} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr 1; exact BitVec.eq_of_toNat_eq h

theorem u64_eq_of_bv {x y : Std.U64} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; congr 1

theorem fe_ext (a b : Fe)
    (h0 : a.limbs.val[0]'(by simp) = b.limbs.val[0]'(by simp))
    (h1 : a.limbs.val[1]'(by simp) = b.limbs.val[1]'(by simp))
    (h2 : a.limbs.val[2]'(by simp) = b.limbs.val[2]'(by simp))
    (h3 : a.limbs.val[3]'(by simp) = b.limbs.val[3]'(by simp))
    (h4 : a.limbs.val[4]'(by simp) = b.limbs.val[4]'(by simp))
    (h5 : a.limbs.val[5]'(by simp) = b.limbs.val[5]'(by simp))
    (h6 : a.limbs.val[6]'(by simp) = b.limbs.val[6]'(by simp))
    (h7 : a.limbs.val[7]'(by simp) = b.limbs.val[7]'(by simp))
    (h8 : a.limbs.val[8]'(by simp) = b.limbs.val[8]'(by simp)) : a = b := by
  cases a with | mk la =>
  cases b with | mk lb =>
  congr 1
  apply Std.Array.ext
  have ha := fe_limbs_val_eq ⟨la⟩
  have hb := fe_limbs_val_eq ⟨lb⟩
  dsimp only at ha hb h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [ha, hb, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem add_mul_pow58_inj {a1 a2 b1 b2 : Nat}
    (ha1 : a1 < 2 ^ 58) (ha2 : a2 < 2 ^ 58)
    (heq : a1 + 2 ^ 58 * b1 = a2 + 2 ^ 58 * b2) : a1 = a2 ∧ b1 = b2 := by
  have hmod := congrArg (· % 2 ^ 58) heq
  have hdiv := congrArg (· / 2 ^ 58) heq
  have hpos : 0 < 2 ^ 58 := by decide
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod
  rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt ha2, Nat.zero_add, Nat.zero_add] at hdiv
  exact ⟨hmod, hdiv⟩

theorem fe_canonical_unique {a b : Fe} (ha : FeCanonical a) (hb : FeCanonical b)
    (heq : feToNat a = feToNat b) : a = b := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, _, _⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, _, _⟩
  rw [feToNat_eq, feToNat_eq, limbs58ToNat_9, limbs58ToNat_9] at heq
  have ⟨e0, heq⟩ := add_mul_pow58_inj ha0 hb0 heq
  have ⟨e1, heq⟩ := add_mul_pow58_inj ha1 hb1 heq
  have ⟨e2, heq⟩ := add_mul_pow58_inj ha2 hb2 heq
  have ⟨e3, heq⟩ := add_mul_pow58_inj ha3 hb3 heq
  have ⟨e4, heq⟩ := add_mul_pow58_inj ha4 hb4 heq
  have ⟨e5, heq⟩ := add_mul_pow58_inj ha5 hb5 heq
  have ⟨e6, heq⟩ := add_mul_pow58_inj ha6 hb6 heq
  have ⟨e7, e8⟩  := add_mul_pow58_inj ha7 hb7 heq
  exact fe_ext a b (u64_eq_of_val e0) (u64_eq_of_val e1) (u64_eq_of_val e2)
    (u64_eq_of_val e3) (u64_eq_of_val e4) (u64_eq_of_val e5)
    (u64_eq_of_val e6) (u64_eq_of_val e7) (u64_eq_of_val e8)

/-! ### Constant Specifications -/

theorem fe_zero_spec : feToNat FE_ZERO = 0 := by
  simp [feToNat, feLimbsNat, FE_ZERO, limbs58ToNat, limbsToNat]

theorem fe_zero_canonical : FeCanonical FE_ZERO := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [fe_zero_spec]; exact p521_pos)
    | (simp [FE_ZERO])

theorem fe_b_spec : feToNat FE_B = b521 := by
  simp only [feToNat, feLimbsNat, FE_B, Std.Array.make_val, List.map]
  decide

theorem fe_b_canonical : FeCanonical FE_B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [fe_b_spec]; exact b521_lt_p521)
    | (simp only [FE_B, Std.Array.make_val]; decide)

/-! ## Pure-Kernel Bitwise & Constant-Time Helper Lemmas (Zero `bv_decide`) -/

theorem mask58_val : MASK58.val = 2 ^ 58 - 1 := by
  simp only [MASK58]; decide

theorem mask57_val : MASK57.val = 2 ^ 57 - 1 := by
  simp only [MASK57]; decide

theorem mask57_128_val : MASK57_128.val = 2 ^ 57 - 1 := by
  simp only [MASK57_128]; decide

theorem u64_and_mask58_val (x : Std.U64) : (x &&& MASK58).val = x.val % 2 ^ 58 := by
  rw [UScalar.val_and, mask58_val, Nat.and_two_pow_sub_one_eq_mod]

theorem u64_and_mask57_val (x : Std.U64) : (x &&& MASK57).val = x.val % 2 ^ 57 := by
  rw [UScalar.val_and, mask57_val, Nat.and_two_pow_sub_one_eq_mod]

theorem u128_and_mask57_val (x : Std.U128) : (x &&& MASK57_128).val = x.val % 2 ^ 57 := by
  rw [UScalar.val_and, mask57_128_val, Nat.and_two_pow_sub_one_eq_mod]

theorem u128_cast_u64_val (x : Std.U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat % 2 ^ 64
  exact BitVec.toNat_setWidth 64 x.bv

theorem u128_cast_u64_and_mask58_val (x : Std.U128) :
    (UScalar.cast .U64 x &&& MASK58).val = x.val % 2 ^ 58 := by
  rw [u64_and_mask58_val, u128_cast_u64_val]
  exact Nat.mod_mod_of_dvd x.val ⟨2 ^ 6, by decide⟩

theorem u128_cast_u64_and_mask57_val (x : Std.U128) :
    (UScalar.cast .U64 x &&& MASK57).val = x.val % 2 ^ 57 := by
  rw [u64_and_mask57_val, u128_cast_u64_val]
  exact Nat.mod_mod_of_dvd x.val ⟨2 ^ 7, by decide⟩

theorem u64_cast_u128_val (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
  change (BitVec.setWidth 128 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.bv.isLt (by decide))

theorem u8_cast_u64_val (x : Std.U8) : (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.bv.isLt (by decide))

theorem u64_cast_u8_val (x : Std.U64) : (UScalar.cast .U8 x).val = x.val % 256 := by
  change (BitVec.setWidth 8 x.bv).toNat = x.bv.toNat % 256
  exact BitVec.toNat_setWidth 8 x.bv

theorem bv64_select_zero (x y : BitVec 64) :
    (x &&& ~~~0#64) ||| (y &&& 0#64) = x := by
  have hnot : ~~~(0#64) = BitVec.allOnes 64 := by decide
  rw [hnot, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

theorem bv64_select_ones (x y : BitVec 64) :
    (x &&& ~~~BitVec.allOnes 64) ||| (y &&& BitVec.allOnes 64) = y := by
  have hnot : ~~~(BitVec.allOnes 64) = 0#64 := by decide
  rw [hnot, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

theorem bv64_and_zero (x : BitVec 64) : x &&& 0#64 = 0#64 := BitVec.and_zero
theorem bv64_and_allOnes (x : BitVec 64) : x &&& BitVec.allOnes 64 = x := BitVec.and_allOnes

theorem nat_xor_eq_zero (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => Nat.testBit n i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : Nat.testBit a i <;> cases hb : Nat.testBit b i <;> simp_all
  · intro h; subst h; exact Nat.xor_self _

theorem nat_or_eq_zero (a b : Nat) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;>
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => Nat.testBit n i) h
      rw [Nat.testBit_or, Nat.zero_testBit] at hi
      cases ha : Nat.testBit a i <;> cases hb : Nat.testBit b i <;> simp_all
  · rintro ⟨rfl, rfl⟩; rfl

private theorem nat_testBit_top_of_ge {a : Nat} (hge : 2 ^ 63 ≤ a) (hlt : a < 2 ^ 64) :
    Nat.testBit a 63 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : a / 2 ^ 63 = 1 := by omega
  rw [hdiv]; rfl

private theorem nat_or_ge_of_left_or_right {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) : 2 ^ 63 ≤ a ||| b ∧ a ||| b < 2 ^ 64 := by
  have hlt : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  have hbit : Nat.testBit (a ||| b) 63 = true := by
    rw [Nat.testBit_or]
    rcases h with h1 | h2
    · rw [nat_testBit_top_of_ge h1 ha]; rfl
    · rw [nat_testBit_top_of_ge h2 hb, Bool.or_true]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hbit
  have hq : (a ||| b) / 2 ^ 63 < 2 := by omega
  have hq1 : (a ||| b) / 2 ^ 63 = 1 := by
    rcases (by omega : (a ||| b) / 2 ^ 63 = 0 ∨ (a ||| b) / 2 ^ 63 = 1) with h0 | h1
    · rw [h0] at hbit; simp at hbit
    · exact h1
  exact ⟨by omega, hlt⟩

theorem nat_and_eq_pow_sub_one_iff (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a &&& b < 2 ^ k ∧ (a &&& b = 2 ^ k - 1 ↔ a = 2 ^ k - 1 ∧ b = 2 ^ k - 1) := by
  have hle1 : a &&& b ≤ a := Nat.and_le_left
  have hle2 : a &&& b ≤ b := Nat.and_le_right
  refine ⟨by omega, ?_⟩
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; exact Nat.and_self _

theorem nat_or_shift_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (b * 2 ^ k) ||| a = b * 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul_add b ha]
  have hmul : Nat.testBit (2 ^ k * b) i = if i < k then false else Nat.testBit b (i - k) := by
    have h0 : 2 ^ k * b = 2 ^ k * b + 0 := by omega
    rw [h0, Nat.testBit_two_pow_mul_add b (Nat.two_pow_pos k)]
    simp
  rw [hmul]
  by_cases hi : i < k
  · simp [hi]
  · have ha0 : Nat.testBit a i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, ha0]

theorem nat_or_shift_eq_add_comm (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  rw [Nat.or_comm, nat_or_shift_eq_add a b k ha, Nat.add_comm]

theorem nat_or_pow57_eq_add {x : Nat} (hx : x < 2 ^ 57) :
    x ||| 2 ^ 57 = x + 2 ^ 57 := by
  simpa using nat_or_shift_eq_add_comm x 1 57 hx

theorem u64_size_eq : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem uscalar_u64_size_eq : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem u64_max_eq_pow : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
theorem u128_size_eq : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem u128_max_eq_pow : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]

/-- Constant-time mask `ct_mask_u64`: maps `0 ↦ 0` and `1 ↦ 2^64 - 1` (all-ones bitmask). -/
@[step]
theorem ct_mask_u64_spec (bit : Std.U64) (hbit : bit.val = 0 ∨ bit.val = 1) :
    ct_mask_u64 bit ⦃ m =>
      (bit.val = 0 → m = 0#u64 ∧ m.bv = 0#64) ∧
      (bit.val = 1 → m.bv = BitVec.allOnes 64) ⦄ := by
  unfold ct_mask_u64
  simp only [WP.spec_ok]
  rcases hbit with h0 | h1
  · have hb : bit = 0#u64 := u64_eq_of_val (by simpa using h0)
    subst hb
    refine ⟨fun _ => ⟨by decide, by decide⟩, fun hc => by simp at hc⟩
  · have hb : bit = 1#u64 := u64_eq_of_val (by simpa using h1)
    subst hb
    refine ⟨fun hc => by simp at hc, fun _ => by decide⟩

/-- Constant-time zero test `ct_is_zero_u64`: returns `1` iff `x = 0`, else `0`. -/
@[step]
theorem ct_is_zero_u64_spec (x : Std.U64) :
    ct_is_zero_u64 x ⦃ r =>
      (r.val = 0 ∨ r.val = 1) ∧
      (r.val = 1 ↔ x.val = 0) ∧
      (r.val = 0 ↔ x.val ≠ 0) ⦄ := by
  unfold ct_is_zero_u64
  step*
  have hxlt : x.val < 2 ^ 64 := x.bv.isLt
  have hi_val : i.val = (2 ^ 64 - x.val) % 2 ^ 64 := by
    rw [i_post, core.num.U64.wrapping_sub_val_eq]
    have h0 : (0#u64).val = 0 := rfl
    rw [h0, Nat.zero_add, uscalar_u64_size_eq]
  have hi2_val : i2.val = (x.val ||| i.val) / 2 ^ 63 := by
    rw [i2_post, i1_post, UScalar.val_or, Nat.shiftRight_eq_div_pow]
  have hres : (1#u64 ^^^ i2).val = 1 ^^^ i2.val := by
    rw [UScalar.val_xor]; rfl
  by_cases hx : x.val = 0
  · have hi0 : i.val = 0 := by rw [hi_val, hx]; decide
    have hi2_0 : i2.val = 0 := by rw [hi2_val, hx, hi0]; decide
    have hr1 : (1#u64 ^^^ i2).val = 1 := by rw [hres, hi2_0]; decide
    omega
  · have hi_eq : i.val = 2 ^ 64 - x.val := by
      rw [hi_val]; exact Nat.mod_eq_of_lt (by omega)
    have hge : 2 ^ 63 ≤ x.val ∨ 2 ^ 63 ≤ i.val := by omega
    have ⟨hor_ge, hor_lt⟩ := nat_or_ge_of_left_or_right hxlt (by omega) hge
    have hi2_1 : i2.val = 1 := by rw [hi2_val]; omega
    have hr0 : (1#u64 ^^^ i2).val = 0 := by rw [hres, hi2_1]; decide
    omega

/-- Constant-time equality test `ct_eq_u64`: returns `1` iff `a = b`, else `0`. -/
@[step]
theorem ct_eq_u64_spec (a b : Std.U64) :
    ct_eq_u64 a b ⦃ r =>
      (r.val = 0 ∨ r.val = 1) ∧
      (r.val = 1 ↔ a = b) ∧
      (r.val = 0 ↔ a ≠ b) ⦄ := by
  unfold ct_eq_u64
  step*
  have hxor0 : (a ^^^ b).val = 0 ↔ a = b := by
    rw [UScalar.val_xor, nat_xor_eq_zero]
    exact ⟨u64_eq_of_val, fun h => by rw [h]⟩
  grind

/-! ### Constant-Time Field Selection (`fe_ct_select`) -/

@[step]
theorem fe_ct_select_inner_spec (a b : Fe) (choice : Std.U64)
    (hchoice : choice.val = 0 ∨ choice.val = 1) :
    fe_ct_select_inner a b choice ⦃ r => r = if choice.val = 0 then a else b ⦄ := by
  unfold fe_ct_select_inner
  step as ⟨m, hm0, hm1⟩
  step*
  rcases hchoice with h0 | h1
  · simp only [h0, ite_true]
    have hm : m.bv = 0#64 := (hm0 h0).2
    apply fe_ext
    · simp only [Std.Array.make_val, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i4_post1, i1_post1, i3_post1, nm_post, UScalar.bv_not, hm, i_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i9_post1, i6_post1, i8_post1, nm_post, UScalar.bv_not, hm, i5_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i14_post1, i11_post1, i13_post1, nm_post, UScalar.bv_not, hm, i10_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i19_post1, i16_post1, i18_post1, nm_post, UScalar.bv_not, hm, i15_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i24_post1, i21_post1, i23_post1, nm_post, UScalar.bv_not, hm, i20_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i29_post1, i26_post1, i28_post1, nm_post, UScalar.bv_not, hm, i25_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i34_post1, i31_post1, i33_post1, nm_post, UScalar.bv_not, hm, i30_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i39_post1, i36_post1, i38_post1, nm_post, UScalar.bv_not, hm, i35_post]; exact bv64_select_zero _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i44_post1, i41_post1, i43_post1, nm_post, UScalar.bv_not, hm, i40_post]; exact bv64_select_zero _ _
  · simp only [h1, show (1 : Nat) ≠ 0 by decide, ite_false]
    have hm : m.bv = BitVec.allOnes 64 := hm1 h1
    apply fe_ext
    · simp only [Std.Array.make_val, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i4_post1, i1_post1, i3_post1, nm_post, UScalar.bv_not, hm, i2_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i9_post1, i6_post1, i8_post1, nm_post, UScalar.bv_not, hm, i7_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i14_post1, i11_post1, i13_post1, nm_post, UScalar.bv_not, hm, i12_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i19_post1, i16_post1, i18_post1, nm_post, UScalar.bv_not, hm, i17_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i24_post1, i21_post1, i23_post1, nm_post, UScalar.bv_not, hm, i22_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i29_post1, i26_post1, i28_post1, nm_post, UScalar.bv_not, hm, i27_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i34_post1, i31_post1, i33_post1, nm_post, UScalar.bv_not, hm, i32_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i39_post1, i36_post1, i38_post1, nm_post, UScalar.bv_not, hm, i37_post]; exact bv64_select_ones _ _
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
      apply u64_eq_of_bv; simp only [i44_post1, i41_post1, i43_post1, nm_post, UScalar.bv_not, hm, i42_post]; exact bv64_select_ones _ _

/-- Constant-time field element select: panic-free and returns `a` if `choice = 0`, `b` if `choice = 1`. -/
@[step]
theorem fe_ct_select_spec (a b : Fe) (choice : Std.U64)
    (hchoice : choice.val = 0 ∨ choice.val = 1) :
    fe_ct_select a b choice ⦃ r => r = if choice.val = 0 then a else b ⦄ := by
  unfold fe_ct_select
  exact fe_ct_select_inner_spec a b choice hchoice

/-! ## O(1)-Term-Size Carry-Fold Engine & Weak / Canonical Field Reduction -/

private theorem limbs58_carry_step (x y : Nat) :
    x % 2 ^ 58 + 2 ^ 58 * (y + x / 2 ^ 58) = x + 2 ^ 58 * y := by
  have := Nat.div_add_mod x (2 ^ 58)
  omega

private theorem limbs58_carry_step_nested (x y z : Nat) :
    x % 2 ^ 58 + 2 ^ 58 * ((y + x / 2 ^ 58) + 2 ^ 58 * z) = x + 2 ^ 58 * (y + 2 ^ 58 * z) := by
  have := Nat.div_add_mod x (2 ^ 58)
  omega

/-- O(1)-term-size 8-limb carry-chain equality from named step equations. -/
theorem carry_chain_from_eqs
    {u0 u1 u2 u3 u4 u5 u6 u7 t1 t2 t3 t4 t5 t6 t7 r0 r1 r2 r3 r4 r5 r6 r7 r8 c0 c1 c2 c3 c4 c5 c6 c7 t8 : Nat}
    (hr0 : r0 = u0 % 2 ^ 58) (hc0 : c0 = u0 / 2 ^ 58)
    (hu1 : u1 = t1 + c0) (hr1 : r1 = u1 % 2 ^ 58) (hc1 : c1 = u1 / 2 ^ 58)
    (hu2 : u2 = t2 + c1) (hr2 : r2 = u2 % 2 ^ 58) (hc2 : c2 = u2 / 2 ^ 58)
    (hu3 : u3 = t3 + c2) (hr3 : r3 = u3 % 2 ^ 58) (hc3 : c3 = u3 / 2 ^ 58)
    (hu4 : u4 = t4 + c3) (hr4 : r4 = u4 % 2 ^ 58) (hc4 : c4 = u4 / 2 ^ 58)
    (hu5 : u5 = t5 + c4) (hr5 : r5 = u5 % 2 ^ 58) (hc5 : c5 = u5 / 2 ^ 58)
    (hu6 : u6 = t6 + c5) (hr6 : r6 = u6 % 2 ^ 58) (hc6 : c6 = u6 / 2 ^ 58)
    (hu7 : u7 = t7 + c6) (hr7 : r7 = u7 % 2 ^ 58) (hc7 : c7 = u7 / 2 ^ 58)
    (ht8 : t8 = r8 + c7) :
    limbs58ToNat [r0, r1, r2, r3, r4, r5, r6, r7, t8] =
      limbs58ToNat [u0, t1, t2, t3, t4, t5, t6, t7, r8] := by
  simp only [limbs58ToNat_9]
  rw [hr7, ht8, hc7, limbs58_carry_step u7 r8, hu7]
  rw [hr6, hc6, limbs58_carry_step_nested u6 t7 r8, hu6]
  rw [hr5, hc5, limbs58_carry_step_nested u5 t6 _, hu5]
  rw [hr4, hc4, limbs58_carry_step_nested u4 t5 _, hu4]
  rw [hr3, hc3, limbs58_carry_step_nested u3 t4 _, hu3]
  rw [hr2, hc2, limbs58_carry_step_nested u2 t3 _, hu2]
  rw [hr1, hc1, limbs58_carry_step_nested u1 t2 _, hu1]
  rw [hr0, hc0, limbs58_carry_step_nested u0 t1 _]

/-- O(1)-term-size Mersenne carry-and-fold invariance lemma shared by `fe_reduce_weak`, `fe_mul`, and `fe_sqr`. -/
theorem carry_fold_from_eqs
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 c8 r8_init u0 r0 c0 u1 r1 c1 u2 r2 c2 u3 r3 c3
     u4 r4 c4 u5 r5 c5 u6 r6 c6 u7 r7 c7 t8f r8 c8_2 s0 out0 cs0 out1 : Nat}
    (hc8 : c8 = t8 / 2 ^ 57) (hr8i : r8_init = t8 % 2 ^ 57)
    (hu0 : u0 = t0 + c8) (hr0 : r0 = u0 % 2 ^ 58) (hc0 : c0 = u0 / 2 ^ 58)
    (hu1 : u1 = t1 + c0) (hr1 : r1 = u1 % 2 ^ 58) (hc1 : c1 = u1 / 2 ^ 58)
    (hu2 : u2 = t2 + c1) (hr2 : r2 = u2 % 2 ^ 58) (hc2 : c2 = u2 / 2 ^ 58)
    (hu3 : u3 = t3 + c2) (hr3 : r3 = u3 % 2 ^ 58) (hc3 : c3 = u3 / 2 ^ 58)
    (hu4 : u4 = t4 + c3) (hr4 : r4 = u4 % 2 ^ 58) (hc4 : c4 = u4 / 2 ^ 58)
    (hu5 : u5 = t5 + c4) (hr5 : r5 = u5 % 2 ^ 58) (hc5 : c5 = u5 / 2 ^ 58)
    (hu6 : u6 = t6 + c5) (hr6 : r6 = u6 % 2 ^ 58) (hc6 : c6 = u6 / 2 ^ 58)
    (hu7 : u7 = t7 + c6) (hr7 : r7 = u7 % 2 ^ 58) (hc7 : c7 = u7 / 2 ^ 58)
    (ht8f : t8f = r8_init + c7) (hr8 : r8 = t8f % 2 ^ 57) (hc82 : c8_2 = t8f / 2 ^ 57)
    (hs0 : s0 = r0 + c8_2) (hout0 : out0 = s0 % 2 ^ 58) (hcs0 : cs0 = s0 / 2 ^ 58)
    (hout1 : out1 = r1 + cs0) :
    limbs58ToNat [out0, out1, r2, r3, r4, r5, r6, r7, r8] % p521 =
      limbs58ToNat [t0, t1, t2, t3, t4, t5, t6, t7, t8] % p521 := by
  have h1 : limbs58ToNat [out0, out1, r2, r3, r4, r5, r6, r7, r8] =
      limbs58ToNat [s0, r1, r2, r3, r4, r5, r6, r7, r8] := by
    rw [hout0, hout1, hcs0]
    simp only [limbs58ToNat_9]
    exact limbs58_carry_step_nested s0 r1 _
  rw [h1, hs0, hc82, hr8, limbs58_p521_fold]
  rw [carry_chain_from_eqs hr0 hc0 hu1 hr1 hc1 hu2 hr2 hc2 hu3 hr3 hc3 hu4 hr4 hc4
        hu5 hr5 hc5 hu6 hr6 hc6 hu7 hr7 hc7 ht8f]
  rw [hu0, hc8, hr8i]
  exact limbs58_p521_fold t0 t1 t2 t3 t4 t5 t6 t7 t8

/-- Weak carry reduction `fe_reduce_weak`: panic-free for `FeBound 32 a`,
    returns a weak-reduced `Fe` congruent to `a` modulo `p521`. -/
@[step]
theorem fe_reduce_weak_spec (a : Fe) (ha : FeBound 32 a) :
    fe_reduce_weak a ⦃ r => FeWeak r ∧ feToNat r % p521 = feToNat a % p521 ⦄ := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  have hmax64 := u64_max_eq_pow
  unfold fe_reduce_weak
  step as ⟨i, hi⟩; subst hi
  step as ⟨c8, hc8, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc8
  have hbc8 : c8.val ≤ 32 := by omega
  step as ⟨r8_init, hr8_init, _⟩; rw [u64_and_mask57_val] at hr8_init
  have hbr8i : r8_init.val < 2 ^ 57 := by omega
  step as ⟨i1, hi1⟩; subst hi1
  step as ⟨t0, ht0⟩
  step as ⟨r0, hr0, _⟩; rw [u64_and_mask58_val] at hr0
  have hbr0 : r0.val < 2 ^ 58 := by omega
  step as ⟨c0, hc0, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc0
  have hbc0 : c0.val ≤ 33 := by omega
  step as ⟨i2, hi2⟩; subst hi2
  step as ⟨t1, ht1⟩
  step as ⟨r1, hr1, _⟩; rw [u64_and_mask58_val] at hr1
  have hbr1 : r1.val < 2 ^ 58 := by omega
  step as ⟨c1, hc1, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc1
  have hbc1 : c1.val ≤ 33 := by omega
  step as ⟨i3, hi3⟩; subst hi3
  step as ⟨t2, ht2⟩
  step as ⟨r2, hr2, _⟩; rw [u64_and_mask58_val] at hr2
  have hbr2 : r2.val < 2 ^ 58 := by omega
  step as ⟨c2, hc2, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc2
  have hbc2 : c2.val ≤ 33 := by omega
  step as ⟨i4, hi4⟩; subst hi4
  step as ⟨t3, ht3⟩
  step as ⟨r3, hr3, _⟩; rw [u64_and_mask58_val] at hr3
  have hbr3 : r3.val < 2 ^ 58 := by omega
  step as ⟨c3, hc3, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc3
  have hbc3 : c3.val ≤ 33 := by omega
  step as ⟨i5, hi5⟩; subst hi5
  step as ⟨t4, ht4⟩
  step as ⟨r4, hr4, _⟩; rw [u64_and_mask58_val] at hr4
  have hbr4 : r4.val < 2 ^ 58 := by omega
  step as ⟨c4, hc4, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc4
  have hbc4 : c4.val ≤ 33 := by omega
  step as ⟨i6, hi6⟩; subst hi6
  step as ⟨t5, ht5⟩
  step as ⟨r5, hr5, _⟩; rw [u64_and_mask58_val] at hr5
  have hbr5 : r5.val < 2 ^ 58 := by omega
  step as ⟨c5, hc5, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc5
  have hbc5 : c5.val ≤ 33 := by omega
  step as ⟨i7, hi7⟩; subst hi7
  step as ⟨t6, ht6⟩
  step as ⟨r6, hr6, _⟩; rw [u64_and_mask58_val] at hr6
  have hbr6 : r6.val < 2 ^ 58 := by omega
  step as ⟨c6, hc6, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc6
  have hbc6 : c6.val ≤ 33 := by omega
  step as ⟨i8, hi8⟩; subst hi8
  step as ⟨t7, ht7⟩
  step as ⟨r7, hr7, _⟩; rw [u64_and_mask58_val] at hr7
  have hbr7 : r7.val < 2 ^ 58 := by omega
  step as ⟨c7, hc7, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc7
  have hbc7 : c7.val ≤ 33 := by omega
  step as ⟨t8, ht8⟩
  step as ⟨r8, hr8, _⟩; rw [u64_and_mask57_val] at hr8
  have hbr8 : r8.val < 2 ^ 57 := by omega
  step as ⟨c8_2, hc8_2, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc8_2
  have hbc8_2 : c8_2.val ≤ 1 := by omega
  step as ⟨s0, hs0⟩
  step as ⟨out0, hout0, _⟩; rw [u64_and_mask58_val] at hout0
  have hbout0 : out0.val < 2 ^ 58 := by omega
  step as ⟨i9, hi9, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi9
  have hbi9 : i9.val ≤ 1 := by omega
  step as ⟨out1, hout1⟩
  have hbout1 : out1.val ≤ 2 ^ 58 := by omega
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Std.Array.make_val, List.getElem_cons_zero] using hbout0
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbout1
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbr2
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbr3
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbr4
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbr5
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbr6
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbr7
    · simpa only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hbr8
  · rw [feToNat_mk, feToNat_eq]
    exact carry_fold_from_eqs hc8 hr8_init ht0 hr0 hc0 ht1 hr1 hc1 ht2 hr2 hc2 ht3 hr3 hc3
      ht4 hr4 hc4 ht5 hr5 hc5 ht6 hr6 hc6 ht7 hr7 hc7 ht8 hr8 hc8_2 hs0 hout0 hi9 hout1

/-- Full canonical reduction `fe_canonicalize`: panic-free for `FeBound 32 a`,
    returns a strictly canonical `Fe` (`< p521`, mapping `p521 ↦ 0`) with
    `feToNat r = feToNat a % p521`. -/
@[step]
theorem fe_canonicalize_spec (a : Fe) (ha : FeBound 32 a) :
    fe_canonicalize a ⦃ r => FeCanonical r ∧ feToNat r = feToNat a % p521 ⦄ := by
  have hmax64 := u64_max_eq_pow
  have hsz64 := u64_size_eq
  unfold fe_canonicalize
  step as ⟨w, hwWeak, hwMod⟩
  rcases hwWeak with ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩
  -- Pass 2 with incremental O(1) bounds
  step as ⟨i, hi⟩; subst hi
  step as ⟨c8, hc8, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc8
  have hc8_0 : c8.val = 0 := by omega
  step as ⟨r8_0, hr8_0, _⟩; rw [u64_and_mask57_val] at hr8_0
  have hbr8_0 : r8_0.val < 2 ^ 57 := by omega
  step as ⟨i1, hi1⟩; subst hi1
  step as ⟨t0, ht0⟩
  step as ⟨r0, hr0, _⟩; rw [u64_and_mask58_val] at hr0
  have hbr0 : r0.val < 2 ^ 58 := by omega
  step as ⟨i2, hi2⟩; subst hi2
  step as ⟨i3, hi3, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi3
  have hi3_0 : i3.val = 0 := by omega
  step as ⟨t1, ht1⟩
  step as ⟨r1, hr1, _⟩; rw [u64_and_mask58_val] at hr1
  have hbr1 : r1.val < 2 ^ 58 := by omega
  step as ⟨i4, hi4⟩; subst hi4
  step as ⟨i5, hi5, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi5
  have hbi5 : i5.val ≤ 1 := by omega
  have hr1_if : i5.val = 1 → r1.val = 0 := by omega
  step as ⟨t2, ht2⟩
  step as ⟨r2, hr2, _⟩; rw [u64_and_mask58_val] at hr2
  have hbr2 : r2.val < 2 ^ 58 := by omega
  step as ⟨i6, hi6⟩; subst hi6
  step as ⟨i7, hi7, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi7
  have hbi7 : i7.val ≤ 1 := by omega
  have hi7_imp : i7.val = 1 → i5.val = 1 := by omega
  step as ⟨t3, ht3⟩
  step as ⟨r3, hr3, _⟩; rw [u64_and_mask58_val] at hr3
  have hbr3 : r3.val < 2 ^ 58 := by omega
  step as ⟨i8, hi8⟩; subst hi8
  step as ⟨i9, hi9, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi9
  have hbi9 : i9.val ≤ 1 := by omega
  have hi9_imp : i9.val = 1 → i7.val = 1 := by omega
  step as ⟨t4, ht4⟩
  step as ⟨r4, hr4, _⟩; rw [u64_and_mask58_val] at hr4
  have hbr4 : r4.val < 2 ^ 58 := by omega
  step as ⟨i10, hi10⟩; subst hi10
  step as ⟨i11, hi11, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi11
  have hbi11 : i11.val ≤ 1 := by omega
  have hi11_imp : i11.val = 1 → i9.val = 1 := by omega
  step as ⟨t5, ht5⟩
  step as ⟨r5, hr5, _⟩; rw [u64_and_mask58_val] at hr5
  have hbr5 : r5.val < 2 ^ 58 := by omega
  step as ⟨i12, hi12⟩; subst hi12
  step as ⟨i13, hi13, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi13
  have hbi13 : i13.val ≤ 1 := by omega
  have hi13_imp : i13.val = 1 → i11.val = 1 := by omega
  step as ⟨t6, ht6⟩
  step as ⟨r6, hr6, _⟩; rw [u64_and_mask58_val] at hr6
  have hbr6 : r6.val < 2 ^ 58 := by omega
  step as ⟨i14, hi14⟩; subst hi14
  step as ⟨i15, hi15, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi15
  have hbi15 : i15.val ≤ 1 := by omega
  have hi15_imp : i15.val = 1 → i13.val = 1 := by omega
  step as ⟨t7, ht7⟩
  step as ⟨r7, hr7, _⟩; rw [u64_and_mask58_val] at hr7
  have hbr7 : r7.val < 2 ^ 58 := by omega
  step as ⟨i16, hi16, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi16
  have hbi16 : i16.val ≤ 1 := by omega
  have hi16_imp : i16.val = 1 → i15.val = 1 := by omega
  step as ⟨t8, ht8⟩
  step as ⟨r8, hr8, _⟩; rw [u64_and_mask57_val] at hr8
  have hbr8 : r8.val < 2 ^ 57 := by omega
  step as ⟨c, hc, _⟩; rw [Nat.shiftRight_eq_div_pow] at hc
  have hbc : c.val ≤ 1 := by omega
  have hc_imp_r1 : c.val = 1 → r1.val = 0 ∧ r8.val = 0 := by
    intro hc1
    have h16 : i16.val = 1 := by omega
    have h15 := hi16_imp h16
    have h13 := hi15_imp h15
    have h11 := hi13_imp h13
    have h9  := hi11_imp h11
    have h7  := hi9_imp h9
    have h5  := hi7_imp h7
    exact ⟨hr1_if h5, by omega⟩
  -- Pass 2 congruence (O(1) size!)
  have hpass2_val :
      limbs58ToNat [r0.val + c.val, r1.val, r2.val, r3.val, r4.val, r5.val, r6.val, r7.val, r8.val] % p521 =
        feToNat w % p521 := by
    rw [hc, hr8, limbs58_p521_fold]
    rw [carry_chain_from_eqs hr0 hi3 ht1 hr1 hi5 ht2 hr2 hi7 ht3 hr3 hi9 ht4 hr4 hi11
          ht5 hr5 hi13 ht6 hr6 hi15 ht7 hr7 hi16 ht8]
    rw [ht0, hc8, hr8_0, feToNat_eq]
    exact limbs58_p521_fold _ _ _ _ _ _ _ _ _
  -- Clear Pass 2 carry internals so Pass 3 is blazingly fast!
  clear hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hc8 hc8_0 hr8_0 hbr8_0 ht0 hr0 hi3 hi3_0
    ht1 hr1 hi5 hbi5 hr1_if ht2 hr2 hi7 hbi7 hi7_imp ht3 hr3 hi9 hbi9 hi9_imp
    ht4 hr4 hi11 hbi11 hi11_imp ht5 hr5 hi13 hbi13 hi13_imp ht6 hr6 hi15 hbi15 hi15_imp
    ht7 hr7 hi16 hbi16 hi16_imp ht8 hr8 hc
  -- Pass 3 with incremental O(1) bounds
  step as ⟨u0, hu0⟩
  step as ⟨r01, hr01, _⟩; rw [u64_and_mask58_val] at hr01
  have hr01_lt : r01.val < 2 ^ 58 := by omega
  step as ⟨i17, hi17, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi17
  have hbi17 : i17.val ≤ 1 := by omega
  have hi17_imp : i17.val = 1 → c.val = 1 := by omega
  step as ⟨u1, hu1⟩
  step as ⟨r11, hr11, _⟩; rw [u64_and_mask58_val] at hr11
  have hr11_lt : r11.val < 2 ^ 58 := by omega
  step as ⟨i18, hi18, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi18
  have hi18_0 : i18.val = 0 := by
    by_cases h : i17.val = 0
    · omega
    · have h1 : i17.val = 1 := by omega
      have ⟨hr1_0, _⟩ := hc_imp_r1 (hi17_imp h1)
      omega
  step as ⟨u2, hu2⟩
  step as ⟨r21, hr21, _⟩; rw [u64_and_mask58_val] at hr21
  have hr21_lt : r21.val < 2 ^ 58 := by omega
  step as ⟨i19, hi19, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi19
  have hi19_0 : i19.val = 0 := by omega
  step as ⟨u3, hu3⟩
  step as ⟨r31, hr31, _⟩; rw [u64_and_mask58_val] at hr31
  have hr31_lt : r31.val < 2 ^ 58 := by omega
  step as ⟨i20, hi20, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi20
  have hi20_0 : i20.val = 0 := by omega
  step as ⟨u4, hu4⟩
  step as ⟨r41, hr41, _⟩; rw [u64_and_mask58_val] at hr41
  have hr41_lt : r41.val < 2 ^ 58 := by omega
  step as ⟨i21, hi21, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi21
  have hi21_0 : i21.val = 0 := by omega
  step as ⟨u5, hu5⟩
  step as ⟨r51, hr51, _⟩; rw [u64_and_mask58_val] at hr51
  have hr51_lt : r51.val < 2 ^ 58 := by omega
  step as ⟨i22, hi22, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi22
  have hi22_0 : i22.val = 0 := by omega
  step as ⟨u6, hu6⟩
  step as ⟨r61, hr61, _⟩; rw [u64_and_mask58_val] at hr61
  have hr61_lt : r61.val < 2 ^ 58 := by omega
  step as ⟨i23, hi23, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi23
  have hi23_0 : i23.val = 0 := by omega
  step as ⟨u7, hu7⟩
  step as ⟨r71, hr71, _⟩; rw [u64_and_mask58_val] at hr71
  have hr71_lt : r71.val < 2 ^ 58 := by omega
  step as ⟨i24, hi24, _⟩; rw [Nat.shiftRight_eq_div_pow] at hi24
  have hi24_0 : i24.val = 0 := by omega
  step as ⟨i25, hi25⟩
  have hi25_lt : i25.val < 2 ^ 57 := by omega
  step as ⟨r81, hr81, _⟩; rw [u64_and_mask57_val] at hr81
  have hr81_eq : r81.val = i25.val := by rw [hr81]; exact Nat.mod_eq_of_lt hi25_lt
  have hr81_lt : r81.val < 2 ^ 57 := by omega
  have hpass3_val :
      limbs58ToNat [r01.val, r11.val, r21.val, r31.val, r41.val, r51.val, r61.val, r71.val, r81.val] % p521 =
        feToNat w % p521 := by
    rw [hr81_eq, carry_chain_from_eqs hr01 hi17 hu1 hr11 hi18 hu2 hr21 hi19 hu3 hr31 hi20
          hu4 hr41 hi21 hu5 hr51 hi22 hu6 hr61 hi23 hu7 hr71 hi24 hi25, hu0]
    exact hpass2_val
  clear hbr0 hbr1 hbr2 hbr3 hbr4 hbr5 hbr6 hbr7 hbr8 hbc hc_imp_r1 hpass2_val
    hu0 hr01 hi17 hbi17 hi17_imp hu1 hr11 hi18 hi18_0 hu2 hr21 hi19 hi19_0
    hu3 hr31 hi20 hi20_0 hu4 hr41 hi21 hi21_0 hu5 hr51 hi22 hi22_0
    hu6 hr61 hi23 hi23_0 hu7 hr71 hi24 hi24_0 hi25 hi25_lt hr81 hr81_eq
  -- Final map p -> 0
  step as ⟨i26, hi26, _⟩; step as ⟨i27, hi27, _⟩; step as ⟨i28, hi28, _⟩
  step as ⟨i29, hi29, _⟩; step as ⟨i30, hi30, _⟩; step as ⟨i31, hi31, _⟩
  step as ⟨i32, hi32, _⟩
  step as ⟨i33, hi33, _⟩
  step as ⟨i34, hi34, _⟩
  step as ⟨all, hall, _⟩
  step as ⟨i35, hi35⟩
  step as ⟨is_p, his_p, _⟩; rw [Nat.shiftRight_eq_div_pow] at his_p
  have hi33_val : i33.val = 2 ^ 57 := by
    rw [hi33, hsz64, Nat.shiftLeft_eq]; decide
  have hi34_val : i34.val = r81.val + 2 ^ 57 := by
    rw [hi34, UScalar.val_or, hi33_val]
    exact nat_or_pow57_eq_add hr81_lt
  have h26 := nat_and_eq_pow_sub_one_iff 58 r01.val r11.val hr01_lt hr11_lt
  have h27 := nat_and_eq_pow_sub_one_iff 58 _ r21.val h26.1 hr21_lt
  have h28 := nat_and_eq_pow_sub_one_iff 58 _ r31.val h27.1 hr31_lt
  have h29 := nat_and_eq_pow_sub_one_iff 58 _ r41.val h28.1 hr41_lt
  have h30 := nat_and_eq_pow_sub_one_iff 58 _ r51.val h29.1 hr51_lt
  have h31 := nat_and_eq_pow_sub_one_iff 58 _ r61.val h30.1 hr61_lt
  have h32 := nat_and_eq_pow_sub_one_iff 58 _ r71.val h31.1 hr71_lt
  have hall_and := nat_and_eq_pow_sub_one_iff 58 _ i34.val h32.1 (by omega)
  have hall_eq : all.val = (((((((r01.val &&& r11.val) &&& r21.val) &&& r31.val) &&& r41.val) &&& r51.val) &&& r61.val) &&& r71.val) &&& i34.val := by
    simp only [hall, hi32, hi31, hi30, hi29, hi28, hi27, hi26, UScalar.val_and]
  have hall_lt : all.val < 2 ^ 58 := by rw [hall_eq]; exact hall_and.1
  have hi35_val : i35.val = all.val + 1 := by
    rw [hi35, core.num.U64.wrapping_add_val_eq, uscalar_u64_size_eq]
    have h1 : (1#u64).val = 1 := rfl
    rw [h1]; exact Nat.mod_eq_of_lt (by omega)
  have his_p_val : is_p.val = (all.val + 1) / 2 ^ 58 := by rw [his_p, hi35_val]
  have his_p_bit : is_p.val = 0 ∨ is_p.val = 1 := by omega
  have his_p_iff : is_p.val = 1 ↔
      r01.val = 2 ^ 58 - 1 ∧ r11.val = 2 ^ 58 - 1 ∧ r21.val = 2 ^ 58 - 1 ∧
      r31.val = 2 ^ 58 - 1 ∧ r41.val = 2 ^ 58 - 1 ∧ r51.val = 2 ^ 58 - 1 ∧
      r61.val = 2 ^ 58 - 1 ∧ r71.val = 2 ^ 58 - 1 ∧ r81.val = 2 ^ 57 - 1 := by
    have h1 : is_p.val = 1 ↔ all.val = 2 ^ 58 - 1 := by omega
    rw [h1, hall_eq, hall_and.2, h32.2, h31.2, h30.2, h29.2, h28.2, h27.2, h26.2]
    omega
  have hV_le : limbs58ToNat [r01.val, r11.val, r21.val, r31.val, r41.val, r51.val, r61.val, r71.val, r81.val] ≤ p521 := by
    rw [limbs58ToNat_9, p521]; omega
  have hV_eq_p_iff :
      limbs58ToNat [r01.val, r11.val, r21.val, r31.val, r41.val, r51.val, r61.val, r71.val, r81.val] = p521 ↔
        is_p.val = 1 := by
    rw [his_p_iff, limbs58ToNat_9, p521]
    omega
  step as ⟨i36, hi36_0, hi36_1⟩
  step as ⟨keep, hkeep_eq⟩
  step as ⟨i37, hi37, _⟩; step as ⟨i38, hi38, _⟩; step as ⟨i39, hi39, _⟩
  step as ⟨i40, hi40, _⟩; step as ⟨i41, hi41, _⟩; step as ⟨i42, hi42, _⟩
  step as ⟨i43, hi43, _⟩; step as ⟨i44, hi44, _⟩; step as ⟨i45, hi45, _⟩
  rcases his_p_bit with h0 | h1
  · have hkeep : keep.bv = BitVec.allOnes 64 := by
      have hm := (hi36_0 h0).2
      simp only [hkeep_eq, UScalar.bv_not, hm]; decide
    have hmask : ∀ (x : Std.U64), (x &&& keep).val = x.val := by
      intro x; change (x.bv &&& keep.bv).toNat = x.bv.toNat; rw [hkeep, bv64_and_allOnes]
    have hV_lt : limbs58ToNat [r01.val, r11.val, r21.val, r31.val, r41.val, r51.val, r61.val, r71.val, r81.val] < p521 := by
      have hne : ¬ (limbs58ToNat [r01.val, r11.val, r21.val, r31.val, r41.val, r51.val, r61.val, r71.val, r81.val] = p521) := by
        rw [hV_eq_p_iff]; omega
      omega
    have hfe : feToNat { limbs := Std.Array.make 9#usize [i37, i38, i39, i40, i41, i42, i43, i44, i45] } =
        limbs58ToNat [r01.val, r11.val, r21.val, r31.val, r41.val, r51.val, r61.val, r71.val, r81.val] := by
      rw [feToNat_mk, hi37, hi38, hi39, hi40, hi41, hi42, hi43, hi44, hi45]
      simp only [hmask]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Std.Array.make_val, List.getElem_cons_zero, hi37, hmask]; exact hr01_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi38, hmask]; exact hr11_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi39, hmask]; exact hr21_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi40, hmask]; exact hr31_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi41, hmask]; exact hr41_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi42, hmask]; exact hr51_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi43, hmask]; exact hr61_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi44, hmask]; exact hr71_lt
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi45, hmask]; exact hr81_lt
    · rw [hfe]; exact hV_lt
    · rw [hfe, ← Nat.mod_eq_of_lt hV_lt, hpass3_val, hwMod]
  · have hkeep : keep.bv = 0#64 := by
      have hm := hi36_1 h1
      simp only [hkeep_eq, UScalar.bv_not, hm]; decide
    have hmask : ∀ (x : Std.U64), (x &&& keep).val = 0 := by
      intro x; change (x.bv &&& keep.bv).toNat = 0; rw [hkeep, bv64_and_zero]; rfl
    have hV_eq_p : limbs58ToNat [r01.val, r11.val, r21.val, r31.val, r41.val, r51.val, r61.val, r71.val, r81.val] = p521 :=
      hV_eq_p_iff.mpr h1
    have hfe0 : feToNat { limbs := Std.Array.make 9#usize [i37, i38, i39, i40, i41, i42, i43, i44, i45] } = 0 := by
      rw [feToNat_mk, hi37, hi38, hi39, hi40, hi41, hi42, hi43, hi44, hi45]
      simp only [hmask, limbs58ToNat, limbsToNat]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Std.Array.make_val, List.getElem_cons_zero, hi37, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi38, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi39, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi40, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi41, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi42, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi43, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi44, hmask]; decide
    · simp only [Std.Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hi45, hmask]; decide
    · rw [hfe0]; exact p521_pos
    · rw [hfe0, ← hwMod, ← hpass3_val, hV_eq_p, Nat.mod_self]

/-- Constant-time equality `fe_ct_eq`: returns `1` iff `feToNat a % p521 = feToNat b % p521`, else `0`. -/
@[step]
theorem fe_ct_eq_spec (a b : Fe) (ha : FeBound 32 a) (hb : FeBound 32 b) :
    fe_ct_eq a b ⦃ r =>
      (r.val = 0 ∨ r.val = 1) ∧
      (r.val = 1 ↔ feToNat a % p521 = feToNat b % p521) ∧
      (r.val = 0 ↔ feToNat a % p521 ≠ feToNat b % p521) ⦄ := by
  unfold fe_ct_eq
  step as ⟨ca, hcaCan, hcaVal⟩
  step as ⟨cb, hcbCan, hcbVal⟩
  step*
  have hdiff : diff.val = 0 ↔ ca = cb := by
    have hval : diff.val =
        (((((((((ca.limbs.val[0]'(by simp)).val ^^^ (cb.limbs.val[0]'(by simp)).val) |||
          ((ca.limbs.val[1]'(by simp)).val ^^^ (cb.limbs.val[1]'(by simp)).val)) |||
          ((ca.limbs.val[2]'(by simp)).val ^^^ (cb.limbs.val[2]'(by simp)).val)) |||
          ((ca.limbs.val[3]'(by simp)).val ^^^ (cb.limbs.val[3]'(by simp)).val)) |||
          ((ca.limbs.val[4]'(by simp)).val ^^^ (cb.limbs.val[4]'(by simp)).val)) |||
          ((ca.limbs.val[5]'(by simp)).val ^^^ (cb.limbs.val[5]'(by simp)).val)) |||
          ((ca.limbs.val[6]'(by simp)).val ^^^ (cb.limbs.val[6]'(by simp)).val)) |||
          ((ca.limbs.val[7]'(by simp)).val ^^^ (cb.limbs.val[7]'(by simp)).val)) |||
          ((ca.limbs.val[8]'(by simp)).val ^^^ (cb.limbs.val[8]'(by simp)).val) := by
      simp only [diff_post, i30_post, i26_post, i22_post, i18_post, i14_post, i10_post, i6_post,
        i2_post, i5_post, i9_post, i13_post, i17_post, i21_post, i25_post, i29_post, i33_post,
        UScalar.val_or, UScalar.val_xor, i_post, i1_post, i3_post, i4_post, i7_post, i8_post,
        i11_post, i12_post, i15_post, i16_post, i19_post, i20_post, i23_post, i24_post,
        i27_post, i28_post, i31_post, i32_post]
    rw [hval]
    simp only [nat_or_eq_zero, nat_xor_eq_zero]
    constructor
    · intro h
      apply fe_ext <;> apply u64_eq_of_val <;> omega
    · intro h; subst h; simp
  have hce : ca = cb ↔ feToNat a % p521 = feToNat b % p521 := by
    constructor
    · intro h; rw [← hcaVal, ← hcbVal, h]
    · intro h; exact fe_canonical_unique hcaCan hcbCan (by rw [hcaVal, hcbVal, h])
  grind

/-! ## Addition, Subtraction, and Small-Constant Multiplication -/

private theorem limbs58_add_pointwise
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) :
    limbs58ToNat [a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7, a8 + b8] =
      limbs58ToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8] +
      limbs58ToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8] := by
  simp only [limbs58ToNat_9]; ring

private theorem limbs58_mul_const
    (c a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    limbs58ToNat [c * a0, c * a1, c * a2, c * a3, c * a4, c * a5, c * a6, c * a7, c * a8] =
      c * limbs58ToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  simp only [limbs58ToNat_9]; ring

private theorem limbs58_p521_mul (m : Nat) :
    limbs58ToNat [m * (2 ^ 58 - 1), m * (2 ^ 58 - 1), m * (2 ^ 58 - 1), m * (2 ^ 58 - 1),
                  m * (2 ^ 58 - 1), m * (2 ^ 58 - 1), m * (2 ^ 58 - 1), m * (2 ^ 58 - 1),
                  m * (2 ^ 57 - 1)] = m * p521 := by
  rw [limbs58_mul_const]
  have h : limbs58ToNat [2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1,
                         2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 57 - 1] = p521 := by
    simp only [limbs58ToNat_9, p521]; decide
  rw [h]

private theorem limbs58_sub_bias_mod (m : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat)
    (h0 : b0 ≤ a0 + m * (2 ^ 58 - 1)) (h1 : b1 ≤ a1 + m * (2 ^ 58 - 1))
    (h2 : b2 ≤ a2 + m * (2 ^ 58 - 1)) (h3 : b3 ≤ a3 + m * (2 ^ 58 - 1))
    (h4 : b4 ≤ a4 + m * (2 ^ 58 - 1)) (h5 : b5 ≤ a5 + m * (2 ^ 58 - 1))
    (h6 : b6 ≤ a6 + m * (2 ^ 58 - 1)) (h7 : b7 ≤ a7 + m * (2 ^ 58 - 1))
    (h8 : b8 ≤ a8 + m * (2 ^ 57 - 1)) :
    limbs58ToNat [a0 + m * (2 ^ 58 - 1) - b0, a1 + m * (2 ^ 58 - 1) - b1,
                  a2 + m * (2 ^ 58 - 1) - b2, a3 + m * (2 ^ 58 - 1) - b3,
                  a4 + m * (2 ^ 58 - 1) - b4, a5 + m * (2 ^ 58 - 1) - b5,
                  a6 + m * (2 ^ 58 - 1) - b6, a7 + m * (2 ^ 58 - 1) - b7,
                  a8 + m * (2 ^ 57 - 1) - b8] % p521 =
      fsub p521 (limbs58ToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8])
                (limbs58ToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8]) := by
  set A := limbs58ToNat [a0, a1, a2, a3, a4, a5, a6, a7, a8]
  set B := limbs58ToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8]
  set D := limbs58ToNat [a0 + m * (2 ^ 58 - 1) - b0, a1 + m * (2 ^ 58 - 1) - b1,
                         a2 + m * (2 ^ 58 - 1) - b2, a3 + m * (2 ^ 58 - 1) - b3,
                         a4 + m * (2 ^ 58 - 1) - b4, a5 + m * (2 ^ 58 - 1) - b5,
                         a6 + m * (2 ^ 58 - 1) - b6, a7 + m * (2 ^ 58 - 1) - b7,
                         a8 + m * (2 ^ 57 - 1) - b8]
  have hDB : D + B = A + m * p521 := by
    rw [← limbs58_p521_mul m]
    dsimp only [D, A, B]
    simp only [limbs58ToNat_9]
    omega
  have hlt : fsub p521 A B < p521 := fsub_lt p521_pos
  rw [← Nat.mod_eq_of_lt hlt, nat_mod_eq_iff_int_emod_eq, fsub_int_emod p521_pos]
  have hInt : (D : Int) = ((A : Int) - (B : Int)) + (p521 : Int) * (m : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hDB
    simp only [Nat.cast_add, Nat.cast_mul, Int.mul_comm (m : Int)] at this
    omega
  rw [hInt, Int.add_mul_emod_self_left]

/-- Unreduced field addition `fe_add_unreduced`. -/
@[step]
theorem fe_add_unreduced_spec {ka kb : Nat} (a b : Fe)
    (ha : FeBound ka a) (hb : FeBound kb b) (hk : ka + kb ≤ 63) :
    fe_add_unreduced a b ⦃ r =>
      FeBound (ka + kb) r ∧ feToNat r = feToNat a + feToNat b ⦄ := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  have hmax64 := u64_max_eq_pow
  unfold fe_add_unreduced
  step as ⟨i, hi⟩; subst hi; step as ⟨i1, hi1⟩; subst hi1; step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩; subst hi3; step as ⟨i4, hi4⟩; subst hi4; step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩; subst hi6; step as ⟨i7, hi7⟩; subst hi7; step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩; subst hi9; step as ⟨i10, hi10⟩; subst hi10; step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩; subst hi12; step as ⟨i13, hi13⟩; subst hi13; step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩; subst hi15; step as ⟨i16, hi16⟩; subst hi16; step as ⟨i17, hi17⟩
  step as ⟨i18, hi18⟩; subst hi18; step as ⟨i19, hi19⟩; subst hi19; step as ⟨i20, hi20⟩
  step as ⟨i21, hi21⟩; subst hi21; step as ⟨i22, hi22⟩; subst hi22; step as ⟨i23, hi23⟩
  step as ⟨i24, hi24⟩; subst hi24; step as ⟨i25, hi25⟩; subst hi25; step as ⟨i26, hi26⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Std.Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [Nat.add_mul]; omega
  · rw [feToNat_mk, feToNat_eq, feToNat_eq, ← limbs58_add_pointwise]
    simp only [hi2, hi5, hi8, hi11, hi14, hi17, hi20, hi23, hi26]

/-- Field addition `fe_add`: panic-free for `FeBound ka a`, `FeBound kb b` (`ka + kb ≤ 32`),
    returns weak-reduced `Fe` matching `NistP521.fadd p521`. -/
@[step]
theorem fe_add_spec {ka kb : Nat} (a b : Fe)
    (ha : FeBound ka a) (hb : FeBound kb b) (hk : ka + kb ≤ 32) :
    fe_add a b ⦃ r =>
      FeWeak r ∧ feToNat r % p521 = fadd p521 (feToNat a) (feToNat b) ⦄ := by
  unfold fe_add
  step as ⟨s, hsB, hsVal⟩
  have hs32 : FeBound 32 s := hsB.mono hk
  step as ⟨r, hrW, hrMod⟩
  exact ⟨hrW, by rw [hrMod, hsVal, fadd]⟩

/-! ### Helper specs for `fe_sub_2p` constants -/

@[step] private theorem p2_58_spec : fe_sub_2p.P2_58 ⦃ v => v.val = 2 * (2 ^ 58 - 1) ⦄ := by
  unfold fe_sub_2p.P2_58
  step as ⟨v, hv⟩
  · rw [mask58_val, U64.max_eq]; decide
  rw [hv, mask58_val]

@[step] private theorem p2_57_spec : fe_sub_2p.P2_57 ⦃ v => v.val = 2 * (2 ^ 57 - 1) ⦄ := by
  unfold fe_sub_2p.P2_57
  step as ⟨v, hv⟩
  · rw [mask57_val, U64.max_eq]; decide
  rw [hv, mask57_val]

/-- Unreduced subtraction `fe_sub_2p`: computes `a - b + 2*p`, panic-free for `ka ≤ 61, kb ≤ 1`. -/
@[step]
theorem fe_sub_2p_spec {ka kb : Nat} (a b : Fe)
    (ha : FeBound ka a) (hb : FeBound kb b) (hka : ka ≤ 61) (hkb : kb ≤ 1) :
    fe_sub_2p a b ⦃ r =>
      FeBound (ka + 2) r ∧ feToNat r % p521 = fsub p521 (feToNat a) (feToNat b) ⦄ := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  have hmax64 := u64_max_eq_pow
  unfold fe_sub_2p
  step as ⟨i, hi⟩; subst hi; step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩; subst hi3; step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩; subst hi5; step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩; subst hi7; step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩; subst hi9; step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩; subst hi11; step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩; subst hi13; step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩; subst hi15; step as ⟨i16, hi16⟩
  step as ⟨i17, hi17⟩; subst hi17; step as ⟨i18, hi18⟩
  step as ⟨i19, hi19⟩; subst hi19; step as ⟨i20, hi20⟩
  step as ⟨i21, hi21⟩; subst hi21; step as ⟨i22, hi22⟩
  step as ⟨i23, hi23⟩; subst hi23; step as ⟨i24, hi24⟩
  step as ⟨i25, hi25⟩; subst hi25; step as ⟨i26, hi26⟩
  step as ⟨i27, hi27⟩; subst hi27; step as ⟨i28, hi28⟩
  step as ⟨i29, hi29⟩; subst hi29; step as ⟨i30, hi30⟩
  step as ⟨i31, hi31⟩; subst hi31; step as ⟨i32, hi32⟩
  step as ⟨i33, hi33⟩; subst hi33; step as ⟨i34, hi34⟩
  step as ⟨i35, hi35⟩
  step as ⟨i36, hi36⟩; subst hi36; step as ⟨i37, hi37⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Std.Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [Nat.add_mul]; omega
  · rw [feToNat_mk, feToNat_eq, feToNat_eq]
    have hsub := limbs58_sub_bias_mod 2
      (a.limbs.val[0]'(by simp)).val (a.limbs.val[1]'(by simp)).val (a.limbs.val[2]'(by simp)).val
      (a.limbs.val[3]'(by simp)).val (a.limbs.val[4]'(by simp)).val (a.limbs.val[5]'(by simp)).val
      (a.limbs.val[6]'(by simp)).val (a.limbs.val[7]'(by simp)).val (a.limbs.val[8]'(by simp)).val
      (b.limbs.val[0]'(by simp)).val (b.limbs.val[1]'(by simp)).val (b.limbs.val[2]'(by simp)).val
      (b.limbs.val[3]'(by simp)).val (b.limbs.val[4]'(by simp)).val (b.limbs.val[5]'(by simp)).val
      (b.limbs.val[6]'(by simp)).val (b.limbs.val[7]'(by simp)).val (b.limbs.val[8]'(by simp)).val
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [hi4, hi8, hi12, hi16, hi20, hi24, hi28, hi32, hi37,
      hi2, hi6, hi10, hi14, hi18, hi22, hi26, hi30, hi35, hi1, hi34]
    exact hsub

/-- Field subtraction `fe_sub`: panic-free for `FeBound ka a` (`ka ≤ 30`) and `FeBound 1 b`,
    returns weak-reduced `Fe` matching `NistP521.fsub p521`. -/
@[step]
theorem fe_sub_spec {ka : Nat} (a b : Fe)
    (ha : FeBound ka a) (hb : FeBound 1 b) (hka : ka ≤ 30) :
    fe_sub a b ⦃ r =>
      FeWeak r ∧ feToNat r % p521 = fsub p521 (feToNat a) (feToNat b) ⦄ := by
  unfold fe_sub
  step as ⟨d, hdB, hdMod⟩
  exact WP.spec_mono (fe_reduce_weak_spec d (hdB.mono (by omega)))
    (fun r ⟨hrW, hrMod⟩ => ⟨hrW, by rw [hrMod, hdMod]⟩)

/-- Unreduced multiply by 3 (`fe_mul3_unreduced`). -/
@[step]
theorem fe_mul3_unreduced_spec {k : Nat} (a : Fe) (ha : FeBound k a) (hk : k ≤ 21) :
    fe_mul3_unreduced a ⦃ r => FeBound (3 * k) r ∧ feToNat r = 3 * feToNat a ⦄ := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  have hmax64 := u64_max_eq_pow
  unfold fe_mul3_unreduced
  step as ⟨i, hi⟩; subst hi; step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩; subst hi2; step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩; subst hi4; step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩; subst hi6; step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩; subst hi8; step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩; subst hi10; step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩; subst hi12; step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩; subst hi14; step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩; subst hi16; step as ⟨i17, hi17⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Std.Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [Nat.mul_assoc]; omega
  · rw [feToNat_mk, feToNat_eq, ← limbs58_mul_const]
    congr 1
    simp only [hi1, hi3, hi5, hi7, hi9, hi11, hi13, hi15, hi17, Nat.mul_comm]

end P521Codec
