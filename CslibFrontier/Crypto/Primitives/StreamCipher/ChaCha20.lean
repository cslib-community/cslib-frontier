/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# ChaCha20 stream cipher (RFC 8439)

This module formalizes the IETF ChaCha20 block function and stream cipher from [RFC8439],
Sections 2.1–2.4, over `Cslib.Crypto.Byte` and `Cslib.Crypto.FixedBytes`.

The 16-word internal state is represented as the flat structure
`Cslib.Crypto.ChaCha20.ChaCha20State` with 32-bit words stored in `ℕ` modulo `2 ^ 32`, and
multi-block encryption is defined by structural recursion over the block count so that kernel
`decide` reduces concrete RFC 8439 evaluations directly without well-founded recursion overhead.

As a deliberate model boundary, this module is a total executable byte-level specification of
[RFC8439], Sections 2.1–2.4 (reducing the `ℕ` block counter modulo `2 ^ 32` when initializing the
state); it does not model constant-time execution, machine cost, or a computational PRF/CPA
security proof.

## Main definitions

* `Cslib.Crypto.ChaCha20.QuarterRoundWords`: four 32-bit words output by a quarter round.
* `Cslib.Crypto.ChaCha20.ChaCha20State`: the 16-word (4 × 4) ChaCha20 matrix state.
* `Cslib.Crypto.ChaCha20.quarterRound`: the RFC 8439 Section 2.1 quarter round.
* `Cslib.Crypto.ChaCha20.innerBlock`: one double round (four column and four diagonal quarter
  rounds; RFC 8439 Section 2.3.1).
* `Cslib.Crypto.ChaCha20.chacha20Block`: the 20-round ChaCha20 block function producing 64
  little-endian keystream bytes (RFC 8439 Section 2.3).
* `Cslib.Crypto.ChaCha20.chacha20Encrypt`: the RFC 8439 Section 2.4 stream-XOR encryption and
  decryption function.

## Main results

* `Cslib.Crypto.ChaCha20.length_chacha20Block`: every ChaCha20 keystream block has length `64`.
* `Cslib.Crypto.ChaCha20.length_chacha20Encrypt`: ChaCha20 encryption preserves message length.
* `Cslib.Crypto.ChaCha20.chacha20Encrypt_involutive`: applying `chacha20Encrypt` twice with the
  same key, initial counter, and nonce recovers the original plaintext byte list.
* `Cslib.Crypto.ChaCha20.chacha20Encrypt_append_of_mod_eq_zero`: encryption splits across any
  64-byte-aligned prefix by advancing the block counter.

## References

* [Y. Nir and A. Langley, *ChaCha20 and Poly1305 for IETF Protocols*, RFC 8439, June 2018][RFC8439],
  Sections 2.1–2.4.
-/

@[expose] public section

namespace Cslib.Crypto.ChaCha20

open Cslib.Crypto

/-- The four 32-bit words returned by a single ChaCha20 quarter round. -/
@[ext]
structure QuarterRoundWords where
  /-- First word `a`. -/
  a : ℕ
  /-- Second word `b`. -/
  b : ℕ
  /-- Third word `c`. -/
  c : ℕ
  /-- Fourth word `d`. -/
  d : ℕ
  deriving DecidableEq, Repr

/-- The 16-word ChaCha20 4 × 4 matrix state in row-major index order `w0` through `w15`. -/
@[ext]
structure ChaCha20State where
  /-- Word 0 (row 0, column 0; constant `"expa"`). -/
  w0 : ℕ
  /-- Word 1 (row 0, column 1; constant `"nd 3"`). -/
  w1 : ℕ
  /-- Word 2 (row 0, column 2; constant `"2-by"`). -/
  w2 : ℕ
  /-- Word 3 (row 0, column 3; constant `"te k"`). -/
  w3 : ℕ
  /-- Word 4 (key word 0). -/
  w4 : ℕ
  /-- Word 5 (key word 1). -/
  w5 : ℕ
  /-- Word 6 (key word 2). -/
  w6 : ℕ
  /-- Word 7 (key word 3). -/
  w7 : ℕ
  /-- Word 8 (key word 4). -/
  w8 : ℕ
  /-- Word 9 (key word 5). -/
  w9 : ℕ
  /-- Word 10 (key word 6). -/
  w10 : ℕ
  /-- Word 11 (key word 7). -/
  w11 : ℕ
  /-- Word 12 (32-bit block counter). -/
  w12 : ℕ
  /-- Word 13 (nonce word 0). -/
  w13 : ℕ
  /-- Word 14 (nonce word 1). -/
  w14 : ℕ
  /-- Word 15 (nonce word 2). -/
  w15 : ℕ
  deriving DecidableEq, Repr

/-- Bitwise XOR of two bytes in `Cslib.Crypto.Byte`. -/
def byteXor (x y : Byte) : Byte :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

/-- XORing a byte with itself yields zero. -/
@[simp, scoped grind =] theorem byteXor_self (x : Byte) : byteXor x x = 0 :=
  Fin.ext (Nat.xor_self x.val)

/-- XORing a byte with zero on the right is the identity. -/
@[simp, scoped grind =] theorem byteXor_zero (x : Byte) : byteXor x 0 = x :=
  Fin.ext (Nat.xor_zero x.val)

/-- XORing a byte with zero on the left is the identity. -/
@[simp, scoped grind =] theorem zero_byteXor (x : Byte) : byteXor 0 x = x :=
  Fin.ext (Nat.zero_xor x.val)

/-- Bytewise XOR is commutative. -/
theorem byteXor_comm (x y : Byte) : byteXor x y = byteXor y x :=
  Fin.ext (Nat.xor_comm x.val y.val)

/-- Bytewise XOR is associative. -/
theorem byteXor_assoc (x y z : Byte) : byteXor (byteXor x y) z = byteXor x (byteXor y z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

/-- XORing twice with the same byte on the right cancels. -/
@[simp, scoped grind =] theorem byteXor_cancel_right (x y : Byte) :
    byteXor (byteXor x y) y = x := by
  rw [byteXor_assoc, byteXor_self, byteXor_zero]

/-- XORing twice with the same byte on the left cancels. -/
@[simp, scoped grind =] theorem byteXor_cancel_left (x y : Byte) :
    byteXor x (byteXor x y) = y := by
  rw [← byteXor_assoc, byteXor_self, zero_byteXor]

/-- 32-bit circular left rotation by `k` bits (`0 < k < 32`) on the low 32 bits of `x`. -/
def rotl32 (x k : ℕ) : ℕ :=
  let v := x % 0x100000000
  ((v <<< k) % 0x100000000) ||| (v >>> (32 - k))

/-- `rotl32 x k` always fits in 32 bits. -/
theorem rotl32_lt (x k : ℕ) : rotl32 x k < 2 ^ 32 := by
  unfold rotl32
  have h1 : ((x % 0x100000000) <<< k) % 0x100000000 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : (x % 0x100000000) >>> (32 - k) < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  exact Nat.or_lt_two_pow h1 h2

scoped grind_pattern rotl32_lt => rotl32 x k

/-- The RFC 8439 Section 2.1 ChaCha20 quarter round on four 32-bit words. -/
def quarterRound (a b c d : ℕ) : QuarterRoundWords :=
  let a := a % 0x100000000
  let b := b % 0x100000000
  let c := c % 0x100000000
  let d := d % 0x100000000
  let a := (a + b) % 0x100000000
  let d := rotl32 (d ^^^ a) 16
  let c := (c + d) % 0x100000000
  let b := rotl32 (b ^^^ c) 12
  let a := (a + b) % 0x100000000
  let d := rotl32 (d ^^^ a) 8
  let c := (c + d) % 0x100000000
  let b := rotl32 (b ^^^ c) 7
  { a, b, c, d }

/-- One ChaCha20 inner block (two rounds: four column quarter rounds followed by four diagonal
quarter rounds; RFC 8439 Section 2.3.1). -/
def innerBlock (s : ChaCha20State) : ChaCha20State :=
  let c0 := quarterRound s.w0 s.w4 s.w8 s.w12
  let c1 := quarterRound s.w1 s.w5 s.w9 s.w13
  let c2 := quarterRound s.w2 s.w6 s.w10 s.w14
  let c3 := quarterRound s.w3 s.w7 s.w11 s.w15
  let d0 := quarterRound c0.a c1.b c2.c c3.d
  let d1 := quarterRound c1.a c2.b c3.c c0.d
  let d2 := quarterRound c2.a c3.b c0.c c1.d
  let d3 := quarterRound c3.a c0.b c1.c c2.d
  { w0 := d0.a, w1 := d1.a, w2 := d2.a, w3 := d3.a
    w4 := d3.b, w5 := d0.b, w6 := d1.b, w7 := d2.b
    w8 := d2.c, w9 := d3.c, w10 := d0.c, w11 := d1.c
    w12 := d1.d, w13 := d2.d, w14 := d3.d, w15 := d0.d }

/-- Apply `innerBlock` `n` times (10 iterations yield the 20 ChaCha20 rounds). -/
def iterInnerBlock : ℕ → ChaCha20State → ChaCha20State
  | 0, s => s
  | n + 1, s => iterInnerBlock n (innerBlock s)

/-- Componentwise addition modulo `2 ^ 32` of two ChaCha20 states. -/
def addState (s t : ChaCha20State) : ChaCha20State :=
  { w0 := (s.w0 + t.w0) % 0x100000000
    w1 := (s.w1 + t.w1) % 0x100000000
    w2 := (s.w2 + t.w2) % 0x100000000
    w3 := (s.w3 + t.w3) % 0x100000000
    w4 := (s.w4 + t.w4) % 0x100000000
    w5 := (s.w5 + t.w5) % 0x100000000
    w6 := (s.w6 + t.w6) % 0x100000000
    w7 := (s.w7 + t.w7) % 0x100000000
    w8 := (s.w8 + t.w8) % 0x100000000
    w9 := (s.w9 + t.w9) % 0x100000000
    w10 := (s.w10 + t.w10) % 0x100000000
    w11 := (s.w11 + t.w11) % 0x100000000
    w12 := (s.w12 + t.w12) % 0x100000000
    w13 := (s.w13 + t.w13) % 0x100000000
    w14 := (s.w14 + t.w14) % 0x100000000
    w15 := (s.w15 + t.w15) % 0x100000000 }

/-- Decode four little-endian bytes as a 32-bit unsigned integer. -/
def loadLE32 (b0 b1 b2 b3 : Byte) : ℕ :=
  b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val))

/-- Encode the low 32 bits of `x` as four little-endian bytes. -/
def storeLE32 (x : ℕ) : List Byte :=
  [⟨x % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(x / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(x / 65536) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(x / 16777216) % 256, Nat.mod_lt _ (by decide)⟩]

/-- Construct the initial 16-word ChaCha20 state from a 32-byte key, 32-bit block counter, and
12-byte nonce (RFC 8439 Section 2.3). -/
def initState (key : FixedBytes 32) (counter : ℕ) (nonce : FixedBytes 12) : ChaCha20State :=
  { w0 := 0x61707865
    w1 := 0x3320646e
    w2 := 0x79622d32
    w3 := 0x6b206574
    w4 := loadLE32 (key ⟨0, by decide⟩) (key ⟨1, by decide⟩)
      (key ⟨2, by decide⟩) (key ⟨3, by decide⟩)
    w5 := loadLE32 (key ⟨4, by decide⟩) (key ⟨5, by decide⟩)
      (key ⟨6, by decide⟩) (key ⟨7, by decide⟩)
    w6 := loadLE32 (key ⟨8, by decide⟩) (key ⟨9, by decide⟩)
      (key ⟨10, by decide⟩) (key ⟨11, by decide⟩)
    w7 := loadLE32 (key ⟨12, by decide⟩) (key ⟨13, by decide⟩)
      (key ⟨14, by decide⟩) (key ⟨15, by decide⟩)
    w8 := loadLE32 (key ⟨16, by decide⟩) (key ⟨17, by decide⟩)
      (key ⟨18, by decide⟩) (key ⟨19, by decide⟩)
    w9 := loadLE32 (key ⟨20, by decide⟩) (key ⟨21, by decide⟩)
      (key ⟨22, by decide⟩) (key ⟨23, by decide⟩)
    w10 := loadLE32 (key ⟨24, by decide⟩) (key ⟨25, by decide⟩)
      (key ⟨26, by decide⟩) (key ⟨27, by decide⟩)
    w11 := loadLE32 (key ⟨28, by decide⟩) (key ⟨29, by decide⟩)
      (key ⟨30, by decide⟩) (key ⟨31, by decide⟩)
    w12 := counter % 0x100000000
    w13 := loadLE32 (nonce ⟨0, by decide⟩) (nonce ⟨1, by decide⟩)
      (nonce ⟨2, by decide⟩) (nonce ⟨3, by decide⟩)
    w14 := loadLE32 (nonce ⟨4, by decide⟩) (nonce ⟨5, by decide⟩)
      (nonce ⟨6, by decide⟩) (nonce ⟨7, by decide⟩)
    w15 := loadLE32 (nonce ⟨8, by decide⟩) (nonce ⟨9, by decide⟩)
      (nonce ⟨10, by decide⟩) (nonce ⟨11, by decide⟩) }

/-- Serialize a 16-word ChaCha20 state as 64 little-endian bytes (RFC 8439 Section 2.3). -/
def serializeState (s : ChaCha20State) : List Byte :=
  storeLE32 s.w0 ++ storeLE32 s.w1 ++ storeLE32 s.w2 ++ storeLE32 s.w3 ++
    storeLE32 s.w4 ++ storeLE32 s.w5 ++ storeLE32 s.w6 ++ storeLE32 s.w7 ++
    storeLE32 s.w8 ++ storeLE32 s.w9 ++ storeLE32 s.w10 ++ storeLE32 s.w11 ++
    storeLE32 s.w12 ++ storeLE32 s.w13 ++ storeLE32 s.w14 ++ storeLE32 s.w15

/-- Serializing any ChaCha20 state always yields exactly 64 bytes. -/
@[simp, scoped grind =] theorem length_serializeState (s : ChaCha20State) :
    (serializeState s).length = 64 := by
  simp [serializeState, storeLE32]

/-- The RFC 8439 Section 2.3 ChaCha20 block function: 20 rounds (10 double rounds), addition with
the initial state modulo `2 ^ 32`, and little-endian 64-byte serialization. -/
def chacha20Block (key : FixedBytes 32) (counter : ℕ) (nonce : FixedBytes 12) : List Byte :=
  let init := initState key counter nonce
  let working := iterInnerBlock 10 init
  serializeState (addState working init)

/-- Every ChaCha20 keystream block has exact length 64 bytes. -/
@[simp, scoped grind =] theorem length_chacha20Block (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) : (chacha20Block key counter nonce).length = 64 :=
  length_serializeState _

/-- `chacha20Block` depends on the block counter only modulo `2 ^ 32`. -/
@[simp, scoped grind =] theorem chacha20Block_mod_counter (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) :
    chacha20Block key (counter % 2 ^ 32) nonce = chacha20Block key counter nonce := by
  simp [chacha20Block, initState]

/-- Structurally recursive block loop for ChaCha20 stream encryption. -/
def chacha20EncryptLoop (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ℕ → ℕ → List Byte → List Byte
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, counter, pt =>
    let block := chacha20Block key counter nonce
    List.zipWith byteXor (pt.take 64) block ++
      chacha20EncryptLoop key nonce n (counter + 1) (pt.drop 64)

/-- The RFC 8439 Section 2.4 ChaCha20 encryption (and decryption) function: XORs `plaintext` with
the keystream generated from `key`, starting block `counter`, and `nonce`. -/
def chacha20Encrypt (key : FixedBytes 32) (counter : ℕ) (nonce : FixedBytes 12)
    (plaintext : List Byte) : List Byte :=
  chacha20EncryptLoop key nonce ((plaintext.length + 63) / 64) counter plaintext

/-- Encrypting the empty byte list yields the empty byte list. -/
@[simp, scoped grind =] theorem chacha20Encrypt_nil (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) : chacha20Encrypt key counter nonce [] = [] := rfl

@[local simp, local grind =]
private theorem zipWith_byteXor_cancel_right :
    ∀ (xs ys : List Byte), xs.length ≤ ys.length →
      List.zipWith byteXor (List.zipWith byteXor xs ys) ys = xs
  | [], _, _ => rfl
  | _ :: xs, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp [zipWith_byteXor_cancel_right xs ys h]

private theorem length_chacha20EncryptLoop (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∀ (fuel counter : ℕ) (pt : List Byte), pt.length ≤ 64 * fuel →
      (chacha20EncryptLoop key nonce fuel counter pt).length = pt.length
  | 0, _, pt, h => by
    have h0 : pt.length = 0 := by omega
    simp [chacha20EncryptLoop, h0]
  | n + 1, _, [], _ => rfl
  | n + 1, counter, b :: bs, h => by
    have hdrop : ((b :: bs).drop 64).length ≤ 64 * n := by
      simp only [List.length_drop, List.length_cons] at h ⊢
      omega
    have ih := length_chacha20EncryptLoop key nonce n (counter + 1) ((b :: bs).drop 64) hdrop
    simp only [chacha20EncryptLoop, List.length_append, List.length_zipWith, List.length_take,
      length_chacha20Block, ih, List.length_drop, List.length_cons]
    omega

/-- ChaCha20 encryption preserves the length of the byte list. -/
@[simp, scoped grind =] theorem length_chacha20Encrypt (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) (plaintext : List Byte) :
    (chacha20Encrypt key counter nonce plaintext).length = plaintext.length :=
  length_chacha20EncryptLoop key nonce ((plaintext.length + 63) / 64) counter plaintext (by omega)

private theorem chacha20EncryptLoop_involutive (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∀ (fuel counter : ℕ) (pt : List Byte), pt.length ≤ 64 * fuel →
      chacha20EncryptLoop key nonce fuel counter
        (chacha20EncryptLoop key nonce fuel counter pt) = pt
  | 0, _, pt, h => by
    obtain rfl : pt = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | n + 1, _, [], _ => rfl
  | n + 1, counter, b :: bs, h => by
    set pt := b :: bs
    set block := chacha20Block key counter nonce
    set head := List.zipWith byteXor (pt.take 64) block
    set tail := chacha20EncryptLoop key nonce n (counter + 1) (pt.drop 64)
    have hhead_len : head.length = min pt.length 64 := by
      simp only [head, block, List.length_zipWith, List.length_take, length_chacha20Block]
      omega
    have hhead_ne : head ≠ [] := by
      intro hnil
      have : head.length = 0 := by simp [hnil]
      simp [pt] at hhead_len
      omega
    have hct_ne : head ++ tail ≠ [] := List.append_ne_nil_of_left_ne_nil hhead_ne tail
    obtain ⟨c, cs, hct⟩ := List.exists_cons_of_ne_nil hct_ne
    have hstep : chacha20EncryptLoop key nonce (n + 1) counter (head ++ tail) =
        List.zipWith byteXor ((head ++ tail).take 64) block ++
          chacha20EncryptLoop key nonce n (counter + 1) ((head ++ tail).drop 64) := by
      rw [hct]
      rfl
    have hdrop : (pt.drop 64).length ≤ 64 * n := by
      simp only [List.length_drop]
      omega
    have ih := chacha20EncryptLoop_involutive key nonce n (counter + 1) (pt.drop 64) hdrop
    change chacha20EncryptLoop key nonce (n + 1) counter (head ++ tail) = pt
    rw [hstep]
    by_cases hle : pt.length ≤ 64
    · have hdrop_nil : pt.drop 64 = [] := List.drop_eq_nil_of_le hle
      have htail_nil : tail = [] := by
        cases n <;> simp [tail, hdrop_nil, chacha20EncryptLoop]
      have htake_eq : pt.take 64 = pt := List.take_of_length_le hle
      have hhead_take : head.take 64 = head := List.take_of_length_le (by omega)
      have hhead_drop : head.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
      rw [htail_nil, List.append_nil, hhead_take, hhead_drop]
      have hloop_nil : chacha20EncryptLoop key nonce n (counter + 1) [] = [] := by
        cases n <;> rfl
      rw [hloop_nil, List.append_nil]
      exact (zipWith_byteXor_cancel_right (pt.take 64) block (by simp [block, hle])).trans htake_eq
    · have hhead_64 : head.length = 64 := by omega
      have htake_app : (head ++ tail).take 64 = head := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop_app : (head ++ tail).drop 64 = tail := by
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append]
      rw [htake_app, hdrop_app, ih]
      have hhead_inv : List.zipWith byteXor head block = pt.take 64 :=
        zipWith_byteXor_cancel_right (pt.take 64) block (by simp [block])
      rw [hhead_inv, List.take_append_drop]

/-- **ChaCha20 encryption is an involution**: encrypting twice with the same key, initial counter,
and nonce recovers the original plaintext. -/
@[simp, scoped grind =] theorem chacha20Encrypt_involutive (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) (plaintext : List Byte) :
    chacha20Encrypt key counter nonce (chacha20Encrypt key counter nonce plaintext) =
      plaintext := by
  unfold chacha20Encrypt
  rw [length_chacha20EncryptLoop key nonce ((plaintext.length + 63) / 64) counter plaintext
    (by omega)]
  exact chacha20EncryptLoop_involutive key nonce ((plaintext.length + 63) / 64) counter plaintext
    (by omega)

/-- On messages of at most one 64-byte block, `chacha20Encrypt` XORs directly with the single
keystream block `chacha20Block key counter nonce`. -/
@[scoped grind =] theorem chacha20Encrypt_eq_zipWith_of_length_le (key : FixedBytes 32)
    (counter : ℕ) (nonce : FixedBytes 12) {plaintext : List Byte} (h : plaintext.length ≤ 64) :
    chacha20Encrypt key counter nonce plaintext =
      List.zipWith byteXor plaintext (chacha20Block key counter nonce) := by
  cases plaintext with
  | nil => rfl
  | cons b bs =>
    have hfuel : ((b :: bs).length + 63) / 64 = 1 := by
      simp only [List.length_cons] at h ⊢
      omega
    have htake : (b :: bs).take 64 = b :: bs := List.take_of_length_le h
    unfold chacha20Encrypt
    rw [hfuel]
    change List.zipWith byteXor ((b :: bs).take 64) (chacha20Block key counter nonce) ++
        chacha20EncryptLoop key nonce 0 (counter + 1) ((b :: bs).drop 64) = _
    rw [htake]
    simp [chacha20EncryptLoop]

private theorem chacha20EncryptLoop_append_block (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∀ (k counter : ℕ) (xs ys : List Byte), xs.length = 64 * k →
      chacha20EncryptLoop key nonce (k + ((ys.length + 63) / 64)) counter (xs ++ ys) =
        chacha20EncryptLoop key nonce k counter xs ++
          chacha20EncryptLoop key nonce ((ys.length + 63) / 64) (counter + k) ys
  | 0, counter, xs, ys, hxs => by
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [chacha20EncryptLoop]
  | k + 1, counter, xs, ys, hxs => by
    have hxs_ne : xs ≠ [] := by
      intro hnil
      simp [hnil] at hxs
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hxs_ne
    have htake_app : ((b :: bs) ++ ys).take 64 = (b :: bs).take 64 :=
      List.take_append_of_le_length (by omega)
    have hdrop_app : ((b :: bs) ++ ys).drop 64 = (b :: bs).drop 64 ++ ys :=
      List.drop_append_of_le_length (by omega)
    have hdrop_len : ((b :: bs).drop 64).length = 64 * k := by
      simp only [List.length_drop, hxs]
      omega
    have hadd : k + 1 + (ys.length + 63) / 64 = (k + (ys.length + 63) / 64) + 1 := by omega
    rw [hadd]
    have hstepL : chacha20EncryptLoop key nonce ((k + (ys.length + 63) / 64) + 1) counter
        ((b :: bs) ++ ys) =
        List.zipWith byteXor (((b :: bs) ++ ys).take 64) (chacha20Block key counter nonce) ++
          chacha20EncryptLoop key nonce (k + (ys.length + 63) / 64) (counter + 1)
            (((b :: bs) ++ ys).drop 64) := rfl
    have hstepR : chacha20EncryptLoop key nonce (k + 1) counter (b :: bs) =
        List.zipWith byteXor ((b :: bs).take 64) (chacha20Block key counter nonce) ++
          chacha20EncryptLoop key nonce k (counter + 1) ((b :: bs).drop 64) := rfl
    rw [hstepL, hstepR, htake_app, hdrop_app, List.append_assoc]
    congr 1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      chacha20EncryptLoop_append_block key nonce k (counter + 1) ((b :: bs).drop 64) ys hdrop_len

/-- **Block-aligned chunking law**: encrypting a concatenation whose prefix is a multiple of 64
bytes equals encrypting the prefix at `counter` followed by encrypting the suffix at
`counter + prefixBytes.length / 64`. -/
@[scoped grind =] theorem chacha20Encrypt_append_of_mod_eq_zero (key : FixedBytes 32)
    (counter : ℕ) (nonce : FixedBytes 12) {prefixBytes suffixBytes : List Byte}
    (hmod : prefixBytes.length % 64 = 0) :
    chacha20Encrypt key counter nonce (prefixBytes ++ suffixBytes) =
      chacha20Encrypt key counter nonce prefixBytes ++
        chacha20Encrypt key (counter + prefixBytes.length / 64) nonce suffixBytes := by
  set k := prefixBytes.length / 64
  have hlen : prefixBytes.length = 64 * k := by omega
  have hfuel_p : (prefixBytes.length + 63) / 64 = k := by omega
  have hfuel_all : ((prefixBytes ++ suffixBytes).length + 63) / 64 =
      k + (suffixBytes.length + 63) / 64 := by
    simp only [List.length_append]
    omega
  unfold chacha20Encrypt
  rw [hfuel_all, hfuel_p]
  exact chacha20EncryptLoop_append_block key nonce k counter prefixBytes suffixBytes hlen

/-- RFC 8439 Section 2.1.1 quarter-round test vector. -/
private example :
    quarterRound 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
      { a := 0xea2a92f4, b := 0xcb1cf8ce, c := 0x4581472e, d := 0x5881c4bb } := by
  decide

end Cslib.Crypto.ChaCha20
