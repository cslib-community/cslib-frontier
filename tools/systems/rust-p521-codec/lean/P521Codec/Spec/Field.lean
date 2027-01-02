/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import Init
public import P521Codec.Spec.Params

@[expose] public section

/-!
# Prime Field Operations, Limb Evaluation, and Byte-String Conversions

Pure-`Init` reference definitions and lemmas supporting the NIST P-521
(NIST SP 800-186 §3.2.1.5 / FIPS 186-5) and SEC 1 v2.0 (§§2.3.3–2.3.4)
uncompressed point codec specification.
-/

namespace NistP521

set_option exponentiation.threshold 1024

/-! ## Canonical Prime Field Operations mod `p` -/

/-- Field addition modulo `p`. -/
def fadd (p a b : Nat) : Nat := (a + b) % p

/-- Field negation modulo `p`. -/
def fneg (p a : Nat) : Nat := (p - a % p) % p

/-- Field subtraction modulo `p`. -/
def fsub (p a b : Nat) : Nat := (a % p + p - b % p) % p

/-- Field multiplication modulo `p`. -/
def fmul (p a b : Nat) : Nat := (a * b) % p

/-- Field squaring modulo `p`. -/
def fsqr (p a : Nat) : Nat := (a * a) % p

theorem fadd_lt {p a b : Nat} (hp : 0 < p) : fadd p a b < p := Nat.mod_lt _ hp
theorem fsub_lt {p a b : Nat} (hp : 0 < p) : fsub p a b < p := Nat.mod_lt _ hp
theorem fmul_lt {p a b : Nat} (hp : 0 < p) : fmul p a b < p := Nat.mod_lt _ hp
theorem fsqr_lt {p a : Nat} (hp : 0 < p) : fsqr p a < p := Nat.mod_lt _ hp

theorem fadd_comm (p a b : Nat) : fadd p a b = fadd p b a := by
  simp [fadd, Nat.add_comm]

theorem fadd_fneg_cancel {p a : Nat} (hp : 0 < p) : fadd p a (fneg p a) = 0 := by
  unfold fadd fneg
  have hlt : a % p < p := Nat.mod_lt a hp
  have hsum : a % p + (p - a % p) = p := by omega
  calc (a + (p - a % p) % p) % p
    _ = (a % p + ((p - a % p) % p) % p) % p := Nat.add_mod _ _ _
    _ = (a % p + (p - a % p) % p) % p := by rw [Nat.mod_mod]
    _ = ((a % p) % p + (p - a % p) % p) % p := by rw [Nat.mod_mod]
    _ = (a % p + (p - a % p)) % p := (Nat.add_mod _ _ _).symm
    _ = p % p := by rw [hsum]
    _ = 0 := Nat.mod_self p

theorem fneg_fadd_cancel {p a : Nat} (hp : 0 < p) : fadd p (fneg p a) a = 0 := by
  rw [fadd_comm]; exact fadd_fneg_cancel hp

theorem fsub_eq_fadd_fneg {p a b : Nat} (hp : 0 < p) :
    fsub p a b = fadd p a (fneg p b) := by
  unfold fsub fadd fneg
  have hlt : b % p < p := Nat.mod_lt b hp
  have heq : a % p + p - b % p = a % p + (p - b % p) := by omega
  calc (a % p + p - b % p) % p
    _ = (a % p + (p - b % p)) % p := by rw [heq]
    _ = ((a % p) % p + (p - b % p) % p) % p := Nat.add_mod _ _ _
    _ = (a % p + ((p - b % p) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
    _ = (a + (p - b % p) % p) % p := (Nat.add_mod _ _ _).symm

theorem fsqr_eq_fmul (p a : Nat) : fsqr p a = fmul p a a := rfl

theorem fsqr_mod (p a : Nat) : fsqr p (a % p) = fsqr p a := by
  simp [fsqr, Nat.mul_mod]

/-! ## `Nat` ↔ `Int` Modular Ring Bridge Lemmas -/

theorem nat_mod_eq_iff_int_emod_eq (p a b : Nat) :
    a % p = b % p ↔ ((a : Int) % (p : Int) = (b : Int) % (p : Int)) := by
  constructor
  · intro h
    have := congrArg Int.ofNat h
    simpa [Int.natCast_emod] using this
  · intro h
    have h1 : ((a % p : Nat) : Int) = ((b % p : Nat) : Int) := by
      simpa [Int.natCast_emod] using h
    exact Int.ofNat.inj h1

theorem fadd_int_emod (p a b : Nat) :
    ((fadd p a b : Nat) : Int) % (p : Int) = ((a : Int) + (b : Int)) % (p : Int) := by
  unfold fadd
  rw [Int.natCast_emod, Int.natCast_add, Int.emod_emod]

theorem fneg_int_emod {p : Nat} (hp : 0 < p) (a : Nat) :
    ((fneg p a : Nat) : Int) % (p : Int) = (-(a : Int)) % (p : Int) := by
  unfold fneg
  have hlt : a % p < p := Nat.mod_lt a hp
  have h1 : (((p - a % p) % p : Nat) : Int) = ((p : Int) - ((a % p : Nat) : Int)) % (p : Int) := by
    have hsub : ((p - a % p : Nat) : Int) = (p : Int) - ((a % p : Nat) : Int) := by omega
    rw [Int.natCast_emod, hsub]
  rw [h1, Int.emod_emod, Int.natCast_emod]
  have hdiv : (a : Int) = (p : Int) * ((a : Int) / (p : Int)) + (a : Int) % (p : Int) :=
    (Int.mul_ediv_add_emod (a : Int) (p : Int)).symm
  have hrew : (p : Int) - (a : Int) % (p : Int) =
      -(a : Int) + (p : Int) * (1 + (a : Int) / (p : Int)) := by
    rw [Int.mul_add, Int.mul_one]; omega
  rw [hrew, Int.add_mul_emod_self_left]

theorem fsub_int_emod {p : Nat} (hp : 0 < p) (a b : Nat) :
    ((fsub p a b : Nat) : Int) % (p : Int) = ((a : Int) - (b : Int)) % (p : Int) := by
  rw [fsub_eq_fadd_fneg hp, fadd_int_emod, Int.add_emod, fneg_int_emod hp, ← Int.add_emod]
  rfl

/-! ## Multi-Limb & Byte Representations -/

/-- Interpret a little-endian list of limbs in radix `base` as a `Nat`. -/
def limbsToNat (base : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => w + base * limbsToNat base ws

/-- Little-endian 64-bit limbs (9 limbs for NIST P-521). -/
def limbs64ToNat (ls : List Nat) : Nat := limbsToNat (2 ^ 64) ls

/-- Little-endian radix-`2^58` limbs (9 limbs for NIST P-521, covering `9 * 58 = 522` bits). -/
def limbs58ToNat (ls : List Nat) : Nat := limbsToNat (2 ^ 58) ls

/-- Interpret a little-endian byte list as a `Nat`. -/
def bytesToNatLE (bs : List UInt8) : Nat :=
  limbsToNat 256 (bs.map UInt8.toNat)

/-- Interpret a big-endian byte list as a `Nat` (SEC 1 v2.0 §2.3.8 `OS2IP`). -/
def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Encode a `Nat` into `len` little-endian bytes (truncating modulo `256^len`). -/
def natToBytesLE : Nat → Nat → List UInt8
  | 0, _ => []
  | len + 1, n => (n % 256).toUInt8 :: natToBytesLE len (n / 256)

/-- Encode a `Nat` into `len` big-endian bytes (truncating modulo `256^len`, SEC 1 v2.0 §2.3.7). -/
def natToBytesBE (len n : Nat) : List UInt8 :=
  (natToBytesLE len n).reverse

theorem limbsToNat_append (base : Nat) (l1 l2 : List Nat) :
    limbsToNat base (l1 ++ l2) = limbsToNat base l1 + base ^ l1.length * limbsToNat base l2 := by
  induction l1 with
  | nil => simp [limbsToNat]
  | cons w l1 ih =>
    simp only [List.cons_append, limbsToNat, List.length_cons, ih, Nat.mul_add, Nat.pow_succ]
    have h1 : base * (base ^ l1.length * limbsToNat base l2) =
        base ^ l1.length * base * limbsToNat base l2 := by ac_rfl
    omega

theorem limbs64ToNat_9 (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Nat) :
    limbs64ToNat [w0, w1, w2, w3, w4, w5, w6, w7, w8] =
      w0 + 2 ^ 64 * (w1 + 2 ^ 64 * (w2 + 2 ^ 64 * (w3 + 2 ^ 64 *
      (w4 + 2 ^ 64 * (w5 + 2 ^ 64 * (w6 + 2 ^ 64 * (w7 + 2 ^ 64 * w8))))))) := by
  simp [limbs64ToNat, limbsToNat]

theorem limbs58ToNat_9 (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Nat) :
    limbs58ToNat [w0, w1, w2, w3, w4, w5, w6, w7, w8] =
      w0 + 2 ^ 58 * (w1 + 2 ^ 58 * (w2 + 2 ^ 58 * (w3 + 2 ^ 58 *
      (w4 + 2 ^ 58 * (w5 + 2 ^ 58 * (w6 + 2 ^ 58 * (w7 + 2 ^ 58 * w8))))))) := by
  simp [limbs58ToNat, limbsToNat]

theorem natToBytesLE_length (len n : Nat) : (natToBytesLE len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [natToBytesLE, ih]

theorem natToBytesBE_length (len n : Nat) : (natToBytesBE len n).length = len := by
  simp [natToBytesBE, natToBytesLE_length]

private theorem bytesToNatBE_foldl_shift (bs : List UInt8) (init : Nat) :
    bs.foldl (fun acc b => acc * 256 + b.toNat) init =
      init * 256 ^ bs.length + bs.foldl (fun acc b => acc * 256 + b.toNat) 0 := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (init * 256 + b.toNat), ih b.toNat]
    rw [Nat.add_mul, Nat.mul_assoc]
    have hpow : 256 * 256 ^ bs.length = 256 ^ (bs.length + 1) := by
      rw [Nat.pow_succ']
    rw [hpow]
    omega

theorem bytesToNatBE_append (l1 l2 : List UInt8) :
    bytesToNatBE (l1 ++ l2) = bytesToNatBE l1 * 256 ^ l2.length + bytesToNatBE l2 := by
  unfold bytesToNatBE
  rw [List.foldl_append]
  exact bytesToNatBE_foldl_shift l2 _

theorem bytesToNatBE_eq_bytesToNatLE_reverse (bs : List UInt8) :
    bytesToNatBE bs = bytesToNatLE bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold bytesToNatBE at ih ⊢
    rw [List.foldl_cons, Nat.zero_mul, Nat.zero_add, bytesToNatBE_foldl_shift, ih]
    unfold bytesToNatLE
    rw [List.reverse_cons, List.map_append, limbsToNat_append]
    simp [limbsToNat, Nat.mul_comm, Nat.add_comm]

theorem bytesToNatLE_natToBytesLE (len n : Nat) :
    bytesToNatLE (natToBytesLE len n) = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [natToBytesLE, bytesToNatLE, limbsToNat, Nat.mod_one]
  | succ len ih =>
    simp only [natToBytesLE, bytesToNatLE, List.map_cons, limbsToNat]
    have hbyte : (n % 256).toUInt8.toNat = n % 256 := by
      simp [Nat.toUInt8]
    rw [hbyte]
    change n % 256 + 256 * bytesToNatLE (natToBytesLE len (n / 256)) = n % 256 ^ (len + 1)
    rw [ih (n / 256), Nat.pow_succ', Nat.mod_mul]

theorem bytesToNatBE_natToBytesBE (len n : Nat) :
    bytesToNatBE (natToBytesBE len n) = n % 256 ^ len := by
  unfold natToBytesBE
  rw [bytesToNatBE_eq_bytesToNatLE_reverse, List.reverse_reverse]
  exact bytesToNatLE_natToBytesLE len n

theorem natToBytesLE_bytesToNatLE (bs : List UInt8) :
    natToBytesLE bs.length (bytesToNatLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, bytesToNatLE, List.map_cons, limbsToNat, natToBytesLE]
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hmod : (b.toNat + 256 * limbsToNat 256 (bs.map UInt8.toNat)) % 256 = b.toNat := by
      omega
    have hdiv : (b.toNat + 256 * limbsToNat 256 (bs.map UInt8.toNat)) / 256 =
        limbsToNat 256 (bs.map UInt8.toNat) := by
      omega
    rw [hmod, hdiv]
    have hto : b.toNat.toUInt8 = b := UInt8.ofNat_toNat
    rw [hto]
    exact congrArg (b :: ·) ih

theorem natToBytesBE_bytesToNatBE (bs : List UInt8) :
    natToBytesBE bs.length (bytesToNatBE bs) = bs := by
  unfold natToBytesBE
  rw [bytesToNatBE_eq_bytesToNatLE_reverse]
  have hlen : bs.length = bs.reverse.length := (List.length_reverse).symm
  rw [hlen, natToBytesLE_bytesToNatLE, List.reverse_reverse]

/-! ## Mersenne Folding for NIST P-521 -/

/-- General Mersenne folding identity for any modulus `2^w - 1`. -/
theorem mersenneFold_general (w lo hi : Nat) :
    (lo + hi) % (2 ^ w - 1) = (lo + hi * 2 ^ w) % (2 ^ w - 1) := by
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have heq : lo + hi * 2 ^ w = (lo + hi) + (2 ^ w - 1) * hi := by
    have h1 : (2 ^ w - 1) * hi + hi = 2 ^ w * hi := by
      have := Nat.sub_add_cancel hpow
      calc (2 ^ w - 1) * hi + hi
        _ = (2 ^ w - 1) * hi + 1 * hi := by rw [Nat.one_mul]
        _ = ((2 ^ w - 1) + 1) * hi := by rw [← Nat.add_mul]
        _ = 2 ^ w * hi := by rw [this]
    have hcomm : hi * 2 ^ w = 2 ^ w * hi := Nat.mul_comm _ _
    omega
  rw [heq, Nat.add_mul_mod_self_left]

/-- Mersenne folding identity for NIST P-521 (`p521 = 2^521 - 1`). -/
theorem mersenneFoldSpec (lo hi : Nat) :
    (lo + hi) % p521 = (lo + hi * 2 ^ 521) % p521 :=
  mersenneFold_general 521 lo hi

/-- Radix-`2^58` 9-limb fold for NIST P-521: since `9 * 58 = 522 = 521 + 1`, splitting the top
    limb at bit 57 folds bit 57 and above directly into limb 0 with weight 1 (mod `p521`). -/
theorem limbs58_p521_fold (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Nat) :
    limbs58ToNat [w0 + w8 / 2 ^ 57, w1, w2, w3, w4, w5, w6, w7, w8 % 2 ^ 57] % p521 =
      limbs58ToNat [w0, w1, w2, w3, w4, w5, w6, w7, w8] % p521 := by
  have hhead : ∀ (a b : Nat),
      limbs58ToNat [a, w1, w2, w3, w4, w5, w6, w7, b] =
        a + 2 ^ 58 * limbs58ToNat [w1, w2, w3, w4, w5, w6, w7] + (2 ^ 58) ^ 8 * b := by
    intro a b
    have hsplit : limbs58ToNat ([a, w1, w2, w3, w4, w5, w6, w7] ++ [b]) =
        limbs58ToNat [a, w1, w2, w3, w4, w5, w6, w7] + (2 ^ 58) ^ 8 * limbs58ToNat [b] :=
      limbsToNat_append (2 ^ 58) [a, w1, w2, w3, w4, w5, w6, w7] [b]
    simpa [limbs58ToNat, limbsToNat] using hsplit
  rw [hhead, hhead]
  have h521 : (2 ^ 58) ^ 8 * 2 ^ 57 = 2 ^ 521 := by decide
  have hlhs : w0 + w8 / 2 ^ 57 + 2 ^ 58 * limbs58ToNat [w1, w2, w3, w4, w5, w6, w7] +
      (2 ^ 58) ^ 8 * (w8 % 2 ^ 57) =
      (w0 + 2 ^ 58 * limbs58ToNat [w1, w2, w3, w4, w5, w6, w7] +
        (2 ^ 58) ^ 8 * (w8 % 2 ^ 57)) + w8 / 2 ^ 57 := by omega
  rw [hlhs, mersenneFoldSpec]
  have hsplit : w8 = 2 ^ 57 * (w8 / 2 ^ 57) + w8 % 2 ^ 57 := (Nat.div_add_mod w8 (2 ^ 57)).symm
  have hrhs : w0 + 2 ^ 58 * limbs58ToNat [w1, w2, w3, w4, w5, w6, w7] + (2 ^ 58) ^ 8 * w8 =
      w0 + 2 ^ 58 * limbs58ToNat [w1, w2, w3, w4, w5, w6, w7] +
        (2 ^ 58) ^ 8 * (w8 % 2 ^ 57) + w8 / 2 ^ 57 * 2 ^ 521 := by
    conv => lhs; rw [hsplit]
    rw [Nat.mul_add]
    have hterm : (2 ^ 58) ^ 8 * (2 ^ 57 * (w8 / 2 ^ 57)) = w8 / 2 ^ 57 * 2 ^ 521 := by
      rw [← Nat.mul_assoc, h521, Nat.mul_comm]
    omega
  rw [hrhs]

end NistP521
