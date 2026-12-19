/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.Curves.P256
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# RFC 9380 Hash-to-Curve Primitives and Suites

Formalization of RFC 9380 ([FazHernandezScottSullivanWahbyWood2023]):

* **Section 5.3.1 & 5.3.3 (`expand_message_xmd`):** generic `expandMessageXmd` over any hash
  function `H : List Byte → List Byte` (including Section 5.3.3 oversize-DST hashing with the
  17-byte prefix `"H2C-OVERSIZE-DST-"` when `dst.length > 255`), together with exact output-length
  and abort characterizations, and concrete instantiations `expandMessageXmdSHA256` (over
  `Cslib.Crypto.SHA2.sha256Bytes`) and `expandMessageXmdSHA512` (over `SHA2.sha512Bytes`).
* **Section 5.2 (`hash_to_field`):** `hashToFieldPrime` (for prime fields `m = 1`) and
  `hashToFieldExt` (for extension degree `m ≥ 1`) reusing `Cslib.Crypto.os2ip` and
  `Cslib.Crypto.natToFixedBytesBE`, with exact output-length and field-range theorems.
* **Section 4.1 (`sgn0`) & Section 6.6.2 (Simplified SWU):** `mapToCurveSimpleSWUP256` for NIST
  P-256 (`A = -3`, `B = p256B`, `Z = -10`), with a complete algebraic proof that every input
  `u : Fp256` maps to a point on `p256Curve` (via the Brier et al. SWU identity
  `g(x₂) = Z * (Z * u³)² * g(x₁)` and quadratic-character multiplicativity in `Fp256`).
* **Section 3 & Section 8.2 (`HashToCurveSuite` and `P256_XMD:SHA-256_SSWU_RO_`):** canonical
  `HashToCurveSuite` structure (`expandMessage`, `hashToField`, `mapToCurve`, `clearCofactor`,
  `hashToCurve`, `encodeToCurve`), concrete `p256HashToCurveSuite` matching RFC 9380 Section 8.2
  and Appendix J.1.1, and executable `p256HashToCurveRaw` proved equal to `hashToCurve`.
* **Appendix B (`hash_to_ristretto255` / RFC 9496 Section 4.3.4):** self-contained
  `ristretto255_XMD:SHA-512_R255MAP_RO_` interface using 64-byte `ristretto255ExpandMessage`
  (`expand_message_xmd(SHA-512)`), little-endian 32-byte chunk splitting with bit-255 clearing
  modulo `2^255 - 19` (`ristretto255DecodeFieldLE`, `ristretto255SplitUniformBytes`), and
  `hashToRistretto255` / `hashToRistretto255FromMap` — following RFC 9380 Section 8.5 and Appendix
  B (never routing `ristretto255` through 48-byte big-endian `hash_to_field`) without importing
  separate Curve25519/Ristretto255 modules.

## Main definitions

* `Cslib.Crypto.HashToCurve.strxor`, `oversizeDstPrefix`, `normalizeDstXmd`: RFC 9380 byte helpers.
* `Cslib.Crypto.HashToCurve.expandMessageXmd`, `expandMessageXmdSHA256`,
  `expandMessageXmdSHA512`: RFC 9380 Section 5.3.1 message expanders.
* `Cslib.Crypto.HashToCurve.hashToFieldPrime`, `hashToFieldExt`: RFC 9380 Section 5.2 field
  hashers.
* `Cslib.Crypto.HashToCurve.sgn0Prime`, `mapToCurveSimpleSWUP256Raw`,
  `mapToCurveSimpleSWUP256`: RFC 9380 Section 4.1 sign and Section 6.6.2 Simplified SWU map for
  P-256.
* `Cslib.Crypto.HashToCurve.HashToCurveSuite`, `HashToCurveSuite.hashToCurve`,
  `HashToCurveSuite.encodeToCurve`: canonical RFC 9380 Section 3 suite interface.
* `Cslib.Crypto.HashToCurve.p256HashToCurveSuite`, `p256HashToCurveRaw`: concrete
  `P256_XMD:SHA-256_SSWU_RO_` instantiation.
* `Cslib.Crypto.HashToCurve.ristretto255Prime`, `ristretto255ExpandMessage`,
  `bytesToNatLE`, `ristretto255DecodeFieldLE`, `ristretto255SplitUniformBytes`,
  `hashToRistretto255`, `hashToRistretto255FromMap`: self-contained RFC 9380 Appendix B / RFC 9496
  Section 4.3.4 `ristretto255` hashing interface.

## Main results

* `Cslib.Crypto.HashToCurve.expandMessageXmd_length`, `expandMessageXmdSHA256_length`,
  `expandMessageXmdSHA512_length`: exact output-length theorems for `expand_message_xmd`.
* `Cslib.Crypto.HashToCurve.hashToFieldPrime_length`, `hashToFieldPrime_lt`,
  `hashToFieldExt_length`, `hashToFieldExt_lt`: output-length and field-range theorems.
* `Cslib.Crypto.HashToCurve.p256Z_not_square`, `swuSelectRaw_equation`,
  `mapToCurveSimpleSWUP256Raw_equation`: total on-curve correctness of Simplified SWU on NIST P-256
  for all `u : Fp256`.
* `Cslib.Crypto.HashToCurve.p256HashToCurveRaw_eq`: exact agreement between executable
  `p256HashToCurveRaw` and `(p256HashToCurveSuite dst).hashToCurve`.
* `Cslib.Crypto.HashToCurve.ristretto255ExpandMessage_length`,
  `ristretto255SplitUniformBytes_lt`, `hashToRistretto255FromMap_eq_hashToRistretto255`: length,
  range, and equivalence theorems for RFC 9380 Appendix B `hash_to_ristretto255`.

## References

* [A. Faz-Hernandez, S. Scott, N. Sullivan, R. S. Wahby, and C. A. Wood,
  *Hashing to Elliptic Curves*, RFC 9380, August 2023][FazHernandezScottSullivanWahbyWood2023],
  Sections 3, 4.1, 5.2, 5.3.1, 5.3.3, 6.6.2, 8.2, 8.5, and Appendices B, J.1.1, and K.1–K.3.
-/

public section

namespace Cslib.Crypto.HashToCurve

open Cslib.Crypto Cslib.Crypto.SHA2 Cslib.Crypto.P256

/-! ### RFC 9380 byte helpers and `expand_message_xmd` (Sections 5.3.1 & 5.3.3) -/

/-- Bytewise XOR of two byte lists (`strxor` of [FazHernandezScottSullivanWahbyWood2023],
Section 4). -/
@[expose] def strxor (a b : List Byte) : List Byte :=
  (a.zip b).map fun p => ⟨(p.1.val ^^^ p.2.val) % 256, Nat.mod_lt _ (by decide)⟩

/-- `strxor` has length `min a.length b.length`. -/
@[simp, scoped grind =] theorem length_strxor (a b : List Byte) :
    (strxor a b).length = min a.length b.length := by
  simp [strxor]

/-- `strxor` on empty left list is empty. -/
@[simp, scoped grind =] theorem strxor_nil_left (b : List Byte) : strxor [] b = [] := rfl

/-- `strxor` on empty right list is empty. -/
@[simp, scoped grind =] theorem strxor_nil_right (a : List Byte) : strxor a [] = [] := by
  cases a <;> rfl

/-- The 17-byte ASCII prefix `"H2C-OVERSIZE-DST-"` (RFC 9380, Section 5.3.3). -/
@[expose] def oversizeDstPrefix : List Byte :=
  [0x48, 0x32, 0x43, 0x2d, 0x4f, 0x56, 0x45, 0x52, 0x53,
   0x49, 0x5a, 0x45, 0x2d, 0x44, 0x53, 0x54, 0x2d]

/-- `oversizeDstPrefix` has exact length 17. -/
@[simp, scoped grind =] theorem length_oversizeDstPrefix : oversizeDstPrefix.length = 17 := rfl

/-- Normalize a domain separation tag per RFC 9380 Section 5.3.3: tags of length `≤ 255` are kept
unchanged, while longer tags are replaced by `H("H2C-OVERSIZE-DST-" || dst)`. -/
@[expose] def normalizeDstXmd (H : List Byte → List Byte) (dst : List Byte) : List Byte :=
  if dst.length ≤ 255 then dst else H (oversizeDstPrefix ++ dst)

/-- Short DSTs (`length ≤ 255`) are returned unchanged by `normalizeDstXmd`. -/
@[simp, scoped grind =] theorem normalizeDstXmd_of_le (H : List Byte → List Byte)
    {dst : List Byte} (h : dst.length ≤ 255) : normalizeDstXmd H dst = dst := by
  simp [normalizeDstXmd, h]

/-- Inner hash-chaining loop `b_2, ..., b_ell` for `expand_message_xmd` (RFC 9380 Section 5.3.1). -/
@[expose] def expandXmdLoop (H : List Byte → List Byte) (b0 dstPrime : List Byte) :
    ℕ → ℕ → List Byte → List Byte → List Byte
  | 0, _, _, acc => acc
  | rem + 1, idx, bPrev, acc =>
    let bi := H (strxor b0 bPrev ++ [⟨idx % 256, Nat.mod_lt _ (by decide)⟩] ++ dstPrime)
    expandXmdLoop H b0 dstPrime rem (idx + 1) bi (acc ++ bi)

private theorem length_expandXmdLoop (H : List Byte → List Byte) {bInBytes : ℕ}
    (hH : ∀ xs, (H xs).length = bInBytes) (b0 dstPrime : List Byte) :
    ∀ (rem idx : ℕ) (bPrev acc : List Byte),
      (expandXmdLoop H b0 dstPrime rem idx bPrev acc).length = acc.length + rem * bInBytes
  | 0, _, _, acc => by simp [expandXmdLoop]
  | rem + 1, idx, bPrev, acc => by
    unfold expandXmdLoop
    rw [length_expandXmdLoop H hH, List.length_append, hH]
    ring

/-- RFC 9380 Section 5.3.1 `expand_message_xmd` with Section 5.3.3 oversize-DST normalization.
Returns `none` when RFC 9380's abort conditions (`bInBytes = 0`, `ell > 255`, `lenInBytes > 65535`,
or normalized `dst.length > 255`) hold. -/
@[expose] def expandMessageXmd (H : List Byte → List Byte) (bInBytes sInBytes : ℕ)
    (msg dst : List Byte) (lenInBytes : ℕ) : Option (List Byte) :=
  let dst' := normalizeDstXmd H dst
  if bInBytes == 0 then none
  else
    let ell := (lenInBytes + bInBytes - 1) / bInBytes
    if ell > 255 ∨ lenInBytes > 65535 ∨ dst'.length > 255 then none
    else if ell == 0 then some []
    else
      let dstPrime := dst' ++ [⟨dst'.length % 256, Nat.mod_lt _ (by decide)⟩]
      let zPad := List.replicate sInBytes (0 : Byte)
      let libStr := (natToFixedBytesBE 2 lenInBytes).toList
      let msgPrime := zPad ++ msg ++ libStr ++ [0x00] ++ dstPrime
      let b0 := H msgPrime
      let b1 := H (b0 ++ [0x01] ++ dstPrime)
      let uniform := expandXmdLoop H b0 dstPrime (ell - 1) 2 b1 b1
      some (uniform.take lenInBytes)

/-- Whenever `H` produces fixed `bInBytes`-byte digests, every successful output of
`expandMessageXmd` has exact byte length `lenInBytes`. -/
theorem expandMessageXmd_length {H : List Byte → List Byte} {bInBytes sInBytes : ℕ}
    (hH : ∀ xs, (H xs).length = bInBytes) {msg dst out : List Byte} {lenInBytes : ℕ}
    (h : expandMessageXmd H bInBytes sInBytes msg dst lenInBytes = some out) :
    out.length = lenInBytes := by
  unfold expandMessageXmd at h
  dsimp only at h
  by_cases hb0 : bInBytes = 0
  · simp [hb0] at h
  · have hbpos : 0 < bInBytes := Nat.pos_of_ne_zero hb0
    have hb_beq : (bInBytes == 0) = false := beq_false_of_ne hb0
    rw [hb_beq] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    set ell := (lenInBytes + bInBytes - 1) / bInBytes
    by_cases habort : ell > 255 ∨ lenInBytes > 65535 ∨ (normalizeDstXmd H dst).length > 255
    · rw [ite_eq_left habort] at h
      cases h
    · rw [ite_eq_right habort] at h
      by_cases hell0 : ell = 0
      · have hlen0 : lenInBytes = 0 := by
          by_contra hne
          have hge : bInBytes ≤ lenInBytes + bInBytes - 1 := by omega
          have hpos : 0 < (lenInBytes + bInBytes - 1) / bInBytes :=
            Nat.div_pos hge hbpos
          omega
        simp only [hell0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        rw [← h, hlen0]
        rfl
      · have hell_beq : (ell == 0) = false := beq_false_of_ne hell0
        rw [hell_beq] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        rw [← h, List.length_take, length_expandXmdLoop H hH, hH]
        have hceil : lenInBytes ≤ ell * bInBytes := by
          have hdm : bInBytes * ell + (lenInBytes + bInBytes - 1) % bInBytes =
              lenInBytes + bInBytes - 1 := Nat.div_add_mod (lenInBytes + bInBytes - 1) bInBytes
          have hmod := Nat.mod_lt (lenInBytes + bInBytes - 1) hbpos
          have hcomm : bInBytes * ell = ell * bInBytes := Nat.mul_comm _ _
          omega
        have htot : bInBytes + (ell - 1) * bInBytes = ell * bInBytes := by
          have h1 : 1 ≤ ell := Nat.pos_of_ne_zero hell0
          calc bInBytes + (ell - 1) * bInBytes
              = 1 * bInBytes + (ell - 1) * bInBytes := by rw [one_mul]
            _ = (1 + (ell - 1)) * bInBytes := by rw [← add_mul]
            _ = ell * bInBytes := by rw [Nat.add_sub_cancel' h1]
        rw [htot, Nat.min_eq_left hceil]

/-- Exact characterization of when `expandMessageXmd` succeeds. -/
theorem expandMessageXmd_isSome_iff (H : List Byte → List Byte) (bInBytes sInBytes : ℕ)
    (msg dst : List Byte) (lenInBytes : ℕ) :
    (expandMessageXmd H bInBytes sInBytes msg dst lenInBytes).isSome ↔
      bInBytes ≠ 0 ∧ (lenInBytes + bInBytes - 1) / bInBytes ≤ 255 ∧
        lenInBytes ≤ 65535 ∧ (normalizeDstXmd H dst).length ≤ 255 := by
  unfold expandMessageXmd
  dsimp only
  by_cases hb0 : bInBytes = 0
  · simp [hb0]
  · have hb_beq : (bInBytes == 0) = false := beq_false_of_ne hb0
    rw [hb_beq]
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, hb0, not_false_eq_true, true_and]
    split_ifs with habort hell0
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
    · simp only [Option.isSome_some, true_iff]
      omega
    · simp only [Option.isSome_some, true_iff]
      omega

/-- Concrete RFC 9380 Section 5.3.1 `expand_message_xmd` instantiated with SHA-256
(`b_in_bytes = 32`, `s_in_bytes = 64`). -/
@[expose] def expandMessageXmdSHA256 (msg dst : List Byte) (lenInBytes : ℕ) : Option (List Byte) :=
  expandMessageXmd SHA2.sha256Bytes 32 64 msg dst lenInBytes

/-- Concrete RFC 9380 Section 5.3.1 `expand_message_xmd` instantiated with SHA-512
(`b_in_bytes = 64`, `s_in_bytes = 128`). -/
@[expose] def expandMessageXmdSHA512 (msg dst : List Byte) (lenInBytes : ℕ) : Option (List Byte) :=
  expandMessageXmd SHA2.sha512Bytes 64 128 msg dst lenInBytes

private theorem length_sha256Bytes (xs : List Byte) :
    (SHA2.sha256Bytes xs).length = 32 := by
  rw [SHA2.sha256Bytes_eq_toList, FixedBytes.length_toList]

private theorem length_sha512Bytes (xs : List Byte) :
    (SHA2.sha512Bytes xs).length = 64 := by
  rw [SHA2.sha512Bytes_eq_toList, FixedBytes.length_toList]

/-- Every successful output of `expandMessageXmdSHA256` has exact byte length `lenInBytes`. -/
theorem expandMessageXmdSHA256_length {msg dst out : List Byte} {lenInBytes : ℕ}
    (h : expandMessageXmdSHA256 msg dst lenInBytes = some out) :
    out.length = lenInBytes :=
  expandMessageXmd_length length_sha256Bytes h

/-- Every successful output of `expandMessageXmdSHA512` has exact byte length `lenInBytes`. -/
theorem expandMessageXmdSHA512_length {msg dst out : List Byte} {lenInBytes : ℕ}
    (h : expandMessageXmdSHA512 msg dst lenInBytes = some out) :
    out.length = lenInBytes :=
  expandMessageXmd_length length_sha512Bytes h

/-! ### RFC 9380 Section 5.2 `hash_to_field` -/

/-- RFC 9380 Section 5.2 `hash_to_field` for prime fields `GF(p)` (`m = 1`), slicing `count`
chunks of `L` bytes from `expand msg dst (count * L)` and reducing `os2ip` modulo `p`. -/
@[expose] def hashToFieldPrime
    (expand : List Byte → List Byte → ℕ → Option (List Byte))
    (p L : ℕ) (dst msg : List Byte) (count : ℕ) : Option (List ℕ) :=
  (expand msg dst (count * L)).map fun uniform =>
    (List.range count).map fun i =>
      os2ip ((uniform.drop (i * L)).take L) % p

/-- RFC 9380 Section 5.2 `hash_to_field` for extension fields `GF(p^m)` (`m ≥ 1`), returning
`count` coordinate vectors each of length `m` reduced modulo `p`. -/
@[expose] def hashToFieldExt
    (expand : List Byte → List Byte → ℕ → Option (List Byte))
    (p m L : ℕ) (dst msg : List Byte) (count : ℕ) : Option (List (List ℕ)) :=
  (expand msg dst (count * m * L)).map fun uniform =>
    (List.range count).map fun i =>
      (List.range m).map fun j =>
        os2ip ((uniform.drop (L * (j + i * m))).take L) % p

/-- Every successful output of `hashToFieldPrime` has exact length `count`. -/
theorem hashToFieldPrime_length
    {expand : List Byte → List Byte → ℕ → Option (List Byte)}
    {p L count : ℕ} {dst msg : List Byte} {out : List ℕ}
    (h : hashToFieldPrime expand p L dst msg count = some out) :
    out.length = count := by
  simp only [hashToFieldPrime, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  simp

/-- When `0 < p`, every element returned by `hashToFieldPrime` lies strictly below `p`. -/
theorem hashToFieldPrime_lt
    {expand : List Byte → List Byte → ℕ → Option (List Byte)}
    {p L count : ℕ} (hp : 0 < p) {dst msg : List Byte} {out : List ℕ}
    (h : hashToFieldPrime expand p L dst msg count = some out) :
    ∀ u ∈ out, u < p := by
  simp only [hashToFieldPrime, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  intro u hu
  simp only [List.mem_map, List.mem_range] at hu
  obtain ⟨_, _, rfl⟩ := hu
  exact Nat.mod_lt _ hp

/-- Every successful output of `hashToFieldExt` has `count` vectors of extension degree `m`. -/
theorem hashToFieldExt_length
    {expand : List Byte → List Byte → ℕ → Option (List Byte)}
    {p m L count : ℕ} {dst msg : List Byte} {out : List (List ℕ)}
    (h : hashToFieldExt expand p m L dst msg count = some out) :
    out.length = count ∧ ∀ v ∈ out, v.length = m := by
  simp only [hashToFieldExt, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  refine ⟨by simp, fun v hv => ?_⟩
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨_, _, rfl⟩ := hv
  simp

/-- When `0 < p`, every coordinate returned by `hashToFieldExt` lies strictly below `p`. -/
theorem hashToFieldExt_lt
    {expand : List Byte → List Byte → ℕ → Option (List Byte)}
    {p m L count : ℕ} (hp : 0 < p) {dst msg : List Byte} {out : List (List ℕ)}
    (h : hashToFieldExt expand p m L dst msg count = some out) :
    ∀ v ∈ out, ∀ e ∈ v, e < p := by
  simp only [hashToFieldExt, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  intro v hv e he
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨_, _, rfl⟩ := hv
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨_, _, rfl⟩ := he
  exact Nat.mod_lt _ hp

/-! ### RFC 9380 Section 4.1 `sgn0` and Section 6.6.2 Simplified SWU for NIST P-256 -/

/-- RFC 9380 Section 4.1 `sgn0` for prime fields `GF(p)` (`m = 1`): `true` iff `(x % p)` is odd. -/
@[expose] def sgn0Prime (x p : ℕ) : Bool := (x % p) % 2 == 1

/-- Simplified SWU non-square parameter `Z = -10` for `P256_XMD:SHA-256_SSWU_RO_`
([FazHernandezScottSullivanWahbyWood2023], Section 8.2), as a natural number `< p256P`. -/
@[expose] def p256ZNat : ℕ := p256P - 10

/-- Simplified SWU parameter `Z = -10` in `Fp256`. -/
@[expose] def p256Z : Fp256 := (-10 : Fp256)

/-- Casting `p256ZNat` into `Fp256` equals `p256Z = -10`. -/
@[simp, scoped grind =] theorem natCast_p256ZNat : (p256ZNat : Fp256) = p256Z := by
  have hle : 10 ≤ p256P := by decide
  simp only [p256ZNat, p256Z, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]

/-- `p256Z = -10` is nonzero in `Fp256`. -/
theorem p256Z_ne_zero : p256Z ≠ 0 := by
  rw [← natCast_p256ZNat]
  have hmod : p256ZNat % p256P ≠ 0 := by decide
  intro h0
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))

/-- `p256A = -3` is nonzero in `Fp256`. -/
theorem p256A_ne_zero : p256A ≠ 0 := by
  rw [← natCast_p256ANat]
  have hmod : p256ANat % p256P ≠ 0 := by decide
  intro h0
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))

private theorem not_isSquare_of_powMod {p a : ℕ} [Fact p.Prime] (ha : (a : ZMod p) ≠ 0)
    (hpow : Nat.powMod a (p / 2) p = p - 1) (hne : (p - 1) % p ≠ 1 % p) :
    ¬ IsSquare (a : ZMod p) := by
  rw [ZMod.euler_criterion p ha, ← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.powMod_def, hpow]
  intro h1
  have hcast : ((p - 1 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
  exact hne ((ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast)

/-- `p256Z = -10` is a non-square in `Fp256` (RFC 9380 Section 6.6.2, criterion 1). -/
theorem p256Z_not_square : ¬ IsSquare p256Z := by
  rw [← natCast_p256ZNat]
  exact not_isSquare_of_powMod (natCast_p256ZNat.symm ▸ p256Z_ne_zero)
    (by decide +kernel) (by decide)

/-- The NIST P-256 short-Weierstrass cubic `g(x) = x³ + a * x + b`. -/
@[expose] def p256Cubic (x : Fp256) : Fp256 := x ^ 3 + p256A * x + p256B

/-- The exceptional SWU coordinate `x₁ = B / (Z * A)` has square `g(x₁)` on P-256
(RFC 9380 Section 6.6.2, criterion 4). -/
theorem p256_exceptional_isSquare : IsSquare (p256Cubic (p256B / (p256Z * p256A))) := by
  set x1_nat := (p256BNat * P256.modInv ((p256ZNat * p256ANat) % p256P)) % p256P
  have hZA_ne : (((p256ZNat * p256ANat) % p256P : ℕ) : Fp256) ≠ 0 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, natCast_p256ZNat, natCast_p256ANat]
    exact mul_ne_zero p256Z_ne_zero p256A_ne_zero
  have hx1 : (x1_nat : Fp256) = p256B / (p256Z * p256A) := by
    dsimp only [x1_nat]
    rw [ZMod.natCast_mod, Nat.cast_mul, P256.natCast_modInv hZA_ne, ZMod.natCast_mod,
      Nat.cast_mul, natCast_p256ZNat, natCast_p256ANat, p256B, div_eq_mul_inv]
  set gx1_nat := (x1_nat ^ 3 + p256ANat * x1_nat + p256BNat) % p256P
  have hgx1 : (gx1_nat : Fp256) = p256Cubic (p256B / (p256Z * p256A)) := by
    dsimp only [gx1_nat, p256Cubic]
    rw [← hx1, ZMod.natCast_mod]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, natCast_p256ANat, p256B]
  have hcheck :
      let y := Nat.powMod gx1_nat P256.sqrtExp p256P
      (y * y) % p256P = gx1_nat := by
    decide +kernel
  refine ⟨(Nat.powMod gx1_nat P256.sqrtExp p256P : Fp256), ?_⟩
  rw [← hgx1]
  have hcast := congrArg (Nat.cast (R := Fp256)) hcheck
  simpa only [ZMod.natCast_mod, Nat.cast_mul] using hcast.symm

/-- **Brier et al. / RFC 9380 Simplified SWU identity**: when `Z² u⁴ + Z u² ≠ 0`, setting
`tv1 = (Z² u⁴ + Z u²)⁻¹`, `x₁ = (-B / A) * (1 + tv1)`, and `x₂ = Z * u² * x₁` gives
`g(x₂) = Z * (Z * u³)² * g(x₁)`. -/
theorem swu_cubic_x2_eq (u : Fp256) (hu : p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2 ≠ 0) :
    let tv1 := (p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2)⁻¹
    let x1 := (-p256B / p256A) * (1 + tv1)
    let x2 := p256Z * u ^ 2 * x1
    p256Cubic x2 = p256Z * (p256Z * u ^ 3) ^ 2 * p256Cubic x1 := by
  intro tv1 x1 x2
  have hinv : (p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2) * tv1 = 1 := mul_inv_cancel₀ hu
  have hAx1 : p256A * x1 = -p256B * (1 + tv1) := by
    dsimp only [x1]
    rw [← mul_assoc, mul_div_cancel₀ _ p256A_ne_zero]
  have hx2 : x2 = p256Z * u ^ 2 * x1 := rfl
  dsimp only [p256Cubic]
  rw [hx2]
  linear_combination (p256Z * u ^ 2 - p256Z ^ 3 * u ^ 6) * hAx1 -
    p256B * (1 - p256Z * u ^ 2) * hinv

/-- Executable `inv0` in `ℕ` modulo `p256P`: `0` when `x % p256P = 0`, else `x⁻¹ mod p256P`. -/
@[expose] def inv0P256Raw (x : ℕ) : ℕ :=
  if x % p256P == 0 then 0 else P256.modInv x

/-- `inv0P256Raw x` casts to `(x : Fp256)⁻¹` for every `x : ℕ` (including `0`, since `0⁻¹ = 0`). -/
theorem natCast_inv0P256Raw (x : ℕ) : (inv0P256Raw x : Fp256) = (x : Fp256)⁻¹ := by
  unfold inv0P256Raw
  by_cases hx : x % p256P = 0
  · have hx0 : (x : Fp256) = 0 := by rw [← ZMod.natCast_mod, hx, Nat.cast_zero]
    simp [hx, hx0]
  · have hxne : (x : Fp256) ≠ 0 := by
      intro h0
      exact hx (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    simp [hx, P256.natCast_modInv hxne]

/-- Executable P-256 cubic `g(x) = (x³ + a * x + b) mod p256P` in `ℕ`. -/
@[expose] def p256CubicRaw (x : ℕ) : ℕ :=
  (((x * x) % p256P * x) % p256P + (p256ANat * x) % p256P + p256BNat) % p256P

private theorem p256CubicRaw_lt (x : ℕ) : p256CubicRaw x < p256P :=
  Nat.mod_lt _ p256P_prime.pos

private theorem natCast_p256CubicRaw (x : ℕ) :
    (p256CubicRaw x : Fp256) = p256Cubic (x : Fp256) := by
  simp only [p256CubicRaw, p256Cubic, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    natCast_p256ANat, p256B]
  ring

/-- Executable first SWU candidate `x₁` from `tv1` on P-256. -/
@[expose] def swuX1Raw (tv1 : ℕ) : ℕ :=
  if tv1 == 0 then
    (p256BNat * P256.modInv ((p256ZNat * p256ANat) % p256P)) % p256P
  else
    let negB := P256.modSub 0 p256BNat
    ((negB * P256.modInv p256ANat) % p256P * ((1 + tv1) % p256P)) % p256P

private theorem swuX1Raw_lt (tv1 : ℕ) : swuX1Raw tv1 < p256P := by
  unfold swuX1Raw
  split_ifs <;> exact Nat.mod_lt _ p256P_prime.pos

private theorem natCast_swuX1Raw_zero :
    (swuX1Raw 0 : Fp256) = p256B / (p256Z * p256A) := by
  have hZA_ne : (((p256ZNat * p256ANat) % p256P : ℕ) : Fp256) ≠ 0 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, natCast_p256ZNat, natCast_p256ANat]
    exact mul_ne_zero p256Z_ne_zero p256A_ne_zero
  simp only [swuX1Raw, beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul,
    P256.natCast_modInv hZA_ne, natCast_p256ZNat, natCast_p256ANat, p256B, div_eq_mul_inv]

private theorem natCast_swuX1Raw_ne_zero {tv1 : ℕ} (htv : tv1 ≠ 0) :
    (swuX1Raw tv1 : Fp256) = (-p256B / p256A) * (1 + (tv1 : Fp256)) := by
  have ha_ne : (p256ANat : Fp256) ≠ 0 := by
    rw [natCast_p256ANat]
    exact p256A_ne_zero
  have hbeq : (tv1 == 0) = false := beq_false_of_ne htv
  simp only [swuX1Raw, hbeq, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, P256.natCast_modSub, Nat.cast_zero, zero_sub,
    P256.natCast_modInv ha_ne, natCast_p256ANat, p256B, div_eq_mul_inv]

/-- Sign adjustment step of RFC 9380 Section 6.6.2: negate `y₀` modulo `p256P` iff
`sgn0(u) ≠ sgn0(y₀)`. -/
@[expose] def swuSignAdjust (u y0 : ℕ) : ℕ :=
  if sgn0Prime u p256P == sgn0Prime y0 p256P then y0 % p256P else P256.modSub 0 y0

private theorem swuSignAdjust_lt (u y0 : ℕ) : swuSignAdjust u y0 < p256P := by
  unfold swuSignAdjust
  split_ifs
  · exact Nat.mod_lt _ p256P_prime.pos
  · exact P256.modSub_lt _ _

private theorem natCast_swuSignAdjust_sq (u y0 : ℕ) :
    (swuSignAdjust u y0 : Fp256) ^ 2 = (y0 : Fp256) ^ 2 := by
  unfold swuSignAdjust
  split_ifs <;> simp [ZMod.natCast_mod, P256.natCast_modSub]

/-- Executable square-root candidate `a ^ ((p + 1) / 4) mod p256P` in `ℕ`. -/
@[expose] def sqrtP256Raw (a : ℕ) : ℕ :=
  Nat.powMod (a % p256P) P256.sqrtExp p256P

private theorem natCast_sqrtP256Raw (a : ℕ) :
    (sqrtP256Raw a : Fp256) = P256.sqrtFp256 (a : Fp256) := by
  simp only [sqrtP256Raw, P256.sqrtFp256, ZMod.val_natCast]

/-- Candidate selection step of Simplified SWU given `(u, x₁, x₂)`: picks `x₁` if `g(x₁)` is a
square in `Fp256`, else `x₂`, and adjusts the sign of `y` to match `sgn0(u)`. -/
@[expose] def swuSelectRaw (u x1 x2 : ℕ) : P256.AffineNat :=
  let gx1 := p256CubicRaw x1
  let y1 := sqrtP256Raw gx1
  if (y1 * y1) % p256P == gx1 then
    ⟨x1, swuSignAdjust u y1⟩
  else
    ⟨x2, swuSignAdjust u (sqrtP256Raw (p256CubicRaw x2))⟩

private theorem swuSelectRaw_bounded {u x1 x2 : ℕ} (hx1 : x1 < p256P) (hx2 : x2 < p256P) :
    (swuSelectRaw u x1 x2).x < p256P ∧ (swuSelectRaw u x1 x2).y < p256P := by
  dsimp only [swuSelectRaw]
  generalize p256CubicRaw x1 = gx1
  generalize sqrtP256Raw gx1 = y1
  generalize sqrtP256Raw (p256CubicRaw x2) = y2
  split_ifs
  · exact ⟨hx1, swuSignAdjust_lt _ _⟩
  · exact ⟨hx2, swuSignAdjust_lt _ _⟩

/-- Whenever at least one of `g(x₁)` or `g(x₂)` is a square in `Fp256`, `swuSelectRaw u x1 x2`
produces a point satisfying the NIST P-256 curve equation. -/
theorem swuSelectRaw_equation {u x1 x2 : ℕ}
    (hsq : IsSquare (p256Cubic (x1 : Fp256)) ∨ IsSquare (p256Cubic (x2 : Fp256))) :
    P256Affine.Equation ((swuSelectRaw u x1 x2).x : Fp256) ((swuSelectRaw u x1 x2).y : Fp256) := by
  rw [P256Affine_equation_iff]
  dsimp only [swuSelectRaw]
  generalize hgx1_def : p256CubicRaw x1 = gx1
  generalize hy1_def : sqrtP256Raw gx1 = y1
  generalize hy2_def : sqrtP256Raw (p256CubicRaw x2) = y2
  split_ifs with h1
  · dsimp only
    rw [natCast_swuSignAdjust_sq]
    have hcast : (((y1 * y1) % p256P : ℕ) : Fp256) = (gx1 : Fp256) :=
      congrArg Nat.cast (beq_iff_eq.mp h1)
    rwa [ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← hgx1_def, natCast_p256CubicRaw] at hcast
  · dsimp only
    rw [natCast_swuSignAdjust_sq, ← hy2_def, natCast_sqrtP256Raw, natCast_p256CubicRaw]
    apply P256.sqrtFp256_sq_of_isSquare
    refine hsq.resolve_left fun hsq1 => h1 (beq_iff_eq.mpr ?_)
    have hroot := P256.sqrtFp256_sq_of_isSquare hsq1
    rw [← natCast_p256CubicRaw x1, hgx1_def, ← natCast_sqrtP256Raw, hy1_def, pow_two,
      ← Nat.cast_mul, ← ZMod.natCast_mod] at hroot
    have hval := congrArg ZMod.val hroot
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ p256P_prime.pos),
      ZMod.val_natCast_of_lt (hgx1_def ▸ p256CubicRaw_lt x1)] at hval

/-- Executable RFC 9380 Section 6.6.2 Simplified SWU map `map_to_curve_simple_swu` for NIST P-256
(`A = -3`, `B = p256B`, `Z = -10`), returning canonical coordinates `< p256P`. -/
@[expose] def mapToCurveSimpleSWUP256Raw (uNat : ℕ) : P256.AffineNat :=
  let u := uNat % p256P
  let u2 := (u * u) % p256P
  let zu2 := (p256ZNat * u2) % p256P
  let den := ((zu2 * zu2) % p256P + zu2) % p256P
  let tv1 := inv0P256Raw den
  let x1 := swuX1Raw tv1
  let x2 := (zu2 * x1) % p256P
  swuSelectRaw u x1 x2

/-- Coordinates produced by `mapToCurveSimpleSWUP256Raw` are canonically reduced `< p256P`. -/
theorem mapToCurveSimpleSWUP256Raw_bounded (uNat : ℕ) :
    (mapToCurveSimpleSWUP256Raw uNat).x < p256P ∧
      (mapToCurveSimpleSWUP256Raw uNat).y < p256P :=
  swuSelectRaw_bounded (swuX1Raw_lt _) (Nat.mod_lt _ p256P_prime.pos)

scoped grind_pattern mapToCurveSimpleSWUP256Raw_bounded => mapToCurveSimpleSWUP256Raw uNat

/-- Every point produced by `mapToCurveSimpleSWUP256Raw` lies on NIST P-256 (`p256Curve`). -/
theorem mapToCurveSimpleSWUP256Raw_equation (uNat : ℕ) :
    P256Affine.Equation
      ((mapToCurveSimpleSWUP256Raw uNat).x : Fp256)
      ((mapToCurveSimpleSWUP256Raw uNat).y : Fp256) := by
  dsimp only [mapToCurveSimpleSWUP256Raw]
  generalize hu_def : uNat % p256P = u
  generalize hu2_def : (u * u) % p256P = u2
  generalize hzu2_def : (p256ZNat * u2) % p256P = zu2
  generalize hden_def : ((zu2 * zu2) % p256P + zu2) % p256P = den
  generalize htv1_def : inv0P256Raw den = tv1
  generalize hx1_def : swuX1Raw tv1 = x1
  generalize hx2_def : (zu2 * x1) % p256P = x2
  apply swuSelectRaw_equation
  by_cases htv : tv1 = 0
  · left
    have hx1 : (x1 : Fp256) = p256B / (p256Z * p256A) := by
      rw [← hx1_def, htv, natCast_swuX1Raw_zero]
    exact hx1 ▸ p256_exceptional_isSquare
  · by_cases hsq1 : IsSquare (p256Cubic (x1 : Fp256))
    · exact Or.inl hsq1
    · right
      set uF : Fp256 := (u : Fp256)
      have hzu2 : (zu2 : Fp256) = p256Z * uF ^ 2 := by
        rw [← hzu2_def, ← hu2_def]
        simp only [uF, ZMod.natCast_mod, Nat.cast_mul, natCast_p256ZNat]
        ring
      have hden : (den : Fp256) = p256Z ^ 2 * uF ^ 4 + p256Z * uF ^ 2 := by
        rw [← hden_def]
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hzu2]
        ring
      have hden_ne : p256Z ^ 2 * uF ^ 4 + p256Z * uF ^ 2 ≠ 0 := by
        intro h0
        have hden0 : den % p256P = 0 :=
          Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (hden.trans h0))
        exact htv (by rw [← htv1_def]; simp [inv0P256Raw, hden0])
      have htv1 : (tv1 : Fp256) = (p256Z ^ 2 * uF ^ 4 + p256Z * uF ^ 2)⁻¹ := by
        rw [← htv1_def, natCast_inv0P256Raw, hden]
      have hx1 : (x1 : Fp256) =
          (-p256B / p256A) * (1 + (p256Z ^ 2 * uF ^ 4 + p256Z * uF ^ 2)⁻¹) := by
        rw [← hx1_def, natCast_swuX1Raw_ne_zero htv, htv1]
      have hx2 : (x2 : Fp256) = p256Z * uF ^ 2 * (x1 : Fp256) := by
        rw [← hx2_def]
        simp only [ZMod.natCast_mod, Nat.cast_mul, hzu2]
      have hcube : p256Cubic (x2 : Fp256) =
          p256Z * (p256Z * uF ^ 3) ^ 2 * p256Cubic (x1 : Fp256) := by
        rw [hx2, hx1]
        exact swu_cubic_x2_eq uF hden_ne
      rw [hcube, mul_right_comm]
      have hgx1_ne : p256Cubic (x1 : Fp256) ≠ 0 := fun h0 => hsq1 (h0 ▸ IsSquare.zero)
      have hmul_sq : IsSquare (p256Z * p256Cubic (x1 : Fp256)) := by
        have hu := ZMod.isSquare_mul_of_not_isSquare_units
          (u := Units.mk0 p256Z p256Z_ne_zero)
          (v := Units.mk0 (p256Cubic (x1 : Fp256)) hgx1_ne)
          (mt Units.isSquare_coe_iff.mpr p256Z_not_square)
          (mt Units.isSquare_coe_iff.mpr hsq1)
        simpa [Units.val_mul] using Units.isSquare_coe_iff.mpr hu
      exact hmul_sq.mul ⟨p256Z * uF ^ 3, sq _⟩

/-- RFC 9380 Section 6.6.2 Simplified SWU map `map_to_curve_simple_swu : Fp256 → P256Point`
for NIST P-256 (`Z = -10`), proved total and on-curve for every `u : Fp256`. -/
@[expose] def mapToCurveSimpleSWUP256 (u : Fp256) : P256Point :=
  WeierstrassCurve.Affine.Point.some
    ((mapToCurveSimpleSWUP256Raw u.val).x : Fp256)
    ((mapToCurveSimpleSWUP256Raw u.val).y : Fp256)
    ((P256Affine_nonsingular_iff _ _).mpr (mapToCurveSimpleSWUP256Raw_equation u.val))

/-- `toRaw` of `mapToCurveSimpleSWUP256 u` equals `some (mapToCurveSimpleSWUP256Raw u.val)`. -/
@[simp, scoped grind =] theorem toRaw_mapToCurveSimpleSWUP256 (u : Fp256) :
    P256.toRaw (mapToCurveSimpleSWUP256 u) = some (mapToCurveSimpleSWUP256Raw u.val) := by
  have hb := mapToCurveSimpleSWUP256Raw_bounded u.val
  rw [mapToCurveSimpleSWUP256, P256.toRaw_some]
  generalize mapToCurveSimpleSWUP256Raw u.val = pt at hb ⊢
  cases pt with
  | mk x y =>
    simp only [ZMod.val_natCast_of_lt hb.1, ZMod.val_natCast_of_lt hb.2]

/-! ### Canonical `HashToCurveSuite` interface and concrete suites -/

/-- An RFC 9380 hash-to-curve ciphersuite (Sections 3 and 8) targeting an additive group `G`
over field `F`. -/
structure HashToCurveSuite (F G : Type*) [AddCommGroup G] where
  /-- Standard suite identifier string (e.g. `"P256_XMD:SHA-256_SSWU_RO_"`). -/
  suiteId : String
  /-- Domain separation tag `DST` (RFC 9380, Section 3.1). -/
  dst : List Byte
  /-- Message expander `expand_message(msg, dst, len_in_bytes)` (Section 5.3). -/
  expandMessage : List Byte → List Byte → ℕ → Option (List Byte)
  /-- Field hasher `hash_to_field(msg, count)` (Section 5.2). -/
  hashToField : List Byte → ℕ → Option (List F)
  /-- Curve mapping `map_to_curve(u)` (Section 6). -/
  mapToCurve : F → G
  /-- Cofactor clearing map `clear_cofactor(Q)` (Section 7). -/
  clearCofactor : G → G

namespace HashToCurveSuite

variable {F G : Type*} [AddCommGroup G]

/-- RFC 9380 Section 3 random-oracle encoding `hash_to_curve(msg)`:
hashes `msg` to two field elements `(u₀, u₁)`, maps both to curve points, adds them, and clears
the cofactor. -/
@[expose] def hashToCurve (S : HashToCurveSuite F G) (msg : List Byte) : Option G :=
  match S.hashToField msg 2 with
  | some [u0, u1] => some (S.clearCofactor (S.mapToCurve u0 + S.mapToCurve u1))
  | _ => none

/-- RFC 9380 Section 3 nonuniform encoding `encode_to_curve(msg)`:
hashes `msg` to one field element `u₀`, maps it to a curve point, and clears the cofactor. -/
@[expose] def encodeToCurve (S : HashToCurveSuite F G) (msg : List Byte) : Option G :=
  match S.hashToField msg 1 with
  | some [u0] => some (S.clearCofactor (S.mapToCurve u0))
  | _ => none

/-- Evaluation lemma for `hashToCurve` when `hashToField msg 2 = some [u0, u1]`. -/
theorem hashToCurve_of_hashToField (S : HashToCurveSuite F G)
    {msg : List Byte} {u0 u1 : F} (h : S.hashToField msg 2 = some [u0, u1]) :
    S.hashToCurve msg = some (S.clearCofactor (S.mapToCurve u0 + S.mapToCurve u1)) := by
  simp [hashToCurve, h]

/-- Evaluation lemma for `encodeToCurve` when `hashToField msg 1 = some [u0]`. -/
theorem encodeToCurve_of_hashToField (S : HashToCurveSuite F G)
    {msg : List Byte} {u0 : F} (h : S.hashToField msg 1 = some [u0]) :
    S.encodeToCurve msg = some (S.clearCofactor (S.mapToCurve u0)) := by
  simp [encodeToCurve, h]

end HashToCurveSuite

/-- Concrete RFC 9380 Section 8.2 `P256_XMD:SHA-256_SSWU_RO_` ciphersuite for any domain
separation tag `dst`. -/
@[expose] def p256HashToCurveSuite (dst : List Byte) : HashToCurveSuite Fp256 P256Point where
  suiteId := "P256_XMD:SHA-256_SSWU_RO_"
  dst := dst
  expandMessage := expandMessageXmdSHA256
  hashToField msg count :=
    (hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg count).map (·.map Nat.cast)
  mapToCurve := mapToCurveSimpleSWUP256
  clearCofactor := id

/-- Cofactor clearing for `p256HashToCurveSuite` is the identity. -/
@[simp, scoped grind =] theorem p256HashToCurveSuite_clearCofactor (dst : List Byte)
    (P : P256Point) : (p256HashToCurveSuite dst).clearCofactor P = P := rfl

/-- Curve mapping for `p256HashToCurveSuite` is `mapToCurveSimpleSWUP256`. -/
@[simp, scoped grind =] theorem p256HashToCurveSuite_mapToCurve (dst : List Byte) (u : Fp256) :
    (p256HashToCurveSuite dst).mapToCurve u = mapToCurveSimpleSWUP256 u := rfl

/-- Executable raw evaluation of `P256_XMD:SHA-256_SSWU_RO_` returning `Option (Option AffineNat)`
for kernel-checked vector verification via `decide +kernel`. -/
@[expose] def p256HashToCurveRaw (dst msg : List Byte) : Option (Option P256.AffineNat) :=
  match hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg 2 with
  | some [u0, u1] =>
    some (P256.rawAdd (some (mapToCurveSimpleSWUP256Raw u0))
      (some (mapToCurveSimpleSWUP256Raw u1)))
  | _ => none

/-- Executable `p256HashToCurveRaw` agrees exactly with `(p256HashToCurveSuite dst).hashToCurve`
projected through `P256.toRaw`. -/
theorem p256HashToCurveRaw_eq (dst msg : List Byte) :
    p256HashToCurveRaw dst msg =
      ((p256HashToCurveSuite dst).hashToCurve msg).map P256.toRaw := by
  cases h : hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg 2 with
  | none =>
    simp [p256HashToCurveRaw, HashToCurveSuite.hashToCurve, p256HashToCurveSuite, h]
  | some us =>
    have hlen : us.length = 2 := hashToFieldPrime_length h
    have hlt := hashToFieldPrime_lt p256P_prime.pos h
    rcases us with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hlen
    have hu0 : u0 < p256P := hlt u0 (by simp)
    have hu1 : u1 < p256P := hlt u1 (by simp)
    have hL : p256HashToCurveRaw dst msg =
        some (P256.rawAdd (some (mapToCurveSimpleSWUP256Raw u0))
          (some (mapToCurveSimpleSWUP256Raw u1))) := by
      rw [p256HashToCurveRaw, h]
    have hfield : (p256HashToCurveSuite dst).hashToField msg 2 =
        some [(u0 : Fp256), (u1 : Fp256)] := by
      simp [p256HashToCurveSuite, h]
    rw [hL, HashToCurveSuite.hashToCurve_of_hashToField _ hfield, Option.map_some]
    apply congrArg some
    rw [p256HashToCurveSuite_clearCofactor, p256HashToCurveSuite_mapToCurve,
      p256HashToCurveSuite_mapToCurve, ← P256.rawAdd_toRaw,
      toRaw_mapToCurveSimpleSWUP256, toRaw_mapToCurveSimpleSWUP256,
      ZMod.val_natCast_of_lt hu0, ZMod.val_natCast_of_lt hu1]

/-! ### Self-contained RFC 9380 Appendix B / RFC 9496 Section 4.3.4 `ristretto255` hashing -/

/-- Prime field modulus `2^255 - 19` for `ristretto255` (self-contained so this module stays
independent of separate Curve25519/Ristretto255 curve modules). -/
@[expose] def ristretto255Prime : ℕ := 2 ^ 255 - 19

/-- 64-byte `expand_message_xmd(SHA-512)` expander for RFC 9380 Appendix B
(`ristretto255_XMD:SHA-512_R255MAP_RO_`) and RFC 9496 Section 4.3.4 `from_uniform_bytes`. -/
@[expose] def ristretto255ExpandMessage (msg dst : List Byte) : Option (List Byte) :=
  expandMessageXmdSHA512 msg dst 64

/-- Every successful output of `ristretto255ExpandMessage` has exact length 64 bytes. -/
theorem ristretto255ExpandMessage_length {msg dst out : List Byte}
    (h : ristretto255ExpandMessage msg dst = some out) : out.length = 64 :=
  expandMessageXmdSHA512_length h

/-- Little-endian base-256 decoding of an arbitrary-length byte list (dual of `os2ip`). -/
@[expose] def bytesToNatLE : List Byte → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * bytesToNatLE bs

/-- `bytesToNatLE` on the empty list is `0`. -/
@[simp, scoped grind =] theorem bytesToNatLE_nil : bytesToNatLE [] = 0 := rfl

/-- `bytesToNatLE` unfolds on `b :: bs`. -/
@[simp, scoped grind =] theorem bytesToNatLE_cons (b : Byte) (bs : List Byte) :
    bytesToNatLE (b :: bs) = b.val + 256 * bytesToNatLE bs := rfl

/-- `bytesToNatLE bs` always lies strictly below `256 ^ bs.length`. -/
theorem bytesToNatLE_lt (bs : List Byte) : bytesToNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [bytesToNatLE_cons, List.length_cons, pow_succ']
    have hb : b.val < 256 := b.isLt
    omega

scoped grind_pattern bytesToNatLE_lt => bytesToNatLE bs

/-- RFC 9496 Section 4.3.4 little-endian field-element decoding for `ristretto255`: decodes a
32-byte little-endian chunk, clears bit 255 (`% 2^255`), and reduces modulo `2^255 - 19`. -/
@[expose] def ristretto255DecodeFieldLE (bs : List Byte) : ℕ :=
  (bytesToNatLE bs % 2 ^ 255) % ristretto255Prime

/-- `ristretto255DecodeFieldLE` always yields a canonical field representative `< 2^255 - 19`. -/
theorem ristretto255DecodeFieldLE_lt (bs : List Byte) :
    ristretto255DecodeFieldLE bs < ristretto255Prime :=
  Nat.mod_lt _ (by decide)

scoped grind_pattern ristretto255DecodeFieldLE_lt => ristretto255DecodeFieldLE bs

/-- Split a 64-byte uniform byte string into the two little-endian `GF(2^255 - 19)` elements
specified by RFC 9496 Section 4.3.4 (`b[0..32]` and `b[32..64]`, each with bit 255 cleared and
reduced modulo `2^255 - 19`). Returns `none` unless `uniform.length = 64`. -/
@[expose] def ristretto255SplitUniformBytes (uniform : List Byte) : Option (ℕ × ℕ) :=
  if uniform.length == 64 then
    some (ristretto255DecodeFieldLE (uniform.take 32),
      ristretto255DecodeFieldLE (uniform.drop 32))
  else none

/-- `ristretto255SplitUniformBytes` succeeds if and only if the input has length 64 bytes. -/
@[simp, scoped grind =] theorem ristretto255SplitUniformBytes_isSome_iff (uniform : List Byte) :
    (ristretto255SplitUniformBytes uniform).isSome ↔ uniform.length = 64 := by
  unfold ristretto255SplitUniformBytes
  split_ifs with h <;> simp_all

/-- Both field elements returned by `ristretto255SplitUniformBytes` lie strictly below
`ristretto255Prime`. -/
theorem ristretto255SplitUniformBytes_lt {uniform : List Byte} {r0 r1 : ℕ}
    (h : ristretto255SplitUniformBytes uniform = some (r0, r1)) :
    r0 < ristretto255Prime ∧ r1 < ristretto255Prime := by
  unfold ristretto255SplitUniformBytes at h
  split_ifs at h with hlen
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1 ▸ ristretto255DecodeFieldLE_lt _, h.2 ▸ ristretto255DecodeFieldLE_lt _⟩

/-- RFC 9380 Appendix B `hash_to_ristretto255` (`ristretto255_XMD:SHA-512_R255MAP_RO_`): expands
`msg` to 64 uniform bytes via `ristretto255ExpandMessage` (`expand_message_xmd(SHA-512)`) and
applies the RFC 9496 Section 4.3.4 one-way map `fromUniformBytes`. Note: per RFC 9380 Section 8.5,
`ristretto255` MUST NOT use 48-byte big-endian `hash_to_field`. -/
@[expose] def hashToRistretto255 {G : Type*} (fromUniformBytes : List Byte → G)
    (dst msg : List Byte) : Option G :=
  (ristretto255ExpandMessage msg dst).map fromUniformBytes

/-- RFC 9380 Appendix B + RFC 9496 Section 4.3.4 `hash_to_ristretto255` factored through an
element-level map `mapElem : ZMod ristretto255Prime → G` (e.g., RFC 9496 Section 4.3.4 `MAP`):
expands `msg` to 64 bytes, splits into two 32-byte little-endian bit-255-masked field elements
`(r0, r1)`, and returns `mapElem r0 + mapElem r1`. -/
@[expose] def hashToRistretto255FromMap {G : Type*} [AddCommGroup G]
    (mapElem : ZMod ristretto255Prime → G) (dst msg : List Byte) : Option G :=
  (ristretto255ExpandMessage msg dst).bind fun uniform =>
    (ristretto255SplitUniformBytes uniform).map fun (r0, r1) =>
      mapElem (r0 : ZMod ristretto255Prime) + mapElem (r1 : ZMod ristretto255Prime)

/-- `hashToRistretto255FromMap` agrees with `hashToRistretto255` instantiated with the RFC 9496
Section 4.3.4 two-chunk little-endian map. -/
theorem hashToRistretto255FromMap_eq_hashToRistretto255 {G : Type*} [AddCommGroup G]
    (mapElem : ZMod ristretto255Prime → G) (dst msg : List Byte) :
    hashToRistretto255FromMap mapElem dst msg =
      hashToRistretto255
        (fun uniform =>
          mapElem (ristretto255DecodeFieldLE (uniform.take 32) : ZMod ristretto255Prime) +
            mapElem (ristretto255DecodeFieldLE (uniform.drop 32) : ZMod ristretto255Prime))
        dst msg := by
  unfold hashToRistretto255FromMap hashToRistretto255
  cases h : ristretto255ExpandMessage msg dst with
  | none => rfl
  | some uniform =>
    have hlen : uniform.length = 64 := ristretto255ExpandMessage_length h
    simp [ristretto255SplitUniformBytes, hlen]

end Cslib.Crypto.HashToCurve
