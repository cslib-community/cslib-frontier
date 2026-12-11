/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.SBox

/-!
# Canright's compact AES S-box, as in OpenTitan

Canright computes the inverse in `GF(2⁸)` in a tower of fields `GF(2⁸) ⊃ GF(2⁴) ⊃ GF(2²)` with
normal bases, which makes a small circuit. OpenTitan's AES S-boxes, masked (`aes_sbox_dom.sv`) and
unmasked (`aes_sbox_canright.sv`), use this arithmetic, written in
`hw/ip/aes/rtl/aes_sbox_canright_pkg.sv` and `aes_sbox_canright.sv`. This file transcribes it
from the RTL of OpenTitan (lowRISC/opentitan, commit
`5b9b68456fbfad3f23f837c9fe025561b0c6e9a4`, Apache-2.0), on
natural numbers below `4`, `16` and `256` with the RTL's bit numbering:

* `GF(2²)` in the normal basis `[Ω², Ω]`: `Cslib.Crypto.AES.Canright.mul2` (`aes_mul_gf2p2`),
  `scaleOmega2` (`aes_scale_omega2_gf2p2`), `scaleOmega` (`aes_scale_omega_gf2p2`), `square2`
  (`aes_square_gf2p2`);
* `GF(2⁴)` in the normal basis `[α⁸, α²]`: `mul4` (`aes_mul_gf2p4`), `squareScale`
  (`aes_square_scale_gf2p4_gf2p2`), `inv4` (`aes_inverse_gf2p4`);
* `GF(2⁸)`: `inv8` (`aes_inverse_gf2p8`);
* the basis changes `A2X`, `X2A`, `X2S`, `S2X` and the matrix-vector product `mvm` (`aes_mvm` of
  `aes_pkg.sv`): bit `i` of `mvm v M` is the sum over `j` of bit `i` of `M[j]` times bit `7 - j` of
  `v`.

Nothing here is taken from Canright's papers: the field and basis facts are not stated, and the
constants are checked against the standard instead. The kernel checks that the composition of the
RTL, `X2S · inv8 · A2X` plus `{63}`, is the AES S-box of FIPS 197 on every byte
(`Cslib.Crypto.AES.Canright.sbox_eq`), and that the inverse cipher's path, `X2A · inv8 · S2X` after
adding `{63}`, inverts it (`Cslib.Crypto.AES.Canright.invSbox_sbox`). As a consequence `inv8` is
the inversion of `GF(2⁸)` in the basis `A2X` maps to (`Cslib.Crypto.AES.Canright.inv8_mvm`).
`mvm` reads only the low 8 bits of `v` (`Cslib.Crypto.AES.Canright.mvm_mod`), so the forward
statements hold for every natural number.

## Main definitions

* `Cslib.Crypto.AES.Canright.mul2`, `mul4`, `squareScale`, `inv4`, `inv8`, `mvm`, `A2X`, `X2A`,
  `X2S`, `S2X`, `Cslib.Crypto.AES.Canright.sbox`, `Cslib.Crypto.AES.Canright.invSbox`.

## Main results

* `Cslib.Crypto.AES.Canright.sbox_eq`, `Cslib.Crypto.AES.Canright.invSbox_sbox`,
  `Cslib.Crypto.AES.Canright.sbox_invSbox`, `Cslib.Crypto.AES.Canright.inv8_mvm`.

## References

* D. Canright, *A Very Compact Rijndael S-box*, technical report, Naval Postgraduate School, 2005
  [Canright2005Report] (cited by the RTL for its figures; not consulted here).
* D. Canright and L. Batina, *A Very Compact "Perfectly Masked" S-Box for AES*, ACNS 2008
  [CanrightBatina2008] (the RTL cites the corrected version, IACR ePrint 2009/011; not consulted
  here).
-/

@[expose] public section

namespace Cslib.Crypto.AES.Canright

/-- Bit `i` of `g` as `0` or `1`. -/
def bit (g i : ℕ) : ℕ := (g >>> i) % 2

/-- The element of `GF(2²)` with bits `[1] = h` and `[0] = l`. -/
def mk2 (h l : ℕ) : ℕ := 2 * (h % 2) + l % 2

/-- Multiplication in `GF(2²)`, normal basis `[Ω², Ω]` (`aes_mul_gf2p2`). -/
def mul2 (g d : ℕ) : ℕ :=
  let a := bit g 1 * bit d 1
  let b := ((bit g 1 + bit g 0) % 2) * ((bit d 1 + bit d 0) % 2)
  let c := bit g 0 * bit d 0
  mk2 (a + b) (c + b)

/-- Scaling by `Ω² = N` in `GF(2²)` (`aes_scale_omega2_gf2p2`). -/
def scaleOmega2 (g : ℕ) : ℕ := mk2 (bit g 0) (bit g 1 + bit g 0)

/-- Scaling by `Ω = N²` in `GF(2²)` (`aes_scale_omega_gf2p2`). -/
def scaleOmega (g : ℕ) : ℕ := mk2 (bit g 1 + bit g 0) (bit g 1)

/-- Squaring in `GF(2²)` (`aes_square_gf2p2`): the two bits swap. -/
def square2 (g : ℕ) : ℕ := mk2 (bit g 0) (bit g 1)

/-- The high half `[3:2]` of a 4-bit value. -/
def hi4 (g : ℕ) : ℕ := (g >>> 2) % 4

/-- The low half `[1:0]` of a 4-bit value. -/
def lo4 (g : ℕ) : ℕ := g % 4

/-- The 4-bit value with halves `h` (`[3:2]`) and `l` (`[1:0]`). -/
def mk4 (h l : ℕ) : ℕ := 4 * (h % 4) + l % 4

/-- Multiplication in `GF(2⁴)`, normal basis `[α⁸, α²]` (`aes_mul_gf2p4`). -/
def mul4 (γ δ : ℕ) : ℕ :=
  let a := mul2 (hi4 γ) (hi4 δ)
  let b := mul2 (hi4 γ ^^^ lo4 γ) (hi4 δ ^^^ lo4 δ)
  let c := mul2 (lo4 γ) (lo4 δ)
  mk4 (a ^^^ scaleOmega2 b) (c ^^^ scaleOmega2 b)

/-- Squaring and scaling by `ν` in `GF(2⁴)` (`aes_square_scale_gf2p4_gf2p2`). -/
def squareScale (γ : ℕ) : ℕ := mk4 (square2 (hi4 γ ^^^ lo4 γ)) (scaleOmega (square2 (lo4 γ)))

/-- Inversion in `GF(2⁴)` (`aes_inverse_gf2p4` of `aes_sbox_canright.sv`). -/
def inv4 (γ : ℕ) : ℕ :=
  let a := hi4 γ ^^^ lo4 γ
  let b := mul2 (hi4 γ) (lo4 γ)
  let c := scaleOmega2 (square2 a)
  let d := square2 (c ^^^ b)
  mk4 (mul2 d (lo4 γ)) (mul2 d (hi4 γ))

/-- The high half `[7:4]` of a byte. -/
def hi8 (g : ℕ) : ℕ := (g >>> 4) % 16

/-- The low half `[3:0]` of a byte. -/
def lo8 (g : ℕ) : ℕ := g % 16

/-- The byte with halves `h` (`[7:4]`) and `l` (`[3:0]`). -/
def mk8 (h l : ℕ) : ℕ := 16 * (h % 16) + l % 16

/-- Inversion in `GF(2⁸)` in Canright's normal basis (`aes_inverse_gf2p8` of
`aes_sbox_canright.sv`). -/
def inv8 (γ : ℕ) : ℕ :=
  let a := hi8 γ ^^^ lo8 γ
  let b := mul4 (hi8 γ) (lo8 γ)
  let c := squareScale a
  let d := inv4 (c ^^^ b)
  mk8 (mul4 d (lo8 γ)) (mul4 d (hi8 γ))

/-- The matrix-vector product of `aes_mvm`: the sum (`xor`) of the rows `M[j]` for which bit
`7 - j` of `v` is set. -/
def mvm (v : ℕ) (M : List ℕ) : ℕ :=
  (List.range 8).foldl (fun acc j => if v.testBit (7 - j) then acc ^^^ M.getD j 0 else acc) 0

/-- From the polynomial basis to the normal basis (`A2X`). -/
def A2X : List ℕ := [0x98, 0xf3, 0xf2, 0x48, 0x09, 0x81, 0xa9, 0xff]

/-- From the normal basis to the polynomial basis (`X2A`). -/
def X2A : List ℕ := [0x64, 0x78, 0x6e, 0x8c, 0x68, 0x29, 0xde, 0x60]

/-- From the normal basis to the polynomial basis, then the linear part of the affine
transformation (`X2S`). -/
def X2S : List ℕ := [0x58, 0x2d, 0x9e, 0x0b, 0xdc, 0x04, 0x03, 0x24]

/-- The inverse of the linear part of the affine transformation, then to the normal basis
(`S2X`). -/
def S2X : List ℕ := [0x8c, 0x79, 0x05, 0xeb, 0x12, 0x04, 0x51, 0x53]

/-- The forward S-box of `aes_sbox_canright.sv` (`op_i = CIPH_FWD`). -/
def sbox (x : ℕ) : ℕ := mvm (inv8 (mvm x A2X)) X2S ^^^ 0x63

/-- The inverse S-box of `aes_sbox_canright.sv` (`op_i = CIPH_INV`). -/
def invSbox (x : ℕ) : ℕ := mvm (inv8 (mvm (x ^^^ 0x63) S2X)) X2A

/-- `mvm` reads only the low 8 bits of `v`. -/
theorem mvm_mod (v : ℕ) (M : List ℕ) : mvm v M = mvm (v % 256) M := by
  unfold mvm
  congr 1
  funext acc j
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  simp [show 7 - j < 8 by omega]

/-- **Canright's S-box, as written in OpenTitan's RTL, is the AES S-box**, on every byte (and on
every natural number, through its low 8 bits). -/
theorem sbox_eq (x : ℕ) : sbox x = AES.sbox x := by
  have h : (List.range 256).all (fun n => sbox n == AES.sbox n) = true := by decide +kernel
  have hx := Nat.mod_lt x (by omega : 0 < 256)
  rw [sbox, mvm_mod x, AES.sbox_mod x, ← sbox]
  simpa using List.all_eq_true.1 h (x % 256) (List.mem_range.2 hx)

/-- **The inverse cipher's path inverts the S-box** on every byte. -/
theorem invSbox_sbox {x : ℕ} (hx : x < 256) : invSbox (AES.sbox x) = x := by
  have h : (List.range 256).all (fun n => invSbox (AES.sbox n) == n) = true := by decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

/-- The S-box after the inverse cipher's path is the identity on every byte. -/
theorem sbox_invSbox {x : ℕ} (hx : x < 256) : AES.sbox (invSbox x) = x := by
  have h : (List.range 256).all (fun n => AES.sbox (invSbox n) == n) = true := by decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

/-- **`inv8` inverts in `GF(2⁸)`**: in the basis that `A2X` maps to, `inv8` is the AES field's
inversion (with `0 ↦ 0`). -/
theorem inv8_mvm (x : ℕ) : inv8 (mvm x A2X) = mvm (AES.inv x) A2X := by
  have h : (List.range 256).all (fun n => inv8 (mvm n A2X) == mvm (AES.inv n) A2X) = true := by
    decide +kernel
  have hx := Nat.mod_lt x (by omega : 0 < 256)
  rw [mvm_mod x, AES.inv_mod x]
  simpa using List.all_eq_true.1 h (x % 256) (List.mem_range.2 hx)

end Cslib.Crypto.AES.Canright
