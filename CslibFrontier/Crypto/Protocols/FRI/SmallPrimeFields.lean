/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.BinomialExt
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Small-Prime STARK Fields: Goldilocks, BabyBear, and KoalaBear

Kernel-checked algebraic definitions and identities for three standard small-prime STARK fields
and their binomial extension fields:

* **Goldilocks:** `p_G = 2 ^ 64 - 2 ^ 32 + 1` (exact two-adicity `32`), Solinas identities
  `2 ^ 64 ≡ 2 ^ 32 - 1` and `2 ^ 96 ≡ -1 (mod p_G)`, primitive `2 ^ 32`-th root
  `ω_{G,32} = 1753635133440165772`, and quadratic extension
  `GoldilocksExt2 = QuadraticAlgebra (ZMod p_G) 7 0 ≅ 𝔽_{p_G}[u] / (u ^ 2 - 7)` of cardinality
  `p_G ^ 2`.
* **BabyBear:** `p_B = 2 ^ 31 - 2 ^ 27 + 1` (exact two-adicity `27`), 32-bit Montgomery negative
  inverse `p_B * 0x77FFFFFF ≡ -1 (mod 2 ^ 32)`, primitive `2 ^ 27`-th root
  `ω_{B,27} = 440564289`, and quartic extension
  `BabyBearExt4 = 𝔽_{p_B}[u] / (u ^ 4 - 11)` of cardinality `p_B ^ 4`.
* **KoalaBear:** `p_K = 2 ^ 31 - 2 ^ 24 + 1` (exact two-adicity `24`), 32-bit Montgomery negative
  inverse `p_K * 0x7EFFFFFF ≡ -1 (mod 2 ^ 32)`, primitive `2 ^ 24`-th root
  `ω_{K,24} = 1791270792`, and quartic extension
  `KoalaBearExt4 = 𝔽_{p_K}[u] / (u ^ 4 - 3)` of cardinality `p_K ^ 4`.

All three moduli are certified prime in a single shared `Cslib.Pratt` certificate via one
`decide +kernel` check (without `native_decide`). Half-order root-of-unity checks and Euler
non-square witnesses are likewise discharged via `Nat.powMod` and `decide +kernel`, reusing
Mathlib's `ZMod.euler_criterion`, `ZMod.exists_sq_eq_neg_one_iff`, and
`irreducible_X_sq_sub_C_iff_not_isSquare`. Exact two-adicity of each `p - 1` is recorded by
`goldilocks_twoAdicity`, `babyBear_twoAdicity`, and `koalaBear_twoAdicity`.

**Source note:** The concrete parameter choices (moduli, non-residues, roots, and Montgomery
constants) follow the Plonky2 and Plonky3 conventions (locators not verified against the source
repositories here); the algebraic properties below are proved directly in Lean for the stated
constants.

## Scope

This module supplies the concrete base fields, extension fields, and algebraic field witnesses
(`*_two_ne_zero`, `*_shift_ne_zero`, and `*_twoAdicRoot_isPrimitiveRoot`) matching the planned
caller `FRISmoothParams` in `CslibFrontier.Crypto.Protocols.FRI.Protocol`. Serialization codecs,
NTT/folding procedures, and concrete FRI protocol instances live outside this module.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.goldilocksP`, `babyBearP`, `koalaBearP`: prime moduli together with
  their Montgomery, non-residue/shift, two-adicity, `2⁻¹`, and maximal 2-adic root constants.
* `Cslib.Crypto.Protocols.FRI.GoldilocksExt2`, `BabyBearExt4`, `KoalaBearExt4`: concrete binomial
  extension fields (`GoldilocksExt2` reusing Mathlib's `QuadraticAlgebra`, and the two quartic
  fields reusing `Cslib.BinomialExt4`), equipped with `Field`, `Fintype`, `CharP`, and
  `DecidableEq`.
* `Cslib.Crypto.Protocols.FRI.goldilocksExt2TwoAdicRoot`, `babyBearExt4TwoAdicRoot`,
  `koalaBearExt4TwoAdicRoot`: lifted 2-adic roots of unity in the three extensions.

## Main results

* `Cslib.Crypto.Protocols.FRI.goldilocksP_prime`, `babyBearP_prime`, `koalaBearP_prime`:
  kernel-checked Pratt primality theorems (with `Fact (Nat.Prime _)` and `NeZero _` instances).
* `Cslib.Crypto.Protocols.FRI.goldilocks_solinas_64`, `goldilocks_solinas_96`,
  `babyBear_montgomery_inv`, `koalaBear_montgomery_inv`, `babyBearR_zmod`, `babyBearR2_zmod`,
  `koalaBearR_zmod`, `koalaBearR2_zmod`, `goldilocksInv2_zmod`, `babyBearInv2_zmod`,
  `koalaBearInv2_zmod`: Solinas, 32-bit Montgomery, and `2⁻¹` identities.
* `Cslib.Crypto.Protocols.FRI.goldilocksOmega32_isPrimitiveRoot`,
  `babyBearOmega27_isPrimitiveRoot`, `koalaBearOmega24_isPrimitiveRoot`,
  `goldilocks_twoAdicRoot_isPrimitiveRoot`, `babyBear_twoAdicRoot_isPrimitiveRoot`,
  `koalaBear_twoAdicRoot_isPrimitiveRoot`: primitive 2-adic roots of unity and their
  extension-field lifts.
* `Cslib.Crypto.Protocols.FRI.goldilocksW_not_isSquare`, `babyBearW_not_isSquare`,
  `koalaBearW_not_isSquare`, `goldilocks_ext2_irreducible`, `babyBear_ext4_irreducible`,
  `koalaBear_ext4_irreducible`: non-square witnesses and irreducibility of `X ^ 2 - C 7`,
  `X ^ 4 - C 11`, and `X ^ 4 - C 3`.
* `Cslib.Crypto.Protocols.FRI.goldilocksExt2_card`, `babyBearExt4_card`, `koalaBearExt4_card`:
  exact extension cardinalities `p_G ^ 2`, `p_B ^ 4`, and `p_K ^ 4`.

## References

* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed. (locator not
  verified).
* [V. R. Pratt, *Every prime has a succinct certificate*][Pratt1975], rules p. 215,
  Theorems 1–2, pp. 216–217.
* Polygon Zero, *Plonky2: Fast Recursive Arguments with PLONK and FRI*, 2022 (locator not
  verified).
* Polygon Zero, *Plonky3* (`goldilocks`, `baby-bear`, `koala-bear`; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open Polynomial

/-! ### 1. Field Constants -/

/-- Goldilocks prime `p_G = 2 ^ 64 - 2 ^ 32 + 1 = 0xFFFFFFFF00000001`. -/
@[expose] def goldilocksP : ℕ := 18446744069414584321

/-- Goldilocks quadratic non-residue `W_G = 7` defining `X ^ 2 - C 7` (also used as the
primitive-root witness in the private Pratt certificate; primitivity is not exported separately). -/
@[expose] def goldilocksW : ℕ := 7

/-- Goldilocks primitive `2 ^ 32`-th root of unity `1753635133440165772`. -/
@[expose] def goldilocksOmega32 : ℕ := 1753635133440165772

/-- Goldilocks exact two-adicity (`32`). -/
@[expose] def goldilocksTwoAdicity : ℕ := 32

/-- Goldilocks `2⁻¹ mod p_G`. -/
@[expose] def goldilocksInv2 : ℕ := 9223372034707292161

/-- BabyBear prime `p_B = 2 ^ 31 - 2 ^ 27 + 1 = 0x78000001`. -/
@[expose] def babyBearP : ℕ := 2013265921

/-- BabyBear negative Montgomery inverse `-p_B⁻¹ mod 2 ^ 32 = 0x77FFFFFF`. -/
@[expose] def babyBearInvNeg : ℕ := 2013265919

/-- BabyBear Montgomery constant `R = 2 ^ 32 mod p_B`. -/
@[expose] def babyBearR : ℕ := 268435454

/-- BabyBear Montgomery constant `R ^ 2 = 2 ^ 64 mod p_B`. -/
@[expose] def babyBearR2 : ℕ := 1172168163

/-- BabyBear coset shift `g_B = 31` (also used as the primitive-root witness in the private Pratt
certificate; primitivity is not exported separately). -/
@[expose] def babyBearGen : ℕ := 31

/-- BabyBear quadratic non-residue `W_B = 11` defining `X ^ 4 - C 11`. -/
@[expose] def babyBearW : ℕ := 11

/-- BabyBear primitive `2 ^ 27`-th root of unity `440564289`. -/
@[expose] def babyBearOmega27 : ℕ := 440564289

/-- BabyBear exact two-adicity (`27`). -/
@[expose] def babyBearTwoAdicity : ℕ := 27

/-- BabyBear `2⁻¹ mod p_B`. -/
@[expose] def babyBearInv2 : ℕ := 1006632961

/-- KoalaBear prime `p_K = 2 ^ 31 - 2 ^ 24 + 1 = 0x7F000001`. -/
@[expose] def koalaBearP : ℕ := 2130706433

/-- KoalaBear negative Montgomery inverse `-p_K⁻¹ mod 2 ^ 32 = 0x7EFFFFFF`. -/
@[expose] def koalaBearInvNeg : ℕ := 2130706431

/-- KoalaBear Montgomery constant `R = 2 ^ 32 mod p_K`. -/
@[expose] def koalaBearR : ℕ := 33554430

/-- KoalaBear Montgomery constant `R ^ 2 = 2 ^ 64 mod p_K`. -/
@[expose] def koalaBearR2 : ℕ := 402124772

/-- KoalaBear quadratic non-residue `W_K = 3` defining `X ^ 4 - C 3` (also used as the
primitive-root witness in the private Pratt certificate; primitivity is not exported separately). -/
@[expose] def koalaBearW : ℕ := 3

/-- KoalaBear primitive `2 ^ 24`-th root of unity `1791270792`. -/
@[expose] def koalaBearOmega24 : ℕ := 1791270792

/-- KoalaBear exact two-adicity (`24`). -/
@[expose] def koalaBearTwoAdicity : ℕ := 24

/-- KoalaBear `2⁻¹ mod p_K`. -/
@[expose] def koalaBearInv2 : ℕ := 1065353217

/-! ### 2. Shared Pratt Primality Certificate -/

private def babyBearStep : Cslib.Pratt.Step :=
  ⟨babyBearP, 31, List.replicate 27 2 ++ [3, 5]⟩

private def koalaBearStep : Cslib.Pratt.Step :=
  ⟨koalaBearP, 3, List.replicate 24 2 ++ [127]⟩

private def goldilocksStep : Cslib.Pratt.Step :=
  ⟨goldilocksP, 7, List.replicate 32 2 ++ [3, 5, 17, 257, 65537]⟩

private def starkPrimeCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨17, 3, [2, 2, 2, 2]⟩
  , ⟨127, 3, [2, 3, 3, 7]⟩
  , ⟨257, 3, List.replicate 8 2⟩
  , ⟨65537, 3, List.replicate 16 2⟩
  , babyBearStep
  , koalaBearStep
  , goldilocksStep ]

private theorem starkPrimeCert_valid : Cslib.Pratt.check starkPrimeCert = true := by
  decide +kernel

/-- Goldilocks modulus `p_G = 2 ^ 64 - 2 ^ 32 + 1` is prime (certified via `Cslib.Pratt`). -/
theorem goldilocksP_prime : Nat.Prime goldilocksP :=
  Cslib.Pratt.prime_of_check starkPrimeCert_valid (s := goldilocksStep)
    (by simp only [starkPrimeCert, List.mem_cons, true_or, or_true])

/-- BabyBear modulus `p_B = 2 ^ 31 - 2 ^ 27 + 1` is prime (certified via `Cslib.Pratt`). -/
theorem babyBearP_prime : Nat.Prime babyBearP :=
  Cslib.Pratt.prime_of_check starkPrimeCert_valid (s := babyBearStep)
    (by simp only [starkPrimeCert, List.mem_cons, true_or, or_true])

/-- KoalaBear modulus `p_K = 2 ^ 31 - 2 ^ 24 + 1` is prime (certified via `Cslib.Pratt`). -/
theorem koalaBearP_prime : Nat.Prime koalaBearP :=
  Cslib.Pratt.prime_of_check starkPrimeCert_valid (s := koalaBearStep)
    (by simp only [starkPrimeCert, List.mem_cons, true_or, or_true])

instance : Fact (Nat.Prime goldilocksP) := ⟨goldilocksP_prime⟩
instance : Fact (Nat.Prime babyBearP) := ⟨babyBearP_prime⟩
instance : Fact (Nat.Prime koalaBearP) := ⟨koalaBearP_prime⟩
instance : NeZero goldilocksP := ⟨goldilocksP_prime.ne_zero⟩
instance : NeZero babyBearP := ⟨babyBearP_prime.ne_zero⟩
instance : NeZero koalaBearP := ⟨koalaBearP_prime.ne_zero⟩

/-- `2 ≠ 0` in `ZMod goldilocksP`. -/
theorem goldilocks_two_ne_zero : (2 : ZMod goldilocksP) ≠ 0 := by decide

/-- `2 ≠ 0` in `ZMod babyBearP`. -/
theorem babyBear_two_ne_zero : (2 : ZMod babyBearP) ≠ 0 := by decide

/-- `2 ≠ 0` in `ZMod koalaBearP`. -/
theorem koalaBear_two_ne_zero : (2 : ZMod koalaBearP) ≠ 0 := by decide

/-! ### 3. Solinas, Montgomery, `inv2`, and Exact Two-Adicity Identities -/

private theorem zmod_mul_eq_neg_one_of_mod {a b m : ℕ} (h : (a * b + 1) % m = 0) :
    (a : ZMod m) * (b : ZMod m) = -1 := by
  have h0 : ((a * b + 1 : ℕ) : ZMod m) = 0 := by
    rw [← ZMod.natCast_mod, h, Nat.cast_zero]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

private theorem zmod_pow2_eq_of_mod {c k p : ℕ} (h : c = 2 ^ k % p) :
    (c : ZMod p) = (2 : ZMod p) ^ k := by
  rw [h, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

private theorem zmod_eq_inv_two_of_mod {c p : ℕ} [Fact p.Prime] (h : 2 * c % p = 1) :
    (c : ZMod p) = (2 : ZMod p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← ZMod.natCast_mod, h, Nat.cast_one]

/-- Goldilocks Solinas identity `2 ^ 64 ≡ 2 ^ 32 - 1 (mod p_G)`. -/
theorem goldilocks_solinas_64 :
    (2 : ZMod goldilocksP) ^ 64 = (2 : ZMod goldilocksP) ^ 32 - 1 := by
  have h : (2 ^ 64 : ℕ) = goldilocksP + (2 ^ 32 - 1) := by decide
  have hcast : ((2 ^ 64 : ℕ) : ZMod goldilocksP) = ((2 ^ 32 - 1 : ℕ) : ZMod goldilocksP) := by
    rw [h, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hsub : ((2 ^ 32 - 1 : ℕ) : ZMod goldilocksP) + ((1 : ℕ) : ZMod goldilocksP) =
      ((2 ^ 32 : ℕ) : ZMod goldilocksP) := by
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ZMod goldilocksP) (by decide : 2 ^ 32 - 1 + 1 = 2 ^ 32)
  rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hsub
  rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
  exact eq_sub_of_add_eq (hcast.symm ▸ hsub)

/-- Goldilocks Solinas identity `2 ^ 96 ≡ -1 (mod p_G)`. -/
theorem goldilocks_solinas_96 : (2 : ZMod goldilocksP) ^ 96 = -1 := by
  have h96 : (2 : ZMod goldilocksP) ^ 96 =
      (2 : ZMod goldilocksP) ^ 64 * (2 : ZMod goldilocksP) ^ 32 := by
    rw [← pow_add]
  rw [h96, goldilocks_solinas_64]
  have hsq : ((2 : ZMod goldilocksP) ^ 32) ^ 2 = (2 : ZMod goldilocksP) ^ 64 := by
    rw [← pow_mul]
  linear_combination hsq + goldilocks_solinas_64

/-- BabyBear 32-bit Montgomery negative inverse `p_B * 0x77FFFFFF ≡ -1 (mod 2 ^ 32)`. -/
theorem babyBear_montgomery_inv :
    (babyBearP : ZMod (2 ^ 32)) * (babyBearInvNeg : ZMod (2 ^ 32)) = -1 :=
  zmod_mul_eq_neg_one_of_mod (by decide)

/-- KoalaBear 32-bit Montgomery negative inverse `p_K * 0x7EFFFFFF ≡ -1 (mod 2 ^ 32)`. -/
theorem koalaBear_montgomery_inv :
    (koalaBearP : ZMod (2 ^ 32)) * (koalaBearInvNeg : ZMod (2 ^ 32)) = -1 :=
  zmod_mul_eq_neg_one_of_mod (by decide)

/-- BabyBear Montgomery constant `babyBearR = 2 ^ 32` in `ZMod babyBearP`. -/
theorem babyBearR_zmod : (babyBearR : ZMod babyBearP) = (2 : ZMod babyBearP) ^ 32 :=
  zmod_pow2_eq_of_mod (by decide)

/-- BabyBear Montgomery constant `babyBearR2 = 2 ^ 64` in `ZMod babyBearP`. -/
theorem babyBearR2_zmod : (babyBearR2 : ZMod babyBearP) = (2 : ZMod babyBearP) ^ 64 :=
  zmod_pow2_eq_of_mod (by decide)

/-- KoalaBear Montgomery constant `koalaBearR = 2 ^ 32` in `ZMod koalaBearP`. -/
theorem koalaBearR_zmod : (koalaBearR : ZMod koalaBearP) = (2 : ZMod koalaBearP) ^ 32 :=
  zmod_pow2_eq_of_mod (by decide)

/-- KoalaBear Montgomery constant `koalaBearR2 = 2 ^ 64` in `ZMod koalaBearP`. -/
theorem koalaBearR2_zmod : (koalaBearR2 : ZMod koalaBearP) = (2 : ZMod koalaBearP) ^ 64 :=
  zmod_pow2_eq_of_mod (by decide)

/-- Exact `2⁻¹` identity for Goldilocks. -/
theorem goldilocksInv2_zmod : (goldilocksInv2 : ZMod goldilocksP) = (2 : ZMod goldilocksP)⁻¹ :=
  zmod_eq_inv_two_of_mod (by decide)

/-- Exact `2⁻¹` identity for BabyBear. -/
theorem babyBearInv2_zmod : (babyBearInv2 : ZMod babyBearP) = (2 : ZMod babyBearP)⁻¹ :=
  zmod_eq_inv_two_of_mod (by decide)

/-- Exact `2⁻¹` identity for KoalaBear. -/
theorem koalaBearInv2_zmod : (koalaBearInv2 : ZMod koalaBearP) = (2 : ZMod koalaBearP)⁻¹ :=
  zmod_eq_inv_two_of_mod (by decide)

/-- Exact two-adicity of `goldilocksP - 1`: divisible by `2 ^ 32` and not by `2 ^ 33`. -/
theorem goldilocks_twoAdicity :
    2 ^ goldilocksTwoAdicity ∣ goldilocksP - 1 ∧
      ¬ 2 ^ (goldilocksTwoAdicity + 1) ∣ goldilocksP - 1 := by
  decide

/-- Exact two-adicity of `babyBearP - 1`: divisible by `2 ^ 27` and not by `2 ^ 28`. -/
theorem babyBear_twoAdicity :
    2 ^ babyBearTwoAdicity ∣ babyBearP - 1 ∧
      ¬ 2 ^ (babyBearTwoAdicity + 1) ∣ babyBearP - 1 := by
  decide

/-- Exact two-adicity of `koalaBearP - 1`: divisible by `2 ^ 24` and not by `2 ^ 25`. -/
theorem koalaBear_twoAdicity :
    2 ^ koalaBearTwoAdicity ∣ koalaBearP - 1 ∧
      ¬ 2 ^ (koalaBearTwoAdicity + 1) ∣ koalaBearP - 1 := by
  decide

/-! ### 4. Primitive 2-Adic Roots of Unity -/

/-- `goldilocksOmega32` is a primitive `2 ^ goldilocksTwoAdicity`-th root of unity. -/
theorem goldilocksOmega32_isPrimitiveRoot :
    IsPrimitiveRoot (goldilocksOmega32 : ZMod goldilocksP) (2 ^ goldilocksTwoAdicity) :=
  isPrimitiveRoot_two_pow_of_pow_half (k := 31) goldilocks_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod goldilocksOmega32 (2 ^ 31) goldilocksP
      (by decide) (by decide +kernel))

/-- `babyBearOmega27` is a primitive `2 ^ babyBearTwoAdicity`-th root of unity. -/
theorem babyBearOmega27_isPrimitiveRoot :
    IsPrimitiveRoot (babyBearOmega27 : ZMod babyBearP) (2 ^ babyBearTwoAdicity) :=
  isPrimitiveRoot_two_pow_of_pow_half (k := 26) babyBear_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod babyBearOmega27 (2 ^ 26) babyBearP
      (by decide) (by decide +kernel))

/-- `koalaBearOmega24` is a primitive `2 ^ koalaBearTwoAdicity`-th root of unity. -/
theorem koalaBearOmega24_isPrimitiveRoot :
    IsPrimitiveRoot (koalaBearOmega24 : ZMod koalaBearP) (2 ^ koalaBearTwoAdicity) :=
  isPrimitiveRoot_two_pow_of_pow_half (k := 23) koalaBear_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod koalaBearOmega24 (2 ^ 23) koalaBearP
      (by decide) (by decide +kernel))

/-- Primitive `2 ^ k`-th root of unity in `ZMod goldilocksP` for `k ≤ goldilocksTwoAdicity`. -/
theorem goldilocks_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ goldilocksTwoAdicity) :
    IsPrimitiveRoot
      ((twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 k : ℕ) : ZMod goldilocksP)
      (2 ^ k) :=
  twoAdicRoot_isPrimitiveRoot goldilocksOmega32_isPrimitiveRoot hk

/-- Primitive `2 ^ k`-th root of unity in `ZMod babyBearP` for `k ≤ babyBearTwoAdicity`. -/
theorem babyBear_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ babyBearTwoAdicity) :
    IsPrimitiveRoot
      ((twoAdicRoot babyBearP babyBearTwoAdicity babyBearOmega27 k : ℕ) : ZMod babyBearP)
      (2 ^ k) :=
  twoAdicRoot_isPrimitiveRoot babyBearOmega27_isPrimitiveRoot hk

/-- Primitive `2 ^ k`-th root of unity in `ZMod koalaBearP` for `k ≤ koalaBearTwoAdicity`. -/
theorem koalaBear_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ koalaBearTwoAdicity) :
    IsPrimitiveRoot
      ((twoAdicRoot koalaBearP koalaBearTwoAdicity koalaBearOmega24 k : ℕ) : ZMod koalaBearP)
      (2 ^ k) :=
  twoAdicRoot_isPrimitiveRoot koalaBearOmega24_isPrimitiveRoot hk

/-! ### 5. Non-Square Witnesses and Extension-Polynomial Irreducibility -/

private theorem not_isSquare_of_pow_eq_neg_one {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (heuler : a ^ (p / 2) = -1) :
    ¬ IsSquare a := by
  rw [ZMod.euler_criterion p ha, heuler]
  intro h
  exact h2 (by linear_combination -h)

/-- `7` is not a square in `ZMod goldilocksP`. -/
theorem goldilocksW_not_isSquare : ¬ IsSquare (goldilocksW : ZMod goldilocksP) :=
  not_isSquare_of_pow_eq_neg_one (by decide) goldilocks_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod goldilocksW (goldilocksP / 2) goldilocksP
      (by decide) (by decide +kernel))

/-- `X ^ 2 - C 7` is irreducible over `ZMod goldilocksP`. -/
theorem goldilocks_ext2_irreducible :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (goldilocksW : ZMod goldilocksP)) :=
  irreducible_X_sq_sub_C_iff_not_isSquare.mpr goldilocksW_not_isSquare

/-- `11` is not a square in `ZMod babyBearP`. -/
theorem babyBearW_not_isSquare : ¬ IsSquare (babyBearW : ZMod babyBearP) :=
  not_isSquare_of_pow_eq_neg_one (by decide) babyBear_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod babyBearW (babyBearP / 2) babyBearP
      (by decide) (by decide +kernel))

/-- `X ^ 4 - C 11` is irreducible over `ZMod babyBearP`. -/
theorem babyBear_ext4_irreducible :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C (babyBearW : ZMod babyBearP)) :=
  irreducible_X_pow_four_sub_C babyBearW_not_isSquare
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by decide))

/-- `3` is not a square in `ZMod koalaBearP`. -/
theorem koalaBearW_not_isSquare : ¬ IsSquare (koalaBearW : ZMod koalaBearP) :=
  not_isSquare_of_pow_eq_neg_one (by decide) koalaBear_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod koalaBearW (koalaBearP / 2) koalaBearP
      (by decide) (by decide +kernel))

/-- `X ^ 4 - C 3` is irreducible over `ZMod koalaBearP`. -/
theorem koalaBear_ext4_irreducible :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C (koalaBearW : ZMod koalaBearP)) :=
  irreducible_X_pow_four_sub_C koalaBearW_not_isSquare
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by decide))

instance : Fact (¬ IsSquare (goldilocksW : ZMod goldilocksP)) := ⟨goldilocksW_not_isSquare⟩
instance : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (goldilocksW : ZMod goldilocksP))) :=
  ⟨goldilocks_ext2_irreducible⟩
instance : Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C (babyBearW : ZMod babyBearP))) :=
  ⟨babyBear_ext4_irreducible⟩
instance : Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C (koalaBearW : ZMod koalaBearP))) :=
  ⟨koalaBear_ext4_irreducible⟩

/-! ### 6. Concrete Extension Fields and Lifted Primitive Roots -/

/-- Goldilocks quadratic extension field
`QuadraticAlgebra (ZMod p_G) 7 0 ≅ 𝔽_{p_G}[u] / (u ^ 2 - 7)`. -/
abbrev GoldilocksExt2 : Type :=
  QuadraticAlgebra (ZMod goldilocksP) (goldilocksW : ZMod goldilocksP) 0

instance instFintypeGoldilocksExt2 : Fintype GoldilocksExt2 :=
  Fintype.ofEquiv (ZMod goldilocksP × ZMod goldilocksP)
    (QuadraticAlgebra.equivProd (goldilocksW : ZMod goldilocksP) 0).symm

instance instCharPGoldilocksExt2 : CharP GoldilocksExt2 goldilocksP :=
  charP_of_injective_algebraMap
    (R := ZMod goldilocksP) (A := GoldilocksExt2)
    QuadraticAlgebra.algebraMap_injective goldilocksP

/-- BabyBear quartic extension field `𝔽_{p_B ^ 4} = 𝔽_{p_B}[u] / (u ^ 4 - 11)`. -/
abbrev BabyBearExt4 : Type := BinomialExt4 (ZMod babyBearP) (babyBearW : ZMod babyBearP)

/-- KoalaBear quartic extension field `𝔽_{p_K ^ 4} = 𝔽_{p_K}[u] / (u ^ 4 - 3)`. -/
abbrev KoalaBearExt4 : Type := BinomialExt4 (ZMod koalaBearP) (koalaBearW : ZMod koalaBearP)

/-- Exact cardinality `|GoldilocksExt2| = goldilocksP ^ 2`. -/
theorem goldilocksExt2_card : Fintype.card GoldilocksExt2 = goldilocksP ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (goldilocksW : ZMod goldilocksP) 0),
    Fintype.card_prod, ZMod.card, sq]

/-- Exact cardinality `|BabyBearExt4| = babyBearP ^ 4`. -/
theorem babyBearExt4_card : Fintype.card BabyBearExt4 = babyBearP ^ 4 := by
  rw [BinomialExt4.card, ZMod.card]

/-- Exact cardinality `|KoalaBearExt4| = koalaBearP ^ 4`. -/
theorem koalaBearExt4_card : Fintype.card KoalaBearExt4 = koalaBearP ^ 4 := by
  rw [BinomialExt4.card, ZMod.card]

/-- Lifted primitive `2 ^ k`-th root of unity in `GoldilocksExt2` for `k ≤ goldilocksTwoAdicity`. -/
@[expose] def goldilocksExt2TwoAdicRoot (k : ℕ) : GoldilocksExt2 :=
  algebraMap (ZMod goldilocksP) GoldilocksExt2
    ((twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 k : ℕ) : ZMod goldilocksP)

/-- Primitivity of `goldilocksExt2TwoAdicRoot k` for `k ≤ goldilocksTwoAdicity`. -/
theorem goldilocksExt2_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ goldilocksTwoAdicity) :
    IsPrimitiveRoot (goldilocksExt2TwoAdicRoot k) (2 ^ k) :=
  (goldilocks_twoAdicRoot_isPrimitiveRoot hk).map_of_injective
    (QuadraticAlgebra.algebraMap_injective (R := ZMod goldilocksP)
      (a := (goldilocksW : ZMod goldilocksP)) (b := 0))

/-- Lifted primitive `2 ^ k`-th root of unity in `BabyBearExt4` for `k ≤ babyBearTwoAdicity`. -/
@[expose] def babyBearExt4TwoAdicRoot (k : ℕ) : BabyBearExt4 :=
  algebraMap (ZMod babyBearP) BabyBearExt4
    ((twoAdicRoot babyBearP babyBearTwoAdicity babyBearOmega27 k : ℕ) : ZMod babyBearP)

/-- Primitivity of `babyBearExt4TwoAdicRoot k` for `k ≤ babyBearTwoAdicity`. -/
theorem babyBearExt4_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ babyBearTwoAdicity) :
    IsPrimitiveRoot (babyBearExt4TwoAdicRoot k) (2 ^ k) :=
  BinomialExt4.isPrimitiveRoot_ofBase (babyBear_twoAdicRoot_isPrimitiveRoot hk)

/-- Lifted primitive `2 ^ k`-th root of unity in `KoalaBearExt4` for `k ≤ koalaBearTwoAdicity`. -/
@[expose] def koalaBearExt4TwoAdicRoot (k : ℕ) : KoalaBearExt4 :=
  algebraMap (ZMod koalaBearP) KoalaBearExt4
    ((twoAdicRoot koalaBearP koalaBearTwoAdicity koalaBearOmega24 k : ℕ) : ZMod koalaBearP)

/-- Primitivity of `koalaBearExt4TwoAdicRoot k` for `k ≤ koalaBearTwoAdicity`. -/
theorem koalaBearExt4_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ koalaBearTwoAdicity) :
    IsPrimitiveRoot (koalaBearExt4TwoAdicRoot k) (2 ^ k) :=
  BinomialExt4.isPrimitiveRoot_ofBase (koalaBear_twoAdicRoot_isPrimitiveRoot hk)

/-- `2 ≠ 0` in `GoldilocksExt2`. -/
theorem goldilocksExt2_two_ne_zero : (2 : GoldilocksExt2) ≠ 0 := fun h =>
  goldilocks_two_ne_zero (congrArg QuadraticAlgebra.re h)

/-- `2 ≠ 0` in `BabyBearExt4`. -/
theorem babyBearExt4_two_ne_zero : (2 : BabyBearExt4) ≠ 0 := fun h =>
  babyBear_two_ne_zero (congrArg BinomialExt4.c0 h)

/-- `2 ≠ 0` in `KoalaBearExt4`. -/
theorem koalaBearExt4_two_ne_zero : (2 : KoalaBearExt4) ≠ 0 := fun h =>
  koalaBear_two_ne_zero (congrArg BinomialExt4.c0 h)

/-- Goldilocks coset shift `7 ≠ 0` in `GoldilocksExt2`. -/
theorem goldilocksExt2_shift_ne_zero :
    algebraMap (ZMod goldilocksP) GoldilocksExt2 (goldilocksW : ZMod goldilocksP) ≠ 0 := fun h =>
  (by decide : (goldilocksW : ZMod goldilocksP) ≠ 0) (congrArg QuadraticAlgebra.re h)

/-- BabyBear coset shift `31 ≠ 0` in `BabyBearExt4`. -/
theorem babyBearExt4_shift_ne_zero :
    algebraMap (ZMod babyBearP) BabyBearExt4 (babyBearGen : ZMod babyBearP) ≠ 0 := fun h =>
  (by decide : (babyBearGen : ZMod babyBearP) ≠ 0) (congrArg BinomialExt4.c0 h)

/-- KoalaBear coset shift `3 ≠ 0` in `KoalaBearExt4`. -/
theorem koalaBearExt4_shift_ne_zero :
    algebraMap (ZMod koalaBearP) KoalaBearExt4 (koalaBearW : ZMod koalaBearP) ≠ 0 := fun h =>
  (by decide : (koalaBearW : ZMod koalaBearP) ≠ 0) (congrArg BinomialExt4.c0 h)

-- Sanity witnesses for `Field`/`CharP` synthesis, `twoAdicRoot`, and concrete full-coordinate
-- inverses evaluating `QuadraticAlgebra.instInv` and `BinomialExt4.invFn` (supplying only the
-- scalar `ZMod.inv` step via `inv_eq_of_mul_eq_one_right` because `ZMod.inv` uses `Nat.strongRec`).
private example : Field GoldilocksExt2 := inferInstance
private example : Field BabyBearExt4 := inferInstance
private example : Field KoalaBearExt4 := inferInstance
private example : CharP GoldilocksExt2 goldilocksP := inferInstance
private example : CharP BabyBearExt4 babyBearP := inferInstance
private example : CharP KoalaBearExt4 koalaBearP := inferInstance

private example :
    twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 1 = goldilocksP - 1 := by
  decide +kernel

private theorem invFn_ext4_check {p : ℕ} [Fact p.Prime] {W : ZMod p}
    [Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C W))]
    (a b : BinomialExt4 (ZMod p) W) (n0 n1 d di : ZMod p)
    (hn0 : a.c0 * a.c0 + W * (a.c2 * a.c2) - 2 * W * (a.c1 * a.c3) = n0)
    (hn1 : 2 * (a.c0 * a.c2) - (a.c1 * a.c1 + W * (a.c3 * a.c3)) = n1)
    (hd : n0 * n0 - W * (n1 * n1) = d) (hdi : d * di = 1)
    (hb : (⟨a.c0, -a.c1, a.c2, -a.c3⟩ : BinomialExt4 (ZMod p) W) *
      ⟨n0 * di, 0, (-n1) * di, 0⟩ = b) :
    a⁻¹ = b := by
  change BinomialExt4.invFn a = b
  dsimp only [BinomialExt4.invFn]
  rw [hn0, hn1, hd, inv_eq_of_mul_eq_one_right hdi, hb]

private example : (⟨3, 1⟩ : GoldilocksExt2)⁻¹ = ⟨9223372034707292162, 9223372034707292160⟩ := by
  have hn : QuadraticAlgebra.norm (⟨3, 1⟩ : GoldilocksExt2) = 2 := by decide
  rw [QuadraticAlgebra.inv_def, hn, ← goldilocksInv2_zmod]
  decide

private example :
    (⟨1, 2, 3, 4⟩ : BabyBearExt4)⁻¹ = ⟨1587469345, 920666518, 1160282443, 647153706⟩ :=
  invFn_ext4_check ⟨1, 2, 3, 4⟩ ⟨1587469345, 920666518, 1160282443, 647153706⟩
    2013265845 2013265747 2012938661 1357973271
    (by decide) (by decide) (by decide) (by decide) (by decide)

private example :
    (⟨1, 2, 3, 4⟩ : KoalaBearExt4)⁻¹ = ⟨476435702, 408373459, 502227710, 126094261⟩ :=
  invFn_ext4_check ⟨1, 2, 3, 4⟩ ⟨476435702, 408373459, 502227710, 126094261⟩
    2130706413 2130706387 2130700485 877286492
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Cslib.Crypto.Protocols.FRI
