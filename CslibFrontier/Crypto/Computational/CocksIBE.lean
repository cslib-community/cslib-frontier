/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Cocks Quadratic-Residuosity Identity-Based Encryption: Algebraic Core

This module formalizes the fixed-modulus algebraic core of Clifford Cocks' identity-based
encryption scheme (IMA International Conference on Cryptography and Coding, 2001) over `ZMod n`
and Blum moduli `n = p * q` (`p, q` distinct odd primes with `p % 4 = 3` and `q % 4 = 3`):

1. **Encryption and exact square-factor identity (`encryptBit`, `encryptBit_add_two_mul`)**:
   over any commutative ring `R`, given an identity residue `a : R` and unit mask `t : Rˣ`,
   `encryptBit a t := (t : R) + a * (t⁻¹ : Rˣ)` satisfies
   `encryptBit a t + 2 * r = (t : R) * (1 + r * (t⁻¹ : Rˣ)) ^ 2` whenever `r ^ 2 = a`.
2. **Jacobi-symbol decryption completeness (`jacobiSym_encryptBit_add`)**: over `ZMod n`
   (`[NeZero n]`), whenever `r ^ 2 = a` and `IsUnit (1 + r * (t⁻¹ : (ZMod n)ˣ))` (equivalently
   `t ≢ -r` modulo every prime divisor of `n`), `jacobiSym (encryptBit a t + 2 * r).val n`
   equals `jacobiSym t.val.val n`.
3. **Blum-integer sign flip & dual-branch pairing (`isSquare_or_isSquare_neg_of_jacobiSym_eq_one`,
   `encryptPair`, `decryptPair`, `decryptPair_encryptPair_exists`)**: for distinct Blum primes
   `p % 4 = 3` and `q % 4 = 3`, any `a : ZMod (p * q)` with `jacobiSym a.val (p * q) = 1`
   satisfies `IsSquare a ∨ IsSquare (-a)` via the Chinese remainder theorem and `legendreSym`,
   so sending both `(encryptBit a t₁, encryptBit (-a) t₂)` admits a receiver secret `(usePos, r)`
   whose `decryptPair` recovers `jacobiSym t₁` or `jacobiSym t₂` on all valid masks.
4. **Degenerate cancellation boundary (`jacobiSym_encryptBit_neg_add_eq_zero`)**: when `u ^ 2 = a`
   for `u : (ZMod n)ˣ`, choosing `t = -u` collapses `encryptBit a (-u) + 2 * u` to `0` (Jacobi
   symbol `0` for `1 < n`).

## Scope

* Standalone fixed-modulus algebraic core only. Computational quadratic-residuosity hardness,
  IND-ID-CPA security reductions, random-oracle identity hashing, and multi-bit message padding are
  outside the scope of this module (it stays independent of
  `CslibFrontier.Crypto.Computational.QuadraticResiduosity`, which bundles `PolyTime`,
  `Factoring`, and `Crypto.Game`; compare `CslibFrontier.Crypto.Computational.GoldwasserMicali`
  for public-key QR encryption without identities and
  `CslibFrontier.Crypto.Computational.Encryption.IdentityBased` for the asymptotic `IBE` game
  interface).
* The `jacobiSym_encryptBit_add` completeness theorem requires
  `IsUnit (1 + r * (t⁻¹ : (ZMod n)ˣ))` (equivalently preventing `t ≡ -r` modulo every prime
  divisor of `n`, specializing to `p` and `q` when `n = p * q`).

## Main definitions

* `Cslib.Crypto.CocksIBE.encryptBit`: single-branch Cocks ciphertext `t + a * t⁻¹`.
* `Cslib.Crypto.CocksIBE.encryptPair`, `Cslib.Crypto.CocksIBE.decryptPair`: dual-sign Cocks
  ciphertext pair `(encryptBit a t₁, encryptBit (-a) t₂)` and Jacobi-symbol decryption.

## Main results

* `Cslib.Crypto.CocksIBE.encryptBit_add_two_mul`: exact ring identity
  `encryptBit a t + 2 * r = t * (1 + r * t⁻¹) ^ 2` when `r ^ 2 = a`.
* `Cslib.Crypto.CocksIBE.jacobiSym_encryptBit_add`: exact Jacobi-symbol recovery when
  `1 + r * t⁻¹` is a unit modulo `n`.
* `Cslib.Crypto.CocksIBE.isSquare_or_isSquare_neg_of_jacobiSym_eq_one`: Blum-modulus sign-flip
  theorem (`IsSquare a ∨ IsSquare (-a)`).
* `Cslib.Crypto.CocksIBE.decryptPair_encryptPair_exists`: existence of a valid receiver secret
  `(usePos, r)` recovering `jacobiSym` from `encryptPair` over a Blum modulus.
* `Cslib.Crypto.CocksIBE.jacobiSym_encryptBit_neg_add_eq_zero`: degenerate `t = -u` zero-symbol
  failure boundary.

## References

* Clifford Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*,
  IMA International Conference on Cryptography and Coding, 2001.
-/

public section

namespace Cslib.Crypto.CocksIBE

/-- Single-branch Cocks ciphertext `(t : R) + a * (t⁻¹ : Rˣ)` over a commutative ring `R`. -/
@[expose] def encryptBit {R : Type*} [CommRing R] (a : R) (t : Rˣ) : R :=
  (t : R) + a * (t⁻¹ : Rˣ)

/-- Dual-branch Cocks ciphertext pair `(encryptBit a t₁, encryptBit (-a) t₂)` accommodating
receiver roots of either `a` or `-a`. -/
@[expose] def encryptPair {R : Type*} [CommRing R] (a : R) (t₁ t₂ : Rˣ) : R × R :=
  (encryptBit a t₁, encryptBit (-a) t₂)

/-- Cocks Jacobi-symbol decryption selecting `ct.fst` when `usePos = true` and `ct.snd` when
`usePos = false`. -/
@[expose] def decryptPair (n : ℕ) (usePos : Bool) (r : ZMod n) (ct : ZMod n × ZMod n) : ℤ :=
  jacobiSym ((if usePos then ct.fst else ct.snd) + 2 * r).val n

/-- **Exact algebraic factorization**: when `r ^ 2 = a`,
`encryptBit a t + 2 * r = (t : R) * (1 + r * (t⁻¹ : Rˣ)) ^ 2`. -/
theorem encryptBit_add_two_mul {R : Type*} [CommRing R] {a r : R} {t : Rˣ}
    (hr : r ^ 2 = a) :
    encryptBit a t + 2 * r = (t : R) * (1 + r * (t⁻¹ : Rˣ)) ^ 2 := by
  calc
    encryptBit a t + 2 * r
        = (t : R) + 2 * r * ((t : R) * (t⁻¹ : Rˣ)) +
            r ^ 2 * ((t : R) * (t⁻¹ : Rˣ)) * (t⁻¹ : Rˣ) := by
          rw [encryptBit, hr, Units.mul_inv, mul_one, mul_one, add_right_comm]
    _ = (t : R) * (1 + r * (t⁻¹ : Rˣ)) ^ 2 := by ring

/-- **Jacobi-symbol decryption completeness**: when `r ^ 2 = a` in `ZMod n` and `1 + r * t⁻¹` is
a unit modulo `n`, `jacobiSym (encryptBit a t + 2 * r).val n = jacobiSym t.val.val n`. -/
theorem jacobiSym_encryptBit_add {n : ℕ} [NeZero n] {a r : ZMod n} {t : (ZMod n)ˣ}
    (hr : r ^ 2 = a) (hunit : IsUnit (1 + r * (t⁻¹ : (ZMod n)ˣ))) :
    jacobiSym (encryptBit a t + 2 * r).val n = jacobiSym t.val.val n := by
  rcases hunit with ⟨u, hu⟩
  have hfac : encryptBit a t + 2 * r = (t : ZMod n) * (u : ZMod n) ^ 2 := by
    rw [encryptBit_add_two_mul hr, hu]
  have hmod : ((encryptBit a t + 2 * r).val : ℤ) ≡
      (t.val.val : ℤ) * (u.val.val : ℤ) ^ 2 [ZMOD n] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val, hfac]
  rw [jacobiSym.mod_left _ n, hmod, ← jacobiSym.mod_left _ n, jacobiSym.mul_left,
    jacobiSym.sq_one' ((Int.gcd_natCast_natCast _ _).trans (ZMod.val_coe_unit_coprime u)),
    mul_one]

private theorem legendreSym_neg_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) : legendreSym p (-1) = -1 := by
  rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hp]

private theorem isSquare_zmod_mul_of_legendreSym_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {b : ZMod (p * q)} (hp1 : legendreSym p (b.val : ℤ) = 1)
    (hq1 : legendreSym q (b.val : ℤ) = 1) : IsSquare b := by
  have : NeZero (p * q) :=
    ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  let e := ZMod.chineseRemainder hcop
  have hmap : ∀ {m : ℕ} [Fact m.Prime] (f : ZMod (p * q) →+* ZMod m),
      legendreSym m (b.val : ℤ) = 1 → IsSquare (f b) := by
    intro m _ f hm1
    have hmod : (b.val : ℤ) ≡ ((f b).val : ℤ) [ZMOD m] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val (f b), ← map_natCast f, ZMod.natCast_zmod_val]
    rw [legendreSym.mod m, hmod, ← legendreSym.mod] at hm1
    have hne : (((f b).val : ℤ) : ZMod m) ≠ 0 := by
      intro h0
      have hz : legendreSym m ((f b).val : ℤ) = 0 := (legendreSym.eq_zero_iff m _).mpr h0
      rw [hz] at hm1
      exact (by decide : (0 : ℤ) ≠ 1) hm1
    simpa [ZMod.natCast_zmod_val] using (legendreSym.eq_one_iff m hne).mp hm1
  rcases hmap ((RingHom.fst (ZMod p) (ZMod q)).comp e.toRingHom) hp1 with ⟨r₁, hr₁⟩
  rcases hmap ((RingHom.snd (ZMod p) (ZMod q)).comp e.toRingHom) hq1 with ⟨r₂, hr₂⟩
  refine ⟨e.symm (r₁, r₂), e.injective ?_⟩
  ext
  · simp [e, ← hr₁]
  · simp [e, ← hr₂]

/-- **Blum-integer sign-flip property**: for distinct odd primes `p % 4 = 3` and `q % 4 = 3`, any
residue `a : ZMod (p * q)` with `jacobiSym a.val (p * q) = 1` satisfies
`IsSquare a ∨ IsSquare (-a)`. -/
theorem isSquare_or_isSquare_neg_of_jacobiSym_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : p % 4 = 3) (hq : q % 4 = 3) {a : ZMod (p * q)}
    (ha : jacobiSym (a.val : ℤ) (p * q) = 1) :
    IsSquare a ∨ IsSquare (-a) := by
  have : NeZero (p * q) :=
    ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero⟩
  have hmul : legendreSym p (a.val : ℤ) * legendreSym q (a.val : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym,
      ← jacobiSym.mul_right' _ (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero]
    exact ha
  have hleg_neg : ∀ {m : ℕ} [Fact m.Prime], m ∣ p * q → m % 4 = 3 →
      legendreSym m (a.val : ℤ) = -1 → legendreSym m ((-a).val : ℤ) = 1 := by
    intro m _ hm_dvd hm hm_neg
    have hmod : ((-a).val : ℤ) ≡ -(a.val : ℤ) [ZMOD m] := by
      have hcast : ∀ z : ZMod (p * q), ((z.val : ℕ) : ZMod m) = ZMod.castHom hm_dvd (ZMod m) z :=
        fun z => by rw [← map_natCast (ZMod.castHom hm_dvd (ZMod m)), ZMod.natCast_zmod_val]
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_neg, Int.cast_natCast,
        hcast (-a), hcast a, map_neg]
    rw [legendreSym.mod m, hmod, ← legendreSym.mod, show -(a.val : ℤ) = (-1) * (a.val : ℤ) by ring,
      legendreSym.mul, legendreSym_neg_one_of_mod_four_eq_three hm, hm_neg]
    norm_num
  have hne_of : ∀ {m : ℕ} [Fact m.Prime],
      legendreSym m (a.val : ℤ) ≠ 0 → ((a.val : ℤ) : ZMod m) ≠ 0 :=
    fun hm_ne h0 => hm_ne ((legendreSym.eq_zero_iff _ _).mpr h0)
  have hp_ne := hne_of (left_ne_zero_of_mul (hmul.symm ▸ one_ne_zero))
  have hq_ne := hne_of (right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero))
  rcases legendreSym.eq_one_or_neg_one p hp_ne with hp1 | hpneg <;>
    rcases legendreSym.eq_one_or_neg_one q hq_ne with hq1 | hqneg
  · exact Or.inl (isSquare_zmod_mul_of_legendreSym_eq_one hpq hp1 hq1)
  · exfalso
    rw [hp1, hqneg] at hmul
    norm_num at hmul
  · exfalso
    rw [hpneg, hq1] at hmul
    norm_num at hmul
  · exact Or.inr (isSquare_zmod_mul_of_legendreSym_eq_one hpq
      (hleg_neg ⟨q, rfl⟩ hp hpneg) (hleg_neg ⟨p, mul_comm p q⟩ hq hqneg))

/-- **End-to-end dual-branch Cocks decryption**: over a Blum modulus `p * q`, any `a : ZMod (p * q)`
with `jacobiSym a.val (p * q) = 1` admits a branch flag `usePos : Bool` and secret `r`
(`r ^ 2 = a` when `usePos = true`, `r ^ 2 = -a` when `usePos = false`) whose `decryptPair`
recovers the sender's Jacobi bit for every mask avoiding the `-r` prime-factor boundary. -/
theorem decryptPair_encryptPair_exists {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : p % 4 = 3) (hq : q % 4 = 3) {a : ZMod (p * q)}
    (ha : jacobiSym (a.val : ℤ) (p * q) = 1) :
    ∃ (usePos : Bool) (r : ZMod (p * q)),
      (usePos = true → r ^ 2 = a) ∧ (usePos = false → r ^ 2 = -a) ∧
      ∀ t₁ t₂ : (ZMod (p * q))ˣ,
        IsUnit (1 + r * ((if usePos then t₁ else t₂)⁻¹ : (ZMod (p * q))ˣ)) →
        decryptPair (p * q) usePos r (encryptPair a t₁ t₂) =
          if usePos then jacobiSym t₁.val.val (p * q) else jacobiSym t₂.val.val (p * q) := by
  have : NeZero (p * q) :=
    ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero⟩
  rcases isSquare_or_isSquare_neg_of_jacobiSym_eq_one hpq hp hq ha with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨true, r, fun _ => (sq r).symm ▸ hr.symm, fun h => Bool.noConfusion h, ?_⟩
    intro t₁ _ ht₁
    simp only [decryptPair, encryptPair, ↓reduceIte] at ht₁ ⊢
    exact jacobiSym_encryptBit_add ((sq r).symm ▸ hr.symm) ht₁
  · refine ⟨false, r, fun h => Bool.noConfusion h, fun _ => (sq r).symm ▸ hr.symm, ?_⟩
    intro _ t₂ ht₂
    simp only [decryptPair, encryptPair, Bool.false_eq_true, ↓reduceIte] at ht₂ ⊢
    exact jacobiSym_encryptBit_add ((sq r).symm ▸ hr.symm) ht₂

/-- **Degenerate `t = -u` decryption failure boundary**: when `u : (ZMod n)ˣ` satisfies
`(u : ZMod n) ^ 2 = a` and `1 < n`, choosing mask `t = -u` cancels `encryptBit a (-u) + 2 * u`
to `0` and collapses its Jacobi symbol to `0`. -/
theorem jacobiSym_encryptBit_neg_add_eq_zero {n : ℕ} (hn : 1 < n) {a : ZMod n}
    {u : (ZMod n)ˣ} (hu : (u : ZMod n) ^ 2 = a) :
    encryptBit a (-u) + 2 * (u : ZMod n) = 0 ∧
      jacobiSym (encryptBit a (-u) + 2 * (u : ZMod n)).val n = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hzero : encryptBit a (-u) + 2 * (u : ZMod n) = 0 := by
    rw [encryptBit_add_two_mul hu, inv_neg, Units.val_neg, Units.val_neg, mul_neg, Units.mul_inv,
      add_neg_cancel, sq, mul_zero, mul_zero]
  refine ⟨hzero, ?_⟩
  rw [hzero, ZMod.val_zero, Nat.cast_zero, jacobiSym.zero_left (by omega)]

end Cslib.Crypto.CocksIBE
