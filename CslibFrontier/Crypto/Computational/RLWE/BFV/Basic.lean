/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

/-!
# BFV Scale-Invariant RLWE Encryption, Decryption, and Homomorphic Addition

Formalizes the core encoding, symmetric encryption, rounded decryption, and homomorphic addition
for the Brakerski–Fan–Vercauteren (BFV) scale-invariant Ring-LWE FHE scheme over
`Negacyclic (ZMod q) d`:

1. **MSB scaling and coefficient lifts** (`delta`, `centerLiftPoly`, `plainLift`):
   plaintexts `m : Negacyclic (ZMod t) d` are embedded in the most significant bits via
   `Δ = q / t` with Euclidean remainder `q % t` (`t * Δ + q % t = q`).
2. **Encryption and decryption** (`encrypt`, `decrypt`, `decrypt_correct_int`, `decrypt_correct`,
   `decrypt_encrypt`): encryption outputs `Ciphertext` `(a, a * s + Δ • m + v)` and decryption
   applies `ZMod.modulusSwitch t` coefficientwise to `ct.phase s`, recovering `m` whenever
   `2 * (t * ‖v‖_∞ + (q % t) * (t - 1)) < q` (simplifying to `2 * t * ‖v‖_∞ < q` when `t ∣ q`).
3. **Homomorphic addition with wrap-around tracking** (`addWrap`, `phase_add_noise_le`,
   `decrypt_add`): adding two `Ciphertext`s tracks the exact modular plaintext wrap-around
   `-(q % t) • addWrap m₁ m₂`, yielding invariant noise bound `‖v_add‖_∞ ≤ B₁ + B₂ + q % t`.

## Scope

All results in this module are deterministic algebraic and `ℓ_∞`-noise-control statements over
`Negacyclic (ZMod q) d` (no sampled error distributions or security claims; see
`CslibFrontier.Crypto.Computational.RLWE.BFV.Security` for single-ciphertext symmetric
indistinguishability and circular security). Primary paper PDFs were not locally inspected for
internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.delta`: MSB scaling factor `q / t`.
* `Cslib.Crypto.RLWE.BFV.centerLiftPoly`, `Cslib.Crypto.RLWE.BFV.plainLift`: centered
  `(-q/2, q/2]` and canonical unsigned `[0, t - 1]` integer lifts on `Negacyclic`.
* `Cslib.Crypto.RLWE.BFV.encrypt`, `Cslib.Crypto.RLWE.BFV.decrypt`: symmetric BFV encryption and
  `ZMod.modulusSwitch`-based decryption on `Ciphertext d q`.
* `Cslib.Crypto.RLWE.BFV.addWrap`: modular plaintext addition carry indicator in `{0, 1}`.

## Main results

* `Cslib.Crypto.RLWE.BFV.phase_encrypt`, `Cslib.Crypto.RLWE.BFV.decrypt_correct_int`,
  `Cslib.Crypto.RLWE.BFV.decrypt_correct`, `Cslib.Crypto.RLWE.BFV.decrypt_correct_of_rat_bound`,
  `Cslib.Crypto.RLWE.BFV.decrypt_encrypt`: decryption correctness for fresh and evaluated BFV
  ciphertexts.
* `Cslib.Crypto.RLWE.BFV.phase_add_noise_le`, `Cslib.Crypto.RLWE.BFV.decrypt_add`: homomorphic
  addition phase identity, wrap-around noise bound `B₁ + B₂ + q % t`, and decryption correctness.

## References

Background references for scale-invariant BFV encryption (primary PDFs were not locally inspected
for internal theorem/section locators):

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE

/-! ### Scaling Parameters and Coefficient Lifts -/

/-- BFV MSB plaintext scaling factor `Δ = q / t`. -/
abbrev delta (q t : ℕ) : ℕ := q / t

/-- Coefficientwise centered integer lift `(-q/2, q/2]` of a polynomial in
`Negacyclic (ZMod q) d`. -/
@[expose] def centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (p.coeffs i).valMinAbs

@[simp] theorem coeffs_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (centerLiftPoly p).coeffs i = (p.coeffs i).valMinAbs := rfl

/-- Reducing `centerLiftPoly p` modulo `q` recovers `p`. -/
@[simp] theorem castPoly_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (centerLiftPoly p) = p := by
  ext i
  simp [centerLiftPoly]

/-- Every coefficient of `centerLiftPoly p` has magnitude at most `q / 2`. -/
theorem abs_centerLiftPoly_le {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) (i : Fin d) :
    |(centerLiftPoly p).coeffs i| ≤ (q / 2 : ℕ) := by
  rw [coeffs_centerLiftPoly, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (p.coeffs i))

/-- Coefficientwise canonical unsigned lift `[0, t - 1]` of a plaintext in
`Negacyclic (ZMod t) d`. -/
@[expose] def plainLift {d t : ℕ} (m : Negacyclic (ZMod t) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => ((m.coeffs i).val : ℤ)

@[simp] theorem coeffs_plainLift {d t : ℕ} (m : Negacyclic (ZMod t) d) (i : Fin d) :
    (plainLift m).coeffs i = ((m.coeffs i).val : ℤ) := rfl

/-- Reducing `plainLift m` modulo `t` recovers `m`. -/
@[simp] theorem castPoly_plainLift {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) :
    castPoly (q := t) (plainLift m) = m := by
  ext i
  simp [plainLift]

/-- Every coefficient of `plainLift m` is nonnegative. -/
theorem plainLift_nonneg {d t : ℕ} (m : Negacyclic (ZMod t) d) (i : Fin d) :
    0 ≤ (plainLift m).coeffs i :=
  Int.natCast_nonneg _

/-- Every coefficient of `plainLift m` is at most `t - 1` when `t ≠ 0`. -/
theorem plainLift_le {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) (i : Fin d) :
    (plainLift m).coeffs i ≤ (t - 1 : ℕ) := by
  have hlt := ZMod.val_lt (m.coeffs i)
  have ht := NeZero.pos t
  exact Int.ofNat_le.mpr (by omega)

/-- Every coefficient of `plainLift m` has magnitude at most `t - 1` when `t ≠ 0`. -/
theorem abs_plainLift_le {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) (i : Fin d) :
    |(plainLift m).coeffs i| ≤ (t - 1 : ℕ) := by
  rw [abs_of_nonneg (plainLift_nonneg m i)]
  exact plainLift_le m i

/-- Multiplying an integer negacyclic polynomial by `q` vanishes modulo `q`. -/
theorem castPoly_smul_self {d q : ℕ} (p : Negacyclic ℤ d) :
    castPoly (q := q) ((q : ℤ) • p) = 0 := by
  ext i
  simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    Negacyclic.coeffs_zero, Pi.zero_apply]

/-- Two integer polynomials with equal reductions modulo `m` differ by a multiple of `m`. -/
theorem exists_quot_of_castPoly_eq {d : ℕ} (m : ℕ) (p₁ p₂ : Negacyclic ℤ d)
    (h : castPoly (q := m) p₁ = castPoly (q := m) p₂) :
    ∃ K : Negacyclic ℤ d, p₁ = p₂ + (m : ℤ) • K := by
  have hdvd : ∀ i : Fin d, (m : ℤ) ∣ (p₁ - p₂).coeffs i := fun i => by
    have hi := congrArg (fun p : Negacyclic (ZMod m) d => p.coeffs i) (sub_eq_zero.mpr h)
    rw [← map_sub] at hi
    simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_zero, Pi.zero_apply] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hi
  refine ⟨Negacyclic.ofCoeffs fun i => (p₁ - p₂).coeffs i / (m : ℤ), ?_⟩
  ext i
  have hmul := Int.mul_ediv_cancel' (hdvd i)
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
  linarith

/-! ### Encryption and Decryption -/

/-- Symmetric BFV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
integer noise `v`: produces `Ciphertext` `(a, a * s + Δ • m + v)` over `Negacyclic (ZMod q) d`. -/
@[expose] def encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) : Ciphertext d q where
  mask := a
  body := a * s + castPoly ((delta q t : ℤ) • plainLift m + v)

/-- BFV decryption: applies `ZMod.modulusSwitch t` coefficientwise to `ct.phase s`, scaling the
centered phase representative by `t / q`, rounding to the nearest integer, and reducing modulo
`t`. -/
@[expose] def decrypt (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Negacyclic (ZMod t) d :=
  Negacyclic.ofCoeffs fun i => ZMod.modulusSwitch t ((ct.phase s).coeffs i)

/-- Decryption phase of a fresh BFV ciphertext is `castPoly (Δ • plainLift m + v)`. -/
@[simp] theorem phase_encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    (encrypt t s a v m).phase s = castPoly ((delta q t : ℤ) • plainLift m + v) := by
  simp only [Ciphertext.phase, encrypt]
  ring

/-- General BFV decryption correctness for any integer message representative `m_int` with
`‖m_int‖_∞ ≤ t - 1` whenever `2 * (t * |v_i| + (q % t) * (t - 1)) < q`. -/
theorem decrypt_correct_int {d t q : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m_int v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • m_int + v))
    (hm : ∀ i : Fin d, |m_int.coeffs i| ≤ (t - 1 : ℕ))
    (hnoise : ∀ i : Fin d,
      2 * ((t : ℤ) * |v.coeffs i| + ((q % t : ℕ) : ℤ) * (t - 1 : ℕ)) < (q : ℤ)) :
    decrypt t s ct = castPoly (q := t) m_int := by
  have hq : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hqt : (t : ℚ) * ((q / t : ℕ) : ℚ) + ((q % t : ℕ) : ℚ) = (q : ℚ) := by
    exact_mod_cast Nat.div_add_mod q t
  ext i
  have hci : (ct.phase s).coeffs i =
      (((delta q t : ℤ) * m_int.coeffs i + v.coeffs i : ℤ) : ZMod q) := by
    rw [hphase]
    simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [decrypt, Negacyclic.coeffs_ofCoeffs, hci, ZMod.modulusSwitch_intCast (NeZero.ne q),
    coeffs_mapPoly, Int.coe_castRingHom]
  have hround :
      round ((t : ℚ) / (q : ℚ) * (((delta q t : ℤ) * m_int.coeffs i + v.coeffs i : ℤ) : ℚ)) =
        m_int.coeffs i := by
    have herr_int : 2 * |(t : ℤ) * v.coeffs i - ((q % t : ℕ) : ℤ) * m_int.coeffs i| < (q : ℤ) := by
      have htri := abs_sub ((t : ℤ) * v.coeffs i) (((q % t : ℕ) : ℤ) * m_int.coeffs i)
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t),
        abs_of_nonneg (Int.natCast_nonneg _)] at htri
      have hrm := mul_le_mul_of_nonneg_left (hm i) (Int.natCast_nonneg (q % t))
      linarith [hnoise i]
    have herr_q :
        2 * |((t : ℤ) * v.coeffs i - ((q % t : ℕ) : ℤ) * m_int.coeffs i : ℚ)| < (q : ℚ) := by
      exact_mod_cast herr_int
    have hsplit : (t : ℚ) / (q : ℚ) * (((delta q t : ℤ) * m_int.coeffs i + v.coeffs i : ℤ) : ℚ) =
        (m_int.coeffs i : ℚ) +
          ((t : ℤ) * v.coeffs i - ((q % t : ℕ) : ℤ) * m_int.coeffs i : ℚ) / (q : ℚ) := by
      have hne : (q : ℚ) ≠ 0 := hq.ne'
      field_simp [hne]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      linear_combination (m_int.coeffs i : ℚ) * hqt
    rw [hsplit, round_eq_iff, Set.mem_Ico]
    have habs := abs_lt.mp (show
        |((t : ℤ) * v.coeffs i - ((q % t : ℕ) : ℤ) * m_int.coeffs i : ℚ)| < (q : ℚ) / 2 by
      linarith)
    constructor
    · have : -((1 : ℚ) / 2) ≤
          ((t : ℤ) * v.coeffs i - ((q % t : ℕ) : ℤ) * m_int.coeffs i : ℚ) / (q : ℚ) := by
        rw [le_div_iff₀ hq]
        linarith [habs.1]
      linarith
    · have : ((t : ℤ) * v.coeffs i - ((q % t : ℕ) : ℤ) * m_int.coeffs i : ℚ) / (q : ℚ) <
          (1 : ℚ) / 2 := by
        rw [div_lt_iff₀ hq]
        linarith [habs.2]
      linarith
  rw [hround]

/-- BFV decryption correctness: recovers `m : Negacyclic (ZMod t) d` exactly whenever
`ct.phase s = castPoly (Δ • plainLift m + v)` and `2 * (t * ‖v‖_∞ + (q % t) * (t - 1)) < q`. -/
theorem decrypt_correct {d t q : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hnoise : ∀ i : Fin d,
      2 * ((t : ℤ) * |v.coeffs i| + ((q % t : ℕ) : ℤ) * (t - 1 : ℕ)) < (q : ℤ)) :
    decrypt t s ct = m := by
  simpa only [castPoly_plainLift] using
    decrypt_correct_int s ct (plainLift m) v hphase (abs_plainLift_le m) hnoise

/-- Rational-valued noise-bound bridge to `decrypt_correct`. -/
theorem decrypt_correct_of_rat_bound {d t q : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d) {B : ℚ}
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |(v.coeffs i : ℚ)| ≤ B)
    (hq : 2 * ((t : ℚ) * B + ((q % t : ℕ) : ℚ) * (t - 1 : ℕ)) < (q : ℚ)) :
    decrypt t s ct = m := by
  refine decrypt_correct s ct m v hphase fun i => ?_
  have hi : (2 : ℚ) * ((t : ℚ) * |(v.coeffs i : ℚ)| +
      ((q % t : ℕ) : ℚ) * (t - 1 : ℕ)) < (q : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left (hv i) (Nat.cast_nonneg t)
    linarith
  have hi' : (((2 : ℤ) * ((t : ℤ) * |v.coeffs i| + ((q % t : ℕ) : ℤ) * (t - 1 : ℕ)) : ℤ) : ℚ) <
      ((q : ℤ) : ℚ) := by
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_abs, Int.cast_natCast, Int.cast_ofNat] using hi
  exact Int.cast_lt.mp hi'

/-- Natural-number noise-bound bridge to `decrypt_correct`. -/
theorem decrypt_correct_of_nat_bound {d t q B : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) (hq : 2 * (t * B + (q % t) * (t - 1)) < q) :
    decrypt t s ct = m := by
  refine decrypt_correct s ct m v hphase fun i => ?_
  have hmul := mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg t)
  have hq' : (2 : ℤ) * ((t : ℤ) * (B : ℤ) + ((q % t : ℕ) : ℤ) * (t - 1 : ℕ)) < (q : ℤ) := by
    exact_mod_cast hq
  linarith

/-- Fresh BFV encryption decrypts to `m` whenever `‖v‖_∞ ≤ B_v` and
`2 * (t * B_v + (q % t) * (t - 1)) < q`. -/
theorem decrypt_encrypt {d t q B_v : ℕ} [NeZero t] [NeZero q]
    (s a : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hq : 2 * (t * B_v + (q % t) * (t - 1)) < q) :
    decrypt t s (encrypt t s a v m) = m :=
  decrypt_correct_of_nat_bound s _ m v (phase_encrypt t s a v m) hv hq

/-! ### Homomorphic Addition with Exact Wrap-Around Noise -/

/-- Plaintext carry indicator `w_i = ((m₁_i.val + m₂_i.val) / t) ∈ {0, 1}` for modular addition
`plainLift m₁ + plainLift m₂ = plainLift (m₁ + m₂) + t • addWrap m₁ m₂`. -/
@[expose] def addWrap {d t : ℕ} (m₁ m₂ : Negacyclic (ZMod t) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (((m₁.coeffs i).val + (m₂.coeffs i).val) / t : ℕ)

private theorem plainLift_add_eq {d t : ℕ} [NeZero t] (m₁ m₂ : Negacyclic (ZMod t) d) :
    plainLift m₁ + plainLift m₂ = plainLift (m₁ + m₂) + (t : ℤ) • addWrap m₁ m₂ := by
  ext i
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_plainLift, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul, addWrap, ZMod.val_add]
  have hdiv := Nat.div_add_mod ((m₁.coeffs i).val + (m₂.coeffs i).val) t
  exact_mod_cast (show (m₁.coeffs i).val + (m₂.coeffs i).val =
    ((m₁.coeffs i).val + (m₂.coeffs i).val) % t +
      t * (((m₁.coeffs i).val + (m₂.coeffs i).val) / t) by omega)

private theorem abs_addWrap_le_one {d t : ℕ} [NeZero t]
    (m₁ m₂ : Negacyclic (ZMod t) d) (i : Fin d) : |(addWrap m₁ m₂).coeffs i| ≤ 1 := by
  simp only [addWrap, Negacyclic.coeffs_ofCoeffs, abs_of_nonneg (Int.natCast_nonneg _)]
  have h1 := ZMod.val_lt (m₁.coeffs i)
  have h2 := ZMod.val_lt (m₂.coeffs i)
  exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))

/-- BFV homomorphic addition phase identity and wrap-around noise bound: modular plaintext
wrap-around `m₁ + m₂ = (m₁ + m₂ mod t) + t • addWrap m₁ m₂` contributes `-(q % t) • addWrap m₁ m₂`
to the invariant noise, yielding `‖v_add‖_∞ ≤ B₁ + B₂ + q % t`. -/
theorem phase_add_noise_le {d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase s = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase s = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let v_add := v₁ + v₂ - ((q % t : ℕ) : ℤ) • addWrap m₁ m₂
    (ct₁ + ct₂).phase s =
        castPoly ((delta q t : ℤ) • plainLift (m₁ + m₂) + v_add) ∧
      ∀ i : Fin d, |v_add.coeffs i| ≤ (B₁ + B₂ + q % t : ℕ) := by
  have hqt : (t : ℤ) * ((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ) = (q : ℤ) := by
    exact_mod_cast Nat.div_add_mod q t
  have hpoly :
      (delta q t : ℤ) • plainLift m₁ + v₁ + ((delta q t : ℤ) • plainLift m₂ + v₂) =
        (delta q t : ℤ) • plainLift (m₁ + m₂) +
          (v₁ + v₂ - ((q % t : ℕ) : ℤ) • addWrap m₁ m₂) +
          (q : ℤ) • addWrap m₁ m₂ := by
    have hsum : (delta q t : ℤ) • plainLift m₁ + (delta q t : ℤ) • plainLift m₂ =
        (delta q t : ℤ) • (plainLift (m₁ + m₂) + (t : ℤ) • addWrap m₁ m₂) := by
      rw [← smul_add, plainLift_add_eq]
    ext i
    have hsi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hsum
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsi ⊢
    linear_combination hsi + (addWrap m₁ m₂).coeffs i * hqt
  refine ⟨?_, fun i => ?_⟩
  · rw [Ciphertext.phase_add, hph₁, hph₂, ← map_add, hpoly, map_add, castPoly_smul_self, add_zero]
  · simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := abs_sub (v₁.coeffs i + v₂.coeffs i) (((q % t : ℕ) : ℤ) * (addWrap m₁ m₂).coeffs i)
    have h2 := abs_add_le (v₁.coeffs i) (v₂.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h1
    have hw := mul_le_mul_of_nonneg_left (abs_addWrap_le_one m₁ m₂ i) (Int.natCast_nonneg (q % t))
    have := hv₁ i
    have := hv₂ i
    rw [Nat.cast_add, Nat.cast_add]
    linarith

/-- BFV homomorphic addition decryption correctness: `ct₁ + ct₂` decrypts to `m₁ + m₂` whenever
`2 * (t * (B₁ + B₂ + q % t) + (q % t) * (t - 1)) < q`. -/
theorem decrypt_add {d t q B₁ B₂ : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase s = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase s = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hq : 2 * (t * (B₁ + B₂ + q % t) + (q % t) * (t - 1)) < q) :
    decrypt t s (ct₁ + ct₂) = m₁ + m₂ := by
  obtain ⟨hph, hbd⟩ := phase_add_noise_le s ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
  exact decrypt_correct_of_nat_bound s _ (m₁ + m₂) _ hph hbd hq

end Cslib.Crypto.RLWE.BFV
