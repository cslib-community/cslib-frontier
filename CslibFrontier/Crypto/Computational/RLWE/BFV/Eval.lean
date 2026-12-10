/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic

/-!
# BFV Homomorphic Multiplication, Unscaled Relinearization, and Automorphisms

Formalizes homomorphic multiplication, unscaled relinearization, and Galois automorphism
key-switching for the Brakerski–Fan–Vercauteren (BFV) scale-invariant Ring-LWE FHE scheme over
`Negacyclic (ZMod q) d`:

1. **Quadratic ciphertexts and rounded integer tensor product** (`QuadCiphertext`, `roundScalePoly`,
   `tensorMulInt`, `tensorMul`, `tensorNoiseBound`, `tensorMul_phase_and_noise_le`): lifts two
   `Ciphertext`s to `(-q/2, q/2]`, forms the integer tensor triple
   `(b₁ b₂, -(a₁ b₂ + a₂ b₁), a₁ a₂)`, rounds each component scaled by `t / q` via Mathlib's
   `round`, and proves the exact integer phase equation together with the closed-form
   Fan–Vercauteren `ℓ_∞` noise bound.
2. **Unscaled relinearization and multiplication** (`IsKSK`, `relin`, `mul`,
   `relin_phase_and_noise_le`, `mul_phase_and_noise_le`, `decrypt_mul`): applies
   `Cslib.Crypto.RLWE.keySwitch` with an unscaled relinearization key for `s^2 → s` (no `t` factor
   on KSK errors, since BFV plaintexts sit in the MSBs `Δ • m`), adding at most
   `ℓ * d * (2^b - 1) * B_ksk` to the `ℓ_∞` noise.
3. **Unscaled Galois automorphism key-switching** (`automorphKeySwitch_phase_and_noise_le`,
   `decrypt_automorphKeySwitch`): applies `Cslib.Crypto.RLWE.automorphKeySwitch` for odd `k` with
   `Nat.Coprime k d`, tracking both key-switching noise and the modular wrap-around term `+ r_t`.

## Scope

All results in this module are deterministic algebraic phase identities and worst-case `ℓ_∞` noise
bounds; sampled error distributions and cryptographic security reductions live in
`CslibFrontier.Crypto.Computational.RLWE.BFV.Security`. Primary paper PDFs were not locally
inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.QuadCiphertext`, `Cslib.Crypto.RLWE.BFV.QuadCiphertext.map`,
  `Cslib.Crypto.RLWE.BFV.QuadCiphertext.phase`: degree-2 ciphertext structure `(c0, c1, c2)`,
  coefficientwise map, and quadratic phase `c0 + c1 * s + c2 * s ^ 2`.
* `Cslib.Crypto.RLWE.BFV.roundScalePoly`, `Cslib.Crypto.RLWE.BFV.tensorMulInt`,
  `Cslib.Crypto.RLWE.BFV.tensorMul`: coefficientwise `round ((t : ℚ) / q * _)` scaling and BFV
  tensor multiplication.
* `Cslib.Crypto.RLWE.BFV.tensorNoiseBound`: closed-form Fan–Vercauteren tensor-multiplication
  `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.BFV.IsKSK`, `Cslib.Crypto.RLWE.BFV.relin`, `Cslib.Crypto.RLWE.BFV.mul`:
  unscaled BFV key-switching key predicate, relinearization, and full homomorphic multiplication.

## Main results

* `Cslib.Crypto.RLWE.BFV.phaseCarry_exists_and_bound`: integer carry quotient existence and `ℓ_∞`
  bound `‖K‖_∞ ≤ (d * B_s + 3) / 2` for center-lifted ciphertexts.
* `Cslib.Crypto.RLWE.BFV.plainMulWrap_exists`: integer wrap-around decomposition and `d * (t - 1)`
  bound for `plainLift m₁ * plainLift m₂`.
* `Cslib.Crypto.RLWE.BFV.roundError_quad_bound`: quadratic rounding-error `ℓ_∞` bound
  `2 * ‖δ₀ + δ₁ s + δ₂ s^2‖_∞ ≤ q * (1 + d B_s + d^2 B_s^2)`.
* `Cslib.Crypto.RLWE.BFV.tensorMul_phase_and_noise_le`: exact scaled integer tensor phase equation
  and closed-form rational `ℓ_∞` noise bound `tensorNoiseBound` for `tensorMul`.
* `Cslib.Crypto.RLWE.BFV.relin_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.mul_phase_and_noise_le`, `Cslib.Crypto.RLWE.BFV.decrypt_mul`:
  relinearization and full multiplication phase, noise bound, and decryption correctness.
* `Cslib.Crypto.RLWE.BFV.automorphKeySwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.decrypt_automorphKeySwitch`: unscaled Galois automorphism phase,
  noise bound, and decryption correctness.

## References

Background references for BFV homomorphic multiplication and relinearization (primary PDFs were
not locally inspected for internal theorem/section locators):

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Quadratic Ciphertexts and Rounded Tensor Multiplication -/

/-- A 3-component degree-2 BFV ciphertext `(c0, c1, c2)` over `Negacyclic R d` with quadratic phase
`c0 + c1 * s + c2 * s ^ 2`. -/
@[ext]
structure QuadCiphertext (R : Type*) (d : ℕ) where
  /-- Constant-degree component `c₀`. -/
  c0 : Negacyclic R d
  /-- Linear-degree component `c₁`. -/
  c1 : Negacyclic R d
  /-- Quadratic-degree component `c₂`. -/
  c2 : Negacyclic R d

namespace QuadCiphertext

/-- Apply a ring homomorphism `f` componentwise to a degree-2 ciphertext. -/
@[expose] def map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : Negacyclic R d →+* Negacyclic S d) (qct : QuadCiphertext R d) :
    QuadCiphertext S d where
  c0 := f qct.c0
  c1 := f qct.c1
  c2 := f qct.c2

/-- Quadratic decryption phase `c0 + c1 * s + c2 * s ^ 2` under secret `s`. -/
@[expose] def phase {R : Type*} [CommRing R] {d : ℕ} (s : Negacyclic R d)
    (qct : QuadCiphertext R d) : Negacyclic R d :=
  qct.c0 + qct.c1 * s + qct.c2 * s ^ 2

end QuadCiphertext

/-- Coefficientwise nearest-integer scaling `p ↦ round ((t : ℚ) / q * p)` on `Negacyclic ℤ d`,
matching integer division `(2 * t * x + q) / (2 * q)` via `ZMod.round_scale_eq_div`. -/
@[expose] def roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ))

@[simp] theorem coeffs_roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) (i : Fin d) :
    (roundScalePoly t q p).coeffs i = round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ)) := rfl

/-- Exact integer BFV tensor product scaled by `t / q` and rounded componentwise: lifts
`ct₁, ct₂` to `(-q/2, q/2]`, forms `(b₁ b₂, -(a₁ b₂ + a₂ b₁), a₁ a₂)`, and applies
`roundScalePoly t q`. -/
@[expose] def tensorMulInt (t q : ℕ) {d : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    QuadCiphertext ℤ d :=
  let a₁ := centerLiftPoly ct₁.mask
  let b₁ := centerLiftPoly ct₁.body
  let a₂ := centerLiftPoly ct₂.mask
  let b₂ := centerLiftPoly ct₂.body
  { c0 := roundScalePoly t q (b₁ * b₂)
    c1 := roundScalePoly t q (-(a₁ * b₂ + a₂ * b₁))
    c2 := roundScalePoly t q (a₁ * a₂) }

/-- BFV tensor multiplication reducing `tensorMulInt t q ct₁ ct₂` modulo `q`. -/
@[expose] def tensorMul (t : ℕ) {d q : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    QuadCiphertext (ZMod q) d :=
  (tensorMulInt t q ct₁ ct₂).map castPoly

/-- Closed-form Fan–Vercauteren `ℓ_∞` noise bound (over `ℚ`, computable) for `tensorMul`: linear
in `B₁ + B₂` with factor `d * (t * B_K + (t - 1))` (where `B_K = (d * B_s + 3) / 2`),
scale-suppressed quadratic term `(t / q) * d * B₁ * B₂`, remainder wrap penalty
`2 * (q % t) * d * (t - 1) * (1 + B_K)` (vanishing when `t ∣ q`), plus rounding error
`(1/2) * (1 + d * B_s + d^2 * B_s^2)`. -/
@[expose] def tensorNoiseBound (d t q B_s B₁ B₂ : ℕ) : ℚ :=
  let B_K : ℕ := (d * B_s + 3) / 2
  (d : ℚ) * ((t : ℚ) * (B_K : ℚ) + ((t - 1 : ℕ) : ℚ)) * ((B₁ : ℚ) + (B₂ : ℚ)) +
    ((t : ℚ) / (q : ℚ)) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) +
    2 * ((q % t : ℕ) : ℚ) * (d : ℚ) * ((t - 1 : ℕ) : ℚ) * (1 + (B_K : ℚ)) +
    (1 / 2 : ℚ) * (1 + (d : ℚ) * (B_s : ℚ) + ((d : ℚ) ^ 2) * ((B_s : ℚ) ^ 2))

private theorem abs_mul_rat_le {d α β : ℕ} {a b : Negacyclic ℤ d}
    (ha : ∀ i, |a.coeffs i| ≤ α) (hb : ∀ i, |b.coeffs i| ≤ β) (i : Fin d) :
    |((a * b).coeffs i : ℚ)| ≤ (d : ℚ) * (α : ℚ) * (β : ℚ) := by
  exact_mod_cast (show |(a * b).coeffs i| ≤ (d : ℤ) * (α : ℤ) * (β : ℤ) by
    simpa only [Negacyclic.coeffs_mul] using abs_negacyclicMul_le ha hb i)

/-- Coefficientwise rounding error of `roundScalePoly`:
`2 * |((q : ℤ) • roundScalePoly t q C - (t : ℤ) • C).coeffs i| ≤ q`. -/
theorem two_mul_abs_roundScalePoly_error_le {d q : ℕ} (hq : 0 < q) (t : ℕ)
    (C : Negacyclic ℤ d) (i : Fin d) :
    2 * |((q : ℤ) • roundScalePoly t q C - (t : ℤ) • C).coeffs i| ≤ (q : ℤ) := by
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, coeffs_roundScalePoly,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have h1 := mul_le_mul_of_nonneg_left (abs_sub_round ((t : ℚ) / q * (C.coeffs i : ℚ)))
    (by positivity : (0 : ℚ) ≤ 2 * q)
  have h2 : (q : ℚ) * |(t : ℚ) / q * (C.coeffs i : ℚ) -
      round ((t : ℚ) / q * (C.coeffs i : ℚ))| =
      |((q : ℤ) * round ((t : ℚ) / q * (C.coeffs i : ℚ)) - (t : ℤ) * C.coeffs i : ℚ)| := by
    rw [abs_sub_comm, ← abs_of_pos hq_pos, ← abs_mul]
    congr 1
    rw [abs_of_pos hq_pos]
    field_simp [hq_pos.ne']
    push_cast
    ring
  exact_mod_cast (show 2 * |((q : ℤ) * round ((t : ℚ) / q * (C.coeffs i : ℚ)) -
      (t : ℤ) * C.coeffs i : ℚ)| ≤ q by linarith)

/-- Ciphertext phase carry quotient existence and `ℓ_∞` bound: any ciphertext with phase
`Δ • plainLift m + v (mod q)` and `2 * ‖v‖_∞ < q` satisfies the exact integer identity
`centerLiftPoly ct.body - centerLiftPoly ct.mask * s = Δ • plainLift m + v + q • K` with
`‖K‖_∞ ≤ (d * B_s + 3) / 2`. -/
theorem phaseCarry_exists_and_bound {d t q B_s B_v : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) (hB : 2 * B_v < q) :
    ∃ K : Negacyclic ℤ d,
      centerLiftPoly ct.body - centerLiftPoly ct.mask * s =
        (delta q t : ℤ) • plainLift m + v + (q : ℤ) • K ∧
      ∀ i : Fin d, |K.coeffs i| ≤ ((d * B_s + 3) / 2 : ℕ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  obtain ⟨K, hK_eq⟩ := exists_quot_of_castPoly_eq q
    (centerLiftPoly ct.body - centerLiftPoly ct.mask * s)
    ((delta q t : ℤ) • plainLift m + v) (by
      rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
      exact hph)
  refine ⟨K, hK_eq, fun i => ?_⟩
  have hqK : (q : ℤ) * K.coeffs i = (centerLiftPoly ct.body).coeffs i -
      (centerLiftPoly ct.mask * s).coeffs i - (delta q t : ℤ) * (plainLift m).coeffs i -
      v.coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hK_eq
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hq2 : (2 : ℤ) * ((q / 2 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.mul_div_le q 2
  have hb : 2 * |(centerLiftPoly ct.body).coeffs i| ≤ (q : ℤ) := by
    linarith [abs_centerLiftPoly_le ct.body i]
  have has : 2 * |(centerLiftPoly ct.mask * s).coeffs i| ≤ (q : ℤ) * (d : ℤ) * (B_s : ℤ) := by
    have h1 : |(centerLiftPoly ct.mask * s).coeffs i| ≤ (d : ℤ) * (q / 2 : ℕ) * (B_s : ℤ) := by
      simpa only [Negacyclic.coeffs_mul] using
        abs_negacyclicMul_le (abs_centerLiftPoly_le ct.mask) hs i
    have h3 := mul_le_mul_of_nonneg_right hq2 (Int.natCast_nonneg (d * B_s))
    rw [Nat.cast_mul] at h3
    nlinarith
  have hdm : |(delta q t : ℤ) * (plainLift m).coeffs i| ≤ (q : ℤ) := by
    rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (plainLift_nonneg m i))]
    have h1 := mul_le_mul_of_nonneg_left (plainLift_le m i) (Int.natCast_nonneg (delta q t))
    have h2 : (delta q t : ℤ) * (t - 1 : ℕ) ≤ (q : ℤ) := by
      exact_mod_cast ((Nat.mul_le_mul_left _ (Nat.sub_le t 1)).trans (Nat.div_mul_le_self q t))
    linarith
  have hv_lt : 2 * |v.coeffs i| < (q : ℤ) := by
    have hB' : (2 : ℤ) * (B_v : ℤ) < (q : ℤ) := by exact_mod_cast hB
    linarith [hv i]
  have htri : (q : ℤ) * |K.coeffs i| ≤ |(centerLiftPoly ct.body).coeffs i| +
      |(centerLiftPoly ct.mask * s).coeffs i| + |(delta q t : ℤ) * (plainLift m).coeffs i| +
      |v.coeffs i| := by
    rw [← abs_of_pos hq_pos, ← abs_mul, hqK]
    linarith [abs_sub ((centerLiftPoly ct.body).coeffs i - (centerLiftPoly ct.mask * s).coeffs i -
        (delta q t : ℤ) * (plainLift m).coeffs i) (v.coeffs i),
      abs_sub ((centerLiftPoly ct.body).coeffs i - (centerLiftPoly ct.mask * s).coeffs i)
        ((delta q t : ℤ) * (plainLift m).coeffs i),
      abs_sub ((centerLiftPoly ct.body).coeffs i) ((centerLiftPoly ct.mask * s).coeffs i)]
  have h2K : 2 * |K.coeffs i| < ((d * B_s + 4 : ℕ) : ℤ) := by
    have h2qK : (q : ℤ) * (2 * |K.coeffs i|) < (q : ℤ) * ((d * B_s + 4 : ℕ) : ℤ) := by
      push_cast
      linarith
    nlinarith
  have hcoe : ((K.coeffs i).natAbs : ℤ) = |K.coeffs i| := Int.natCast_natAbs _
  rw [← hcoe]
  exact Int.ofNat_le.mpr (by omega)

/-- Integer wrap-around decomposition for plaintext multiplication:
`plainLift m₁ * plainLift m₂ = plainLift (m₁ * m₂) + t • W` with `‖W‖_∞ ≤ d * (t - 1)`. -/
theorem plainMulWrap_exists {d t : ℕ} [NeZero t] (m₁ m₂ : Negacyclic (ZMod t) d) :
    ∃ W : Negacyclic ℤ d,
      plainLift m₁ * plainLift m₂ = plainLift (m₁ * m₂) + (t : ℤ) • W ∧
      ∀ i : Fin d, |W.coeffs i| ≤ (d * (t - 1) : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨W, hW_eq⟩ := exists_quot_of_castPoly_eq t
    (plainLift m₁ * plainLift m₂) (plainLift (m₁ * m₂)) (by
      rw [map_mul, castPoly_plainLift, castPoly_plainLift, castPoly_plainLift])
  refine ⟨W, hW_eq, fun i => ?_⟩
  have hd_pos : 1 ≤ d := Fin.pos i
  have htW : (t : ℤ) * W.coeffs i =
      (plainLift m₁ * plainLift m₂).coeffs i - (plainLift (m₁ * m₂)).coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hW_eq
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    linarith
  have hprod : |(plainLift m₁ * plainLift m₂).coeffs i| ≤
      (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) := by
    simpa only [Negacyclic.coeffs_mul] using
      abs_negacyclicMul_le (abs_plainLift_le m₁) (abs_plainLift_le m₂) i
  have hmp_lo := plainLift_nonneg (m₁ * m₂) i
  have hmp_hi := plainLift_le (m₁ * m₂) i
  have hpb := abs_le.mp hprod
  have hbound : |(t : ℤ) * W.coeffs i| ≤ (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
    rw [htW, abs_le]
    have h1 : (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) + (t - 1 : ℕ) ≤
        (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
      have hstep : d * (t - 1) + 1 ≤ d * t := by
        have hdt : d * (t - 1) + d = d * t := by
          rw [← mul_add_one, show t - 1 + 1 = t by omega]
        omega
      exact_mod_cast (calc d * (t - 1) * (t - 1) + (t - 1) = (d * (t - 1) + 1) * (t - 1) := by ring
        _ ≤ (d * t) * (t - 1) := Nat.mul_le_mul_right _ hstep
        _ = t * (d * (t - 1)) := by ring)
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbound
  exact le_of_mul_le_mul_left hbound (Int.natCast_pos.mpr ht_pos)

/-- Quadratic rounding-error `ℓ_∞` bound: if `2 * ‖δ_r‖_∞ ≤ q` for `r ∈ {0, 1, 2}` and
`‖s‖_∞ ≤ B_s`, then `2 * ‖δ₀ + δ₁ s + δ₂ s^2‖_∞ ≤ q * (1 + d * B_s + d^2 * B_s^2)`. -/
theorem roundError_quad_bound {d q B_s : ℕ}
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (δ₀ δ₁ δ₂ : Negacyclic ℤ d)
    (hδ₀ : ∀ i : Fin d, 2 * |δ₀.coeffs i| ≤ (q : ℤ))
    (hδ₁ : ∀ i : Fin d, 2 * |δ₁.coeffs i| ≤ (q : ℤ))
    (hδ₂ : ∀ i : Fin d, 2 * |δ₂.coeffs i| ≤ (q : ℤ)) (i : Fin d) :
    2 * |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      (q : ℤ) * (1 + (d : ℤ) * (B_s : ℤ) + (d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
  have h2δ (δ : Negacyclic ℤ d) (hδ : ∀ j, 2 * |δ.coeffs j| ≤ (q : ℤ)) (j : Fin d) :
      |((2 : ℤ) • δ).coeffs j| ≤ (q : ℕ) := by
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by decide : (0 : ℤ) < 2)]
    exact hδ j
  have hs2 : ∀ j : Fin d, |(s ^ 2).coeffs j| ≤ (d * B_s ^ 2 : ℕ) := fun j => by
    rw [sq]
    simpa only [Negacyclic.coeffs_mul, sq, Nat.cast_mul, mul_assoc] using
      abs_negacyclicMul_le hs hs j
  have hterm1 : 2 * |(δ₁ * s).coeffs i| ≤ (q : ℤ) * ((d : ℤ) * (B_s : ℤ)) := by
    have h := abs_negacyclicMul_le (h2δ δ₁ hδ₁) hs i
    have hsmul : ((2 : ℤ) • δ₁ * s).coeffs i = 2 * (δ₁ * s).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    linarith
  have hterm2 : 2 * |(δ₂ * s ^ 2).coeffs i| ≤ (q : ℤ) * ((d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
    have h := abs_negacyclicMul_le (h2δ δ₂ hδ₂) hs2 i
    have hsmul : ((2 : ℤ) • δ₂ * s ^ 2).coeffs i = 2 * (δ₂ * s ^ 2).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    push_cast at h
    linarith
  have htri : |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      |δ₀.coeffs i| + |(δ₁ * s).coeffs i| + |(δ₂ * s ^ 2).coeffs i| := by
    simp only [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have := hδ₀ i
  linarith

private theorem abs_lin7_le (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℚ) :
    |-x₁ - x₂ + x₃ + x₄ - x₅ + x₆ + x₇| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| := by
  have h6 := abs_sub (-x₁) x₂
  rw [abs_neg] at h6
  linarith [abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅ + x₆) x₇, abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅) x₆,
    abs_sub (-x₁ - x₂ + x₃ + x₄) x₅, abs_add_le (-x₁ - x₂ + x₃) x₄, abs_add_le (-x₁ - x₂) x₃]

private theorem abs_scale_mul_le {c₁ c₂ x A : ℚ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hx : |x| ≤ A) :
    |c₁ * (c₂ * x)| ≤ c₁ * c₂ * A := by
  rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hc₁ hc₂)]
  exact mul_le_mul_of_nonneg_left hx (mul_nonneg hc₁ hc₂)

private theorem abs_scale_add_mul_le {d α β α' β' : ℕ} {c₁ c₂ : ℚ}
    {a b a' b' : Negacyclic ℤ d} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ha : ∀ i, |a.coeffs i| ≤ α) (hb : ∀ i, |b.coeffs i| ≤ β)
    (ha' : ∀ i, |a'.coeffs i| ≤ α') (hb' : ∀ i, |b'.coeffs i| ≤ β') (i : Fin d) :
    |c₁ * (c₂ * (((a * b).coeffs i : ℚ) + ((a' * b').coeffs i : ℚ)))| ≤
      c₁ * c₂ * ((d : ℚ) * (α : ℚ) * (β : ℚ) + (d : ℚ) * (α' : ℚ) * (β' : ℚ)) :=
  abs_scale_mul_le hc₁ hc₂
    ((abs_add_le _ _).trans (add_le_add (abs_mul_rat_le ha hb i) (abs_mul_rat_le ha' hb' i)))

/-- BFV tensor multiplication phase identity and closed-form noise bound: the rounded integer
tensor triple `c = tensorMulInt t q ct₁ ct₂` satisfies the exact integer equation
`c.phase s = Δ • plainLift (m₁ * m₂) + v_tensor + q • k_prod` with
`‖v_tensor‖_∞ ≤ tensorNoiseBound d t q B_s B₁ B₂`. -/
theorem tensorMul_phase_and_noise_le {d t q B_s B₁ B₂ : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := tensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod : Negacyclic ℤ d,
      c.phase s = (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      (tensorMul t ct₁ ct₂).phase (castPoly s) =
        castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor) ∧
      ∀ i : Fin d, |(v_tensor.coeffs i : ℚ)| ≤ tensorNoiseBound d t q B_s B₁ B₂ := by
  have hq_pos : 0 < q := NeZero.pos q
  have hq_rat : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
  obtain ⟨K₁, hK₁_eq, hK₁_bd⟩ := phaseCarry_exists_and_bound s hs ct₁ m₁ v₁ hph₁ hv₁ hB₁
  obtain ⟨K₂, hK₂_eq, hK₂_bd⟩ := phaseCarry_exists_and_bound s hs ct₂ m₂ v₂ hph₂ hv₂ hB₂
  obtain ⟨W, hW_eq, hW_bd⟩ := plainMulWrap_exists m₁ m₂
  let c := tensorMulInt t q ct₁ ct₂
  let M₁ := plainLift m₁
  let M₂ := plainLift m₂
  let a₁ := centerLiftPoly ct₁.mask
  let b₁ := centerLiftPoly ct₁.body
  let a₂ := centerLiftPoly ct₂.mask
  let b₂ := centerLiftPoly ct₂.body
  let k_prod := W + M₁ * K₂ + M₂ * K₁ + (t : ℤ) • (K₁ * K₂)
  let v_tensor := c.phase s - (delta q t : ℤ) • plainLift (m₁ * m₂) - (q : ℤ) • k_prod
  have hint_eq : c.phase s =
      (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod := by
    simp only [v_tensor]
    abel
  have hmod_eq : (tensorMul t ct₁ ct₂).phase (castPoly s) =
      castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor) := by
    simpa only [QuadCiphertext.phase, QuadCiphertext.map, tensorMul, map_add, map_mul, map_pow,
      castPoly_smul_self, add_zero] using congrArg (castPoly (q := q)) hint_eq
  let δ₀ := (q : ℤ) • c.c0 - (t : ℤ) • (b₁ * b₂)
  let δ₁ := (q : ℤ) • c.c1 - (t : ℤ) • (-(a₁ * b₂ + a₂ * b₁))
  let δ₂ := (q : ℤ) • c.c2 - (t : ℤ) • (a₁ * a₂)
  have hqv : (q : ℤ) • v_tensor =
      -((q : ℤ) • (((q % t : ℕ) : ℤ) • W)) - ((q % t : ℕ) : ℤ) • ((delta q t : ℤ) • (M₁ * M₂)) +
      (t : ℤ) • ((delta q t : ℤ) • (M₁ * v₂ + M₂ * v₁)) + (t : ℤ) • (v₁ * v₂) -
      (q : ℤ) • (((q % t : ℕ) : ℤ) • (M₁ * K₂ + M₂ * K₁)) +
      (q : ℤ) • ((t : ℤ) • (v₁ * K₂ + v₂ * K₁)) + (δ₀ + δ₁ * s + δ₂ * s ^ 2) := by
    let ι := algebraMap ℤ (Negacyclic ℤ d)
    have hqt : ι (q : ℤ) = ι (t : ℤ) * ι (delta q t : ℤ) + ι ((q % t : ℕ) : ℤ) := by
      rw [← map_mul, ← map_add]
      exact congrArg ι (by exact_mod_cast (Nat.div_add_mod q t).symm)
    have hC : b₁ * b₂ + -(a₁ * b₂ + a₂ * b₁) * s + a₁ * a₂ * s ^ 2 =
        ((delta q t : ℤ) • M₁ + v₁ + (q : ℤ) • K₁) *
          ((delta q t : ℤ) • M₂ + v₂ + (q : ℤ) • K₂) := by
      rw [← hK₁_eq, ← hK₂_eq]
      ring
    simp only [v_tensor, k_prod, δ₀, δ₁, δ₂, QuadCiphertext.phase, Algebra.smul_def] at hC hW_eq ⊢
    linear_combination ι (t : ℤ) * hC + ι (q : ℤ) * ι (delta q t : ℤ) * hW_eq +
      (-(ι (delta q t : ℤ) * (M₁ * M₂)) - ι (q : ℤ) * (W + M₁ * K₂ + M₂ * K₁)) * hqt
  refine ⟨v_tensor, k_prod, hint_eq, hmod_eq, fun i => ?_⟩
  have hround_r : (2 : ℚ) * |((δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i : ℚ)| ≤
      (q : ℚ) * (1 + (d : ℚ) * (B_s : ℚ) + (d : ℚ) ^ 2 * (B_s : ℚ) ^ 2) := by
    exact_mod_cast roundError_quad_bound s hs δ₀ δ₁ δ₂
      (two_mul_abs_roundScalePoly_error_le hq_pos t _)
      (two_mul_abs_roundScalePoly_error_le hq_pos t _)
      (two_mul_abs_roundScalePoly_error_le hq_pos t _) i
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] at hround_r
  have hW_q : |(W.coeffs i : ℚ)| ≤ (d : ℚ) * ((t - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show |W.coeffs i| ≤ (d : ℤ) * (t - 1 : ℕ) by
      simpa only [Nat.cast_mul] using hW_bd i)
  have htDelta : (t : ℚ) * ((q / t : ℕ) : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.mul_div_le q t
  have hDelta_tm1 : ((q / t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast ((Nat.mul_le_mul_left _ (Nat.sub_le t 1)).trans (Nat.div_mul_le_self q t))
  have h1 := abs_scale_mul_le (Nat.cast_nonneg q) (Nat.cast_nonneg (q % t)) hW_q
  have h2 := (abs_scale_mul_le (Nat.cast_nonneg (q % t)) (Nat.cast_nonneg (q / t))
      (abs_mul_rat_le (abs_plainLift_le m₁) (abs_plainLift_le m₂) i)).trans
    (show _ ≤ (q : ℚ) * ((q % t : ℕ) : ℚ) * (d : ℚ) * ((t - 1 : ℕ) : ℚ) by
      linarith [mul_le_mul_of_nonneg_left hDelta_tm1
        (by positivity : (0 : ℚ) ≤ ((q % t : ℕ) : ℚ) * d * (t - 1 : ℕ))])
  have h3 := (abs_scale_add_mul_le (Nat.cast_nonneg t) (Nat.cast_nonneg (q / t))
      (abs_plainLift_le m₁) hv₂ (abs_plainLift_le m₂) hv₁ i).trans
    (mul_le_mul_of_nonneg_right htDelta (by positivity))
  have h4 : |(t : ℚ) * ((v₁ * v₂).coeffs i : ℚ)| ≤ (t : ℚ) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) := by
    simpa only [one_mul] using abs_scale_mul_le zero_le_one (Nat.cast_nonneg t)
      (abs_mul_rat_le hv₁ hv₂ i)
  have h5 := abs_scale_add_mul_le (Nat.cast_nonneg q) (Nat.cast_nonneg (q % t))
    (abs_plainLift_le m₁) hK₂_bd (abs_plainLift_le m₂) hK₁_bd i
  have h6 := abs_scale_add_mul_le (Nat.cast_nonneg q) (Nat.cast_nonneg t)
    hv₁ hK₂_bd hv₂ hK₁_bd i
  have hi := congrArg (fun p : Negacyclic ℤ d => (p.coeffs i : ℚ)) hqv
  simp only [M₁, M₂, delta, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_neg,
    Negacyclic.coeffs_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast] at hi
  have htotal : (q : ℚ) * |(v_tensor.coeffs i : ℚ)| ≤
      (q : ℚ) * tensorNoiseBound d t q B_s B₁ B₂ := by
    rw [show (q : ℚ) * |(v_tensor.coeffs i : ℚ)| = |(q : ℚ) * (v_tensor.coeffs i : ℚ)| by
      rw [abs_mul, abs_of_pos hq_rat], hi]
    refine (abs_lin7_le _ _ _ _ _ _ _).trans ?_
    dsimp only [tensorNoiseBound]
    have hq_cancel : (q : ℚ) * ((t : ℚ) / (q : ℚ) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ))) =
        (t : ℚ) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) := by field_simp
    linarith
  exact le_of_mul_le_mul_left htotal hq_rat

/-! ### Unscaled Relinearization, Multiplication, and Automorphism Key-Switching -/

/-- Unscaled BFV key-switching key predicate: unlike BGV, BFV KSK errors carry no `t` factor
(`(ksk.entries j).phase s = 2^(j * b) • s_in + castPoly (e_int j)`), because plaintexts sit in the
MSBs (`Δ • m`) while noise sits in the LSBs. -/
@[expose] def IsKSK {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ, (ksk.entries j).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j)

/-- BFV relinearization mapping a degree-2 ciphertext `(c0, c1, c2)` back to `Ciphertext d q` via
`Cslib.Crypto.RLWE.keySwitch` using an unscaled relinearization key `rlk` for `s^2 → s`. -/
@[expose] def relin {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (qct : QuadCiphertext (ZMod q) d) : Ciphertext d q :=
  ⟨-qct.c1, qct.c0⟩ - keySwitch b ℓ rlk ⟨qct.c2, 0⟩

/-- Full BFV homomorphic multiplication: `tensorMul` followed by `relin`. -/
@[expose] def mul (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) : Ciphertext d q :=
  relin b ℓ rlk (tensorMul t ct₁ ct₂)

/-- Exact phase identity and sharp `ℓ_∞` noise bound `≤ ℓ * d * (2^b - 1) * B_ksk` for unscaled
BFV relinearization via `Cslib.Crypto.RLWE.keySwitch`. -/
theorem relin_phase_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : QuadCiphertext (ZMod q) d) :
    let e_ks := polyDecomp b ℓ qct.c2 ⬝ᵥ e_int
    (relin b ℓ rlk qct).phase s = qct.phase s + castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ (ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hks_ph, hks_bd⟩ :=
    phase_keySwitch_noise_le b ℓ B_ksk hq s (s ^ 2) rlk e_int hrlk he ⟨qct.c2, 0⟩
  refine ⟨?_, fun i => by simpa only [Nat.cast_mul] using hks_bd i⟩
  rw [relin, Ciphertext.phase_sub, hks_ph]
  simp only [Ciphertext.phase, QuadCiphertext.phase]
  ring

/-- BFV multiplication + relinearization phase identity and closed-form noise bound: proves both
the exact integer tensor equation `c.phase s = Δ • plainLift (m₁ * m₂) + v_tensor + q • k_prod`
and the relinearized ciphertext phase `Δ • plainLift (m₁ * m₂) + v_mul` with
`‖v_mul‖_∞ ≤ tensorNoiseBound d t q B_s B₁ B₂ + ℓ * d * (2^b - 1) * B_ksk`. -/
theorem mul_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := tensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod v_mul : Negacyclic ℤ d,
      c.phase s = (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      (mul t b ℓ rlk ct₁ ct₂).phase (castPoly s) =
        castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_mul) ∧
      ∀ i : Fin d, |(v_mul.coeffs i : ℚ)| ≤
        tensorNoiseBound d t q B_s B₁ B₂ + ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ) := by
  obtain ⟨v_tensor, k_prod, hint_eq, hquad_ph, hv_tensor_bd⟩ :=
    tensorMul_phase_and_noise_le s hs ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  obtain ⟨hrelin_ph, hrelin_bd⟩ :=
    relin_phase_and_noise_le b ℓ B_ksk hq (castPoly s) rlk e_int hrlk he (tensorMul t ct₁ ct₂)
  let e_ks := polyDecomp b ℓ (tensorMul t ct₁ ct₂).c2 ⬝ᵥ e_int
  refine ⟨v_tensor, k_prod, v_tensor + e_ks, hint_eq, ?_, fun i => ?_⟩
  · rw [mul, hrelin_ph, hquad_ph, ← map_add, add_assoc]
  · have htri : |((v_tensor + e_ks).coeffs i : ℚ)| ≤
        |(v_tensor.coeffs i : ℚ)| + |(e_ks.coeffs i : ℚ)| := by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
      exact abs_add_le _ _
    have hks : |(e_ks.coeffs i : ℚ)| ≤ ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ) := by
      exact_mod_cast hrelin_bd i
    linarith [hv_tensor_bd i]

/-- BFV homomorphic multiplication decryption correctness: `mul t b ℓ rlk ct₁ ct₂` decrypts to
`m₁ * m₂` whenever the closed-form multiplication noise bound satisfies the decryption guard. -/
theorem decrypt_mul {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * ((t : ℚ) * (tensorNoiseBound d t q B_s B₁ B₂ +
        ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ)) + ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) <
        (q : ℚ)) :
    decrypt t (castPoly s) (mul t b ℓ rlk ct₁ ct₂) = m₁ * m₂ := by
  by_cases hd : d = 0
  · subst hd
    ext i
    exact Fin.elim0 i
  have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast NeZero.pos t
  have hBK1 : (1 : ℚ) ≤ (((d * B_s + 3) / 2 : ℕ) : ℚ) := by
    exact_mod_cast (show 1 ≤ (d * B_s + 3) / 2 by omega)
  have hlin : ((B₁ : ℚ) + (B₂ : ℚ)) ≤ (t : ℚ) * tensorNoiseBound d t q B_s B₁ B₂ := by
    have hcoeff : (1 : ℚ) ≤
        (d : ℚ) * ((t : ℚ) * (((d * B_s + 3) / 2 : ℕ) : ℚ) + ((t - 1 : ℕ) : ℚ)) := by
      have htm1 : (0 : ℚ) ≤ ((t - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      have htBK : (1 : ℚ) ≤ (t : ℚ) * (((d * B_s + 3) / 2 : ℕ) : ℚ) := by nlinarith
      nlinarith
    have htb : ((B₁ : ℚ) + (B₂ : ℚ)) ≤ tensorNoiseBound d t q B_s B₁ B₂ := by
      dsimp only [tensorNoiseBound]
      have hnonneg : (0 : ℚ) ≤ ((t : ℚ) / (q : ℚ)) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) +
          2 * ((q % t : ℕ) : ℚ) * (d : ℚ) * ((t - 1 : ℕ) : ℚ) *
            (1 + (((d * B_s + 3) / 2 : ℕ) : ℚ)) +
          (1 / 2 : ℚ) * (1 + (d : ℚ) * (B_s : ℚ) + ((d : ℚ) ^ 2) * ((B_s : ℚ) ^ 2)) := by
        positivity
      nlinarith
    nlinarith
  have hBsum : (2 : ℚ) * ((B₁ : ℚ) + (B₂ : ℚ)) < (q : ℚ) := by
    have hrest : (0 : ℚ) ≤ (t : ℚ) * ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ) +
        ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ) := by positivity
    linarith
  have hB₁ : 2 * B₁ < q := by exact_mod_cast (show (2 : ℚ) * (B₁ : ℚ) < (q : ℚ) by linarith)
  have hB₂ : 2 * B₂ < q := by exact_mod_cast (show (2 : ℚ) * (B₂ : ℚ) < (q : ℚ) by linarith)
  obtain ⟨_, _, v_mul, _, hph, hbd⟩ :=
    mul_phase_and_noise_le b ℓ B_ksk B_s B₁ B₂ hq s hs rlk e_int hrlk he
      ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  exact decrypt_correct_of_rat_bound (castPoly s) _ (m₁ * m₂) v_mul hph hbd hdec

/-- BFV Galois automorphism key-switching phase identity and noise bound: when `Nat.Coprime k d`,
`automorphKeySwitch` evaluates `τ_k(m)` with additive noise
`‖v_aut‖_∞ ≤ B_v + ℓ * d * (2^b - 1) * B_ksk + q % t`. -/
theorem automorphKeySwitch_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsKSK b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) :
    ∃ v_aut : Negacyclic ℤ d,
      (automorphKeySwitch b ℓ k hk autk ct).phase s =
        castPoly ((delta q t : ℤ) • plainLift (galoisAutomorph k hk m) + v_aut) ∧
      ∀ i : Fin d, |v_aut.coeffs i| ≤ (B_v + ℓ * d * (2 ^ b - 1) * B_ksk + q % t : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨hks_ph, hks_bd⟩ :=
    phase_automorphKeySwitch_noise_le b ℓ B_ksk hq k hk s autk e_int hautk he ct
  let e_ks := polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int
  let m_tau := galoisAutomorph k hk m
  let m_tau_int := galoisAutomorph k hk (plainLift m)
  obtain ⟨w, hw_eq⟩ := exists_quot_of_castPoly_eq t m_tau_int (plainLift m_tau) (by
    rw [mapPoly_galoisAutomorph, castPoly_plainLift, castPoly_plainLift])
  have hw_bd : ∀ i : Fin d, |w.coeffs i| ≤ 1 := fun i => by
    have hm_bd := abs_le.mp (abs_galoisAutomorph_le hk hcop (abs_plainLift_le m) i)
    have hl_lo := plainLift_nonneg m_tau i
    have hl_hi := plainLift_le m_tau i
    have htw : (t : ℤ) * w.coeffs i = m_tau_int.coeffs i - (plainLift m_tau).coeffs i := by
      have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      linarith
    have hbd2 : |(t : ℤ) * w.coeffs i| < 2 * (t : ℤ) := by
      dsimp only [m_tau_int] at htw
      rw [htw, abs_lt]
      constructor <;> omega
    rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbd2
    have hlt2 : |w.coeffs i| < 2 := by nlinarith
    omega
  let v_aut := galoisAutomorph k hk v - e_ks - ((q % t : ℕ) : ℤ) • w
  have hqt : (t : ℤ) * ((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ) = (q : ℤ) := by
    exact_mod_cast Nat.div_add_mod q t
  refine ⟨v_aut, ?_, fun i => ?_⟩
  · rw [hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, galoisAutomorph_smul, ← map_sub]
    have hpoly : (delta q t : ℤ) • m_tau_int + galoisAutomorph k hk v - e_ks =
        (delta q t : ℤ) • plainLift m_tau + v_aut + (q : ℤ) • w := by
      ext i
      have hwi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [v_aut, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwi ⊢
      linear_combination (delta q t : ℤ) * hwi + w.coeffs i * hqt
    rw [hpoly, map_add, castPoly_smul_self, add_zero]
  · simp only [v_aut, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have t1 := abs_sub ((galoisAutomorph k hk v).coeffs i - e_ks.coeffs i)
      (((q % t : ℕ) : ℤ) * w.coeffs i)
    have t2 := abs_sub ((galoisAutomorph k hk v).coeffs i) (e_ks.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at t1
    have hv_tau := abs_galoisAutomorph_le hk hcop hv i
    have hks := hks_bd i
    have hrm := mul_le_mul_of_nonneg_left (hw_bd i) (Int.natCast_nonneg (q % t))
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    linarith

/-- BFV Galois automorphism key-switching decryption correctness. -/
theorem decrypt_automorphKeySwitch {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsKSK b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (B_v + ℓ * d * (2 ^ b - 1) * B_ksk + q % t) + (q % t) * (t - 1)) < q) :
    decrypt t s (automorphKeySwitch b ℓ k hk autk ct) = galoisAutomorph k hk m := by
  obtain ⟨v_aut, hph_aut, hbd⟩ := automorphKeySwitch_phase_and_noise_le b ℓ B_ksk B_v
    hq k hk hcop s autk e_int hautk he ct m v hph hv
  exact decrypt_correct_of_nat_bound s _ (galoisAutomorph k hk m) v_aut hph_aut hbd hdec

end Cslib.Crypto.RLWE.BFV
