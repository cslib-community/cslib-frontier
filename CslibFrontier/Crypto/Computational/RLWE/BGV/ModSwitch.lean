/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

/-!
# BGV Residue-Preserving Modulus Switching

Formalizes pure-integer congruent rounding and BGV modulus switching over
`Negacyclic (ZMod q) d`:

1. **Pure-integer congruent rounding** (`roundCongruent`, `roundCongruent_modEq`,
   `two_mul_abs_roundCongruent_error_le`): rounds `(q' / q) * x` to the closest integer
   congruent to `x` modulo `t`, with exact Euclidean bound `2 * |q * x' - q' * x| ≤ q * t`.
2. **BGV modulus switching** (`modSwitch`, `modSwitch_phase_and_noise_int`,
   `modSwitch_phase_and_noise_le`, `modSwitch_correct`): under `0 < t`, `0 < q`, and
   `q' ≡ q [MOD t]`, switches `ct : Ciphertext d q` to `Ciphertext d q'` preserving the residue
   `castPoly (q := t) v' = castPoly (q := t) v`, with the noise upper bound
   `|(v'.coeffs i : ℝ)| ≤ (q' / q) * |(v.coeffs i : ℝ)| + (t / 2) * (1 + d * B_s)`, whose additive
   term bounds the rounding contribution. Descending moduli `q' ≤ q` belong to the evaluation
   model in `Leveled`, not to the switch itself.

## Scope

Unlike `Cslib.Crypto.moduleLWEModulusSwitch` (nearest-integer rounding without mod-`t` congruence),
BGV modulus switching preserves residues modulo `t` for LSB plaintext encoding. Deterministic
worst-case `ℓ_∞` bounds are proved here; no primary-source internal theorem/section locators or
`register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.roundCongruent`, `Cslib.Crypto.RLWE.BGV.roundCongruentPoly`:
  pure-integer congruent rounding for scalars and integer negacyclic polynomials.
* `Cslib.Crypto.RLWE.BGV.modSwitch`: BGV ciphertext modulus switching from `q` to `q'`.

## Main results

* `Cslib.Crypto.RLWE.BGV.roundCongruent_modEq`,
  `Cslib.Crypto.RLWE.BGV.two_mul_abs_roundCongruent_error_le`: mod-`t` preservation and sharp
  pure-integer error bound `2 * |q * x' - q' * x| ≤ q * t`.
* `Cslib.Crypto.RLWE.BGV.modSwitch_phase_and_noise_int`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_correct`: integer and real phase-noise shrinkage bounds and
  post-switch decryption correctness under `q' ≡ q [MOD t]`.

## References

Background reference for BGV modulus switching:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Pure-Integer Congruent Rounding -/

/-- Closest integer to `(q' / q) * x` congruent to `x` modulo `t`, computed in pure integer
arithmetic via Euclidean division `x + t * ((2 * (q' - q) * x + q * t) / (2 * q * t))`. -/
@[expose] def roundCongruent (t q q' : ℕ) (x : ℤ) : ℤ :=
  if t = 0 ∨ q = 0 then x
  else
    let D : ℤ := (q : ℤ) * (t : ℤ)
    let N : ℤ := ((q' : ℤ) - (q : ℤ)) * x
    x + (t : ℤ) * ((2 * N + D) / (2 * D))

/-- `roundCongruent t q q' x` is always congruent to `x` modulo `t`. -/
theorem roundCongruent_modEq (t q q' : ℕ) (x : ℤ) :
    roundCongruent t q q' x ≡ x [ZMOD t] := by
  unfold roundCongruent
  split_ifs
  · rfl
  · exact Int.modEq_add_fac_self

/-- Pure-integer rounding bound `2 * |q * x' - q' * x| ≤ q * t` for `0 < t`, `0 < q`: the Euclidean
quotient is `round ((q' - q) * x / (q * t))` (`ZMod.round_scale_eq_div`), so the error is
`q * t` times a nearest-integer residual (`abs_sub_round`). -/
theorem two_mul_abs_roundCongruent_error_le {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (q' : ℕ) (x : ℤ) :
    2 * |(q : ℤ) * roundCongruent t q q' x - (q' : ℤ) * x| ≤ (q : ℤ) * (t : ℤ) := by
  have hD : 0 < q * t := Nat.mul_pos hq ht
  set N : ℤ := ((q' : ℤ) - (q : ℤ)) * x with hN
  set y : ℚ := ((1 : ℕ) : ℚ) / ((q * t : ℕ) : ℚ) * N with hy
  have hround : roundCongruent t q q' x = x + (t : ℤ) * round y := by
    rw [hy, ZMod.round_scale_eq_div hD 1 N]
    unfold roundCongruent
    rw [ite_eq_right (by omega : ¬ (t = 0 ∨ q = 0)), hN]
    push_cast
    ring_nf
  have herr : (((q : ℤ) * roundCongruent t q q' x - (q' : ℤ) * x : ℤ) : ℚ) =
      ((q * t : ℕ) : ℚ) * ((round y : ℚ) - y) := by
    have hqt : ((q * t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [hround, hy, hN]
    push_cast
    field_simp
    ring
  have hbound := abs_sub_round y
  have key : (2 : ℚ) * |(((q : ℤ) * roundCongruent t q q' x - (q' : ℤ) * x : ℤ) : ℚ)| ≤
      ((q * t : ℕ) : ℚ) := by
    rw [herr, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    nlinarith
  exact_mod_cast key

/-- Apply `roundCongruent t q q'` coefficientwise to an integer negacyclic polynomial. -/
@[expose] def roundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => roundCongruent t q q' (p.coeffs i)

@[simp] theorem coeffs_roundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d)
    (i : Fin d) :
    (roundCongruentPoly t q q' p).coeffs i = roundCongruent t q q' (p.coeffs i) := rfl

/-- `roundCongruentPoly` preserves polynomials modulo `t`. -/
theorem castPoly_roundCongruentPoly_mod {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    castPoly (q := t) (roundCongruentPoly t q q' p) = castPoly (q := t) p :=
  (modEq_iff_castPoly_eq _ _).mp fun i => roundCongruent_modEq t q q' (p.coeffs i)

/-! ### BGV Ciphertext Modulus Switching -/

/-- BGV modulus switching: lifts `ct : Ciphertext d q` via `centerLiftPoly`, rounds each
coefficient to the nearest integer congruent modulo `t` to `(q' / q) * x`, and reduces mod `q'`. -/
@[expose] def modSwitch {d : ℕ} (t q q' : ℕ) (ct : Ciphertext d q) : Ciphertext d q' where
  mask := castPoly (q := q') (roundCongruentPoly t q q' (centerLiftPoly ct.mask))
  body := castPoly (q := q') (roundCongruentPoly t q q' (centerLiftPoly ct.body))

/-- Pure-integer BGV modulus-switching phase identity, mod-`t` residue preservation, and scaled
integer noise upper bound
`2 * q * |v'.coeffs i| ≤ 2 * q' * |v.coeffs i| + q * t * (1 + d * B_s)`. -/
theorem modSwitch_phase_and_noise_int {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        2 * (q : ℤ) * |v'.coeffs i| ≤
          2 * (q' : ℤ) * |v.coeffs i| + (q : ℤ) * (t : ℤ) * (1 + (d : ℤ) * (B_s : ℤ)) := by
  have hq_pos : 0 < q := hq
  let a_int := centerLiftPoly ct.mask
  let b_int := centerLiftPoly ct.body
  let a'_int := roundCongruentPoly t q q' a_int
  let b'_int := roundCongruentPoly t q q' b_int
  obtain ⟨k, hk⟩ := exists_quot_of_castPoly_eq q (b_int - a_int * s_int) v (by
    rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
    exact hphase)
  have hk_eq : (q : ℤ) • k = b_int - a_int * s_int - v := by rw [hk]; abel
  let v' : Negacyclic ℤ d := b'_int - a'_int * s_int - (q' : ℤ) • k
  have hcast : castPoly (q := t) v' = castPoly (q := t) v := by
    have hq_mod : (q' : ZMod t) = (q : ZMod t) := (ZMod.natCast_eq_natCast_iff q' q t).mpr hmod
    have hsub : b_int - a_int * s_int - (q : ℤ) • k = v := by rw [hk_eq]; abel
    simp only [v', a'_int, b'_int, map_sub, map_mul, castPoly_smul_nat,
      castPoly_roundCongruentPoly_mod, hq_mod]
    rw [← hsub]
    simp only [map_sub, map_mul, castPoly_smul_nat]
  refine ⟨v', by simp only [v', map_sub, map_mul, castPoly_smul_self, sub_zero]; rfl,
    hcast, fun i => ?_⟩
  let δ_b := (2 : ℤ) • ((q : ℤ) • b'_int - (q' : ℤ) • b_int)
  let δ_a := (2 : ℤ) • ((q : ℤ) • a'_int - (q' : ℤ) • a_int)
  have h2qv' : (2 : ℤ) • ((q : ℤ) • v') = (2 : ℤ) • ((q' : ℤ) • v) + δ_b - δ_a * s_int := by
    have hcomm : (q : ℤ) • ((q' : ℤ) • k) = (q' : ℤ) • ((q : ℤ) • k) := by
      rw [smul_smul, smul_smul, mul_comm]
    have h1 : (q : ℤ) • v' = (q : ℤ) • b'_int - ((q : ℤ) • a'_int) * s_int -
        (q' : ℤ) • (b_int - a_int * s_int - v) := by
      simp only [v', smul_sub, smul_mul_assoc, hcomm, hk_eq]
    rw [h1]
    simp only [δ_b, δ_a, smul_sub, smul_mul_assoc, sub_mul]
    abel
  have hδ (p : Negacyclic ℤ d) (j : Fin d) :
      |((2 : ℤ) • ((q : ℤ) • roundCongruentPoly t q q' p - (q' : ℤ) • p)).coeffs j| ≤
        (q * t : ℕ) := by
    simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub,
      Pi.sub_apply, coeffs_roundCongruentPoly, abs_mul,
      abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide), Nat.cast_mul] using
      two_mul_abs_roundCongruent_error_le ht hq_pos q' (p.coeffs j)
  have hmul : |(δ_a * s_int).coeffs i| ≤ (d : ℤ) * ((q : ℤ) * (t : ℤ)) * (B_s : ℤ) := by
    simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le (hδ a_int) hs i
  have hi_eq := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) h2qv'
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub,
    Pi.sub_apply, Negacyclic.coeffs_add, Pi.add_apply] at hi_eq
  have habs_lhs : |2 * ((q : ℤ) * v'.coeffs i)| = 2 * (q : ℤ) * |v'.coeffs i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
      abs_of_nonneg (Int.natCast_nonneg q), mul_assoc]
  have hq'_abs : |2 * ((q' : ℤ) * v.coeffs i)| = 2 * (q' : ℤ) * |v.coeffs i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
      abs_of_nonneg (Int.natCast_nonneg q'), mul_assoc]
  have htri1 := abs_sub (2 * ((q' : ℤ) * v.coeffs i) + δ_b.coeffs i) ((δ_a * s_int).coeffs i)
  have htri2 := abs_add_le (2 * ((q' : ℤ) * v.coeffs i)) (δ_b.coeffs i)
  have hδb_i : |δ_b.coeffs i| ≤ (q : ℤ) * (t : ℤ) := by
    simpa only [Nat.cast_mul] using hδ b_int i
  rw [← habs_lhs, hi_eq]
  nlinarith

/-- BGV modulus-switching phase preservation and real noise upper bound: under `0 < t`, `0 < q`,
and `q' ≡ q [MOD t]`, switching `ct` from `q` to `q'` yields integer phase `v'` with the same
residue modulo `t` as `v` and
`|(v'.coeffs i : ℝ)| ≤ (q' / q) * |(v.coeffs i : ℝ)| + (t / 2) * (1 + d * B_s)`. -/
theorem modSwitch_phase_and_noise_le {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        |(v'.coeffs i : ℝ)| ≤
          ((q' : ℝ) / (q : ℝ)) * |(v.coeffs i : ℝ)| +
            ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨v', hph', hcast', hint⟩ :=
    modSwitch_phase_and_noise_int ht hq hmod s_int hs ct v hphase
  refine ⟨v', hph', hcast', fun i => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hreal : (2 * (q : ℝ)) * |(v'.coeffs i : ℝ)| ≤
      2 * (q' : ℝ) * |(v.coeffs i : ℝ)| + (q : ℝ) * (t : ℝ) * (1 + (d : ℝ) * (B_s : ℝ)) := by
    exact_mod_cast hint i
  have hdiv := div_le_div_of_nonneg_right hreal h2q_pos.le
  rw [mul_div_cancel_left₀ _ h2q_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hq_pos.ne']

/-- Decryption correctness after `modSwitch` whenever
`2 * ((q' / q) * B_v + (t / 2) * (1 + d * B_s)) < q'`. -/
theorem modSwitch_correct {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B_v : ℝ} (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B_v)
    (hdec : 2 * (((q' : ℝ) / (q : ℝ)) * B_v +
      ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ))) < q') :
    decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
  obtain ⟨v', hph', hcast', hbd⟩ :=
    modSwitch_phase_and_noise_le ht hq hmod s_int hs ct v hphase
  refine decrypt_of_phase (castPoly (q := q') s_int) (modSwitch t q q' ct) v' m
    hph' (hcast'.trans hm) fun i => ?_
  have h1 := hbd i
  have h2 := mul_le_mul_of_nonneg_left (hv i) (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  have hlt : (2 : ℝ) * |(v'.coeffs i : ℝ)| < (q' : ℝ) := by linarith
  exact_mod_cast hlt

end Cslib.Crypto.RLWE.BGV
