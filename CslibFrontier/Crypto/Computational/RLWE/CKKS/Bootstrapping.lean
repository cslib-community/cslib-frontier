/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS Diagonal Homomorphic Linear Transforms and Homomorphic-Sine Modular Reduction

Formalizes the linear-algebraic and analytic approximation core of CKKS approximate bootstrapping
([CheonHanKimKimSong2018], [LeeLeeLeeKimNo2021], [LeeLeeKimKimNoKang2022]) over power-of-two
negacyclic rings `Negacyclic ℝ (2 ^ m)` (`1 ≤ m`), reusing `canonicalEmbed`, `embedInt`,
`IsKSK`, `Ciphertext.mulConst`, and `automorphKeySwitch` from
`CslibFrontier.Crypto.Computational.RLWE.{KeySwitch,CKKS.Embedding,CKKS.Eval}`:

1. **Diagonal homomorphic linear transforms (`diagMatVec`, `diagLinear`)**:
   - `diagMatVec_eq_mulVec`: diagonal decomposition `M *ᵥ v = ∑ k, fun j => M j (j + k) * v (j + k)`
     over any non-unital non-associative semiring `R`.
   - `canonicalEmbed_diagTransform_eq_mulVec`: plaintext-level linear-transform identity over
     `canonicalEmbed` for every `m : ℕ`.
   - `diagLinear_phase_and_error_le`: RLWE ciphertext-level diagonal transform using base-`2^b`
     rotation keys for `τ_{5^k}` with sharp `(2 ^ b - 1)` key-switching noise and row-`ℓ₁` error
     amplification `∑ i, ‖M j i‖`.
2. **Scaled-sine modular reduction & double-angle recurrence (`scaledSin`, `doubleAngleStep`)**:
   - `scaled_sine_mod_approx_le`: cubic remainder bound
     `|scaledSin q x - (x - k * q)| ≤ (2 * π^2 / (3 * q^2)) * |x - k * q|^3`.
   - `abs_scaledSin_sub_le`: global `1`-Lipschitzness of `scaledSin q` for every `q : ℝ`.
   - `doubleAngleStep_iter_cos`, `doubleAngleStep_iter_cos_shift_eq_sin`,
     `doubleAngleStep_step_error_le`, `doubleAngleStep_iter_error_le`: `r`-fold cosine-to-sine
     double-angle recurrence and error propagation `≤ 5^r * δ₀` under
     `r ≠ 0 → 5^(r - 1) * δ₀ ≤ 1 / 2`.
3. **Combined modular-reduction error bound (`bootstrap_modReduce_error_le`)**:
   - Slotwise `EvalMod` error bound combining `CoeffToSlot` error (via `1`-Lipschitzness of
     `scaledSin`), double-angle approximation error, `EvalMod` evaluation error, and the cubic
     scaled-sine remainder.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.diagMatVec`, `Cslib.Crypto.RLWE.CKKS.diagLinear`.
* `Cslib.Crypto.RLWE.CKKS.scaledSin`, `Cslib.Crypto.RLWE.CKKS.doubleAngleStep`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.diagMatVec_eq_mulVec`,
  `Cslib.Crypto.RLWE.CKKS.canonicalEmbed_diagTransform_eq_mulVec`,
  `Cslib.Crypto.RLWE.CKKS.diagLinear_phase_and_error_le`.
* `Cslib.Crypto.RLWE.CKKS.scaled_sine_mod_approx_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_scaledSin_sub_le`,
  `Cslib.Crypto.RLWE.CKKS.doubleAngleStep_iter_cos_shift_eq_sin`,
  `Cslib.Crypto.RLWE.CKKS.doubleAngleStep_iter_error_le`,
  `Cslib.Crypto.RLWE.CKKS.bootstrap_modReduce_error_le`.

## Scope

* `[CheonHanKimKimSong2018]`, `[LeeLeeLeeKimNo2021]`, and `[LeeLeeKimKimNoKang2022]` are cited as
  background context; no internal section or theorem locators have been independently verified
  against the published PDFs, and no `register_result` claim is made.
* This module covers the diagonal linear transform (`CoeffToSlot`/`SlotToCoeff` algebraic layer)
  and the real/complex analytic modular-reduction approximation bounds (`EvalMod` error budget).
  It does not formalize a homomorphic polynomial-evaluation circuit (e.g., baby-step/giant-step
  Chebyshev evaluation) over CKKS ciphertexts, CKKS modulus raising, or bootstrapping circular
  security; `diagLinear` uses base-`2^b` gadget rotation keys (`KeySwitch`) and worst-case
  deterministic noise bounds matching `CKKS.Eval`.

## References

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018]
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021]
* [Y. Lee, J.-W. Lee, Y.-S. Kim, Y. Kim, J.-S. No, and H. Kang, *High-Precision Bootstrapping for
  Approximate Homomorphic Encryption by Error Variance Minimization*][LeeLeeKimKimNoKang2022]
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Diagonal Homomorphic Linear Transform (`CoeffToSlot` / `SlotToCoeff`) -/

/-- Diagonal-sum representation of `M *ᵥ v`:
`∑ k, fun j => M j (j + k) * v (j + k)` over any non-unital non-associative semiring `R`. -/
def diagMatVec {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) : Fin n → R :=
  ∑ k : Fin n, fun j => M j (j + k) * v (j + k)

@[simp] theorem diagMatVec_apply {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : Fin n) :
    diagMatVec M v j = ∑ k : Fin n, M j (j + k) * v (j + k) := by
  simp [diagMatVec]

/-- Diagonal matrix-vector identity: `M *ᵥ v = diagMatVec M v` for every `n : ℕ`. -/
theorem diagMatVec_eq_mulVec {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    M.mulVec v = diagMatVec M v := by
  funext j
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  simp only [Matrix.mulVec, dotProduct, diagMatVec_apply]
  exact (Fintype.sum_equiv (Equiv.addLeft j) (fun k => M j (j + k) * v (j + k))
    (fun i => M j i * v i) fun _ => rfl).symm

/-- Plaintext-level `CoeffToSlot` / `SlotToCoeff` identity over `canonicalEmbed`: summing diagonal
products `diag k * τ_{5^k}(p)` computes `M *ᵥ canonicalEmbed (2 ^ m) hd p` whenever
`M j (j + k) = canonicalEmbed (2 ^ m) hd (diag k) j`. -/
theorem canonicalEmbed_diagTransform_eq_mulVec {m : ℕ}
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (diag : Fin (2 ^ m / 2) → Negacyclic ℂ (2 ^ m))
    (hdiag : ∀ j k : Fin (2 ^ m / 2),
      canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (diag k) j = M j (j + k))
    (p : Negacyclic ℂ (2 ^ m)) :
    canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero)
        (∑ k : Fin (2 ^ m / 2),
          diag k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) p) =
      M.mulVec (canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p) := by
  rw [diagMatVec_eq_mulVec]
  funext j
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 => by
    subst hm0
    exact Fin.elim0 j
  rw [map_sum, Finset.sum_apply, diagMatVec_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Pi.mul_apply, hdiag j k]
  simpa only [Fin.add_def] using
    congrArg (M j (j + k) * ·) (canonicalEmbed_automorph_five_pow hm k.val p j)

/-- Homomorphic diagonal linear transform (`CoeffToSlot` / `SlotToCoeff`) on a `Ciphertext`,
combining `automorphKeySwitch` for `τ_{5^k}` with `Ciphertext.mulConst` by `castPoly (diagPt k)`. -/
def diagLinear {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let term (k : Fin (2 ^ m / 2)) : Ciphertext (2 ^ m) q :=
    (automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
      (castPoly (diagPt k))
  ⟨∑ k : Fin (2 ^ m / 2), (term k).mask, ∑ k : Fin (2 ^ m / 2), (term k).body⟩

theorem diagLinear_mask {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    (diagLinear b rotPow diagPt ct).mask =
      ∑ k : Fin (2 ^ m / 2),
        ((automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
          (castPoly (diagPt k))).mask := by rfl

theorem diagLinear_body {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    (diagLinear b rotPow diagPt ct).body =
      ∑ k : Fin (2 ^ m / 2),
        ((automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
          (castPoly (diagPt k))).body := by rfl

/-- Homomorphic diagonal linear transform phase and canonical-embedding error bound: given valid
base-`2^b` rotation keys for `τ_{5^k}`, `diagLinear` evaluates `M *ᵥ embedInt hd msg` slotwise
with error at most `(∑ i, ‖M j i‖) * (B_err + d * ℓ * d * (2^b - 1) * B_ksk)`. -/
theorem diagLinear_phase_and_error_le {m q : ℕ} [NeZero q]
    (b ℓ B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (2 ^ m / 2) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ k : Fin (2 ^ m / 2),
      IsKSK b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) (e_rot k))
    (he : ∀ k j i, |(e_rot k j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ j k : Fin (2 ^ m / 2),
      embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j = M j (j + k))
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m)) {B_err : ℝ}
    (hph : ct.phase s = castPoly (msg + err))
    (hBerr : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err j‖ ≤ B_err) :
    let hd := pow_ne_zero m two_ne_zero
    let msg_out : Negacyclic ℤ (2 ^ m) := ∑ k : Fin (2 ^ m / 2),
      diagPt k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) msg
    let err_out : Negacyclic ℤ (2 ^ m) := ∑ k : Fin (2 ^ m / 2),
      diagPt k * (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) err -
        polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ e_rot k)
    (diagLinear b rotPow diagPt ct).phase s = castPoly (msg_out + err_out) ∧
      embedInt hd msg_out = M.mulVec (embedInt hd msg) ∧
      ∀ j : Fin (2 ^ m / 2), ‖embedInt hd err_out j‖ ≤
        (∑ i : Fin (2 ^ m / 2), ‖M j i‖) * (B_err +
          ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
            ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) := by
  let hd := pow_ne_zero m two_ne_zero
  have hterm (k : Fin (2 ^ m / 2)) :
      let rct := automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct
      let e_ks :=
        polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ e_rot k
      let e_k := galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) err - e_ks
      (rct.mulConst (castPoly (diagPt k))).phase s =
        castPoly (diagPt k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) msg +
          diagPt k * e_k) ∧
      ∀ j : Fin (2 ^ m / 2), ‖embedInt hd e_k j‖ ≤
        B_err + ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
          ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
    obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ B_ksk hq (5 ^ k.val)
      (Odd.pow odd_five) s (rotPow k) (e_rot k) (hrk k) (he k) ct
    refine ⟨?_, fun j => ?_⟩
    · rw [Ciphertext.phase_mulConst, hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, ← map_sub,
        add_sub_assoc, ← map_mul]
      congr 1
      ring
    · have hks_emb : ‖embedInt hd
          (polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ e_rot k) j‖ ≤
          ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
            ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
        have h1 := norm_embedInt_le hd _ (fun i => by
          have hi : |((polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ
              e_rot k).coeffs i : ℝ)| ≤ ((ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk : ℕ) : ℝ) := by
            exact_mod_cast hks_bd i
          simpa only [Nat.cast_mul] using hi) j
        linarith
      have herr_rot : ‖embedInt hd (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) err) j‖ ≤
          B_err := by
        have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
          Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) j)
        rw [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five_pow hm,
          ← embedInt_apply]
        exact hBerr _
      simp only [map_sub, Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add herr_rot hks_emb)
  refine ⟨?_, ?_, fun j => ?_⟩
  · have hph_sum : (diagLinear b rotPow diagPt ct).phase s = ∑ k : Fin (2 ^ m / 2),
        ((automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
          (castPoly (diagPt k))).phase s := by
      simp only [Ciphertext.phase, diagLinear, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hph_sum, Finset.sum_congr rfl fun k _ => (hterm k).1, ← map_sum, Finset.sum_add_distrib]
  · have hmul := canonicalEmbed_diagTransform_eq_mulVec M
      (fun k => mapPoly (Int.castRingHom ℂ) (diagPt k))
      (fun j k => by rw [← embedInt_apply]; exact hM j k)
      (mapPoly (Int.castRingHom ℂ) msg)
    funext j
    have hj := congrFun hmul j
    simpa only [embedInt_apply, map_sum, map_mul, mapPoly_galoisAutomorph, Matrix.mulVec,
      dotProduct] using hj
  · have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
    rw [← Fintype.sum_equiv (Equiv.addLeft j) (fun k => ‖M j (j + k)‖)
      (fun i => ‖M j i‖) fun _ => rfl, Finset.sum_mul]
    simp only [map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [map_mul, Pi.mul_apply, norm_mul, ← hM j k]
    exact mul_le_mul_of_nonneg_left ((hterm k).2 j) (norm_nonneg _)

/-! ### Scaled-Sine Modular Reduction & Double-Angle Cosine Recurrence -/

/-- Scaled sine approximation to modular reduction modulo `q`:
`scaledSin q x = (q / (2 * π)) * sin (2 * π * x / q)`. -/
noncomputable def scaledSin (q x : ℝ) : ℝ :=
  (q / (2 * Real.pi)) * Real.sin (2 * Real.pi * x / q)

@[simp] theorem scaledSin_apply (q x : ℝ) :
    scaledSin q x = (q / (2 * Real.pi)) * Real.sin (2 * Real.pi * x / q) := by rfl

/-- Cubic remainder bound for scaled-sine modular reduction: for any `q ≠ 0`, `x : ℝ`, and
`k : ℤ`, `|scaledSin q x - (x - k * q)| ≤ (2 * π ^ 2 / (3 * q ^ 2)) * |x - k * q| ^ 3`. -/
theorem scaled_sine_mod_approx_le {q : ℝ} (hq : q ≠ 0) (x : ℝ) (k : ℤ) :
    |scaledSin q x - (x - (k : ℝ) * q)| ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * |x - (k : ℝ) * q| ^ 3 := by
  let m : ℝ := x - (k : ℝ) * q
  let u : ℝ := 2 * Real.pi * m / q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_shift : Real.sin (2 * Real.pi * x / q) = Real.sin u := by
    have harg : 2 * Real.pi * x / q = u + (k : ℤ) * (2 * Real.pi) := by
      simp only [u, m]
      field_simp [hq]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hm_eq : m = (q / (2 * Real.pi)) * u := by
    simp only [u]
    field_simp [hq, hpi.ne']
  have hdiff : scaledSin q x - m = (q / (2 * Real.pi)) * (Real.sin u - u) := by
    rw [scaledSin_apply, hsin_shift]
    nth_rw 1 [hm_eq]
    ring
  rw [hdiff, abs_mul]
  have hsin_le : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le u
  have hcube := mul_le_mul_of_nonneg_left hsin_le (abs_nonneg (q / (2 * Real.pi)))
  have hu_abs : |u| = (2 * Real.pi / |q|) * |m| := by
    rw [show u = (2 * Real.pi / q) * m by simp only [u]; ring, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hq_abs : |q / (2 * Real.pi)| = |q| / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine hcube.trans_eq ?_
  rw [hq_abs, hu_abs, mul_pow, ← sq_abs q]
  have hqabs_ne : |q| ≠ 0 := abs_ne_zero.mpr hq
  dsimp only [m]
  field_simp [hqabs_ne, hpi.ne']
  ring

/-- Global `1`-Lipschitzness of `scaledSin q`: `|scaledSin q x₁ - scaledSin q x₂| ≤ |x₁ - x₂|`
for every `q : ℝ`. -/
theorem abs_scaledSin_sub_le (q x₁ x₂ : ℝ) :
    |scaledSin q x₁ - scaledSin q x₂| ≤ |x₁ - x₂| := by
  by_cases hq : q = 0
  · subst hq
    simp [scaledSin_apply]
  · have hpi : 0 < Real.pi := Real.pi_pos
    have hqabs : 0 < |q| := abs_pos.mpr hq
    rw [scaledSin_apply, scaledSin_apply, ← mul_sub, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hsin := Real.abs_sin_sub_sin_le (2 * Real.pi * x₁ / q) (2 * Real.pi * x₂ / q)
    have harg : |2 * Real.pi * x₁ / q - 2 * Real.pi * x₂ / q| =
        (2 * Real.pi / |q|) * |x₁ - x₂| := by
      rw [show 2 * Real.pi * x₁ / q - 2 * Real.pi * x₂ / q = (2 * Real.pi / q) * (x₁ - x₂) by ring,
        abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc (|q| / (2 * Real.pi)) *
          |Real.sin (2 * Real.pi * x₁ / q) - Real.sin (2 * Real.pi * x₂ / q)|
        ≤ (|q| / (2 * Real.pi)) * ((2 * Real.pi / |q|) * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_left (hsin.trans_eq harg) (by positivity)
      _ = |x₁ - x₂| := by field_simp [hqabs.ne', hpi.ne']

/-- Double-angle cosine step `y ↦ 2 * y ^ 2 - 1` (`cos (2 * θ) = doubleAngleStep (cos θ)`). -/
noncomputable def doubleAngleStep (y : ℝ) : ℝ := 2 * y ^ 2 - 1

@[simp] theorem doubleAngleStep_apply (y : ℝ) : doubleAngleStep y = 2 * y ^ 2 - 1 := by rfl

/-- Iterated double-angle recurrence: `doubleAngleStep^[r] (cos θ) = cos (2 ^ r * θ)`. -/
theorem doubleAngleStep_iter_cos (r : ℕ) (θ : ℝ) :
    doubleAngleStep^[r] (Real.cos θ) = Real.cos (2 ^ r * θ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih, doubleAngleStep_apply]
      have h2 := Real.cos_two_mul (2 ^ r * θ)
      rw [show (2 : ℝ) ^ (r + 1) * θ = 2 * (2 ^ r * θ) by rw [pow_succ']; ring, h2]

/-- Cosine-to-sine double-angle identity for CKKS `EvalMod`: `r` double-angle steps at
`cos ((2 * π * x / q - π / 2) / 2 ^ r)` yield `sin (2 * π * x / q)` for every `q : ℝ`. -/
theorem doubleAngleStep_iter_cos_shift_eq_sin (q : ℝ) (r : ℕ) (x : ℝ) :
    doubleAngleStep^[r] (Real.cos ((2 * Real.pi * x / q - Real.pi / 2) / 2 ^ r)) =
      Real.sin (2 * Real.pi * x / q) := by
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [doubleAngleStep_iter_cos, mul_div_cancel₀ _ h2r, Real.cos_sub_pi_div_two]

/-- Single-step error amplification for `doubleAngleStep`: if `|y - cos θ| ≤ δ ≤ 1 / 2`, then
`|doubleAngleStep y - cos (2 * θ)| ≤ 5 * δ`. -/
theorem doubleAngleStep_step_error_le {y θ δ : ℝ} (hy : |y - Real.cos θ| ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    |doubleAngleStep y - Real.cos (2 * θ)| ≤ 5 * δ := by
  let e : ℝ := y - Real.cos θ
  have hy_eq : y = Real.cos θ + e := by simp [e]
  have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  have hdiff : doubleAngleStep y - Real.cos (2 * θ) = (4 * Real.cos θ + 2 * e) * e := by
    rw [doubleAngleStep_apply, hcos2, hy_eq]
    ring
  have hfac : |4 * Real.cos θ + 2 * e| ≤ 5 := by
    have h1 := abs_add_le (4 * Real.cos θ) (2 * e)
    have hcos_bd : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have he_bd : |e| ≤ 1 / 2 := hy.trans hδ
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  rw [hdiff, abs_mul]
  calc |4 * Real.cos θ + 2 * e| * |e| ≤ 5 * |e| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg e)
    _ ≤ 5 * δ := mul_le_mul_of_nonneg_left hy (by norm_num)

/-- Multi-step double-angle error propagation: if `|y₀ - cos θ₀| ≤ δ₀` and
`r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2`, then
`|doubleAngleStep^[r] y₀ - cos (2 ^ r * θ₀)| ≤ 5 ^ r * δ₀`. -/
theorem doubleAngleStep_iter_error_le :
    ∀ {r : ℕ} {y₀ θ₀ δ₀ : ℝ},
      |y₀ - Real.cos θ₀| ≤ δ₀ → (r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2) →
      |doubleAngleStep^[r] y₀ - Real.cos (2 ^ r * θ₀)| ≤ 5 ^ r * δ₀
  | 0, y₀, θ₀, δ₀, hy, _ => by simpa using hy
  | r + 1, y₀, θ₀, δ₀, hy, hδ => by
      have hδ_nn : 0 ≤ δ₀ := (abs_nonneg _).trans hy
      have hδr_top : (5 : ℝ) ^ r * δ₀ ≤ 1 / 2 := by simpa using hδ (Nat.succ_ne_zero r)
      have hδr_prev : r ≠ 0 → (5 : ℝ) ^ (r - 1) * δ₀ ≤ 1 / 2 := fun _ =>
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1))
          hδ_nn).trans hδr_top
      have ih := doubleAngleStep_iter_error_le (r := r) hy hδr_prev
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc (2 : ℝ) (2 ^ r) θ₀]
      exact (doubleAngleStep_step_error_le ih hδr_top).trans_eq (by rw [pow_succ']; ring)

/-! ### Combined CKKS Homomorphic-Sine Modular-Reduction Error Bound -/

/-- Combined CKKS homomorphic-sine modular-reduction error bound: for any `x = m + k * q` with
`|m| ≤ ε` (`0 < q`), `CoeffToSlot` slot value `x_c2s` with `|x_c2s - x| ≤ ε_c2s`, depth-`r`
double-angle approximation `y₀` of `cos ((2 * π * x_c2s / q - π / 2) / 2 ^ r)` within `δ₀`
(`r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2`), and `EvalMod` evaluation error `ε_eval` around the
scaled double-angle output, the `EvalMod` slot output satisfies:
`‖out_eval - m‖ ≤ (2 * π^2 / (3 * q^2)) * ε^3 + (q / (2 * π)) * (5^r * δ₀) + ε_c2s + ε_eval`.
-/
theorem bootstrap_modReduce_error_le
    {q m ε x x_c2s ε_c2s y₀ δ₀ ε_eval : ℝ} {k : ℤ} {r : ℕ}
    {out_eval : ℂ}
    (hq : 0 < q) (hx : x = m + (k : ℝ) * q) (hm : |m| ≤ ε)
    (hc2s : |x_c2s - x| ≤ ε_c2s)
    (hy : |y₀ - Real.cos ((2 * Real.pi * x_c2s / q - Real.pi / 2) / 2 ^ r)| ≤ δ₀)
    (hδ : r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2)
    (heval : ‖out_eval - (((q / (2 * Real.pi)) * doubleAngleStep^[r] y₀ : ℝ) : ℂ)‖ ≤ ε_eval) :
    ‖out_eval - (m : ℂ)‖ ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 +
      (q / (2 * Real.pi)) * (5 ^ r * δ₀) +
      ε_c2s + ε_eval := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hqpi : 0 ≤ q / (2 * Real.pi) := by positivity
  let ideal_c2s : ℝ := (q / (2 * Real.pi)) * doubleAngleStep^[r] y₀
  have h_mod : |scaledSin q x - m| ≤ (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 := by
    have happrox := scaled_sine_mod_approx_le hq.ne' x k
    rw [show x - (k : ℝ) * q = m by linarith [hx]] at happrox
    exact happrox.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg m) hm 3)
      (by positivity))
  have h_c2s_lip : |scaledSin q x_c2s - scaledSin q x| ≤ ε_c2s :=
    (abs_scaledSin_sub_le q x_c2s x).trans hc2s
  have h_dbl : |ideal_c2s - scaledSin q x_c2s| ≤ (q / (2 * Real.pi)) * (5 ^ r * δ₀) := by
    have herr := doubleAngleStep_iter_error_le hy hδ
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ r ≠ 0), Real.cos_sub_pi_div_two] at herr
    have hdiff : ideal_c2s - scaledSin q x_c2s =
        (q / (2 * Real.pi)) * (doubleAngleStep^[r] y₀ - Real.sin (2 * Real.pi * x_c2s / q)) := by
      simp only [ideal_c2s, scaledSin_apply]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hqpi]
    exact mul_le_mul_of_nonneg_left herr hqpi
  have h_real : ‖((ideal_c2s : ℝ) : ℂ) - (m : ℂ)‖ ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 + (q / (2 * Real.pi)) * (5 ^ r * δ₀) + ε_c2s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_sub_le ideal_c2s (scaledSin q x_c2s) m
    have h2 := abs_sub_le (scaledSin q x_c2s) (scaledSin q x) m
    linarith
  have hB := norm_sub_le (out_eval - (ideal_c2s : ℂ)) (-((ideal_c2s : ℂ) - (m : ℂ)))
  simp only [sub_neg_eq_add, norm_neg, sub_add_sub_cancel] at hB
  linarith

end Cslib.Crypto.RLWE.CKKS
