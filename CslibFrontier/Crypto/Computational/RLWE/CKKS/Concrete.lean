/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.RLWE.CKKS
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete CKKS correctness, bootstrapping regimes, finite-control security, and sharpness

This module develops concrete, finite-parameter correctness, `< 1` operating regimes,
explicit finite-control security reductions from rank-1 Module-LWE, and sharpness / break
witnesses for CKKS homomorphic encryption (`CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`).

1. **Approximate encoding, fresh decryption, and leveled circuit `< 1` regimes**: explicit error
   envelopes `ckksEncodeError`, `freshCiphertextError`, and `ckksCircuitRelError`, together with
   exact `< ε` and `< 1` threshold equivalences (`d < 2 * Δ * ε`, `d / 2 + errBound < Δ * ε`,
   `c.errorBound P inMag < P.Δ ℓ * ε`) and strict `< ε` / `< 1` guarantees wrapping
   `decode_encode_error_le`, `decrypt_approx_error_le`, and `approx_eval_error_le`.
2. **Bootstrapping `EvalMod` rational regimes**: `bootstrapModError` and the `π`-free rational
   envelope `bootstrapModUpperApprox` (using `3 < π < 3.15` via `Real.pi_gt_three` and
   `Real.pi_lt_d2`), giving computable `< τ` and `< 1` regimes for `bootstrap_modReduce_error_le`.
3. **Self-contained finite-control security without constructed-reduction premises**:
   `WithinModuleLWEControl` and the deterministic `prepare`-stage control profile
   `ckksPreparedControlProfile`, proving `ckksOneTime_controlWithin_uniform_of_moduleLWE` and
   `ckksOneTime_controlWithin_of_moduleLWE` directly from `exists_prepare_controlTime` and
   `computableInPolyTime_shiftWord` with no caller-supplied reduction or resource-mapping
   assumptions, together with the `< 1` security regime (`ε_lwe < 1 / 2`) and full asymptotic
   recovery of `DecisionModuleLWEWith`, `DecisionModuleLWE`, and `ComputationallyIndistinguishable`.
4. **Concrete sharpness and break witnesses**:
   * `parityAtOneWord` / `parityAtOneDistinguisher`: an input-reading `IsPPT` /
     `WithinDistinguisherControl` distinguisher evaluating `a(1) ≡ 0 ∧ b(1) ≡ 0 (mod 2)`. For
     every `1 ≤ d`, every even modulus `2 ∣ q` (`[NeZero q]`), every secret law, and zero
     noise, it achieves exact two-message advantage `1 / 2` on CKKS ciphertexts (refuting any
     `< 1 / 2` concrete bound and asymptotic `ComputationallyIndistinguishable` even for growing
     `d, q`) and exact `1 / 4` advantage on rank-1 `ModuleLWE`.
   * `coeffZeroEqZeroDistinguisher`: an input-reading `IsPPT` zero-secret zero-noise attacker
     achieving advantage `1` for every `2 ≤ q` (including odd moduli).
   * Deterministic failure witnesses showing necessity of the `< 1` encoding margin, no-wrap
     decryption bound, `scaledSin` periodicity modulo `q`, and the `δ ≤ 1 / 2` threshold for
     `doubleAngleStep_step_error_le`.

## Main definitions

* `Cslib.Crypto.WithinModuleLWEControl`: explicit `ControlProfile` resource bound on
  `ModuleLWE.Distinguisher`.
* `Cslib.Crypto.RLWE.CKKS.ckksEncodeError`, `freshCiphertextError`, `ckksCircuitRelError`:
  concrete approximate-error ratios for encoding, fresh decryption, and leveled circuits.
* `Cslib.Crypto.RLWE.CKKS.bootstrapModError`, `bootstrapModUpperApprox`: exact and `π`-free
  rational error budgets for CKKS `EvalMod` bootstrapping.
* `Cslib.Crypto.RLWE.CKKS.ckksPreparedSteps`, `ckksPreparedControlProfile`,
  `ckksToModuleLWEReduction`: explicit polynomial `prepare`-stage resource transform lifting
  `WithinDistinguisherControl` through `shiftWord`.
* `Cslib.Crypto.RLWE.CKKS.parityAtOneWord`, `parityAtOneDistinguisher`,
  `parityAtOneModuleLWEDistinguisher`: `IsPPT` even-modulus zero-noise parity-at-`1`
  attackers.
* `Cslib.Crypto.RLWE.CKKS.coeffZeroEqZeroWord`, `coeffZeroEqZeroDistinguisher`: `IsPPT`
  zero-secret zero-noise coefficient-`0` attacker.

## Main results

* `Cslib.Crypto.RLWE.CKKS.decode_encode_error_lt_one`, `encrypt_decrypt_approx_error_lt_one`,
  `circuit_approx_eval_error_lt_one`, `bootstrap_modReduce_error_lt_one`: `< 1` precision and
  bootstrapping error criteria.
* `Cslib.Crypto.RLWE.CKKS.ckksOneTime_controlWithin_uniform_of_moduleLWE`,
  `ckksOneTime_controlWithin_of_moduleLWE`, `ckksOneTime_error_lt_one_of_lt_half`:
  self-contained finite-control transfers and `< 1` security margin.
* `Cslib.Crypto.RLWE.CKKS.decisionModuleLWEWith_of_controlWithin`,
  `decisionModuleLWE_of_controlWithin`, `oneTime_indistinguishable_of_controlWithin`:
  asymptotic recovery from finite-control security.
* `Cslib.Crypto.RLWE.CKKS.ckksOneTime_advantage_parityAtOne_eq_half`,
  `not_ckksOneTime_controlWithin_of_evenMod_zeroNoise`,
  `not_ckksOneTime_indistinguishable_of_evenMod_zeroNoise`,
  `moduleLWE_advantage_parityAtOne_eq_quarter`,
  `not_decisionModuleLWEWith_of_evenMod_zeroNoise`,
  `not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise`: concrete and asymptotic breaks.
* `Cslib.Crypto.RLWE.CKKS.decode_encode_not_lt_one_witness`,
  `decrypt_wrap_error_witness`, `scaledSin_add_mul`, `doubleAngleStep_divergence_gt_one_half`:
  sharpness witnesses for the encoding, decryption, and bootstrapping conditions.

## References

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of
  Approximate Numbers*, Section 3 & Appendix][CheonKimKimSong2017]
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate
  Homomorphic Encryption*, Section 4][CheonHanKimKimSong2018]
* [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*,
  Section 4][LangloisStehle2015]
-/

public section

open scoped NNReal

namespace Cslib.Crypto

/-- Explicit `ControlProfile` resource constraint on a `ModuleLWE.Distinguisher`. -/
@[reducible] def WithinModuleLWEControl (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (_κ : ℕ) (B : Probability.ControlTime.ControlProfile)
    (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  Probability.ControlTime.WithinControlProfile (ModuleLWE.encInput m d n q) Encoding.encBool
    _κ B fun x => D x.secParam x.matrix x.target

end Cslib.Crypto

namespace Cslib.Crypto.RLWE.CKKS

open Probability Probability.PMF Turing.MultiTapeTM Cslib.Encoding
open scoped _root_.Matrix

/-! ### Section 1: Concrete approximate correctness and `< 1` operating regimes -/

section Correctness

/-- Concrete worst-case slotwise encoding/decoding error bound `d / (2 * Δ)`. -/
@[expose] noncomputable def ckksEncodeError (d : ℕ) (Δ : ℝ) : ℝ :=
  (d : ℝ) / (2 * Δ)

theorem ckksEncodeError_lt_iff {d : ℕ} {Δ ε : ℝ} (hΔ : 0 < Δ) :
    ckksEncodeError d Δ < ε ↔ (d : ℝ) < 2 * Δ * ε := by
  unfold ckksEncodeError
  rw [div_lt_iff₀ (by positivity)]
  ring_nf

theorem ckksEncodeError_lt_one_iff {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) :
    ckksEncodeError d Δ < 1 ↔ (d : ℝ) < 2 * Δ := by
  simpa only [mul_one] using ckksEncodeError_lt_iff (d := d) (ε := 1) hΔ

/-- Strict slotwise encoding/decoding error bound `< ε` when `(2 ^ m : ℝ) < 2 * Δ * ε`. -/
theorem decode_encode_error_lt {m : ℕ} (hm : 1 ≤ m) {Δ ε : ℝ} (hΔ : 0 < Δ)
    (hreg : (2 ^ m : ℝ) < 2 * Δ * ε) (z : Fin (2 ^ m / 2) → ℂ) (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) Δ (encode hm Δ z) j - z j‖ < ε := by
  refine (decode_encode_error_le hm hΔ z j).trans_lt ?_
  have hcast : ((2 ^ m : ℕ) : ℝ) / (2 * Δ) = ckksEncodeError (2 ^ m) Δ := by
    simp [ckksEncodeError]
  rw [hcast, ckksEncodeError_lt_iff hΔ]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hreg

/-- Strict `< 1` encoding/decoding regime when `2 ^ m < 2 * Δ`. -/
theorem decode_encode_error_lt_one {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (hreg : (2 ^ m : ℝ) < 2 * Δ) (z : Fin (2 ^ m / 2) → ℂ) (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) Δ (encode hm Δ z) j - z j‖ < 1 :=
  decode_encode_error_lt hm hΔ (by simpa only [mul_one] using hreg) z j

/-- Concrete fresh decryption relative-error budget `(d / 2 + errBound) / Δ`. -/
@[expose] noncomputable def freshCiphertextError (d : ℕ) (errBound Δ : ℝ) : ℝ :=
  ((d : ℝ) / 2 + errBound) / Δ

theorem freshCiphertextError_lt_iff {d : ℕ} {errBound Δ ε : ℝ} (hΔ : 0 < Δ) :
    freshCiphertextError d errBound Δ < ε ↔ (d : ℝ) / 2 + errBound < Δ * ε := by
  unfold freshCiphertextError
  rw [div_lt_iff₀ hΔ, mul_comm]

theorem freshCiphertextError_lt_one_iff {d : ℕ} {errBound Δ : ℝ} (hΔ : 0 < Δ) :
    freshCiphertextError d errBound Δ < 1 ↔ (d : ℝ) / 2 + errBound < Δ := by
  simpa only [mul_one] using
    freshCiphertextError_lt_iff (d := d) (errBound := errBound) (Δ := Δ) (ε := 1) hΔ

/-- Fresh encryption/decryption guarantees slotwise approximation error `< ε` under exact
phase, no-wrap modulus bound, and `d / 2 + errBound < Δ * ε`. -/
theorem encrypt_decrypt_approx_error_lt {m q : ℕ} (hm : 1 ≤ m) {Δ errBound ε : ℝ}
    (hΔ : 0 < Δ) (s : Negacyclic (ZMod q) (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (e : Negacyclic ℤ (2 ^ m))
    (hnowrap : ∀ i : Fin (2 ^ m),
      |((encode hm Δ z + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (herr : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ errBound)
    (hreg : (2 ^ m : ℝ) / 2 + errBound < Δ * ε)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) Δ s
        (encrypt s a (encode hm Δ z) e) j - z j‖ < ε := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hbound : ∀ k : Fin (2 ^ m / 2),
      ‖embedInt hd (encode hm Δ z + e) k - (Δ : ℂ) * z k‖ ≤
        (2 ^ m : ℝ) / 2 + errBound := fun k => by
    have hsplit : embedInt hd (encode hm Δ z + e) k - (Δ : ℂ) * z k =
        (embedInt hd (encode hm Δ z) k - (Δ : ℂ) * z k) + embedInt hd e k := by
      simp only [map_add, Pi.add_apply]
      ring
    rw [hsplit]
    have h1 := norm_embedInt_encode_sub_le hm hΔ z k
    have hcast : ((2 ^ m : ℕ) : ℝ) / 2 = (2 ^ m : ℝ) / 2 := by push_cast; rfl
    rw [hcast] at h1
    exact (norm_add_le _ _).trans (add_le_add h1 (herr k))
  have hdec := decrypt_approx_error_le hd hΔ s (encrypt s a (encode hm Δ z) e)
    (encode hm Δ z + e) z (phase_encrypt s a (encode hm Δ z) e) hnowrap hbound j
  exact hdec.trans_lt ((div_lt_iff₀ hΔ).mpr (by simpa [mul_comm] using hreg))

/-- Strict `< 1` fresh CKKS encryption/decryption regime when `2 ^ m / 2 + errBound < Δ`. -/
theorem encrypt_decrypt_approx_error_lt_one {m q : ℕ} (hm : 1 ≤ m) {Δ errBound : ℝ}
    (hΔ : 0 < Δ) (s : Negacyclic (ZMod q) (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (e : Negacyclic ℤ (2 ^ m))
    (hnowrap : ∀ i : Fin (2 ^ m),
      |((encode hm Δ z + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (herr : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ errBound)
    (hreg : (2 ^ m : ℝ) / 2 + errBound < Δ)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) Δ s
        (encrypt s a (encode hm Δ z) e) j - z j‖ < 1 :=
  encrypt_decrypt_approx_error_lt hm hΔ s a z e hnowrap herr
    (by simpa only [mul_one] using hreg) j

/-- Concrete leveled CKKS relative evaluation error `c.errorBound P inMag / P.Δ ℓ`. -/
@[expose] noncomputable def ckksCircuitRelError {m ℓ : ℕ} (P : LeveledParams m) (inMag : ℕ → ℕ → ℝ)
    (c : Circuit m ℓ) : ℝ :=
  c.errorBound P inMag / P.Δ ℓ

theorem ckksCircuitRelError_lt_iff {m ℓ : ℕ} (P : LeveledParams m) (inMag : ℕ → ℕ → ℝ)
    (c : Circuit m ℓ) {ε : ℝ} :
    ckksCircuitRelError P inMag c < ε ↔ c.errorBound P inMag < P.Δ ℓ * ε := by
  unfold ckksCircuitRelError
  rw [div_lt_iff₀ (P.Δ_pos ℓ), mul_comm]

theorem ckksCircuitRelError_lt_one_iff {m ℓ : ℕ} (P : LeveledParams m) (inMag : ℕ → ℕ → ℝ)
    (c : Circuit m ℓ) :
    ckksCircuitRelError P inMag c < 1 ↔ c.errorBound P inMag < P.Δ ℓ := by
  simpa only [mul_one] using ckksCircuitRelError_lt_iff P inMag c (ε := 1)

/-- Strict `< ε` leveled circuit evaluation guarantee under no-wrap and concrete error margin. -/
theorem circuit_approx_eval_error_lt {m ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inputs : ℕ → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (hkeys : P.ValidKeys s rlk rotk) (hinCt : P.ValidInputs hm s inputs inCt)
    (hinMag : ∀ k idx j, ‖inputs k idx j‖ ≤ inMag k idx)
    (c : Circuit m ℓ)
    (hnowrap : P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ : ℝ) / 2)
    {ε : ℝ} (hreg : c.errorBound P inMag < P.Δ ℓ * ε) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.castPoly s)
        (Circuit.evalCt P rlk rotk inCt c) j -
      Circuit.evalPlain hm inputs c j‖ < ε := by
  refine (approx_eval_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag
    c hnowrap j).trans_lt ?_
  have hrel : c.errorBound P inMag / P.Δ ℓ = ckksCircuitRelError P inMag c := rfl
  rw [hrel, ckksCircuitRelError_lt_iff]
  exact hreg

/-- Strict `< 1` leveled circuit evaluation regime when `c.errorBound P inMag < P.Δ ℓ`. -/
theorem circuit_approx_eval_error_lt_one {m ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inputs : ℕ → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (hkeys : P.ValidKeys s rlk rotk) (hinCt : P.ValidInputs hm s inputs inCt)
    (hinMag : ∀ k idx j, ‖inputs k idx j‖ ≤ inMag k idx)
    (c : Circuit m ℓ)
    (hnowrap : P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ : ℝ) / 2)
    (hreg : c.errorBound P inMag < P.Δ ℓ) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.castPoly s)
        (Circuit.evalCt P rlk rotk inCt c) j -
      Circuit.evalPlain hm inputs c j‖ < 1 :=
  circuit_approx_eval_error_lt hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c
    hnowrap (by simpa only [mul_one] using hreg) j

/-- Exact `EvalMod` bootstrapping modular-reduction error envelope. -/
@[expose] noncomputable def bootstrapModError (q ε : ℝ) (r : ℕ) (δ₀ ε_c2s ε_eval : ℝ) : ℝ :=
  2 * Real.pi ^ 2 / (3 * q ^ 2) * ε ^ 3 + q / (2 * Real.pi) * (5 ^ r * δ₀) + ε_c2s + ε_eval

/-- Computable `π`-free rational upper envelope on `bootstrapModError`, valid for `0 < q`,
`0 ≤ ε`, and `0 ≤ δ₀` via `3 < π < 63 / 20`. -/
@[expose] noncomputable def bootstrapModUpperApprox (q ε : ℝ) (r : ℕ) (δ₀ ε_c2s ε_eval : ℝ) : ℝ :=
  (1323 : ℝ) / 200 * ε ^ 3 / q ^ 2 + q / 6 * (5 ^ r * δ₀) + ε_c2s + ε_eval

theorem bootstrapModError_le_upperApprox {q ε : ℝ} {r : ℕ} {δ₀ ε_c2s ε_eval : ℝ}
    (hq : 0 < q) (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ₀) :
    bootstrapModError q ε r δ₀ ε_c2s ε_eval ≤
      bootstrapModUpperApprox q ε r δ₀ ε_c2s ε_eval := by
  unfold bootstrapModError bootstrapModUpperApprox
  have hpi_le : Real.pi ≤ 63 / 20 := by
    have h : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have hpi_ge : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hterm1 : 2 * Real.pi ^ 2 / (3 * q ^ 2) * ε ^ 3 ≤ 1323 / 200 * ε ^ 3 / q ^ 2 := by
    have hcoeff : 2 * Real.pi ^ 2 / (3 * q ^ 2) ≤ (1323 / 200 : ℝ) / q ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.pi ^ 2 ≤ (63 / 20 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
      have hq2 : 0 ≤ q ^ 2 := by positivity
      nlinarith
    calc 2 * Real.pi ^ 2 / (3 * q ^ 2) * ε ^ 3
        ≤ (1323 / 200 : ℝ) / q ^ 2 * ε ^ 3 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 1323 / 200 * ε ^ 3 / q ^ 2 := by ring
  have hterm2 : q / (2 * Real.pi) * (5 ^ r * δ₀) ≤ q / 6 * (5 ^ r * δ₀) := by
    have hcoeff : q / (2 * Real.pi) ≤ q / 6 :=
      div_le_div_of_nonneg_left hq.le (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith

/-- Strict `< τ` `EvalMod` bootstrapping guarantee checked via `bootstrapModUpperApprox`. -/
theorem bootstrap_modReduce_error_lt {q m ε x x_c2s ε_c2s y₀ δ₀ ε_eval τ : ℝ}
    {k : ℤ} {r : ℕ} {out_eval : ℂ}
    (hq : 0 < q) (hx : x = m + k * q) (hm : |m| ≤ ε) (hc2s : |x_c2s - x| ≤ ε_c2s)
    (hy : |y₀ - Real.cos ((2 * Real.pi * x_c2s / q - Real.pi / 2) / 2 ^ r)| ≤ δ₀)
    (hδ : r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2)
    (heval : ‖out_eval - ↑(q / (2 * Real.pi) * doubleAngleStep^[r] y₀)‖ ≤ ε_eval)
    (hreg : bootstrapModUpperApprox q ε r δ₀ ε_c2s ε_eval < τ) :
    ‖out_eval - ↑m‖ < τ := by
  have hε : 0 ≤ ε := (abs_nonneg m).trans hm
  have hδ₀ : 0 ≤ δ₀ := (abs_nonneg _).trans hy
  have herr := bootstrap_modReduce_error_le hq hx hm hc2s hy hδ heval
  exact herr.trans_lt ((bootstrapModError_le_upperApprox hq hε hδ₀).trans_lt hreg)

/-- Strict `< 1` `EvalMod` bootstrapping regime checked via `bootstrapModUpperApprox`. -/
theorem bootstrap_modReduce_error_lt_one {q m ε x x_c2s ε_c2s y₀ δ₀ ε_eval : ℝ}
    {k : ℤ} {r : ℕ} {out_eval : ℂ}
    (hq : 0 < q) (hx : x = m + k * q) (hm : |m| ≤ ε) (hc2s : |x_c2s - x| ≤ ε_c2s)
    (hy : |y₀ - Real.cos ((2 * Real.pi * x_c2s / q - Real.pi / 2) / 2 ^ r)| ≤ δ₀)
    (hδ : r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2)
    (heval : ‖out_eval - ↑(q / (2 * Real.pi) * doubleAngleStep^[r] y₀)‖ ≤ ε_eval)
    (hreg : bootstrapModUpperApprox q ε r δ₀ ε_c2s ε_eval < 1) :
    ‖out_eval - ↑m‖ < 1 :=
  bootstrap_modReduce_error_lt hq hx hm hc2s hy hδ heval hreg

end Correctness

/-! ### Section 2: Finite-control CKKS security transfers and asymptotic recovery -/

section Security

/-- Polynomial time step envelope after deterministic `prepare` glue of degree `(c, dGlue)`. -/
@[expose] def ckksPreparedSteps (c dGlue : ℕ) (t : ℕ → ℕ) (len : ℕ) : ℕ :=
  2 * Probability.ControlTime.gluePoly c dGlue len +
    Probability.ControlTime.stepEnvelope t (Probability.ControlTime.gluePoly c dGlue len) + 4

/-- Lifted `ControlProfile` for deterministic `prepare`-stage composition. -/
@[expose] def ckksPreparedControlProfile (kGlue sGlue c dGlue : ℕ)
    (B : Probability.ControlTime.ControlProfile) : Probability.ControlTime.ControlProfile where
  tapes := B.tapes + kGlue
  states := sGlue + B.states
  profile := ckksPreparedSteps c dGlue B.profile

theorem polynomiallyBounded_ckksPreparedSteps {c dGlue : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (ckksPreparedSteps c dGlue t) := by
  have hglue := Probability.ControlTime.polynomiallyBounded_gluePoly c dGlue
  have hstep := (Probability.ControlTime.polynomiallyBounded_stepEnvelope ht).comp hglue
  have h1 := (PolynomiallyBounded.const 2).mul hglue
  exact (h1.add hstep).add (PolynomiallyBounded.const 4)

/-- Rank-1 `ModuleLWE` distinguisher that shifts an encoded RLWE ciphertext by `mCoeffs`
and invokes the ciphertext distinguisher `W`. -/
@[expose] def ckksToModuleLWEReduction (d q : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q :=
  ModuleLWE.Distinguisher.ofWords fun κ w => W κ (shiftWord (q κ) (mCoeffs κ) w)

private lemma ckksPreparedSteps_mono {c₀ c d₀ dGlue len : ℕ} {t : ℕ → ℕ}
    (hc : c₀ ≤ c) (hd : d₀ ≤ dGlue) :
    ckksPreparedSteps c₀ d₀ t len ≤ ckksPreparedSteps c dGlue t len := by
  unfold ckksPreparedSteps
  have hglue : Probability.ControlTime.gluePoly c₀ d₀ len ≤
      Probability.ControlTime.gluePoly c dGlue len := by
    simp only [Probability.ControlTime.gluePoly]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos len) hd)
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hglue)
      (Probability.ControlTime.stepEnvelope_mono t hglue)) 4

/-- Deterministic `prepare`-stage control-profile transfer for arbitrary `prepare` in polytime. -/
private lemma exists_withinControlProfile_prepare {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool} {prepare : α → β}
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : Probability.ControlTime.ControlProfile) (program : β → ProbComp γ),
        Probability.ControlTime.WithinControlProfile middle output κ B program →
          Probability.ControlTime.WithinControlProfile input output κ
            (ckksPreparedControlProfile kGlue sGlue c dGlue B) fun a => program (prepare a) := by
  rcases Probability.ControlTime.exists_prepare_controlTime hprep with
    ⟨tapes₀, states₀, c, dGlue, hc, hd, hcomp⟩
  refine ⟨tapes₀ + 2, states₀ + Probability.ControlTime.compOverheadStates, c, dGlue, hc, hd,
    fun κ B program hB => ?_⟩
  simpa only [Probability.ControlTime.WithinControlProfile, ckksPreparedControlProfile,
    ckksPreparedSteps, Nat.add_assoc, Nat.add_comm B.states] using hcomp hB

private lemma moduleLWE_encodeInput_polyTime (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) d q =>
        (x.secParam, ModuleLWE.encodeSample (x.matrix, x.target)))
      (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) d q) (encProd encUnary encBits) :=
  ComputableInPolyTime.of_eq fun x => by
    rw [ModuleLWE.encInput_apply, Encoding.encProd_apply]
    rfl

/-- Lifting `WithinDistinguisherControl` through `shiftWord` into `WithinModuleLWEControl`
with constants depending only on `(d, q, mCoeffs)`, never on the distinguisher `W`. -/
private lemma exists_withinModuleLWEControl_shiftWord (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : Probability.ControlTime.ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
          WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ
            (ckksPreparedControlProfile kGlue sGlue c dGlue B)
            (ckksToModuleLWEReduction d q mCoeffs W) := by
  let prepare : ModuleLWE.Input (fun _ => 1) (fun _ => 1) d q → ℕ × List Bool :=
    fun x => (x.secParam, shiftWord (q x.secParam) (mCoeffs x.secParam)
      (ModuleLWE.encodeSample (x.matrix, x.target)))
  have hshift := computableInPolyTime_shiftWord hq hm
  have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encUnary := by polytime
  have hpair : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, shiftWord (q p.1) (mCoeffs p.1) p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    hfst.prod hshift
  have hprep : ComputableInPolyTime prepare
      (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) d q) (encProd encUnary encBits) :=
    hpair.comp (moduleLWE_encodeInput_polyTime d q)
  rcases exists_withinControlProfile_prepare (output := encBool) hprep with
    ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift⟩
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => hlift κ B _ hW⟩

/-- Bit-encoded uniform rank-1 RLWE ciphertext ensemble. -/
@[expose] noncomputable def uniformEncodedEnsemble (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  PMF.map encodeCiphertext (uniformCiphertext (d κ) (q κ))

private lemma encodeCiphertext_shiftCt_pairToCtEquiv {d q : ℕ} [NeZero q]
    (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    encodeCiphertext (shiftCt m_q (pairToCtEquiv d q p)) =
      shiftWord q (coeffResidues m_q) (ModuleLWE.encodeSample p) := by
  have hshift : shiftCt m_q (pairToCtEquiv d q p) =
      pairToCtEquiv d q (shiftSample m_q p) := by
    rcases p with ⟨A, b⟩
    apply Ciphertext.ext
    · rfl
    · apply Negacyclic.ext
      funext i
      simp [shiftCt, shiftSample, pairToCtEquiv]
  rw [hshift, encodeCiphertext, (pairToCtEquiv d q).symm_apply_apply, shiftWord_encodeSample]

private lemma ckksEncodedGame_eq_moduleLWEReal {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic ℤ d)
    (W : List Bool → ProbComp Bool) :
    distinguishingGame
        (PMF.map encodeCiphertext
          (ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m)) W =
      ModuleLWE.realGame secretLaw errorLaw fun A b =>
        W (shiftWord q (coeffResidues (Negacyclic.castPoly m : Negacyclic (ZMod q) d))
          (ModuleLWE.encodeSample (A, b))) := by
  rw [distinguishingGame, Game.withSetup, ciphertextLaw_eq]
  change (PMF.map encodeCiphertext (shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw)
    (Negacyclic.castPoly m : Negacyclic (ZMod q) d))).bind _ = _
  rw [shiftCtLaw_eq_moduleLWE_map]
  simp only [pmf_norm, encodeCiphertext_shiftCt_pairToCtEquiv,
    ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw]
  pmf_swap

private lemma ckksUniformGame_eq_moduleLWERandom {d q : ℕ} [NeZero q]
    (m : Negacyclic ℤ d) (W : List Bool → ProbComp Bool) :
    distinguishingGame (PMF.map encodeCiphertext (uniformCiphertext d q)) W =
      ModuleLWE.randomGame (m := 1) (d := 1) (n := d) (q := q) fun A b =>
        W (shiftWord q (coeffResidues (Negacyclic.castPoly m : Negacyclic (ZMod q) d))
          (ModuleLWE.encodeSample (A, b))) := by
  rw [distinguishingGame, Game.withSetup,
    ← uniform_map_shiftCt (d := d) (q := q) (Negacyclic.castPoly m : Negacyclic (ZMod q) d),
    PMF.bind_map, PMF.bind_map, ModuleLWE.randomGame_eq]
  congr 1
  funext p
  dsimp only [Function.comp_apply]
  rw [encodeCiphertext_shiftCt_pairToCtEquiv]

private lemma ckksOneTime_uniform_step (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → NNReal}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe)
    (κ : ℕ) (B' : Probability.ControlTime.ControlProfile) (W : Distinguisher)
    (hlift : WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ B'
      (ckksToModuleLWEReduction d q (fun κ =>
        coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W)) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q
          (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ) (W κ))
        (distinguishingGame (uniformEncodedEnsemble d q κ) (W κ)) ≤
      ε_lwe κ B' := by
  let D := ckksToModuleLWEReduction d q
    (fun κ => coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W
  have hreal : distinguishingGame (encodedEnsemble d q
      (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ) (W κ) =
      ModuleLWE.realGame (secret κ) (error κ) (D κ) := by
    rw [encodedEnsemble_eq]
    exact ckksEncodedGame_eq_moduleLWEReal (secret κ) (error κ) (m κ) (W κ)
  have hrand : distinguishingGame (uniformEncodedEnsemble d q κ) (W κ) =
      ModuleLWE.randomGame (D κ) := by
    dsimp only [uniformEncodedEnsemble]
    exact ckksUniformGame_eq_moduleLWERandom (d := d κ) (q := q κ) (m κ) (W κ)
  rw [hreal, hrand]
  exact hlwe κ B' D hlift

/-- Self-contained finite-control indistinguishability of a single CKKS encoded ciphertext
ensemble against `uniformEncodedEnsemble`, requiring NO constructed-reduction premise. -/
theorem ckksOneTime_controlWithin_uniform_of_moduleLWE (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → NNReal}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q (fun κ => polyLaw (secret κ))
            (fun κ => polyLaw (error κ)) m κ) (W κ))
        (fun W κ => distinguishingGame (uniformEncodedEnsemble d q κ) (W κ))
        WithinDistinguisherControl
        fun κ B => ε_lwe κ (ckksPreparedControlProfile kGlue sGlue c dGlue B) := by
  rcases exists_withinModuleLWEControl_shiftWord d q hq hm with
    ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift⟩
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW =>
    ckksOneTime_uniform_step d q secret error m hlwe κ _ W (hlift κ B W hW)⟩

/-- Self-contained finite-control two-message one-time CKKS indistinguishability from
rank-1 `ModuleLWE` without constructed-reduction premises. -/
theorem ckksOneTime_controlWithin_of_moduleLWE (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₀ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₁ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → NNReal}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q (fun κ => polyLaw (secret κ))
            (fun κ => polyLaw (error κ)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q (fun κ => polyLaw (secret κ))
            (fun κ => polyLaw (error κ)) m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B => 2 * ε_lwe κ (ckksPreparedControlProfile kGlue sGlue c dGlue B) := by
  rcases exists_withinModuleLWEControl_shiftWord d q hq hm₀ with
    ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hlift₀⟩
  rcases exists_withinModuleLWEControl_shiftWord d q hq hm₁ with
    ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hlift₁⟩
  refine ⟨max k₀ k₁, max s₀ s₁, max c₀ c₁, max d₀ d₁,
    le_trans hc₀ (le_max_left _ _), le_trans hd₀ (le_max_left _ _), fun κ B W hW => ?_⟩
  let B' := ckksPreparedControlProfile (max k₀ k₁) (max s₀ s₁) (max c₀ c₁) (max d₀ d₁) B
  have hmono : ∀ {k s c dl} (m : (κ : ℕ) → Negacyclic ℤ (d κ)),
      k ≤ max k₀ k₁ → s ≤ max s₀ s₁ → c ≤ max c₀ c₁ → dl ≤ max d₀ d₁ →
      WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ
        (ckksPreparedControlProfile k s c dl B)
        (ckksToModuleLWEReduction d q (fun κ =>
          coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W) →
      WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ B'
        (ckksToModuleLWEReduction d q (fun κ =>
          coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W) :=
    fun _ hk hs hc_le hd_le h =>
      h.mono (Nat.add_le_add_left hk _) (Nat.add_le_add_right hs _)
        fun _ => ckksPreparedSteps_mono hc_le hd_le
  have hliftA := hmono m₀ (le_max_left k₀ k₁) (le_max_left s₀ s₁)
    (le_max_left c₀ c₁) (le_max_left d₀ d₁) (hlift₀ κ B W hW)
  have hliftB := hmono m₁ (le_max_right k₀ k₁) (le_max_right s₀ s₁)
    (le_max_right c₀ c₁) (le_max_right d₀ d₁) (hlift₁ κ B W hW)
  have hadv0 := ckksOneTime_uniform_step d q secret error m₀ hlwe κ B' W hliftA
  have hadv1 : Game.advantage (distinguishingGame (uniformEncodedEnsemble d q κ) (W κ))
      (distinguishingGame (encodedEnsemble d q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₁ κ) (W κ)) ≤ ε_lwe κ B' := by
    rw [Game.advantage_comm]
    exact ckksOneTime_uniform_step d q secret error m₁ hlwe κ B' W hliftB
  calc _ ≤ _ :=
      Game.advantage_triangle _ (distinguishingGame (uniformEncodedEnsemble d q κ) (W κ)) _
    _ ≤ ε_lwe κ B' + ε_lwe κ B' := add_le_add hadv0 hadv1
    _ = 2 * ε_lwe κ B' := (two_mul _).symm

/-- Non-trivial concrete security bound: `2 * δ < 1 ↔ δ < 1 / 2` in `ℝ≥0`. -/
theorem ckksOneTime_error_lt_one_iff {δ : ℝ≥0} :
    2 * δ < 1 ↔ δ < 1 / 2 := by
  constructor <;> intro h
  · have : 2 * δ < 2 * (1 / 2 : ℝ≥0) := by simpa using h
    exact (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ≥0) < 2)).mp this
  · calc 2 * δ < 2 * (1 / 2 : ℝ≥0) :=
        (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr h
      _ = 1 := by norm_num

/-- Finite-control CKKS one-time security yields advantage strictly below `1` whenever the
lifted Module-LWE bound is strictly below `1 / 2`. -/
theorem ckksOneTime_error_lt_one_of_lt_half
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    {κ kGlue sGlue c dGlue : ℕ} {B : Probability.ControlTime.ControlProfile}
    (h : ε_lwe κ (ckksPreparedControlProfile kGlue sGlue c dGlue B) < 1 / 2) :
    2 * ε_lwe κ (ckksPreparedControlProfile kGlue sGlue c dGlue B) < 1 :=
  ckksOneTime_error_lt_one_iff.mpr h

/-- Recovering `DecisionModuleLWEWith` from finite-control `ModuleLWE` indistinguishability. -/
theorem decisionModuleLWEWith_of_controlWithin (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ)))
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWEWith m d n q secret error := by
  intro D hD
  rcases Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hD with ⟨B, hpoly, hB⟩
  exact negligible_of_le (hneg B hpoly) fun κ => hconc κ B D (hB κ)

/-- Recovering uniform-secret `DecisionModuleLWE` from finite-control `ModuleLWE`
indistinguishability. -/
theorem decisionModuleLWE_of_controlWithin (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame
        (uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ => noise κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWE m d n q noise :=
  decisionModuleLWEWith_of_controlWithin m d n q _ _ hconc hneg

/-- Asymptotic recovery of `ComputationallyIndistinguishable` for CKKS ciphertexts directly
from finite-control `ModuleLWE` security (zero constructed-reduction premises). -/
theorem oneTime_indistinguishable_of_controlWithin (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₀ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₁ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun κ => ε_lwe κ B) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₁) := by
  rcases ckksOneTime_controlWithin_of_moduleLWE d q secret error m₀ m₁ hq hm₀ hm₁ hlwe with
    ⟨kGlue, sGlue, c, dGlue, _, _, hconc⟩
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hpoly : PolynomiallyBounded (ckksPreparedControlProfile kGlue sGlue c dGlue B).profile :=
    polynomiallyBounded_ckksPreparedSteps hB
  exact (hneg _ hpoly).const_mul 2

end Security

/-! ### Section 3: Concrete sharpness and parameter-break witnesses -/

section Sharpness

/-- Parity-at-`1` word recognizer for encoded rank-1 RLWE / `ModuleLWE` samples `(A, b)`:
evaluates `!(sum of A's col-0 bits) && !(sum of b's bits)`, testing
`a(1) ≡ 0 ∧ b(1) ≡ 0 (mod 2)`. -/
@[expose] def parityAtOneWord (w : List Bool) : Bool :=
  let (aBits, bResidues) := ModuleLWE.sampleDecoder.decode w
  let rows := Decoder.nat.list.list.decode aBits
  let aParity := rows.foldl (fun acc r => xor acc ((Nat.bits (r.headD 0)).headD false)) false
  let bParity := bResidues.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) false
  !aParity && !bParity

/-- Input-reading ciphertext distinguisher running `parityAtOneWord`. -/
@[expose] def parityAtOneDistinguisher : Distinguisher :=
  fun _ w => pure (parityAtOneWord w)

/-- Input-reading rank-1 `ModuleLWE` distinguisher running `parityAtOneWord`. -/
@[expose] def parityAtOneModuleLWEDistinguisher (d q : ℕ → ℕ) :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q :=
  ModuleLWE.Distinguisher.ofWords parityAtOneDistinguisher

/-- Evaluates a `Negacyclic (ZMod q) d` polynomial at `X = 1` modulo `2` when `2 ∣ q`. -/
@[expose] def evalMod2 (q d : ℕ) (h2 : 2 ∣ q) (p : Negacyclic (ZMod q) d) : ZMod 2 :=
  ∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (p.coeffs i)

private lemma nat_bodd_eq_decide_mod_two (n : ℕ) : n.bodd = decide (n % 2 = 1) := by
  have h2 := Nat.bodd_add_div2 n
  rw [Nat.div2_val] at h2
  cases hb : n.bodd
  · have hn : n = 2 * (n / 2) := by simpa [hb] using h2.symm
    have hm : n % 2 = 0 := by rw [hn]; omega
    simp [hm]
  · have hn : n = 1 + 2 * (n / 2) := by simpa [hb] using h2.symm
    have hm : n % 2 = 1 := by rw [hn]; omega
    simp [hm]

private lemma nat_bits_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    Nat.bits n = n.bodd :: Nat.bits n.div2 := by
  have hbit : Nat.bit n.bodd n.div2 = n := Nat.bit_bodd_div2 n
  have hne : n.div2 = 0 → n.bodd = true := by
    intro hd
    rw [Nat.div2_val] at hd
    have h2 := Nat.bodd_add_div2 n
    rw [Nat.div2_val, hd, mul_zero, add_zero] at h2
    cases hb : n.bodd <;> simp_all
  conv_lhs => rw [← hbit, Nat.bits_append_bit n.div2 n.bodd hne]

private lemma bits_headD_eq_decide_mod_two (n : ℕ) :
    (Nat.bits n).headD false = decide (n % 2 = 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · rw [nat_bits_of_ne_zero hn, List.headD_cons, nat_bodd_eq_decide_mod_two]

private lemma natCast_zmod2_eq (n : ℕ) :
    ((n : ZMod 2) = 1) ↔ (Nat.bits n).headD false = true := by
  rw [bits_headD_eq_decide_mod_two, decide_eq_true_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hcast : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by rw [← ZMod.natCast_mod n 2]
    rw [hcast, h]
    simp
  · have hcast : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by rw [← ZMod.natCast_mod n 2]
    rw [hcast, h]
    simp

private lemma bool_xor_eq_add_zmod2 (acc : Bool) (n : ℕ) :
    ((xor acc ((Nat.bits n).headD false)).toNat : ZMod 2) =
      (acc.toNat : ZMod 2) + (n : ZMod 2) := by
  by_cases h : (n : ZMod 2) = 1
  · have hb : (Nat.bits n).headD false = true := (natCast_zmod2_eq n).mp h
    rw [hb, h]
    cases acc <;> decide
  · have hb : (Nat.bits n).headD false = false :=
      Bool.eq_false_iff.mpr (mt (natCast_zmod2_eq n).mpr h)
    have h0 : (n : ZMod 2) = 0 := (ZMod.eq_zero_or_one (n : ZMod 2)).resolve_right h
    rw [hb, h0]
    cases acc <;> simp

private lemma foldl_parity_eq_sum_zmod2 (xs : List ℕ) (init : Bool) :
    ((xs.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) init).toNat : ZMod 2) =
      (init.toNat : ZMod 2) + (List.map (Nat.cast : ℕ → ZMod 2) xs).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, bool_xor_eq_add_zmod2, List.map_cons, List.sum_cons, add_assoc]

private lemma foldl_headD_parity_eq_sum_zmod2 (rows : List (List ℕ)) (init : Bool) :
    ((rows.foldl (fun acc r => xor acc ((Nat.bits (r.headD 0)).headD false)) init).toNat : ZMod 2) =
      (init.toNat : ZMod 2) +
        (List.map (Nat.cast : ℕ → ZMod 2) (rows.map fun r => r.headD 0)).sum := by
  induction rows generalizing init with
  | nil => simp
  | cons r rows ih =>
    rw [List.foldl_cons, ih, bool_xor_eq_add_zmod2, List.map_cons, List.map_cons,
      List.sum_cons, add_assoc]

private lemma evalMod2_add (q d : ℕ) (h2 : 2 ∣ q) (a b : Negacyclic (ZMod q) d) :
    evalMod2 q d h2 (a + b) = evalMod2 q d h2 a + evalMod2 q d h2 b := by
  simp only [evalMod2, Negacyclic.coeffs_add, Pi.add_apply, map_add, Finset.sum_add_distrib]

private lemma evalMod2_one (q d : ℕ) (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    evalMod2 q d h2 1 = 1 := by
  unfold evalMod2
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp only [Negacyclic.coeffs_one, ↓reduceIte, map_one]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [Negacyclic.coeffs_one, hi0]
  · simp

private lemma rotMatrix_col_sum_cast (q d : ℕ) (h2 : 2 ∣ q)
    (a : Negacyclic (ZMod q) d) (j : Fin d) :
    (∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (Cslib.rotMatrix a.coeffs i j)) =
      evalMod2 q d h2 a := by
  let fVal (i j : Fin d) : ℕ := if j.val ≤ i.val then i.val - j.val else d + i.val - j.val
  let gVal (k j : Fin d) : ℕ := if k.val + j.val < d then k.val + j.val else k.val + j.val - d
  have hfLt : ∀ i : Fin d, fVal i j < d := fun i => by
    unfold fVal
    split_ifs <;> omega
  have hgLt : ∀ k : Fin d, gVal k j < d := fun k => by
    unfold gVal
    split_ifs <;> omega
  let f : Fin d → Fin d := fun i => ⟨fVal i j, hfLt i⟩
  let g : Fin d → Fin d := fun k => ⟨gVal k j, hgLt k⟩
  have hfg : ∀ i : Fin d, g (f i) = i := fun i => by
    ext
    change gVal ⟨fVal i j, hfLt i⟩ j = i.val
    unfold gVal fVal
    dsimp only
    split_ifs <;> omega
  have hgf : ∀ k : Fin d, f (g k) = k := fun k => by
    ext
    change fVal ⟨gVal k j, hgLt k⟩ j = k.val
    unfold fVal gVal
    dsimp only
    split_ifs <;> omega
  let σ : Fin d ≃ Fin d := ⟨f, g, hfg, hgf⟩
  have hsum : (∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (Cslib.rotMatrix a.coeffs i j)) =
      ∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (a.coeffs (σ i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Cslib.rotMatrix, Matrix.of_apply, σ, f, fVal]
    by_cases hij : j ≤ i
    · have hij' : j.val ≤ i.val := Fin.le_def.mp hij
      simp [hij, hij']
    · have hij' : ¬ (j.val ≤ i.val) := fun h => hij (Fin.le_def.mpr h)
      simp [hij, hij', map_neg]
  rw [hsum]
  exact σ.sum_comp (fun x => ZMod.castHom h2 (ZMod 2) (a.coeffs x))

private lemma evalMod2_mul (q d : ℕ) (h2 : 2 ∣ q)
    (a b : Negacyclic (ZMod q) d) :
    evalMod2 q d h2 (a * b) = evalMod2 q d h2 a * evalMod2 q d h2 b := by
  unfold evalMod2
  simp only [Negacyclic.coeffs_mul, Cslib.negacyclicMul, Matrix.mulVec, dotProduct,
    map_sum, map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, rotMatrix_col_sum_cast, ← Finset.mul_sum]
  rfl

private lemma zmod_castHom_val (q : ℕ) [NeZero q] (h2 : 2 ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod 2) = ZMod.castHom h2 (ZMod 2) x := by
  rw [← map_natCast (ZMod.castHom h2 (ZMod 2)) x.val, ZMod.natCast_zmod_val]

private lemma headD_ofFn_nat {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ) :
    (List.ofFn f).headD 0 = f ⟨0, hm⟩ := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k => simp [List.ofFn_succ]

private lemma encodeMatrix_col0 (d q : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) :
    (Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A)).map (fun r => r.headD 0) =
      List.ofFn fun i : Fin d => (A 0 0 i).val := by
  have hrows : Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A) =
      List.ofFn fun i : Fin (1 * d) => List.ofFn fun j : Fin (1 * d) =>
        (expandModuleMatrix A i j).val := Decoder.nat.list.list.decode_enc _
  rw [hrows, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi_d : i < d := by simpa using hi2
  simp only [List.getElem_ofFn, Function.comp_apply, headD_ofFn_nat (by omega : 0 < 1 * d)]
  have hexp := expandModuleMatrix_apply A 0 ⟨i, hi_d⟩ 0 ⟨0, hd⟩
  have hf1 : finProdFinEquiv (0, ⟨i, hi_d⟩) = (⟨i, by simpa using hi1⟩ : Fin (1 * d)) := by
    ext; simp [finProdFinEquiv]
  have hf2 : finProdFinEquiv (0, (⟨0, hd⟩ : Fin d)) = (⟨0, by omega⟩ : Fin (1 * d)) := by
    ext; simp [finProdFinEquiv]
  rw [← hf1, ← hf2, hexp]
  simp [Cslib.rotMatrix]

private lemma flattenPolyVec_list (d q : ℕ) (b : Fin 1 → Fin d → ZMod q) :
    (List.ofFn fun c : Fin (1 * d) => (flattenPolyVec b c).val) =
      List.ofFn fun i : Fin d => (b 0 i).val := by
  refine List.ext_getElem (by simp) fun i _ hi2 => ?_
  have hi_d : i < d := by simpa using hi2
  simp only [List.getElem_ofFn, flattenPolyVec]
  congr 1
  simp [Fin.divNat, Fin.modNat, Nat.div_eq_of_lt hi_d, Nat.mod_eq_of_lt hi_d]

private lemma parityAtOneWord_encodeSample (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (b : Fin 1 → Fin d → ZMod q) :
    parityAtOneWord (ModuleLWE.encodeSample (A, b)) =
      (decide (evalMod2 q d h2 (Negacyclic.ofCoeffs (A 0 0)) = 0) &&
        decide (evalMod2 q d h2 (Negacyclic.ofCoeffs (b 0)) = 0)) := by
  have hdec : ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b)) =
      (ModuleSIS.encodeMatrix A, List.ofFn fun c => (flattenPolyVec b c).val) :=
    ModuleLWE.sampleDecoder.decode_enc _
  have haEq : ((Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A)).foldl
      (fun acc r => xor acc ((Nat.bits (r.headD 0)).headD false)) false).toNat =
      (evalMod2 q d h2 (Negacyclic.ofCoeffs (A 0 0))).val := by
    have hmod : (((Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A)).foldl
        (fun acc r => xor acc ((Nat.bits (r.headD 0)).headD false)) false).toNat : ZMod 2) =
        evalMod2 q d h2 (Negacyclic.ofCoeffs (A 0 0)) := by
      rw [foldl_headD_parity_eq_sum_zmod2]
      simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
      rw [encodeMatrix_col0 d q hd A, List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact zmod_castHom_val q h2 (A 0 0 i)
    cases hfl : ((Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A)).foldl
      (fun acc r => xor acc ((Nat.bits (r.headD 0)).headD false)) false)
    · rw [hfl] at hmod
      rw [← hmod]
      decide
    · rw [hfl] at hmod
      rw [← hmod]
      decide
  have hbEq : ((List.ofFn fun c : Fin (1 * d) => (flattenPolyVec b c).val).foldl
      (fun acc x => xor acc ((Nat.bits x).headD false)) false).toNat =
      (evalMod2 q d h2 (Negacyclic.ofCoeffs (b 0))).val := by
    have hmod : (((List.ofFn fun c : Fin (1 * d) => (flattenPolyVec b c).val).foldl
        (fun acc x => xor acc ((Nat.bits x).headD false)) false).toNat : ZMod 2) =
        evalMod2 q d h2 (Negacyclic.ofCoeffs (b 0)) := by
      rw [foldl_parity_eq_sum_zmod2]
      simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
      rw [flattenPolyVec_list d q b, List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact zmod_castHom_val q h2 (b 0 i)
    cases hfl : ((List.ofFn fun c : Fin (1 * d) => (flattenPolyVec b c).val).foldl
      (fun acc x => xor acc ((Nat.bits x).headD false)) false)
    · rw [hfl] at hmod
      rw [← hmod]
      decide
    · rw [hfl] at hmod
      rw [← hmod]
      decide
  have hbool (flag : Bool) (z : ZMod 2) (h : flag.toNat = z.val) :
      (!flag) = decide (z = 0) := by
    fin_cases z <;> cases flag <;> first | exact absurd h (by decide) | rfl
  unfold parityAtOneWord
  rw [hdec]
  exact congrArg₂ (· && ·) (hbool _ _ haEq) (hbool _ _ hbEq)

/-- Polynomial-time computability of `parityAtOneWord`. -/
theorem computableInPolyTime_parityAtOneWord :
    ComputableInPolyTime parityAtOneWord encBits encBool := by
  have hdec : ComputableInPolyTime (fun w => ModuleLWE.sampleDecoder.decode w)
      encBits (encProd encBits (encList encNat)) :=
    ModuleLWE.sampleDecoder.computableInPolyTime
  have hrows : ComputableInPolyTime
      (fun w => Decoder.nat.list.list.decode (ModuleLWE.sampleDecoder.decode w).1)
      encBits (encList (encList encNat)) :=
    Decoder.nat.list.list.computableInPolyTime.comp
      ((ComputableInPolyTime.fst encBits (encList encNat)).comp hdec)
  have hbit : ComputableInPolyTime (fun n : ℕ => (Nat.bits n).headD false) encNat encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.of_eq fun _ => rfl)
  have hhead : ComputableInPolyTime (fun r : List ℕ => r.headD 0) (encList encNat) encNat :=
    ComputableInPolyTime.headD 0
  let stepA : Unit → Bool → List ℕ → Bool :=
    fun _ acc r => xor acc ((Nat.bits (r.headD 0)).headD false)
  let stepB : Unit → Bool → ℕ → Bool :=
    fun _ acc x => xor acc ((Nat.bits x).headD false)
  have hstepA : ComputableInPolyTime (fun p : (Unit × Bool) × List ℕ => stepA p.1.1 p.1.2 p.2)
      (encProd (encProd encUnit encBool) (encList encNat)) encBool := by
    dsimp only [stepA]; polytime
  have hstepB : ComputableInPolyTime (fun p : (Unit × Bool) × ℕ => stepB p.1.1 p.1.2 p.2)
      (encProd (encProd encUnit encBool) encNat) encBool := by
    dsimp only [stepB]; polytime
  have hfoldA : ComputableInPolyTime
      (fun w => (Decoder.nat.list.list.decode (ModuleLWE.sampleDecoder.decode w).1).foldl
        (stepA ()) false) encBits encBool :=
    ComputableInPolyTime.foldlWith (encIn := encBits) (encA := encList encNat)
      (encB := encBool) (encL := encList (encList encNat)) (encP := encUnit)
      (ComputableInPolyTime.const ()) hrows (ComputableInPolyTime.const false) hstepA
      (B := fun _ => 1) (by growth_poly) fun _ _ _ => by simp
  have hfoldB : ComputableInPolyTime
      (fun w => (ModuleLWE.sampleDecoder.decode w).2.foldl (stepB ()) false)
      encBits encBool :=
    ComputableInPolyTime.foldlWith (encIn := encBits) (encA := encNat) (encB := encBool)
      (encL := encList encNat) (encP := encUnit)
      (ComputableInPolyTime.const ())
      ((ComputableInPolyTime.snd encBits (encList encNat)).comp hdec)
      (ComputableInPolyTime.const false) hstepB
      (B := fun _ => 1) (by growth_poly) fun _ _ _ => by simp
  have hcomb : ComputableInPolyTime (fun p : Bool × Bool => !p.1 && !p.2)
      (encProd encBool encBool) encBool := by
    polytime
  exact hcomb.comp (hfoldA.prod hfoldB)

/-- Explicit `WithinDistinguisherControl` witness for `parityAtOneDistinguisher`. -/
theorem exists_withinControlProfile_parityAtOne :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B parityAtOneDistinguisher := by
  have hcomp : ComputableInPolyTime (fun x : ℕ × List Bool => parityAtOneWord x.2)
      (encProd encUnary encBits) encBool :=
    computableInPolyTime_parityAtOneWord.comp (ComputableInPolyTime.snd encUnary encBits)
  exact Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hcomp.isPPTOn

/-- `parityAtOneModuleLWEDistinguisher` is strict PPT (`ModuleLWE.Distinguisher.IsPPT`) and
admits a uniform `WithinModuleLWEControl` profile across all security parameters. -/
theorem exists_withinModuleLWEControl_parityAtOne (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    (parityAtOneModuleLWEDistinguisher d q).IsPPT ∧
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ∀ κ, WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ B
        (parityAtOneModuleLWEDistinguisher d q) := by
  have hsnd : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (encProd encUnary encBits) encBits := by polytime
  have hraw : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) d q =>
        ModuleLWE.encodeSample (x.matrix, x.target))
      (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) d q) encBits :=
    hsnd.comp (moduleLWE_encodeInput_polyTime d q)
  have hppt : (parityAtOneModuleLWEDistinguisher d q).IsPPT :=
    (computableInPolyTime_parityAtOneWord.comp hraw).isPPTOn
  exact ⟨hppt, Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hppt⟩

private lemma uniform_evalMod2_card_eq (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    2 * (Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
      evalMod2 q d h2 a = 0).card = Fintype.card (Negacyclic (ZMod q) d) := by
  have hadd : ∀ a : Negacyclic (ZMod q) d,
      evalMod2 q d h2 (a + 1) = evalMod2 q d h2 a + 1 := fun a => by
    rw [evalMod2_add, evalMod2_one q d hd h2]
  let e : Negacyclic (ZMod q) d ≃ Negacyclic (ZMod q) d := Equiv.addRight 1
  have heq : (Finset.univ.filter fun a : Negacyclic (ZMod q) d => evalMod2 q d h2 a = 0).card =
      (Finset.univ.filter fun a : Negacyclic (ZMod q) d => evalMod2 q d h2 a = 1).card := by
    refine Finset.card_bij (fun a _ => e a) (fun a ha => ?_) (fun _ _ _ _ h => e.injective h)
      fun b hb => ⟨e.symm b, ?_, by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      change evalMod2 q d h2 (a + 1) = 1
      rw [hadd, ha, zero_add]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change evalMod2 q d h2 (b + -1) = 0
      have hb0 := hadd (b + -1)
      simp only [neg_add_cancel_right] at hb0
      rcases ZMod.eq_zero_or_one (evalMod2 q d h2 (b + -1)) with hz | ho
      · exact hz
      · rw [ho, hb] at hb0
        exact absurd hb0 (by decide)
  have hpart : (Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
        evalMod2 q d h2 a = 0).card +
      (Finset.univ.filter fun a : Negacyclic (ZMod q) d => evalMod2 q d h2 a = 1).card =
      Fintype.card (Negacyclic (ZMod q) d) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ZMod.eq_zero_or_one _⟩
    · rw [Finset.disjoint_filter]
      intro a _ h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
  omega

private lemma uniform_evalMod2_zero_prob (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    ((uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        PMF.pure (decide (evalMod2 q d h2 a = 0))) true = (1 / 2 : ENNReal) := by
  have hhalf := uniform_evalMod2_card_eq d q hd h2
  rw [PMF.bind_apply]
  have hsum : (∑ a : Negacyclic (ZMod q) d,
      (uniformOfFintype (Negacyclic (ZMod q) d)) a *
        PMF.pure (decide (evalMod2 q d h2 a = 0)) true) =
      ((Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
        evalMod2 q d h2 a = 0).card : ENNReal) *
        (Fintype.card (Negacyclic (ZMod q) d) : ENNReal)⁻¹ := by
    simp only [uniformOfFintype_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : evalMod2 q d h2 a = 0 <;> simp [ha, eq_comm]
  rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h), hsum,
    ← hhalf, Nat.cast_mul, Nat.cast_ofNat]
  have hcard_ne : (Finset.univ.filter fun a : Negacyclic (ZMod q) d =>
      evalMod2 q d h2 a = 0).card ≠ 0 := by
    intro h0
    have htot := Fintype.card_pos (α := Negacyclic (ZMod q) d)
    omega
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl ENNReal.ofNat_ne_top),
    mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard_ne) (ENNReal.natCast_ne_top _),
    mul_one, one_div]

private lemma encrypt_parityAtOne_word (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q)
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic ℤ d) :
    parityAtOneWord (encodeCiphertext (encrypt s a m 0)) =
      (decide (evalMod2 q d h2 a = 0) &&
        decide (evalMod2 q d h2 (Negacyclic.castPoly m) = 0)) := by
  let A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) := Matrix.of fun _ _ => a.coeffs
  let b : Fin 1 → Fin d → ZMod q := fun _ => (a * s + Negacyclic.castPoly m).coeffs
  have hpair : encodeCiphertext (encrypt s a m 0) = ModuleLWE.encodeSample (A, b) := by
    rw [encrypt_eq]
    simp only [encodeCiphertext, pairToCtEquiv, map_zero, add_zero]
    rfl
  rw [hpair, parityAtOneWord_encodeSample d q hd h2]
  have ha0 : Negacyclic.ofCoeffs (A 0 0) = a := by ext i; simp [A]
  have hb0 : Negacyclic.ofCoeffs (b 0) = a * s + Negacyclic.castPoly m := by ext i; simp [b]
  rw [ha0, hb0, evalMod2_add, evalMod2_mul]
  by_cases ha : evalMod2 q d h2 a = 0 <;> simp [ha]

private lemma distinguishingGame_zeroNoise_pure {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d)
    (w : List Bool → Bool) :
    distinguishingGame (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m))
        (fun bs => pure (w bs)) true =
      (secretLaw.bind fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          PMF.pure (w (encodeCiphertext (encrypt s a m 0)))) true := by
  have hzero : PMF.pure (0 : Negacyclic (ZMod q) d) =
      (PMF.pure (0 : Negacyclic ℤ d)).map Negacyclic.castPoly := by simp
  rw [distinguishingGame, Game.withSetup, hzero, ciphertextLaw_eq_encrypt]
  simp only [pmf_norm]

private lemma encrypt_parityAtOne_prob (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) (κ : ℕ) :
    distinguishingGame
        (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m))
        (parityAtOneDistinguisher κ) true =
      if evalMod2 q d h2 (Negacyclic.castPoly m) = 0 then (1 / 2 : ENNReal) else 0 := by
  change distinguishingGame
      (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m))
      (fun bs => pure (parityAtOneWord bs)) true = _
  rw [distinguishingGame_zeroNoise_pure]
  have hinner : ∀ s : Negacyclic (ZMod q) d,
      ((uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        PMF.pure (parityAtOneWord (encodeCiphertext (encrypt s a m 0)))) true =
      if evalMod2 q d h2 (Negacyclic.castPoly m) = 0 then (1 / 2 : ENNReal) else 0 := fun s => by
    have hfun : (fun a => PMF.pure (parityAtOneWord (encodeCiphertext (encrypt s a m 0)))) =
        fun a => PMF.pure (decide (evalMod2 q d h2 a = 0) &&
          decide (evalMod2 q d h2 (Negacyclic.castPoly m) = 0)) := by
      funext a
      rw [encrypt_parityAtOne_word d q hd h2 s a m]
    rw [hfun]
    by_cases hm : evalMod2 q d h2 (Negacyclic.castPoly m) = 0
    · simp only [hm, decide_true, Bool.and_true, ↓reduceIte]
      exact uniform_evalMod2_zero_prob d q hd h2
    · simp only [hm, decide_false, Bool.and_false, ↓reduceIte, PMF.bind_apply, PMF.pure_apply,
        mul_ite, mul_one, mul_zero]
      simp
  rw [PMF.bind_apply]
  have hsum : (∑' s : Negacyclic (ZMod q) d,
      secretLaw s * ((uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        PMF.pure (parityAtOneWord (encodeCiphertext (encrypt s a m 0)))) true) =
      if evalMod2 q d h2 (Negacyclic.castPoly m) = 0 then (1 / 2 : ENNReal) else 0 := by
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact hsum

private lemma ennreal_toNNReal_of_eq_coe {a : ENNReal} {r : ℝ≥0} (h : a = (r : ENNReal)) :
    a.toNNReal = r :=
  h ▸ ENNReal.toNNReal_coe r

/-- Exact `1 / 2` concrete advantage of `parityAtOneDistinguisher` on CKKS one-time
encryption with even modulus `2 ∣ q`, `1 ≤ d`, ANY secret law, and zero noise. -/
theorem ckksOneTime_advantage_parityAtOne_eq_half (d q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (h2 : 2 ∣ q) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (m₀ m₁ : Negacyclic ℤ d)
    (hm₀ : evalMod2 q d h2 (Negacyclic.castPoly m₀) = 0)
    (hm₁ : evalMod2 q d h2 (Negacyclic.castPoly m₁) = 1) (κ : ℕ) :
    Game.advantage
      (distinguishingGame
        (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m₀))
        (parityAtOneDistinguisher κ))
      (distinguishingGame
        (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m₁))
        (parityAtOneDistinguisher κ)) = 1 / 2 := by
  have hp0 := encrypt_parityAtOne_prob d q hd h2 secretLaw m₀ κ
  have hp1 := encrypt_parityAtOne_prob d q hd h2 secretLaw m₁ κ
  simp only [hm₀, ↓reduceIte, hm₁, (by decide : (1 : ZMod 2) ≠ 0)] at hp0 hp1
  have hp0n := ennreal_toNNReal_of_eq_coe (r := (1 / 2 : ℝ≥0)) (by simpa using hp0)
  have hp1n := ennreal_toNNReal_of_eq_coe (r := (0 : ℝ≥0)) (by simpa using hp1)
  rw [Game.advantage, Game.succProbability, Game.succProbability, hp0n, hp1n, NNReal.nnDist_eq]
  norm_num

/-- Concrete security break: no concrete `IndistinguishableWithin ... WithinDistinguisherControl`
bound strictly below `1 / 2` can hold when `2 ∣ q`, `1 ≤ d`, and noise is zero, even for arbitrary
secret distributions. -/
theorem not_ckksOneTime_controlWithin_of_evenMod_zeroNoise (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ)
    (hm₀ : evalMod2 (q κ) (d κ) h2 (Negacyclic.castPoly (m₀ κ)) = 0)
    (hm₁ : evalMod2 (q κ) (d κ) h2 (Negacyclic.castPoly (m₁ κ)) = 1)
    (B : Probability.ControlTime.ControlProfile)
    (hB : WithinDistinguisherControl κ B parityAtOneDistinguisher)
    (hε : ε κ B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (encodedEnsemble d q secret (fun _ => PMF.pure 0) m₀ κ) (W κ))
      (fun W κ => distinguishingGame
        (encodedEnsemble d q secret (fun _ => PMF.pure 0) m₁ κ) (W κ))
      WithinDistinguisherControl ε := by
  intro hconc
  have hle := hconc κ B parityAtOneDistinguisher hB
  dsimp only at hle
  rw [encodedEnsemble_eq, encodedEnsemble_eq] at hle
  change (distinguishingGame (PMF.map encodeCiphertext _) _).advantage
    (distinguishingGame (PMF.map encodeCiphertext _) _) ≤ _ at hle
  rw [ckksOneTime_advantage_parityAtOne_eq_half (d κ) (q κ) hd h2 (secret κ)
    (m₀ κ) (m₁ κ) hm₀ hm₁ κ] at hle
  exact not_lt_of_ge hle hε

private lemma not_negligible_const_pos {c : ℝ≥0} (hc : 0 < c) {f : ℕ → ℝ≥0}
    (hconst : ∀ κ, f κ = c) : ¬ Negligible f := by
  intro hneg
  have h0 := hneg 0
  have hfun : (fun n : ℕ => (n : ℝ≥0) ^ 0 * f n) = fun _ => c := by
    funext n
    simp [hconst n]
  rw [hfun] at h0
  have heq : c = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  exact hc.ne' heq

/-- Asymptotic break: with even moduli `2 ∣ q κ`, `1 ≤ d κ`, and zero noise, CKKS one-time
encryption of `0` vs `1` is NOT computationally indistinguishable for ANY secret distribution
(even as `d κ` and `q κ` grow with `κ`). -/
theorem not_ckksOneTime_indistinguishable_of_evenMod_zeroNoise (d q : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (h2 : ∀ κ, 2 ∣ q κ)
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble d q secret (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble d q secret (fun _ => PMF.pure 0) (fun _ => 1)) := by
  intro hind
  have hppt : Probability.IsPPT Encoding.encBool parityAtOneDistinguisher :=
    (computableInPolyTime_parityAtOneWord.comp
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn
  have hneg := hind parityAtOneDistinguisher hppt
  refine not_negligible_const_pos (by norm_num : (0 : ℝ≥0) < 1 / 2) (fun κ => ?_) hneg
  dsimp only
  rw [encodedEnsemble_eq, encodedEnsemble_eq]
  exact ckksOneTime_advantage_parityAtOne_eq_half (d κ) (q κ) (hd κ) (h2 κ) (secret κ)
    0 1 (by simp [evalMod2]) (by simpa using evalMod2_one (q κ) (d κ) (hd κ) (h2 κ)) κ

private lemma shiftWord_zero (d q : ℕ) [NeZero q]
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (b : Fin 1 → Fin d → ZMod q) :
    shiftWord q
      (coeffResidues (Negacyclic.castPoly (0 : Negacyclic ℤ d) : Negacyclic (ZMod q) d))
      (ModuleLWE.encodeSample (A, b)) = ModuleLWE.encodeSample (A, b) := by
  have hct0 : shiftCt (0 : Negacyclic (ZMod q) d) (pairToCtEquiv d q (A, b)) =
      pairToCtEquiv d q (A, b) := by
    simp [shiftCt]
  rw [map_zero, shiftWord_encodeSample, shiftSample, hct0, (pairToCtEquiv d q).symm_apply_apply]

private lemma parityAtOneDistinguisher_shiftWord_zero (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    (fun A b => parityAtOneDistinguisher κ
      (shiftWord (q κ) (coeffResidues (Negacyclic.castPoly (0 : Negacyclic ℤ (d κ)) :
        Negacyclic (ZMod (q κ)) (d κ))) (ModuleLWE.encodeSample (A, b)))) =
      parityAtOneModuleLWEDistinguisher d q κ := by
  funext A b
  simp only [parityAtOneModuleLWEDistinguisher, ModuleLWE.Distinguisher.ofWords,
    shiftWord_zero (d κ) (q κ) A b]

private lemma moduleLWE_realGame_parityAtOne_prob (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.realGame (secret κ) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher d q κ) true = (1 / 2 : ENNReal) := by
  have hct := encrypt_parityAtOne_prob (d κ) (q κ) hd h2 (polyLaw (secret κ)) 0 κ
  have hz : evalMod2 (q κ) (d κ) h2 (Negacyclic.castPoly (0 : Negacyclic ℤ (d κ))) = 0 := by
    simp [evalMod2]
  simp only [hz, ↓reduceIte] at hct
  have heq := ckksEncodedGame_eq_moduleLWEReal (secret κ) (PMF.pure 0)
    (0 : Negacyclic ℤ (d κ)) (parityAtOneDistinguisher κ)
  have hp0 : polyLaw (PMF.pure (0 : Fin 1 → Fin (d κ) → ZMod (q κ))) = PMF.pure 0 := by
    rw [polyLaw, PMF.pure_map]
    congr 1
  rw [hp0, parityAtOneDistinguisher_shiftWord_zero] at heq
  rw [← heq, hct]

private lemma moduleLWE_randomGame_parityAtOne_prob (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.randomGame (parityAtOneModuleLWEDistinguisher d q κ) true = (1 / 4 : ENNReal) := by
  rw [← parityAtOneDistinguisher_shiftWord_zero d q κ,
    ← ckksUniformGame_eq_moduleLWERandom (d := d κ) (q := q κ) 0, distinguishingGame,
    Game.withSetup, uniformCiphertext, PMF.bind_map, PMF.bind_map]
  simp only [Function.comp_apply, parityAtOneDistinguisher, ProbComp.eval_pure, PMF.bind_apply]
  have hcard : (Fintype.card (Negacyclic (ZMod (q κ)) (d κ) ×
      Negacyclic (ZMod (q κ)) (d κ)) : ENNReal)⁻¹ =
      (Fintype.card (Negacyclic (ZMod (q κ)) (d κ)) : ENNReal)⁻¹ *
      (Fintype.card (Negacyclic (ZMod (q κ)) (d κ)) : ENNReal)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [tsum_prod']
  have hword : ∀ a b : Negacyclic (ZMod (q κ)) (d κ),
      parityAtOneWord (encodeCiphertext ⟨a, b⟩) =
        (decide (evalMod2 (q κ) (d κ) h2 a = 0) &&
          decide (evalMod2 (q κ) (d κ) h2 b = 0)) := fun a b => by
    let A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) := Matrix.of fun _ _ => a.coeffs
    let bv : Fin 1 → Fin (d κ) → ZMod (q κ) := fun _ => b.coeffs
    have hct : encodeCiphertext ⟨a, b⟩ = ModuleLWE.encodeSample (A, bv) := rfl
    rw [hct, parityAtOneWord_encodeSample (d κ) (q κ) hd h2]
    rw [show Negacyclic.ofCoeffs (A 0 0) = a from by ext i; simp [A],
      show Negacyclic.ofCoeffs (bv 0) = b from by ext i; simp [bv]]
  have hinner : ∀ a : Negacyclic (ZMod (q κ)) (d κ),
      (∑' b : Negacyclic (ZMod (q κ)) (d κ),
        uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ) × Negacyclic (ZMod (q κ)) (d κ)) (a, b) *
          PMF.pure (parityAtOneWord (encodeCiphertext ⟨a, b⟩)) true) =
      ((uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))) a *
        PMF.pure (decide (evalMod2 (q κ) (d κ) h2 a = 0)) true) * (1 / 2 : ENNReal) := fun a => by
    rw [← uniform_evalMod2_zero_prob (d κ) (q κ) hd h2, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    simp only [uniformOfFintype_apply, hcard, hword a b, PMF.pure_apply]
    by_cases ha : evalMod2 (q κ) (d κ) h2 a = 0 <;>
      by_cases hb : evalMod2 (q κ) (d κ) h2 b = 0 <;>
      simp [ha, hb]
  simp_rw [hinner, ENNReal.tsum_mul_right]
  rw [← PMF.bind_apply (uniformOfFintype _), uniform_evalMod2_zero_prob (d κ) (q κ) hd h2]
  simp only [one_div]
  rw [← ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- Exact `1 / 4` advantage of `parityAtOneModuleLWEDistinguisher` against rank-1 `ModuleLWE`
with even modulus `2 ∣ q κ`, `1 ≤ d κ`, ANY secret law, and zero noise. -/
theorem moduleLWE_advantage_parityAtOne_eq_quarter (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.advantage (secret κ) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher d q κ) = 1 / 4 := by
  have hreal := moduleLWE_realGame_parityAtOne_prob d q secret κ hd h2
  have hrand := moduleLWE_randomGame_parityAtOne_prob d q κ hd h2
  have hrealn := ennreal_toNNReal_of_eq_coe (r := (1 / 2 : ℝ≥0)) (by simpa using hreal)
  have hrandn := ennreal_toNNReal_of_eq_coe (r := (1 / 4 : ℝ≥0)) (by simpa using hrand)
  rw [ModuleLWE.advantage, Game.advantage, Game.succProbability, Game.succProbability, hrealn,
    hrandn, NNReal.nnDist_eq]
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := NNReal.coe_le_coe.mp (by norm_num)
  rw [tsub_eq_zero_of_le hle, max_eq_left (by simp)]
  apply NNReal.coe_injective
  simp only [NNReal.coe_sub hle]
  norm_num

/-- Refutes asymptotic `DecisionModuleLWEWith` when `2 ∣ q κ`, `1 ≤ d κ`, and noise is zero. -/
theorem not_decisionModuleLWEWith_of_evenMod_zeroNoise (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (h2 : ∀ κ, 2 ∣ q κ)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) :
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret (fun _ => PMF.pure 0) := by
  intro hlwe
  have hppt := (exists_withinModuleLWEControl_parityAtOne d q).1
  have hneg := hlwe (parityAtOneModuleLWEDistinguisher d q) hppt
  refine not_negligible_const_pos (by norm_num : (0 : ℝ≥0) < 1 / 4) (fun κ => ?_) hneg
  exact moduleLWE_advantage_parityAtOne_eq_quarter d q secret κ (hd κ) (h2 κ)

/-- Coefficient-`0` zero-testing word recognizer for odd/general moduli under zero secret and zero
noise: tests whether `(b 0 ⟨0, hd⟩).val = 0` via `(Nat.bits _).isEmpty`. -/
@[expose] def coeffZeroEqZeroWord (w : List Bool) : Bool :=
  let (_, bResidues) := ModuleLWE.sampleDecoder.decode w
  (Nat.bits (bResidues.headD 0)).isEmpty

/-- Input-reading ciphertext distinguisher running `coeffZeroEqZeroWord`. -/
@[expose] def coeffZeroEqZeroDistinguisher : Distinguisher :=
  fun _ w => pure (coeffZeroEqZeroWord w)

private lemma nat_bits_isEmpty_eq_decide_zero (n : ℕ) :
    (Nat.bits n).isEmpty = decide (n = 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · rw [nat_bits_of_ne_zero hn]
    simp [hn]

theorem computableInPolyTime_coeffZeroEqZeroWord :
    ComputableInPolyTime coeffZeroEqZeroWord encBits encBool := by
  have hdec := ModuleLWE.sampleDecoder.computableInPolyTime
  have hb : ComputableInPolyTime (fun w => (ModuleLWE.sampleDecoder.decode w).2.headD 0)
      encBits encNat :=
    (ComputableInPolyTime.headD 0).comp
      ((ComputableInPolyTime.snd encBits (encList encNat)).comp hdec)
  have hisEmpty : ComputableInPolyTime (fun bs : List Bool => bs.isEmpty) encBits encBool := by
    polytime
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hisEmpty.comp hbits).comp hb

private lemma coeffZeroEqZeroWord_encodeSample (d q : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (b : Fin 1 → Fin d → ZMod q) :
    coeffZeroEqZeroWord (ModuleLWE.encodeSample (A, b)) = decide ((b 0 ⟨0, hd⟩).val = 0) := by
  have hdec : ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b)) =
      (ModuleSIS.encodeMatrix A, List.ofFn fun c => (flattenPolyVec b c).val) :=
    ModuleLWE.sampleDecoder.decode_enc _
  unfold coeffZeroEqZeroWord
  rw [hdec, flattenPolyVec_list]
  dsimp only
  rw [headD_ofFn_nat hd, nat_bits_isEmpty_eq_decide_zero]

private lemma coeffZeroEqZero_prob_of_bit (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (m : (κ' : ℕ) → Negacyclic ℤ (d κ')) (res : Bool)
    (hstep : ∀ a : Negacyclic (ZMod (q κ)) (d κ),
      coeffZeroEqZeroWord (encodeCiphertext (encrypt 0 a (m κ) 0)) = res) :
    distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) m κ) (coeffZeroEqZeroDistinguisher κ) true =
      (PMF.pure res) true := by
  rw [encodedEnsemble_eq]
  change distinguishingGame
      (PMF.map encodeCiphertext (ciphertextLaw (PMF.pure 0) (PMF.pure 0) (m κ)))
      (fun bs => pure (coeffZeroEqZeroWord bs)) true = _
  rw [distinguishingGame_zeroNoise_pure, PMF.pure_bind]
  simp_rw [hstep]
  simp

private lemma coeffZeroEqZero_prob_zero (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (κ : ℕ) :
    distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) (fun _ => 0) κ) (coeffZeroEqZeroDistinguisher κ) true = 1 := by
  refine (coeffZeroEqZero_prob_of_bit d q κ (fun _ => 0) true fun a => ?_).trans (by simp)
  let A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) := Matrix.of fun _ _ => a.coeffs
  let b : Fin 1 → Fin (d κ) → ZMod (q κ) := fun _ => 0
  have hpair : encodeCiphertext (encrypt 0 a (0 : Negacyclic ℤ (d κ)) 0) =
      ModuleLWE.encodeSample (A, b) := by
    rw [encrypt_eq]
    simp only [encodeCiphertext, pairToCtEquiv, mul_zero, map_zero, add_zero]
    rfl
  rw [hpair, coeffZeroEqZeroWord_encodeSample (d κ) (q κ) (hd κ) A b]
  simp [b]

private lemma coeffZeroEqZero_prob_one (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (hq : ∀ κ, 2 ≤ q κ) (κ : ℕ) :
    distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) (fun _ => 1) κ) (coeffZeroEqZeroDistinguisher κ) true = 0 := by
  refine (coeffZeroEqZero_prob_of_bit d q κ (fun _ => 1) false fun a => ?_).trans (by simp)
  let A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) := Matrix.of fun _ _ => a.coeffs
  let b : Fin 1 → Fin (d κ) → ZMod (q κ) := fun _ => (1 : Negacyclic (ZMod (q κ)) (d κ)).coeffs
  have hpair : encodeCiphertext (encrypt 0 a (1 : Negacyclic ℤ (d κ)) 0) =
      ModuleLWE.encodeSample (A, b) := by
    rw [encrypt_eq]
    simp only [encodeCiphertext, pairToCtEquiv, mul_zero, zero_add, map_one, map_zero, add_zero]
    rfl
  rw [hpair, coeffZeroEqZeroWord_encodeSample (d κ) (q κ) (hd κ) A b]
  have : Fact (1 < q κ) := ⟨hq κ⟩
  simp [b, Negacyclic.coeffs_one]

/-- Asymptotic break at arbitrary modulus `2 ≤ q κ` (including odd moduli) and `1 ≤ d κ` when
both the secret and noise are identically zero. -/
theorem not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise (d q : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (hq : ∀ κ, 2 ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble d q (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble d q (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) := by
  intro hind
  have hppt : Probability.IsPPT Encoding.encBool coeffZeroEqZeroDistinguisher :=
    (computableInPolyTime_coeffZeroEqZeroWord.comp
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn
  have hneg := hind coeffZeroEqZeroDistinguisher hppt
  refine not_negligible_const_pos (by norm_num : (0 : ℝ≥0) < 1) (fun κ => ?_) hneg
  have h0 := coeffZeroEqZero_prob_zero d q hd κ
  have h1 := coeffZeroEqZero_prob_one d q hd hq κ
  dsimp only
  rw [Game.advantage, Game.succProbability, Game.succProbability, h0, h1, NNReal.nnDist_eq]
  norm_num

/-- Encoding `< 1` regime witness: when `2 ^ m < 2 * Δ` fails (`m = 1`, `Δ = 1 / 4`),
`encode` rounds `z := fun _ => (3 / 2 : ℂ)` to `0` and `decode_encode` error exceeds `1`. -/
theorem decode_encode_not_lt_one_witness :
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (3 / 2 : ℂ)
    1 < ‖decode (pow_ne_zero 1 two_ne_zero) (1 / 4) (encode (m := 1) le_rfl (1 / 4) z)
        ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ := by
  intro z
  have hreal : (canonicalEmbedRealEquiv (m := 1) le_rfl).symm z =
      algebraMap ℝ (Negacyclic ℝ (2 ^ 1)) (3 / 2) := by
    apply (canonicalEmbedRealEquiv (m := 1) le_rfl).injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    fin_cases j
    rw [canonicalEmbedRealEquiv_apply, canonicalEmbed_apply]
    simp [z]
  have henc : encode (m := 1) le_rfl (1 / 4) z = 0 := by
    ext k
    rw [coeffs_encode, hreal, Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_zero, Pi.zero_apply]
    split_ifs
    · have h38 : (1 / 4 : ℝ) * (3 / 2) = 3 / 8 := by norm_num
      rw [h38]
      exact round_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    · simp
  have hdec : decode (pow_ne_zero 1 two_ne_zero) (1 / 4) 0 ⟨0, by decide⟩ = 0 := by
    rw [decode_apply, map_zero, canonicalEmbed_apply]
    simp
  rw [henc, hdec, zero_sub, norm_neg]
  simp only [z, Complex.norm_div, Complex.norm_ofNat]
  norm_num

/-- `decrypt` no-wrap necessity witness: at `m = 1`, `q = 6`, `Δ = 4`, encrypting `z = 1`
wraps `4 ≡ -2 (mod 6)` and produces decryption error `3 / 2 > 1`. -/
theorem decrypt_wrap_error_witness :
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (1 : ℂ)
    1 < ‖decrypt (pow_ne_zero 1 two_ne_zero) 4 (0 : Negacyclic (ZMod 6) 2)
        (encrypt 0 0 (encode (m := 1) le_rfl 4 z) 0) ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ := by
  intro z
  have hreal : (canonicalEmbedRealEquiv (m := 1) le_rfl).symm z =
      algebraMap ℝ (Negacyclic ℝ (2 ^ 1)) 1 := by
    apply (canonicalEmbedRealEquiv (m := 1) le_rfl).injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    fin_cases j
    rw [canonicalEmbedRealEquiv_apply, canonicalEmbed_apply]
    simp [z]
  have henc : encode (m := 1) le_rfl 4 z = 4 := by
    ext k
    rw [coeffs_encode, hreal, Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_ofNat]
    split_ifs <;> norm_num
  have h42 : (Negacyclic.castPoly (4 : Negacyclic ℤ (2 ^ 1)) : Negacyclic (ZMod 6) 2) =
      Negacyclic.castPoly (-2 : Negacyclic ℤ (2 ^ 1)) := by
    rw [map_ofNat, map_neg, map_ofNat]
    ext k
    fin_cases k
    all_goals (simp only [Negacyclic.coeffs_ofNat, Negacyclic.coeffs_neg, Pi.neg_apply]; decide)
  have hv : ∀ i : Fin 2, 2 * |((-2 : Negacyclic ℤ (2 ^ 1)).coeffs i)| < (6 : ℕ) := fun i => by
    fin_cases i <;> simp [Negacyclic.coeffs_ofNat]
  have hcl : centerLiftPoly (Negacyclic.castPoly (4 : Negacyclic ℤ (2 ^ 1)) :
      Negacyclic (ZMod 6) 2) = -2 := by
    rw [h42]
    exact centerLiftPoly_castPoly_eq hv
  have hdec : decrypt (pow_ne_zero 1 two_ne_zero) 4 (0 : Negacyclic (ZMod 6) 2)
      (encrypt 0 0 4 0) ⟨0, by decide⟩ = (-1 / 2 : ℂ) := by
    rw [decrypt_apply, phase_encrypt, add_zero, hcl, decode_apply, canonicalEmbed_apply]
    simp only [Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_neg,
      Pi.neg_apply, Negacyclic.coeffs_ofNat]
    norm_num
  rw [henc, hdec]
  have hval : ((-1 / 2 : ℂ) - z ⟨0, by decide⟩) = (-3 / 2 : ℂ) := by
    simp only [z]
    ring
  rw [hval]
  have hnorm : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  linarith

/-- Periodicity of `scaledSin`: shifting by `k * q` leaves `scaledSin q` invariant. -/
theorem scaledSin_add_mul {q : ℝ} (hq : q ≠ 0) (x : ℝ) (k : ℤ) :
    scaledSin q (x + k * q) = scaledSin q x := by
  rw [scaledSin_apply, scaledSin_apply]
  have harg : 2 * Real.pi * (x + k * q) / q = 2 * Real.pi * x / q + k * (2 * Real.pi) := by
    field_simp
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Sharpness of the `δ ≤ 1 / 2` bound in `doubleAngleStep_step_error_le`: whenever `1 / 2 < δ`,
`doubleAngleStep (1 + δ)` exceeds the `5 * δ` envelope around `cos 0 = 1`. -/
theorem doubleAngleStep_divergence_gt_one_half {δ : ℝ} (hδ : 1 / 2 < δ) :
    5 * δ < |doubleAngleStep (1 + δ) - Real.cos 0| := by
  rw [doubleAngleStep_apply, Real.cos_zero]
  have hdiff : 2 * (1 + δ) ^ 2 - 1 - 1 = 2 * δ ^ 2 + 4 * δ := by ring
  rw [hdiff, abs_of_pos (by nlinarith)]
  nlinarith

end Sharpness

end Cslib.Crypto.RLWE.CKKS
