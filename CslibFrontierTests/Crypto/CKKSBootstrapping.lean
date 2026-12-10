/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrapping
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity Witnesses for CKKS Diagonal Linear Transforms & Bootstrapping

Exercises `CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrapping` from an external `module`
without `import all`:
1. Concrete `d = 4` (`m = 2`, 2 complex slots) homomorphic `diagLinear` witness applying the
   circulant matrix `![![1, 2], ![2, 1]]` on a noisy encrypted CKKS ciphertext in the no-wrap
   decryption regime (`q = 4096`, `b = 1`, `ℓ = 12`, `B_ksk = 1`, total slot error `≤ 588 < q / 2`),
   verifying `diagLinear_phase_and_error_le` and `diagMatVec_eq_mulVec`.
2. Concrete numeric bounds for `scaledSin` (`q = 1000, k = 3, |m| ≤ 1`: error `≤ 7 * 10⁻⁶`),
   `bootstrap_modReduce_error_le` (`r = 2, δ₀ = 10⁻⁶, ε_c2s = ε_eval = 10⁻⁴`: total `EvalMod`
   error `≤ 5 * 10⁻³`), and an asymmetric `3 × 3` `diagMatVec` witness checking the cyclic
   `M j (j + k)` indexing convention.
-/

namespace CslibFrontierTests.Crypto.CKKSBootstrapping

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

private def witnessS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
private def witnessA : Negacyclic (ZMod 4096) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]

/-- Constant integer polynomials `diag₀ = 1` and `diag₁ = 2` encoding the `2 × 2` circulant matrix
`![![1, 2], ![2, 1]]` over `Fin 2`. -/
private def witnessDiagPt : Fin (2 ^ 2 / 2) → Negacyclic ℤ (2 ^ 2)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

private def witnessM : Matrix (Fin (2 ^ 2 / 2)) (Fin (2 ^ 2 / 2)) ℂ :=
  Matrix.of ![![1, 2], ![2, 1]]

private def witnessRotPow : Fin (2 ^ 2 / 2) → KeySwitchKey (2 ^ 2) 4096 12 := fun k =>
  ⟨fun j =>
    let s' := castPoly (q := 4096) witnessS
    ⟨witnessA, witnessA * s' +
      (2 ^ (j.val * 1) : ZMod 4096) • galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s' +
      castPoly (q := 4096) witnessE⟩⟩

/-- Concrete `d = 4` (`m = 2`, 2 complex slots) homomorphic `diagLinear` witness applying the
circulant matrix `![![1, 2], ![2, 1]]` on an encrypted CKKS ciphertext in a no-wrap regime
(`q = 4096`, `b = 1`, `ℓ = 12`, `B_ksk = 1`, row-`ℓ₁` error bound `≤ 588 < 2048 = q / 2`). -/
theorem witness_diagLinear_d4 :
    let hd := pow_ne_zero 2 two_ne_zero
    let msg : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![2, 1, 0, 0]
    let ct := encrypt (castPoly (q := 4096) witnessS) witnessA msg witnessE
    ∃ msg_out err_out : Negacyclic ℤ (2 ^ 2),
      (diagLinear 1 witnessRotPow witnessDiagPt ct).phase (castPoly (q := 4096) witnessS) =
        castPoly (q := 4096) (msg_out + err_out) ∧
      embedInt hd msg_out = witnessM.mulVec (embedInt hd msg) ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖embedInt hd err_out j‖ ≤ 3 * (4 + 4 * 12 * 4 * 1 * 1) ∧
          (3 * (4 + 4 * 12 * 4 * 1 * 1) : ℝ) < (4096 : ℝ) / 2 := by
  dsimp only
  have he_bd : ∀ i : Fin (2 ^ 2), |witnessE.coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hrk : ∀ k : Fin (2 ^ 2 / 2),
      IsKSK 1 (castPoly (q := 4096) witnessS)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := 4096) witnessS))
        (witnessRotPow k) (fun _ => witnessE) := fun k j => by
    simp only [witnessRotPow, Ciphertext.phase]
    ring
  have hM : ∀ j k : Fin (2 ^ 2 / 2),
      embedInt (pow_ne_zero 2 two_ne_zero) (witnessDiagPt k) j = witnessM j (j + k) := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [witnessDiagPt, witnessM, map_ofNat]
  have hBerr : ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) witnessE j‖ ≤ (4 : ℝ) := fun j => by
    have h := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) witnessE (B := 1)
      (fun i => by exact_mod_cast he_bd i) j
    norm_num at h ⊢
    exact h
  obtain ⟨hph, hemb, herr⟩ := diagLinear_phase_and_error_le (m := 2) (q := 4096)
    1 12 1 (by decide) (castPoly (q := 4096) witnessS) witnessRotPow (fun _ _ => witnessE) hrk
    (fun _ _ i => he_bd i) witnessDiagPt witnessM hM
    (encrypt (castPoly (q := 4096) witnessS) witnessA (Negacyclic.ofCoeffs ![2, 1, 0, 0])
      witnessE) (Negacyclic.ofCoeffs ![2, 1, 0, 0]) witnessE
    (phase_encrypt _ _ _ _) hBerr
  refine ⟨_, _, hph, hemb, fun j => ⟨(herr j).trans ?_, by norm_num⟩⟩
  have hrow : ∑ i : Fin (2 ^ 2 / 2), ‖witnessM j i‖ = (3 : ℝ) := by
    change ∑ i : Fin 2, ‖witnessM j i‖ = 3
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [witnessM] <;> norm_num
  rw [hrow]
  norm_num

/-- Concrete numeric bounds for CKKS homomorphic-sine modular reduction (`q = 1000, k = 3, |m| ≤ 1`)
and `EvalMod` error (`r = 2, δ₀ = 10⁻⁶, ε_c2s = ε_eval = 10⁻⁴`) plus an asymmetric `3 × 3`
`diagMatVec` witness checking the cyclic `M j (j + k)` indexing convention. -/
theorem witness_ckks_bootstrap_numeric :
    (∀ m : ℝ, |m| ≤ 1 → |scaledSin 1000 (m + (3 : ℤ) * 1000) - m| ≤ 7 / 10 ^ 6) ∧
    (∀ (m x_c2s y₀ : ℝ) (out_eval : ℂ),
      |m| ≤ 1 →
      |x_c2s - (m + (3 : ℤ) * 1000)| ≤ 1 / 10 ^ 4 →
      |y₀ - Real.cos ((2 * Real.pi * x_c2s / 1000 - Real.pi / 2) / 2 ^ 2)| ≤ 1 / 10 ^ 6 →
      ‖out_eval - (((1000 / (2 * Real.pi)) * doubleAngleStep^[2] y₀ : ℝ) : ℂ)‖ ≤ 1 / 10 ^ 4 →
      ‖out_eval - (m : ℂ)‖ ≤ 5 / 10 ^ 3) ∧
    (let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 2, 3], ![4, 5, 6], ![7, 8, 0]]
     let v : Fin 3 → ℂ := ![1, -1, 2]
     M.mulVec v = diagMatVec M v ∧ diagMatVec M v = ![5, 11, -1]) := by
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lo : 3 < Real.pi := Real.pi_gt_three
  have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hterm1 : 2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2) ≤ 7 / 10 ^ 6 := by
    norm_num at hpi_sq ⊢
    linarith
  refine ⟨fun m hm => ?_, fun m x_c2s y₀ out_eval hm hc2s hy heval => ?_, ?_⟩
  · have happrox := scaled_sine_mod_approx_le (by norm_num : (1000 : ℝ) ≠ 0)
      (m + (3 : ℤ) * 1000) 3
    rw [show m + ((3 : ℤ) : ℝ) * 1000 - ((3 : ℤ) : ℝ) * 1000 = m by ring] at happrox
    have hpow : |m| ^ 3 ≤ 1 :=
      (pow_le_pow_left₀ (abs_nonneg m) hm 3).trans_eq (by norm_num)
    calc |scaledSin 1000 (m + (3 : ℤ) * 1000) - m|
        ≤ (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * |m| ^ 3 := happrox
      _ ≤ (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 7 / 10 ^ 6 := by linarith
  · have hcomb := bootstrap_modReduce_error_le (q := 1000) (m := m) (ε := 1)
      (x := m + (3 : ℤ) * 1000) (x_c2s := x_c2s) (ε_c2s := 1 / 10 ^ 4)
      (y₀ := y₀) (δ₀ := 1 / 10 ^ 6) (ε_eval := 1 / 10 ^ 4)
      (k := 3) (r := 2) (out_eval := out_eval)
      (by norm_num) rfl hm hc2s hy (fun _ => by norm_num) heval
    have hdiv : 1000 / (2 * Real.pi) ≤ 1000 / 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at hterm1 hdiv ⊢
    linarith
  · refine ⟨diagMatVec_eq_mulVec _ _, ?_⟩
    rw [← diagMatVec_eq_mulVec]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

end CslibFrontierTests.Crypto.CKKSBootstrapping
