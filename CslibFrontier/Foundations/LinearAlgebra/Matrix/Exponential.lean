/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import CslibFrontier.Foundations.Analysis.Normed.Ring.PowSub
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Matrix Exponential, `L²` Operator Norm, and the Lie–Trotter Product Formula

Unitary invariance and eigenvalue characterizations of the `L²` operator norm on complex matrices,
spectral diagonalization and positive semidefiniteness of `NormedSpace.exp` for Hermitian matrices,
and the Lie–Trotter matrix product formula
[Forrester and Thompson, equation (2.8)][ForresterThompson2014].

## Main results

* `Matrix.l2_opNorm_unitary_mul`, `Matrix.l2_opNorm_unitary_conj`: unitary multiplication and
  conjugation preserve the `L2Operator` norm.
* `Matrix.IsHermitian.l2_opNorm_le_iff`, `Matrix.PosSemidef.exists_eigenvalue_eq_l2_opNorm`:
  spectral-radius bound for Hermitian matrices and eigenvalue attainment for positive semidefinite
  matrices.
* `Matrix.IsHermitian.exp_eq_conj_diagonal`, `Matrix.IsHermitian.posSemidef_exp`: spectral formula
  and positive semidefiniteness of `NormedSpace.exp H` for Hermitian `H`.
* `Matrix.exp_half_smul_mul_self`, `Matrix.exp_neg_mul_exp`, `Matrix.reindex_exp`: halving,
  inversion, and index-transport identities for `NormedSpace.exp`.
* `Matrix.tendsto_lieTrotter`: the Lie–Trotter matrix product formula
  `(exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m → exp (A + B)` as `m → ∞`
  [ForresterThompson2014, Section 2.2, equation (2.8)].

## References

* [P. J. Forrester, C. J. Thompson, *The Golden–Thompson inequality — historical aspects and
  random matrix applications*][ForresterThompson2014]
-/

public section

namespace Matrix

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Unitary invariance and spectral characterization of the `L²` operator norm -/

/-- Left multiplication by a unitary matrix preserves the `L2Operator` norm. -/
theorem l2_opNorm_unitary_mul (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖(U : Matrix ι ι ℂ) * A‖ = ‖A‖ := by
  have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hsq : ‖(U : Matrix ι ι ℂ) * A‖ * ‖(U : Matrix ι ι ℂ) * A‖ = ‖A‖ * ‖A‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ, hUU,
      Matrix.one_mul]
  nlinarith [norm_nonneg ((U : Matrix ι ι ℂ) * A), norm_nonneg A]

/-- Conjugation by a unitary matrix preserves the `L2Operator` norm. -/
theorem l2_opNorm_unitary_conj (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖(U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ‖ = ‖A‖ := by
  calc ‖(U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ‖
      = ‖((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)ᴴ‖ := (l2_opNorm_conjTranspose _).symm
    _ = ‖Aᴴ * (U : Matrix ι ι ℂ)ᴴ‖ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          l2_opNorm_unitary_mul U]
    _ = ‖(U : Matrix ι ι ℂ) * A‖ := by
        rw [← l2_opNorm_conjTranspose ((U : Matrix ι ι ℂ) * A), conjTranspose_mul]
    _ = ‖A‖ := l2_opNorm_unitary_mul U A

/-- For a Hermitian matrix `H` and `c ≥ 0`, `‖H‖ ≤ c` iff every eigenvalue satisfies
`|hH.eigenvalues i| ≤ c`. -/
theorem IsHermitian.l2_opNorm_le_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖H‖ ≤ c ↔ ∀ i, |hH.eigenvalues i| ≤ c := by
  have hspec : H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (hH.eigenvalues i : ℂ)) * (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hH.spectral_theorem
  have hnorm : ‖H‖ = ‖diagonal (fun i => (hH.eigenvalues i : ℂ))‖ := by
    conv_lhs => rw [hspec]
    exact l2_opNorm_unitary_conj hH.eigenvectorUnitary _
  rw [hnorm, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  simp [Complex.norm_real, Real.norm_eq_abs]

/-- For a positive semidefinite matrix `P` on a nonempty index type, `‖P‖` is attained by an
eigenvalue of `P`. -/
theorem PosSemidef.exists_eigenvalue_eq_l2_opNorm [Nonempty ι] {P : Matrix ι ι ℂ}
    (hP : P.PosSemidef) :
    ∃ i : ι, hP.isHermitian.eigenvalues i = ‖P‖ := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty hP.isHermitian.eigenvalues
  refine ⟨i, le_antisymm ?_ ?_⟩
  · exact (le_abs_self _).trans ((hP.isHermitian.l2_opNorm_le_iff (norm_nonneg P)).mp le_rfl i)
  · refine (hP.isHermitian.l2_opNorm_le_iff (hP.eigenvalues_nonneg i)).mpr fun j => ?_
    rw [abs_of_nonneg (hP.eigenvalues_nonneg j), ← hi]
    exact le_sup' hP.isHermitian.eigenvalues (mem_univ j)

/-! ### Spectral exponential and algebraic identities -/

/-- Matrix exponential of a Hermitian matrix via unitary diagonalization. -/
theorem IsHermitian.exp_eq_conj_diagonal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp H =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let u : (Matrix ι ι ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal fun i => (hH.eigenvalues i : ℂ)
  have hspec : H = (u : Matrix ι ι ℂ) * D * ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    simpa [u, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hH.spectral_theorem
  have hdiag : NormedSpace.exp D = diagonal fun i => (Real.exp (hH.eigenvalues i) : ℂ) := by
    rw [Matrix.exp_diagonal]
    exact congrArg diagonal (funext fun i => by
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp])
  calc NormedSpace.exp H
      = (u : Matrix ι ι ℂ) * NormedSpace.exp D * ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
        conv_lhs => rw [hspec]
        exact Matrix.exp_units_conj u D
    _ = _ := by simp [u, hdiag, star_eq_conjTranspose]

/-- The matrix exponential of a Hermitian matrix is positive semidefinite. -/
theorem IsHermitian.posSemidef_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp H).PosSemidef := by
  rw [hH.exp_eq_conj_diagonal]
  refine (posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same _
  exact Complex.zero_le_real.mpr (Real.exp_pos _).le

/-- Halving-and-squaring identity `exp ((r / 2) • H) * exp ((r / 2) • H) = exp (r • H)`. -/
theorem exp_half_smul_mul_self (r : ℝ) (H : Matrix ι ι ℂ) :
    NormedSpace.exp ((r / 2) • H) * NormedSpace.exp ((r / 2) • H) = NormedSpace.exp (r • H) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]

/-- Multiplicative inverse identity `exp (-X) * exp X = 1`. -/
theorem exp_neg_mul_exp (X : Matrix ι ι ℂ) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

/-- Reindexing a square complex matrix commutes with `NormedSpace.exp`. -/
theorem reindex_exp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    reindex e e (NormedSpace.exp M) = NormedSpace.exp (reindex e e M) := by
  let F := reindexStarAlgEquiv ℂ ℂ e
  have hcont : Continuous (F : Matrix ι ι ℂ → Matrix κ κ ℂ) :=
    F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hs := ((NormedSpace.expSeries_summable' (𝕂 := ℂ) M).hasSum.map F hcont)
  have heq : (⇑F ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹) • M ^ n) =
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • F M ^ n := by
    ext n; simp [Function.comp_apply, map_smul, map_pow]
  rw [heq] at hs
  change F (NormedSpace.exp M) = NormedSpace.exp (F M)
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ, ← hs.tsum_eq]

/-! ### Lie–Trotter matrix product formula -/

private theorem l2_opNorm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hx : toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 : Matrix ι ι ℂ) x = x := by ext i; simp
  rw [hx, one_mul]

private theorem l2_opNorm_exp_le (W : Matrix ι ι ℂ) :
    ‖NormedSpace.exp W‖ ≤ Real.exp ‖W‖ := by
  have hpow (n : ℕ) : ‖W ^ n‖ ≤ ‖W‖ ^ n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using l2_opNorm_one_le (ι := ι)
    · exact norm_pow_le' W hn
  have hsumm := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) W
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm hsumm).trans
    ((Summable.tsum_le_tsum (fun n => ?_) hsumm (Real.summable_pow_div_factorial ‖W‖)).trans_eq ?_)
  · simp only [norm_smul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm (‖W‖ ^ n)]
    gcongr
    exact hpow n
  · exact tsum_congr fun n => by rw [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Second-order exponential remainder bound under a norm bound `‖X‖ ≤ b ≤ B`. -/
private theorem l2_opNorm_exp_sub_one_sub_le_of_le {X : Matrix ι ι ℂ} {b B : ℝ}
    (hX : ‖X‖ ≤ b) (hbB : b ≤ B) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ b ^ 2 * Real.exp B := by
  have hsum : HasSum (fun n : ℕ => (((n.factorial : ℝ)⁻¹ : ℂ) • X ^ n)) (NormedSpace.exp X) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    convert (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).hasSum using 1
  rw [← hasSum_nat_add_iff' (k := 2)] at hsum
  have hsplit : (∑ i ∈ range 2, (((i.factorial : ℝ)⁻¹ : ℂ) • X ^ i)) = 1 + X := by
    simp [sum_range_succ]
  rw [hsplit] at hsum
  have hterm (k : ℕ) :
      ‖(((Nat.factorial (k + 2) : ℝ)⁻¹ : ℂ) • X ^ (k + 2))‖ ≤
        ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2))
    calc ‖((((k + 2).factorial : ℝ)⁻¹ : ℂ) • X ^ (k + 2))‖
        = ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2)‖ := by simp [norm_smul, norm_inv]
      _ ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) := by
          gcongr; exact norm_pow_le' X (Nat.succ_pos _)
      _ = ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by rw [pow_add, div_eq_mul_inv]; ring
  have hmaj := (Real.summable_pow_div_factorial ‖X‖).mul_left (‖X‖ ^ 2)
  have hns : Summable fun k : ℕ => ‖((((k + 2).factorial : ℝ)⁻¹ : ℂ) • X ^ (k + 2))‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  have hle := norm_tsum_le_tsum_norm hns
  rw [hsum.tsum_eq] at hle
  have hraw : ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ :=
    hle.trans <| (hns.tsum_le_tsum hterm hmaj).trans_eq <| by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      exact congrArg (‖X‖ ^ 2 * ·)
        (tsum_congr fun k => by rw [smul_eq_mul, div_eq_mul_inv, mul_comm])
  have hb : 0 ≤ b := (norm_nonneg X).trans hX
  exact hraw.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg X) hX 2)
    (Real.exp_le_exp.mpr (hX.trans hbB)) (Real.exp_pos _).le (sq_nonneg b))

/-- Single-step Lie–Trotter error bound: for `‖Am‖, ‖Bm‖ ≤ M / m` with `1 ≤ M` and `1 ≤ m`,
`‖exp Am * exp Bm - exp (Am + Bm)‖ ≤ (2 * M + 6) * M ^ 2 * exp (2 * M) / m ^ 2`. -/
private theorem l2_opNorm_exp_mul_exp_sub_exp_add_le {Am Bm : Matrix ι ι ℂ} {M : ℝ} {m : ℕ}
    (hM : 1 ≤ M) (hm : 1 ≤ m) (hAm : ‖Am‖ ≤ M / m) (hBm : ‖Bm‖ ≤ M / m) :
    ‖NormedSpace.exp Am * NormedSpace.exp Bm - NormedSpace.exp (Am + Bm)‖ ≤
      (2 * M + 6) * M ^ 2 * Real.exp (2 * M) / m ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMm : M / m ≤ M := div_le_self (by linarith) hm1
  have hABm : ‖Am + Bm‖ ≤ 2 * M / m :=
    (norm_add_le _ _).trans ((add_le_add hAm hBm).trans_eq (by ring))
  let RX := NormedSpace.exp Am - (1 + Am)
  let RY := NormedSpace.exp Bm - (1 + Bm)
  let RZ := NormedSpace.exp (Am + Bm) - (1 + (Am + Bm))
  have hRX : ‖RX‖ ≤ (M / m) ^ 2 * Real.exp M := l2_opNorm_exp_sub_one_sub_le_of_le hAm hMm
  have hRY : ‖RY‖ ≤ (M / m) ^ 2 * Real.exp M := l2_opNorm_exp_sub_one_sub_le_of_le hBm hMm
  have hRZ : ‖RZ‖ ≤ (2 * M / m) ^ 2 * Real.exp (2 * M) :=
    l2_opNorm_exp_sub_one_sub_le_of_le hABm (div_le_self (by linarith) hm1)
  have hid : NormedSpace.exp Am * NormedSpace.exp Bm - NormedSpace.exp (Am + Bm) =
      (1 + Am) * RY + RX * NormedSpace.exp Bm + Am * Bm - RZ := by
    have hX : NormedSpace.exp Am = 1 + Am + RX := by simp [RX]
    have hY : NormedSpace.exp Bm = 1 + Bm + RY := by simp [RY]
    have hZ : NormedSpace.exp (Am + Bm) = 1 + (Am + Bm) + RZ := by simp [RZ]
    rw [hX, hY, hZ]
    noncomm_ring
  have h1Am : ‖(1 : Matrix ι ι ℂ) + Am‖ ≤ 2 * M :=
    (norm_add_le _ _).trans ((add_le_add (l2_opNorm_one_le.trans hM) (hAm.trans hMm)).trans_eq
      (two_mul M).symm)
  have h1 : ‖(1 + Am) * RY‖ ≤ 2 * M ^ 3 * Real.exp (2 * M) / m ^ 2 :=
    ((norm_mul_le _ _).trans (mul_le_mul h1Am hRY (norm_nonneg _) (by positivity))).trans <| by
      rw [show 2 * M * ((M / m) ^ 2 * Real.exp M) = 2 * M ^ 3 * Real.exp M / m ^ 2 by ring]
      gcongr; linarith
  have hY : ‖NormedSpace.exp Bm‖ ≤ Real.exp M :=
    (l2_opNorm_exp_le Bm).trans (Real.exp_le_exp.mpr (hBm.trans hMm))
  have h2 : ‖RX * NormedSpace.exp Bm‖ ≤ M ^ 2 * Real.exp (2 * M) / m ^ 2 :=
    ((norm_mul_le _ _).trans (mul_le_mul hRX hY (norm_nonneg _) (by positivity))).trans_eq <| by
      rw [mul_assoc, ← Real.exp_add, ← two_mul]; ring
  have h3 : ‖Am * Bm‖ ≤ M ^ 2 * Real.exp (2 * M) / m ^ 2 :=
    ((norm_mul_le _ _).trans (mul_le_mul hAm hBm (norm_nonneg _) (by positivity))).trans <| by
      rw [← sq, div_pow]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (sq_nonneg M) (Real.one_le_exp (by positivity))) (by positivity)
  have h4 : ‖RZ‖ ≤ 4 * M ^ 2 * Real.exp (2 * M) / m ^ 2 := hRZ.trans_eq (by ring)
  rw [hid]
  calc ‖(1 + Am) * RY + RX * NormedSpace.exp Bm + Am * Bm - RZ‖
      ≤ ‖(1 + Am) * RY‖ + ‖RX * NormedSpace.exp Bm‖ + ‖Am * Bm‖ + ‖RZ‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 2 * M ^ 3 * Real.exp (2 * M) / m ^ 2 + M ^ 2 * Real.exp (2 * M) / m ^ 2 +
          M ^ 2 * Real.exp (2 * M) / m ^ 2 + 4 * M ^ 2 * Real.exp (2 * M) / m ^ 2 := by
        linarith
    _ = (2 * M + 6) * M ^ 2 * Real.exp (2 * M) / m ^ 2 := by ring

/-- **Lie–Trotter matrix product formula**
[Forrester and Thompson, Section 2.2, equation (2.8)][ForresterThompson2014]: for any square
complex matrices `A` and `B`, `(exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m` converges to
`exp (A + B)` as `m → ∞`. -/
theorem tendsto_lieTrotter (A B : Matrix ι ι ℂ) :
    Tendsto (fun m : ℕ =>
      (NormedSpace.exp ((m : ℝ)⁻¹ • A) * NormedSpace.exp ((m : ℝ)⁻¹ • B)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let M : ℝ := ‖A‖ + ‖B‖ + 1
  have hM : 1 ≤ M := by dsimp only [M]; linarith [norm_nonneg A, norm_nonneg B]
  let Cstep : ℝ := (2 * M + 6) * M ^ 2 * Real.exp (2 * M)
  let C : ℝ := Real.exp (2 * M) * Cstep
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let Am : Matrix ι ι ℂ := (m : ℝ)⁻¹ • A
  let Bm : Matrix ι ι ℂ := (m : ℝ)⁻¹ • B
  have hscale {W : Matrix ι ι ℂ} (hW : ‖W‖ ≤ M) : ‖(m : ℝ)⁻¹ • W‖ ≤ M / m := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hW hm_pos.le
  have hAm : ‖Am‖ ≤ M / m := hscale (by dsimp only [M]; linarith [norm_nonneg B])
  have hBm : ‖Bm‖ ≤ M / m := hscale (by dsimp only [M]; linarith [norm_nonneg A])
  let X := NormedSpace.exp Am
  let Y := NormedSpace.exp Bm
  let Z := NormedSpace.exp (Am + Bm)
  let r : ℝ := Real.exp (-(2 * M / m))
  have hcontr {W : Matrix ι ι ℂ} (hW : ‖W‖ ≤ Real.exp (2 * M / m)) : ‖r • W‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)).trans_eq (by simp [← Real.exp_add])
  have hXY : ‖X * Y‖ ≤ Real.exp (2 * M / m) :=
    ((norm_mul_le _ _).trans (mul_le_mul
      ((l2_opNorm_exp_le Am).trans (Real.exp_le_exp.mpr hAm))
      ((l2_opNorm_exp_le Bm).trans (Real.exp_le_exp.mpr hBm))
      (norm_nonneg _) (Real.exp_nonneg _))).trans_eq (by rw [← Real.exp_add]; ring_nf)
  have hZ : ‖Z‖ ≤ Real.exp (2 * M / m) :=
    (l2_opNorm_exp_le _).trans (Real.exp_le_exp.mpr
      ((norm_add_le _ _).trans ((add_le_add hAm hBm).trans_eq (by ring))))
  have hpow := norm_pow_sub_pow_le_of_norm_le_one (hcontr hXY) (hcontr hZ) m
  have hr_pow : r ^ m = Real.exp (-(2 * M)) := by
    simp only [r, ← Real.exp_natCast_mul]; congr 1; field_simp [hm_pos.ne']
  rw [smul_pow, smul_pow, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (Real.exp_nonneg _) m),
    Real.norm_of_nonneg (Real.exp_nonneg _), hr_pow] at hpow
  have hZm : Z ^ m = NormedSpace.exp (A + B) := by
    simp only [Z, Am, Bm, ← smul_add, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ m,
      smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  have hstep := l2_opNorm_exp_mul_exp_sub_exp_add_le hM hm1 hAm hBm
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hbd : ‖(X * Y) ^ m - NormedSpace.exp (A + B)‖ ≤ C / m := by
    rw [← hZm]
    calc ‖(X * Y) ^ m - Z ^ m‖
        = Real.exp (2 * M) * (Real.exp (-(2 * M)) * ‖(X * Y) ^ m - Z ^ m‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (2 * M) * (m * (1 * (Cstep / m ^ 2))) :=
          (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)).trans (by gcongr)
      _ = C / m := by dsimp only [C]; field_simp [hm_pos.ne']
  have hm_gt : C / ε < m := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hm)
  rw [dist_eq_norm]
  exact hbd.trans_lt ((div_lt_iff₀ hm_pos).mpr
    (by rw [div_lt_iff₀ hε] at hm_gt; linarith))

end Matrix
