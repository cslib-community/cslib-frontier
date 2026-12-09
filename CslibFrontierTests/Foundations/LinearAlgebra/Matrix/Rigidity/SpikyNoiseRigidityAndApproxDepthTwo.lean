/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyNoiseRigidityAndApproxDepthTwo
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Spiky-Noise Matrix Rigidity and Approximate Depth-Two Lower Bounds

Concrete non-vacuity finite witnesses for the public definitions and theorems in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyNoiseRigidityAndApproxDepthTwo`.
-/

namespace CslibFrontierTests.SpikyNoiseRigidityAndApproxDepthTwo

open Finset Matrix

/-- Public module anchor avoiding `linter.privateModule` while keeping ordinary `import` visibility
checks on all library declarations. -/
public theorem moduleAnchor : True := trivial

private theorem sylvesterHadamard_conjTranspose_mul {K : Type*} [RCLike K] (k : ℕ) :
    (sylvesterHadamard K k).conjTranspose * sylvesterHadamard K k = ((2 ^ k : ℕ) : K) • 1 := by
  have h := (isHadamard_sylvesterHadamard K k).conjTranspose_mul
  simpa only [Fintype.card_fin] using h

private theorem sylvesterHadamard_norm_eq_one {K : Type*} [RCLike K] (k : ℕ)
    (i j : Fin (2 ^ k)) : ‖sylvesterHadamard K k i j‖ = 1 := by
  rcases sylvesterHadamard_apply_eq_one_or_neg_one K k i j with h | h <;> rw [h] <;> simp

-- 1. Concrete `4 × 4` Sylvester–Hadamard witness for `unitaryFlat_spikeFree_rect_bound`:
--    no rank-`≤ 1` matrix can `1/2`-approximate all `16` entries (`12 > 4`).
example :
    ¬ ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      L.rank ≤ 1 ∧ ∀ i j : Fin 4, ‖sylvesterHadamard ℝ 2 i j - L i j‖ ≤ (1 / 2 : ℝ) := by
  rintro ⟨L, hrk, hclean⟩
  have h := unitaryFlat_spikeFree_rect_bound (K := ℝ) (N := 4) (r := 1) (θ := 1 / 2)
    (sylvesterHadamard_conjTranspose_mul 2) (sylvesterHadamard_norm_eq_one 2) hrk
    univ univ (fun i _ j _ => hclean i j)
  simp only [card_univ, Fintype.card_fin] at h
  norm_num at h

-- 2. Concrete `4 × 4` witnesses for `unitaryFlat_spikyApproxRigidity_ge`,
--    `spikyApproxRigidity_le`, and `exists_spikyApproxRigidity_eq` over `ℝ` and `ℂ`.
example :
    (2 : ℝ) ≤ (spikyApproxRigidity (sylvesterHadamard ℝ 2) 1 0 : ℝ) ∧
      spikyApproxRigidity (sylvesterHadamard ℂ 2) 0 (1 / 2) = 16 ∧
      spikyApproxRigidity (sylvesterHadamard ℝ 2) 4 0 = 0 ∧
      1 ≤ spikyApproxRigidity (sylvesterHadamard ℝ 2) 2 (1 / 2) := by
  have h1 := unitaryFlat_spikyApproxRigidity_ge (K := ℝ) (N := 4) (r := 1) (θ := 0)
    le_rfl (by norm_num) (sylvesterHadamard_conjTranspose_mul 2)
    (sylvesterHadamard_norm_eq_one 2) (by norm_num)
  have h0 := unitaryFlat_spikyApproxRigidity_ge (K := ℂ) (N := 4) (r := 0) (θ := 1 / 2)
    (by norm_num) (by norm_num) (sylvesterHadamard_conjTranspose_mul 2)
    (sylvesterHadamard_norm_eq_one 2) (by norm_num)
  have hub : spikyApproxRigidity (sylvesterHadamard ℝ 2) 4 0 = 0 := by
    have hrk : (sylvesterHadamard ℝ 2).rank ≤ 4 :=
      (sylvesterHadamard ℝ 2).rank_le_card_height.trans (by simp)
    have hle := spikyApproxRigidity_le (A := sylvesterHadamard ℝ 2) (θ := 0) hrk
    have herr : spikyApproxErrorCount (sylvesterHadamard ℝ 2) (sylvesterHadamard ℝ 2) 0 = 0 := by
      simp [spikyApproxErrorCount]
    omega
  have hatt : 1 ≤ spikyApproxRigidity (sylvesterHadamard ℝ 2) 2 (1 / 2) := by
    by_contra hlt
    obtain ⟨L, hrk, herr⟩ := exists_spikyApproxRigidity_eq (sylvesterHadamard ℝ 2) 2 (1 / 2)
    have herr0 : spikyApproxErrorCount (sylvesterHadamard ℝ 2) L (1 / 2) = 0 := by omega
    have hclean : ∀ i ∈ (univ : Finset (Fin 4)), ∀ j ∈ (univ : Finset (Fin 4)),
        ‖sylvesterHadamard ℝ 2 i j - L i j‖ ≤ (1 / 2 : ℝ) := by
      intro i _ j _
      by_contra hgt
      open scoped Classical in
      have hmem : (i, j) ∈ univ.filter
          (fun p : Fin 4 × Fin 4 => (1 / 2 : ℝ) < ‖sylvesterHadamard ℝ 2 p.1 p.2 - L p.1 p.2‖) :=
        mem_filter.mpr ⟨mem_univ _, not_le.mp hgt⟩
      open scoped Classical in
      have hpos : 0 < spikyApproxErrorCount (sylvesterHadamard ℝ 2) L (1 / 2) :=
        card_pos.mpr ⟨(i, j), hmem⟩
      omega
    have hrect := unitaryFlat_spikeFree_rect_bound (K := ℝ) (N := 4) (r := 2) (θ := 1 / 2)
      (sylvesterHadamard_conjTranspose_mul 2) (sylvesterHadamard_norm_eq_one 2) hrk univ univ hclean
    simp only [card_univ, Fintype.card_fin] at hrect
    norm_num at hrect
  refine ⟨?_, h0.2 rfl, hub, hatt⟩
  have h1' := h1.1
  norm_num at h1'
  exact_mod_cast h1'

-- 3. Nontrivial `32 × 32` (`sylvesterHadamard ℂ 5`, `r = 1`, `θ = 0`, `k = 6`) witness for
--    `unitaryFlat_spikyApproxRigidity_kovariSosTuran`: `(32^2 - 5 * 32)^6 = 864^6 > 5 * 32^11`,
--    forcing `1 ≤ spikyApproxRigidity (sylvesterHadamard ℂ 5) 1 0` directly from the KST bound.
example : 1 ≤ spikyApproxRigidity (sylvesterHadamard ℂ 5) 1 0 := by
  by_contra hlt
  have hs0 : spikyApproxRigidity (sylvesterHadamard ℂ 5) 1 0 = 0 := by omega
  have h := unitaryFlat_spikyApproxRigidity_kovariSosTuran (K := ℂ) (N := 32) (r := 1) (θ := 0)
    le_rfl (by norm_num) (sylvesterHadamard_conjTranspose_mul 5) (sylvesterHadamard_norm_eq_one 5)
  have hfl : ⌊Real.sqrt (((1 : ℕ) : ℝ) * ((32 : ℕ) : ℝ) / (1 - (0 : ℝ) ^ 2))⌋₊ = 5 := by
    have harg : ((1 : ℕ) : ℝ) * ((32 : ℕ) : ℝ) / (1 - (0 : ℝ) ^ 2) = 32 := by norm_num
    rw [harg]
    have hge : 5 ≤ ⌊Real.sqrt 32⌋₊ :=
      Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num))
    have hlt6 : ⌊Real.sqrt 32⌋₊ < 6 := by
      rw [Nat.floor_lt (Real.sqrt_nonneg _)]
      calc Real.sqrt 32 < Real.sqrt (6 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 6 := Real.sqrt_sq (by norm_num)
    omega
  dsimp only at h
  rw [hfl, hs0] at h
  norm_num at h

-- 4. Concrete `4 × 4` Cauchy witness for `cauchyNoiseMargin`, `cauchyAddOne`, and
--    `cauchyAddOne_spikyApproxRigidity_ge` (strictly positive lower bounds `2` and `1` at `θ > 0`).
example :
    cauchyNoiseMargin 4 1 = 1 / 16384 ∧
      cauchyAddOne ℝ 4 0 0 = 1 ∧
      2 ≤ spikyApproxRigidity (cauchyAddOne ℝ 4) 2 (cauchyNoiseMargin 4 2 / 2) ∧
      (1 : ℝ) ≤
        (spikyApproxRigidity (cauchyAddOne ℂ 4) 2 (cauchyNoiseMargin 4 2 / 2) : ℝ) := by
  have hm1 : cauchyNoiseMargin 4 1 = 1 / 16384 := by
    rw [cauchyNoiseMargin, prod_range_one]
    norm_num
  have hc00 : cauchyAddOne ℝ 4 0 0 = 1 := by
    simp [cauchyAddOne_apply]
  have hm2_pos : 0 < cauchyNoiseMargin 4 2 := by
    rw [cauchyNoiseMargin, prod_range_succ, prod_range_one]
    norm_num
  have hR := cauchyAddOne_spikyApproxRigidity_ge (K := ℝ) (N := 4) (r := 2) (by decide)
    (θ := cauchyNoiseMargin 4 2 / 2) (by linarith) (by linarith)
  have hC := cauchyAddOne_spikyApproxRigidity_ge (K := ℂ) (N := 4) (r := 2) (by decide)
    (θ := cauchyNoiseMargin 4 2 / 2) (by linarith) (by linarith)
  have hpart1 : 2 ≤ spikyApproxRigidity (cauchyAddOne ℝ 4) 2 (cauchyNoiseMargin 4 2 / 2) :=
    hR.1 (by decide)
  have hpart2 := hC.2 (by decide) (by decide) (by decide)
  push_cast at hpart2
  have hlog : (4 : ℝ) ^ 2 / (8 * (2 : ℝ)) * (Real.log ((4 : ℝ) / (2 : ℝ)) / Real.log 2) = 1 := by
    have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    norm_num [hne]
  rw [hlog] at hpart2
  exact ⟨hm1, hc00, hpart1, hpart2⟩

-- 5. Concrete strictly-positive-`θ` (`θ = 1 / 2`) witnesses for
--    `approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity` and
--    `approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity` on `sylvesterHadamard ℝ 2`,
--    where `A * B = (1 / 2) • H ≠ H` is a genuinely inexact `1 / 2`-approximation.
example :
    let H := sylvesterHadamard ℝ 2
    let A : Matrix (Fin 4) (Fin 4) ℝ := H
    let B : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • 1
    let S : Matrix (Fin 4) (Fin 4) ℝ := 0
    2 * Real.sqrt 2 * Real.log 2 ≤ ((diffCount A 0 + diffCount B 0 : ℕ) : ℝ) ∧
      min (1 / 2 : ℝ) (2 * Real.log 2) ≤
        ((diffCount S 0 + diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
  intro H A B S
  have hrig1 : (2 : ℝ) ≤ (spikyApproxRigidity H 1 (1 / 2) : ℝ) := by
    have h := (unitaryFlat_spikyApproxRigidity_ge (K := ℝ) (N := 4) (r := 1) (θ := 1 / 2)
      (by norm_num) (by norm_num) (sylvesterHadamard_conjTranspose_mul 2)
      (sylvesterHadamard_norm_eq_one 2) (by norm_num)).1
    have hgt : (1 : ℝ) < (spikyApproxRigidity H 1 (1 / 2) : ℝ) := by linarith
    have hnat : 1 < spikyApproxRigidity H 1 (1 / 2) := by exact_mod_cast hgt
    exact_mod_cast (show 2 ≤ spikyApproxRigidity H 1 (1 / 2) by omega)
  have happrox (i j : Fin 4) : ‖H i j - (A * B) i j‖ ≤ (1 / 2 : ℝ) := by
    have hab : (A * B) i j = (1 / 2 : ℝ) * H i j := by
      simp [A, B, mul_comm]
    rw [hab, show H i j - (1 / 2 : ℝ) * H i j = (1 / 2 : ℝ) * H i j by ring,
      norm_mul, sylvesterHadamard_norm_eq_one 2 i j]
    norm_num
  have hfac := approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity (K := ℝ)
    (N := 4) (M := 4) (r₀ := 1) (r₁ := 2) le_rfl (C₀ := 2) (θ := 1 / 2) H A B happrox
    (fun r hr => by
      have : r = 1 := by rw [mem_Ico] at hr; omega
      subst this
      simpa using hrig1)
  have hskip := approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity (K := ℝ)
    (N := 4) (M := 4) (r₀ := 1) (r₁ := 2) le_rfl (by decide) (C₀ := 2) (θ := 1 / 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) H S A B
    (fun i j => by simpa [S] using happrox i j)
    (fun r hr => by
      have : r = 1 := by rw [mem_Ico] at hr; omega
      subst this
      simpa using hrig1)
  refine ⟨by simpa using hfac, ?_⟩
  have hsqrt : (2 : ℝ) * Real.sqrt (1 - 1 / 2) * Real.sqrt 2 = 2 := by
    rw [mul_assoc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have h1 : (1 / 2 : ℝ) * 2 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h1, h2, hsqrt] at hskip
  exact hskip

-- 6. Concrete non-vacuous `256 × 256` witness for `unitaryFlat_approx_depthTwo_wires_ge`
--    at both `θ = 0` (`128 * Real.log 4 > 0`) and strictly positive `θ = 3 / 5`
--    (`(512 / 5) * Real.log 2 > 0` on a genuinely inexact `(2 / 5) • H` approximation).
example :
    let H := sylvesterHadamard ℝ 8
    let A : Matrix (Fin 256) (Fin 256) ℝ := H
    let B₀ : Matrix (Fin 256) (Fin 256) ℝ := 1
    let B₁ : Matrix (Fin 256) (Fin 256) ℝ := (2 / 5 : ℝ) • 1
    let S : Matrix (Fin 256) (Fin 256) ℝ := 0
    (128 : ℝ) * Real.log 4 ≤ ((diffCount S 0 + diffCount A 0 + diffCount B₀ 0 : ℕ) : ℝ) ∧
      (512 / 5 : ℝ) * Real.log 2 ≤ ((diffCount S 0 + diffCount A 0 + diffCount B₁ 0 : ℕ) : ℝ) := by
  intro H A B₀ B₁ S
  have hlog2 : Real.log 2 ≤ 1 := by
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_log (by norm_num) hexp).trans_eq (Real.log_exp 1)
  have hlog256 : Real.log (256 : ℝ) ≤ 8 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith
  have hmax : max 1 (Real.log (256 : ℝ)) ≤ 8 := max_le (by norm_num) hlog256
  refine ⟨?_, ?_⟩
  · have h := unitaryFlat_approx_depthTwo_wires_ge (K := ℝ) (N := 256) (M := 256)
      (θ := 0) le_rfl (by norm_num) (H := H) (S := S)
      (sylvesterHadamard_conjTranspose_mul 8) (sylvesterHadamard_norm_eq_one 8) A B₀
      (fun i j => by simp [A, B₀, S])
    have hdiv : (4 : ℝ) ≤ (1 - (0 : ℝ) ^ 2) * (256 : ℝ) / (8 * max 1 (Real.log (256 : ℝ))) := by
      have hpos : 0 < 8 * max 1 (Real.log (256 : ℝ)) := by positivity
      rw [le_div_iff₀ hpos]
      linarith
    have hfl : 4 ≤ ⌊(1 - (0 : ℝ) ^ 2) * (256 : ℝ) / (8 * max 1 (Real.log (256 : ℝ)))⌋₊ :=
      Nat.le_floor hdiv
    have hlog_le : Real.log 4 ≤
        Real.log ((⌊(1 - (0 : ℝ) ^ 2) * (256 : ℝ) / (8 * max 1 (Real.log (256 : ℝ)))⌋₊ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hfl)
    have hsimp : (1 / 2 : ℝ) * Real.sqrt (1 - (0 : ℝ) ^ 2) * ((256 : ℕ) : ℝ) = 128 := by norm_num
    rw [hsimp] at h
    have hcast : ((256 : ℕ) : ℝ) = 256 := by norm_num
    rw [hcast] at h
    exact (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans h
  · have happrox (i j : Fin 256) : ‖H i j - (A * B₁ + S) i j‖ ≤ (3 / 5 : ℝ) := by
      have hab : (A * B₁ + S) i j = (2 / 5 : ℝ) * H i j := by
        simp [A, B₁, S, mul_comm]
      rw [hab, show H i j - (2 / 5 : ℝ) * H i j = (3 / 5 : ℝ) * H i j by ring,
        norm_mul, sylvesterHadamard_norm_eq_one 8 i j]
      norm_num
    have h := unitaryFlat_approx_depthTwo_wires_ge (K := ℝ) (N := 256) (M := 256)
      (θ := 3 / 5) (by norm_num) (by norm_num) (H := H) (S := S)
      (sylvesterHadamard_conjTranspose_mul 8) (sylvesterHadamard_norm_eq_one 8) A B₁ happrox
    have hdiv : (2 : ℝ) ≤ (1 - (3 / 5 : ℝ) ^ 2) * (256 : ℝ) / (8 * max 1 (Real.log (256 : ℝ))) := by
      have hpos : 0 < 8 * max 1 (Real.log (256 : ℝ)) := by positivity
      rw [le_div_iff₀ hpos]
      linarith
    have hfl : 2 ≤ ⌊(1 - (3 / 5 : ℝ) ^ 2) * (256 : ℝ) / (8 * max 1 (Real.log (256 : ℝ)))⌋₊ :=
      Nat.le_floor hdiv
    have hlog_le : Real.log 2 ≤
        Real.log ((⌊(1 - (3 / 5 : ℝ) ^ 2) * (256 : ℝ) /
          (8 * max 1 (Real.log (256 : ℝ)))⌋₊ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hfl)
    have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsimp : (1 / 2 : ℝ) * Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) * ((256 : ℕ) : ℝ) = 512 / 5 := by
      rw [hsqrt]
      norm_num
    rw [hsimp] at h
    have hcast : ((256 : ℕ) : ℝ) = 256 := by norm_num
    rw [hcast] at h
    exact (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans h

end CslibFrontierTests.SpikyNoiseRigidityAndApproxDepthTwo
