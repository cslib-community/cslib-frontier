/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the Schur stability certificates)

import CslibFrontier.Algorithms.LinearAlgebra.SchurCertificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic.Module

/-! # Tests for kernel-checked Schur stability certificates

A `module` client: every acceptance is closed by `decide +kernel`, and the real statements come
from the public soundness theorems.

* **A rotation scaled by `9/10`**, `Φ = (9/10) R` with `R` the rotation of cosine `3/5` and sine
  `4/5`. `P = 1` certifies Schur stability, and with rates both ways the spectral radius is
  exactly `9/10`: a rate certificate gives `ρ (Φ) ≤ 9/10` and an instability certificate with
  `P = -1` an eigenvalue of modulus at least `9/10`.
* **A Jordan block with eigenvalue `1`**, `!![1, 1; 0, 1]`. It has no Schur certificate at all:
  an instability certificate of rate `1` with the indefinite `P = !![0, -1; -1, 0]` shows that it
  is not Schur stable.
* **The sampled charge-pump PLL of #9896**: the impulse model of Banerjee's second-order loop of
  #9894 (`CslibFrontierTests.MarginCertificate.pll`), with the state `x = (v₁, v₂, θₑ)` of the
  voltages of `C1` and `C2` and the phase error in cycles. Between reference edges the charge
  pump is off and `ẋ = F x`; at each edge the pump delivers the charge `κ KPD T θₑ` into `C1`, so
  over one period `T = 1 / fPD` the state maps by `Φ (κ) = exp (T F) (1 + κ B)` with
  `B = (KPD T / C1) e₁ e₃ᵀ`, at the loop gain `κ K₀`. The model is stated here from the circuit
  equations; it is not derived from the netlist of #10413. `exp (T F)` is computed exactly
  (`exp_smul_F`): `F` has the simple eigenvalue `-1 / τ`, `τ = R2 C1 C2 / (C1 + C2)`, and a
  Jordan block for `0`, so `exp (T F) = E₀ + q E₁` with rational `E₀`, `E₁` and the irrational
  `q = exp (-T / τ)` (`q ≈ 0.0351`). Thus `Φ (κ)` is multi-affine in `(q, κ)`
  (`sampledMap_eq_toMatrix`), and boxes in `(q, κ)` that contain the true `q`
  (`q_mem_Icc`, `q_mem_Icc'`) are certified by their corners:
  * Schur stability at the nominal gain, with spectral radius at most `3/5`
    (`sampled_nominal`; numerically, untrusted, `ρ ≈ 0.528`);
  * Schur stability for every gain in `[0.6, 1.4] K₀`, with spectral radius at most `19/20`,
    and geometric decay with one constant even when the gain changes from period to period
    (`sampled_box`, `sampled_box_decay`; numerically `ρ ≤ 0.753`);
  * instability at `2 K₀` and at `1.6 K₀`: an eigenvalue of modulus at least `1`
    (`sampled_two`, `sampled_eight_fifths`; numerically `ρ ≈ 1.81` and `1.12`), by segment
    instability certificates in `q`.

  Gardner's limit for this loop is `K < 1.533 K₀` (F. M. Gardner, "Charge-Pump Phase-Lock
  Loops", *IEEE Trans. Commun.* COM-28(11), 1980, Eq. (18), p. 1854, evaluated in floating
  point; see #9896), between the certified `1.4` and `1.6`. The impulse model is the
  small-error linearization of #9896; the state-dependent pulse width is out of scope.

Kernel replay times are recorded in the PR description.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SchurCertificate

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra NormedSpace

/-! ### A rotation scaled by `9/10` -/

/-- `(9/10)` times the rotation of cosine `3/5` and sine `4/5`. -/
def rot : List (List ℚ) := [[(27/50 : ℚ), (-18/25 : ℚ)], [(18/25 : ℚ), (27/50 : ℚ)]]

/-- `P = 1`, with `P - Φᵀ P Φ = (19/100) 1`. -/
theorem rot_check : SchurCert.check ⟨⟨[[1], [0, 1]], [1, 1]⟩,
    ⟨[[1], [0, 1]], [(19/100 : ℚ), (19/100 : ℚ)]⟩⟩ 2 rot [[1, 0], [0, 1]] = true := by
  decide +kernel

example : ((ofLists 2 2 rot).map ((↑) : ℚ → ℝ)).IsSchurStable :=
  SchurCert.isSchurStable_of_check rot_check

/-- The rate `9/10` with `P = 1`: the residual vanishes. -/
theorem rot_rate : PolytopeSchurCert.check ⟨(9/10 : ℚ), ⟨[[1], [0, 1]], [1, 1]⟩,
    [⟨[[1], [0, 1]], [0, 0]⟩]⟩ 2 [rot] [[1, 0], [0, 1]] = true := by
  decide +kernel

/-- The instability rate `9/10` with `P = -1` and `x₀ = (1, 0)`. -/
theorem rot_instability : SchurInstabilityCert.check ⟨(9/10 : ℚ), [1, 0],
    ⟨[[1], [0, 1]], [0, 0]⟩⟩ 2 rot [[-1, 0], [0, -1]] = true := by
  decide +kernel

/-- **The spectral radius of the scaled rotation is exactly `9/10`.** -/
example : spectralRadius ℂ (((ofLists 2 2 rot).map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ)) ≤
      ENNReal.ofReal (9 / 10) ∧
    ∃ ν ∈ spectrum ℂ (((ofLists 2 2 rot).map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ)),
      9 / 10 ≤ ‖ν‖ := by
  refine ⟨?_, ?_⟩
  · simpa using PolytopeSchurCert.spectralRadius_le_of_check rot_rate
      (subset_convexHull ℝ _ ⟨rot, List.mem_singleton_self _, rfl⟩)
  · simpa using SchurInstabilityCert.exists_mem_spectrum_le_norm_of_check rot_instability

/-! ### A Jordan block -/

/-- The Jordan block of size `2` with eigenvalue `1`. -/
def jordan : List (List ℚ) := [[1, 1], [0, 1]]

/-- Rate `1`, `P = !![0, -1; -1, 0]`, `x₀ = (1, 1)`: `P - Jᵀ P J = !![0, 0; 0, 2]`. -/
theorem jordan_instability : SchurInstabilityCert.check ⟨1, [1, 1], ⟨[[1], [0, 1]], [0, 2]⟩⟩ 2
    jordan [[0, -1], [-1, 0]] = true := by
  decide +kernel

/-- **No Schur certificate exists for the Jordan block**, whatever `P` and witnesses. -/
theorem jordan_not_exists_check :
    ¬∃ (P : List (List ℚ)) (c : SchurCert), c.check 2 jordan P = true := fun ⟨_, _, h⟩ =>
  SchurInstabilityCert.not_isSchurStable_of_check jordan_instability le_rfl
    (SchurCert.isSchurStable_of_check h)

/-! ### The sampled charge-pump PLL -/

/-- The phase-detector gain `KPD = 1 mA` per cycle. -/
def KPD : ℚ := 1 / 1000
/-- The VCO gain `KVCO = 60 MHz/V`. -/
def KVCO : ℚ := 60000000
/-- The divider ratio `N = 39200`. -/
def N : ℚ := 39200
/-- `C1 = 0.145 nF`. -/
def C1 : ℚ := 145 / 10 ^ 12
/-- `C2 = 0.906 nF`. -/
def C2 : ℚ := 906 / 10 ^ 12
/-- `R2 = 47.776 kΩ`. -/
def R2 : ℚ := 47776
/-- The reference period `T = 1 / fPD = 20 µs`. -/
def T : ℚ := 1 / 50000
/-- The time constant `τ = R2 C1 C2 / (C1 + C2)` of the filter's fast mode. -/
def τ : ℚ := R2 * C1 * C2 / (C1 + C2)

/-- **The state matrix between edges**, for `x = (v₁, v₂, θₑ)`: `C1 v̇₁ = (v₂ - v₁) / R2`,
`C2 v̇₂ = (v₁ - v₂) / R2` and `θ̇ₑ = -(KVCO / N) v₁` (the divided VCO phase advances at
`KVCO v₁ / N` cycles per second, and the reference is the equilibrium). -/
def F : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-(1 / (R2 * C1)), 1 / (R2 * C1), 0; 1 / (R2 * C2), -(1 / (R2 * C2)), 0; -(KVCO / N), 0, 0]

/-- **The charge-pump impulse** at loop gain `K₀`: the charge `KPD T θₑ` raises `v₁` by
`KPD T θₑ / C1`. -/
def B : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, KPD * T / C1; 0, 0, 0; 0, 0, 0]

/-- **The sampled map** of the impulse model at the loop gain `κ K₀`:
`Φ (κ) = exp (T F) (1 + κ B)`, from just before one reference edge to just before the next. -/
noncomputable def sampledMap (κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  exp ((T : ℝ) • F.map ((↑) : ℚ → ℝ)) * (1 + κ • B.map ((↑) : ℚ → ℝ))

/-- The decay factor `q = exp (-T / τ)` of the fast filter mode over one period. -/
noncomputable def q : ℝ := Real.exp (-((T / τ : ℚ) : ℝ))

/-- The eigenvector basis of `F`: `(1, 1, 0)` and `e₃` span the Jordan block of `0`, and the
middle column is the eigenvector of `-1 / τ`. -/
def S : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 1, -(C1 / C2), 0; 0, KVCO / N * τ, 1]

/-- The inverse of `S`. -/
def Sinv : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(145/1051 : ℚ), (906/1051 : ℚ), 0; (906/1051 : ℚ), (-906/1051 : ℚ),
    0; (-26654802219/3382840562500 : ℚ), (26654802219/3382840562500 : ℚ), 1]

/-- `F` in the basis `S`: `diagonal (0, -1 / τ, 0)` plus the nilpotent `-(KVCO / N) e₃ e₁ᵀ`. -/
def J : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, -(1 / τ), 0; -(KVCO / N), 0, 0]

theorem S_mul_Sinv : S * Sinv = 1 := by
  decide +kernel

theorem F_eq : F = S * J * Sinv := by
  decide +kernel

/-- The nilpotent part of `T J`. -/
def Nil : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, 0, 0; -(T * (KVCO / N)), 0, 0]

/-- The rows of `E₀ = S diag (1, 0, 1) (1 + T Nil) S⁻¹`, the constant part of `exp (T F)`. -/
def E0rows : List (List ℚ) :=
  [[(145/1051 : ℚ), (906/1051 : ℚ), 0], [(145/1051 : ℚ), (906/1051 : ℚ), 0],
    [(-40941833469/3382840562500 : ℚ), (-62614510281/3382840562500 : ℚ), 1]]

/-- The rows of `E₁ = S diag (0, 1, 0) (1 + T Nil) S⁻¹`, the part of `exp (T F)` that decays
with `q`. -/
def E1rows : List (List ℚ) :=
  [[(906/1051 : ℚ), (-906/1051 : ℚ), 0], [(-145/1051 : ℚ), (145/1051 : ℚ), 0],
    [(26654802219/3382840562500 : ℚ), (-26654802219/3382840562500 : ℚ), 0]]

/-- The rows of `E₀ B`. -/
def E0Brows : List (List ℚ) :=
  [[0, 0, (20000/1051 : ℚ)], [0, 0, (20000/1051 : ℚ)], [0, 0, (-11294298888/6765681125 : ℚ)]]

/-- The rows of `E₁ B`. -/
def E1Brows : List (List ℚ) :=
  [[0, 0, (3624000/30479 : ℚ)], [0, 0, (-20000/1051 : ℚ)], [0, 0, (7353048888/6765681125 : ℚ)]]

theorem E0_eq : S * diagonal ![1, 0, 1] * (1 + Nil) * Sinv = ofLists 3 3 E0rows := by
  decide +kernel

theorem E1_eq : S * diagonal ![0, 1, 0] * (1 + Nil) * Sinv = ofLists 3 3 E1rows := by
  decide +kernel

theorem E0B_eq : ofLists 3 3 E0rows * B = ofLists 3 3 E0Brows := by
  decide +kernel

theorem E1B_eq : ofLists 3 3 E1rows * B = ofLists 3 3 E1Brows := by
  decide +kernel

theorem Nil_eq : (T : ℚ) • J = diagonal ![0, -(T / τ), 0] + Nil := by
  decide +kernel

/-- `Φ (q, κ) = E₀ + q E₁ + κ E₀ B + q κ E₁ B`, multi-affine in `(q, κ)`. -/
def sampledF : MultiaffineRows 2 where
  terms := [⟨[], E0rows⟩, ⟨[0], E1rows⟩, ⟨[1], E0Brows⟩, ⟨[0, 1], E1Brows⟩]

/-- The real cast of rational `3 × 3` matrices, as a ring homomorphism. -/
private noncomputable abbrev castR : Matrix (Fin 3) (Fin 3) ℚ →+* Matrix (Fin 3) (Fin 3) ℝ :=
  (Rat.castHom ℝ).mapMatrix

private theorem Sr_mul_Sinvr : castR S * castR Sinv = 1 := by
  rw [← map_mul, S_mul_Sinv, map_one]

private theorem Sr_inv : (castR S)⁻¹ = castR Sinv := inv_eq_right_inv Sr_mul_Sinvr

private theorem diag_mul_Nil : diagonal ![0, -(T / τ), 0] * Nil = 0 := by
  decide +kernel

private theorem Nil_mul_diag : Nil * diagonal ![0, -(T / τ), 0] = 0 := by
  decide +kernel

private theorem Nil_mul_Nil : Nil * Nil = 0 := by
  decide +kernel

/-- `exp` of the nilpotent part: `Nil ^ 2 = 0`, so the series stops after two terms. -/
private theorem exp_Nil : exp (castR Nil) = 1 + castR Nil := by
  have h2 : ∀ k, 2 ≤ k → castR Nil ^ k = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, sq, ← map_mul, Nil_mul_Nil, map_zero, zero_mul]
  rw [exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk =>
    by rw [h2 k (by simp at hk; omega), smul_zero]]
  simp [Finset.sum_range_succ]

/-- **The matrix exponential over one period**: `exp (T F) = E₀ + q E₁`, with
`q = exp (-T / τ)`. -/
theorem exp_smul_F : exp ((T : ℝ) • F.map ((↑) : ℚ → ℝ)) =
    (ofLists 3 3 E0rows).map ((↑) : ℚ → ℝ) + q • (ofLists 3 3 E1rows).map ((↑) : ℚ → ℝ) := by
  have hunit : IsUnit (castR S) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse Sr_mul_Sinvr)
  have hT : (T : ℝ) • F.map ((↑) : ℚ → ℝ) =
      castR S * (castR (diagonal ![0, -(T / τ), 0]) + castR Nil) * (castR S)⁻¹ := by
    rw [Sr_inv, ← map_add, ← Nil_eq, ← map_mul, ← map_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← F_eq]
    ext i j
    simp
  have hc : Commute (castR (diagonal ![0, -(T / τ), 0])) (castR Nil) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, diag_mul_Nil, Nil_mul_diag]
  have hd : castR (diagonal ![0, -(T / τ), 0]) = diagonal ![0, -((T / τ : ℚ) : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have he : (exp ![0, -((T / τ : ℚ) : ℝ), 0] : Fin 3 → ℝ) = ![1, q, 1] := by
    funext i
    fin_cases i <;> simp [Pi.coe_exp, q, ← Real.exp_eq_exp_ℝ]
  have hsplit : diagonal ![1, q, 1] =
      castR (diagonal ![1, 0, 1]) + q • castR (diagonal ![0, 1, 0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 : (ofLists 3 3 E0rows).map ((↑) : ℚ → ℝ) =
      castR S * castR (diagonal ![1, 0, 1]) * (1 + castR Nil) * castR Sinv := by
    change castR (ofLists 3 3 E0rows) = _
    rw [← E0_eq, map_mul, map_mul, map_mul, map_add, map_one]
  have h1 : (ofLists 3 3 E1rows).map ((↑) : ℚ → ℝ) =
      castR S * castR (diagonal ![0, 1, 0]) * (1 + castR Nil) * castR Sinv := by
    change castR (ofLists 3 3 E1rows) = _
    rw [← E1_eq, map_mul, map_mul, map_mul, map_add, map_one]
  rw [hT, Matrix.exp_conj _ _ hunit, Matrix.exp_add_of_commute _ _ hc, hd, exp_diagonal, he,
    exp_Nil, Sr_inv, hsplit, h0, h1]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  module

/-- **The sampled map is multi-affine** in `(q, κ)`: `Φ (κ) = sampledF (q, κ)`. -/
theorem sampledMap_eq_toMatrix (κ : ℝ) : sampledMap κ = sampledF.toMatrix 3 ![q, κ] := by
  have hB0 : (ofLists 3 3 E0rows).map ((↑) : ℚ → ℝ) * B.map ((↑) : ℚ → ℝ) =
      (ofLists 3 3 E0Brows).map ((↑) : ℚ → ℝ) := by
    rw [← Matrix.map_mul_ratCast, E0B_eq]
  have hB1 : (ofLists 3 3 E1rows).map ((↑) : ℚ → ℝ) * B.map ((↑) : ℚ → ℝ) =
      (ofLists 3 3 E1Brows).map ((↑) : ℚ → ℝ) := by
    rw [← Matrix.map_mul_ratCast, E1B_eq]
  rw [sampledMap, exp_smul_F]
  simp only [MultiaffineRows.toMatrix, sampledF, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_smul, add_zero, mul_one]
  rw [← hB0, ← hB1]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- `exp (T / τ) ≥ 10`, so `0 ≤ q ≤ 1/10`. -/
theorem q_mem_Icc : q ∈ Icc (0 : ℝ) (1 / 10) := by
  have h := Real.sum_le_exp_of_nonneg (x := ((T / τ : ℚ) : ℝ)) (by norm_num [T, τ, R2, C1, C2]) 4
  norm_num [Finset.sum_range_succ, T, τ, R2, C1, C2, Nat.factorial] at h
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [q, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  push_cast [T, τ, R2, C1, C2] at h ⊢
  linarith

/-- `25 ≤ exp (T / τ) ≤ exp 4 < 55`, so `1/55 ≤ q ≤ 1/25`. -/
theorem q_mem_Icc' : q ∈ Icc (1 / 55 : ℝ) (1 / 25) := by
  have h := Real.sum_le_exp_of_nonneg (x := ((T / τ : ℚ) : ℝ)) (by norm_num [T, τ, R2, C1, C2]) 7
  norm_num [Finset.sum_range_succ, T, τ, R2, C1, C2, Nat.factorial] at h
  have h4 : Real.exp ((T / τ : ℚ) : ℝ) < 55 := by
    calc Real.exp ((T / τ : ℚ) : ℝ) ≤ Real.exp 4 :=
          Real.exp_le_exp.2 (by norm_num [T, τ, R2, C1, C2])
      _ = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < 2.7182818286 ^ 4 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
      _ < 55 := by norm_num
  have hpos := Real.exp_pos ((T / τ : ℚ) : ℝ)
  rw [q, Real.exp_neg]
  push_cast [T, τ, R2, C1, C2] at h h4 hpos ⊢
  constructor
  · rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hpos]; linarith
  · rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]; linarith

private theorem vec_mem_Icc {lo hi : List ℚ} {x y : ℝ}
    (hx : x ∈ Icc ((lo.getD 0 0 : ℚ) : ℝ) (hi.getD 0 0))
    (hy : y ∈ Icc ((lo.getD 1 0 : ℚ) : ℝ) (hi.getD 1 0)) :
    ![x, y] ∈ Icc (fun j : Fin 2 => ((lo.getD j 0 : ℚ) : ℝ)) (fun j => (hi.getD j 0 : ℝ)) := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> fin_cases j
  exacts [hx.1, hy.1, hx.2, hy.2]

/-- For a fixed gain `κ`, the sampled map at `q ∈ [qlo, qhi]` lies on the segment between the
corners `qlo` and `qhi`. -/
private theorem toMatrix_mem_segment {qlo qhi κ : ℚ} (h : qlo < qhi) {x : ℝ}
    (hx : x ∈ Icc (qlo : ℝ) qhi) :
    sampledF.toMatrix 3 ![x, (κ : ℝ)] ∈
      segment ℝ ((ofLists 3 3 (sampledF.evalRows 3 ![qlo, κ])).map ((↑) : ℚ → ℝ))
        ((ofLists 3 3 (sampledF.evalRows 3 ![qhi, κ])).map ((↑) : ℚ → ℝ)) := by
  have hv : ∀ a : ℚ, (fun j => ((![a, κ] j : ℚ) : ℝ)) = ![(a : ℝ), (κ : ℝ)] := fun a => by
    funext j
    fin_cases j <;> rfl
  rw [MultiaffineRows.map_ofLists_evalRows, MultiaffineRows.map_ofLists_evalRows, hv, hv]
  have hd : (0 : ℝ) < qhi - qlo := sub_pos.2 (by exact_mod_cast h)
  have hst : (qhi - x) / (qhi - qlo) + (x - qlo) / (qhi - qlo) = (1 : ℝ) := by
    field_simp
    ring
  refine ⟨_, _, div_nonneg (by linarith [hx.2]) hd.le, div_nonneg (by linarith [hx.1]) hd.le,
    hst, ?_⟩
  have hu := sampledF.toMatrix_update (by decide +kernel) 3 ![x, (κ : ℝ)] 0 qlo qhi _ _ hst
  have e1 : ∀ y : ℝ, Function.update ![x, (κ : ℝ)] 0 y = ![y, (κ : ℝ)] := fun y => by
    funext j
    fin_cases j <;> simp
  rw [e1, e1, e1] at hu
  rw [← hu]
  congr 2
  field_simp
  ring

/-! #### Stability at the nominal gain and on the gain box -/

/-- The common `P` at the nominal gain. -/
def nominalP : List (List ℚ) :=
  [[(694927/500000 : ℚ), (-1798171/2000000 : ℚ), (9493401/1000000 : ℚ)], [(-1798171/2000000 : ℚ),
    (256521/20000 : ℚ), (56427/250 : ℚ)], [(9493401/1000000 : ℚ), (56427/250 : ℚ),
    (6056927/1000 : ℚ)]]

/-- Rate `3/5` at the corners of `q ∈ [0, 1/10]`, `κ = 1`. -/
def nominalCert : PolytopeSchurCert :=
  ⟨(3/5 : ℚ), ⟨[[1], [(-1798171/2779708 : ℚ), 1], [(9493401/1389854 : ℚ),
    (1288946183267142/68071928641559 : ℚ), 1]], [(694927/500000 : ℚ),
    (68071928641559/5559416000000 : ℚ), (136314312782350115321/85089910801948750 : ℚ)]⟩, [⟨[[1],
    [(-2354466648605214950519620431/3713168431198313524295430556 : ℚ), 1],
    [(-13513423779901698121287698500/928292107799578381073857639 : ℚ),
    (4037147371598494906932735430606319120/155748861329501830459955906432419431 : ℚ), 1]],
    [(928292107799578381073857639/5721805135647658203125000000 : ℚ),
    (1401739751965516474139603157891774879/1856584215599156762147715278000000000 : ℚ),
    (1703999027841366433160860424595176319988027/4055959930455776834894685063344256015625 : ℚ)]⟩,
    ⟨[[1], [(-134609902240527869220530116768/217126399145876943982635322393 : ℚ), 1],
    [(-1196758897102236429026513032000/217126399145876943982635322393 : ℚ),
    (4529534953413849375146762264854758228480/162699130283348270244010343467888000199 : ℚ), 1]],
    [(217126399145876943982635322393/1144361027129531640625000000000 : ℚ),
    (162699130283348270244010343467888000199/217126399145876943982635322393000000000 : ℚ),
    (79294395599551059705954767286694947526141823921/
      368615217048210924771585934419433750450859375 : ℚ)]⟩, ⟨[[1],
    [(-2354466648605214950519620431/3713168431198313524295430556 : ℚ), 1],
    [(-13513423779901698121287698500/928292107799578381073857639 : ℚ),
    (4037147371598494906932735430606319120/155748861329501830459955906432419431 : ℚ), 1]],
    [(928292107799578381073857639/5721805135647658203125000000 : ℚ),
    (1401739751965516474139603157891774879/1856584215599156762147715278000000000 : ℚ),
    (1703999027841366433160860424595176319988027/4055959930455776834894685063344256015625 : ℚ)]⟩,
    ⟨[[1], [(-134609902240527869220530116768/217126399145876943982635322393 : ℚ), 1],
    [(-1196758897102236429026513032000/217126399145876943982635322393 : ℚ),
    (4529534953413849375146762264854758228480/162699130283348270244010343467888000199 : ℚ), 1]],
    [(217126399145876943982635322393/1144361027129531640625000000000 : ℚ),
    (162699130283348270244010343467888000199/217126399145876943982635322393000000000 : ℚ),
    (79294395599551059705954767286694947526141823921/
      368615217048210924771585934419433750450859375 : ℚ)]⟩]⟩

theorem nominal_checkBox : nominalCert.checkBox 3 sampledF [0, 1] [(1/10 : ℚ), 1] nominalP =
    true := by
  decide +kernel

/-- The common `P` on the gain box. -/
def boxP : List (List ℚ) :=
  [[(2204671/1000000 : ℚ), (3972411/100000000 : ℚ), (4804153/100000 : ℚ)], [(3972411/100000000 : ℚ),
    (5858191/1000000 : ℚ), (1179841/12500 : ℚ)], [(4804153/100000 : ℚ), (1179841/12500 : ℚ),
    (197191/50 : ℚ)]]

/-- Rate `19/20` at the corners of `q ∈ [0, 1/10]`, `κ ∈ [3/5, 7/5]`. -/
def boxCert : PolytopeSchurCert :=
  ⟨(19/20 : ℚ), ⟨[[1], [(3972411/220467100 : ℚ), 1], [(48041530/2204671 : ℚ),
    (2061844919625917000/129138058052457079 : ℚ), 1]], [(2204671/1000000 : ℚ),
    (129138058052457079/22046710000000000 : ℚ), (9064011755942114858763/6456902902622853950 : ℚ)]⟩,
    [⟨[[1], [(2467148630662822654386440403/126900925368272072271700922972 : ℚ), 1],
    [(918563385495317603403439097050/31725231342068018067925230743 : ℚ),
    (173850053918157781017834946164349654409800/12333469208641412417632035064736224285799 : ℚ), 1]],
    [(31725231342068018067925230743/18309776434072506250000000000 : ℚ),
    (12333469208641412417632035064736224285799/5076037014730882890868036918880000000000 : ℚ),
    (3501143076678404056025187144271702055425319394891/
      6166734604320706208816017532368112142899500000 : ℚ)]⟩, ⟨[[1],
    [(-40477401600346481362993539311/1092733797796689002815691822436 : ℚ), 1],
    [(216808695919769659117879349555350/7922320034025995270413765712661 : ℚ),
    (14665671167803803264003112633526380870308200/1085987194056381489291907204356842072017291 : ℚ),
    1]], [(819550348347516752111768866827/457744410851812656250000000000 : ℚ),
    (37447834277806258251445076012304899035079/14569783970622520037542557632480000000000 : ℚ),
    (1644630582424731786763807204148290134509159777535651/
      15746814313817531594732654463174210044250719500000 : ℚ)]⟩, ⟨[[1],
    [(2467148630662822654386440403/126900925368272072271700922972 : ℚ), 1],
    [(399278855912040430198928351450/31725231342068018067925230743 : ℚ),
    (25062337356223829623594630340407307188600/1761924172663058916804576437819460612257 : ℚ), 1]],
    [(31725231342068018067925230743/18309776434072506250000000000 : ℚ),
    (12333469208641412417632035064736224285799/5076037014730882890868036918880000000000 : ℚ),
    (97338381940888117951559045756909501931477601693/
      880962086331529458402288218909730306128500000 : ℚ)]⟩, ⟨[[1],
    [(-40477401600346481362993539311/1092733797796689002815691822436 : ℚ), 1],
    [(358487411158045188104009672512450/23766960102077985811241297137983 : ℚ),
    (28673605372742879184713652032975941817785400/3257961582169144467875721613070526216051873 : ℚ),
    1]], [(819550348347516752111768866827/457744410851812656250000000000 : ℚ),
    (37447834277806258251445076012304899035079/14569783970622520037542557632480000000000 : ℚ),
    (5938116304063030436249782502087131619155971740534633/
      47240442941452594784197963389522630132752158500000 : ℚ)]⟩]⟩

theorem box_checkBox : boxCert.checkBox 3 sampledF [0, (3/5 : ℚ)] [(1/10 : ℚ), (7/5 : ℚ)] boxP =
    true := by
  decide +kernel

/-- **Schur stability at the nominal gain.** The sampled map of the impulse model at `K₀` is
Schur stable, with spectral radius at most `3/5`. -/
theorem sampled_nominal : (sampledMap 1).IsSchurStable ∧
    spectralRadius ℂ ((sampledMap 1).map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal (3 / 5) := by
  have hθ : ![q, 1] ∈ Icc (fun j : Fin 2 => (([0, 1] : List ℚ).getD j 0 : ℝ))
      (fun j => (([(1/10 : ℚ), 1] : List ℚ).getD j 0 : ℝ)) :=
    vec_mem_Icc (by simpa using q_mem_Icc) (by norm_num)
  rw [sampledMap_eq_toMatrix]
  refine ⟨PolytopeSchurCert.isSchurStable_of_checkBox nominal_checkBox (by
    norm_num [nominalCert]) hθ, ?_⟩
  simpa [nominalCert] using PolytopeSchurCert.spectralRadius_le_of_checkBox nominal_checkBox hθ

private theorem box_mem {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) :
    ![q, κ] ∈ Icc (fun j : Fin 2 => (([0, (3/5 : ℚ)] : List ℚ).getD j 0 : ℝ))
      (fun j => (([(1/10 : ℚ), (7/5 : ℚ)] : List ℚ).getD j 0 : ℝ)) :=
  vec_mem_Icc (by simpa using q_mem_Icc) (by simpa using hκ)

/-- **Schur stability on the gain box.** For every loop gain `κ K₀` with `κ ∈ [0.6, 1.4]`, the
sampled map of the impulse model is Schur stable, with spectral radius at most `19/20`. -/
theorem sampled_box {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) :
    (sampledMap κ).IsSchurStable ∧
      spectralRadius ℂ ((sampledMap κ).map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal (19 / 20) := by
  rw [sampledMap_eq_toMatrix]
  refine ⟨PolytopeSchurCert.isSchurStable_of_checkBox box_checkBox (by norm_num [boxCert])
    (box_mem hκ), ?_⟩
  simpa [boxCert] using PolytopeSchurCert.spectralRadius_le_of_checkBox box_checkBox (box_mem hκ)

/-- **Decay with a gain that changes every period.** There is a constant `C` such that, if the
loop gain is `κ j K₀` with `κ j ∈ [0.6, 1.4]` in period `j`, every solution of
`x (j + 1) = Φ (κ j) x j` satisfies `‖x j‖ ≤ C (19/20) ^ j ‖x 0‖` in the Euclidean norm. -/
theorem sampled_box_decay : ∃ C : ℝ, ∀ (κ : ℕ → ℝ) (x : ℕ → Fin 3 → ℝ),
    (∀ j, κ j ∈ Icc (3 / 5 : ℝ) (7 / 5)) → (∀ j, x (j + 1) = sampledMap (κ j) *ᵥ x j) →
    ∀ j, ‖WithLp.toLp 2 (x j)‖ ≤ C * (19 / 20) ^ j * ‖WithLp.toLp 2 (x 0)‖ := by
  obtain ⟨C, hC⟩ := PolytopeSchurCert.exists_norm_le_pow_of_checkBox box_checkBox
  refine ⟨C, fun κ x hκ hx j => ?_⟩
  have h := hC (fun j => ![q, κ j]) x (fun j => box_mem (hκ j))
    (fun j => by rw [hx, sampledMap_eq_toMatrix]) j
  simpa [boxCert] using h

/-! #### Instability at `2 K₀` and `1.6 K₀` -/

/-- The indefinite `P` at `2 K₀`. -/
def twoP : List (List ℚ) :=
  [[(583517/1250000 : ℚ), (-16569/80000000 : ℚ), (-2879817/1000000 : ℚ)], [(-16569/80000000 : ℚ),
    (1678/625 : ℚ), (1598129/100000 : ℚ)], [(-2879817/1000000 : ℚ), (1598129/100000 : ℚ),
    (-1559691/1000 : ℚ)]]

/-- Rate `1`, on the segment `q ∈ [0, 1/10]` at `κ = 2`. -/
def twoCert : SchurInstabilityCert :=
  ⟨1, [(-923/500000 : ℚ), (1023/100000 : ℚ), -1], ⟨[[1],
    [(1890639682019517098301499281/8880841627903095837897552094 : ℚ), 1],
    [(228760161056952756580089194000/4440420813951547918948776047 : ℚ),
    (147548212817629354901722104336660124000/22464745256210263116802230431488622753 : ℚ), 1]],
    [(4440420813951547918948776047/6539205869311609375000000000 : ℚ),
    (22464745256210263116802230431488622753/17761683255806191675795104188000000000 : ℚ),
    (8093226833309060781583379463817670856141738/2808093157026282889600278803936077844125 : ℚ)]⟩⟩

/-- The witness at the far end of the segment at `2 K₀`. -/
def twoQ₁ : LDLCert :=
  ⟨[[1], [(27503376407953229580931299481/137748737969833981714085721144 : ℚ), 1],
    [(1194765459437840428495061768500/31872713306849884066823025903 : ℚ),
    (475993005758950320973035116131857264644000/151473567822076348833310857331158902309193 : ℚ),
    1]], [(51655776738687743142782145429/81740073366395117187500000000 : ℚ),
    (1741075492207774124520814452082286233439/1285654887718450495998133397344000000000 : ℚ),
    (7512606061724324215356495501655550508527955326/
      6311398659253181201387952388798287596216375 : ℚ)]⟩

/-- The witness for `(Φ₀ - Φ₁)ᵀ P (Φ₀ - Φ₁) ⪰ 0` at `2 K₀`. -/
def twoD : LDLCert :=
  ⟨[[1], [-1, 1], [(8000/29 : ℚ), 0, 1]],
    [(743321924718027181952698289/326960293465580468750000000000 : ℚ), 0, 0]⟩

theorem two_checkSegment : twoCert.checkSegment twoQ₁ twoD 3 (sampledF.evalRows 3 ![0, 2])
    (sampledF.evalRows 3 ![(1/10 : ℚ), 2]) twoP = true := by
  decide +kernel

/-- **Instability at `2 K₀`.** The sampled map of the impulse model at twice the nominal loop
gain has an eigenvalue of modulus at least `1`, so it is not Schur stable. -/
theorem sampled_two : (∃ ν ∈ spectrum ℂ ((sampledMap 2).map (algebraMap ℝ ℂ)), 1 ≤ ‖ν‖) ∧
    ¬(sampledMap 2).IsSchurStable := by
  have hm : sampledMap 2 ∈ segment ℝ ((ofLists 3 3 (sampledF.evalRows 3 ![0, 2])).map
      ((↑) : ℚ → ℝ)) ((ofLists 3 3 (sampledF.evalRows 3 ![(1/10 : ℚ), 2])).map ((↑) : ℚ → ℝ)) := by
    rw [sampledMap_eq_toMatrix]
    have h := toMatrix_mem_segment (qlo := 0) (qhi := 1 / 10) (κ := 2) (by norm_num)
      (x := q) (by simpa using q_mem_Icc)
    push_cast at h
    exact h
  exact ⟨by simpa [twoCert] using
      SchurInstabilityCert.exists_mem_spectrum_le_norm_of_checkSegment two_checkSegment hm,
    SchurInstabilityCert.not_isSchurStable_of_checkSegment two_checkSegment
      (by norm_num [twoCert]) hm⟩

/-- The indefinite `P` at `1.6 K₀`. -/
def eightFifthsP : List (List ℚ) :=
  [[(3057713/5000000 : ℚ), (467589/500000 : ℚ), (2304221/1000000 : ℚ)], [(467589/500000 : ℚ),
    (2922799/500000 : ℚ), (504017/6250 : ℚ)], [(2304221/1000000 : ℚ), (504017/6250 : ℚ),
    (-1278929/1000 : ℚ)]]

/-- Rate `1`, on the segment `q ∈ [1/55, 1/25]` at `κ = 8/5`. -/
def eightFifthsCert : SchurInstabilityCert :=
  ⟨1, [(-437/250000 : ℚ), (-1563/25000 : ℚ), 1], ⟨[[1],
    [(14913617902802332587711570333157/10426626242194622713728670059968 : ℚ), 1],
    [(5042737366646422555477939734782575/113389560383866522011799286902152 : ℚ),
    (490327184901814210130113415994036082033000/71035993880871115990270804655802372707673 : ℚ), 1]],
    [(488748105102872939706031409061/540889391729192689514160156250 : ℚ),
    (2449517030374866068630027746751805955437/2606656560548655678432167514992000000000 : ℚ),
    (284852898077936473599972435839468956317769540252/
      429175796363596325774552778128806001775524375 : ℚ)]⟩⟩

/-- The witness at the far end of the segment at `1.6 K₀`. -/
def eightFifthsQ₁ : LDLCert :=
  ⟨[[1], [(1517842569950684247406877069301/1057306480738785675289333686949 : ℚ), 1],
    [(3830406241734618531845490731608300/91985663824274353750172030764563 : ℚ),
    (8047235312231258536868751406007968936500/1297190841161340418172770298326974849419 : ℚ), 1]],
    [(3171919442216357025868001060847/3576128209779786376953125000000 : ℚ),
    (134192155982207629466148651551066363733/132163310092348209411166710868625000000 : ℚ),
    (20712861075151478844892308764159614142413965454/
      70534751988147885238144384971529257437158125 : ℚ)]⟩

/-- The witness for `(Φ₀ - Φ₁)ᵀ P (Φ₀ - Φ₁) ⪰ 0` at `1.6 K₀`. -/
def eightFifthsD : LDLCert :=
  ⟨[[1], [-1, 1], [(6400/29 : ℚ), 0, 1]],
    [(12342171664423199757330746829/216355756691677075805664062500000 : ℚ), 0, 0]⟩

theorem eightFifths_checkSegment : eightFifthsCert.checkSegment eightFifthsQ₁ eightFifthsD 3
    (sampledF.evalRows 3 ![(1/55 : ℚ), (8/5 : ℚ)])
    (sampledF.evalRows 3 ![(1/25 : ℚ), (8/5 : ℚ)]) eightFifthsP = true := by
  decide +kernel

/-- **Instability at `1.6 K₀`.** The sampled map of the impulse model at `1.6` times the nominal
loop gain has an eigenvalue of modulus at least `1`, so it is not Schur stable: no Schur
certificate exists there, in agreement with Gardner's limit `K < 1.533 K₀`. -/
theorem sampled_eight_fifths :
    (∃ ν ∈ spectrum ℂ ((sampledMap (8 / 5)).map (algebraMap ℝ ℂ)), 1 ≤ ‖ν‖) ∧
      ¬(sampledMap (8 / 5)).IsSchurStable := by
  have hm : sampledMap (8 / 5) ∈ segment ℝ
      ((ofLists 3 3 (sampledF.evalRows 3 ![(1/55 : ℚ), (8/5 : ℚ)])).map ((↑) : ℚ → ℝ))
      ((ofLists 3 3 (sampledF.evalRows 3 ![(1/25 : ℚ), (8/5 : ℚ)])).map ((↑) : ℚ → ℝ)) := by
    rw [sampledMap_eq_toMatrix]
    have h := toMatrix_mem_segment (qlo := 1 / 55) (qhi := 1 / 25) (κ := 8 / 5) (by norm_num)
      (x := q) (by simpa using q_mem_Icc')
    push_cast at h
    exact h
  exact ⟨by simpa [eightFifthsCert] using
      SchurInstabilityCert.exists_mem_spectrum_le_norm_of_checkSegment eightFifths_checkSegment hm,
    SchurInstabilityCert.not_isSchurStable_of_checkSegment eightFifths_checkSegment
      (by norm_num [eightFifthsCert]) hm⟩

end CslibFrontierTests.SchurCertificate
