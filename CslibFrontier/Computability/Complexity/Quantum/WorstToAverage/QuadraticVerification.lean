/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Quantum.WorstToAverage.Tessellation
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card

import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
import CslibFrontier.Computability.QueryComplexity.Quantum.Progress
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Cubic Quantum Quadratic Verification and Random Thresholds (TR26-360 §7.1 & Appendix B)

This module formalizes Section 7.1 and Appendix B of Castro-Silva, Golovnev, Gur, and Wolf
(*A Quadratic Bogolyubov Theorem and Quantum Worst-Case to Average-Case Reductions*, ECCC TR26-360
/ arXiv:2612.09000), building directly on `Cslib.Quantum` (`orSearch`, `orSearch_spec`, `run`,
`phaseOracle`, `ctrlProj`, `sum_sq_norm_ctrlProj_le`, `measureProb_run_mem_lowDegree`):

1. **Sub-cubic quantum verification of quadratic maps (`quadMapMismatchOracle`,
   `quadVerifyRejectProb`, `quadVerify_completeness`, `quadVerify_soundness`,
   `quadVerifyMatrixQueries_le`, Lemma 7.2 / `lem:qVerification` & Appendix B.1):**
   applying `Cslib.Quantum.orSearch` to the coordinate mismatch oracle
   `h(i) = decide (Q.eval v i ≠ b i)` and amplifying by `R = Nat.clog 3 ⌈1 / ε⌉` independent
   repetitions yields a one-sided quantum verifier accepting every valid evaluation `Q.eval v = b`
   with probability `1`, rejecting any invalid `b ≠ Q.eval v` with probability at least `1 - ε`,
   using `R * (8 * √n + 8) * n ^ 2 = O(n ^ (5 / 2) * log (1 / ε))` matrix-entry queries.
2. **BBBV flip-sensitivity for arbitrary oracles (`flipAt`, `queryProb`,
   `sum_queryProb_flipAt_le`, Appendix B.2 Eq. `eq:threshold-flip`):**
   for any `T`-query algorithm from a unit initial state and any oracle `b`,
   `∑ z, w_{t,z}(b^z) ≤ (2 t + 1) ^ 2`.
3. **Random-threshold boundary query mass and hybrid simulation (`thresholdGrid`,
   `boundaryEvent`, `thresholdOracle`, `expect_boundary_queryProb_le`,
   `randomThreshold_hybrid_error_le`, `randomThreshold_params_le`, Lemma 7.3 /
   `lem:random-thresholds` & Appendix B.2 Eq. `eq:threshold-mass`):**
   for uniform grid thresholds `r_z ∈ {τ (1 + j / M) | 0 ≤ j < M}`, the boundary probability
   `Pr[|a(z) - r_z| ≤ γ] ≤ 2 γ / τ + 2 / M =: λ`, expected boundary query mass is at most
   `λ (1 + (2 t + 1) ^ 2)`, and the hybrid simulation error `2 ∑_{t < q} √(λ (1 + (2t + 1)^2) + β)`
   is at most `ξ` for explicit polynomial parameters `(γ, β, M)`.
4. **`(2 q + 1)`-wise independence sufficiency (`IsKWiseUniform`,
   `expect_boundary_queryProb_eq_of_kWiseUniform`, Appendix B.2):**
   via `Cslib.Quantum.measureProb_run_mem_lowDegree`, `w_{t,z}(b)` has Boolean polynomial degree
   at most `2 t`, so `1_{E_z}(r_z) w_{t,z}(b_r)` is a linear combination of functions each depending
   on at most `2 t + 1 ≤ 2 q + 1` coordinates of `r`; consequently any `(2 q + 1)`-wise uniform
   threshold distribution achieves the exact same expected boundary query mass bound.

## Main definitions

* `Cslib.Complexity.Quantum.WorstToAverage.quadMapMismatchOracle`, `quadVerifyReps`,
  `quadVerifyRejectProb`, `quadVerifyMatrixQueries`.
* `Cslib.Complexity.Quantum.WorstToAverage.flipAt`, `queryProb`, `thresholdGrid`,
  `boundaryEvent`, `thresholdOracle`, `IsKWiseUniform`.

## Main results

* `quadVerify_completeness`, `quadVerify_soundness`, `quadVerifyMatrixQueries_le`
  (Lemma 7.2 / `lem:qVerification`).
* `sum_queryProb_flipAt_le`, `expect_boundary_queryProb_le`, `randomThreshold_hybrid_error_le`,
  `randomThreshold_params_le`, `expect_boundary_queryProb_eq_of_kWiseUniform`
  (Lemma 7.3 / `lem:random-thresholds`).

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §7.1 &
  Appendix B.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.Quantum.WorstToAverage

open Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Part 1: Sub-cubic quantum verification of quadratic maps (`lem:qVerification`) -/

/-- Coordinate mismatch Boolean oracle `h(i) = 1_{Q(v)_i ≠ b_i}` for an explicit quadratic map
`Q : QuadMap (ZMod 2) n`. -/
def quadMapMismatchOracle {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) : Fin n → Bool :=
  fun i => decide (Q.eval v i ≠ b i)

/-- Characterization of `quadMapMismatchOracle` returning `true`. -/
@[simp, scoped grind =]
theorem quadMapMismatchOracle_eq_true {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (i : Fin n) :
    quadMapMismatchOracle Q v b i = true ↔ Q.eval v i ≠ b i := by
  simp only [quadMapMismatchOracle, decide_eq_true_eq]

/-- Characterization of `quadMapMismatchOracle` returning `false`. -/
@[simp, scoped grind =]
theorem quadMapMismatchOracle_eq_false {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (i : Fin n) :
    quadMapMismatchOracle Q v b i = false ↔ Q.eval v i = b i := by
  simp only [quadMapMismatchOracle, decide_eq_false_iff_not, not_not]

/-- When `Q.eval v = b`, the mismatch oracle is identically `false`. -/
private theorem quadMapMismatchOracle_eq_zero_of_eq {n : ℕ} {Q : QuadMap (ZMod 2) n}
    {v b : Fin n → ZMod 2} (h : Q.eval v = b) :
    quadMapMismatchOracle Q v b = fun _ => false := by
  ext i
  rw [quadMapMismatchOracle_eq_false]
  exact congrFun h i

/-- Exact one-sided completeness of `Cslib.Quantum.orSearch` on the all-false input: acceptance
probability is identically `0`. -/
private theorem orSearch_all_false_eq_zero {n : ℕ} (hn : 0 < n) :
    measureProb (run (orSearch n) (orSearchInit n) (fun _ => false) (orRange n + orRange n))
      (orAccept n) = 0 := by
  rw [measureProb_run_orSearch hn]
  have hw : weight (fun _ : Fin n => false) = 0 := by
    simp [weight]
  simp [hw, searchAngle_zero]

/-- On any input with a marked coordinate, `Cslib.Quantum.orSearch` accepts with probability at
least `2 / 3`. -/
private theorem orSearch_exists_true_ge {n : ℕ} (hn : 0 < n) {x : Fin n → Bool}
    (hx : ∃ i, x i = true) :
    (2 / 3 : ℝ) ≤
      measureProb (run (orSearch n) (orSearchInit n) x (orRange n + orRange n)) (orAccept n) := by
  have hspec := abs_measureProb_run_orSearch_sub_le hn x
  rw [threshold_one_right, decide_eq_true hx, bitVal_true] at hspec
  linarith [(abs_le.mp hspec).1]

/-- Amplification repetition count `R = ⌈log_3(⌈1 / ε⌉)⌉` for one-sided error `≤ ε`. -/
noncomputable def quadVerifyReps (ε : ℝ) : ℕ :=
  Nat.clog 3 (Nat.ceil (1 / ε))

/-- Rejection probability of `R` independent amplified runs of `Cslib.Quantum.orSearch` on the
quadratic mismatch oracle `quadMapMismatchOracle Q v b`: rejects iff at least one run detects a
mismatch coordinate. -/
noncomputable def quadVerifyRejectProb {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (R : ℕ) : ℝ :=
  1 - (1 - measureProb (run (orSearch n) (orSearchInit n) (quadMapMismatchOracle Q v b)
    (orRange n + orRange n)) (orAccept n)) ^ R

/-- Total matrix-entry query count for `R` amplified runs of `orSearch` where each coordinate
evaluation `Q.eval v i` queries `n ^ 2` entries of `Q.quad i`. -/
def quadVerifyMatrixQueries (n R : ℕ) : ℕ :=
  R * (orRange n + orRange n) * n ^ 2

/-- **Completeness of `Q_verify` (TR26-360 Lemma 7.2 / `lem:qVerification`)**: if `Q.eval v = b`,
then `Q_verify` rejects with probability `0` (accepts with probability `1`). -/
theorem quadVerify_completeness {n : ℕ} (hn : 0 < n) (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (R : ℕ) (h : Q.eval v = b) :
    quadVerifyRejectProb Q v b R = 0 := by
  unfold quadVerifyRejectProb
  rw [quadMapMismatchOracle_eq_zero_of_eq h, orSearch_all_false_eq_zero hn]
  simp

/-- **Soundness of `Q_verify` (TR26-360 Lemma 7.2 / `lem:qVerification`)**: if `Q.eval v ≠ b`, then
`R = quadVerifyReps ε` amplified runs of `orSearch` reject with probability at least `1 - ε`. -/
theorem quadVerify_soundness {n : ℕ} (hn : 0 < n) (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) {ε : ℝ} (hε : 0 < ε) (hne : Q.eval v ≠ b) :
    1 - ε ≤ quadVerifyRejectProb Q v b (quadVerifyReps ε) := by
  have hex : ∃ i, quadMapMismatchOracle Q v b i = true := by
    by_contra hnone
    push Not at hnone
    apply hne
    ext i
    have hfi : quadMapMismatchOracle Q v b i = false := Bool.eq_false_iff.mpr (hnone i)
    exact (quadMapMismatchOracle_eq_false Q v b i).mp hfi
  set p := measureProb (run (orSearch n) (orSearchInit n) (quadMapMismatchOracle Q v b)
    (orRange n + orRange n)) (orAccept n)
  have hp_ge : (2 / 3 : ℝ) ≤ p := orSearch_exists_true_ge hn hex
  have hp_le : p ≤ 1 := by
    have hle := measureProb_le_measureProb_univ
      (run (orSearch n) (orSearchInit n) (quadMapMismatchOracle Q v b) (orRange n + orRange n))
      (orAccept n)
    rw [measureProb_univ, norm_run, norm_orSearchInit hn, one_pow] at hle
    exact hle
  have hpow : (1 - p) ^ quadVerifyReps ε ≤ (1 / 3 : ℝ) ^ quadVerifyReps ε :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3R : 1 / ε ≤ (3 : ℝ) ^ quadVerifyReps ε := by
    have hclog : Nat.ceil (1 / ε) ≤ 3 ^ quadVerifyReps ε :=
      Nat.le_pow_clog (by decide : 1 < 3) _
    exact (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hclog)
  have h13 : (1 / 3 : ℝ) ^ quadVerifyReps ε ≤ ε := by
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hε]
    simpa [one_div] using h3R
  unfold quadVerifyRejectProb
  linarith

/-- **Sub-cubic matrix query bound (TR26-360 Lemma 7.2 / `lem:qVerification`)**:
`R` amplified runs of `orSearch` use at most `R * (8 * √n + 8) * n ^ 2 = O(n ^ (5 / 2) * R)`
matrix-entry queries. -/
theorem quadVerifyMatrixQueries_le {n R : ℕ} (hn : 0 < n) :
    (quadVerifyMatrixQueries n R : ℝ) ≤ (R : ℝ) * (8 * Real.sqrt n + 8) * (n : ℝ) ^ 2 := by
  have hor : ((orRange n + orRange n : ℕ) : ℝ) ≤ 8 * Real.sqrt n + 8 := (orSearch_spec hn).2.1
  unfold quadVerifyMatrixQueries
  push_cast only [Nat.cast_mul, Nat.cast_pow]
  gcongr

/-! ### Part 2: BBBV flip-sensitivity and Random Thresholds (`lem:random-thresholds`) -/

/-- Flipping coordinate `z` of a Boolean oracle `b : Fin N → Bool` (`b^z`). -/
def flipAt {N : ℕ} (b : Fin N → Bool) (z : Fin N) : Fin N → Bool :=
  Function.update b z (!b z)

/-- Evaluating `flipAt` at the flipped coordinate negates the bit. -/
@[simp, scoped grind =]
theorem flipAt_same {N : ℕ} (b : Fin N → Bool) (z : Fin N) : flipAt b z z = !b z := by
  simp [flipAt]

/-- Evaluating `flipAt` away from `z` leaves the oracle unchanged. -/
@[simp, scoped grind =]
theorem flipAt_ne {N : ℕ} (b : Fin N → Bool) {z i : Fin N} (hi : i ≠ z) :
    flipAt b z i = b i := by
  simp [flipAt, hi]

/-- Flipping `z` twice recovers `b`. -/
@[simp, scoped grind =]
theorem flipAt_involutive {N : ℕ} (b : Fin N → Bool) (z : Fin N) :
    flipAt (flipAt b z) z = b := by
  ext i
  by_cases hi : i = z
  · subst hi; simp
  · simp [hi]

/-- Query weight `w_{t,z}(b) = ‖Π_z ψ_t^b‖^2` on coordinate `z` immediately before the `(t + 1)`-st
query of `(U, ψ₀)` on oracle `b`. -/
noncomputable def queryProb {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (t : ℕ) (z : Fin N) : ℝ :=
  ‖ctrlProj z (run U ψ₀ b t)‖ ^ 2

/-- Nonnegativity of `queryProb`. -/
theorem queryProb_nonneg {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (t : ℕ) (z : Fin N) :
    0 ≤ queryProb U ψ₀ b t z := by
  exact sq_nonneg _

scoped grind_pattern queryProb_nonneg => queryProb U ψ₀ b t z

/-- Total query probability at step `t` is at most `1` for any unit initial state. -/
theorem sum_queryProb_le_one {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (b : Fin N → Bool) (t : ℕ) :
    ∑ z : Fin N, queryProb U ψ₀ b t z ≤ 1 := by
  exact sum_sq_norm_ctrlProj_le U hψ₀ b t

/-- `ctrlProj z` is linear on subtraction. -/
private theorem ctrlProj_sub {N : ℕ} {W : Type*} (z : Fin N) (ψ φ : State N W) :
    ctrlProj z (ψ - φ) = ctrlProj z ψ - ctrlProj z φ := by
  ext ⟨i, c, w⟩
  simp only [ctrlProj, PiLp.toLp_apply, PiLp.sub_apply]
  split_ifs <;> simp

/-- `ctrlProj z` is contractive (`‖ctrlProj z ψ‖ ≤ ‖ψ‖`). -/
private theorem norm_ctrlProj_le {N : ℕ} {W : Type*} [Fintype W] (z : Fin N) (ψ : State N W) :
    ‖ctrlProj z ψ‖ ≤ ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 := norm_sq_ctrlProj_le z ψ
  have h2 := norm_sq_proj z ψ
  have h3 := norm_proj_le z ψ
  have h4 : ‖proj z ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  linarith

/-- Flipping bit `z` of oracle `b` changes `phaseOracle b ψ` by `±2 • ctrlProj z ψ`. -/
private theorem phaseOracle_flipAt_sub {N : ℕ} {W : Type*} (b : Fin N → Bool) (z : Fin N)
    (ψ : State N W) :
    phaseOracle (flipAt b z) ψ - phaseOracle b ψ =
      (if b z then (2 : ℂ) else -2) • ctrlProj z ψ := by
  ext ⟨i, c, w⟩
  simp only [PiLp.sub_apply, phaseOracle_apply, PiLp.smul_apply, ctrlProj, smul_eq_mul]
  cases c
  · simp
  · by_cases hi : i = z
    · subst hi
      cases hbz : b i <;> simp [hbz] <;> ring
    · simp [hi]

/-- **BBBV single-bit flip hybrid bound for arbitrary base oracle `b`**:
`‖ψ_t^{b^z} - ψ_t^b‖ ≤ 2 ∑_{j < t} ‖Π_z ψ_j^b‖`. -/
private theorem norm_run_flipAt_sub_le {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (z : Fin N) (t : ℕ) :
    ‖run U ψ₀ (flipAt b z) t - run U ψ₀ b t‖ ≤
      2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    set ψ₁ := run U ψ₀ (flipAt b z) t
    set ψ₂ := run U ψ₀ b t
    have hstep : run U ψ₀ (flipAt b z) (t + 1) - run U ψ₀ b (t + 1) =
        U (t + 1) (phaseOracle (flipAt b z) ψ₁ - phaseOracle b ψ₂) := by
      simp only [run, map_sub, ψ₁, ψ₂]
    rw [hstep, LinearIsometry.norm_map, sum_range_succ, mul_add]
    have hdiff : ‖phaseOracle (flipAt b z) ψ₂ - phaseOracle b ψ₂‖ =
        2 * ‖ctrlProj z ψ₂‖ := by
      rw [phaseOracle_flipAt_sub, norm_smul]
      cases b z <;> simp
    calc ‖phaseOracle (flipAt b z) ψ₁ - phaseOracle b ψ₂‖
        ≤ ‖phaseOracle (flipAt b z) ψ₁ - phaseOracle (flipAt b z) ψ₂‖ +
            ‖phaseOracle (flipAt b z) ψ₂ - phaseOracle b ψ₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖ψ₁ - ψ₂‖ + 2 * ‖ctrlProj z ψ₂‖ := by
          rw [← map_sub, norm_phaseOracle, hdiff]
      _ ≤ 2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ + 2 * ‖ctrlProj z ψ₂‖ := by
          linarith

/-- Pointwise square-root query-weight sensitivity under flipping coordinate `z`
(TR26-360 Appendix B.2): `√w_{t,z}(b^z) ≤ √w_{t,z}(b) + 2 ∑_{j < t} √w_{j,z}(b)`. -/
private theorem sqrt_queryProb_flipAt_le {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (z : Fin N) (t : ℕ) :
    ‖ctrlProj z (run U ψ₀ (flipAt b z) t)‖ ≤
      ‖ctrlProj z (run U ψ₀ b t)‖ + 2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ := by
  have h1 : ‖ctrlProj z (run U ψ₀ (flipAt b z) t)‖ - ‖ctrlProj z (run U ψ₀ b t)‖ ≤
      ‖ctrlProj z (run U ψ₀ (flipAt b z) t) - ctrlProj z (run U ψ₀ b t)‖ :=
    norm_sub_norm_le _ _
  have h2 : ‖ctrlProj z (run U ψ₀ (flipAt b z) t) - ctrlProj z (run U ψ₀ b t)‖ ≤
      ‖run U ψ₀ (flipAt b z) t - run U ψ₀ b t‖ := by
    rw [← ctrlProj_sub]
    exact norm_ctrlProj_le z _
  linarith [norm_run_flipAt_sub_le U ψ₀ b z t]

/-- **Equation `eq:threshold-flip` of TR26-360 (Appendix B.2)**: for any unit initial state `ψ₀`
and any Boolean oracle `b`, `∑ z, w_{t,z}(b^z) ≤ (2 t + 1) ^ 2`. -/
theorem sum_queryProb_flipAt_le {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (b : Fin N → Bool) (t : ℕ) :
    ∑ z : Fin N, queryProb U ψ₀ (flipAt b z) t z ≤ (2 * (t : ℝ) + 1) ^ 2 := by
  let v : ℕ → EuclideanSpace ℝ (Fin N) := fun j =>
    WithLp.toLp 2 fun z => ‖ctrlProj z (run U ψ₀ b j)‖
  have hv_le : ∀ j : ℕ, ‖v j‖ ≤ 1 := fun j => by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    simpa [v, queryProb, Real.norm_eq_abs, sq_abs] using sum_queryProb_le_one U hψ₀ b j
  let w : EuclideanSpace ℝ (Fin N) := v t + (2 : ℝ) • ∑ j ∈ range t, v j
  have hw_norm : ‖w‖ ≤ 2 * (t : ℝ) + 1 := by
    calc ‖w‖ ≤ ‖v t‖ + ‖(2 : ℝ) • ∑ j ∈ range t, v j‖ := norm_add_le _ _
      _ = ‖v t‖ + 2 * ‖∑ j ∈ range t, v j‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ 1 + 2 * ∑ j ∈ range t, ‖v j‖ := by
          have hsum := norm_sum_le (range t) v
          linarith [hv_le t]
      _ ≤ 1 + 2 * ∑ _j ∈ range t, (1 : ℝ) := by
          gcongr with j _
          exact hv_le j
      _ = 2 * (t : ℝ) + 1 := by simp [Finset.sum_const]; ring
  have hpoint : ∀ z : Fin N,
      queryProb U ψ₀ (flipAt b z) t z ≤ ‖w.ofLp z‖ ^ 2 := fun z => by
    have hwz : w.ofLp z =
        ‖ctrlProj z (run U ψ₀ b t)‖ + 2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ := by
      simp [w, v, PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply]
    rw [queryProb, Real.norm_eq_abs, sq_abs, hwz]
    exact pow_le_pow_left₀ (norm_nonneg _) (sqrt_queryProb_flipAt_le U ψ₀ b z t) 2
  calc ∑ z : Fin N, queryProb U ψ₀ (flipAt b z) t z
      ≤ ∑ z : Fin N, ‖w.ofLp z‖ ^ 2 := Finset.sum_le_sum fun z _ => hpoint z
    _ = ‖w‖ ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
    _ ≤ (2 * (t : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2

/-! ### Grid thresholds, boundary mass, hybrid error, and `(2q + 1)`-wise independence -/

/-- Uniform grid threshold `τ (1 + j / M) ∈ [τ, 2 τ)` for `j : Fin M`. -/
noncomputable def thresholdGrid (τ : ℝ) (M : ℕ) (j : Fin M) : ℝ :=
  τ * (1 + (j.val : ℝ) / (M : ℝ))

/-- Every grid point lies in `[τ, 2 τ]` when `τ ≥ 0` and `M ≥ 1`. -/
theorem thresholdGrid_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) {M : ℕ} (hM : 0 < M) (j : Fin M) :
    τ ≤ thresholdGrid τ M j ∧ thresholdGrid τ M j ≤ 2 * τ := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hj_lt : (j.val : ℝ) ≤ M := by exact_mod_cast j.isLt.le
  unfold thresholdGrid
  constructor
  · have : (0 : ℝ) ≤ (j.val : ℝ) / M := by positivity
    nlinarith
  · have : (j.val : ℝ) / M ≤ 1 := (div_le_one hM0).mpr hj_lt
    nlinarith

/-- Boundary event `E_z(j) : |a z - r_j| ≤ γ` at coordinate `z`. -/
def boundaryEvent {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ) (γ : ℝ)
    (z : Fin N) (j : Fin M) : Prop :=
  |a z - thresholdGrid τ M j| ≤ γ

/-- Threshold oracle `b_r(z) = 1_{a(z) ≥ r_z}` induced by grid assignment `r : Fin N → Fin M`. -/
noncomputable def thresholdOracle {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ)
    (r : Fin N → Fin M) : Fin N → Bool :=
  open Classical in fun z => decide (thresholdGrid τ M (r z) ≤ a z)

/-- Updating threshold `r` at coordinate `z` either leaves `thresholdOracle` unchanged or flips
only bit `z`. -/
private theorem thresholdOracle_update_eq_or_flipAt {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ)
    (r : Fin N → Fin M) (z : Fin N) (j : Fin M) :
    thresholdOracle a τ M (Function.update r z j) = thresholdOracle a τ M r ∨
    thresholdOracle a τ M (Function.update r z j) = flipAt (thresholdOracle a τ M r) z := by
  classical
  by_cases h : decide (thresholdGrid τ M j ≤ a z) = decide (thresholdGrid τ M (r z) ≤ a z)
  · left; ext i; by_cases hi : i = z
    · subst hi; simp [thresholdOracle, h]
    · simp [thresholdOracle, hi]
  · right; ext i; by_cases hi : i = z
    · subst hi; simp only [thresholdOracle, Function.update_self, flipAt_same]
      cases h1 : decide (thresholdGrid τ M j ≤ a i) <;>
        cases h2 : decide (thresholdGrid τ M (r i) ≤ a i) <;> simp_all
    · simp [thresholdOracle, hi]

/-- **Boundary probability bound on the `M`-point grid**: for `τ > 0`, `M ≥ 1`, `γ ≥ 0`,
`Pr_{j ∈ Fin M}[|a z - τ(1 + j / M)| ≤ γ] ≤ 2 γ / τ + 2 / M`. -/
private theorem card_boundaryEvent_le {N : ℕ} (a : Fin N → ℝ) {τ γ : ℝ} {M : ℕ}
    (hτ : 0 < τ) (hM : 0 < M) (hγ : 0 ≤ γ) (z : Fin N)
    [DecidablePred (boundaryEvent a τ M γ z)] :
    ((univ.filter (boundaryEvent a τ M γ z)).card : ℝ) / (M : ℝ) ≤
      2 * γ / τ + 2 / (M : ℝ) := by
  set s := univ.filter (boundaryEvent a τ M γ z)
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases s.eq_empty_or_nonempty with hemp | hne
  · simp only [hemp, card_empty, Nat.cast_zero, zero_div]; positivity
  · set jMin : Fin M := s.min' hne
    set jMax : Fin M := s.max' hne
    have hmin_le : jMin.val ≤ jMax.val := Finset.min'_le s jMax (Finset.max'_mem s hne)
    have hcard_le : s.card ≤ jMax.val - jMin.val + 1 := by
      have h1 := Finset.card_le_card (show s ⊆ Finset.Icc jMin jMax from fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le s j hj, Finset.le_max' s j hj⟩)
      rw [Fin.card_Icc] at h1; omega
    have hgrid_diff : thresholdGrid τ M jMax - thresholdGrid τ M jMin ≤ 2 * γ := by
      have h1 := abs_le.mp (mem_filter.mp (Finset.min'_mem s hne)).2
      have h2 := abs_le.mp (mem_filter.mp (Finset.max'_mem s hne)).2
      linarith
    have hspan : τ * ((jMax.val - jMin.val : ℕ) : ℝ) / (M : ℝ) =
        thresholdGrid τ M jMax - thresholdGrid τ M jMin := by
      unfold thresholdGrid; rw [Nat.cast_sub hmin_le]; ring
    have hspan_le : ((jMax.val - jMin.val : ℕ) : ℝ) / (M : ℝ) ≤ 2 * γ / τ := by
      rw [div_le_div_iff₀ hM0 hτ]
      linarith [(div_le_iff₀ hM0).mp (hspan.le.trans hgrid_diff)]
    have hcardR : (s.card : ℝ) / (M : ℝ) ≤
        ((jMax.val - jMin.val : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hM0.le; cast_linarith [hcard_le]
    have h12 : (1 : ℝ) / (M : ℝ) ≤ 2 / (M : ℝ) := by gcongr; norm_num
    linarith

/-- Averaging any function `f : (Fin N → Fin M) → ℝ` over uniform `r` is invariant under replacing
coordinate `z` by an independent uniform `j : Fin M`. -/
private theorem expect_update_eq {N M : ℕ} [NeZero M] (z : Fin N) (f : (Fin N → Fin M) → ℝ) :
    (𝔼 r : Fin N → Fin M, 𝔼 j : Fin M, f (Function.update r z j)) =
      𝔼 r : Fin N → Fin M, f r := by
  let e : (Fin N → Fin M) × Fin M ≃ (Fin N → Fin M) × Fin M :=
    { toFun := fun p => (Function.update p.1 z p.2, p.1 z)
      invFun := fun p => (Function.update p.1 z p.2, p.1 z)
      left_inv := fun ⟨r, j⟩ =>
        Prod.ext (by ext i; by_cases hi : i = z <;> simp [hi]) (by simp)
      right_inv := fun ⟨r, j⟩ =>
        Prod.ext (by ext i; by_cases hi : i = z <;> simp [hi]) (by simp) }
  simp only [Fintype.expect_eq_sum_div_card, div_div, ← Finset.sum_div]
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv e (fun p => f (Function.update p.1 z p.2)) (fun p => f p.1) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ => Finset.sum_const _]
  simp only [Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_fin]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp

/-- **Equation `eq:threshold-mass` of TR26-360 (Appendix B.2)**: under uniform grid thresholds
`r : Fin N → Fin M`, the expected boundary query mass at step `t` is at most
`(2 γ / τ + 2 / M) * (1 + (2 t + 1) ^ 2)`. -/
theorem expect_boundary_queryProb_le {N M : ℕ} [NeZero M] {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (a : Fin N → ℝ) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (t : ℕ)
    [∀ z, DecidablePred (boundaryEvent a τ M γ z)] :
    (𝔼 r : Fin N → Fin M, ∑ z : Fin N,
      if boundaryEvent a τ M γ z (r z) then
        queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) ≤
      (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set lam : ℝ := 2 * γ / τ + 2 / (M : ℝ)
  have hlam0 : 0 ≤ lam := by positivity
  rw [Finset.expect_sum_comm]
  have hcoord : ∀ z : Fin N,
      (𝔼 r : Fin N → Fin M,
        if boundaryEvent a τ M γ z (r z) then
          queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) ≤
      lam * 𝔼 r : Fin N → Fin M,
        (queryProb U ψ₀ (thresholdOracle a τ M r) t z +
          queryProb U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z) := fun z => by
    rw [← expect_update_eq z]
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun r _ => ?_
    have hpt : ∀ j : Fin M,
        (if boundaryEvent a τ M γ z j then
          queryProb U ψ₀ (thresholdOracle a τ M (Function.update r z j)) t z else 0) ≤
        (if boundaryEvent a τ M γ z j then (1 : ℝ) else 0) *
          (queryProb U ψ₀ (thresholdOracle a τ M r) t z +
            queryProb U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z) := fun j => by
      split_ifs
      · rw [one_mul]
        rcases thresholdOracle_update_eq_or_flipAt a τ M r z j with heq | heq
        · rw [heq]; linarith [queryProb_nonneg U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z]
        · rw [heq]; linarith [queryProb_nonneg U ψ₀ (thresholdOracle a τ M r) t z]
      · simp
    calc (𝔼 j : Fin M,
            if boundaryEvent a τ M γ z (Function.update r z j z) then
              queryProb U ψ₀ (thresholdOracle a τ M (Function.update r z j)) t z else 0)
        ≤ 𝔼 j : Fin M,
            (if boundaryEvent a τ M γ z j then (1 : ℝ) else 0) *
              (queryProb U ψ₀ (thresholdOracle a τ M r) t z +
                queryProb U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z) := by
          refine Finset.expect_le_expect fun j _ => ?_
          simpa [Function.update_self] using hpt j
      _ = (𝔼 j : Fin M, if boundaryEvent a τ M γ z j then (1 : ℝ) else 0) *
            (queryProb U ψ₀ (thresholdOracle a τ M r) t z +
              queryProb U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z) := by
          rw [Finset.expect_mul]
      _ ≤ lam * (queryProb U ψ₀ (thresholdOracle a τ M r) t z +
            queryProb U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z) := by
          refine mul_le_mul_of_nonneg_right ?_
            (add_nonneg (queryProb_nonneg _ _ _ _ _) (queryProb_nonneg _ _ _ _ _))
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole]
          exact card_boundaryEvent_le a hτ hM hγ z
  calc ∑ z : Fin N, (𝔼 r : Fin N → Fin M,
          if boundaryEvent a τ M γ z (r z) then
            queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0)
      ≤ ∑ z : Fin N, lam * 𝔼 r : Fin N → Fin M,
          (queryProb U ψ₀ (thresholdOracle a τ M r) t z +
            queryProb U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z) :=
        Finset.sum_le_sum fun z _ => hcoord z
    _ = lam * 𝔼 r : Fin N → Fin M,
          (∑ z : Fin N, queryProb U ψ₀ (thresholdOracle a τ M r) t z +
            ∑ z : Fin N, queryProb U ψ₀ (flipAt (thresholdOracle a τ M r) z) t z) := by
        rw [← Finset.mul_sum, ← Finset.expect_sum_comm]
        congr 1; refine Finset.expect_congr rfl fun r _ => Finset.sum_add_distrib
    _ ≤ lam * (1 + (2 * (t : ℝ) + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hlam0
        refine (Finset.expect_le_expect fun r _ => add_le_add
          (sum_queryProb_le_one U hψ₀ (thresholdOracle a τ M r) t)
          (sum_queryProb_flipAt_le U hψ₀ (thresholdOracle a τ M r) t)).trans_eq ?_
        simp

/-- Finite Jensen inequality for square root: for any nonnegative `f : ι → ℝ` on a nonempty
`Fintype ι`, `𝔼 x, √(f x) ≤ √(𝔼 x, f x)`. -/
private theorem expect_sqrt_le_sqrt_expect {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x : ι, Real.sqrt (f x)) ≤ Real.sqrt (𝔼 x : ι, f x) := by
  have h1 : 0 ≤ 𝔼 x : ι, Real.sqrt (f x) :=
    Finset.expect_nonneg fun x _ => Real.sqrt_nonneg _
  have h2 : 0 ≤ 𝔼 x : ι, f x := Finset.expect_nonneg fun x _ => hf x
  refine (Real.le_sqrt h1 h2).mpr ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun x => Real.sqrt (f x))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ x : ι, Real.sqrt (f x) ^ 2 = ∑ x : ι, f x :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hf x)
  rw [hsq] at hcs
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Fintype.expect_eq_sum_div_card, div_pow]
  rw [div_le_div_iff₀ (by positivity) hcard]
  nlinarith

/-- **Hybrid simulation error bound (TR26-360 Lemma 7.3 / `lem:random-thresholds`, Appendix B.2)**:
if a `q`-query simulated state sequence `ψSim r t` starts at `U 0 ψ₀` and incurs per-step
oracle error at most `2 * √(∑ z, (if E_z (r z) then 1 else β) * w_{t,z}(b_r))`, then its expected
final distance from `run U ψ₀ (thresholdOracle a τ M r) q` is at most
`2 * ∑ t ∈ range q, √(λ * (1 + (2 t + 1) ^ 2) + β)`. -/
theorem randomThreshold_hybrid_error_le {N M : ℕ} [NeZero M] {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (a : Fin N → ℝ) {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    [∀ z, DecidablePred (boundaryEvent a τ M γ z)]
    (ψSim : (Fin N → Fin M) → ℕ → State N W)
    (hinit : ∀ r, ψSim r 0 = U 0 ψ₀)
    (hstep : ∀ r t, ‖ψSim r (t + 1) - run U ψ₀ (thresholdOracle a τ M r) (t + 1)‖ ≤
      ‖ψSim r t - run U ψ₀ (thresholdOracle a τ M r) t‖ +
      2 * Real.sqrt (∑ z : Fin N,
        (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
          queryProb U ψ₀ (thresholdOracle a τ M r) t z))
    (q : ℕ) :
    (𝔼 r : Fin N → Fin M, ‖ψSim r q - run U ψ₀ (thresholdOracle a τ M r) q‖) ≤
      2 * ∑ t ∈ range q,
        Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) := by
  have htele : ∀ r : Fin N → Fin M,
      ‖ψSim r q - run U ψ₀ (thresholdOracle a τ M r) q‖ ≤
        2 * ∑ t ∈ range q, Real.sqrt (∑ z : Fin N,
          (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
            queryProb U ψ₀ (thresholdOracle a τ M r) t z) := by
    intro r
    induction q with
    | zero => simp [run, hinit]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep r k]
  calc (𝔼 r : Fin N → Fin M, ‖ψSim r q - run U ψ₀ (thresholdOracle a τ M r) q‖)
      ≤ 𝔼 r : Fin N → Fin M, 2 * ∑ t ∈ range q, Real.sqrt (∑ z : Fin N,
          (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
            queryProb U ψ₀ (thresholdOracle a τ M r) t z) :=
        Finset.expect_le_expect fun r _ => htele r
    _ = 2 * ∑ t ∈ range q, 𝔼 r : Fin N → Fin M, Real.sqrt (∑ z : Fin N,
          (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
            queryProb U ψ₀ (thresholdOracle a τ M r) t z) := by
        rw [← Finset.mul_expect, Finset.expect_sum_comm]
    _ ≤ 2 * ∑ t ∈ range q,
          Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by norm_num)
        have hnn : ∀ r : Fin N → Fin M,
            0 ≤ ∑ z : Fin N, (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
              queryProb U ψ₀ (thresholdOracle a τ M r) t z := fun r =>
          Finset.sum_nonneg fun z _ => mul_nonneg (by split_ifs <;> linarith)
            (queryProb_nonneg _ _ _ _ _)
        refine (expect_sqrt_le_sqrt_expect _ hnn).trans (Real.sqrt_le_sqrt ?_)
        have hsplit : ∀ r : Fin N → Fin M,
            (∑ z : Fin N, (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
              queryProb U ψ₀ (thresholdOracle a τ M r) t z) ≤
            (∑ z : Fin N, if boundaryEvent a τ M γ z (r z) then
              queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) + β := fun r => by
          have h1 : (∑ z : Fin N, (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
              queryProb U ψ₀ (thresholdOracle a τ M r) t z) ≤
            (∑ z : Fin N, if boundaryEvent a τ M γ z (r z) then
              queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) +
            β * ∑ z : Fin N, queryProb U ψ₀ (thresholdOracle a τ M r) t z := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun z _ => ?_
            split_ifs
            · have := queryProb_nonneg U ψ₀ (thresholdOracle a τ M r) t z
              nlinarith
            · linarith
          have h2 : β * ∑ z : Fin N, queryProb U ψ₀ (thresholdOracle a τ M r) t z ≤ β := by
            have := sum_queryProb_le_one U hψ₀ (thresholdOracle a τ M r) t
            nlinarith
          linarith
        calc (𝔼 r : Fin N → Fin M, ∑ z : Fin N,
                (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
                  queryProb U ψ₀ (thresholdOracle a τ M r) t z)
            ≤ 𝔼 r : Fin N → Fin M,
                ((∑ z : Fin N, if boundaryEvent a τ M γ z (r z) then
                  queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) + β) :=
              Finset.expect_le_expect fun r _ => hsplit r
          _ = (𝔼 r : Fin N → Fin M, ∑ z : Fin N, if boundaryEvent a τ M γ z (r z) then
                queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) + β := by
              rw [Finset.expect_add_distrib]; simp
          _ ≤ (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β := by
              gcongr
              exact expect_boundary_queryProb_le U hψ₀ a hτ hγ t

/-- **Explicit parameter choice for `lem:random-thresholds` (TR26-360 Appendix B.2)**:
choosing `γ = τ ξ ^ 2 / (128 (q + 1) ^ 4)`, `β = ξ ^ 2 / (32 (q + 1) ^ 2)`, and
`M ≥ 128 (q + 1) ^ 4 / ξ ^ 2` guarantees `2 ∑_{t < q} √(λ (1 + (2 t + 1) ^ 2) + β) ≤ ξ`. -/
theorem randomThreshold_params_le {q M : ℕ} {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ)
    (hM : 128 * ((q + 1 : ℕ) : ℝ) ^ 4 / ξ ^ 2 ≤ (M : ℝ)) :
    let γ := τ * ξ ^ 2 / (128 * ((q + 1 : ℕ) : ℝ) ^ 4)
    let β := ξ ^ 2 / (32 * ((q + 1 : ℕ) : ℝ) ^ 2)
    2 * ∑ t ∈ range q,
      Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) ≤ ξ := by
  intro γ β
  set Q : ℝ := ((q + 1 : ℕ) : ℝ)
  have hQ_pos : 0 < Q := by positivity
  have hQ_ge1 : 1 ≤ Q := by dsimp only [Q]; exact_mod_cast Nat.succ_pos q
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hlam : 2 * γ / τ + 2 / (M : ℝ) ≤ ξ ^ 2 / (32 * Q ^ 4) := by
    have h1 : 2 * γ / τ = ξ ^ 2 / (64 * Q ^ 4) := by
      dsimp only [γ]; field_simp; ring
    have h2 : 2 / (M : ℝ) ≤ ξ ^ 2 / (64 * Q ^ 4) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have hM' := (div_le_iff₀ (by positivity : (0 : ℝ) < ξ ^ 2)).mp hM
      linarith
    have hadd : ξ ^ 2 / (64 * Q ^ 4) + ξ ^ 2 / (64 * Q ^ 4) = ξ ^ 2 / (32 * Q ^ 4) := by ring
    linarith
  have hterm : ∀ t ∈ range q,
      Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) ≤
        ξ / (2 * Q) := fun t ht => by
    have ht_lt : t < q := mem_range.mp ht
    have h2t : 2 * (t : ℝ) + 1 ≤ 2 * Q := by
      dsimp only [Q]; cast_linarith [ht_lt]
    have hquad : 1 + (2 * (t : ℝ) + 1) ^ 2 ≤ 5 * Q ^ 2 := by
      have hsq : (2 * (t : ℝ) + 1) ^ 2 ≤ (2 * Q) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2t 2
      nlinarith
    have hrad : (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β ≤
        (ξ / (2 * Q)) ^ 2 := by
      have hprod : (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) ≤
          (ξ ^ 2 / (32 * Q ^ 4)) * (5 * Q ^ 2) :=
        mul_le_mul hlam hquad (by positivity) (by positivity)
      have hsimp : (ξ ^ 2 / (32 * Q ^ 4)) * (5 * Q ^ 2) + β =
          (3 / 16 : ℝ) * (ξ ^ 2 / Q ^ 2) := by
        dsimp only [β]; field_simp; ring
      have hrhs : (ξ / (2 * Q)) ^ 2 = (1 / 4 : ℝ) * (ξ ^ 2 / Q ^ 2) := by ring
      have hpos : (0 : ℝ) ≤ ξ ^ 2 / Q ^ 2 := by positivity
      linarith
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  calc 2 * ∑ t ∈ range q,
        Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β)
      ≤ 2 * ∑ _t ∈ range q, (ξ / (2 * Q)) := by
        gcongr with t ht; exact hterm t ht
    _ = 2 * ((q : ℝ) * (ξ / (2 * Q))) := by simp [Finset.sum_const]
    _ ≤ ξ := by
        have hqQ : (q : ℝ) ≤ Q := by dsimp only [Q]; cast_linarith
        have : 2 * ((q : ℝ) * (ξ / (2 * Q))) = ((q : ℝ) / Q) * ξ := by field_simp
        rw [this]
        have hdiv : (q : ℝ) / Q ≤ 1 := (div_le_one hQ_pos).mpr hqQ
        nlinarith

/-! ### `(2 q + 1)`-wise independence sufficiency (Appendix B.2) -/

/-- `queryProb U ψ₀ b t z` as a function of the Boolean oracle `b` has multilinear degree at most
`2 * t` (direct corollary of `Cslib.Quantum.measureProb_run_mem_lowDegree`). -/
private theorem queryProb_mem_lowDegree {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (t : ℕ) (z : Fin N) :
    (fun b => queryProb U ψ₀ b t z) ∈ lowDegree ℝ (Fin N) (2 * t) := by
  classical
  let S : Finset (Fin N × Bool × W) := univ.filter fun (i, c, _) => i = z ∧ c = true
  have heq : (fun b => queryProb U ψ₀ b t z) = fun b => measureProb (run U ψ₀ b t) S := by
    ext b
    unfold queryProb measureProb
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun ⟨i, c, w⟩ hp => ?_
      have ⟨hi, hc⟩ := (mem_filter.mp hp).2
      simp [ctrlProj, hi, hc]
    · intro ⟨i, c, w⟩ _ hp
      have hnot : ¬ (i = z ∧ c = true) := by simpa [S] using hp
      simp [ctrlProj, hnot]
  rw [heq]
  exact measureProb_run_mem_lowDegree U ψ₀ t S

/-- A function `f : (Fin N → α) → ℝ` depends only on coordinates in `S : Finset (Fin N)`. -/
@[expose] def DependsOnlyOn {N : ℕ} {α : Type*} (S : Finset (Fin N))
    (f : (Fin N → α) → ℝ) : Prop :=
  ∀ r₁ r₂ : Fin N → α, (∀ i ∈ S, r₁ i = r₂ i) → f r₁ = f r₂

/-- A probability weight `w : (Fin N → Fin M) → ℝ` is `k`-wise uniform if its expectation agrees
with the uniform distribution on every function depending on at most `k` coordinates. -/
@[expose] def IsKWiseUniform {N M : ℕ} (k : ℕ) (w : (Fin N → Fin M) → ℝ) : Prop :=
  (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧
    ∀ (S : Finset (Fin N)), S.card ≤ k → ∀ f : (Fin N → Fin M) → ℝ,
      DependsOnlyOn S f → ∑ r, w r * f r = 𝔼 r : Fin N → Fin M, f r

/-- **Sufficiency of `(2 q + 1)`-wise independent thresholds (TR26-360 Appendix B.2)**:
for ANY `(2 q + 1)`-wise uniform threshold distribution `w` on `Fin N → Fin M` and ANY `t ≤ q`,
the expected boundary query mass under `w` equals the fully independent expectation, and hence
obeys the exact same bound `(2 γ / τ + 2 / M) * (1 + (2 t + 1) ^ 2)`. -/
theorem expect_boundary_queryProb_eq_of_kWiseUniform {N M q t : ℕ} [NeZero M]
    {W : Type*} [Fintype W] (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (a : Fin N → ℝ) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (htq : t ≤ q)
    [∀ z, DecidablePred (boundaryEvent a τ M γ z)]
    {w : (Fin N → Fin M) → ℝ} (hw : IsKWiseUniform (2 * q + 1) w) :
    (∑ r : Fin N → Fin M, w r * ∑ z : Fin N,
      if boundaryEvent a τ M γ z (r z) then
        queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) =
    (𝔼 r : Fin N → Fin M, ∑ z : Fin N,
      if boundaryEvent a τ M γ z (r z) then
        queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) ∧
    (∑ r : Fin N → Fin M, w r * ∑ z : Fin N,
      if boundaryEvent a τ M γ z (r z) then
        queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) ≤
      (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) := by
  have heq :
      (∑ r : Fin N → Fin M, w r * ∑ z : Fin N,
        if boundaryEvent a τ M γ z (r z) then
          queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) =
      (𝔼 r : Fin N → Fin M, ∑ z : Fin N,
        if boundaryEvent a τ M γ z (r z) then
          queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hdeg := queryProb_mem_lowDegree U ψ₀ t z
    let ind : (Fin N → Fin M) → ℝ := fun r => if boundaryEvent a τ M γ z (r z) then 1 else 0
    have hprod_eq : ∀ (g : (Fin N → Bool) → ℝ), g ∈ lowDegree ℝ (Fin N) (2 * t) →
        (∑ r : Fin N → Fin M, w r * (ind r * g (thresholdOracle a τ M r))) =
          𝔼 r : Fin N → Fin M, (ind r * g (thresholdOracle a τ M r)) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨S, hS, rfl⟩ := hm
        have hS' : S.card ≤ 2 * t := hS
        have hcard : (insert z S).card ≤ 2 * q + 1 :=
          (Finset.card_insert_le z S).trans (by omega)
        refine hw.2.2 (insert z S) hcard _ fun r₁ r₂ hr => ?_
        have hz : r₁ z = r₂ z := hr z (Finset.mem_insert_self z S)
        have hmon : monomial ℝ S (thresholdOracle a τ M r₁) =
            monomial ℝ S (thresholdOracle a τ M r₂) := by
          simp only [monomial_apply]
          congr 1
          refine propext ⟨fun h i hi => ?_, fun h i hi => ?_⟩
          · have hi' := hr i (Finset.mem_insert_of_mem hi)
            simpa [thresholdOracle, hi'] using h i hi
          · have hi' := hr i (Finset.mem_insert_of_mem hi)
            simpa [thresholdOracle, hi'] using h i hi
        simp [ind, hz, hmon]
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.expect_add_distrib]
        rw [ih₁, ih₂]
      | smul c g₁ _ ih =>
        have hL : (∑ r : Fin N → Fin M, w r * (ind r * (c • g₁) (thresholdOracle a τ M r))) =
            c * ∑ r : Fin N → Fin M, w r * (ind r * g₁ (thresholdOracle a τ M r)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hR : (𝔼 r : Fin N → Fin M, ind r * (c • g₁) (thresholdOracle a τ M r)) =
            c * 𝔼 r : Fin N → Fin M, ind r * g₁ (thresholdOracle a τ M r) := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun r _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hL, hR, ih]
    have hfinal := hprod_eq _ hdeg
    convert hfinal using 2 with r
    · simp only [ind]; split_ifs <;> ring
    · simp only [ind]; split_ifs <;> ring
  exact ⟨heq, heq.le.trans (expect_boundary_queryProb_le U hψ₀ a hτ hγ t)⟩

end Cslib.Complexity.Quantum.WorstToAverage
