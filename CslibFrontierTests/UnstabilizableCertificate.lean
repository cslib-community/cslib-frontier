/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.UnstabilizableCertificate
import Mathlib.LinearAlgebra.Matrix.Integer

/-! # Tests for certificates that no feedback removes an instability

The plant has two subsystems in cascade. States `x₁, x₂` form an unstable oscillator
`ẋ₁ = x₁ / 2 + x₂`, `ẋ₂ = -x₁ + x₂ / 2` (eigenvalues `1/2 ± i`), and `x₃` is a stable
subsystem `ẋ₃ = -x₃ + x₁ + u` driven by the oscillator and by the actuator. The actuator sits on
the stable subsystem, so it never reaches the oscillator.

* `plantCert`: `W` selects `(x₁, x₂)` (`r = 2`, a complex pair), `A_u` is the oscillator,
  `P = -1`, rate `1/2` with a zero residual. It is accepted, so every gain `K` leaves an
  eigenvalue with `re μ ≥ 1/2`, and every closed loop from `x₀ = (1, 0, 0)` has
  `‖x‖ ≥ C exp (t / 2)`.
* The same plant with the actuator moved to `x₁`: the certificate is rejected (`W B ≠ 0`), and
  the gain `K = (-3, 5/4, 0)` places the oscillator's eigenvalues at `-1`; a Lyapunov certificate
  for `A + B K` proves exponential stability of the closed loop.
* `exists_cert_sqrt`: a plant whose unreached unstable mode is `√2`, with the irrational left
  eigenvector `(1, √2, 0)`. No certificate is written by hand: one with positive rate exists by
  the completeness theorem `UnstabilizableCert.exists_check_iff_exists_re_pos`.
* `stableCert`: the scalar stable plant `ẋ = -x` with a certificate of rate `-1`. Its instability
  part is accepted, but the checker rejects the negative rate.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UnstabilizableCertificate

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-- The plant: an unstable oscillator `(x₁, x₂)` driving a stable `x₃`. -/
def Aplant : List (List ℚ) := [[(1/2 : ℚ), 1, 0], [-1, (1/2 : ℚ), 0], [1, 0, -1]]

/-- The actuator on the stable subsystem `x₃`. -/
def Bplant : List (List ℚ) := [[0], [0], [1]]

/-- `W` selects `(x₁, x₂)`; `A_u` is the oscillator; `P = -1` with rate `1/2`, so the shifted
residual is `0` (witness `L = 1`, `d = 0`); `z₀ = (1, 0)` and `x₀ = (1, 0, 0)`. -/
def plantCert : UnstabilizableCert where
  dim := 2
  W := [[1, 0, 0], [0, 1, 0]]
  Au := [[(1/2 : ℚ), 1], [-1, (1/2 : ℚ)]]
  P := [[-1, 0], [0, -1]]
  inst := ⟨(1/2 : ℚ), [1, 0], ⟨[[1], [0, 1]], [0, 0]⟩⟩
  x₀ := [1, 0, 0]

theorem plantCert_check : plantCert.check 3 1 Aplant Bplant = true := by decide +kernel

/-- No static gain stabilizes the plant: `A + B K` keeps an eigenvalue with `re μ ≥ 1/2`. -/
example (K : Matrix (Fin 1) (Fin 3) ℝ) :
    ∃ μ ∈ spectrum ℂ ((realOfRows 3 3 Aplant + realOfRows 3 1 Bplant * K).map
      (algebraMap ℝ ℂ)), (1/2 : ℝ) ≤ μ.re := by
  simpa [plantCert] using
    UnstabilizableCert.exists_mem_spectrum_add_mul_le_re_of_check plantCert_check K

/-- The plant as an `LTISystem`, with no outputs. -/
noncomputable def plant : LTISystem (Fin 3) (Fin 1) (Fin 0) :=
  ⟨realOfRows 3 3 Aplant, realOfRows 3 1 Bplant, 0, 0⟩

/-- No controller stabilizes the plant: one constant `C > 0` bounds `‖x‖` from below by
`C exp (t / 2)` along every solution from `x₀ = (1, 0, 0)`, for every input. -/
example : ∃ C > 0, ∀ (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin 3 → ℝ),
    plant.IsSolutionOn u x (Ici 0) → x 0 = realOfList 3 [1, 0, 0] → ∀ t : ℝ, 0 ≤ t →
      C * Real.exp (1/2 * t) ≤ ‖WithLp.toLp 2 (x t)‖ := by
  obtain ⟨C, hC, h⟩ := UnstabilizableCert.exists_forall_le_norm_of_check plantCert_check
  refine ⟨C, hC, fun u x hx hx₀ t ht => ?_⟩
  exact (h plant rfl rfl u x hx hx₀ t ht).trans_eq' (by norm_num [plantCert])

/-- The hypotheses are satisfiable: every continuous input has a solution from `x₀`, so the bound
holds for its variation-of-constants curve. -/
example (u : ℝ → Fin 1 → ℝ) (hu : ContinuousOn u (Ici 0)) :
    ∃ x : ℝ → Fin 3 → ℝ, plant.IsSolutionOn u x (Ici 0) ∧ x 0 = realOfList 3 [1, 0, 0] :=
  ⟨_, plant.isSolutionOn_Ici (realOfList 3 [1, 0, 0]) hu, by simp⟩

/-! ### The actuator moved onto the oscillator -/

/-- The actuator on `x₁`. -/
def Bmoved : List (List ℚ) := [[1], [0], [0]]

/-- The certificate is rejected: `W B ≠ 0`. -/
theorem plantCert_check_moved : plantCert.check 3 1 Aplant Bmoved = false := by decide +kernel

/-- The gain `u = -3 x₁ + (5/4) x₂`, which puts both oscillator eigenvalues at `-1`. -/
def Kmoved : List (List ℚ) := [[-3, (5/4 : ℚ), 0]]

/-- The rows of the closed-loop matrix `A + B K`. -/
def Aclosed : List (List ℚ) := rowsMap₂ (· + ·) 3 3 Aplant (rowsMul 3 1 3 Bmoved Kmoved)

/-- The solution of `(A + B K)ᵀ P + P (A + B K) = -1`, computed exactly. -/
def Pclosed : List (List ℚ) :=
  [[(43/64 : ℚ), (-143/128 : ℚ), (1/16 : ℚ)], [(-143/128 : ℚ), (1031/256 : ℚ), (9/32 : ℚ)],
    [(1/16 : ℚ), (9/32 : ℚ), (1/2 : ℚ)]]

/-- `LDLᵀ` witnesses for `P` and for the residual `1`. -/
def closedCert : LyapunovCert :=
  ⟨⟨[[1], [(-143/86 : ℚ), 1], [(4/43 : ℚ), (1060/5971 : ℚ), 1]],
      [(43/64 : ℚ), (5971/2752 : ℚ), (5085/11942 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1]], [1, 1, 1]⟩⟩

theorem closedCert_check : closedCert.check 3 Aclosed Pclosed = true := by decide +kernel

/-- With the actuator moved, the gain stabilizes the plant: `ẋ = (A + B K) x` is exponentially
stable. -/
example : (toEuclideanCLM (𝕜 := ℝ) (realOfRows 3 3 Aplant +
    realOfRows 3 1 Bmoved * realOfRows 1 3 Kmoved)).IsExponentiallyStable := by
  have e : ofLists 3 3 Aclosed = ofLists 3 3 Aplant + ofLists 3 1 Bmoved * ofLists 1 3 Kmoved := by
    rw [← ofLists_rowsMul, Aclosed, ofLists_rowsMap₂]
    rfl
  have h := LyapunovCert.isExponentiallyStable_of_check closedCert_check
  rwa [e, Matrix.map_add _ Rat.cast_add, map_mul_ratCast] at h

/-! ### An irrational uncontrollable mode -/

/-- The oscillator replaced by the saddle `ẋ₁ = 2 x₂`, `ẋ₂ = x₁` (eigenvalues `±√2`), decoupled
from the stable `ẋ₃ = -x₃ + u`; the actuator is `Bplant`. -/
def Asqrt : List (List ℚ) := [[0, 2, 0], [1, 0, 0], [0, 0, -1]]

/-- `√2 · √2 = 2` in `ℂ`. -/
private theorem sqrt_two_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **A certificate from completeness.** The mode `√2` is not reached: `(1, √2, 0)` is a left
eigenvector of `A` for `√2` with `wᵀ B = 0`. Both are irrational, so the rank-one construction of
the module docstring supplies no data, but an accepted certificate with positive rate exists. -/
theorem exists_cert_sqrt :
    ∃ c : UnstabilizableCert, c.check 3 1 Asqrt Bplant = true ∧ 0 < c.inst.rate := by
  refine UnstabilizableCert.exists_check_iff_exists_re_pos.2 ⟨by decide +kernel, by decide +kernel,
    (Real.sqrt 2 : ℂ), by simp, ![1, (Real.sqrt 2 : ℂ), 0], fun h => by simpa using congrFun h 0,
    ?_, ?_⟩
  · ext j
    fin_cases j <;>
      simp [Asqrt, vecMul, dotProduct, Fin.sum_univ_three, ofLists_apply, ofList_apply,
        sqrt_two_mul_self]
  · ext j
    fin_cases j
    simp [Bplant, vecMul, dotProduct, Fin.sum_univ_three, ofLists_apply, ofList_apply]

/-! ### A negative rate is rejected -/

/-- A certificate for the stable scalar plant `A = -1`, `B = 0`: `W = 1`, `A_u = -1`, `P = -1`,
rate `-1`, `x₀ = z₀ = 1`. The energy is `-1` and the shifted residual is `0` (witness `L = 1`,
`d = 0`), but `A + B K = -1` is Hurwitz for every `K`. -/
def stableCert : UnstabilizableCert where
  dim := 1
  W := [[1]]
  Au := [[-1]]
  P := [[-1]]
  inst := ⟨-1, [1], ⟨[[1]], [0]⟩⟩
  x₀ := [1]

/-- The instability part alone is accepted: rate `-1` passes `InstabilityCert.check`. -/
theorem stableCert_inst_check : stableCert.inst.check 1 [[-1]] [[-1]] = true := by
  decide +kernel

/-- The certificate is rejected, because its rate is negative. -/
theorem stableCert_check : stableCert.check 1 1 [[-1]] [[0]] = false := by decide +kernel

end CslibFrontierTests.UnstabilizableCertificate
