/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection
public import CslibFrontier.Foundations.Analysis.ODE.AcyclicStabilityStages

/-!
# Decay certificates of the stages bound a cascade

The explicit bounds for cascades (`LTISystem.norm_le_series`, `LTISystem.norm_le_series_of_lt`,
`Matrix.norm_le_of_sigma_stages`) take, for each stage, a decay bound
`‖x t‖ ≤ M exp (-α t) ‖x 0‖` for every trajectory of `ẋ = A x` in the Euclidean norm. This file
derives that hypothesis, with explicit constants, from the decay certificates of
`CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate`, so that a cascade of certified
stages gets an explicit bound with no certificate for the composite.

## Which certificates give the stage hypothesis

* A decay certificate (`Cslib.LinearAlgebra.DecayCert`, or the sparse checker, both of which
  establish `Cslib.LinearAlgebra.DecayInequalities`) proves `Aᵀ P + P A + 2 α P ⪯ 0` and
  `lo 1 ⪯ P ⪯ hi 1` with rational `α`, `lo`, `hi`. The resulting bound
  `‖x t‖ ≤ √(hi / lo) exp (-α t) ‖x 0‖` was proved inside
  `DecayInequalities.isExponentiallyStable` but only stated existentially; it is stated here
  (`DecayInequalities.norm_le`), with the rational variant `DecayInequalities.norm_le_of_le_sq`
  for any rational `M` with `hi / lo ≤ M ^ 2`.
* A Lyapunov certificate (`Cslib.LinearAlgebra.LyapunovCert`) proves `P ≻ 0` and
  `Aᵀ P + P A ≺ 0` without rational bounds on the spectrum of `P` or a rate, so it gives
  exponential stability with unnamed constants only (as does
  `Matrix.exists_norm_le_exp_of_posDef`, whose constant involves the operator norm of `P` and an
  unnamed lower bound). A shifted Lyapunov certificate bounds the spectrum
  (`LyapunovCert.re_lt_of_check_shiftRows`), which gives a rate but no constant.

## Cascades of rational models

`Cslib.LinearAlgebra.RatLTI.norm_le_series` and `RatLTI.norm_le_series_of_lt` restate the cascade
bounds for the composite `G₁.series G₂`, whose state `Fin (n₁ + n₂)` relabels
`Fin n₁ ⊕ Fin n₂` (`RatLTI.toSystem_series`, `Matrix.norm_le_of_submatrix_equiv`).

## Main results

* `Cslib.LinearAlgebra.DecayInequalities.norm_le`,
  `Cslib.LinearAlgebra.DecayInequalities.norm_le_of_le_sq`
* `Cslib.LinearAlgebra.RatLTI.norm_le_series`, `Cslib.LinearAlgebra.RatLTI.norm_le_series_of_lt`
-/

public section

open Set Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

namespace DecayInequalities

variable {n m p : ℕ} {S : LTISystem (Fin n) (Fin m) (Fin p)} {P : Matrix (Fin n) (Fin n) ℝ}
  {k : DecayConstants} {τ : ℚ}

/-- **A decay certificate gives the stage hypothesis.** Every trajectory of `ẋ = A x` on
`[0, ∞)` has `‖x t‖ ≤ √(hi / lo) exp (-α t) ‖x 0‖` in the Euclidean norm, with the rational
constants `hi / lo` and `α` of the certificate. -/
theorem norm_le (h : DecayInequalities S P k τ) :
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n), (toEuclideanCLM (𝕜 := ℝ) S.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ √((k.hi / k.lo : ℚ) : ℝ) * Real.exp (-((k.α : ℝ) * t)) * ‖x 0‖ := by
  have hq : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := fun y => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  intro x hx t ht
  have hx' := (isTrajectoryOn_toEuclideanCLM_iff (A := S.A)
    (x := fun t => (x t).ofLp) (s := Ici 0)).1 (by simpa using hx)
  have hb := h.dotProduct_self_le hx' ht
  rw [← hq, ← hq] at hb
  have hhl : (0 : ℝ) ≤ ((k.hi / k.lo : ℚ) : ℝ) := by
    exact_mod_cast div_nonneg (h.lo_pos.le.trans h.lo_le_hi) h.lo_pos.le
  have hr : 0 ≤ √((k.hi / k.lo : ℚ) : ℝ) * Real.exp (-((k.α : ℝ) * t)) * ‖x 0‖ := by
    positivity
  refine pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero |>.1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hhl, ← Real.exp_natCast_mul]
  convert hb using 3
  · push_cast; ring
  · push_cast; ring_nf

/-- **The stage hypothesis with a rational constant.** If `hi / lo ≤ M ^ 2` with `M ≥ 0`
rational, every trajectory of `ẋ = A x` on `[0, ∞)` has `‖x t‖ ≤ M exp (-α t) ‖x 0‖`. -/
theorem norm_le_of_le_sq (h : DecayInequalities S P k τ) {M : ℚ} (hM : 0 ≤ M)
    (hhl : k.hi / k.lo ≤ M ^ 2) :
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n), (toEuclideanCLM (𝕜 := ℝ) S.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ (M : ℝ) * Real.exp (-((k.α : ℝ) * t)) * ‖x 0‖ := by
  intro x hx t ht
  refine (h.norm_le x hx t ht).trans ?_
  have : √((k.hi / k.lo : ℚ) : ℝ) ≤ M := Real.sqrt_le_iff.2
    ⟨by exact_mod_cast hM, by exact_mod_cast hhl⟩
  gcongr

end DecayInequalities

namespace RatLTI

variable {n₁ n₂ m p q : ℕ}

/-- **An explicit decay bound for a cascade of rational models**, at the rate of the slower
stage with a factor `t`: `LTISystem.norm_le_series` for the composite `G₁.series G₂` on
`Fin (n₁ + n₂)`. -/
theorem norm_le_series {G₁ : RatLTI n₁ m p} {G₂ : RatLTI n₂ p q} {M₁ M₂ α₁ α₂ k : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, (G₂.toSystem.B * G₁.toSystem.C) i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ (Fin n₁),
      (toEuclideanCLM (𝕜 := ℝ) G₁.toSystem.A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ (Fin n₂),
      (toEuclideanCLM (𝕜 := ℝ) G₂.toSystem.A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (x : ℝ → EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (hx : (toEuclideanCLM (𝕜 := ℝ) (G₁.series G₂).toSystem.A).IsTrajectoryOn x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ := by
  rw [toSystem_series, LTISystem.reindexState_A] at hx
  exact norm_le_of_submatrix_equiv finSumFinEquiv.symm
    (LTISystem.norm_le_series hM₁ hM₂ hk hK h₁ h₂) x hx t ht

/-- **An explicit decay bound for a cascade of rational models at a lower rate**:
`LTISystem.norm_le_series_of_lt` for the composite `G₁.series G₂` on `Fin (n₁ + n₂)`. For
`α < β = min α₁ α₂`, every trajectory has
`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k / (e (β - α))) exp (-α t) ‖x 0‖`. -/
theorem norm_le_series_of_lt {G₁ : RatLTI n₁ m p} {G₂ : RatLTI n₂ p q} {M₁ M₂ α₁ α₂ α k : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, (G₂.toSystem.B * G₁.toSystem.C) i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ (Fin n₁),
      (toEuclideanCLM (𝕜 := ℝ) G₁.toSystem.A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ (Fin n₂),
      (toEuclideanCLM (𝕜 := ℝ) G₂.toSystem.A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) :
    ∀ x : ℝ → EuclideanSpace ℝ (Fin (n₁ + n₂)),
      (toEuclideanCLM (𝕜 := ℝ) (G₁.series G₂).toSystem.A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k / (Real.exp 1 * (min α₁ α₂ - α))) *
          Real.exp (-(α * t)) * ‖x 0‖ := by
  rw [toSystem_series, LTISystem.reindexState_A]
  exact norm_le_of_submatrix_equiv finSumFinEquiv.symm
    (LTISystem.norm_le_series_of_lt hM₁ hM₂ hk hK h₁ h₂ hα)

end RatLTI

end Cslib.LinearAlgebra
