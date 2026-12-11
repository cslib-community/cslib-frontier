/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Continuous-time ODE dynamics, halting time, and Jacobian characteristic time

This module formalizes the dynamical-systems layer of the continuous-time computation model in
[Ben-Hur, Siegelmann, and Fishman, §4][BenHurSiegelmannFishman2002]:

* Autonomous ODE trajectories `IsODETrajectory` via `HasDerivAt` on `[0, ∞)` and exact positive
  time-rescaling (`IsODETrajectory.rescale`).
* Forward-invariant attracting regions (`IsForwardInvariant`), exponential convergence
  (`ConvergesExponentially`, `AttractsExponentiallyOn`), and precision neighborhoods
  `Metric.closedBall xStar ε`.
* Halting time `haltingTime γ H`, defined as the infimum of nonnegative times after which `γ`
  stays inside the halting region `H`. Whenever `γ` converges exponentially to `xStar` and
  `0 < ε`, the admissible set is provably nonempty
  (`nonempty_entersAndStays_of_convergesExponentially`), attained when `H` is closed
  (`entersAndStays_haltingTime_of_closed`), and scales inversely under constant time rescaling
  (`haltingTime_rescale`).
* The Jacobian matrix `jacobianMatrix F x` obtained from `fderiv ℝ F x`, Hurwitz stability
  `IsHurwitzStable` (every complex eigenvalue has strictly negative real part, with `0 < d`
  guarding against empty state spaces), dominant spectral decay rate `spectralDecayRate`, and
  characteristic time `characteristicTime J hH = (spectralDecayRate J hH.1)⁻¹ > 0`.

## Main definitions

* `Cslib.Complexity.ContinuousTime.IsODETrajectory`,
  `Cslib.Complexity.ContinuousTime.IsForwardInvariant`,
  `Cslib.Complexity.ContinuousTime.ConvergesExponentially`,
  `Cslib.Complexity.ContinuousTime.AttractsExponentiallyOn`.
* `Cslib.Complexity.ContinuousTime.EntersAndStays`,
  `Cslib.Complexity.ContinuousTime.haltingTime`.
* `Cslib.Complexity.ContinuousTime.jacobianMatrix`,
  `Cslib.Complexity.ContinuousTime.IsHurwitzStable`,
  `Cslib.Complexity.ContinuousTime.spectralDecayRate`,
  `Cslib.Complexity.ContinuousTime.characteristicTime`.

## Main results

* `Cslib.Complexity.ContinuousTime.IsODETrajectory.rescale`,
  `Cslib.Complexity.ContinuousTime.AttractsExponentiallyOn.rescale`: positive scalar time rescaling
  of autonomous ODEs and attracting regions.
* `Cslib.Complexity.ContinuousTime.nonempty_entersAndStays_of_convergesExponentially`,
  `Cslib.Complexity.ContinuousTime.entersAndStays_haltingTime_of_closed`,
  `Cslib.Complexity.ContinuousTime.haltingTime_rescale`: existence, attainment, and rescaling of
  halting time.
* `Cslib.Complexity.ContinuousTime.characteristicTime_pos`,
  `Cslib.Complexity.ContinuousTime.characteristicTime_smul`: positivity and inverse scaling of the
  Jacobian characteristic time.
* `Cslib.Complexity.ContinuousTime.characteristicTime_diagonal`: exact characteristic time for
  diagonal Jacobians.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman, *A Theory of Complexity for Continuous Time Systems*,
  §4][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

/-! ### Autonomous ODE trajectories and forward-invariant attracting regions -/

/-- A trajectory `γ : ℝ → (Fin d → ℝ)` solves the autonomous initial value problem
`γ'(t) = F (γ t)` for all `t ≥ 0` with initial state `γ 0 = x₀`. -/
structure IsODETrajectory {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (γ : ℝ → (Fin d → ℝ)) : Prop where
  /-- Initial condition at `t = 0`. -/
  init : γ 0 = x₀
  /-- Differential equation `dγ/dt = F(γ(t))` on `[0, ∞)`. -/
  deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (F (γ t)) t

/-- Every ODE trajectory is continuous on `[0, ∞)`. -/
theorem IsODETrajectory.continuousOn {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {γ : ℝ → (Fin d → ℝ)} (hγ : IsODETrajectory F x₀ γ) :
    ContinuousOn γ (Set.Ici 0) :=
  fun t ht => (hγ.deriv t ht).continuousAt.continuousWithinAt

/-- Rescaling time by `c > 0`: if `γ` solves `F` from `x₀`, then `t ↦ γ (c * t)` solves `c • F`
from `x₀`. -/
theorem IsODETrajectory.rescale {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {γ : ℝ → (Fin d → ℝ)} (hγ : IsODETrajectory F x₀ γ)
    {c : ℝ} (hc : 0 < c) :
    IsODETrajectory (fun x => c • F x) x₀ (fun t => γ (c * t)) where
  init := by simpa only [mul_zero] using hγ.init
  deriv t ht := by
    have hcomp := (hγ.deriv (c * t) (mul_nonneg hc.le ht)).scomp t (hasDerivAt_const_mul c)
    simpa only [Function.comp_def] using hcomp

/-- A region `R ⊆ ℝ^d` is forward-invariant under `F` when every trajectory of `F` starting in `R`
remains in `R` for all `t ≥ 0`. -/
@[expose] def IsForwardInvariant {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R : Set (Fin d → ℝ)) : Prop :=
  ∀ x₀ ∈ R, ∀ γ, IsODETrajectory F x₀ γ → ∀ t : ℝ, 0 ≤ t → γ t ∈ R

/-- Positive scalar rescaling `F ↦ c • F` preserves forward invariance of `R`. -/
theorem IsForwardInvariant.rescale {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {R : Set (Fin d → ℝ)} (hR : IsForwardInvariant F R) {c : ℝ} (hc : 0 < c) :
    IsForwardInvariant (fun x => c • F x) R := by
  intro x₀ hx₀ γ hγ t ht
  have hinv : IsODETrajectory F x₀ (fun s => γ (c⁻¹ * s)) := by
    have hr := hγ.rescale (inv_pos.mpr hc)
    refine ⟨hr.init, fun s hs => ?_⟩
    have hd := hr.deriv s hs
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hd
  have hmem := hR x₀ hx₀ (fun s => γ (c⁻¹ * s)) hinv (c * t) (mul_nonneg hc.le ht)
  rwa [inv_mul_cancel_left₀ hc.ne'] at hmem

/-- Exponential convergence of a trajectory `γ` to `xStar`: `‖γ t - xStar‖ ≤ C * exp (-α * t)`
for all `t ≥ 0` with `C ≥ 0` and `α > 0`. -/
@[expose] def ConvergesExponentially {d : ℕ} (γ : ℝ → (Fin d → ℝ)) (xStar : Fin d → ℝ) : Prop :=
  ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖γ t - xStar‖ ≤ C * Real.exp (-α * t)

/-- Time-rescaling by `c > 0` preserves exponential convergence, multiplying the decay rate by
`c`. -/
theorem ConvergesExponentially.rescale {d : ℕ} {γ : ℝ → (Fin d → ℝ)} {xStar : Fin d → ℝ}
    (hγ : ConvergesExponentially γ xStar) {c : ℝ} (hc : 0 < c) :
    ConvergesExponentially (fun t => γ (c * t)) xStar := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hγ
  refine ⟨C, c * α, hC, mul_pos hc hα, fun t ht => ?_⟩
  have h := hbound (c * t) (mul_nonneg hc.le ht)
  rwa [show -(c * α) * t = -α * (c * t) by ring]

/-- A forward-invariant attracting region `R` for a fixed point `xStar` of `F`: `xStar ∈ R`,
`F xStar = 0`, `R` is forward-invariant under `F`, and every trajectory of `F` starting in `R`
converges exponentially to `xStar`. -/
structure AttractsExponentiallyOn {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (R : Set (Fin d → ℝ)) (xStar : Fin d → ℝ) : Prop where
  /-- The attractor belongs to the attracting region. -/
  attractor_mem : xStar ∈ R
  /-- The attractor is an equilibrium point of the vector field. -/
  fixedPoint : F xStar = 0
  /-- Every trajectory starting in `R` remains in `R`. -/
  forwardInvariant : IsForwardInvariant F R
  /-- Every trajectory starting in `R` converges exponentially to `xStar`. -/
  exponential : ∀ x₀ ∈ R, ∀ γ, IsODETrajectory F x₀ γ → ConvergesExponentially γ xStar

/-- Scaling `F` by a positive constant `c > 0` preserves `AttractsExponentiallyOn`. -/
theorem AttractsExponentiallyOn.rescale {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {R : Set (Fin d → ℝ)} {xStar : Fin d → ℝ} (hA : AttractsExponentiallyOn F R xStar)
    {c : ℝ} (hc : 0 < c) :
    AttractsExponentiallyOn (fun x => c • F x) R xStar where
  attractor_mem := hA.attractor_mem
  fixedPoint := by rw [hA.fixedPoint, smul_zero]
  forwardInvariant := hA.forwardInvariant.rescale hc
  exponential x₀ hx₀ γ hγ := by
    have hinv : IsODETrajectory F x₀ (fun s => γ (c⁻¹ * s)) := by
      have hr := hγ.rescale (inv_pos.mpr hc)
      refine ⟨hr.init, fun s hs => ?_⟩
      have hd := hr.deriv s hs
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hd
    have hconv := (hA.exponential x₀ hx₀ _ hinv).rescale hc
    simpa only [inv_mul_cancel_left₀ hc.ne'] using hconv

/-! ### Precision neighborhoods and halting time -/

/-- `EntersAndStays γ H T` means `T ≥ 0` and `γ t ∈ H` for every `t ≥ T`. -/
@[expose] def EntersAndStays {d : ℕ} (γ : ℝ → (Fin d → ℝ)) (H : Set (Fin d → ℝ))
    (T : ℝ) : Prop :=
  0 ≤ T ∧ ∀ t : ℝ, T ≤ t → γ t ∈ H

/-- The halting time of `γ` into halting region `H`: the infimum of nonnegative times `T` after
which `γ` remains in `H`. -/
noncomputable def haltingTime {d : ℕ} (γ : ℝ → (Fin d → ℝ)) (H : Set (Fin d → ℝ)) : ℝ :=
  sInf {T : ℝ | EntersAndStays γ H T}

/-- The set of entry-and-stay times is bounded below by `0`. -/
theorem bddBelow_entersAndStays {d : ℕ} (γ : ℝ → (Fin d → ℝ)) (H : Set (Fin d → ℝ)) :
    BddBelow {T : ℝ | EntersAndStays γ H T} :=
  ⟨0, fun _ hT => hT.1⟩

/-- The halting time is always nonnegative. -/
theorem haltingTime_nonneg {d : ℕ} (γ : ℝ → (Fin d → ℝ)) (H : Set (Fin d → ℝ)) :
    0 ≤ haltingTime γ H := by
  unfold haltingTime
  rcases Set.eq_empty_or_nonempty {T : ℝ | EntersAndStays γ H T} with hemp | hne
  · simp [hemp]
  · exact le_csInf hne fun _ hT => hT.1

/-- Any entry-and-stay time `T` bounds `haltingTime γ H` from above. -/
theorem haltingTime_le_of_entersAndStays {d : ℕ} {γ : ℝ → (Fin d → ℝ)} {H : Set (Fin d → ℝ)}
    {T : ℝ} (hT : EntersAndStays γ H T) :
    haltingTime γ H ≤ T :=
  csInf_le (bddBelow_entersAndStays γ H) hT

/-- If `γ t ∉ H` for some `t ≥ 0` and the entry-and-stay set is nonempty, then
`t ≤ haltingTime γ H`. -/
theorem le_haltingTime_of_not_mem {d : ℕ} {γ : ℝ → (Fin d → ℝ)} {H : Set (Fin d → ℝ)}
    (hne : {T : ℝ | EntersAndStays γ H T}.Nonempty) {t : ℝ} (hnot : γ t ∉ H) :
    t ≤ haltingTime γ H := by
  refine le_csInf hne fun T hT => ?_
  by_contra hlt
  exact hnot (hT.2 t (le_of_not_ge hlt))

/-- Exponential convergence guarantees entry into any positive-radius precision neighborhood
`Metric.closedBall xStar ε` within time `max 0 (Real.log (C / ε) / α)`. -/
theorem entersAndStays_closedBall_of_exp_bound {d : ℕ} {γ : ℝ → (Fin d → ℝ)} {xStar : Fin d → ℝ}
    {C α ε : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hε : 0 < ε)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖γ t - xStar‖ ≤ C * Real.exp (-α * t)) :
    EntersAndStays γ (Metric.closedBall xStar ε) (max 0 (Real.log (C / ε) / α)) := by
  refine ⟨le_max_left _ _, fun t ht => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  rcases hC.eq_or_lt with rfl | hCpos
  · have h0 := hbound t ht0
    simp only [zero_mul] at h0
    exact h0.trans hε.le
  · have hlog : Real.log (C / ε) ≤ α * t := by
      have hdiv : Real.log (C / ε) / α ≤ t := (le_max_right _ _).trans ht
      exact ((div_le_iff₀ hα).mp hdiv).trans_eq (mul_comm t α)
    have hexp : C / ε ≤ Real.exp (α * t) := by
      rw [← Real.exp_log (div_pos hCpos hε)]
      exact Real.exp_le_exp.mpr hlog
    have hmul : C * Real.exp (-α * t) ≤ ε := by
      have hpos : 0 < Real.exp (α * t) := Real.exp_pos _
      rw [show -α * t = -(α * t) by ring, Real.exp_neg]
      have h1 : C ≤ Real.exp (α * t) * ε := (div_le_iff₀ hε).mp hexp
      calc
        C * (Real.exp (α * t))⁻¹ ≤ (Real.exp (α * t) * ε) * (Real.exp (α * t))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
        _ = ε := by rw [mul_comm (Real.exp (α * t)) ε, mul_inv_cancel_right₀ hpos.ne']
    exact (hbound t ht0).trans hmul

/-- Exponential convergence implies that the entry-and-stay set for any positive-radius precision
neighborhood is nonempty. -/
theorem nonempty_entersAndStays_of_convergesExponentially {d : ℕ} {γ : ℝ → (Fin d → ℝ)}
    {xStar : Fin d → ℝ} {ε : ℝ} (hconv : ConvergesExponentially γ xStar) (hε : 0 < ε) :
    {T : ℝ | EntersAndStays γ (Metric.closedBall xStar ε) T}.Nonempty := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hconv
  exact ⟨max 0 (Real.log (C / ε) / α),
    entersAndStays_closedBall_of_exp_bound hC hα hε hbound⟩

/-- For a continuous trajectory on `[0, ∞)` and a closed halting region `H` with nonempty
entry-and-stay set, the infimum `haltingTime γ H` is itself an entry-and-stay time. -/
theorem entersAndStays_haltingTime_of_closed {d : ℕ} {γ : ℝ → (Fin d → ℝ)} {H : Set (Fin d → ℝ)}
    (hcont : ContinuousOn γ (Set.Ici 0)) (hclosed : IsClosed H)
    (hne : {T : ℝ | EntersAndStays γ H T}.Nonempty) :
    EntersAndStays γ H (haltingTime γ H) := by
  refine ⟨haltingTime_nonneg γ H, fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | hlt
  · -- Approach `t₀ = haltingTime γ H` from above along `t₀ + 1 / (n + 1)`.
    set t₀ := haltingTime γ H
    have ht₀ : 0 ≤ t₀ := haltingTime_nonneg γ H
    have hseq : ∀ n : ℕ, γ (t₀ + 1 / ((n : ℝ) + 1)) ∈ H := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt' : sInf {T : ℝ | EntersAndStays γ H T} < t₀ + 1 / ((n : ℝ) + 1) := by
        change t₀ < t₀ + 1 / ((n : ℝ) + 1)
        linarith
      obtain ⟨T, hT, hTlt⟩ := (csInf_lt_iff (bddBelow_entersAndStays γ H) hne).mp hlt'
      exact hT.2 _ hTlt.le
    have htend_t : Filter.Tendsto (fun n : ℕ => t₀ + 1 / ((n : ℝ) + 1)) Filter.atTop
        (nhdsWithin t₀ (Set.Ici 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa only [add_zero] using tendsto_const_nhds.add h0
      · exact Filter.Eventually.of_forall fun n => by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact Set.mem_Ici.mpr (by linarith)
    exact hclosed.mem_of_tendsto ((hcont t₀ ht₀).tendsto.comp htend_t)
      (Filter.Eventually.of_forall hseq)
  · obtain ⟨T, hT, hTlt⟩ := (csInf_lt_iff (bddBelow_entersAndStays γ H) hne).mp hlt
    exact hT.2 t hTlt.le

/-- **Time-rescaling law for halting time**: for any `c > 0`, speeding up the trajectory by `c`
divides `haltingTime` by `c`. -/
theorem haltingTime_rescale {d : ℕ} {γ : ℝ → (Fin d → ℝ)} {H : Set (Fin d → ℝ)}
    (hne : {T : ℝ | EntersAndStays γ H T}.Nonempty) {c : ℝ} (hc : 0 < c) :
    haltingTime (fun t => γ (c * t)) H = haltingTime γ H / c := by
  have hne' : {T : ℝ | EntersAndStays (fun t => γ (c * t)) H T}.Nonempty := by
    obtain ⟨T, hT0, hT⟩ := hne
    refine ⟨T / c, div_nonneg hT0 hc.le, fun t ht => hT (c * t) ?_⟩
    exact (div_le_iff₀ hc).mp ht |>.trans_eq (mul_comm t c)
  apply le_antisymm
  · rw [le_div_iff₀ hc]
    -- Show `haltingTime (fun t => γ (c * t)) H * c ≤ haltingTime γ H`
    refine le_csInf hne fun T hT => ?_
    have hT' : EntersAndStays (fun t => γ (c * t)) H (T / c) :=
      ⟨div_nonneg hT.1 hc.le, fun t ht =>
        hT.2 (c * t) (((div_le_iff₀ hc).mp ht).trans_eq (mul_comm t c))⟩
    have hle := haltingTime_le_of_entersAndStays hT'
    exact ((le_div_iff₀ hc).mp hle)
  · refine le_csInf hne' fun T hT => ?_
    rw [div_le_iff₀ hc]
    have hTc : EntersAndStays γ H (c * T) :=
      ⟨mul_nonneg hc.le hT.1, fun t ht => by
        have h : γ (c * (t / c)) ∈ H := hT.2 (t / c) ((le_div_iff₀ hc).mpr (by linarith))
        rwa [mul_div_cancel₀ t hc.ne'] at h⟩
    have hle := haltingTime_le_of_entersAndStays hTc
    linarith

/-! ### Jacobian matrix, Hurwitz stability, and characteristic time -/

/-- The Jacobian matrix `DF(x)` of a vector field `F : (Fin d → ℝ) → (Fin d → ℝ)` at `x`,
represented in the standard basis via `LinearMap.toMatrix'`. -/
noncomputable def jacobianMatrix {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

/-- Entry `(i, j)` of `jacobianMatrix F x` is the directional derivative of coordinate `i` along
the `j`-th standard basis vector. -/
theorem jacobianMatrix_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (i j : Fin d) :
    jacobianMatrix F x i j = fderiv ℝ F x (Pi.single j 1) i := by
  simp [jacobianMatrix, LinearMap.toMatrix'_apply]

/-- Scaling a differentiable vector field by `c : ℝ` scales its Jacobian matrix by `c`. -/
theorem jacobianMatrix_smul {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (c : ℝ) :
    jacobianMatrix (fun y => c • F y) x = c • jacobianMatrix F x := by
  ext i j
  rw [jacobianMatrix_apply, Matrix.smul_apply, smul_eq_mul, jacobianMatrix_apply]
  have hsmul : fderiv ℝ (fun y => c • F y) x = c • fderiv ℝ F x :=
    fderiv_const_smul hF c
  rw [hsmul]
  rfl

/-- A real `d × d` matrix `J` is **Hurwitz-stable** when `0 < d` and every complex eigenvalue of
`J` has strictly negative real part. Requiring `0 < d` guards against empty state spaces. -/
@[expose] def IsHurwitzStable {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < d ∧ ∀ μ : ℂ, (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re < 0

/-- The finite set of negated real parts `-Re μ` of complex eigenvalues of `J`. -/
noncomputable def eigenvalueNegReals {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : Finset ℝ :=
  (J.map (algebraMap ℝ ℂ)).charpoly.roots.toFinset.image fun μ => -μ.re

/-- Every real `d × d` matrix with `0 < d` has at least one complex eigenvalue, so
`eigenvalueNegReals J` is nonempty. -/
theorem eigenvalueNegReals_nonempty {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    (eigenvalueNegReals J).Nonempty := by
  set P := (J.map (algebraMap ℝ ℂ)).charpoly
  have hcard : P.roots.card = d := by
    rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P) |>.symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpos : 0 < P.roots.card := by omega
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨-μ.re, Finset.mem_image.mpr ⟨μ, Multiset.mem_toFinset.mpr hμ, rfl⟩⟩

/-- Membership characterization for `eigenvalueNegReals J`. -/
theorem mem_eigenvalueNegReals_iff {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    r ∈ eigenvalueNegReals J ↔
      ∃ μ : ℂ, (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ∧ -μ.re = r := by
  have hne : (J.map (algebraMap ℝ ℂ)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  simp only [eigenvalueNegReals, Finset.mem_image, Multiset.mem_toFinset,
    Polynomial.mem_roots hne]

/-- The **dominant spectral decay rate** `λ(J) = min { -Re μ | μ ∈ spec_ℂ(J) }` for `0 < d`,
computed via `Finset.min'` on the provably nonempty `eigenvalueNegReals J`. -/
noncomputable def spectralDecayRate {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) : ℝ :=
  (eigenvalueNegReals J).min' (eigenvalueNegReals_nonempty J hd)

/-- Unfolding lemma for `spectralDecayRate`. -/
theorem spectralDecayRate_eq {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    spectralDecayRate J hd = (eigenvalueNegReals J).min' (eigenvalueNegReals_nonempty J hd) := by
  rfl

/-- For a Hurwitz-stable matrix, `0 < spectralDecayRate J hH.1`. -/
theorem spectralDecayRate_pos {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} (hH : IsHurwitzStable J) :
    0 < spectralDecayRate J hH.1 := by
  unfold spectralDecayRate
  rw [Finset.lt_min'_iff]
  intro r hr
  obtain ⟨μ, hμ, rfl⟩ := (mem_eigenvalueNegReals_iff J r).mp hr
  linarith [hH.2 μ hμ]

private theorem isRoot_charpoly_smul_iff {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) {c : ℝ}
    (hc : c ≠ 0) (μ : ℂ) :
    ((c • J).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot ((c : ℂ)⁻¹ * μ) := by
  have hmap : (c • J).map (algebraMap ℝ ℂ) = (c : ℂ) • J.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [hmap, ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    spectrum.mem_iff, spectrum.mem_iff]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hfactor : algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) μ - (c : ℂ) • J.map (algebraMap ℝ ℂ) =
      (c : ℂ) • (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ((c : ℂ)⁻¹ * μ) -
        J.map (algebraMap ℝ ℂ)) := by
    rw [smul_sub]
    congr 1
    rw [Algebra.smul_def, ← map_mul, mul_inv_cancel_left₀ hcC]
  rw [hfactor]
  have hunit : IsUnit ((c : ℂ) • (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ((c : ℂ)⁻¹ * μ) -
        J.map (algebraMap ℝ ℂ))) ↔
      IsUnit (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ((c : ℂ)⁻¹ * μ) -
        J.map (algebraMap ℝ ℂ)) := by
    rw [Algebra.smul_def]
    exact IsUnit.mul_iff.trans (and_iff_right ((isUnit_iff_ne_zero.mpr hcC).map _))
  exact not_congr hunit

/-- Positive scalar multiplication preserves Hurwitz stability. -/
theorem IsHurwitzStable.smul {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsHurwitzStable J) {c : ℝ} (hc : 0 < c) :
    IsHurwitzStable (c • J) := by
  refine ⟨hH.1, fun μ hμ => ?_⟩
  have hroot := (isRoot_charpoly_smul_iff J hc.ne' μ).mp hμ
  have hre := hH.2 _ hroot
  have hcalc : ((c : ℂ)⁻¹ * μ).re = c⁻¹ * μ.re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hcalc] at hre
  nlinarith [inv_pos.mpr hc]

/-- Scaling `J` by `c > 0` scales `spectralDecayRate J hd` by `c`. -/
theorem spectralDecayRate_smul {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d)
    {c : ℝ} (hc : 0 < c) :
    spectralDecayRate (c • J) hd = c * spectralDecayRate J hd := by
  unfold spectralDecayRate
  apply le_antisymm
  · obtain ⟨r, hr, hreq⟩ :
        ∃ r ∈ eigenvalueNegReals J, r = (eigenvalueNegReals J).min' _ :=
      ⟨_, Finset.min'_mem _ _, rfl⟩
    obtain ⟨μ, hμ, rfl⟩ := (mem_eigenvalueNegReals_iff J r).mp hr
    have hmem : c * (-μ.re) ∈ eigenvalueNegReals (c • J) := by
      rw [mem_eigenvalueNegReals_iff]
      refine ⟨(c : ℂ) * μ, ?_, ?_⟩
      · rw [isRoot_charpoly_smul_iff J hc.ne',
          inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
        exact hμ
      · rw [Complex.re_ofReal_mul]
        ring
    rw [← hreq]
    exact Finset.min'_le _ _ hmem
  · rw [Finset.le_min'_iff]
    intro r hr
    obtain ⟨μ, hμ, rfl⟩ := (mem_eigenvalueNegReals_iff (c • J) r).mp hr
    have hroot := (isRoot_charpoly_smul_iff J hc.ne' μ).mp hμ
    have hmem : -((c : ℂ)⁻¹ * μ).re ∈ eigenvalueNegReals J :=
      (mem_eigenvalueNegReals_iff J _).mpr ⟨_, hroot, rfl⟩
    have hle : (eigenvalueNegReals J).min' (eigenvalueNegReals_nonempty J hd) ≤
        -((c : ℂ)⁻¹ * μ).re := Finset.min'_le _ _ hmem
    have hcalc : -((c : ℂ)⁻¹ * μ).re = c⁻¹ * (-μ.re) := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      ring
    rw [hcalc] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    rwa [mul_inv_cancel_left₀ hc.ne'] at hmul

/-- The **characteristic time** `τ(J) = 1 / λ(J)` of a Hurwitz-stable Jacobian `J`
([BenHurSiegelmannFishman2002], §4). Taking `hH : IsHurwitzStable J` guarantees
`0 < spectralDecayRate J hH.1`, excluding `div_zero`. -/
noncomputable def characteristicTime {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (hH : IsHurwitzStable J) : ℝ :=
  (spectralDecayRate J hH.1)⁻¹

/-- Unfolding lemma for `characteristicTime`. -/
theorem characteristicTime_eq {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (hH : IsHurwitzStable J) :
    characteristicTime J hH = (spectralDecayRate J hH.1)⁻¹ := by
  rfl

/-- The characteristic time of a Hurwitz-stable Jacobian is strictly positive. -/
theorem characteristicTime_pos {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} (hH : IsHurwitzStable J) :
    0 < characteristicTime J hH :=
  inv_pos.mpr (spectralDecayRate_pos hH)

/-- **Inverse scaling law for characteristic time**: scaling the Jacobian by `c > 0` divides its
characteristic time by `c`. -/
theorem characteristicTime_smul {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsHurwitzStable J) {c : ℝ} (hc : 0 < c) :
    characteristicTime (c • J) (hH.smul hc) = characteristicTime J hH / c := by
  simp only [characteristicTime, spectralDecayRate_smul J hH.1 hc, mul_inv, div_eq_mul_inv,
    mul_comm]

/-- A diagonal matrix `Matrix.diagonal v` with `0 < d` and `∀ i, v i < 0` is Hurwitz-stable. -/
theorem isHurwitzStable_diagonal {d : ℕ} (hd : 0 < d) {v : Fin d → ℝ}
    (hv : ∀ i, v i < 0) : IsHurwitzStable (Matrix.diagonal v) := by
  refine ⟨hd, fun μ hμ => ?_⟩
  have hmap : (Matrix.diagonal v).map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun i => (v i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  rw [hmap, Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod] at hμ
  rw [Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, -, hi⟩ := hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  rw [hi, Complex.ofReal_re]
  exact hv i

/-- For a diagonal matrix `Matrix.diagonal v` with `0 < d` and `∀ i, v i < 0`, the spectral decay
rate is `min_i (-v i)`. -/
theorem spectralDecayRate_diagonal {d : ℕ} (hd : 0 < d) (v : Fin d → ℝ) :
    spectralDecayRate (Matrix.diagonal v) hd =
      (Finset.univ.image fun i : Fin d => -v i).min'
        (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)) := by
  unfold spectralDecayRate
  have hset : eigenvalueNegReals (Matrix.diagonal v) =
      Finset.univ.image (fun i : Fin d => -v i) := by
    ext r
    rw [mem_eigenvalueNegReals_iff, Finset.mem_image]
    have hmap : (Matrix.diagonal v).map (algebraMap ℝ ℂ) =
        Matrix.diagonal (fun i => (v i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [hmap, Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff] at hμ
      obtain ⟨i, -, hi⟩ := hμ
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
      exact ⟨i, Finset.mem_univ i, by rw [hi, Complex.ofReal_re]⟩
    · rintro ⟨i, -, rfl⟩
      refine ⟨(v i : ℂ), ?_, by simp⟩
      rw [hmap, Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, by simp⟩
  congr 1

/-- Characteristic time of a 1×1 matrix `![![-r]]` is `r⁻¹`. -/
theorem characteristicTime_fin_one {r : ℝ}
    (hH : IsHurwitzStable (Matrix.diagonal (fun _ : Fin 1 => -r))) :
    characteristicTime (Matrix.diagonal (fun _ : Fin 1 => -r)) hH = r⁻¹ := by
  unfold characteristicTime
  rw [spectralDecayRate_diagonal]
  have himg : (Finset.univ.image fun _ : Fin 1 => -(-r)) = {r} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, neg_neg, exists_const,
      Finset.mem_singleton, eq_comm]
  simp only [himg, Finset.min'_singleton]

end Cslib.Complexity.ContinuousTime
