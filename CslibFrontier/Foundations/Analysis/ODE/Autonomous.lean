/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/Autonomous.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Global solutions and stability of autonomous ODEs

For an autonomous vector field `v : E → E` on a real Banach space, a global solution of
`ẋ = v x` is an integral curve `IsIntegralCurve x (fun _ => v)` in the sense of Mathlib, that is
`HasDerivAt x (v (x t)) t` for every `t : ℝ`. This file collects the facts about such solutions
that do not depend on the dimension, as a shared layer for nonlinear stability arguments.

* `exists_isIntegralCurve_of_norm_le_of_lipschitzWith`: a bounded, globally Lipschitz field has
  a global solution through every point. Mathlib's Picard–Lindelöf theorem gives local
  solutions; these are glued by uniqueness (`ODE_solution_unique_of_mem_Ioo`).
* `IsIntegralCurve.eq_const_of_eq_zero`: with `v` Lipschitz, a solution that meets an
  equilibrium is constant.
* `IsIntegralCurve.apply_eq_zero_of_tendsto`: the limit of a convergent solution is an
  equilibrium (for continuous `v`).
* `IsIntegralCurveOn.eqOn_Ici`: with `v` Lipschitz, two solutions on `[0, ∞)` with the same
  initial value agree on `[0, ∞)`.

## Stability of an equilibrium

Stability is stated about forward solutions, measured in the distance of `E`. A forward solution
is a curve with `IsIntegralCurveOn x (fun _ => v) (Ici 0)`: it solves `ẋ = v x` on `[0, ∞)`,
with a right derivative at `0`, as the trajectories on `Ici 0` of the linear notions do.

* `IsLyapunovStableAt v e`: `∀ ε > 0, ∃ δ > 0`, every point of the open `δ`-ball around `e`
  starts a forward solution, and every forward solution with `dist (x 0) e < δ` has
  `dist (x t) e < ε` for all `t ≥ 0`.
* `IsExponentiallyStableAt v e α`: the rate is positive, `0 < α`, and there are `δ > 0` and `M`
  such that every point of the open `δ`-ball starts a forward solution and every forward
  solution with `dist (x 0) e < δ` has `dist (x t) e ≤ M * exp (-(α * t)) * dist (x 0) e` for
  all `t ≥ 0`. This is local exponential stability with the rate `α` stated, the constants
  chosen before the solution.

We adapt the bounds of [Khalil2002], Def. 4.1, pp. 112–113, and Def. 4.5, p. 150.
Khalil studies the origin of a locally Lipschitz system on a domain in `ℝⁿ`.
For the exponential bound we take the autonomous case of Def. 4.5 with initial time `0`
and make the rate a parameter of the predicate. We work at an arbitrary center in a real
normed space and require the bound for every forward solution. We make forward existence
explicit as described after Def. 4.1. For `v x = x ^ 2` on `ℝ` no forward solution starts at any
`c > 0`, so `0` is not Lyapunov stable (checked in the test module
`CslibFrontierTests.Foundations.Analysis.ODE.ForwardStability`).

* `IsExponentiallyStableAt.of_isIntegralCurve`: for a Lipschitz field with a global solution
  through every point, the estimate for global solutions suffices.
* `IsExponentiallyStableAt.isLyapunovStableAt`: exponential stability implies Lyapunov stability.
* `IsExponentiallyStableAt.exists_le_of_tendsto`: a solution that converges to an exponentially
  stable equilibrium does so at the same rate, with a constant depending on the solution.

The linear notions `ContinuousLinearMap.IsLyapunovStable` and
`ContinuousLinearMap.IsExponentiallyStable` (`LinearLyapunov.lean`) are about the equilibrium `0`
of `ẋ = A x` and trajectories on `[0, ∞)`; the exponential one there is global.

## References

* [H. K. Khalil, *Nonlinear Systems*][Khalil2002]
-/

public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Global existence** for a bounded (`‖v x‖ ≤ L`), globally Lipschitz autonomous vector field
on a Banach space: through every point `x₀` there is a solution of `ẋ = v x` defined for all
`t : ℝ`. It is obtained by gluing Picard–Lindelöf solutions on `[-n-1, n+1]` by uniqueness. -/
theorem exists_isIntegralCurve_of_norm_le_of_lipschitzWith [CompleteSpace E] {v : E → E}
    {L K : NNReal} (hL : ∀ x, ‖v x‖ ≤ L) (hK : LipschitzWith K v) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ IsIntegralCurve x (fun _ => v) := by
  have hex : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt α (v (α t)) (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t := fun n => by
    have h0mem : (0 : ℝ) ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity⟩
    have hpl : IsPicardLindelof (fun _ => v) ⟨0, h0mem⟩ x₀ (L * (n + 1)) 0 L K :=
      IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith <| by
        simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_mul, NNReal.coe_add,
          NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_zero, le_rfl]
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hαd using hex
  have hα_deriv : ∀ n : ℕ, ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ),
      HasDerivAt (α n) (v (α n t)) t := fun n t ht =>
    (hαd n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hagree : ∀ m n : ℕ, m ≤ n →
      EqOn (α m) (α n) (Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ)) := fun m n hmn => by
    have h0m : (0 : ℝ) ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by positivity⟩
    have hsub : Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) ⊆ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
      have hcast : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
      exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => hK.lipschitzOnWith) h0m
      (fun t ht => ⟨hα_deriv m t ht, trivial⟩)
      (fun t ht => ⟨hα_deriv n t (hsub ht), trivial⟩)
      ((hα0 m).trans (hα0 n).symm)
  let x : ℝ → E := fun t => α ⌊|t|⌋₊ t
  refine ⟨x, ?_, fun t => ?_⟩
  · change α ⌊|(0 : ℝ)|⌋₊ 0 = x₀
    rw [abs_zero, Nat.floor_zero, hα0]
  · let N := ⌊|t|⌋₊ + 1
    have htN : t ∈ Ioo (-(N : ℝ)) (N : ℝ) := by
      have hlt : |t| < (N : ℝ) := by
        simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one |t|
      exact abs_lt.1 hlt
    have hev : x =ᶠ[𝓝 t] α N := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds htN.1 htN.2) fun s hs => ?_
      have hsabs : |s| < (N : ℝ) := abs_lt.2 hs
      have hfl_le : ⌊|s|⌋₊ ≤ N := Nat.floor_le_of_le hsabs.le
      have hsmem : s ∈ Ioo (-(⌊|s|⌋₊ + 1 : ℝ)) (⌊|s|⌋₊ + 1 : ℝ) :=
        abs_lt.1 (Nat.lt_floor_add_one |s|)
      exact hagree ⌊|s|⌋₊ N hfl_le hsmem
    have htN1 : t ∈ Ioo (-(N + 1 : ℝ)) (N + 1 : ℝ) :=
      ⟨by linarith [htN.1], by linarith [htN.2]⟩
    have hxt : x t = α N t := hev.eq_of_nhds
    rw [hxt]
    exact (hα_deriv N t htN1).congr_of_eventuallyEq hev

namespace IsIntegralCurve

variable {v : E → E} {x : ℝ → E}

/-- With `v` Lipschitz, a global solution of `ẋ = v x` that passes through an equilibrium of `v`
is constant. -/
theorem eq_const_of_eq_zero {K : NNReal} (hK : LipschitzWith K v)
    (hx : IsIntegralCurve x (fun _ => v)) {t₀ : ℝ} (h : v (x t₀) = 0) (t : ℝ) :
    x t = x t₀ := by
  have hc : IsIntegralCurve (fun _ : ℝ => x t₀) (fun _ => v) := isIntegralCurve_const fun _ => h
  exact congrFun (ODE_solution_unique_univ (s := fun _ => univ) (t₀ := t₀)
    (fun _ => hK.lipschitzOnWith) (fun s => ⟨hx s, trivial⟩) (fun s => ⟨hc s, trivial⟩) rfl) t

/-- The limit of a convergent global solution of `ẋ = v x`, with `v` continuous, is an
equilibrium: `x t → e` as `t → ∞` implies `v e = 0`. -/
theorem apply_eq_zero_of_tendsto (hv : Continuous v) (hx : IsIntegralCurve x (fun _ => v))
    {e : E} (he : Tendsto x atTop (𝓝 e)) : v e = 0 := by
  -- On `[t, t + 1]`, `y s = x s - s • v e` has derivative `v (x s) - v e`, which is eventually
  -- small, so `x (t + 1) - x t - v e` is eventually small; and `x (t + 1) - x t → 0`.
  have hve : Tendsto (fun t => v (x t) - v e) atTop (𝓝 0) := by
    simpa using ((hv.tendsto e).comp he).sub_const (v e)
  have hdiff : Tendsto (fun t => x (t + 1) - x t) atTop (𝓝 0) := by
    simpa using (he.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub he
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have hη : 0 < ε / 2 := half_pos hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hve.eventually (Metric.closedBall_mem_nhds 0 hη))
  obtain ⟨t, htT, ht⟩ := ((eventually_ge_atTop T).and
    (hdiff.eventually (Metric.closedBall_mem_nhds 0 hη))).exists
  have hy : ∀ s ∈ Icc t (t + 1), HasDerivWithinAt (fun s => x s - s • v e)
      (v (x s) - v e) (Icc t (t + 1)) s := fun s _ => by
    have h := (hx s).sub ((hasDerivAt_id' s).smul_const (v e))
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have hbound : ∀ s ∈ Ico t (t + 1), ‖v (x s) - v e‖ ≤ ε / 2 := fun s hs => by
    simpa using hT s (htT.trans hs.1)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hy hbound (t + 1)
    (right_mem_Icc.2 (by linarith))
  have hstep : x (t + 1) - x t - v e =
      (x (t + 1) - (t + 1) • v e) - (x t - t • v e) := by
    rw [add_smul, one_smul]; abel
  have h1 : ‖x (t + 1) - x t‖ ≤ ε / 2 := by simpa using ht
  calc ‖v e‖ = ‖(x (t + 1) - x t) - (x (t + 1) - x t - v e)‖ := by congr 1; abel
    _ ≤ ‖x (t + 1) - x t‖ + ‖x (t + 1) - x t - v e‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 * (t + 1 - t) := by rw [hstep]; exact add_le_add h1 hmvt
    _ = 0 + ε := by ring

end IsIntegralCurve

/-- With `v` Lipschitz, two solutions of `ẋ = v x` on `[0, ∞)` with the same initial value agree
on `[0, ∞)`. -/
theorem IsIntegralCurveOn.eqOn_Ici {v : E → E} {x y : ℝ → E} {K : NNReal}
    (hK : LipschitzWith K v) (hx : IsIntegralCurveOn x (fun _ => v) (Ici 0))
    (hy : IsIntegralCurveOn y (fun _ => v) (Ici 0)) (h : x 0 = y 0) : EqOn x y (Ici 0) :=
  fun _ ht => ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun _ _ => hK.lipschitzOnWith) (hx.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => (hx s hs.1).mono (Ici_subset_Ici.2 hs.1)) (fun _ _ => trivial)
    (hy.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.2 hs.1)) (fun _ _ => trivial) h
    ⟨ht, le_rfl⟩

/-- An equilibrium `e` of the autonomous field `v` is **Lyapunov stable** (in forward time):
for every `ε > 0` there is `δ > 0` such that every point of the open `δ`-ball around `e` starts a
solution of `ẋ = v x` on `[0, ∞)`, and every solution on `[0, ∞)` with `dist (x 0) e < δ` has
`dist (x t) e < ε` for all `t ≥ 0`. A solution on `[0, ∞)` is a curve with
`IsIntegralCurveOn x (fun _ => v) (Ici 0)`. The existence clause makes the definition fail at an
equilibrium near which solutions escape in finite time. -/
@[expose] def IsLyapunovStableAt (v : E → E) (e : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    (∀ x₀, dist x₀ e < δ → ∃ x : ℝ → E, x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => v) (Ici 0)) ∧
    ∀ x : ℝ → E, IsIntegralCurveOn x (fun _ => v) (Ici 0) → dist (x 0) e < δ →
      ∀ t ≥ 0, dist (x t) e < ε

/-- An equilibrium `e` of the autonomous field `v` is **locally exponentially stable at rate
`α > 0`**: there are `δ > 0` and `M`, chosen before the solution, such that every point of the
open `δ`-ball around `e` starts a solution of `ẋ = v x` on `[0, ∞)`, and every solution on
`[0, ∞)` (`IsIntegralCurveOn x (fun _ => v) (Ici 0)`) with `dist (x 0) e < δ` has
`dist (x t) e ≤ M * exp (-(α * t)) * dist (x 0) e` for all `t ≥ 0`. -/
@[expose] def IsExponentiallyStableAt (v : E → E) (e : E) (α : ℝ) : Prop :=
  0 < α ∧ ∃ δ > 0, ∃ M : ℝ,
    (∀ x₀, dist x₀ e < δ → ∃ x : ℝ → E, x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => v) (Ici 0)) ∧
    ∀ x : ℝ → E, IsIntegralCurveOn x (fun _ => v) (Ici 0) → dist (x 0) e < δ →
      ∀ t ≥ 0, dist (x t) e ≤ M * Real.exp (-(α * t)) * dist (x 0) e

namespace IsExponentiallyStableAt

variable {v : E → E} {e : E} {α : ℝ}

/-- Exponential stability implies Lyapunov stability. -/
theorem isLyapunovStableAt (h : IsExponentiallyStableAt v e α) : IsLyapunovStableAt v e := by
  obtain ⟨hα, δ, hδ, M, hex, hM⟩ := h
  intro ε hε
  have hpos : 0 < |M| + 1 := by positivity
  refine ⟨min δ (ε / (|M| + 1)), lt_min hδ (by positivity),
    fun x₀ h0 => hex x₀ (h0.trans_le (min_le_left _ _)), fun x hx h0 t ht => ?_⟩
  have hexp : Real.exp (-(α * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα.le ht))
  have h1 : M * Real.exp (-(α * t)) ≤ |M| :=
    calc M * Real.exp (-(α * t)) ≤ |M| * Real.exp (-(α * t)) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
      _ ≤ |M| := mul_le_of_le_one_right (abs_nonneg M) hexp
  have h2 : dist (x 0) e < ε / (|M| + 1) := h0.trans_le (min_le_right _ _)
  calc dist (x t) e ≤ M * Real.exp (-(α * t)) * dist (x 0) e := hM x hx (h0.trans_le
        (min_le_left _ _)) t ht
    _ ≤ |M| * dist (x 0) e := mul_le_mul_of_nonneg_right h1 dist_nonneg
    _ < (|M| + 1) * (ε / (|M| + 1)) := by
        nlinarith [(lt_div_iff₀ hpos).1 h2, dist_nonneg (x := x 0) (y := e), abs_nonneg M]
    _ = ε := by field_simp

/-- A solution on `[0, ∞)` that converges to a locally exponentially stable equilibrium does so
exponentially at the same rate: `dist (x t) e ≤ C * exp (-(α * t))` for `t ≥ 0`, with a constant
`C` that depends on the solution. The solution enters the `δ`-ball at some time `T`; after `T` the
time-shifted solution `x (· + T)` satisfies the stability estimate, and on `[0, T]` the distance
is bounded by compactness. -/
theorem exists_le_of_tendsto (h : IsExponentiallyStableAt v e α) {x : ℝ → E}
    (hx : IsIntegralCurveOn x (fun _ => v) (Ici 0)) (hlim : Tendsto x atTop (𝓝 e)) :
    ∃ C, ∀ t ≥ 0, dist (x t) e ≤ C * Real.exp (-(α * t)) := by
  obtain ⟨hα, δ, hδ, M, -, hM⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds e hδ))
  set T' := max T 0
  have hT'0 : 0 ≤ T' := le_max_right _ _
  have hT' : dist (x T') e < δ := hT T' (le_max_left _ _)
  have hcont : ContinuousOn (fun t => dist (x t) e) (Icc 0 T') :=
    (continuous_id.dist continuous_const).comp_continuousOn
      (hx.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T')).exists_bound_of_continuousOn hcont
  refine ⟨max (B * Real.exp (α * T')) (|M| * Real.exp (α * T') * dist (x T') e), fun t ht => ?_⟩
  have hE : 0 < Real.exp (-(α * t)) := Real.exp_pos _
  rcases le_total t T' with htT | htT
  · have hb : dist (x t) e ≤ B := by
      simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hB t ⟨ht, htT⟩
    have hexp : 1 ≤ Real.exp (α * T') * Real.exp (-(α * t)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hα.le])
    have hB0 : 0 ≤ B := dist_nonneg.trans hb
    calc dist (x t) e ≤ B * (Real.exp (α * T') * Real.exp (-(α * t))) := by nlinarith
      _ = B * Real.exp (α * T') * Real.exp (-(α * t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le
  · have hsh : IsIntegralCurveOn (x ∘ (· + T')) (fun _ => v) (Ici 0) :=
      (hx.comp_add T').mono fun s (hs : 0 ≤ s) => by
        rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, mem_Ici]; linarith
    have h1 := hM _ hsh (by simpa using hT') (t - T') (by linarith)
    simp only [Function.comp_apply, sub_add_cancel, zero_add] at h1
    have hsplit : Real.exp (-(α * (t - T'))) = Real.exp (α * T') * Real.exp (-(α * t)) := by
      rw [← Real.exp_add]; ring_nf
    calc dist (x t) e ≤ M * Real.exp (-(α * (t - T'))) * dist (x T') e := h1
      _ ≤ |M| * Real.exp (-(α * (t - T'))) * dist (x T') e := by
          gcongr
          exact le_abs_self M
      _ = |M| * Real.exp (α * T') * dist (x T') e * Real.exp (-(α * t)) := by
          rw [hsplit]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le

/-- For a Lipschitz field with a global solution through every point, local exponential
stability follows from the estimate for global solutions: every solution on `[0, ∞)` agrees
there with the global solution through its initial value (`IsIntegralCurveOn.eqOn_Ici`). -/
theorem of_isIntegralCurve {K : NNReal} (hK : LipschitzWith K v)
    (hex : ∀ x₀, ∃ x : ℝ → E, x 0 = x₀ ∧ IsIntegralCurve x (fun _ => v)) (hα : 0 < α)
    {δ M : ℝ} (hδ : 0 < δ)
    (H : ∀ x : ℝ → E, IsIntegralCurve x (fun _ => v) → dist (x 0) e < δ →
      ∀ t ≥ 0, dist (x t) e ≤ M * Real.exp (-(α * t)) * dist (x 0) e) :
    IsExponentiallyStableAt v e α := by
  refine ⟨hα, δ, hδ, M, fun x₀ _ => ?_, fun x hx h0 t ht => ?_⟩
  · obtain ⟨y, hy0, hy⟩ := hex x₀
    exact ⟨y, hy0, hy.isIntegralCurveOn _⟩
  · obtain ⟨y, hy0, hy⟩ := hex (x 0)
    rw [hx.eqOn_Ici hK (hy.isIntegralCurveOn _) hy0.symm ht, ← hy0]
    rw [← hy0] at h0
    exact H y hy h0 t ht

end IsExponentiallyStableAt
