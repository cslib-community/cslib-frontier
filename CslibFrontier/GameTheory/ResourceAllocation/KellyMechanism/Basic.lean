/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Monotone.Basic
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Basic definitions, simplex KKT tools, and competitive equilibrium for Kelly's mechanism

Defines admissible utilities (`IsAdmissibleUtility`), single-resource Kelly games (`KellyGame`),
proportional allocations, shared simplex KKT characterization lemmas, and the price-taking
competitive equilibrium results ([Johari2007], §21.2, Theorem 21.1; [Kelly1997]). This submodule
has no `MeasureTheory` dependency.

## Main definitions

* `Cslib.GameTheory.IsAdmissibleUtility`: concave, strictly increasing utilities differentiable on
  `[0, ∞)`.
* `Cslib.GameTheory.KellyGame`: a single-resource divisible allocation instance with `capacity` and
  `utility`.
* `Cslib.GameTheory.KellyGame.IsFeasibleAllocation`, `welfare`, `IsSocialOptimum`, `price`,
  `allocation`, `payoff`, `IsCompetitiveEquilibrium`, `IsNashEquilibrium`.

## Main results

* `Cslib.GameTheory.IsAdmissibleUtility.continuousOn_derivWithin`: automatic `C¹` continuity of
  admissible concave utilities on `[0, ∞)`.
* `Cslib.GameTheory.KellyGame.IsCompetitiveEquilibrium.isSocialOptimum`: First Welfare Theorem.
* `Cslib.GameTheory.KellyGame.exists_isCompetitiveEquilibrium`,
  `Cslib.GameTheory.KellyGame.existsUnique_isCompetitiveEquilibrium_of_strictConcaveOn`:
  existence and uniqueness of price-taking competitive equilibria.
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Admissible utility functions -/

/-- An admissible utility function for the divisible single-resource allocation model: concave,
strictly increasing, and differentiable within `[0, ∞)` (equivalently differentiable on `(0, ∞)`
with a finite right derivative at `0`). This formalizes Assumption 1 of [Johari2007], §21.2. -/
structure IsAdmissibleUtility (u : ℝ → ℝ) : Prop where
  /-- Concavity on `[0, ∞)`. -/
  concaveOn : ConcaveOn ℝ (Ici 0) u
  /-- Strict monotonicity on `[0, ∞)`. -/
  strictMonoOn : StrictMonoOn u (Ici 0)
  /-- Differentiability within `[0, ∞)` (including a finite right derivative at `0`). -/
  differentiableOn : DifferentiableOn ℝ u (Ici 0)

namespace IsAdmissibleUtility

theorem continuousOn {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) : ContinuousOn u (Ici 0) :=
  hu.differentiableOn.continuousOn

theorem hasDerivWithinAt {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt u (derivWithin u (Ici 0) x) (Ici 0) x :=
  (hu.differentiableOn x hx).hasDerivWithinAt

/-- First-order concavity inequality on `[0, ∞)`: `u y ≤ u x + u'(x) (y - x)`. -/
theorem le_add_derivWithin {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u y ≤ u x + derivWithin u (Ici 0) x * (y - x) :=
  hu.concaveOn.le_add_mul_of_hasDerivWithinAt hx hy (hu.hasDerivWithinAt hx)

/-- The marginal utility `u'` is nonincreasing on `[0, ∞)`. -/
theorem derivWithin_antitoneOn {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) :
    AntitoneOn (derivWithin u (Ici 0)) (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · nlinarith [hu.le_add_derivWithin hx hy, hu.le_add_derivWithin hy hx]

/-- Every concave, strictly increasing, differentiable function on `[0, ∞)` has strictly positive
marginal utility everywhere on `[0, ∞)`. -/
theorem derivWithin_pos {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x : ℝ} (hx : 0 ≤ x) :
    0 < derivWithin u (Ici 0) x := by
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith
  linarith [hu.strictMonoOn hx hx1 (by linarith), hu.le_add_derivWithin hx hx1]

private theorem exists_right_upperSlope {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x ε : ℝ}
    (hx0 : 0 ≤ x) (hε : 0 < ε) :
    ∃ (x₂ : ℝ) (uR : ℝ → ℝ), x < x₂ ∧ ContinuousWithinAt uR (Ici 0) x ∧
      derivWithin u (Ici 0) x - ε / 2 < uR x ∧
      ∀ t ∈ Ici (0 : ℝ), t < x₂ → uR t ≤ derivWithin u (Ici 0) t := by
  have hsl : Tendsto (slope u x) (𝓝[>] x) (𝓝 (derivWithin u (Ici 0) x)) := by
    simpa only [Set.sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] using
      hasDerivWithinAt_iff_tendsto_slope.mp ((hu.hasDerivWithinAt hx0).mono
        fun _ hy => mem_Ici.mpr (le_trans hx0 (mem_Ioi.mp hy).le))
  have hR_ev : ∀ᶠ y in 𝓝[>] x, derivWithin u (Ici 0) x - ε / 2 < slope u x y :=
    hsl.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨x₂, hx₂_sl, hx₂_gt⟩ := (hR_ev.and self_mem_nhdsWithin).exists
  have hx₂_0 : 0 ≤ x₂ := le_trans hx0 (le_of_lt (mem_Ioi.mp hx₂_gt))
  refine ⟨x₂, fun t => (u x₂ - u t) / (x₂ - t), hx₂_gt, ?_, ?_, ?_⟩
  · exact (continuousWithinAt_const.sub (hu.continuousOn x hx0)).div
      (continuousWithinAt_const.sub continuousWithinAt_id) (by linarith [mem_Ioi.mp hx₂_gt])
  · simpa only [slope_def_field] using hx₂_sl
  · intro t ht_mem ht_lt
    rw [div_le_iff₀ (by linarith)]
    linarith [hu.le_add_derivWithin ht_mem hx₂_0]

private theorem continuousWithinAt_derivWithin_pos {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {x : ℝ} (hx_pos : 0 < x) :
    ContinuousWithinAt (derivWithin u (Ici 0)) (Ici 0) x := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨x₂, uR, hx₂_gt, huR_cont, huR_x, hge⟩ := hu.exists_right_upperSlope hx_pos.le hε
  have hhd : HasDerivAt u (derivWithin u (Ici 0) x) x :=
    (hu.hasDerivWithinAt hx_pos.le).hasDerivAt (Ici_mem_nhds hx_pos)
  have hslL : Tendsto (slope u x) (𝓝[<] x) (𝓝 (derivWithin u (Ici 0) x)) :=
    (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left (nhdsLT_le_nhdsNE x)
  have hL_ev : ∀ᶠ y in 𝓝[<] x, slope u x y < derivWithin u (Ici 0) x + ε / 2 :=
    hslL.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨x₁, ⟨hx₁_sl, hx₁_pos⟩, hx₁_lt⟩ :=
    ((hL_ev.and (Ioo_mem_nhdsLT hx_pos)).and self_mem_nhdsWithin).exists
  set uL : ℝ → ℝ := fun t => (u t - u x₁) / (t - x₁)
  have huL_cont : ContinuousWithinAt uL (Ici 0) x :=
    ((hu.continuousOn x hx_pos.le).sub continuousWithinAt_const).div
      (continuousWithinAt_id.sub continuousWithinAt_const) (by linarith [mem_Iio.mp hx₁_lt])
  have huL_x : uL x < derivWithin u (Ici 0) x + ε / 2 := by
    have : slope u x x₁ = uL x := by
      rw [slope_comm, slope_def_field]
    linarith
  have hnhds : {t : ℝ | x₁ < t ∧ t < x₂ ∧ derivWithin u (Ici 0) x - ε < uR t ∧
      uL t < derivWithin u (Ici 0) x + ε} ∈ 𝓝[Ici 0] x :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hx₁_lt))
      (Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hx₂_gt))
        ((huR_cont.eventually (Ioi_mem_nhds (by linarith))).and
          (huL_cont.eventually (Iio_mem_nhds (by linarith)))))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  refine ⟨δ, hδ_pos, fun t ht_mem ht_dist => ?_⟩
  obtain ⟨ht_gt, ht_lt, ht_uR, ht_uL⟩ := hδ_sub ⟨ht_dist, ht_mem⟩
  have hle : derivWithin u (Ici 0) t ≤ uL t := by
    have h := hu.le_add_derivWithin ht_mem hx₁_pos.1.le
    dsimp only [uL]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have := hge t ht_mem ht_lt
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Every admissible utility has a continuous derivative within `[0, ∞)` on `[0, ∞)` (automatic `C¹`
regularity for differentiable concave functions). -/
theorem continuousOn_derivWithin {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) :
    ContinuousOn (derivWithin u (Ici 0)) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨x₂, uR, hx₂_gt, huR_cont, huR_x, hge⟩ := hu.exists_right_upperSlope le_rfl hε
    have hnhds : {t : ℝ | t < x₂ ∧ derivWithin u (Ici 0) 0 - ε < uR t} ∈ 𝓝[Ici 0] 0 :=
      Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hx₂_gt))
        (huR_cont.eventually (Ioi_mem_nhds (by linarith)))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    refine ⟨δ, hδ_pos, fun t ht_mem ht_dist => ?_⟩
    obtain ⟨ht_lt, ht_uR⟩ := hδ_sub ⟨ht_dist, ht_mem⟩
    have := hu.derivWithin_antitoneOn le_rfl ht_mem ht_mem
    have := hge t ht_mem ht_lt
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · exact hu.continuousWithinAt_derivWithin_pos hx_pos

end IsAdmissibleUtility

/-! ### Kelly resource allocation model -/

/-- A single-resource divisible allocation problem with user type `ι`, total capacity `capacity`,
and utility functions `utility i : ℝ → ℝ` on `[0, ∞)` ([Johari2007], §21.2). -/
structure KellyGame (ι : Type*) where
  /-- Total divisible capacity `C` of the resource. -/
  capacity : ℝ
  /-- Utility function `U_i` of user `i` on `[0, ∞)`. -/
  utility : ι → ℝ → ℝ

namespace KellyGame

variable {ι : Type*} (G : KellyGame ι)

/-- An allocation vector `d : ι → ℝ` is feasible for `SYSTEM` if it is nonnegative and its sum
does not exceed the resource capacity `G.capacity`. -/
@[expose] def IsFeasibleAllocation [Fintype ι] (d : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ ∑ i, d i ≤ G.capacity

/-- Aggregate social welfare `∑_i U_i(d_i)` of an allocation `d`. -/
@[expose] def welfare [Fintype ι] (d : ι → ℝ) : ℝ :=
  ∑ i, G.utility i (d i)

/-- A feasible allocation `d` solves `SYSTEM` if it maximizes aggregate welfare over all feasible
allocations ([Johari2007], §21.2). -/
@[expose] def IsSocialOptimum [Fintype ι] (d : ι → ℝ) : Prop :=
  G.IsFeasibleAllocation d ∧ ∀ x, G.IsFeasibleAllocation x → G.welfare x ≤ G.welfare d

/-- The market-clearing price `p(w) = (∑_j w_j) / C` induced by bid vector `w`. -/
@[expose] noncomputable def price [Fintype ι] (w : ι → ℝ) : ℝ :=
  (∑ j, w j) / G.capacity

/-- Kelly's proportional allocation rule: user `i` receives `C · w_i / (∑_j w_j)`, which equals `0`
when `∑_j w_j = 0` ([Johari2007], §21.2; [Kelly1997]). -/
@[expose] noncomputable def allocation [Fintype ι] (w : ι → ℝ) (i : ι) : ℝ :=
  G.capacity * w i / ∑ j, w j

/-- Quasilinear payoff `U_i(d_i(w)) - w_i` of user `i` in the price-anticipating Kelly game. -/
@[expose] noncomputable def payoff [Fintype ι] (w : ι → ℝ) (i : ι) : ℝ :=
  G.utility i (G.allocation w i) - w i

/-- A **price-taking competitive equilibrium** `(w, μ)` consists of nonnegative bids `w` and a
positive market-clearing price `μ = (∑_j w_j) / C` such that each user `i` maximizes
`U_i(t / μ) - t` over `t ≥ 0` at `t = w_i` ([Johari2007], §21.2, Theorem 21.1). -/
@[expose] def IsCompetitiveEquilibrium [Fintype ι] (w : ι → ℝ) (μ : ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ 0 < μ ∧ μ = G.price w ∧
    ∀ i (t : ℝ), 0 ≤ t → G.utility i (t / μ) - t ≤ G.utility i (w i / μ) - w i

/-- A **price-anticipating Nash equilibrium** `w` is a nonnegative bid profile from which no user
can strictly improve its payoff by unilaterally changing its bid to any `t ≥ 0` ([Johari2007],
§21.2, Theorem 21.2). -/
@[expose] def IsNashEquilibrium [Fintype ι] [DecidableEq ι] (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i (t : ℝ), 0 ≤ t → G.payoff (Function.update w i t) i ≤ G.payoff w i

/-! ### Basic properties of proportional allocation -/

section Basic

variable [Fintype ι]

theorem allocation_eq_zero_of_sum_eq_zero {w : ι → ℝ} (hw : ∑ j, w j = 0) (i : ι) :
    G.allocation w i = 0 := by
  simp [allocation, hw]

theorem allocation_eq_div_price {w : ι → ℝ} (hC : G.capacity ≠ 0) (i : ι) :
    G.allocation w i = w i / G.price w := by
  simp only [allocation, price]
  by_cases hW : ∑ j, w j = 0
  · simp [hW]
  · field_simp

theorem allocation_nonneg {w : ι → ℝ} (hC : 0 ≤ G.capacity) (hw : ∀ j, 0 ≤ w j) (i : ι) :
    0 ≤ G.allocation w i :=
  div_nonneg (mul_nonneg hC (hw i)) (Finset.sum_nonneg fun j _ => hw j)

theorem sum_allocation_eq_capacity {w : ι → ℝ} (hW : ∑ j, w j ≠ 0) :
    ∑ i, G.allocation w i = G.capacity := by
  simp only [allocation]
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hW]

theorem isFeasibleAllocation_allocation {w : ι → ℝ} (hC : 0 ≤ G.capacity) (hw : ∀ j, 0 ≤ w j) :
    G.IsFeasibleAllocation (G.allocation w) := by
  refine ⟨G.allocation_nonneg hC hw, ?_⟩
  by_cases hW : ∑ j, w j = 0
  · simp [allocation_eq_zero_of_sum_eq_zero, hW, hC]
  · rw [G.sum_allocation_eq_capacity hW]

theorem allocation_le_capacity {w : ι → ℝ} (hC : 0 ≤ G.capacity) (hw : ∀ j, 0 ≤ w j) (i : ι) :
    G.allocation w i ≤ G.capacity :=
  (Finset.single_le_sum (fun j _ => G.allocation_nonneg hC hw j) (Finset.mem_univ i)).trans
    (G.isFeasibleAllocation_allocation hC hw).2

theorem isFeasibleAllocation_le_capacity {d : ι → ℝ} (hd : G.IsFeasibleAllocation d) (i : ι) :
    d i ≤ G.capacity :=
  (Finset.single_le_sum (fun j _ => hd.1 j) (Finset.mem_univ i)).trans hd.2

end Basic

/-! ### Simplex optimization and shared KKT characterization -/

section SimplexKKT

variable [Fintype ι]

/-- The feasible allocation simplex `{d | G.IsFeasibleAllocation d}` is compact. -/
theorem isCompact_isFeasibleAllocation {G : KellyGame ι} :
    IsCompact {d : ι → ℝ | G.IsFeasibleAllocation d} :=
  isCompact_nonneg_sum_le G.capacity

private theorem nonempty_feasibleAllocation {G : KellyGame ι} (hC : 0 ≤ G.capacity) :
    ({d : ι → ℝ | G.IsFeasibleAllocation d}).Nonempty :=
  ⟨0, fun _ => le_rfl, by simp [hC]⟩

/-- Any separable continuous objective `∑ i, f i (x i)` attains a maximum on the feasible
allocation simplex when `0 ≤ G.capacity`. -/
theorem exists_simplex_maximizer {G : KellyGame ι} (hC : 0 ≤ G.capacity)
    {f : ι → ℝ → ℝ} (hcont : ∀ i, ContinuousOn (f i) (Icc 0 G.capacity)) :
    ∃ d, G.IsFeasibleAllocation d ∧
      ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d i) := by
  obtain ⟨d, hd, hmax⟩ := isCompact_isFeasibleAllocation.exists_isMaxOn
    (nonempty_feasibleAllocation hC) <| continuousOn_finsetSum _ fun i _ =>
      (hcont i).comp (continuous_apply i).continuousOn fun d hd =>
        ⟨hd.1 i, G.isFeasibleAllocation_le_capacity hd i⟩
  exact ⟨d, hd, fun x hx => hmax hx⟩

/-- Updating one coordinate in a separable finite sum replaces `g i₀ (d i₀)` with `g i₀ v`. -/
theorem sum_comp_update_eq [DecidableEq ι] (g : ι → ℝ → ℝ) (d : ι → ℝ)
    (i₀ : ι) (v : ℝ) :
    ∑ i, g i (Function.update d i₀ v i) = ∑ i, g i (d i) - g i₀ (d i₀) + g i₀ v := by
  rw [Finset.sum_apply_update_of_mem (Finset.mem_univ i₀) g,
    Finset.sum_erase_eq_sub (Finset.mem_univ i₀), add_comm]

/-- A simplex maximizer for strictly increasing separable objectives exhausts `G.capacity`. -/
theorem simplex_maximizer_sum_eq_capacity [Nonempty ι] {G : KellyGame ι}
    {f : ι → ℝ → ℝ} (hmono : ∀ i, StrictMonoOn (f i) (Icc 0 G.capacity))
    {d : ι → ℝ} (hd : G.IsFeasibleAllocation d)
    (hmax : ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d i)) :
    ∑ i, d i = G.capacity := by
  classical
  refine le_antisymm hd.2 (not_lt.mp fun hlt => ?_)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set δ := G.capacity - ∑ i, d i
  set x := Function.update d i₀ (d i₀ + δ)
  have hx_feas : G.IsFeasibleAllocation x := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        simp only [x, Function.update_self]
        linarith [hd.1 i]
      · simp only [x, Function.update_of_ne hi]
        exact hd.1 i
    · linarith [sum_comp_update_eq (fun _ t => t) d i₀ (d i₀ + δ)]
  have hdi₀ : d i₀ ∈ Icc 0 G.capacity := ⟨hd.1 i₀, G.isFeasibleAllocation_le_capacity hd i₀⟩
  have hxi₀ : d i₀ + δ ∈ Icc 0 G.capacity :=
    ⟨by linarith [hd.1 i₀],
      by linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀),
        Finset.sum_nonneg (s := Finset.univ.erase i₀) fun j _ => hd.1 j]⟩
  have hle := hmax x hx_feas
  rw [sum_comp_update_eq f d i₀ (d i₀ + δ)] at hle
  linarith [hmono i₀ hdi₀ hxi₀ (lt_add_of_pos_right (d i₀) (sub_pos.mpr hlt))]

/-- Pairwise first-order optimality condition on the simplex: at a social optimum `d`, if user `i`
receives positive allocation `d i > 0`, shifting infinitesimal capacity from `i` to `j` cannot
improve welfare, so `dj' ≤ di'`. -/
theorem IsSocialOptimum.swap_deriv_le {G : KellyGame ι} {d : ι → ℝ} (hd : G.IsSocialOptimum d)
    {i j : ι} (hij : i ≠ j) (hdi : 0 < d i) {di' dj' : ℝ}
    (hderiv_i : HasDerivWithinAt (G.utility i) di' (Icc 0 G.capacity) (d i))
    (hderiv_j : HasDerivWithinAt (G.utility j) dj' (Icc 0 G.capacity) (d j)) :
    dj' ≤ di' := by
  classical
  set φ : ℝ → ℝ := fun t => G.utility i (d i - t) + G.utility j (d j + t)
  have hsum_ij : d i + d j ≤ G.capacity :=
    (Finset.sum_pair (f := d) hij ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset ι)) fun k _ _ => hd.1.1 k).trans hd.1.2
  have hφ_i : HasDerivWithinAt (fun t => G.utility i (d i - t)) (-di') (Icc 0 (d i)) 0 := by
    simpa only [Function.comp_def, mul_neg_one] using
      (by simpa only [sub_zero] using hderiv_i :
        HasDerivWithinAt (G.utility i) di' (Icc 0 G.capacity) (d i - 0)).comp 0
        (((hasDerivAt_id' (0 : ℝ)).const_sub (d i)).hasDerivWithinAt (s := Icc 0 (d i)))
        fun t ht => ⟨sub_nonneg.mpr ht.2,
          by linarith [ht.1, G.isFeasibleAllocation_le_capacity hd.1 i]⟩
  have hφ_j : HasDerivWithinAt (fun t => G.utility j (d j + t)) dj' (Icc 0 (d i)) 0 := by
    simpa only [Function.comp_def, mul_one] using
      (by simpa only [add_zero] using hderiv_j :
        HasDerivWithinAt (G.utility j) dj' (Icc 0 G.capacity) (d j + 0)).comp 0
        (((hasDerivAt_id' (0 : ℝ)).const_add (d j)).hasDerivWithinAt (s := Icc 0 (d i)))
        fun t ht => ⟨add_nonneg (hd.1.1 j) ht.1, by linarith [ht.2, hsum_ij]⟩
  have hφ_deriv : HasDerivWithinAt φ (-di' + dj') (Ici 0) 0 :=
    (hφ_i.add hφ_j).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hdi)
  have hφ_max : ∀ t ∈ Icc 0 (d i), φ t ≤ φ 0 := by
    intro t ht
    set d₁ := Function.update d i (d i - t)
    set x := Function.update d₁ j (d j + t)
    have hd₁j : d₁ j = d j := Function.update_of_ne hij.symm _ _
    have hx_feas : G.IsFeasibleAllocation x := by
      refine ⟨fun k => ?_, ?_⟩
      · rcases eq_or_ne k j with rfl | hkj
        · update_simp [x]
          linarith [hd.1.1 k, ht.1]
        · rcases eq_or_ne k i with rfl | hki
          · update_simp [x, d₁]
            linarith [ht.2]
          · update_simp [x, d₁] using hd.1.1 k
      · have h1 := sum_comp_update_eq (fun _ z => z) d₁ j (d j + t)
        rw [hd₁j, sum_comp_update_eq (fun _ z => z) d i (d i - t)] at h1
        linarith [hd.1.2]
    have hle := hd.2 x hx_feas
    have h1 := sum_comp_update_eq G.utility d₁ j (d j + t)
    rw [hd₁j, sum_comp_update_eq G.utility d i (d i - t)] at h1
    simp only [welfare, φ, sub_zero, add_zero] at hle ⊢
    linarith
  linarith [hasDerivWithinAt_nonpos_of_eventually_le hφ_deriv
    (Filter.mem_of_superset (Icc_mem_nhdsGE hdi) hφ_max)]

/-- KKT multiplier condition necessary for a capacity-exhausting maximizer on the simplex. -/
theorem simplex_kkt_of_maximizer {G : KellyGame ι} (hC : 0 < G.capacity)
    {f f' : ι → ℝ → ℝ}
    (hd_deriv : ∀ i, ∀ x ∈ Icc 0 G.capacity, HasDerivWithinAt (f i) (f' i x) (Icc 0 G.capacity) x)
    {d : ι → ℝ} (hd : G.IsFeasibleAllocation d) (hsum : ∑ i, d i = G.capacity)
    (hmax : ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d i)) :
    ∃ μ, (∀ i, f' i (d i) ≤ μ) ∧ (∀ i, 0 < d i → f' i (d i) = μ) := by
  have hopt : (⟨G.capacity, f⟩ : KellyGame ι).IsSocialOptimum d := ⟨hd, hmax⟩
  have hswap : ∀ i j, 0 < d i → f' j (d j) ≤ f' i (d i) := fun i j hdi => by
    rcases eq_or_ne i j with rfl | hij
    · exact le_rfl
    · exact hopt.swap_deriv_le hij hdi
        (hd_deriv i (d i) ⟨hd.1 i, G.isFeasibleAllocation_le_capacity hd i⟩)
        (hd_deriv j (d j) ⟨hd.1 j, G.isFeasibleAllocation_le_capacity hd j⟩)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ) (hsum.symm ▸ hC)
  exact ⟨f' i₀ (d i₀), fun j => hswap i₀ j hi₀,
    fun j hj => le_antisymm (hswap i₀ j hi₀) (hswap j i₀ hj)⟩

/-- Variational inequality implied by nonnegative KKT conditions on the simplex. -/
theorem simplex_variational_of_kkt {G : KellyGame ι}
    {f' : ι → ℝ → ℝ} {d : ι → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hsum : ∑ i, d i = G.capacity)
    (hle : ∀ i, f' i (d i) ≤ μ) (heq : ∀ i, 0 < d i → f' i (d i) = μ)
    (hd0 : ∀ i, 0 ≤ d i) {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    ∑ i, f' i (d i) * (x i - d i) ≤ 0 := by
  calc ∑ i, f' i (d i) * (x i - d i)
      ≤ ∑ i, μ * (x i - d i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases eq_or_lt_of_le (hd0 i) with h0 | hpos
        · rw [← h0, sub_zero]
          exact mul_le_mul_of_nonneg_right (h0 ▸ hle i) (hx.1 i)
        · rw [heq i hpos]
    _ = μ * (∑ i, x i - ∑ i, d i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith [hx.2])

/-- Concave simplex KKT conditions are sufficient for global optimality over feasible
allocations. -/
theorem simplex_maximizer_of_kkt {G : KellyGame ι}
    {f f' : ι → ℝ → ℝ}
    (hconc : ∀ i, ConcaveOn ℝ (Icc 0 G.capacity) (f i))
    (hd_deriv : ∀ i, ∀ x ∈ Icc 0 G.capacity, HasDerivWithinAt (f i) (f' i x) (Icc 0 G.capacity) x)
    {d : ι → ℝ} (hd : G.IsFeasibleAllocation d) (hsum : ∑ i, d i = G.capacity)
    {μ : ℝ} (hμ : 0 ≤ μ) (hle : ∀ i, f' i (d i) ≤ μ) (heq : ∀ i, 0 < d i → f' i (d i) = μ)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    ∑ i, f i (x i) ≤ ∑ i, f i (d i) := by
  have htan : ∑ i, f i (x i) ≤ ∑ i, (f i (d i) + f' i (d i) * (x i - d i)) :=
    Finset.sum_le_sum fun i _ =>
      (hconc i).le_add_mul_of_hasDerivWithinAt
        ⟨hd.1 i, G.isFeasibleAllocation_le_capacity hd i⟩
        ⟨hx.1 i, G.isFeasibleAllocation_le_capacity hx i⟩
        (hd_deriv i (d i) ⟨hd.1 i, G.isFeasibleAllocation_le_capacity hd i⟩)
  rw [Finset.sum_add_distrib] at htan
  linarith [simplex_variational_of_kkt hμ hsum hle heq hd.1 hx]

/-- A strictly concave separable objective has at most one maximizer on the simplex. -/
theorem simplex_maximizer_unique_of_strictConcaveOn {G : KellyGame ι}
    {f : ι → ℝ → ℝ} (hstrict : ∀ i, StrictConcaveOn ℝ (Icc 0 G.capacity) (f i))
    {d₁ d₂ : ι → ℝ} (hd₁ : G.IsFeasibleAllocation d₁) (hd₂ : G.IsFeasibleAllocation d₂)
    (hmax₁ : ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d₁ i))
    (hmax₂ : ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d₂ i)) :
    d₁ = d₂ := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, d₁ k ≠ d₂ k := Function.ne_iff.mp hne
  set m : ι → ℝ := fun i => (1 / 2 : ℝ) * d₁ i + (1 / 2 : ℝ) * d₂ i
  have hm_feas : G.IsFeasibleAllocation m := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [m]
      linarith [hd₁.1 i, hd₂.1 i]
    · simp only [m, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hd₁.2, hd₂.2]
  have hle_i : ∀ i, (1 / 2 : ℝ) * f i (d₁ i) + (1 / 2 : ℝ) * f i (d₂ i) ≤ f i (m i) := fun i =>
    (hstrict i).concaveOn.2
      ⟨hd₁.1 i, G.isFeasibleAllocation_le_capacity hd₁ i⟩
      ⟨hd₂.1 i, G.isFeasibleAllocation_le_capacity hd₂ i⟩
      (by norm_num) (by norm_num) (by norm_num)
  have hlt_k : (1 / 2 : ℝ) * f k (d₁ k) + (1 / 2 : ℝ) * f k (d₂ k) < f k (m k) :=
    (hstrict k).2
      ⟨hd₁.1 k, G.isFeasibleAllocation_le_capacity hd₁ k⟩
      ⟨hd₂.1 k, G.isFeasibleAllocation_le_capacity hd₂ k⟩
      hk (by norm_num) (by norm_num) (by norm_num)
  have hsum_lt :
      ∑ i, ((1 / 2 : ℝ) * f i (d₁ i) + (1 / 2 : ℝ) * f i (d₂ i)) < ∑ i, f i (m i) :=
    Finset.sum_lt_sum (fun i _ => hle_i i) ⟨k, Finset.mem_univ k, hlt_k⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  linarith [hmax₁ m hm_feas, hmax₂ m hm_feas]

end SimplexKKT

/-! ### Price-taking competitive equilibrium (Theorem 21.1) -/

section CompetitiveEquilibrium

variable [Fintype ι]

/-- **First Welfare Theorem for Kelly's mechanism** ([Johari2007], §21.2, Theorem 21.1;
[Kelly1997]): every price-taking competitive equilibrium `(w, μ)` induces a socially optimal
allocation `G.allocation w` (without assuming concavity or differentiability). -/
theorem IsCompetitiveEquilibrium.isSocialOptimum {G : KellyGame ι} (hC : 0 < G.capacity)
    {w : ι → ℝ} {μ : ℝ} (hce : G.IsCompetitiveEquilibrium w μ) :
    G.IsSocialOptimum (G.allocation w) := by
  obtain ⟨hw, hμ, hprice, hopt⟩ := hce
  have hsum_w : ∑ j, w j = μ * G.capacity := by
    rw [hprice, price, div_mul_cancel₀ _ hC.ne']
  have halloc : ∀ i, G.allocation w i = w i / μ := fun i => by
    rw [G.allocation_eq_div_price hC.ne', ← hprice]
  refine ⟨G.isFeasibleAllocation_allocation hC.le hw, fun x hx => ?_⟩
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => by
    simpa only [mul_div_cancel_left₀ _ hμ.ne', ← halloc i] using
      hopt i (μ * x i) (mul_nonneg hμ.le (hx.1 i))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ineq
  have hcap : μ * ∑ i, x i ≤ ∑ i, w i := hsum_w ▸ mul_le_mul_of_nonneg_left hx.2 hμ.le
  change ∑ i, G.utility i (x i) ≤ ∑ i, G.utility i (G.allocation w i)
  linarith

/-- First-order KKT characterization of `SYSTEM` optima for admissible utilities. -/
theorem isSocialOptimum_iff_kkt [Nonempty ι] {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {d : ι → ℝ} :
    G.IsSocialOptimum d ↔
      G.IsFeasibleAllocation d ∧ ∑ i, d i = G.capacity ∧
        ∃ μ, 0 < μ ∧
          (∀ i, derivWithin (G.utility i) (Ici 0) (d i) ≤ μ) ∧
          (∀ i, 0 < d i → derivWithin (G.utility i) (Ici 0) (d i) = μ) := by
  have hderiv_Icc : ∀ i, ∀ x ∈ Icc 0 G.capacity,
      HasDerivWithinAt (G.utility i) (derivWithin (G.utility i) (Ici 0) x)
        (Icc 0 G.capacity) x := fun i x hx =>
    ((hU i).hasDerivWithinAt hx.1).mono fun _ hz => hz.1
  constructor
  · rintro ⟨hd, hmax⟩
    have hsum := simplex_maximizer_sum_eq_capacity
      (fun i => (hU i).strictMonoOn.mono fun _ hz => hz.1) hd hmax
    obtain ⟨μ, hle, heq⟩ := simplex_kkt_of_maximizer hC hderiv_Icc hd hsum hmax
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨hd, hsum, μ, ((hU i₀).derivWithin_pos (hd.1 i₀)).trans_le (hle i₀), hle, heq⟩
  · rintro ⟨hd, hsum, μ, hμ, hle, heq⟩
    refine ⟨hd, fun x hx => simplex_maximizer_of_kkt
      (fun i => (hU i).concaveOn.subset (fun _ hz => hz.1) (convex_Icc 0 G.capacity))
      hderiv_Icc hd hsum hμ.le hle heq hx⟩

/-- Every social optimum for strictly increasing utilities exhausts the resource capacity. -/
theorem IsSocialOptimum.sum_eq_capacity [Nonempty ι] {G : KellyGame ι}
    (hmono : ∀ i, StrictMonoOn (G.utility i) (Icc 0 G.capacity))
    {d : ι → ℝ} (hd : G.IsSocialOptimum d) :
    ∑ i, d i = G.capacity :=
  simplex_maximizer_sum_eq_capacity hmono hd.1 hd.2

/-- Existence of a socially optimal allocation for `SYSTEM` with positive capacity and continuous
utilities on `[0, C]`. -/
theorem exists_isSocialOptimum {G : KellyGame ι} (hC : 0 ≤ G.capacity)
    (hcont : ∀ i, ContinuousOn (G.utility i) (Icc 0 G.capacity)) :
    ∃ d, G.IsSocialOptimum d :=
  exists_simplex_maximizer hC hcont

/-- Existence and uniqueness of the socially optimal allocation for `SYSTEM` with strictly concave
continuous utilities on `[0, C]`. -/
theorem existsUnique_isSocialOptimum_of_strictConcaveOn {G : KellyGame ι} (hC : 0 ≤ G.capacity)
    (hcont : ∀ i, ContinuousOn (G.utility i) (Icc 0 G.capacity))
    (hstrict : ∀ i, StrictConcaveOn ℝ (Icc 0 G.capacity) (G.utility i)) :
    ∃! d, G.IsSocialOptimum d := by
  obtain ⟨d, hd⟩ := exists_isSocialOptimum hC hcont
  exact ⟨d, hd, fun d' hd' =>
    simplex_maximizer_unique_of_strictConcaveOn hstrict hd'.1 hd.1 hd'.2 hd.2⟩

/-- **Existence of Kelly competitive equilibrium** ([Johari2007], §21.2, Theorem 21.1;
[Kelly1997]): for `Nonempty ι`, positive capacity `G.capacity`, and admissible utilities, there
exists a competitive equilibrium `(w, μ)`, and its allocation `G.allocation w` solves `SYSTEM`. -/
theorem exists_isCompetitiveEquilibrium [Nonempty ι] {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃ w μ, G.IsCompetitiveEquilibrium w μ ∧ G.IsSocialOptimum (G.allocation w) := by
  obtain ⟨d, hd, hmax⟩ := exists_simplex_maximizer hC.le fun i =>
    (hU i).continuousOn.mono fun _ hz => hz.1
  obtain ⟨_, hsum, μ, hμ, hle, heq⟩ := (isSocialOptimum_iff_kkt hC hU).mp ⟨hd, hmax⟩
  set w : ι → ℝ := fun i => μ * d i
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg hμ.le (hd.1 i)
  have hprice : μ = G.price w := by
    simp only [price, w, ← Finset.mul_sum, hsum, mul_div_cancel_right₀ _ hC.ne']
  have hce : G.IsCompetitiveEquilibrium w μ := by
    refine ⟨hw, hμ, hprice, fun i t ht => ?_⟩
    dsimp only [w]
    rw [mul_div_cancel_left₀ (d i) hμ.ne']
    have htan := (hU i).le_add_derivWithin (hd.1 i) (div_nonneg ht hμ.le)
    have hprod : (derivWithin (G.utility i) (Ici 0) (d i) - μ) * (t / μ - d i) ≤ 0 := by
      rcases eq_or_lt_of_le (hd.1 i) with h0 | hpos
      · rw [← h0, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h0 ▸ hle i)) (div_nonneg ht hμ.le)
      · rw [heq i hpos, sub_self, zero_mul]
    nlinarith [mul_div_cancel₀ t hμ.ne']
  exact ⟨w, μ, hce, hce.isSocialOptimum hC⟩

/-- When utilities are also strictly concave on `[0, ∞)`, the competitive equilibrium `(w, μ)` is
unique. -/
theorem existsUnique_isCompetitiveEquilibrium_of_strictConcaveOn [Nonempty ι] {G : KellyGame ι}
    (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    (hstrict : ∀ i, StrictConcaveOn ℝ (Ici 0) (G.utility i)) :
    ∃! p : (ι → ℝ) × ℝ, G.IsCompetitiveEquilibrium p.1 p.2 := by
  obtain ⟨w, μ, hce, _⟩ := exists_isCompetitiveEquilibrium hC hU
  refine ⟨(w, μ), hce, ?_⟩
  rintro ⟨w', μ'⟩ hce'
  have hopt := hce.isSocialOptimum hC
  have hopt' := hce'.isSocialOptimum hC
  have hd_eq : G.allocation w' = G.allocation w :=
    simplex_maximizer_unique_of_strictConcaveOn
      (fun i => (hstrict i).subset (fun _ hz => hz.1) (convex_Icc 0 G.capacity))
      hopt'.1 hopt.1 hopt'.2 hopt.2
  have hprice_eq : μ' = μ := by
    have hsum_d : ∑ i, G.allocation w i = G.capacity :=
      G.sum_allocation_eq_capacity fun h0 => hce.2.1.ne' <| by
        rw [hce.2.2.1]
        simp only [price, h0, zero_div]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ) (hsum_d.symm ▸ hC)
    have hderiv_eq : ∀ (wb : ι → ℝ) (mb : ℝ), G.IsCompetitiveEquilibrium wb mb →
        0 < G.allocation wb i₀ → derivWithin (G.utility i₀) (Ici 0) (G.allocation wb i₀) = mb := by
      intro wb mb hceb hpos
      have halloc_i : G.allocation wb i₀ = wb i₀ / mb := by
        rw [G.allocation_eq_div_price hC.ne', ← hceb.2.2.1]
      have hwi_pos : 0 < wb i₀ := (div_pos_iff_of_pos_right hceb.2.1).mp (halloc_i ▸ hpos)
      have hmax : IsLocalMax (fun t => G.utility i₀ (t / mb) - t) (wb i₀) := by
        filter_upwards [Ioi_mem_nhds hwi_pos] with t ht
        exact hceb.2.2.2 i₀ t ht.le
      have hda := ((hU i₀).hasDerivWithinAt (div_nonneg hwi_pos.le hceb.2.1.le)).hasDerivAt
        (Ici_mem_nhds (div_pos hwi_pos hceb.2.1))
      have hzero := hmax.hasDerivAt_eq_zero
        ((hda.comp (wb i₀) ((hasDerivAt_id' (wb i₀)).div_const mb)).sub (hasDerivAt_id' (wb i₀)))
      rw [halloc_i]
      field_simp [hceb.2.1.ne'] at hzero
      linarith
    exact (hderiv_eq w' μ' hce' (hd_eq.symm ▸ hi₀)).symm.trans (hd_eq.symm ▸ hderiv_eq w μ hce hi₀)
  ext i
  · have hi := congrFun hd_eq i
    rw [G.allocation_eq_div_price hC.ne', G.allocation_eq_div_price hC.ne',
      ← hce.2.2.1, ← hce'.2.2.1, hprice_eq] at hi
    exact (div_left_inj₀ hce.2.1.ne').mp hi
  · exact hprice_eq

end CompetitiveEquilibrium

end KellyGame

end Cslib.GameTheory
