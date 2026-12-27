/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/UnstableEquilibrium.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Basic
import CslibFrontier.Foundations.Analysis.ODE.ForwardExistence
import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.Transform
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# An unstable equilibrium does not attract a neighbourhood of any point

Let `v` be a Lipschitz field on `ℝᵐ` that is linear near the point `e`, `v x = A (x - e)`, and let
some solution `exp (t A) y` of the linear equation be unbounded. Then the starts of the solutions of
`ẋ = v x` that do **not** converge to `e` are dense (`dense_not_tendsto_of_eq_mulVec`).

This is stronger than instability, which only says that solutions from starts near `e` leave a fixed
neighbourhood: they could all return to `e` later. It is a statement about convergence to `e`
alone. A solution that does not converge to `e` may converge to another equilibrium, oscillate, or
be unbounded.

## Proof

The solutions exist for all times (`exists_isIntegralCurve_of_lipschitzWith`). For `n : ℕ` let `Kₙ`
be the closed set of the starts whose solution stays within the region where `v` is linear from time
`n` on. A solution that converges to `e` starts in some `Kₙ`, so by Baire's theorem it is enough
that no `Kₙ` has an interior point `a`. If it had one, then, since solutions can be followed
backwards and depend continuously on their start, all solutions from starts near the state of `a` at
time `n` would stay in the linear region for ever, although the difference of two of them can be a
small multiple of `exp (t A) y`.
-/

public section

open Set Metric Filter Topology Matrix NormedSpace
open scoped NNReal

namespace Cslib.ForMathlib

variable {ι : Type*} [Fintype ι] {v : (ι → ℝ) → ι → ℝ} {K : ℝ≥0}

/-- A Lipschitz field has a solution on `[0, ∞)` from every start. -/
private theorem exists_forward (hv : LipschitzWith K v) (x₀ : ι → ℝ) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt x (v (x t)) (Ici 0) t := by
  refine exists_hasDerivWithinAt_Ici_of_bounded (F := fun _ => v) (fun _ => continuousOn_const)
    (fun _ => ⟨K, fun _ _ => hv.lipschitzOnWith⟩) fun T =>
      ⟨gronwallBound ‖x₀‖ K ‖v 0‖ T, fun s hs x hx₀ hx => ?_⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (δ := ‖x₀‖) (K := K) (ε := ‖v 0‖)
    (fun t ht => (hx t ht).continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (by rw [hx₀]) (fun t _ => ?_) s (right_mem_Icc.2 hs.1)
  · rw [sub_zero] at h
    exact h.trans (gronwallBound_mono (norm_nonneg _) (norm_nonneg _) K.coe_nonneg hs.2)
  · have h₁ := hv.dist_le_mul (x t) 0
    rw [dist_zero_right, dist_eq_norm] at h₁
    linarith [norm_le_norm_sub_add (v (x t)) (v 0)]

/-- **Global existence.** A Lipschitz field on `ℝᵐ` has a solution on `ℝ` through every point. -/
theorem exists_isIntegralCurve_of_lipschitzWith (hv : LipschitzWith K v) (x₀ : ι → ℝ) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsIntegralCurve x fun _ => v := by
  obtain ⟨a, ha₀, ha⟩ := exists_forward hv x₀
  obtain ⟨b, hb₀, hb⟩ := exists_forward (v := fun x => -v x) (K := K) hv.neg x₀
  have hb' (t : ℝ) (ht : t ≤ 0) : HasDerivWithinAt (fun s => b (-s)) (v (b (-t))) (Iic 0) t := by
    have := (hb (-t) (by linarith)).scomp t (hasDerivAt_neg t).hasDerivWithinAt
      (s := Iic 0) fun s hs => neg_nonneg.2 hs
    simpa [Function.comp_def] using this
  refine ⟨fun t => if 0 ≤ t then a t else b (-t), by simpa using ha₀, fun t => ?_⟩
  have hR : EqOn (fun t => if 0 ≤ t then a t else b (-t)) a (Ici 0) := fun s hs => ite_eq_left hs
  have hL : EqOn (fun t => if 0 ≤ t then a t else b (-t)) (fun s => b (-s)) (Iic 0) := by
    intro s hs
    rcases (mem_Iic.1 hs).eq_or_lt with rfl | hs
    · simp [ha₀, hb₀]
    · exact ite_eq_right (not_le.2 hs)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (((hb' t ht.le).congr hL (hL ht.le)).hasDerivAt (Iic_mem_nhds ht)).congr_deriv
      (congrArg v (hL ht.le).symm)
  · have h₁ := ((ha 0 le_rfl).congr hR (hR self_mem_Ici)).congr_deriv
      (congrArg v (hR self_mem_Ici).symm)
    have h₂ := ((hb' 0 le_rfl).congr hL (hL self_mem_Iic)).congr_deriv
      (congrArg v (hL self_mem_Iic).symm)
    exact hasDerivWithinAt_univ.1 (Iic_union_Ici (a := (0 : ℝ)) ▸ h₂.union h₁)
  · exact (((ha t ht.le).congr hR (hR ht.le)).hasDerivAt (Ici_mem_nhds ht)).congr_deriv
      (congrArg v (hR ht.le).symm)

/-- Two solutions separate at most exponentially, in both directions of time. -/
private theorem dist_le (hv : LipschitzWith K v) {x y : ℝ → ι → ℝ}
    (hx : IsIntegralCurve x fun _ => v) (hy : IsIntegralCurve y fun _ => v) (t : ℝ) :
    dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (K * |t|) := by
  have key {w : (ι → ℝ) → ι → ℝ} (hw : LipschitzWith K w) {x y : ℝ → ι → ℝ}
      (hx : IsIntegralCurve x fun _ => w) (hy : IsIntegralCurve y fun _ => w) {t : ℝ} (ht : 0 ≤ t) :
      dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (K * t) := by
    have := dist_le_of_trajectories_ODE (v := fun _ => w) (a := 0) (b := t) (fun _ => hw)
      (fun s _ => (hx s).continuousAt.continuousWithinAt) (fun s _ => (hx s).hasDerivWithinAt)
      (fun s _ => (hy s).continuousAt.continuousWithinAt) (fun s _ => (hy s).hasDerivWithinAt)
      le_rfl t (right_mem_Icc.2 ht)
    rwa [sub_zero] at this
  have hrev {x : ℝ → ι → ℝ} (hx : IsIntegralCurve x fun _ => v) :
      IsIntegralCurve (fun s => x (-s)) fun _ x => -v x := fun s => by
    simpa [Function.comp_def] using (hx (-s)).scomp s (hasDerivAt_neg s)
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using key hv hx hy ht
  · simpa [abs_of_nonpos ht] using key hv.neg (hrev hx) (hrev hy) (neg_nonneg.2 ht)

/-- The solutions as a flow `X`: continuous in the start at each time, with the group law. -/
private theorem exists_flow (hv : LipschitzWith K v) :
    ∃ X : (ι → ℝ) → ℝ → ι → ℝ, (∀ a, X a 0 = a) ∧ (∀ a, IsIntegralCurve (X a) fun _ => v) ∧
      (∀ t, Continuous fun a => X a t) ∧ ∀ a s t, X (X a s) t = X a (s + t) := by
  choose X hX₀ hX using exists_isIntegralCurve_of_lipschitzWith hv
  refine ⟨X, hX₀, hX, fun t => ?_, fun a s t => ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := (Real.exp (K * |t|)).toNNReal)
      fun a b => ?_).continuous
    have := dist_le hv (hX a) (hX b) t
    rwa [hX₀, hX₀, mul_comm, ← Real.coe_toNNReal _ (Real.exp_pos _).le] at this
  · have h := (hX a).comp_add s
    have := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := 0) (v := fun _ => v)
      (fun _ => hv.lipschitzOnWith) (fun t => ⟨hX (X a s) t, trivial⟩)
      (fun t => ⟨h t, trivial⟩) (by simp [hX₀])
    rw [this, Function.comp_apply, add_comm]

variable [DecidableEq ι] {e : ι → ℝ} {A : Matrix ι ι ℝ} {r : ℝ}

/-- Two solutions that stay where the field is linear differ by a bounded solution of the linear
equation. -/
private theorem norm_exp_mulVec_sub_le (hA : ∀ x ∈ closedBall e r, v x = A *ᵥ (x - e))
    {x y : ℝ → ι → ℝ} (hx : IsIntegralCurve x fun _ => v) (hy : IsIntegralCurve y fun _ => v)
    (hxr : ∀ t ≥ 0, x t ∈ closedBall e r) (hyr : ∀ t ≥ 0, y t ∈ closedBall e r) {t : ℝ}
    (ht : 0 ≤ t) : ‖exp (t • A) *ᵥ (x 0 - y 0)‖ ≤ r + r := by
  have h := Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt (A := A) (x := fun t => x t - y t)
    (fun s hs => ((hx s).sub (hy s)).hasDerivWithinAt.congr_deriv (by
      beta_reduce
      rw [hA _ (hxr s hs), hA _ (hyr s hs), ← mulVec_sub, sub_sub_sub_cancel_right])) ht
  rw [← h, ← dist_eq_norm]
  exact dist_triangle_right _ _ e |>.trans (add_le_add (hxr t ht) (hyr t ht))

/-- **The starts of solutions that do not converge to an unstable equilibrium are dense.** Let the
Lipschitz field `v` be `x ↦ A (x - e)` on a ball around `e`, and let `exp (t A) y` be unbounded for
some `y`. Then arbitrarily near to every point there is the start of a solution of `ẋ = v x` that
does not converge to `e`. -/
theorem dense_not_tendsto_of_eq_mulVec (hv : LipschitzWith K v) (hr : 0 < r)
    (hA : ∀ x ∈ closedBall e r, v x = A *ᵥ (x - e)) {y : ι → ℝ}
    (hy : Tendsto (fun t : ℝ => ‖exp (t • A) *ᵥ y‖) atTop atTop) :
    Dense {a | ∃ x : ℝ → ι → ℝ, x 0 = a ∧ IsIntegralCurve x (fun _ => v) ∧
      ¬Tendsto x atTop (𝓝 e)} := by
  obtain ⟨X, hX₀, hX, hXc, hXg⟩ := exists_flow hv
  let S (n : ℕ) : Set (ι → ℝ) := {a | ∀ t : ℝ, n ≤ t → X a t ∈ closedBall e r}
  have hS (n : ℕ) : IsClosed (S n) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_closedBall.preimage (hXc t)
  have hint (n : ℕ) : interior (S n) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun a ha => ?_
    -- the states at time `n` of the solutions from the interior of `S n` form an open set
    have hopen : IsOpen ((X · (-n)) ⁻¹' interior (S n)) := isOpen_interior.preimage (hXc _)
    have hmem : X a n ∈ (X · (-n)) ⁻¹' interior (S n) := by
      simpa [hXg, hX₀] using ha
    have hcurve : Continuous fun δ : ℝ => X a n + δ • y := by fun_prop
    have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0, X a n + δ • y ∈ (X · (-n)) ⁻¹' interior (S n) :=
      ((hcurve.tendsto' 0 _ (by simp)).eventually (hopen.mem_nhds hmem)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ₀⟩ := (hnear.and self_mem_nhdsWithin).exists
    have hstay {b : ι → ℝ} (hb : b ∈ (X · (-n)) ⁻¹' interior (S n)) :
        ∀ t ≥ 0, X b t ∈ closedBall e r := fun t ht => by
      simpa [hXg] using interior_subset hb (n + t) (by linarith)
    have hbound (t : ℝ) (ht : 0 ≤ t) : ‖exp (t • A) *ᵥ y‖ ≤ (r + r) / δ := by
      have := norm_exp_mulVec_sub_le hA (hX _) (hX _) (hstay hδ) (hstay hmem) ht
      rw [hX₀, hX₀, add_sub_cancel_left, mulVec_smul, norm_smul,
        Real.norm_of_nonneg (le_of_lt hδ₀)] at this
      exact (le_div_iff₀' hδ₀).2 this
    obtain ⟨t, ht₀, ht⟩ := ((eventually_ge_atTop 0).and
      (hy.eventually_gt_atTop ((r + r) / δ))).exists
    exact absurd (hbound t ht₀) (not_le.2 ht)
  refine (dense_iInter_of_isOpen_nat (fun n => (hS n).isOpen_compl)
    fun n => interior_eq_empty_iff_dense_compl.1 (hint n)).mono fun a ha => ⟨X a, hX₀ a, hX a, ?_⟩
  intro hlim
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (closedBall_mem_nhds e hr))
  exact mem_iInter.1 ha ⌈T⌉₊ fun t ht => hT t ((Nat.le_ceil T).trans ht)

end Cslib.ForMathlib
