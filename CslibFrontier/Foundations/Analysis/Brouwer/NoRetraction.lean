/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Topology/MetricSpace/Brouwer.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.Analysis.Kakutani
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The no-retraction theorem

A compact convex set `K` with nonempty interior in a real normed space does not retract onto its
frontier: no map that is continuous on `K` sends `K` into `frontier K` and fixes every point of
`frontier K`.

The proof is the usual reduction to Brouwer's fixed-point theorem
(`Cslib.Brouwer.exists_isFixedPt_of_isCompact_convex`), after noting that compactness and nonempty
interior imply `FiniteDimensional ℝ E`. Fix an interior point `c`. Given a
retraction `r`, send `x` to the frontier point opposite to `r x` as seen from `c`, which is computed
with the Minkowski gauge of `K` around `c`. This is a continuous self-map of `K`. A fixed point lies
on the frontier, so `r` fixes it, and it is then opposite to itself, which is impossible.

## Main results

* `Cslib.Brouwer.not_exists_retraction_frontier`: the no-retraction theorem for compact convex sets
  with nonempty interior.
* `Cslib.Brouwer.not_exists_retraction_sphere`: a closed ball of positive radius does not retract
  onto its sphere.
-/

public section

open Set Function Metric Topology

namespace Cslib.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The frontier of a convex set `K`, in terms of the gauge of `K` around an interior point `c`. -/
private theorem gauge_sub_eq_one_iff {K : Set E} (hconv : Convex ℝ K) {c : E}
    (h0 : (c + ·) ⁻¹' K ∈ 𝓝 0) (x : E) :
    gauge ((c + ·) ⁻¹' K) (x - c) = 1 ↔ x ∈ frontier K := by
  rw [gauge_eq_one_iff_mem_frontier (hconv.translate_preimage_right c) h0,
    ← Homeomorph.coe_addLeft, ← Homeomorph.preimage_frontier]
  simp

/-- **No-retraction theorem**: a compact convex set with nonempty interior in a real normed space
does not retract onto its frontier. -/
theorem not_exists_retraction_frontier {K : Set E} (hcomp : IsCompact K)
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    ¬ ∃ r : E → E, ContinuousOn r K ∧ MapsTo r K (frontier K) ∧ ∀ x ∈ frontier K, r x = x := by
  rintro ⟨r, hr, hmaps, hfix⟩
  obtain ⟨c, hc⟩ := hint
  obtain ⟨ε, hε, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have : FiniteDimensional ℝ E := FiniteDimensional.of_isCompact_closedBall ℝ hε
    (hcomp.of_isClosed_subset isClosed_closedBall hball)
  let S : Set E := (c + ·) ⁻¹' K
  have h0 : S ∈ 𝓝 0 := (continuous_const_add c).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.mp hc)
  have hSb : Bornology.IsVonNBounded ℝ S := (NormedSpace.isVonNBounded_iff ℝ).2
    ((Homeomorph.addLeft c).isCompact_preimage.2 hcomp).isBounded
  have hv (x : E) (hx : x ∈ K) : c - r x ≠ 0 := fun h =>
    (hmaps hx).2 (sub_eq_zero.mp h ▸ hc)
  have hpos (x : E) (hx : x ∈ K) : 0 < gauge S (c - r x) :=
    (gauge_pos (absorbent_nhds_zero h0) hSb).2 (hv x hx)
  let g : E → E := fun x => c + (gauge S (c - r x))⁻¹ • (c - r x)
  have hg (x : E) (hx : x ∈ K) : g x ∈ frontier K := by
    rw [← gauge_sub_eq_one_iff hconv h0, add_sub_cancel_left,
      gauge_smul_of_nonneg (inv_nonneg.2 (hpos x hx).le), smul_eq_mul]
    exact inv_mul_cancel₀ (hpos x hx).ne'
  have hvc : ContinuousOn (fun x => c - r x) K := continuousOn_const.sub hr
  have hgc : ContinuousOn g K := continuousOn_const.add
    ((((continuous_gauge (hconv.translate_preimage_right c) h0).comp_continuousOn hvc).inv₀
      fun x hx => (hpos x hx).ne').smul hvc)
  obtain ⟨x, hx, hgx⟩ := exists_isFixedPt_of_isCompact_convex ⟨c, interior_subset hc⟩ hcomp hconv
    (fun x hx => hcomp.isClosed.frontier_subset (hg x hx)) hgc
  have hrx : r x = x := hfix x (hgx ▸ hg x hx)
  have ha := inv_pos.2 (hpos x hx)
  have hxc : (1 + (gauge S (c - r x))⁻¹) • (c - r x) = 0 := by
    have h : c + (gauge S (c - r x))⁻¹ • (c - r x) = r x := hgx.trans hrx.symm
    rw [add_smul, one_smul, sub_add_eq_add_sub, h, sub_self]
  exact hv x hx ((smul_eq_zero.mp hxc).resolve_left (by positivity))

/-- A closed ball of positive radius in a finite-dimensional real normed space does not retract onto
its sphere. -/
theorem not_exists_retraction_sphere [FiniteDimensional ℝ E] (c : E) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ r : E → E, ContinuousOn r (closedBall c R) ∧ MapsTo r (closedBall c R) (sphere c R) ∧
      ∀ x ∈ sphere c R, r x = x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← frontier_closedBall c hR.ne']
  exact not_exists_retraction_frontier (isCompact_closedBall c R) (convex_closedBall c R)
    ⟨c, ball_subset_interior_closedBall (mem_ball_self hR)⟩

end Cslib.Brouwer
