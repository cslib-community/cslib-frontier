/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convexity in complete CAT(0) spaces

Facts about midpoints in a complete CAT(0) space `Y`, derived from the CN inequality alone.

* **Midpoints of two sides.** For a triangle `a, b, c`, the midpoints of `[a, b]` and `[a, c]` are
  at most `|bc| / 2` apart (`Cslib.CAT0.dist_mid_mid_le`), so the midpoints of two segments are at
  most the mean of the distances of their ends apart (`Cslib.CAT0.dist_mid_mid_le_add`, Busemann
  convexity at midpoints) [BridsonHaefliger1999, II.2.2].
* **Isometries.** An isometry maps midpoints to midpoints (`Cslib.CAT0.mid_apply`), so its
  displacement `x ↦ |x T(x)|` is convex at midpoints (`Cslib.CAT0.dist_mid_apply_le`).
* **Convex sets** (`Cslib.CAT0.MidConvex`: closed under midpoints): closed balls, sublevel sets of
  displacements, and intersections. The squared distance to a nonempty closed convex set is convex
  at midpoints (`Cslib.CAT0.infDist_mid_sq_le`).
* **Minimizers.** A continuous function that is convex at midpoints attains its infimum on a
  nonempty bounded closed convex set (`Cslib.CAT0.exists_isMinOn_of_midConvex`). The sublevel sets
  near the infimum are nested; the nearest points of a fixed point on them form a Cauchy sequence
  by the projection inequality, and its limit lies in all of them.

## Main definitions

* `Cslib.CAT0.MidConvex`: a set closed under midpoints.

## Main results

* `Cslib.CAT0.eq_mid_of_dist`, `Cslib.CAT0.mid_comm`: the midpoint is determined by its distances.
* `Cslib.CAT0.dist_mid_mid_le`, `Cslib.CAT0.dist_mid_mid_le_add`.
* `Cslib.CAT0.mid_apply`, `Cslib.CAT0.dist_mid_apply_le`.
* `Cslib.CAT0.midConvex_closedBall`, `Cslib.CAT0.midConvex_setOf_dist_apply_le`,
  `Cslib.CAT0.MidConvex.inter`, `Cslib.CAT0.MidConvex.iInter`, `Cslib.CAT0.MidConvex.exists_proj`.
* `Cslib.CAT0.infDist_mid_sq_le`.
* `Cslib.CAT0.exists_isMinOn_of_midConvex`.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*][BridsonHaefliger1999]
-/

public section

open Filter Topology Metric

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-! ### Midpoints -/

/-- A point at half the distance from both ends is the midpoint. -/
theorem eq_mid_of_dist {x v m : Y} (h1 : dist x m = dist x v / 2) (h2 : dist m v = dist x v / 2) :
    m = mid x v := by
  obtain ⟨γ, -, hγ⟩ := existsUnique_dist_eq x v (t := 1 / 2) (by norm_num) (by norm_num)
  have e1 : dist x m = 1 / 2 * dist x v ∧ dist m v = (1 - 1 / 2) * dist x v :=
    ⟨by linarith, by linarith⟩
  have e2 : dist x (mid x v) = 1 / 2 * dist x v ∧ dist (mid x v) v = (1 - 1 / 2) * dist x v :=
    ⟨by rw [dist_mid_left]; ring, by rw [dist_mid_right]; ring⟩
  exact (hγ m e1).trans (hγ _ e2).symm

/-- The midpoint does not depend on the order of the ends. -/
theorem mid_comm (x v : Y) : mid x v = mid v x :=
  eq_mid_of_dist (x := v) (v := x) (by rw [dist_comm, dist_mid_right, dist_comm])
    (by rw [dist_comm, dist_mid_left, dist_comm])

/-- **Midpoints of two sides.** The midpoints of `[a, b]` and `[a, c]` are at most `|bc| / 2`
apart. -/
theorem dist_mid_mid_le (a b c : Y) : dist (mid a b) (mid a c) ≤ dist b c / 2 := by
  have h1 := dist_mid_sq_le a b (mid a c)
  have h2 := dist_mid_sq_le a c b
  have h3 : dist (mid a c) a = dist a c / 2 := by rw [dist_comm]; exact dist_mid_left a c
  rw [h3, dist_comm (mid a c) b] at h1
  rw [dist_comm b a] at h2
  have h4 : dist (mid a b) (mid a c) ^ 2 ≤ (dist b c / 2) ^ 2 := by
    rw [dist_comm]
    nlinarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h4

/-- **Busemann convexity at midpoints.** The midpoints of `[x, y]` and `[x', y']` are at most the
mean of `|xx'|` and `|yy'|` apart. -/
theorem dist_mid_mid_le_add (x y x' y' : Y) :
    dist (mid x y) (mid x' y') ≤ (dist x x' + dist y y') / 2 := by
  have h1 := dist_mid_mid_le x y y'
  have h2 := dist_mid_mid_le y' x x'
  rw [← mid_comm x y', ← mid_comm x' y'] at h2
  linarith [dist_triangle (mid x y) (mid x y') (mid x' y')]

/-- An isometry maps midpoints to midpoints. -/
theorem mid_apply {T : Y → Y} (hT : Isometry T) (x v : Y) : T (mid x v) = mid (T x) (T v) :=
  eq_mid_of_dist (by rw [hT.dist_eq, hT.dist_eq, dist_mid_left])
    (by rw [hT.dist_eq, hT.dist_eq, dist_mid_right])

/-- **Displacement is convex at midpoints.** -/
theorem dist_mid_apply_le {T : Y → Y} (hT : Isometry T) (x v : Y) :
    dist (mid x v) (T (mid x v)) ≤ (dist x (T x) + dist v (T v)) / 2 := by
  rw [mid_apply hT]
  exact dist_mid_mid_le_add x v (T x) (T v)

/-! ### Convex sets -/

/-- A set is *convex* if it contains the midpoint of any two of its points. -/
@[expose] def MidConvex (F : Set Y) : Prop :=
  ∀ x ∈ F, ∀ v ∈ F, mid x v ∈ F

/-- A convex set contains every point with the distances of a midpoint of two of its points, the
form of convexity of `Cslib.CAT0.exists_proj`. -/
theorem MidConvex.mem_of_dist {F : Set Y} (hF : MidConvex F) :
    ∀ x ∈ F, ∀ v ∈ F, ∀ m, dist x m = dist x v / 2 → dist m v = dist x v / 2 → m ∈ F :=
  fun x hx v hv _ h1 h2 => eq_mid_of_dist h1 h2 ▸ hF x hx v hv

/-- Nearest points on a nonempty closed convex set. -/
theorem MidConvex.exists_proj {F : Set Y} (hF : MidConvex F) (hc : IsClosed F) (hne : F.Nonempty)
    (y : Y) : ∃ P ∈ F, (∀ q ∈ F, dist y P ≤ dist y q) ∧
      ∀ q ∈ F, dist y P ^ 2 + dist P q ^ 2 ≤ dist y q ^ 2 :=
  CAT0.exists_proj F hc hne hF.mem_of_dist y

theorem MidConvex.inter {F G : Set Y} (hF : MidConvex F) (hG : MidConvex G) :
    MidConvex (F ∩ G) :=
  fun x hx v hv => ⟨hF x hx.1 v hv.1, hG x hx.2 v hv.2⟩

theorem MidConvex.iInter {ι : Sort*} {F : ι → Set Y} (hF : ∀ i, MidConvex (F i)) :
    MidConvex (⋂ i, F i) := fun x hx v hv =>
  Set.mem_iInter.2 fun i => hF i x (Set.mem_iInter.1 hx i) v (Set.mem_iInter.1 hv i)

/-- Closed balls are convex. -/
theorem midConvex_closedBall (p : Y) (ρ : ℝ) : MidConvex (closedBall p ρ) := by
  intro x hx v hv
  rw [mem_closedBall, dist_comm] at hx hv ⊢
  have h := dist_mid_sq_le x v p
  have hρ : 0 ≤ ρ := dist_nonneg.trans hx
  have hx2 : dist p x ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have hv2 : dist p v ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg hv 2
  have : dist p (mid x v) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg (dist x v)]
  exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 this

/-- The points displaced at most `s` by an isometry form a convex set. -/
theorem midConvex_setOf_dist_apply_le {T : Y → Y} (hT : Isometry T) (s : ℝ) :
    MidConvex {x | dist x (T x) ≤ s} := by
  intro x hx v hv
  have := dist_mid_apply_le hT x v
  have hx' : dist x (T x) ≤ s := hx
  have hv' : dist v (T v) ≤ s := hv
  change dist (mid x v) (T (mid x v)) ≤ s
  linarith

/-- The squared distance to a nonempty closed convex set is convex at midpoints. -/
theorem infDist_mid_sq_le {K : Set Y} (hK : MidConvex K) (hc : IsClosed K) (hne : K.Nonempty)
    (x v : Y) : infDist (mid x v) K ^ 2 ≤ (infDist x K ^ 2 + infDist v K ^ 2) / 2 := by
  obtain ⟨P, hP, hPn, -⟩ := hK.exists_proj hc hne x
  obtain ⟨P', hP', hPn', -⟩ := hK.exists_proj hc hne v
  have hx : infDist x K = dist x P :=
    le_antisymm (infDist_le_dist_of_mem hP) ((le_infDist hne).2 hPn)
  have hv : infDist v K = dist v P' :=
    le_antisymm (infDist_le_dist_of_mem hP') ((le_infDist hne).2 hPn')
  have hm : infDist (mid x v) K ≤ (dist x P + dist v P') / 2 :=
    (infDist_le_dist_of_mem (hK P hP P' hP')).trans (dist_mid_mid_le_add x v P P')
  rw [hx, hv]
  have h0 := infDist_nonneg (x := mid x v) (s := K)
  nlinarith [sq_nonneg (dist x P - dist v P')]

/-! ### Minimizers -/

/-- **Minimizers.** A continuous function, bounded below and convex at midpoints, attains its
infimum on a nonempty bounded closed convex set. -/
theorem exists_isMinOn_of_midConvex {C : Set Y} (hC : IsClosed C) (hne : C.Nonempty)
    (hconv : MidConvex C) (hbdd : Bornology.IsBounded C) {f : Y → ℝ} (hf : Continuous f)
    (hfconv : ∀ x ∈ C, ∀ v ∈ C, f (mid x v) ≤ (f x + f v) / 2) (hfbdd : BddBelow (f '' C)) :
    ∃ o ∈ C, ∀ y ∈ C, f o ≤ f y := by
  set I := sInf (f '' C)
  have hI : ∀ y ∈ C, I ≤ f y := fun y hy => csInf_le hfbdd ⟨y, hy, rfl⟩
  -- The sublevel sets near the infimum.
  set S : ℕ → Set Y := fun n => {w | w ∈ C ∧ f w ≤ I + 1 / (n + 1)} with hS
  have hSne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hne.image f)
      (Nat.one_div_pos_of_nat (n := n))
    exact ⟨w, hw, hlt.le⟩
  have hSc (n : ℕ) : IsClosed (S n) := hC.inter (isClosed_le hf continuous_const)
  have hSconv (n : ℕ) : MidConvex (S n) := fun x hx v hv =>
    ⟨hconv x hx.1 v hv.1, (hfconv x hx.1 v hv.1).trans (by linarith [hx.2, hv.2])⟩
  have hSanti : Antitone S := fun n m hnm w hw => ⟨hw.1, hw.2.trans (by gcongr)⟩
  -- The nearest points of a fixed point.
  obtain ⟨x₀, -⟩ := hne
  choose π hπS hπnear hπproj using fun n => (hSconv n).exists_proj (hSc n) (hSne n) x₀
  set a : ℕ → ℝ := fun n => dist x₀ (π n) ^ 2
  have hgap {n m : ℕ} (h : n ≤ m) : dist (π n) (π m) ^ 2 ≤ a m - a n := by
    have := hπproj n (π m) (hSanti h (hπS m))
    simp only [a]
    linarith
  have ha : Monotone a := fun n m h => by linarith [hgap h, sq_nonneg (dist (π n) (π m))]
  obtain ⟨R, hR⟩ := isBounded_iff.1 hbdd
  obtain ⟨y₀, hy₀⟩ := hSne 0
  have haR (n : ℕ) : a n ≤ (dist x₀ y₀ + R) ^ 2 := by
    have h1 : dist x₀ (π n) ≤ dist x₀ y₀ + R :=
      (dist_triangle x₀ y₀ (π n)).trans (by linarith [hR hy₀.1 (hπS n).1])
    exact pow_le_pow_left₀ dist_nonneg h1 2
  have habove : BddAbove (Set.range a) := ⟨_, by rintro _ ⟨n, rfl⟩; exact haR n⟩
  have hlim := tendsto_atTop_ciSup ha habove
  -- The nearest points form a Cauchy sequence.
  have hcauchy : CauchySeq π := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds (show (⨆ n, a n) - ε ^ 2 < ⨆ n, a n by
      nlinarith))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hgap hn
    have h2 : a n ≤ ⨆ n, a n := le_ciSup habove n
    have h3 := hN N le_rfl
    have h4 : dist (π n) (π N) ^ 2 < ε ^ 2 := by rw [dist_comm]; linarith
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 h4
  obtain ⟨o, ho⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hoS (n : ℕ) : o ∈ S n :=
    (hSc n).mem_of_tendsto ho (eventually_atTop.2 ⟨n, fun m hm => hSanti hm (hπS m)⟩)
  have hto : Tendsto (fun n : ℕ => I + 1 / ((n : ℝ) + 1)) atTop (𝓝 I) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add I
  exact ⟨o, (hoS 0).1, fun y hy => (ge_of_tendsto' hto fun n => (hoS n).2).trans (hI y hy)⟩

end Cslib.CAT0
