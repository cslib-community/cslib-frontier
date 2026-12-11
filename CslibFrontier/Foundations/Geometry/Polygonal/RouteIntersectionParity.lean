/-
Copyright (c) 2026 Erik Demaine, OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitRestriction
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteParity
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import CslibFrontier.Foundations.Geometry.Polygonal.RayParity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic

/-!
# Intersection parity of polygonal routes

`Route.intersectionParity` counts pairs of indexed segments whose open interiors meet.
The count retains both occurrences of any retraced segment. It vanishes for disjoint
supports, is symmetric, and is invariant under reversal and nonzero complex multiplication.
The parity of a concatenated route is the sum of the parities of its two parts. When the
listed nodes of each route avoid the other route, observing a closed route at the ends of a
second route computes this parity. Two finite families of routes with nondegenerate
segments and even endpoint incidence have even total intersection parity when the selected
families avoid each other's listed points. This also covers two closed routes.

Cutting a route preserves its indexed open-segment incidence with a second route
when the removed end segments meet the second route only at the original endpoints.
The cuts may have length zero, and constant segments retain their singleton incidence.
A middle portion of a straight segment can also be removed when the comparison route
avoids it. Each surviving intersection is counted on exactly one of the two remnants.

## Main definitions

* `Cslib.Polygonal.Route.OpenSegmentsThrough` indexes open segments passing through a point.
* `Cslib.Polygonal.Route.PreservesContactsOn` records equality of support and crossing parity
  on a protected set. Replacement visits lift to source visits, and replacement open segments
  embed into source segments on the same supporting lines.

## Main results

* `Cslib.Polygonal.Route.PreservesContactsOn.mono` restricts these guarantees to a subset.
-/

public section

namespace Cslib.Polygonal.Route

open Classical in
/-- The parity of the number of indexed pairs of segments with a common open point. -/
@[expose] noncomputable def intersectionParity (p q : Route) : Bool :=
  ∑ i : Fin p.segments, ∑ j : Fin q.segments, decide
    ((openSegment ℝ (p.point i.castSucc) (p.point i.succ) ∩
      openSegment ℝ (q.point j.castSucc) (q.point j.succ)).Nonempty)

/-- Interchanging the routes preserves the parity of their indexed intersections. -/
theorem intersectionParity_symm (p q : Route) :
    p.intersectionParity q = q.intersectionParity p := by
  classical
  unfold intersectionParity
  rw [Finset.sum_comm]
  simp only [Set.inter_comm]

/-- Routes with disjoint supports have no indexed pair of meeting open segments. -/
theorem intersectionParity_eq_false_of_disjoint {p q : Route}
    (h : Disjoint p.support q.support) : p.intersectionParity q = false := by
  classical
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => decide_eq_false ?_
  rintro ⟨z, hp, hq⟩
  exact Set.disjoint_left.mp h (Set.mem_iUnion.mpr ⟨i, openSegment_subset_segment ℝ _ _ hp⟩)
    (Set.mem_iUnion.mpr ⟨j, openSegment_subset_segment ℝ _ _ hq⟩)

/-- Reversal permutes the indexed segments and reverses the ends of each one. -/
theorem intersectionParity_reverse_left (p q : Route) :
    p.reverse.intersectionParity q = p.intersectionParity q := by
  classical
  unfold intersectionParity
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin p.segments)) _ _ fun i => ?_
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply]
  change decide ((openSegment ℝ (p.point i.castSucc.rev) (p.point i.succ.rev) ∩
    openSegment ℝ (q.point j.castSucc) (q.point j.succ)).Nonempty) =
    decide ((openSegment ℝ (p.point i.rev.castSucc) (p.point i.rev.succ) ∩
      openSegment ℝ (q.point j.castSucc) (q.point j.succ)).Nonempty)
  rw [Fin.rev_castSucc, Fin.rev_succ, openSegment_symm ℝ (p.point i.rev.succ)]

/-- Joining two routes with matching ends adds their indexed crossing parities against a
third route. No disjointness of the first two supports is needed. -/
theorem intersectionParity_concat_left (p q s : Route) (h : p.finish = q.start) :
    (p.concat q).intersectionParity s = p.intersectionParity s + q.intersectionParity s := by
  classical
  exact sum_segments_concat p q h fun a b =>
    ∑ j : Fin s.segments, decide
      ((openSegment ℝ a b ∩ openSegment ℝ (s.point j.castSucc) (s.point j.succ)).Nonempty)

open Classical in
/-- Two straight routes have one indexed pair of segments, so their intersection parity
is exactly the test for a common point of the two open segments. -/
theorem intersectionParity_line_line (a b c d : ℂ) :
    (line a b).intersectionParity (line c d) =
      decide ((openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) := by
  unfold intersectionParity
  change (∑ i : Fin 1, ∑ j : Fin 1, _) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]; rfl

/-- Nonzero complex multiplication preserves incidence of the open segment pairs. -/
theorem intersectionParity_mulComplex (p q : Route) {u : ℂ} (hu : u ≠ 0) :
    (mulComplex u p).intersectionParity (mulComplex u q) = p.intersectionParity q := by
  classical
  let f : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ u).restrictScalars ℝ
  have hf : Function.Injective f.toAffineMap := fun _ _ h => mul_left_cancel₀ hu h
  unfold intersectionParity
  change (∑ i : Fin p.segments, ∑ j : Fin q.segments, _) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change decide ((openSegment ℝ (f.toAffineMap (p.point i.castSucc))
    (f.toAffineMap (p.point i.succ))) ∩ openSegment ℝ
    (f.toAffineMap (q.point j.castSucc)) (f.toAffineMap (q.point j.succ))).Nonempty = _
  rw [← image_openSegment ℝ f.toAffineMap, ← image_openSegment ℝ f.toAffineMap,
    ← Set.image_inter hf, Set.image_nonempty]

/-- A finite family of routes with nondegenerate pieces admits one coordinate factor
making every piece nonhorizontal. -/
theorem exists_mul_im_ne_of_segments_ne {ι : Type*} [Finite ι] (p : ι → Route)
    (hne : ∀ k (i : Fin (p k).segments), (p k).point i.castSucc ≠ (p k).point i.succ) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ k (i : Fin (p k).segments),
      (u * (p k).point i.castSucc).im ≠ (u * (p k).point i.succ).im := by
  classical
  let _ := Fintype.ofFinite ι
  let points := Finset.univ.biUnion fun k => Finset.univ.image (p k).point
  have hmem (k : ι) (i : Fin ((p k).segments + 1)) : (p k).point i ∈ points :=
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨u, hu, hinj⟩ := exists_mul_im_injOn points
  exact ⟨u, hu, fun k i he => hne k i (hinj (hmem k _) (hmem k _) he)⟩

private theorem mul_point_notMem_support {p q : Route}
    (h : ∀ i : Fin (p.segments + 1), p.point i ∉ q.support)
    {u : ℂ} (hu : u ≠ 0) (i : Fin (p.segments + 1)) :
    u * p.point i ∉ (mulComplex u q).support := by
  have hinj : Function.Injective (fun z => u * z) := fun _ _ => mul_left_cancel₀ hu
  simpa only [support_mulComplex, hinj.mem_set_image] using h i

open Classical in
private theorem even_mul_segment_endpoints {α : Type*} [Fintype α]
    (r : α → Route) (w : α → Bool) {u : ℂ} (hu : u ≠ 0)
    (hw : ∀ z : ℂ, (∑ i, ((if (r i).start = z then w i else 0) +
      (if (r i).finish = z then w i else 0))) = false) (z : ℂ) :
    (∑ k : (i : α) × Fin (r i).segments,
      ((if u * (r k.1).point k.2.castSucc = z then w k.1 else 0) +
        (if u * (r k.1).point k.2.succ = z then w k.1 else 0))) = false := by
  classical
  have hz : u * (u⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  rw [← hz, Fintype.sum_sigma]
  calc
    _ = ∑ i, ((if u * (r i).start = u * (u⁻¹ * z) then w i else 0) +
        (if u * (r i).finish = u * (u⁻¹ * z) then w i else 0)) :=
      Finset.sum_congr rfl (fun i _ => sum_segment_endpoint_incidence (r i) (w i) u _)
    _ = false := by
      simpa only [mul_right_inj' hu] using hw (u⁻¹ * z)

open Classical in
/-- Two finite weighted route families with nondegenerate segments have even total
indexed intersection parity if their selected endpoints cancel and no selected route
contains a listed point of the other selected family. The individual routes may be open. -/
theorem sum_intersectionParity_eq_false_of_even {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → Route) (q : κ → Route) (x : ι → Bool) (y : κ → Bool)
    (hp : ∀ i (k : Fin (p i).segments), (p i).point k.castSucc ≠ (p i).point k.succ)
    (hq : ∀ j (k : Fin (q j).segments), (q j).point k.castSucc ≠ (q j).point k.succ)
    (hpq : ∀ i j, x i = true → y j = true →
      ∀ k : Fin ((p i).segments + 1), (p i).point k ∉ (q j).support)
    (hqp : ∀ i j, x i = true → y j = true →
      ∀ k : Fin ((q j).segments + 1), (q j).point k ∉ (p i).support)
    (hx : ∀ z : ℂ, (∑ i, ((if (p i).start = z then x i else 0) +
      (if (p i).finish = z then x i else 0))) = false)
    (hy : ∀ z : ℂ, (∑ j, ((if (q j).start = z then y j else 0) +
      (if (q j).finish = z then y j else 0))) = false) :
    (∑ j, y j * ∑ i, x i * (p i).intersectionParity (q j)) = false := by
  classical
  let routes : ι ⊕ κ → Route := Sum.elim p q
  have hne : ∀ i (k : Fin (routes i).segments),
      (routes i).point k.castSucc ≠ (routes i).point k.succ := Sum.rec hp hq
  obtain ⟨u, hu, hheight⟩ := exists_mul_im_ne_of_segments_ne routes hne
  let a (k : (i : ι) × Fin (p i).segments) := u * (p k.1).point k.2.castSucc
  let b (k : (i : ι) × Fin (p i).segments) := u * (p k.1).point k.2.succ
  let c (k : (j : κ) × Fin (q j).segments) := u * (q k.1).point k.2.castSucc
  let d (k : (j : κ) × Fin (q j).segments) := u * (q k.1).point k.2.succ
  have h := sum_openIntersections_eq_zero_of_even a b c d
    (fun k => x k.1) (fun k => y k.1)
    (fun k => hheight (.inl k.1) k.2) (fun k => hheight (.inr k.1) k.2)
    (fun i j hi hj => by
      have pointP (k : Fin ((p i.1).segments + 1)) :
          u * (p i.1).point k ∉ segment ℝ (c j) (d j) :=
        fun hz => mul_point_notMem_support (hpq i.1 j.1 hi hj) hu k
          (Set.mem_iUnion.mpr ⟨j.2, hz⟩)
      have pointQ (k : Fin ((q j.1).segments + 1)) :
          u * (q j.1).point k ∉ segment ℝ (a i) (b i) :=
        fun hz => mul_point_notMem_support (hqp i.1 j.1 hi hj) hu k
          (Set.mem_iUnion.mpr ⟨i.2, hz⟩)
      exact ⟨pointP _, pointP _, pointQ _, pointQ _⟩)
    (even_mul_segment_endpoints p x hu hx) (even_mul_segment_endpoints q y hu hy)
  rw [← Bool.zero_eq_false, ← h, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_sigma, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intersectionParity_mulComplex (p i) (q j) hu, intersectionParity]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by congr 2

/-- The ray-parity difference of a closed route at the ends of a second route equals
their indexed intersection parity. Each route's listed nodes avoid the other support,
and the given coordinate factor makes every segment nonhorizontal. -/
theorem rayParity_add_eq_intersectionParity_of_closed {p q : Route} (hp : p.finish = p.start)
    {u : ℂ} (hu : u ≠ 0)
    (hph : ∀ i : Fin p.segments, (u * p.point i.castSucc).im ≠ (u * p.point i.succ).im)
    (hqh : ∀ j : Fin q.segments, (u * q.point j.castSucc).im ≠ (u * q.point j.succ).im)
    (hpq : ∀ i : Fin (p.segments + 1), p.point i ∉ q.support)
    (hqp : ∀ j : Fin (q.segments + 1), q.point j ∉ p.support) :
    p.rayParity u q.finish + p.rayParity u q.start = p.intersectionParity q := by
  classical
  have h := rayParity_endpoints_add_eq_sum_intersections
    (fun i : Fin p.segments => u * p.point i.castSucc)
    (fun i : Fin p.segments => u * p.point i.succ) (fun _ => true) (mulComplex u q)
    hph hqh
    (fun j i _ hz => mul_point_notMem_support hqp hu j (Set.mem_iUnion.mpr ⟨i, hz⟩))
    (fun i _ => ⟨mul_point_notMem_support hpq hu i.castSucc,
      mul_point_notMem_support hpq hu i.succ⟩)
    (fun z => by rw [sum_segment_endpoint_incidence p true u z, hp, BooleanRing.add_self]; rfl)
  change p.rayParity u q.finish + p.rayParity u q.start =
    ∑ j : Fin q.segments, ∑ i : Fin p.segments, decide
      ((openSegment ℝ (u * p.point i.castSucc) (u * p.point i.succ) ∩
        openSegment ℝ (u * q.point j.castSucc) (u * q.point j.succ)).Nonempty) at h
  rw [Finset.sum_comm] at h
  exact h.trans (intersectionParity_mulComplex p q hu)

private theorem intersectionParity_add_eq_horizontal_rayParity {p r q : Route}
    (hs : p.start = r.start) (hf : p.finish = r.finish)
    (hp : ∀ i : Fin p.segments, (p.point i.castSucc).im ≠ (p.point i.succ).im)
    (hr : ∀ i : Fin r.segments, (r.point i.castSucc).im ≠ (r.point i.succ).im)
    (hq : ∀ i : Fin q.segments, (q.point i.castSucc).im ≠ (q.point i.succ).im)
    (hpq : ∀ k : Fin (p.segments + 1), p.point k ∉ q.support)
    (hrq : ∀ k : Fin (r.segments + 1), r.point k ∉ q.support)
    (hqp : ∀ k : Fin (q.segments + 1), q.point k ∉ p.support)
    (hqr : ∀ k : Fin (q.segments + 1), q.point k ∉ r.support) :
    p.intersectionParity q + r.intersectionParity q =
      (p.rayParity 1 q.finish + r.rayParity 1 q.finish) +
        (p.rayParity 1 q.start + r.rayParity 1 q.start) := by
  classical
  let a : Fin p.segments ⊕ Fin r.segments → ℂ :=
    Sum.elim (fun i => p.point i.castSucc) (fun i => r.point i.castSucc)
  let b : Fin p.segments ⊕ Fin r.segments → ℂ :=
    Sum.elim (fun i => p.point i.succ) (fun i => r.point i.succ)
  have hh : ∀ i, (a i).im ≠ (b i).im := by
    rintro (i | i)
    · exact hp i
    · exact hr i
  have hn (j : Fin (q.segments + 1)) (i : Fin p.segments ⊕ Fin r.segments) :
      q.point j ∉ segment ℝ (a i) (b i) := by
    intro h
    cases i with
    | inl i => exact hqp j (Set.mem_iUnion.mpr ⟨i, h⟩)
    | inr i => exact hqr j (Set.mem_iUnion.mpr ⟨i, h⟩)
  have he (i : Fin p.segments ⊕ Fin r.segments) : a i ∉ q.support ∧ b i ∉ q.support := by
    cases i with
    | inl i => exact ⟨hpq i.castSucc, hpq i.succ⟩
    | inr i => exact ⟨hrq i.castSucc, hrq i.succ⟩
  have hbalanced (z : ℂ) :
      (∑ i, ((if a i = z then true else 0) + (if b i = z then true else 0))) = false := by
    have incidence (s : Route) :
        (∑ i : Fin s.segments,
          ((if s.point i.castSucc = z then true else 0) +
            (if s.point i.succ = z then true else 0))) =
          (if s.start = z then true else 0) + (if s.finish = z then true else 0) := by
      simpa only [one_mul] using s.sum_segment_endpoint_incidence true 1 z
    calc
      _ =
          (∑ i : Fin p.segments,
            ((if p.point i.castSucc = z then true else 0) +
              (if p.point i.succ = z then true else 0))) +
          (∑ i : Fin r.segments,
            ((if r.point i.castSucc = z then true else 0) +
              (if r.point i.succ = z then true else 0))) := by
        simp only [Fintype.sum_sum_type, a, b, Sum.elim_inl, Sum.elim_inr]
        congr 1
      _ = false := by
        rw [incidence p, incidence r, hs, hf, BooleanRing.add_self, Bool.zero_eq_false]
  have hray (z : ℂ) : Cslib.Polygonal.rayParity a b (fun _ => true) z =
      p.rayParity 1 z + r.rayParity 1 z := by
    simp only [Route.rayParity, Cslib.Polygonal.rayParity, Fintype.sum_sum_type, one_mul,
      a, b, Sum.elim_inl, Sum.elim_inr]
    congr 1
  have h := rayParity_endpoints_add_eq_sum_intersections a b (fun _ => true) q hh hq
    (fun j i _ => hn j i) (fun i _ => he i) hbalanced
  rw [hray, hray] at h
  rw [h]
  simp only [Fintype.sum_sum_type, a, b, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
    show true = (1 : Bool) from rfl, one_mul, intersectionParity]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

/-- For two routes with the same ends, their crossing parity difference against a
third route equals the sum of the ray-parity differences at its ends. The coordinate
factor gives nonhorizontal segments and each compared pair has reciprocal node avoidance. -/
theorem intersectionParity_add_eq_rayParity_of_same_ends {p r q : Route} {u : ℂ} (hu : u ≠ 0)
    (hs : p.start = r.start) (hf : p.finish = r.finish)
    (hp : ∀ i : Fin p.segments, (u * p.point i.castSucc).im ≠ (u * p.point i.succ).im)
    (hr : ∀ i : Fin r.segments, (u * r.point i.castSucc).im ≠ (u * r.point i.succ).im)
    (hq : ∀ i : Fin q.segments, (u * q.point i.castSucc).im ≠ (u * q.point i.succ).im)
    (hpq : ∀ k : Fin (p.segments + 1), p.point k ∉ q.support)
    (hrq : ∀ k : Fin (r.segments + 1), r.point k ∉ q.support)
    (hqp : ∀ k : Fin (q.segments + 1), q.point k ∉ p.support)
    (hqr : ∀ k : Fin (q.segments + 1), q.point k ∉ r.support) :
    p.intersectionParity q + r.intersectionParity q =
      (p.rayParity u q.finish + r.rayParity u q.finish) +
        (p.rayParity u q.start + r.rayParity u q.start) := by
  have h := intersectionParity_add_eq_horizontal_rayParity
    (p := mulComplex u p) (r := mulComplex u r) (q := mulComplex u q)
    (congrArg (fun z => u * z) hs) (congrArg (fun z => u * z) hf) hp hr hq
    (mul_point_notMem_support hpq hu) (mul_point_notMem_support hrq hu)
    (mul_point_notMem_support hqp hu) (mul_point_notMem_support hqr hu)
  rw [intersectionParity_mulComplex p q hu, intersectionParity_mulComplex r q hu] at h
  have rotate (s : Route) (z : ℂ) : (mulComplex u s).rayParity 1 (u * z) = s.rayParity u z := by
    simp only [rayParity, one_mul]
    rfl
  change _ =
    ((mulComplex u p).rayParity 1 (u * q.finish) + (mulComplex u r).rayParity 1 (u * q.finish)) +
      ((mulComplex u p).rayParity 1 (u * q.start) + (mulComplex u r).rayParity 1 (u * q.start)) at h
  simpa only [rotate] using h

/-- Compare crossing parity before and after replacing both routes. The old and new ends
match, and each pair used in the comparison has reciprocal node avoidance. -/
theorem intersectionParity_add_eq_rayParity_of_matching_pairs {p q r s : Route}
    {u : ℂ} (hu : u ≠ 0)
    (hsp : p.start = r.start) (hfp : p.finish = r.finish)
    (hsq : q.start = s.start) (hfq : q.finish = s.finish)
    (hp : ∀ i : Fin p.segments, (u * p.point i.castSucc).im ≠ (u * p.point i.succ).im)
    (hq : ∀ i : Fin q.segments, (u * q.point i.castSucc).im ≠ (u * q.point i.succ).im)
    (hr : ∀ i : Fin r.segments, (u * r.point i.castSucc).im ≠ (u * r.point i.succ).im)
    (hs : ∀ i : Fin s.segments, (u * s.point i.castSucc).im ≠ (u * s.point i.succ).im)
    (hpq : ∀ k : Fin (p.segments + 1), p.point k ∉ q.support)
    (hqp : ∀ k : Fin (q.segments + 1), q.point k ∉ p.support)
    (hrq : ∀ k : Fin (r.segments + 1), r.point k ∉ q.support)
    (hqr : ∀ k : Fin (q.segments + 1), q.point k ∉ r.support)
    (hrs : ∀ k : Fin (r.segments + 1), r.point k ∉ s.support)
    (hsr : ∀ k : Fin (s.segments + 1), s.point k ∉ r.support) :
    p.intersectionParity q + r.intersectionParity s =
      (p.rayParity u q.start + r.rayParity u q.start) +
      (p.rayParity u q.finish + r.rayParity u q.finish) +
      (q.rayParity u p.start + s.rayParity u p.start) +
      (q.rayParity u p.finish + s.rayParity u p.finish) := by
  have h₁ := intersectionParity_add_eq_rayParity_of_same_ends hu hsp hfp hp hr hq hpq hrq hqp hqr
  have h₂ := intersectionParity_add_eq_rayParity_of_same_ends hu hsq hfq hq hs hr hqr hsr hrq hrs
  rw [← hsp, ← hfp, intersectionParity_symm q r, intersectionParity_symm s r] at h₂
  have hsum := congrArg₂ (fun a b : Bool => a + b) h₁ h₂
  convert hsum using 1 <;> abel_nf
  simp only [two_zsmul, BooleanRing.add_self, add_zero]

/-- Two closed polygonal routes with nondegenerate segments and reciprocal node avoidance
have even parity of open segment-pair events. The common axis is constructed from the
listed points, so horizontal input segments are allowed. -/
theorem intersectionParity_eq_false_of_closed {p q : Route}
    (hp : p.finish = p.start) (hq : q.finish = q.start)
    (hpne : ∀ i : Fin p.segments, p.point i.castSucc ≠ p.point i.succ)
    (hqne : ∀ j : Fin q.segments, q.point j.castSucc ≠ q.point j.succ)
    (hpq : ∀ i : Fin (p.segments + 1), p.point i ∉ q.support)
    (hqp : ∀ j : Fin (q.segments + 1), q.point j ∉ p.support) :
    p.intersectionParity q = false := by
  classical
  have evenEnds (r : Route) (hr : r.finish = r.start) (z : ℂ) :
      (∑ _ : Fin 1, ((if r.start = z then true else 0) +
        (if r.finish = z then true else 0))) = false := by
    simp only [Fin.sum_univ_one, hr, BooleanRing.add_self, Bool.zero_eq_false]
  have h := sum_intersectionParity_eq_false_of_even (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)
    (fun _ => true) (fun _ => true) (fun _ => hpne) (fun _ => hqne)
    (fun _ _ _ _ => hpq) (fun _ _ _ _ => hqp) (evenEnds p hp) (evenEnds q hq)
  simpa only [Fin.sum_univ_one, ← Bool.one_eq_true, one_mul] using h

end Cslib.Polygonal.Route

/-! ### Preservation of polygonal route contacts -/

namespace Cslib.Polygonal.Route

/-- The indices of the open segments of `p` containing `w`. -/
abbrev OpenSegmentsThrough (p : Route) (w : ℂ) :=
  {i : Fin p.segments // w ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ)}

/-- Contact data preserved when replacing the source route `p` by `q` on a protected set. -/
structure PreservesContactsOn (p q : Route) (K : Set ℂ) : Prop where
  /-- The two continuous supports agree on the protected set. -/
  support_eq : q.support ∩ K = p.support ∩ K
  /-- Crossing parity with any observer route in the protected set is unchanged. -/
  parity_eq : ∀ r : Route, r.support ⊆ K → q.intersectionParity r = p.intersectionParity r
  /-- Each protected visit comes from a source visit with the same interior status. -/
  visits : ∀ (i : Fin q.segments) {t : ℝ}, t ∈ Set.Icc 0 1 → q.eval i t ∈ K →
    ∃ (j : Fin p.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧ p.eval j u = q.eval i t ∧
      (t ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1)
  /-- Open segments through each protected point inject into the source open segments
  there, retaining supporting lines. -/
  open_segments : ∀ z ∈ K,
    ∃ f : q.OpenSegmentsThrough z ↪ p.OpenSegmentsThrough z,
      ∀ i, affineSpan ℝ ({q.point i.val.castSucc, q.point i.val.succ} : Set ℂ) =
        affineSpan ℝ ({p.point (f i).val.castSucc, p.point (f i).val.succ} : Set ℂ)

/-- Preserving contacts on a set preserves them on each of its subsets. -/
theorem PreservesContactsOn.mono {p q : Route} {K L : Set ℂ}
    (h : PreservesContactsOn p q K) (hLK : L ⊆ K) : PreservesContactsOn p q L where
  support_eq := Set.inter_eq_inter_mono_right h.support_eq hLK
  parity_eq r hr := h.parity_eq r (hr.trans hLK)
  visits i _ ht hz := h.visits i ht (hLK hz)
  open_segments w hw := h.open_segments w (hLK hw)

end Cslib.Polygonal.Route

/-! ### Intersection parity after cutting route ends -/

namespace Cslib.Polygonal.Route

private theorem eval_mem_segment_eval (p : Route) (i : Fin p.segments) {a b v : ℝ}
    (hav : a ≤ v) (hvb : v ≤ b) : p.eval i v ∈ segment ℝ (p.eval i a) (p.eval i b) := by
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (p.point i.castSucc) (p.point i.succ)
  change f v ∈ segment ℝ (f a) (f b)
  rw [← image_segment ℝ f, segment_eq_Icc (hav.trans hvb)]
  exact ⟨v, ⟨hav, hvb⟩, rfl⟩

/-- Cutting either or both ends of a route preserves the parity of its indexed open
intersections with any route that meets the removed end segments only at the original ends. -/
theorem intersectionParity_cutEnds_left {p q : Route}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1)
    (hstart : ∀ z ∈ segment ℝ p.start (p.cutEnds s t).start, z ∈ q.support → z = p.start)
    (hfinish : ∀ z ∈ segment ℝ (p.cutEnds s t).finish p.finish, z ∈ q.support → z = p.finish) :
    (p.cutEnds s t).intersectionParity q = p.intersectionParity q := by
  classical
  unfold intersectionParity
  change (∑ i : Fin p.segments, ∑ j : Fin q.segments, _) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => decide_eq_decide.mpr ?_
  obtain ⟨hl, hlu, hh⟩ := p.cut_bounds hs ht hst i
  constructor
  · rintro ⟨z, hz, hzq⟩
    obtain ⟨u, hu, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hz
    change (p.cutEnds s t).eval i u = z at he
    rw [p.eval_cutEnds] at he
    have htime : p.cutTime s t i u ∈ Set.Ioo (p.cutLower s i) (p.cutUpper t i) := by
      rw [← openSegment_eq_Ioo hlu]
      exact lineMap_mem_openSegment ℝ _ _ hu
    exact ⟨z, he ▸ lineMap_mem_openSegment ℝ _ _
      ⟨hl.trans_lt htime.1, htime.2.trans_le hh⟩, hzq⟩
  · rintro ⟨z, hz, hzq⟩
    obtain ⟨v, hv, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hz
    change p.eval i v = z at he
    by_cases hdeg : p.point i.castSucc = p.point i.succ
    · have hcut : (p.cutEnds s t).eval i v = z := by
        rw [p.eval_cutEnds]
        simpa only [eval, hdeg, AffineMap.lineMap_same_apply] using he
      exact ⟨z, hcut ▸ lineMap_mem_openSegment ℝ _ _ hv, hzq⟩
    have hinj : Function.Injective (p.eval i) := AffineMap.lineMap_injective ℝ hdeg
    have hqz : z ∈ q.support :=
      Set.mem_iUnion.mpr ⟨j, openSegment_subset_segment ℝ _ _ hzq⟩
    -- In a nonconstant segment, an interior parameter cannot equal the endpoint's parameter.
    have hlow : p.cutLower s i < v := by
      by_cases hi : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi
        change s < v
        by_contra! hvs
        have hm := eval_mem_segment_eval p 0 hv.1.le hvs
        have hzero : p.eval 0 0 = p.start := by simp [eval, start]
        have hcut : (p.cutEnds s t).start = p.eval 0 s := p.endpoint_cutEnds s t false
        rw [hzero, ← hcut, he] at hm
        exact hv.1.ne' (hinj (he.trans ((hstart z hm hqz).trans hzero.symm)))
      · simpa only [cutLower, ite_eq_right hi] using hv.1
    have hhigh : v < p.cutUpper t i := by
      by_cases hi : i.val + 1 = p.segments
      · rw [cutUpper, ite_eq_left hi]
        obtain rfl : i = Fin.last p.bends := Fin.ext (Nat.add_right_cancel hi)
        by_contra! htv
        have hm := eval_mem_segment_eval p (Fin.last p.bends) htv hv.2.le
        have hone : p.eval (Fin.last p.bends) 1 = p.finish := by simp [eval, finish]
        have hcut : (p.cutEnds s t).finish = p.eval (Fin.last p.bends) (1 - t) :=
          p.endpoint_cutEnds s t true
        rw [← hcut, hone, he] at hm
        exact hv.2.ne (hinj (he.trans ((hfinish z hm hqz).trans hone.symm)))
      · simpa only [cutUpper, ite_eq_right hi] using hv.2
    obtain ⟨u, hu, huv⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset
      ((openSegment_eq_Ioo hlu).symm.subset ⟨hlow, hhigh⟩)
    have hcut : (p.cutEnds s t).eval i u = z :=
      (p.eval_cutEnds s t i u).trans ((congrArg (p.eval i) huv).trans he)
    exact ⟨z, hcut ▸ lineMap_mem_openSegment ℝ _ _ hu, hzq⟩

/-- Removing a middle interval of a straight segment disjoint from the comparison route
preserves the sum of crossing parities on the two outside pieces. Convexity prevents one
comparison segment from meeting both pieces without touching the removed interval. -/
theorem intersectionParity_line_split_of_disjoint {a b : ℂ} {q : Route} {l u : ℝ}
    (hl : 0 < l) (hlu : l < u) (hu : u < 1)
    (hsep : Disjoint (segment ℝ (AffineMap.lineMap a b l) (AffineMap.lineMap a b u)) q.support) :
    (line a b).intersectionParity q =
      (line a (AffineMap.lineMap a b l)).intersectionParity q +
        (line (AffineMap.lineMap a b u) b).intersectionParity q := by
  classical
  let F := AffineMap.lineMap (k := ℝ) a b
  have hsum (c d : ℂ) : (line c d).intersectionParity q =
      ∑ j : Fin q.segments, decide ((openSegment ℝ c d ∩
        openSegment ℝ (q.point j.castSucc) (q.point j.succ)).Nonempty) := by
    change (∑ _ : Fin 1, ∑ j : Fin q.segments, decide ((openSegment ℝ c d ∩
      openSegment ℝ (q.point j.castSucc) (q.point j.succ)).Nonempty)) = _
    exact Fin.sum_univ_one _
  rw [hsum, hsum, hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let J := openSegment ℝ (q.point j.castSucc) (q.point j.succ)
  have himage (s t : ℝ) (hst : s < t) : F '' Set.Ioo s t = openSegment ℝ (F s) (F t) := by
    rw [← openSegment_eq_Ioo hst, image_openSegment]
  have hleft : openSegment ℝ a (F l) = F '' Set.Ioo 0 l := by
    simpa only [F, AffineMap.lineMap_apply_zero] using (himage 0 l hl).symm
  have hright : openSegment ℝ (F u) b = F '' Set.Ioo u 1 := by
    simpa only [F, AffineMap.lineMap_apply_one] using (himage u 1 hu).symm
  change decide ((openSegment ℝ a b ∩ J).Nonempty) =
    decide ((openSegment ℝ a (F l) ∩ J).Nonempty) +
      decide ((openSegment ℝ (F u) b ∩ J).Nonempty)
  rw [openSegment_eq_image_lineMap ℝ a b, hleft, hright]
  let hit (s t : ℝ) := (F '' Set.Ioo s t ∩ J).Nonempty
  change decide (hit 0 1) = decide (hit 0 l) + decide (hit u 1)
  have hsupport : J ⊆ q.support := fun _ hw =>
    Set.mem_iUnion.mpr ⟨j, openSegment_subset_segment ℝ _ _ hw⟩
  have hcover : hit 0 1 ↔ hit 0 l ∨ hit u 1 := by
    constructor
    · rintro ⟨w, ⟨t, ht, rfl⟩, hw⟩
      by_cases htl : t < l
      · exact Or.inl ⟨F t, ⟨t, ⟨ht.1, htl⟩, rfl⟩, hw⟩
      · have hut : u < t := by
          by_contra! htu
          have hm : F t ∈ segment ℝ (F l) (F u) := by
            rw [← image_segment ℝ F, segment_eq_Icc hlu.le]
            exact ⟨t, ⟨le_of_not_gt htl, htu⟩, rfl⟩
          exact Set.disjoint_left.mp hsep hm (hsupport hw)
        exact Or.inr ⟨F t, ⟨t, ⟨hut, ht.2⟩, rfl⟩, hw⟩
    · rintro (⟨w, ⟨t, ht, rfl⟩, hw⟩ | ⟨w, ⟨t, ht, rfl⟩, hw⟩)
      · exact ⟨F t, ⟨t, ⟨ht.1, ht.2.trans (hlu.trans hu)⟩, rfl⟩, hw⟩
      · exact ⟨F t, ⟨t, ⟨(hl.trans hlu).trans ht.1, ht.2⟩, rfl⟩, hw⟩
  have hexclusive : hit 0 l → hit u 1 → False := by
    rintro ⟨w, ⟨s, hs, rfl⟩, hws⟩ ⟨w', ⟨t, ht, rfl⟩, hwt⟩
    have hm : F l ∈ segment ℝ (F s) (F t) := by
      rw [← image_segment ℝ F, segment_eq_Icc (hs.2.trans (hlu.trans ht.1)).le]
      exact ⟨l, ⟨hs.2.le, (hlu.trans ht.1).le⟩, rfl⟩
    have hconv : Convex ℝ J := convex_openSegment _ _
    exact Set.disjoint_left.mp hsep (left_mem_segment ℝ _ _)
      (hsupport (hconv.segment_subset hws hwt hm))
  by_cases hL : hit 0 l <;> by_cases hR : hit u 1
  · exact (hexclusive hL hR).elim
  all_goals simp [hcover, hL, hR, Bool.zero_eq_false]

end Cslib.Polygonal.Route
