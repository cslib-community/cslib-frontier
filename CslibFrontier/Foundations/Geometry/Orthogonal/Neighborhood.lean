/-
Copyright (c) 2026 Erik Demaine, Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Layout
public import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
public import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
# Integer points and local neighborhoods of orthogonal unit paths

Two different undirected lattice unit segments meet only at common endpoints. A route with
distinct listed points therefore has continuous simplicity. For different routes, excluding a
common undirected unit segment reduces every real contact to a shared listed grid point.

## Main definitions

* `Cslib.Orthogonal.StraightThrough`: a consecutive three-point neighborhood in either direction.
* `Cslib.Orthogonal.Layout.portStep`: the left, upward and right unit port directions.

## Main results

* `Cslib.Orthogonal.mem_iff_realPoint_mem_support`: for unit paths, integer support membership
  is exactly membership in the finite listed-point data.
* `Cslib.Orthogonal.StraightThrough.getD_neighbors`: exact indexed predecessor/successor lookups.
* `Cslib.Orthogonal.subdivide_horizontal`, `.subdivide_vertical`: strict interior grid points
  retain consecutive straight neighborhoods after subdivision.
* `Cslib.Orthogonal.point_bounds_of_mem_support`: listed-point bounds hold on all integer support.
* `Cslib.Orthogonal.infix_head_pair_getD`, `.infix_last_pair_getD`: indexed endpoint neighbors
  from a consecutive pair in a path without repetitions.
* `Cslib.Orthogonal.Layout.fanWalk`, `.returnFanWalk`: the exact two-step endpoint fans.
* `Cslib.Orthogonal.endpointContacts_unit`: contacts between different undirected unit segments.
* `Cslib.Orthogonal.isSimple_of_unit_nodup`: distinct listed points suffice for unit routes.
* `Cslib.Orthogonal.contact_unit_routes`: a real contact of unit routes is a shared listed point.

## References

These are original finite-list proofs of elementary lattice-segment facts.
-/

@[expose] public section

namespace Cslib.Orthogonal

/-- A unit path passes straight through `p`, with its two immediate neighbors `p-d` and `p+d`.
The three points occur consecutively, in either orientation. -/
def StraightThrough (r : Route) (p d : Point) : Prop :=
  [p - d, p, p + d] <:+: r ∨ [p + d, p, p - d] <:+: r

/-- An integer point on a unit segment is one of its endpoints. -/
theorem eq_endpoint_of_mem_unit_segment {a b p : Point} (hab : length a b = 1)
    (hp : realPoint p ∈ segment a b) : p = a ∨ p = b := by
  have hb := (realPoint_mem_segment_iff (axisAligned_of_length_eq_one hab).1).1 hp
  rcases a, b, p with ⟨⟨ax, ay⟩, ⟨bx, by'⟩, ⟨px, py⟩⟩
  simp only [length, Prod.mk.injEq] at hab ⊢
  omega

/-- A finite unit path lists every integer point in its continuous real support. -/
theorem mem_iff_realPoint_mem_support {r : Route}
    (hr : ∀ e ∈ r.consecutivePairs, length e.1 e.2 = 1) (p : Point) :
    p ∈ r ↔ realPoint p ∈ support r := by
  refine ⟨fun hp => Or.inl ⟨p, hp, rfl⟩, ?_⟩
  rintro (⟨a, ha, heq⟩ | ⟨e, he, hp⟩)
  · exact realPoint_injective heq ▸ ha
  · rcases eq_endpoint_of_mem_unit_segment (hr e he) hp with rfl | rfl
    · exact (List.of_mem_zip he).1
    · exact List.mem_of_mem_tail (List.of_mem_zip he).2

/-- A rectangle containing every listed point also contains every integer point of the
continuous orthogonal support. -/
theorem point_bounds_of_mem_support {r : Route} (hr : IsOrthogonal r) {w h : ℤ}
    (hb : ∀ p ∈ r, 0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h)
    {p : Point} (hp : realPoint p ∈ support r) :
    0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h := by
  rcases (realPoint_mem_support_iff hr p).1 hp with hp | ⟨e, he, hp⟩
  · exact hb p hp
  · have := hb e.1 (List.of_mem_zip he).1
    have := hb e.2 (List.mem_of_mem_tail (List.of_mem_zip he).2)
    omega

/-- Changing the sign only interchanges the two orientations of a straight neighborhood. -/
theorem StraightThrough.neg {r : Route} {p d : Point} (h : StraightThrough r p d) :
    StraightThrough r p (-d) := by
  simpa only [StraightThrough, sub_eq_add_neg, neg_neg, or_comm] using h

/-- A straight neighborhood remains consecutive inside any larger list containing the path. -/
theorem StraightThrough.infix {r s : Route} {p d : Point} (h : StraightThrough r p d)
    (hrs : r <:+: s) : StraightThrough s p d :=
  h.imp (·.trans hrs) (·.trans hrs)

private theorem infix_triple_neighbors {r : Route} (hn : r.Nodup) {a p b : Point}
    (ht : [a, p, b] <:+: r) {k : ℕ} (hk : k < r.length) (heq : r[k] = p) :
    0 < k ∧ k + 1 < r.length ∧ r.getD (k - 1) p = a ∧ r.getD (k + 1) p = b := by
  obtain ⟨s, t, rfl⟩ := ht
  have hmid : (s ++ [a, p, b] ++ t)[s.length + 1]'(by simp) = p := by simp
  obtain rfl : k = s.length + 1 := hn.getElem_inj_iff.1 (heq.trans hmid.symm)
  refine ⟨by omega, by simp; omega, ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD, Nat.add_assoc]

/-- The consecutive neighborhood gives the exact predecessor/successor lookups used by finite
wire compilers, at every valid occurrence index of the middle point. -/
theorem StraightThrough.getD_neighbors {r : Route} {p d : Point} (ht : StraightThrough r p d)
    (hn : r.Nodup) {k : ℕ} (hk : k < r.length) (heq : r[k] = p) :
    0 < k ∧ k + 1 < r.length ∧
      ((r.getD (k - 1) p = p - d ∧ r.getD (k + 1) p = p + d) ∨
        (r.getD (k - 1) p = p + d ∧ r.getD (k + 1) p = p - d)) := by
  rcases ht with ht | ht <;> obtain ⟨h0, hlast, ha, hb⟩ := infix_triple_neighbors hn ht hk heq
  · exact ⟨h0, hlast, Or.inl ⟨ha, hb⟩⟩
  · exact ⟨h0, hlast, Or.inr ⟨ha, hb⟩⟩

private theorem range_triple {i k : ℕ} (hi : i + 2 ≤ k) :
    [i, i + 1, i + 2] <:+: List.range (k + 1) := by
  refine List.infix_iff_getElem?.2 ⟨i, by simp; omega, fun j (hj : j < 3) => ?_⟩
  interval_cases j <;> rw [List.getElem?_range (by omega)] <;> simp [Nat.add_comm]

/-- Three successive steps of a finite walk form a consecutive sublist. -/
theorem walk_triple (a d : Point) {i k : ℕ} (hi : i + 2 ≤ k) :
    [a + i • d, a + (i + 1) • d, a + (i + 2) • d] <:+: walk a d k := by
  rw [walk_eq_map_range]
  simpa only [List.map_cons, List.map_nil] using (range_triple hi).map (fun j => a + j • d)

/-- Every non-endpoint index of a walk has its two immediately neighboring steps. -/
theorem walk_straight (a d : Point) {i k : ℕ} (hi : 0 < i) (hik : i < k) :
    StraightThrough (walk a d k) (a + i • d) d := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  refine Or.inl ?_
  simpa only [Nat.succ_eq_add_one, add_smul, one_smul, two_nsmul, ← add_assoc,
    add_sub_cancel_right] using walk_triple a d (i := i) (k := k) (by omega)

/-- A strict interior integer point of an axis-aligned segment has both neighboring unit
points consecutively present in that segment's subdivision. -/
theorem segmentWalk_straight {a b p : Point} (haxis : a.1 = b.1 ∨ a.2 = b.2)
    (hp : realPoint p ∈ segment a b) (hpa : p ≠ a) (hpb : p ≠ b) :
    StraightThrough (segmentWalk a b) p (direction a b) := by
  have hb := (realPoint_mem_segment_iff haxis).1 hp
  have hap : a.1 = p.1 ∨ a.2 = p.2 := haxis.imp (by omega) (by omega)
  have hindex : 0 < length a p ∧ length a p < length a b := by
    rcases a, b, p with ⟨⟨ax, ay⟩, ⟨bx, by'⟩, ⟨px, py⟩⟩
    simp only [length, ne_eq, Prod.mk.injEq] at hpa hpb ⊢
    omega
  have hdir : direction a p = direction a b := by
    unfold direction
    simp only [ne_eq, Prod.ext_iff] at hpa hpb
    split_ifs <;> first | rfl | omega
  rw [← add_length_direction hap, hdir]
  exact walk_straight a (direction a b) hindex.1 hindex.2

/-- A horizontal segment is traversed horizontally at every strict interior grid point. -/
theorem segmentWalk_horizontal {a b p : Point} (hab : a.2 = b.2) (hp : p.2 = a.2)
    (hx : min a.1 b.1 < p.1 ∧ p.1 < max a.1 b.1) :
    StraightThrough (segmentWalk a b) p (1, 0) := by
  have ht := segmentWalk_straight (Or.inr hab)
    ((realPoint_mem_segment_iff (p := p) (Or.inr hab)).2 (by omega))
    (fun h => absurd (congrArg Prod.fst h) (by omega))
    (fun h => absurd (congrArg Prod.fst h) (by omega))
  have hd : direction a b = (1, 0) ∨ direction a b = -(1, 0) := by
    unfold direction
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  rcases hd with hd | hd
  · exact hd ▸ ht
  · simpa only [hd, neg_neg] using ht.neg

/-- A vertical segment is traversed vertically at every strict interior grid point. -/
theorem segmentWalk_vertical {a b p : Point} (hab : a.1 = b.1) (hp : p.1 = a.1)
    (hy : min a.2 b.2 < p.2 ∧ p.2 < max a.2 b.2) :
    StraightThrough (segmentWalk a b) p (0, 1) := by
  have ht := segmentWalk_straight (Or.inl hab)
    ((realPoint_mem_segment_iff (p := p) (Or.inl hab)).2 (by omega))
    (fun h => absurd (congrArg Prod.snd h) (by omega))
    (fun h => absurd (congrArg Prod.snd h) (by omega))
  have hd : direction a b = (0, 1) ∨ direction a b = -(0, 1) := by
    unfold direction
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  rcases hd with hd | hd
  · exact hd ▸ ht
  · simpa only [hd, neg_neg] using ht.neg

/-- Every original segment's complete unit walk occurs consecutively in the subdivided route. -/
theorem segmentWalk_infix_subdivide {r : Route} (hr : IsOrthogonal r) {e : Point × Point}
    (he : e ∈ r.consecutivePairs) : segmentWalk e.1 e.2 <:+: subdivide r := by
  induction r with
  | nil => simp [List.consecutivePairs] at he
  | cons a r ih =>
    rcases r with _ | ⟨b, r⟩
    · simp [List.consecutivePairs] at he
    · rcases List.mem_cons.1 he with rfl | he
      · exact List.infix_append_left
      · obtain ⟨initial, hwalk⟩ := List.getLast?_eq_some_iff.1
          (segmentWalk_last (hr (a, b) List.mem_cons_self).1)
        obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.1 (subdivide_head (b :: r))
        refine (ih (fun f hf => hr f (List.mem_cons_of_mem _ hf)) he).trans ?_
        rw [subdivide, hwalk, hrest]
        exact ⟨initial, [], by simp⟩

/-- Horizontal strict interior neighborhoods survive subdivision of an entire route. -/
theorem subdivide_horizontal {r : Route} (hr : IsOrthogonal r) {a b : Point}
    (he : (a, b) ∈ r.consecutivePairs) {p : Point} (hab : a.2 = b.2) (hp : p.2 = a.2)
    (hx : min a.1 b.1 < p.1 ∧ p.1 < max a.1 b.1) :
    StraightThrough (subdivide r) p (1, 0) :=
  (segmentWalk_horizontal hab hp hx).infix (segmentWalk_infix_subdivide hr he)

/-- Vertical strict interior neighborhoods survive subdivision of an entire route. -/
theorem subdivide_vertical {r : Route} (hr : IsOrthogonal r) {a b : Point}
    (he : (a, b) ∈ r.consecutivePairs) {p : Point} (hab : a.1 = b.1) (hp : p.1 = a.1)
    (hy : min a.2 b.2 < p.2 ∧ p.2 < max a.2 b.2) :
    StraightThrough (subdivide r) p (0, 1) :=
  (segmentWalk_vertical hab hp hy).infix (segmentWalk_infix_subdivide hr he)

end Cslib.Orthogonal

/-! ### Unit neighbors at canonical endpoint ports -/

namespace Cslib.Orthogonal

/-- A consecutive pair starting at the unique first point determines index one. -/
theorem infix_head_pair_getD {r : Route} (hn : r.Nodup) {a b : Point}
    (hp : [a, b] <:+: r) (hh : r.head? = some a) (d : Point) :
    2 ≤ r.length ∧ r.getD 1 d = b := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.1 hh
  obtain ⟨t, ht⟩ := hn.prefix_of_head_mem_of_infix hp (hne := List.cons_ne_nil _ _) (by simp)
  rw [← ht]
  simp

/-- A consecutive pair ending at the unique final point determines the penultimate index. -/
theorem infix_last_pair_getD {r : Route} (hn : r.Nodup) {a b : Point}
    (hp : [a, b] <:+: r) (hh : r.getLast? = some b) (d : Point) :
    2 ≤ r.length ∧ r.getD (r.length - 2) d = a := by
  obtain ⟨initial, rfl⟩ := List.getLast?_eq_some_iff.1 hh
  obtain ⟨t, ht⟩ := hn.suffix_of_getLast_mem_of_infix hp (hne := by simp) (by simp)
  rw [← ht]
  simp [List.getD_eq_getElem?_getD]

namespace Layout

/-- The unit directions of the left, upward and right canonical endpoint ports. -/
def portStep (s : Fin 3) : Point := if s = 0 then (-1, 0) else if s = 1 then (0, 1) else (1, 0)

/-- Distinct ports have distinct unit directions. -/
theorem portStep_injective : Function.Injective portStep := by
  intro s t h
  fin_cases s <;> fin_cases t <;> norm_num [portStep] at *

/-- The local fan has exactly two unit steps in its port's direction. -/
theorem fanWalk (v : ℕ) (s : Fin 3) :
    segmentWalk (center v) (elbow v s) =
      [center v, center v + portStep s, elbow v s] := by
  have hl : length (center v) (elbow v s) = 2 := by
    fin_cases s <;> norm_num [length, center, elbow, column]; ring_nf
  have hd : direction (center v) (elbow v s) = portStep s := by
    fin_cases s <;> norm_num [direction, center, elbow, column, portStep]; ring_nf; simp
  rw [segmentWalk, hl, hd]
  fin_cases s <;> norm_num [walk, center, elbow, column, portStep] <;>
    (try constructor) <;> omega

/-- The return fan has the same middle unit point in the reverse order. -/
theorem returnFanWalk (v : ℕ) (s : Fin 3) :
    segmentWalk (elbow v s) (center v) =
      [elbow v s, center v + portStep s, center v] := by
  have hl : length (elbow v s) (center v) = 2 := by
    fin_cases s <;> norm_num [length, center, elbow, column]; ring_nf
  have hd : direction (elbow v s) (center v) = -portStep s := by
    fin_cases s <;> norm_num [direction, center, elbow, column, portStep]; ring_nf; simp
  rw [segmentWalk, hl, hd]
  fin_cases s <;> norm_num [walk, center, elbow, column, portStep] <;>
    (constructor) <;> omega

end Layout
end Cslib.Orthogonal

/-! ### Continuous contacts of lattice unit segments -/

namespace Cslib.Orthogonal

private theorem unit_cases {a b : Point} (h : length a b = 1) :
    b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) ∨
      b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1) := by
  rcases a, b with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  simp only [length, Prod.mk.injEq] at h ⊢; omega

private theorem unit_contact_check {a b c d : Point} (hab : length a b = 1)
    (hcd : length c d = 1) (hsame : (a, b) ≠ (c, d)) (hreverse : (a, b) ≠ (d, c)) :
    segmentContactCheck [a, b] a b c d = true := by
  rcases a with ⟨ax, ay⟩
  rcases c with ⟨cx, cy⟩
  obtain rfl | rfl | rfl | rfl := unit_cases hab
  all_goals obtain rfl | rfl | rfl | rfl := unit_cases hcd
  all_goals
    simp only [ne_eq, Prod.mk.injEq] at hsame hreverse
    simp only [segmentContactCheck, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    omega

/-- Different undirected unit segments have only common-endpoint contacts in the real plane. -/
theorem endpointContacts_unit {a b c d : Point} (hab : length a b = 1)
    (hcd : length c d = 1) (hsame : (a, b) ≠ (c, d)) (hreverse : (a, b) ≠ (d, c)) :
    EndpointContacts a b c d := by
  intro p hp hq
  obtain ⟨x, hx, rfl⟩ := segmentContactCheck_sound
    (unit_contact_check hab hcd hsame hreverse) hp hq
  exact ⟨(by simpa using hx : x = a ∨ x = b).imp (congrArg realPoint) (congrArg realPoint),
    (eq_endpoint_of_mem_unit_segment hcd hq).imp (congrArg realPoint) (congrArg realPoint)⟩

private theorem no_reverse_pairs {r : Route} (hn : r.Nodup) {e f : Point × Point}
    (he : e ∈ r.consecutivePairs) (hf : f ∈ r.consecutivePairs) (hne : e ≠ f) :
    e ≠ (f.2, f.1) := by
  induction r with
  | nil => cases he
  | cons a r ih =>
    cases r with
    | nil => cases he
    | cons b r =>
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 hf with rfl | hf
      · exact (hne rfl).elim
      · intro h
        have ha : a = f.2 := congrArg Prod.fst h
        exact (List.nodup_cons.1 hn).1 (ha ▸ List.mem_of_mem_tail (List.of_mem_zip hf).2)
      · intro h
        have ha : e.2 = a := congrArg Prod.snd h
        exact (List.nodup_cons.1 hn).1 (ha ▸ List.mem_of_mem_tail (List.of_mem_zip he).2)
      · exact ih hn.tail he hf

/-- A unit route with distinct listed points is continuously simple. -/
theorem isSimple_of_unit_nodup {r : Route} (hn : r.Nodup)
    (hu : ∀ e ∈ r.consecutivePairs, length e.1 e.2 = 1) : IsSimple r :=
  ⟨hn, fun e he f hf hne =>
    endpointContacts_unit (hu e he) (hu f hf) hne (no_reverse_pairs hn he hf hne)⟩

/-- A real contact between unit routes without a common undirected segment is a shared
listed lattice point. -/
theorem contact_unit_routes {r s : Route}
    (hr : ∀ e ∈ r.consecutivePairs, length e.1 e.2 = 1)
    (hs : ∀ e ∈ s.consecutivePairs, length e.1 e.2 = 1)
    (hseg : ∀ e ∈ r.consecutivePairs, ∀ f ∈ s.consecutivePairs,
      e ≠ f ∧ e ≠ (f.2, f.1)) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) :
    ∃ x ∈ r, x ∈ s ∧ p = realPoint x := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨e, he, hp⟩
  · exact ⟨x, hx, (mem_iff_realPoint_mem_support hs x).2 hq, rfl⟩
  rcases hq with ⟨x, hx, rfl⟩ | ⟨f, hf, hq⟩
  · exact ⟨x, (mem_iff_realPoint_mem_support hr x).2 (.inr ⟨e, he, hp⟩), hx, rfl⟩
  obtain ⟨h₁, h₂⟩ := hseg e he f hf
  rcases (endpointContacts_unit (hr e he) (hs f hf) h₁ h₂ p hp hq).1 with hp' | hp'
  · exact ⟨e.1, (List.of_mem_zip he).1,
      (mem_iff_realPoint_mem_support hs e.1).2 (hp' ▸ .inr ⟨f, hf, hq⟩), hp'⟩
  · exact ⟨e.2, List.mem_of_mem_tail (List.of_mem_zip he).2,
      (mem_iff_realPoint_mem_support hs e.2).2 (hp' ▸ .inr ⟨f, hf, hq⟩), hp'⟩

end Cslib.Orthogonal
