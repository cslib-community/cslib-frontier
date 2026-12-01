/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.Reverse
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionCutEnds
import CslibFrontier.Foundations.Geometry.Polygonal.Trisection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Splicing out an isolated crossing of a polygonal route

Cut the two crossing segments at the boundary of their disk. Reverse the intervening
portion and join the two entry points and the two exit points, so the result is one
route. Its exterior support, outer endpoints and outgoing directions are preserved,
and its support in the disk is exactly two disjoint chords without interior crossings.
The splice preserves intersection parity against any route avoiding the disk.
Every strict-interior crossing of the spliced route was already a crossing outside the disk.
-/

public section

namespace Cslib.Polygonal.Route

private def intervalSupport (p : Route) (i j : Fin p.segments) (s t : ℝ) : Set ℂ :=
  {w | ∃ k : Fin p.segments, k ∈ Set.Icc i j ∧ ∃ u : ℝ,
    u ∈ Set.Icc (if k = i then s else 0) (if k = j then t else 1) ∧ p.eval k u = w}

private theorem intersectionParity_eq_sum_lines (p r : Route) :
    p.intersectionParity r = ∑ k : Fin p.segments,
      (line (p.eval k 0) (p.eval k 1)).intersectionParity r := by
  classical
  simp only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  unfold intersectionParity
  exact Finset.sum_congr rfl fun k _ => (Fin.sum_univ_one fun _ : Fin 1 => _).symm

open Classical in
private noncomputable def intervalParity (p : Route) (i j : Fin p.segments) (s t : ℝ)
    (r : Route) : Bool :=
  ∑ k : Fin p.segments, if k ∈ Set.Icc i j then
    (line (p.eval k (if k = i then s else 0))
      (p.eval k (if k = j then t else 1))).intersectionParity r else 0

private theorem exists_pos_smul_germ_of_end_eval (q p : Route) (b : Bool) {lo hi : ℝ}
    (hlt : lo < hi) (hb : if b then hi = 1 else lo = 0)
    (he : ∀ u, q.eval (q.endSegment b) u =
      p.eval (p.endSegment b) (AffineMap.lineMap lo hi u)) :
    ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b := by
  refine ⟨hi - lo, sub_pos.mpr hlt, ?_⟩
  have htime (u : ℝ) : AffineMap.lineMap lo hi (endTime b u) = endTime b ((hi - lo) * u) := by
    cases b <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte,
      AffineMap.lineMap_apply_module', smul_eq_mul] at hb ⊢ <;> rw [hb] <;> ring
  have h₀ := he (endTime b 0)
  simp only [htime, eval_near_end, mul_zero, zero_smul, add_zero] at h₀
  simpa only [htime, eval_near_end, mul_one, one_smul, h₀, add_right_inj] using he (endTime b 1)

private abbrev IntervalEvaluation (p q : Route) {i j : Fin p.segments} (s t : ℝ)
    (e : Fin q.segments ≃o Set.Icc i j) : Prop :=
  ∀ k, let lo := if (e k).val = i then s else 0
       let hi := if (e k).val = j then t else 1
       0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧ ∀ u : ℝ,
         q.eval k u = p.eval (e k).val (AffineMap.lineMap lo hi u)


private theorem exists_parameter_at_point (p : Route) (a : Fin (p.segments + 1)) :
    ∃ (k : Fin p.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧ u ∉ Set.Ioo 0 1 ∧
      p.eval k u = p.point a ∧ p.position k u = (a.val : ℝ) := by
  refine Fin.lastCases ?_ (fun k => ?_) a
  · refine ⟨Fin.last p.bends, 1, ⟨zero_le_one, le_rfl⟩, fun h => (lt_irrefl _ h.2), ?_, ?_⟩
    · simp only [eval, AffineMap.lineMap_apply_one, Fin.succ_last]
    · simp only [position, Fin.val_last, segments, Nat.cast_add, Nat.cast_one]
  · exact ⟨k, 0, ⟨le_rfl, zero_le_one⟩, fun h => lt_irrefl _ h.1,
      AffineMap.lineMap_apply_zero _ _, add_zero _⟩

private theorem position_ne_nat_of_mem_Ioo {p : Route} (k : Fin p.segments) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) (n : ℕ) : p.position k u ≠ (n : ℝ) := by
  intro he
  dsimp only [position] at he
  have hlo : k.val < n := mod_cast (by linarith [hu.1] : (k.val : ℝ) < n)
  have hhi : n < k.val + 1 := mod_cast (by linarith [hu.2] : (n : ℝ) < k.val + 1)
  omega

private theorem eq_of_position_eq {p : Route} {k l : Fin p.segments} {u v : ℝ}
    (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) (h : p.position k u = p.position l v) :
    k = l := by
  dsimp only [position] at h
  have h₁ : k.val < l.val + 1 := mod_cast (by linarith [hu.1, hv.2] : (k.val : ℝ) < l.val + 1)
  have h₂ : l.val < k.val + 1 := mod_cast (by linarith [hu.2, hv.1] : (l.val : ℝ) < k.val + 1)
  exact Fin.ext (by omega)

private noncomputable abbrev intervalTime {p q : Route} {i j : Fin p.segments} (s t : ℝ)
    (e : Fin q.segments ≃o Set.Icc i j) (k : Fin q.segments) (u : ℝ) : ℝ :=
  AffineMap.lineMap (if (e k).val = i then s else 0) (if (e k).val = j then t else 1) u

private abbrev IntervalPositions (p q : Route) {i j : Fin p.segments} (s t : ℝ)
    (e : Fin q.segments ≃o Set.Icc i j) : Prop :=
  ∀ (k l : Fin q.segments) {u v : ℝ}, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
    p.position (e k).val (intervalTime s t e k u) =
      p.position (e l).val (intervalTime s t e l v) → q.position k u = q.position l v

private theorem interval_position_bounds {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (hs : s ≤ 1)
    (ht : 0 ≤ t) (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.position (e k).val (intervalTime s t e k u) ∈
      Set.Icc (p.position i s) (p.position j t) := by
  obtain ⟨hlo, hlt, hhi, -⟩ := hspec k
  have hv : intervalTime s t e k u ∈ Set.Icc _ _ :=
    segment_eq_Icc hlt.le ▸ lineMap_mem_segment ℝ _ _ hu
  have hv₀ := hlo.trans hv.1
  have hv₁ := hv.2.trans hhi
  constructor
  · by_cases h : (e k).val = i
    · simpa only [position, h, add_le_add_iff_left, ↓reduceIte] using hv.1
    · have hstep : (i.val : ℝ) + 1 ≤ (e k).val.val :=
        mod_cast lt_of_le_of_ne (e k).property.1 (Ne.symm h)
      dsimp only [position]
      linarith only [hs, hv₀, hstep]
  · by_cases h : (e k).val = j
    · simpa only [position, h, add_le_add_iff_left, ↓reduceIte] using hv.2
    · have hstep : ((e k).val.val : ℝ) + 1 ≤ j.val := mod_cast lt_of_le_of_ne (e k).property.2 h
      dsimp only [position]
      linarith only [ht, hv₁, hstep]


private theorem interval_first {n : ℕ} {i j : Fin n} (hij : i ≤ j) {m : ℕ}
    (e : Fin (m + 1) ≃o Set.Icc i j) : (e 0).val = i :=
  le_antisymm (Subtype.mk_le_mk.mp
    (e.apply_symm_apply ⟨i, le_rfl, hij⟩ ▸ e.monotone (Fin.zero_le _))) (e 0).property.1

private theorem interval_last {n : ℕ} {i j : Fin n} (hij : i ≤ j) {m : ℕ}
    (e : Fin (m + 1) ≃o Set.Icc i j) : (e (Fin.last m)).val = j :=
  le_antisymm (e (Fin.last m)).property.2 (Subtype.mk_le_mk.mp
    (e.apply_symm_apply ⟨j, hij, le_rfl⟩ ▸ e.monotone (Fin.le_last _)))

/-- Segment `k` of `q` runs affinely along segment `l` of `p` from time `α` to time `β`.
Its interior avoids `B`, and an end time strictly inside `(0, 1)` gives a point of `C`. -/
private structure Traces (q p : Route) (k : Fin q.segments) (l : Fin p.segments) (α β : ℝ)
    (B C : Set ℂ) : Prop where
  ne : α ≠ β
  left_mem : α ∈ Set.Icc (0 : ℝ) 1
  right_mem : β ∈ Set.Icc (0 : ℝ) 1
  eval_eq : ∀ u, q.eval k u = p.eval l (AffineMap.lineMap α β u)
  interior : ∀ u ∈ Set.Ioo (0 : ℝ) 1, p.eval l (AffineMap.lineMap α β u) ∉ B
  ends : ∀ x, (x = α ∨ x = β) → x ∈ Set.Ioo (0 : ℝ) 1 → p.eval l x ∈ C

namespace Traces

variable {q p : Route} {k : Fin q.segments} {l : Fin p.segments} {α β : ℝ} {B C : Set ℂ}

private theorem congr (h : Traces q p k l α β B C) {r : Route} {m : Fin r.segments}
    (he : ∀ u, r.eval m u = q.eval k u) : Traces r p m l α β B C :=
  { h with eval_eq := fun u => (he u).trans (h.eval_eq u) }

private theorem reverse {k : Fin q.reverse.segments} (h : Traces q p k.rev l α β B C) :
    Traces q.reverse p k l β α B C where
  ne := h.ne.symm
  left_mem := h.right_mem
  right_mem := h.left_mem
  eval_eq u := by rw [eval_reverse, h.eval_eq, AffineMap.lineMap_apply_one_sub]
  interior u hu := by
    simpa only [AffineMap.lineMap_apply_one_sub] using h.interior _ (Set.Ioo.one_sub_mem hu)
  ends x hx := h.ends x hx.symm

private theorem lineMap_mem_Icc (h : Traces q p k l α β B C) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    AffineMap.lineMap α β u ∈ Set.Icc (0 : ℝ) 1 :=
  (convex_Icc (0 : ℝ) 1).segment_subset h.left_mem h.right_mem (lineMap_mem_segment ℝ α β hu)

private theorem lineMap_mem_Ioo (h : Traces q p k l α β B C) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hv := openSegment_eq_Ioo' h.ne ▸ lineMap_mem_openSegment ℝ α β hu
  exact ⟨(le_min h.left_mem.1 h.right_mem.1).trans_lt hv.1,
    hv.2.trans_le (max_le h.left_mem.2 h.right_mem.2)⟩

/-- A closed-interval time that is not interior to `q`'s segment is one of its two ends. -/
private theorem eval_mem_of_not_mem_Ioo (h : Traces q p k l α β B C) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hend : u ∉ Set.Ioo 0 1)
    (hv : AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1) :
    p.eval l (AffineMap.lineMap α β u) ∈ C := by
  rcases eq_or_lt_of_le hu.1 with rfl | h₀
  · rw [AffineMap.lineMap_apply_zero] at hv ⊢
    exact h.ends _ (Or.inl rfl) hv
  rcases eq_or_lt_of_le hu.2 with rfl | h₁
  · rw [AffineMap.lineMap_apply_one] at hv ⊢
    exact h.ends _ (Or.inr rfl) hv
  exact (hend ⟨h₀, h₁⟩).elim

private theorem mem_Ioo_iff (h : Traces q p k l α β B C) (hC : C ⊆ B) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hout : p.eval l (AffineMap.lineMap α β u) ∉ B) :
    u ∈ Set.Ioo 0 1 ↔ AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.lineMap_mem_Ioo, fun hv => by_contra fun hend =>
    hout (hC (h.eval_mem_of_not_mem_Ioo hu hend hv))⟩

/-- Without points of `C` inside segment `l`, the traced times are `0` and `1` in some order. -/
private theorem lineMap_half (h : Traces q p k l α β B C)
    (hC : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval l x ∉ C) :
    AffineMap.lineMap α β (1 / 2 : ℝ) = 1 / 2 := by
  have hend (x : ℝ) (hx : x = α ∨ x = β) (hm : x ∈ Set.Icc (0 : ℝ) 1) : x = 0 ∨ x = 1 := by
    by_contra hne
    push Not at hne
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm.1.lt_of_ne hne.1.symm, hm.2.lt_of_ne hne.2⟩
    exact hC x hx' (h.ends x hx hx')
  have hne := h.ne
  rcases hend α (Or.inl rfl) h.left_mem with rfl | rfl <;>
    rcases hend β (Or.inr rfl) h.right_mem with rfl | rfl <;>
    first | exact (hne rfl).elim | norm_num [AffineMap.lineMap_apply_module]

private theorem injective (h : Traces q p k l α β B C)
    (hp : p.point l.castSucc ≠ p.point l.succ) : Function.Injective (q.eval k) := fun u v huv =>
  AffineMap.lineMap_injective ℝ h.ne (AffineMap.lineMap_injective ℝ hp
    (by rwa [h.eval_eq, h.eval_eq] at huv))

private theorem affineSpan_eq (h : Traces q p k l α β B C) :
    affineSpan ℝ ({q.point k.castSucc, q.point k.succ} : Set ℂ) =
      affineSpan ℝ ({p.point l.castSucc, p.point l.succ} : Set ℂ) := by
  have h₀ := h.eval_eq 0
  have h₁ := h.eval_eq 1
  simp only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h₀ h₁
  rw [h₀, h₁]
  by_cases hp : p.point l.castSucc = p.point l.succ
  · simp only [hp, AffineMap.lineMap_same_apply]
  · exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      ((AffineMap.lineMap_injective ℝ hp).ne h.ne)

/-- Each segment of a subroute between two times traces its source segment. -/
private theorem of_interval {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (k : Fin q.segments)
    (hin : ∀ v ∈ Set.Ioo (if (e k).val = i then s else 0) (if (e k).val = j then t else 1),
      v ∈ Set.Icc 0 1 → p.eval (e k).val v ∉ B)
    (hs : s ∈ Set.Ioo 0 1 → p.eval i s ∈ C) (ht : t ∈ Set.Ioo 0 1 → p.eval j t ∈ C) :
    Traces q p k (e k).val (if (e k).val = i then s else 0) (if (e k).val = j then t else 1)
      B C := by
  obtain ⟨hlo, hlt, hhi, he⟩ := hspec k
  refine ⟨hlt.ne, ⟨hlo, hlt.le.trans hhi⟩, ⟨hlo.trans hlt.le, hhi⟩, he, fun u hu => ?_, ?_⟩
  · have hv : AffineMap.lineMap _ _ u ∈ Set.Ioo _ _ :=
      openSegment_eq_Ioo hlt ▸ lineMap_mem_openSegment ℝ _ _ hu
    exact hin _ hv ⟨hlo.trans hv.1.le, hv.2.le.trans hhi⟩
  · rintro x (rfl | rfl) hx <;> split_ifs at hx ⊢ with h
    exacts [by rw [h]; exact hs hx, (hx.1.ne rfl).elim, by rw [h]; exact ht hx,
      (hx.2.ne rfl).elim]

end Traces


private theorem exists_route_support_between (p : Route) (i j : Fin p.segments) (hij : i ≤ j)
    {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ioc 0 1) (hst : i = j → s < t) :
    ∃ q : Route, q.start = p.eval i s ∧ q.finish = p.eval j t ∧
      q.support = intervalSupport p i j s t ∧
      (∀ r : Route, q.intersectionParity r = intervalParity p i j s t r) ∧
      (i = 0 → s = 0 → ∃ c : ℝ, 0 < c ∧ q.germ false = c • p.germ false) ∧
      (j = Fin.last p.bends → t = 1 → ∃ c : ℝ, 0 < c ∧ q.germ true = c • p.germ true) ∧
      ∃ e : Fin q.segments ≃o Set.Icc i j,
        IntervalEvaluation p q s t e ∧ IntervalPositions p q s t e := by
  obtain ⟨q, e, hstart, hfinish, hspec, hpositions⟩ := p.exists_subroute_between i j hij hs ht hst
  have hparity (r : Route) : q.intersectionParity r = intervalParity p i j s t r := by
    classical
    let contribution (k : Fin p.segments) :=
      (line (p.eval k (if k = i then s else 0))
        (p.eval k (if k = j then t else 1))).intersectionParity r
    rw [intersectionParity_eq_sum_lines q r]
    change _ = ∑ k : Fin p.segments, if k ∈ Set.Icc i j then contribution k else 0
    rw [← Finset.sum_filter, Finset.sum_subtype (p := (· ∈ Set.Icc i j))
      (Finset.univ.filter (· ∈ Set.Icc i j)) (fun k => by simp) contribution]
    refine Fintype.sum_equiv e.toEquiv _ _ fun k => ?_
    change (line (q.eval k 0) (q.eval k 1)).intersectionParity r = contribution (e k).val
    obtain ⟨_, _, _, he⟩ := hspec k
    simp only [contribution, he, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  have hgerm_start (hi : i = 0) (hs₀ : s = 0) :
      ∃ c : ℝ, 0 < c ∧ q.germ false = c • p.germ false := by
    obtain ⟨_, hlt, _, he⟩ := hspec 0
    simp only [interval_first hij e, ↓reduceIte] at hlt he
    exact exists_pos_smul_germ_of_end_eval q p false hlt hs₀
      (by simpa only [endSegment, Bool.false_eq_true, ↓reduceIte, hi] using he)
  have hgerm_finish (hj : j = Fin.last p.bends) (ht₁ : t = 1) :
      ∃ c : ℝ, 0 < c ∧ q.germ true = c • p.germ true := by
    obtain ⟨_, hlt, _, he⟩ := hspec (Fin.last q.bends)
    simp only [interval_last hij e, ↓reduceIte] at hlt he
    exact exists_pos_smul_germ_of_end_eval q p true hlt ht₁
      (by simpa only [endSegment, ↓reduceIte, hj] using he)
  refine ⟨q, hstart, hfinish, ?_, hparity, hgerm_start, hgerm_finish, e, hspec, hpositions⟩
  · ext w
    rw [q.mem_support_iff]
    constructor
    · rintro ⟨k, u, hu, hwu⟩
      obtain ⟨_, hlt, _, he⟩ := hspec k
      let a := if (e k).val = i then s else 0
      let b := if (e k).val = j then t else 1
      have huv : AffineMap.lineMap a b u ∈ Set.Icc a b :=
        segment_eq_Icc hlt.le ▸ lineMap_mem_segment ℝ a b hu
      exact ⟨(e k).val, (e k).property, _, huv, (he u).symm.trans hwu⟩
    · rintro ⟨k, hk, u, hu, hwu⟩
      let l := e.symm ⟨k, hk⟩
      have hel : (e l).val = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
      obtain ⟨_, hlt, _, he⟩ := hspec l
      obtain ⟨v, hv, rfl⟩ := by
        simpa only [← hel, ← segment_eq_Icc hlt.le, segment_eq_image_lineMap] using hu
      exact ⟨l, v, hv, (he v).trans (hel ▸ hwu)⟩

private theorem intervalSupport_subset (p : Route) (i j : Fin p.segments) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) : intervalSupport p i j s t ⊆ p.support := by
  rintro _ ⟨k, _, u, hu, rfl⟩
  have hlo : 0 ≤ (if k = i then s else 0) := by split_ifs <;> first | assumption | exact le_rfl
  have hhi : (if k = j then t else 1) ≤ 1 := by split_ifs <;> first | assumption | exact le_rfl
  exact p.at_mem_support k ⟨hlo.trans hu.1, hu.2.trans hhi⟩

private theorem intersectionParity_eq_zero_of_disjoint {p r : Route}
    (h : Disjoint p.support r.support) : p.intersectionParity r = 0 := by
  classical
  unfold intersectionParity
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => decide_eq_false ?_
  rintro ⟨z, hi, hj⟩
  exact Set.disjoint_left.mp h
    (Set.mem_iUnion.mpr ⟨i, openSegment_subset_segment ℝ _ _ hi⟩)
    (Set.mem_iUnion.mpr ⟨j, openSegment_subset_segment ℝ _ _ hj⟩)

private theorem intervalParity_splice (p : Route) {i j : Fin p.segments} (hij : i < j)
    (r : Route) {li ui lj uj : ℝ} (hli : 0 < li) (hi : li < ui) (hui : ui < 1)
    (hlj : 0 < lj) (hj : lj < uj) (huj : uj < 1)
    (hcuti : Disjoint (segment ℝ (p.eval i li) (p.eval i ui)) r.support)
    (hcutj : Disjoint (segment ℝ (p.eval j lj) (p.eval j uj)) r.support) :
    intervalParity p 0 i 0 li r + intervalParity p i j ui lj r +
      intervalParity p j (Fin.last p.bends) uj 1 r = p.intersectionParity r := by
  classical
  rw [intersectionParity_eq_sum_lines p r]
  unfold intervalParity
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Set.mem_Icc, Fin.zero_le, Fin.le_last, true_and, and_true, ite_self]
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hkj := hki.trans hij
    simp [hki.le, hki.ne, hki.not_ge, hkj.not_ge]
  · simpa only [le_rfl, hij.le, hij.not_ge, hij.ne, and_self, true_and, ↓reduceIte,
      and_false, add_zero, eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      using (intersectionParity_line_split_of_disjoint hli hi hui hcuti).symm
  · rcases lt_trichotomy k j with hkj | rfl | hjk
    · simp [hik.le, hik.ne', hik.not_ge, hkj.le, hkj.ne, hkj.not_ge]
    · simpa only [le_rfl, hij.le, hij.not_ge, hij.ne', and_self, and_true, ↓reduceIte,
        zero_add, eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        using (intersectionParity_line_split_of_disjoint hlj hj huj hcutj).symm
    · have hik' := hij.trans hjk
      simp [hjk.le, hjk.ne', hjk.not_ge, hik'.not_ge]

/-- Replace an isolated double crossing by two disjoint chords joined to the original
route portions. The resulting route has the same outer endpoints and exterior support.
Inside the disk its support is precisely the two chords, and neither contains the center.
Its indexed intersection parity against every route disjoint from the disk is preserved.
Both outgoing germs are positive multiples of their originals. Every pair of distinct segments
meeting in their open interiors gives an original crossing point outside the closed disk.
At each exterior point, the open segments through the point embed into the original
open segments through that point, preserving their supporting affine spans.
Inside the disk, equal evaluations have equal positions along the spliced route, including
at the four cut endpoints. Outside the disk, a point reached at distinct positions of the
splice is also reached at distinct original positions, with each visit preserving whether
it is in the interior of its segment. Individual exterior visits also retain their endpoint
or interior status. Distinct listed points, exclusion of listed points from open segments, and
nondegeneracy of segments are each preserved if they hold for the original route. -/
theorem exists_splice_of_isolated_crossing (p : Route) (i j : Fin p.segments) (hij : i < j)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hzi : z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ))
    (hzj : z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ))
    (hpair : (segment ℝ (p.point i.castSucc) (p.point i.succ) ∩
      segment ℝ (p.point j.castSucc) (p.point j.succ)).Subsingleton)
    (hends : ∀ k, p.point k ∉ Metric.closedBall z ρ)
    (honly : ∀ k : Fin p.segments, k ≠ i → k ≠ j →
      Disjoint (segment ℝ (p.point k.castSucc) (p.point k.succ)) (Metric.closedBall z ρ)) :
    ∃ q : Route, q.start = p.start ∧ q.finish = p.finish ∧ z ∉ q.support ∧
      q.support \ Metric.closedBall z ρ = p.support \ Metric.closedBall z ρ ∧
      (∀ r : Route, Disjoint (Metric.closedBall z ρ) r.support →
        q.intersectionParity r = p.intersectionParity r) ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      openSegmentCrossings (fun k : Fin q.segments => q.point k.castSucc)
        (fun k => q.point k.succ) ⊆
        openSegmentCrossings (fun k : Fin p.segments => p.point k.castSucc)
          (fun k => p.point k.succ) \ Metric.closedBall z ρ ∧
      (∀ (k l : Fin q.segments) {s t : ℝ}, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
        q.eval k s ∈ Metric.closedBall z ρ → q.eval k s = q.eval l t →
          q.position k s = q.position l t) ∧
      (∀ (k l : Fin q.segments) {s t : ℝ}, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
        q.eval k s ∉ Metric.closedBall z ρ → q.eval k s = q.eval l t →
        q.position k s ≠ q.position l t →
        ∃ (a b : Fin p.segments) (u v : ℝ), u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
          p.eval a u = q.eval k s ∧ p.eval b v = q.eval l t ∧ p.position a u ≠ p.position b v ∧
          (s ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1) ∧ (t ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1)) ∧
      ((∀ k : Fin p.segments, p.point k.castSucc ≠ p.point k.succ) →
        ∀ k : Fin q.segments, q.point k.castSucc ≠ q.point k.succ) ∧
      (∀ (k : Fin q.segments) {s : ℝ}, s ∈ Set.Icc 0 1 → q.eval k s ∉ Metric.closedBall z ρ →
        ∃ (a : Fin p.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧ p.eval a u = q.eval k s ∧
          (s ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1)) ∧
      (Function.Injective p.point → Function.Injective q.point) ∧
      ((∀ (a : Fin (p.segments + 1)) (k : Fin p.segments),
        p.point a ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ)) →
        ∀ (a : Fin (q.segments + 1)) (k : Fin q.segments),
          q.point a ∉ openSegment ℝ (q.point k.castSucc) (q.point k.succ)) ∧
      (∀ w ∉ Metric.closedBall z ρ,
        ∃ f : {k : Fin q.segments // w ∈ openSegment ℝ (q.point k.castSucc) (q.point k.succ)} ↪
            {k : Fin p.segments // w ∈ openSegment ℝ (p.point k.castSucc) (p.point k.succ)},
          ∀ k, affineSpan ℝ ({q.point k.val.castSucc, q.point k.val.succ} : Set ℂ) =
            affineSpan ℝ ({p.point (f k).val.castSucc, p.point (f k).val.succ} : Set ℂ)) ∧
      ∃ li ui lj uj : ℝ, 0 < li ∧ li < ui ∧ ui < 1 ∧ 0 < lj ∧ lj < uj ∧ uj < 1 ∧
        p.eval i li ∈ Metric.sphere z ρ ∧ p.eval i ui ∈ Metric.sphere z ρ ∧
        p.eval j lj ∈ Metric.sphere z ρ ∧ p.eval j uj ∈ Metric.sphere z ρ ∧
        q.support ∩ Metric.closedBall z ρ =
          segment ℝ (p.eval i li) (p.eval j lj) ∪ segment ℝ (p.eval i ui) (p.eval j uj) ∧
        Disjoint (segment ℝ (p.eval i li) (p.eval j lj))
          (segment ℝ (p.eval i ui) (p.eval j uj)) := by
  classical
  obtain ⟨li, ui, hli, hi₀, hui, hiBall, hiSphere, hiMid⟩ :=
    exists_closedBall_lineMap_cuts hρ hzi (hends i.castSucc) (hends i.succ)
  obtain ⟨lj, uj, hlj, hj₀, huj, hjBall, hjSphere, hjMid⟩ :=
    exists_closedBall_lineMap_cuts hρ hzj (hends j.castSucc) (hends j.succ)
  let B := Metric.closedBall z ρ
  let a := p.eval i li
  let b := p.eval i ui
  let c := p.eval j lj
  let d := p.eval j uj
  have ha : a ∈ Metric.sphere z ρ := (hiSphere li).mpr (Or.inl rfl)
  have hb : b ∈ Metric.sphere z ρ := (hiSphere ui).mpr (Or.inr rfl)
  have hc : c ∈ Metric.sphere z ρ := (hjSphere lj).mpr (Or.inl rfl)
  have hd : d ∈ Metric.sphere z ρ := (hjSphere uj).mpr (Or.inr rfl)
  have hport_ne {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
      (hsphere : p.eval i u ∈ Metric.sphere z ρ) : p.eval i u ≠ p.eval j v := fun h => by
    have he : p.eval i u = z := hpair ⟨lineMap_mem_segment ℝ _ _ hu,
      Set.mem_of_eq_of_mem h (lineMap_mem_segment ℝ _ _ hv)⟩
      ⟨openSegment_subset_segment ℝ _ _ hzi, openSegment_subset_segment ℝ _ _ hzj⟩
    exact hρ.ne' ((Metric.mem_sphere.mp hsphere).symm.trans (he.symm ▸ dist_self z))
  have hli' : li ∈ Set.Icc 0 1 := ⟨hli.le, (hi₀.trans hui).le⟩
  have hui' : ui ∈ Set.Icc 0 1 := ⟨(hli.trans hi₀).le, hui.le⟩
  have hlj' : lj ∈ Set.Icc 0 1 := ⟨hlj.le, (hj₀.trans huj).le⟩
  have huj' : uj ∈ Set.Icc 0 1 := ⟨(hlj.trans hj₀).le, huj.le⟩
  have hdisjoint : Disjoint (segment ℝ a c) (segment ℝ b d) :=
    disjoint_segments_of_antipodal_pairs ha hc (hport_ne hui' hlj' hb).symm hiMid hjMid
  let jlast : Fin p.segments := Fin.last p.bends
  obtain ⟨A, hA₀, hA₁, hA, hAp, hAg, _, eA, hAt, hApos⟩ :=
    exists_route_support_between p 0 i (Fin.zero_le i)
    (s := 0) (t := li) ⟨le_rfl, zero_lt_one⟩ ⟨hli, (hi₀.trans hui).le⟩ (fun _ => hli)
  obtain ⟨M, hM₀, hM₁, hM, hMp, _, _, eM, hMt, hMpos⟩ := exists_route_support_between p i j hij.le
    (s := ui) (t := lj) ⟨(hli.trans hi₀).le, hui⟩ ⟨hlj, (hj₀.trans huj).le⟩
    (fun h => (hij.ne h).elim)
  obtain ⟨S, hS₀, hS₁, hS, hSp, _, hSg, eS, hSt, hSpos⟩ :=
    exists_route_support_between p j jlast (Fin.le_last j)
    (s := uj) (t := 1) ⟨(hlj.trans hj₀).le, huj⟩ ⟨zero_lt_one, le_rfl⟩ (fun _ => huj)
  let L := line a c
  let R := line b d
  have hjoinL : A.finish = L.start := hA₁
  have hjoinM : (A.concat L).finish = M.reverse.start :=
    (endpoint_concat A L hjoinL true).trans (hM₁.symm.trans (endpoint_reverse M false).symm)
  have hjoinR : ((A.concat L).concat M.reverse).finish = R.start :=
    (endpoint_concat (A.concat L) M.reverse hjoinM true).trans ((endpoint_reverse M true).trans hM₀)
  have hjoinS : (((A.concat L).concat M.reverse).concat R).finish = S.start :=
    (endpoint_concat _ R hjoinR true).trans hS₀.symm
  let q := (((A.concat L).concat M.reverse).concat R).concat S
  have hstart : q.start = p.start := by
    change ((((A.concat L).concat M.reverse).concat R).concat S).endpoint false = _
    simp only [endpoint_concat _ S hjoinS, endpoint_concat _ R hjoinR,
      endpoint_concat _ M.reverse hjoinM, endpoint_concat A L hjoinL, Bool.false_eq_true,
      ↓reduceIte]
    simpa only [endpoint, Bool.false_eq_true, ↓reduceIte, eval, AffineMap.lineMap_apply_zero,
      Fin.castSucc_zero, start] using hA₀
  have hfinish : q.finish = p.finish :=
    (endpoint_concat _ S hjoinS true).trans <| by
      simpa only [endpoint, ↓reduceIte, eval, jlast, AffineMap.lineMap_apply_one, Fin.succ_last,
        finish] using hS₁
  let E := A.support ∪ M.support ∪ S.support
  let N := segment ℝ a c ∪ segment ℝ b d
  have hcenter : z ∉ N := by
    let f := AffineEquiv.pointReflection ℝ z
    have hfz : f z = z := AffineEquiv.pointReflection_self ℝ z
    have hreflect : f.toAffineMap '' segment ℝ a c = segment ℝ b d := by
      rw [image_segment, AffineEquiv.coe_toAffineMap]
      exact congrArg₂ _ (midpoint_eq_iff.mp hiMid) (midpoint_eq_iff.mp hjMid)
    rintro (h | h)
    · exact Set.disjoint_left.mp hdisjoint h (hreflect ▸ ⟨z, h, hfz⟩)
    · obtain ⟨w, hw, he⟩ := hreflect ▸ h
      exact Set.disjoint_left.mp hdisjoint (f.injective (he.trans hfz.symm) ▸ hw) h
  have hq : q.support = E ∪ N := by
    simp only [q, L, R, E, N, support_concat _ _ hjoinS, support_concat _ _ hjoinR,
      support_concat _ _ hjoinM, support_concat _ _ hjoinL, support_reverse, support_line]
    ac_rfl
  have hNew : N ⊆ B := Set.union_subset
    ((convex_closedBall z ρ).segment_subset (Metric.sphere_subset_closedBall ha)
      (Metric.sphere_subset_closedBall hc))
    ((convex_closedBall z ρ).segment_subset (Metric.sphere_subset_closedBall hb)
      (Metric.sphere_subset_closedBall hd))
  have hE : E ⊆ p.support := by
    simp only [E, hA, hM, hS]
    exact Set.union_subset (Set.union_subset (intervalSupport_subset p 0 i le_rfl
      (hi₀.trans hui).le) (intervalSupport_subset p i j (hli.trans hi₀).le
        (hj₀.trans huj).le)) (intervalSupport_subset p j jlast (hlj.trans hj₀).le le_rfl)
  have cover : p.support \ B ⊆ E := by
    rintro w ⟨hw, hout⟩
    obtain ⟨k, u, hu, rfl⟩ := (p.mem_support_iff w).mp hw
    have into {i' j' : Fin p.segments} {s t : ℝ} (hk : k ∈ Set.Icc i' j') (hs : k = i' → s ≤ u)
        (ht : k = j' → u ≤ t) : p.eval k u ∈ intervalSupport p i' j' s t :=
      ⟨k, hk, u, ⟨by split_ifs with h; exacts [hs h, hu.1],
        by split_ifs with h; exacts [ht h, hu.2]⟩, rfl⟩
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact Or.inl (Or.inl (hA ▸ into ⟨Fin.zero_le k, hki.le⟩ (fun _ => hu.1)
        fun h => (hki.ne h).elim))
    · by_cases h : u ≤ li
      · exact Or.inl (Or.inl (hA ▸ into ⟨Fin.zero_le k, le_rfl⟩ (fun _ => hu.1) fun _ => h))
      · have hu' : ui ≤ u := le_of_not_gt fun h' => hout ((hiBall u).mpr ⟨(not_le.mp h).le, h'.le⟩)
        exact Or.inl (Or.inr (hM ▸ into ⟨le_rfl, hij.le⟩ (fun _ => hu') fun h => (hij.ne h).elim))
    · rcases lt_trichotomy k j with hkj | rfl | hjk
      · exact Or.inl (Or.inr (hM ▸ into ⟨hik.le, hkj.le⟩ (fun h => (hik.ne' h).elim)
          fun h => (hkj.ne h).elim))
      · by_cases h : u ≤ lj
        · exact Or.inl (Or.inr (hM ▸ into ⟨hij.le, le_rfl⟩ (fun h => (hij.ne' h).elim) fun _ => h))
        · have hu' : uj ≤ u :=
            le_of_not_gt fun h' => hout ((hjBall u).mpr ⟨(not_le.mp h).le, h'.le⟩)
          exact Or.inr (hS ▸ into ⟨le_rfl, Fin.le_last k⟩ (fun _ => hu') fun _ => hu.2)
      · exact Or.inr (hS ▸ into ⟨hjk.le, Fin.le_last k⟩ (fun h => (hjk.ne' h).elim) fun _ => hu.2)
  have hother (k : Fin p.segments) (u : ℝ) (hu : u ∈ Set.Icc 0 1)
      (hki : k ≠ i) (hkj : k ≠ j) (hw : p.eval k u ∈ B) : False :=
    Set.disjoint_left.mp (honly k hki hkj) (lineMap_mem_segment ℝ _ _ hu) hw
  have hretained (k : Fin p.segments) (u : ℝ) (hu : u ∈ Set.Icc 0 1)
      (hki : k = i → u < li ∨ ui < u) (hkj : k = j → u < lj ∨ uj < u) :
      p.eval k u ∉ B := by
    intro hw
    by_cases hi : k = i
    · have hu' := (hiBall u).mp (hi ▸ hw)
      exact (hki hi).elim (fun h => h.not_ge hu'.1) (fun h => h.not_ge hu'.2)
    by_cases hj : k = j
    · have hu' := (hjBall u).mp (hj ▸ hw)
      exact (hkj hj).elim (fun h => h.not_ge hu'.1) (fun h => h.not_ge hu'.2)
    exact hother k u hu hi hj hw
  have htA (l : Fin A.segments) := Traces.of_interval (B := B) (C := Metric.sphere z ρ) hAt l
    (fun v hv hv₀ => hretained _ v hv₀ (fun h => Or.inl (by simpa only [h, ↓reduceIte] using hv.2))
      fun h => (hij.not_ge (h ▸ (eA l).property.2)).elim)
    (fun h => (h.1.ne rfl).elim) (fun _ => ha)
  have htM (l : Fin M.segments) := Traces.of_interval (B := B) (C := Metric.sphere z ρ) hMt l
    (fun v hv hv₀ => hretained _ v hv₀ (fun h => Or.inr (by simpa only [h, ↓reduceIte] using hv.1))
      fun h => Or.inl (by simpa only [h, ↓reduceIte] using hv.2))
    (fun _ => hb) (fun _ => hc)
  have htS (l : Fin S.segments) := Traces.of_interval (B := B) (C := Metric.sphere z ρ) hSt l
    (fun v hv hv₀ => hretained _ v hv₀ (fun h => (hij.not_ge (h ▸ (eS l).property.1)).elim)
      fun h => Or.inr (by simpa only [h, ↓reduceIte] using hv.1))
    (fun _ => hd) (fun h => (h.2.ne rfl).elim)
  let aSource (l : Fin A.segments) (u : ℝ) := p.position (eA l).val (intervalTime 0 li eA l u)
  let mSource (l : Fin M.segments) (u : ℝ) := p.position (eM l).val (intervalTime ui lj eM l u)
  let sSource (l : Fin S.segments) (u : ℝ) := p.position (eS l).val (intervalTime uj 1 eS l u)
  let mOffset := (A.concat L).segments
  let rOffset := ((A.concat L).concat M.reverse).segments
  let sOffset := (((A.concat L).concat M.reverse).concat R).segments
  let reversePosition (x : ℝ) := (mOffset : ℝ) + (M.segments - x)
  let suffixPosition (x : ℝ) := (sOffset : ℝ) + x
  let lifts (P : Route) (source : Fin P.segments → ℝ → ℝ) (orient : ℝ → ℝ) (x y : ℝ) : Prop :=
    ∃ l u, u ∈ Set.Icc (0 : ℝ) 1 ∧ source l u = x ∧ orient (P.position l u) = y
  -- Positions of retained points of `p` and of the corresponding points of `q`.
  let retained (x y : ℝ) : Prop :=
    (x ≤ p.position i li ∧ lifts A aSource id x y) ∨
    (p.position i ui ≤ x ∧ x ≤ p.position j lj ∧
      lifts M mSource reversePosition x y) ∨
    (p.position j uj ≤ x ∧ lifts S sSource suffixPosition x y)
  have hlift (P : Route) (source : Fin P.segments → ℝ → ℝ) (orient : ℝ → ℝ)
      (hpos : ∀ (k l : Fin P.segments) {u v : ℝ}, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
        source k u = source l v → P.position k u = P.position l v)
      {x y y' : ℝ} (hy : lifts P source orient x y) (hy' : lifts P source orient x y') :
      y = y' := by
    obtain ⟨k, u, hu, hx, hy⟩ := hy
    obtain ⟨l, v, hv, hx', hy'⟩ := hy'
    rw [← hy, ← hy', hpos k l hu hv (hx.trans hx'.symm)]
  have hiGap : p.position i li < p.position i ui := add_lt_add_right hi₀ _
  have hjGap : p.position j lj < p.position j uj := add_lt_add_right hj₀ _
  have hspan : p.position i ui ≤ p.position j lj := by
    have hstep : (i.val : ℝ) + 1 ≤ j.val := mod_cast hij
    dsimp only [position]
    linarith only [hui, hlj, hstep]
  -- The three retained ranges of positions in `p` are disjoint.
  have hretained_unique {x y y' : ℝ} (hy : retained x y) (hy' : retained x y') : y = y' := by
    rcases hy with ⟨h₁, hy⟩ | ⟨h₁, h₂, hy⟩ | ⟨h₁, hy⟩ <;>
      rcases hy' with ⟨h₁', hy'⟩ | ⟨h₁', h₂', hy'⟩ | ⟨h₁', hy'⟩ <;>
      first
      | exact hlift A aSource id hApos hy hy'
      | exact hlift M mSource reversePosition hMpos hy hy'
      | exact hlift S sSource suffixPosition hSpos hy hy'
      | exfalso; linarith
  -- Every segment of `q` traces a retained piece of `p` or lies on one of the two chords.
  have hview (k : Fin q.segments) :
      (∃ (l : Fin p.segments) (α β : ℝ), Traces q p k l α β B (Metric.sphere z ρ) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          retained (p.position l (AffineMap.lineMap α β u)) (q.position k u)) ∨
      (k.val = A.segments ∧ ∀ u, q.eval k u = AffineMap.lineMap a c u) ∨
      (k.val = rOffset ∧ ∀ u, q.eval k u = AffineMap.lineMap b d u) := by
    rcases concat_eval_cases _ S hjoinS k with ⟨k₄, h₄, he₄⟩ | ⟨l, hk, he⟩
    · rcases concat_eval_cases _ R hjoinR k₄ with ⟨k₃, h₃, he₃⟩ | ⟨kR, hR, heR⟩
      · rcases concat_eval_cases _ M.reverse hjoinM k₃ with ⟨k₂, h₂, he₂⟩ | ⟨l, hk, he⟩
        · rcases concat_eval_cases A L hjoinL k₂ with ⟨l, hk, he⟩ | ⟨kL, hL, heL⟩
          · refine Or.inl ⟨_, _, _, (htA l).congr fun u => by rw [he₄, he₃, he₂, he], fun u hu =>
              Or.inl ⟨(interval_position_bounds hAt zero_le_one hli.le l hu).2, l, u, hu, rfl, ?_⟩⟩
            simp only [id, position, h₄, h₃, h₂, hk]
          · rw [Nat.lt_one_iff.mp kL.isLt, add_zero] at hL
            exact Or.inr (Or.inl ⟨h₄.trans (h₃.trans (h₂.trans hL)),
              fun u => by rw [he₄, he₃, he₂, heL, eval_line]⟩)
        · refine Or.inl ⟨_, _, _, (htM l.rev).reverse.congr fun u => by rw [he₄, he₃, he],
            fun u hu => ?_⟩
          have hu' := Set.Icc.one_sub_mem hu
          have h := interval_position_bounds hMt hui.le hlj.le l.rev hu'
          rw [← AffineMap.lineMap_apply_one_sub]
          refine Or.inr (Or.inl ⟨h.1, h.2, l.rev, 1 - u, hu', rfl, ?_⟩)
          have hr := position_reverse M l u
          simp only [reversePosition, mOffset, position, h₄, h₃, hk, Nat.cast_add] at hr ⊢
          linarith only [hr]
      · rw [Nat.lt_one_iff.mp kR.isLt, add_zero] at hR
        exact Or.inr (Or.inr ⟨h₄.trans hR, fun u => by rw [he₄, heR, eval_line]⟩)
    · refine Or.inl ⟨_, _, _, (htS l).congr he, fun u hu => Or.inr (Or.inr
        ⟨(interval_position_bounds hSt huj.le zero_le_one l hu).1, l, u, hu, rfl, ?_⟩)⟩
      simp only [suffixPosition, sOffset, position, hk, Nat.cast_add]
      ring
  have hnondeg (hp : ∀ k : Fin p.segments, p.point k.castSucc ≠ p.point k.succ)
      (k : Fin q.segments) : q.point k.castSucc ≠ q.point k.succ := by
    intro he
    replace he : q.eval k 0 = q.eval k 1 := by
      simpa only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using he
    rcases hview k with ⟨l, _, _, ht, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
    · exact zero_ne_one (ht.injective (hp l) he)
    all_goals rw [hc, hc, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at he
    exacts [hport_ne hli' hlj' ha he, hport_ne hui' huj' hb he]
  have hcut_injective (k : Fin p.segments)
      (hz : z ∈ openSegment ℝ (p.point k.castSucc) (p.point k.succ)) :
      Function.Injective (p.eval k) :=
    AffineMap.lineMap_injective ℝ fun he => by
      simp only [he, openSegment_same, Set.mem_singleton_iff] at hz
      exact hends k.succ (hz ▸ Metric.mem_closedBall_self hρ.le)
  let through (P : Route) (w : ℂ) :=
    {k : Fin P.segments // w ∈ openSegment ℝ (P.point k.castSucc) (P.point k.succ)}
  have hthrough (w : ℂ) (k : through q w) : ∃ u ∈ Set.Ioo (0 : ℝ) 1, q.eval k.val u = w := by
    have h := k.property
    rw [openSegment_eq_image_lineMap] at h
    exact h
  have hexterior_open (w : ℂ) (hw : w ∉ B) :
      ∃ f : through q w ↪ through p w, ∀ k,
        affineSpan ℝ ({q.point k.val.castSucc, q.point k.val.succ} : Set ℂ) =
          affineSpan ℝ ({p.point (f k).val.castSucc, p.point (f k).val.succ} : Set ℂ) := by
    have ht (k : through q w) : ∃ (l : through p w) (α β u : ℝ), u ∈ Set.Ioo 0 1 ∧
        q.eval k.val u = w ∧ Traces q p k.val l.val α β B (Metric.sphere z ρ) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          retained (p.position l.val (AffineMap.lineMap α β u)) (q.position k.val u) := by
      obtain ⟨u, hu, he⟩ := hthrough w k
      rcases hview k.val with ⟨l, α, β, ht, hret⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
      · refine ⟨⟨l, ?_⟩, α, β, u, hu, he, ht, hret⟩
        rw [← he, ht.eval_eq]
        exact lineMap_mem_openSegment ℝ _ _ (ht.lineMap_mem_Ioo hu)
      all_goals refine (hw (he ▸ hNew ?_)).elim
      · exact Or.inl (hc u ▸ lineMap_mem_segment ℝ _ _ (Set.Ioo_subset_Icc_self hu))
      · exact Or.inr (hc u ▸ lineMap_mem_segment ℝ _ _ (Set.Ioo_subset_Icc_self hu))
    choose f α β u hu he ht hret using ht
    refine ⟨⟨f, fun k k' hkk => ?_⟩, fun k => (ht k).affineSpan_eq⟩
    have hl : (f k).val = (f k').val := congrArg Subtype.val hkk
    -- Find a common source time of the two segments, then compare their positions in `q`.
    obtain ⟨x, x', hx, hx', hxx⟩ : ∃ x x' : ℝ, x ∈ Set.Ioo 0 1 ∧ x' ∈ Set.Ioo 0 1 ∧
        AffineMap.lineMap (α k) (β k) x = AffineMap.lineMap (α k') (β k') x' := by
      by_cases hcut : (f k).val = i ∨ (f k).val = j
      · refine ⟨u k, u k', hu k, hu k',
          hcut_injective (f k).val (by rcases hcut with h | h <;> rwa [h]) ?_⟩
        rw [← (ht k).eval_eq, hl]
        exact (he k).trans ((he k').symm.trans ((ht k').eval_eq _))
      · push Not at hcut
        have hC (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : p.eval (f k).val y ∉ Metric.sphere z ρ :=
          fun hs => hother _ y (Set.Ioo_subset_Icc_self hy) hcut.1 hcut.2
            (Metric.sphere_subset_closedBall hs)
        have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
        exact ⟨_, _, hhalf, hhalf, by
          rw [(ht k).lineMap_half hC, (ht k').lineMap_half (by rwa [← hl])]⟩
    have hk := hret k x (Set.Ioo_subset_Icc_self hx)
    rw [hl, hxx] at hk
    exact Subtype.ext (eq_of_position_eq hx hx'
      (hretained_unique hk (hret k' x' (Set.Ioo_subset_Icc_self hx'))))
  have hExterior (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ B) :
      ∃ (r : Fin p.segments) (v : ℝ), v ∈ Set.Icc 0 1 ∧ p.eval r v = q.eval k u ∧
        (u ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1) ∧
        retained (p.position r v) (q.position k u) := by
    rcases hview k with ⟨l, α, β, ht, hret⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
    · exact ⟨l, _, ht.lineMap_mem_Icc hu, (ht.eval_eq u).symm,
        ht.mem_Ioo_iff Metric.sphere_subset_closedBall hu (ht.eval_eq u ▸ hw), hret u hu⟩
    · exact (hw (hNew (Or.inl (hc u ▸ lineMap_mem_segment ℝ _ _ hu)))).elim
    · exact (hw (hNew (Or.inr (hc u ▸ lineMap_mem_segment ℝ _ _ hu)))).elim
  have hExteriorContact (k l : Fin q.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1)
      (ht : t ∈ Set.Icc 0 1) (hw : q.eval k s ∉ B) (he : q.eval k s = q.eval l t)
      (hpos : q.position k s ≠ q.position l t) :
      ∃ (a b : Fin p.segments) (u v : ℝ), u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
        p.eval a u = q.eval k s ∧ p.eval b v = q.eval l t ∧ p.position a u ≠ p.position b v ∧
        (s ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1) ∧ (t ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1) := by
    obtain ⟨a, u, hu, ha, hia, hLiftA⟩ := hExterior k hs hw
    obtain ⟨b, v, hv, hb, hib, hLiftB⟩ := hExterior l ht (he ▸ hw)
    exact ⟨a, b, u, v, hu, hv, ha, hb,
      fun heq => hpos (hretained_unique hLiftA (heq.symm ▸ hLiftB)), hia, hib⟩
  -- The four cut points, as retained points of `p`, sit at the chord ends of `q`.
  -- The four cut points, as retained points of `p`, sit at the chord ends of `q`.
  have hcutA : retained (p.position i li) ((A.segments : ℝ) + 0) :=
    Or.inl ⟨le_rfl, Fin.last _, 1, ⟨zero_le_one, le_rfl⟩,
      by simp [aSource, interval_last (Fin.zero_le i) eA], by simp [position, segments]⟩
  have hcutMi : retained (p.position i ui) ((rOffset : ℝ) + 0) :=
    Or.inr (Or.inl ⟨le_rfl, hspan, 0, 0, ⟨le_rfl, zero_le_one⟩,
      by simp [mSource, interval_first hij.le eM],
      by simp [reversePosition, mOffset, rOffset, position, reverse, segments]⟩)
  have hcutMj : retained (p.position j lj) ((A.segments : ℝ) + 1) :=
    Or.inr (Or.inl ⟨hspan, le_rfl, Fin.last _, 1, ⟨zero_le_one, le_rfl⟩,
      by simp [mSource, interval_last hij.le eM],
      by simp [reversePosition, mOffset, position, L, line, segments]⟩)
  have hcutS : retained (p.position j uj) ((rOffset : ℝ) + 1) :=
    Or.inr (Or.inr ⟨le_rfl, 0, 0, ⟨le_rfl, zero_le_one⟩,
      by simp [sSource, interval_first (Fin.le_last j) eS],
      by simp [suffixPosition, sOffset, rOffset, position, R, line]⟩)
  have hcontact (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
      (hw : q.eval k u ∈ B) :
      (∃ v ∈ Set.Icc (0 : ℝ) 1, q.eval k u = AffineMap.lineMap a c v ∧
        q.position k u = (A.segments : ℝ) + v) ∨
      (∃ v ∈ Set.Icc (0 : ℝ) 1, q.eval k u = AffineMap.lineMap b d v ∧
        q.position k u = (rOffset : ℝ) + v) := by
    rcases hview k with ⟨l, α, β, ht, hret⟩ | ⟨hk, he⟩ | ⟨hk, he⟩
    · -- A retained segment meets the disk only at an end, which is a cut point.
      rw [ht.eval_eq] at hw ⊢
      have hpos := hret u hu
      have hvI : AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 := by
        by_contra hv
        obtain ⟨m, hm, -⟩ := exists_point_at_end_parameter l (ht.lineMap_mem_Icc hu) hv
        exact hends m (hm ▸ hw)
      have hs := ht.eval_mem_of_not_mem_Ioo hu (fun h => ht.interior u h hw) hvI
      have h₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have h₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      by_cases hi : l = i
      · rw [hi] at hs hpos ⊢
        rcases (hiSphere _).mp hs with h | h <;> rw [h] at hpos ⊢
        exacts [Or.inl ⟨0, h₀, (AffineMap.lineMap_apply_zero _ _).symm,
          hretained_unique hpos hcutA⟩, Or.inr ⟨0, h₀, (AffineMap.lineMap_apply_zero _ _).symm,
          hretained_unique hpos hcutMi⟩]
      by_cases hj : l = j
      · rw [hj] at hs hpos ⊢
        rcases (hjSphere _).mp hs with h | h <;> rw [h] at hpos ⊢
        exacts [Or.inl ⟨1, h₁, (AffineMap.lineMap_apply_one _ _).symm,
          hretained_unique hpos hcutMj⟩, Or.inr ⟨1, h₁, (AffineMap.lineMap_apply_one _ _).symm,
          hretained_unique hpos hcutS⟩]
      exact (hother l _ (ht.lineMap_mem_Icc hu) hi hj hw).elim
    · exact Or.inl ⟨u, hu, he u, by simp only [position, hk]⟩
    · exact Or.inr ⟨u, hu, he u, by simp only [position, hk]⟩
  have hpositions (k l : Fin q.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1)
      (ht : t ∈ Set.Icc 0 1) (hw : q.eval k s ∈ B) (he : q.eval k s = q.eval l t) :
      q.position k s = q.position l t := by
    rcases hcontact k hs hw with ⟨x, hx, hx₁, hx₂⟩ | ⟨x, hx, hx₁, hx₂⟩ <;>
      rcases hcontact l ht (he ▸ hw) with ⟨y, hy, hy₁, hy₂⟩ | ⟨y, hy, hy₁, hy₂⟩ <;>
      rw [hx₁, hy₁] at he
    · rw [hx₂, hy₂, AffineMap.lineMap_injective ℝ (hport_ne hli' hlj' ha) he]
    · exact (Set.disjoint_left.mp hdisjoint (lineMap_mem_segment ℝ _ _ hx)
        (he ▸ lineMap_mem_segment ℝ _ _ hy)).elim
    · exact (Set.disjoint_left.mp hdisjoint (lineMap_mem_segment ℝ _ _ hy)
        (he.symm ▸ lineMap_mem_segment ℝ _ _ hx)).elim
    · rw [hx₂, hy₂, AffineMap.lineMap_injective ℝ (hport_ne hui' huj' hb) he]
  have hCross : openSegmentCrossings (fun k : Fin q.segments => q.point k.castSucc)
      (fun k => q.point k.succ) ⊆ openSegmentCrossings
        (fun k : Fin p.segments => p.point k.castSucc) (fun k => p.point k.succ) \ B := by
    rintro w ⟨k, l, hkl, hk, hl⟩
    let k' : through q w := ⟨k, hk⟩
    let l' : through q w := ⟨l, hl⟩
    have hw : w ∉ B := by
      intro hw
      obtain ⟨u, hu, hku⟩ := hthrough w k'
      obtain ⟨v, hv, hlv⟩ := hthrough w l'
      exact hkl (eq_of_position_eq hu hv (hpositions k l (Set.Ioo_subset_Icc_self hu)
        (Set.Ioo_subset_Icc_self hv) (hku ▸ hw) (hku.trans hlv.symm)))
    obtain ⟨f, _⟩ := hexterior_open w hw
    exact ⟨⟨(f k').val, (f l').val, fun h => hkl (congrArg Subtype.val (f.injective
      (Subtype.ext h))), (f k').property, (f l').property⟩, hw⟩
  have hExteriorVisit (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ B) :=
    (hExterior k hu hw).imp fun _ => Exists.imp fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)
  have hPoints (hp : Function.Injective p.point) : Function.Injective q.point := by
    intro a b he
    obtain ⟨k, s, hs, hsb, hqa, hsa⟩ := exists_parameter_at_point q a
    obtain ⟨l, t, ht, htb, hqb, htbPos⟩ := exists_parameter_at_point q b
    have hqt := hqa.trans (he.trans hqb.symm)
    by_contra hab
    have hpos : q.position k s ≠ q.position l t :=
      hsa ▸ htbPos ▸ fun h => hab (Fin.ext (mod_cast h))
    have hw : q.eval k s ∉ B := fun h => hpos (hpositions k l hs ht h hqt)
    obtain ⟨i, j, u, v, hu, hv, hi, hj, hne, hsU, htV⟩ :=
      hExteriorContact k l hs ht hw hqt hpos
    obtain ⟨a', hpa, huPos⟩ := exists_point_at_end_parameter i hu (fun h => hsb (hsU.mpr h))
    obtain ⟨b', hpb, hvPos⟩ := exists_point_at_end_parameter j hv (fun h => htb (htV.mpr h))
    exact hne (by rw [huPos, hvPos, hp (hpa.symm.trans (hi.trans (hqt.trans (hj.symm.trans hpb))))])
  have hAvoid (hp : ∀ (a : Fin (p.segments + 1)) (k : Fin p.segments),
      p.point a ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ))
      (a : Fin (q.segments + 1)) (l : Fin q.segments) :
      q.point a ∉ openSegment ℝ (q.point l.castSucc) (q.point l.succ) := by
    intro he
    obtain ⟨t, ht, hqb⟩ := by rwa [openSegment_eq_image_lineMap] at he
    obtain ⟨k, s, hs, hsb, hqa, hsa⟩ := exists_parameter_at_point q a
    have hqt : q.eval k s = q.eval l t := hqa.trans hqb.symm
    have hpos : q.position k s ≠ q.position l t :=
      hsa ▸ (position_ne_nat_of_mem_Ioo l ht a.val).symm
    have ht' := Set.Ioo_subset_Icc_self ht
    have hw : q.eval k s ∉ B := fun h => hpos (hpositions k l hs ht' h hqt)
    obtain ⟨i, j, u, v, hu, _, hi, hj, _, hsU, htV⟩ :=
      hExteriorContact k l hs ht' hw hqt hpos
    obtain ⟨a', hpa, _⟩ := exists_point_at_end_parameter i hu (fun h => hsb (hsU.mpr h))
    exact hp a' j
      ((hpa.symm.trans (hi.trans (hqt.trans hj.symm))) ▸ lineMap_mem_openSegment ℝ _ _ (htV.mp ht))
  have hDisk : q.support ∩ B = N := Set.Subset.antisymm
    (fun w ⟨hw, hdisk⟩ => by
      obtain ⟨k, u, hu, rfl⟩ := (q.mem_support_iff w).mp hw
      rcases hcontact k hu hdisk with ⟨v, hv, he, _⟩ | ⟨v, hv, he, _⟩
      · exact Or.inl (he.symm ▸ lineMap_mem_segment ℝ _ _ hv)
      · exact Or.inr (he.symm ▸ lineMap_mem_segment ℝ _ _ hv))
    fun _ hw => ⟨hq.symm ▸ Or.inr hw, hNew hw⟩
  have hNoCenter : z ∉ q.support := fun hz =>
    hcenter (hDisk ▸ ⟨hz, Metric.mem_closedBall_self (x := z) hρ.le⟩)
  refine ⟨q, hstart, hfinish, hNoCenter, ?_, ?_, ?_, hCross, hpositions, hExteriorContact, hnondeg,
    hExteriorVisit, hPoints, hAvoid, hexterior_open, li, ui, lj, uj,
    hli, hi₀, hui, hlj, hj₀, huj, ha, hb, hc, hd, hDisk, hdisjoint⟩
  · rw [hq]
    ext w
    exact ⟨fun hw => ⟨hE (hw.1.resolve_right (fun hn => hw.2 (hNew hn))), hw.2⟩,
      fun hw => ⟨Or.inl (cover hw), hw.2⟩⟩
  · intro r hr
    have hL : Disjoint L.support r.support :=
      hr.mono_left (by simpa only [L, support_line] using Set.subset_union_left.trans hNew)
    have hR : Disjoint R.support r.support :=
      hr.mono_left (by simpa only [R, support_line] using Set.subset_union_right.trans hNew)
    have hcuti := hr.mono_left ((convex_closedBall z ρ).segment_subset
      (Metric.sphere_subset_closedBall ha) (Metric.sphere_subset_closedBall hb))
    have hcutj := hr.mono_left ((convex_closedBall z ρ).segment_subset
      (Metric.sphere_subset_closedBall hc) (Metric.sphere_subset_closedBall hd))
    simpa only [q, intersectionParity_concat_left _ _ _ hjoinS,
      intersectionParity_concat_left _ _ _ hjoinR, intersectionParity_concat_left _ _ _ hjoinM,
      intersectionParity_concat_left _ _ _ hjoinL, intersectionParity_reverse_left,
      intersectionParity_eq_zero_of_disjoint hL, intersectionParity_eq_zero_of_disjoint hR,
      add_zero, hAp, hMp, hSp] using
      intervalParity_splice p hij r hli hi₀ hui hlj hj₀ huj hcuti hcutj
  · rintro (_ | _) <;>
      simp only [q, germ_concat _ _ hjoinS, germ_concat _ _ hjoinR, germ_concat _ _ hjoinM,
        germ_concat _ _ hjoinL, Bool.false_eq_true, ↓reduceIte]
    exacts [hAg rfl rfl, hSg rfl rfl]

end Cslib.Polygonal.Route
