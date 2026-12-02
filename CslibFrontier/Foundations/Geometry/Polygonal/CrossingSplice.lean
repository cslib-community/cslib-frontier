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

private abbrev IntervalEvaluation (p q : Route) {i j : Fin p.segments} (s t : ℝ)
    (e : Fin q.segments ≃o Set.Icc i j) : Prop :=
  ∀ k, let lo := if (e k).val = i then s else 0
       let hi := if (e k).val = j then t else 1
       0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧ ∀ u : ℝ,
         q.eval k u = p.eval (e k).val (AffineMap.lineMap lo hi u)

private noncomputable abbrev intervalTime {p q : Route} {i j : Fin p.segments} (s t : ℝ)
    (e : Fin q.segments ≃o Set.Icc i j) (k : Fin q.segments) (u : ℝ) : ℝ :=
  AffineMap.lineMap (if (e k).val = i then s else 0) (if (e k).val = j then t else 1) u

private theorem exists_parameter_at_point (p : Route) (a : Fin (p.segments + 1)) :
    ∃ (k : Fin p.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧ u ∉ Set.Ioo 0 1 ∧
      p.eval k u = p.point a ∧ p.position k u = (a.val : ℝ) := by
  refine Fin.lastCases ?_ (fun k => ?_) a
  · refine ⟨Fin.last p.bends, 1, ⟨zero_le_one, le_rfl⟩, fun h => (lt_irrefl _ h.2), ?_, ?_⟩
    · simp only [eval, AffineMap.lineMap_apply_one, Fin.succ_last]
    · simp only [position, Fin.val_last, segments, Nat.cast_add, Nat.cast_one]
  · exact ⟨k, 0, ⟨le_rfl, zero_le_one⟩, fun h => lt_irrefl _ h.1,
      AffineMap.lineMap_apply_zero _ _, add_zero _⟩

private theorem eq_of_position_eq_of_mem_Ioo {p : Route} {k l : Fin p.segments} {u v : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Ioo 0 1) (h : p.position k u = p.position l v) :
    k = l ∧ u = v := by
  dsimp only [position] at h
  have h₁ : k.val < l.val + 1 := mod_cast (by linarith [hu.1, hv.2] : (k.val : ℝ) < l.val + 1)
  have h₂ : l.val < k.val + 1 := mod_cast (by linarith [hu.2, hv.1] : (l.val : ℝ) < k.val + 1)
  obtain rfl : k = l := Fin.ext (by omega)
  exact ⟨rfl, add_left_cancel h⟩

private theorem interval_position_bounds {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (hs : s ≤ 1)
    (ht : 0 ≤ t) (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.position (e k).val (intervalTime s t e k u) ∈
      Set.Icc (p.position i s) (p.position j t) := by
  obtain ⟨hlo, hlt, hhi, -⟩ := hspec k
  have hv : intervalTime s t e k u ∈ Set.Icc _ _ :=
    segment_eq_Icc hlt.le ▸ lineMap_mem_segment ℝ _ _ hu
  constructor
  · rcases eq_or_lt_of_le (e k).property.1 with h | h
    · simpa only [position, ← h, add_le_add_iff_left, ↓reduceIte] using hv.1
    · have hstep : (i.val : ℝ) + 1 ≤ (e k).val.val := mod_cast h
      dsimp only [position]
      linarith only [hs, hlo.trans hv.1, hstep]
  · rcases eq_or_lt_of_le (e k).property.2 with h | h
    · simpa only [position, h, add_le_add_iff_left, ↓reduceIte] using hv.2
    · have hstep : ((e k).val.val : ℝ) + 1 ≤ j.val := mod_cast h
      dsimp only [position]
      linarith only [ht, hv.2.trans hhi, hstep]

private theorem interval_first {n : ℕ} {i j : Fin n} (hij : i ≤ j) {m : ℕ}
    (e : Fin (m + 1) ≃o Set.Icc i j) : (e 0).val = i :=
  le_antisymm (Subtype.mk_le_mk.mp
    (e.apply_symm_apply ⟨i, le_rfl, hij⟩ ▸ e.monotone (Fin.zero_le _))) (e 0).property.1

private theorem interval_last {n : ℕ} {i j : Fin n} (hij : i ≤ j) {m : ℕ}
    (e : Fin (m + 1) ≃o Set.Icc i j) : (e (Fin.last m)).val = j :=
  le_antisymm (e (Fin.last m)).property.2 (Subtype.mk_le_mk.mp
    (e.apply_symm_apply ⟨j, hij, le_rfl⟩ ▸ e.monotone (Fin.le_last _)))

/-- Segment `k` of `q` runs affinely along segment `l` of `p` from time `α` to time `β`,
with position mapped by `φ`. Its interior avoids `B`, and an end time in `(0, 1)` lies in `C`. -/
private structure Traces (q p : Route) (k : Fin q.segments) (l : Fin p.segments) (α β : ℝ)
    (B C : Set ℂ) (φ : ℝ → ℝ) : Prop where
  ne : α ≠ β
  left_mem : α ∈ Set.Icc (0 : ℝ) 1
  right_mem : β ∈ Set.Icc (0 : ℝ) 1
  eval_eq : ∀ u, q.eval k u = p.eval l (AffineMap.lineMap α β u)
  pos_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    q.position k u = φ (p.position l (AffineMap.lineMap α β u))
  interior : ∀ u ∈ Set.Ioo (0 : ℝ) 1, p.eval l (AffineMap.lineMap α β u) ∉ B
  ends : ∀ x, (x = α ∨ x = β) → x ∈ Set.Ioo (0 : ℝ) 1 → p.eval l x ∈ C

namespace Traces

variable {q p : Route} {k : Fin q.segments} {l : Fin p.segments} {α β : ℝ} {B C : Set ℂ}
  {φ : ℝ → ℝ}

private theorem shift (h : Traces q p k l α β B C φ) {r : Route} {m : Fin r.segments}
    {off : ℕ} (hm : m.val = off + k.val) (he : ∀ u, r.eval m u = q.eval k u)
    {ψ : ℝ → ℝ} (hψ : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (off : ℝ) + φ (p.position l (AffineMap.lineMap α β u)) =
        ψ (p.position l (AffineMap.lineMap α β u))) :
    Traces r p m l α β B C ψ :=
  { h with
    eval_eq := fun u => (he u).trans (h.eval_eq u)
    pos_eq := fun u hu => by
      rw [← hψ u hu, ← h.pos_eq u hu]
      simp only [position, hm, Nat.cast_add]
      ring }

private theorem reverse {k : Fin q.reverse.segments} (h : Traces q p k.rev l α β B C φ) :
    Traces q.reverse p k l β α B C (fun x => (q.segments : ℝ) - φ x) where
  ne := h.ne.symm
  left_mem := h.right_mem
  right_mem := h.left_mem
  eval_eq u := by rw [eval_reverse, h.eval_eq, AffineMap.lineMap_apply_one_sub]
  pos_eq u hu := by
    rw [position_reverse, h.pos_eq _ (Set.Icc.one_sub_mem hu), AffineMap.lineMap_apply_one_sub]
  interior u hu := by
    simpa only [AffineMap.lineMap_apply_one_sub] using h.interior _ (Set.Ioo.one_sub_mem hu)
  ends x hx := h.ends x hx.symm

private theorem lineMap_mem_Icc (h : Traces q p k l α β B C φ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    AffineMap.lineMap α β u ∈ Set.Icc (0 : ℝ) 1 :=
  (convex_Icc (0 : ℝ) 1).segment_subset h.left_mem h.right_mem (lineMap_mem_segment ℝ α β hu)

private theorem lineMap_mem_Ioo (h : Traces q p k l α β B C φ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hv := openSegment_eq_Ioo' h.ne ▸ lineMap_mem_openSegment ℝ α β hu
  exact ⟨(le_min h.left_mem.1 h.right_mem.1).trans_lt hv.1,
    hv.2.trans_le (max_le h.left_mem.2 h.right_mem.2)⟩

/-- A closed-interval time that is not interior to `q`'s segment is one of its two ends. -/
private theorem eval_mem_of_not_mem_Ioo (h : Traces q p k l α β B C φ) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hend : u ∉ Set.Ioo 0 1)
    (hv : AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1) :
    p.eval l (AffineMap.lineMap α β u) ∈ C := by
  rcases Set.mem_insert_iff.mp ((Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨hu, hend⟩) with
    rfl | h₁
  · rw [AffineMap.lineMap_apply_zero] at hv ⊢
    exact h.ends _ (Or.inl rfl) hv
  · rw [Set.mem_singleton_iff.mp h₁, AffineMap.lineMap_apply_one] at hv ⊢
    exact h.ends _ (Or.inr rfl) hv

/-- Without points of `C` inside segment `l`, the traced times are `0` and `1` in some order. -/
private theorem lineMap_half (h : Traces q p k l α β B C φ)
    (hC : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval l x ∉ C) :
    AffineMap.lineMap α β (1 / 2 : ℝ) = 1 / 2 := by
  have hend {x : ℝ} (hx : x = α ∨ x = β) (hm : x ∈ Set.Icc (0 : ℝ) 1) : x = 0 ∨ x = 1 :=
    (Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨hm, fun hx' => hC x hx' (h.ends x hx hx')⟩
  rcases hend (Or.inl rfl) h.left_mem with rfl | rfl <;>
    rcases hend (Or.inr rfl) h.right_mem with rfl | rfl <;>
    first | exact (h.ne rfl).elim | norm_num [AffineMap.lineMap_apply_module]

private theorem affineSpan_eq (h : Traces q p k l α β B C φ) :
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
    {e : Fin q.segments ≃o Set.Icc i j} {φ : ℝ → ℝ} (hspec : IntervalEvaluation p q s t e)
    (k : Fin q.segments)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      q.position k u = φ (p.position (e k).val (intervalTime s t e k u)))
    (hin : ∀ v ∈ Set.Ioo (if (e k).val = i then s else 0) (if (e k).val = j then t else 1),
      v ∈ Set.Icc 0 1 → p.eval (e k).val v ∉ B)
    (hs : s ∈ Set.Ioo 0 1 → p.eval i s ∈ C) (ht : t ∈ Set.Ioo 0 1 → p.eval j t ∈ C) :
    Traces q p k (e k).val (if (e k).val = i then s else 0) (if (e k).val = j then t else 1)
      B C φ := by
  obtain ⟨hlo, hlt, hhi, he⟩ := hspec k
  refine ⟨hlt.ne, ⟨hlo, hlt.le.trans hhi⟩, ⟨hlo.trans hlt.le, hhi⟩, he, hpos, fun u hu => ?_, ?_⟩
  · have hv : AffineMap.lineMap _ _ u ∈ Set.Ioo _ _ :=
      openSegment_eq_Ioo hlt ▸ lineMap_mem_openSegment ℝ _ _ hu
    exact hin _ hv ⟨hlo.trans hv.1.le, hv.2.le.trans hhi⟩
  · rintro x (rfl | rfl) hx <;> split_ifs at hx ⊢ with h
    exacts [by rw [h]; exact hs hx, (hx.1.ne rfl).elim, by rw [h]; exact ht hx,
      (hx.2.ne rfl).elim]

end Traces

private theorem exists_interval_piece (p : Route) (i j : Fin p.segments) (hij : i ≤ j)
    {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ioc 0 1) (hst : i = j → s < t) :
    ∃ (q : Route) (e : Fin q.segments ≃o Set.Icc i j) (f : ℝ → ℝ),
      q.start = p.eval i s ∧ q.finish = p.eval j t ∧ IntervalEvaluation p q s t e ∧
      (∀ (k : Fin q.segments) {u : ℝ}, u ∈ Set.Icc 0 1 →
        q.position k u = f (p.position (e k).val (intervalTime s t e k u))) ∧
      f (p.position i s) = 0 ∧ f (p.position j t) = q.segments := by
  classical
  obtain ⟨q, e, hstart, hfinish, hspec, hpos⟩ := p.exists_subroute_between i j hij hs ht hst
  let R (x y : ℝ) := ∃ (k : Fin q.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧
    p.position (e k).val (intervalTime s t e k u) = x ∧ q.position k u = y
  let f (x : ℝ) := if h : ∃ y, R x y then h.choose else 0
  have hf (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
      q.position k u = f (p.position (e k).val (intervalTime s t e k u)) := by
    have h : ∃ y, R (p.position (e k).val (intervalTime s t e k u)) y := ⟨_, k, u, hu, rfl, rfl⟩
    simp only [f, h, ↓reduceDIte]
    obtain ⟨l, v, hv, hx, hy⟩ := h.choose_spec
    exact (hpos k l hu hv hx.symm).trans hy
  refine ⟨q, e, f, hstart, hfinish, hspec, hf, ?_, ?_⟩
  · simpa [interval_first hij e, position] using (hf 0 ⟨le_rfl, zero_le_one⟩).symm
  · simpa [interval_last hij e, position, segments] using
      (hf (Fin.last q.bends) ⟨zero_le_one, le_rfl⟩).symm

private theorem intersectionParity_of_interval {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (r : Route) :
    q.intersectionParity r = intervalParity p i j s t r := by
  classical
  rw [intersectionParity_eq_sum_lines, intervalParity, ← Finset.sum_filter,
    Finset.sum_subtype (p := (· ∈ Set.Icc i j)) (Finset.univ.filter (· ∈ Set.Icc i j))
      (fun _ => by simp)]
  refine Fintype.sum_equiv e.toEquiv _ _ fun k => ?_
  obtain ⟨_, _, _, he⟩ := hspec k
  simp only [he, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, OrderIso.coe_toEquiv]

private theorem mem_support_of_interval {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e)
    {k : Fin p.segments} (hk : k ∈ Set.Icc i j) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hs : k = i → s ≤ u) (ht : k = j → u ≤ t) : p.eval k u ∈ q.support := by
  let l := e.symm ⟨k, hk⟩
  have hel : (e l).val = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
  obtain ⟨_, hlt, _, he⟩ := hspec l
  have hu' : u ∈ Set.Icc (if (e l).val = i then s else 0) (if (e l).val = j then t else 1) := by
    rw [hel]
    exact ⟨by split_ifs with h; exacts [hs h, hu.1], by split_ifs with h; exacts [ht h, hu.2]⟩
  obtain ⟨v, hv, rfl⟩ := by
    simpa only [← segment_eq_Icc hlt.le, segment_eq_image_lineMap] using hu'
  rw [← hel, ← he v]
  exact q.at_mem_support l hv

private theorem germ_of_interval {p q : Route} {i j : Fin p.segments} (hij : i ≤ j)
    {s t : ℝ} {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e)
    (b : Bool) (heq : (if b then j else i) = p.endSegment b)
    (ht : if b then t = 1 else s = 0) :
    ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b := by
  obtain ⟨_, hlt, _, he⟩ := hspec (q.endSegment b)
  have hEnd : (e (q.endSegment b)).val = if b then j else i := by
    cases b; exacts [interval_first hij e, interval_last hij e]
  simp only [hEnd] at hlt he
  set lo := if (if b then j else i) = i then s else 0
  set hi := if (if b then j else i) = j then t else 1
  refine ⟨hi - lo, sub_pos.mpr hlt, ?_⟩
  have htime (u : ℝ) : AffineMap.lineMap lo hi (endTime b u) = endTime b ((hi - lo) * u) := by
    cases b <;> simp only [lo, hi, endTime, Bool.false_eq_true, ↓reduceIte,
      AffineMap.lineMap_apply_module', smul_eq_mul] at ht ⊢ <;> rw [ht] <;> ring
  have h₀ := he (endTime b 0)
  simp only [htime, heq, eval_near_end, mul_zero, zero_smul, add_zero] at h₀
  simpa only [htime, heq, eval_near_end, mul_one, one_smul, h₀, add_right_inj] using
    he (endTime b 1)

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
  have hsegB {x y : ℂ} (hx : x ∈ Metric.sphere z ρ) (hy : y ∈ Metric.sphere z ρ) :
      segment ℝ x y ⊆ B :=
    (convex_closedBall z ρ).segment_subset
      (Metric.sphere_subset_closedBall hx) (Metric.sphere_subset_closedBall hy)
  have hport_ne {u v : ℝ} (hu : p.eval i u ∈ Metric.sphere z ρ)
      (hv : p.eval j v ∈ Metric.sphere z ρ) : p.eval i u ≠ p.eval j v := fun h => by
    have hu' := (hiBall u).mp (Metric.sphere_subset_closedBall hu)
    have hv' := (hjBall v).mp (Metric.sphere_subset_closedBall hv)
    have he : p.eval i u = z := hpair
      ⟨lineMap_mem_segment ℝ _ _ ⟨by linarith [hu'.1], by linarith [hu'.2]⟩,
        Set.mem_of_eq_of_mem h
          (lineMap_mem_segment ℝ _ _ ⟨by linarith [hv'.1], by linarith [hv'.2]⟩)⟩
      ⟨openSegment_subset_segment ℝ _ _ hzi, openSegment_subset_segment ℝ _ _ hzj⟩
    exact hρ.ne' ((Metric.mem_sphere.mp hu).symm.trans (he.symm ▸ dist_self z))
  have hdisjoint : Disjoint (segment ℝ a c) (segment ℝ b d) :=
    disjoint_segments_of_antipodal_pairs ha hc (hport_ne hb hc).symm hiMid hjMid
  let jlast : Fin p.segments := Fin.last p.bends
  obtain ⟨A, eA, fA, hA₀, hA₁, hAt, hfA, _, hfA₁⟩ :=
    exists_interval_piece p 0 i (Fin.zero_le i) ⟨le_rfl, zero_lt_one⟩
      ⟨hli, (hi₀.trans hui).le⟩ (fun _ => hli)
  obtain ⟨M, eM, fM, hM₀, hM₁, hMt, hfM, hfM₀, hfM₁⟩ :=
    exists_interval_piece p i j hij.le ⟨(hli.trans hi₀).le, hui⟩
      ⟨hlj, (hj₀.trans huj).le⟩ (fun h => (hij.ne h).elim)
  obtain ⟨S, eS, fS, hS₀, hS₁, hSt, hfS, hfS₀, _⟩ :=
    exists_interval_piece p j jlast (Fin.le_last j) ⟨(hlj.trans hj₀).le, huj⟩
      ⟨zero_lt_one, le_rfl⟩ (fun _ => huj)
  let L := line a c
  let R := line b d
  let q₁ := A.concat L
  let q₂ := q₁.concat M.reverse
  let q₃ := q₂.concat R
  let q := q₃.concat S
  have hjoinL : A.finish = L.start := hA₁
  have hjoinM : q₁.finish = M.reverse.start :=
    (endpoint_concat A L hjoinL true).trans (hM₁.symm.trans (endpoint_reverse M false).symm)
  have hjoinR : q₂.finish = R.start :=
    (endpoint_concat q₁ M.reverse hjoinM true).trans ((endpoint_reverse M true).trans hM₀)
  have hjoinS : q₃.finish = S.start := (endpoint_concat q₂ R hjoinR true).trans hS₀.symm
  have hstart : q.start = p.start := by
    change q.endpoint false = p.start
    simp only [q, q₃, q₂, q₁, endpoint_concat _ _ hjoinS, endpoint_concat _ _ hjoinR,
      endpoint_concat _ _ hjoinM, endpoint_concat _ _ hjoinL, Bool.false_eq_true, ↓reduceIte]
    simpa only [endpoint, Bool.false_eq_true, ↓reduceIte, eval, AffineMap.lineMap_apply_zero,
      Fin.castSucc_zero, start] using hA₀
  have hfinish : q.finish = p.finish :=
    (endpoint_concat q₃ S hjoinS true).trans <| by
      simpa only [endpoint, ↓reduceIte, eval, jlast, AffineMap.lineMap_apply_one, Fin.succ_last,
        finish] using hS₁
  let N := segment ℝ a c ∪ segment ℝ b d
  let cs (tag : Bool) : ℂ := if tag then b else a
  let ce (tag : Bool) : ℂ := if tag then d else c
  let coff (tag : Bool) : ℕ := if tag then q₂.segments else A.segments
  have hchord_mem (tag : Bool) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
      AffineMap.lineMap (cs tag) (ce tag) u ∈ N := by
    cases tag
    exacts [Or.inl (lineMap_mem_segment ℝ _ _ hu), Or.inr (lineMap_mem_segment ℝ _ _ hu)]
  have hNew : N ⊆ B := Set.union_subset (hsegB ha hc) (hsegB hb hd)
  have hcenter : z ∉ N := by
    let f := AffineEquiv.pointReflection ℝ z
    have hiff : z ∈ segment ℝ b d ↔ z ∈ segment ℝ a c := by
      have href : f '' segment ℝ a c = segment ℝ b d := by
        rw [← AffineEquiv.coe_toAffineMap, image_segment]
        exact congrArg₂ _ (midpoint_eq_iff.mp hiMid) (midpoint_eq_iff.mp hjMid)
      simpa only [href, f, AffineEquiv.pointReflection_self] using
        f.injective.mem_set_image (a := z) (s := segment ℝ a c)
    exact fun h => Set.disjoint_left.mp hdisjoint (h.elim id hiff.mp) (h.elim hiff.mpr id)
  have hq : q.support = (A.support ∪ M.support ∪ S.support) ∪ N := by
    simp only [q, q₃, q₂, q₁, L, R, N, support_concat _ _ hjoinS, support_concat _ _ hjoinR,
      support_concat _ _ hjoinM, support_concat _ _ hjoinL, support_reverse, support_line]
    ac_rfl
  have hmemB {k : Fin p.segments} {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : p.eval k u ∈ B) :
      (k = i ∧ u ∈ Set.Icc li ui) ∨ (k = j ∧ u ∈ Set.Icc lj uj) := by
    by_cases hi : k = i
    · exact Or.inl ⟨hi, (hiBall u).mp (hi ▸ hw)⟩
    by_cases hj : k = j
    · exact Or.inr ⟨hj, (hjBall u).mp (hj ▸ hw)⟩
    exact (Set.disjoint_left.mp (honly k hi hj) (lineMap_mem_segment ℝ _ _ hu) hw).elim
  have cover : p.support \ B ⊆ A.support ∪ M.support ∪ S.support := by
    rintro w ⟨hw, hout⟩
    obtain ⟨k, u, hu, rfl⟩ := (p.mem_support_iff w).mp hw
    have hgap {m : Fin p.segments} {lo hi : ℝ}
        (hB : p.eval m u ∈ B ↔ u ∈ Set.Icc lo hi) (hm : k = m) (hlo : ¬u ≤ lo) : hi ≤ u :=
      le_of_not_gt fun h' => (hm ▸ hout) (hB.mpr ⟨(not_le.mp hlo).le, h'.le⟩)
    by_cases hA : k < i ∨ (k = i ∧ u ≤ li)
    · exact Or.inl (Or.inl (mem_support_of_interval hAt
        ⟨Fin.zero_le k, hA.elim le_of_lt (·.1.le)⟩ hu (fun _ => hu.1)
        (fun h => hA.elim (fun hlt => (hlt.ne h).elim) And.right)))
    by_cases hM : k < j ∨ (k = j ∧ u ≤ lj)
    · exact Or.inl (Or.inr (mem_support_of_interval hMt
        ⟨le_of_not_gt (hA ∘ Or.inl), hM.elim le_of_lt (·.1.le)⟩ hu
        (fun h => hgap (hiBall u) h fun hle => hA (Or.inr ⟨h, hle⟩))
        (fun h => hM.elim (fun hlt => (hlt.ne h).elim) And.right)))
    · exact Or.inr (mem_support_of_interval hSt
        ⟨le_of_not_gt (hM ∘ Or.inl), Fin.le_last k⟩ hu
        (fun h => hgap (hjBall u) h fun hle => hM (Or.inr ⟨h, hle⟩)) (fun _ => hu.2))
  have hiGap : p.position i li < p.position i ui := add_lt_add_right hi₀ _
  have hjGap : p.position j lj < p.position j uj := add_lt_add_right hj₀ _
  have hspan : p.position i ui ≤ p.position j lj := by
    have hstep : (i.val : ℝ) + 1 ≤ j.val := mod_cast hij
    dsimp only [position]
    linarith only [hui, hlj, hstep]
  -- Map retained source positions of `p` to their positions in `q`.
  let φ (x : ℝ) : ℝ :=
    if x ≤ p.position i li then fA x
    else if x ≤ p.position j lj then (q₁.segments : ℝ) + (M.segments - fM x)
    else (q₃.segments : ℝ) + fS x
  have htA (l : Fin A.segments) := Traces.of_interval (B := B) (C := Metric.sphere z ρ) hAt l
    (fun _ hu => hfA l hu)
    (fun v hv hv₀ hw => (hmemB hv₀ hw).elim
      (fun ⟨h, hiu⟩ => by simp only [h, ↓reduceIte] at hv; linarith [hv.2, hiu.1])
      (fun ⟨h, _⟩ => hij.not_ge (h ▸ (eA l).property.2)))
    (fun h => (h.1.ne rfl).elim) (fun _ => ha)
  have htM (l : Fin M.segments) := Traces.of_interval (B := B) (C := Metric.sphere z ρ) hMt l
    (fun _ hu => hfM l hu)
    (fun v hv hv₀ hw => (hmemB hv₀ hw).elim
      (fun ⟨h, hiu⟩ => by simp only [h, ↓reduceIte] at hv; linarith [hv.1, hiu.2])
      (fun ⟨h, hju⟩ => by simp only [h, ↓reduceIte] at hv; linarith [hv.2, hju.1]))
    (fun _ => hb) (fun _ => hc)
  have htS (l : Fin S.segments) := Traces.of_interval (B := B) (C := Metric.sphere z ρ) hSt l
    (fun _ hu => hfS l hu)
    (fun v hv hv₀ hw => (hmemB hv₀ hw).elim
      (fun ⟨h, _⟩ => hij.not_ge (h ▸ (eS l).property.1))
      (fun ⟨h, hju⟩ => by simp only [h, ↓reduceIte] at hv; linarith [hv.1, hju.2]))
    (fun _ => hd) (fun h => (h.2.ne rfl).elim)
  -- Every segment of `q` traces a retained piece of `p` or lies on one of the two chords.
  have hview (k : Fin q.segments) :
      (∃ (l : Fin p.segments) (α β : ℝ), Traces q p k l α β B (Metric.sphere z ρ) φ) ∨
      (∃ tag : Bool, k.val = coff tag ∧
        ∀ u, q.eval k u = AffineMap.lineMap (cs tag) (ce tag) u) := by
    rcases concat_eval_cases q₃ S hjoinS k with ⟨k₄, h₄, he₄⟩ | ⟨l, hk, he⟩
    · rcases concat_eval_cases q₂ R hjoinR k₄ with ⟨k₃, h₃, he₃⟩ | ⟨kR, hR, heR⟩
      · rcases concat_eval_cases q₁ M.reverse hjoinM k₃ with ⟨k₂, h₂, he₂⟩ | ⟨l, hk, he⟩
        · rcases concat_eval_cases A L hjoinL k₂ with ⟨l, hk, he⟩ | ⟨kL, hL, heL⟩
          · exact Or.inl ⟨_, _, _, (htA l).shift (off := 0) (by rw [h₄, h₃, h₂, hk, zero_add])
              (fun u => by rw [he₄, he₃, he₂, he]) (fun u hu => by
                simp only [φ, Nat.cast_zero, zero_add,
                  (interval_position_bounds hAt zero_le_one hli.le l hu).2, ↓reduceIte])⟩
          · exact Or.inr ⟨false, by rw [h₄, h₃, h₂, hL, Fin.val_eq_zero kL, add_zero]; rfl,
              fun u => by rw [he₄, he₃, he₂, heL, eval_line]; rfl⟩
        · exact Or.inl ⟨_, _, _, (htM l.rev).reverse.shift (off := q₁.segments) (by rw [h₄, h₃, hk])
            (fun u => by rw [he₄, he₃, he]) (fun u hu => by
              have hb := interval_position_bounds hMt hui.le hlj.le l.rev (Set.Icc.one_sub_mem hu)
              rw [← AffineMap.lineMap_apply_one_sub]
              simp only [φ, not_le.mpr (hiGap.trans_le hb.1), hb.2, ↓reduceIte])⟩
      · exact Or.inr ⟨true, by rw [h₄, hR, Fin.val_eq_zero kR, add_zero]; rfl,
          fun u => by rw [he₄, heR, eval_line]; rfl⟩
    · exact Or.inl ⟨_, _, _, (htS l).shift hk he (fun u hu => by
        have hb := interval_position_bounds hSt huj.le zero_le_one l hu
        simp only [φ, not_le.mpr ((hiGap.trans_le hspan).trans (hjGap.trans_le hb.1)),
          not_le.mpr (hjGap.trans_le hb.1), ↓reduceIte])⟩
  have htrace_of_not_mem (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ B) :
      ∃ (l : Fin p.segments) (α β : ℝ), Traces q p k l α β B (Metric.sphere z ρ) φ := by
    rcases hview k with h | ⟨tag, _, hc⟩
    · exact h
    · exact (hw (hNew (hc u ▸ hchord_mem tag hu))).elim
  have hnondeg (hp : ∀ k : Fin p.segments, p.point k.castSucc ≠ p.point k.succ)
      (k : Fin q.segments) : q.point k.castSucc ≠ q.point k.succ := fun he => by
    replace he : q.eval k 0 = q.eval k 1 := by
      simpa only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using he
    rcases hview k with ⟨l, _, _, ht⟩ | ⟨tag, _, hce⟩
    · exact zero_ne_one (AffineMap.lineMap_injective ℝ ht.ne
        (AffineMap.lineMap_injective ℝ (hp l) (by rwa [ht.eval_eq, ht.eval_eq] at he)))
    · rw [hce, hce, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at he
      cases tag; exacts [hport_ne ha hc he, hport_ne hb hd he]
  let through (P : Route) (w : ℂ) :=
    {k : Fin P.segments // w ∈ openSegment ℝ (P.point k.castSucc) (P.point k.succ)}
  have hexterior_open (w : ℂ) (hw : w ∉ B) :
      ∃ f : through q w ↪ through p w, ∀ k,
        affineSpan ℝ ({q.point k.val.castSucc, q.point k.val.succ} : Set ℂ) =
          affineSpan ℝ ({p.point (f k).val.castSucc, p.point (f k).val.succ} : Set ℂ) := by
    have ht (k : through q w) : ∃ (l : through p w) (α β u : ℝ), u ∈ Set.Ioo 0 1 ∧
        q.eval k.val u = w ∧ Traces q p k.val l.val α β B (Metric.sphere z ρ) φ := by
      obtain ⟨u, hu, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset k.property
      change q.eval k.val u = w at he
      obtain ⟨l, α, β, ht⟩ := htrace_of_not_mem k.val (Set.Ioo_subset_Icc_self hu) (he.symm ▸ hw)
      refine ⟨⟨l, ?_⟩, α, β, u, hu, he, ht⟩
      rw [← he, ht.eval_eq]
      exact lineMap_mem_openSegment ℝ _ _ (ht.lineMap_mem_Ioo hu)
    choose f α β u hu he ht using ht
    refine ⟨⟨f, fun k k' hkk => ?_⟩, fun k => (ht k).affineSpan_eq⟩
    have hl : (f k).val = (f k').val := congrArg Subtype.val hkk
    -- Find a common source time of the two segments, then compare their positions in `q`.
    obtain ⟨x, x', hx, hx', hxx⟩ : ∃ x x' : ℝ, x ∈ Set.Ioo 0 1 ∧ x' ∈ Set.Ioo 0 1 ∧
        AffineMap.lineMap (α k) (β k) x = AffineMap.lineMap (α k') (β k') x' := by
      by_cases hcut : (f k).val = i ∨ (f k).val = j
      · have hz : z ∈ openSegment ℝ (p.point (f k).val.castSucc) (p.point (f k).val.succ) := by
          rcases hcut with h | h <;> rwa [h]
        have hinj : Function.Injective (p.eval (f k).val) :=
          AffineMap.lineMap_injective ℝ fun h => hends (f k).val.succ
            ((by simpa only [h, openSegment_same, Set.mem_singleton_iff] using hz : z = _) ▸
              Metric.mem_closedBall_self hρ.le)
        refine ⟨u k, u k', hu k, hu k', hinj ?_⟩
        rw [← (ht k).eval_eq, hl]
        exact (he k).trans ((he k').symm.trans ((ht k').eval_eq _))
      · have hC (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : p.eval (f k).val y ∉ Metric.sphere z ρ :=
          fun hs => (hmemB (Set.Ioo_subset_Icc_self hy) (Metric.sphere_subset_closedBall hs)).elim
            (fun h => hcut (Or.inl h.1)) (fun h => hcut (Or.inr h.1))
        have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
        exact ⟨_, _, hhalf, hhalf, by
          rw [(ht k).lineMap_half hC, (ht k').lineMap_half (by rwa [← hl])]⟩
    exact Subtype.ext (eq_of_position_eq_of_mem_Ioo (Set.Ioo_subset_Icc_self hx) hx' (by
      rw [(ht k).pos_eq x (Set.Ioo_subset_Icc_self hx),
        (ht k').pos_eq x' (Set.Ioo_subset_Icc_self hx'), hl, hxx])).1
  have hExterior (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ B) :
      ∃ (r : Fin p.segments) (v : ℝ), v ∈ Set.Icc 0 1 ∧ p.eval r v = q.eval k u ∧
        (u ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1) ∧ q.position k u = φ (p.position r v) := by
    obtain ⟨l, α, β, ht⟩ := htrace_of_not_mem k hu hw
    exact ⟨l, _, ht.lineMap_mem_Icc hu, (ht.eval_eq u).symm,
      ⟨ht.lineMap_mem_Ioo, fun hv => by_contra fun hend =>
        hw (ht.eval_eq u ▸ Metric.sphere_subset_closedBall
          (ht.eval_mem_of_not_mem_Ioo hu hend hv))⟩,
      ht.pos_eq u hu⟩
  have hExteriorContact (k l : Fin q.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1)
      (ht : t ∈ Set.Icc 0 1) (hw : q.eval k s ∉ B) (he : q.eval k s = q.eval l t)
      (hpos : q.position k s ≠ q.position l t) :
      ∃ (a b : Fin p.segments) (u v : ℝ), u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
        p.eval a u = q.eval k s ∧ p.eval b v = q.eval l t ∧ p.position a u ≠ p.position b v ∧
        (s ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1) ∧ (t ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1) := by
    obtain ⟨a, u, hu, ha, hia, hLiftA⟩ := hExterior k hs hw
    obtain ⟨b, v, hv, hb, hib, hLiftB⟩ := hExterior l ht (he ▸ hw)
    exact ⟨a, b, u, v, hu, hv, ha, hb, fun heq => hpos (by rw [hLiftA, hLiftB, heq]), hia, hib⟩
  -- The four cut points map under `φ` to the four chord ends of `q`.
  have hcutA : φ (p.position i li) = (coff false : ℝ) + 0 := by
    simp only [φ, coff, Bool.false_eq_true, ↓reduceIte, le_rfl, hfA₁, add_zero]
  have hcutMi : φ (p.position i ui) = (coff true : ℝ) + 0 := by
    simp only [φ, coff, ↓reduceIte, not_le.mpr hiGap, hspan, hfM₀, sub_zero, add_zero, q₂,
      segments_concat, reverse, segments, Nat.cast_add]
  have hcutMj : φ (p.position j lj) = (coff false : ℝ) + 1 := by
    simp only [φ, coff, Bool.false_eq_true, ↓reduceIte, not_le.mpr (hiGap.trans_le hspan), le_rfl,
      hfM₁, sub_self, add_zero, q₁, segments_concat, L, line, segments, Nat.cast_add, zero_add,
      Nat.cast_one]
  have hcutS : φ (p.position j uj) = (coff true : ℝ) + 1 := by
    simp only [φ, coff, ↓reduceIte, not_le.mpr ((hiGap.trans_le hspan).trans hjGap),
      not_le.mpr hjGap, hfS₀, add_zero, q₃, segments_concat, R, line, segments, Nat.cast_add,
      zero_add, Nat.cast_one]
  have hcontact (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∈ B) :
      ∃ (tag : Bool) (v : ℝ), v ∈ Set.Icc 0 1 ∧
        q.eval k u = AffineMap.lineMap (cs tag) (ce tag) v ∧
        q.position k u = (coff tag : ℝ) + v := by
    rcases hview k with ⟨l, α, β, ht⟩ | ⟨tag, hk, he⟩
    · -- A retained segment meets the disk only at an end, which is a cut point.
      rw [ht.eval_eq] at hw ⊢
      have hpos := ht.pos_eq u hu
      have hvI : AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 := by
        by_contra hv
        obtain ⟨m, hm, -⟩ := exists_point_at_end_parameter l (ht.lineMap_mem_Icc hu) hv
        exact hends m (hm ▸ hw)
      have hs := ht.eval_mem_of_not_mem_Ioo hu (fun h => ht.interior u h hw) hvI
      have h₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have h₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      rcases hmemB (ht.lineMap_mem_Icc hu) hw with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases (hiSphere _).mp hs with h | h <;> rw [h] at hpos ⊢
        exacts [⟨false, 0, h₀, (AffineMap.lineMap_apply_zero _ _).symm, hpos.trans hcutA⟩,
          ⟨true, 0, h₀, (AffineMap.lineMap_apply_zero _ _).symm, hpos.trans hcutMi⟩]
      · rcases (hjSphere _).mp hs with h | h <;> rw [h] at hpos ⊢
        exacts [⟨false, 1, h₁, (AffineMap.lineMap_apply_one _ _).symm, hpos.trans hcutMj⟩,
          ⟨true, 1, h₁, (AffineMap.lineMap_apply_one _ _).symm, hpos.trans hcutS⟩]
    · exact ⟨tag, u, hu, he u, by simp only [position, hk]⟩
  have hpositions (k l : Fin q.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1)
      (ht : t ∈ Set.Icc 0 1) (hw : q.eval k s ∈ B) (he : q.eval k s = q.eval l t) :
      q.position k s = q.position l t := by
    obtain ⟨tk, x, hx, hx₁, hx₂⟩ := hcontact k hs hw
    obtain ⟨tl, y, hy, hy₁, hy₂⟩ := hcontact l ht (he ▸ hw)
    rw [hx₁, hy₁] at he
    cases tk <;> cases tl
    · rw [hx₂, hy₂, AffineMap.lineMap_injective ℝ (hport_ne ha hc) he]
    · exact (Set.disjoint_left.mp hdisjoint (lineMap_mem_segment ℝ _ _ hx)
        (he ▸ lineMap_mem_segment ℝ _ _ hy)).elim
    · exact (Set.disjoint_left.mp hdisjoint (lineMap_mem_segment ℝ _ _ hy)
        (he.symm ▸ lineMap_mem_segment ℝ _ _ hx)).elim
    · rw [hx₂, hy₂, AffineMap.lineMap_injective ℝ (hport_ne hb hd) he]
  have hCross : openSegmentCrossings (fun k : Fin q.segments => q.point k.castSucc)
      (fun k => q.point k.succ) ⊆ openSegmentCrossings
        (fun k : Fin p.segments => p.point k.castSucc) (fun k => p.point k.succ) \ B := by
    rintro w ⟨k, l, hkl, hk, hl⟩
    have hw : w ∉ B := fun hw => by
      obtain ⟨u, hu, hku⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hk
      obtain ⟨v, hv, hlv⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hl
      exact hkl (eq_of_position_eq_of_mem_Ioo (Set.Ioo_subset_Icc_self hu) hv
        (hpositions k l (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hv)
          (by simpa only [eval, hku] using hw) (hku.trans hlv.symm))).1
    obtain ⟨f, _⟩ := hexterior_open w hw
    exact ⟨⟨(f ⟨k, hk⟩).val, (f ⟨l, hl⟩).val,
      fun h => hkl (congrArg Subtype.val (f.injective (Subtype.ext h))),
      (f ⟨k, hk⟩).property, (f ⟨l, hl⟩).property⟩, hw⟩
  have hPoints (hp : Function.Injective p.point) : Function.Injective q.point := fun a b he =>
    by_contra fun hab => by
      obtain ⟨k, s, hs, hsb, hqa, hsa⟩ := exists_parameter_at_point q a
      obtain ⟨l, t, ht, htb, hqb, htbPos⟩ := exists_parameter_at_point q b
      have hqt := hqa.trans (he.trans hqb.symm)
      have hpos : q.position k s ≠ q.position l t :=
        hsa ▸ htbPos ▸ fun h => hab (Fin.ext (mod_cast h))
      obtain ⟨i', j', u, v, hu, hv, hi, hj, hne, hsU, htV⟩ :=
        hExteriorContact k l hs ht (fun h => hpos (hpositions k l hs ht h hqt)) hqt hpos
      obtain ⟨a', hpa, huPos⟩ := exists_point_at_end_parameter i' hu (hsb ∘ hsU.mpr)
      obtain ⟨b', hpb, hvPos⟩ := exists_point_at_end_parameter j' hv (htb ∘ htV.mpr)
      exact hne (by
        rw [huPos, hvPos, hp (hpa.symm.trans (hi.trans (hqt.trans (hj.symm.trans hpb))))])
  have hAvoid (hp : ∀ (a : Fin (p.segments + 1)) (k : Fin p.segments),
      p.point a ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ))
      (a : Fin (q.segments + 1)) (l : Fin q.segments) :
      q.point a ∉ openSegment ℝ (q.point l.castSucc) (q.point l.succ) := fun he => by
    obtain ⟨t, ht, hqb⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset he
    obtain ⟨k, s, hs, hsb, hqa, _⟩ := exists_parameter_at_point q a
    have hqt : q.eval k s = q.eval l t := hqa.trans hqb.symm
    have hpos : q.position k s ≠ q.position l t :=
      fun h => hsb ((eq_of_position_eq_of_mem_Ioo hs ht h).2 ▸ ht)
    have ht' := Set.Ioo_subset_Icc_self ht
    obtain ⟨i', j', u, v, hu, _, hi, hj, _, hsU, htV⟩ :=
      hExteriorContact k l hs ht' (fun h => hpos (hpositions k l hs ht' h hqt)) hqt hpos
    obtain ⟨a', hpa, _⟩ := exists_point_at_end_parameter i' hu (hsb ∘ hsU.mpr)
    exact hp a' j' ((hpa.symm.trans (hi.trans (hqt.trans hj.symm))) ▸
      lineMap_mem_openSegment ℝ _ _ (htV.mp ht))
  have hDisk : q.support ∩ B = N := Set.Subset.antisymm
    (fun w ⟨hw, hdisk⟩ => by
      obtain ⟨k, u, hu, rfl⟩ := (q.mem_support_iff w).mp hw
      obtain ⟨tag, v, hv, he, _⟩ := hcontact k hu hdisk
      exact he.symm ▸ hchord_mem tag hv)
    fun _ hw => ⟨hq.symm ▸ Or.inr hw, hNew hw⟩
  have hNoCenter : z ∉ q.support := fun hz =>
    hcenter (hDisk ▸ ⟨hz, Metric.mem_closedBall_self (x := z) hρ.le⟩)
  refine ⟨q, hstart, hfinish, hNoCenter, ?_, ?_, ?_, hCross, hpositions, hExteriorContact, hnondeg,
    fun k _ hu hw => let ⟨r, v, hv, he, hioo, _⟩ := hExterior k hu hw; ⟨r, v, hv, he, hioo⟩,
    hPoints, hAvoid, hexterior_open, li, ui, lj, uj,
    hli, hi₀, hui, hlj, hj₀, huj, ha, hb, hc, hd, hDisk, hdisjoint⟩
  · ext w
    refine ⟨fun ⟨hw, hout⟩ => ⟨?_, hout⟩, fun ⟨hw, hout⟩ => ⟨hq ▸ Or.inl (cover ⟨hw, hout⟩), hout⟩⟩
    obtain ⟨k, u, hu, rfl⟩ := (q.mem_support_iff w).mp hw
    obtain ⟨r, v, hv, he, _⟩ := hExterior k hu hout
    exact he ▸ p.at_mem_support r hv
  · intro r hr
    have hL : Disjoint L.support r.support := hr.mono_left (support_line a c ▸ hsegB ha hc)
    have hR : Disjoint R.support r.support := hr.mono_left (support_line b d ▸ hsegB hb hd)
    simpa only [q, q₃, q₂, q₁, intersectionParity_concat_left _ _ _ hjoinS,
      intersectionParity_concat_left _ _ _ hjoinR, intersectionParity_concat_left _ _ _ hjoinM,
      intersectionParity_concat_left _ _ _ hjoinL, intersectionParity_reverse_left,
      intersectionParity_eq_false_of_disjoint hL, intersectionParity_eq_false_of_disjoint hR,
      ← Bool.zero_eq_false, add_zero, intersectionParity_of_interval hAt,
      intersectionParity_of_interval hMt, intersectionParity_of_interval hSt] using
      intervalParity_splice p hij r hli hi₀ hui hlj hj₀ huj
        (hr.mono_left (hsegB ha hb)) (hr.mono_left (hsegB hc hd))
  · rintro (_ | _) <;>
      simp only [q, q₃, q₂, q₁, germ_concat _ _ hjoinS, germ_concat _ _ hjoinR,
        germ_concat _ _ hjoinM, germ_concat _ _ hjoinL, Bool.false_eq_true, ↓reduceIte]
    exacts [germ_of_interval (Fin.zero_le i) hAt false rfl rfl,
      germ_of_interval (Fin.le_last j) hSt true rfl rfl]

end Cslib.Polygonal.Route
