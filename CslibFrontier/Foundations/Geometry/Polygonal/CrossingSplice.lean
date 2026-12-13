/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Germs
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Foundations.Geometry.FiniteLineAvoidance
import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitRestriction
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Card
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

Cut out each self-crossing in a disk avoiding a prescribed closed set. Reversing the
intervening portion joins the two chords into a single route. The set of crossing points
strictly shrinks, while traversal on the protected set retains its parity and contact data.
-/

public section

namespace Cslib.Polygonal.Route

private theorem intersectionParity_eq_sum_lines (p r : Route) :
    p.intersectionParity r = ∑ k : Fin p.segments,
      (line (p.eval k 0) (p.eval k 1)).intersectionParity r := by
  classical
  simp only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  unfold intersectionParity
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = ∑ _ : Fin 1, _
  rw [Fin.sum_univ_one]
  rfl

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
      p.eval k u = p.point a ∧ p.position k u = (a.val : ℝ) :=
  Fin.lastCases
    ⟨Fin.last p.bends, 1, ⟨zero_le_one, le_rfl⟩, fun h => lt_irrefl _ h.2,
      by simp only [eval, AffineMap.lineMap_apply_one, Fin.succ_last],
      by simp only [position, Fin.val_last, segments, Nat.cast_add, Nat.cast_one]⟩
    (fun k => ⟨k, 0, ⟨le_rfl, zero_le_one⟩, fun h => lt_irrefl _ h.1,
      AffineMap.lineMap_apply_zero _ _, add_zero _⟩) a

private theorem interval_position_bounds {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (hs : s ≤ 1)
    (ht : 0 ≤ t) (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.position (e k).val (intervalTime s t e k u) ∈
      Set.Icc (p.position i s) (p.position j t) := by
  obtain ⟨hlo, hlt, hhi, -⟩ := hspec k
  have hv : intervalTime s t e k u ∈ Set.Icc _ _ :=
    segment_eq_Icc hlt.le ▸ lineMap_mem_segment ℝ _ _ hu
  have hle {a b : Fin p.segments} {x y : ℝ} (hab : a ≤ b) (hx : x ≤ 1) (hy : 0 ≤ y)
      (heq : a = b → x ≤ y) : p.position a x ≤ p.position b y :=
    (eq_or_lt_of_le hab).elim (fun h => h ▸ add_le_add_right (heq h) _) fun hlt =>
      (add_le_add_right hx _).trans
        ((mod_cast hlt : (a.val : ℝ) + 1 ≤ b.val).trans (le_add_of_nonneg_right hy))
  exact ⟨hle (e k).property.1 hs (hlo.trans hv.1)
      (fun h => by simpa only [← h, ↓reduceIte] using hv.1),
    hle (e k).property.2 (hv.2.trans hhi) ht
      (fun h => by simpa only [h, ↓reduceIte] using hv.2)⟩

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
      simp only [position, hm, Nat.cast_add, add_assoc] }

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

/-- If segment `l`'s endpoints avoid `B`, a traced segment meets `B` only at a cut point in `C`. -/
private theorem eval_mem_C_of_mem_B (h : Traces q p k l α β B C φ)
    (h₀ : p.point l.castSucc ∉ B) (h₁ : p.point l.succ ∉ B) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hw : q.eval k u ∈ B) : p.eval l (AffineMap.lineMap α β u) ∈ C :=
  h.eval_mem_of_not_mem_Ioo hu (fun hi => h.interior u hi (h.eval_eq u ▸ hw)) <| by_contra fun hv =>
    have hw' := h.eval_eq u ▸ hw
    ((Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨h.lineMap_mem_Icc hu, hv⟩).elim
      (fun h0 => h₀ (by rwa [h0, eval, AffineMap.lineMap_apply_zero] at hw'))
      (fun h1 => h₁ (by rwa [h1, eval, AffineMap.lineMap_apply_one] at hw'))

/-- Outside `C`, a traced parameter is interior iff its source parameter is interior. -/
private theorem mem_Ioo_iff_of_not_mem (h : Traces q p k l α β B C φ)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ C) :
    u ∈ Set.Ioo 0 1 ↔ AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.lineMap_mem_Ioo, fun hv => by_contra fun hend =>
    hw (h.eval_eq u ▸ h.eval_mem_of_not_mem_Ioo hu hend hv)⟩

/-- Without points of `C` inside segment `l`, the traced times are `0` and `1` in some order. -/
private theorem lineMap_half (h : Traces q p k l α β B C φ)
    (hC : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval l x ∉ C) :
    AffineMap.lineMap α β (1 / 2 : ℝ) = 1 / 2 := by
  have hend {x : ℝ} (hx : x = α ∨ x = β) (hm : x ∈ Set.Icc (0 : ℝ) 1) : x = 0 ∨ x = 1 :=
    (Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨hm, fun hx' => hC x hx' (h.ends x hx hx')⟩
  rcases hend (Or.inl rfl) h.left_mem with rfl | rfl <;>
    rcases hend (Or.inr rfl) h.right_mem with rfl | rfl <;>
    first | exact (h.ne rfl).elim | norm_num [AffineMap.lineMap_apply_ring']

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
    (hpos : ∀ {u}, u ∈ Set.Icc (0 : ℝ) 1 →
      q.position k u = φ (p.position (e k).val (intervalTime s t e k u)))
    (hin : ∀ v ∈ Set.Ioo (if (e k).val = i then s else 0) (if (e k).val = j then t else 1),
      v ∈ Set.Icc 0 1 → p.eval (e k).val v ∉ B)
    (hs : s ∈ Set.Ioo 0 1 → p.eval i s ∈ C) (ht : t ∈ Set.Ioo 0 1 → p.eval j t ∈ C) :
    Traces q p k (e k).val (if (e k).val = i then s else 0) (if (e k).val = j then t else 1)
      B C φ := by
  obtain ⟨hlo, hlt, hhi, he⟩ := hspec k
  refine ⟨hlt.ne, ⟨hlo, hlt.le.trans hhi⟩, ⟨hlo.trans hlt.le, hhi⟩, he,
    fun _ => hpos, fun u hu => ?_, ?_⟩
  · have hv : AffineMap.lineMap _ _ u ∈ Set.Ioo _ _ :=
      openSegment_eq_Ioo hlt ▸ lineMap_mem_openSegment ℝ _ _ hu
    exact hin _ hv ⟨hlo.trans hv.1.le, hv.2.le.trans hhi⟩
  · rintro x (rfl | rfl) hx <;> split_ifs at hx ⊢ with h
    exacts [h.symm ▸ hs hx, (hx.1.ne rfl).elim, h.symm ▸ ht hx, (hx.2.ne rfl).elim]

end Traces

/-- A route `q` traced back to `p` outside `B` under a common position map `φ` (with cut ends in
`C ⊆ B`) preserves contacts on `Bᶜ`, given exterior cover and parity. -/
private theorem PreservesContactsOn.of_traces {p q : Route} {B C : Set ℂ} {φ : ℝ → ℝ} (hCB : C ⊆ B)
    (htrace : ∀ (k : Fin q.segments) {u : ℝ}, u ∈ Set.Icc 0 1 → q.eval k u ∉ B →
      ∃ (l : Fin p.segments) (α β : ℝ), Traces q p k l α β B C φ)
    (hcover : p.support \ B ⊆ q.support)
    (hparity : ∀ r : Route, r.support ⊆ Bᶜ → q.intersectionParity r = p.intersectionParity r) :
    PreservesContactsOn p q Bᶜ where
  support_eq := Set.ext fun w =>
    ⟨fun ⟨hw, hout⟩ =>
      let ⟨k, u, hu, hku⟩ := (q.mem_support_iff w).mp hw
      let ⟨l, _, _, ht⟩ := htrace k hu (hku.symm ▸ hout)
      ⟨hku ▸ ht.eval_eq u ▸ p.at_mem_support l (ht.lineMap_mem_Icc hu), hout⟩,
    fun ⟨hw, hout⟩ => ⟨hcover ⟨hw, hout⟩, hout⟩⟩
  parity_eq := hparity
  visits k _ hu hw :=
    let ⟨l, _, _, ht⟩ := htrace k hu hw
    ⟨l, _, ht.lineMap_mem_Icc hu, (ht.eval_eq _).symm,
      ht.mem_Ioo_iff_of_not_mem hu (fun hc => hw (hCB hc))⟩
  open_segments w hw := by
    have hseg (k : q.OpenSegmentsThrough w) : ∃ (l : p.OpenSegmentsThrough w) (α β u : ℝ),
        u ∈ Set.Ioo 0 1 ∧ q.eval k.val u = w ∧ Traces q p k.val l.val α β B C φ := by
      obtain ⟨u, hu, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset k.property
      change q.eval k.val u = w at he
      obtain ⟨l, α, β, ht⟩ := htrace k.val (Set.Ioo_subset_Icc_self hu) (he.symm ▸ hw)
      exact ⟨⟨l, Set.mem_of_eq_of_mem (he.symm.trans (ht.eval_eq u))
        (lineMap_mem_openSegment ℝ _ _ (ht.lineMap_mem_Ioo hu))⟩, α, β, u, hu, he, ht⟩
    choose f α β u hu he ht using hseg
    refine ⟨⟨f, fun k k' hkk => ?_⟩, fun k => (ht k).affineSpan_eq⟩
    have hl : (f k).val = (f k').val := congrArg Subtype.val hkk
    obtain ⟨x, x', hx, hx', hxx⟩ : ∃ x x' : ℝ, x ∈ Set.Ioo 0 1 ∧ x' ∈ Set.Ioo 0 1 ∧
        AffineMap.lineMap (α k) (β k) x = AffineMap.lineMap (α k') (β k') x' :=
      if hsame : p.point (f k).val.castSucc = p.point (f k).val.succ then
        have hconst (y : ℝ) : p.eval (f k).val y = p.point (f k).val.succ := by
          rw [eval, hsame, AffineMap.lineMap_same_apply]
        have hC (y : ℝ) (_ : y ∈ Set.Ioo 0 1) : p.eval (f k).val y ∉ C := fun hs =>
          hw ((hconst _ ▸ ((ht k).eval_eq (u k)).symm.trans (he k)) ▸ hconst y ▸ hCB hs)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
          ((ht k).lineMap_half hC).trans ((ht k').lineMap_half (hl ▸ hC)).symm⟩
      else
        ⟨u k, u k', hu k, hu k', AffineMap.lineMap_injective ℝ hsame
          (((ht k).eval_eq _).symm.trans <| (he k).trans <|
            (he k').symm.trans (hl ▸ (ht k').eval_eq _))⟩
    exact Subtype.ext (index_time_eq_of_position_eq_of_mem_Ioo (Set.Ioo_subset_Icc_self hx) hx'
      (by rw [(ht k).pos_eq x (Set.Ioo_subset_Icc_self hx),
        (ht k').pos_eq x' (Set.Ioo_subset_Icc_self hx'), hl, hxx])).1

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
      q.position k u = f (p.position (e k).val (intervalTime s t e k u)) :=
    have h : ∃ y, R (p.position (e k).val (intervalTime s t e k u)) y := ⟨_, k, u, hu, rfl, rfl⟩
    let ⟨l, v, hv, hx, hy⟩ := h.choose_spec
    (hpos k l hu hv hx.symm).trans (hy.trans (dite_eq_left h).symm)
  refine ⟨q, e, f, hstart, hfinish, hspec, hf, ?_, ?_⟩
  · simpa only [intervalTime, interval_first hij e, ↓reduceIte, AffineMap.lineMap_apply_zero,
      position, Fin.val_zero, Nat.cast_zero, add_zero] using (hf 0 ⟨le_rfl, zero_le_one⟩).symm
  · simpa only [intervalTime, interval_last hij e, ↓reduceIte, AffineMap.lineMap_apply_one,
      position, Fin.val_last, segments, Nat.cast_add, Nat.cast_one] using
      (hf (Fin.last q.bends) ⟨zero_le_one, le_rfl⟩).symm

private theorem intersectionParity_of_interval {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (r : Route) :
    q.intersectionParity r = intervalParity p i j s t r := by
  classical
  rw [intersectionParity_eq_sum_lines, intervalParity, ← Finset.sum_filter,
    Finset.sum_subtype (p := (· ∈ Set.Icc i j)) (Finset.univ.filter (· ∈ Set.Icc i j))
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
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
      AffineMap.lineMap_apply_ring'] at ht ⊢ <;> rw [ht] <;> ring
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
  · simp only [hki.le, hki.ne, hki.not_ge, (hki.trans hij).not_ge, false_and, ↓reduceIte, add_zero]
  · simpa only [le_rfl, hij.le, hij.not_ge, hij.ne, and_self, true_and, ↓reduceIte,
      and_false, add_zero, eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      using (intersectionParity_line_split_of_disjoint hli hi hui hcuti).symm
  · rcases lt_trichotomy k j with hkj | rfl | hjk
    · simp only [hik.le, hik.ne', hik.not_ge, hkj.le, hkj.ne, hkj.not_ge, and_self, ↓reduceIte,
        zero_add, add_zero]
    · simpa only [le_rfl, hij.le, hij.not_ge, hij.ne', and_self, and_true, ↓reduceIte,
        zero_add, eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        using (intersectionParity_line_split_of_disjoint hlj hj huj hcutj).symm
    · simp only [hjk.le, hjk.ne', hjk.not_ge, (hij.trans hjk).not_ge, and_false, ↓reduceIte,
        zero_add]

/-- The geometry of a route obtained by splicing the isolated crossing of segments `i` and `j`
inside the closed disk of center `z` and radius `ρ`. -/
structure IsCrossingSplice (p q : Route) (i j : Fin p.segments) (z : ℂ) (ρ : ℝ) : Prop where
  /-- Splicing keeps the initial endpoint. -/
  start_eq : q.start = p.start
  /-- Splicing keeps the terminal endpoint. -/
  finish_eq : q.finish = p.finish
  /-- The replacement avoids the crossing center. -/
  center_not_mem : z ∉ q.support
  /-- The splice preserves the source route's contact data outside the closed disk. -/
  exterior : PreservesContactsOn p q (Metric.closedBall z ρ)ᶜ
  /-- Both outgoing germs retain their directions. -/
  germs : ∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b
  /-- Equal evaluations inside the closed disk have the same route position. -/
  position_eq_inside : ∀ (k l : Fin q.segments) {s t : ℝ}, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    q.eval k s ∈ Metric.closedBall z ρ → q.eval k s = q.eval l t → q.position k s = q.position l t
  /-- Two visits to the same point at distinct positions lift to distinct source positions,
  retaining each visit's endpoint or interior status. -/
  lift_distinct_positions : ∀ (k l : Fin q.segments) {s t : ℝ}, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    q.eval k s = q.eval l t → q.position k s ≠ q.position l t →
    ∃ (a b : Fin p.segments) (u v : ℝ), u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
      p.eval a u = q.eval k s ∧ p.eval b v = q.eval l t ∧ p.position a u ≠ p.position b v ∧
      (s ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1) ∧ (t ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1)
  /-- Nondegenerate source segments give nondegenerate spliced segments. -/
  nondegenerate : (∀ k : Fin p.segments, p.point k.castSucc ≠ p.point k.succ) →
    ∀ k : Fin q.segments, q.point k.castSucc ≠ q.point k.succ
  /-- The support in the closed disk consists of the two disjoint chords joining the cuts. -/
  disk_chords : ∃ li ui lj uj : ℝ, 0 < li ∧ li < ui ∧ ui < 1 ∧ 0 < lj ∧ lj < uj ∧ uj < 1 ∧
    p.eval i li ∈ Metric.sphere z ρ ∧ p.eval i ui ∈ Metric.sphere z ρ ∧
    p.eval j lj ∈ Metric.sphere z ρ ∧ p.eval j uj ∈ Metric.sphere z ρ ∧
    q.support ∩ Metric.closedBall z ρ =
      segment ℝ (p.eval i li) (p.eval j lj) ∪ segment ℝ (p.eval i ui) (p.eval j uj) ∧
    Disjoint (segment ℝ (p.eval i li) (p.eval j lj)) (segment ℝ (p.eval i ui) (p.eval j uj))

namespace IsCrossingSplice

variable {p q : Route} {i j : Fin p.segments} {z : ℂ} {ρ : ℝ}

/-- Every crossing of the replacement is a source crossing outside the disk. -/
theorem crossings_subset (h : IsCrossingSplice p q i j z ρ) :
    openSegmentCrossings (fun k : Fin q.segments => q.point k.castSucc) (fun k => q.point k.succ) ⊆
      openSegmentCrossings (fun k : Fin p.segments => p.point k.castSucc)
        (fun k => p.point k.succ) \ Metric.closedBall z ρ := by
  rintro w ⟨k, l, hkl, hk, hl⟩
  have hw : w ∉ Metric.closedBall z ρ := fun hw => by
    obtain ⟨u, hu, hku⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hk
    obtain ⟨v, hv, hlv⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hl
    exact hkl (index_time_eq_of_position_eq_of_mem_Ioo (Set.Ioo_subset_Icc_self hu) hv
      (h.position_eq_inside k l (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hv)
        (by simpa only [eval, hku] using hw) (hku.trans hlv.symm))).1
  obtain ⟨f, _⟩ := h.exterior.open_segments w hw
  exact ⟨⟨(f ⟨k, hk⟩).val, (f ⟨l, hl⟩).val,
    fun h => hkl (congrArg Subtype.val (f.injective (Subtype.ext h))),
    (f ⟨k, hk⟩).property, (f ⟨l, hl⟩).property⟩, hw⟩

/-- Distinct listed points remain distinct. -/
theorem points_injective (h : IsCrossingSplice p q i j z ρ) (hp : Function.Injective p.point) :
    Function.Injective q.point := by
  intro a b he
  by_contra hab
  obtain ⟨k, s, hs, hsb, hqa, hsa⟩ := exists_parameter_at_point q a
  obtain ⟨l, t, ht, htb, hqb, htbPos⟩ := exists_parameter_at_point q b
  have hqt := hqa.trans (he.trans hqb.symm)
  have hpos : q.position k s ≠ q.position l t :=
    hsa ▸ htbPos ▸ fun h => hab (Fin.ext (mod_cast h))
  obtain ⟨i', j', u, v, hu, hv, hi, hj, hne, hsU, htV⟩ :=
    h.lift_distinct_positions k l hs ht hqt hpos
  obtain ⟨a', hpa, huPos⟩ := exists_point_at_end_parameter i' hu (hsb ∘ hsU.mpr)
  obtain ⟨b', hpb, hvPos⟩ := exists_point_at_end_parameter j' hv (htb ∘ htV.mpr)
  exact hne (by
    rw [huPos, hvPos, hp (hpa.symm.trans (hi.trans (hqt.trans (hj.symm.trans hpb))))])

/-- Listed points still avoid every open segment if they do so in the source. -/
theorem points_avoid_open (h : IsCrossingSplice p q i j z ρ)
    (hp : ∀ (a : Fin (p.segments + 1)) (k : Fin p.segments),
      p.point a ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ))
    (a : Fin (q.segments + 1)) (l : Fin q.segments) :
    q.point a ∉ openSegment ℝ (q.point l.castSucc) (q.point l.succ) := by
  intro he
  obtain ⟨t, ht, hqb⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset he
  obtain ⟨k, s, hs, hsb, hqa, _⟩ := exists_parameter_at_point q a
  have hqt : q.eval k s = q.eval l t := hqa.trans hqb.symm
  have hpos : q.position k s ≠ q.position l t :=
    fun h => hsb ((index_time_eq_of_position_eq_of_mem_Ioo hs ht h).2 ▸ ht)
  obtain ⟨i', j', u, v, hu, _, hi, hj, _, hsU, htV⟩ :=
    h.lift_distinct_positions k l hs (Set.Ioo_subset_Icc_self ht) hqt hpos
  obtain ⟨a', hpa, _⟩ := exists_point_at_end_parameter i' hu (hsb ∘ hsU.mpr)
  exact hp a' j' ((hpa.symm.trans (hi.trans (hqt.trans hj.symm))) ▸
    lineMap_mem_openSegment ℝ _ _ (htV.mp ht))

end IsCrossingSplice

/-- Replace an isolated double crossing by two disjoint chords and reverse the intervening
subroute. The resulting `IsCrossingSplice` keeps the outer endpoints and germ directions,
preserves contacts outside the closed disk, and has unique route positions inside it. -/
theorem exists_splice_of_isolated_crossing (p : Route) (i j : Fin p.segments) (hij : i < j)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hzi : z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ))
    (hzj : z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ))
    (hpair : (segment ℝ (p.point i.castSucc) (p.point i.succ) ∩
      segment ℝ (p.point j.castSucc) (p.point j.succ)).Subsingleton)
    (hends : ∀ k, p.point k ∉ Metric.closedBall z ρ)
    (honly : ∀ k : Fin p.segments, k ≠ i → k ≠ j →
      Disjoint (segment ℝ (p.point k.castSucc) (p.point k.succ)) (Metric.closedBall z ρ)) :
    ∃ q : Route, IsCrossingSplice p q i j z ρ := by
  classical
  obtain ⟨li, ui, hli, hi₀, hui, hiBall, hiSphere, hiMid⟩ :=
    exists_closedBall_lineMap_cuts hρ hzi (hends i.castSucc) (hends i.succ)
  obtain ⟨lj, uj, hlj, hj₀, huj, hjBall, hjSphere, hjMid⟩ :=
    exists_closedBall_lineMap_cuts hρ hzj (hends j.castSucc) (hends j.succ)
  let B := Metric.closedBall z ρ
  let C := Metric.sphere z ρ
  have hCB : C ⊆ B := Metric.sphere_subset_closedBall
  let a := p.eval i li
  let b := p.eval i ui
  let c := p.eval j lj
  let d := p.eval j uj
  have ha : a ∈ C := (hiSphere li).mpr (Or.inl rfl)
  have hb : b ∈ C := (hiSphere ui).mpr (Or.inr rfl)
  have hc : c ∈ C := (hjSphere lj).mpr (Or.inl rfl)
  have hd : d ∈ C := (hjSphere uj).mpr (Or.inr rfl)
  have hsegB {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) : segment ℝ x y ⊆ B :=
    (convex_closedBall z ρ).segment_subset (hCB hx) (hCB hy)
  have hport_ne {u v : ℝ} (hu : p.eval i u ∈ C) (hv : p.eval j v ∈ C) :
      p.eval i u ≠ p.eval j v := fun h => by
    have he : p.eval i u = z := hpair
      ⟨lineMap_mem_segment ℝ _ _ (Set.Icc_subset_Icc hli.le hui.le ((hiBall u).mp (hCB hu))),
        Set.mem_of_eq_of_mem h
          (lineMap_mem_segment ℝ _ _ (Set.Icc_subset_Icc hlj.le huj.le ((hjBall v).mp (hCB hv))))⟩
      ⟨openSegment_subset_segment ℝ _ _ hzi, openSegment_subset_segment ℝ _ _ hzj⟩
    exact hρ.ne' ((Metric.mem_sphere.mp hu).symm.trans (he.symm ▸ dist_self z))
  have hdisjoint : Disjoint (segment ℝ a c) (segment ℝ b d) :=
    disjoint_segments_of_antipodal_pairs ha hc (hport_ne hb hc).symm hiMid hjMid
  obtain ⟨A, eA, fA, hA₀, hA₁, hAt, hfA, _, hfA₁⟩ :=
    exists_interval_piece p 0 i (Fin.zero_le i) ⟨le_rfl, zero_lt_one⟩
      ⟨hli, (hi₀.trans hui).le⟩ (fun _ => hli)
  obtain ⟨M, eM, fM, hM₀, hM₁, hMt, hfM, hfM₀, hfM₁⟩ :=
    exists_interval_piece p i j hij.le ⟨(hli.trans hi₀).le, hui⟩
      ⟨hlj, (hj₀.trans huj).le⟩ (fun h => (hij.ne h).elim)
  obtain ⟨S, eS, fS, hS₀, hS₁, hSt, hfS, hfS₀, _⟩ :=
    exists_interval_piece p j (Fin.last p.bends) (Fin.le_last j) ⟨(hlj.trans hj₀).le, huj⟩
      ⟨zero_lt_one, le_rfl⟩ (fun _ => huj)
  let L := line a c
  let R := line b d
  let q₁ := A.concat L
  let q₂ := q₁.concat M.reverse
  let q₃ := q₂.concat R
  let q := q₃.concat S
  have hjoinL : A.finish = L.start := hA₁
  have hjoinM : q₁.finish = M.reverse.start :=
    (finish_concat hjoinL).trans (hM₁.symm.trans (endpoint_reverse M false).symm)
  have hjoinR : q₂.finish = R.start :=
    (finish_concat hjoinM).trans ((endpoint_reverse M true).trans hM₀)
  have hjoinS : q₃.finish = S.start := (finish_concat hjoinR).trans hS₀.symm
  let N := segment ℝ a c ∪ segment ℝ b d
  let cs : Bool → ℂ := fun | false => a | true => b
  let ce : Bool → ℂ := fun | false => c | true => d
  let coff : Bool → ℕ := fun | false => A.segments | true => q₂.segments
  have hchord_injective : ∀ tag : Bool, Function.Injective (AffineMap.lineMap (cs tag) (ce tag))
    | false => AffineMap.lineMap_injective ℝ (hport_ne ha hc)
    | true => AffineMap.lineMap_injective ℝ (hport_ne hb hd)
  have hchord_mem {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
      ∀ tag : Bool, AffineMap.lineMap (cs tag) (ce tag) u ∈ N
    | false => Or.inl (lineMap_mem_segment ℝ a c hu)
    | true => Or.inr (lineMap_mem_segment ℝ b d hu)
  have hNew : N ⊆ B := Set.union_subset (hsegB ha hc) (hsegB hb hd)
  have hcenter : z ∉ N := by
    let f := AffineEquiv.pointReflection ℝ z
    have href : f '' segment ℝ a c = segment ℝ b d :=
      (image_segment ℝ f.toAffineMap a c).trans
        (congrArg₂ _ (midpoint_eq_iff.mp hiMid) (midpoint_eq_iff.mp hjMid))
    have hiff : z ∈ segment ℝ b d ↔ z ∈ segment ℝ a c := by
      simpa only [href, f, AffineEquiv.pointReflection_self] using
        f.injective.mem_set_image (a := z) (s := segment ℝ a c)
    exact fun h => Set.disjoint_left.mp hdisjoint (h.elim id hiff.mp) (h.elim hiff.mpr id)
  have hq : q.support = (A.support ∪ M.support ∪ S.support) ∪ N := by
    simp only [q, q₃, q₂, q₁, L, R, N, support_concat _ _ hjoinS, support_concat _ _ hjoinR,
      support_concat _ _ hjoinM, support_concat _ _ hjoinL, support_reverse, support_line]
    ac_rfl
  have hmemB {k : Fin p.segments} {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : p.eval k u ∈ B) :
      (k = i ∧ u ∈ Set.Icc li ui) ∨ (k = j ∧ u ∈ Set.Icc lj uj) :=
    if hi : k = i then Or.inl ⟨hi, (hiBall u).mp (hi ▸ hw)⟩
    else if hj : k = j then Or.inr ⟨hj, (hjBall u).mp (hj ▸ hw)⟩
    else (Set.disjoint_left.mp (honly k hi hj) (lineMap_mem_segment ℝ _ _ hu) hw).elim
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
  have hspan : p.position i ui ≤ p.position j lj :=
    (add_le_add_right hui.le _).trans
      ((mod_cast hij : (i.val : ℝ) + 1 ≤ j.val).trans (le_add_of_nonneg_right hlj.le))
  have hli_lt_lj : p.position i li < p.position j lj := hiGap.trans_le hspan
  -- Map retained source positions of `p` to their positions in `q`.
  let φ (x : ℝ) : ℝ :=
    if x ≤ p.position i li then fA x
    else if x ≤ p.position j lj then (q₁.segments : ℝ) + (M.segments - fM x)
    else (q₃.segments : ℝ) + fS x
  have htA (l : Fin A.segments) := Traces.of_interval (B := B) (C := C) hAt l (hfA l)
    (fun v hv hv₀ hw => (hmemB hv₀ hw).elim
      (fun ⟨h, hiu⟩ => not_lt_of_ge hiu.1 (by simpa only [h, ↓reduceIte] using hv.2))
      (fun ⟨h, _⟩ => hij.not_ge (h ▸ (eA l).property.2)))
    (fun h => (h.1.ne rfl).elim) (fun _ => ha)
  have htM (l : Fin M.segments) := Traces.of_interval (B := B) (C := C) hMt l (hfM l)
    (fun v hv hv₀ hw => (hmemB hv₀ hw).elim
      (fun ⟨h, hiu⟩ => not_lt_of_ge hiu.2 (by simpa only [h, ↓reduceIte] using hv.1))
      (fun ⟨h, hju⟩ => not_lt_of_ge hju.1 (by simpa only [h, ↓reduceIte] using hv.2)))
    (fun _ => hb) (fun _ => hc)
  have htS (l : Fin S.segments) := Traces.of_interval (B := B) (C := C) hSt l (hfS l)
    (fun v hv hv₀ hw => (hmemB hv₀ hw).elim
      (fun ⟨h, _⟩ => hij.not_ge (h ▸ (eS l).property.1))
      (fun ⟨h, hju⟩ => not_lt_of_ge hju.2 (by simpa only [h, ↓reduceIte] using hv.1)))
    (fun _ => hd) (fun h => (h.2.ne rfl).elim)
  -- Every segment of `q` traces a retained piece of `p` or lies on one of the two chords.
  have hview (k : Fin q.segments) :
      (∃ (l : Fin p.segments) (α β : ℝ), Traces q p k l α β B C φ) ∨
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
          · exact Or.inr ⟨false, by rw [h₄, h₃, h₂, hL, Fin.val_eq_zero kL, add_zero],
              fun u => by rw [he₄, he₃, he₂, heL, eval_line]⟩
        · exact Or.inl ⟨_, _, _, (htM l.rev).reverse.shift (off := q₁.segments) (by rw [h₄, h₃, hk])
            (fun u => by rw [he₄, he₃, he]) (fun u hu => by
              have hmb := interval_position_bounds hMt hui.le hlj.le l.rev (Set.Icc.one_sub_mem hu)
              rw [← AffineMap.lineMap_apply_one_sub]
              simp only [φ, not_le.mpr (hiGap.trans_le hmb.1), hmb.2, ↓reduceIte])⟩
      · exact Or.inr ⟨true, by rw [h₄, hR, Fin.val_eq_zero kR, add_zero],
          fun u => by rw [he₄, heR, eval_line]⟩
    · exact Or.inl ⟨_, _, _, (htS l).shift hk he (fun u hu => by
        have hsb := interval_position_bounds hSt huj.le zero_le_one l hu
        simp only [φ, not_le.mpr (hli_lt_lj.trans (hjGap.trans_le hsb.1)),
          not_le.mpr (hjGap.trans_le hsb.1), ↓reduceIte])⟩
  have htrace_of_not_mem (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ B) :
      ∃ (l : Fin p.segments) (α β : ℝ), Traces q p k l α β B C φ :=
    (hview k).elim id fun ⟨tag, _, hc⟩ => (hw (hNew (hc u ▸ hchord_mem hu tag))).elim
  have exterior : PreservesContactsOn p q Bᶜ :=
    PreservesContactsOn.of_traces hCB htrace_of_not_mem
      (fun _ hw => hq ▸ Or.inl (cover hw)) fun r hr => by
        have hr := Set.subset_compl_iff_disjoint_left.mp hr
        simpa only [q, q₃, q₂, q₁, L, R, intersectionParity_concat_left _ _ _ hjoinS,
          intersectionParity_concat_left _ _ _ hjoinR, intersectionParity_concat_left _ _ _ hjoinM,
          intersectionParity_concat_left _ _ _ hjoinL, intersectionParity_reverse_left,
          intersectionParity_eq_false_of_disjoint (hr.mono_left (support_line a c ▸ hsegB ha hc)),
          intersectionParity_eq_false_of_disjoint (hr.mono_left (support_line b d ▸ hsegB hb hd)),
          ← Bool.zero_eq_false, add_zero, intersectionParity_of_interval hAt,
          intersectionParity_of_interval hMt, intersectionParity_of_interval hSt] using
          intervalParity_splice p hij r hli hi₀ hui hlj hj₀ huj
            (hr.mono_left (hsegB ha hb)) (hr.mono_left (hsegB hc hd))
  have hseg_line (x y : ℂ) : (line x y).segments = 1 := rfl
  have hcontact (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∈ B) :
      ∃ (tag : Bool) (v : ℝ), v ∈ Set.Icc 0 1 ∧
        q.eval k u = AffineMap.lineMap (cs tag) (ce tag) v ∧
        q.position k u = (coff tag : ℝ) + v := by
    rcases hview k with ⟨l, α, β, ht⟩ | ⟨tag, hk, he⟩
    · have hs := ht.eval_mem_C_of_mem_B (hends _) (hends _) hu hw
      have hpos := ht.pos_eq u hu
      rw [ht.eval_eq] at hw ⊢
      rcases hmemB (ht.lineMap_mem_Icc hu) hw with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases (hiSphere _).mp hs with h | h <;> rw [h] at hpos ⊢
        · exact ⟨false, 0, ⟨le_rfl, zero_le_one⟩, (AffineMap.lineMap_apply_zero a c).symm,
            hpos.trans (by simp only [φ, coff, le_rfl, ↓reduceIte, hfA₁, add_zero])⟩
        · exact ⟨true, 0, ⟨le_rfl, zero_le_one⟩, (AffineMap.lineMap_apply_zero b d).symm,
            hpos.trans (by simp only [φ, coff, hiGap.not_ge, hspan, ↓reduceIte, hfM₀, sub_zero,
              add_zero, q₂, segments_concat, reverse, segments, Nat.cast_add])⟩
      · rcases (hjSphere _).mp hs with h | h <;> rw [h] at hpos ⊢
        · exact ⟨false, 1, ⟨zero_le_one, le_rfl⟩, (AffineMap.lineMap_apply_one a c).symm,
            hpos.trans (by simp only [φ, coff, hli_lt_lj.not_ge, le_rfl, ↓reduceIte, hfM₁, sub_self,
              add_zero, q₁, segments_concat, L, hseg_line, Nat.cast_add, Nat.cast_one])⟩
        · exact ⟨true, 1, ⟨zero_le_one, le_rfl⟩, (AffineMap.lineMap_apply_one b d).symm,
            hpos.trans (by simp only [φ, coff, (hli_lt_lj.trans hjGap).not_ge, hjGap.not_ge,
              ↓reduceIte, hfS₀, add_zero, q₃, segments_concat, R, hseg_line, Nat.cast_add,
              Nat.cast_one])⟩
    · exact ⟨tag, u, hu, he u, by simp only [position, hk]⟩
  have hpositions (k l : Fin q.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1)
      (ht : t ∈ Set.Icc 0 1) (hw : q.eval k s ∈ B) (he : q.eval k s = q.eval l t) :
      q.position k s = q.position l t := by
    obtain ⟨tk, x, hx, hx₁, hx₂⟩ := hcontact k hs hw
    obtain ⟨tl, y, hy, hy₁, hy₂⟩ := hcontact l ht (he ▸ hw)
    rw [hx₁, hy₁] at he
    cases tk <;> cases tl
    · rw [hx₂, hy₂, hchord_injective false he]
    · exact (Set.disjoint_left.mp hdisjoint (lineMap_mem_segment ℝ a c hx)
        (he ▸ lineMap_mem_segment ℝ b d hy)).elim
    · exact (Set.disjoint_left.mp hdisjoint (lineMap_mem_segment ℝ a c hy)
        (he.symm ▸ lineMap_mem_segment ℝ b d hx)).elim
    · rw [hx₂, hy₂, hchord_injective true he]
  have hDisk : q.support ∩ B = N := Set.Subset.antisymm
    (fun w ⟨hw, hdisk⟩ =>
      let ⟨k, u, hu, hku⟩ := (q.mem_support_iff w).mp hw
      let ⟨tag, v, hv, he, _⟩ := hcontact k hu (hku.symm ▸ hdisk)
      hku ▸ he.symm ▸ hchord_mem hv tag)
    fun _ hw => ⟨hq.symm ▸ Or.inr hw, hNew hw⟩
  refine ⟨q, {
    start_eq := (start_concat hjoinS).trans ((start_concat hjoinR).trans
      ((start_concat hjoinM).trans ((start_concat hjoinL).trans
        (hA₀.trans (AffineMap.lineMap_apply_zero _ _)))))
    finish_eq := (finish_concat hjoinS).trans (hS₁.trans (AffineMap.lineMap_apply_one _ _))
    center_not_mem := fun hz => hcenter (hDisk ▸ ⟨hz, Metric.mem_closedBall_self (x := z) hρ.le⟩)
    exterior, germs := ?_, position_eq_inside := hpositions, lift_distinct_positions := ?_
    nondegenerate := ?_, disk_chords := ⟨li, ui, lj, uj, hli, hi₀, hui, hlj, hj₀, huj,
      ha, hb, hc, hd, hDisk, hdisjoint⟩ }⟩
  · rintro (_ | _) <;>
      simp only [q, q₃, q₂, q₁, germ_concat _ _ hjoinS, germ_concat _ _ hjoinR,
        germ_concat _ _ hjoinM, germ_concat _ _ hjoinL, Bool.false_eq_true, ↓reduceIte]
    exacts [germ_of_interval (Fin.zero_le i) hAt false rfl rfl,
      germ_of_interval (Fin.le_last j) hSt true rfl rfl]
  · intro k l s t hs ht he hpos
    have hw : q.eval k s ∉ B := fun h => hpos (hpositions k l hs ht h he)
    obtain ⟨a', _, _, hta⟩ := htrace_of_not_mem k hs hw
    obtain ⟨b', _, _, htb⟩ := htrace_of_not_mem l ht (he ▸ hw)
    exact ⟨a', b', _, _, hta.lineMap_mem_Icc hs, htb.lineMap_mem_Icc ht, (hta.eval_eq s).symm,
      (htb.eval_eq t).symm, fun heq => hpos (by rw [hta.pos_eq s hs, htb.pos_eq t ht, heq]),
      hta.mem_Ioo_iff_of_not_mem hs (fun hc => hw (hCB hc)),
      htb.mem_Ioo_iff_of_not_mem ht (fun hc => hw (he.symm ▸ hCB hc))⟩
  · intro hp k he
    replace he : q.eval k 0 = q.eval k 1 :=
      (AffineMap.lineMap_apply_zero _ _).trans (he.trans (AffineMap.lineMap_apply_one _ _).symm)
    rcases hview k with ⟨l, _, _, ht⟩ | ⟨tag, _, hce⟩
    · exact zero_ne_one (AffineMap.lineMap_injective ℝ ht.ne
        (AffineMap.lineMap_injective ℝ (hp l) (by rwa [ht.eval_eq, ht.eval_eq] at he)))
    · exact zero_ne_one (hchord_injective tag (by rwa [hce, hce] at he))

end Cslib.Polygonal.Route

/-! ### Simplifying polygonal routes with isolated double crossings -/

namespace Cslib.Polygonal.Route

/-- Regularity of one open route, allowing crossings only between two segment interiors
on different supporting lines. -/
structure HasRegularSelfContacts (p : Route) : Prop where
  /-- All listed points, including the outer endpoints, are distinct. -/
  points_injective : Function.Injective p.point
  /-- A listed point is never in an open segment of the route. -/
  points_avoid_open : ∀ (a : Fin (p.segments + 1)) (i : Fin p.segments),
    p.point a ∉ openSegment ℝ (p.point i.castSucc) (p.point i.succ)
  /-- Distinct open segments that meet have distinct supporting lines. -/
  lines_ne : ∀ (i j : Fin p.segments), i ≠ j → ∀ z,
    z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) →
    z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) →
    affineSpan ℝ ({p.point i.castSucc, p.point i.succ} : Set ℂ) ≠
      affineSpan ℝ ({p.point j.castSucc, p.point j.succ} : Set ℂ)
  /-- No third open segment meets a crossing. -/
  no_open_triple : ∀ (i j k : Fin p.segments), i ≠ j → k ≠ i → k ≠ j → ∀ z,
    z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) →
    z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) →
    z ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ)

private abbrev crossings (p : Route) : Set ℂ := openSegmentCrossings
  (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)

private theorem HasRegularSelfContacts.open_inter_subsingleton {p : Route}
    (h : p.HasRegularSelfContacts) (i j : Fin p.segments) (hij : i ≠ j) :
    (openSegment ℝ (p.point i.castSucc) (p.point i.succ) ∩
      openSegment ℝ (p.point j.castSucc) (p.point j.succ)).Subsingleton := by
  intro w hw w' hw'
  exact (segment_inter_subsingleton_of_affineSpan_ne (h.lines_ne i j hij w hw.1 hw.2)).anti
    (Set.inter_subset_inter (openSegment_subset_segment ℝ _ _) (openSegment_subset_segment ℝ _ _))
    hw hw'

private theorem simple_of_no_crossings {p : Route} (h : p.HasRegularSelfContacts)
    (hcross : crossings p = ∅) : p.IsSimple := by
  have hne (i : Fin p.segments) : p.point i.castSucc ≠ p.point i.succ := fun he => by
    have hi := congrArg Fin.val (h.points_injective he)
    simp at hi
  have hopen (i : Fin p.segments) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
      p.eval i s ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  intro i j s t hs ht he
  apply Or.inl
  by_cases hsi : s ∈ Set.Ioo 0 1 <;> by_cases htj : t ∈ Set.Ioo 0 1
  · have hij : i = j := by
      by_contra hn
      have hm : p.eval i s ∈ crossings p := ⟨i, j, hn, hopen i hsi, he.symm ▸ hopen j htj⟩
      rw [hcross] at hm
      exact hm
    subst j
    exact congrArg (p.position i) (AffineMap.lineMap_injective ℝ (hne i) he)
  · obtain ⟨a, ha, _⟩ := exists_point_at_end_parameter j ht htj
    exact (h.points_avoid_open a i ((he.trans ha) ▸ hopen i hsi)).elim
  · obtain ⟨a, ha, _⟩ := exists_point_at_end_parameter i hs hsi
    exact (h.points_avoid_open a j ((he.symm.trans ha) ▸ hopen j htj)).elim
  · obtain ⟨a, ha, hpa⟩ := exists_point_at_end_parameter i hs hsi
    obtain ⟨b, hb, hpb⟩ := exists_point_at_end_parameter j ht htj
    rw [hpa, hpb, h.points_injective (ha.symm.trans (he.trans hb))]

private theorem splice_smaller {p : Route} (h : p.HasRegularSelfContacts) {K : Set ℂ}
    (hK : IsClosed K) (havoid : Disjoint (crossings p) K) {z : ℂ} (hz : z ∈ crossings p) :
    ∃ q : Route, q.HasRegularSelfContacts ∧ crossings q ⊂ crossings p ∧
      q.start = p.start ∧ q.finish = p.finish ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      PreservesContactsOn p q K := by
  have hAvoidPoints : Disjoint (crossings p) (Set.range p.point) := by
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨i, _, _, hi, _⟩ ⟨a, rfl⟩
    exact h.points_avoid_open a i hi
  obtain ⟨_, R, hpos, _, hlocal⟩ := exists_openSegment_crossing_neighborhoods
    (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)
    (Set.finite_range p.point) hAvoidPoints h.open_inter_subsingleton
  have hzK : z ∉ K := fun he => Set.disjoint_left.mp havoid hz he
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hzK
  let ρ := min (R z) δ / 2
  have hmin : 0 < min (R z) δ := lt_min (hpos z hz) hδ
  have hρ : 0 < ρ := half_pos hmin
  let B := Metric.closedBall z ρ
  have hB : B ⊆ Metric.closedBall z (R z) :=
    Metric.closedBall_subset_closedBall ((half_lt_self hmin).le.trans (min_le_left _ _))
  have hBK : Disjoint B K := Set.disjoint_left.mpr fun w hw => hball
    (Metric.closedBall_subset_ball ((half_lt_self hmin).trans_le (min_le_right _ _)) hw)
  have hends (a : Fin (p.segments + 1)) : p.point a ∉ B :=
    fun ha => Set.disjoint_left.mp (hlocal z hz).1 (hB ha) (Set.mem_range_self a)
  have hordered : ∃ i j : Fin p.segments, i < j ∧
      z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) ∧
      z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) := by
    obtain ⟨i, j, hij, hi, hj⟩ := hz
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, hi, hj⟩
    · exact ⟨j, i, hlt, hj, hi⟩
  obtain ⟨i, j, hlt, hi, hj⟩ := hordered
  have hij := hlt.ne
  have honly (k : Fin p.segments) (hki : k ≠ i) (hkj : k ≠ j) :
      Disjoint (segment ℝ (p.point k.castSucc) (p.point k.succ)) B := by
    refine ((hlocal z ⟨i, j, hij, hi, hj⟩).2 k ?_).symm.mono_right hB
    intro he
    exact h.no_open_triple i j k hij hki hkj z hi hj (mem_openSegment_of_ne_left_right
      (fun hk => h.points_avoid_open k.castSucc i (hk ▸ hi))
      (fun hk => h.points_avoid_open k.succ i (hk ▸ hi)) he)
  obtain ⟨q, splice⟩ :=
    p.exists_splice_of_isolated_crossing i j hlt hρ hi hj
      (segment_inter_subsingleton_of_affineSpan_ne (h.lines_ne i j hij z hi hj)) hends honly
  have exterior (w : ℂ) (a b : Fin q.segments) (hab : a ≠ b)
      (ha : w ∈ openSegment ℝ (q.point a.castSucc) (q.point a.succ))
      (hb : w ∈ openSegment ℝ (q.point b.castSucc) (q.point b.succ)) : w ∉ B :=
    (splice.crossings_subset ⟨a, b, hab, ha, hb⟩).2
  have hreg : q.HasRegularSelfContacts := by
    refine ⟨splice.points_injective h.points_injective,
      splice.points_avoid_open h.points_avoid_open, ?_, ?_⟩
    · intro a b hab w ha hb
      obtain ⟨f, hf⟩ := splice.exterior.open_segments w (exterior w a b hab ha hb)
      rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩]
      exact h.lines_ne _ _ (fun he => hab (congrArg Subtype.val (f.injective (Subtype.ext he))))
        w (f ⟨a, ha⟩).property (f ⟨b, hb⟩).property
    · intro a b c hab hca hcb w ha hb hc
      obtain ⟨f, _⟩ := splice.exterior.open_segments w (exterior w a b hab ha hb)
      have hne {a b : Fin q.segments} {ha hb} (hh : a ≠ b) :
          (f ⟨a, ha⟩).val ≠ (f ⟨b, hb⟩).val := fun he =>
        hh (congrArg Subtype.val (f.injective (Subtype.ext he)))
      exact h.no_open_triple _ _ _ (hne hab) (hne hca) (hne hcb) w
        (f ⟨a, ha⟩).property (f ⟨b, hb⟩).property (f ⟨c, hc⟩).property
  refine ⟨q, hreg, Set.ssubset_iff_exists.mpr ⟨fun _ hw => (splice.crossings_subset hw).1, z,
    ⟨i, j, hij, hi, hj⟩, fun hw =>
      (splice.crossings_subset hw).2 (Metric.mem_closedBall_self hρ.le)⟩,
    splice.start_eq, splice.finish_eq, splice.germs, splice.exterior.mono hBK.subset_compl_left⟩

/-- A route with regular self-contacts has a simple replacement with the same ends and
outgoing directions. A closed set disjoint from the original crossing points retains its
continuous support, visit data and crossing parity with every observer route it contains. -/
theorem HasRegularSelfContacts.exists_simple_replacement {p : Route}
    (h : p.HasRegularSelfContacts) {K : Set ℂ} (hK : IsClosed K)
    (havoid : Disjoint (openSegmentCrossings (fun i : Fin p.segments => p.point i.castSucc)
      (fun i => p.point i.succ)) K) :
    ∃ q : Route, q.IsSimple ∧ q.HasRegularSelfContacts ∧ q.start = p.start ∧ q.finish = p.finish ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      PreservesContactsOn p q K := by
  by_cases hemp : crossings p = ∅
  · refine ⟨p, simple_of_no_crossings h hemp, h, rfl, rfl, ?_, ⟨rfl, ?_, ?_, ?_⟩⟩
    · exact fun b => ⟨1, zero_lt_one, (one_smul ℝ (p.germ b)).symm⟩
    · exact fun _ _ => rfl
    · exact fun i t ht _ => ⟨i, t, ht, rfl, Iff.rfl⟩
    · exact fun _ _ => ⟨Function.Embedding.refl _, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := Set.ne_empty_iff_nonempty.mp hemp
  obtain ⟨q, hq, hsubset, hstart, hfinish, hg, hpq⟩ := splice_smaller h hK havoid hz
  have hfinite : (crossings p).Finite := (exists_openSegment_crossing_neighborhoods
    (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)
    Set.finite_empty (Set.disjoint_empty _) h.open_inter_subsingleton).1
  have hlt := Set.ncard_lt_ncard hsubset hfinite
  obtain ⟨r, hr, hrreg, hrs, hrf, hrg, hqr⟩ :=
    hq.exists_simple_replacement hK (havoid.mono_left hsubset.subset)
  refine ⟨r, hr, hrreg, hrs.trans hstart, hrf.trans hfinish, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro b
    obtain ⟨c, hc, hcr⟩ := hrg b
    obtain ⟨d, hd, hdq⟩ := hg b
    exact ⟨c * d, mul_pos hc hd, by rw [hcr, hdq, mul_smul]⟩
  · exact hqr.support_eq.trans hpq.support_eq
  · exact fun s hs => (hqr.parity_eq s hs).trans (hpq.parity_eq s hs)
  · intro i t ht hk
    obtain ⟨j, u, hu, huq, htu⟩ := hqr.visits i ht hk
    obtain ⟨k, v, hv, hvp, huv⟩ := hpq.visits j hu (by rwa [huq])
    exact ⟨k, v, hv, hvp.trans huq, htu.trans huv⟩
  · intro w hw
    obtain ⟨f, hf⟩ := hqr.open_segments w hw
    obtain ⟨g, hg⟩ := hpq.open_segments w hw
    exact ⟨f.trans g, fun i => (hf i).trans (hg (f i))⟩
termination_by (crossings p).ncard

end Cslib.Polygonal.Route
