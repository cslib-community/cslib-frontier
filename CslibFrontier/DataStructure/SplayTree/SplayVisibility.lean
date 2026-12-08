/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.StampedSplay
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Date blocks, spine-arm potential accounting, and search-path visibility

This module develops the three pillars that convert a stamped bottom-up splay
step into certified geometric visibility rows:

1. **Date blocks (`Role.level`, `boundaries`, `EdgeChain`,
   `zigzags_le_boundaries`)**: along a valid stamped path, each positive
   equal-date turn consumes one role level (`root = 2`, `arm = 1`, `leaf = 0`),
   so the number of zig-zag pairs is bounded by `2 + 3 * boundaries.length`.
2. **Spine-arm potential (`potential`, `Spine.potential_balance`,
   `Spine.survivor_date`)**: each zig-zig pair creates a `.leaf` node and
   releases one eligible spine-arm flag, giving the exact balance identity
   `potential (s.stampedAfter now) + pathFlags s.path = potential s.before +
   s.path.length / 2 + s.zigzags + 1`, and preserving keys via
   `inorder_perm_path_offPath`.
3. **Search-path visibility (`ClosedInterval`, `locate_visibility_of_closed`)**:
   in an ordered, date-valid, closed-interval tree whose timestamps match
   `colHeightBelow G · time`, every non-request path node is a weak
   previous-date record, and every positive `.leaf` or new-date boundary node is
   a strict previous-date record.

## Main definitions

* `Cslib.DataStructure.SplayTree.Stamped.Role.level`, `boundaries`,
  `EdgeChain`: role levels, date-boundary nodes, and path-validity chains.
* `Cslib.DataStructure.SplayTree.Stamped.potential`, `pathFlags`,
  `Spine.offPath`: active-role potential and off-path key list.
* `Cslib.DataStructure.SplayTree.Stamped.ClosedInterval`: ambient-interval
  closure predicate on `BinaryTree (Fin n)`.

## Main results

* `Cslib.DataStructure.SplayTree.Stamped.zigzags_le_boundaries`: bound on
  zig-zag turns in terms of date boundaries.
* `Cslib.DataStructure.SplayTree.Stamped.Spine.potential_balance`,
  `Spine.survivor_date`: exact potential accounting and survivor timestamp law.
* `Cslib.DataStructure.SplayTree.Stamped.locate_visibility_of_closed`: weak and
  strict previous-date records along a stamped splay search path.
-/

public section

namespace Cslib.DataStructure.SplayTree.Stamped

open Cslib.DataStructure.SearchTree (inorder inorder_node inorder_map mem_inorder_node Ordered
  mem_inorder_iff_mem_elements)
open Cslib.DataStructure.SplayTree.Geometry

variable {α β : Type*}

/-! ### Role levels and date boundaries -/

/-- Role level counting remaining downward same-date turns (`root = 2`,
arms `= 1`, `leaf = 0`). -/
@[expose] def Role.level : Role → ℕ
  | .root => 2
  | .leaf => 0
  | _ => 1

/-- Every role level is at most `2`. -/
private theorem Role.level_le_two (r : Role) : r.level ≤ 2 := by
  cases r <;> decide

private theorem turn_on_same_date {c p g : Role} {a b : Bool}
    (hp : Role.edge p a c) (hg : Role.edge g b p) :
    (a != b).toNat + c.level ≤ g.level := by
  cases p <;> cases a <;> cases b <;> cases g <;> cases c <;>
    simp_all [Role.edge, Role.next, Role.level]

/-- Ancestor entries that start a strictly newer date above their path child,
together with zero-date ancestors. -/
@[expose] def boundaries (child : Entry α) : List (Frame (Entry α)) → List (Entry α)
  | [] => []
  | f :: fs =>
      if child.date < f.entry.date ∨ f.entry.date = 0 then
        f.entry :: boundaries f.entry fs
      else
        boundaries f.entry fs

private theorem head_child {c : Entry α} {l r : BinaryTree (Entry α)}
    {f : Frame (Entry α)} (h : Valid (f.fill (.node c l r))) :
    c.date ≤ f.entry.date ∧
      (0 < f.entry.date → c.date = f.entry.date → Role.edge f.entry.role f.dir c.role) := by
  rcases f with ⟨d, p, o⟩
  cases d
  · exact h.2.2.2
  · exact h.2.2.1

/-- Inductive date-heap and same-date role-edge condition along a bottom-up
frame list starting above `c`. -/
@[expose] def EdgeChain (c : Entry α) : List (Frame (Entry α)) → Prop
  | [] => True
  | f :: fs =>
      (c.date ≤ f.entry.date ∧
        (0 < f.entry.date → c.date = f.entry.date → Role.edge f.entry.role f.dir c.role)) ∧
      EdgeChain f.entry fs

/-- Every valid plugged tree satisfies the `EdgeChain` condition above its focus `c`. -/
theorem chain_of_valid {c : Entry α} {l r : BinaryTree (Entry α)}
    {fs : List (Frame (Entry α))} (h : Valid (plug (.node c l r) fs)) :
    EdgeChain c fs := by
  induction fs generalizing c l r with
  | nil => trivial
  | cons f fs ih =>
      obtain ⟨hv, _⟩ := plug_descendants Valid (fun h => h.1) (fun h => h.2.1)
        (f.fill (.node c l r)) fs h
      refine ⟨head_child hv, ?_⟩
      rcases f with ⟨d, p, o⟩
      cases d <;> apply ih h

/-- Each boundary pays for at most three zig-zag turns, including the reset of
the role level. -/
theorem zigzags_le_boundaries (c : Entry α) (fs : List (Frame (Entry α)))
    (h : EdgeChain c fs) : zigzags fs + c.role.level ≤ 2 + 3 * (boundaries c fs).length := by
  induction fs using zigzags.induct generalizing c with
  | case1 p g fs ih =>
      obtain ⟨⟨hcp, ep⟩, ⟨hpg, eg⟩, tail⟩ := h
      have hrec := ih g.entry tail
      have hc := c.role.level_le_two
      have ht : (p.dir != g.dir).toNat ≤ 1 := by cases p.dir <;> cases g.dir <;> decide
      simp only [zigzags, boundaries]
      split_ifs with a b b
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · have step := turn_on_same_date (ep (by omega) (by omega)) (eg (by omega) (by omega))
        omega
  | case2 fs hshort =>
      cases fs with
      | nil => simpa [zigzags, boundaries] using c.role.level_le_two
      | cons f fs =>
          cases fs with
          | nil =>
              simp only [zigzags, Nat.zero_add]
              have := c.role.level_le_two
              omega
          | cons g fs => exact (hshort f g fs rfl).elim

/-! ### Eligible-role potential and survivor dates -/

/-- Number of eligible (non-leaf) entries in a stamped tree. -/
@[expose] def potential : BinaryTree (Entry α) → ℕ
  | .nil => 0
  | .node a l r => a.eligible.toNat + potential l + potential r

/-- Number of eligible entries along a list of entries. -/
@[expose] def pathFlags (p : List (Entry α)) : ℕ :=
  (p.map fun e => e.eligible.toNat).sum

/-- Initial `.leaf`-stamped trees have zero eligibility potential. -/
@[simp] theorem potential_initial (t : BinaryTree α) : potential (initial t) = 0 := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
      change (⟨a, 0, .leaf⟩ : Entry α).eligible.toNat +
        potential (initial l) + potential (initial r) = 0
      simp [hl, hr, Entry.eligible, Role.eligible]

private def offPotential (fs : List (Frame (Entry α))) : ℕ :=
  (fs.map fun f => potential f.other).sum

private theorem plug_potential (t : BinaryTree (Entry α)) (fs : List (Frame (Entry α))) :
    potential (plug t fs) = potential t + pathFlags (fs.map Frame.entry) + offPotential fs := by
  induction fs generalizing t with
  | nil => simp [plug, pathFlags, offPotential]
  | cons f fs ih =>
      rcases f with ⟨dir, a, b⟩
      cases dir <;> simp [plug, ih, Frame.fill, potential, pathFlags, offPotential] <;> omega

private theorem rebuild_potential (now : ℕ) (x : Entry α) (l r : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) :
    potential (rebuild (Entry.stamp now) x l r fs) =
      potential l + potential r + offPotential fs + (fs.length + 1) / 2 + zigzags fs + 1 := by
  induction l, r, fs using rebuild.induct (Entry.stamp now) <;>
    simp_all [rebuild, potential, Entry.stamp, Entry.eligible, zigzags, offPotential,
      Role.eligible] <;> omega

/-- Each zig-zig pair supplies one ineligible fresh `.leaf` node, yielding the
exact spine-arm potential balance identity. -/
theorem Spine.potential_balance (s : Spine (Entry α)) (now : ℕ) :
    potential (s.stampedAfter now) + pathFlags s.path =
      potential s.before + s.path.length / 2 + s.zigzags + 1 := by
  simp [Spine.stampedAfter, Spine.before, Spine.path, Spine.zigzags, rebuild_potential,
    plug_potential, potential, pathFlags]
  omega

/-- Concatenated inorder lists of all off-path subtrees along `fs`. -/
@[expose] def frameOff (fs : List (Frame α)) : List α :=
  fs.flatMap (fun f => inorder f.other)

/-- Inorder entries stored in all off-path subtrees of `s`. -/
@[expose] def Spine.offPath (s : Spine α) : List α :=
  inorder s.left ++ inorder s.right ++ frameOff s.frames

private theorem plug_multiset (t : BinaryTree α) (fs : List (Frame α)) :
    (↑(inorder (plug t fs)) : Multiset α) =
      ↑(inorder t) + ↑(fs.map Frame.entry) + ↑(frameOff fs) := by
  induction fs generalizing t with
  | nil => simp [plug, frameOff]
  | cons f fs ih =>
      rcases f with ⟨d, a, b⟩
      cases d <;>
        simp only [plug, ih, Frame.fill, Bool.false_eq_true, ite_false, ite_true,
          inorder_node, frameOff, List.map_cons, List.flatMap_cons, ← Multiset.coe_add,
          ← Multiset.cons_coe, ← Multiset.singleton_add] <;> ac_rfl

/-- Inorder traversal of `s.before` is a permutation of `s.path ++ s.offPath`. -/
theorem Spine.inorder_perm_path_offPath (s : Spine α) :
    (inorder s.before).Perm (s.path ++ s.offPath) := by
  apply Multiset.coe_eq_coe.mp
  simp only [Spine.before, Spine.path, Spine.offPath, plug_multiset, inorder_node,
    ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
  ac_rfl

/-- No-duplicate keys on `inorder s.before` imply no-duplicate keys on `s.path`. -/
theorem Spine.nodup_path (s : Spine α) (f : α → β) (hn : ((inorder s.before).map f).Nodup) :
    (s.path.map f).Nodup := by
  have h := (s.inorder_perm_path_offPath.map f).nodup_iff.mp hn
  rw [List.map_append, List.nodup_append] at h
  exact h.1

private theorem rebuild_source (stamp : Role → α → α) (x : α) (l r : BinaryTree α)
    (fs : List (Frame α)) {v : α} (hv : v ∈ inorder (rebuild stamp x l r fs)) :
    v ∈ inorder l ∨ v ∈ inorder r ∨ v ∈ frameOff fs ∨
      ∃ y ∈ x :: fs.map Frame.entry, ∃ tag, v = stamp tag y := by
  induction l, r, fs using rebuild.induct stamp <;>
    simp only [rebuild, mem_inorder_node] at hv <;>
    simp only [List.map_cons, List.mem_cons, frameOff, List.flatMap_cons, List.mem_append,
      List.flatMap_nil, List.map_nil, List.mem_nil_iff, or_false, false_or] at * <;>
    first
    | (rename_i ih; have u := ih hv; simp only [mem_inorder_node] at u; grind only)
    | grind only

/-- Every surviving entry in `s.stampedAfter now` retains its old date unless on `s.path`,
where its date becomes `now`. -/
theorem Spine.survivor_date [DecidableEq α] (s : Spine (Entry α)) (now : ℕ)
    (hn : ((inorder s.before).map Entry.key).Nodup) {v : Entry α}
    (hv : v ∈ inorder (s.stampedAfter now)) :
    ∃ z ∈ inorder s.before, z.key = v.key ∧
      v.date = if v.key ∈ s.path.map Entry.key then now else z.date := by
  have hperm := s.inorder_perm_path_offPath
  have hnd := (hperm.map Entry.key).nodup_iff.mp hn
  rw [List.map_append, List.nodup_append] at hnd
  have hoff (h : v ∈ s.offPath) : ∃ z ∈ inorder s.before, z.key = v.key ∧
      v.date = if v.key ∈ s.path.map Entry.key then now else z.date := by
    have hnot : v.key ∉ s.path.map Entry.key := fun hk =>
      hnd.2.2 _ hk _ (List.mem_map_of_mem h) rfl
    exact ⟨v, hperm.mem_iff.mpr (List.mem_append_right _ h), rfl, by simp [hnot]⟩
  rcases rebuild_source _ _ _ _ _ hv with h | h | h | ⟨u, hu, tag, rfl⟩
  · exact hoff (List.mem_append_left _ (List.mem_append_left _ h))
  · exact hoff (List.mem_append_left _ (List.mem_append_right _ h))
  · exact hoff (List.mem_append_right _ h)
  · exact ⟨u, hperm.mem_iff.mpr (List.mem_append_left _ hu), rfl,
      (ite_eq_left (List.mem_map_of_mem (f := Entry.key) hu)).symm⟩

/-! ### Search-path visibility from date-valid closed-interval trees -/

section Visibility

variable {n : ℕ}

/-- A tree contains every ambient `Fin n` key lying in the closed interval between
any two of its stored keys. -/
@[expose] def ClosedInterval (t : BinaryTree (Fin n)) : Prop :=
  ∀ a ∈ inorder t, ∀ b ∈ inorder t, ∀ y, keyBetween a b y → y ∈ inorder t

private theorem left_of_lt {p y : Fin n} {l r : BinaryTree (Fin n)}
    (ho : Ordered (.node p l r)) (hy : y ∈ inorder (.node p l r)) (hlt : y < p) :
    y ∈ inorder l := by
  rcases mem_inorder_node.mp hy with h | rfl | h
  · exact h
  · exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (ho.2.2.2 _ (mem_inorder_iff_mem_elements.mp h))).elim

private theorem right_of_gt {p y : Fin n} {l r : BinaryTree (Fin n)}
    (ho : Ordered (.node p l r)) (hy : y ∈ inorder (.node p l r)) (hlt : p < y) :
    y ∈ inorder r := by
  rcases mem_inorder_node.mp hy with h | rfl | h
  · exact (lt_asymm hlt (ho.2.2.1 _ (mem_inorder_iff_mem_elements.mp h))).elim
  · exact (lt_irrefl _ hlt).elim
  · exact h

/-- `ClosedInterval` restricts to the left child of an `Ordered` node. -/
theorem ClosedInterval.left {p : Fin n} {l r : BinaryTree (Fin n)}
    (hc : ClosedInterval (.node p l r)) (ho : Ordered (.node p l r)) :
    ClosedInterval l := by
  intro a ha b hb z hz
  have hm := hc a (mem_inorder_node.mpr (.inl ha)) b (mem_inorder_node.mpr (.inl hb)) z hz
  have hla := ho.2.2.1 _ (mem_inorder_iff_mem_elements.mp ha)
  have hlb := ho.2.2.1 _ (mem_inorder_iff_mem_elements.mp hb)
  exact left_of_lt ho hm (hz.2.trans_lt (max_lt hla hlb))

/-- `ClosedInterval` restricts to the right child of an `Ordered` node. -/
theorem ClosedInterval.right {p : Fin n} {l r : BinaryTree (Fin n)}
    (hc : ClosedInterval (.node p l r)) (ho : Ordered (.node p l r)) :
    ClosedInterval r := by
  intro a ha b hb z hz
  have hm := hc a (mem_inorder_node.mpr (.inr (.inr ha))) b
    (mem_inorder_node.mpr (.inr (.inr hb))) z hz
  have hra := ho.2.2.2 _ (mem_inorder_iff_mem_elements.mp ha)
  have hrb := ho.2.2.2 _ (mem_inorder_iff_mem_elements.mp hb)
  exact right_of_gt ho hm ((lt_min hra hrb).trans_le hz.1)

private structure Context (G : History n) (time : ℤ) (t : BinaryTree (Entry (Fin n))) : Prop where
  ordered : Ordered (t.map Entry.key)
  closed : ClosedInterval (t.map Entry.key)
  valid : Valid t
  dates : ∀ e ∈ inorder t, (e.date : ℤ) = colHeightBelow G e.key time

private theorem Context.left {G : History n} {time : ℤ} {p : Entry (Fin n)}
    {l r : BinaryTree (Entry (Fin n))} (h : Context G time (.node p l r)) :
    Context G time l :=
  ⟨h.ordered.1, h.closed.left h.ordered, h.valid.1,
    fun e he => h.dates e (mem_inorder_node.mpr (.inl he))⟩

private theorem Context.right {G : History n} {time : ℤ} {p : Entry (Fin n)}
    {l r : BinaryTree (Entry (Fin n))} (h : Context G time (.node p l r)) :
    Context G time r :=
  ⟨h.ordered.2.1, h.closed.right h.ordered, h.valid.2.1,
    fun e he => h.dates e (mem_inorder_node.mpr (.inr (.inr he)))⟩

private theorem projected_mem {t : BinaryTree (Entry (Fin n))} {y : Fin n} :
    y ∈ inorder (t.map Entry.key) ↔ ∃ e ∈ inorder t, e.key = y := by
  rw [inorder_map, List.mem_map]

private theorem key_mem_fill (f : Frame (Entry (Fin n))) {t : BinaryTree (Entry (Fin n))}
    {x : Fin n} (hx : x ∈ inorder (t.map Entry.key)) :
    x ∈ inorder ((f.fill t).map Entry.key) := by
  rcases f with ⟨d, p, o⟩
  cases d
  · change x ∈ inorder (o.map Entry.key) ++ p.key :: inorder (t.map Entry.key)
    simp only [List.mem_append, List.mem_cons]
    exact .inr (.inr hx)
  · change x ∈ inorder (t.map Entry.key) ++ p.key :: inorder (o.map Entry.key)
    simp only [List.mem_append, List.mem_cons]
    exact .inl hx

private theorem ray_in_child {G : History n} {time : ℤ} (f : Frame (Entry (Fin n)))
    {t : BinaryTree (Entry (Fin n))} (h : Context G time (f.fill t)) {x : Fin n}
    (hx : x ∈ inorder (t.map Entry.key)) :
    x ≠ f.entry.key ∧ ∀ z, keyBetween x f.entry.key z → z ≠ f.entry.key →
      z ∈ inorder (t.map Entry.key) := by
  rcases f with ⟨d, p, o⟩
  cases d
  · change Context G time (.node p o t) at h
    have hg : p.key < x := h.ordered.2.2.2 _ (mem_inorder_iff_mem_elements.mp hx)
    refine ⟨hg.ne', fun z hz hn => ?_⟩
    have hm := h.closed x (mem_inorder_node.mpr (.inr (.inr hx))) p.key
      (mem_inorder_node.mpr (.inr (.inl rfl))) z hz
    exact right_of_gt h.ordered hm (lt_of_le_of_ne
      (by simpa only [min_eq_right hg.le] using hz.1) hn.symm)
  · change Context G time (.node p t o) at h
    have hg : x < p.key := h.ordered.2.2.1 _ (mem_inorder_iff_mem_elements.mp hx)
    refine ⟨hg.ne, fun z hz hn => ?_⟩
    have hm := h.closed x (mem_inorder_node.mpr (.inl hx)) p.key
      (mem_inorder_node.mpr (.inr (.inl rfl))) z hz
    exact left_of_lt h.ordered hm (lt_of_le_of_ne
      (by simpa only [max_eq_right hg.le] using hz.2) hn)

private theorem child_data {G : History n} {time : ℤ} (f : Frame (Entry (Fin n)))
    {t : BinaryTree (Entry (Fin n))} (h : Context G time (f.fill t)) :
    Context G time t ∧ Child f.entry f.dir t ∧
      (f.entry.date : ℤ) = colHeightBelow G f.entry.key time := by
  rcases f with ⟨d, p, o⟩
  cases d
  · change Context G time (.node p o t) at h
    exact ⟨h.right, h.valid.2.2.2, h.dates p (mem_inorder_node.mpr (.inr (.inl rfl)))⟩
  · change Context G time (.node p t o) at h
    exact ⟨h.left, h.valid.2.2.1, h.dates p (mem_inorder_node.mpr (.inr (.inl rfl)))⟩

private theorem at_edge {G : History n} {time : ℤ} {c : Entry (Fin n)}
    {l r : BinaryTree (Entry (Fin n))} (f : Frame (Entry (Fin n)))
    (h : Context G time (f.fill (.node c l r))) {x : Fin n}
    (hx : x ∈ inorder ((BinaryTree.node c l r).map Entry.key)) :
    WeakPreviousRecord G x f.entry.key time ∧
      (0 < f.entry.date → (f.entry.role = .leaf ∨ c.date < f.entry.date) →
        StrictPreviousRecord G x f.entry.key time) := by
  obtain ⟨hn, ray⟩ := ray_in_child f h hx
  obtain ⟨inner, edge, hd⟩ := child_data f h
  constructor
  · intro z hz
    by_cases he : z = f.entry.key
    · exact he ▸ le_rfl
    obtain ⟨e, hm, rfl⟩ := projected_mem.mp (ray z hz he)
    rw [← inner.dates e hm, ← hd]
    exact_mod_cast valid_child_dominates inner.valid edge e hm
  · intro hp cause
    refine ⟨hn.symm, by rw [← hd]; exact_mod_cast hp, fun z hz he => ?_⟩
    obtain ⟨e, hm, rfl⟩ := projected_mem.mp (ray z hz he)
    rw [← inner.dates e hm, ← hd]
    suffices lt : e.date < f.entry.date by exact_mod_cast lt
    rcases cause with role | drop
    · refine lt_of_le_of_ne (valid_child_dominates inner.valid edge e hm) (fun eq => ?_)
      have eligible := valid_child_tie inner.valid edge hm hp eq
      simp [Entry.eligible, role, Role.eligible] at eligible
    · apply lt_of_le_of_lt _ drop
      rcases mem_inorder_node.mp hm with hl | rfl | hr
      · exact valid_child_dominates inner.valid.1 inner.valid.2.2.1 e hl
      · rfl
      · exact valid_child_dominates inner.valid.2.1 inner.valid.2.2.2 e hr

private theorem frames_records {G : History n} {time : ℤ} {x : Fin n}
    (c : Entry (Fin n)) (l r : BinaryTree (Entry (Fin n)))
    (fs : List (Frame (Entry (Fin n)))) (h : Context G time (plug (.node c l r) fs))
    (hx : x ∈ inorder ((BinaryTree.node c l r).map Entry.key)) :
    (∀ e ∈ fs.map Frame.entry, WeakPreviousRecord G x e.key time ∧
      (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
    (∀ e ∈ boundaries c fs, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
  induction fs generalizing c l r with
  | nil => simp [boundaries]
  | cons f fs ih =>
      have localCtx := (plug_descendants (Context G time) Context.left Context.right
        (f.fill (.node c l r)) fs h).1
      obtain ⟨weak, strict⟩ := at_edge f localCtx hx
      have outer := key_mem_fill f hx
      have tail :
          (∀ e ∈ fs.map Frame.entry, WeakPreviousRecord G x e.key time ∧
            (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
          (∀ e ∈ boundaries f.entry fs, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
        rcases f with ⟨d, p, o⟩
        cases d <;> exact ih _ _ _ h outer
      refine ⟨?_, ?_⟩
      · simpa only [List.map_cons, List.mem_cons, forall_eq_or_imp] using
          And.intro (And.intro weak (fun hp hr => strict hp (.inl hr))) tail.1
      · intro e he
        rw [boundaries] at he
        split at he
        · rcases List.mem_cons.mp he with rfl | hm
          · by_cases hz : f.entry.date = 0
            · exact .inl hz
            · exact .inr (strict (Nat.pos_of_ne_zero hz) (.inr (‹_ ∨ _›.resolve_right hz)))
          · exact tail.2 e hm
        · exact tail.2 e he

/-- Every non-request key on a stamped splay search path is a weak previous-date
record, every positive `.leaf` on the path is a strict previous-date record, and
every date-boundary ancestor is either undated (`date = 0`) or a strict
previous-date record. -/
theorem locate_visibility_of_closed {G : History n} {time : ℤ}
    (t : BinaryTree (Entry (Fin n))) (x : Fin n) {s : Spine (Entry (Fin n))}
    (ho : Ordered (t.map Entry.key)) (hc : ClosedInterval (t.map Entry.key))
    (hv : Valid t) (hd : ∀ e ∈ inorder t, (e.date : ℤ) = colHeightBelow G e.key time)
    (hs : locate Entry.key x [] t = some s) :
    (∀ e ∈ s.path, e.key ≠ x → WeakPreviousRecord G x e.key time ∧
      (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
    (∀ e ∈ boundaries s.focus s.frames, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
  have root : Context G time t := ⟨ho, hc, hv, hd⟩
  have he := locate_before Entry.key x [] t hs
  change s.before = t at he
  have eq := locate_focus Entry.key x [] t hs
  have hf : x ∈ inorder ((BinaryTree.node s.focus s.left s.right).map Entry.key) :=
    mem_inorder_node.mpr (.inr (.inl eq.symm))
  obtain ⟨records, bounds⟩ := frames_records s.focus s.left s.right s.frames (he.symm ▸ root) hf
  refine ⟨?_, bounds⟩
  intro e hm hn
  rcases List.mem_cons.mp hm with rfl | hm
  · exact (hn eq).elim
  · exact records e hm

end Visibility

end Cslib.DataStructure.SplayTree.Stamped
