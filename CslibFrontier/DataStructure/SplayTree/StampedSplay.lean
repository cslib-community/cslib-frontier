/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Basic
public import CslibFrontier.DataStructure.SearchTree.Traversal

/-!
# Date-stamped bottom-up splay trees and zipper bridge

This module defines the date- and role-stamped bottom-up splay representation
(`Role`, `Entry`, `Frame`, `plug`, `Spine`, `locate`, `rebuild`), proves its
structural and last-visit-date invariants (`Valid`, `Older`,
`Spine.valid_stampedAfter`, `valid_initial`), and bridges `locate` and
`rebuild` directly to `Cslib.DataStructure.SplayTree.focusSearch`,
`SplayTree.splayUp`, and `SplayTree.splay`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Stamped.Role`, `Entry`: splay-arm role tags
  and date-stamped node entries.
* `Cslib.DataStructure.SplayTree.Stamped.Frame`, `plug`, `Spine`, `locate`,
  `rebuild`: bottom-up splay zipper, search, and stamped restructuring.
* `Cslib.DataStructure.SplayTree.Stamped.zigzags`: count of disjoint double
  steps with opposite search directions.
* `Cslib.DataStructure.SplayTree.Stamped.Valid`, `OlderBy`, `Older`, `initial`: date-heap
  and role-edge invariants on stamped trees.
* `Cslib.DataStructure.SplayTree.Stamped.treeFlagSum`, `listFlagSum`, `offFlagSum`: generic
  boolean-flag potential accounting on binary trees and lists.

## Main results

* `Cslib.DataStructure.SplayTree.Stamped.Spine.after_eq_splayUp_tree`,
  `locate_id_spec`: exact agreement between `Stamped` splaying and
  `Cslib.DataStructure.SplayTree.{splayUp, splay}` in both tree shape and
  rotation count.
* `Cslib.DataStructure.SplayTree.Stamped.Spine.valid_stampedAfter`,
  `valid_initial`: preservation of `Valid` and `Older` across stamped splay
  steps.
* `Cslib.DataStructure.SplayTree.Stamped.treeFlagSum_plug`, `listFlagSum_eq_length_filter`,
  `nodup_of_perm_append`, `survivor_date_of_perm`: shared potential, distinctness, and survivor-date
  laws.
-/

public section

namespace Cslib.DataStructure.SplayTree.Stamped

open Cslib.DataStructure.SearchTree (inorder inorder_map mem_inorder_node elements Ordered
  mem_elements_node searchVisits)

variable {α β : Type*}

/-! ### Roles, stamped entries, and splay zippers -/

/-- Position of a stamped node along the post-splay search skeleton. -/
inductive Role where
  /-- Newly splayed root node. -/
  | root
  /-- Node on the left spine arm below the splayed root. -/
  | leftArm
  /-- Node on the right spine arm below the splayed root. -/
  | rightArm
  /-- Off-arm leaf or untouched node. -/
  | leaf
  deriving Repr, DecidableEq

/-- A node payload pairing a key with its last-visit date and role tag. -/
structure Entry (α : Type*) where
  /-- Key stored at the node. -/
  key : α
  /-- Timestamp of the most recent splay access touching this node (`0` initially). -/
  date : ℕ
  /-- Role assigned during the most recent splay touching this node. -/
  role : Role
  deriving Repr, DecidableEq

/-- Only non-leaf roles are eligible to hold an active spine-arm potential flag. -/
@[expose] def Role.eligible : Role → Bool
  | .leaf => false
  | _ => true

/-- Eligibility of a stamped entry. -/
@[expose] def Entry.eligible (e : Entry α) : Bool := e.role.eligible

/-- Re-stamp an entry with timestamp `now` and role `role`. -/
@[expose] def Entry.stamp (now : ℕ) (role : Role) (e : Entry α) : Entry α :=
  ⟨e.key, now, role⟩

/-- One upward ancestor frame (`dir = true` iff descent went to the left child). -/
structure Frame (α : Type*) where
  /-- `true` if the focused subtree is the left child of `entry`, `false` if right. -/
  dir : Bool
  /-- Ancestor entry stored at this frame. -/
  entry : α
  /-- Sibling subtree on the opposite side of the descent. -/
  other : BinaryTree α
  deriving Repr, DecidableEq

/-- Re-attach a child subtree `t` into a single ancestor frame `f`. -/
@[expose] def Frame.fill (f : Frame α) (t : BinaryTree α) : BinaryTree α :=
  if f.dir then .node f.entry t f.other else .node f.entry f.other t

/-- Reconstruct a tree by plugging `t` upward through ancestor frames `fs`. -/
@[expose] def plug (t : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => t
  | f :: fs => plug (f.fill t) fs

/-- Focused node `(focus, left, right)` together with its bottom-up ancestor stack. -/
structure Spine (α : Type*) where
  /-- Entry at the focused node. -/
  focus : α
  /-- Left subtree of the focused node. -/
  left : BinaryTree α
  /-- Right subtree of the focused node. -/
  right : BinaryTree α
  /-- Ancestor frames ordered from parent to root. -/
  frames : List (Frame α)
  deriving Repr, DecidableEq

/-- Full tree represented by a `Spine` before restructuring. -/
@[expose] def Spine.before (s : Spine α) : BinaryTree α :=
  plug (.node s.focus s.left s.right) s.frames

/-- Search path entries ordered bottom-up from `s.focus` to the root. -/
@[expose] def Spine.path (s : Spine α) : List α :=
  s.focus :: s.frames.map Frame.entry

/-- Ordered binary search producing a bottom-up zipper when `x` is found. -/
@[expose] def locate [LT β] [DecidableLT β] (key : α → β) (x : β)
    (fs : List (Frame α)) : BinaryTree α → Option (Spine α)
  | .nil => none
  | .node a l r =>
      if x < key a then locate key x (⟨true, a, r⟩ :: fs) l
      else if key a < x then locate key x (⟨false, a, l⟩ :: fs) r
      else some ⟨a, l, r, fs⟩

/-- The original tree reconstructed by plugging `t` into `fs` matches `s.before`. -/
theorem locate_before [LT β] [DecidableLT β] (key : α → β) (x : β)
    (fs : List (Frame α)) (t : BinaryTree α) {s : Spine α}
    (h : locate key x fs t = some s) : s.before = plug t fs := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r hl hr =>
      simp only [locate] at h
      split at h
      · exact hl _ h
      · split at h
        · exact hr _ h
        · cases h
          rfl

/-- When `locate` succeeds, the focus node stores key `x`. -/
theorem locate_focus [LinearOrder β] (key : α → β) (x : β)
    (fs : List (Frame α)) (t : BinaryTree α) {s : Spine α}
    (h : locate key x fs t = some s) : key s.focus = x := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r hl hr =>
      simp only [locate] at h
      split at h
      · exact hl _ h
      · split at h
        · exact hr _ h
        · cases h
          exact le_antisymm (by simpa using ‹¬ x < key a›) (by simpa using ‹¬ key a < x›)

/-- Splay the focused node `(x, l, r)` to the root while assigning `Role` tags via `stamp`. -/
@[expose] def rebuild (stamp : Role → α → α) (x : α) (l r : BinaryTree α) :
    List (Frame α) → BinaryTree α
  | [] => .node (stamp .root x) l r
  | [⟨true, p, a⟩] => .node (stamp .root x) l (.node (stamp .rightArm p) r a)
  | [⟨false, p, a⟩] => .node (stamp .root x) (.node (stamp .leftArm p) a l) r
  | ⟨true, p, a⟩ :: ⟨true, g, b⟩ :: fs =>
      rebuild stamp x l (.node (stamp .rightArm p) r (.node (stamp .leaf g) a b)) fs
  | ⟨false, p, a⟩ :: ⟨false, g, b⟩ :: fs =>
      rebuild stamp x (.node (stamp .leftArm p) (.node (stamp .leaf g) b a) l) r fs
  | ⟨true, p, a⟩ :: ⟨false, g, b⟩ :: fs =>
      rebuild stamp x (.node (stamp .leftArm g) b l) (.node (stamp .rightArm p) r a) fs
  | ⟨false, p, a⟩ :: ⟨true, g, b⟩ :: fs =>
      rebuild stamp x (.node (stamp .leftArm p) a l) (.node (stamp .rightArm g) r b) fs

/-- Unstamped tree obtained after bottom-up splaying `s`. -/
@[expose] def Spine.after (s : Spine α) : BinaryTree α :=
  rebuild (fun _ => id) s.focus s.left s.right s.frames

/-- Date- and role-stamped tree obtained after splaying `s` at timestamp `now`. -/
@[expose] def Spine.stampedAfter (s : Spine (Entry α)) (now : ℕ) : BinaryTree (Entry α) :=
  rebuild (Entry.stamp now) s.focus s.left s.right s.frames

/-- Number of disjoint double steps with opposite search directions along `fs`. -/
@[expose] def zigzags : List (Frame α) → ℕ
  | p :: g :: fs => (p.dir != g.dir).toNat + zigzags fs
  | _ => 0

/-- Number of disjoint zig-zag pairs along the spine `s`. -/
@[expose] def Spine.zigzags (s : Spine α) : ℕ := Stamped.zigzags s.frames

/-- Map a function across a `Frame`. -/
@[expose] def Frame.map (f : α → β) (a : Frame α) : Frame β :=
  ⟨a.dir, f a.entry, a.other.map f⟩

/-- Map a function across a `Spine`. -/
@[expose] def Spine.map (f : α → β) (s : Spine α) : Spine β :=
  ⟨f s.focus, s.left.map f, s.right.map f, s.frames.map (Frame.map f)⟩

private theorem rebuild_map (stamp : Role → α → α) (f : α → β)
    (h : ∀ role x, f (stamp role x) = f x) (x : α) (l r : BinaryTree α)
    (fs : List (Frame α)) :
    (rebuild stamp x l r fs).map f =
      rebuild (fun _ => id) (f x) (l.map f) (r.map f) (fs.map (Frame.map f)) := by
  induction l, r, fs using rebuild.induct stamp <;>
    simp_all [rebuild, Frame.map, BinaryTree.map]

/-- Erasing stamps from `s.stampedAfter now` commutes with `Spine.after` on keys. -/
theorem Spine.erase_stampedAfter (s : Spine (Entry α)) (now : ℕ) :
    (s.stampedAfter now).map Entry.key = (s.map Entry.key).after :=
  rebuild_map (Entry.stamp now) Entry.key (fun _ _ => rfl) _ _ _ _

private theorem inorder_plug_congr (fs : List (Frame α)) {u v : BinaryTree α}
    (h : inorder u = inorder v) :
    inorder (plug u fs) = inorder (plug v fs) := by
  induction fs generalizing u v with
  | nil => exact h
  | cons f fs ih =>
      apply ih
      cases f with
      | mk dir a b => cases dir <;> simp [Frame.fill, h]

/-- Unstamped `rebuild` preserves the inorder traversal of the plugged tree. -/
private theorem inorder_rebuild (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    inorder (rebuild (fun _ => id) x l r fs) = inorder (plug (.node x l r) fs) := by
  induction l, r, fs using rebuild.induct (fun _ : Role => @id α) <;>
    simp only [rebuild, id_eq, plug, Frame.fill, Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | simp
    | (rename_i ih; simp only [id_eq] at ih; rw [ih]; apply inorder_plug_congr; simp)

/-- Bottom-up splaying preserves the inorder traversal of `s.before`. -/
theorem Spine.inorder_after (s : Spine α) : inorder s.after = inorder s.before :=
  inorder_rebuild _ _ _ _

/-! ### Direct bridge to `Cslib.DataStructure.SplayTree` -/

/-- Convert a `Stamped.Frame α` into a `SplayTree.Frame α`. -/
@[expose] def Frame.toSplayFrame : Frame α → SplayTree.Frame α
  | ⟨true, key, other⟩ => .left key other
  | ⟨false, key, other⟩ => .right other key

private theorem rebuild_eq_splayUp_tree (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    rebuild (fun _ => id) x l r fs =
      (SplayTree.splayUp x l r (fs.map Frame.toSplayFrame)).tree := by
  induction l, r, fs using rebuild.induct (fun _ : Role => @id α) <;>
    simp_all [rebuild, SplayTree.splayUp, Frame.toSplayFrame]

/-- Bottom-up `s.after` equals the tree produced by `SplayTree.splayUp`. -/
theorem Spine.after_eq_splayUp_tree (s : Spine α) :
    s.after = (SplayTree.splayUp s.focus s.left s.right (s.frames.map Frame.toSplayFrame)).tree :=
  rebuild_eq_splayUp_tree s.focus s.left s.right s.frames

/-- Mapping keys before `locate id` agrees with `Spine.map key` after `locate key`. -/
theorem locate_map [LT β] [DecidableLT β] (key : α → β) (x : β) (t : BinaryTree α)
    (fs : List (Frame α)) :
    locate id x (fs.map (Frame.map key)) (t.map key) =
      (locate key x fs t).map (Spine.map key) := by
  induction t generalizing fs with
  | nil => rfl
  | node p l r hl hr =>
      simp only [BinaryTree.map, locate, id_eq]
      split
      · exact hl (⟨true, p, r⟩ :: fs)
      · split
        · exact hr (⟨false, p, l⟩ :: fs)
        · rfl

private theorem mem_child_of_ordered [LinearOrder β]
    {a : β} {l r : BinaryTree β} (ht : Ordered (BinaryTree.node a l r))
    {x : β} (hx : x ∈ elements (BinaryTree.node a l r)) :
    (x < a → x ∈ elements l) ∧ (a < x → x ∈ elements r) := by
  rcases mem_elements_node.mp hx with rfl | hxl | hxr
  · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
  · exact ⟨fun _ => hxl, fun h => (lt_asymm h (ht.2.2.1 x hxl)).elim⟩
  · exact ⟨fun h => (lt_asymm h (ht.2.2.2 x hxr)).elim, fun _ => hxr⟩

/-- Searching an `Ordered` keyed tree for a present key `x` always succeeds. -/
theorem locate_isSome_of_ordered_mem [LinearOrder β] (key : α → β) {t : BinaryTree α}
    (ht : Ordered (t.map key)) {x : β} (hx : x ∈ elements (t.map key))
    (fs : List (Frame α)) :
    (locate key x fs t).isSome := by
  induction t generalizing fs with
  | nil => simp [BinaryTree.map, elements] at hx
  | node a l r ihl ihr =>
      simp only [BinaryTree.map] at ht hx
      have hchild := mem_child_of_ordered ht hx
      simp only [locate]
      split_ifs with hxa hax
      · exact ihl ht.1 (hchild.1 hxa) _
      · exact ihr ht.2.1 (hchild.2 hax) _
      · rfl

private theorem focusSearch_of_locate_id [LinearOrder β] {t : BinaryTree β}
    {x : β} {fs : List (Frame β)} {s : Spine β}
    (h : locate id x fs t = some s) :
    SplayTree.focusSearch x t (fs.map Frame.toSplayFrame) =
      some ⟨s.focus, s.left, s.right, s.frames.map Frame.toSplayFrame⟩ := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r ihl ihr =>
      simp only [locate, id_eq] at h
      simp only [SplayTree.focusSearch]
      split_ifs at h ⊢ with hxa hax
      · have ih := ihl h
        simp only [List.map_cons, Frame.toSplayFrame] at ih
        rw [ih]; rfl
      · have ih := ihr h
        simp only [List.map_cons, Frame.toSplayFrame] at ih
        rw [ih]; rfl
      · cases h
        rfl

/-- If `locate id x [] t = some s`, then `s` matches `SplayTree.splay x t` in
resulting tree, rotation count, and `searchVisits`. -/
theorem locate_id_spec [LinearOrder β] {t : BinaryTree β} {x : β} {s : Spine β}
    (h : locate id x [] t = some s) :
    s.after = (SplayTree.splay x t).tree ∧
      s.frames.length = (SplayTree.splay x t).rotations ∧
      s.path.length = (SplayTree.splay x t).rotations + 1 ∧
      s.path.length = searchVisits x t := by
  have hfs := focusSearch_of_locate_id h
  simp only [List.map_nil] at hfs
  have hne : t ≠ .nil := by rintro rfl; simp [locate] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [SplayTree.splay, hfs, Spine.after_eq_splayUp_tree]
  · simp [SplayTree.splay, hfs]
  · simp [Spine.path, SplayTree.splay, hfs]
  · rw [← SplayTree.rotations_splay_add_one_eq_searchVisits hne x]
    simp [Spine.path, SplayTree.splay, hfs]

/-! ### Last-visit date and role-edge invariants -/

/-- Valid post-splay role transition along child direction `dir` (`true` = left). -/
@[expose] def Role.next : Role → Bool → Option Role
  | .root, true => some .leftArm
  | .root, false => some .rightArm
  | .leftArm, true => some .leaf
  | .leftArm, false => some .leftArm
  | .rightArm, true => some .rightArm
  | .rightArm, false => some .leaf
  | .leaf, _ => none

/-- `Role.edge p dir c` holds when a parent of role `p` may have a same-date
child of role `c` in direction `dir`. -/
@[expose] def Role.edge (p : Role) (dir : Bool) (c : Role) : Prop :=
  p.next dir = some c

/-- Local date-heap and same-date role-edge condition at a single child link. -/
@[expose] def Child (p : Entry α) (dir : Bool) : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node c _ _ =>
      c.date ≤ p.date ∧ (0 < p.date → c.date = p.date → Role.edge p.role dir c.role)

/-- Global last-visit date heap and role-edge invariant on a stamped tree. -/
@[expose] def Valid : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node p l r => Valid l ∧ Valid r ∧ Child p true l ∧ Child p false r

/-- Every element in `t` has timestamp `date e < now`. -/
@[expose] def OlderBy (date : α → ℕ) (now : ℕ) (t : BinaryTree α) : Prop :=
  ∀ e ∈ inorder t, date e < now

/-- Decomposition of `OlderBy date now` across a binary tree node. -/
theorem olderBy_node_iff {date : α → ℕ} {now : ℕ} {a : α} {l r : BinaryTree α} :
    OlderBy date now (.node a l r) ↔
      date a < now ∧ OlderBy date now l ∧ OlderBy date now r := by
  simp only [OlderBy, mem_inorder_node]
  grind

/-- `OlderBy` is monotone in the timestamp bound. -/
theorem olderBy_mono {date : α → ℕ} {u v : ℕ} {t : BinaryTree α}
    (hu : OlderBy date u t) (h : u ≤ v) : OlderBy date v t :=
  fun e he => (hu e he).trans_le h

/-- Every entry in `t` has timestamp strictly less than `now`. -/
@[expose] def Older (now : ℕ) (t : BinaryTree (Entry α)) : Prop :=
  OlderBy Entry.date now t

/-- Decomposition of `Older now` across a binary tree node. -/
theorem older_node_iff {now : ℕ} {a : Entry α} {l r : BinaryTree (Entry α)} :
    Older now (.node a l r) ↔ a.date < now ∧ Older now l ∧ Older now r :=
  olderBy_node_iff

/-- Every entry in a valid child subtree has date at most its parent's date. -/
theorem valid_child_dominates {p : Entry α} {dir : Bool} {t : BinaryTree (Entry α)}
    (hv : Valid t) (hc : Child p dir t) : ∀ e ∈ inorder t, e.date ≤ p.date := by
  induction t generalizing p dir with
  | nil => simp
  | node a l r hl hr =>
      obtain ⟨vl, vr, cl, cr⟩ := hv
      obtain ⟨hle, _⟩ := hc
      intro e he
      rcases mem_inorder_node.mp he with h | rfl | h
      · exact (hl vl cl _ h).trans hle
      · exact hle
      · exact (hr vr cr _ h).trans hle

/-- If a subtree entry ties a positive parent's date in a valid tree, the parent is eligible. -/
theorem valid_child_tie {p e : Entry α} {dir : Bool} {t : BinaryTree (Entry α)}
    (hv : Valid t) (hc : Child p dir t) (he : e ∈ inorder t)
    (hp : 0 < p.date) (ht : e.date = p.date) : p.eligible = true := by
  cases t with
  | nil => simp at he
  | node a l r =>
      have hle : e.date ≤ a.date := by
        rcases mem_inorder_node.mp he with h | rfl | h
        · exact valid_child_dominates hv.1 hv.2.2.1 _ h
        · rfl
        · exact valid_child_dominates hv.2.1 hv.2.2.2 _ h
      obtain ⟨ha, hedge⟩ := hc
      have h := hedge hp (by omega)
      cases hrole : p.role <;> simp_all [Role.edge, Role.next, Entry.eligible, Role.eligible]

/-- Every off-path subtree retains any hereditary property of the original tree. -/
theorem plug_descendants (P : BinaryTree α → Prop)
    (left : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P l)
    (right : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P r)
    (t : BinaryTree α) (fs : List (Frame α)) (h : P (plug t fs)) :
    P t ∧ ∀ f ∈ fs, P f.other := by
  induction fs generalizing t with
  | nil => exact ⟨h, by simp⟩
  | cons f fs ih =>
      obtain ⟨hn, hs⟩ := ih (f.fill t) h
      rcases f with ⟨d, a, b⟩
      cases d <;> simp only [Frame.fill, Bool.false_eq_true, ite_false, ite_true] at hn <;>
        simp only [List.mem_cons, forall_eq_or_imp] <;> grind

private def RootFits (now : ℕ) (tag : Option Role) : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node a _ _ => a.date = now → tag = some a.role

private def Ready (now : ℕ) (tag : Option Role) (t : BinaryTree (Entry α)) : Prop :=
  Valid t ∧ Older (now + 1) t ∧ RootFits now tag t

private theorem ready_old (now : ℕ) (tag : Option Role) {t : BinaryTree (Entry α)}
    (h : Valid t ∧ Older now t) : Ready now tag t := by
  refine ⟨h.1, olderBy_mono h.2 (Nat.le_succ _), ?_⟩
  cases t with
  | nil => trivial
  | node a _ _ =>
      intro he
      exact (Nat.ne_of_lt (older_node_iff.mp h.2).1 he).elim

private theorem child_ready (now : ℕ) (p : Entry α) (role : Role) (d : Bool)
    {t : BinaryTree (Entry α)} (h : Ready now (role.next d) t) :
    Child (p.stamp now role) d t := by
  cases t with
  | nil => trivial
  | node a _ _ => exact ⟨Nat.le_of_lt_succ (older_node_iff.mp h.2.1).1, fun _ he => h.2.2 he⟩

private theorem ready_node (now : ℕ) (p : Entry α) (role : Role) {l r : BinaryTree (Entry α)}
    (hl : Ready now (role.next true) l) (hr : Ready now (role.next false) r) :
    Ready now (some role) (.node (p.stamp now role) l r) :=
  ⟨⟨hl.1, hr.1, child_ready _ _ _ _ hl, child_ready _ _ _ _ hr⟩,
    older_node_iff.mpr ⟨Nat.lt_succ_self _, hl.2.1, hr.2.1⟩, fun _ => rfl⟩

private theorem ready_rebuild (now : ℕ) (x : Entry α) (l r : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) (hl : Ready now (some .leftArm) l)
    (hr : Ready now (some .rightArm) r)
    (hfs : ∀ f ∈ fs, Valid f.other ∧ Older now f.other) :
    Ready now (some .root) (rebuild (Entry.stamp now) x l r fs) := by
  induction l, r, fs using rebuild.induct (Entry.stamp now) with
  | case1 => exact ready_node now x .root hl hr
  | case2 l r p a =>
      exact ready_node now x .root hl
        (ready_node now p .rightArm hr (ready_old _ _ (hfs _ (List.mem_cons_self ..))))
  | case3 l r p a =>
      exact ready_node now x .root
        (ready_node now p .leftArm (ready_old _ _ (hfs _ (List.mem_cons_self ..))) hl) hr
  | case4 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih hl (ready_node now p .rightArm hr
        (ready_node now g .leaf (ready_old _ _ ha) (ready_old _ _ hb)))
        (fun f hf => hfs f (by simp [hf]))
  | case5 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih (ready_node now p .leftArm
        (ready_node now g .leaf (ready_old _ _ hb) (ready_old _ _ ha)) hl) hr
        (fun f hf => hfs f (by simp [hf]))
  | case6 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih (ready_node now g .leftArm (ready_old _ _ hb) hl)
        (ready_node now p .rightArm hr (ready_old _ _ ha))
        (fun f hf => hfs f (by simp [hf]))
  | case7 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih (ready_node now p .leftArm (ready_old _ _ ha) hl)
        (ready_node now g .rightArm hr (ready_old _ _ hb))
        (fun f hf => hfs f (by simp [hf]))

/-- Restamping `s` at `now` preserves `Valid` and establishes `Older (now + 1)`. -/
theorem Spine.valid_stampedAfter (s : Spine (Entry α)) (now : ℕ)
    (hv : Valid s.before) (ht : Older now s.before) :
    Valid (s.stampedAfter now) ∧ Older (now + 1) (s.stampedAfter now) := by
  obtain ⟨v, vf⟩ := plug_descendants Valid (fun h => h.1) (fun h => h.2.1) _ _ hv
  obtain ⟨o, ofr⟩ := plug_descendants (Older now)
    (fun h => (older_node_iff.mp h).2.1) (fun h => (older_node_iff.mp h).2.2) _ _ ht
  have h := ready_rebuild now s.focus s.left s.right s.frames
    (ready_old _ _ ⟨v.1, (older_node_iff.mp o).2.1⟩)
    (ready_old _ _ ⟨v.2.1, (older_node_iff.mp o).2.2⟩)
    (fun f hf => ⟨vf f hf, ofr f hf⟩)
  exact ⟨h.1, h.2.1⟩

/-- Stamp every key of `t` with initial date `0` and role `.leaf`. -/
@[expose] def initial (t : BinaryTree α) : BinaryTree (Entry α) :=
  t.map (fun x => (⟨x, 0, .leaf⟩ : Entry α))

/-- Every initial zero-date `.leaf`-stamped tree satisfies `Valid` and `Older 1`. -/
theorem valid_initial (t : BinaryTree α) : Valid (initial t) ∧ Older 1 (initial t) := by
  induction t with
  | nil => exact ⟨trivial, by simp [initial, BinaryTree.map, Older, OlderBy]⟩
  | node a l r hl hr =>
      refine ⟨⟨hl.1, hr.1, ?_, ?_⟩, older_node_iff.mpr ⟨Nat.zero_lt_one, hl.2, hr.2⟩⟩
      · cases l <;> simp [BinaryTree.map, Child]
      · cases r <;> simp [BinaryTree.map, Child]

/-! ### Generic flag potential and permutation helpers -/

/-- Count of nodes in `t` satisfying `flag a = true`. -/
@[expose] def treeFlagSum (flag : α → Bool) : BinaryTree α → ℕ
  | .nil => 0
  | .node a l r => (flag a).toNat + treeFlagSum flag l + treeFlagSum flag r

/-- Count of entries in `p` satisfying `flag e = true` summed via `Bool.toNat`. -/
@[expose] def listFlagSum (flag : α → Bool) (p : List α) : ℕ :=
  (p.map fun e => (flag e).toNat).sum

/-- `listFlagSum flag p` equals `(p.filter flag).length`. -/
theorem listFlagSum_eq_length_filter (flag : α → Bool) (p : List α) :
    listFlagSum flag p = (p.filter flag).length := by
  induction p with
  | nil => rfl
  | cons e es ih => cases h : flag e <;> simp_all [listFlagSum, Nat.add_comm]

/-- Sum of `treeFlagSum flag f.other` over all frames in `fs`. -/
@[expose] def offFlagSum (flag : α → Bool) (fs : List (Frame α)) : ℕ :=
  (fs.map fun f => treeFlagSum flag f.other).sum

/-- Flag potential of a plugged tree splits across the focus, frame entries, and off-path
subtrees. -/
theorem treeFlagSum_plug (flag : α → Bool) (t : BinaryTree α) (fs : List (Frame α)) :
    treeFlagSum flag (plug t fs) =
      treeFlagSum flag t + listFlagSum flag (fs.map Frame.entry) + offFlagSum flag fs := by
  induction fs generalizing t with
  | nil => simp [plug, listFlagSum, offFlagSum]
  | cons f fs ih =>
      rcases f with ⟨dir, a, b⟩
      cases dir <;> simp [plug, ih, Frame.fill, treeFlagSum, listFlagSum, offFlagSum] <;> omega

/-- Key-projection distinctness on `xs` transfers to any prefix `ys` in a permutation
`xs.Perm (ys ++ zs)`. -/
theorem nodup_of_perm_append {xs ys zs : List α} {f : α → β}
    (hp : xs.Perm (ys ++ zs)) (hn : (xs.map f).Nodup) : (ys.map f).Nodup := by
  have h := (hp.map f).nodup_iff.mp hn
  rw [List.map_append, List.nodup_append] at h
  exact h.1

/-- Derive survivor date preservation from a decomposition `before.Perm (path ++ off)` and
key uniqueness on `before`. -/
theorem survivor_date_of_perm [DecidableEq β] {before path off : List α} {key : α → β}
    {date : α → ℕ} {now : ℕ} (hp : before.Perm (path ++ off)) (hn : (before.map key).Nodup)
    {v : α} (hv : v ∈ off ∨ ∃ u ∈ path, key u = key v ∧ date v = now) :
    ∃ z ∈ before, key z = key v ∧ date v = if key v ∈ path.map key then now else date z := by
  have hnd := (hp.map key).nodup_iff.mp hn
  rw [List.map_append, List.nodup_append] at hnd
  rcases hv with hoff | ⟨u, hu, heq, hdate⟩
  · have hnot : key v ∉ path.map key := fun hk => hnd.2.2 _ hk _ (List.mem_map_of_mem hoff) rfl
    exact ⟨v, hp.mem_iff.mpr (List.mem_append_right _ hoff), rfl, by simp [hnot]⟩
  · have hmem : key v ∈ path.map key := heq ▸ List.mem_map_of_mem hu
    exact ⟨u, hp.mem_iff.mpr (List.mem_append_left _ hu), heq, hdate.trans (ite_eq_left hmem).symm⟩

end Cslib.DataStructure.SplayTree.Stamped
