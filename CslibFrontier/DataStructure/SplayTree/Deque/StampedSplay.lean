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
# Date-stamped endpoint splaying and bridge to `SplayTree.splayMin`/`splayMax`

This module defines the date- and eligibility-stamped bottom-up endpoint splaying machinery for
deque operations (`mirror`, `Frame`, `plug`, `rebuild`, `MinSpine`, `locateMin`, `Entry`,
`potential`, `Dominates`, `Valid`, `Older`, `leftPath`), proves potential balance, validity
preservation, and survivor timestamp laws, and establishes an exact correspondence with
`Cslib.DataStructure.SplayTree.{focusMin, focusMax, splayMin, splayMax}`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.mirror`, `Frame`, `plug`, `rebuild`, `MinSpine`,
  `locateMin`: bottom-up leftmost-path zipper and endpoint-removing rebuild.
* `Cslib.DataStructure.SplayTree.Deque.Entry`, `potential`, `pathFlags`, `Dominates`, `Valid`,
  `Older`: stamped node metadata, active potential, and date-heap invariants.
* `Cslib.DataStructure.SplayTree.Deque.leftPath`, `mapFrame`: left search path and frame map.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.splayMin_of_locateMin`,
  `Cslib.DataStructure.SplayTree.Deque.splayMax_of_locateMin_mirror`: exact equivalences bridging
  `locateMin`, `rebuild`, and `mirror` to `SplayTree.splayMin` and `SplayTree.splayMax`.
* `Cslib.DataStructure.SplayTree.Deque.MinSpine.potential_balance`,
  `Cslib.DataStructure.SplayTree.Deque.MinSpine.valid_stampedAfter`,
  `Cslib.DataStructure.SplayTree.Deque.dominates_of_mem_leftPath`,
  `Cslib.DataStructure.SplayTree.Deque.MinSpine.survivor_date`: local potential, validity,
  domination, and date laws for stamped endpoint steps.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque

open Cslib.DataStructure.SearchTree (inorder inorder_node mem_inorder_node)

variable {α β : Type*}

/-! ### Mirror, left-path zipper, and endpoint-removing rebuild -/

/-- Exchange the left and right subtrees recursively throughout a tree. -/
@[expose] def mirror : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node a l r => .node a (mirror r) (mirror l)

/-- Mirror of the empty tree is empty. -/
@[simp] theorem mirror_nil : mirror (.nil : BinaryTree α) = .nil := rfl

/-- Mirroring a node reverses left and right subtrees recursively. -/
@[simp] theorem mirror_node (a : α) (l r : BinaryTree α) :
    mirror (.node a l r) = .node a (mirror r) (mirror l) := rfl

/-- Mirroring twice recovers the original tree. -/
@[simp] theorem mirror_mirror (t : BinaryTree α) : mirror (mirror t) = t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [mirror, hl, hr]

/-- A mirrored tree is empty if and only if the original tree is empty. -/
@[simp] theorem mirror_eq_nil_iff (t : BinaryTree α) : mirror t = .nil ↔ t = .nil := by
  cases t <;> simp [mirror]

/-- Mirroring reverses the inorder traversal. -/
@[simp] theorem inorder_mirror (t : BinaryTree α) : inorder (mirror t) = (inorder t).reverse := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [mirror, hl, hr]

/-- An ancestor frame along the left spine, storing its entry and off-path right subtree. -/
structure Frame (α : Type*) where
  /-- Ancestor entry on the left spine. -/
  entry : α
  /-- Off-path right subtree attached at this ancestor. -/
  right : BinaryTree α
  deriving Repr, DecidableEq

/-- Re-attach ancestor frames around `t` without rotating. -/
@[expose] def plug (t : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => t
  | ⟨a, r⟩ :: fs => plug (.node a t r) fs

/-- Rebuild the tree after removing the splayed minimum, splaying its right child `t` up through
zig-zig pairs (and at most one terminal zig) while stamping parents and grandparents. -/
@[expose] def rebuild (parent grandparent : α → α) (t : BinaryTree α) : List (Frame α) →
    BinaryTree α
  | [] => t
  | [⟨a, r⟩] => .node (parent a) t r
  | ⟨a, r⟩ :: ⟨b, s⟩ :: fs =>
      rebuild parent grandparent (.node (parent a) t (.node (grandparent b) r s)) fs

/-- Focused minimum entry, its right subtree, and its bottom-up left-spine ancestor frames. -/
structure MinSpine (α : Type*) where
  /-- Key/entry at the minimum node. -/
  endpoint : α
  /-- Right subtree of the minimum node. -/
  right : BinaryTree α
  /-- Ancestors on the left path ordered from parent to root. -/
  frames : List (Frame α)
  deriving Repr

namespace MinSpine

/-- Full tree represented by `s` before removing its minimum. -/
@[expose] def before (s : MinSpine α) : BinaryTree α :=
  plug (.node s.endpoint .nil s.right) s.frames

/-- Left-path entries ordered bottom-up from `s.endpoint` to the root. -/
@[expose] def path (s : MinSpine α) : List α :=
  s.endpoint :: s.frames.map Frame.entry

/-- Tree obtained after splaying and removing `s.endpoint`. -/
@[expose] def after (s : MinSpine α) : BinaryTree α :=
  rebuild id id s.right s.frames

end MinSpine

/-- Descend along left children to locate the minimum node and its bottom-up ancestor stack. -/
@[expose] def locateMin (frames : List (Frame α)) : BinaryTree α → Option (MinSpine α)
  | .nil => none
  | .node a .nil r => some ⟨a, r, frames⟩
  | .node a (.node b l m) r => locateMin (⟨a, r⟩ :: frames) (.node b l m)

/-- Reconstructing `locateMin fs t = some s` recovers `plug t fs`. -/
theorem locateMin_before (t : BinaryTree α) (fs : List (Frame α)) {s : MinSpine α}
    (h : locateMin fs t = some s) : s.before = plug t fs := by
  induction t generalizing fs with
  | nil => simp [locateMin] at h
  | node a l r ih _ =>
    cases l with
    | nil =>
      simp only [locateMin, Option.some.injEq] at h
      subst s
      rfl
    | node b u v => exact ih (⟨a, r⟩ :: fs) h

/-- `locateMin` always succeeds on a non-empty binary tree. -/
theorem locateMin_node_isSome (a : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    (locateMin fs (.node a l r)).isSome := by
  induction l generalizing a r fs with
  | nil => rfl
  | node b u v ih _ => exact ih b v (⟨a, r⟩ :: fs)

/-- Inorder contents contributed by a bottom-up list of left-spine frames. -/
private def frameKeys : List (Frame α) → List α
  | [] => []
  | ⟨a, r⟩ :: fs => a :: (inorder r ++ frameKeys fs)

private theorem inorder_plug (t : BinaryTree α) (fs : List (Frame α)) :
    inorder (plug t fs) = inorder t ++ frameKeys fs := by
  induction fs generalizing t with
  | nil => simp [plug, frameKeys]
  | cons p fs ih =>
    rcases p with ⟨a, r⟩
    simp [plug, frameKeys, ih]

private theorem inorder_rebuild (t : BinaryTree α) (fs : List (Frame α)) :
    inorder (rebuild id id t fs) = inorder t ++ frameKeys fs := by
  induction t, fs using rebuild.induct (α := α) id id with
  | case1 t => simp [rebuild, frameKeys]
  | case2 t a r => simp [rebuild, frameKeys]
  | case3 t a r b s fs ih =>
    simp only [id_eq] at ih
    simp [rebuild, frameKeys, ih]

/-- `inorder s.before` splits as `s.endpoint :: inorder s.after`. -/
theorem MinSpine.inorder_before (s : MinSpine α) :
    inorder s.before = s.endpoint :: inorder s.after := by
  simp [MinSpine.before, MinSpine.after, inorder_plug, inorder_rebuild]

/-! ### Direct bridge to `Cslib.DataStructure.SplayTree` -/

/-- Convert a left-path `Deque.Frame α` into a left-child `SplayTree.Frame α`. -/
private def Frame.toSplayFrame (fr : Frame α) : SplayTree.Frame α :=
  .left fr.entry fr.right

/-- Mirror a `SplayTree.Frame α` by exchanging left and right sides. -/
private def splayFrameMirror : SplayTree.Frame α → SplayTree.Frame α
  | .left p r => .right (mirror r) p
  | .right l p => .left p (mirror l)

private theorem rebuild_eq_splayUp (x : α) (t : BinaryTree α) (fs : List (Frame α)) :
    SplayTree.splayUp x .nil t (fs.map Frame.toSplayFrame) =
      ⟨.node x .nil (rebuild id id t fs), fs.length⟩ := by
  induction t, fs using rebuild.induct (α := α) id id with
  | case1 t => rfl
  | case2 t a r => rfl
  | case3 t a r b s fs ih =>
    simp only [id_eq] at ih
    simp [SplayTree.splayUp, Frame.toSplayFrame, ih, rebuild]

private theorem focusMin_of_locateMin (t : BinaryTree α) (fs : List (Frame α)) {s : MinSpine α}
    (h : locateMin fs t = some s) :
    SplayTree.focusMin t (fs.map Frame.toSplayFrame) =
      some ⟨s.endpoint, .nil, s.right, s.frames.map Frame.toSplayFrame⟩ := by
  induction t generalizing fs with
  | nil => simp [locateMin] at h
  | node a l r ihl _ =>
    cases l with
    | nil =>
      simp only [locateMin, Option.some.injEq] at h
      subst s
      simp [SplayTree.focusMin]
    | node b u v =>
      have ih := ihl (⟨a, r⟩ :: fs) h
      simp only [List.map_cons, Frame.toSplayFrame] at ih
      change (SplayTree.focusMin (.node b u v) (.left a r :: fs.map Frame.toSplayFrame)).or _ = _
      rw [ih]
      rfl

/-- `locateMin [] t = some s` agrees with `SplayTree.splayMin t` in both tree shape and rotation
count. -/
theorem splayMin_of_locateMin {t : BinaryTree α} {s : MinSpine α}
    (h : locateMin [] t = some s) :
    SplayTree.splayMin t = ⟨.node s.endpoint .nil s.after, s.frames.length⟩ := by
  have hf := focusMin_of_locateMin t [] h
  simp only [List.map_nil] at hf
  simpa only [SplayTree.splayMin, hf, MinSpine.after] using
    rebuild_eq_splayUp s.endpoint s.right s.frames

private theorem focusMin_mirror (t : BinaryTree α) (ctx : List (SplayTree.Frame α)) :
    SplayTree.focusMin (mirror t) (ctx.map splayFrameMirror) =
      (SplayTree.focusMax t ctx).map fun f =>
        ⟨f.key, mirror f.rightSub, mirror f.leftSub, f.ctx.map splayFrameMirror⟩ := by
  induction t generalizing ctx with
  | nil => rfl
  | node a l r _ ihr =>
    have ih := ihr (.right l a :: ctx)
    simp only [List.map_cons, splayFrameMirror] at ih
    simp only [mirror, SplayTree.focusMin, SplayTree.focusMax, ih]
    cases SplayTree.focusMax r (.right l a :: ctx) <;> rfl

private theorem splayUp_mirror (x : α) (l r : BinaryTree α) (ctx : List (SplayTree.Frame α)) :
    SplayTree.splayUp x (mirror r) (mirror l) (ctx.map splayFrameMirror) =
      ⟨mirror (SplayTree.splayUp x l r ctx).tree, (SplayTree.splayUp x l r ctx).rotations⟩ := by
  fun_induction SplayTree.splayUp x l r ctx with
  | case1 | case2 | case3 => simp [SplayTree.splayUp, splayFrameMirror, mirror]
  | case4 _ _ _ _ _ _ _ _ ih | case5 _ _ _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ _ ih
    | case7 _ _ _ _ _ _ _ _ ih =>
    simp only [mirror] at ih
    simp only [List.map_cons, splayFrameMirror, SplayTree.splayUp]
    rw [ih]

/-- `splayMin (mirror t)` mirrors `(splayMax t).tree` with the exact same rotation count. -/
private theorem splayMin_mirror (t : BinaryTree α) :
    SplayTree.splayMin (mirror t) =
      ⟨mirror (SplayTree.splayMax t).tree, (SplayTree.splayMax t).rotations⟩ := by
  have hnil : ([] : List (SplayTree.Frame α)) = [].map splayFrameMirror := rfl
  simp only [SplayTree.splayMin, SplayTree.splayMax]
  conv_lhs => rw [hnil, focusMin_mirror]
  cases SplayTree.focusMax t [] with
  | none => rfl
  | some f => exact splayUp_mirror f.key f.leftSub f.rightSub f.ctx

/-- `splayMax t` equals `splayMin` on the mirrored tree, mirrored back. -/
private theorem splayMax_eq_mirror_splayMin (t : BinaryTree α) :
    SplayTree.splayMax t =
      ⟨mirror (SplayTree.splayMin (mirror t)).tree, (SplayTree.splayMin (mirror t)).rotations⟩ := by
  rw [splayMin_mirror]
  simp

/-- `locateMin [] (mirror t) = some s` agrees with `SplayTree.splayMax t`. -/
theorem splayMax_of_locateMin_mirror {t : BinaryTree α} {s : MinSpine α}
    (h : locateMin [] (mirror t) = some s) :
    SplayTree.splayMax t = ⟨.node s.endpoint (mirror s.after) .nil, s.frames.length⟩ := by
  rw [splayMax_eq_mirror_splayMin, splayMin_of_locateMin h]
  rfl

/-! ### Stamped entries, potential, and date-heap invariants -/

/-- A node payload pairing a key with its last-visit date and active-arm eligibility flag. -/
structure Entry (α : Type*) where
  /-- Key stored at this node. -/
  key : α
  /-- Timestamp of the most recent operation touching this node (`0` initially). -/
  date : ℕ
  /-- Whether this node may still have a same-date proper descendant. -/
  eligible : Bool
  deriving Repr, DecidableEq

/-- Re-stamp an entry with timestamp `now` and eligibility `eligible`. -/
@[expose] def Entry.stamp (now : ℕ) (eligible : Bool) (e : Entry α) : Entry α :=
  { e with date := now, eligible := eligible }

/-- Date- and eligibility-stamped tree produced after splaying and removing `s.endpoint`. -/
@[expose] def MinSpine.stampedAfter (s : MinSpine (Entry α)) (now : ℕ) : BinaryTree (Entry α) :=
  rebuild (Entry.stamp now true) (Entry.stamp now false) s.right s.frames

/-- Number of live eligibility flags available to pay for subsequent tied touches. -/
@[expose] def potential : BinaryTree (Entry α) → ℕ
  | .nil => 0
  | .node a l r => a.eligible.toNat + potential l + potential r

/-- Number of eligible entries along a path `p`. -/
@[expose] def pathFlags (p : List (Entry α)) : ℕ :=
  (p.map fun e => e.eligible.toNat).sum

/-- Number of eligible entries on `p` equals `pathFlags p`. -/
theorem length_filter_eligible (p : List (Entry α)) :
    (p.filter Entry.eligible).length = pathFlags p := by
  induction p with
  | nil => rfl
  | cons v vs ih => cases h : v.eligible <;> simp_all [pathFlags, Nat.add_comm]

private def hanging : List (Frame (Entry α)) → ℕ
  | [] => 0
  | ⟨_, r⟩ :: fs => potential r + hanging fs

/-- Mirroring preserves potential. -/
@[simp] theorem potential_mirror (t : BinaryTree (Entry α)) :
    potential (mirror t) = potential t := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    simp only [mirror, potential, hl, hr]
    omega

private theorem potential_plug (t : BinaryTree (Entry α)) (fs : List (Frame (Entry α))) :
    potential (plug t fs) = potential t + pathFlags (fs.map Frame.entry) + hanging fs := by
  induction fs generalizing t with
  | nil => simp [plug, pathFlags, hanging]
  | cons f fs ih =>
    rcases f with ⟨a, r⟩
    simp only [plug, ih, potential, List.map_cons, pathFlags, List.sum_cons, hanging]
    omega

private theorem potential_rebuild (now : ℕ) (t : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) :
    potential (rebuild (Entry.stamp now true) (Entry.stamp now false) t fs) =
      potential t + hanging fs + (fs.length + 1) / 2 := by
  induction t, fs using rebuild.induct (Entry.stamp now true) (Entry.stamp now false) with
  | case1 t => simp [rebuild, hanging]
  | case2 t a r =>
    simp only [rebuild, potential, Entry.stamp, Bool.toNat_true, hanging, List.length_singleton]
    omega
  | case3 t a r b s fs ih =>
    simp only [rebuild]
    rw [ih]
    simp only [potential, Entry.stamp, Bool.toNat_true, Bool.toNat_false, hanging, List.length_cons]
    omega

/-- Exact potential balance on a pop step: at most half the path receives new flags, and every
old flag on the path is consumed. -/
theorem MinSpine.potential_balance (s : MinSpine (Entry α)) (now : ℕ) :
    potential (s.stampedAfter now) + pathFlags s.path =
      potential s.before + s.path.length / 2 := by
  simp only [MinSpine.stampedAfter, MinSpine.before, MinSpine.path, potential_rebuild,
    potential_plug, potential, List.length_cons, List.length_map]
  simp only [pathFlags, List.map_cons, List.sum_cons]
  omega

/-- Domination invariant: proper descendants are at most as recent as `a`, and a positive tie
forces `a` to retain its eligibility flag. -/
@[expose] def Dominates (a z : Entry α) : Prop :=
  z.date ≤ a.date ∧ (0 < a.date → z.date = a.date → a.eligible = true)

/-- Global date-heap and eligibility invariant on a stamped binary tree. -/
@[expose] def Valid : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node a l r =>
      Valid l ∧ Valid r ∧ ∀ z, z ∈ inorder l ∨ z ∈ inorder r → Dominates a z

/-- Every node in `t` has timestamp strictly earlier than `now`. -/
@[expose] def Older (now : ℕ) (t : BinaryTree (Entry α)) : Prop :=
  ∀ z ∈ inorder t, z.date < now

/-- `Older` is monotone in the timestamp bound. -/
theorem older_mono {u v : ℕ} {t : BinaryTree (Entry α)} (hu : Older u t) (h : u ≤ v) :
    Older v t :=
  fun z hz => (hu z hz).trans_le h

/-- `Older t` distributes across a node and its subtrees. -/
theorem older_node_iff {t : ℕ} {a : Entry α} {l r : BinaryTree (Entry α)} :
    Older t (.node a l r) ↔ a.date < t ∧ Older t l ∧ Older t r := by
  simp only [Older, mem_inorder_node]
  grind

/-- Mirroring preserves `Older now`. -/
@[simp] theorem older_mirror_iff {now : ℕ} (t : BinaryTree (Entry α)) :
    Older now (mirror t) ↔ Older now t := by
  simp [Older, inorder_mirror]

/-- Mirroring preserves `Valid`. -/
@[simp] theorem valid_mirror_iff (t : BinaryTree (Entry α)) : Valid (mirror t) ↔ Valid t := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    simp only [mirror, Valid, hl, hr, inorder_mirror, List.mem_reverse]
    grind

private theorem descendants_plug (P : BinaryTree α → Prop)
    (hl : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P l)
    (hr : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P r)
    (t : BinaryTree α) (fs : List (Frame α)) (h : P (plug t fs)) :
    P t ∧ ∀ f ∈ fs, P f.right := by
  induction fs generalizing t with
  | nil => exact ⟨h, by simp⟩
  | cons f fs ih =>
    rcases f with ⟨a, r⟩
    obtain ⟨hnode, hfs⟩ := ih (.node a t r) h
    refine ⟨hl hnode, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr hnode
    · exact hfs _ hp

private theorem parent_ready {now : ℕ} (a : Entry α) {l r : BinaryTree (Entry α)}
    (hl : Valid l ∧ Older (now + 1) l) (hr : Valid r ∧ Older (now + 1) r) :
    Valid (.node (a.stamp now true) l r) ∧ Older (now + 1) (.node (a.stamp now true) l r) := by
  refine ⟨⟨hl.1, hr.1, ?_⟩, older_node_iff.mpr ⟨Nat.lt_succ_self _, hl.2, hr.2⟩⟩
  rintro z (hz | hz)
  · exact ⟨Nat.lt_succ_iff.mp (hl.2 z hz), by simp [Entry.stamp]⟩
  · exact ⟨Nat.lt_succ_iff.mp (hr.2 z hz), by simp [Entry.stamp]⟩

private theorem grandparent_ready {now : ℕ} (a : Entry α) {l r : BinaryTree (Entry α)}
    (hl : Valid l ∧ Older now l) (hr : Valid r ∧ Older now r) :
    Valid (.node (a.stamp now false) l r) ∧ Older (now + 1) (.node (a.stamp now false) l r) := by
  refine ⟨⟨hl.1, hr.1, ?_⟩, older_node_iff.mpr ⟨Nat.lt_succ_self _,
    older_mono hl.2 (Nat.le_succ _), older_mono hr.2 (Nat.le_succ _)⟩⟩
  rintro z (hz | hz)
  · exact ⟨(hl.2 z hz).le, fun _ he => ((hl.2 z hz).ne he).elim⟩
  · exact ⟨(hr.2 z hz).le, fun _ he => ((hr.2 z hz).ne he).elim⟩

private theorem valid_rebuild (now : ℕ) (t : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) (ht : Valid t ∧ Older (now + 1) t)
    (hfs : ∀ f ∈ fs, Valid f.right ∧ Older now f.right) :
    let u := rebuild (Entry.stamp now true) (Entry.stamp now false) t fs
    Valid u ∧ Older (now + 1) u := by
  induction t, fs using rebuild.induct (Entry.stamp now true) (Entry.stamp now false) with
  | case1 t => exact ht
  | case2 t a r =>
    have hr := hfs ⟨a, r⟩ (by simp)
    exact parent_ready a ht ⟨hr.1, older_mono hr.2 (Nat.le_succ _)⟩
  | case3 t a r b s fs ih =>
    have hr := hfs ⟨a, r⟩ (by simp)
    have hs := hfs ⟨b, s⟩ (by simp)
    apply ih (parent_ready a ht (grandparent_ready b hr hs))
    exact fun f hf => hfs f (by simp [hf])

/-- Stamped endpoint removal preserves `Valid` and advances the `Older` threshold to `now + 1`. -/
theorem MinSpine.valid_stampedAfter (s : MinSpine (Entry α)) (now : ℕ)
    (hv : Valid s.before) (ho : Older now s.before) :
    Valid (s.stampedAfter now) ∧ Older (now + 1) (s.stampedAfter now) := by
  let P := fun t : BinaryTree (Entry α) => Valid t ∧ Older now t
  have hp := descendants_plug P
    (fun h => ⟨h.1.1, (older_node_iff.mp h.2).2.1⟩)
    (fun h => ⟨h.1.2.1, (older_node_iff.mp h.2).2.2⟩)
    (.node s.endpoint .nil s.right) s.frames ⟨hv, ho⟩
  apply valid_rebuild
  · exact ⟨hp.1.1.2.1, older_mono (older_node_iff.mp hp.1.2).2.2 (Nat.le_succ _)⟩
  · exact hp.2

/-! ### Path projections and survivor dates -/

/-- Bottom-up left search path from the minimum up to the root. -/
@[expose] def leftPath : BinaryTree α → List α
  | .nil => []
  | .node a l _ => leftPath l ++ [a]

private theorem leftPath_plug (t : BinaryTree α) (fs : List (Frame α)) :
    leftPath (plug t fs) = leftPath t ++ fs.map Frame.entry := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih =>
    rcases f with ⟨a, r⟩
    simp [plug, leftPath, ih]

/-- `leftPath` of a focused tree `s.before` equals `s.path`. -/
@[simp] theorem MinSpine.leftPath_before (s : MinSpine α) : leftPath s.before = s.path := by
  simp [MinSpine.before, MinSpine.path, leftPath_plug, leftPath]

/-- Every node along `leftPath t` lies in `inorder t`. -/
theorem mem_of_mem_leftPath {t : BinaryTree α} {a : α} (ha : a ∈ leftPath t) : a ∈ inorder t := by
  induction t with
  | nil => simp [leftPath] at ha
  | node root l r hl _ =>
    simp only [leftPath, List.mem_append, List.mem_singleton] at ha
    simp only [mem_inorder_node]
    exact ha.elim (fun h => .inl (hl h)) (fun h => .inr (.inl h))

/-- Every live node strictly left of a vertex on `leftPath` is a proper descendant of that vertex,
so `Dominates a z` holds. -/
theorem dominates_of_mem_leftPath [Preorder β] (key : α → β) {t : BinaryTree (Entry α)}
    (horder : (inorder t).Pairwise fun a b => key a.key < key b.key) (ht : Valid t)
    {a z : Entry α} (ha : a ∈ leftPath t) (hz : z ∈ inorder t) (hlt : key z.key < key a.key) :
    Dominates a z := by
  induction t with
  | nil => simp at hz
  | node root l r hl _ =>
    simp only [inorder_node] at horder hz
    obtain ⟨horderL, horderR, horderLR⟩ := List.pairwise_append.mp horder
    have hright := (List.pairwise_cons.mp horderR).1
    simp only [leftPath, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have hltRoot := horderLR a (mem_of_mem_leftPath ha) root (by simp)
      apply hl horderL ht.1 ha
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with h | rfl | h
      · exact h
      · exact (asymm hlt hltRoot).elim
      · exact (asymm (hright z h) (hlt.trans hltRoot)).elim
    · apply ht.2.2 z
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with h | rfl | h
      · exact .inl h
      · exact (lt_irrefl _ hlt).elim
      · exact .inr h

/-- Mapping commutes with `mirror`. -/
@[simp] theorem map_mirror (f : α → β) (t : BinaryTree α) :
    (mirror t).map f = mirror (t.map f) := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, mirror, hl, hr]

/-- Map a function across a `Deque.Frame`. -/
@[expose] def mapFrame (f : α → β) (fr : Frame α) : Frame β :=
  ⟨f fr.entry, fr.right.map f⟩

/-- Map a function across a `MinSpine`. -/
@[expose] def MinSpine.map (f : α → β) (s : MinSpine α) : MinSpine β :=
  ⟨f s.endpoint, s.right.map f, s.frames.map (mapFrame f)⟩

private theorem map_plug (f : α → β) (t : BinaryTree α) (fs : List (Frame α)) :
    (plug t fs).map f = plug (t.map f) (fs.map (mapFrame f)) := by
  induction fs generalizing t with
  | nil => rfl
  | cons fr fs ih =>
    rcases fr with ⟨a, r⟩
    exact ih _

/-- Mapping commutes with `rebuild` when `f` collapses `p` and `g`. -/
theorem map_rebuild (f : α → β) (p g : α → α) (hp : ∀ a, f (p a) = f a)
    (hg : ∀ a, f (g a) = f a) (t : BinaryTree α) (fs : List (Frame α)) :
    (rebuild p g t fs).map f = rebuild id id (t.map f) (fs.map (mapFrame f)) := by
  induction t, fs using rebuild.induct p g with
  | case1 t => rfl
  | case2 t a r => simp [rebuild, BinaryTree.map, hp, mapFrame]
  | case3 t a r b s fs ih =>
    simp only [rebuild, ih, List.map_cons, mapFrame, BinaryTree.map, id_eq, hp, hg]

/-- `MinSpine.map f` commutes with `MinSpine.before`. -/
@[simp] theorem MinSpine.map_before (f : α → β) (s : MinSpine α) :
    (s.map f).before = s.before.map f :=
  (map_plug f (.node s.endpoint .nil s.right) s.frames).symm

/-- Stamping preserves `MinSpine.after` after projecting out timestamps via `f ∘ Entry.key`. -/
theorem MinSpine.map_stampedAfter (f : α → β) (s : MinSpine (Entry α)) (now : ℕ) :
    (s.stampedAfter now).map (f ∘ Entry.key) = (s.map (f ∘ Entry.key)).after :=
  map_rebuild (f ∘ Entry.key) (Entry.stamp now true) (Entry.stamp now false)
    (fun _ => rfl) (fun _ => rfl) s.right s.frames

/-- `locateMin` commutes with tree and frame mapping. -/
theorem locateMin_map (f : α → β) (t : BinaryTree α) (fs : List (Frame α)) :
    locateMin (fs.map (mapFrame f)) (t.map f) = (locateMin fs t).map (MinSpine.map f) := by
  induction t generalizing fs with
  | nil => rfl
  | node a l r ih _ =>
    cases l with
    | nil => rfl
    | node b u v => exact ih (⟨a, r⟩ :: fs)

private def frameOff : List (Frame α) → List α
  | [] => []
  | ⟨_, r⟩ :: fs => inorder r ++ frameOff fs

private theorem swap_blocks (u v w : List α) :
    (u ++ v ++ w).Perm (v ++ u ++ w) :=
  List.perm_append_comm.append_right w

private theorem frameKeys_perm (fs : List (Frame α)) :
    (frameKeys fs).Perm (fs.map Frame.entry ++ frameOff fs) := by
  induction fs with
  | nil => exact .nil
  | cons fr fs ih =>
    rcases fr with ⟨a, r⟩
    apply List.Perm.cons a
    apply (ih.append_left (inorder r)).trans
    simpa [List.append_assoc, frameOff] using
      swap_blocks (inorder r) (fs.map Frame.entry) (frameOff fs)

/-- Vertices omitted by the left endpoint access, collected from hanging right subtrees. -/
private def MinSpine.offPath (s : MinSpine α) : List α :=
  inorder s.right ++ frameOff s.frames

private theorem MinSpine.inorder_perm_path_offPath (s : MinSpine α) :
    (inorder s.before).Perm (s.path ++ s.offPath) := by
  unfold MinSpine.before MinSpine.path MinSpine.offPath
  rw [inorder_plug]
  apply List.Perm.cons s.endpoint
  apply ((frameKeys_perm s.frames).append_left (inorder s.right)).trans
  simpa [List.append_assoc] using
    swap_blocks (inorder s.right) (s.frames.map Frame.entry) (frameOff s.frames)

/-- When the projected inorder traversal has no duplicate keys, the visited path projection has
no duplicate keys. -/
theorem MinSpine.nodup_path (s : MinSpine α) (f : α → β)
    (h : ((inorder s.before).map f).Nodup) : (s.path.map f).Nodup := by
  have hn := (s.inorder_perm_path_offPath.map f).nodup_iff.mp h
  rw [List.map_append, List.nodup_append] at hn
  exact hn.1

private theorem mem_rebuild_source (p g : α → α) (t : BinaryTree α) (fs : List (Frame α))
    {v : α} (hv : v ∈ inorder (rebuild p g t fs)) :
    v ∈ inorder t ∨ v ∈ frameOff fs ∨ ∃ a ∈ fs.map Frame.entry, v = p a ∨ v = g a := by
  induction t, fs using rebuild.induct p g with
  | case1 t => exact .inl hv
  | case2 t a r =>
    simp only [rebuild, inorder_node, List.mem_append, List.mem_cons] at hv
    rcases hv with h | rfl | h
    · exact .inl h
    · exact .inr (.inr ⟨a, by simp, .inl rfl⟩)
    · exact .inr (.inl (by simp [frameOff, h]))
  | case3 t a r b s fs ih =>
    rcases ih hv with h | h | ⟨u, hu, h⟩
    · simp only [inorder_node, List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h | rfl | h
      · exact .inl h
      · exact .inr (.inr ⟨a, by simp, .inl rfl⟩)
      · exact .inr (.inl (by simp [frameOff, h]))
      · exact .inr (.inr ⟨b, by simp, .inr rfl⟩)
      · exact .inr (.inl (by simp [frameOff, h]))
    · exact .inr (.inl (by simp [frameOff, h]))
    · exact .inr (.inr ⟨u, by simp [hu], h⟩)

/-- Every surviving entry after a stamped pop step comes from `s.before`, with its date updated
to `now` precisely when its key lies on `s.path`. -/
theorem MinSpine.survivor_date [DecidableEq α] (s : MinSpine (Entry α)) (now : ℕ)
    (hn : ((inorder s.before).map Entry.key).Nodup) {v : Entry α}
    (hv : v ∈ inorder (s.stampedAfter now)) :
    ∃ z ∈ inorder s.before, z.key = v.key ∧
      v.date = if v.key ∈ s.path.map Entry.key then now else z.date := by
  have hperm := s.inorder_perm_path_offPath
  have hdisj := List.disjoint_of_nodup_append
    (by simpa only [List.map_append] using (hperm.map Entry.key).nodup_iff.mp hn)
  have hoff (h : v ∈ s.offPath) : ∃ z ∈ inorder s.before, z.key = v.key ∧
      v.date = if v.key ∈ s.path.map Entry.key then now else z.date :=
    ⟨v, hperm.mem_iff.mpr (List.mem_append_right _ h), rfl,
      (ite_eq_right fun hk => hdisj hk (List.mem_map_of_mem h)).symm⟩
  rcases mem_rebuild_source _ _ _ _ hv with h | h | ⟨u, hu, h⟩
  · exact hoff (List.mem_append_left _ h)
  · exact hoff (List.mem_append_right _ h)
  · have hu' : u ∈ s.path := List.mem_cons_of_mem _ hu
    have hz : u ∈ inorder s.before := hperm.mem_iff.mpr (List.mem_append_left _ hu')
    have hk := List.mem_map_of_mem (f := Entry.key) hu'
    rcases h with rfl | rfl <;> exact ⟨u, hz, rfl, (ite_eq_left hk).symm⟩

end Cslib.DataStructure.SplayTree.Deque
