/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
public import CslibFrontier.DataStructure.SplayTree.Deque.StampedSplay

/-!
# Splay deque execution, local invariants, and rotation equivalence

This module defines physical and stamped splay deque executions (`orient`, `Visit`, `step`,
`stampedStep`, `cost`, `rotations`, `stampedRun`), proves initial labeling, validity/potential
preservation, and the local execution invariant `LocalStep` (`stampedStep_local`), and bridges
the path-based execution directly to `SplayTree.splayMin`/`SplayTree.splayMax` via `dequeStep`,
`dequeRotations`, and `dequeCost`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.orient`, `Visit`, `stepWith`, `step`, `stampedStep`:
  endpoint-oriented push and pop steps.
* `Cslib.DataStructure.SplayTree.Deque.cost`, `rotations`, `shape`, `stampedRun`: shape-only
  search-path cost, rotation count, and stamped execution trace.
* `Cslib.DataStructure.SplayTree.Deque.dequeStep`, `dequeRotations`, `dequeCost`,
  `keyedDequeRotations`, `keyedDequeCost`: deque execution defined directly via
  `Cslib.DataStructure.SplayTree.splayMin` and `Cslib.DataStructure.SplayTree.splayMax`.
* `Cslib.DataStructure.SplayTree.Deque.keyList`, `OnKeys`, `LocalStep`: key-set invariants and
  certified local step contract.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.stampedRun_cost`: total path length of a stamped run
  equals `cost (shape t) (rows.map Prod.fst)`.
* `Cslib.DataStructure.SplayTree.Deque.stampedStep_local`: every legal labeled row satisfies
  `LocalStep`.
* `Cslib.DataStructure.SplayTree.Deque.dequeRotations_eq_rotations`,
  `Cslib.DataStructure.SplayTree.Deque.dequeCost_eq_cost`: exact agreement between
  `SplayTree.splayMin`/`splayMax`-based execution and stamped splaying.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque

open Cslib.DataStructure.SearchTree (inorder inorder_node inorder_map mem_inorder_node)

variable {α β : Type*}

/-! ### Oriented deque steps, stamped runs, and cost -/

/-- Mirror `t` when operating at the maximum end (`atMin = false`). -/
@[expose] def orient (atMin : Bool) (t : BinaryTree α) : BinaryTree α :=
  if atMin then t else mirror t

@[simp] private theorem orient_orient (d : Bool) (t : BinaryTree α) :
    orient d (orient d t) = t := by
  cases d <;> simp [orient]

@[simp] private theorem map_orient (f : α → β) (d : Bool) (t : BinaryTree α) :
    (orient d t).map f = orient d (t.map f) := by
  cases d <;> simp [orient]

@[simp] private theorem potential_orient (d : Bool) (t : BinaryTree (Entry α)) :
    potential (orient d t) = potential t := by
  cases d <;> simp [orient]

@[simp] private theorem valid_orient (d : Bool) (t : BinaryTree (Entry α)) :
    Valid (orient d t) ↔ Valid t := by
  cases d <;> simp [orient]

@[simp] private theorem older_orient (d : Bool) (t : BinaryTree (Entry α)) (now : ℕ) :
    Older now (orient d t) ↔ Older now t := by
  cases d <;> simp [orient]

@[simp] private theorem mem_orient (d : Bool) (t : BinaryTree α) (a : α) :
    a ∈ inorder (orient d t) ↔ a ∈ inorder t := by
  cases d <;> simp [orient]

/-- Result of one splay deque step: visited path and updated tree. -/
structure Visit (α : Type*) where
  /-- Visited entries along the operation path. -/
  path : List α
  /-- Resulting binary tree after the operation. -/
  tree : BinaryTree α
  deriving Repr

/-- Apply `f` to every entry in a `Visit`. -/
@[expose] def Visit.map (f : α → β) (v : Visit α) : Visit β :=
  ⟨v.path.map f, v.tree.map f⟩

/-- Interpret one `DequeOp` using custom parent/grandparent stamping functions for zig-zig
pairs. -/
@[expose] def stepWith (p g : α → α) (op : DequeOp) (fresh : α) (t : BinaryTree α) : Visit α :=
  if op.isPush then
    ⟨[fresh], orient op.isMin (.node fresh .nil (orient op.isMin t))⟩
  else
    match locateMin [] (orient op.isMin t) with
    | none => ⟨[], t⟩
    | some s => ⟨s.path, orient op.isMin (rebuild p g s.right s.frames)⟩

/-- Unstamped splay deque step. -/
@[expose] def step (op : DequeOp) (fresh : α) (t : BinaryTree α) : Visit α :=
  stepWith id id op fresh t

/-- Date- and eligibility-stamped splay deque step at timestamp `now`. -/
@[expose] def stampedStep (op : DequeOp) (fresh : α) (now : ℕ) (t : BinaryTree (Entry α)) :
    Visit (Entry α) :=
  stepWith (Entry.stamp now true) (Entry.stamp now false) op ⟨fresh, now, false⟩ t

private theorem stampedStep_push (op : DequeOp) (key : α) (now : ℕ) (t : BinaryTree (Entry α))
    (h : op.isPush = true) :
    stampedStep op key now t =
      ⟨[⟨key, now, false⟩],
        orient op.isMin (.node ⟨key, now, false⟩ .nil (orient op.isMin t))⟩ := by
  simp [stampedStep, stepWith, h]

private theorem stampedStep_pop (op : DequeOp) (key : α) (now : ℕ) (t : BinaryTree (Entry α))
    (h : op.isPush = false) {s : MinSpine (Entry α)}
    (hs : locateMin [] (orient op.isMin t) = some s) :
    stampedStep op key now t = ⟨s.path, orient op.isMin (s.stampedAfter now)⟩ := by
  simp [stampedStep, stepWith, h, hs, MinSpine.stampedAfter]

private theorem map_stepWith (f : α → β) (p g : α → α) (hp : ∀ a, f (p a) = f a)
    (hg : ∀ a, f (g a) = f a) (op : DequeOp) (fresh : α) (t : BinaryTree α) :
    (stepWith p g op fresh t).map f = step op (f fresh) (t.map f) := by
  unfold step stepWith
  by_cases h : op.isPush = true
  · simp [h, Visit.map, BinaryTree.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [← map_orient, ← show [].map (mapFrame f) = [] from rfl, locateMin_map]
    cases hs : locateMin [] (orient op.isMin t) with
    | none => rfl
    | some s =>
      simp [Visit.map, MinSpine.map, map_rebuild f p g hp hg, MinSpine.path, mapFrame,
        Function.comp_def]

private theorem map_stampedStep (f : α → β) (op : DequeOp) (key : α) (now : ℕ)
    (t : BinaryTree (Entry α)) :
    (stampedStep op key now t).map (f ∘ Entry.key) =
      step op (f key) (t.map (f ∘ Entry.key)) :=
  map_stepWith (f ∘ Entry.key) (Entry.stamp now true) (Entry.stamp now false)
    (fun _ => rfl) (fun _ => rfl) op ⟨key, now, false⟩ t

/-- Total visited-path cost of executing `ops` on a shape-only tree `t`. -/
@[expose] def cost (t : BinaryTree Unit) : List DequeOp → ℕ
  | [] => 0
  | op :: ops =>
    let v := step op () t
    v.path.length + cost v.tree ops

/-- Total edge-rotation count of executing `ops` on a shape-only tree `t`. -/
@[expose] def rotations (t : BinaryTree Unit) : List DequeOp → ℕ
  | [] => 0
  | op :: ops =>
    let v := step op () t
    v.path.length - 1 + rotations v.tree ops

/-- Total edge rotations are at most total search-path cost. -/
theorem rotations_le_cost (t : BinaryTree Unit) (ops : List DequeOp) :
    rotations t ops ≤ cost t ops := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih => exact Nat.add_le_add (Nat.sub_le ..) (ih _)

/-- Appending further operations never decreases search-path cost. -/
theorem cost_append_le (t : BinaryTree Unit) (xs ys : List DequeOp) :
    cost t xs ≤ cost t (xs ++ ys) := by
  induction xs generalizing t with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact Nat.add_le_add_left (ih _) _

/-- Forget node labels, retaining only the `BinaryTree Unit` shape. -/
@[expose] def shape (t : BinaryTree α) : BinaryTree Unit :=
  t.map fun _ => ()

/-- Execute a keyed deque sequence as stamped steps starting at timestamp `now`. -/
@[expose] def stampedRun (now : ℕ) (t : BinaryTree (Entry α)) :
    List (DequeOp × α) → List (Visit (Entry α))
  | [] => []
  | (op, key) :: rows =>
    let v := stampedStep op key now t
    v :: stampedRun (now + 1) v.tree rows

/-- Total visited-path length along a stamped run equals `cost` on the tree shape. -/
theorem stampedRun_cost (now : ℕ) (t : BinaryTree (Entry α)) (rows : List (DequeOp × α)) :
    ((stampedRun now t rows).map fun v => v.path.length).sum =
      cost (shape t) (rows.map Prod.fst) := by
  induction rows generalizing now t with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨op, key⟩
    simp only [stampedRun, List.map_cons, List.sum_cons, cost, ih]
    have h := map_stampedStep (fun _ : α => ()) op key now t
    have hp := congrArg (fun v => v.path.length) h
    have ht := congrArg Visit.tree h
    simp only [Visit.map, List.length_map, Function.comp_def] at hp ht
    exact congrArg₂ (· + ·) hp (congrArg (fun u => cost u (rows.map Prod.fst)) ht)

private theorem MinSpine.key_inorder_stamped (s : MinSpine (Entry α)) (now : ℕ) :
    (inorder s.before).map Entry.key =
      s.endpoint.key :: (inorder (s.stampedAfter now)).map Entry.key := by
  have he : (s.stampedAfter now).map Entry.key = (s.map Entry.key).after :=
    s.map_stampedAfter id now
  have hp := (s.map Entry.key).inorder_before
  rw [MinSpine.map_before, ← he, inorder_map, inorder_map] at hp
  exact hp

/-- Number of eligible entries on `p` equals `pathFlags p`. -/
theorem length_filter_eligible (p : List (Entry α)) :
    (p.filter Entry.eligible).length = pathFlags p := by
  induction p with
  | nil => rfl
  | cons v vs ih => cases h : v.eligible <;> simp_all [pathFlags, Nat.add_comm]

/-! ### Initial labeling, validity, and potential balance -/

/-- Realize any list `xs` of length `t.numNodes` as the inorder traversal of a tree of shape `t`. -/
private theorem exists_tree_of_inorder (t : BinaryTree Unit) (xs : List α)
    (hlen : xs.length = t.numNodes) :
    ∃ u : BinaryTree α, shape u = t ∧ inorder u = xs := by
  induction t generalizing xs with
  | nil => exact ⟨.nil, rfl, (List.length_eq_zero_iff.mp hlen).symm⟩
  | node a l r hl hr =>
    cases a
    have hlen' : xs.length = l.numNodes + r.numNodes + 1 := hlen
    have hs : (xs.drop l.numNodes).length = r.numNodes + 1 := by
      rw [List.length_drop, hlen']
      omega
    cases he : xs.drop l.numNodes with
    | nil => simp [he] at hs
    | cons b rest =>
      have hrest : rest.length = r.numNodes := by simpa [he] using hs
      have htake : (xs.take l.numNodes).length = l.numNodes := by
        simp only [List.length_take, hlen']
        omega
      obtain ⟨lt, hlt, hil⟩ := hl _ htake
      obtain ⟨rt, hrt, hir⟩ := hr _ hrest
      refine ⟨.node b lt rt, ?_, ?_⟩
      · change (.node () (shape lt) (shape rt) : BinaryTree Unit) = _
        rw [hlt, hrt]
      · rw [inorder_node, hil, hir, ← he, List.take_append_drop]

private def initialEntry (a : α) : Entry α :=
  ⟨a, 0, false⟩

private theorem initial_properties (t : BinaryTree α) :
    Valid (t.map initialEntry) ∧ Older 1 (t.map initialEntry) ∧
      potential (t.map initialEntry) = 0 := by
  induction t with
  | nil => exact ⟨trivial, by simp [Older, BinaryTree.map], rfl⟩
  | node a l r hl hr =>
    refine ⟨⟨hl.1, hr.1, ?_⟩, older_node_iff.mpr ⟨Nat.zero_lt_one, hl.2.1, hr.2.1⟩, ?_⟩
    · rintro z (hz | hz)
      · exact ⟨by have := hl.2.1 _ hz; change _ ≤ 0; omega, by simp [initialEntry]⟩
      · exact ⟨by have := hr.2.1 _ hz; change _ ≤ 0; omega, by simp [initialEntry]⟩
    · simp [BinaryTree.map, potential, initialEntry, hl.2.2, hr.2.2]

/-- Construct an initially valid, zero-potential stamped tree of shape `t` with keys `xs`. -/
theorem exists_initial (t : BinaryTree Unit) (xs : List α) (hsize : xs.length = t.numNodes) :
    ∃ u : BinaryTree (Entry α), shape u = t ∧ (inorder u).map Entry.key = xs ∧
      Valid u ∧ Older 1 u ∧ potential u = 0 := by
  obtain ⟨u, hu, hi⟩ := exists_tree_of_inorder t xs hsize
  refine ⟨u.map initialEntry, ?_, ?_, initial_properties u⟩
  · simpa only [shape, ← BinaryTree.comp_map] using hu
  · simpa [List.map_map, initialEntry, Function.comp_def] using hi

private theorem MinSpine.before_eq_orient {op : DequeOp} {t : BinaryTree α} {s : MinSpine α}
    (hs : locateMin [] (orient op.isMin t) = some s) : s.before = orient op.isMin t := by
  simpa [plug] using locateMin_before _ _ hs

private theorem valid_push (fresh : α) (now : ℕ) (t : BinaryTree (Entry α))
    (hv : Valid t) (ht : Older now t) :
    Valid (.node (⟨fresh, now, false⟩ : Entry α) .nil t) ∧
      Older (now + 1) (.node (⟨fresh, now, false⟩ : Entry α) .nil t) := by
  refine ⟨⟨trivial, hv, ?_⟩,
    older_node_iff.mpr ⟨Nat.lt_succ_self _, by simp [Older], older_mono ht (by omega)⟩⟩
  rintro z (hz | hz)
  · simp at hz
  · exact ⟨(ht z hz).le, fun _ he => ((ht z hz).ne he).elim⟩

private theorem stampedStep_valid (op : DequeOp) (key : α) (now : ℕ) (t : BinaryTree (Entry α))
    (hv : Valid t) (ht : Older now t) :
    Valid (stampedStep op key now t).tree ∧ Older (now + 1) (stampedStep op key now t).tree := by
  cases hp : op.isPush with
  | true =>
    rw [stampedStep_push op key now t hp]
    simp only [valid_orient, older_orient]
    exact valid_push _ _ _ ((valid_orient ..).2 hv) ((older_orient ..).2 ht)
  | false =>
    cases hs : locateMin [] (orient op.isMin t) with
    | none =>
      simpa [stampedStep, stepWith, hp, hs] using And.intro hv (older_mono ht (Nat.le_succ now))
    | some s =>
      rw [stampedStep_pop op key now t hp hs]
      simp only [valid_orient, older_orient]
      apply s.valid_stampedAfter
      · simpa [MinSpine.before_eq_orient hs] using hv
      · simpa [MinSpine.before_eq_orient hs] using ht

private theorem stampedStep_balance (op : DequeOp) (key : α) (now : ℕ) (t : BinaryTree (Entry α)) :
    let v := stampedStep op key now t
    2 * ((v.path.filter Entry.eligible).length + potential v.tree) ≤
      v.path.length + 2 * potential t := by
  dsimp only
  cases hp : op.isPush with
  | true => simp [stampedStep_push _ _ _ _ hp, potential]
  | false =>
    cases hs : locateMin [] (orient op.isMin t) with
    | none => simp [stampedStep, stepWith, hp, hs]
    | some s =>
      rw [stampedStep_pop op key now t hp hs]
      simp only [potential_orient, length_filter_eligible]
      have hh := s.potential_balance now
      rw [MinSpine.before_eq_orient hs, potential_orient] at hh
      omega

/-! ### Local step certificate -/

/-- Inorder list of keys stored in a stamped tree `t`. -/
@[expose] def keyList (t : BinaryTree (Entry ℤ)) : List ℤ :=
  (inorder t).map Entry.key

/-- `t` is strictly sorted in key order and represents the finite key set `q`. -/
structure OnKeys (t : BinaryTree (Entry ℤ)) (q : Finset ℤ) : Prop where
  /-- Inorder keys of `t` are strictly increasing. -/
  sorted : ((inorder t).map Entry.key).Pairwise (· < ·)
  /-- Key set of `t` coincides with `q`. -/
  keys : ((inorder t).map Entry.key).toFinset = q

/-- Membership in `q` matches having a node with key `k` in `t`. -/
theorem OnKeys.mem_iff {t : BinaryTree (Entry ℤ)} {q : Finset ℤ} (h : OnKeys t q) {k : ℤ} :
    k ∈ q ↔ ∃ v ∈ inorder t, v.key = k := by
  rw [← h.keys, List.mem_toFinset, List.mem_map]

private def side (d : Bool) (k : ℤ) : ℤ :=
  if d then k else -k

private theorem side_inj (d : Bool) {x y : ℤ} (h : side d x = side d y) : x = y := by
  cases d <;> simpa [side] using h

private theorem sorted_orient (d : Bool) (t : BinaryTree (Entry ℤ)) :
    (keyList (orient d t)).Pairwise (fun x y => side d x < side d y) ↔
      (keyList t).Pairwise (· < ·) := by
  cases d <;> simp [keyList, orient, side, List.map_reverse, List.pairwise_reverse]

private theorem set_orient (d : Bool) (t : BinaryTree (Entry ℤ)) :
    (keyList (orient d t)).toFinset = (keyList t).toFinset := by
  cases d <;> simp [keyList, orient, List.map_reverse]

private theorem nodup_orient (d : Bool) (t : BinaryTree (Entry ℤ)) {q : Finset ℤ}
    (h : OnKeys t q) : (keyList (orient d t)).Nodup :=
  ((sorted_orient d t).2 h.sorted).imp fun h he => (lt_irrefl _ (he ▸ h)).elim

private theorem endpoint_side {r : LifetimeRow} {m : ℕ} (h : EndpointData r m) {z : ℤ}
    (hz : z ∈ r.live) : side r.op.isMin r.key ≤ side r.op.isMin z := by
  cases he : r.op.isMin with
  | true => simpa [he, side] using h.min_le he z hz
  | false => simpa [he, side] using h.le_max he z hz

private theorem push_keys (d : Bool) (t u : BinaryTree (Entry ℤ)) (k : ℤ) (q : Finset ℤ)
    (h : OnKeys t q) (hf : k ∉ q) (hmin : ∀ z ∈ q, side d k ≤ side d z)
    (he : keyList (orient d u) = k :: keyList (orient d t)) : OnKeys u (Insert.insert k q) := by
  constructor
  · apply (sorted_orient d u).1
    rw [he, List.pairwise_cons]
    refine ⟨?_, (sorted_orient d t).2 h.sorted⟩
    intro z hz
    have hz' : z ∈ q := by
      rw [← h.keys]
      change z ∈ (keyList t).toFinset
      rw [← set_orient d t]
      simpa using hz
    exact lt_of_le_of_ne (hmin z hz') (fun e => hf (side_inj d e ▸ hz'))
  · change (keyList u).toFinset = _
    rw [← set_orient d u, he, List.toFinset_cons, set_orient]
    exact congrArg (Insert.insert k) h.keys

private theorem pop_keys (d : Bool) (t u : BinaryTree (Entry ℤ)) (k : ℤ) (q : Finset ℤ)
    (h : OnKeys t q) (he : keyList (orient d t) = k :: keyList (orient d u)) :
    OnKeys u (q.erase k) := by
  have ho := (sorted_orient d t).2 h.sorted
  rw [he, List.pairwise_cons] at ho
  constructor
  · exact (sorted_orient d u).1 ho.2
  · have hn : k ∉ (keyList (orient d u)).toFinset := by
      simpa only [List.mem_toFinset] using fun hk => lt_irrefl _ (ho.1 k hk)
    have hs : (keyList (orient d t)).toFinset = q := (set_orient d t).trans h.keys
    change (keyList u).toFinset = _
    rw [← set_orient d u, ← hs, he, List.toFinset_cons, Finset.erase_insert hn]

/-- Local certification of one stamped deque step on `r` at time `now` and tree `t`. -/
structure LocalStep (r : LifetimeRow) (now : ℕ) (t : BinaryTree (Entry ℤ)) : Prop where
  /-- Updated tree has strictly sorted keys matching `r.after`. -/
  afterKeys : OnKeys (stampedStep r.op r.key now t).tree r.after
  /-- Updated tree preserves `Valid`. -/
  valid : Valid (stampedStep r.op r.key now t).tree
  /-- Updated tree has all dates `< now + 1`. -/
  older : Older (now + 1) (stampedStep r.op r.key now t).tree
  /-- Visited keys along the step path are pairwise distinct. -/
  nodup : ((stampedStep r.op r.key now t).path.map Entry.key).Nodup
  /-- Every visited entry's key belongs to `r.live`. -/
  live : ∀ e ∈ (stampedStep r.op r.key now t).path, e.key ∈ r.live
  /-- The accessed request key `r.key` lies on the visited path. -/
  request : r.key ∈ (stampedStep r.op r.key now t).path.map Entry.key
  /-- Survivor dates are unchanged off the path and updated to `now` on the path. -/
  survivor : ∀ e ∈ inorder (stampedStep r.op r.key now t).tree,
    (r.op.isPush = true ∧ e.key = r.key ∧ e.date = now) ∨
      ∃ old ∈ inorder t, old.key = e.key ∧ e.date =
        if e.key ∈ (stampedStep r.op r.key now t).path.map Entry.key then now else old.date
  /-- Each non-request visited node dominates every intervening tree node in date and flag. -/
  dominates : ∀ v ∈ (stampedStep r.op r.key now t).path, v.key ≠ r.key →
    v ∈ inorder t ∧ ∀ z ∈ inorder t, z.key ≠ v.key →
      min r.key v.key ≤ z.key → z.key ≤ max r.key v.key → Dominates v z
  /-- Local potential balance. -/
  balance : 2 * (((stampedStep r.op r.key now t).path.filter Entry.eligible).length +
      potential (stampedStep r.op r.key now t).tree) ≤
      (stampedStep r.op r.key now t).path.length + 2 * potential t

private theorem left_endpoint_is_request (r : LifetimeRow) {m : ℕ} (hd : EndpointData r m)
    (t : BinaryTree (Entry ℤ)) (hkeys : OnKeys t r.before) (hp : r.op.isPush = false)
    (s : MinSpine (Entry ℤ)) (hs : s.before = orient r.op.isMin t) : s.endpoint.key = r.key := by
  let d := r.op.isMin
  have he : keyList (orient d t) = s.endpoint.key :: (inorder s.after).map Entry.key := by
    rw [← hs]
    simp [keyList, s.inorder_before]
  have ho := (sorted_orient d t).2 hkeys.sorted
  rw [he, List.pairwise_cons] at ho
  have hset : (s.endpoint.key :: (inorder s.after).map Entry.key).toFinset = r.before := by
    rw [← he, set_orient]
    exact hkeys.keys
  have heLive : s.endpoint.key ∈ r.live := Finset.mem_insert_of_mem (hset ▸ by simp)
  have hrMem : r.key ∈ s.endpoint.key :: (inorder s.after).map Entry.key := by
    rw [← List.mem_toFinset, hset]
    exact hd.membership.mpr hp
  rcases List.mem_cons.mp hrMem with heq | htail
  · exact heq.symm
  · exact ((ho.1 _ htail).not_ge (endpoint_side hd heLive)).elim

private theorem exists_spine_of_member {t : BinaryTree α} {v : α} (h : v ∈ inorder t) :
    ∃ s, locateMin [] t = some s := by
  cases t with
  | nil => simp at h
  | node a l r => exact Option.isSome_iff_exists.mp (locateMin_node_isSome ..)

private theorem stampedStep_local_push (r : LifetimeRow) {m : ℕ} (now : ℕ)
    (t : BinaryTree (Entry ℤ)) (hd : EndpointData r m) (hkeys : OnKeys t r.before)
    (hv : Valid t) (ho : Older now t) (hp : r.op.isPush = true) : LocalStep r now t := by
  have ⟨hv', ho'⟩ := stampedStep_valid r.op r.key now t hv ho
  have hbal := stampedStep_balance r.op r.key now t
  have hf : r.key ∉ r.before := fun hk => by simpa [hp] using hd.membership.mp hk
  have hstep := stampedStep_push r.op r.key now t hp
  refine ⟨?_, hv', ho', ?_, ?_, ?_, ?_, ?_, hbal⟩
  · simp only [LifetimeRow.after, hp, ↓reduceIte]
    apply push_keys r.op.isMin _ _ _ _ hkeys hf
      (fun z hz => endpoint_side hd (Finset.mem_insert_of_mem hz))
    rw [hstep]
    simp [keyList]
  · simp [hstep]
  · intro e he
    simp only [hstep, List.mem_singleton] at he
    simp [he, LifetimeRow.live]
  · simp [hstep]
  · intro e he
    rw [hstep] at he ⊢
    rw [mem_orient, mem_inorder_node] at he
    rcases he with hn | rfl | h
    · simp at hn
    · exact .inl ⟨hp, rfl, rfl⟩
    · have hm := (mem_orient ..).mp h
      have hne : e.key ≠ r.key := fun h' => hf (hkeys.mem_iff.mpr ⟨e, hm, h'⟩)
      exact .inr ⟨e, hm, rfl, by simp [hne]⟩
  · intro v hvp hn
    simp only [hstep, List.mem_singleton] at hvp
    exact (hn (hvp ▸ rfl)).elim

private theorem stampedStep_local_pop (r : LifetimeRow) {m : ℕ} (now : ℕ)
    (t : BinaryTree (Entry ℤ)) (hd : EndpointData r m) (hkeys : OnKeys t r.before)
    (hv : Valid t) (ho : Older now t) (hp : r.op.isPush = false) : LocalStep r now t := by
  have ⟨hv', ho'⟩ := stampedStep_valid r.op r.key now t hv ho
  have hbal := stampedStep_balance r.op r.key now t
  let d := r.op.isMin
  obtain ⟨e, he, _⟩ := hkeys.mem_iff.mp (hd.membership.mpr hp)
  obtain ⟨s, hs⟩ := exists_spine_of_member ((mem_orient d t e).2 he)
  have hb : s.before = orient d t := MinSpine.before_eq_orient (op := r.op) hs
  have hend := left_endpoint_is_request r hd t hkeys hp s hb
  have hstep := stampedStep_pop r.op r.key now t hp hs
  have hnodup : (keyList s.before).Nodup := hb ▸ nodup_orient d t hkeys
  have hmem (v : Entry ℤ) (hv : v ∈ s.path) : v ∈ inorder t := by
    apply (mem_orient d t v).1
    rw [← hb]
    exact mem_of_mem_leftPath (s.leftPath_before.symm ▸ hv)
  refine ⟨?_, hv', ho', ?_, ?_, ?_, ?_, ?_, hbal⟩
  · simp only [LifetimeRow.after, hp, Bool.false_eq_true, ↓reduceIte]
    apply pop_keys d _ _ _ _ hkeys
    rw [hstep]
    change keyList (orient d t) = _ :: keyList (orient d (orient d _))
    rw [orient_orient, ← hb, ← hend]
    exact s.key_inorder_stamped now
  · rw [hstep]
    exact s.nodup_path _ hnodup
  · intro v hpath
    rw [hstep] at hpath
    exact Finset.mem_insert_of_mem (hkeys.mem_iff.mpr ⟨v, hmem v hpath, rfl⟩)
  · simp [hstep, MinSpine.path, hend]
  · intro v hvNew
    rw [hstep] at hvNew ⊢
    obtain ⟨z, hz, heq, hdate⟩ := s.survivor_date now hnodup ((mem_orient ..).1 hvNew)
    exact .inr ⟨z, (mem_orient d t z).1 (hb ▸ hz), heq, hdate⟩
  · intro v hpath hne
    rw [hstep] at hpath
    have hm := hmem v hpath
    refine ⟨hm, ?_⟩
    intro z hz _ hlo hhi
    have hside : side d z.key < side d v.key := by
      have hh := endpoint_side hd (Finset.mem_insert_of_mem (hkeys.mem_iff.mpr ⟨v, hm, rfl⟩))
      change side d r.key ≤ side d v.key at hh
      cases hdir : d <;> simp [hdir, side] at hh ⊢ <;> omega
    apply dominates_of_mem_leftPath (side d) (t := orient d t) _ ((valid_orient ..).2 hv) _
      ((mem_orient d t z).2 hz) hside
    · exact (List.pairwise_map (f := Entry.key) (R := fun x y => side d x < side d y)).mp
        ((sorted_orient d t).2 hkeys.sorted)
    · rw [← hb, s.leftPath_before]
      exact hpath

/-- Every valid labeled lifetime step satisfies `LocalStep`. -/
theorem stampedStep_local (r : LifetimeRow) (m now : ℕ) (t : BinaryTree (Entry ℤ))
    (hd : EndpointData r m) (hkeys : OnKeys t r.before) (hv : Valid t) (ho : Older now t) :
    LocalStep r now t := by
  cases hp : r.op.isPush with
  | true => exact stampedStep_local_push r now t hd hkeys hv ho hp
  | false => exact stampedStep_local_pop r now t hd hkeys hv ho hp

/-! ### Elementary rotations and `SplayTree.splayMin`/`splayMax` execution -/

/-- Right rotation `g(p(a, b), c) ↦ p(a, g(b, c))`. -/
private def rotateRight : BinaryTree α → BinaryTree α
  | .node g (.node p a b) c => .node p a (.node g b c)
  | t => t

/-- Execute elementary bottom-up right zig-zig rotations (and optional final zig) to bring the
minimum to the root, returning `(rotations, tree)`. -/
private def rotateMinUp (t : BinaryTree α) : List (Frame α) → ℕ × BinaryTree α
  | [] => (0, t)
  | [(p, b)] => (1, rotateRight (.node p t b))
  | (p, b) :: (g, c) :: fs =>
    let v := rotateMinUp (rotateRight (rotateRight (.node g (.node p t b) c))) fs
    (2 + v.1, v.2)

private theorem rotateMinUp_eq_rebuild (a : α) (t : BinaryTree α) (fs : List (Frame α)) :
    rotateMinUp (.node a .nil t) fs = (fs.length, .node a .nil (rebuild id id t fs)) := by
  induction t, fs using rebuild.induct (α := α) id id with
  | case1 t => rfl
  | case2 t p b => rfl
  | case3 t p b g c fs ih =>
    simp only [id_eq] at ih
    simp only [rotateMinUp, rotateRight, ih, rebuild, List.length_cons, id_eq]
    congr 1
    omega

/-- Physical deque step executed via elementary rotations, returning `(rotations, nextTree)`. -/
private def rotationStep (op : DequeOp) (key : α) (t : BinaryTree α) : ℕ × BinaryTree α :=
  if op.isPush then (0, orient op.isMin (.node key .nil (orient op.isMin t)))
  else
    match locateMin [] (orient op.isMin t) with
    | none => (0, t)
    | some s =>
      let v := rotateMinUp (.node s.endpoint .nil s.right) s.frames
      (v.1, orient op.isMin (match v.2 with
        | .nil => .nil
        | .node _ _ r => r))

private theorem rotationStep_eq (op : DequeOp) (key : α) (t : BinaryTree α) :
    rotationStep op key t = ((step op key t).path.length - 1, (step op key t).tree) := by
  cases hp : op.isPush
  · cases hs : locateMin [] (orient op.isMin t) <;>
      simp [rotationStep, step, stepWith, hp, hs, rotateMinUp_eq_rebuild, MinSpine.path]
  · simp [rotationStep, step, stepWith, hp]

/-- Execute a single physical deque step directly using `SplayTree.splayMin` and
`SplayTree.splayMax`, returning `(rotations, nextTree)`. -/
@[expose] def dequeStep (op : DequeOp) (key : α) (t : BinaryTree α) : ℕ × BinaryTree α :=
  match op with
  | .pushMin => (0, .node key .nil t)
  | .pushMax => (0, .node key t .nil)
  | .popMin =>
    let res := SplayTree.splayMin t
    (res.rotations, match res.tree with | .nil => .nil | .node _ _ r => r)
  | .popMax =>
    let res := SplayTree.splayMax t
    (res.rotations, match res.tree with | .nil => .nil | .node _ l _ => l)

/-- `dequeStep` agrees identically with `rotationStep`. -/
private theorem dequeStep_eq_rotationStep (op : DequeOp) (key : α) (t : BinaryTree α) :
    dequeStep op key t = rotationStep op key t := by
  cases op with
  | pushMin => rfl
  | pushMax => simp [dequeStep, rotationStep, DequeOp.isPush, DequeOp.isMin, orient, mirror]
  | popMin =>
    simp only [dequeStep, rotationStep, DequeOp.isPush, DequeOp.isMin, Bool.false_eq_true,
      ↓reduceIte, orient]
    cases hs : locateMin [] t with
    | none =>
      have ht : t = .nil := by
        cases t with
        | nil => rfl
        | node a l r =>
          have := locateMin_node_isSome a l r []
          simp [hs] at this
      simp [ht]
    | some s =>
      simp [splayMin_of_locateMin hs, rotateMinUp_eq_rebuild, MinSpine.after]
  | popMax =>
    simp only [dequeStep, rotationStep, DequeOp.isPush, DequeOp.isMin, Bool.false_eq_true,
      ↓reduceIte, orient]
    cases hs : locateMin [] (mirror t) with
    | none =>
      have ht : t = .nil := by
        rw [← mirror_eq_nil_iff]
        cases hm : mirror t with
        | nil => rfl
        | node a l r =>
          have hsome := locateMin_node_isSome a l r []
          rw [← hm] at hsome
          simp [hs] at hsome
      simp [ht]
    | some s =>
      simp [splayMax_of_locateMin_mirror hs, rotateMinUp_eq_rebuild, MinSpine.after]

/-- `dequeStep` agrees with `(step op key t).path.length - 1` and `(step op key t).tree`. -/
private theorem dequeStep_eq_step (op : DequeOp) (key : α) (t : BinaryTree α) :
    dequeStep op key t = ((step op key t).path.length - 1, (step op key t).tree) :=
  (dequeStep_eq_rotationStep op key t).trans (rotationStep_eq op key t)

/-- Total edge rotations executed by `dequeStep` (`SplayTree.splayMin`/`splayMax`) on a
shape-only tree. -/
@[expose] def dequeRotations (t : BinaryTree Unit) : List DequeOp → ℕ
  | [] => 0
  | op :: ops =>
    let res := dequeStep op () t
    res.1 + dequeRotations res.2 ops

/-- Single-step search-path cost (`1` for a push, `rotations + 1` on a non-empty pop, `0` on an
empty pop). -/
@[expose] def dequeStepCost (op : DequeOp) (t : BinaryTree α) : ℕ :=
  if op.isPush then 1
  else match t with
  | .nil => 0
  | .node a l r => (dequeStep op a (.node a l r)).1 + 1

/-- Total search-path cost executed via `SplayTree.splayMin`/`splayMax` on a shape-only tree:
`1` for each push, and `rotations + 1` (`0` on empty trees) for each pop. -/
@[expose] def dequeCost (t : BinaryTree Unit) : List DequeOp → ℕ
  | [] => 0
  | op :: ops =>
    let res := dequeStep op () t
    dequeStepCost op t + dequeCost res.2 ops

/-- `dequeRotations` (via `SplayTree.splayMin`/`splayMax`) equals path-based `rotations`. -/
theorem dequeRotations_eq_rotations (t : BinaryTree Unit) (ops : List DequeOp) :
    dequeRotations t ops = rotations t ops := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
    simp only [dequeRotations, rotations, dequeStep_eq_step]
    rw [ih]

private theorem dequeStepCost_eq_step_length (op : DequeOp) (t : BinaryTree Unit) :
    dequeStepCost op t = (step op () t).path.length := by
  cases op with
  | pushMin | pushMax => simp [dequeStepCost, DequeOp.isPush, step, stepWith]
  | popMin =>
    cases t with
    | nil => simp [dequeStepCost, DequeOp.isPush, step, stepWith, orient, locateMin]
    | node a l r =>
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (locateMin_node_isSome a l r [])
      have hrot := congrArg Prod.fst (dequeStep_eq_step .popMin a (.node a l r))
      have hlen : (step .popMin a (.node a l r)).path.length =
          (step .popMin () (.node a l r)).path.length := rfl
      simp only [dequeStepCost, DequeOp.isPush, Bool.false_eq_true, ↓reduceIte]
      rw [hrot, ← hlen]
      simp [step, stepWith, orient, hs, MinSpine.path, DequeOp.isPush, DequeOp.isMin]
  | popMax =>
    cases t with
    | nil => simp [dequeStepCost, DequeOp.isPush, step, stepWith, orient, mirror, locateMin]
    | node a l r =>
      obtain ⟨s, hs⟩ :=
        Option.isSome_iff_exists.mp (locateMin_node_isSome a (mirror r) (mirror l) [])
      have hrot := congrArg Prod.fst (dequeStep_eq_step .popMax a (.node a l r))
      have hlen : (step .popMax a (.node a l r)).path.length =
          (step .popMax () (.node a l r)).path.length := rfl
      simp only [dequeStepCost, DequeOp.isPush, Bool.false_eq_true, ↓reduceIte]
      rw [hrot, ← hlen]
      simp [step, stepWith, orient, mirror, hs, MinSpine.path, DequeOp.isPush, DequeOp.isMin]

/-- `dequeCost` (via `SplayTree.splayMin`/`splayMax`) equals path-based `cost`. -/
theorem dequeCost_eq_cost (t : BinaryTree Unit) (ops : List DequeOp) :
    dequeCost t ops = cost t ops := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
    simp only [dequeCost, cost, dequeStepCost_eq_step_length, dequeStep_eq_step]
    rw [ih]

/-- Total edge rotations executed by `dequeStep` (`SplayTree.splayMin`/`splayMax`) on a keyed
`BinaryTree α`. -/
@[expose] def keyedDequeRotations (t : BinaryTree α) : List (DequeOp × α) → ℕ
  | [] => 0
  | (op, key) :: ops =>
    let res := dequeStep op key t
    res.1 + keyedDequeRotations res.2 ops

/-- Total search-path cost executed via `SplayTree.splayMin`/`splayMax` on a keyed
`BinaryTree α`. -/
@[expose] def keyedDequeCost (t : BinaryTree α) : List (DequeOp × α) → ℕ
  | [] => 0
  | (op, key) :: ops =>
    let res := dequeStep op key t
    dequeStepCost op t + keyedDequeCost res.2 ops

private theorem shape_step (op : DequeOp) (key : α) (t : BinaryTree α) :
    ((step op key t).path.length, shape (step op key t).tree) =
      ((step op () (shape t)).path.length, (step op () (shape t)).tree) := by
  have h := map_stepWith (fun _ : α => ()) id id (fun _ => rfl) (fun _ => rfl) op key t
  have h1 := congrArg (fun v => v.path.length) h
  have h2 := congrArg Visit.tree h
  simp only [Visit.map, List.length_map, step] at h1 h2
  exact Prod.ext h1 h2

private theorem shape_dequeStep (op : DequeOp) (key : α) (t : BinaryTree α) :
    ((dequeStep op key t).1, shape (dequeStep op key t).2) =
      ((dequeStep op () (shape t)).1, (dequeStep op () (shape t)).2) := by
  rw [dequeStep_eq_step, dequeStep_eq_step]
  have h := shape_step op key t
  have h1 : (step op key t).path.length - 1 = (step op () (shape t)).path.length - 1 :=
    congrArg (fun p => p.1 - 1) h
  have h2 : shape (step op key t).tree = (step op () (shape t)).tree :=
    congrArg Prod.snd h
  exact Prod.ext h1 h2

private theorem shape_dequeStepCost (op : DequeOp) (t : BinaryTree α) :
    dequeStepCost op t = dequeStepCost op (shape t) := by
  cases op with
  | pushMin | pushMax => rfl
  | popMin | popMax =>
    cases t with
    | nil => rfl
    | node a l r =>
      simp only [dequeStepCost, DequeOp.isPush, Bool.false_eq_true, ↓reduceIte, shape,
        BinaryTree.map]
      have h1 := congrArg Prod.fst (shape_dequeStep .popMin a (.node a l r))
      have h2 := congrArg Prod.fst (shape_dequeStep .popMax a (.node a l r))
      simp only [shape, BinaryTree.map] at h1 h2
      first | exact congrArg (· + 1) h1 | exact congrArg (· + 1) h2

/-- Keyed `keyedDequeRotations` depends only on the tree shape and operation words. -/
theorem keyedDequeRotations_eq (t : BinaryTree α) (ops : List (DequeOp × α)) :
    keyedDequeRotations t ops = dequeRotations (shape t) (ops.map Prod.fst) := by
  induction ops generalizing t with
  | nil => rfl
  | cons o ops ih =>
    rcases o with ⟨op, key⟩
    simp only [keyedDequeRotations, List.map_cons, dequeRotations]
    have h := shape_dequeStep op key t
    have h1 : (dequeStep op key t).1 = (dequeStep op () (shape t)).1 := congrArg Prod.fst h
    have h2 : shape (dequeStep op key t).2 = (dequeStep op () (shape t)).2 := congrArg Prod.snd h
    rw [h1, ih, h2]

/-- Keyed `keyedDequeCost` depends only on the tree shape and operation words. -/
theorem keyedDequeCost_eq (t : BinaryTree α) (ops : List (DequeOp × α)) :
    keyedDequeCost t ops = dequeCost (shape t) (ops.map Prod.fst) := by
  induction ops generalizing t with
  | nil => rfl
  | cons o ops ih =>
    rcases o with ⟨op, key⟩
    simp only [keyedDequeCost, List.map_cons, dequeCost]
    have h : shape (dequeStep op key t).2 = (dequeStep op () (shape t)).2 :=
      congrArg Prod.snd (shape_dequeStep op key t)
    rw [shape_dequeStepCost, ih, h]

end Cslib.DataStructure.SplayTree.Deque
