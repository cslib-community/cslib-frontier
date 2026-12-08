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

This module defines physical and stamped splay deque executions (`Visit`, `step`,
`stampedStep`, `cost`, `rotations`, `stampedRun`), proves initial labeling, validity/potential
preservation, and the local execution invariant `LocalStep` (`stampedStep_local`), and bridges
the path-based execution directly to `SplayTree.splayMin`/`SplayTree.splayMax` via `dequeStep`,
`dequeRotations`, and `dequeCost`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.Visit`, `step`, `stampedStep`:
  endpoint-oriented push and pop steps.
* `Cslib.DataStructure.SplayTree.Deque.cost`, `rotations`, `shape`, `stampedRun`: shape-only
  search-path cost, rotation count, and stamped execution trace.
* `Cslib.DataStructure.SplayTree.Deque.dequeStep`, `dequeRotations`, `dequeCost`,
  `keyedDequeRotations`, `keyedDequeCost`: deque execution defined directly via
  `Cslib.DataStructure.SplayTree.splayMin` and `Cslib.DataStructure.SplayTree.splayMax`.
* `Cslib.DataStructure.SplayTree.Deque.OnKeys`, `LocalStep`: key-set invariants and certified local
  step contract.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.stampedRun_cost`: total path length of a stamped run
  equals `cost (shape t) (rows.map KeyedOp.op)`.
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
private def orient (atMin : Bool) (t : BinaryTree α) : BinaryTree α :=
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
private def Visit.map (f : α → β) (v : Visit α) : Visit β :=
  ⟨v.path.map f, v.tree.map f⟩

/-- Interpret one `DequeOp` using custom parent/grandparent stamping functions for zig-zig
pairs. -/
private def stepWith (p g : α → α) (op : DequeOp) (fresh : α) (t : BinaryTree α) : Visit α :=
  if op.isPush then
    ⟨[fresh], orient op.isMin (.node fresh .nil (orient op.isMin t))⟩
  else
    match locateMin [] (orient op.isMin t) with
    | none => ⟨[], t⟩
    | some s => ⟨s.path, orient op.isMin (rebuild p g s.right s.frames)⟩

/-- Unstamped splay deque step. -/
def step (op : DequeOp) (fresh : α) (t : BinaryTree α) : Visit α :=
  stepWith id id op fresh t

/-- Date- and eligibility-stamped splay deque step at timestamp `now`. -/
def stampedStep (op : DequeOp) (fresh : α) (now : ℕ) (t : BinaryTree (Entry α)) :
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
def cost (t : BinaryTree Unit) : List DequeOp → ℕ
  | [] => 0
  | op :: ops =>
    let v := step op () t
    v.path.length + cost v.tree ops

/-- Total edge-rotation count of executing `ops` on a shape-only tree `t`. -/
def rotations (t : BinaryTree Unit) : List DequeOp → ℕ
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
def stampedRun (now : ℕ) (t : BinaryTree (Entry α)) :
    List (KeyedOp α) → List (Visit (Entry α))
  | [] => []
  | ⟨op, key⟩ :: rows =>
    let v := stampedStep op key now t
    v :: stampedRun (now + 1) v.tree rows

/-- On an empty command list, `stampedRun` emits `[]`. -/
@[simp] theorem stampedRun_nil (now : ℕ) (t : BinaryTree (Entry α)) :
    stampedRun now t ([] : List (KeyedOp α)) = [] := by rfl

/-- On a nonempty command list, `stampedRun` executes `stampedStep` on the head command. -/
@[simp] theorem stampedRun_cons (now : ℕ) (t : BinaryTree (Entry α))
    (op : DequeOp) (key : α) (rows : List (KeyedOp α)) :
    stampedRun now t (⟨op, key⟩ :: rows) =
      let v := stampedStep op key now t
      v :: stampedRun (now + 1) v.tree rows := by rfl

/-- Total visited-path length along a stamped run equals `cost` on the tree shape. -/
theorem stampedRun_cost (now : ℕ) (t : BinaryTree (Entry α)) (rows : List (KeyedOp α)) :
    ((stampedRun now t rows).map fun v => v.path.length).sum =
      cost (shape t) (rows.map KeyedOp.op) := by
  induction rows generalizing now t with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨op, key⟩
    simp only [stampedRun, List.map_cons, List.sum_cons, cost, ih]
    have h := map_stampedStep (fun _ : α => ()) op key now t
    have hp := congrArg (fun v => v.path.length) h
    have ht := congrArg Visit.tree h
    simp only [Visit.map, List.length_map, Function.comp_def] at hp ht
    exact congrArg₂ (· + ·) hp (congrArg (fun u => cost u (rows.map KeyedOp.op)) ht)

private theorem MinSpine.key_inorder_stamped (s : MinSpine (Entry α)) (now : ℕ) :
    (inorder s.before).map Entry.key =
      s.endpoint.key :: (inorder (s.stampedAfter now)).map Entry.key := by
  have he : (s.stampedAfter now).map Entry.key = (s.map Entry.key).after :=
    s.map_stampedAfter id now
  have hp := (s.map Entry.key).inorder_before
  rw [MinSpine.map_before, ← he, inorder_map, inorder_map] at hp
  exact hp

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
  | nil => exact ⟨trivial, by simp [Older, Stamped.OlderBy, BinaryTree.map], rfl⟩
  | node a l r hl hr =>
    refine ⟨⟨hl.1, hr.1, ?_⟩, older_node_iff.mpr ⟨Nat.zero_lt_one, hl.2.1, hr.2.1⟩, ?_⟩
    · rintro z (hz | hz)
      · exact ⟨by have := hl.2.1 _ hz; change _ ≤ 0; omega, by simp [initialEntry]⟩
      · exact ⟨by have := hr.2.1 _ hz; change _ ≤ 0; omega, by simp [initialEntry]⟩
    · simp only [BinaryTree.map, potential, Stamped.treeFlagSum, initialEntry]
      rw [show Stamped.treeFlagSum Entry.eligible (BinaryTree.map initialEntry l) = 0 from hl.2.2,
        show Stamped.treeFlagSum Entry.eligible (BinaryTree.map initialEntry r) = 0 from hr.2.2]
      rfl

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
    older_node_iff.mpr
      ⟨Nat.lt_succ_self _, by simp [Older, Stamped.OlderBy], older_mono ht (by omega)⟩⟩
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
  | true =>
    rw [stampedStep_push _ _ _ _ hp, potential_orient]
    have hpNode :
        potential (.node (⟨key, now, false⟩ : Entry α) .nil (orient op.isMin t)) =
          potential t := by
      rw [← potential_orient op.isMin t]
      simp [potential, Stamped.treeFlagSum]
    have hlen :
        ([({ key := key, date := now, eligible := false } : Entry α)].filter
          Entry.eligible).length = 0 := rfl
    rw [hpNode, hlen]
    omega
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
private def keyList (t : BinaryTree (Entry ℤ)) : List ℤ :=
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
  | true => simpa [he, side, LifetimeRow.cmd] using h.allowed.min_le he z hz
  | false => simpa [he, side, LifetimeRow.cmd] using h.allowed.le_max he z hz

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
    exact hd.allowed.membership.mpr hp
  rcases List.mem_cons.mp hrMem with heq | htail
  · exact heq.symm
  · exact ((ho.1 _ htail).not_ge (endpoint_side hd heLive)).elim

private theorem exists_spine_of_member {t : BinaryTree α} {v : α} (h : v ∈ inorder t) :
    ∃ s, locateMin [] t = some s := by
  cases t with
  | nil => simp at h
  | node a l r => exact Option.isSome_iff_exists.mp (locateMin_node_isSome ..)

/-- Every valid labeled lifetime step satisfies `LocalStep`. -/
theorem stampedStep_local (r : LifetimeRow) (m now : ℕ) (t : BinaryTree (Entry ℤ))
    (hd : EndpointData r m) (hkeys : OnKeys t r.before) (hv : Valid t) (ho : Older now t) :
    LocalStep r now t := by
  obtain ⟨hv', ho'⟩ := stampedStep_valid r.op r.key now t hv ho
  have hbal := stampedStep_balance r.op r.key now t
  cases hp : r.op.isPush with
  | true =>
    have hf : r.key ∉ r.before := mt hd.allowed.membership.mp (by simp [LifetimeRow.cmd, hp])
    have hstep := stampedStep_push r.op r.key now t hp
    refine ⟨?_, hv', ho', by simp [hstep], ?_, by simp [hstep], ?_, ?_, hbal⟩
    · simp only [LifetimeRow.after, LifetimeRow.cmd, KeyedOp.next, hp, ↓reduceIte]
      exact push_keys r.op.isMin _ _ _ _ hkeys hf
        (fun _ hz => endpoint_side hd (Finset.mem_insert_of_mem hz)) (by simp [hstep, keyList])
    · intro e he
      simp only [hstep, List.mem_singleton] at he
      simp [he, LifetimeRow.live, LifetimeRow.cmd, KeyedOp.live]
    · intro e he
      rw [hstep] at he ⊢
      rw [mem_orient, mem_inorder_node] at he
      rcases he with hn | rfl | h
      · simp at hn
      · exact .inl ⟨hp, rfl, rfl⟩
      · have hm := (mem_orient ..).mp h
        exact .inr ⟨e, hm, rfl,
          by simp [show e.key ≠ r.key from fun h' => hf (hkeys.mem_iff.mpr ⟨e, hm, h'⟩)]⟩
    · intro v hvp hn
      simp only [hstep, List.mem_singleton] at hvp
      exact (hn (hvp ▸ rfl)).elim
  | false =>
    let d := r.op.isMin
    obtain ⟨e, he, _⟩ := hkeys.mem_iff.mp (hd.allowed.membership.mpr hp)
    obtain ⟨s, hs⟩ := exists_spine_of_member ((mem_orient d t e).2 he)
    have hb : s.before = orient d t := MinSpine.before_eq_orient hs
    have hend := left_endpoint_is_request r hd t hkeys hp s hb
    have hstep := stampedStep_pop r.op r.key now t hp hs
    have hpath : (stampedStep r.op r.key now t).path = s.path := congrArg Visit.path hstep
    have htree : (stampedStep r.op r.key now t).tree = orient d (s.stampedAfter now) :=
      congrArg Visit.tree hstep
    have hnodup : (keyList s.before).Nodup := hb ▸ nodup_orient d t hkeys
    have hmem (v : Entry ℤ) (hv : v ∈ s.path) : v ∈ inorder t :=
      (mem_orient d t v).1 (hb ▸ mem_of_mem_leftPath (s.leftPath_before.symm ▸ hv))
    refine ⟨?_, hv', ho', hpath ▸ s.nodup_path _ hnodup,
      fun v hv => Finset.mem_insert_of_mem (hkeys.mem_iff.mpr ⟨v, hmem v (hpath ▸ hv), rfl⟩),
      by simp [hpath, MinSpine.path, hend], ?_, ?_, hbal⟩
    · simp only [LifetimeRow.after, LifetimeRow.cmd, KeyedOp.next, hp, Bool.false_eq_true,
        ↓reduceIte]
      apply pop_keys d _ _ _ _ hkeys
      rw [htree, orient_orient, ← hb, ← hend]
      exact s.key_inorder_stamped now
    · intro v hvNew
      obtain ⟨z, hz, heq, hdate⟩ := s.survivor_date now hnodup ((mem_orient ..).1 (htree ▸ hvNew))
      exact .inr ⟨z, (mem_orient d t z).1 (hb ▸ hz), heq, hpath ▸ hdate⟩
    · intro v hpv hne
      have hm := hmem v (hpath ▸ hpv)
      refine ⟨hm, fun z hz _ hlo hhi => ?_⟩
      have hh := endpoint_side hd (Finset.mem_insert_of_mem (hkeys.mem_iff.mpr ⟨v, hm, rfl⟩))
      have hside : side d z.key < side d v.key := by
        cases hdir : d <;> simp [d, hdir, side] at hh ⊢ <;> omega
      exact dominates_of_mem_leftPath (side d) (t := orient d t)
        ((List.pairwise_map (f := Entry.key) (R := fun x y => side d x < side d y)).mp
          ((sorted_orient d t).2 hkeys.sorted))
        ((valid_orient ..).2 hv) (hb ▸ s.leftPath_before.symm ▸ hpath ▸ hpv)
        ((mem_orient d t z).2 hz) hside

/-! ### Direct execution via `SplayTree.splayMin`/`splayMax` -/

/-- Execute a single physical deque step directly using `SplayTree.splayMin` and
`SplayTree.splayMax`, returning a `SplayTree.SplayResult` (`{ tree, rotations }`). Pushes insert
`key`, while pops ignore `key` and splay and remove the tree's minimum or maximum node directly. -/
@[expose] def dequeStep (op : DequeOp) (key : α) (t : BinaryTree α) : SplayTree.SplayResult α :=
  match op with
  | .pushMin => ⟨.node key .nil t, 0⟩
  | .pushMax => ⟨.node key t .nil, 0⟩
  | .popMin =>
    let res := SplayTree.splayMin t
    ⟨(match res.tree with | .nil => .nil | .node _ _ r => r), res.rotations⟩
  | .popMax =>
    let res := SplayTree.splayMax t
    ⟨(match res.tree with | .nil => .nil | .node _ l _ => l), res.rotations⟩

/-- `dequeStep` agrees with `(step op key t).tree` and `(step op key t).path.length - 1`. -/
private theorem dequeStep_eq_step (op : DequeOp) (key : α) (t : BinaryTree α) :
    dequeStep op key t = ⟨(step op key t).tree, (step op key t).path.length - 1⟩ := by
  cases op with
  | pushMin => rfl
  | pushMax => simp [dequeStep, step, stepWith, DequeOp.isPush, DequeOp.isMin, orient, mirror]
  | popMin =>
    cases t with
    | nil => rfl
    | node a l r =>
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (locateMin_node_isSome a l r [])
      simp [dequeStep, step, stepWith, DequeOp.isPush, DequeOp.isMin, orient, hs,
        splayMin_of_locateMin hs, MinSpine.path, MinSpine.after]
  | popMax =>
    cases t with
    | nil => rfl
    | node a l r =>
      obtain ⟨s, hs⟩ :=
        Option.isSome_iff_exists.mp (locateMin_node_isSome a (mirror r) (mirror l) [])
      have hmax := splayMax_of_locateMin_mirror (t := .node a l r) hs
      simp [dequeStep, step, stepWith, DequeOp.isPush, DequeOp.isMin, orient, hs, hmax,
        MinSpine.path, MinSpine.after]

/-- Total edge rotations executed by `dequeStep` (`SplayTree.splayMin`/`splayMax`) on a
shape-only tree. -/
@[expose] def dequeRotations (t : BinaryTree Unit) : List DequeOp → ℕ
  | [] => 0
  | op :: ops =>
    let res := dequeStep op () t
    res.rotations + dequeRotations res.tree ops

/-- Total search-path cost executed via `SplayTree.splayMin`/`splayMax` on a shape-only tree:
`1` for each push, and `rotations + 1` (`0` on empty trees) for each pop. -/
@[expose] def dequeCost (t : BinaryTree Unit) : List DequeOp → ℕ
  | [] => 0
  | op :: ops =>
    let res := dequeStep op () t
    (if op.isPush then 1 else match t with | .nil => 0 | .node .. => res.rotations + 1) +
      dequeCost res.tree ops

/-- `dequeRotations` (via `SplayTree.splayMin`/`splayMax`) equals path-based `rotations`. -/
theorem dequeRotations_eq_rotations (t : BinaryTree Unit) (ops : List DequeOp) :
    dequeRotations t ops = rotations t ops := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
    simp only [dequeRotations, rotations, dequeStep_eq_step]
    rw [ih]

private theorem dequeStep_visits_eq_length (op : DequeOp) (key : α) (t : BinaryTree α) :
    (if op.isPush then 1
      else match t with | .nil => 0 | .node .. => (dequeStep op key t).rotations + 1) =
      (step op key t).path.length := by
  have hrot := congrArg SplayTree.SplayResult.rotations (dequeStep_eq_step op key t)
  rw [hrot]
  cases op with
  | pushMin | pushMax => simp [DequeOp.isPush, step, stepWith]
  | popMin =>
    cases t with
    | nil => simp [DequeOp.isPush, step, stepWith, orient, locateMin]
    | node a l r =>
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (locateMin_node_isSome a l r [])
      simp [DequeOp.isPush, DequeOp.isMin, step, stepWith, orient, hs, MinSpine.path]
  | popMax =>
    cases t with
    | nil => simp [DequeOp.isPush, step, stepWith, orient, mirror, locateMin]
    | node a l r =>
      obtain ⟨s, hs⟩ :=
        Option.isSome_iff_exists.mp (locateMin_node_isSome a (mirror r) (mirror l) [])
      simp [DequeOp.isPush, DequeOp.isMin, step, stepWith, orient, mirror, hs, MinSpine.path]

/-- `dequeCost` (via `SplayTree.splayMin`/`splayMax`) equals path-based `cost`. -/
theorem dequeCost_eq_cost (t : BinaryTree Unit) (ops : List DequeOp) :
    dequeCost t ops = cost t ops := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
    dsimp only [dequeCost, cost]
    have hv := dequeStep_visits_eq_length op () t
    cases hp : op.isPush <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hv ⊢
    · cases t <;> dsimp only at hv ⊢ <;> rw [hv, dequeStep_eq_step, ih]
    · rw [hv, dequeStep_eq_step, ih]

/-- Total edge rotations executed by `dequeStep` (`SplayTree.splayMin`/`splayMax`) on a keyed
`BinaryTree α`. Pushes insert `KeyedOp.key`, while pops ignore `KeyedOp.key` and pop the tree's
minimum or maximum node directly (`dequeRotations` on `shape t`). -/
@[expose] def keyedDequeRotations (t : BinaryTree α) : List (KeyedOp α) → ℕ
  | [] => 0
  | ⟨op, key⟩ :: ops =>
    let res := dequeStep op key t
    res.rotations + keyedDequeRotations res.tree ops

/-- Total search-path cost executed via `SplayTree.splayMin`/`splayMax` on a keyed
`BinaryTree α`. Pushes insert `KeyedOp.key`, while pops ignore `KeyedOp.key` and pop the tree's
minimum or maximum node directly (`dequeCost` on `shape t`). -/
@[expose] def keyedDequeCost (t : BinaryTree α) : List (KeyedOp α) → ℕ
  | [] => 0
  | ⟨op, key⟩ :: ops =>
    let res := dequeStep op key t
    (if op.isPush then 1 else match t with | .nil => 0 | .node .. => res.rotations + 1) +
      keyedDequeCost res.tree ops

private theorem shape_step (op : DequeOp) (key : α) (t : BinaryTree α) :
    ((step op key t).path.length, shape (step op key t).tree) =
      ((step op () (shape t)).path.length, (step op () (shape t)).tree) := by
  have h := map_stepWith (fun _ : α => ()) id id (fun _ => rfl) (fun _ => rfl) op key t
  have h1 := congrArg (fun v => v.path.length) h
  have h2 := congrArg Visit.tree h
  simp only [Visit.map, List.length_map, step] at h1 h2
  exact Prod.ext h1 h2

private theorem shape_dequeStep (op : DequeOp) (key : α) (t : BinaryTree α) :
    (shape (dequeStep op key t).tree, (dequeStep op key t).rotations) =
      ((dequeStep op () (shape t)).tree, (dequeStep op () (shape t)).rotations) := by
  rw [dequeStep_eq_step, dequeStep_eq_step]
  have h := shape_step op key t
  exact Prod.ext (congrArg Prod.snd h) (congrArg (fun p => p.1 - 1) h)

private theorem shape_dequeStep_tree (op : DequeOp) (key : α) (t : BinaryTree α) :
    shape (dequeStep op key t).tree = (dequeStep op () (shape t)).tree :=
  congrArg Prod.fst (shape_dequeStep op key t)

private theorem shape_dequeStep_rotations (op : DequeOp) (key : α) (t : BinaryTree α) :
    (dequeStep op key t).rotations = (dequeStep op () (shape t)).rotations :=
  congrArg Prod.snd (shape_dequeStep op key t)

/-- Keyed `keyedDequeRotations` depends only on the tree shape and operation words. -/
theorem keyedDequeRotations_eq (t : BinaryTree α) (ops : List (KeyedOp α)) :
    keyedDequeRotations t ops = dequeRotations (shape t) (ops.map KeyedOp.op) := by
  induction ops generalizing t with
  | nil => rfl
  | cons o ops ih =>
    simp only [keyedDequeRotations, List.map_cons, dequeRotations, ih]
    rw [shape_dequeStep_rotations, shape_dequeStep_tree]

/-- Keyed `keyedDequeCost` depends only on the tree shape and operation words. -/
theorem keyedDequeCost_eq (t : BinaryTree α) (ops : List (KeyedOp α)) :
    keyedDequeCost t ops = dequeCost (shape t) (ops.map KeyedOp.op) := by
  induction ops generalizing t with
  | nil => rfl
  | cons o ops ih =>
    simp only [keyedDequeCost, List.map_cons, dequeCost, ih, shape_dequeStep_tree]
    cases o.op <;> cases t <;>
      first | rfl | exact congrArg (· + 1 + dequeCost _ _) (shape_dequeStep_rotations ..)

end Cslib.DataStructure.SplayTree.Deque
