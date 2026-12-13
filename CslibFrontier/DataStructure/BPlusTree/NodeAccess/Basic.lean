/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BPlusTree.Basic
public import CslibFrontier.Foundations.Data.PFunctor.Free.Eval

/-!
# Linked-leaf page-read oracle model for B+-trees

Read-only B+-tree queries in a page-read oracle model built on `PFunctor.FreeM`, following the
classic B+-tree organization of [Comer][Comer1979], Section 3 ("B+-Trees", Figure 13, pp. 129–130),
where all data entries live in leaf pages linked left-to-right into a sequence set and interior
pages store only separator keys and child handles.

Every node (including the empty leaf `BPlusTree.leaf []`, which has height `1`) is represented by
an abstract handle `h : H`. No program parametric in `H` can inspect a page's entries, separators,
child handles, or next-leaf link without issuing a `readNode h` query against a stateless
`Store α β H` oracle, so `PFunctor.FreeM.countQueries` structurally counts page reads.

## Main definitions

* `Cslib.DataStructure.BPlusTree.NodeAccess.PageBranch`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.NodeView`: interior `(key, child)` branch and page
  contents (`NodeView.leaf entries next` with optional next-leaf link, or `NodeView.node first
  rest`).
* `Cslib.DataStructure.BPlusTree.NodeAccess.nodeQuery`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.NodeM`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.Store`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.readNode`: polynomial query signature, program monad,
  stateless store oracle, and unit-cost single-page read operation.
* `Cslib.DataStructure.BPlusTree.NodeAccess.DenotesLinked`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.DenotesBranches`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.Denotes`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.LeafChain`: structural denotation relating a store and
  root handle to a pure `BPlusTree α β` together with its left-to-right linked leaf chain.
* `Cslib.DataStructure.BPlusTree.NodeAccess.canonicalStore`: canonical `ℕ`-indexed store realizing
  every `BPlusTree α β` with linked leaves at root handle `0`.

## Main results

* `Cslib.DataStructure.BPlusTree.NodeAccess.LeafChain.append`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.DenotesLinked.leafChain`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.Denotes.leafChain`: leaf-chain composition and
  extraction from tree denotation.
* `Cslib.DataStructure.BPlusTree.NodeAccess.denotes_canonicalStore`: every `BPlusTree α β` is
  denoted by root handle `0` in `canonicalStore tr`.
* `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_descent_le_fuel`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.descent_spec_of_step`: shared fuel-bound and
  `DenotesLinked` specification induction schemes for single-path root-to-leaf descents.

## References

* [R. Bayer and E. McCreight, *Organization and Maintenance of Large Ordered
  Indexes*][BayerMcCreight1972]
* [D. Comer, *The Ubiquitous B-Tree*][Comer1979], Section 3 ("B-Tree Variants", "B+-Trees",
  Figure 13), pp. 129–130.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]
-/

public section

namespace Cslib.DataStructure.BPlusTree.NodeAccess

open PFunctor.FreeM

section Model

variable {α β H : Type}

/-- Branch in an interior B+-tree page: separator `key` and handle `child` of the subtree whose
keys are at least `key`. -/
structure PageBranch (α H : Type) where
  /-- Separator key. -/
  key : α
  /-- Handle of the child page following `key`. -/
  child : H
  deriving DecidableEq, Repr

/-- Contents of one B+-tree page: either a `leaf` storing key-value entries and an optional `next`
leaf handle, or an interior `node` storing a `first` child handle and ordered `(key, child)`
branches. -/
inductive NodeView (α β H : Type) where
  /-- Leaf page holding sorted entries and an optional handle to the next leaf in key order. -/
  | leaf (entries : List (α × β)) (next : Option H)
  /-- Interior index page holding a first child handle and ordered `(separator, child)` pairs. -/
  | node (first : H) (rest : List (PageBranch α H))
  deriving DecidableEq, Repr

/-- Polynomial query signature reading one B+-tree page by its handle `h : H`. -/
abbrev nodeQuery (α β H : Type) : PFunctor.{0, 0} := ⟨H, fun _ => NodeView α β H⟩

/-- Read-only external-memory computation over `nodeQuery α β H`. -/
abbrev NodeM (α β H γ : Type) : Type := (nodeQuery α β H).FreeM γ

/-- Stateless page store mapping each handle to its `NodeView`. -/
abbrev Store (α β H : Type) : Type := H → NodeView α β H

/-- Issue one page-read query for handle `h : H`. -/
@[expose] def readNode (h : H) : NodeM α β H (NodeView α β H) :=
  PFunctor.FreeM.lift h

@[simp] theorem eval_readNode (s : Store α β H) (h : H) :
    eval s (readNode h) = s h := rfl

@[simp] theorem countQueries_readNode (s : Store α β H) (h : H) :
    countQueries s (readNode h) = 1 := rfl

/-! ### Linked-leaf denotation -/

mutual
/-- `DenotesLinked s h tr firstLeaf after` holds when handle `h` in store `s` represents `tr`,
whose leftmost leaf is at handle `firstLeaf`, whose internal leaves are linked left-to-right via
`NodeView.leaf _ next`, and whose rightmost leaf has `next = after`. -/
def DenotesLinked (s : Store α β H) (h : H) : BPlusTree α β → H → Option H → Prop
  | .leaf entries, fl, after => s h = .leaf entries after ∧ fl = h
  | .node first rest, fl, after =>
    ∃ f rs, s h = .node f rs ∧ DenotesBranches s f first rs rest fl after
termination_by tr => sizeOf tr

/-- Branch-by-branch linked denotation of an interior page's `first` child handle and `rest`
branches, threading each subtree's rightmost leaf to the next subtree's leftmost leaf. -/
def DenotesBranches (s : Store α β H) (f : H) (first : BPlusTree α β) :
    List (PageBranch α H) → List (BPlusTree.Branch α β) → H → Option H → Prop
  | [], [], fl, after => DenotesLinked s f first fl after
  | [], _ :: _, _, _ => False
  | _ :: _, [], _, _ => False
  | ⟨k, ch⟩ :: rs, (k', c) :: rest, fl, after =>
    k = k' ∧ ∃ fl_c, DenotesLinked s f first fl (some fl_c) ∧
      DenotesBranches s ch c rs rest fl_c after
termination_by _ rest => sizeOf first + sizeOf rest
end

/-- `Denotes s root tr` holds when root handle `root` in store `s` represents `tr : BPlusTree α β`
with its leaves linked left-to-right ending in `none`. -/
@[expose] def Denotes (s : Store α β H) (root : H) (tr : BPlusTree α β) : Prop :=
  ∃ firstLeaf, DenotesLinked s root tr firstLeaf none

theorem denotesLinked_leaf_iff (s : Store α β H) (h : H) (entries : List (α × β))
    (fl : H) (after : Option H) :
    DenotesLinked s h (.leaf entries) fl after ↔ s h = .leaf entries after ∧ fl = h := by
  rw [DenotesLinked]

theorem denotesLinked_node_iff (s : Store α β H) (h : H) (first : BPlusTree α β)
    (rest : List (BPlusTree.Branch α β)) (fl : H) (after : Option H) :
    DenotesLinked s h (.node first rest) fl after ↔
      ∃ f rs, s h = .node f rs ∧ DenotesBranches s f first rs rest fl after := by
  rw [DenotesLinked]

theorem denotesBranches_nil_iff (s : Store α β H) (f : H) (first : BPlusTree α β)
    (fl : H) (after : Option H) :
    DenotesBranches s f first [] [] fl after ↔ DenotesLinked s f first fl after := by
  rw [DenotesBranches]

@[simp] theorem denotesBranches_nil_cons (s : Store α β H) (f : H) (first : BPlusTree α β)
    (e : BPlusTree.Branch α β) (rest : List (BPlusTree.Branch α β)) (fl : H) (after : Option H) :
    ¬ DenotesBranches s f first [] (e :: rest) fl after := by
  cases e; rw [DenotesBranches]; exact id

@[simp] theorem denotesBranches_cons_nil (s : Store α β H) (f : H) (first : BPlusTree α β)
    (b : PageBranch α H) (rs : List (PageBranch α H)) (fl : H) (after : Option H) :
    ¬ DenotesBranches s f first (b :: rs) [] fl after := by
  obtain ⟨_, _⟩ := b; rw [DenotesBranches]; exact id

theorem denotesBranches_cons_cons_iff (s : Store α β H) (f : H) (first : BPlusTree α β)
    (k k' : α) (ch : H) (c : BPlusTree α β) (rs : List (PageBranch α H))
    (rest : List (BPlusTree.Branch α β)) (fl : H) (after : Option H) :
    DenotesBranches s f first (⟨k, ch⟩ :: rs) ((k', c) :: rest) fl after ↔
      k = k' ∧ ∃ fl_c, DenotesLinked s f first fl (some fl_c) ∧
        DenotesBranches s ch c rs rest fl_c after := by
  rw [DenotesBranches]

/-- Induction principle for `DenotesBranches`. -/
@[elab_as_elim]
theorem DenotesBranches.induction {s : Store α β H}
    {motive : (f : H) → (first : BPlusTree α β) → (rs : List (PageBranch α H)) →
      (rest : List (BPlusTree.Branch α β)) → (fl : H) → (after : Option H) →
      DenotesBranches s f first rs rest fl after → Prop}
    (nil : ∀ f first fl after (hd : DenotesLinked s f first fl after),
      motive f first [] [] fl after ((denotesBranches_nil_iff s f first fl after).mpr hd))
    (cons : ∀ f first k ch c rs rest fl fl_c after
      (hdf : DenotesLinked s f first fl (some fl_c))
      (hdr : DenotesBranches s ch c rs rest fl_c after),
      motive ch c rs rest fl_c after hdr →
        motive f first (⟨k, ch⟩ :: rs) ((k, c) :: rest) fl after
          ((denotesBranches_cons_cons_iff s f first k k ch c rs rest fl after).mpr
            ⟨rfl, fl_c, hdf, hdr⟩))
    {f : H} {first : BPlusTree α β} {rs : List (PageBranch α H)}
    {rest : List (BPlusTree.Branch α β)} {fl : H} {after : Option H}
    (h : DenotesBranches s f first rs rest fl after) :
    motive f first rs rest fl after h := by
  induction rs generalizing f first rest fl with
  | nil =>
    cases rest with
    | nil => exact nil f first fl after ((denotesBranches_nil_iff s f first fl after).mp h)
    | cons e rest => exact (denotesBranches_nil_cons s f first e rest fl after h).elim
  | cons b rs ih =>
    obtain ⟨k, ch⟩ := b
    cases rest with
    | nil => exact (denotesBranches_cons_nil s f first ⟨k, ch⟩ rs fl after h).elim
    | cons e rest =>
      obtain ⟨k', c⟩ := e
      obtain ⟨rfl, fl_c, hdf, hdr⟩ :=
        (denotesBranches_cons_cons_iff s f first k k' ch c rs rest fl after).mp h
      exact cons f first k ch c rs rest fl fl_c after hdf hdr (ih hdr)

/-! ### Linked leaf chains -/

/-- `LeafChain s cur ls after` holds when following `NodeView.leaf _ next` pointers starting at
optional handle `cur` reads the exact leaf entry lists `ls` in order and terminates at `after`. -/
@[expose] def LeafChain (s : Store α β H) : Option H → List (List (α × β)) → Option H → Prop
  | cur, [], after => cur = after
  | none, _ :: _, _ => False
  | some h, entries :: rest, after =>
    ∃ nxt, s h = .leaf entries nxt ∧ LeafChain s nxt rest after

/-- Concatenation of two adjacent leaf chains. -/
theorem LeafChain.append {s : Store α β H} {cur mid after : Option H}
    {ls₁ ls₂ : List (List (α × β))}
    (h₁ : LeafChain s cur ls₁ mid) (h₂ : LeafChain s mid ls₂ after) :
    LeafChain s cur (ls₁ ++ ls₂) after := by
  induction ls₁ generalizing cur with
  | nil => exact h₁ ▸ h₂
  | cons entries rest ih =>
    cases cur with
    | none => exact h₁.elim
    | some h =>
      obtain ⟨nxt, hs, hrest⟩ := h₁
      exact ⟨nxt, hs, ih hrest⟩

mutual
/-- Every `DenotesLinked` subtree induces a `LeafChain` visiting `tr.leaves` in order from
`firstLeaf` to `after`. -/
theorem DenotesLinked.leafChain {s : Store α β H} {h : H} {tr : BPlusTree α β} {fl : H}
    {after : Option H} (hd : DenotesLinked s h tr fl after) :
    LeafChain s (some fl) tr.leaves after := by
  match tr with
  | .leaf entries =>
    obtain ⟨hs, rfl⟩ := (denotesLinked_leaf_iff s h entries fl after).mp hd
    exact ⟨after, hs, rfl⟩
  | .node first rest =>
    obtain ⟨f, rs, _, hbr⟩ := (denotesLinked_node_iff s h first rest fl after).mp hd
    exact hbr.leafChain
termination_by sizeOf tr

/-- Every `DenotesBranches` sequence induces a `LeafChain` over
`(BPlusTree.node first rest).leaves`. -/
theorem DenotesBranches.leafChain {s : Store α β H} {f : H} {first : BPlusTree α β}
    {rs : List (PageBranch α H)} {rest : List (BPlusTree.Branch α β)} {fl : H} {after : Option H}
    (hd : DenotesBranches s f first rs rest fl after) :
    LeafChain s (some fl) (BPlusTree.node first rest).leaves after := by
  match rs, rest with
  | [], [] =>
    have h1 := (denotesBranches_nil_iff s f first fl after).mp hd
    simpa only [BPlusTree.leaves_node, BPlusTree.leavesRest_nil, List.append_nil] using h1.leafChain
  | [], e :: _ => exact (denotesBranches_nil_cons s f first e _ fl after hd).elim
  | b :: _, [] => exact (denotesBranches_cons_nil s f first b _ fl after hd).elim
  | ⟨k, ch⟩ :: rs', (k', c) :: rest' =>
    obtain ⟨rfl, fl_c, hdf, hdr⟩ :=
      (denotesBranches_cons_cons_iff s f first k k' ch c rs' rest' fl after).mp hd
    have h1 := hdf.leafChain
    have h2 := hdr.leafChain
    rw [BPlusTree.leaves_node, BPlusTree.leavesRest_cons, ← BPlusTree.leaves_node]
    exact h1.append h2
termination_by sizeOf first + sizeOf rest
end

/-- Every denoted B+-tree admits a complete left-to-right `LeafChain` over `tr.leaves` ending in
`none`. -/
theorem Denotes.leafChain {s : Store α β H} {root : H} {tr : BPlusTree α β}
    (hd : Denotes s root tr) : ∃ firstLeaf, LeafChain s (some firstLeaf) tr.leaves none :=
  let ⟨fl, hdl⟩ := hd
  ⟨fl, hdl.leafChain⟩

/-! ### Canonical `ℕ`-indexed linked store -/

mutual
private def nodeCount : BPlusTree α β → ℕ
  | .leaf _ => 1
  | .node first rest => 1 + nodeCount first + nodeCountRest rest

private def nodeCountRest : List (BPlusTree.Branch α β) → ℕ
  | [] => 0
  | (_, c) :: rest => nodeCount c + nodeCountRest rest
end

private def leftmostId (base : ℕ) : BPlusTree α β → ℕ
  | .leaf _ => base
  | .node first _ => leftmostId (base + 1) first

private def branchViews (base : ℕ) : List (BPlusTree.Branch α β) → List (PageBranch α ℕ)
  | [] => []
  | (k, c) :: rest => ⟨k, base⟩ :: branchViews (base + nodeCount c) rest

mutual
private def canonicalStoreAt (base : ℕ) : BPlusTree α β → Option ℕ → ℕ → NodeView α β ℕ
  | .leaf entries, after, _ => .leaf entries after
  | .node first rest, after, h =>
    if h = base then
      .node (base + 1) (branchViews (base + 1 + nodeCount first) rest)
    else
      canonicalStoreBranches (base + 1) first rest after h
termination_by tr => sizeOf tr

private def canonicalStoreBranches (base : ℕ) (first : BPlusTree α β) :
    List (BPlusTree.Branch α β) → Option ℕ → ℕ → NodeView α β ℕ
  | [], after, h => canonicalStoreAt base first after h
  | (_, c) :: rest, after, h =>
    if h < base + nodeCount first then
      canonicalStoreAt base first (some (leftmostId (base + nodeCount first) c)) h
    else
      canonicalStoreBranches (base + nodeCount first) c rest after h
termination_by rest => sizeOf first + sizeOf rest
end

/-- Canonical `ℕ`-indexed linked-leaf store realizing `tr : BPlusTree α β` at root handle `0`. -/
def canonicalStore (tr : BPlusTree α β) : Store α β ℕ :=
  canonicalStoreAt 0 tr none

mutual
private theorem denotesLinked_of_eq_canonicalStoreAt {s : Store α β ℕ} (base : ℕ)
    (tr : BPlusTree α β) (after : Option ℕ)
    (heq : ∀ h, base ≤ h → h < base + nodeCount tr → s h = canonicalStoreAt base tr after h) :
    DenotesLinked s base tr (leftmostId base tr) after := by
  match tr with
  | .leaf entries =>
    rw [denotesLinked_leaf_iff, leftmostId]
    have h0 := heq base le_rfl (by simp only [nodeCount]; omega)
    rw [canonicalStoreAt] at h0
    exact ⟨h0, rfl⟩
  | .node first rest =>
    rw [denotesLinked_node_iff, leftmostId]
    have h0 := heq base le_rfl (by simp only [nodeCount]; omega)
    rw [canonicalStoreAt] at h0
    simp only [↓reduceIte] at h0
    refine ⟨base + 1, branchViews (base + 1 + nodeCount first) rest, h0, ?_⟩
    refine denotesBranches_of_eq_canonicalStoreBranches (base + 1) first rest after
      fun h hlo hhi => ?_
    have hsub := heq h (by omega) (by simp only [nodeCount]; omega)
    have hne : h ≠ base := by omega
    rw [canonicalStoreAt] at hsub
    simpa only [hne, ↓reduceIte] using hsub
termination_by sizeOf tr

private theorem denotesBranches_of_eq_canonicalStoreBranches {s : Store α β ℕ} (base : ℕ)
    (first : BPlusTree α β) (rest : List (BPlusTree.Branch α β)) (after : Option ℕ)
    (heq : ∀ h, base ≤ h → h < base + nodeCount first + nodeCountRest rest →
      s h = canonicalStoreBranches base first rest after h) :
    DenotesBranches s base first (branchViews (base + nodeCount first) rest) rest
      (leftmostId base first) after := by
  match rest with
  | [] =>
    rw [branchViews, denotesBranches_nil_iff]
    refine denotesLinked_of_eq_canonicalStoreAt base first after fun h hlo hhi => ?_
    have hsub := heq h hlo (by simp only [nodeCountRest]; omega)
    rw [canonicalStoreBranches] at hsub
    exact hsub
  | (k, c) :: rest' =>
    rw [branchViews, denotesBranches_cons_cons_iff]
    refine ⟨rfl, leftmostId (base + nodeCount first) c, ?_, ?_⟩
    · refine denotesLinked_of_eq_canonicalStoreAt base first
        (some (leftmostId (base + nodeCount first) c)) fun h hlo hhi => ?_
      have hsub := heq h hlo (by simp only [nodeCountRest]; omega)
      rw [canonicalStoreBranches] at hsub
      simpa only [hhi, ↓reduceIte] using hsub
    · refine denotesBranches_of_eq_canonicalStoreBranches (base + nodeCount first) c rest' after
        fun h hlo hhi => ?_
      have hsub := heq h (by omega) (by simp only [nodeCountRest]; omega)
      have hnot : ¬ h < base + nodeCount first := by omega
      rw [canonicalStoreBranches] at hsub
      simpa only [hnot, ↓reduceIte] using hsub
termination_by sizeOf first + sizeOf rest
end

/-- Every `BPlusTree α β` is faithfully denoted at root handle `0` in `canonicalStore tr`. -/
theorem denotes_canonicalStore (tr : BPlusTree α β) :
    Denotes (canonicalStore tr) 0 tr :=
  ⟨leftmostId 0 tr, denotesLinked_of_eq_canonicalStoreAt 0 tr none fun _ _ _ => rfl⟩

end Model

/-! ### Shared root-to-leaf descent schemes -/

section Descent

variable {α β H γ : Type}

/-- A single-path root-to-leaf descent issues at most `fuel` page reads under every store. -/
theorem countQueries_descent_le_fuel (s : Store α β H) (R : ℕ → H → NodeM α β H γ)
    {d : γ} {leafFn : List (α × β) → Option H → γ} {pick : H → List (PageBranch α H) → H}
    (hzero : ∀ h, R 0 h = pure d)
    (hsucc : ∀ fuel h, R (fuel + 1) h = readNode h >>= fun
      | .leaf entries next => pure (leafFn entries next)
      | .node first rest => R fuel (pick first rest))
    (fuel : ℕ) (root : H) :
    countQueries s (R fuel root) ≤ fuel := by
  induction fuel generalizing root with
  | zero => simp only [hzero, countQueries_pure, le_refl]
  | succ fuel ih =>
    rw [hsucc, countQueries_bind, countQueries_readNode, eval_readNode]
    cases s root with
    | leaf _ _ => dsimp only; simp only [countQueries_pure]; omega
    | node first rest => dsimp only; have := ih (pick first rest); omega

/-- A single-path root-to-leaf descent meets a specification `Spec` (relating a tree, its trailing
leaf link `after`, the query result, and the page-read count) at every `DenotesLinked` tree `tr`
with `tr.height ≤ fuel`, provided `Spec` holds at every leaf page with `1` read and lifts across
every interior page from the child selected by `pick`. -/
theorem descent_spec_of_step {s : Store α β H} (R : ℕ → H → NodeM α β H γ)
    {leafFn : List (α × β) → Option H → γ} {pick : H → List (PageBranch α H) → H}
    (hsucc : ∀ fuel h, R (fuel + 1) h = readNode h >>= fun
      | .leaf entries next => pure (leafFn entries next)
      | .node first rest => R fuel (pick first rest))
    (Spec : BPlusTree α β → Option H → γ → ℕ → Prop)
    (hleaf : ∀ entries after, Spec (.leaf entries) after (leafFn entries after) 1)
    (hnode : ∀ fuel first rest f rs fl after,
      DenotesBranches s f first rs rest fl after →
      (∀ c ∈ (BPlusTree.node first rest).children, ∀ fl_c after_c,
        DenotesLinked s (pick f rs) c fl_c after_c →
        Spec c after_c (eval s (R fuel (pick f rs))) (countQueries s (R fuel (pick f rs)))) →
      Spec (.node first rest) after
        (eval s (R fuel (pick f rs))) (1 + countQueries s (R fuel (pick f rs))))
    {fuel : ℕ} {h fl : H} {after : Option H} {tr : BPlusTree α β}
    (hd : DenotesLinked s h tr fl after) (hf : tr.height ≤ fuel) :
    Spec tr after (eval s (R fuel h)) (countQueries s (R fuel h)) := by
  induction tr generalizing fuel h fl after with
  | leaf entries =>
    cases fuel with
    | zero => simp only [BPlusTree.height_leaf] at hf; omega
    | succ fuel =>
      obtain ⟨hs, _⟩ := (denotesLinked_leaf_iff s h entries fl after).mp hd
      simpa only [hsucc, eval_bind, countQueries_bind, eval_readNode, countQueries_readNode, hs,
        eval_pure, countQueries_pure, Nat.add_zero] using hleaf entries after
  | node first rest ih₁ ih₂ =>
    have hpos := BPlusTree.height_first_succ_le (first := first) (rest := rest)
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨f, rs, hs, hbr⟩ := (denotesLinked_node_iff s h first rest fl after).mp hd
      rw [hsucc, eval_bind, countQueries_bind, eval_readNode, countQueries_readNode, hs]
      refine hnode fuel first rest f rs fl after hbr (fun c hc fl_c after_c hdc => ?_)
      have hch := BPlusTree.height_succ_le_of_mem_children hc
      simp only [BPlusTree.children_node, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨e, he, rfl⟩
      · exact ih₁ hdc (by omega)
      · exact ih₂ e he hdc (by omega)

end Descent

end Cslib.DataStructure.BPlusTree.NodeAccess
