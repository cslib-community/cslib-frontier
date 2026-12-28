/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.DesignLemma
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.Sum

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Choice Trees, Split-or-Johnson Outputs, and Coherent Split-or-Johnson

Foundational choice-tree framework for Babai's canonical reductions at multiplicative cost
([Babai2017GraphIsomorphism], Definition 4.0.4), Split-or-Johnson output structures (reusing
`Cslib.Combinatorics.CoherentConfig.ColoredPartition` and bridging cell-based Johnson embeddings
to `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding`), and Coherent Split-or-Johnson
(Helfgott-Bajpai-Dona, Proposition 5.8, incorporating Babai's January 2017 UPCC fix).

## Main definitions

* `ChoiceTree`: canonical choice tree (`ChoiceTree.leaf`, `ChoiceTree.node`) with `count`,
  `AllLeaves`, `Live`, `Reach`, `leaves`, `bind`, `trans`, and group action `act`.
* `CellJohnson`, `IsCellJohnson`, `SplitJohnsonOut`, `Choice`, `SplitJohnsonTree`, `ValidOut`:
  Split-or-Johnson output structures over `ColoredPartition` and cell-based Johnson embeddings.
* `addPiece`, `withPiece`, `relab2`, `relabA`: dropped pieces and permutation relabeling.
* `CohOut`, `cohSoj`, `cohSoj_eq`, `CohValid`, `CohHyp`: Coherent Split-or-Johnson procedure and
  contract.

## Main results

* `ChoiceTree.allLeaves_iff_reach`, `ChoiceTree.Live.exists_reach`, `ChoiceTree.card_leaves_le`,
  `ChoiceTree.count_bind_le`, `ChoiceTree.reach_act`, `ChoiceTree.count_act`, `ChoiceTree.act_bind`,
  `ChoiceTree.trans_bind_act`: structural, counting, and equivariance theorems.
* `IsCellJohnson.toJohnsonEmbedding`: embeds every valid `CellJohnson` into
  `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding`.
* `isColoredPartition_addPiece`, `withPiece_valid`: dropped pieces preserve validity and cost.
* `exists_small_offCol`: existence of an off-diagonal color with out-valency strictly below `|S|/2`
  in any homogeneous non-clique coherent configuration.
* `coherent_split_or_johnson`: **Coherent Split-or-Johnson** (Helfgott-Bajpai-Dona, Proposition 5.8,
  with Babai's January 2017 UPCC fix).

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [CTree.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/CTree.lean),
  [Output.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Output.lean),
  [CoherentDef.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/CoherentDef.lean),
  [CoherentSpec.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/CoherentSpec.lean),
  and
  [BipartiteBasic.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteBasic.lean).
  Modified per Apache-2.0 Section 4(b): reused `ColoredPartition`, `IsColoredPartition`,
  `ColoredPartition.ofColoring`, `ColoredPartition.ofColorComp`, `bipTwinClass`,
  `two_mul_card_bipTwinClass_le`, `colorComp`, `IsCoh2On`, and `IsCoh2On.interNum_eq` directly from
  `CoherentConfig`; wrapped `Choice` as a named structure; added the
  `IsCellJohnson.toJohnsonEmbedding` bridge into `CoherentConfig.JohnsonEmbedding`; extracted
  `exists_small_offCol` and factored the primitive and contraction proofs of
  `coherent_split_or_johnson` cleanly; and added scoped `simp`/`grind` APIs and non-vacuity
  boundary witnesses.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Definition 4.0.4, Definition 5.1.1, and the January 2017 UPCC fix.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2 (Proposition 5.8, footnote 17).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SplitOrJohnson

open Finset Pointwise Cslib.Combinatorics.CoherentConfig Cslib.ForMathlib.SimpleGraph

/-! ### Choice trees -/

/-- **Choice tree** ([Babai2017GraphIsomorphism], Definition 4.0.4): a leaf returns an output; an
internal node branches over a finite set of choices and continues. -/
inductive ChoiceTree (C O : Type*) where
  /-- Leaf returning a final output. -/
  | leaf : O → ChoiceTree C O
  /-- Branching node choosing an element of a finite set `S`. -/
  | node : Finset C → (C → ChoiceTree C O) → ChoiceTree C O

namespace ChoiceTree

variable {C C' O O' O'' : Type*}

/-- Number of root-to-leaf paths (the multiplicative cost of the choice tree). -/
@[expose] def count : ChoiceTree C O → ℕ
  | leaf _ => 1
  | node S k => ∑ c ∈ S, (k c).count

/-- Every reachable leaf satisfies `P`. -/
@[expose] def AllLeaves (P : O → Prop) : ChoiceTree C O → Prop
  | leaf o => P o
  | node S k => ∀ c ∈ S, (k c).AllLeaves P

/-- Every reachable branching node has a nonempty choice set. -/
@[expose] def Live : ChoiceTree C O → Prop
  | leaf _ => True
  | node S k => S.Nonempty ∧ ∀ c ∈ S, (k c).Live

/-- Output `o` is reached along some path in the choice tree. -/
@[expose] def Reach (o : O) : ChoiceTree C O → Prop
  | leaf o' => o' = o
  | node S k => ∃ c ∈ S, (k c).Reach o

/-- Finite set of all reachable leaves. -/
def leaves [DecidableEq O] : ChoiceTree C O → Finset O
  | leaf o => {o}
  | node S k => S.biUnion fun c => (k c).leaves

/-- Monadic continuation replacing every leaf `o` by `f o`. -/
@[expose] def bind : ChoiceTree C O → (O → ChoiceTree C O') → ChoiceTree C O'
  | leaf o, f => f o
  | node S k, f => node S fun c => (k c).bind f

/-- Change choice types along `f` (with left inverse `r`) and outputs along `h`. -/
@[expose] def trans [DecidableEq C'] (f : C → C') (r : C' → C) (h : O → O') :
    ChoiceTree C O → ChoiceTree C' O'
  | leaf o => leaf (h o)
  | node S k => node (S.image f) fun c' => (k (r c')).trans f r h

/-- Path count of a leaf is `1`. -/
@[simp, scoped grind =] theorem count_leaf (o : O) :
    (leaf o : ChoiceTree C O).count = 1 := by rw [count]

/-- Path count of a node is the sum of child path counts. -/
@[simp, scoped grind =] theorem count_node (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).count = ∑ c ∈ S, (k c).count := by rw [count]

/-- `AllLeaves` on a leaf reduces to `P o`. -/
@[simp, scoped grind =] theorem allLeaves_leaf (P : O → Prop) (o : O) :
    (leaf o : ChoiceTree C O).AllLeaves P ↔ P o := by rw [AllLeaves]

/-- `AllLeaves` on a node checks every branch in `S`. -/
@[simp, scoped grind =] theorem allLeaves_node (P : O → Prop) (S : Finset C)
    (k : C → ChoiceTree C O) :
    (node S k).AllLeaves P ↔ ∀ c ∈ S, (k c).AllLeaves P := by rw [AllLeaves]

/-- Every leaf is live. -/
@[simp, scoped grind =] theorem live_leaf (o : O) :
    (leaf o : ChoiceTree C O).Live ↔ True := by rw [Live]

/-- A node is live iff `S` is nonempty and every child in `S` is live. -/
@[simp, scoped grind =] theorem live_node (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).Live ↔ S.Nonempty ∧ ∀ c ∈ S, (k c).Live := by rw [Live]

/-- Reachability on a leaf is equality of outputs. -/
@[simp, scoped grind =] theorem reach_leaf (o o' : O) :
    (leaf o' : ChoiceTree C O).Reach o ↔ o' = o := by rw [Reach]

/-- Reachability on a node chooses a branch in `S`. -/
@[simp, scoped grind =] theorem reach_node (o : O) (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).Reach o ↔ ∃ c ∈ S, (k c).Reach o := by rw [Reach]

/-- Leaves of a leaf node. -/
@[simp, scoped grind =] theorem leaves_leaf [DecidableEq O] (o : O) :
    (leaf o : ChoiceTree C O).leaves = {o} := by rw [leaves]

/-- Leaves of a branching node. -/
@[simp, scoped grind =] theorem leaves_node [DecidableEq O] (S : Finset C)
    (k : C → ChoiceTree C O) :
    (node S k).leaves = S.biUnion fun c => (k c).leaves := by rw [leaves]

/-- Binding a leaf evaluates `f`. -/
@[simp, scoped grind =] theorem bind_leaf (o : O) (f : O → ChoiceTree C O') :
    (leaf o : ChoiceTree C O).bind f = f o := by rw [bind]

/-- Binding a node distributes across branches. -/
@[simp, scoped grind =] theorem bind_node (S : Finset C) (k : C → ChoiceTree C O)
    (f : O → ChoiceTree C O') :
    (node S k).bind f = node S fun c => (k c).bind f := by rw [bind]

/-- Transporting a leaf applies `h`. -/
@[simp, scoped grind =] theorem trans_leaf [DecidableEq C'] (f : C → C') (r : C' → C) (h : O → O')
    (o : O) : (leaf o : ChoiceTree C O).trans f r h = leaf (h o) := by rw [trans]

/-- Transporting a node maps its choice set by `f`. -/
@[simp, scoped grind =] theorem trans_node [DecidableEq C'] (f : C → C') (r : C' → C) (h : O → O')
    (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).trans f r h = node (S.image f) fun c' => (k (r c')).trans f r h := by rw [trans]

/-- `AllLeaves P t` holds iff every reachable leaf satisfies `P`. -/
theorem allLeaves_iff_reach {P : O → Prop} {t : ChoiceTree C O} :
    t.AllLeaves P ↔ ∀ o, t.Reach o → P o := by
  induction t with
  | leaf o => simp
  | node S k ih =>
    simp only [allLeaves_node, reach_node, ih]
    exact ⟨fun h o ⟨c, hc, ho⟩ => h c hc o ho, fun h c hc o ho => h o ⟨c, hc, ho⟩⟩

/-- Monotonicity of `AllLeaves` in the leaf predicate. -/
theorem AllLeaves.mono {P Q : O → Prop} (hPQ : ∀ o, P o → Q o) {t : ChoiceTree C O}
    (h : t.AllLeaves P) : t.AllLeaves Q :=
  allLeaves_iff_reach.mpr fun o ho => hPQ o (allLeaves_iff_reach.mp h o ho)

/-- Every live choice tree has at least one reachable leaf. -/
theorem Live.exists_reach {t : ChoiceTree C O} (h : t.Live) : ∃ o, t.Reach o := by
  induction t with
  | leaf o => exact ⟨o, rfl⟩
  | node S k ih =>
    obtain ⟨⟨c, hc⟩, hk⟩ := (live_node S k).mp h
    obtain ⟨o, ho⟩ := ih c (hk c hc)
    exact ⟨o, (reach_node o S k).mpr ⟨c, hc, ho⟩⟩

/-- Membership in `t.leaves` characterizes `t.Reach`. -/
@[simp, scoped grind =] theorem mem_leaves [DecidableEq O] {t : ChoiceTree C O} {o : O} :
    o ∈ t.leaves ↔ t.Reach o := by
  induction t with
  | leaf o' => simp [eq_comm]
  | node S k ih => simp [ih]

/-- The number of distinct reachable leaves is at most the path count. -/
theorem card_leaves_le [DecidableEq O] (t : ChoiceTree C O) : t.leaves.card ≤ t.count := by
  induction t with
  | leaf _ => simp
  | node S k ih =>
    rw [leaves_node, count_node]
    exact card_biUnion_le.trans (sum_le_sum fun c _ => ih c)

/-- A branching node whose children have at most `B` paths has at most `|S| * B` paths. -/
theorem count_node_le (S : Finset C) (k : C → ChoiceTree C O) {B : ℕ}
    (h : ∀ c ∈ S, (k c).count ≤ B) : (node S k).count ≤ S.card * B := by
  rw [count_node]
  calc ∑ c ∈ S, (k c).count ≤ ∑ _c ∈ S, B := sum_le_sum h
    _ = S.card * B := by rw [sum_const, smul_eq_mul]

/-- `AllLeaves` distributes across `bind`. -/
theorem allLeaves_bind {P : O' → Prop} {t : ChoiceTree C O} {f : O → ChoiceTree C O'}
    (h : t.AllLeaves fun o => (f o).AllLeaves P) : (t.bind f).AllLeaves P := by
  induction t with
  | leaf _ => exact h
  | node _ _ ih => exact fun c hc => ih c (h c hc)

/-- `Live` is preserved by `bind` when every continuation is live on reachable leaves. -/
theorem live_bind {t : ChoiceTree C O} {f : O → ChoiceTree C O'} (ht : t.Live)
    (h : t.AllLeaves fun o => (f o).Live) : (t.bind f).Live := by
  induction t with
  | leaf _ => exact h
  | node _ _ ih => exact ⟨ht.1, fun c hc => ih c (ht.2 c hc) (h c hc)⟩

/-- Multiplicative path-count bound for `bind`. -/
theorem count_bind_le {t : ChoiceTree C O} {f : O → ChoiceTree C O'} {B : ℕ}
    (h : t.AllLeaves fun o => (f o).count ≤ B) : (t.bind f).count ≤ t.count * B := by
  induction t with
  | leaf _ => simpa using h
  | node _ _ ih =>
    simp only [bind_node, count_node, sum_mul]
    exact sum_le_sum fun c hc => ih c (h c hc)

/-- Associativity of `bind`. -/
theorem bind_assoc (t : ChoiceTree C O) (f : O → ChoiceTree C O') (g : O' → ChoiceTree C O'') :
    (t.bind f).bind g = t.bind fun o => (f o).bind g := by
  induction t with
  | leaf _ => rfl
  | node _ _ ih => simp only [bind_node, ih]

/-- `AllLeaves` is preserved by `trans` when `r` is a left inverse to `f`. -/
theorem allLeaves_trans [DecidableEq C'] {f : C → C'} {r : C' → C} {h : O → O'}
    (hr : ∀ c, r (f c) = c) {P : O' → Prop} {t : ChoiceTree C O}
    (ht : t.AllLeaves fun o => P (h o)) : (t.trans f r h).AllLeaves P := by
  induction t with
  | leaf _ => exact ht
  | node _ _ ih =>
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hc'
    simpa only [hr] using ih c (ht c hc)

/-- `Live` is preserved by `trans` when `r` is a left inverse to `f`. -/
theorem live_trans [DecidableEq C'] {f : C → C'} {r : C' → C} {h : O → O'}
    (hr : ∀ c, r (f c) = c) {t : ChoiceTree C O} (ht : t.Live) : (t.trans f r h).Live := by
  induction t with
  | leaf _ => trivial
  | node _ _ ih =>
    refine ⟨ht.1.image f, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hc'
    simpa only [hr] using ih c (ht.2 c hc)

/-- `trans` preserves the path count when `r` is a left inverse to `f`. -/
theorem count_trans [DecidableEq C'] {f : C → C'} {r : C' → C} {h : O → O'}
    (hr : ∀ c, r (f c) = c) (t : ChoiceTree C O) : (t.trans f r h).count = t.count := by
  have hf : Function.Injective f := fun a b e => by rw [← hr a, e, hr]
  induction t with
  | leaf _ => rfl
  | node _ _ ih =>
    simp only [trans_node, count_node]
    rw [sum_image fun a _ b _ e => hf e]
    exact sum_congr rfl fun c _ => by rw [hr, ih]

section Act

variable {G : Type*} [Group G] [MulAction G C] [MulAction G O] [DecidableEq C]

/-- Group action on choice trees moving both choices and outputs by `g`. -/
@[expose] def act (g : G) : ChoiceTree C O → ChoiceTree C O
  | leaf o => leaf (g • o)
  | node S k => node (g • S) fun c => (k (g⁻¹ • c)).act g

/-- Action on a leaf moves its output. -/
@[simp, scoped grind =] theorem act_leaf (g : G) (o : O) :
    (leaf o : ChoiceTree C O).act g = leaf (g • o) := by rw [act]

/-- Action on a node moves its choice set and conjugates its continuation. -/
@[simp, scoped grind =] theorem act_node (g : G) (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).act g = node (g • S) fun c => (k (g⁻¹ • c)).act g := by rw [act]

/-- `act g` transports reachable leaves by `g • ·`. -/
@[simp, scoped grind =] theorem reach_act (g : G) {t : ChoiceTree C O} {o : O} :
    (t.act g).Reach (g • o) ↔ t.Reach o := by
  induction t with
  | leaf o' => simp
  | node S k ih =>
    simp only [act_node, reach_node]
    exact ⟨fun ⟨c, hc, ho⟩ => let ⟨c₀, hc₀, h⟩ := mem_smul_finset.mp hc
        ⟨c₀, hc₀, (ih c₀).mp (by rwa [← h, inv_smul_smul] at ho)⟩,
      fun ⟨c, hc, ho⟩ => ⟨g • c, smul_mem_smul_finset hc, by
        rw [inv_smul_smul]
        exact (ih c).mpr ho⟩⟩

/-- `AllLeaves` on a moved tree reduces to `P (g • ·)` on the original tree. -/
theorem allLeaves_act (g : G) {P : O → Prop} {t : ChoiceTree C O} :
    (t.act g).AllLeaves P ↔ t.AllLeaves fun o => P (g • o) := by
  rw [allLeaves_iff_reach, allLeaves_iff_reach]
  exact ⟨fun h o ho => h _ ((reach_act g).mpr ho), fun h o ho => by
    have := h (g⁻¹ • o) ((reach_act g).mp (by rwa [smul_inv_smul]))
    rwa [smul_inv_smul] at this⟩

/-- `act g` preserves liveness. -/
@[simp, scoped grind =] theorem live_act (g : G) {t : ChoiceTree C O} :
    (t.act g).Live ↔ t.Live := by
  induction t with
  | leaf o => simp
  | node S k ih =>
    simp only [act_node, live_node, smul_finset_nonempty]
    exact ⟨fun ⟨hS, h⟩ => ⟨hS, fun c hc => (ih c).mp (by
        have := h (g • c) (smul_mem_smul_finset hc); rwa [inv_smul_smul] at this)⟩,
      fun ⟨hS, h⟩ => ⟨hS, fun c hc => let ⟨c₀, hc₀, he⟩ := mem_smul_finset.mp hc
        by rw [← he, inv_smul_smul]; exact (ih c₀).mpr (h c₀ hc₀)⟩⟩

/-- `act g` preserves the path count. -/
@[simp, scoped grind =] theorem count_act (g : G) (t : ChoiceTree C O) :
    (t.act g).count = t.count := by
  induction t with
  | leaf _ => rfl
  | node S k ih =>
    simp only [act_node, count_node]
    rw [smul_finset_def, sum_image fun a _ b _ e => smul_left_cancel g e]
    exact sum_congr rfl fun c _ => by rw [inv_smul_smul, ih]

/-- Binding with a relabeled continuation commutes with `act`. -/
theorem act_bind_of_eq [MulAction G O'] (g : G) (t : ChoiceTree C O) {f f' : O → ChoiceTree C O'}
    (hf : ∀ o, f' (g • o) = (f o).act g) : (t.act g).bind f' = (t.bind f).act g := by
  induction t with
  | leaf o => exact hf o
  | node _ _ ih => simp only [bind_node, act_node, ih]

/-- Binding with an equivariant continuation commutes with `act`. -/
theorem act_bind [MulAction G O'] (g : G) (t : ChoiceTree C O) {f : O → ChoiceTree C O'}
    (hf : ∀ o, f (g • o) = (f o).act g) : (t.bind f).act g = (t.act g).bind f :=
  (act_bind_of_eq g t hf).symm

/-- Changing choice types and binding commute with group actions when the maps are equivariant. -/
theorem trans_bind_act {G' O'' : Type*} [Group G'] [MulAction G' C'] [MulAction G' O'']
    [DecidableEq C'] (g : G) (g' : G') {f : C → C'} {r : C' → C}
    (hf : ∀ c, f (g • c) = g' • f c) (hr : ∀ c', r (g'⁻¹ • c') = g⁻¹ • r c')
    {k k' : O → ChoiceTree C' O''} (hk : ∀ o, k' (g • o) = (k o).act g') (t : ChoiceTree C O) :
    ((t.act g).trans f r id).bind k' = ((t.trans f r id).bind k).act g' := by
  induction t with
  | leaf o => exact hk o
  | node S k₀ ih =>
    simp only [act_node, trans_node, bind_node]
    congr 1
    · refine Finset.ext fun c' => ?_
      simp only [mem_image, mem_smul_finset]
      constructor
      · rintro ⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩
        exact ⟨f c₀, ⟨c₀, hc₀, rfl⟩, (hf c₀).symm⟩
      · rintro ⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩
        exact ⟨g • c₀, ⟨c₀, hc₀, rfl⟩, hf c₀⟩
    · funext c'
      rw [ih, hr]

end Act

end ChoiceTree

/-! ### Split-or-Johnson output structures, actions, and `JohnsonEmbedding` bridge -/

section Outputs

variable {V α : Type*}

/-- `Equiv.Perm V` acts on `ColoredPartition V α` via `ColoredPartition.relabel`. -/
instance : MulAction (Equiv.Perm V) (ColoredPartition V α) where
  smul σ p := p.relabel σ
  one_smul p := ColoredPartition.relabel_one p
  mul_smul σ τ p := ColoredPartition.relabel_mul σ τ p

/-- Unfolding `Equiv.Perm` action on `ColoredPartition` colors. -/
@[simp, scoped grind =] theorem smul_coloredPartition_col (σ : Equiv.Perm V)
    (p : ColoredPartition V α) (v : V) : (σ • p).col v = p.col (σ⁻¹ • v) :=
  ColoredPartition.relabel_col σ p v

/-- Unfolding `Equiv.Perm` action on `ColoredPartition` blocks. -/
@[simp, scoped grind =] theorem smul_coloredPartition_blk [DecidableEq V] (σ : Equiv.Perm V)
    (p : ColoredPartition V α) (v : V) : (σ • p).blk v = σ • p.blk (σ⁻¹ • v) := by
  rw [show (σ • p).blk v = (p.relabel σ).blk v from rfl, ColoredPartition.relabel_blk,
    map_eq_image, smul_finset_def]
  rfl

/-- `IsColoredPartition` is invariant under the `Equiv.Perm` action. -/
@[simp] theorem isColoredPartition_smul_iff [DecidableEq V] {S : Finset V} {t : ℕ}
    (σ : Equiv.Perm V) (p : ColoredPartition V α) :
    IsColoredPartition (σ • S) t (σ • p) ↔ IsColoredPartition S t p := by
  rw [show σ • S = S.map σ.toEmbedding by rw [map_eq_image, smul_finset_def]; rfl]
  exact isColoredPartition_relabel_iff σ p

/-- Monotonicity of `IsColoredPartition` in the block-size threshold `t`. -/
theorem IsColoredPartition.mono {S : Finset V} {k t : ℕ} {p : ColoredPartition V α}
    (hp : IsColoredPartition S k p) (hkt : k ≤ t) : IsColoredPartition S t p :=
  ⟨hp.mem_blk, hp.blk_sub, hp.blk_eq, hp.col_eq, hp.card_eq, hp.admissible,
    fun v hv => (hp.card_le v hv).trans hkt⟩

/-- A cell-based Johnson embedding: `embed` identifies `carrier` with the `subsetSize`-subsets of
a family `cells` of nonempty pairwise disjoint ideal-point cells. -/
@[ext] structure CellJohnson (α : Type*) where
  /-- Subset of vertices carrying the embedded Johnson scheme. -/
  carrier : Finset α
  /-- Family of ideal-point cells forming the Johnson ground set. -/
  cells : Finset (Finset α)
  /-- Subset size `s` of the embedded Johnson scheme `J(|cells|, s)`. -/
  subsetSize : ℕ
  /-- Embedding sending each vertex of `carrier` to its `subsetSize`-subset of `cells`. -/
  embed : α → Finset (Finset α)

/-- Validity predicate for a cell-based Johnson scheme embedded in `V` on more than `t` points. -/
structure IsCellJohnson [DecidableEq α] (V : Finset α) (t : ℕ) (J : CellJohnson α) : Prop where
  /-- The carrier lies in `V`. -/
  carrier_subset : J.carrier ⊆ V
  /-- The carrier has strictly more than `t` points. -/
  threshold_lt_card : t < J.carrier.card
  /-- The subset size is at least `2`. -/
  two_le_subsetSize : 2 ≤ J.subsetSize
  /-- The subset size is at most half the number of cells. -/
  two_mul_subsetSize_le : 2 * J.subsetSize ≤ J.cells.card
  /-- Every cell is nonempty. -/
  cells_nonempty : ∀ a ∈ J.cells, a.Nonempty
  /-- Distinct cells are pairwise disjoint. -/
  cells_disjoint : ∀ a ∈ J.cells, ∀ b ∈ J.cells, a ≠ b → Disjoint a b
  /-- Every carrier point maps to a `subsetSize`-subset of `cells`. -/
  maps_to : ∀ v ∈ J.carrier, J.embed v ∈ J.cells.powersetCard J.subsetSize
  /-- `embed` is injective on `carrier`. -/
  injOn : ∀ v ∈ J.carrier, ∀ w ∈ J.carrier, J.embed v = J.embed w → v = w
  /-- `embed` surjects onto all `subsetSize`-subsets of `cells`. -/
  surjOn : ∀ T ∈ J.cells.powersetCard J.subsetSize, ∃ v ∈ J.carrier, J.embed v = T

/-- Enlarging the ambient vertex set preserves `IsCellJohnson`. -/
theorem IsCellJohnson.mono [DecidableEq α] {W V : Finset α} {t : ℕ} {J : CellJohnson α}
    (h : IsCellJohnson W t J) (hWV : W ⊆ V) : IsCellJohnson V t J :=
  { h with carrier_subset := h.carrier_subset.trans hWV }

/-- Every valid `CellJohnson` induces a `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding` for
its symmetric-difference distance coloring `fun u v => (J.embed u \ J.embed v).card`. -/
theorem IsCellJohnson.toJohnsonEmbedding [DecidableEq α] {V : Finset α} {t : ℕ}
    {J : CellJohnson α} (h : IsCellJohnson V t J) :
    Nonempty (JohnsonEmbedding J.carrier (fun u v => (J.embed u \ J.embed v).card)
      J.cells.card J.subsetSize) := by
  let e : J.cells ≃ Fin J.cells.card := J.cells.equivFin
  have he_inj : Function.Injective fun i : Fin J.cells.card => (e.symm i).val :=
    fun _ _ hij => e.symm.injective (Subtype.ext hij)
  let toV (u : J.carrier) : JohnsonVertex J.cells.card J.subsetSize :=
    ⟨univ.filter fun i => (e.symm i).val ∈ J.embed u.val, by
      have himg : (univ.filter fun i : Fin J.cells.card => (e.symm i).val ∈ J.embed u.val).image
          (fun i => (e.symm i).val) = J.embed u.val := Finset.ext fun c => by
        simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨_, hi, hc⟩ => hc ▸ hi, fun hc =>
          ⟨e ⟨c, (mem_powersetCard.mp (h.maps_to u.val u.property)).1 hc⟩, by simp [hc]⟩⟩
      rw [← card_image_of_injective _ he_inj, himg]
      exact (mem_powersetCard.mp (h.maps_to u.val u.property)).2⟩
  have hmem (u : J.carrier) (i : Fin J.cells.card) :
      i ∈ (toV u).val ↔ (e.symm i).val ∈ J.embed u.val := by simp [toV]
  have hbij : Function.Bijective toV := by
    refine ⟨fun u v huv => Subtype.ext (h.injOn u.val u.property v.val v.property
        (Finset.ext fun c => ⟨fun hu => ?_, fun hv => ?_⟩)), fun T => ?_⟩
    · have hc := (mem_powersetCard.mp (h.maps_to u.val u.property)).1 hu
      simpa [hmem] using (congrArg (fun S : JohnsonVertex _ _ => e ⟨c, hc⟩ ∈ S.val) huv).mp
        ((hmem u (e ⟨c, hc⟩)).mpr (by simpa using hu))
    · have hc := (mem_powersetCard.mp (h.maps_to v.val v.property)).1 hv
      simpa [hmem] using (congrArg (fun S : JohnsonVertex _ _ => e ⟨c, hc⟩ ∈ S.val) huv).mpr
        ((hmem v (e ⟨c, hc⟩)).mpr (by simpa using hv))
    · let T' := T.val.image fun i => (e.symm i).val
      have hT' : T' ∈ J.cells.powersetCard J.subsetSize := mem_powersetCard.mpr
        ⟨fun _ ha => let ⟨i, _, hi⟩ := mem_image.mp ha; hi ▸ (e.symm i).property,
         by rw [card_image_of_injective _ he_inj, T.property]⟩
      obtain ⟨v, hv, hfv⟩ := h.surjOn T' hT'
      refine ⟨⟨v, hv⟩, Subtype.ext (Finset.ext fun i => ?_)⟩
      rw [hmem, hfv]
      simpa only [T', mem_image] using
        ⟨fun ⟨j, hj, hje⟩ => he_inj hje ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  refine ⟨⟨Equiv.ofBijective toV hbij, fun u v u' v' => ?_⟩⟩
  have hcol (a b : J.carrier) :
      johnsonColor J.cells.card J.subsetSize (toV a) (toV b) =
        (J.embed a.val \ J.embed b.val).card := by
    rw [johnsonColor_eq_card_sdiff]
    have himg : ((toV a).val \ (toV b).val).image (fun i => (e.symm i).val) =
        J.embed a.val \ J.embed b.val := Finset.ext fun c => by
      simp only [mem_image, mem_sdiff, hmem]
      exact ⟨fun ⟨_, ⟨ha, hb⟩, hc⟩ => hc ▸ ⟨ha, hb⟩, fun ⟨ha, hb⟩ =>
        ⟨e ⟨c, (mem_powersetCard.mp (h.maps_to a.val a.property)).1 ha⟩, by simp [ha, hb]⟩⟩
    rw [← himg, card_image_of_injective _ he_inj]
  simp only [Equiv.ofBijective_apply, hcol]

/-- `Equiv.Perm α` acts on `CellJohnson α` by pointwise transport. -/
instance [DecidableEq α] : MulAction (Equiv.Perm α) (CellJohnson α) where
  smul σ J := ⟨σ • J.carrier, σ • J.cells, J.subsetSize, fun v => σ • J.embed (σ⁻¹ • v)⟩
  one_smul J := by
    change CellJohnson.mk _ _ _ _ = J
    simp only [inv_one, one_smul]
  mul_smul σ τ J := by
    change CellJohnson.mk _ _ _ _ =
      CellJohnson.mk (σ • τ • J.carrier) (σ • τ • J.cells) J.subsetSize
        (fun v => σ • τ • J.embed (τ⁻¹ • σ⁻¹ • v))
    simp only [mul_inv_rev, mul_smul]

/-- Projection of `Equiv.Perm` action on `CellJohnson.carrier`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_carrier [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) : (σ • J).carrier = σ • J.carrier := rfl

/-- Projection of `Equiv.Perm` action on `CellJohnson.cells`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_cells [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) : (σ • J).cells = σ • J.cells := rfl

/-- Projection of `Equiv.Perm` action on `CellJohnson.subsetSize`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_subsetSize [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) : (σ • J).subsetSize = J.subsetSize := rfl

/-- Projection of `Equiv.Perm` action on `CellJohnson.embed`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_embed [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) (v : α) : (σ • J).embed v = σ • J.embed (σ⁻¹ • v) := rfl

/-- The two outcomes of Split-or-Johnson: a colored `t`-partition or a cell-based Johnson
embedding. -/
abbrev SplitJohnsonOut (α : Type*) := ColoredPartition α ℕ ⊕ CellJohnson α

/-- A choice recorded at an internal node of Split-or-Johnson: a finite list of points and cells. -/
@[ext] structure Choice (α : Type*) where
  /-- Ordered list of chosen points and ideal-point cells. -/
  entries : List (α ⊕ Finset α)
  deriving DecidableEq

/-- `Equiv.Perm α` acts entrywise on `Choice α`. -/
instance [DecidableEq α] : MulAction (Equiv.Perm α) (Choice α) where
  smul σ ch := ⟨ch.entries.map (σ • ·)⟩
  one_smul ch := by
    change Choice.mk _ = ch
    simp only [one_smul, List.map_id_fun']
    rfl
  mul_smul σ τ ch := by
    change Choice.mk (ch.entries.map ((σ * τ) • ·)) =
      Choice.mk ((ch.entries.map (τ • ·)).map (σ • ·))
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun a _ => mul_smul σ τ a

/-- Unfolding `Equiv.Perm` action on `Choice.entries`. -/
@[simp, scoped grind =] theorem Choice.smul_entries [DecidableEq α] (σ : Equiv.Perm α)
    (ch : Choice α) : (σ • ch).entries = ch.entries.map (σ • ·) := rfl

/-- Choice trees returned by Split-or-Johnson. -/
abbrev SplitJohnsonTree (α : Type*) := ChoiceTree (Choice α) (Option (SplitJohnsonOut α))

/-- Validity of a leaf of Split-or-Johnson on `V` with threshold `t`. -/
@[expose] def ValidOut [DecidableEq α] (V : Finset α) (t : ℕ) : Option (SplitJohnsonOut α) → Prop
  | some (Sum.inl p) => IsColoredPartition V t p
  | some (Sum.inr J) => IsCellJohnson V t J
  | none => False

/-- `ValidOut` on a partition leaf. -/
@[simp, scoped grind =] theorem validOut_inl [DecidableEq α] (V : Finset α) (t : ℕ)
    (p : ColoredPartition α ℕ) : ValidOut V t (some (Sum.inl p)) ↔ IsColoredPartition V t p := by
  rw [ValidOut]

/-- `ValidOut` on a Johnson leaf. -/
@[simp, scoped grind =] theorem validOut_inr [DecidableEq α] (V : Finset α) (t : ℕ)
    (J : CellJohnson α) : ValidOut V t (some (Sum.inr J)) ↔ IsCellJohnson V t J := by
  rw [ValidOut]

/-- `ValidOut` rejects `none`. -/
@[simp, scoped grind =] theorem validOut_none [DecidableEq α] (V : Finset α) (t : ℕ) :
    ValidOut V t none ↔ False := by rw [ValidOut]

/-- Relabel a binary coloring by a group element `g`. -/
def relab2 {G R β : Type*} [Group G] [MulAction G R] (g : G) (c : R → R → β) : R → R → β :=
  fun x y => c (g⁻¹ • x) (g⁻¹ • y)

/-- Evaluating `relab2` on moved inputs recovers the original color. -/
@[simp, scoped grind =] theorem relab2_smul {G R β : Type*} [Group G] [MulAction G R] (g : G)
    (c : R → R → β) (x y : R) : relab2 g c (g • x) (g • y) = c x y := by
  simp only [relab2, inv_smul_smul]

/-- Relabel a bipartite relation between points and cells by a permutation `σ`. -/
def relabA [DecidableEq α] (σ : Equiv.Perm α) (A : α → Finset α → Bool) :
    α → Finset α → Bool :=
  fun x s => A (σ⁻¹ • x) (σ⁻¹ • s)

/-- Evaluating `relabA` on moved inputs recovers `A`. -/
@[scoped grind =] theorem relabA_smul [DecidableEq α] (σ : Equiv.Perm α)
    (A : α → Finset α → Bool) (x : α) (s : Finset α) : relabA σ A (σ • x) (σ • s) = A x s := by
  simp only [relabA, inv_smul_smul]

end Outputs

/-! ### Dropped pieces -/

section Pieces

variable {α : Type*} [DecidableEq α]

/-- Prepend a dropped set `D` as a new color class `0` consisting of a single block `D`. -/
def addPiece (D : Finset α) (p : ColoredPartition α ℕ) : ColoredPartition α ℕ where
  col x := if x ∈ D then 0 else p.col x + 1
  blk x := if x ∈ D then D else p.blk x

/-- Evaluating `addPiece` on colors. -/
@[simp, scoped grind =] theorem addPiece_col (D : Finset α) (p : ColoredPartition α ℕ) (x : α) :
    (addPiece D p).col x = if x ∈ D then 0 else p.col x + 1 := by rw [addPiece]

/-- Evaluating `addPiece` on blocks. -/
@[simp, scoped grind =] theorem addPiece_blk (D : Finset α) (p : ColoredPartition α ℕ) (x : α) :
    (addPiece D p).blk x = if x ∈ D then D else p.blk x := by rw [addPiece]

/-- Apply `addPiece D` to partition leaves while leaving Johnson leaves unchanged. -/
@[expose] def addPieceOut (D : Finset α) : Option (SplitJohnsonOut α) → Option (SplitJohnsonOut α)
  | some (Sum.inl p) => some (Sum.inl (addPiece D p))
  | some (Sum.inr J) => some (Sum.inr J)
  | none => none

/-- `addPieceOut` on a partition leaf. -/
@[simp, scoped grind =] theorem addPieceOut_inl (D : Finset α) (p : ColoredPartition α ℕ) :
    addPieceOut D (some (Sum.inl p)) = some (Sum.inl (addPiece D p)) := by rw [addPieceOut]

/-- `addPieceOut` leaves Johnson leaves unchanged. -/
@[simp, scoped grind =] theorem addPieceOut_inr (D : Finset α) (J : CellJohnson α) :
    addPieceOut D (some (Sum.inr J)) = some (Sum.inr J) := by rw [addPieceOut]

/-- `addPieceOut` preserves `none`. -/
@[simp, scoped grind =] theorem addPieceOut_none (D : Finset α) :
    addPieceOut D none = none := by rw [addPieceOut]

/-- Attach a dropped piece `D` to every leaf of a Split-or-Johnson tree. -/
@[expose] def withPiece (D : Finset α) (t : SplitJohnsonTree α) : SplitJohnsonTree α :=
  t.bind fun o => .leaf (addPieceOut D o)

/-- Adding a disjoint piece of size `≤ t` extends a colored `t`-partition of `W` to `D ∪ W`. -/
theorem isColoredPartition_addPiece {W D : Finset α} {t : ℕ} {p : ColoredPartition α ℕ}
    (hp : IsColoredPartition W t p) (hD : Disjoint D W) (hDt : D.card ≤ t) :
    IsColoredPartition (D ∪ W) t (addPiece D p) := by
  have hW {v} (hv : v ∈ D ∪ W) (hvD : v ∉ D) : v ∈ W := (mem_union.mp hv).resolve_left hvD
  have hnD {v} (hv : v ∈ W) : v ∉ D := fun h => disjoint_left.mp hD h hv
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw => ?_, fun v hv w hw => ?_,
    fun v hv w hw hvw => ?_, fun v hv h1 w hw hwv => ?_, fun v hv => ?_⟩
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte]
    exact hp.mem_blk v (hW hv hvD)
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte]
    · exact subset_union_left
    · exact (hp.blk_sub v (hW hv hvD)).trans subset_union_right
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte] at hw ⊢
    · exact ite_eq_left hw
    · rw [ite_eq_right (hnD (hp.blk_sub v (hW hv hvD) hw))]
      exact hp.blk_eq v (hW hv hvD) w hw
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, addPiece_col, hvD, ↓reduceIte] at hw ⊢
    · exact ite_eq_left hw
    · rw [ite_eq_right (hnD (hp.blk_sub v (hW hv hvD) hw)), hp.col_eq v (hW hv hvD) w hw]
  · by_cases hvD : v ∈ D <;> by_cases hwD : w ∈ D <;>
      simp only [addPiece_col, addPiece_blk, hvD, hwD, ↓reduceIte] at hvw ⊢
    · omega
    · omega
    · exact hp.card_eq v (hW hv hvD) w (hW hw hwD) (by omega)
  · by_cases hvD : v ∈ D <;> by_cases hwD : w ∈ D <;>
      simp only [addPiece_col, addPiece_blk, hvD, hwD, ↓reduceIte] at h1 hwv
    · exact card_le_one.mp h1.le w hwD v hvD
    · omega
    · omega
    · exact hp.admissible v (hW hv hvD) h1 w (hW hw hwD) (by omega)
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte]
    · exact hDt
    · exact hp.card_le v (hW hv hvD)

/-- Adding the complement `V \ W` as a dropped piece. -/
theorem isColoredPartition_addPiece' {W V : Finset α} {t : ℕ} {p : ColoredPartition α ℕ}
    (hp : IsColoredPartition W t p) (hWV : W ⊆ V) (hD : (V \ W).card ≤ t) :
    IsColoredPartition V t (addPiece (V \ W) p) := by
  simpa only [sdiff_union_of_subset hWV] using isColoredPartition_addPiece hp sdiff_disjoint hD

/-- `addPieceOut` preserves `ValidOut`. -/
theorem validOut_addPieceOut {W D : Finset α} {t : ℕ} {o : Option (SplitJohnsonOut α)}
    (h : ValidOut W t o) (hD : Disjoint D W) (hDt : D.card ≤ t) :
    ValidOut (D ∪ W) t (addPieceOut D o) := by
  match o, h with
  | some (Sum.inl p), h => exact isColoredPartition_addPiece h hD hDt
  | some (Sum.inr J), h => exact h.mono subset_union_right

/-- `withPiece` preserves liveness and leaf validity on `D ∪ W`. -/
theorem withPiece_valid {W D : Finset α} {t : ℕ} {T : SplitJohnsonTree α}
    (hT : T.Live ∧ T.AllLeaves (ValidOut W t)) (hD : Disjoint D W) (hDt : D.card ≤ t) :
    (withPiece D T).Live ∧ (withPiece D T).AllLeaves (ValidOut (D ∪ W) t) :=
  ⟨ChoiceTree.live_bind hT.1 (hT.2.mono fun _ _ => trivial),
    ChoiceTree.allLeaves_bind (hT.2.mono fun _ ho => validOut_addPieceOut ho hD hDt)⟩

/-- `withPiece (V \ W)` lifts validity from `W ⊆ V` to `V`. -/
theorem withPiece_valid' {W V : Finset α} {t : ℕ} {T : SplitJohnsonTree α}
    (hT : T.Live ∧ T.AllLeaves (ValidOut W t)) (hWV : W ⊆ V) (hD : (V \ W).card ≤ t) :
    (withPiece (V \ W) T).Live ∧ (withPiece (V \ W) T).AllLeaves (ValidOut V t) := by
  simpa only [sdiff_union_of_subset hWV] using withPiece_valid hT sdiff_disjoint hD

/-- Attaching a dropped piece does not change the path count. -/
@[simp, scoped grind =] theorem count_withPiece (D : Finset α) (T : SplitJohnsonTree α) :
    (withPiece D T).count = T.count := by
  rw [withPiece]
  induction T with
  | leaf _ => rfl
  | node S k ih =>
    simp only [ChoiceTree.bind_node, ChoiceTree.count_node]
    exact sum_congr rfl fun c _ => ih c

/-- `addPiece` is equivariant under `Equiv.Perm`. -/
theorem addPiece_smul (σ : Equiv.Perm α) (D : Finset α) (p : ColoredPartition α ℕ) :
    σ • addPiece D p = addPiece (σ • D) (σ • p) := by
  refine ColoredPartition.ext (funext fun x => ?_) (funext fun x => ?_)
  · simp only [smul_coloredPartition_col, addPiece_col, inv_smul_mem_iff]
  · simp only [smul_coloredPartition_blk, addPiece_blk, inv_smul_mem_iff]
    split_ifs <;> rfl

/-- `addPieceOut` is equivariant under `Equiv.Perm`. -/
theorem addPieceOut_smul (σ : Equiv.Perm α) (D : Finset α) (o : Option (SplitJohnsonOut α)) :
    σ • addPieceOut D o = addPieceOut (σ • D) (σ • o) := by
  rcases o with _ | p | J
  · rfl
  · exact congrArg (some ∘ Sum.inl) (addPiece_smul σ D p)
  · rfl

/-- `withPiece` is equivariant under `ChoiceTree.act`. -/
theorem withPiece_act (σ : Equiv.Perm α) (D : Finset α) (T : SplitJohnsonTree α) :
    (withPiece D T).act σ = withPiece (σ • D) (T.act σ) :=
  (ChoiceTree.act_bind_of_eq σ T fun o => by
    simp only [ChoiceTree.act_leaf, addPieceOut_smul]).symm

end Pieces

/-! ### Coherent Split-or-Johnson (Proposition 5.8 and Babai's Jan 2017 UPCC fix) -/

section CoherentSoJ

variable {R : Type*} [DecidableEq R]

/-- Outputs of Coherent Split-or-Johnson: either a colored `|C₁|/2`-partition of `C₁`, or a
bipartite graph `(W₁, W₂; A)` with ideal-point cells `W₂` on at most `|C₂|/2` blocks. -/
inductive CohOut (R : Type*) where
  /-- Admissible colored `|C₁|/2`-partition of `C₁`. -/
  | part : ColoredPartition R ℕ → CohOut R
  /-- Reduced bipartite graph `(W₁, W₂; A)` with `|W₂| ≤ |C₂|/2` and half-size twin bound. -/
  | bip : Finset R → Finset (Finset R) → (R → Finset R → Bool) → CohOut R

/-- `Equiv.Perm R` acts on `CohOut R`. -/
instance : MulAction (Equiv.Perm R) (CohOut R) where
  smul σ
    | .part p => .part (σ • p)
    | .bip W₁ W₂ A => .bip (σ • W₁) (σ • W₂) fun x B => A (σ⁻¹ • x) (σ⁻¹ • B)
  one_smul o := by
    cases o with
    | part p => exact congrArg CohOut.part (one_smul _ p)
    | bip W₁ W₂ A =>
      change CohOut.bip _ _ _ = _
      simp only [one_smul, inv_one]
  mul_smul σ τ o := by
    cases o with
    | part p => exact congrArg CohOut.part (mul_smul σ τ p)
    | bip W₁ W₂ A =>
      change CohOut.bip _ _ _ =
        CohOut.bip (σ • τ • W₁) (σ • τ • W₂) fun x B => A (τ⁻¹ • σ⁻¹ • x) (τ⁻¹ • σ⁻¹ • B)
      simp only [mul_smul, mul_inv_rev]

/-- Action of `Equiv.Perm R` on a `CohOut.part` value. -/
@[simp, scoped grind =] theorem CohOut.smul_part (σ : Equiv.Perm R) (p : ColoredPartition R ℕ) :
    σ • CohOut.part p = CohOut.part (σ • p) := rfl

/-- Action of `Equiv.Perm R` on a `CohOut.bip` value. -/
@[simp, scoped grind =] theorem CohOut.smul_bip (σ : Equiv.Perm R) (W₁ : Finset R)
    (W₂ : Finset (Finset R)) (A : R → Finset R → Bool) :
    σ • CohOut.bip W₁ W₂ A = CohOut.bip (σ • W₁) (σ • W₂) fun x B => A (σ⁻¹ • x) (σ⁻¹ • B) := rfl

/-- Color-`g` edge predicate from a vertex `x` to a cell `B`. -/
def bipEdge (c : R → R → ℕ) (g : ℕ) (x : R) (B : Finset R) : Bool :=
  decide (∃ y ∈ B, c x y = g)

omit [DecidableEq R] in
/-- Characterization of `bipEdge c g x B = true`. -/
@[simp, scoped grind =] theorem bipEdge_eq_true (c : R → R → ℕ) (g : ℕ) (x : R) (B : Finset R) :
    bipEdge c g x B = true ↔ ∃ y ∈ B, c x y = g := by
  simp only [bipEdge, decide_eq_true_eq]

/-- Off-diagonal colors of `c` on `S` whose undirected color graph is disconnected. -/
def disconn (S : Finset R) (c : R → R → ℕ) : Finset ℕ :=
  (offCols S c).filter fun r => ∃ x ∈ S, colorComp S c r x ≠ S

/-- Membership in `disconn S c`. -/
@[simp, scoped grind =] theorem mem_disconn {S : Finset R} {c : R → R → ℕ} {r : ℕ} :
    r ∈ disconn S c ↔ r ∈ offCols S c ∧ ∃ x ∈ S, colorComp S c r x ≠ S := by
  simp only [disconn, mem_filter]

/-- **Coherent Split-or-Johnson** (Helfgott-Bajpai-Dona, Proposition 5.8, incorporating Babai's
January 2017 UPCC fix): branches on at most one point `y ∈ C₂` to produce either a colored
`|C₁|/2`-partition of `C₁` or a reduced bipartite graph on at most `|C₂|/2` cells. -/
def cohSoj (C₁ C₂ : Finset R) (c : R → R → ℕ) : ChoiceTree R (Option (CohOut R)) :=
  if h₁ : (disconn C₁ c).Nonempty then
    .leaf (some (.part (ColoredPartition.ofColorComp C₁ C₁ c ((disconn C₁ c).min' h₁) fun _ => 0)))
  else
    let cols := (C₁ ×ˢ C₂).image fun p => c p.1 p.2
    if h₂ : (disconn C₂ c).Nonempty then
      let red := (disconn C₂ c).min' h₂
      let big := cols.filter fun k =>
        ∃ w ∈ C₂, C₁.card < 2 * (C₁.filter fun x => c x w = k).card
      if hv : big.Nonempty then
        let violet := big.min' hv
        let good := (C₂.image (colorComp C₂ c red)).filter fun B =>
          ∀ x ∈ C₁, 2 * (bipTwinClass C₁ B (fun x y => decide (c x y = violet)) x).card ≤ C₁.card
        if good.Nonempty then
          .node (C₂.filter fun y => colorComp C₂ c red y ∈ good) fun y =>
            .leaf (some (.bip C₁ ((colorComp C₂ c red y).image singleton) (bipEdge c violet)))
        else if hg : (cols.erase violet).Nonempty then
          .leaf (some (.bip C₁ (C₂.image (colorComp C₂ c red))
            (bipEdge c ((cols.erase violet).min' hg))))
        else .leaf none
      else
        .node C₂ fun w => .leaf (some (.part (ColoredPartition.ofColoring C₁ fun x => c x w)))
    else
      .node C₂ fun y =>
        let big := cols.filter fun k => C₁.card < 2 * (C₁.filter fun x => c x y = k).card
        if hv : big.Nonempty then
          let violet := big.min' hv
          let blues := (offCols C₂ c).filter fun b =>
            0 < (C₂.filter fun z => c y z = b).card ∧
              2 * (C₂.filter fun z => c y z = b).card < C₂.card
          if hb : blues.Nonempty then
            .leaf (some (.bip (C₁.filter fun x => c x y = violet)
              ((C₂.filter fun z => c y z = blues.min' hb).image singleton) (bipEdge c violet)))
          else .leaf none
        else .leaf (some (.part (ColoredPartition.ofColoring C₁ fun x => c x y)))

/-- Unfolding equation for `cohSoj`. -/
theorem cohSoj_eq (C₁ C₂ : Finset R) (c : R → R → ℕ) : cohSoj C₁ C₂ c =
    if h₁ : (disconn C₁ c).Nonempty then
      .leaf (some (.part
        (ColoredPartition.ofColorComp C₁ C₁ c ((disconn C₁ c).min' h₁) fun _ => 0)))
    else
      let cols := (C₁ ×ˢ C₂).image fun p => c p.1 p.2
      if h₂ : (disconn C₂ c).Nonempty then
        let red := (disconn C₂ c).min' h₂
        let big := cols.filter fun k =>
          ∃ w ∈ C₂, C₁.card < 2 * (C₁.filter fun x => c x w = k).card
        if hv : big.Nonempty then
          let violet := big.min' hv
          let good := (C₂.image (colorComp C₂ c red)).filter fun B =>
            ∀ x ∈ C₁, 2 * (bipTwinClass C₁ B (fun x y => decide (c x y = violet)) x).card ≤ C₁.card
          if good.Nonempty then
            .node (C₂.filter fun y => colorComp C₂ c red y ∈ good) fun y =>
              .leaf (some (.bip C₁ ((colorComp C₂ c red y).image singleton) (bipEdge c violet)))
          else if hg : (cols.erase violet).Nonempty then
            .leaf (some (.bip C₁ (C₂.image (colorComp C₂ c red))
              (bipEdge c ((cols.erase violet).min' hg))))
          else .leaf none
        else
          .node C₂ fun w => .leaf (some (.part (ColoredPartition.ofColoring C₁ fun x => c x w)))
      else
        .node C₂ fun y =>
          let big := cols.filter fun k => C₁.card < 2 * (C₁.filter fun x => c x y = k).card
          if hv : big.Nonempty then
            let violet := big.min' hv
            let blues := (offCols C₂ c).filter fun b =>
              0 < (C₂.filter fun z => c y z = b).card ∧
                2 * (C₂.filter fun z => c y z = b).card < C₂.card
            if hb : blues.Nonempty then
              .leaf (some (.bip (C₁.filter fun x => c x y = violet)
                ((C₂.filter fun z => c y z = blues.min' hb).image singleton) (bipEdge c violet)))
            else .leaf none
          else .leaf (some (.part (ColoredPartition.ofColoring C₁ fun x => c x y))) := by
  rw [cohSoj]

/-- Validity contract for a leaf of `cohSoj C₁ C₂ c`. -/
@[expose] def CohValid (C₁ C₂ : Finset R) : Option (CohOut R) → Prop
  | some (.part p) => IsColoredPartition C₁ (C₁.card / 2) p
  | some (.bip W₁ W₂ A) =>
      W₁ ⊆ C₁ ∧ C₁.card ≤ 2 * W₁.card ∧ (∀ B ∈ W₂, B.Nonempty ∧ B ⊆ C₂) ∧
        (∀ B ∈ W₂, ∀ B' ∈ W₂, B ≠ B' → Disjoint B B') ∧ 2 * W₂.card ≤ C₂.card ∧
        ∀ x ∈ W₁, 2 * (bipTwinClass W₁ W₂ A x).card ≤ W₁.card
  | none => False

/-- Path count of `cohSoj` is at most `max 1 |C₂|`. -/
theorem count_cohSoj_le (C₁ C₂ : Finset R) (c : R → R → ℕ) :
    (cohSoj C₁ C₂ c).count ≤ max 1 C₂.card := by
  unfold cohSoj
  dsimp only
  split_ifs
  all_goals try exact le_max_left _ _
  · exact (ChoiceTree.count_node_le (B := 1) _ _ fun _ _ => le_rfl).trans
      (by rw [mul_one]; exact (card_filter_le _ _).trans (le_max_right _ _))
  · exact (ChoiceTree.count_node_le (B := 1) _ _ fun _ _ => le_rfl).trans
      (by rw [mul_one]; exact le_max_right _ _)
  · exact (ChoiceTree.count_node_le (B := 1) _ _ fun _ _ => by split_ifs <;> exact le_rfl).trans
      (by rw [mul_one]; exact le_max_right _ _)

/-- Every bipartite leaf of `cohSoj C₁ C₂ c` has left side in `C₁` and right blocks in `C₂`. -/
theorem cohSoj_bip_subset (C₁ C₂ : Finset R) (c : R → R → ℕ) :
    (cohSoj C₁ C₂ c).AllLeaves fun o =>
      ∀ W₁ W₂ A', o = some (.bip W₁ W₂ A') → W₁ ⊆ C₁ ∧ ∀ B ∈ W₂, B ⊆ C₂ := by
  unfold cohSoj
  dsimp only
  split_ifs
  · rintro _ _ _ ⟨⟩
  · rintro _ _ _ _ _ ⟨⟩
    refine ⟨Subset.rfl, fun _ hB => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hB
    exact singleton_subset_iff.mpr (colorComp_subset _ _ _ _ hz)
  · rintro _ _ _ ⟨⟩
    refine ⟨Subset.rfl, fun _ hB => ?_⟩
    obtain ⟨_, _, rfl⟩ := mem_image.mp hB
    exact colorComp_subset _ _ _ _
  · rintro _ _ _ ⟨⟩
  · rintro _ _ _ _ _ ⟨⟩
  · intro y _
    dsimp only
    split_ifs
    · rintro _ _ _ ⟨⟩
      refine ⟨filter_subset _ _, fun _ hB => ?_⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hB
      exact singleton_subset_iff.mpr (filter_subset _ _ hz)
    · rintro _ _ _ ⟨⟩
    · rintro _ _ _ ⟨⟩

/-- In a homogeneous non-clique coherent configuration on `S`, every vertex `y ∈ S` has an
off-diagonal color `b ∈ offCols S c` with `0 < outValency S c y b` and
`2 * outValency S c y b < S.card`. -/
theorem exists_small_offCol {S : Finset R} {c : R → R → ℕ} (hc : IsCoh2On S c) (hh : IsHomog S c)
    (hncl : ¬ IsClique c S) {y : R} (hy : y ∈ S) :
    ∃ b ∈ offCols S c, 0 < outValency S c y b ∧ 2 * outValency S c y b < S.card := by
  have hcl := hncl
  rw [isClique_iff] at hcl
  push Not at hcl
  obtain ⟨u, hu, v, hv, u', hu', v', hv', huv, hu'v', hne⟩ := hcl
  have hpos {p q : R} (hp : p ∈ S) (hq : q ∈ S) : 0 < outValency S c y (c p q) := by
    rw [hc.outValency_eq hy hp (isHomog_iff.mp hh y hy p hp), outValency_eq_card_filter]
    exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  have hsub {p q : R} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
      S.filter (fun z => c y z = c p q) ⊆ S.erase y := fun z hz =>
    mem_erase.mpr ⟨fun e => hpq ((hc.diag_iff hy hy hp hq (e ▸ (mem_filter.mp hz).2)).mp rfl),
      (mem_filter.mp hz).1⟩
  have hcard := card_le_card (union_subset (hsub hu hv huv) (hsub hu' hv' hu'v'))
  rw [card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)),
    card_erase_of_mem hy, ← outValency_eq_card_filter, ← outValency_eq_card_filter] at hcard
  by_cases h₁ : 2 * outValency S c y (c u v) < S.card
  · exact ⟨c u v, mem_offCols.mpr ⟨u, hu, v, hv, huv, rfl⟩, hpos hu hv, h₁⟩
  · exact ⟨c u' v', mem_offCols.mpr ⟨u', hu', v', hv', hu'v', rfl⟩, hpos hu' hv',
      by have := card_pos.mpr ⟨y, hy⟩; omega⟩

private theorem colorComp_ne_of_mem_disconn {S : Finset R} {c : R → R → ℕ} (hc : IsCoh2On S c)
    (hh : IsHomog S c) {r : ℕ} (hr : r ∈ disconn S c) {v : R} (hv : v ∈ S) :
    colorComp S c r v ≠ S := by
  obtain ⟨_, x, hx, hne⟩ := mem_disconn.mp hr
  intro hv'
  exact hne <| eq_of_subset_of_card_le (colorComp_subset S c r x) <| by
    rw [hc.card_colorComp_eq hh r hx hv, hv']

private theorem disjoint_colorComp {S : Finset R} {c : R → R → ℕ} {r : ℕ} {B B' : Finset R}
    (hB : B ∈ S.image (colorComp S c r)) (hB' : B' ∈ S.image (colorComp S c r)) (hne : B ≠ B') :
    Disjoint B B' := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hB
  obtain ⟨y', _, rfl⟩ := mem_image.mp hB'
  exact disjoint_left.mpr fun _ hz hz' =>
    hne ((colorComp_eq_of_mem hz).symm.trans (colorComp_eq_of_mem hz'))

private theorem two_mul_card_colorComps_le {S : Finset R} {c : R → R → ℕ} (hc : IsCoh2On S c)
    (hh : IsHomog S c) {r : ℕ} (hr : r ∈ offCols S c) :
    2 * (S.image (colorComp S c r)).card ≤ S.card := by
  have hU : (S.image (colorComp S c r)).biUnion id = S := by
    refine Subset.antisymm (fun _ hz => ?_)
      (fun z hz => mem_biUnion.mpr ⟨colorComp S c r z, mem_image_of_mem _ hz,
        self_mem_colorComp hz⟩)
    obtain ⟨_, hB, hzB⟩ := mem_biUnion.mp hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hB
    exact colorComp_subset S c r y hzB
  have hcard := card_biUnion (s := S.image (colorComp S c r)) (t := id)
    fun _ hB _ hB' hne => disjoint_colorComp hB hB' hne
  rw [hU] at hcard
  rw [hcard, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun _ hB => ?_
  obtain ⟨_, hy, rfl⟩ := mem_image.mp hB
  exact hc.two_le_card_colorComp hh hr hy

private theorem bipTwinClass_image_singleton (V B : Finset R) (c : R → R → ℕ) (g : ℕ) (x : R) :
    bipTwinClass V (B.image singleton) (bipEdge c g) x =
      bipTwinClass V B (fun a b => decide (c a b = g)) x := by
  refine Finset.ext fun x' => ?_
  simp only [mem_bipTwinClass, forall_mem_image, bipEdge, mem_singleton, exists_eq_left]

/-- Bundled hypotheses of Coherent Split-or-Johnson (Helfgott-Bajpai-Dona, Proposition 5.8). -/
structure CohHyp (C₁ C₂ : Finset R) (c : R → R → ℕ) : Prop where
  /-- `c` is a classical coherent configuration on `C₁ ∪ C₂`. -/
  coh : IsCoh2On (C₁ ∪ C₂) c
  /-- `C₁` is homogeneous (single diagonal color). -/
  hom₁ : IsHomog C₁ c
  /-- `C₂` is homogeneous (single diagonal color). -/
  hom₂ : IsHomog C₂ c
  /-- `C₁` and `C₂` have distinct diagonal colors. -/
  sep : ∀ x ∈ C₁, ∀ y ∈ C₂, c x x ≠ c y y
  /-- `c` is nonconstant on `C₁ × C₂`. -/
  nonconst : ∃ x ∈ C₁, ∃ y ∈ C₂, ∃ x' ∈ C₁, ∃ y' ∈ C₂, c x y ≠ c x' y'
  /-- `c` is not a clique on `C₂`. -/
  noclique : ¬ IsClique c C₂

namespace CohHyp

variable {C₁ C₂ : Finset R} {c : R → R → ℕ} (H : CohHyp C₁ C₂ c)
include H

private theorem coh₁ : IsCoh2On C₁ c :=
  H.coh.subset subset_union_left fun x hx y hy hxy =>
    (mem_union.mp hy).elim id fun hy₂ => absurd hxy (H.sep x hx y hy₂)

private theorem coh₂ : IsCoh2On C₂ c :=
  H.coh.subset subset_union_right fun x hx y hy hxy =>
    (mem_union.mp hy).elim (fun hy₁ => absurd hxy.symm (H.sep y hy₁ x hx)) id

private theorem two_le_card₂ : 2 ≤ C₂.card := by
  by_contra h
  refine H.noclique (isClique_iff.mpr fun u hu v hv _ _ _ _ huv _ => ?_)
  exact absurd (card_le_one.mp (by omega) u hu v hv) huv

private theorem nonempty₂ : C₂.Nonempty := card_pos.mp (by have := H.two_le_card₂; omega)

private theorem mem_of_color {x y x₀ y₀ : R} (hx : x ∈ C₁ ∪ C₂) (hy : y ∈ C₁ ∪ C₂) (hx₀ : x₀ ∈ C₁)
    (hy₀ : y₀ ∈ C₂) (h : c x y = c x₀ y₀) : x ∈ C₁ ∧ y ∈ C₂ :=
  ⟨(mem_union.mp hx).elim id fun hx₂ =>
      absurd (H.coh.left_diag_eq hx hy (mem_union_left _ hx₀) (mem_union_right _ hy₀) h).symm
        (H.sep x₀ hx₀ x hx₂),
   (mem_union.mp hy).elim (fun hy₁ =>
      absurd (H.coh.right_diag_eq hx hy (mem_union_left _ hx₀) (mem_union_right _ hy₀) h)
        (H.sep y hy₁ y₀ hy₀)) id⟩

private theorem indeg_eq {z w x₀ y₀ : R} (hz : z ∈ C₂) (hw : w ∈ C₂) (hx₀ : x₀ ∈ C₁)
    (hy₀ : y₀ ∈ C₂) :
    (C₁.filter fun x => c x z = c x₀ y₀).card = (C₁.filter fun x => c x w = c x₀ y₀).card := by
  have hfilt (u : R) (hu : u ∈ C₂) :
      (C₁ ∪ C₂).filter (fun x => c x u = c x₀ y₀) = C₁.filter fun x => c x u = c x₀ y₀ :=
    Finset.ext fun x => by
      simp only [mem_filter]
      exact ⟨fun ⟨hx, h⟩ => ⟨(H.mem_of_color hx (mem_union_right _ hu) hx₀ hy₀ h).1, h⟩,
        fun ⟨hx, h⟩ => ⟨mem_union_left _ hx, h⟩⟩
  rw [← hfilt z hz, ← hfilt w hw]
  simpa only [inValency_eq_card_filter] using
    H.coh.inValency_eq (mem_union_right _ hz) (mem_union_right _ hw)
      (isHomog_iff.mp H.hom₂ z hz w hw) (c x₀ y₀)

private theorem outdeg_eq {x x' x₀ y₀ : R} (hx : x ∈ C₁) (hx' : x' ∈ C₁) (hx₀ : x₀ ∈ C₁)
    (hy₀ : y₀ ∈ C₂) :
    (C₂.filter fun z => c x z = c x₀ y₀).card = (C₂.filter fun z => c x' z = c x₀ y₀).card := by
  have hsub (u : R) (hu : u ∈ C₁) :
      C₂.filter (fun z => c u z = c x₀ y₀) = (C₁ ∪ C₂).filter fun z => c u z = c x₀ y₀ :=
    Subset.antisymm (filter_subset_filter _ subset_union_right) fun z hz => by
      obtain ⟨hzU, hcz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(H.mem_of_color (mem_union_left _ hu) hzU hx₀ hy₀ hcz).2, hcz⟩
  rw [hsub x hx, hsub x' hx', ← outValency_eq_card_filter, ← outValency_eq_card_filter]
  exact H.coh.outValency_eq (mem_union_left _ hx) (mem_union_left _ hx')
    (isHomog_iff.mp H.hom₁ x hx x' hx') (c x₀ y₀)

private theorem fiberOn_right {y₀ : R} (hy₀ : y₀ ∈ C₂) :
    fiberOn (C₁ ∪ C₂) c (c y₀ y₀) = C₂ :=
  Finset.ext fun w => by
    simp only [mem_fiberOn, mem_union]
    exact ⟨fun ⟨hw, h⟩ => hw.elim (fun hw₁ => absurd h (H.sep w hw₁ y₀ hy₀)) id,
      fun hw => ⟨Or.inr hw, isHomog_iff.mp H.hom₂ w hw y₀ hy₀⟩⟩

private theorem filter_left_eq {x₀ : R} (hx₀ : x₀ ∈ C₁) (P : R → Prop) [DecidablePred P] :
    (C₁ ∪ C₂).filter (fun x => c x x = c x₀ x₀ ∧ P x) = C₁.filter P :=
  Finset.ext fun x => by
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hx, h, hP⟩ => ⟨hx.elim id fun hx₂ => absurd h.symm (H.sep x₀ hx₀ x hx₂), hP⟩,
      fun ⟨hx, hP⟩ => ⟨Or.inl hx, isHomog_iff.mp H.hom₁ x hx x₀ hx₀, hP⟩⟩

omit H in
private theorem singleton_cells_spec {S : Finset R} (hS : S ⊆ C₂) :
    (∀ B ∈ S.image (singleton : R → Finset R), B.Nonempty ∧ B ⊆ C₂) ∧
      ∀ B ∈ S.image (singleton : R → Finset R), ∀ B' ∈ S.image (singleton : R → Finset R),
        B ≠ B' → Disjoint B B' :=
  ⟨fun _ hB => let ⟨z, hz, e⟩ := mem_image.mp hB
      e ▸ ⟨singleton_nonempty z, singleton_subset_iff.mpr (hS hz)⟩,
   fun _ hB _ hB' hne => let ⟨_, _, e⟩ := mem_image.mp hB; let ⟨_, _, e'⟩ := mem_image.mp hB'
      e ▸ e' ▸ disjoint_singleton.mpr fun h => hne (by rw [← e, ← e', h])⟩

private theorem valid_good {r v : ℕ} {y : R} (hy : y ∈ C₂) (hr : r ∈ disconn C₂ c)
    (hgood : ∀ x ∈ C₁,
      2 * (bipTwinClass C₁ (colorComp C₂ c r y) (fun a b => decide (c a b = v)) x).card ≤
        C₁.card) :
    CohValid C₁ C₂ (some (.bip C₁ ((colorComp C₂ c r y).image singleton) (bipEdge c v))) := by
  obtain ⟨hcell, hdisj⟩ := singleton_cells_spec (colorComp_subset C₂ c r y)
  refine ⟨Subset.rfl, by omega, hcell, hdisj, ?_, fun x hx => ?_⟩
  · rw [card_image_of_injective _ singleton_injective]
    exact H.coh₂.two_mul_card_colorComp_le H.hom₂ r
      (colorComp_ne_of_mem_disconn H.coh₂ H.hom₂ hr hy)
  · rw [bipTwinClass_image_singleton]
    exact hgood x hx

private theorem exists_nonedge_contract {r v g : ℕ} {x₁ y₁ y₀ w : R} (hx₁ : x₁ ∈ C₁) (hy₁ : y₁ ∈ C₂)
    (hy₀ : y₀ ∈ C₂) (hw : w ∈ C₂) (hv₁ : c x₁ y₁ = v) (hgv : g ≠ v)
    (hvw : C₁.card < 2 * (C₁.filter fun x => c x w = v).card)
    (hbad : ∃ x ∈ C₁,
      C₁.card < 2 * (bipTwinClass C₁ (colorComp C₂ c r y₀)
        (fun a b => decide (c a b = v)) x).card) :
    ∃ x ∈ C₁, ∃ B ∈ C₂.image (colorComp C₂ c r), bipEdge c g x B = false := by
  obtain ⟨x, hx, hT⟩ := hbad
  refine ⟨x, hx, colorComp C₂ c r y₀, mem_image_of_mem _ hy₀, Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨z, hz, hxz⟩ := (bipEdge_eq_true c g x _).mp h
  have hdisj : Disjoint (bipTwinClass C₁ (colorComp C₂ c r y₀) (fun a b => decide (c a b = v)) x)
      (C₁.filter fun x' => c x' z = v) := disjoint_left.mpr fun x' hx' hxv =>
    hgv (hxz.symm.trans (by simpa [(mem_filter.mp hxv).2] using (mem_bipTwinClass.mp hx').2 z hz))
  have hsub := union_subset (bipTwinClass_subset C₁ (colorComp C₂ c r y₀)
      (fun a b => decide (c a b = v)) x) (filter_subset (fun x' => c x' z = v) C₁)
  have hsum : (bipTwinClass C₁ (colorComp C₂ c r y₀) (fun a b => decide (c a b = v)) x).card +
      (C₁.filter fun x' => c x' z = v).card ≤ C₁.card := by finset_card
  have hin := hv₁ ▸ H.indeg_eq (colorComp_subset C₂ c r y₀ hz) hw hx₁ hy₁
  omega

private theorem valid_contract {r v g : ℕ} (hr : r ∈ disconn C₂ c)
    (hv : v ∈ ((C₁ ×ˢ C₂).image fun p => c p.1 p.2) ∧
      ∃ w ∈ C₂, C₁.card < 2 * (C₁.filter fun x => c x w = v).card)
    (hgood : ∀ y ∈ C₂, ∃ x ∈ C₁,
      C₁.card < 2 * (bipTwinClass C₁ (colorComp C₂ c r y)
        (fun a b => decide (c a b = v)) x).card)
    (hg : g ∈ ((C₁ ×ˢ C₂).image fun p => c p.1 p.2).erase v) :
    CohValid C₁ C₂ (some (.bip C₁ (C₂.image (colorComp C₂ c r)) (bipEdge c g))) := by
  obtain ⟨⟨x₀, y₀⟩, hp₀, hg₀⟩ := mem_image.mp (mem_erase.mp hg).2
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hv.1
  obtain ⟨w, hw, hvw⟩ := hv.2
  obtain ⟨hx₀, hy₀⟩ := mem_product.mp hp₀
  have hS₂ := H.fiberOn_right hy₀
  have hdeg₁ (x : R) (hx : x ∈ C₁) :
      ((C₂.image (colorComp C₂ c r)).filter fun B => bipEdge c g x B).card =
        ((C₂.image (colorComp C₂ c r)).filter fun B => bipEdge c g x₀ B).card := by
    simpa only [hS₂, bipEdge_eq_true] using H.coh.contract_deg_points (c y₀ y₀) r g
      (mem_union_left _ hx) (mem_union_left _ hx₀) (isHomog_iff.mp H.hom₁ x hx x₀ hx₀)
  have hdeg₂ (B : Finset R) (hB : B ∈ C₂.image (colorComp C₂ c r)) :
      (C₁.filter fun x => bipEdge c g x B).card =
        (C₁.filter fun x => bipEdge c g x (colorComp C₂ c r y₀)).card := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
    simpa only [hS₂, H.filter_left_eq hx₀, bipEdge_eq_true] using
      H.coh.contract_deg_blocks (c x₀ x₀) (c y₀ y₀) r g (mem_union_right _ hy)
        (mem_union_right _ hy₀) (isHomog_iff.mp H.hom₂ y hy y₀ hy₀) rfl
  exact ⟨Subset.rfl, by omega,
    fun _ hB => let ⟨y, hy, e⟩ := mem_image.mp hB
      e ▸ ⟨⟨y, self_mem_colorComp hy⟩, colorComp_subset _ _ _ _⟩,
    fun _ hB _ hB' hne => disjoint_colorComp hB hB' hne,
    two_mul_card_colorComps_le H.coh₂ H.hom₂ (mem_disconn.mp hr).1,
    fun x _ => two_mul_card_bipTwinClass_le hdeg₁ hdeg₂
      ⟨x₀, hx₀, colorComp C₂ c r y₀, mem_image_of_mem _ hy₀,
        (bipEdge_eq_true c g x₀ _).mpr ⟨y₀, self_mem_colorComp hy₀, hg₀⟩⟩
      (H.exists_nonedge_contract (mem_product.mp hp₁).1 (mem_product.mp hp₁).2 hy₀ hw hv₁
        (mem_erase.mp hg).1 hvw (hgood y₀ hy₀)) x⟩

private theorem rev_iff {x y x₀ y₀ : R} (hx : x ∈ C₁ ∪ C₂) (hy : y ∈ C₁ ∪ C₂) (hx₀ : x₀ ∈ C₁ ∪ C₂)
    (hy₀ : y₀ ∈ C₁ ∪ C₂) : c x y = c x₀ y₀ ↔ c y x = c y₀ x₀ :=
  ⟨fun h => H.coh.transpose_eq hx hy hx₀ hy₀ h, fun h => H.coh.transpose_eq hy hx hy₀ hx₀ h⟩

private theorem semiregular_prim {y x₂ z₂ : R} {v b : ℕ} (hy : y ∈ C₂)
    (hvcols : v ∈ (C₁ ×ˢ C₂).image fun p => c p.1 p.2)
    (hx₂ : x₂ ∈ C₁.filter fun x => c x y = v) (hz₂ : z₂ ∈ C₂.filter fun z => c y z = b) :
    (∀ x ∈ C₁.filter fun x => c x y = v,
      (((C₂.filter fun z => c y z = b).image singleton).filter fun B => bipEdge c v x B).card =
        (((C₂.filter fun z => c y z = b).image singleton).filter
          fun B => bipEdge c v x₂ B).card) ∧
    (∀ B ∈ (C₂.filter fun z => c y z = b).image singleton,
      ((C₁.filter fun x => c x y = v).filter fun x => bipEdge c v x B).card =
        ((C₁.filter fun x => c x y = v).filter fun x => bipEdge c v x {z₂}).card) := by
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hvcols
  obtain ⟨hx₁, hy₁⟩ := mem_product.mp hp₁
  obtain ⟨hz₂C, hz₂b⟩ := mem_filter.mp hz₂
  let m₁ {x} (hx : x ∈ C₁) := mem_union_left C₂ hx
  let m₂ {z} (hz : z ∈ C₂) := mem_union_right C₁ hz
  have hrb {z} (hz : z ∈ C₁ ∪ C₂) := hz₂b ▸ H.rev_iff (m₂ hy) hz (m₂ hy) (m₂ hz₂C)
  have hrv {x w} (hx : x ∈ C₁ ∪ C₂) (hw : w ∈ C₂) := hv₁ ▸ H.rev_iff hx (m₂ hw) (m₁ hx₁) (m₂ hy₁)
  have h₁ (a : R) : (((C₂.filter fun z => c y z = b).image singleton).filter
      fun B => bipEdge c v a B = true).card = interNum (C₁ ∪ C₂) c a y v (c z₂ y) := by
    rw [filter_image, card_image_of_injective _ singleton_injective, interNum_eq_card_filter]
    exact congrArg card (Finset.ext fun z => by
      simp only [mem_filter, bipEdge_eq_true, mem_singleton, exists_eq_left]
      exact ⟨fun ⟨⟨hz, hyz⟩, haz⟩ => ⟨m₂ hz, haz, (hrb (m₂ hz)).mp hyz⟩, fun ⟨hz, haz, hzy⟩ =>
        ⟨⟨(mem_union.mp hz).elim (fun hz₁ => absurd (H.coh.right_diag_eq (m₂ hy) hz (m₂ hy)
          (m₂ hz₂C) (((hrb hz).mpr hzy).trans hz₂b.symm)) (H.sep z hz₁ z₂ hz₂C)) id,
          (hrb hz).mpr hzy⟩, haz⟩⟩)
  have h₂ (w : R) (hw : w ∈ C₂) : ((C₁.filter fun x => c x y = v).filter
      fun x => bipEdge c v x {w} = true).card = interNum (C₁ ∪ C₂) c w y (c y₁ x₁) v := by
    rw [interNum_eq_card_filter]
    exact congrArg card (Finset.ext fun x => by
      simp only [mem_filter, bipEdge_eq_true, mem_singleton, exists_eq_left]
      exact ⟨fun ⟨⟨hx, h1⟩, h2⟩ => ⟨m₁ hx, (hrv (m₁ hx) hw).mp h2, h1⟩,
        fun ⟨hx, hwx, h1⟩ => ⟨⟨(H.mem_of_color hx (m₂ hy) hx₁ hy₁ (h1.trans hv₁.symm)).1, h1⟩,
          (hrv hx hw).mpr hwx⟩⟩)
  exact ⟨fun x hx => by
      rw [h₁ x, h₁ x₂]
      exact H.coh.interNum_eq (m₁ (mem_filter.mp hx).1) (m₂ hy) (m₁ (mem_filter.mp hx₂).1) (m₂ hy)
        ((mem_filter.mp hx).2.trans (mem_filter.mp hx₂).2.symm) _ _,
    fun _ hB => by
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hB
      rw [h₂ z (mem_filter.mp hz).1, h₂ z₂ hz₂C]
      exact H.coh.interNum_eq (m₂ (mem_filter.mp hz).1) (m₂ hy) (m₂ hz₂C) (m₂ hy)
        ((hrb (m₂ (mem_filter.mp hz).1)).mp (mem_filter.mp hz).2) _ _⟩

private theorem exists_nonedge_prim {y x₂ z₂ : R} {v b : ℕ} (hy : y ∈ C₂) (hprim : disconn C₂ c = ∅)
    (hvcols : v ∈ (C₁ ×ˢ C₂).image fun p => c p.1 p.2) (hboff : b ∈ offCols C₂ c)
    (hx₂ : x₂ ∈ C₁.filter fun x => c x y = v) (hz₂ : z₂ ∈ C₂.filter fun z => c y z = b) :
    ∃ x ∈ C₁.filter fun x => c x y = v,
      ∃ B ∈ (C₂.filter fun z => c y z = b).image singleton, bipEdge c v x B = false := by
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hvcols
  obtain ⟨hx₁, hy₁⟩ := mem_product.mp hp₁
  let m₁ {x} (hx : x ∈ C₁) := mem_union_left C₂ hx
  let m₂ {z} (hz : z ∈ C₂) := mem_union_right C₁ hz
  have hz₂C : z₂ ∈ C₂ := (mem_filter.mp hz₂).1
  by_contra hall
  push Not at hall
  have hTyz (x : R) (hx : x ∈ C₁) : c x y = v ↔ c x z₂ = v := by
    have heq := eq_of_subset_of_card_le (fun x' hx' => mem_filter.mpr ⟨(mem_filter.mp hx').1, by
        simpa [bipEdge_eq_true] using hall x' hx' {z₂} (mem_image_of_mem _ hz₂)⟩)
      (hv₁ ▸ H.indeg_eq hz₂C hy hx₁ hy₁).le
    simpa only [mem_filter, hx, true_and, eq_iff_iff] using congrArg (x ∈ ·) heq
  have hrv {x a} (hx : x ∈ C₁ ∪ C₂) (ha : a ∈ C₂) := hv₁ ▸ H.rev_iff hx (m₂ ha) (m₁ hx₁) (m₂ hy₁)
  have hTw {a w : R} (ha : a ∈ C₂) (hw : w ∈ C₂) : (∀ x ∈ C₁, c x a = v ↔ c x w = v) ↔
      ∀ x ∈ C₁ ∪ C₂, c x x = c x₁ x₁ → (c a x = c y₁ x₁ ↔ c w x = c y₁ x₁) :=
    ⟨fun h x hx hxx => (hrv hx ha).symm.trans <| (h x <| (mem_union.mp hx).elim id fun h₂ =>
        absurd hxx.symm (H.sep x₁ hx₁ x h₂)).trans (hrv hx hw),
     fun h x hx => (hrv (m₁ hx) ha).trans <|
        (h x (m₁ hx) (isHomog_iff.mp H.hom₁ x hx x₁ hx₁)).trans (hrv (m₁ hx) hw).symm⟩
  have htrans {a w : R} (ha : a ∈ C₂) (hw : w ∈ C₂) (h : c y z₂ = c a w) :=
    (hTw ha hw).mpr ((H.coh.twin_iff (c x₁ x₁) (c y₁ x₁) (m₂ hy) (m₂ hz₂C)
      (m₂ ha) (m₂ hw) h).mp ((hTw hy hz₂C).mp hTyz))
  have hcomp : colorComp C₂ c b y = C₂ :=
    by_contra fun hne => notMem_empty b (hprim ▸ mem_disconn.mpr ⟨hboff, y, hy, hne⟩)
  have hall' (w : R) (hw : w ∈ C₂) : ∀ x ∈ C₁, c x y = v ↔ c x w = v := by
    induction (mem_colorComp.mp (hcomp.symm ▸ hw : w ∈ colorComp C₂ c b y)).2 with
    | refl => exact fun _ _ => Iff.rfl
    | @tail a a' _ hab ih =>
      obtain ⟨haC, ha'C, hab'⟩ := colorAdj_iff.mp hab
      exact fun x hx => (ih haC x hx).trans (hab'.elim
        (fun h => htrans haC ha'C ((mem_filter.mp hz₂).2.trans h.symm) x hx)
        (fun h => (htrans ha'C haC ((mem_filter.mp hz₂).2.trans h.symm) x hx).symm))
  have hconst (x : R) (hx : x ∈ C₁) (w : R) (hw : w ∈ C₂) : c x w = v := by
    have hdeg := hv₁ ▸ H.outdeg_eq hx (mem_filter.mp hx₂).1 hx₁ hy₁
    rw [filter_true_of_mem fun z hz => (hall' z hz x₂ (mem_filter.mp hx₂).1).mp
      (mem_filter.mp hx₂).2] at hdeg
    exact ((mem_filter (p := fun z => c x z = v)).mp
      ((eq_of_subset_of_card_le (filter_subset _ _) hdeg.ge).symm ▸ hw)).2
  obtain ⟨x, hx, w, hw, x', hx', w', hw', hne⟩ := H.nonconst
  exact hne ((hconst x hx w hw).trans (hconst x' hx' w' hw').symm)

private theorem valid_prim {y : R} {v b : ℕ} (hy : y ∈ C₂) (hprim : disconn C₂ c = ∅)
    (hv : v ∈ ((C₁ ×ˢ C₂).image fun p => c p.1 p.2) ∧
      C₁.card < 2 * (C₁.filter fun x => c x y = v).card)
    (hb : b ∈ offCols C₂ c ∧ 0 < (C₂.filter fun z => c y z = b).card ∧
      2 * (C₂.filter fun z => c y z = b).card < C₂.card) :
    CohValid C₁ C₂ (some (.bip (C₁.filter fun x => c x y = v)
      ((C₂.filter fun z => c y z = b).image singleton) (bipEdge c v))) := by
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hv.1
  obtain ⟨x₂, hx₂⟩ := card_pos.mp (show 0 < (C₁.filter fun x => c x y = v).card by omega)
  obtain ⟨z₂, hz₂⟩ := card_pos.mp hb.2.1
  obtain ⟨hdeg₁, hdeg₂⟩ := H.semiregular_prim hy hv.1 hx₂ hz₂
  obtain ⟨hcell, hdisj⟩ := singleton_cells_spec (filter_subset (fun z => c y z = b) C₂)
  have hin := hv₁ ▸ H.indeg_eq (mem_filter.mp hz₂).1 hy
    (mem_product.mp hp₁).1 (mem_product.mp hp₁).2
  obtain ⟨x, hx⟩ := inter_nonempty_of_card_lt_card_add_card
    (filter_subset (fun x => c x y = v) C₁) (filter_subset (fun x => c x z₂ = v) C₁) (by omega)
  exact ⟨filter_subset _ _, by omega, hcell, hdisj,
    by rw [card_image_of_injective _ singleton_injective]; omega,
    fun x' _ => two_mul_card_bipTwinClass_le hdeg₁ hdeg₂
      ⟨x, (mem_inter.mp hx).1, {z₂}, mem_image_of_mem _ hz₂,
        by simp [(mem_filter.mp (mem_inter.mp hx).2).2]⟩
      (H.exists_nonedge_prim hy hprim hv.1 hb.1 hx₂ hz₂) x'⟩

end CohHyp

omit [DecidableEq R] in
private theorem ofColoring_valid_of_no_majority {C₁ C₂ : Finset R} {c : R → R → ℕ} {w : R}
    (hw : w ∈ C₂) (h : ¬ (((C₁ ×ˢ C₂).image fun p => c p.1 p.2).filter fun k =>
      C₁.card < 2 * (C₁.filter fun x => c x w = k).card).Nonempty) :
    IsColoredPartition C₁ (C₁.card / 2) (ColoredPartition.ofColoring C₁ fun x => c x w) :=
  isColoredPartition_ofColoring fun x hx => (Nat.le_div_iff_mul_le (by omega)).mpr <|
    not_lt.mp fun hlt => h ⟨c x w, mem_filter.mpr
      ⟨mem_image.mpr ⟨(x, w), mem_product.mpr ⟨hx, hw⟩, rfl⟩, by omega⟩⟩

private theorem cohSoj_imprim2 {C₁ C₂ : Finset R} {c : R → R → ℕ} (H : CohHyp C₁ C₂ c)
    (hd₁ : ¬ (disconn C₁ c).Nonempty) (hd₂ : (disconn C₂ c).Nonempty) :
    (cohSoj C₁ C₂ c).Live ∧ (cohSoj C₁ C₂ c).AllLeaves (CohValid C₁ C₂) := by
  unfold cohSoj
  rw [dite_eq_right hd₁, dite_eq_left hd₂]
  dsimp only
  have hred := min'_mem _ hd₂
  generalize (disconn C₂ c).min' hd₂ = r at hred ⊢
  split_ifs with hv hG hg
  · obtain ⟨_, hB⟩ := hG
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    exact ⟨⟨⟨y₀, mem_filter.mpr ⟨hy₀, hB⟩⟩, fun _ _ => trivial⟩, fun _ hy =>
      H.valid_good (mem_filter.mp hy).1 hred (mem_filter.mp (mem_filter.mp hy).2).2⟩
  · exact ⟨trivial, H.valid_contract hred (mem_filter.mp (min'_mem _ hv))
      (fun y hy => by_contra fun hnot =>
        hG ⟨colorComp C₂ c r y, mem_filter.mpr ⟨mem_image_of_mem _ hy, by simpa using hnot⟩⟩)
      (min'_mem _ hg)⟩
  · obtain ⟨x, hx, w, hw, x', hx', w', hw', hne⟩ := H.nonconst
    exact absurd (if hxw : c x w = _ then
        ⟨c x' w', mem_erase.mpr ⟨fun h => hne (hxw.trans h.symm),
          mem_image.mpr ⟨(x', w'), mem_product.mpr ⟨hx', hw'⟩, rfl⟩⟩⟩
      else ⟨c x w, mem_erase.mpr ⟨hxw, mem_image.mpr ⟨(x, w), mem_product.mpr ⟨hx, hw⟩, rfl⟩⟩⟩) hg
  · exact ⟨⟨H.nonempty₂, fun _ _ => trivial⟩, fun w hw => ofColoring_valid_of_no_majority hw
      fun ⟨k, hk⟩ => hv ⟨k, mem_filter.mpr ⟨(mem_filter.mp hk).1, w, hw, (mem_filter.mp hk).2⟩⟩⟩

/-- **Coherent Split-or-Johnson** (Helfgott-Bajpai-Dona, Proposition 5.8, with Babai's January 2017
UPCC fix): under `CohHyp C₁ C₂ c`, the choice tree `cohSoj C₁ C₂ c` is live, has at most `|C₂|`
paths, and every reachable leaf satisfies `CohValid C₁ C₂`. -/
theorem coherent_split_or_johnson {C₁ C₂ : Finset R} {c : R → R → ℕ} (H : CohHyp C₁ C₂ c) :
    (cohSoj C₁ C₂ c).Live ∧ (cohSoj C₁ C₂ c).count ≤ C₂.card ∧
      (cohSoj C₁ C₂ c).AllLeaves (CohValid C₁ C₂) := by
  have hcnt : (cohSoj C₁ C₂ c).count ≤ C₂.card :=
    (count_cohSoj_le C₁ C₂ c).trans (max_le (by have := H.two_le_card₂; omega) le_rfl)
  by_cases hd₁ : (disconn C₁ c).Nonempty
  · have hmem := mem_disconn.mp (min'_mem _ hd₁)
    obtain ⟨w, hw, _⟩ := hmem.2
    have := card_pos.mpr ⟨w, hw⟩
    refine ⟨?_, hcnt, ?_⟩ <;> (unfold cohSoj; rw [dite_eq_left hd₁])
    · trivial
    · exact isColoredPartition_ofColorComp Subset.rfl (by omega) (by omega)
        ⟨0, fun _ h => iff_of_true h rfl⟩ H.coh₁ H.hom₁ hmem.1 hmem.2
  · by_cases hd₂ : (disconn C₂ c).Nonempty
    · exact let ⟨hl, ha⟩ := cohSoj_imprim2 H hd₁ hd₂; ⟨hl, hcnt, ha⟩
    · refine ⟨?_, hcnt, ?_⟩ <;> (unfold cohSoj; rw [dite_eq_right hd₁, dite_eq_right hd₂])
      · exact ⟨H.nonempty₂, fun _ _ => by dsimp only; split_ifs <;> trivial⟩
      · intro y hy
        dsimp only
        split_ifs with hvy hb
        · exact H.valid_prim hy (not_nonempty_iff_eq_empty.mp hd₂)
            (mem_filter.mp (min'_mem _ hvy)) (mem_filter.mp (min'_mem _ hb))
        · obtain ⟨b, hbo, h1, h2⟩ := exists_small_offCol H.coh₂ H.hom₂ H.noclique hy
          rw [outValency_eq_card_filter] at h1 h2
          exact absurd ⟨b, mem_filter.mpr ⟨hbo, h1, h2⟩⟩ hb
        · exact ofColoring_valid_of_no_majority hy hvy

end CoherentSoJ

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

private example :
    let t : SplitJohnsonTree (Fin 0) :=
      .leaf (some (.inl (ColoredPartition.ofColoring univ fun x => x.elim0)))
    t.Live ∧ t.count = 1 ∧ t.AllLeaves (ValidOut (univ : Finset (Fin 0)) 0) :=
  ⟨trivial, rfl, isColoredPartition_ofColoring fun v => v.elim0⟩

private example :
    let t : SplitJohnsonTree (Fin 1) :=
      .leaf (some (.inl (ColoredPartition.ofColoring univ fun _ => 0)))
    t.Live ∧ t.count = 1 ∧ t.AllLeaves (ValidOut (univ : Finset (Fin 1)) 1) :=
  ⟨trivial, rfl, isColoredPartition_ofColoring fun _ _ => (card_filter_le _ _).trans (by simp)⟩

private example :
    let V : Finset (JohnsonVertex 5 2 ⊕ Fin 5) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Λ : Finset (Finset (JohnsonVertex 5 2 ⊕ Fin 5)) :=
      (univ : Finset (Fin 5)).image fun i => {Sum.inr i}
    let J : CellJohnson (JohnsonVertex 5 2 ⊕ Fin 5) :=
      ⟨V, Λ, 2, fun q => match q with
        | .inl v => v.val.image fun i => {Sum.inr i}
        | .inr _ => ∅⟩
    IsCellJohnson V 5 J ∧
      Nonempty (JohnsonEmbedding J.carrier (fun u v => (J.embed u \ J.embed v).card)
        J.cells.card J.subsetSize) := by
  intro V Λ J
  have hinj : Function.Injective (fun i : Fin 5 =>
      ({Sum.inr i} : Finset (JohnsonVertex 5 2 ⊕ Fin 5))) :=
    fun _ _ h => Sum.inr_injective (singleton_injective h)
  have hcardV : V.card = 10 := by
    rw [card_map, card_univ]
    simp only [JohnsonVertex, Fintype.card_finset_len, Fintype.card_fin]
    rfl
  have hcardΛ : Λ.card = 5 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hJ : IsCellJohnson V 5 J := by
    refine ⟨Subset.rfl, by dsimp only [J]; omega, le_rfl, by dsimp only [J]; omega,
     fun _ ha => let ⟨_, _, hi⟩ := mem_image.mp ha; hi ▸ singleton_nonempty _,
     fun _ ha _ hb hne => let ⟨_, _, hi⟩ := mem_image.mp ha; let ⟨_, _, hj⟩ := mem_image.mp hb
       hi ▸ hj ▸ disjoint_singleton.mpr fun h => hne (by rw [← hi, ← hj, h]),
     fun _ hq => ?_, fun _ hq _ hq' heq => ?_, fun T hT => ?_⟩
    · obtain ⟨v, _, rfl⟩ := mem_map.mp hq
      dsimp only [J, Function.Embedding.coeFn_mk]
      exact mem_powersetCard.mpr ⟨image_subset_image (subset_univ _),
        by rw [card_image_of_injective _ hinj, v.property]⟩
    · obtain ⟨v, _, rfl⟩ := mem_map.mp hq
      obtain ⟨w, _, rfl⟩ := mem_map.mp hq'
      refine congrArg Sum.inl (Subtype.ext (Finset.ext fun i => ?_))
      have hm := congrArg (({Sum.inr i} : Finset (JohnsonVertex 5 2 ⊕ Fin 5)) ∈ ·) heq
      dsimp only [J, Function.Embedding.coeFn_mk] at hm
      exact iff_of_eq (by simpa only [mem_image, hinj.eq_iff, exists_eq_right] using hm)
    · obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
      let S : Finset (Fin 5) := univ.filter fun i => ({Sum.inr i} : Finset _) ∈ T
      have hTimg : S.image (fun i => ({Sum.inr i} : Finset (JohnsonVertex 5 2 ⊕ Fin 5))) = T :=
        Finset.ext fun a => by
          simp only [S, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, hi, ha⟩ => ha ▸ hi, fun ha =>
            let ⟨i, _, hi⟩ := mem_image.mp (hTsub ha); ⟨i, hi ▸ ha, hi⟩⟩
      exact ⟨.inl ⟨S, by rw [← card_image_of_injective S hinj, hTimg, hTcard]⟩,
        mem_map_of_mem _ (mem_univ _), hTimg⟩
  exact ⟨hJ, hJ.toJohnsonEmbedding⟩

private example :
    let R := Fin 6 ⊕ Fin 3
    let p : Fin 6 → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    let C₁ : Finset R := univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let C₂ : Finset R := univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let c : R → R → ℕ := fun a b => match a, b with
      | .inl i, .inl j => (j - i).val
      | .inr i, .inr j => 10 + (j - i).val
      | .inl i, .inr j => 20 + (j - p i).val
      | .inr i, .inl j => 30 + (p j - i).val
    CohHyp C₁ C₂ c ∧ (cohSoj C₁ C₂ c).Live ∧ (cohSoj C₁ C₂ c).count ≤ C₂.card ∧
      (cohSoj C₁ C₂ c).AllLeaves (CohValid C₁ C₂) := by
  intro R p C₁ C₂ c
  have hp : ∀ i j : Fin 6, p (i + j) = p i + p j := by decide
  have hps : ∀ i j : Fin 6, p (i - j) = p i - p j := by decide
  have hf6 : ∀ {i j i' j' : Fin 6}, j - i = j' - i' → j + (i' - i) = j' := by decide
  have hf3 : ∀ {i j i' j' : Fin 3}, j - i = j' - i' →
      j + (i' - i) = j' ∧ i + (j' - j) = i' := by decide
  let act (a : Fin 6) : Equiv.Perm R :=
    ⟨fun r => match r with | .inl i => .inl (i + a) | .inr j => .inr (j + p a),
     fun r => match r with | .inl i => .inl (i - a) | .inr j => .inr (j - p a),
     fun r => by rcases r with _ | _ <;> simp, fun r => by rcases r with _ | _ <;> simp⟩
  have hpres (a : Fin 6) (u v : R) : c (act a u) (act a v) = c u v := by
    rcases u with i | i <;> rcases v with j | j <;>
      simp only [c, act, Equiv.coe_fn_mk, hp, add_sub_add_right_eq_sub]
  have htrans (u v u' v' : R) (h : c u v = c u' v') :
      ∃ a : Fin 6, act a u = u' ∧ act a v = v' := by
    rcases u with i | i <;> rcases v with j | j <;>
      rcases u' with i' | i' <;> rcases v' with j' | j'
    all_goals simp only [c] at h
    · exact ⟨i' - i, by simp [act], congrArg Sum.inl (hf6 (Fin.ext h))⟩
    all_goals try exact absurd h (by omega)
    · refine ⟨i' - i, by simp [act], ?_⟩
      rw [show act (i' - i) (.inr j) = .inr (j + (p i' - p i)) by simp [act, hps]]
      exact congrArg Sum.inr (hf3 (Fin.ext (by omega))).1
    · refine ⟨j' - j, ?_, by simp [act]⟩
      rw [show act (j' - j) (.inr i) = .inr (i + (p j' - p j)) by simp [act, hps]]
      exact congrArg Sum.inr (hf3 (Fin.ext (by omega))).2
    · let a : Fin 6 := ⟨(i' - i).val, by omega⟩
      have hpa : p a = i' - i := Fin.ext (Nat.mod_eq_of_lt (i' - i).isLt)
      refine ⟨a, by simp [act, hpa], ?_⟩
      rw [show act a (.inr j) = .inr (j + (i' - i)) by simp [act, hpa]]
      exact congrArg Sum.inr (hf3 (Fin.ext (by omega))).1
  have hcoh : IsCoherent2 c := IsCoherent2.of_card_filter
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨hu, hv⟩ =>
      hu ▸ hv ▸ (act a).injective.eq_iff.symm)
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨hu, hv⟩ => hu ▸ hv ▸ (hpres a _ _).symm)
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨hu, _⟩ => hu ▸ (hpres a _ _).symm)
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨_, hv⟩ => hv ▸ (hpres a _ _).symm)
    (fun h _ _ => (htrans _ _ _ _ h).elim fun a ⟨hu, hv⟩ =>
      card_equiv (act a) fun _ => by simp only [mem_filter, mem_univ, true_and, ← hu, ← hv, hpres])
  have hHyp : CohHyp C₁ C₂ c :=
    ⟨(show C₁ ∪ C₂ = univ from Finset.ext fun r => by rcases r with _ | _ <;> simp [C₁, C₂]) ▸
        hcoh.isCoh2On_univ,
     isHomog_iff.mpr fun r hx r' hy => by
       rcases r with _ | _ <;> rcases r' with _ | _ <;> simp [C₁, c] at hx hy ⊢,
     isHomog_iff.mpr fun r hx r' hy => by
       rcases r with _ | _ <;> rcases r' with _ | _ <;> simp [C₂, c] at hx hy ⊢,
     fun r hx r' hy => by
       rcases r with _ | _ <;> rcases r' with _ | _ <;> simp [C₁, C₂, c] at hx hy ⊢,
     ⟨.inl 0, mem_map_of_mem _ (mem_univ _), .inr 0, mem_map_of_mem _ (mem_univ _),
      .inl 0, mem_map_of_mem _ (mem_univ _), .inr 1, mem_map_of_mem _ (mem_univ _), by decide⟩,
     fun hcl => by
       have := isClique_iff.mp hcl (.inr 0) (mem_map_of_mem _ (mem_univ _)) (.inr 1)
         (mem_map_of_mem _ (mem_univ _)) (.inr 0) (mem_map_of_mem _ (mem_univ _)) (.inr 2)
         (mem_map_of_mem _ (mem_univ _)) (by decide) (by decide)
       simp [c] at this⟩
  exact ⟨hHyp, coherent_split_or_johnson hHyp⟩

end Witnesses

end Cslib.Combinatorics.SplitOrJohnson
