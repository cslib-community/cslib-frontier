/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Tree
public import CslibFrontier.Init

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rooted-Subtree Enumeration and Outer-Boundary Geometry for Path ORAM

Combinatorial tree-counting and boundary-geometry lemmas used in the Path ORAM stash-overflow
analysis ([StefanovEtAl2013], [StefanovEtAl2018], `arXiv:1202.5150v3` §§5.2–5.3):

* `card_rootSubtree_le_four_pow`: a prefix-free Euler-tour / DFS binary encoding bounds the number
  of size-`k` rooted subtrees of the depth-`L` binary tree by `4 ^ k`
  (`arXiv:1202.5150v3` §5.2, p. 13, `C_n ≤ 4^n`).
* `subtreeLeaves`, `outerBoundary`, and `outerBoundary_card_le`: every rooted subtree `T` has at
  most `T.card + 1` leaves and immediate outer-boundary nodes combined, and the outer boundary
  forms a path antichain covering all leaves outside `T` (`arXiv:1202.5150v3` §5.3, p. 14,
  Definition 2, Table 3, Fig. 2, `|Ê| = n - l + 1`).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.subtreeLeaves`: leaves of `Fin (2 ^ L)` contained in `T`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.outerBoundary`: tree nodes outside `T` whose parent lies
  in `T`.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.card_rootSubtree_le_four_pow`: at most `4 ^ k` rooted
  subtrees of depth `L` have cardinality `k`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.outerBoundary_card_le`:
  `(subtreeLeaves T).card + (outerBoundary T).card ≤ T.card + 1`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.exists_outerBoundary_of_notMem`,
  `outerBoundary_antichain`, `card_leaves_onPath`: path partition properties of `outerBoundary T`.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §§5.2–5.3).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

/-- `RootSubtree L` is finite via its underlying node set `T.nodes : Finset (PathNode L)`. -/
noncomputable instance {L : ℕ} : Fintype (RootSubtree L) :=
  @Fintype.ofFinite _ (by
    exact Finite.of_injective (fun T : RootSubtree L => T.nodes) fun T₁ T₂ h => by
      cases T₁
      cases T₂
      simp_all)

/-! ### Prefix-Free DFS Encoding and Counting Rooted Subtrees -/

private lemma eq_child_of_pos {L : ℕ} {u : PathNode L} (hu : 0 < u.level.val)
    (hpL : (parentNode u).level.val < L := by
      rw [parentNode_level_val]
      omega) :
    u = leftChild (parentNode u) hpL ∨ u = rightChild (parentNode u) hpL := by
  have hlevL : u.level = (leftChild (parentNode u) hpL).level := Fin.ext <| by
    dsimp only [leftChild]
    rw [parentNode_level_val]
    omega
  have hlevR : u.level = (rightChild (parentNode u) hpL).level := Fin.ext <| by
    dsimp only [rightChild]
    rw [parentNode_level_val]
    omega
  rcases Nat.mod_two_eq_zero_or_one u.index.val with h0 | h1
  · left
    refine PathNode.ext hlevL ?_
    dsimp only [leftChild]
    rw [parentNode_index_val]
    omega
  · right
    refine PathNode.ext hlevR ?_
    dsimp only [rightChild]
    rw [parentNode_index_val]
    omega

private lemma subNodes_split {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∈ S)
    (h : v.level.val < L) :
    S.filter (isAncestor v · = true) =
        insert v (S.filter (isAncestor (leftChild v h) · = true) ∪
          S.filter (isAncestor (rightChild v h) · = true)) ∧
      v ∉ S.filter (isAncestor (leftChild v h) · = true) ∪
        S.filter (isAncestor (rightChild v h) · = true) ∧
      Disjoint (S.filter (isAncestor (leftChild v h) · = true))
        (S.filter (isAncestor (rightChild v h) · = true)) := by
  have hne : ∀ c : PathNode L, c.level.val = v.level.val + 1 → isAncestor c v = false :=
    fun c hc => Bool.eq_false_iff.mpr fun ha => by
      rw [isAncestor, decide_eq_true_eq] at ha
      omega
  refine ⟨Finset.ext fun x => ?_, ?_, Finset.disjoint_left.mpr fun x hxl hxr => by
      simp only [Finset.mem_filter] at hxl hxr
      exact isAncestor_leftChild_disjoint_rightChild v h x ⟨hxl.2, hxr.2⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hxS, hvx⟩ => (isAncestor_iff_cases.mp hvx).elim (fun e => Or.inl e.symm)
      (fun ⟨_, d⟩ => d.elim (fun l => Or.inr (Or.inl ⟨hxS, l⟩))
        (fun r => Or.inr (Or.inr ⟨hxS, r⟩))), ?_⟩
    rintro (rfl | ⟨hxS, l⟩ | ⟨hxS, r⟩)
    · exact ⟨hv, isAncestor_refl _⟩
    · exact ⟨hxS, isAncestor_trans (isAncestor_leftChild v h) l⟩
    · exact ⟨hxS, isAncestor_trans (isAncestor_rightChild v h) r⟩
  · simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
    exact ⟨fun _ ha => absurd ha (by simp [hne (leftChild v h) rfl]),
      fun _ ha => absurd ha (by simp [hne (rightChild v h) rfl])⟩

private def subtreeDFS {L : ℕ} (S : Finset (PathNode L)) (v : PathNode L) : List Bool :=
  if _ : v ∈ S then
    if h : v.level.val < L then
      true :: (subtreeDFS S (leftChild v h) ++ subtreeDFS S (rightChild v h))
    else
      [true, false, false]
  else
    [false]
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

private lemma subtreeDFS_pos_lt {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L}
    (hv : v ∈ S) (h : v.level.val < L) :
    subtreeDFS S v = true :: (subtreeDFS S (leftChild v h) ++ subtreeDFS S (rightChild v h)) := by
  conv_lhs => rw [subtreeDFS]
  simp [hv, h]

private lemma subtreeDFS_pos_ge {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L}
    (hv : v ∈ S) (h : ¬ v.level.val < L) : subtreeDFS S v = [true, false, false] := by
  conv_lhs => rw [subtreeDFS]
  simp [hv, h]

private lemma subtreeDFS_neg {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∉ S) :
    subtreeDFS S v = [false] := by
  conv_lhs => rw [subtreeDFS]
  simp [hv]

private lemma subNodes_leaf {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∈ S)
    (hnot : ¬ v.level.val < L) : S.filter (isAncestor v · = true) = {v} := Finset.ext fun x => by
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨_, hvx⟩ => ?_, fun h => h.symm ▸ ⟨hv, isAncestor_refl _⟩⟩
  have hvx' := hvx
  rw [isAncestor, decide_eq_true_eq] at hvx'
  have hxL := Nat.lt_succ_iff.mp x.level.isLt
  exact (isAncestor_eq_of_level_eq hvx (by omega)).symm

private lemma subNodes_empty {L : ℕ} {S : Finset (PathNode L)}
    (hcl : ∀ {a b}, isAncestor a b = true → b ∈ S → a ∈ S) {v : PathNode L} (hv : v ∉ S) :
    S.filter (isAncestor v · = true) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
    simp only [Finset.mem_filter] at hx
    exact hv (hcl hx.2 hx.1)

private lemma subtreeDFS_length {L : ℕ} {S : Finset (PathNode L)}
    (hcl : ∀ {a b}, isAncestor a b = true → b ∈ S → a ∈ S) (v : PathNode L) :
    (subtreeDFS S v).length = 2 * (S.filter (isAncestor v · = true)).card + 1 := by
  by_cases hv : v ∈ S
  · by_cases h : v.level.val < L
    · obtain ⟨hs, hnotin, hdisj⟩ := subNodes_split hv h
      have ihL := subtreeDFS_length hcl (leftChild v h)
      have ihR := subtreeDFS_length hcl (rightChild v h)
      set SL := S.filter (isAncestor (leftChild v h) · = true)
      set SR := S.filter (isAncestor (rightChild v h) · = true)
      have hcard : (S.filter (isAncestor v · = true)).card = 1 + SL.card + SR.card := by
        rw [hs]
        finset_card [SL, SR, {v}]
      rw [subtreeDFS_pos_lt hv h, hcard]
      simp only [List.length_cons, List.length_append, ihL, ihR]
      omega
    · rw [subtreeDFS_pos_ge hv h, subNodes_leaf hv h]
      simp
  · rw [subtreeDFS_neg hv, subNodes_empty hcl hv]
    simp
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

private lemma subtreeDFS_prefix {L : ℕ} {S₁ S₂ : Finset (PathNode L)}
    (hc₁ : ∀ {a b}, isAncestor a b = true → b ∈ S₁ → a ∈ S₁)
    (hc₂ : ∀ {a b}, isAncestor a b = true → b ∈ S₂ → a ∈ S₂)
    (v : PathNode L) {r₁ r₂ : List Bool}
    (heq : subtreeDFS S₁ v ++ r₁ = subtreeDFS S₂ v ++ r₂) :
    S₁.filter (isAncestor v · = true) = S₂.filter (isAncestor v · = true) ∧ r₁ = r₂ := by
  by_cases hv₁ : v ∈ S₁ <;> by_cases hv₂ : v ∈ S₂
  · by_cases hL : v.level.val < L
    · rw [subtreeDFS_pos_lt hv₁ hL, subtreeDFS_pos_lt hv₂ hL] at heq
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
      obtain ⟨hL', hrL⟩ := subtreeDFS_prefix hc₁ hc₂ (leftChild v hL) heq
      obtain ⟨hR', hrR⟩ := subtreeDFS_prefix hc₁ hc₂ (rightChild v hL) hrL
      exact ⟨by rw [(subNodes_split hv₁ hL).1, (subNodes_split hv₂ hL).1, hL', hR'], hrR⟩
    · rw [subtreeDFS_pos_ge hv₁ hL, subtreeDFS_pos_ge hv₂ hL] at heq
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨by rw [subNodes_leaf hv₁ hL, subNodes_leaf hv₂ hL], heq⟩
  · rw [subtreeDFS_neg hv₂] at heq
    by_cases hL : v.level.val < L
    · rw [subtreeDFS_pos_lt hv₁ hL] at heq
      cases heq
    · rw [subtreeDFS_pos_ge hv₁ hL] at heq
      cases heq
  · rw [subtreeDFS_neg hv₁] at heq
    by_cases hL : v.level.val < L
    · rw [subtreeDFS_pos_lt hv₂ hL] at heq
      cases heq
    · rw [subtreeDFS_pos_ge hv₂ hL] at heq
      cases heq
  · rw [subtreeDFS_neg hv₁, subtreeDFS_neg hv₂] at heq
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
    exact ⟨by rw [subNodes_empty hc₁ hv₁, subNodes_empty hc₂ hv₂], heq⟩
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

/-- At most `4 ^ k` rooted subtrees of depth `L` have size `k`. -/
theorem card_rootSubtree_le_four_pow (L k : ℕ) :
    (Finset.univ.filter fun T : RootSubtree L => T.card = k).card ≤ 4 ^ k := by
  have hsub : ∀ T : RootSubtree L, T.nodes.filter (isAncestor (rootNode L) · = true) = T.nodes :=
    fun T => Finset.ext fun x => by simp [isAncestor_rootNode]
  have hlen : ∀ T : RootSubtree L, (subtreeDFS T.nodes (rootNode L)).length = 2 * T.card + 1 :=
    fun T => by rw [subtreeDFS_length (fun h => T.mem_of_isAncestor h), hsub, RootSubtree.card]
  let enc : {T : RootSubtree L // T.card = k} → Fin (2 * k) → Bool := fun s i =>
    (subtreeDFS s.val.nodes (rootNode L)).get ⟨i.val + 1, by
      rw [hlen, s.property]
      omega⟩
  have henc : Function.Injective enc := by
    intro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ hEq
    have hhead : ∀ T : RootSubtree L,
        (subtreeDFS T.nodes (rootNode L)).get ⟨0, by
          rw [hlen]
          omega⟩ = true := fun T => by
      by_cases hL : (rootNode L).level.val < L
      · simp [subtreeDFS_pos_lt T.root_mem hL]
      · simp [subtreeDFS_pos_ge T.root_mem hL]
    have hL₁ : (subtreeDFS T₁.nodes (rootNode L)).length = 2 * k + 1 := by rw [hlen, hT₁]
    have hL₂ : (subtreeDFS T₂.nodes (rootNode L)).length = 2 * k + 1 := by rw [hlen, hT₂]
    have hlist : subtreeDFS T₁.nodes (rootNode L) = subtreeDFS T₂.nodes (rootNode L) :=
      List.ext_get (hL₁.trans hL₂.symm) fun i _ _ => by
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · exact (hhead T₁).trans (hhead T₂).symm
        · convert congrFun hEq ⟨i - 1, by omega⟩ using 2 <;>
            exact Fin.ext (Nat.sub_add_cancel hip).symm
    have hp := (subtreeDFS_prefix (fun h => T₁.mem_of_isAncestor h)
      (fun h => T₂.mem_of_isAncestor h) (rootNode L) (r₁ := []) (r₂ := [])
      (by simpa using hlist)).1
    rw [hsub, hsub] at hp
    refine Subtype.ext ?_
    cases T₁
    cases T₂
    simp_all
  calc (Finset.univ.filter fun T : RootSubtree L => T.card = k).card
      = Fintype.card {T : RootSubtree L // T.card = k} := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card (Fin (2 * k) → Bool) := Fintype.card_le_of_injective enc henc
    _ = 4 ^ k := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
        norm_num

/-! ### Subtree Leaves and Outer-Boundary Antichain -/

/-- Leaves `y : Fin (2 ^ L)` whose leaf node lies inside the rooted subtree `T`. -/
@[expose] def subtreeLeaves {L : ℕ} (T : RootSubtree L) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun y => leafNode L y ∈ T.nodes

/-- Tree nodes immediately outside `T` (not in `T`, with parent in `T`). -/
@[expose] def outerBoundary {L : ℕ} (T : RootSubtree L) : Finset (PathNode L) :=
  Finset.univ.filter fun w => w ∉ T.nodes ∧ 0 < w.level.val ∧ parentNode w ∈ T.nodes

/-- The leaves inside `T` together with the outer boundary of `T` have total size at most
`T.card + 1`. -/
theorem outerBoundary_card_le {L : ℕ} (T : RootSubtree L) :
    (subtreeLeaves T).card + (outerBoundary T).card ≤ T.card + 1 := by
  let C := T.nodes.erase (rootNode L) ∪ outerBoundary T
  let I := T.nodes.filter (·.level.val < L)
  have hdisjC : Disjoint (T.nodes.erase (rootNode L)) (outerBoundary T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, huT⟩ := Finset.mem_erase.mp h1
      obtain ⟨_, hnot, _, _⟩ := Finset.mem_filter.mp h2
      exact hnot huT
  have hCsub : C ⊆ I.biUnion fun v =>
      if h : v.level.val < L then {leftChild v h, rightChild v h} else ∅ := fun u hu => by
    have hu_prop : 0 < u.level.val ∧ parentNode u ∈ T.nodes := by
      rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨hne, huT⟩ := Finset.mem_erase.mp h1
        refine ⟨by_contra fun h0 => ?_, T.closed_parent u huT⟩
        rcases u with ⟨⟨ℓ, hℓ⟩, ⟨j, hj⟩⟩
        dsimp only at h0
        have hℓ0 : ℓ = 0 := by omega
        subst hℓ0
        have hj0 : j = 0 := by
          have : j < 2 ^ 0 := hj
          omega
        exact hne (PathNode.ext rfl hj0)
      · obtain ⟨_, _, hpos, hpar⟩ := Finset.mem_filter.mp h2
        exact ⟨hpos, hpar⟩
    have hpL : (parentNode u).level.val < L := by
      rw [parentNode_level_val]
      have := Nat.lt_succ_iff.mp u.level.isLt
      omega
    refine Finset.mem_biUnion.mpr ⟨parentNode u, Finset.mem_filter.mpr ⟨hu_prop.2, hpL⟩, ?_⟩
    simpa [hpL] using eq_child_of_pos hu_prop.1 hpL
  have hC_le : C.card ≤ 2 * I.card := by
    have h1 := ((Finset.card_le_card hCsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun v _ => by
        split_ifs
        · exact Finset.card_le_two
        · simp)
    simpa [Finset.sum_const, mul_comm] using h1
  have hdisjIT : Disjoint I ((subtreeLeaves T).image (leafNode L)) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      simp only [I, Finset.mem_filter, Finset.mem_image] at hv1 hv2
      obtain ⟨_, _, rfl⟩ := hv2
      simp [leafNode] at hv1
  have hsubT : I ∪ (subtreeLeaves T).image (leafNode L) ⊆ T.nodes :=
    Finset.union_subset (Finset.filter_subset _ _) fun _ hv => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hy).2
  have hinjLeaf : Function.Injective (leafNode L) := fun _ _ h => by
    simpa [leafNode] using h
  have hI_le : I.card + (subtreeLeaves T).card ≤ T.card := by
    have hle := Finset.card_le_card hsubT
    rwa [Finset.card_union_of_disjoint hdisjIT, Finset.card_image_of_injective _ hinjLeaf] at hle
  have hC_eq : C.card = T.card - 1 + (outerBoundary T).card := by
    rw [Finset.card_union_of_disjoint hdisjC, Finset.card_erase_of_mem T.root_mem, RootSubtree.card]
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr T.nonempty
  omega

/-- Every leaf outside `subtreeLeaves T` has an ancestor in `outerBoundary T`. -/
theorem exists_outerBoundary_of_notMem {L : ℕ} (T : RootSubtree L) {y : Fin (2 ^ L)}
    (hy : y ∉ subtreeLeaves T) : ∃ w ∈ outerBoundary T, onPath y w = true := by
  have hEq : pathNode y ⟨L, Nat.lt_succ_self L⟩ = leafNode L y :=
    PathNode.ext rfl (by simp [pathNode, leafNode, leafAncestor])
  have hnotL : pathNode y ⟨L, Nat.lt_succ_self L⟩ ∉ T.nodes := fun hm =>
    hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hm⟩)
  suffices h : ∀ (d : ℕ) (ℓ : Fin (L + 1)), ℓ.val = d → pathNode y ℓ ∉ T.nodes →
      ∃ w ∈ outerBoundary T, onPath y w = true from h L ⟨L, Nat.lt_succ_self L⟩ rfl hnotL
  intro d
  induction d with
  | zero =>
    intro ⟨ℓv, hℓ⟩ h0 hm
    exfalso
    apply hm
    dsimp only at h0
    subst h0
    have hj : (leafAncestor L y ⟨0, hℓ⟩).val = 0 :=
      Nat.lt_one_iff.mp (by simpa using (leafAncestor L y ⟨0, hℓ⟩).isLt)
    have hrt : pathNode y ⟨0, hℓ⟩ = rootNode L := PathNode.ext rfl hj
    exact hrt ▸ T.root_mem
  | succ d ih =>
    intro ℓ hℓ hm
    let p := pathNode y ⟨ℓ.val - 1, by omega⟩
    have hpar : parentNode (pathNode y ℓ) = p := by
      refine PathNode.ext (Fin.ext (parentNode_level_val _)) ?_
      simp only [parentNode_index_val, p, pathNode, leafAncestor, Nat.div_div_eq_div_mul,
        ← pow_succ]
      congr 2
      have := Nat.lt_succ_iff.mp ℓ.isLt
      omega
    by_cases hpT : p ∈ T.nodes
    · have hpos : 0 < (pathNode y ℓ).level.val := by
        dsimp only [pathNode]
        omega
      exact ⟨pathNode y ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hpos, by rwa [hpar]⟩,
        by simp⟩
    · have hsub : (⟨ℓ.val - 1, by omega⟩ : Fin (L + 1)).val = d := by
        dsimp only
        omega
      exact ih ⟨ℓ.val - 1, by omega⟩ hsub hpT

/-- No leaf path meets two distinct nodes of `outerBoundary T`. -/
theorem outerBoundary_antichain {L : ℕ} {T : RootSubtree L} {y : Fin (2 ^ L)}
    {w₁ w₂ : PathNode L} (h1 : w₁ ∈ outerBoundary T) (h2 : w₂ ∈ outerBoundary T)
    (hy1 : onPath y w₁ = true) (hy2 : onPath y w₂ = true) : w₁ = w₂ := by
  obtain ⟨_, hnot1, _, hpar1⟩ := Finset.mem_filter.mp h1
  obtain ⟨_, hnot2, _, hpar2⟩ := Finset.mem_filter.mp h2
  rcases lt_trichotomy w₁.level.val w₂.level.val with hlt | heq | hgt
  · have hle : w₁.level.val ≤ (parentNode w₂).level.val := by
      rw [parentNode_level_val]
      omega
    exact absurd (T.mem_of_isAncestor (isAncestor_of_onPath_of_le hy1
      (onPath_of_isAncestor (isAncestor_parent w₂) hy2) hle) hpar2) hnot1
  · exact isAncestor_eq_of_level_eq (isAncestor_of_onPath_of_le hy1 hy2 (le_of_eq heq)) heq
  · have hle : w₂.level.val ≤ (parentNode w₁).level.val := by
      rw [parentNode_level_val]
      omega
    exact absurd (T.mem_of_isAncestor (isAncestor_of_onPath_of_le hy2
      (onPath_of_isAncestor (isAncestor_parent w₁) hy1) hle) hpar1) hnot2

/-- Exactly `2 ^ (L - w.level)` leaves have `w` on their root-to-leaf path. -/
theorem card_leaves_onPath {L : ℕ} (w : PathNode L) :
    (Finset.univ.filter fun y : Fin (2 ^ L) => onPath y w = true).card = 2 ^ (L - w.level.val) := by
  have hpow : 2 ^ w.level.val * 2 ^ (L - w.level.val) = 2 ^ L := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.level.isLt)]
  rw [← Fintype.card_fin (2 ^ (L - w.level.val)), ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (r : Fin (2 ^ (L - w.level.val))) _ =>
      ⟨w.index.val * 2 ^ (L - w.level.val) + r.val, by
        have h1 : (w.index.val + 1) * 2 ^ (L - w.level.val) ≤ 2 ^ L :=
          hpow ▸ Nat.mul_le_mul_right _ w.index.isLt
        nlinarith [r.isLt]⟩) ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, onPath, leafAncestor,
      decide_eq_true_eq, Fin.ext_iff]
    rw [Nat.mul_comm w.index.val, Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt r.isLt, add_zero]
  · intro r₁ _ r₂ _ h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, onPath, leafAncestor,
      decide_eq_true_eq, Fin.ext_iff] at hy
    refine ⟨⟨y.val % 2 ^ (L - w.level.val), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
      Finset.mem_univ _, Fin.ext ?_⟩
    have hdm := Nat.div_add_mod y.val (2 ^ (L - w.level.val))
    dsimp only
    rw [← hy, mul_comm] at hdm
    exact hdm

end Cslib.Crypto.Protocols.ORAM.PathORAM
