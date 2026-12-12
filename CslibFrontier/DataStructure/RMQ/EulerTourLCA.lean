/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.Spec

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Rooted Trees, LCA, and the Euler Tour Reduction to `±1` RMQ

This module defines ordered rooted trees on `Fin n`, ancestor and Lowest Common Ancestor (LCA)
specifications, the Euler tour of exact length `2n - 1` satisfying the `±1` adjacent-depth
invariant, the exact LCA-to-`±1`-RMQ reduction of Bender and Farach-Colton (LATIN 2000), and
Compressed Sparse Row (CSR) / iterative-DFS tour helpers used by the Word-RAM realization.

## Main definitions

* `Cslib.DataStructure.RMQ.RootedTree`: ordered rooted tree on `Fin n`.
* `Cslib.DataStructure.RMQ.RootedTree.IsAncestor`, `IsLCA`, `lca`: ancestor relation, LCA witness,
  and computable LCA function.
* `Cslib.DataStructure.RMQ.RootedTree.eulerTour`, `eulerDepth`, `firstOcc`: Euler tour, depth
  sequence, and first-occurrence index map.
* `Cslib.DataStructure.RMQ.RootedTree.eulerRem`, `childOffset`, `flatChildren`: iterative DFS tour
  suffix and CSR adjacency layout.

## Main results

* `Cslib.DataStructure.RMQ.RootedTree.isLCA_lca`: `T.lca u v` is the unique LCA of `u` and `v`.
* `Cslib.DataStructure.RMQ.RootedTree.length_eulerTour`: `T.eulerTour.length = 2 * n - 1`.
* `Cslib.DataStructure.RMQ.RootedTree.eulerDepth_pm1`: adjacent entries of `T.eulerDepth` differ
  by `±1`.
* `Cslib.DataStructure.RMQ.RootedTree.eulerTour_eq_lca_of_isRMQ`: any RMQ index of `T.eulerDepth`
  between `firstOcc u` and `firstOcc v` visits `T.lca u v`.

## Implementation notes

* `IsAncestor` and `IsLCA` are `Prop`-valued `structure`s with named fields (`depth_le`,
  `ancestorUp_eq`, `isAncestor_left`, `isAncestor_right`, `isAncestor_of_isAncestor`) rather than
  nested conjunctions.
* `eulerSubtree` is defined via fuel-bounded recursion `eulerSubtreeFuel (n - 1 - T.depth u) u`
  and shown fuel-independent in `eulerSubtreeFuel_eq`, yielding the structural unfolding
  `eulerSubtree_eq` without requiring well-founded recursion equations in downstream proofs.
-/

public section

namespace Cslib.DataStructure.RMQ

/-- An ordered rooted tree on vertex set `Fin n` (hence `0 < n`), equipped with its ordered child
lists, parent function, and depths. -/
structure RootedTree (n : ℕ) where
  /-- Root vertex of the tree. -/
  root : Fin n
  /-- Ordered list of children of each vertex. -/
  children : Fin n → List (Fin n)
  /-- Parent pointer (`parent root = root`). -/
  parent : Fin n → Fin n
  /-- Depth of each vertex (`depth root = 0`). -/
  depth : Fin n → ℕ
  /-- The root is its own parent. -/
  parent_root : parent root = root
  /-- The root has depth `0`. -/
  depth_root : depth root = 0
  /-- `children u` lists precisely the non-root vertices whose parent is `u`. -/
  mem_children_iff : ∀ u v : Fin n, v ∈ children u ↔ v ≠ root ∧ parent v = u
  /-- Each vertex's child list contains no duplicates. -/
  children_nodup : ∀ u : Fin n, (children u).Nodup
  /-- Every non-root vertex has depth one greater than its parent. -/
  depth_of_ne_root : ∀ v : Fin n, v ≠ root → depth v = depth (parent v) + 1

namespace RootedTree

variable {n : ℕ} (T : RootedTree n)

/-- Iterated parent walk `k` steps upward from `v`. -/
@[expose] def ancestorUp (k : ℕ) (v : Fin n) : Fin n :=
  Nat.iterate T.parent k v

/-- `v` is at depth `0` if and only if `v = T.root`. -/
theorem depth_eq_zero_iff (v : Fin n) : T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    by_contra hne
    have := T.depth_of_ne_root v hne
    omega
  · rintro rfl
    exact T.depth_root

/-- Taking `k ≤ T.depth v` parent steps decreases depth by `k`. -/
theorem depth_ancestorUp (v : Fin n) :
    ∀ k ≤ T.depth v, T.depth (T.ancestorUp k v) = T.depth v - k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [ancestorUp]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hne : T.ancestorUp k v ≠ T.root := by
      intro heq
      rw [heq, T.depth_root] at hprev
      omega
    have hstep : T.ancestorUp (k + 1) v = T.parent (T.ancestorUp k v) :=
      Function.iterate_succ_apply' T.parent k v
    rw [hstep]
    have hdp := T.depth_of_ne_root (T.ancestorUp k v) hne
    omega

/-- Walking `T.depth v` parent steps from `v` reaches `T.root`. -/
theorem ancestorUp_depth (v : Fin n) : T.ancestorUp (T.depth v) v = T.root := by
  apply (T.depth_eq_zero_iff _).mp
  have := T.depth_ancestorUp v (T.depth v) le_rfl
  omega

/-- Every vertex in a rooted tree on `Fin n` has depth strictly less than `n`. -/
theorem depth_lt (v : Fin n) : T.depth v < n := by
  by_contra hge
  have hle : n ≤ T.depth v := by omega
  let f : Fin (n + 1) → Fin n := fun k => T.ancestorUp k.val v
  have hinj : Function.Injective f := by
    intro a b hab
    have hda := T.depth_ancestorUp v a.val (by omega)
    have hdb := T.depth_ancestorUp v b.val (by omega)
    have hdeq : T.depth (f a) = T.depth (f b) := congrArg T.depth hab
    dsimp only [f] at hdeq
    ext
    omega
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every child of `u` has depth `T.depth u + 1`. -/
theorem depth_of_mem_children {u c : Fin n} (hc : c ∈ T.children u) :
    T.depth c = T.depth u + 1 := by
  obtain ⟨hc_ne, hc_par⟩ := (T.mem_children_iff u c).mp hc
  rw [T.depth_of_ne_root c hc_ne, hc_par]

/-- Any vertex at maximum possible depth `≥ n - 1` is a leaf. -/
private theorem children_eq_nil_of_depth_ge {u : Fin n} (hd : n - 1 ≤ T.depth u) :
    T.children u = [] := by
  by_contra hne
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  have hdc := T.depth_of_mem_children hc
  have hlt := T.depth_lt c
  omega

/-- `IsAncestor T a u` holds when `a` lies on the path from `u` to `T.root`. -/
structure IsAncestor (a u : Fin n) : Prop where
  /-- Ancestors have depth at most that of their descendants. -/
  depth_le : T.depth a ≤ T.depth u
  /-- Walking `depth u - depth a` parent steps upward from `u` reaches `a`. -/
  ancestorUp_eq : T.ancestorUp (T.depth u - T.depth a) u = a

/-- `IsAncestor` is decidable. -/
instance decidableIsAncestor (a u : Fin n) : Decidable (T.IsAncestor a u) :=
  decidable_of_iff (T.depth a ≤ T.depth u ∧ T.ancestorUp (T.depth u - T.depth a) u = a)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Reflexivity of `IsAncestor`. -/
theorem isAncestor_refl (u : Fin n) : T.IsAncestor u u :=
  ⟨le_rfl, by simp [ancestorUp]⟩

/-- The root is an ancestor of every vertex. -/
theorem isAncestor_root (u : Fin n) : T.IsAncestor T.root u :=
  ⟨by
      rw [T.depth_root]
      exact Nat.zero_le _,
   by
      rw [T.depth_root, Nat.sub_zero]
      exact T.ancestorUp_depth u⟩

/-- An ancestor at the same depth equals the vertex itself. -/
theorem isAncestor_eq_of_depth_eq {a b : Fin n} (hab : T.IsAncestor a b)
    (hd : T.depth a = T.depth b) : a = b := by
  have h := hab.ancestorUp_eq
  rw [hd, Nat.sub_self] at h
  simpa [ancestorUp] using h.symm

/-- A strict ancestor has strictly smaller depth. -/
private theorem depth_lt_of_isAncestor_of_ne {a b : Fin n} (hab : T.IsAncestor a b) (hne : a ≠ b) :
    T.depth a < T.depth b := by
  rcases eq_or_lt_of_le hab.depth_le with heq | hlt
  · exact absurd (T.isAncestor_eq_of_depth_eq hab heq) hne
  · exact hlt

/-- Transitivity of `IsAncestor`. -/
theorem isAncestor_trans {a b c : Fin n} (hab : T.IsAncestor a b) (hbc : T.IsAncestor b c) :
    T.IsAncestor a c := by
  refine ⟨le_trans hab.depth_le hbc.depth_le, ?_⟩
  have hsplit : T.depth c - T.depth a = (T.depth b - T.depth a) + (T.depth c - T.depth b) := by
    have := hab.depth_le
    have := hbc.depth_le
    omega
  rw [hsplit, ancestorUp, Function.iterate_add_apply]
  change T.ancestorUp (T.depth b - T.depth a) (T.ancestorUp (T.depth c - T.depth b) c) = a
  rw [hbc.ancestorUp_eq, hab.ancestorUp_eq]

/-- Antisymmetry of `IsAncestor`. -/
theorem isAncestor_antisymm {a b : Fin n} (hab : T.IsAncestor a b) (hba : T.IsAncestor b a) :
    a = b :=
  T.isAncestor_eq_of_depth_eq hab (le_antisymm hab.depth_le hba.depth_le)

/-- Parent step relation for `IsAncestor`: `a` is a strict ancestor of `u` iff `u ≠ root` and
`a` is an ancestor of `parent u`. -/
theorem isAncestor_iff_eq_or_parent (a u : Fin n) :
    T.IsAncestor a u ↔ a = u ∨ (u ≠ T.root ∧ T.IsAncestor a (T.parent u)) := by
  constructor
  · intro ⟨hd, hup⟩
    rcases eq_or_lt_of_le hd with heq | hlt
    · left
      exact T.isAncestor_eq_of_depth_eq ⟨hd, hup⟩ heq
    · right
      have hne : u ≠ T.root := by
        intro hr
        rw [hr, T.depth_root] at hlt
        omega
      have hdp := T.depth_of_ne_root u hne
      refine ⟨hne, by omega, ?_⟩
      have hsub : T.depth u - T.depth a = (T.depth (T.parent u) - T.depth a) + 1 := by omega
      rw [hsub, ancestorUp, Function.iterate_succ_apply] at hup
      exact hup
  · rintro (rfl | ⟨hne, hd, hup⟩)
    · exact T.isAncestor_refl a
    · have hdp := T.depth_of_ne_root u hne
      refine ⟨by omega, ?_⟩
      have hsub : T.depth u - T.depth a = (T.depth (T.parent u) - T.depth a) + 1 := by omega
      rw [hsub, ancestorUp, Function.iterate_succ_apply]
      exact hup

/-- Every vertex is an ancestor of each of its children. -/
theorem isAncestor_of_mem_children {u c : Fin n} (hc : c ∈ T.children u) :
    T.IsAncestor u c := by
  obtain ⟨hc_ne, hc_par⟩ := (T.mem_children_iff u c).mp hc
  exact (T.isAncestor_iff_eq_or_parent u c).mpr (Or.inr ⟨hc_ne, hc_par ▸ T.isAncestor_refl u⟩)

/-- Every strict descendant `x` of `u` lies in the subtree of some child `c ∈ T.children u`. -/
private theorem exists_child_isAncestor_of_ne {u x : Fin n}
    (hanc : T.IsAncestor u x) (hne : u ≠ x) :
    ∃ c ∈ T.children u, T.IsAncestor c x := by
  have hgt := T.depth_lt_of_isAncestor_of_ne hanc hne
  set c := T.ancestorUp (T.depth x - (T.depth u + 1)) x with hc_def
  have hdc : T.depth c = T.depth u + 1 := by
    rw [hc_def, T.depth_ancestorUp x (T.depth x - (T.depth u + 1)) (by omega)]
    omega
  have hc_ne : c ≠ T.root := fun hr => by
    rw [hr, T.depth_root] at hdc
    omega
  have hc_par : T.parent c = u := by
    have h1 : T.depth x - T.depth u = (T.depth x - (T.depth u + 1)) + 1 := by omega
    have h2 := hanc.ancestorUp_eq
    rw [h1, ancestorUp, Function.iterate_succ_apply'] at h2
    exact h2
  exact ⟨c, (T.mem_children_iff u c).mpr ⟨hc_ne, hc_par⟩, ⟨by omega, by rw [hdc]⟩⟩

/-- Two ancestors of the same vertex `u` are comparable by `IsAncestor`. -/
theorem isAncestor_total {a b u : Fin n} (ha : T.IsAncestor a u) (hb : T.IsAncestor b u) :
    T.IsAncestor a b ∨ T.IsAncestor b a := by
  have haux : ∀ {x y : Fin n}, T.IsAncestor x u → T.IsAncestor y u →
      T.depth x ≤ T.depth y → T.IsAncestor x y := by
    intro x y hx hy hle
    refine ⟨hle, ?_⟩
    have hsplit : T.depth u - T.depth x = (T.depth y - T.depth x) + (T.depth u - T.depth y) := by
      have := hx.depth_le
      have := hy.depth_le
      omega
    have h := hx.ancestorUp_eq
    rw [hsplit, ancestorUp, Function.iterate_add_apply] at h
    change T.ancestorUp (T.depth y - T.depth x) (T.ancestorUp (T.depth u - T.depth y) u) = x at h
    rwa [hy.ancestorUp_eq] at h
  rcases le_total (T.depth a) (T.depth b) with hle | hle
  · exact Or.inl (haux ha hb hle)
  · exact Or.inr (haux hb ha hle)

/-- Two distinct children of the same parent have disjoint descendant sets. -/
theorem disjoint_descendants_of_ne_children {u c₁ c₂ x : Fin n}
    (h1 : c₁ ∈ T.children u) (h2 : c₂ ∈ T.children u) (hne : c₁ ≠ c₂)
    (hx1 : T.IsAncestor c₁ x) (hx2 : T.IsAncestor c₂ x) : False := by
  have hd : T.depth c₁ = T.depth c₂ := by
    rw [T.depth_of_mem_children h1, T.depth_of_mem_children h2]
  rcases T.isAncestor_total hx1 hx2 with h | h
  · exact hne (T.isAncestor_eq_of_depth_eq h hd)
  · exact hne (T.isAncestor_eq_of_depth_eq h hd.symm).symm

/-- `IsLCA T u v w` states that `w` is the lowest common ancestor of `u` and `v`. -/
structure IsLCA (u v w : Fin n) : Prop where
  /-- `w` is an ancestor of `u`. -/
  isAncestor_left : T.IsAncestor w u
  /-- `w` is an ancestor of `v`. -/
  isAncestor_right : T.IsAncestor w v
  /-- Every common ancestor of `u` and `v` is an ancestor of `w`. -/
  isAncestor_of_isAncestor : ∀ a, T.IsAncestor a u → T.IsAncestor a v → T.IsAncestor a w

/-- The lowest common ancestor is unique. -/
theorem isLCA_unique {u v w₁ w₂ : Fin n} (h1 : T.IsLCA u v w₁) (h2 : T.IsLCA u v w₂) :
    w₁ = w₂ :=
  T.isAncestor_antisymm
    (h2.isAncestor_of_isAncestor w₁ h1.isAncestor_left h1.isAncestor_right)
    (h1.isAncestor_of_isAncestor w₂ h2.isAncestor_left h2.isAncestor_right)

/-- Auxiliary recursion lifting two equal-depth vertices until they meet at their LCA. -/
@[expose] def lcaLift (T : RootedTree n) : ℕ → Fin n → Fin n → Fin n
  | 0, u, _ => u
  | k + 1, u, v => if u = v then u else T.lcaLift k (T.parent u) (T.parent v)

/-- Lowest common ancestor of `u` and `v` in `T`. -/
@[expose] def lca (u v : Fin n) : Fin n :=
  let d := min (T.depth u) (T.depth v)
  let u' := T.ancestorUp (T.depth u - d) u
  let v' := T.ancestorUp (T.depth v - d) v
  T.lcaLift d u' v'

private theorem isLCA_lcaLift :
    ∀ k (u v : Fin n), T.depth u = k → T.depth v = k → T.IsLCA u v (T.lcaLift k u v) := by
  intro k
  induction k with
  | zero =>
    intro u v hu hv
    have hur : u = T.root := (T.depth_eq_zero_iff u).mp hu
    have hvr : v = T.root := (T.depth_eq_zero_iff v).mp hv
    subst hur
    subst hvr
    exact ⟨T.isAncestor_refl _, T.isAncestor_refl _, fun a ha _ => ha⟩
  | succ k ih =>
    intro u v hu hv
    dsimp only [lcaLift]
    split_ifs with heq
    · subst heq
      exact ⟨T.isAncestor_refl _, T.isAncestor_refl _, fun a ha _ => ha⟩
    · have hu_ne : u ≠ T.root := fun hr => by
        rw [hr, T.depth_root] at hu
        omega
      have hv_ne : v ≠ T.root := fun hr => by
        rw [hr, T.depth_root] at hv
        omega
      have hpu : T.depth (T.parent u) = k := by
        have := T.depth_of_ne_root u hu_ne
        omega
      have hpv : T.depth (T.parent v) = k := by
        have := T.depth_of_ne_root v hv_ne
        omega
      have hlca := ih (T.parent u) (T.parent v) hpu hpv
      refine ⟨(T.isAncestor_iff_eq_or_parent _ u).mpr (Or.inr ⟨hu_ne, hlca.isAncestor_left⟩),
        (T.isAncestor_iff_eq_or_parent _ v).mpr (Or.inr ⟨hv_ne, hlca.isAncestor_right⟩),
        fun a hau hav => ?_⟩
      rcases (T.isAncestor_iff_eq_or_parent a u).mp hau with rfl | ⟨_, hapu⟩
      · exact absurd (T.isAncestor_eq_of_depth_eq hav (hu.trans hv.symm)) heq
      · rcases (T.isAncestor_iff_eq_or_parent a v).mp hav with rfl | ⟨_, hapv⟩
        · have := hapu.depth_le
          omega
        · exact hlca.isAncestor_of_isAncestor a hapu hapv

/-- `T.lca u v` satisfies `T.IsLCA u v (T.lca u v)`. -/
theorem isLCA_lca (u v : Fin n) : T.IsLCA u v (T.lca u v) := by
  unfold lca
  set d := min (T.depth u) (T.depth v)
  have hdu_le : d ≤ T.depth u := min_le_left _ _
  have hdv_le : d ≤ T.depth v := min_le_right _ _
  set u' := T.ancestorUp (T.depth u - d) u with hu'_def
  set v' := T.ancestorUp (T.depth v - d) v with hv'_def
  have hdu' : T.depth u' = d := by
    rw [hu'_def, T.depth_ancestorUp u (T.depth u - d) (Nat.sub_le _ _)]
    omega
  have hdv' : T.depth v' = d := by
    rw [hv'_def, T.depth_ancestorUp v (T.depth v - d) (Nat.sub_le _ _)]
    omega
  have hu'_anc : T.IsAncestor u' u := ⟨by omega, by rw [hdu']⟩
  have hv'_anc : T.IsAncestor v' v := ⟨by omega, by rw [hdv']⟩
  have hlca := T.isLCA_lcaLift d u' v' hdu' hdv'
  refine ⟨T.isAncestor_trans hlca.isAncestor_left hu'_anc,
    T.isAncestor_trans hlca.isAncestor_right hv'_anc, fun a hau hav => ?_⟩
  have hda : T.depth a ≤ d := le_min hau.depth_le hav.depth_le
  have hlift : ∀ {x x' : Fin n}, T.IsAncestor a x → T.IsAncestor x' x →
      T.depth x' = d → T.IsAncestor a x' := by
    intro x x' hax hx'x hdx'
    rcases T.isAncestor_total hax hx'x with h | h
    · exact h
    · have heq : x' = a := T.isAncestor_eq_of_depth_eq h (le_antisymm h.depth_le (by omega))
      rw [heq]
      exact T.isAncestor_refl a
  exact hlca.isAncestor_of_isAncestor a (hlift hau hu'_anc hdu') (hlift hav hv'_anc hdv')

/-- Total number of edges in `T` equals `n - 1`. -/
theorem sum_children_length :
    ((List.finRange n).map fun u => (T.children u).length).sum = n - 1 := by
  have hnodup : ((List.finRange n).flatMap T.children).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => T.children_nodup u, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {u v} _ _ hne x hxu hxv => ?_)
      (List.nodup_finRange n)
    obtain ⟨_, hpar1⟩ := (T.mem_children_iff u x).mp hxu
    obtain ⟨_, hpar2⟩ := (T.mem_children_iff v x).mp hxv
    exact hne (hpar1.symm.trans hpar2)
  have hmem : ∀ v : Fin n, v ∈ (List.finRange n).flatMap T.children ↔ v ≠ T.root := by
    intro v
    simp only [List.mem_flatMap, List.mem_finRange, true_and, T.mem_children_iff]
    exact ⟨fun ⟨_, hne, _⟩ => hne, fun hne => ⟨T.parent v, hne, rfl⟩⟩
  have hperm : ((List.finRange n).flatMap T.children).Perm
      ((List.finRange n).erase T.root) := by
    rw [List.perm_ext_iff_of_nodup hnodup ((List.nodup_finRange n).erase T.root)]
    intro v
    rw [hmem, (List.nodup_finRange n).mem_erase_iff]
    simp
  have hlen := hperm.length_eq
  rw [List.length_flatMap, List.length_erase_of_mem (List.mem_finRange T.root),
    List.length_finRange] at hlen
  exact hlen

/-- Auxiliary fuel-indexed Euler tour of the subtree rooted at `u`. For `fuel ≥ n - T.depth u`,
this computes the exact Euler tour of `u`'s subtree. -/
@[expose] def eulerSubtreeFuel (T : RootedTree n) : ℕ → Fin n → List (Fin n)
  | 0, u => [u]
  | fuel + 1, u => u :: (T.children u).flatMap (fun c => T.eulerSubtreeFuel fuel c ++ [u])

/-- Euler tour of the subtree rooted at `u`. -/
@[expose] def eulerSubtree (u : Fin n) : List (Fin n) :=
  T.eulerSubtreeFuel (n - 1 - T.depth u) u

/-- Fuel independence of `eulerSubtreeFuel` once `fuel ≥ n - 1 - T.depth u`. -/
theorem eulerSubtreeFuel_eq (u : Fin n) :
    ∀ fuel, n - 1 - T.depth u ≤ fuel → T.eulerSubtreeFuel fuel u = T.eulerSubtree u := by
  suffices ∀ d (u : Fin n), n - 1 - T.depth u ≤ d →
      ∀ fuel, n - 1 - T.depth u ≤ fuel → T.eulerSubtreeFuel fuel u = T.eulerSubtree u from
    this (n - 1 - T.depth u) u le_rfl
  intro d
  induction d with
  | zero =>
    intro u hd fuel _
    have hleaf : T.children u = [] := T.children_eq_nil_of_depth_ge (by omega)
    have h0 : n - 1 - T.depth u = 0 := by omega
    unfold eulerSubtree
    rw [h0]
    cases fuel with
    | zero => rfl
    | succ f => simp [eulerSubtreeFuel, hleaf]
  | succ d ih =>
    intro u hd fuel hle
    have hlt := T.depth_lt u
    by_cases hleaf : T.children u = []
    · unfold eulerSubtree
      cases fuel <;> cases (n - 1 - T.depth u) <;> simp [eulerSubtreeFuel, hleaf]
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hleaf
      have hdc := T.depth_of_mem_children hc
      have hclt := T.depth_lt c
      cases fuel with
      | zero => omega
      | succ f =>
        unfold eulerSubtree
        cases hrem : n - 1 - T.depth u with
        | zero => omega
        | succ k =>
          dsimp only [eulerSubtreeFuel]
          congr 1
          refine List.flatMap_congr fun x hx => ?_
          have hdx := T.depth_of_mem_children hx
          rw [ih x (by omega) f (by omega), ih x (by omega) k (by omega)]

/-- Unfolding equation for `eulerSubtree`. -/
theorem eulerSubtree_eq (u : Fin n) :
    T.eulerSubtree u = u :: (T.children u).flatMap (fun c => T.eulerSubtree c ++ [u]) := by
  have hlt := T.depth_lt u
  have h1 := (T.eulerSubtreeFuel_eq u (n - T.depth u) (by omega)).symm
  rw [h1]
  have hpos : ∃ k, n - T.depth u = k + 1 := ⟨n - 1 - T.depth u, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk]
  dsimp only [eulerSubtreeFuel]
  congr 1
  refine List.flatMap_congr fun c hc => ?_
  have hdc := T.depth_of_mem_children hc
  rw [T.eulerSubtreeFuel_eq c k (by omega)]

/-- The full Euler tour of `T`. -/
@[expose] def eulerTour : List (Fin n) := T.eulerSubtree T.root

/-- The Euler depth array of `T` (padded by `0` out of bounds). -/
@[expose] def eulerDepth (i : ℕ) : ℕ :=
  match T.eulerTour[i]? with
  | some u => T.depth u
  | none => 0

/-- First occurrence index of vertex `u` in `T.eulerTour`. -/
@[expose] def firstOcc (u : Fin n) : ℕ :=
  T.eulerTour.idxOf u

/-- `eulerSubtree u` is nonempty, starting and ending at `u`. -/
theorem eulerSubtree_head_last (u : Fin n) :
    ∃ mid, T.eulerSubtree u = u :: mid ∧ (u :: mid).getLast (List.cons_ne_nil _ _) = u := by
  rw [T.eulerSubtree_eq u]
  refine ⟨_, rfl, ?_⟩
  generalize T.children u = cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    have hne : (T.eulerSubtree c ++ (u :: cs.flatMap fun x => T.eulerSubtree x ++ [u])) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [List.getLast_cons hne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact ih

/-- Membership in `eulerSubtree u` characterizes the descendants of `u`. -/
theorem mem_eulerSubtree_iff (u x : Fin n) :
    x ∈ T.eulerSubtree u ↔ T.IsAncestor u x := by
  suffices ∀ d (u x : Fin n), n - 1 - T.depth u ≤ d →
      (x ∈ T.eulerSubtree u ↔ T.IsAncestor u x) from
    this (n - 1 - T.depth u) u x le_rfl
  intro d
  induction d with
  | zero =>
    intro u x hd
    have hleaf : T.children u = [] := T.children_eq_nil_of_depth_ge (by omega)
    rw [T.eulerSubtree_eq u, hleaf]
    simp only [List.flatMap_nil, List.mem_singleton]
    constructor
    · rintro rfl
      exact T.isAncestor_refl x
    · intro hanc
      by_contra hne
      have hgt := T.depth_lt_of_isAncestor_of_ne hanc (Ne.symm hne)
      have hlt := T.depth_lt x
      omega
  | succ d ih =>
    intro u x hd
    rw [T.eulerSubtree_eq u]
    simp only [List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro (hux | ⟨c, hc, hxc | hux⟩)
      · subst hux
        exact T.isAncestor_refl x
      · have hdc := T.depth_of_mem_children hc
        have hcx : T.IsAncestor c x := (ih c x (by omega)).mp hxc
        exact T.isAncestor_trans (T.isAncestor_of_mem_children hc) hcx
      · subst hux
        exact T.isAncestor_refl x
    · intro hanc
      by_cases hux : x = u
      · exact Or.inl hux
      · right
        obtain ⟨c, hc_mem, hcx⟩ := T.exists_child_isAncestor_of_ne hanc (Ne.symm hux)
        have hdc := T.depth_of_mem_children hc_mem
        exact ⟨c, hc_mem, Or.inl ((ih c x (by omega)).mpr hcx)⟩

/-- Every vertex appears in `T.eulerTour`. -/
theorem mem_eulerTour (u : Fin n) : u ∈ T.eulerTour :=
  (T.mem_eulerSubtree_iff T.root u).mpr (T.isAncestor_root u)

/-- Subtree vertex count `subtreeSize u` via `Finset.filter`. -/
private def subtreeSize (T : RootedTree n) (u : Fin n) : ℕ :=
  (Finset.univ.filter fun x => T.IsAncestor u x).card

private theorem length_eulerSubtree (u : Fin n) :
    (T.eulerSubtree u).length = 2 * T.subtreeSize u - 1 := by
  suffices ∀ d (u : Fin n), n - 1 - T.depth u ≤ d →
      (T.eulerSubtree u).length = 2 * T.subtreeSize u - 1 from
    this (n - 1 - T.depth u) u le_rfl
  intro d
  induction d with
  | zero =>
    intro u hd
    have hleaf : T.children u = [] := T.children_eq_nil_of_depth_ge (by omega)
    have hsub : T.subtreeSize u = 1 := by
      unfold subtreeSize
      have hset : (Finset.univ.filter fun x => T.IsAncestor u x) = {u} := by
        ext x
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, ← T.mem_eulerSubtree_iff]
        rw [T.eulerSubtree_eq u, hleaf]
        simp
      rw [hset, Finset.card_singleton]
    rw [T.eulerSubtree_eq u, hleaf, hsub]
    simp
  | succ d ih =>
    intro u hd
    rw [T.eulerSubtree_eq u, List.length_cons, List.length_flatMap]
    have hchild_len : ∀ c ∈ T.children u,
        (T.eulerSubtree c ++ [u]).length = 2 * T.subtreeSize c := by
      intro c hc
      have hdc := T.depth_of_mem_children hc
      have hpos : 1 ≤ T.subtreeSize c := by
        unfold subtreeSize
        exact Finset.card_pos.mpr ⟨c, by simp [T.isAncestor_refl]⟩
      rw [List.length_append, List.length_singleton, ih c (by omega)]
      omega
    have hmap : ((T.children u).map fun c => (T.eulerSubtree c ++ [u]).length).sum =
        2 * ((T.children u).map fun c => T.subtreeSize c).sum := by
      rw [List.map_congr_left hchild_len]
      generalize T.children u = cs
      induction cs with
      | nil => simp
      | cons c cs ihc =>
        simp [ihc]
        ring
    rw [hmap]
    have hpart : T.subtreeSize u = 1 + ((T.children u).map fun c => T.subtreeSize c).sum := by
      unfold subtreeSize
      have hdisj_union : (Finset.univ.filter fun x => T.IsAncestor u x) =
          insert u ((T.children u).toFinset.biUnion fun c =>
            Finset.univ.filter fun x => T.IsAncestor c x) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
        simp only [Finset.mem_univ, true_and, List.mem_toFinset, Finset.mem_filter,
          ← T.mem_eulerSubtree_iff]
        rw [T.eulerSubtree_eq u]
        simp only [List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | ⟨c, hc, hxc | rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hc, hxc⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨c, hc, hxc⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hc, Or.inl hxc⟩
      have hunot : u ∉ (T.children u).toFinset.biUnion fun c =>
          Finset.univ.filter fun x => T.IsAncestor c x := by
        rw [Finset.mem_biUnion]
        rintro ⟨c, hc, hcu⟩
        rw [List.mem_toFinset] at hc
        rw [Finset.mem_filter] at hcu
        have hdc := T.depth_of_mem_children hc
        have hle := hcu.2.depth_le
        omega
      have hpw : Set.PairwiseDisjoint (↑(T.children u).toFinset : Set (Fin n))
          (fun c => Finset.univ.filter fun x => T.IsAncestor c x) := by
        intro c₁ hc₁ c₂ hc₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact T.disjoint_descendants_of_ne_children hc₁ hc₂ hne hx₁ hx₂
      rw [hdisj_union, Finset.card_insert_of_notMem hunot, Finset.card_biUnion hpw, Nat.add_comm]
      congr 1
      exact List.sum_toFinset _ (T.children_nodup u)
    rw [hpart]
    omega

/-- **Exact Euler tour length:** `(T.eulerTour).length = 2 * n - 1`. -/
theorem length_eulerTour : T.eulerTour.length = 2 * n - 1 := by
  unfold eulerTour
  rw [T.length_eulerSubtree T.root]
  unfold subtreeSize
  have hset : (Finset.univ.filter fun x => T.IsAncestor T.root x) = Finset.univ := by
    ext x
    simp [T.isAncestor_root]
  rw [hset, Finset.card_univ, Fintype.card_fin]

/-- Adjacent entries in a list differ in `T.depth` by `±1`. -/
private def ListPM1 (T : RootedTree n) (l : List (Fin n)) : Prop :=
  ∀ i (hi : i + 1 < l.length),
    T.depth l[i + 1] = T.depth l[i] + 1 ∨ T.depth l[i] = T.depth l[i + 1] + 1

private theorem listPM1_append {l₁ l₂ : List (Fin n)} (h1 : T.ListPM1 l₁) (h2 : T.ListPM1 l₂)
    (hcross : ∀ (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []),
      T.depth (l₂.head hne2) = T.depth (l₁.getLast hne1) + 1 ∨
      T.depth (l₁.getLast hne1) = T.depth (l₂.head hne2) + 1) :
    T.ListPM1 (l₁ ++ l₂) := by
  intro i hi
  have hi_app := hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · simp only [List.getElem_append_left hlt, List.getElem_append_left (Nat.lt_of_succ_lt hlt)]
    exact h1 i hlt
  · by_cases hi1 : i < l₁.length
    · have hieq : i = l₁.length - 1 := by omega
      have hne1 : l₁ ≠ [] := by
        intro h
        rw [h] at hi1
        simp at hi1
      have hne2 : l₂ ≠ [] := by
        intro h
        rw [h] at hi
        simp at hi
        omega
      have ha : (l₁ ++ l₂)[i]'(Nat.lt_of_succ_lt hi_app) = l₁.getLast hne1 := by
        rw [List.getElem_append_left hi1, List.getLast_eq_getElem]
        congr 1
      have hb : (l₁ ++ l₂)[i + 1]'hi_app = l₂.head hne2 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
        congr 1
        omega
      rw [ha, hb]
      exact hcross hne1 hne2
    · have hge1 : l₁.length ≤ i := by omega
      have hge2 : l₁.length ≤ i + 1 := by omega
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
      have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [hsub]
      exact h2 (i - l₁.length) (by omega)

private theorem listPM1_eulerSubtree (u : Fin n) : T.ListPM1 (T.eulerSubtree u) := by
  suffices ∀ d (u : Fin n), n - 1 - T.depth u ≤ d → T.ListPM1 (T.eulerSubtree u) from
    this (n - 1 - T.depth u) u le_rfl
  intro d
  induction d with
  | zero =>
    intro u hd
    have hleaf : T.children u = [] := T.children_eq_nil_of_depth_ge (by omega)
    rw [T.eulerSubtree_eq u, hleaf]
    intro i hi
    simp at hi
  | succ d ih =>
    intro u hd
    rw [T.eulerSubtree_eq u]
    have hchildren : ∀ c ∈ T.children u,
        T.ListPM1 (T.eulerSubtree c) ∧ T.depth c = T.depth u + 1 := by
      intro c hc
      have hdc := T.depth_of_mem_children hc
      exact ⟨ih c (by omega), hdc⟩
    have hflat : ∀ cs : List (Fin n),
        (∀ c ∈ cs, T.ListPM1 (T.eulerSubtree c) ∧ T.depth c = T.depth u + 1) →
        T.ListPM1 (u :: cs.flatMap fun c => T.eulerSubtree c ++ [u]) := by
      intro cs
      induction cs with
      | nil =>
        intro _ i hi
        simp at hi
      | cons c cs ihc =>
        intro hcs
        obtain ⟨hpm_c, hdc⟩ := hcs c (List.mem_cons_self ..)
        have htail := ihc fun x hx => hcs x (List.mem_cons_of_mem c hx)
        obtain ⟨mid, hce, hclast⟩ := T.eulerSubtree_head_last c
        have h1 : T.ListPM1 ([u] ++ T.eulerSubtree c) := by
          refine T.listPM1_append (fun _ hi => by simp at hi) hpm_c fun _ hne2 => ?_
          rw [List.getLast_singleton]
          have hhd : (T.eulerSubtree c).head hne2 = c := by simp [hce]
          rw [hhd]
          exact Or.inl hdc
        have h2 : T.ListPM1 (([u] ++ T.eulerSubtree c) ++
            (u :: cs.flatMap fun x => T.eulerSubtree x ++ [u])) := by
          refine T.listPM1_append h1 htail fun hne1 _ => ?_
          have hlast : ([u] ++ T.eulerSubtree c).getLast hne1 = c := by
            have hne_c : T.eulerSubtree c ≠ [] := by
              rw [hce]
              exact List.cons_ne_nil _ _
            rw [List.getLast_append_of_ne_nil _ hne_c]
            simpa [hce] using hclast
          rw [hlast, List.head_cons]
          exact Or.inr hdc
        simpa [List.flatMap_cons, List.append_assoc] using h2
    exact hflat (T.children u) hchildren

/-- **Exact `±1` adjacent-depth invariant of the Euler tour.** -/
theorem eulerDepth_pm1 : IsPM1 T.eulerDepth (2 * n - 1) := by
  intro i hi
  have hlen : (T.eulerSubtree T.root).length = 2 * n - 1 := T.length_eulerTour
  have hpm := T.listPM1_eulerSubtree T.root i (by omega)
  have h1 : T.eulerDepth i = T.depth (T.eulerSubtree T.root)[i] := by
    unfold eulerDepth eulerTour
    rw [List.getElem?_eq_getElem (by omega)]
  have h2 : T.eulerDepth (i + 1) = T.depth (T.eulerSubtree T.root)[i + 1] := by
    unfold eulerDepth eulerTour
    rw [List.getElem?_eq_getElem (by omega)]
  rw [h1, h2]
  exact hpm

/-- Any slice of `eulerSubtree w` containing two vertices `u` and `v` whose LCA is `w` contains
`w` itself between any occurrence of `u` and any occurrence of `v`. -/
private theorem eulerSubtree_between_contains {w : Fin n} :
    ∀ {u v : Fin n}, T.IsLCA u v w →
    ∀ {i j : ℕ} (hi : i < (T.eulerSubtree w).length) (hj : j < (T.eulerSubtree w).length),
      (T.eulerSubtree w)[i] = u → (T.eulerSubtree w)[j] = v →
      ∃ k, min i j ≤ k ∧ k ≤ max i j ∧
        ∃ hk : k < (T.eulerSubtree w).length, (T.eulerSubtree w)[k] = w := by
  intro u v hlca i j hi hj hiu hjv
  by_cases huw : u = w
  · exact ⟨i, min_le_left i j, le_max_left i j, hi, hiu.trans huw⟩
  · by_cases hvw : v = w
    · exact ⟨j, min_le_right i j, le_max_right i j, hj, hjv.trans hvw⟩
    · have hsub_eq := T.eulerSubtree_eq w
      set f := fun c => T.eulerSubtree c ++ [w]
      have hshift : ∀ {t : ℕ} {x : Fin n} (ht : t < (T.eulerSubtree w).length),
          (T.eulerSubtree w)[t] = x → x ≠ w →
          0 < t ∧ ∃ ht' : t - 1 < ((T.children w).flatMap f).length,
            ((T.children w).flatMap f)[t - 1]'ht' = x := by
        intro t x ht htx hxw
        have ht_pos : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          subst ht0
          exact hxw (htx.symm.trans (by simp [hsub_eq]))
        have ht' : t - 1 < ((T.children w).flatMap f).length := by
          rw [hsub_eq, List.length_cons] at ht
          omega
        refine ⟨ht_pos, ht', ?_⟩
        have h1 : (T.eulerSubtree w)[t]? = some x := by rw [List.getElem?_eq_getElem ht, htx]
        rw [hsub_eq, show t = (t - 1) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_eq_getElem ht'] at h1
        exact Option.some.inj h1
      have hflat : ∀ (cs : List (Fin n)), (∀ c ∈ cs, c ∈ T.children w) →
          ∀ {p q : ℕ} (hp : p < (cs.flatMap f).length) (hq : q < (cs.flatMap f).length),
            (cs.flatMap f)[p] = u → (cs.flatMap f)[q] = v →
            ∃ k, min p q ≤ k ∧ k ≤ max p q ∧
              ∃ hk : k < (cs.flatMap f).length, (cs.flatMap f)[k] = w := by
        intro cs
        induction cs with
        | nil =>
          intro _ p _ hp
          simp at hp
        | cons c cs ih =>
          intro hmem p q hp hq hpu hqv
          simp only [List.flatMap_cons] at hp hq hpu hqv ⊢
          set blk := f c
          set rest := cs.flatMap f
          have hlen_app : (blk ++ rest).length = blk.length + rest.length := List.length_append
          have hblk_pos : 0 < blk.length := by simp [blk, f]
          have hcross : (p < blk.length ∧ blk.length ≤ q) ∨ (q < blk.length ∧ blk.length ≤ p) →
              ∃ k, min p q ≤ k ∧ k ≤ max p q ∧
                ∃ hk : k < (blk ++ rest).length, (blk ++ rest)[k] = w := by
            intro hsep
            refine ⟨blk.length - 1, by omega, by omega, by omega, ?_⟩
            rw [List.getElem_append_left (by omega : blk.length - 1 < blk.length)]
            simp [blk, f]
          by_cases hp_in : p < blk.length
          · by_cases hq_in : q < blk.length
            · have hanc_of : ∀ {t : ℕ} {x : Fin n} (ht : t < blk.length),
                  (blk ++ rest)[t]'(by omega) = x → x ≠ w → T.IsAncestor c x := by
                intro t x ht htx hxw
                rw [List.getElem_append_left ht] at htx
                have hm : x ∈ blk := htx ▸ List.getElem_mem ht
                simp only [blk, f, List.mem_append, List.mem_singleton] at hm
                exact (T.mem_eulerSubtree_iff c x).mp (hm.resolve_right hxw)
              have hcw := hlca.isAncestor_of_isAncestor c
                (hanc_of hp_in hpu huw) (hanc_of hq_in hqv hvw)
              have hdc := T.depth_of_mem_children (hmem c (List.mem_cons_self ..))
              have := hcw.depth_le
              omega
            · exact hcross (Or.inl ⟨hp_in, by omega⟩)
          · by_cases hq_in : q < blk.length
            · exact hcross (Or.inr ⟨hq_in, by omega⟩)
            · have hfc_len : (f c).length = blk.length := rfl
              have hcs_len : (cs.flatMap f).length = rest.length := rfl
              have happ_len : (f c ++ cs.flatMap f).length = (f c).length + (cs.flatMap f).length :=
                List.length_append
              rw [List.getElem_append_right (by omega)] at hpu
              rw [List.getElem_append_right (by omega)] at hqv
              obtain ⟨k, hk1, hk2, hkl, hkw⟩ :=
                ih (fun x hx => hmem x (List.mem_cons_of_mem c hx))
                  (by omega) (by omega) hpu hqv
              refine ⟨blk.length + k, by omega, by omega, by omega, ?_⟩
              rw [List.getElem_append_right (by omega : blk.length ≤ blk.length + k)]
              simpa [Nat.add_sub_cancel_left] using hkw
      obtain ⟨hi_pos, hp_lt, hpu⟩ := hshift hi hiu huw
      obtain ⟨hj_pos, hq_lt, hqv⟩ := hshift hj hjv hvw
      obtain ⟨k, hk1, hk2, hkl, hkw⟩ := hflat (T.children w) (fun _ h => h) hp_lt hq_lt hpu hqv
      have hk1_lt : k + 1 < (T.eulerSubtree w).length := by
        rw [hsub_eq, List.length_cons]
        omega
      refine ⟨k + 1, by omega, by omega, hk1_lt, ?_⟩
      have h1 : (T.eulerSubtree w)[k + 1]? = some w := by
        rw [hsub_eq, List.getElem?_cons_succ, List.getElem?_eq_getElem hkl, hkw]
      rw [List.getElem?_eq_getElem hk1_lt] at h1
      exact Option.some.inj h1

/-- Every vertex `w` owns a contiguous slice `[start, start + (eulerSubtree w).length)` of
`T.eulerTour` containing all and only the occurrences of descendants of `w`. -/
private theorem eulerTour_subtree_slice (w : Fin n) :
    ∃ pre suf : List (Fin n),
      T.eulerTour = pre ++ T.eulerSubtree w ++ suf ∧
      (∀ x ∈ pre, ¬T.IsAncestor w x) ∧
      (∀ x ∈ suf, ¬T.IsAncestor w x) := by
  suffices ∀ d (r w : Fin n), T.depth w - T.depth r ≤ d → T.IsAncestor r w →
      ∃ pre suf : List (Fin n),
        T.eulerSubtree r = pre ++ T.eulerSubtree w ++ suf ∧
        (∀ x ∈ pre, ¬T.IsAncestor w x) ∧
        (∀ x ∈ suf, ¬T.IsAncestor w x) from
    this (T.depth w) T.root w (by
      rw [T.depth_root]
      omega) (T.isAncestor_root w)
  intro d
  induction d with
  | zero =>
    intro r w hd hrw
    have hle := hrw.depth_le
    have heq : r = w := T.isAncestor_eq_of_depth_eq hrw (by omega)
    subst heq
    exact ⟨[], [], by simp, by simp, by simp⟩
  | succ d ih =>
    intro r w hd hrw
    by_cases heq : r = w
    · subst heq
      exact ⟨[], [], by simp, by simp, by simp⟩
    · obtain ⟨c, hc_mem, hcw⟩ := T.exists_child_isAncestor_of_ne hrw heq
      have hdc := T.depth_of_mem_children hc_mem
      obtain ⟨pre_c, suf_c, hsub_c, hpre_c, hsuf_c⟩ := ih c w (by omega) hcw
      obtain ⟨cs₁, cs₂, hcs_eq⟩ := List.append_of_mem hc_mem
      have hnod := T.children_nodup r
      rw [hcs_eq, List.nodup_append] at hnod
      obtain ⟨_, hnod_cons, hnod_disj⟩ := hnod
      have hc_not1 : ∀ x ∈ cs₁, x ≠ c := fun x hx he => by
        rw [he] at hx
        exact hnod_disj c hx c (List.mem_cons_self ..) rfl
      have hc_not2 : ∀ x ∈ cs₂, x ≠ c := fun x hx he => by
        rw [he] at hx
        exact (List.nodup_cons.mp hnod_cons).1 hx
      have hdisj_other : ∀ c' ∈ T.children r, c' ≠ c →
          ∀ x ∈ T.eulerSubtree c' ++ [r], ¬T.IsAncestor w x := by
        intro c' hc' hne x hx hwx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · have hc'x := (T.mem_eulerSubtree_iff c' x).mp hx'
          have hcx := T.isAncestor_trans hcw hwx
          exact T.disjoint_descendants_of_ne_children hc' hc_mem hne hc'x hcx
        · have hle := hwx.depth_le
          have hcw_le := hcw.depth_le
          omega
      refine ⟨r :: (cs₁.flatMap (fun c' => T.eulerSubtree c' ++ [r]) ++ pre_c),
        suf_c ++ [r] ++ cs₂.flatMap (fun c' => T.eulerSubtree c' ++ [r]), ?_, ?_, ?_⟩
      · rw [T.eulerSubtree_eq r, hcs_eq]
        simp only [List.flatMap_append, List.flatMap_cons, hsub_c, List.cons_append,
          List.append_assoc]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · intro hwr
          have := hwr.depth_le
          have := hcw.depth_le
          omega
        · rcases List.mem_append.mp hx1 with hx2 | hx2
          · obtain ⟨c', hc', hx'⟩ := List.mem_flatMap.mp hx2
            exact hdisj_other c' (hcs_eq ▸ List.mem_append_left _ hc') (hc_not1 c' hc') x hx'
          · exact hpre_c x hx2
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hx' | hxr
          · exact hsuf_c x hx'
          · rw [List.mem_singleton.mp hxr]
            intro hwr
            have := hwr.depth_le
            have := hcw.depth_le
            omega
        · obtain ⟨c', hc', hx'⟩ := List.mem_flatMap.mp hx2
          exact hdisj_other c' (hcs_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem c hc'))
            (hc_not2 c' hc') x hx'

/-- **Exact LCA-to-`±1`-RMQ reduction:** for any `u, v : Fin n` and ANY index `k` achieving the
minimum of `T.eulerDepth` on `[min (firstOcc u) (firstOcc v), max (firstOcc u) (firstOcc v)]`,
`T.eulerTour[k] = T.lca u v`. -/
theorem eulerTour_eq_lca_of_isRMQ (u v : Fin n) {k : ℕ}
    (hk : IsRMQ T.eulerDepth (min (T.firstOcc u) (T.firstOcc v))
      (max (T.firstOcc u) (T.firstOcc v)) k) :
    ∃ hkl : k < T.eulerTour.length, T.eulerTour[k] = T.lca u v := by
  set w := T.lca u v
  have hlca : T.IsLCA u v w := T.isLCA_lca u v
  have hu_lt : T.firstOcc u < T.eulerTour.length :=
    List.idxOf_lt_length_of_mem (T.mem_eulerTour u)
  have hv_lt : T.firstOcc v < T.eulerTour.length :=
    List.idxOf_lt_length_of_mem (T.mem_eulerTour v)
  have hu_get : T.eulerTour[T.firstOcc u] = u := List.getElem_idxOf hu_lt
  have hv_get : T.eulerTour[T.firstOcc v] = v := List.getElem_idxOf hv_lt
  have hkl : k < T.eulerTour.length := by
    have := hk.le_right
    omega
  obtain ⟨pre, suf, hslice, hpre, hsuf⟩ := T.eulerTour_subtree_slice w
  have hlen_slice : T.eulerTour.length = pre.length + (T.eulerSubtree w).length + suf.length := by
    rw [hslice, List.length_append, List.length_append]
  have hfirst_in : ∀ x : Fin n, T.IsAncestor w x →
      pre.length ≤ T.firstOcc x ∧ T.firstOcc x < pre.length + (T.eulerSubtree w).length := by
    intro x hwx
    have hx_lt : T.firstOcc x < T.eulerTour.length :=
      List.idxOf_lt_length_of_mem (T.mem_eulerTour x)
    have hx_get : T.eulerTour[T.firstOcc x] = x := List.getElem_idxOf hx_lt
    have h1 : ¬T.firstOcc x < pre.length := by
      intro hlt
      have hm : x ∈ pre := by
        have hget : T.eulerTour[T.firstOcc x] = pre[T.firstOcc x] := by
          simp only [hslice, List.append_assoc, List.getElem_append_left hlt]
        rw [← hx_get, hget]
        exact List.getElem_mem hlt
      exact hpre x hm hwx
    have h2 : T.firstOcc x < pre.length + (T.eulerSubtree w).length := by
      by_contra hge
      have hle_pw : (pre ++ T.eulerSubtree w).length ≤ T.firstOcc x := by
        rw [List.length_append]
        omega
      have hm : x ∈ suf := by
        have hget : T.eulerTour[T.firstOcc x] =
            suf[T.firstOcc x - (pre.length + (T.eulerSubtree w).length)]'(by omega) := by
          simp only [hslice, List.getElem_append_right hle_pw, List.length_append]
        rw [← hx_get, hget]
        exact List.getElem_mem _
      exact hsuf x hm hwx
    omega
  have hu_in := hfirst_in u hlca.isAncestor_left
  have hv_in := hfirst_in v hlca.isAncestor_right
  have hi_sub : T.firstOcc u - pre.length < (T.eulerSubtree w).length := by omega
  have hj_sub : T.firstOcc v - pre.length < (T.eulerSubtree w).length := by omega
  have hget_sub : ∀ (p : ℕ) (hp1 : pre.length ≤ p)
      (hp2 : p < pre.length + (T.eulerSubtree w).length),
      T.eulerTour[p]'(by omega) = (T.eulerSubtree w)[p - pre.length]'(by omega) := by
    intro p hp1 hp2
    have hlt_pw : p < (pre ++ T.eulerSubtree w).length := by
      rw [List.length_append]
      omega
    simp only [hslice, List.getElem_append_left hlt_pw, List.getElem_append_right hp1]
  have hiu_sub : (T.eulerSubtree w)[T.firstOcc u - pre.length]'hi_sub = u := by
    rw [← hget_sub (T.firstOcc u) hu_in.1 hu_in.2, hu_get]
  have hjv_sub : (T.eulerSubtree w)[T.firstOcc v - pre.length]'hj_sub = v := by
    rw [← hget_sub (T.firstOcc v) hv_in.1 hv_in.2, hv_get]
  obtain ⟨kw, hkw1, hkw2, hkw_lt, hkw_eq⟩ :=
    T.eulerSubtree_between_contains hlca hi_sub hj_sub hiu_sub hjv_sub
  have hk_in : pre.length ≤ k ∧ k < pre.length + (T.eulerSubtree w).length := by
    have := hk.left_le
    have := hk.le_right
    omega
  have hxk_mem : T.eulerTour[k] ∈ T.eulerSubtree w := by
    rw [hget_sub k hk_in.1 hk_in.2]
    exact List.getElem_mem _
  have hxk_anc : T.IsAncestor w T.eulerTour[k] := (T.mem_eulerSubtree_iff w _).mp hxk_mem
  have hdk_le : T.depth T.eulerTour[k] ≤ T.depth w := by
    have hle := hk.min_le (pre.length + kw) (by omega) (by omega)
    have h1 : T.eulerDepth k = T.depth T.eulerTour[k] := by
      unfold eulerDepth
      rw [List.getElem?_eq_getElem hkl]
    have h2 : T.eulerDepth (pre.length + kw) = T.depth w := by
      unfold eulerDepth
      rw [List.getElem?_eq_getElem (by omega), hget_sub (pre.length + kw) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel_left, hkw_eq]
    omega
  have hdeq : T.depth w = T.depth T.eulerTour[k] := le_antisymm hxk_anc.depth_le hdk_le
  exact ⟨hkl, (T.isAncestor_eq_of_depth_eq hxk_anc hdeq).symm⟩

/-- Remaining Euler tour suffix to be emitted by an iterative DFS stack of
`(vertex, remainingChildren)` frames. Used to prove equivalence between the Word-RAM iterative
DFS and `T.eulerTour`. -/
@[expose] def eulerRem (T : RootedTree n) : List (Fin n × List (Fin n)) → List (Fin n)
  | [] => []
  | [(u, cs)] => cs.flatMap fun c => T.eulerSubtree c ++ [u]
  | (u, cs) :: (p, ps) :: rest =>
      (cs.flatMap fun c => T.eulerSubtree c ++ [u]) ++ [p] ++ T.eulerRem ((p, ps) :: rest)

/-- Initial stack equation: emitting `T.root` followed by `T.eulerRem [(T.root, T.children T.root)]`
equals `T.eulerTour`. -/
theorem eulerRem_init : T.root :: T.eulerRem [(T.root, T.children T.root)] = T.eulerTour := by
  unfold eulerTour
  rw [T.eulerSubtree_eq T.root]
  rfl

/-- The Euler tour begins at `T.root`. -/
theorem eulerTour_getElem_zero :
    T.eulerTour[0]'(by
      rw [T.length_eulerTour]
      have := T.root.isLt
      omega) = T.root := by
  have hlt : 0 < T.eulerTour.length := by
    rw [T.length_eulerTour]
    have := T.root.isLt
    omega
  have h1 := congrArg (fun l => l[0]?) T.eulerRem_init
  rw [List.getElem?_cons_zero, List.getElem?_eq_getElem hlt] at h1
  exact (Option.some.inj h1).symm

/-- The first occurrence of `T.root` in `T.eulerTour` is at index `0`. -/
theorem firstOcc_root : T.firstOcc T.root = 0 := by
  unfold firstOcc
  rw [← T.eulerRem_init]
  simp

/-- Descent transition of `eulerRem`: pushing child `c` onto the stack peels `c` off `eulerRem`. -/
theorem eulerRem_push (u c : Fin n) (cs : List (Fin n)) (rest : List (Fin n × List (Fin n))) :
    T.eulerRem ((u, c :: cs) :: rest) =
      c :: T.eulerRem ((c, T.children c) :: (u, cs) :: rest) := by
  cases rest with
  | nil =>
    simp only [eulerRem, List.flatMap_cons, T.eulerSubtree_eq c, List.cons_append,
      List.append_assoc]
  | cons hd tl =>
    simp only [eulerRem, List.flatMap_cons, T.eulerSubtree_eq c, List.cons_append,
      List.append_assoc]

/-- Pop transition of `eulerRem` when returning to parent `p`. -/
theorem eulerRem_pop (u p : Fin n) (ps : List (Fin n)) (rest : List (Fin n × List (Fin n))) :
    T.eulerRem ((u, []) :: (p, ps) :: rest) = p :: T.eulerRem ((p, ps) :: rest) := by
  simp [eulerRem]

/-- Termination equation of `eulerRem` at the root. -/
theorem eulerRem_done (u : Fin n) : T.eulerRem [(u, [])] = [] := by
  simp [eulerRem]

/-- CSR cumulative child offset for `T`. -/
@[expose] def childOffset (u : ℕ) : ℕ :=
  (((List.finRange n).take u).map fun x => (T.children x).length).sum

/-- Flat CSR child array for `T`. -/
@[expose] def flatChildren : List (Fin n) :=
  (List.finRange n).flatMap T.children

/-- Length of `T.flatChildren` is `n - 1`. -/
theorem length_flatChildren : T.flatChildren.length = n - 1 := by
  rw [flatChildren, List.length_flatMap]
  exact T.sum_children_length

/-- `childOffset 0 = 0`. -/
theorem childOffset_zero : T.childOffset 0 = 0 := by simp [childOffset]

/-- `childOffset (u + 1) = childOffset u + (children u).length`. -/
theorem childOffset_succ {u : ℕ} (hu : u < n) :
    T.childOffset (u + 1) = T.childOffset u + (T.children ⟨u, hu⟩).length := by
  have hl : u < (List.finRange n).length := by simpa using hu
  simp [childOffset, List.take_add_one, List.getElem?_eq_getElem hl]

/-- `childOffset n = n - 1`. -/
theorem childOffset_n : T.childOffset n = n - 1 := by
  rw [childOffset, List.take_of_length_le (by simp)]
  exact T.sum_children_length

/-- `childOffset` is monotone. -/
theorem childOffset_mono {u v : ℕ} (h : u ≤ v) : T.childOffset u ≤ T.childOffset v :=
  ((List.take_sublist_take_left h).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- Reading entry `childOffset u + i` of `flatChildren` returns `(T.children u)[i]`. -/
theorem flatChildren_getElem (u : Fin n) {i : ℕ} (hi : i < (T.children u).length) :
    ∃ hlt : T.childOffset u.val + i < T.flatChildren.length,
      T.flatChildren[T.childOffset u.val + i] = (T.children u)[i] := by
  have hu : u.val < (List.finRange n).length := by simp
  have hsplit : T.flatChildren =
      ((List.finRange n).take u.val).flatMap T.children ++
      (T.children u ++ ((List.finRange n).drop (u.val + 1)).flatMap T.children) := by
    unfold flatChildren
    conv_lhs =>
      rw [← List.take_append_drop u.val (List.finRange n), List.drop_eq_getElem_cons hu]
    simp [List.flatMap_append]
  have hoff : T.childOffset u.val = (((List.finRange n).take u.val).flatMap T.children).length := by
    simp [childOffset, List.length_flatMap]
  have hlt : T.childOffset u.val + i < T.flatChildren.length := by
    rw [hsplit, List.length_append, List.length_append, ← hoff]
    omega
  refine ⟨hlt, ?_⟩
  simp only [hsplit, hoff, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  exact List.getElem_append_left hi

end RootedTree

end Cslib.DataStructure.RMQ
