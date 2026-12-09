/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Order.WellQuasiOrdersHigmanLemmaAndKruskalTreeTheorem

/-!
# Tests for `WellQuasiOrdersHigmanLemmaAndKruskalTreeTheorem`

Concrete binder-free witnesses covering every public theorem and `#print axioms` verification for
all 51 public declarations in `Cslib.Order.WellQuasiOrdersAndKruskalTree` (strictly zero `Real`,
zero `Complex`, and zero `noncomputable`).
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace Cslib.Order.WellQuasiOrdersAndKruskalTree.Tests

open Cslib.Order.WellQuasiOrdersAndKruskalTree
open scoped List

/-! ### 1. Concrete binder-free witnesses -/

/-- Concrete witness for infinite pair Ramsey (`infinite_ramsey_pairs`), finite upper bases
(`wellQuasiOrdered_iff_finiteUpperBases`), minimal antichain upper basis
(`exists_antichain_upper_basis`), disjoint-sum WQO (`Sum.LiftRel`, `wellQuasiOrdered_sumQuasiLe`),
and Rado's poset separating `FinsetHoareLe` from `SetHoareLe` and `FinsetSmythLe`. -/
example :
    (∃ (c : Fin 2) (g : ℕ → ℕ), StrictMono g ∧
        ∀ i j : ℕ, i < j → (if (g i + g j) % 2 = 0 then (0 : Fin 2) else 1) = c) ∧
      HasFiniteUpperBases (· ≤ · : ℕ → ℕ → Prop) ∧
      (∃ B : Finset ℕ, (B : Set ℕ) ⊆ {n : ℕ | 3 ≤ n} ∧
        IsAntichain (· ≤ · : ℕ → ℕ → Prop) (B : Set ℕ) ∧
        ∀ x : ℕ, 3 ≤ x ↔ ∃ b ∈ B, b ≤ x) ∧
      WellQuasiOrdered (Sum.LiftRel (· ≤ · : ℕ → ℕ → Prop) (· ≤ · : ℕ → ℕ → Prop)) ∧
      WellQuasiOrdered radoLe ∧
      ((⟨(0, 1), by decide⟩ : RadoPair) = ⟨(0, 1), by decide⟩) ∧
      WellQuasiOrdered (FinsetHoareLe radoLe) ∧
      ¬ WellQuasiOrdered (SetHoareLe radoLe) ∧
      ¬ WellQuasiOrdered (FinsetSmythLe radoLe) := by
  have hnat : WellQuasiOrdered (· ≤ · : ℕ → ℕ → Prop) := wellQuasiOrdered_le
  obtain ⟨c, g, hg_mono, hg_col⟩ :=
    infinite_ramsey_pairs (fun i j : ℕ => if (i + j) % 2 = 0 then (0 : Fin 2) else 1)
  have hU3 : IsUpwardClosedSet (· ≤ · : ℕ → ℕ → Prop) {n : ℕ | 3 ≤ n} :=
    fun _ _ hx hxy => le_trans hx hxy
  have _ : IsPreorder RadoPair radoLe := isPreorder_radoLe
  have hanti01 : (⟨(0, 1), by decide⟩ : RadoPair) = ⟨(0, 1), by decide⟩ :=
    radoLe_antisymm (Or.inl ⟨rfl, le_rfl⟩) (Or.inl ⟨rfl, le_rfl⟩)
  exact ⟨⟨c, g, hg_mono, hg_col⟩,
    wellQuasiOrdered_iff_finiteUpperBases.mp hnat,
    exists_antichain_upper_basis hnat hU3,
    wellQuasiOrdered_sumQuasiLe hnat hnat,
    wellQuasiOrdered_radoLe,
    hanti01,
    wellQuasiOrdered_finsetHoareLe wellQuasiOrdered_radoLe,
    not_wellQuasiOrdered_setHoareLe_radoLe,
    not_wellQuasiOrdered_finsetSmythLe_radoLe⟩

/-- Concrete witness for Higman's subword lemma on Mathlib's `List.SublistForall₂`, strict-mono
index characterization (`sublistForall₂_iff_strictMono`), Haines's finite forbidden-subword theorem
(`haines_excluded_subword_iff`), and unordered injective list embeddings (`InjListEmbed`,
`sublistForall₂_toInjListEmbed`, `wellQuasiOrdered_injListEmbed_iff`). -/
example :
    List.SublistForall₂ (· = · : Fin 2 → Fin 2 → Prop) [0, 1] [1, 0, 0, 1] ∧
      InjListEmbed (· = · : Fin 2 → Fin 2 → Prop) [0, 1] [1, 0, 0, 1] ∧
      (∃ σ : Fin 2 → Fin 4, StrictMono σ ∧
        ∀ i : Fin 2, ([0, 1] : List (Fin 2))[i.val] = ([1, 0, 0, 1] : List (Fin 2))[(σ i).val]) ∧
      WellQuasiOrdered (List.SublistForall₂ (· ≤ · : ℕ → ℕ → Prop)) ∧
      WellQuasiOrdered (InjListEmbed (· ≤ · : ℕ → ℕ → Prop)) ∧
      ∃ F : Finset (List (Fin 2)),
        IsAntichain (· <+ ·) (F : Set (List (Fin 2))) ∧
        ∀ w : List (Fin 2),
          (¬ ([0, 1] : List (Fin 2)) <+ w) ↔ ∀ u ∈ F, ¬ u <+ w := by
  have hnat : WellQuasiOrdered (· ≤ · : ℕ → ℕ → Prop) := wellQuasiOrdered_le
  have hsw : List.SublistForall₂ (· = · : Fin 2 → Fin 2 → Prop) [0, 1] [1, 0, 0, 1] :=
    List.SublistForall₂.cons_right (List.SublistForall₂.cons rfl
      (List.SublistForall₂.cons_right (List.SublistForall₂.cons rfl List.SublistForall₂.nil)))
  have hclosed : IsSubwordClosedLang {w : List (Fin 2) | ¬ ([0, 1] : List (Fin 2)) <+ w} :=
    fun _ _ hw huw h01 => hw (h01.trans huw)
  exact ⟨hsw, sublistForall₂_toInjListEmbed hsw,
    (sublistForall₂_iff_strictMono (· = · : Fin 2 → Fin 2 → Prop) [0, 1] [1, 0, 0, 1]).mp hsw,
    (wellQuasiOrdered_sublistForall₂_iff _).mp hnat,
    (wellQuasiOrdered_injListEmbed_iff _).mp hnat,
    (haines_excluded_subword_iff 2 _).mp hclosed⟩

/-- Concrete Kruskal and Friedman witnesses: decidable equality (`decide`), exact sizes,
`planeTreeEmbed_node_iff` / `treeHomeoEmbed_node_iff`, strict separation between `PlaneTreeEmbed`
and `TreeHomeoEmbed` on swapped children, LCA-preservation rejecting cherry-into-3-path embedding,
Kruskal WQO (ordered, unordered, unlabeled), excluded-tree characterization, compactness, and
Friedman's `TREE(k)` existence-uniqueness and exact values `TREE(0) = 0`, `TREE(1) = 1`,
`TREE(2) = 3`. -/
example :
    (friedmanTreeTwoWitness 0 ≠ friedmanTreeTwoWitness 1) ∧
      labTreeSize (friedmanTreeTwoWitness 0) = 1 ∧
      labTreeSize (friedmanTreeTwoWitness 1) = 2 ∧
      labTreeSize (friedmanTreeTwoWitness 2) = 1 ∧
      TreeHomeoEmbed (· = · : Fin 2 → Fin 2 → Prop)
        (.node 0 [.node 0 [], .node 1 []]) (.node 0 [.node 1 [], .node 0 []]) ∧
      ¬ PlaneTreeEmbed (· = · : Fin 2 → Fin 2 → Prop)
        (.node 0 [.node 0 [], .node 1 []]) (.node 0 [.node 1 [], .node 0 []]) ∧
      ¬ TreeHomeoEmbed (· = · : Unit → Unit → Prop)
        (.node () [.node () [], .node () []]) (.node () [.node () [.node () []]]) ∧
      WellQuasiOrdered (PlaneTreeEmbed (· ≤ · : ℕ → ℕ → Prop)) ∧
      WellQuasiOrdered (TreeHomeoEmbed (· ≤ · : ℕ → ℕ → Prop)) ∧
      WellQuasiOrdered (TreeHomeoEmbed (· = · : Unit → Unit → Prop)) ∧
      (∃ F : Finset (LabRootedTree (Fin 2)),
        IsAntichain (TreeHomeoEmbed (· = ·)) (F : Set (LabRootedTree (Fin 2))) ∧
        ∀ t : LabRootedTree (Fin 2),
          (¬ TreeHomeoEmbed (· = ·) (LabRootedTree.node (0 : Fin 2) []) t) ↔
            ∀ u ∈ F, ¬ TreeHomeoEmbed (· = ·) u t) ∧
      (∃ M : ℕ, ∀ s : Fin (M + 1) → LabRootedTree (Fin 2),
        (∀ i : Fin (M + 1), labTreeSize (s i) ≤ i.val + 1) →
        ∃ i j : Fin (M + 1), i < j ∧ PlaneTreeEmbed (· = ·) (s i) (s j)) ∧
      (∃ M : ℕ, ∀ s : Fin (M + 1) → LabRootedTree (Fin 2),
        (∀ i : Fin (M + 1), labTreeSize (s i) ≤ i.val + 1) →
        ∃ i j : Fin (M + 1), i < j ∧ TreeHomeoEmbed (· = ·) (s i) (s j)) ∧
      (∃! N : ℕ, (∃ s : Fin N → LabRootedTree (Fin 2), IsBoundedBadTreeSeq 2 s) ∧
        ∀ L : ℕ, (∃ s : Fin L → LabRootedTree (Fin 2), IsBoundedBadTreeSeq 2 s) → L ≤ N) ∧
      ((∃ s : Fin 0 → LabRootedTree (Fin 0), IsBoundedBadTreeSeq 0 s) ∧
        ∀ L : ℕ, (∃ s : Fin L → LabRootedTree (Fin 0), IsBoundedBadTreeSeq 0 s) → L ≤ 0) ∧
      ((∃ s : Fin 1 → LabRootedTree (Fin 1), IsBoundedBadTreeSeq 1 s) ∧
        ∀ L : ℕ, (∃ s : Fin L → LabRootedTree (Fin 1), IsBoundedBadTreeSeq 1 s) → L ≤ 1) ∧
      (IsBoundedBadTreeSeq 2 friedmanTreeTwoWitness ∧
        ∀ L : ℕ, (∃ s : Fin L → LabRootedTree (Fin 2), IsBoundedBadTreeSeq 2 s) → L ≤ 3) := by
  have hnat : WellQuasiOrdered (· ≤ · : ℕ → ℕ → Prop) := wellQuasiOrdered_le
  have hswap_th : TreeHomeoEmbed (· = · : Fin 2 → Fin 2 → Prop)
      (.node 0 [.node 0 [], .node 1 []]) (.node 0 [.node 1 [], .node 0 []]) := by
    rw [treeHomeoEmbed_node_iff]
    right
    refine ⟨rfl, fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩, ?_, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      change a < 2 at ha; change b < 2 at hb
      have hval : (if a = 0 then (1 : ℕ) else 0) = (if b = 0 then 1 else 0) := by
        have h := congrArg Fin.val hab
        dsimp only at h
        split_ifs at h <;> simp [*]
      exact Fin.ext (show a = b by split_ifs at hval <;> omega)
    · intro ⟨i, hi⟩
      change i < 2 at hi
      by_cases h0 : i = 0
      · subst h0
        exact TreeHomeoEmbed.matchRoot Fin.elim0 (fun j => Fin.elim0 j) rfl (fun j => Fin.elim0 j)
      · have h1 : i = 1 := by omega
        subst h1
        exact TreeHomeoEmbed.matchRoot Fin.elim0 (fun j => Fin.elim0 j) rfl (fun j => Fin.elim0 j)
  have hswap_not_pt : ¬ PlaneTreeEmbed (· = · : Fin 2 → Fin 2 → Prop)
      (.node 0 [.node 0 [], .node 1 []]) (.node 0 [.node 1 [], .node 0 []]) := by
    rw [planeTreeEmbed_node_iff]
    rintro (⟨c, hc, hsub⟩ | ⟨_, hsw⟩)
    · have hsz := hsub.toTreeHomeoEmbed.labTreeSize_le
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp at hsz
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · simp at hsz
        · cases hc''
    · obtain ⟨σ, hσ_mono, hchild⟩ := (sublistForall₂_iff_strictMono _ _ _).mp hsw
      have h0_lt := hσ_mono (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
      have h0 : (σ ⟨0, by decide⟩).val = 0 := by
        have hlt : (σ ⟨0, by decide⟩).val < (σ ⟨1, by decide⟩).val := h0_lt
        have hb : (σ ⟨1, by decide⟩).val < 2 := (σ ⟨1, by decide⟩).isLt
        omega
      have hc0 := hchild ⟨0, by decide⟩
      simp only [h0, List.getElem_cons_zero] at hc0
      cases hc0 with
      | intoChild _ hc' _ => cases hc'
      | matchRoot _ _ heq _ => exact absurd heq (by decide)
  have hcherry_not_path : ¬ TreeHomeoEmbed (· = · : Unit → Unit → Prop)
      (.node () [.node () [], .node () []]) (.node () [.node () [.node () []]]) := by
    intro h
    cases h with
    | intoChild c hc hsub =>
      have hsz := hsub.labTreeSize_le
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp at hsz
      · cases hc'
    | matchRoot σ hσ_inj _ _ =>
      have h0 : (σ ⟨0, by decide⟩).val = 0 := by
        have hb : (σ ⟨0, by decide⟩).val < 1 := (σ ⟨0, by decide⟩).isLt; omega
      have h1 : (σ ⟨1, by decide⟩).val = 0 := by
        have hb : (σ ⟨1, by decide⟩).val < 1 := (σ ⟨1, by decide⟩).isLt; omega
      exact absurd (congrArg Fin.val (hσ_inj (Fin.ext (h0.trans h1.symm)))) (by decide)
  have htree_closed : IsHomeoClosedTreeSet
      {t : LabRootedTree (Fin 2) |
        ¬ TreeHomeoEmbed (· = ·) (LabRootedTree.node (0 : Fin 2) []) t} :=
    fun t₁ t₂ ht₂ h12 h01 => ht₂ (isPreorder_treeHomeoEmbed.trans _ t₁ t₂ h01 h12)
  exact ⟨by decide,
    by simp [friedmanTreeTwoWitness], by simp [friedmanTreeTwoWitness],
    by simp [friedmanTreeTwoWitness], hswap_th, hswap_not_pt, hcherry_not_path,
    (wellQuasiOrdered_planeTreeEmbed_iff _).mp hnat,
    (wellQuasiOrdered_treeHomeoEmbed_iff _).mp hnat,
    wellQuasiOrdered_unlabeled_treeHomeoEmbed,
    (kruskal_excluded_tree_iff 2 _).mp htree_closed,
    kruskal_compactness_bounded_size 2 (fun i => i + 1),
    friedman_tree_finite 2,
    friedman_tree_existsUnique_max 2,
    friedman_tree_zero, friedman_tree_one, friedman_tree_two⟩

/-! ### 2. Axiom audit (`51 / 51` public declarations) -/

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.IsUpwardClosedSet'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsUpwardClosedSet

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.HasFiniteUpperBases' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasFiniteUpperBases

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.infinite_ramsey_pairs' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms infinite_ramsey_pairs

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_iff_finiteUpperBases'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_iff_finiteUpperBases

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.exists_antichain_upper_basis'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_antichain_upper_basis

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_sumQuasiLe'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_sumQuasiLe

/-- info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.RadoPair' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RadoPair

/-- info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.radoLe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms radoLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.isPreorder_radoLe' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPreorder_radoLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.radoLe_antisymm' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radoLe_antisymm

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_radoLe'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_radoLe

/-- info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.SetHoareLe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SetHoareLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.FinsetHoareLe' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FinsetHoareLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.FinsetSmythLe' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FinsetSmythLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.not_wellQuasiOrdered_setHoareLe_radoLe'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_wellQuasiOrdered_setHoareLe_radoLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.not_wellQuasiOrdered_finsetSmythLe_radoLe'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_wellQuasiOrdered_finsetSmythLe_radoLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.sublistForall₂_iff_strictMono'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sublistForall₂_iff_strictMono

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_sublistForall₂_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_sublistForall₂_iff

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_finsetHoareLe'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_finsetHoareLe

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.IsSubwordClosedLang'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSubwordClosedLang

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.haines_excluded_subword_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms haines_excluded_subword_iff

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.InjListEmbed' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InjListEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.sublistForall₂_toInjListEmbed'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sublistForall₂_toInjListEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.isPreorder_injListEmbed'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPreorder_injListEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_injListEmbed_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_injListEmbed_iff

/-- info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.LabRootedTree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LabRootedTree

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.labTreeSize' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms labTreeSize

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.labTreeSize_node' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms labTreeSize_node

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.labTreeSize_pos' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms labTreeSize_pos

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.instDecidableEqLabRootedTree'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableEqLabRootedTree

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.PlaneTreeEmbed' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PlaneTreeEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.TreeHomeoEmbed' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TreeHomeoEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.PlaneTreeEmbed.toTreeHomeoEmbed'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PlaneTreeEmbed.toTreeHomeoEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.TreeHomeoEmbed.labTreeSize_le'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TreeHomeoEmbed.labTreeSize_le

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.isPreorder_planeTreeEmbed'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPreorder_planeTreeEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.isPreorder_treeHomeoEmbed'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPreorder_treeHomeoEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.planeTreeEmbed_node_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms planeTreeEmbed_node_iff

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.treeHomeoEmbed_node_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms treeHomeoEmbed_node_iff

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_planeTreeEmbed_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_planeTreeEmbed_iff

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_treeHomeoEmbed_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_treeHomeoEmbed_iff

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_unlabeled_treeHomeoEmbed'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellQuasiOrdered_unlabeled_treeHomeoEmbed

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.IsHomeoClosedTreeSet' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsHomeoClosedTreeSet

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.kruskal_excluded_tree_iff'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kruskal_excluded_tree_iff

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.IsBoundedBadTreeSeq' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBoundedBadTreeSeq

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.kruskal_compactness_bounded_size'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kruskal_compactness_bounded_size

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.friedman_tree_finite' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms friedman_tree_finite

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.friedman_tree_existsUnique_max'
depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms friedman_tree_existsUnique_max

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.friedman_tree_zero' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms friedman_tree_zero

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.friedman_tree_one' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms friedman_tree_one

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.friedmanTreeTwoWitness'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms friedmanTreeTwoWitness

/--
info: 'Cslib.Order.WellQuasiOrdersAndKruskalTree.friedman_tree_two' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms friedman_tree_two

end Cslib.Order.WellQuasiOrdersAndKruskalTree.Tests
