/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.Frege.PHPSwitching
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Count₂` switching lemma and bounded-depth `DMFrege` / `Frege` lower bounds

This module proves the Ajtai (1990) / Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (1994/1996)
switching lemma on the complete graph `K_{2n+1}` and derives the stretched-exponential
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256)` lower bounds for depth-`d` `DMFrege` and Hilbert `Frege`
refutations of `Count₂(2n + 1)` [Ajtai1990], [BeameEtAl1996].

## Main definitions

* `Cslib.Logic.PL.CountTwo.DMFrege.countTwoHypotheses`: unbounded-fan-in De Morgan `Count₂`
  clauses.

## Main results

* `Cslib.Logic.PL.CountTwo.exists_extension_canonTree_height_lt`: Ajtai / BIKPP `Count₂`
  Switching Lemma on `PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))`.
* `Cslib.Logic.PL.CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation` and
  `Cslib.Logic.PL.Frege.two_pow_le_symbolSize_of_countTwo_refutation`: unconditional
  `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256)` lower bounds for bounded-depth `DMFrege` and Hilbert
  `Frege` refutations of `Count₂(2n + 1)`.
-/

public section

namespace Cslib.Logic.PL.CountTwo

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP

/-! ### Part 1: Complete-graph `K_{2n+1}` instantiation and `Count₂` Switching Lemma -/

private theorem card_free_and_size_le {n : ℕ}
    (ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))) :
    ρ.free.card = 2 * (n - ρ.size) + 1 ∧ ρ.size ≤ n := by
  have h := ρ.card_free_add_two_mul_size
  rw [Fintype.card_fin] at h
  omega

private theorem exists_free_ne {n : ℕ}
    {ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    (hsz : ρ.size < n) (v : Fin (2 * n + 1)) :
    ∃ u, (⊤ : SimpleGraph (Fin (2 * n + 1))).Adj v u ∧ ρ.toFun u = none := by
  have hcard := (card_free_and_size_le ρ).1
  have h1 := Finset.pred_card_le_card_erase (s := ρ.free) (a := v)
  have hpos : 0 < (ρ.free.erase v).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
  exact ⟨u, hne.symm, PartialMatching.mem_free_iff.mp hmem⟩

private theorem card_freeNeighbors_top_le {n ℓ : ℕ}
    {ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    (hfree : ρ.free.card = 2 * ℓ + 1) {v : Fin (2 * n + 1)} (hv : ρ.toFun v = none) :
    (ρ.freeNeighbors v).card ≤ 2 * ℓ := by
  have hsub : ρ.freeNeighbors v ⊆ ρ.free.erase v := fun u hu => by
    obtain ⟨hadj, hnone⟩ := PartialMatching.mem_freeNeighbors_iff.mp hu
    exact Finset.mem_erase.mpr ⟨hadj.ne', PartialMatching.mem_free_iff.mpr hnone⟩
  simpa [Finset.card_erase_of_mem (PartialMatching.mem_free_iff.mpr hv), hfree] using
    Finset.card_le_card hsub

private theorem card_freeEdges_top {n ℓ : ℕ}
    {ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    (hfree : ρ.free.card = 2 * ℓ + 1) :
    ρ.freeEdges.card = ℓ * (2 * ℓ + 1) := by
  have hsplit : ρ.free.offDiag = ρ.freeEdges ∪ ρ.freeEdges.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [mem_offDiag, mem_union, mem_image, Prod.exists, Prod.swap_prod_mk,
      PartialMatching.mem_free_iff, PartialMatching.mem_freeEdges_iff, SimpleGraph.top_adj]
    grind
  have hdisj : Disjoint ρ.freeEdges (ρ.freeEdges.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h₁ h₂
    simp only [mem_image, Prod.exists, Prod.swap_prod_mk,
      PartialMatching.mem_freeEdges_iff] at h₁ h₂
    grind
  have hcard := congrArg Finset.card hsplit
  rw [Finset.offDiag_card, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective, hfree] at hcard
  have hmul : 2 * (ℓ * (2 * ℓ + 1)) + (2 * ℓ + 1) = (2 * ℓ + 1) * (2 * ℓ + 1) := by ring
  omega

/-- **Ajtai / BIKPP `Count₂` Switching Lemma**: for a family `ℱ` of `< 2 ^ s` disjunctions of
partial matchings of size `≤ r` on the complete graph `K_{2n+1}`, when `ℓ ≤ n - ρ₀.size` and
`128 * r * ℓ ^ 4 ≤ n - ρ₀.size`, there exists `ρ ∈ ρ₀.extensions n ℓ` collapsing every
`canonTree F ρ` to height `< 2 * s`. -/
theorem exists_extension_canonTree_height_lt {n : ℕ}
    {ρ₀ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))} {ℓ s r : ℕ}
    {ℱ : Finset (List (PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))))}
    (hℱwidth : ∀ F ∈ ℱ, ∀ π ∈ F, π.size ≤ r) (hℱcard : ℱ.card < 2 ^ s)
    (hℓ : ℓ ≤ n - ρ₀.size) (hparam : 128 * r * ℓ ^ 4 ≤ n - ρ₀.size) :
    ∃ ρ ∈ ρ₀.extensions n ℓ, ∀ F ∈ ℱ, (canonTree F ρ).height < 2 * s := by
  have hρ₀le : ρ₀.size ≤ n := (card_free_and_size_le ρ₀).2
  have hℓn : ℓ ≤ n := by omega
  have hne : (ρ₀.extensionsOfSize (n - ℓ)).Nonempty :=
    PartialMatching.extensionsOfSize_nonempty (by omega) fun τ hτ => by
      have hτfree := (card_free_and_size_le τ).1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < τ.free.card by omega)
      obtain ⟨v, hadj, hv⟩ := exists_free_ne (by omega : τ.size < n) u
      exact ⟨u, v, hadj, PartialMatching.mem_free_iff.mp hu, hv⟩
  have hfreeOf : ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ρ.free.card = 2 * ℓ + 1 := fun ρ hρ => by
    have hsz := (PartialMatching.mem_extensionsOfSize_iff.mp hρ).2
    have hf := (card_free_and_size_le ρ).1
    omega
  have hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ 2 * ℓ ∧ (ρ.freeNeighbors e.2).card ≤ 2 * ℓ := fun ρ hρ e he => by
    obtain ⟨-, -, hu, hv⟩ := PartialMatching.mem_freeEdges_iff.mp he
    exact ⟨card_freeNeighbors_top_le (hfreeOf ρ hρ) hu,
      card_freeNeighbors_top_le (hfreeOf ρ hρ) hv⟩
  have hM : ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ρ.freeEdges.card ≤ ℓ * (2 * ℓ + 1) :=
    fun ρ hρ => (card_freeEdges_top (hfreeOf ρ hρ)).le
  have hbound : 4 * r * (2 * ℓ) * (2 * ℓ) * (ℓ * (2 * ℓ + 1)) ≤ n - ℓ - ρ₀.size + 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
    · simp
    have h64 : 4 * r * (2 * ℓ) * (2 * ℓ) * (ℓ * (2 * ℓ + 1)) ≤ 64 * r * ℓ ^ 4 := by
      have h4 : 2 * ℓ + 1 ≤ 4 * ℓ := by omega
      calc 4 * r * (2 * ℓ) * (2 * ℓ) * (ℓ * (2 * ℓ + 1))
          = 16 * r * ℓ ^ 3 * (2 * ℓ + 1) := by ring
        _ ≤ 16 * r * ℓ ^ 3 * (4 * ℓ) := Nat.mul_le_mul_left _ h4
        _ = 64 * r * ℓ ^ 4 := by ring
    have hℓ64 : ℓ ≤ 64 * r * ℓ ^ 4 :=
      (le_self_pow₀ hℓ1 (by decide)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have h128 : 128 * r * ℓ ^ 4 = 2 * (64 * r * ℓ ^ 4) := by ring
    omega
  rw [ρ₀.extensions_eq_extensionsOfSize hℓn]
  exact exists_extensionOfSize_canonTree_height_lt hℱwidth hℱcard hne hdeg hM hbound

/-- Concrete `Frege.TreeSystem` instance for `Count₂(2n + 1)`. -/
private def countTwoTreeSystem (n : ℕ) :
    Frege.TreeSystem (PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1))))
      (MatchingTree (Fin (2 * n + 1))) where
  extendsRel := PartialMatching.Extends
  extends_refl := PartialMatching.Extends.refl
  extends_trans := PartialMatching.Extends.trans
  freeCount := fun ρ => n - ρ.size
  height := MatchingTree.height
  neg := MatchingTree.neg
  leaf := MatchingTree.leaf
  leaves := MatchingTree.leaves
  height_leaf := MatchingTree.height_leaf
  height_neg := MatchingTree.height_neg
  neg_neg := MatchingTree.neg_neg
  leaves_leaf := MatchingTree.leaves_leaf
  leaves_neg := MatchingTree.leaves_neg
  extends_and_free_sub_le := fun {ρ π _ _} hmem => by
    obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hmem
    have h1 := (card_free_and_size_le ρ).2
    have h2 := (card_free_and_size_le π).2
    exact ⟨hExt, by omega⟩
  exists_mem_leaves_of_height_le := fun {ρ _} hht => by
    have h1 := (card_free_and_size_le ρ).2
    exact MatchingTree.exists_mem_leaves_of_height_le (N := n) (by omega)
      fun _ hsz v _ => exists_free_ne hsz v
  leaves_of_extends_mem_leaves := MatchingTree.leaves_of_extends_mem_leaves
  exists_mem_leaves_of_mem_leaves_of_extends :=
    MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends

/-! ### Part 2: `k`-evaluation and exponential bounded-depth `DMFrege` & `Frege` lower bounds -/

section LowerBound

private structure CountTwoKEval (n s : ℕ) (𝒮 : Finset (DMFormula (CountEdge (2 * n + 1))))
    (j : ℕ) extends Frege.TreeKEval (countTwoTreeSystem n) s 𝒮 j where
  treeLitTrue : ∀ e : CountEdge (2 * n + 1),
    tree (.lit e true) = .queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))

private def baseTree (n : ℕ) :
    DMFormula (CountEdge (2 * n + 1)) → MatchingTree (Fin (2 * n + 1))
  | .lit e true => .queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))
  | .lit e false => (MatchingTree.queryVertex e.val.1 fun u =>
      .leaf (decide (u = e.val.2))).neg
  | .or _ => .leaf false
  | .and _ => .leaf true

private theorem baseTree_neg (n : ℕ) (f : DMFormula (CountEdge (2 * n + 1))) :
    baseTree n f.neg = (baseTree n f).neg := by
  cases f with
  | lit e pos => cases pos <;> simp [DMFormula.neg_lit, baseTree, MatchingTree.neg_neg]
  | or fs => simp [DMFormula.neg_or, baseTree, MatchingTree.neg]
  | and fs => simp [DMFormula.neg_and, baseTree, MatchingTree.neg]

private theorem height_baseTree_lit (n : ℕ) (e : CountEdge (2 * n + 1)) (pos : Bool) :
    (baseTree n (.lit e pos)).height = 1 := by
  cases pos <;> simp [baseTree]

private def mkBaseCountTwoKEval (n s : ℕ) (hs : 1 ≤ s)
    (𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))) : CountTwoKEval n s 𝒮 0 where
  ρ := PartialMatching.empty
  tree := baseTree n
  heightLt := fun f _ _ => by
    cases f with
    | lit e pos =>
      change (baseTree n (.lit e pos)).height < 2 * s
      rw [height_baseTree_lit]
      omega
    | or _ | and _ =>
      simp only [countTwoTreeSystem, baseTree, MatchingTree.height_leaf]
      omega
  treeNeg := baseTree_neg n
  treeOrNil := rfl
  evalOrIff := fun f _ hdep fs hf τ _ b hleaf => by
    subst hf
    cases fs with
    | nil =>
      simp only [countTwoTreeSystem, baseTree, MatchingTree.leaves_leaf,
        List.singleton_inj, Prod.mk.injEq, true_and] at hleaf
      subst hleaf
      simp
    | cons _ _ =>
      rw [DMFormula.depth_or_cons] at hdep
      omega
  treeLitTrue := fun _ => rfl

private theorem stepCountTwoKEval {n s j k : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (hs : 1 ≤ s)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : CountTwoKEval n s 𝒮 j) (hfree : Frege.stageBound 256 s (k + 1) ≤ n - E.ρ.size) :
    ∃ E' : CountTwoKEval n s 𝒮 (j + 1), Frege.stageBound 256 s k ≤ n - E'.ρ.size := by
  set ℓ := Frege.stageBound 256 s k
  set Sstage := 𝒮.filter fun f => f.IsNonemptyOr ∧ f.depth = j + 1
  set ℱ := Sstage.image fun f => E.toTreeKEval.dnfOf PartialMatching.diff f.orChildren
  have hℱcard : ℱ.card < 2 ^ s :=
    Finset.card_image_le.trans_lt
      ((Finset.card_le_card fun f hf =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩).trans_lt
        hcard)
  have hℱwidth : ∀ F ∈ ℱ, ∀ δ ∈ F, δ.size ≤ 2 * s := by
    intro F hF δ hδ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hfS, hor, hdep'⟩ := Finset.mem_filter.mp hf
    cases f with
    | lit _ _ | and _ => simp [DMFormula.IsNonemptyOr] at hor
    | or fs =>
      obtain ⟨g, hg, π, hleaf, rfl⟩ :=
        (E.toTreeKEval.mem_dnfOf_iff PartialMatching.diff).mp hδ
      have hht : (E.tree g).height < 2 * s := E.heightLt g (hchild fs hfS g hg)
        (Nat.lt_succ_iff.mp ((DMFormula.depth_lt_of_mem_or hg).trans_eq hdep'))
      obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
      rw [PartialMatching.size_diff hExt]
      omega
  have hℓ32 : 32 * s ≤ ℓ := Frege.thirtytwo_mul_le_stageBound (by omega) s k hs
  have hparam : 128 * (2 * s) * ℓ ^ 4 ≤ n - E.ρ.size :=
    (show 128 * (2 * s) * ℓ ^ 4 = Frege.stageBound 256 s (k + 1) by
      unfold Frege.stageBound
      ring).trans_le hfree
  have hℓle : ℓ ≤ n - E.ρ.size := by
    have hpow : ℓ ≤ ℓ ^ 4 := le_self_pow₀ (by omega) (by decide)
    nlinarith
  obtain ⟨ρ', hρ'mem, hgood⟩ :=
    CountTwo.exists_extension_canonTree_height_lt hℱwidth hℱcard hℓle hparam
  obtain ⟨hρ'Ext, hρ'Sz⟩ := PartialMatching.mem_extensions_iff.mp hρ'mem
  let E' := E.toTreeKEval.step hneg hρ'Ext
    (fun fs => canonTree (E.toTreeKEval.dnfOf PartialMatching.diff fs) ρ')
    (fun f hfS hor hdep =>
      hgood _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfS, hor, hdep⟩, rfl⟩))
    (fun fs τ hτρ' b hleaf => E.toTreeKEval.evalOrIff_of_dnfTree
      (consistent := PartialMatching.Consistent) hρ'Ext hτρ' hleaf
      (fun h => (canonTree_leaf_true_iff h).mp rfl)
      (fun h => (canonTree_leaf_false_iff h).mp rfl)
      (fun h1 h2 h3 => PartialMatching.extends_of_extends_diff h1 h2 h3)
      (fun h1 h2 => PartialMatching.Consistent.of_extends h1
        (PartialMatching.extends_diff_of_extends h2)))
  refine ⟨{
    toTreeKEval := E'
    treeLitTrue := fun e => by
      rw [show E'.tree = E.toTreeKEval.stepTree _ from Frege.TreeKEval.step_tree ..]
      simp only [Frege.TreeKEval.stepTree, DMFormula.depth_lit, Nat.zero_ne_add_one, ↓reduceIte]
      exact E.treeLitTrue e
  }, (show E'.ρ = ρ' from Frege.TreeKEval.step_ρ ..).symm ▸ (show ℓ ≤ n - ρ'.size by omega)⟩

private theorem exists_countTwoKEval {n d s : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (hs : 1 ≤ s)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : Frege.stageBound 256 s d ≤ n) :
    ∃ E : CountTwoKEval n s 𝒮 d, 32 * s ≤ n - E.ρ.size := by
  have haux : ∀ j, j ≤ d →
      ∃ E : CountTwoKEval n s 𝒮 j, Frege.stageBound 256 s (d - j) ≤ n - E.ρ.size := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨mkBaseCountTwoKEval n s hs 𝒮, ?_⟩
      simpa [mkBaseCountTwoKEval] using hn
    | succ j ih =>
      obtain ⟨E, hEfree⟩ := ih (by omega)
      rw [show d - j = (d - (j + 1)) + 1 by omega] at hEfree
      exact stepCountTwoKEval hs hneg hchild hcard E hEfree
  obtain ⟨E, hE⟩ := haux d le_rfl
  rw [Nat.sub_self] at hE
  exact ⟨E, hE⟩

private theorem leaves_lit_true_eq_true {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    {τ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    {u v : Fin (2 * n + 1)} (huv : u ≠ v) (h : τ.toFun u = some v) :
    MatchingTree.leaves τ (E.tree (.lit (countEdgeOfNe u v huv) true)) = [(τ, true)] := by
  rw [E.treeLitTrue]
  have he : τ.toFun (countEdgeOfNe u v huv).val.1 = some (countEdgeOfNe u v huv).val.2 := by
    unfold countEdgeOfNe
    split_ifs
    · exact h
    · exact τ.symm h
  rw [MatchingTree.leaves_queryVertex_matched he]
  simp

private theorem leaves_lit_false_eq_true {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    {τ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    {e : CountEdge (2 * n + 1)} {w : Fin (2 * n + 1)}
    (h : τ.toFun e.val.1 = some w) (hne : w ≠ e.val.2) :
    MatchingTree.leaves τ (E.tree (.lit e false)) = [(τ, true)] := by
  have hlit : DMFormula.lit e false = (DMFormula.lit e true).neg := (DMFormula.neg_lit e true).symm
  rw [hlit, E.treeNeg]
  change MatchingTree.leaves τ (E.tree (.lit e true)).neg = [(τ, true)]
  rw [MatchingTree.leaves_neg, E.treeLitTrue, MatchingTree.leaves_queryVertex_matched h]
  simp [hne]

private theorem CountTwoKEval.extends_and_free_of_mem_leaves {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ n - E.ρ.size) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {π : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))} {b : Bool}
    (hleaf : (π, b) ∈ MatchingTree.leaves E.ρ (E.tree f)) :
    π.Extends E.ρ ∧ 2 ≤ n - π.size := by
  obtain ⟨hπExt, hπsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
  have hht : (E.tree f).height < 2 * s := E.heightLt f hfS hfdep
  exact ⟨hπExt, by omega⟩

/-- Validity of `atLeastOneClause u` under any `CountTwoKEval` leaving `≥ 32 * s` free pairs. -/
private theorem isValid_atLeastOneClause {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ n - E.ρ.size) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (u : Fin (2 * n + 1))
    (hdisj : ∀ (v : Fin (2 * n + 1)) (h : u ≠ v),
      DMFormula.lit (countEdgeOfNe u v h) true ∈ f.disjuncts) :
    (countTwoTreeSystem n).IsValid E.ρ (E.tree f) := by
  intro π b hleaf
  obtain ⟨hπExt, hπfree⟩ := E.extends_and_free_of_mem_leaves hfree hs hfS hfdep hleaf
  have hstep : ∃ (π' : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1))))
      (v : Fin (2 * n + 1)) (huv : u ≠ v), π'.Extends π ∧ π'.toFun u = some v := by
    cases hu : π.toFun u with
    | some v => exact ⟨π, v, (π.adj hu).ne, .refl π, hu⟩
    | none =>
      obtain ⟨v, huv, hv'⟩ := exists_free_ne (by omega : π.size < n) u
      exact ⟨π.insertEdge u v huv hu hv', v, huv.ne,
        PartialMatching.extends_insertEdge huv hu hv',
        PartialMatching.insertEdge_toFun_left π huv hu hv'⟩
  obtain ⟨π', v, huv, hExt', huvMatch⟩ := hstep
  have hdet := MatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
  exact (E.toTreeKEval.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
    ⟨.lit (countEdgeOfNe u v huv) true, hdisj v huv, leaves_lit_true_eq_true E huv huvMatch⟩

/-- Validity of `atMostOneClause u v w` under any `CountTwoKEval` leaving `≥ 32 * s` free pairs. -/
private theorem isValid_atMostOneClause {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ n - E.ρ.size) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {u v w : Fin (2 * n + 1)} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hdisj₁ : DMFormula.lit (countEdgeOfNe u v huv) false ∈ f.disjuncts)
    (hdisj₂ : DMFormula.lit (countEdgeOfNe u w huw) false ∈ f.disjuncts) :
    (countTwoTreeSystem n).IsValid E.ρ (E.tree f) := by
  intro π b hleaf
  obtain ⟨hπExt, hπfree⟩ := E.extends_and_free_of_mem_leaves hfree hs hfS hfdep hleaf
  have hclose : ∀ {x : Fin (2 * n + 1)} (hux : u ≠ x), π.toFun u ≠ some x →
      DMFormula.lit (countEdgeOfNe u x hux) false ∈ f.disjuncts → b = true := by
    intro x hux hne hdisj
    set e := countEdgeOfNe u x hux
    have hnot : π.toFun e.val.1 ≠ some e.val.2 := fun hEq => by
      dsimp only [e, countEdgeOfNe] at hEq
      split_ifs at hEq
      · exact hne hEq
      · exact hne (π.symm hEq)
    have hkill : ∃ (π' : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1))))
        (z : Fin (2 * n + 1)), π'.Extends π ∧ π'.toFun e.val.1 = some z ∧ z ≠ e.val.2 := by
      cases he1 : π.toFun e.val.1 with
      | some z => exact ⟨π, z, .refl π, he1, fun hEq => hnot (hEq ▸ he1)⟩
      | none =>
        have hcard := (card_free_and_size_le π).1
        have h1 := Finset.pred_card_le_card_erase (s := π.free) (a := e.val.1)
        have h2 := Finset.pred_card_le_card_erase (s := π.free.erase e.val.1) (a := e.val.2)
        have hpos : 0 < ((π.free.erase e.val.1).erase e.val.2).card := by omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        obtain ⟨hz2, hz'⟩ := Finset.mem_erase.mp hz
        obtain ⟨hz1, hzFree⟩ := Finset.mem_erase.mp hz'
        have hzNone := PartialMatching.mem_free_iff.mp hzFree
        exact ⟨π.insertEdge e.val.1 z hz1.symm he1 hzNone, z,
          PartialMatching.extends_insertEdge hz1.symm he1 hzNone,
          PartialMatching.insertEdge_toFun_left π hz1.symm he1 hzNone, hz2⟩
    obtain ⟨π', z, hExt', hz, hzne⟩ := hkill
    have hdet := MatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
    exact (E.toTreeKEval.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
      ⟨.lit e false, hdisj, leaves_lit_false_eq_true E hz hzne⟩
  by_cases hmatch : π.toFun u = some v
  · exact hclose huw (fun h' => hvw (Option.some.inj (hmatch.symm.trans h'))) hdisj₂
  · exact hclose huv hmatch hdisj₁

end LowerBound

namespace DMFrege

open Cslib.Logic.PL.PHP.DMFrege

/-- Unbounded-fan-in De Morgan `Count₂(2n + 1)` hypotheses. -/
@[expose] def countTwoHypotheses (n : ℕ) : List (DMFormula (CountEdge (2 * n + 1))) :=
  (List.finRange (2 * n + 1)).map (fun u =>
    .or ((List.finRange (2 * n + 1)).filterMap fun v =>
      if h : u ≠ v then some (.lit (countEdgeOfNe u v h) true) else none)) ++
  (List.finRange (2 * n + 1)).flatMap fun u =>
    (List.finRange (2 * n + 1)).flatMap fun v =>
      (List.finRange (2 * n + 1)).filterMap fun w =>
        if h : v < w ∧ u ≠ v ∧ u ≠ w then
          let ⟨_, huv, huw⟩ := h
          some (.or [.lit (countEdgeOfNe u v huv) false, .lit (countEdgeOfNe u w huw) false])
        else none

theorem mem_countTwoHypotheses {n : ℕ} {f : DMFormula (CountEdge (2 * n + 1))} :
    f ∈ countTwoHypotheses n ↔
      (∃ u : Fin (2 * n + 1),
        f = .or ((List.finRange (2 * n + 1)).filterMap fun v =>
          if h : u ≠ v then some (.lit (countEdgeOfNe u v h) true) else none)) ∨
      (∃ (u v w : Fin (2 * n + 1)) (_ : v < w) (huv : u ≠ v) (huw : u ≠ w),
        f = .or [.lit (countEdgeOfNe u v huv) false, .lit (countEdgeOfNe u w huw) false]) := by
  rw [countTwoHypotheses, List.mem_append]
  refine or_congr (by simp [eq_comm]) ?_
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨fun ⟨u, v, w, hw⟩ => ?_, fun ⟨u, v, w, hvw, huv, huw, hf⟩ =>
    ⟨u, v, w, by simp [hvw, huv, huw, hf]⟩⟩
  split_ifs at hw with h
  exact ⟨u, v, w, h.1, h.2.1, h.2.2, (Option.some.inj hw).symm⟩

/-- **Ajtai (1990) / BIKPP (1994/1996) exponential lower bound for unbounded-fan-in De Morgan
`AC⁰`-Frege refutations of `Count₂(2n + 1)`** [Ajtai1990], [BeameEtAl1996]. -/
theorem two_pow_le_proofSize_of_countTwo_refutation {n d : ℕ}
    {L : List (DMFormula (CountEdge (2 * n + 1)))}
    (hproof : PHP.DMFrege.IsProof (countTwoHypotheses n) L) (href : .or [] ∈ L)
    (hdepth : ∀ f ∈ L, f.depth ≤ d) (hn : 256 ^ (2 * 4 ^ d) ≤ n) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 256) ≤ PHP.DMFrege.proofSize L := by
  obtain ⟨hs1, hbd⟩ := Frege.stageBound_le_of_floor (C := 256) (by omega) n d hn
  refine Frege.two_pow_le_dmProofSize_of_treeKEval (S := countTwoTreeSystem n)
    hproof href hdepth fun 𝒮 hnegS hchildS hdepS hcardS => ?_
  obtain ⟨E, hEfree⟩ := exists_countTwoKEval hs1 hnegS hchildS hcardS hbd
  refine ⟨E.toTreeKEval, hEfree, fun γ hγ hγS => ?_⟩
  rcases mem_countTwoHypotheses.mp hγ with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
  · refine isValid_atLeastOneClause E hEfree hs1 hγS (hdepS _ hγS) u fun v huv => ?_
    simp only [DMFormula.disjuncts, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨v, by simp [huv]⟩
  · exact isValid_atMostOneClause E hEfree hs1 hγS (hdepS _ hγS) huv huw hvw.ne
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Superpolynomial lower bound for unbounded-fan-in `AC⁰`-Frege refutations of `Count₂(2n + 1)`. -/
theorem exists_forall_pow_lt_proofSize_of_countTwo_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (CountEdge (2 * n + 1))),
      PHP.DMFrege.IsProof (countTwoHypotheses n) L → .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      n ^ c < PHP.DMFrege.proofSize L := by
  obtain ⟨n₀, hn₀, hdom⟩ := Frege.exists_forall_pow_lt_two_pow_floor_div (C := 256) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le
      (two_pow_le_proofSize_of_countTwo_refutation hproof href hdepth (hn₀.trans hn))⟩

end DMFrege

end Cslib.Logic.PL.CountTwo

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL Cslib.Logic.PL.PHP Cslib.Logic.PL.CountTwo

/-- **Ajtai (1990) / BIKPP (1994/1996) exponential lower bound for bounded-depth Hilbert–Frege
refutations of `Count₂(2n + 1)`** [Ajtai1990], [BeameEtAl1996]: for all `n, d` with
`256 ^ (2 * 4 ^ d) ≤ n`, every canonical `Frege.IsProof` refutation `L` with
`∀ φ ∈ L, φ.altDepth ≤ d` satisfies `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256) ≤ Frege.proofSize L`. -/
theorem two_pow_le_symbolSize_of_countTwo_refutation {n d : ℕ}
    {L : List (Formula (CountEdge (2 * n + 1)))}
    (hproof : IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hn : 256 ^ (2 * 4 ^ d) ≤ n) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 256) ≤ proofSize L := by
  obtain ⟨hs1, hbd⟩ := stageBound_le_of_floor (C := 256) (by omega) n d hn
  refine two_pow_le_fregeProofSize_of_treeKEval (S := countTwoTreeSystem n)
    hproof href hdepth fun 𝒮 hnegS hchildS hdepS hcardS => ?_
  obtain ⟨E, hEfree⟩ := exists_countTwoKEval hs1 hnegS hchildS hcardS hbd
  refine ⟨E.toTreeKEval, hEfree, fun γ hγ hdmS => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
  rcases CNF.mem_countTwo.mp hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
  · refine isValid_atLeastOneClause E hEfree hs1 hdmS (hdepS _ hdmS) u fun v huv => ?_
    rw [Formula.disjuncts_toDM_clause]
    refine List.mem_map.mpr ⟨(countEdgeOfNe u v huv, true), List.mem_dedup.mpr ?_, rfl⟩
    simp only [CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨v, by simp [huv]⟩
  · refine isValid_atMostOneClause E hEfree hs1 hdmS (hdepS _ hdmS) huv huw hvw.ne ?_ ?_
    · rw [Formula.disjuncts_toDM_clause]
      exact List.mem_map.mpr ⟨(countEdgeOfNe u v huv, false),
        List.mem_dedup.mpr (by simp [CNF.atMostOneClause]), rfl⟩
    · rw [Formula.disjuncts_toDM_clause]
      exact List.mem_map.mpr ⟨(countEdgeOfNe u w huw, false),
        List.mem_dedup.mpr (by simp [CNF.atMostOneClause]), rfl⟩

/-- Superpolynomial lower bound for canonical bounded-depth Hilbert–Frege refutations of
`Count₂(2n + 1)`. -/
theorem exists_forall_pow_lt_symbolSize_of_countTwo_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (CountEdge (2 * n + 1))),
      IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Formula.altDepth φ ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, hn₀, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 256) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le
      (two_pow_le_symbolSize_of_countTwo_refutation hproof href hdepth (hn₀.trans hn))⟩

end Cslib.Logic.PL.Frege
