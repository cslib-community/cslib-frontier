/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.TreeKEval
public import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.Frege.PHPSwitching
import Mathlib.Tactic.Ring

/-!
# Exponential lower bounds for bounded-depth Frege proofs of the pigeonhole principle

This module proves the stretched-exponential lower bound
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)` for bounded-depth propositional proofs of the pigeonhole
principle `PHP^{n+1}_n` [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996], for both:

1. **Canonical Hilbert–Frege proofs (`Cslib.Logic.PL.Frege.IsProof`)** of bounded alternation depth
   (`Cslib.Logic.PL.Frege.Formula.altDepth φ ≤ d`) refuting
   `(CNF.pigeonhole (n + 1) n).map Clause.toFormula`, lower-bounding the total symbol size
   `Cslib.Logic.PL.Frege.proofSize L`
   (`Cslib.Logic.PL.Frege.two_pow_le_proofSize_of_pigeonhole_refutation` and
   `Cslib.Logic.PL.Frege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`).
2. **Unbounded-fan-in De Morgan `AC⁰`-Frege proofs (`Cslib.Logic.PL.PHP.DMFrege.IsProof`)**
   refuting `(CNF.pigeonhole (n + 1) n).map DMFormula.ofClause`
   (`Cslib.Logic.PL.PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
   `Cslib.Logic.PL.PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`).

The proof instantiates the shared `Frege.TreeSystem` / `Frege.TreeKEval` engine
(`CslibFrontier/Logics/Propositional/Frege/TreeKEval.lean`) with `PartialMatching` /
`MatchingTree`, constructs a `k`-evaluation bottom-up across alternation levels `0, 1, ..., d`
using the Pigeonhole Switching Lemma (`Cslib.Logic.PL.PHP.exists_extension_canonTree_height_lt`),
and verifies `TreeSystem.IsValid` for all `PHP^{n+1}_n` clauses.

## Main results

* `Cslib.Logic.PL.PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `Cslib.Logic.PL.PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`:
  stretched-exponential and superpolynomial lower bounds for unbounded-fan-in `AC⁰`-Frege
  refutations of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.Frege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `Cslib.Logic.PL.Frege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`:
  stretched-exponential and superpolynomial lower bounds on `Frege.proofSize` for bounded-depth
  canonical `Frege.IsProof` refutations of `PHP^{n+1}_n`.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

open Finset Cslib.Logic.PL.Frege

/-! ### `PHP` `TreeSystem` instance -/

private def phpTreeSystem (n : ℕ) :
    TreeSystem (PartialMatching (bipartiteGraph (n + 1) n))
      (MatchingTree (Fin (n + 1) ⊕ₗ Fin n)) where
  extendsRel := PartialMatching.Extends
  extends_refl := PartialMatching.Extends.refl
  extends_trans := PartialMatching.Extends.trans
  freeCount := fun ρ => ρ.freeRight.card
  height := MatchingTree.height
  neg := MatchingTree.neg
  leaf := MatchingTree.leaf
  leaves := MatchingTree.leaves
  height_leaf := MatchingTree.height_leaf
  height_neg := MatchingTree.height_neg
  neg_neg := MatchingTree.neg_neg
  leaves_leaf := MatchingTree.leaves_leaf
  leaves_neg := MatchingTree.leaves_neg
  extends_and_free_sub_le := fun {ρ π T _} hmem => by
    obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hmem
    have h1 := ρ.card_freeRight_add_size
    have h2 := π.card_freeRight_add_size
    exact ⟨hExt, by omega⟩
  exists_mem_leaves_of_height_le := fun {ρ _} hht => by
    have h1 := ρ.card_freeRight_add_size
    exact MatchingTree.exists_mem_leaves_of_height_le (N := n) (by omega)
      fun _ hsz v _ => PartialMatching.exists_free_adj_bipartite (Nat.le_succ n) hsz v
  leaves_of_extends_mem_leaves := MatchingTree.leaves_of_extends_mem_leaves
  exists_mem_leaves_of_mem_leaves_of_extends :=
    MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends

/-! ### Bottom-up `PHP` `k`-evaluation construction and clause validity -/

private def HasLitTrees {n : ℕ}
    (tree : DMFormula (Fin (n + 1) × Fin n) → MatchingTree (Fin (n + 1) ⊕ₗ Fin n)) : Prop :=
  ∀ i j₀, tree (.lit (i, j₀) true) =
    .queryVertex (toLex (Sum.inl i)) fun v => .leaf (decide (v = toLex (Sum.inr j₀)))

private def baseTree (n : ℕ) :
    DMFormula (Fin (n + 1) × Fin n) → MatchingTree (Fin (n + 1) ⊕ₗ Fin n)
  | .lit (i, j₀) true =>
    .queryVertex (toLex (Sum.inl i)) fun v => .leaf (decide (v = toLex (Sum.inr j₀)))
  | .lit (i, j₀) false =>
    (MatchingTree.queryVertex (toLex (Sum.inl i)) fun v =>
      .leaf (decide (v = toLex (Sum.inr j₀)))).neg
  | .or _ => .leaf false
  | .and _ => .leaf true

private theorem baseTree_neg (n : ℕ) (f : DMFormula (Fin (n + 1) × Fin n)) :
    baseTree n f.neg = (baseTree n f).neg := by
  cases f with
  | lit v pos =>
    rcases v with ⟨i, j₀⟩
    cases pos
    · rw [DMFormula.neg_lit, Bool.not_false, baseTree, baseTree, MatchingTree.neg_neg]
    · rw [DMFormula.neg_lit]
      rfl
  | or fs =>
    rw [DMFormula.neg_or]
    rfl
  | and fs =>
    rw [DMFormula.neg_and]
    rfl

private theorem height_baseTree_lit (n : ℕ) (i : Fin (n + 1)) (j₀ : Fin n) (pos : Bool) :
    (baseTree n (.lit (i, j₀) pos)).height = 1 := by
  cases pos <;> simp [baseTree]

private def mkBaseKEval (n s : ℕ) (hs : 1 ≤ s)
    (𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))) :
    TreeKEval (phpTreeSystem n) s 𝒮 0 where
  ρ := PartialMatching.empty
  tree := baseTree n
  heightLt := fun f _ _ => by
    cases f with
    | lit v pos =>
      rcases v with ⟨i, j₀⟩
      change (baseTree n (.lit (i, j₀) pos)).height < 2 * s
      rw [height_baseTree_lit]
      omega
    | or fs | and fs => simp [phpTreeSystem, baseTree]; omega
  treeNeg := baseTree_neg n
  treeOrNil := rfl
  evalOrIff := fun f _ hdep fs hf τ _ b hleaf => by
    subst hf
    cases fs with
    | nil =>
      simp only [phpTreeSystem, baseTree, MatchingTree.leaves_leaf, List.singleton_inj,
        Prod.mk.injEq, true_and] at hleaf
      subst hleaf
      simp
    | cons _ _ =>
      rw [DMFormula.depth_or_cons] at hdep
      omega

/-- Advance a `PHP` `k`-evaluation by one alternation level using the Pigeonhole Switching Lemma. -/
private theorem stepKEval {n s j k : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) (hlit : HasLitTrees E.tree)
    (hholes : stageBound 64 s (k + 1) ≤ E.ρ.freeRight.card) :
    ∃ E' : TreeKEval (phpTreeSystem n) s 𝒮 (j + 1),
      stageBound 64 s k ≤ E'.ρ.freeRight.card ∧ HasLitTrees E'.tree := by
  set ℓ := stageBound 64 s k
  set Sstage := 𝒮.filter fun f => f.IsNonemptyOr ∧ f.depth = j + 1
  set ℱ := Sstage.image fun f => E.dnfOf PartialMatching.diff f.orChildren
  have hℱcard : ℱ.card < 2 ^ s :=
    Finset.card_image_le.trans_lt <| (Finset.card_le_card fun f hf =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩).trans_lt
      hcard
  have hℱwidth : ∀ F ∈ ℱ, ∀ δ ∈ F, δ.size ≤ 2 * s := by
    intro F hF δ hδ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hfS, hor, _⟩ := Finset.mem_filter.mp hf
    cases f with
    | lit _ _ | and _ => simp [DMFormula.IsNonemptyOr] at hor
    | or fs =>
      dsimp only [DMFormula.orChildren] at hδ
      obtain ⟨g, hg, π, hleaf, rfl⟩ := (E.mem_dnfOf_iff PartialMatching.diff).mp hδ
      have hgdep : g.depth ≤ j := by
        have := DMFormula.depth_lt_of_mem_or hg
        omega
      have hht : (E.tree g).height < 2 * s := E.heightLt g (hchild fs hfS g hg) hgdep
      obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
      rw [PartialMatching.size_diff hExt]
      omega
  have hℓ32 : 32 * s ≤ ℓ := thirtytwo_mul_le_stageBound (by omega) s k hs
  have hparam : 32 * (2 * s) * ℓ ^ 4 ≤ E.ρ.freeRight.card := by
    have : 32 * (2 * s) * ℓ ^ 4 = stageBound 64 s (k + 1) := by
      unfold stageBound
      ring
    omega
  have hℓle : ℓ ≤ E.ρ.freeRight.card := by
    have h1 : 1 ≤ ℓ ^ 3 := Nat.pow_pos (by omega)
    have h2 : ℓ ≤ 64 * s * (ℓ * ℓ ^ 3) :=
      (Nat.le_mul_of_pos_left ℓ (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right ℓ h1))
    have h3 : 64 * s * (ℓ * ℓ ^ 3) = stageBound 64 s (k + 1) := by
      unfold stageBound
      ring
    omega
  obtain ⟨ρ', hρ'mem, hgood⟩ :=
    exists_extension_canonTree_height_lt hℱwidth hℱcard hℓle hparam
  obtain ⟨hρ'Ext, hρ'Sz⟩ := PartialMatching.mem_extensions_iff.mp hρ'mem
  have hρ'Free : ℓ ≤ ρ'.freeRight.card := by
    have := ρ'.card_freeRight_add_size
    omega
  let E' := E.step hneg hρ'Ext (fun fs => canonTree (E.dnfOf PartialMatching.diff fs) ρ')
    (fun f hfS hor hdep =>
      hgood _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfS, hor, hdep⟩, rfl⟩))
    (fun fs τ hτρ' b hleaf => E.evalOrIff_of_dnfTree (consistent := PartialMatching.Consistent)
      hρ'Ext hτρ' hleaf (fun h => (canonTree_leaf_true_iff h).mp rfl)
      (fun h => (canonTree_leaf_false_iff h).mp rfl)
      (fun h1 h2 h3 => PartialMatching.extends_of_extends_diff h1 h2 h3)
      (fun h1 h2 => PartialMatching.Consistent.of_extends h1
        (PartialMatching.extends_diff_of_extends h2)))
  refine ⟨E', (TreeKEval.step_ρ ..).symm ▸ hρ'Free, fun i j₀ => ?_⟩
  rw [show E'.tree = E.stepTree _ from TreeKEval.step_tree ..]
  simp only [TreeKEval.stepTree, DMFormula.depth_lit, Nat.zero_ne_add_one, ↓reduceIte]
  exact hlit i j₀

/-- Existence of a full depth-`d` `PHP` `TreeKEval` leaving `≥ 32 * s` free holes. -/
private theorem exists_kEval {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : stageBound 64 s d ≤ n) :
    ∃ E : TreeKEval (phpTreeSystem n) s 𝒮 d,
      32 * s ≤ E.ρ.freeRight.card ∧ HasLitTrees E.tree := by
  have haux : ∀ j ≤ d, ∃ E : TreeKEval (phpTreeSystem n) s 𝒮 j,
      stageBound 64 s (d - j) ≤ E.ρ.freeRight.card ∧ HasLitTrees E.tree := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨mkBaseKEval n s hs 𝒮, ?_, fun _ _ => rfl⟩
      simpa [mkBaseKEval] using hn
    | succ j ih =>
      obtain ⟨E, hEholes, hlit⟩ := ih (by omega)
      rw [show d - j = (d - (j + 1)) + 1 by omega] at hEholes
      exact stepKEval hs hneg hchild hcard E hlit hEholes
  obtain ⟨E, hE, hlit⟩ := haux d le_rfl
  rw [Nat.sub_self] at hE
  exact ⟨E, hE, hlit⟩

private theorem leaves_lit_eq_true {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 d) (hlit : HasLitTrees E.tree)
    {τ : PartialMatching (bipartiteGraph (n + 1) n)} {i : Fin (n + 1)} {j₀ j' : Fin n}
    {pos : Bool}
    (h : τ.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j')))
    (hpos : decide (j' = j₀) = pos) :
    MatchingTree.leaves τ (E.tree (.lit (i, j₀) pos)) = [(τ, true)] := by
  cases pos
  · have hneg : DMFormula.lit (i, j₀) false = (DMFormula.lit (i, j₀) true).neg :=
      (DMFormula.neg_lit _ true).symm
    rw [hneg, E.treeNeg]
    change MatchingTree.leaves τ (E.tree (.lit (i, j₀) true)).neg = [(τ, true)]
    rw [MatchingTree.leaves_neg, hlit, MatchingTree.leaves_queryVertex_matched h]
    simp [hpos]
  · rw [hlit, MatchingTree.leaves_queryVertex_matched h]
    simp [hpos]

private theorem exists_extends_toFun_notMem {n : ℕ}
    {π : PartialMatching (bipartiteGraph (n + 1) n)}
    (i : Fin (n + 1)) (bad : Finset (Fin n)) (hcard : bad.card < π.freeRight.card)
    (hnot : ∀ j ∈ bad, π.toFun (toLex (Sum.inl i)) ≠ some (toLex (Sum.inr j))) :
    ∃ (π' : PartialMatching (bipartiteGraph (n + 1) n)) (j' : Fin n),
      π'.Extends π ∧ π'.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j')) ∧ j' ∉ bad := by
  cases hi : π.toFun (toLex (Sum.inl i)) with
  | some v =>
    obtain ⟨j', rfl⟩ := bipartiteGraph_adj_inl_iff.mp (π.adj hi)
    exact ⟨π, j', .refl π, hi, fun hm => hnot j' hm hi⟩
  | none =>
    obtain ⟨j', hj'⟩ : (π.freeRight \ bad).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hsub => (Finset.card_le_card hsub).not_gt hcard
    rw [Finset.mem_sdiff] at hj'
    have hj'free := PartialMatching.mem_freeRight_iff.mp hj'.1
    have hadj := bipartiteGraph_adj_inl_inr i j'
    exact ⟨π.insertEdge _ _ hadj hi hj'free, j',
      PartialMatching.extends_insertEdge hadj hi hj'free,
      PartialMatching.insertEdge_toFun_left π hadj hi hj'free, hj'.2⟩

private theorem isValid_of_exists_lit {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeRight.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (hstep : ∀ π : PartialMatching (bipartiteGraph (n + 1) n), 2 ≤ π.freeRight.card →
      ∃ (π' : PartialMatching (bipartiteGraph (n + 1) n)) (i : Fin (n + 1)) (j₀ j' : Fin n)
        (pos : Bool),
        π'.Extends π ∧ π'.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j')) ∧
        decide (j' = j₀) = pos ∧ DMFormula.lit (i, j₀) pos ∈ f.disjuncts) :
    (phpTreeSystem n).IsValid E.ρ (E.tree f) := by
  intro π b hleaf
  obtain ⟨hπExt, hπfreeSub⟩ := (phpTreeSystem n).extends_and_free_sub_le hleaf
  have hht : (E.tree f).height < 2 * s := E.heightLt f hfS hfdep
  obtain ⟨π', i, j₀, j', pos, hExt', hij', hpos, hdisj⟩ :=
    hstep π (by dsimp [phpTreeSystem] at hπfreeSub; omega)
  have hdet := MatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
  exact (E.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
    ⟨.lit (i, j₀) pos, hdisj, leaves_lit_eq_true E hlit hij' hpos⟩

private theorem isValid_pigeonClause {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeRight.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (i : Fin (n + 1)) (hdisj : ∀ j : Fin n, DMFormula.lit (i, j) true ∈ f.disjuncts) :
    (phpTreeSystem n).IsValid E.ρ (E.tree f) :=
  isValid_of_exists_lit E hlit hholes hfS hfdep fun π hfree => by
    obtain ⟨π', j, hExt', hij, -⟩ :=
      exists_extends_toFun_notMem (π := π) i ∅ (by rw [Finset.card_empty]; omega) (by simp)
    exact ⟨π', i, j, j, true, hExt', hij, decide_eq_true rfl, hdisj j⟩

private theorem isValid_holeClause {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeRight.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {i i' : Fin (n + 1)} {j : Fin n} (hne : i ≠ i')
    (hdisj₁ : DMFormula.lit (i, j) false ∈ f.disjuncts)
    (hdisj₂ : DMFormula.lit (i', j) false ∈ f.disjuncts) :
    (phpTreeSystem n).IsValid E.ρ (E.tree f) :=
  isValid_of_exists_lit E hlit hholes hfS hfdep fun π hfree => by
    have hcard : ({j} : Finset (Fin n)).card < π.freeRight.card := by
      rw [Finset.card_singleton]
      omega
    by_cases hi : π.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))
    · obtain ⟨π', j', hExt', hij', hj'⟩ := exists_extends_toFun_notMem i' {j} hcard
        (fun _ hm h' => hne (Sum.inl.inj (toLex.injective
          (π.inj hi ((Finset.mem_singleton.mp hm) ▸ h')))))
      exact ⟨π', i', j, j', false, hExt', hij',
        decide_eq_false (Finset.notMem_singleton.mp hj'), hdisj₂⟩
    · obtain ⟨π', j', hExt', hij', hj'⟩ := exists_extends_toFun_notMem i {j} hcard
        (fun _ hm => (Finset.mem_singleton.mp hm) ▸ hi)
      exact ⟨π', i, j, j', false, hExt', hij',
        decide_eq_false (Finset.notMem_singleton.mp hj'), hdisj₁⟩

/-! ### Unbounded-fan-in De Morgan `AC⁰`-Frege (`DMFrege`) lower bound -/

namespace DMFrege

/-- **Stretched-exponential lower bound for unbounded-fan-in De Morgan `AC⁰`-Frege refutations of
`PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
every depth-`d` `AC⁰`-Frege refutation `L` of `(CNF.pigeonhole (n + 1) n).map DMFormula.ofClause`
has total symbol size at least `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)`. -/
theorem two_pow_le_proofSize_of_pigeonhole_refutation {n d : ℕ}
    {L : List (DMFormula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L)
    (href : .or [] ∈ L) (hdepth : ∀ f ∈ L, f.depth ≤ d) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ proofSize L :=
  two_pow_floor_div_le_of_stageBound (C := 64) (by omega)
    ((DMFormula.subSize_pos (.or [])).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (f := DMFormula.subSize) href)))
    fun _ hs1 hholes =>
      two_pow_le_dmProofSize_of_treeKEval (S := phpTreeSystem n) hproof href hdepth
        fun _ hnegS hchildS hdepS hcardS => by
          obtain ⟨E, hEholes, hlit⟩ := exists_kEval hs1 hnegS hchildS hcardS hholes
          refine ⟨E, hEholes, fun γ hγ hγS => ?_⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
          rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
          · exact isValid_pigeonClause E hlit hEholes hγS (hdepS _ hγS) i fun j =>
              List.mem_map.mpr
                ⟨((i, j), true), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩
          · exact isValid_holeClause E hlit hEholes hγS (hdepS _ hγS) hii'.ne
              (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **Superpolynomial lower bound for bounded-depth `AC⁰`-Frege refutations of `PHP^{n+1}_n`**
[Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
for every fixed depth `d` and polynomial degree `c`, eventually every depth-`d` `AC⁰`-Frege
refutation of `PHP^{n+1}_n` has symbol size strictly greater than `n ^ c`. -/
theorem exists_forall_pow_lt_proofSize_of_pigeonhole_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (Fin (n + 1) × Fin n)),
      IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, -, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 64) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le (two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth)⟩

end DMFrege

end Cslib.Logic.PL.PHP

/-! ### Canonical `Cslib.Logic.PL.Frege` lower bound for `PHP^{n+1}_n` -/

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL.PHP

/-- **Stretched-exponential lower bound for canonical bounded-alternation-depth `Frege`
refutations of `PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
every `Frege.IsProof` refutation `L` of `(CNF.pigeonhole (n + 1) n).map Clause.toFormula` whose
lines all have alternation depth at most `d` has total symbol size
`proofSize L ≥ 2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)`. -/
theorem two_pow_le_proofSize_of_pigeonhole_refutation {n d : ℕ}
    {L : List (Formula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ proofSize L :=
  two_pow_floor_div_le_of_stageBound (C := 64) (by omega)
    (by
      have h1 : 1 ≤ (⊥ : Formula (Fin (n + 1) × Fin n)).size := by
        simp [Proposition.size]
      exact h1.trans (List.le_sum_of_mem (List.mem_map_of_mem (f := Proposition.size) href)))
    fun _ hs1 hholes =>
      two_pow_le_fregeProofSize_of_treeKEval (S := phpTreeSystem n) hproof href hdepth
        fun _ hnegS hchildS hdepS hcardS => by
          obtain ⟨E, hEholes, hlit⟩ := exists_kEval hs1 hnegS hchildS hcardS hholes
          refine ⟨E, hEholes, fun γ hγ hdmS => ?_⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
          rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
          · refine isValid_pigeonClause E hlit hEholes hdmS (hdepS _ hdmS) i fun j => ?_
            rw [Formula.disjuncts_toDM_clause]
            exact List.mem_map.mpr ⟨((i, j), true),
              List.mem_dedup.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), rfl⟩
          · refine isValid_holeClause E hlit (j := j) hEholes hdmS (hdepS _ hdmS) hii'.ne ?_ ?_
            · rw [Formula.disjuncts_toDM_clause]
              exact List.mem_map.mpr
                ⟨((i, j), false), List.mem_dedup.mpr (by simp [CNF.holeClause]), rfl⟩
            · rw [Formula.disjuncts_toDM_clause]
              exact List.mem_map.mpr
                ⟨((i', j), false), List.mem_dedup.mpr (by simp [CNF.holeClause]), rfl⟩

/-- **Superpolynomial lower bound for bounded-alternation-depth canonical `Frege` refutations of
`PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
for every fixed alternation depth `d` and polynomial degree `c`, eventually every depth-`d` Frege
refutation of `PHP^{n+1}_n` has symbol size strictly greater than `n ^ c`. -/
theorem exists_forall_pow_lt_proofSize_of_pigeonhole_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (Fin (n + 1) × Fin n)),
      IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Formula.altDepth φ ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, -, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 64) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le (two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth)⟩

end Cslib.Logic.PL.Frege
