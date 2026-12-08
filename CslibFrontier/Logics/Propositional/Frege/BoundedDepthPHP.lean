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

/-! ### `PHP` `TreeSystem` instance and relative partial matchings -/

private def phpTreeSystem (n : ℕ) :
    TreeSystem (PartialMatching (n + 1) n) (MatchingTree (n + 1) n) where
  extendsRel := PartialMatching.Extends
  extends_refl := PartialMatching.Extends.refl
  extends_trans := PartialMatching.Extends.trans
  freeCount := fun ρ => ρ.freeHoles.card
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
    have h1 := ρ.card_freeHoles_add_size
    have h2 := π.card_freeHoles_add_size
    exact ⟨hExt, by omega⟩
  exists_mem_leaves_of_height_le := fun hht =>
    MatchingTree.exists_mem_leaves_of_height_le (Nat.le_succ n) hht
  leaves_of_extends_mem_leaves := MatchingTree.leaves_of_extends_mem_leaves
  exists_mem_leaves_of_mem_leaves_of_extends :=
    MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends

/-- Relative matching `π \ ρ`: keeps only the pairs of `π` whose pigeons are unmatched in `ρ`. -/
private def diffMatching {m n : ℕ} (π ρ : PartialMatching m n) : PartialMatching m n where
  toFun := fun i => if ρ.toFun i = none then π.toFun i else none
  inj := by
    intro i₁ i₂ j h₁ h₂
    split_ifs at h₁ with hρ₁
    split_ifs at h₂ with hρ₂
    exact π.inj h₁ h₂

private theorem size_diffMatching_le {m n k : ℕ} {π ρ : PartialMatching m n}
    (hExt : π.Extends ρ) (hsz : π.size ≤ ρ.size + k) : (diffMatching π ρ).size ≤ k := by
  have hdom : (diffMatching π ρ).dom = π.dom \ ρ.dom := by
    ext i
    simp only [PartialMatching.mem_dom_iff, Finset.mem_sdiff, diffMatching]
    by_cases hρ : ρ.toFun i = none
    · simp [hρ]
    · cases hc : ρ.toFun i with
      | none => exact absurd hc hρ
      | some j => simp
  rw [PartialMatching.size, hdom, Finset.card_sdiff, Finset.inter_eq_left.mpr hExt.dom_subset]
  unfold PartialMatching.size at hsz
  omega

private theorem extends_of_extends_diffMatching {m n : ℕ} {σ π ρ : PartialMatching m n}
    (hσρ : σ.Extends ρ) (hπρ : π.Extends ρ) (hδ : σ.Extends (diffMatching π ρ)) :
    σ.Extends π := by
  intro i j hπ
  cases hρ : ρ.toFun i with
  | none =>
    apply hδ i j
    simp [diffMatching, hρ, hπ]
  | some j' =>
    have h1 := hπρ i j' hρ
    rw [hπ] at h1
    injection h1 with hj
    exact hσρ i j (hj ▸ hρ)

private theorem extends_diffMatching_of_extends {m n : ℕ} {σ π ρ : PartialMatching m n}
    (hσπ : σ.Extends π) : σ.Extends (diffMatching π ρ) := by
  intro i j hδ
  simp only [diffMatching] at hδ
  split_ifs at hδ with hρ
  exact hσπ i j hδ

/-! ### Bottom-up `PHP` `k`-evaluation construction and clause validity -/

private def HasLitTrees {n : ℕ}
    (tree : DMFormula (Fin (n + 1) × Fin n) → MatchingTree (n + 1) n) : Prop :=
  ∀ i j₀, tree (.lit (i, j₀) true) = .queryPigeon i fun j' => .leaf (decide (j' = j₀))

private def baseTree (n : ℕ) : DMFormula (Fin (n + 1) × Fin n) → MatchingTree (n + 1) n
  | .lit (i, j₀) true => .queryPigeon i fun j' => .leaf (decide (j' = j₀))
  | .lit (i, j₀) false => (MatchingTree.queryPigeon i fun j' => .leaf (decide (j' = j₀))).neg
  | .or _ => .leaf false
  | .and _ => .leaf true

private theorem baseTree_neg (n : ℕ) (f : DMFormula (Fin (n + 1) × Fin n)) :
    baseTree n f.neg = (baseTree n f).neg := by
  cases f with
  | lit v pos =>
    rcases v with ⟨i, j₀⟩
    cases pos
    · rw [DMFormula.neg_lit, Bool.not_false, baseTree, baseTree, MatchingTree.neg_neg]
    · rw [DMFormula.neg_lit]; rfl
  | or fs => rw [DMFormula.neg_or]; rfl
  | and fs => rw [DMFormula.neg_and]; rfl

private theorem height_baseTree_lit (n : ℕ) (i : Fin (n + 1)) (j₀ : Fin n) (pos : Bool) :
    (baseTree n (.lit (i, j₀) pos)).height = 1 := by
  cases pos
  · change ((MatchingTree.queryPigeon i fun j' => .leaf (decide (j' = j₀))).neg).height = 1
    rw [MatchingTree.height_neg, MatchingTree.height]
    simp
  · change (MatchingTree.queryPigeon i fun j' => .leaf (decide (j' = j₀))).height = 1
    rw [MatchingTree.height]
    simp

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

/-- Relative DNF formed from the `true`-leaves of the children `fs` above `E.ρ`. -/
private def dnfOf {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) (fs : List (DMFormula (Fin (n + 1) × Fin n))) :
    List (PartialMatching (n + 1) n) :=
  fs.flatMap fun g =>
    ((MatchingTree.leaves E.ρ (E.tree g)).filter Prod.snd).map fun p => diffMatching p.1 E.ρ

private theorem mem_dnfOf_iff {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) {fs : List (DMFormula (Fin (n + 1) × Fin n))}
    {δ : PartialMatching (n + 1) n} :
    δ ∈ dnfOf E fs ↔
      ∃ g ∈ fs, ∃ π, (π, true) ∈ MatchingTree.leaves E.ρ (E.tree g) ∧
        δ = diffMatching π E.ρ := by
  simp only [dnfOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨g, hg, π, b, ⟨hmem, hb⟩, rfl⟩
    cases b with
    | false => cases hb
    | true => exact ⟨g, hg, π, hmem, rfl⟩
  · rintro ⟨g, hg, π, hmem, rfl⟩
    exact ⟨g, hg, π, true, ⟨hmem, rfl⟩, rfl⟩

private def stepTree {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) (ρ' : PartialMatching (n + 1) n)
    (f : DMFormula (Fin (n + 1) × Fin n)) : MatchingTree (n + 1) n :=
  if f.depth = j + 1 then
    match f with
    | .or fs => canonTree (dnfOf E fs) ρ'
    | .and fs => (canonTree (dnfOf E (fs.map DMFormula.neg)) ρ').neg
    | .lit _ _ => E.tree f
  else E.tree f

private theorem stepTree_neg {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) (ρ' : PartialMatching (n + 1) n)
    (f : DMFormula (Fin (n + 1) × Fin n)) :
    stepTree E ρ' f.neg = (stepTree E ρ' f).neg := by
  unfold stepTree
  rw [DMFormula.depth_neg]
  split_ifs with hdep
  · cases f with
    | lit v pos => simpa [DMFormula.neg_lit, phpTreeSystem] using E.treeNeg (.lit v pos)
    | or fs =>
      rw [DMFormula.neg_or]
      dsimp only
      have hid : List.map (DMFormula.neg ∘ DMFormula.neg) fs = fs :=
        List.map_id'' (fun g => DMFormula.neg_neg g) fs
      rw [List.map_map, hid]
    | and fs =>
      rw [DMFormula.neg_and]
      dsimp only
      rw [MatchingTree.neg_neg]
  · exact E.treeNeg f

private theorem stepTree_heightLt {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (E : TreeKEval (phpTreeSystem n) s 𝒮 j)
    {ρ' : PartialMatching (n + 1) n}
    (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 →
      (canonTree (dnfOf E f.orChildren) ρ').height < 2 * s)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ j + 1) :
    (stepTree E ρ' f).height < 2 * s := by
  by_cases hle : f.depth ≤ j
  · simp only [stepTree, show f.depth ≠ j + 1 by omega, ↓reduceIte]
    exact E.heightLt f hfS hle
  · have heq : f.depth = j + 1 := by omega
    cases f with
    | lit _ _ => simp at heq
    | or fs =>
      cases fs with
      | nil => simp at heq
      | cons g gs =>
        simp only [stepTree, heq, ↓reduceIte]
        exact hgood (.or (g :: gs)) hfS trivial heq
    | and fs =>
      cases fs with
      | nil => simp at heq
      | cons g gs =>
        simp only [stepTree, heq, ↓reduceIte, MatchingTree.height_neg]
        have hnegMem : DMFormula.or ((g :: gs).map DMFormula.neg) ∈ 𝒮 :=
          DMFormula.neg_and (g :: gs) ▸ hneg _ hfS
        have hnegDep : (DMFormula.or ((g :: gs).map DMFormula.neg)).depth = j + 1 := by
          rw [← DMFormula.neg_and, DMFormula.depth_neg]
          exact heq
        exact hgood (.or ((g :: gs).map DMFormula.neg)) hnegMem trivial hnegDep

private theorem stepTree_evalOrIff {n s j : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) {ρ' : PartialMatching (n + 1) n}
    (hρ'Ext : ρ'.Extends E.ρ) {fs : List (DMFormula (Fin (n + 1) × Fin n))}
    (hfS : .or fs ∈ 𝒮) (hfdep : (DMFormula.or fs).depth ≤ j + 1)
    {τ : PartialMatching (n + 1) n} (hτρ' : τ.Extends ρ') {b : Bool}
    (hleaf : MatchingTree.leaves τ (stepTree E ρ' (.or fs)) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ fs, MatchingTree.leaves τ (stepTree E ρ' g) = [(τ, true)] := by
  have hchildTree : ∀ g ∈ fs, stepTree E ρ' g = E.tree g := fun g hg => by
    have hgne : g.depth ≠ j + 1 := by
      have := DMFormula.depth_lt_of_mem_or hg
      omega
    simp only [stepTree, hgne, ↓reduceIte]
  by_cases hle : (DMFormula.or fs).depth ≤ j
  · have hne : (DMFormula.or fs).depth ≠ j + 1 := by omega
    simp only [stepTree, hne, ↓reduceIte] at hleaf
    rw [E.evalOrIff (.or fs) hfS hle fs rfl τ (hτρ'.trans hρ'Ext) b hleaf]
    exact exists_congr fun g => and_congr_right fun hg => by rw [hchildTree g hg]; rfl
  · have heq : (DMFormula.or fs).depth = j + 1 := by omega
    simp only [stepTree, heq, ↓reduceIte] at hleaf
    have hmemτ : (τ, b) ∈ MatchingTree.leaves τ (canonTree (dnfOf E fs) ρ') :=
      hleaf ▸ List.mem_cons_self ..
    obtain ⟨σ, hσleaf, hτσ⟩ :=
      MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends hτρ' hmemτ
    constructor
    · intro hb
      subst hb
      obtain ⟨δ, hδmem, hσδ⟩ := (canonTree_leaf_true_iff hσleaf).mp rfl
      obtain ⟨g, hg, π, hπleaf, rfl⟩ := (mem_dnfOf_iff E).mp hδmem
      have hπExt := (MatchingTree.extends_and_size_le_of_mem_leaves hπleaf).1
      have hσExt := (MatchingTree.extends_and_size_le_of_mem_leaves hσleaf).1
      refine ⟨g, hg, ?_⟩
      rw [hchildTree g hg]
      exact MatchingTree.leaves_of_extends_mem_leaves hπleaf
        (hτσ.trans (extends_of_extends_diffMatching (hσExt.trans hρ'Ext) hπExt hσδ))
    · rintro ⟨g, hg, hgleaf⟩
      rw [hchildTree g hg] at hgleaf
      obtain ⟨π, hπleaf, hτπ⟩ := MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends
        (hτρ'.trans hρ'Ext) (hgleaf ▸ List.mem_cons_self ..)
      have hδmem : diffMatching π E.ρ ∈ dnfOf E fs :=
        (mem_dnfOf_iff E).mpr ⟨g, hg, π, hπleaf, rfl⟩
      have hcons : σ.Consistent (diffMatching π E.ρ) :=
        PartialMatching.Consistent.of_extends hτσ (extends_diffMatching_of_extends hτπ)
      cases b with
      | true => rfl
      | false => exact absurd hcons ((canonTree_leaf_false_iff hσleaf).mp rfl _ hδmem)

/-- Advance a `PHP` `k`-evaluation by one alternation level using the Pigeonhole Switching Lemma. -/
private theorem stepKEval {n s j k : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) (hlit : HasLitTrees E.tree)
    (hholes : stageBound 64 s (k + 1) ≤ E.ρ.freeHoles.card) :
    ∃ E' : TreeKEval (phpTreeSystem n) s 𝒮 (j + 1),
      stageBound 64 s k ≤ E'.ρ.freeHoles.card ∧ HasLitTrees E'.tree := by
  set ℓ := stageBound 64 s k
  set Sstage := 𝒮.filter fun f => f.IsNonemptyOr ∧ f.depth = j + 1
  set ℱ := Sstage.image fun f => dnfOf E f.orChildren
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
      obtain ⟨g, hg, π, hleaf, rfl⟩ := (mem_dnfOf_iff E).mp hδ
      have hgdep : g.depth ≤ j := by
        have := DMFormula.depth_lt_of_mem_or hg
        omega
      have hht : (E.tree g).height < 2 * s := E.heightLt g (hchild fs hfS g hg) hgdep
      obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
      exact size_diffMatching_le hExt (by omega)
  have hℓ32 : 32 * s ≤ ℓ := thirtytwo_mul_le_stageBound (by omega) s k hs
  have hparam : 32 * (2 * s) * ℓ ^ 4 ≤ E.ρ.freeHoles.card := by
    have : 32 * (2 * s) * ℓ ^ 4 = stageBound 64 s (k + 1) := by
      unfold stageBound
      ring
    omega
  have hℓle : ℓ ≤ E.ρ.freeHoles.card := by
    have h1 : 1 ≤ ℓ ^ 3 := Nat.pow_pos (by omega)
    have h2 : ℓ ≤ 64 * s * (ℓ * ℓ ^ 3) :=
      (Nat.le_mul_of_pos_left ℓ (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right ℓ h1))
    have h3 : 64 * s * (ℓ * ℓ ^ 3) = stageBound 64 s (k + 1) := by
      unfold stageBound
      ring
    omega
  obtain ⟨ρ', hρ'mem, hgood⟩ :=
    exists_extension_canonTree_height_lt hℱwidth hℱcard (by omega) hℓle hparam
  obtain ⟨hρ'Ext, hρ'Free⟩ := PartialMatching.mem_extensions_iff.mp hρ'mem
  have hgoodF : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 →
      (canonTree (dnfOf E f.orChildren) ρ').height < 2 * s := fun f hfS hor hdep =>
    hgood _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfS, hor, hdep⟩, rfl⟩)
  refine ⟨{
    ρ := ρ'
    tree := stepTree E ρ'
    heightLt := fun f hfS hfdep => stepTree_heightLt hneg E hgoodF hfS hfdep
    treeNeg := stepTree_neg E ρ'
    treeOrNil := by
      simp only [stepTree, DMFormula.depth_or_nil, Nat.zero_ne_add_one, ↓reduceIte]
      exact E.treeOrNil
    evalOrIff := fun f hfS hfdep fs hfEq τ hτρ' b hleaf => by
      subst hfEq
      exact stepTree_evalOrIff E hρ'Ext hfS hfdep hτρ' hleaf
  }, hρ'Free.ge, fun i j₀ => by
    simp only [stepTree, DMFormula.depth_lit, Nat.zero_ne_add_one, ↓reduceIte]
    exact hlit i j₀⟩

/-- Existence of a full depth-`d` `PHP` `TreeKEval` leaving `≥ 32 * s` free holes. -/
private theorem exists_kEval {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : stageBound 64 s d ≤ n) :
    ∃ E : TreeKEval (phpTreeSystem n) s 𝒮 d,
      32 * s ≤ E.ρ.freeHoles.card ∧ HasLitTrees E.tree := by
  have haux : ∀ j ≤ d, ∃ E : TreeKEval (phpTreeSystem n) s 𝒮 j,
      stageBound 64 s (d - j) ≤ E.ρ.freeHoles.card ∧ HasLitTrees E.tree := by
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
    {τ : PartialMatching (n + 1) n} {i : Fin (n + 1)} {j₀ j' : Fin n} {pos : Bool}
    (h : τ.toFun i = some j') (hpos : decide (j' = j₀) = pos) :
    MatchingTree.leaves τ (E.tree (.lit (i, j₀) pos)) = [(τ, true)] := by
  cases pos
  · have hneg : DMFormula.lit (i, j₀) false = (DMFormula.lit (i, j₀) true).neg :=
      (DMFormula.neg_lit _ true).symm
    rw [hneg, E.treeNeg]
    change MatchingTree.leaves τ (E.tree (.lit (i, j₀) true)).neg = [(τ, true)]
    rw [MatchingTree.leaves_neg, hlit]
    unfold MatchingTree.leaves
    simp [h, hpos]
  · rw [hlit]
    unfold MatchingTree.leaves
    simp [h, hpos]

private theorem exists_extends_toFun_notMem {n : ℕ} {π : PartialMatching (n + 1) n}
    (i : Fin (n + 1)) (bad : Finset (Fin n)) (hcard : bad.card < π.freeHoles.card)
    (hnot : ∀ j ∈ bad, π.toFun i ≠ some j) :
    ∃ (π' : PartialMatching (n + 1) n) (j' : Fin n),
      π'.Extends π ∧ π'.toFun i = some j' ∧ j' ∉ bad := by
  cases hi : π.toFun i with
  | some j' => exact ⟨π, j', .refl π, hi, fun hm => hnot j' hm hi⟩
  | none =>
    obtain ⟨j', hj'⟩ : (π.freeHoles \ bad).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hsub => (Finset.card_le_card hsub).not_gt hcard
    rw [Finset.mem_sdiff] at hj'
    have hj'free : ∀ i₀, π.toFun i₀ ≠ some j' := PartialMatching.mem_freeHoles_iff.mp hj'.1
    exact ⟨π.insert i j' hj'free, j', PartialMatching.extends_insert hi hj'free,
      PartialMatching.insert_toFun_self π hj'free, hj'.2⟩

private theorem isValid_of_exists_lit {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeHoles.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (hstep : ∀ π : PartialMatching (n + 1) n, 2 ≤ π.freeHoles.card →
      ∃ (π' : PartialMatching (n + 1) n) (i : Fin (n + 1)) (j₀ j' : Fin n) (pos : Bool),
        π'.Extends π ∧ π'.toFun i = some j' ∧ decide (j' = j₀) = pos ∧
        DMFormula.lit (i, j₀) pos ∈ f.disjuncts) :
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
    (hholes : 32 * s ≤ E.ρ.freeHoles.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (i : Fin (n + 1)) (hdisj : ∀ j : Fin n, DMFormula.lit (i, j) true ∈ f.disjuncts) :
    (phpTreeSystem n).IsValid E.ρ (E.tree f) :=
  isValid_of_exists_lit E hlit hholes hfS hfdep fun π hfree => by
    obtain ⟨π', j, hExt', hij, -⟩ :=
      exists_extends_toFun_notMem (π := π) i ∅ (by rw [Finset.card_empty]; omega) (by simp)
    exact ⟨π', i, j, j, true, hExt', hij, decide_eq_true rfl, hdisj j⟩

private theorem isValid_holeClause {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 d) (hlit : HasLitTrees E.tree)
    (hholes : 32 * s ≤ E.ρ.freeHoles.card)
    {f : DMFormula (Fin (n + 1) × Fin n)} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {i i' : Fin (n + 1)} {j : Fin n} (hne : i ≠ i')
    (hdisj₁ : DMFormula.lit (i, j) false ∈ f.disjuncts)
    (hdisj₂ : DMFormula.lit (i', j) false ∈ f.disjuncts) :
    (phpTreeSystem n).IsValid E.ρ (E.tree f) :=
  isValid_of_exists_lit E hlit hholes hfS hfdep fun π hfree => by
    have hcard : ({j} : Finset (Fin n)).card < π.freeHoles.card := by
      rw [Finset.card_singleton]
      omega
    by_cases hi : π.toFun i = some j
    · obtain ⟨π', j', hExt', hij', hj'⟩ := exists_extends_toFun_notMem i' {j} hcard
        (fun _ hm h' => hne (π.inj hi ((Finset.mem_singleton.mp hm) ▸ h')))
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
