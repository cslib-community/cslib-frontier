/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Rat.Floor

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Caro–Wei, Erdős degree majorization, Moon–Moser, Erdős–Stone–Simonovits, and Wenger graphs

Strictly zero-`Real`, zero-`Complex`, zero-probability pure-Mathlib formalization of five
cornerstone results of extremal graph theory.

## Main definitions

* `maxIndepCard`, `maxCliqueCard`: computable `Finset.sup` independence and clique numbers `α(G)`
  and `ω(G)`, bridged to Mathlib's `SimpleGraph.indepNum` and `SimpleGraph.cliqueNum`.
* `moonMoserBound`, `maximalCliquesFinset`, `maximalIndepFinset`, `moonMoserPart`,
  `moonMoserExtremalGraph`, `moonMoserIndepGraph`: the Moon–Moser `3^(n/3)` bound, computable
  finsets of maximal cliques and independent sets (bridged to `Maximal G.IsClique` and
  `Maximal G.IsIndepSet`), and canonical extremal graphs for every `n`.
* `erdosStoneMinDegThreshold`, `erdosStoneThreshold`: explicit computable recursive vertex-count
  thresholds for the quantitative pure-`ℚ` Erdős–Stone theorem.
* `wengerC6Graph`: Wenger's explicit algebraic bipartite graph `H₂(F)` over any ring `F`.

## Main results

* `maxIndepCard_and_maxCliqueCard_spec`, `maxIndepCard_eq_indepNum`, `maxCliqueCard_eq_cliqueNum`,
  `caro_wei_le_maxIndepCard`, `caro_wei_le_maxCliqueCard`, `caro_wei_eq_maxIndepCard_iff`,
  `caro_wei_eq_maxCliqueCard_iff`: exact attainment and Mathlib bridges for `α(G)` and `ω(G)`
  together with Y. Caro (1979) and V. K. Wei's (1981) rational bounds and equality `iff`
  classifications (disjoint union of cliques / `SimpleGraph.IsCompleteMultipartite`).
* `erdos_degree_majorization`: P. Erdős's (1970) vertexwise degree-majorization lemma with
  degree-equality rigidity against complete `r`-partite graphs `(⊤ : SimpleGraph (Fin r)).comap c`.
* `mem_maximalCliquesFinset_iff`, `mem_maximalIndepFinset_iff`, `card_maximalCliquesFinset_le`,
  `card_maximalIndepFinset_le`, `card_maximalCliquesFinset_extremal`,
  `card_maximalCliquesFinset_eq_iff_iso`, `exists_noniso_moonMoser_four`: J. W. Moon and L. Moser's
  (1965) sharp `3^(n/3)` maximal-clique and maximal-independent-set bounds, all-`n` attainment,
  exact `n = 3 * k` uniqueness `iff`, and `n = 4` non-uniqueness (`E_4` vs. `turanGraph 4 2`).
* `one_le_erdosStoneThreshold`, `erdos_stone_quantitative`, `erdos_simonovits_chromatic_pincer`:
  P. Erdős and A. H. Stone's (1946) quantitative pure-`ℚ` blowup theorem with explicit threshold
  `erdosStoneThreshold r t ε` and P. Erdős and M. Simonovits's (1966) chromatic Turán density
  pincer against `SimpleGraph.turanGraph` / `SimpleGraph.turanNumber`.
* `wengerC6Graph_card_deg_and_edges`, `wengerC6Graph_bipartite_and_exact_girth_eight`: R. Wenger's
  (1991) `q`-regularity (`|V| = 2 q^3`, `|E| = q^4` over finite fields) and exact girth `8`
  (bipartite, `egirth = 8`, `girth = 8`, `C_3..C_7`-free, explicit `C_8` copy over every field `F`,
  matching Lazebnik–Ustimenko–Woldar 1995).

## Relationship to Mathlib and `CslibFrontier`

* Subgraph containment (`SimpleGraph.IsContained` / `⊑`, `SimpleGraph.Free`), clique and
  independence predicates (`SimpleGraph.IsClique`, `SimpleGraph.IsIndepSet`), complete multipartite
  and equipartite graphs (`SimpleGraph.IsCompleteMultipartite`,
  `SimpleGraph.completeEquipartiteGraph`), Turán graphs and edge counts (`SimpleGraph.turanGraph`,
  `SimpleGraph.turanNumber`), and girth (`SimpleGraph.egirth`, `SimpleGraph.girth`) are reused
  directly from zero-`Real`, zero-`Complex` Mathlib modules.
* Mathlib's `SimpleGraph.indepNum` and `SimpleGraph.cliqueNum` (extended in
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum`) are `noncomputable` `sSup`s.
  Here `maxIndepCard`, `maxCliqueCard`, `maximalCliquesFinset`, and `maximalIndepFinset` supply
  computable `Finset` counterparts with explicit equality and membership bridges
  (`maxIndepCard_eq_indepNum`, `maxCliqueCard_eq_cliqueNum`, `mem_maximalCliquesFinset_iff`,
  `mem_maximalIndepFinset_iff`).
* `Mathlib.Combinatorics.SimpleGraph.Extremal.Turan` establishes Turán's theorem via Zykov
  symmetrization; `erdos_degree_majorization` complements it with Erdős's (1970) vertexwise
  degree-majorization and rigidity theorem, which is not in Mathlib.
* `Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits` imports
  `Mathlib.Analysis.Real.Sqrt` and proves a qualitative `Filter.Eventually` min-degree version over
  `ℝ`; here we give a zero-`Real` pure-`ℚ` proof with an explicit computable threshold
  `erdosStoneThreshold r t ε` and the full Erdős–Simonovits chromatic pincer.
* `CslibFrontier.Foundations.Combinatorics.KovariSosTuran` proves bipartite `K_{s,s}` grid upper
  bounds, and `CslibFrontier.Computability.Circuit.Rectifier.NormGraph` constructs projective norm
  graphs for `K_{s,s!+1}`-freeness; neither covers Caro–Wei, Moon–Moser, Erdős–Stone–Simonovits,
  or Wenger's girth-`8` `C_6`-free family.

## References

* P. Erdős and A. H. Stone, *On the structure of linear graphs*, Bull. Amer. Math. Soc. 52, 1946.
* J. W. Moon and L. Moser, *On cliques in graphs*, Israel J. Math. 3, 1965.
* P. Erdős and M. Simonovits, *A limit theorem in graph theory*, Studia Sci. Math. Hungar. 1, 1966.
* P. Erdős, *On the graph theorem of Turán*, Mat. Lapok 21, 1970.
* Y. Caro, *New results on the independence number*, Tech. Report, Tel-Aviv Univ., 1979, and
  V. K. Wei, *A lower bound on the stability number of a simple graph*, Bell Labs Tech. Memo., 1981.
* R. Wenger, *Extremal graphs with no `C^4`'s, `C^6`'s, or `C^{10}`'s*, J. Combin. Theory Ser. B
  52:113–116, 1991, and F. Lazebnik, V. A. Ustimenko, and A. J. Woldar, *A new series of dense
  graphs of high girth*, Bull. Amer. Math. Soc. 32:73–79, 1995.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.SimpleGraph.ErdosStoneMoonMoser

open scoped BigOperators _root_.SimpleGraph

universe u v

/-! ### 1. Caro (1979) & Wei (1981) rational independence/clique bounds and equality `iff` -/

/-- Computable independence number `α(G)` of a finite simple graph (`0` when `IsEmpty V`). -/
@[expose] def maxIndepCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun S : Finset V => G.IsIndepSet (S : Set V)).sup Finset.card

/-- Computable clique number `ω(G)` of a finite simple graph (`0` when `IsEmpty V`). -/
@[expose] def maxCliqueCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun S : Finset V => G.IsClique (S : Set V)).sup Finset.card

/-- Exact attainment and upper-bound specification of `maxIndepCard` and `maxCliqueCard`
(valid for every finite type `V`, including `Empty`). -/
theorem maxIndepCard_and_maxCliqueCard_spec {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = maxIndepCard G) ∧
    (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ maxIndepCard G) ∧
    (∃ C : Finset V, G.IsClique (C : Set V) ∧ C.card = maxCliqueCard G) ∧
    (∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ maxCliqueCard G) := by
  have hIne : (Finset.univ.filter fun S : Finset V => G.IsIndepSet (S : Set V)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [SimpleGraph.isIndepSet_iff, Finset.coe_empty, Set.pairwise_empty]⟩⟩
  have hCne : (Finset.univ.filter fun S : Finset V => G.IsClique (S : Set V)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [SimpleGraph.isClique_iff, Finset.coe_empty, Set.pairwise_empty]⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, hScard⟩ := Finset.exists_mem_eq_sup _ hIne Finset.card
    exact ⟨S, (Finset.mem_filter.mp hS).right, hScard.symm⟩
  · intro S hS
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  · obtain ⟨C, hC, hCcard⟩ := Finset.exists_mem_eq_sup _ hCne Finset.card
    exact ⟨C, (Finset.mem_filter.mp hC).right, hCcard.symm⟩
  · intro C hC
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

/-- Bridge between computable `maxIndepCard G` and Mathlib's `G.indepNum`. -/
theorem maxIndepCard_eq_indepNum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    maxIndepCard G = G.indepNum := by
  apply le_antisymm
  · obtain ⟨S, hS_indep, hS_card⟩ := (maxIndepCard_and_maxCliqueCard_spec G).left
    rw [← hS_card]
    exact hS_indep.card_le_indepNum
  · obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
    rw [← hT.card_eq]
    exact (maxIndepCard_and_maxCliqueCard_spec G).right.left T hT.isIndepSet

/-- Bridge between computable `maxCliqueCard G` and Mathlib's `G.cliqueNum`. -/
theorem maxCliqueCard_eq_cliqueNum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    maxCliqueCard G = G.cliqueNum := by
  apply le_antisymm
  · obtain ⟨C, hC_cl, hC_card⟩ := (maxIndepCard_and_maxCliqueCard_spec G).right.right.left
    rw [← hC_card]
    exact hC_cl.card_le_cliqueNum
  · obtain ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
    rw [← hT.card_eq]
    exact (maxIndepCard_and_maxCliqueCard_spec G).right.right.right T hT.isClique

private def permMinIndep {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) (σ : Equiv.Perm V) : Finset V :=
  Finset.univ.filter fun v => ∀ w : V, G.Adj v w → e (σ v) < e (σ w)

private lemma isIndepSet_permMinIndep {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) (σ : Equiv.Perm V) :
    G.IsIndepSet ((permMinIndep G e σ : Finset V) : Set V) := by
  intro u hu v hv _ hadj
  have h1 : e (σ u) < e (σ v) := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).right v hadj
  have h2 : e (σ v) < e (σ u) := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).right u hadj.symm
  exact lt_asymm h1 h2

private lemma card_perm_mem_permMinIndep {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) (v : V) :
    (G.degree v + 1) * (Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card =
      Fintype.card (Equiv.Perm V) := by
  let Nv : Finset V := insert v (G.neighborFinset v)
  let F : V → Finset (Equiv.Perm V) := fun u =>
    Finset.univ.filter fun σ : Equiv.Perm V => ∀ w ∈ Nv, w ≠ u → e (σ u) < e (σ w)
  have hNv_card : Nv.card = G.degree v + 1 :=
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
  have hFv : F v = Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ := by
    ext σ
    simp only [F, Nv, permMinIndep, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, G.mem_neighborFinset]
    constructor
    · intro h w hadj
      exact h w (Or.inr hadj) (G.ne_of_adj hadj).symm
    · intro h w hw hne
      rcases hw with rfl | hadj
      · exact (hne rfl).elim
      · exact h w hadj
  have hswap_mem : ∀ a ∈ Nv, ∀ b ∈ Nv, ∀ σ ∈ F a, σ * Equiv.swap a b ∈ F b := by
    intro a ha b hb σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hne => ?_⟩
    have hsw_mem : Equiv.swap a b w ∈ Nv := by
      by_cases hwa : w = a
      · subst hwa; rw [Equiv.swap_apply_left]; exact hb
      · rw [Equiv.swap_apply_of_ne_of_ne hwa hne]; exact hw
    have hsw_ne : Equiv.swap a b w ≠ a := by
      intro heq
      have h1 : Equiv.swap a b (Equiv.swap a b w) = Equiv.swap a b a := congrArg _ heq
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
      exact hne h1
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using hσ' _ hsw_mem hsw_ne
  have hcard_eq : ∀ u ∈ Nv, (F u).card = (F v).card := by
    intro u hu
    have hv_mem : v ∈ Nv := Finset.mem_insert_self v _
    refine Finset.card_bij (fun σ _ => σ * Equiv.swap u v)
      (fun σ hσ => hswap_mem u hu v hv_mem σ hσ)
      (fun _ _ _ _ h => mul_right_cancel h) fun τ hτ =>
        ⟨τ * Equiv.swap v u, hswap_mem v hv_mem u hu τ hτ, ?_⟩
    rw [mul_assoc, Equiv.swap_comm u v, Equiv.swap_mul_self, mul_one]
  have hdisj : Set.PairwiseDisjoint (Nv : Set V) F := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun σ h₁ h₂ => ?_
    have hlt₁ : e (σ u₁) < e (σ u₂) := (Finset.mem_filter.mp h₁).right u₂ hu₂ hne.symm
    have hlt₂ : e (σ u₂) < e (σ u₁) := (Finset.mem_filter.mp h₂).right u₁ hu₁ hne
    exact lt_asymm hlt₁ hlt₂
  have hbiUnion : Nv.biUnion F = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image Nv (fun w => e (σ w))
      ⟨v, Finset.mem_insert_self v _⟩
    refine ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hne => ?_⟩⟩
    exact lt_of_le_of_ne (hmin w hw) (fun heq => hne (σ.injective (e.injective heq)).symm)
  calc
    (G.degree v + 1) * (Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card
        = Nv.card * (F v).card := by rw [hNv_card, hFv]
    _ = ∑ u ∈ Nv, (F u).card := by
        rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]
    _ = (Nv.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm V) := by rw [hbiUnion, Finset.card_univ]

private lemma sum_caro_wei_mul_perm {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) :
    (Fintype.card (Equiv.Perm V) : ℚ) * ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ =
      ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ) := by
  have h1 : ∀ v : V, (Fintype.card (Equiv.Perm V) : ℚ) * ((G.degree v + 1 : ℚ))⁻¹ =
      ((Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card : ℚ) := by
    intro v
    have hpos : (G.degree v + 1 : ℚ) ≠ 0 := by positivity
    have hnat := congrArg (fun k : ℕ => (k : ℚ)) (card_perm_mem_permMinIndep G e v)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hnat
    rw [← hnat, mul_comm ((G.degree v : ℚ) + 1), mul_assoc, mul_inv_cancel₀ hpos, mul_one]
  rw [Finset.mul_sum]
  simp_rw [h1]
  norm_cast
  calc
    ∑ v : V, (Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card
        = ∑ v : V, ∑ σ : Equiv.Perm V, if v ∈ permMinIndep G e σ then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
    _ = ∑ σ : Equiv.Perm V, ∑ v : V, if v ∈ permMinIndep G e σ then 1 else 0 := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm V, (permMinIndep G e σ).card := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Caro (1979) and Wei's (1981) rational lower bound on the independence number `α(G)`, proved
by deterministic permutation double-counting (including `V = Empty`). -/
theorem caro_wei_le_maxIndepCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ ≤ (maxIndepCard G : ℚ) := by
  have e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hperm_pos : (0 : ℚ) < Fintype.card (Equiv.Perm V) := by
    rw [Fintype.card_perm]
    exact_mod_cast Nat.factorial_pos (Fintype.card V)
  have hle : ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ) ≤
      (Fintype.card (Equiv.Perm V) : ℚ) * (maxIndepCard G : ℚ) := by
    calc
      ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ)
          ≤ ∑ _σ : Equiv.Perm V, (maxIndepCard G : ℚ) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            exact_mod_cast (maxIndepCard_and_maxCliqueCard_spec G).right.left _
              (isIndepSet_permMinIndep G e σ)
      _ = (Fintype.card (Equiv.Perm V) : ℚ) * (maxIndepCard G : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← sum_caro_wei_mul_perm G e] at hle
  exact le_of_mul_le_mul_left hle hperm_pos

private lemma maxIndepCard_compl_and_sum {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    maxIndepCard Gᶜ = maxCliqueCard G ∧
    ∑ v : V, ((Gᶜ.degree v + 1 : ℚ))⁻¹ = ∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ := by
  refine ⟨?_, Finset.sum_congr rfl fun v _ => ?_⟩
  · simp only [maxIndepCard, maxCliqueCard]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isIndepSet_compl]
  · have hdeg := G.degree_compl v
    have hlt := G.degree_lt_card_verts v
    have hadd : Gᶜ.degree v + 1 = Fintype.card V - G.degree v := by omega
    have hq : (Gᶜ.degree v + 1 : ℚ) = (Fintype.card V : ℚ) - (G.degree v : ℚ) := by
      have hcast := congrArg (fun k : ℕ => (k : ℚ)) hadd
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hlt)] at hcast
      exact hcast
    rw [hq]

/-- Dual Caro–Wei rational lower bound on the clique number `ω(G)` (including `V = Empty`). -/
theorem caro_wei_le_maxCliqueCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ ≤ (maxCliqueCard G : ℚ) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  obtain ⟨hcard_eq, hsum_eq⟩ := maxIndepCard_compl_and_sum G
  rw [← hsum_eq, ← hcard_eq]
  exact caro_wei_le_maxIndepCard Gᶜ

private lemma exists_perm_map_triple {V : Type u} {u v w x₀ x₁ x₂ : V}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    ∃ σ : Equiv.Perm V, σ v = x₀ ∧ σ u = x₁ ∧ σ w = x₂ := by
  let _ : DecidableEq V := Classical.decEq V
  let s₁ : Equiv.Perm V := Equiv.swap v x₀
  have hsu : s₁ u ≠ x₀ := by
    intro h
    have := s₁.injective (h.trans (Equiv.swap_apply_left v x₀).symm)
    exact hvu this.symm
  have hsw : s₁ w ≠ x₀ := by
    intro h
    have := s₁.injective (h.trans (Equiv.swap_apply_left v x₀).symm)
    exact hvw this.symm
  have hsuw : s₁ u ≠ s₁ w := fun h => huw (s₁.injective h)
  let s₂ : Equiv.Perm V := Equiv.swap (s₁ u) x₁
  have hs20 : s₂ x₀ = x₀ := Equiv.swap_apply_of_ne_of_ne hsu.symm h01
  have hs2w0 : s₂ (s₁ w) ≠ x₀ := by
    intro h
    have := s₂.injective (h.trans hs20.symm)
    exact hsw this
  have hs2w1 : s₂ (s₁ w) ≠ x₁ := by
    intro h
    have := s₂.injective (h.trans (Equiv.swap_apply_left (s₁ u) x₁).symm)
    exact hsuw this.symm
  let s₃ : Equiv.Perm V := Equiv.swap (s₂ (s₁ w)) x₂
  refine ⟨s₃ * s₂ * s₁, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, s₁, Equiv.swap_apply_left, hs20, s₃,
      Equiv.swap_apply_of_ne_of_ne hs2w0.symm h02]
  · simp only [Equiv.Perm.mul_apply, s₂, Equiv.swap_apply_left, s₃,
      Equiv.swap_apply_of_ne_of_ne hs2w1.symm h12]
  · simp only [Equiv.Perm.mul_apply, s₃, Equiv.swap_apply_left]

/-- Exact equality characterization for Caro–Wei: `∑ v, (deg v + 1)⁻¹ = α(G)` iff `G` is a
disjoint union of cliques (adjacency is transitive on distinct vertices). -/
theorem caro_wei_eq_maxIndepCard_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ = (maxIndepCard G : ℚ)) ↔
      ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  constructor
  · intro heq u v w huv hvw huw
    by_contra hnuw
    have e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hvu : v ≠ u := (G.ne_of_adj huv).symm
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    have h3 : 3 ≤ Fintype.card V := by
      have hcard : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hvw_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hvu.symm, huw⟩
      rw [← hcard]
      exact Finset.card_le_univ _
    let x₀ : V := e.symm ⟨0, by omega⟩
    let x₁ : V := e.symm ⟨1, by omega⟩
    let x₂ : V := e.symm ⟨2, by omega⟩
    have h01 : x₀ ≠ x₁ := fun h => by
      have := congrArg (fun a => (e a).val) h
      simp only [x₀, x₁, Equiv.apply_symm_apply] at this
      omega
    have h02 : x₀ ≠ x₂ := fun h => by
      have := congrArg (fun a => (e a).val) h
      simp only [x₀, x₂, Equiv.apply_symm_apply] at this
      omega
    have h12 : x₁ ≠ x₂ := fun h => by
      have := congrArg (fun a => (e a).val) h
      simp only [x₁, x₂, Equiv.apply_symm_apply] at this
      omega
    obtain ⟨σ₁, hσv, hσu, hσw⟩ := exists_perm_map_triple hvu hvw_ne huw h01 h02 h12
    have hv_val : (e (σ₁ v)).val = 0 := by simp only [hσv, x₀, Equiv.apply_symm_apply]
    have hu_val : (e (σ₁ u)).val = 1 := by simp only [hσu, x₁, Equiv.apply_symm_apply]
    have hw_val : (e (σ₁ w)).val = 2 := by simp only [hσw, x₂, Equiv.apply_symm_apply]
    have hsum_eq : ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ) =
        ∑ _σ : Equiv.Perm V, (maxIndepCard G : ℚ) := by
      rw [← sum_caro_wei_mul_perm G e, heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hσ1_card : (permMinIndep G e σ₁).card = maxIndepCard G := by
      have hle_all : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm V)),
          ((permMinIndep G e σ).card : ℚ) ≤ (maxIndepCard G : ℚ) := fun σ _ => by
        exact_mod_cast (maxIndepCard_and_maxCliqueCard_spec G).right.left _
          (isIndepSet_permMinIndep G e σ)
      have hq := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq σ₁ (Finset.mem_univ σ₁)
      exact_mod_cast hq
    have hv_mem : v ∈ permMinIndep G e σ₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun z hadj => ?_⟩
      have hne : z ≠ v := (G.ne_of_adj hadj).symm
      have hne_val : (e (σ₁ z)).val ≠ 0 := by
        intro hz
        have hzv : e (σ₁ z) = e (σ₁ v) := Fin.ext (hz.trans hv_val.symm)
        exact hne (σ₁.injective (e.injective hzv))
      exact Fin.lt_def.mpr (by omega)
    have hu_not : u ∉ permMinIndep G e σ₁ := by
      intro hu
      have hlt : e (σ₁ u) < e (σ₁ v) := (Finset.mem_filter.mp hu).right v huv
      have : (e (σ₁ u)).val < (e (σ₁ v)).val := Fin.lt_def.mp hlt
      omega
    have hw_not : w ∉ permMinIndep G e σ₁ := by
      intro hw
      have hlt : e (σ₁ w) < e (σ₁ v) := (Finset.mem_filter.mp hw).right v hvw.symm
      have : (e (σ₁ w)).val < (e (σ₁ v)).val := Fin.lt_def.mp hlt
      omega
    let J : Finset V := insert u (insert w ((permMinIndep G e σ₁).erase v))
    have hJ_indep : G.IsIndepSet (J : Set V) := by
      have hge3 : ∀ z ∈ (permMinIndep G e σ₁).erase v, 3 ≤ (e (σ₁ z)).val := by
        intro z hz
        have hzv : z ≠ v := (Finset.mem_erase.mp hz).left
        have hzm : z ∈ permMinIndep G e σ₁ := (Finset.mem_erase.mp hz).right
        have hzu : z ≠ u := fun h => hu_not (h ▸ hzm)
        have hzw : z ≠ w := fun h => hw_not (h ▸ hzm)
        have h0 : (e (σ₁ z)).val ≠ 0 := fun h =>
          hzv (σ₁.injective (e.injective (Fin.ext (h.trans hv_val.symm))))
        have h1 : (e (σ₁ z)).val ≠ 1 := fun h =>
          hzu (σ₁.injective (e.injective (Fin.ext (h.trans hu_val.symm))))
        have h2 : (e (σ₁ z)).val ≠ 2 := fun h =>
          hzw (σ₁.injective (e.injective (Fin.ext (h.trans hw_val.symm))))
        omega
      intro a ha b hb hab hadj
      simp only [J, Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha'
      · rcases hb with rfl | rfl | hb'
        · exact hab rfl
        · exact hnuw hadj
        · have hlt : e (σ₁ b) < e (σ₁ a) :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp hb').right).right a hadj.symm
          have := Fin.lt_def.mp hlt
          have := hge3 b hb'
          omega
      · rcases hb with rfl | rfl | hb'
        · exact hnuw hadj.symm
        · exact hab rfl
        · have hlt : e (σ₁ b) < e (σ₁ a) :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp hb').right).right a hadj.symm
          have := Fin.lt_def.mp hlt
          have := hge3 b hb'
          omega
      · rcases hb with rfl | rfl | hb'
        · have hlt : e (σ₁ a) < e (σ₁ b) :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp ha').right).right b hadj
          have := Fin.lt_def.mp hlt
          have := hge3 a ha'
          omega
        · have hlt : e (σ₁ a) < e (σ₁ b) :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp ha').right).right b hadj
          have := Fin.lt_def.mp hlt
          have := hge3 a ha'
          omega
        · exact isIndepSet_permMinIndep G e σ₁ (Finset.mem_erase.mp ha').right
            (Finset.mem_erase.mp hb').right hab hadj
    have hJ_card : J.card = maxIndepCard G + 1 := by
      have hu_ne : u ∉ insert w ((permMinIndep G e σ₁).erase v) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨huw, fun h => hu_not h.right⟩
      have hw_ne : w ∉ (permMinIndep G e σ₁).erase v :=
        fun h => hw_not (Finset.mem_erase.mp h).right
      have hpos : 1 ≤ (permMinIndep G e σ₁).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
      rw [Finset.card_insert_of_notMem hu_ne, Finset.card_insert_of_notMem hw_ne,
        Finset.card_erase_of_mem hv_mem]
      omega
    have hle := (maxIndepCard_and_maxCliqueCard_spec G).right.left J hJ_indep
    omega
  · intro htrans
    let cl : V → Finset V := fun v => insert v (G.neighborFinset v)
    have hcl_eq : ∀ u v : V, u ∈ cl v → cl u = cl v := by
      intro u v huv
      ext w
      simp only [cl, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at huv ⊢
      rcases huv with rfl | hvu
      · exact Iff.rfl
      · constructor
        · rintro (rfl | huw)
          · exact Or.inr hvu
          · by_cases hwv : w = v
            · exact Or.inl hwv
            · exact Or.inr (htrans v u w hvu huw (Ne.symm hwv))
        · rintro (rfl | hvw)
          · exact Or.inr hvu.symm
          · by_cases hwu : w = u
            · exact Or.inl hwu
            · exact Or.inr (htrans u v w hvu.symm hvw (Ne.symm hwu))
    let K : Finset (Finset V) := Finset.univ.image cl
    have hsum_K : ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ = (K.card : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := cl) (t := K) (fun v _ => Finset.mem_image_of_mem cl (Finset.mem_univ v))]
      have hfiber : ∀ A ∈ K, ∑ v ∈ Finset.univ.filter (fun v => cl v = A),
          ((G.degree v + 1 : ℚ))⁻¹ = 1 := by
        intro A hA
        obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hA
        have hfilt : Finset.univ.filter (fun v => cl v = cl v₀) = cl v₀ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            rw [← h]
            exact Finset.mem_insert_self u _
          · exact hcl_eq u v₀
        rw [hfilt]
        have hterm : ∀ u ∈ cl v₀, ((G.degree u + 1 : ℚ))⁻¹ = ((cl v₀).card : ℚ)⁻¹ := by
          intro u hu
          have hdeg : G.degree u + 1 = (cl u).card :=
            (Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u)).symm
          rw [← hcl_eq u v₀ hu]
          exact_mod_cast congrArg (fun k : ℕ => (k : ℚ)⁻¹) hdeg
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hne : ((cl v₀).card : ℚ) ≠ 0 := by
          have : 0 < (cl v₀).card := Finset.card_pos.mpr ⟨v₀, Finset.mem_insert_self v₀ _⟩
          positivity
        exact mul_inv_cancel₀ hne
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmax_le : maxIndepCard G ≤ K.card := by
      obtain ⟨S, hS_indep, hS_card⟩ := (maxIndepCard_and_maxCliqueCard_spec G).left
      rw [← hS_card]
      have hinj : Set.InjOn cl (S : Set V) := by
        intro u hu v hv heq
        have huv : u ∈ cl v := by
          rw [← heq]
          exact Finset.mem_insert_self u _
        simp only [cl, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at huv
        rcases huv with rfl | hvu
        · rfl
        · exact by_contra fun hne => hS_indep hv hu (Ne.symm hne) hvu
      calc
        S.card = (S.image cl).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ K.card := Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ S))
    have hle1 : (K.card : ℚ) ≤ (maxIndepCard G : ℚ) := by
      rw [← hsum_K]
      exact caro_wei_le_maxIndepCard G
    have hle2 : (maxIndepCard G : ℚ) ≤ (K.card : ℚ) := by exact_mod_cast hmax_le
    rw [hsum_K]
    exact le_antisymm hle1 hle2

/-- Dual Caro–Wei equality characterization: `∑ v, (|V| - deg v)⁻¹ = ω(G)` iff `G` is complete
multipartite (`G.IsCompleteMultipartite`). -/
theorem caro_wei_eq_maxCliqueCard_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ = (maxCliqueCard G : ℚ)) ↔
      G.IsCompleteMultipartite := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  obtain ⟨hcard_eq, hsum_eq⟩ := maxIndepCard_compl_and_sum G
  rw [← hsum_eq, ← hcard_eq, caro_wei_eq_maxIndepCard_iff Gᶜ]
  constructor
  · intro h
    refine ⟨fun u v w hnuv hnvw => ?_⟩
    by_cases huv : u = v
    · exact huv ▸ hnvw
    · by_cases hvw : v = w
      · exact hvw ▸ hnuv
      · by_cases huw : u = w
        · exact huw ▸ G.loopless.irrefl u
        · exact (h u v w ⟨huv, hnuv⟩ ⟨hvw, hnvw⟩ huw).right
  · intro h u v w huv hvw huw
    exact ⟨huw, h.trans u v w huv.right hvw.right⟩

/-! ### 2. Erdős (1970) degree majorization with equality rigidity -/

private lemma erdos_degree_majorization_aux : ∀ (r' : ℕ) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree (r' + 2) →
    ∃ c : V → Fin (r' + 1),
      (∀ v : V, G.degree v ≤ ((⊤ : SimpleGraph (Fin (r' + 1))).comap c).degree v) ∧
      ((∀ v : V, G.degree v = ((⊤ : SimpleGraph (Fin (r' + 1))).comap c).degree v) →
        G = (⊤ : SimpleGraph (Fin (r' + 1))).comap c)
  | 0, V, _, G, _, hcf => by
    let _ : DecidableEq V := Classical.decEq V
    have hbot : ∀ u v : V, ¬ G.Adj u v := by
      intro u v hadj
      have hne : u ≠ v := G.ne_of_adj hadj
      refine hcf {u, v} ⟨?_, Finset.card_pair hne⟩
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hab rfl).elim
    refine ⟨fun _ => (0 : Fin 1), ?_, ?_⟩
    · intro v
      have hdeg : G.degree v = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hbot v w ((G.mem_neighborFinset v w).mp hw)
      omega
    · intro _
      ext u v
      simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq, not_true_eq_false, iff_false]
      exact hbot u v
  | r' + 1, V, _, G, _, hcf => by
    let _ : DecidableEq V := Classical.decEq V
    by_cases hne : Nonempty V
    · obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
        (fun v => G.degree v) Finset.univ_nonempty
      let A : Finset V := G.neighborFinset v₀
      let B : Finset V := Finset.univ \ A
      let _ : DecidableRel (G.induce (A : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
      have hGA_cf : (G.induce (A : Set V)).CliqueFree (r' + 2) := by
        intro s ⟨hs_cl, hs_card⟩
        let t : Finset V := insert v₀ (s.map (Function.Embedding.subtype _))
        have hv0_not : v₀ ∉ s.map (Function.Embedding.subtype _) := by
          intro hmem
          obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
          exact G.loopless.irrefl v₀ (ha ▸ (G.mem_neighborFinset v₀ a.val).mp a.property)
        refine hcf t ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [t, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
            Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
          rcases hx with rfl | ⟨a, ha, rfl⟩
          · rcases hy with rfl | ⟨b, hb, rfl⟩
            · exact (hxy rfl).elim
            · exact (G.mem_neighborFinset _ _).mp b.property
          · rcases hy with rfl | ⟨b, hb, rfl⟩
            · exact ((G.mem_neighborFinset _ _).mp a.property).symm
            · exact hs_cl ha hb (fun h => hxy (congrArg Subtype.val h))
        · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, hs_card]
      obtain ⟨cA, hcA_le, hcA_eq⟩ :=
        erdos_degree_majorization_aux r' (G.induce (A : Set V)) hGA_cf
      let c : V → Fin (r' + 2) := fun v =>
        if h : v ∈ A then (cA ⟨v, h⟩).castSucc else Fin.last (r' + 1)
      let M : SimpleGraph V := (⊤ : SimpleGraph (Fin (r' + 2))).comap c
      let MA : SimpleGraph {x : V // x ∈ (A : Set V)} :=
        (⊤ : SimpleGraph (Fin (r' + 1))).comap cA
      have hdegB : ∀ b ∈ B, M.degree b = A.card := by
        intro b hb
        have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).right
        have hnb : M.neighborFinset b = A := by
          ext w
          rw [M.mem_neighborFinset]
          change c b ≠ c w ↔ w ∈ A
          by_cases hwA : w ∈ A
          · simp only [c, hbA, hwA, ↓reduceDIte, iff_true]
            exact (Fin.castSucc_lt_last _).ne'
          · simp only [c, hbA, hwA, ↓reduceDIte, ne_eq, not_true_eq_false]
        rw [SimpleGraph.degree, hnb]
      have hdegA_mp : ∀ (a : {x : V // x ∈ A}), M.degree a.val = B.card + MA.degree a := by
        intro a
        have hdisj : Disjoint B (M.neighborFinset a.val ∩ A) :=
          Finset.disjoint_left.mpr fun w hwB hwIA =>
            (Finset.mem_sdiff.mp hwB).right (Finset.mem_inter.mp hwIA).right
        have hunion : M.neighborFinset a.val = B ∪ (M.neighborFinset a.val ∩ A) := by
          ext w
          rw [Finset.mem_union, Finset.mem_inter, M.mem_neighborFinset]
          change c a.val ≠ c w ↔ w ∈ B ∨ c a.val ≠ c w ∧ w ∈ A
          by_cases hwA : w ∈ A
          · have hwB : w ∉ B := fun h => (Finset.mem_sdiff.mp h).right hwA
            simp only [hwB, hwA, false_or, and_true]
          · have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩
            simp only [hwB, true_or, iff_true, c, a.property, hwA, ↓reduceDIte]
            exact (Fin.castSucc_lt_last _).ne
        have hcardA : (M.neighborFinset a.val ∩ A).card = MA.degree a := by
          rw [SimpleGraph.degree]
          refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).right⟩) ?_ ?_ ?_
          · intro w hw
            have hwA : w ∈ A := (Finset.mem_inter.mp hw).right
            have hadj := (M.mem_neighborFinset a.val w).mp (Finset.mem_inter.mp hw).left
            simp only [M, SimpleGraph.comap_adj, SimpleGraph.top_adj, c, a.property, hwA,
              ↓reduceDIte, ne_eq, Fin.castSucc_inj] at hadj
            exact (MA.mem_neighborFinset a ⟨w, hwA⟩).mpr hadj
          · intro _ _ _ _ h
            exact congrArg Subtype.val h
          · intro b hb
            refine ⟨b.val, Finset.mem_inter.mpr ⟨?_, b.property⟩, rfl⟩
            have hadj := (MA.mem_neighborFinset a b).mp hb
            rw [M.mem_neighborFinset]
            change c a.val ≠ c b.val
            have haA : a.val ∈ A := a.property
            have hbA : b.val ∈ A := b.property
            simp only [c, haA, hbA, ↓reduceDIte, ne_eq, Fin.castSucc_inj]
            exact hadj
        rw [SimpleGraph.degree, hunion, Finset.card_union_of_disjoint hdisj, hcardA]
      have hdegA_G : ∀ (a : {x : V // x ∈ A}),
          G.degree a.val = (G.neighborFinset a.val ∩ B).card + (G.induce (A : Set V)).degree a := by
        intro a
        have hdisj : Disjoint (G.neighborFinset a.val ∩ B) (G.neighborFinset a.val ∩ A) :=
          Finset.disjoint_left.mpr fun w hwB hwA =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwB).right).right
              (Finset.mem_inter.mp hwA).right
        have hunion : G.neighborFinset a.val =
            (G.neighborFinset a.val ∩ B) ∪ (G.neighborFinset a.val ∩ A) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_inter, B, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          tauto
        have hcardGA : (G.neighborFinset a.val ∩ A).card = (G.induce (A : Set V)).degree a := by
          rw [SimpleGraph.degree]
          refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).right⟩) ?_ ?_ ?_
          · intro w hw
            exact ((G.induce (A : Set V)).mem_neighborFinset a
              ⟨w, (Finset.mem_inter.mp hw).right⟩).mpr
              ((G.mem_neighborFinset a.val w).mp (Finset.mem_inter.mp hw).left)
          · intro _ _ _ _ h
            exact congrArg Subtype.val h
          · intro b hb
            exact ⟨b.val, Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset a.val b.val).mpr
                (((G.induce (A : Set V)).mem_neighborFinset a b).mp hb),
                b.property⟩, rfl⟩
        conv_lhs => rw [SimpleGraph.degree, hunion, Finset.card_union_of_disjoint hdisj, hcardGA]
      refine ⟨c, ?_, ?_⟩
      · intro v
        by_cases hvA : v ∈ A
        · rw [hdegA_G ⟨v, hvA⟩, hdegA_mp ⟨v, hvA⟩]
          exact Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) (hcA_le ⟨v, hvA⟩)
        · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
          rw [hdegB v hvB]
          exact hv₀_max v (Finset.mem_univ v)
      · intro hdeq
        have hGA_deq : ∀ a : {x : V // x ∈ A}, (G.induce (A : Set V)).degree a = MA.degree a := by
          intro a
          have h1 := hdeq a.val
          rw [hdegA_G a, hdegA_mp a] at h1
          have h2 : (G.neighborFinset a.val ∩ B).card ≤ B.card :=
            Finset.card_le_card Finset.inter_subset_right
          have h3 : (G.induce (A : Set V)).degree a ≤ MA.degree a := hcA_le a
          omega
        have hGA_eq : G.induce (A : Set V) = MA := hcA_eq hGA_deq
        have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
          intro a ha b hb
          have h1 := hdeq a
          rw [hdegA_G ⟨a, ha⟩, hdegA_mp ⟨a, ha⟩, hGA_deq ⟨a, ha⟩] at h1
          have hcard : (G.neighborFinset a ∩ B).card = B.card := Nat.add_right_cancel h1
          have heq : G.neighborFinset a ∩ B = B :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hcard.symm)
          have hb' : b ∈ G.neighborFinset a ∩ B := heq.symm ▸ hb
          exact (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp hb').left
        have hB_nb : ∀ b ∈ B, G.neighborFinset b = A := by
          intro b hb
          have hsub : A ⊆ G.neighborFinset b := fun a ha =>
            (G.mem_neighborFinset b a).mpr (hAB_adj a ha b hb).symm
          have hcard : (G.neighborFinset b).card = A.card := by
            rw [← SimpleGraph.degree, hdeq b, hdegB b hb]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
        ext u v
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · have h := congrFun (congrFun (congrArg SimpleGraph.Adj hGA_eq) ⟨u, huA⟩) ⟨v, hvA⟩
          simp only [MA, SimpleGraph.comap_adj, SimpleGraph.top_adj, c, huA, hvA, ↓reduceDIte,
            ne_eq, Fin.castSucc_inj] at h ⊢
          exact iff_of_eq h
        · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
          change G.Adj u v ↔ c u ≠ c v
          simp only [c, huA, hvA, ↓reduceDIte]
          exact iff_of_true (hAB_adj u huA v hvB) (Fin.castSucc_lt_last _).ne
        · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
          change G.Adj u v ↔ c u ≠ c v
          simp only [c, huA, hvA, ↓reduceDIte]
          exact iff_of_true (hAB_adj v hvA u huB).symm (Fin.castSucc_lt_last _).ne'
        · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
          change G.Adj u v ↔ c u ≠ c v
          simp only [c, huA, hvA, ↓reduceDIte, ne_eq, not_true_eq_false, iff_false]
          intro hadj
          have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
          rw [hB_nb u huB] at hv_mem
          exact hvA hv_mem
    · rw [not_nonempty_iff] at hne
      refine ⟨fun v => hne.elim v, fun v => hne.elim v, fun _ => ?_⟩
      ext u
      exact hne.elim u

/-- P. Erdős's (1970) degree-majorization lemma with degree-equality rigidity: every `K_{r+1}`-free
graph (`1 ≤ r`) is vertexwise degree-majorized by a complete `r`-partite graph
`(⊤ : SimpleGraph (Fin r)).comap c` on the same vertex set, and vertexwise degree equality forces
`G = (⊤ : SimpleGraph (Fin r)).comap c`. -/
theorem erdos_degree_majorization {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    ∃ c : V → Fin r,
      (∀ v : V, G.degree v ≤ ((⊤ : SimpleGraph (Fin r)).comap c).degree v) ∧
      ((∀ v : V, G.degree v = ((⊤ : SimpleGraph (Fin r)).comap c).degree v) →
        G = (⊤ : SimpleGraph (Fin r)).comap c) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact erdos_degree_majorization_aux r' G hcf

/-! ### 3. Moon & Moser's (1965) sharp maximal-clique theorem and extremal classification -/

/-- Moon–Moser (1965) sharp bound `1, 1, 2, 3, 4, 6, 9, 12, 18, 27, 36, …` on the number of
maximal cliques (and maximal independent sets) in an `n`-vertex simple graph. -/
@[expose] def moonMoserBound (n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else if n % 3 = 0 then 3 ^ (n / 3)
  else if n % 3 = 1 then 4 * 3 ^ (n / 3 - 1)
  else 2 * 3 ^ (n / 3)

/-- Computable finset of all inclusion-maximal cliques of `G`. -/
@[expose] def maximalCliquesFinset {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V =>
    G.IsClique (S : Set V) ∧ ∀ v : V, v ∉ S → ¬ G.IsClique ((insert v S : Finset V) : Set V)

/-- Computable finset of all inclusion-maximal independent sets of `G`. -/
@[expose] def maximalIndepFinset {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V =>
    G.IsIndepSet (S : Set V) ∧ ∀ v : V, v ∉ S → ¬ G.IsIndepSet ((insert v S : Finset V) : Set V)

/-- Bridge between computable `maximalCliquesFinset G` and Mathlib's `Maximal G.IsClique`. -/
theorem mem_maximalCliquesFinset_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    S ∈ maximalCliquesFinset G ↔ Maximal G.IsClique (S : Set V) := by
  simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.isMaximalClique_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun t ht hSt v hvt => ?_⟩
    by_contra hvS
    have hsub : ((insert v S : Finset V) : Set V) ⊆ t := by
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hxS
      · exact hvt
      · exact hSt hxS
    exact hmax v hvS (ht.subset hsub)
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun v hvS hins => ?_⟩
    have hsub : (S : Set V) ⊆ ((insert v S : Finset V) : Set V) :=
      Finset.coe_subset.mpr (Finset.subset_insert v S)
    exact hvS (hmax ((insert v S : Finset V) : Set V) hins hsub
      (Finset.mem_coe.mpr (Finset.mem_insert_self v S)))

/-- Bridge between computable `maximalIndepFinset G` and Mathlib's `Maximal G.IsIndepSet`. -/
theorem mem_maximalIndepFinset_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    S ∈ maximalIndepFinset G ↔ Maximal G.IsIndepSet (S : Set V) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  have heq : maximalIndepFinset G = maximalCliquesFinset Gᶜ := by
    ext T
    simp only [maximalIndepFinset, maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.isClique_compl]
  rw [heq, mem_maximalCliquesFinset_iff, SimpleGraph.isMaximalClique_compl]

/-- Canonical part index partitioning `Fin n` into parts of size `3` (with one part of size `4`
when `n ≡ 1 (mod 3)` and `n ≥ 4`, one part of size `2` when `n ≡ 2 (mod 3)`, one part of size `1`
at `n = 1`, and `0` parts at `n = 0`). -/
@[expose] def moonMoserPart (n : ℕ) (u : Fin n) : ℕ :=
  if n % 3 = 1 ∧ 4 ≤ n then
    if u.val < 4 then 0 else (u.val - 4) / 3 + 1
  else u.val / 3

/-- Canonical complete multipartite Moon–Moser graph achieving `moonMoserBound n` maximal cliques
for every `n : ℕ` (for `n = 3 * k`, the complete `k`-partite graph `K_{3, …, 3}`). -/
@[expose] def moonMoserExtremalGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := moonMoserPart n u ≠ moonMoserPart n v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Computable decidability of adjacency in `moonMoserExtremalGraph n`. -/
instance instDecidableRelMoonMoserExtremalGraph (n : ℕ) :
    DecidableRel (moonMoserExtremalGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (moonMoserPart n u ≠ moonMoserPart n v))

/-- Complement of `moonMoserExtremalGraph n` (disjoint union of cliques; for `n = 3 * k`, `k`
disjoint triangles `k K_3`), achieving `moonMoserBound n` maximal independent sets for all `n`. -/
@[expose] def moonMoserIndepGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ moonMoserPart n u = moonMoserPart n v
  symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.symm⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidability of adjacency in `moonMoserIndepGraph n`. -/
instance instDecidableRelMoonMoserIndepGraph (n : ℕ) :
    DecidableRel (moonMoserIndepGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ moonMoserPart n u = moonMoserPart n v))

private lemma moonMoserBound_mul_three {k : ℕ} (hk : 1 ≤ k) :
    moonMoserBound (3 * k) = 3 ^ k := by
  unfold moonMoserBound
  have h1 : ¬ 3 * k ≤ 1 := by omega
  have hmod : (3 * k) % 3 = 0 := by omega
  have hdiv : (3 * k) / 3 = k := by omega
  simp only [h1, hmod, hdiv, ↓reduceIte]

private lemma moonMoserBound_mul_three_add_one {k : ℕ} (hk : 1 ≤ k) :
    moonMoserBound (3 * k + 1) = 4 * 3 ^ (k - 1) := by
  unfold moonMoserBound
  have h1 : ¬ 3 * k + 1 ≤ 1 := by omega
  have hmod : (3 * k + 1) % 3 = 1 := by omega
  have hdiv : (3 * k + 1) / 3 = k := by omega
  simp only [h1, hmod, hdiv, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0)]

private lemma moonMoserBound_mul_three_add_two (k : ℕ) :
    moonMoserBound (3 * k + 2) = 2 * 3 ^ k := by
  unfold moonMoserBound
  have h1 : ¬ 3 * k + 2 ≤ 1 := by omega
  have hmod : (3 * k + 2) % 3 = 2 := by omega
  have hdiv : (3 * k + 2) / 3 = k := by omega
  simp only [h1, hmod, hdiv, ↓reduceIte, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]

private lemma nat_mod_three_cases (n : ℕ) :
    ∃ k : ℕ, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
  ⟨n / 3, by omega⟩

private lemma moonMoserBound_pos (n : ℕ) : 1 ≤ moonMoserBound n := by
  unfold moonMoserBound
  split_ifs
  · omega
  · exact Nat.one_le_pow _ _ (by omega)
  · have : 1 ≤ 3 ^ (n / 3 - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  · have : 1 ≤ 3 ^ (n / 3) := Nat.one_le_pow _ _ (by omega)
    omega

private lemma moonMoserBound_add_three (m : ℕ) :
    3 * moonMoserBound m ≤ moonMoserBound (m + 3) := by
  match m with
  | 0 => decide
  | 1 => decide
  | m' + 2 =>
    obtain ⟨k, h | h | h⟩ := nat_mod_three_cases (m' + 2)
    · rw [h, show 3 * k + 3 = 3 * (k + 1) by omega,
        moonMoserBound_mul_three (by omega), moonMoserBound_mul_three (by omega), pow_succ']
    · rw [h, show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by omega,
        moonMoserBound_mul_three_add_one (by omega),
        moonMoserBound_mul_three_add_one (by omega),
        show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
      omega
    · rw [h, show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega,
        moonMoserBound_mul_three_add_two, moonMoserBound_mul_three_add_two, pow_succ']
      omega

private lemma moonMoserBound_lt_succ {m : ℕ} (hm : 1 ≤ m) :
    moonMoserBound m < moonMoserBound (m + 1) := by
  match m with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | m' + 4 =>
    obtain ⟨k, h | h | h⟩ := nat_mod_three_cases (m' + 4)
    · rw [h, moonMoserBound_mul_three (by omega), moonMoserBound_mul_three_add_one (by omega)]
      have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    · rw [h, show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        moonMoserBound_mul_three_add_one (by omega), moonMoserBound_mul_three_add_two]
      have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    · rw [h, show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
        moonMoserBound_mul_three_add_two, moonMoserBound_mul_three (by omega), pow_succ']
      have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
      omega

private lemma moonMoserBound_mono {a b : ℕ} (h : a ≤ b) :
    moonMoserBound a ≤ moonMoserBound b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact le_rfl
    · have hle : a ≤ b := by omega
      have hstep : moonMoserBound b ≤ moonMoserBound (b + 1) := by
        by_cases hb : b = 0
        · subst hb; decide
        · exact le_of_lt (moonMoserBound_lt_succ (by omega))
      exact le_trans (ih hle) hstep

private lemma moonMoserBound_strictMono_of_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    moonMoserBound a < moonMoserBound b :=
  lt_of_lt_of_le (moonMoserBound_lt_succ ha) (moonMoserBound_mono (by omega))

private lemma moonMoserBound_two_mul (n : ℕ) (hn : 2 ≤ n) :
    2 * moonMoserBound (n - 2) ≤ moonMoserBound n := by
  match n with
  | 0 | 1 => omega
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | n' + 5 =>
    obtain ⟨k, h | h | h⟩ := nat_mod_three_cases (n' + 5)
    · rw [h, show 3 * k - 2 = 3 * (k - 1) + 1 by omega,
        moonMoserBound_mul_three (by omega), moonMoserBound_mul_three_add_one (by omega)]
      conv_rhs => rw [show k = (k - 1 - 1) + 2 by omega, pow_add, show (3 ^ 2 : ℕ) = 9 by decide]
      omega
    · rw [h, show 3 * k + 1 - 2 = 3 * (k - 1) + 2 by omega,
        moonMoserBound_mul_three_add_one (by omega), moonMoserBound_mul_three_add_two]
      omega
    · rw [h, show 3 * k + 2 - 2 = 3 * k by omega,
        moonMoserBound_mul_three (by omega), moonMoserBound_mul_three_add_two]

private lemma moonMoserBound_four_mul (n : ℕ) (hn : 4 ≤ n) :
    4 * moonMoserBound (n - 4) ≤ moonMoserBound n := by
  match n with
  | 0 | 1 | 2 | 3 => omega
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | n' + 7 =>
    obtain ⟨k, h | h | h⟩ := nat_mod_three_cases (n' + 7)
    · rw [h, show 3 * k - 4 = 3 * (k - 2) + 2 by omega,
        moonMoserBound_mul_three (by omega), moonMoserBound_mul_three_add_two]
      conv_rhs => rw [show k = (k - 2) + 2 by omega, pow_add, show (3 ^ 2 : ℕ) = 9 by decide]
      omega
    · rw [h, show 3 * k + 1 - 4 = 3 * (k - 1) by omega,
        moonMoserBound_mul_three (by omega), moonMoserBound_mul_three_add_one (by omega)]
    · rw [h, show 3 * k + 2 - 4 = 3 * (k - 1) + 1 by omega,
        moonMoserBound_mul_three_add_one (by omega), moonMoserBound_mul_three_add_two]
      conv_rhs => rw [show k = (k - 1 - 1) + 2 by omega, pow_add, show (3 ^ 2 : ℕ) = 9 by decide]
      omega

private lemma moonMoserBound_branch : ∀ (s n : ℕ), 1 ≤ s → s ≤ n →
    s * moonMoserBound (n - s) ≤ moonMoserBound n := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro n hs hsn
    match s with
    | 0 => omega
    | 1 =>
      rw [one_mul]
      exact moonMoserBound_mono (by omega)
    | 2 => exact moonMoserBound_two_mul n (by omega)
    | 3 =>
      have h := moonMoserBound_add_three (n - 3)
      have heq : n - 3 + 3 = n := by omega
      rwa [heq] at h
    | 4 => exact moonMoserBound_four_mul n (by omega)
    | s' + 5 =>
      have h1 : s' + 5 < 3 * (s' + 2) := by omega
      have hstep : 3 * moonMoserBound (n - (s' + 5)) ≤ moonMoserBound (n - (s' + 2)) := by
        have h := moonMoserBound_add_three (n - (s' + 5))
        have heq : n - (s' + 5) + 3 = n - (s' + 2) := by omega
        rwa [heq] at h
      have hih : (s' + 2) * moonMoserBound (n - (s' + 2)) ≤ moonMoserBound n :=
        ih (s' + 2) (by omega) n (by omega) (by omega)
      calc
        (s' + 5) * moonMoserBound (n - (s' + 5))
            ≤ 3 * (s' + 2) * moonMoserBound (n - (s' + 5)) :=
              Nat.mul_le_mul_right _ (le_of_lt h1)
        _ = (s' + 2) * (3 * moonMoserBound (n - (s' + 5))) := by ring
        _ ≤ (s' + 2) * moonMoserBound (n - (s' + 2)) := Nat.mul_le_mul_left _ hstep
        _ ≤ moonMoserBound n := hih

private lemma moonMoserBound_branch_lt_three_mul {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsn : s ≤ 3 * k) (hs3 : s ≠ 3) :
    s * moonMoserBound (3 * k - s) < moonMoserBound (3 * k) := by
  match s with
  | 0 => omega
  | 1 =>
    rw [one_mul]
    have hlt := moonMoserBound_lt_succ (m := 3 * k - 1) (by omega)
    have heq : 3 * k - 1 + 1 = 3 * k := by omega
    rwa [heq] at hlt
  | 2 =>
    by_cases hk1 : k = 1
    · subst hk1; decide
    · rw [show 3 * k - 2 = 3 * (k - 1) + 1 by omega,
        moonMoserBound_mul_three hk, moonMoserBound_mul_three_add_one (by omega)]
      conv_rhs => rw [show k = (k - 1 - 1) + 2 by omega, pow_add, show (3 ^ 2 : ℕ) = 9 by decide]
      have hpos : 1 ≤ 3 ^ (k - 1 - 1) := Nat.one_le_pow _ _ (by omega)
      omega
  | 3 => exact (hs3 rfl).elim
  | 4 =>
    by_cases hk2 : k = 2
    · subst hk2; decide
    · rw [show 3 * k - 4 = 3 * (k - 2) + 2 by omega,
        moonMoserBound_mul_three hk, moonMoserBound_mul_three_add_two]
      conv_rhs => rw [show k = (k - 2) + 2 by omega, pow_add, show (3 ^ 2 : ℕ) = 9 by decide]
      have hpos : 1 ≤ 3 ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
      omega
  | s' + 5 =>
    have h1 : s' + 5 < 3 * (s' + 2) := by omega
    have hpos : 0 < moonMoserBound (3 * k - (s' + 5)) := moonMoserBound_pos _
    have hlt : (s' + 5) * moonMoserBound (3 * k - (s' + 5)) <
        3 * (s' + 2) * moonMoserBound (3 * k - (s' + 5)) :=
      Nat.mul_lt_mul_of_pos_right h1 hpos
    have hstep : 3 * moonMoserBound (3 * k - (s' + 5)) ≤ moonMoserBound (3 * k - (s' + 2)) := by
      have h := moonMoserBound_add_three (3 * k - (s' + 5))
      have heq : 3 * k - (s' + 5) + 3 = 3 * k - (s' + 2) := by omega
      rwa [heq] at h
    have hbr : (s' + 2) * moonMoserBound (3 * k - (s' + 2)) ≤ moonMoserBound (3 * k) :=
      moonMoserBound_branch (s' + 2) (3 * k) (by omega) (by omega)
    calc
      (s' + 5) * moonMoserBound (3 * k - (s' + 5))
          < 3 * (s' + 2) * moonMoserBound (3 * k - (s' + 5)) := hlt
      _ = (s' + 2) * (3 * moonMoserBound (3 * k - (s' + 5))) := by ring
      _ ≤ (s' + 2) * moonMoserBound (3 * k - (s' + 2)) := Nat.mul_le_mul_left _ hstep
      _ ≤ moonMoserBound (3 * k) := hbr

private lemma exists_maximalIndepFinset_superset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    ∃ I ∈ maximalIndepFinset G, S ⊆ I := by
  let C : Finset (Finset V) :=
    Finset.univ.filter fun T : Finset V => G.IsIndepSet (T : Set V) ∧ S ⊆ T
  have hCne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, Finset.Subset.refl S⟩⟩
  obtain ⟨I, hI, hImax⟩ := Finset.exists_max_image C Finset.card hCne
  have hI' := (Finset.mem_filter.mp hI).right
  refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI'.left, fun v hv hins => ?_⟩, hI'.right⟩
  have hinsC : insert v I ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins, Finset.Subset.trans hI'.right
      (Finset.subset_insert v I)⟩
  have hle := hImax (insert v I) hinsC
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

private lemma card_filter_mem_maximalIndepFinset_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel
      (G.induce ((Finset.univ \ insert u (G.neighborFinset u) : Finset V) : Set V)).Adj] :
    ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
      (maximalIndepFinset
        (G.induce ((Finset.univ \ insert u (G.neighborFinset u) : Finset V) : Set V))).card := by
  let W : Finset V := Finset.univ \ insert u (G.neighborFinset u)
  let φ : Finset V → Finset {x : V // x ∈ W} := fun I => (I.erase u).subtype (fun x => x ∈ W)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro I hI
    have hI' := Finset.mem_filter.mp hI
    have hImax := (Finset.mem_filter.mp hI'.left).right
    have huI : u ∈ I := hI'.right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro a ha b hb hab hadj
      have ha' := Finset.mem_erase.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp ha))
      have hb' := Finset.mem_erase.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp hb))
      exact hImax.left ha'.right hb'.right (fun h => hab (Subtype.ext h)) hadj
    · intro w hw hins
      have hwW : w.val ∈ W := w.property
      have hw_not_nb : w.val ≠ u ∧ ¬ G.Adj u w.val := by
        have hnot := (Finset.mem_sdiff.mp hwW).right
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hnot
        exact hnot
      have hw_notI : w.val ∉ I := by
        intro hwI
        have hmem : w ∈ φ I :=
          Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hw_not_nb.left, hwI⟩)
        exact hw hmem
      refine hImax.right w.val hw_notI ?_
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxI
      · rcases hy with rfl | hyI
        · exact hxy rfl
        · by_cases hyu : y = u
          · subst hyu; exact hw_not_nb.right hadj.symm
          · have hyW : y ∈ W := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
              exact ⟨hyu, hImax.left huI hyI (Ne.symm hyu)⟩
            have hyφ : (⟨y, hyW⟩ : {x : V // x ∈ W}) ∈ φ I :=
              Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hyu, hyI⟩)
            exact hins (Finset.mem_coe.mpr (Finset.mem_insert_self w _))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hyφ))
              (fun h => hxy (congrArg Subtype.val h)) hadj
      · rcases hy with rfl | hyI
        · by_cases hxu : x = u
          · subst hxu; exact hw_not_nb.right hadj
          · have hxW : x ∈ W := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
              exact ⟨hxu, hImax.left huI hxI (Ne.symm hxu)⟩
            have hxφ : (⟨x, hxW⟩ : {x : V // x ∈ W}) ∈ φ I :=
              Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxu, hxI⟩)
            exact hins (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxφ))
              (Finset.mem_coe.mpr (Finset.mem_insert_self w _))
              (fun h => hxy (congrArg Subtype.val h)) hadj
        · exact hImax.left hxI hyI hxy hadj
  · intro I₁ hI₁ I₂ hI₂ heq
    have h1 := Finset.mem_filter.mp hI₁
    have h2 := Finset.mem_filter.mp hI₂
    have h1max := (Finset.mem_filter.mp h1.left).right
    have h2max := (Finset.mem_filter.mp h2.left).right
    ext x
    by_cases hxu : x = u
    · subst hxu; exact iff_of_true h1.right h2.right
    · constructor
      · intro hx1
        have hxW : x ∈ W := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
          exact ⟨hxu, h1max.left h1.right hx1 (Ne.symm hxu)⟩
        have hmem : (⟨x, hxW⟩ : {z : V // z ∈ W}) ∈ φ I₁ :=
          Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxu, hx1⟩)
        rw [heq] at hmem
        exact (Finset.mem_erase.mp (Finset.mem_subtype.mp hmem)).right
      · intro hx2
        have hxW : x ∈ W := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
          exact ⟨hxu, h2max.left h2.right hx2 (Ne.symm hxu)⟩
        have hmem : (⟨x, hxW⟩ : {z : V // z ∈ W}) ∈ φ I₂ :=
          Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxu, hx2⟩)
        rw [← heq] at hmem
        exact (Finset.mem_erase.mp (Finset.mem_subtype.mp hmem)).right

private lemma maximalIndepFinset_eq_biUnion_closedNb {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    maximalIndepFinset G =
      (insert v (G.neighborFinset v)).biUnion fun u =>
        (maximalIndepFinset G).filter fun I => u ∈ I := by
  ext I
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset]
  constructor
  · intro hI
    have hImax := (Finset.mem_filter.mp hI).right
    by_cases hvI : v ∈ I
    · exact ⟨v, Or.inl rfl, hI, hvI⟩
    · by_contra hnone
      push Not at hnone
      refine hImax.right v hvI ?_
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxI
      · rcases hy with rfl | hyI
        · exact hxy rfl
        · exact hnone y (Or.inr hadj) hI hyI
      · rcases hy with rfl | hyI
        · exact hnone x (Or.inr hadj.symm) hI hxI
        · exact hImax.left hxI hyI hxy hadj
  · rintro ⟨_, _, hI, _⟩
    exact hI

private lemma card_maximalIndepFinset_le_aux : ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → (maximalIndepFinset G).card ≤ moonMoserBound n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ hn
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hsub : maximalIndepFinset G ⊆ {∅} := by
        intro S _
        rw [Finset.mem_singleton]
        ext x
        exact hemp.elim x
      calc
        (maximalIndepFinset G).card ≤ ({∅} : Finset (Finset V)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton ∅
        _ = moonMoserBound 0 := by decide
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image (Finset.univ : Finset V)
        (fun w => G.degree w) Finset.univ_nonempty
      let Nv : Finset V := insert v (G.neighborFinset v)
      have hNv_card : Nv.card = G.degree v + 1 :=
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
      have hterm : ∀ u ∈ Nv,
          ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
            moonMoserBound (n - (G.degree v + 1)) := by
        intro u _
        let W : Finset V := Finset.univ \ insert u (G.neighborFinset u)
        let _ : DecidableRel (G.induce (W : Set V)).Adj :=
          fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
        have hW_card : Fintype.card {x : V // x ∈ W} = n - (G.degree u + 1) := by
          rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, hn, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hlt : n - (G.degree u + 1) < n := by omega
        have h1 := card_filter_mem_maximalIndepFinset_le G u
        have h2 := ih (n - (G.degree u + 1)) hlt (G.induce (W : Set V)) hW_card
        have h3 : moonMoserBound (n - (G.degree u + 1)) ≤
            moonMoserBound (n - (G.degree v + 1)) := by
          have hdeg : G.degree v ≤ G.degree u := hv_min u (Finset.mem_univ u)
          exact moonMoserBound_mono (by omega)
        exact le_trans (le_trans h1 h2) h3
      have hsn : G.degree v + 1 ≤ n := by
        rw [← hNv_card, ← hn]
        exact Finset.card_le_univ Nv
      calc
        (maximalIndepFinset G).card
            = (Nv.biUnion fun u => (maximalIndepFinset G).filter fun I => u ∈ I).card := by
              rw [← maximalIndepFinset_eq_biUnion_closedNb G v]
        _ ≤ ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Nv, moonMoserBound (n - (G.degree v + 1)) := Finset.sum_le_sum hterm
        _ = (G.degree v + 1) * moonMoserBound (n - (G.degree v + 1)) := by
              rw [Finset.sum_const, smul_eq_mul, hNv_card]
        _ ≤ moonMoserBound n := moonMoserBound_branch (G.degree v + 1) n (by omega) hsn

/-- Dual Moon–Moser upper bound on maximal independent sets (for all `n ≥ 0`). -/
theorem card_maximalIndepFinset_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (maximalIndepFinset G).card ≤ moonMoserBound (Fintype.card V) :=
  card_maximalIndepFinset_le_aux (Fintype.card V) G rfl

private lemma maximalIndepFinset_compl_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    maximalIndepFinset Gᶜ = maximalCliquesFinset G := by
  ext S
  simp only [maximalIndepFinset, maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ,
    true_and, SimpleGraph.isIndepSet_compl]

/-- J. W. Moon and L. Moser's (1965) universal upper bound on maximal cliques (for all `n ≥ 0`,
including `n = 0` and `n = 1`). -/
theorem card_maximalCliquesFinset_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (maximalCliquesFinset G).card ≤ moonMoserBound (Fintype.card V) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  rw [← maximalIndepFinset_compl_eq G]
  exact card_maximalIndepFinset_le Gᶜ

private lemma card_maximalCliquesFinset_of_part {n : ℕ} (p : Fin n → ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin n, G.Adj u v ↔ p u ≠ p v) :
    (maximalCliquesFinset G).card =
      ∏ c ∈ Finset.univ.image p, (Finset.univ.filter fun u : Fin n => p u = c).card := by
  let C : Finset ℕ := Finset.univ.image p
  let fib : {c : ℕ // c ∈ C} → Finset (Fin n) :=
    fun c => Finset.univ.filter fun u : Fin n => p u = c.val
  let P : Finset (∀ c : {c : ℕ // c ∈ C}, Fin n) := Fintype.piFinset fib
  have hP_card : P.card = ∏ c ∈ C, (Finset.univ.filter fun u : Fin n => p u = c).card := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_coe_sort C (fun c => (Finset.univ.filter fun u : Fin n => p u = c).card)
  rw [← hP_card]
  symm
  refine Finset.card_bij (fun f _ => Finset.univ.image f) ?_ ?_ ?_
  · intro f hf
    have hfp : ∀ c : {c : ℕ // c ∈ C}, p (f c) = c.val := fun c =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf c)).right
    simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      rw [hG, hfp c₁, hfp c₂]
      intro heq
      exact huv (congrArg f (Subtype.ext heq))
    · intro w hw hins
      let cw : {c : ℕ // c ∈ C} := ⟨p w, Finset.mem_image_of_mem p (Finset.mem_univ w)⟩
      have hfc_mem : f cw ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ cw)
      have hne : w ≠ f cw := fun heq => hw (heq ▸ hfc_mem)
      have hadj := hins (Finset.mem_coe.mpr (Finset.mem_insert_self w _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hfc_mem)) hne
      rw [hG, hfp cw] at hadj
      exact hadj rfl
  · intro f₁ hf₁ f₂ hf₂ heq
    have hf1p : ∀ c : {c : ℕ // c ∈ C}, p (f₁ c) = c.val := fun c =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₁ c)).right
    have hf2p : ∀ c : {c : ℕ // c ∈ C}, p (f₂ c) = c.val := fun c =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₂ c)).right
    funext c
    have hmem : f₁ c ∈ Finset.univ.image f₂ := by
      rw [← heq]
      exact Finset.mem_image_of_mem f₁ (Finset.mem_univ c)
    obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp hmem
    have hceq : c' = c := Subtype.ext (by rw [← hf2p c', hc', hf1p c])
    rw [← hc', hceq]
  · intro S hS
    simp only [maximalCliquesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hSmax := hS
    have hex : ∀ c : {c : ℕ // c ∈ C}, ∃ u ∈ S, p u = c.val := by
      intro c
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp c.property
      by_cases hwS : w ∈ S
      · exact ⟨w, hwS, hw⟩
      · by_contra hnone
        push Not at hnone
        refine hSmax.right w hwS ?_
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxS
        · rcases hy with rfl | hyS
          · exact (hxy rfl).elim
          · rw [hG, hw]
            exact Ne.symm (hnone y hyS)
        · rcases hy with rfl | hyS
          · rw [hG, hw]
            exact hnone x hxS
          · exact hSmax.left hxS hyS hxy
    let f : ∀ c : {c : ℕ // c ∈ C}, Fin n := fun c => Classical.choose (hex c)
    have hf_spec : ∀ c : {c : ℕ // c ∈ C}, f c ∈ S ∧ p (f c) = c.val :=
      fun c => Classical.choose_spec (hex c)
    refine ⟨f, Fintype.mem_piFinset.mpr fun c =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_spec c).right⟩, ?_⟩
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩
      exact (hf_spec c).left
    · intro huS
      let cu : {c : ℕ // c ∈ C} := ⟨p u, Finset.mem_image_of_mem p (Finset.mem_univ u)⟩
      refine ⟨cu, ?_⟩
      by_contra hne
      have hadj := hSmax.left (hf_spec cu).left huS hne
      rw [hG, (hf_spec cu).right] at hadj
      exact hadj rfl

private lemma card_moonMoserPart_fiber_div3 (n c : ℕ) (hnot : ¬ (n % 3 = 1 ∧ 4 ≤ n))
    (hc : c < n / 3) :
    (Finset.univ.filter fun u : Fin n => moonMoserPart n u = c).card = 3 := by
  have hpart : ∀ u : Fin n, moonMoserPart n u = u.val / 3 := by
    intro u
    simp only [moonMoserPart, hnot, ↓reduceIte]
  have hbij : (Finset.univ.filter fun u : Fin n => moonMoserPart n u = c).card =
      (Finset.univ : Finset (Fin 3)).card := by
    refine Finset.card_bij (fun u _ => ⟨u.val % 3, Nat.mod_lt u.val (by omega)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ h
      have hdiv₁ : u₁.val / 3 = c := by
        rw [← hpart u₁]
        exact (Finset.mem_filter.mp hu₁).right
      have hdiv₂ : u₂.val / 3 = c := by
        rw [← hpart u₂]
        exact (Finset.mem_filter.mp hu₂).right
      have hmod : u₁.val % 3 = u₂.val % 3 := congrArg (Fin.val (n := 3)) h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨3 * c + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
      · rw [hpart]
        dsimp only
        have hj : j.val < 3 := j.isLt
        omega
      · dsimp only
        have hj : j.val < 3 := j.isLt
        omega
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact sharpness of `moonMoserBound n` for EVERY `n : ℕ`, for both maximal cliques
(`moonMoserExtremalGraph n`) and maximal independent sets (`moonMoserIndepGraph n = ·ᶜ`). -/
theorem card_maximalCliquesFinset_extremal (n : ℕ) :
    (maximalCliquesFinset (moonMoserExtremalGraph n)).card = moonMoserBound n ∧
    (maximalIndepFinset (moonMoserIndepGraph n)).card = moonMoserBound n ∧
    moonMoserIndepGraph n = (moonMoserExtremalGraph n)ᶜ := by
  have hcompl : moonMoserIndepGraph n = (moonMoserExtremalGraph n)ᶜ := by
    ext u v
    simp only [moonMoserIndepGraph, moonMoserExtremalGraph, SimpleGraph.compl_adj, ne_eq, not_not]
  have hcl : (maximalCliquesFinset (moonMoserExtremalGraph n)).card = moonMoserBound n := by
    rw [card_maximalCliquesFinset_of_part (moonMoserPart n) (moonMoserExtremalGraph n)
      (fun _ _ => Iff.rfl)]
    match n with
    | 0 => decide
    | 1 => decide
    | n' + 2 =>
      set n := n' + 2
      have hn1 : ¬ n ≤ 1 := by omega
      have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · have hnot : ¬ (n % 3 = 1 ∧ 4 ≤ n) := by omega
        have himg : Finset.univ.image (moonMoserPart n) = Finset.range (n / 3) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
            moonMoserPart, hnot, ↓reduceIte]
          constructor
          · rintro ⟨u, rfl⟩; omega
          · intro hc; exact ⟨⟨3 * c, by omega⟩, by dsimp only; omega⟩
        rw [himg, Finset.prod_congr rfl fun c hc =>
          card_moonMoserPart_fiber_div3 n c hnot (Finset.mem_range.mp hc)]
        rw [Finset.prod_const, Finset.card_range]
        unfold moonMoserBound
        simp only [hn1, h0, ↓reduceIte]
      · have hcond : n % 3 = 1 ∧ 4 ≤ n := by omega
        have hpart1 : ∀ u : Fin n,
            moonMoserPart n u = if u.val < 4 then 0 else (u.val - 4) / 3 + 1 := by
          intro u
          simp only [moonMoserPart, hcond.left, hcond.right, and_self, ↓reduceIte]
        have himg : Finset.univ.image (moonMoserPart n) = Finset.range (n / 3) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, hpart1]
          constructor
          · rintro ⟨u, rfl⟩
            split_ifs <;> omega
          · intro hc
            by_cases hc0 : c = 0
            · subst hc0
              refine ⟨⟨0, by omega⟩, ?_⟩
              dsimp only
              simp only [(by decide : (0 : ℕ) < 4), ↓reduceIte]
            · refine ⟨⟨4 + 3 * (c - 1), by omega⟩, ?_⟩
              dsimp only
              have hge : ¬ 4 + 3 * (c - 1) < 4 := by omega
              simp only [hge, ↓reduceIte]
              omega
        have hfib0 : (Finset.univ.filter fun u : Fin n => moonMoserPart n u = 0).card = 4 := by
          have hbij : (Finset.univ.filter fun u : Fin n => moonMoserPart n u = 0).card =
              (Finset.univ : Finset (Fin 4)).card := by
            refine Finset.card_bij (fun u hu => ⟨u.val, by
              have hp := (Finset.mem_filter.mp hu).right
              rw [hpart1] at hp
              by_cases hlt : u.val < 4
              · exact hlt
              · simp only [hlt, ↓reduceIte] at hp
                omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val (n := 4)) h)
            · intro j _
              refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              rw [hpart1]
              dsimp only
              have hj : j.val < 4 := j.isLt
              simp only [hj, ↓reduceIte]
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hfib_pos : ∀ c ∈ Finset.Ico 1 (n / 3),
            (Finset.univ.filter fun u : Fin n => moonMoserPart n u = c).card = 3 := by
          intro c hc
          have hc1 : 1 ≤ c := (Finset.mem_Ico.mp hc).left
          have hck : c < n / 3 := (Finset.mem_Ico.mp hc).right
          have hbij : (Finset.univ.filter fun u : Fin n => moonMoserPart n u = c).card =
              (Finset.univ : Finset (Fin 3)).card := by
            refine Finset.card_bij (fun u _ => ⟨(u.val - 4) % 3, Nat.mod_lt _ (by omega)⟩)
              ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro u₁ hu₁ u₂ hu₂ h
              have hp₁ := (Finset.mem_filter.mp hu₁).right
              have hp₂ := (Finset.mem_filter.mp hu₂).right
              rw [hpart1] at hp₁ hp₂
              have hmod : (u₁.val - 4) % 3 = (u₂.val - 4) % 3 := congrArg (Fin.val (n := 3)) h
              split_ifs at hp₁ with hlt1
              · omega
              · split_ifs at hp₂ with hlt2
                · omega
                · exact Fin.ext (by omega)
            · intro j _
              have hj : j.val < 3 := j.isLt
              refine ⟨⟨4 + 3 * (c - 1) + j.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
              · rw [hpart1]
                dsimp only
                have hge : ¬ 4 + 3 * (c - 1) + j.val < 4 := by omega
                simp only [hge, ↓reduceIte]
                omega
              · dsimp only
                omega
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hrange : Finset.range (n / 3) = insert 0 (Finset.Ico 1 (n / 3)) := by
          ext c
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [himg, hrange, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega),
          hfib0, Finset.prod_congr rfl hfib_pos, Finset.prod_const, Nat.card_Ico]
        unfold moonMoserBound
        simp only [hn1, h1, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0)]
      · have hnot : ¬ (n % 3 = 1 ∧ 4 ≤ n) := by omega
        have himg : Finset.univ.image (moonMoserPart n) = Finset.range (n / 3 + 1) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
            moonMoserPart, hnot, ↓reduceIte]
          constructor
          · rintro ⟨u, rfl⟩; omega
          · intro hc; exact ⟨⟨3 * c, by omega⟩, by dsimp only; omega⟩
        have hfib_last :
            (Finset.univ.filter fun u : Fin n => moonMoserPart n u = n / 3).card = 2 := by
          have hbij : (Finset.univ.filter fun u : Fin n => moonMoserPart n u = n / 3).card =
              (Finset.univ : Finset (Fin 2)).card := by
            refine Finset.card_bij (fun u _ => ⟨u.val % 3, by
              have hu_lt : u.val < n := u.isLt
              have hp : u.val / 3 = n / 3 := by
                have := (Finset.mem_filter.mp ‹_›).right
                simp only [moonMoserPart, hnot, ↓reduceIte] at this
                exact this
              omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro u₁ hu₁ u₂ hu₂ h
              have hp₁ := (Finset.mem_filter.mp hu₁).right
              have hp₂ := (Finset.mem_filter.mp hu₂).right
              simp only [moonMoserPart, hnot, ↓reduceIte] at hp₁ hp₂
              have hmod : u₁.val % 3 = u₂.val % 3 := congrArg (Fin.val (n := 2)) h
              exact Fin.ext (by omega)
            · intro j _
              have hj : j.val < 2 := j.isLt
              refine ⟨⟨3 * (n / 3) + j.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
              · simp only [moonMoserPart, hnot, ↓reduceIte]
                omega
              · dsimp only
                omega
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        rw [himg, Finset.prod_range_succ, hfib_last,
          Finset.prod_congr rfl fun c hc =>
            card_moonMoserPart_fiber_div3 n c hnot (Finset.mem_range.mp hc),
          Finset.prod_const, Finset.card_range, mul_comm]
        unfold moonMoserBound
        simp only [hn1, h2, ↓reduceIte, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
  have hind : (maximalIndepFinset (moonMoserIndepGraph n)).card = moonMoserBound n := by
    let _ : DecidableRel (moonMoserExtremalGraph n)ᶜ.Adj :=
      fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ (moonMoserExtremalGraph n).Adj u v))
    have heq : maximalIndepFinset (moonMoserIndepGraph n) =
        maximalIndepFinset (moonMoserExtremalGraph n)ᶜ := by
      ext S
      simp only [maximalIndepFinset, Finset.mem_filter, Finset.mem_univ, true_and, hcompl]
    rw [heq, maximalIndepFinset_compl_eq, hcl]
  exact ⟨hcl, hind, hcompl⟩

private lemma card_maximalIndepFinset_of_iso {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (maximalIndepFinset G).card = (maximalIndepFinset H).card := by
  have hind_map : ∀ S : Finset V,
      G.IsIndepSet (S : Set V) ↔
        H.IsIndepSet ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    intro S
    constructor
    · intro h u hu v hv huv hadj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact h ha hb (fun hab => huv (congrArg e hab)) (e.map_adj_iff.mp hadj)
    · intro h a ha b hb hab hadj
      exact h (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp ha)))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hb)))
        (fun heq => hab (e.injective heq)) (e.map_adj_iff.mpr hadj)
  refine Finset.card_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    have hSmax := (Finset.mem_filter.mp hS).right
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hind_map S).mp hSmax.left, fun w hw hins => ?_⟩
    have hnot : e.symm w ∉ S := fun hmem => by
      have : e (e.symm w) ∈ S.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hmem
      rw [e.apply_symm_apply] at this
      exact hw this
    refine hSmax.right (e.symm w) hnot ((hind_map _).mpr ?_)
    have heq : (insert (e.symm w) S).map e.toEquiv.toEmbedding =
        insert w (S.map e.toEquiv.toEmbedding) := by
      rw [Finset.map_insert]
      change insert (e (e.symm w)) _ = _
      rw [e.apply_symm_apply]
    rwa [heq]
  · intro S₁ _ S₂ _ h
    ext a
    constructor
    · intro ha
      have : e a ∈ S₂.map e.toEquiv.toEmbedding := h ▸ Finset.mem_map_of_mem _ ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp this
      exact e.injective hba ▸ hb
    · intro ha
      have : e a ∈ S₁.map e.toEquiv.toEmbedding := h.symm ▸ Finset.mem_map_of_mem _ ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp this
      exact e.injective hba ▸ hb
  · intro T hT
    let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hST : S.map e.toEquiv.toEmbedding = T := by
      ext w
      simp only [S, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        change e (e.symm b) ∈ T
        rwa [e.apply_symm_apply]
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_, ?_⟩, hST⟩
    · exact (hind_map S).mpr (hST.symm ▸ (Finset.mem_filter.mp hT).right.left)
    · intro v hv hins
      have hev : e v ∉ T := fun hmem => by
        have : e.symm (e v) ∈ S := Finset.mem_map_of_mem _ hmem
        rw [e.symm_apply_apply] at this
        exact hv this
      have hins' := (hind_map (insert v S)).mp hins
      rw [Finset.map_insert, hST] at hins'
      exact (Finset.mem_filter.mp hT).right.right (e v) hev hins'

private lemma card_biUnion_lt_sum_of_overlap {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) :
    (s.biUnion f).card < ∑ i ∈ s, (f i).card := by
  let _ : DecidableEq α := Classical.decEq α
  let t : Finset α := (s.erase a).erase b
  have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hs_eq : s = insert a (insert b t) := by
    rw [Finset.insert_erase hb_er, Finset.insert_erase ha]
  have ha_not : a ∉ insert b t := by
    simp only [t, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hab, fun h => h.right.left rfl⟩
  have hb_not : b ∉ t := Finset.notMem_erase b _
  have hlt_ab : (f a ∪ f b).card < (f a).card + (f b).card := by
    have hcard := Finset.card_union_add_card_inter (f a) (f b)
    have hpos : 0 < (f a ∩ f b).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
    omega
  rw [hs_eq, Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc,
    Finset.sum_insert ha_not, Finset.sum_insert hb_not, ← add_assoc]
  have h1 : (f a ∪ f b ∪ t.biUnion f).card ≤ (f a ∪ f b).card + (t.biUnion f).card :=
    Finset.card_union_le _ _
  have h2 : (t.biUnion f).card ≤ ∑ i ∈ t, (f i).card := Finset.card_biUnion_le
  omega

private lemma neighborFinset_eq_pair_of_degree_two {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u a b : V} (hab : a ≠ b)
    (hdeg : G.degree u = 2) (hua : G.Adj u a) (hub : G.Adj u b) :
    G.neighborFinset u = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (G.mem_neighborFinset u _).mpr hua
    · exact (G.mem_neighborFinset u _).mpr hub
  have hcard2 : (G.neighborFinset u).card = ({a, b} : Finset V).card := by
    rw [Finset.card_pair hab]
    exact hdeg
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard2)).symm

private lemma card_maximalIndepFinset_eq_three_mul_iso : ∀ (k : ℕ), 1 ≤ k →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 3 * k →
    (maximalIndepFinset G).card = moonMoserBound (3 * k) →
    Nonempty (G ≃g moonMoserIndepGraph (3 * k)) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    intro _ V _ _ G _ hn hcard
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image (Finset.univ : Finset V)
      (fun w => G.degree w) Finset.univ_nonempty
    let Nv : Finset V := insert v (G.neighborFinset v)
    have hNv_card : Nv.card = G.degree v + 1 :=
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
    have hsn : G.degree v + 1 ≤ 3 * (k' + 1) := by
      rw [← hNv_card, ← hn]
      exact Finset.card_le_univ Nv
    have hfib_le : ∀ u ∈ Nv,
        ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
          moonMoserBound (3 * (k' + 1) - (G.degree v + 1)) := by
      intro u _
      let W : Finset V := Finset.univ \ insert u (G.neighborFinset u)
      let _ : DecidableRel (G.induce (W : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
      have h1 := card_filter_mem_maximalIndepFinset_le G u
      have h2 := card_maximalIndepFinset_le (G.induce (W : Set V))
      have hW_card : Fintype.card (W : Set V) = 3 * (k' + 1) - (G.degree u + 1) := by
        change Fintype.card {x : V // x ∈ W} = _
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, hn, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
          SimpleGraph.card_neighborFinset_eq_degree]
      rw [hW_card] at h2
      have hdeg : G.degree v ≤ G.degree u := hv_min u (Finset.mem_univ u)
      exact le_trans (le_trans h1 h2) (moonMoserBound_mono (by omega))
    have hchain_le : (maximalIndepFinset G).card ≤
        (G.degree v + 1) * moonMoserBound (3 * (k' + 1) - (G.degree v + 1)) := by
      calc
        (maximalIndepFinset G).card
            = (Nv.biUnion fun u => (maximalIndepFinset G).filter fun I => u ∈ I).card := by
              rw [← maximalIndepFinset_eq_biUnion_closedNb G v]
        _ ≤ ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Nv, moonMoserBound (3 * (k' + 1) - (G.degree v + 1)) :=
              Finset.sum_le_sum hfib_le
        _ = (G.degree v + 1) * moonMoserBound (3 * (k' + 1) - (G.degree v + 1)) := by
              rw [Finset.sum_const, smul_eq_mul, hNv_card]
    have hs3 : G.degree v + 1 = 3 := by
      by_contra hne3
      have hlt := moonMoserBound_branch_lt_three_mul (k := k' + 1) (by omega) (by omega) hsn hne3
      omega
    have hdegv : G.degree v = 2 := by omega
    have hnb_card : (G.neighborFinset v).card = 2 := hdegv
    obtain ⟨u₁, u₂, hu12, hnb_eq⟩ := Finset.card_eq_two.mp hnb_card
    have hvu1 : G.Adj v u₁ :=
      (G.mem_neighborFinset v u₁).mp (hnb_eq.symm ▸ Finset.mem_insert_self _ _)
    have hvu2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp
      (hnb_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hv_ne1 : v ≠ u₁ := G.ne_of_adj hvu1
    have hv_ne2 : v ≠ u₂ := G.ne_of_adj hvu2
    have h3eq : 3 * moonMoserBound (3 * (k' + 1) - 3) = moonMoserBound (3 * (k' + 1)) := by
      have hle := moonMoserBound_branch 3 (3 * (k' + 1)) (by omega) (by omega)
      rw [hs3] at hchain_le
      omega
    have hsum_eq : ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card =
        ∑ _u ∈ Nv, moonMoserBound (3 * (k' + 1) - 3) := by
      have h1 : (maximalIndepFinset G).card ≤
          ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card := by
        conv_lhs => rw [maximalIndepFinset_eq_biUnion_closedNb G v]
        exact Finset.card_biUnion_le
      have h2 : ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card ≤
          ∑ _u ∈ Nv, moonMoserBound (3 * (k' + 1) - 3) := by
        refine Finset.sum_le_sum fun u hu => ?_
        simpa only [hs3] using hfib_le u hu
      have h3 : ∑ _u ∈ Nv, moonMoserBound (3 * (k' + 1) - 3) = moonMoserBound (3 * (k' + 1)) := by
        rw [Finset.sum_const, smul_eq_mul, hNv_card, hs3, h3eq]
      omega
    have hfib_eq : ∀ u ∈ Nv,
        ((maximalIndepFinset G).filter fun I => u ∈ I).card =
          moonMoserBound (3 * (k' + 1) - 3) := fun u hu =>
      (Finset.sum_eq_sum_iff_of_le (fun w hw => by simpa only [hs3] using hfib_le w hw)).mp
        hsum_eq u hu
    have hbiUnion_eq : (Nv.biUnion fun u => (maximalIndepFinset G).filter fun I => u ∈ I).card =
        ∑ u ∈ Nv, ((maximalIndepFinset G).filter fun I => u ∈ I).card := by
      rw [← maximalIndepFinset_eq_biUnion_closedNb G v, hcard, hsum_eq, Finset.sum_const,
        smul_eq_mul, hNv_card, hs3, h3eq]
    have hu12_adj : G.Adj u₁ u₂ := by
      by_contra hna
      have hind : G.IsIndepSet (({u₁, u₂} : Finset V) : Set V) := by
        intro a ha b hb hab hadj
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hna hadj
        · exact hna hadj.symm
        · exact hab rfl
      obtain ⟨I, hI, hsub⟩ := exists_maximalIndepFinset_superset G hind
      have hu1Nv : u₁ ∈ Nv := Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₁).mpr hvu1)
      have hu2Nv : u₂ ∈ Nv := Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₂).mpr hvu2)
      have hI1 : I ∈ (maximalIndepFinset G).filter (fun J => u₁ ∈ J) :=
        Finset.mem_filter.mpr ⟨hI, hsub (Finset.mem_insert_self _ _)⟩
      have hI2 : I ∈ (maximalIndepFinset G).filter (fun J => u₂ ∈ J) :=
        Finset.mem_filter.mpr ⟨hI, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      have hlt := card_biUnion_lt_sum_of_overlap Nv
        (fun u => (maximalIndepFinset G).filter fun J => u ∈ J) hu1Nv hu2Nv hu12 hI1 hI2
      omega
    have hdeg_Nv : ∀ u ∈ Nv, G.degree u = 2 := by
      intro u hu
      have hge : 2 ≤ G.degree u := by
        rw [← hdegv]
        exact hv_min u (Finset.mem_univ u)
      let W : Finset V := Finset.univ \ insert u (G.neighborFinset u)
      let _ : DecidableRel (G.induce (W : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
      have hW_card : Fintype.card (W : Set V) = 3 * (k' + 1) - (G.degree u + 1) := by
        change Fintype.card {x : V // x ∈ W} = _
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, hn, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
          SimpleGraph.card_neighborFinset_eq_degree]
      have h1 := card_filter_mem_maximalIndepFinset_le G u
      have h2 := card_maximalIndepFinset_le (G.induce (W : Set V))
      rw [hW_card] at h2
      have hle_mm : moonMoserBound (3 * (k' + 1) - 3) ≤
          moonMoserBound (3 * (k' + 1) - (G.degree u + 1)) := by
        rw [← hfib_eq u hu]
        exact le_trans h1 h2
      by_cases hk0 : k' = 0
      · subst hk0
        have hlt' := G.degree_lt_card_verts u
        omega
      · by_contra hne2
        have hgt : 3 ≤ G.degree u := by omega
        have hsub_le : 3 * (k' + 1) - (G.degree u + 1) ≤ 3 * (k' + 1) - 4 := by omega
        have hlt_mm : moonMoserBound (3 * (k' + 1) - 4) < moonMoserBound (3 * (k' + 1) - 3) :=
          moonMoserBound_strictMono_of_pos (by omega) (by omega)
        have hle2 := moonMoserBound_mono hsub_le
        omega
    have hnb_u1 : G.neighborFinset u₁ = {v, u₂} :=
      neighborFinset_eq_pair_of_degree_two G hv_ne2
        (hdeg_Nv u₁ (Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₁).mpr hvu1)))
        hvu1.symm hu12_adj
    have hnb_u2 : G.neighborFinset u₂ = {v, u₁} :=
      neighborFinset_eq_pair_of_degree_two G hv_ne1
        (hdeg_Nv u₂ (Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₂).mpr hvu2)))
        hvu2.symm hu12_adj.symm
    have hNv_eq : Nv = {v, u₁, u₂} := by
      simp only [Nv, hnb_eq]
    have hNv_clique : ∀ x ∈ Nv, ∀ y ∈ Nv, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      rw [hNv_eq] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hvu1
      · exact hvu2
      · exact hvu1.symm
      · exact (hxy rfl).elim
      · exact hu12_adj
      · exact hvu2.symm
      · exact hu12_adj.symm
      · exact (hxy rfl).elim
    have hno_cross : ∀ x ∈ Nv, ∀ y, y ∉ Nv → ¬ G.Adj x y := by
      intro x hx y hy hadj
      have hymem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj
      rw [hNv_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hnb_eq] at hymem
        exact hy (by rw [hNv_eq]; exact Finset.mem_insert_of_mem hymem)
      · rw [hnb_u1] at hymem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl
        · exact hy (by rw [hNv_eq]; exact Finset.mem_insert_self _ _)
        · exact hy (by rw [hNv_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · rw [hnb_u2] at hymem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl
        · exact hy (by rw [hNv_eq]; exact Finset.mem_insert_self _ _)
        · exact hy (by rw [hNv_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    by_cases hk0 : k' = 0
    · subst hk0
      have hNv_univ : Nv = Finset.univ :=
        Finset.eq_univ_of_card Nv (by rw [hNv_card, hs3, hn])
      have e : V ≃ Fin 3 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hn])
      refine ⟨⟨e, fun {a b} => ?_⟩⟩
      have hpart : ∀ x : Fin 3, moonMoserPart 3 x = 0 := by intro x; fin_cases x <;> decide
      change (e a ≠ e b ∧ moonMoserPart 3 (e a) = moonMoserPart 3 (e b)) ↔ G.Adj a b
      rw [hpart (e a), hpart (e b)]
      simp only [and_true, ne_eq, e.injective.eq_iff]
      constructor
      · intro hab
        exact hNv_clique a (hNv_univ.symm ▸ Finset.mem_univ a)
          b (hNv_univ.symm ▸ Finset.mem_univ b) hab
      · exact G.ne_of_adj
    · let W : Finset V := Finset.univ \ Nv
      let _ : DecidableRel (G.induce (W : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
      have hW_card : Fintype.card (W : Set V) = 3 * k' := by
        change Fintype.card {x : V // x ∈ W} = _
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, hn, hNv_card, hs3]
        omega
      have hW_eq : (maximalIndepFinset (G.induce (W : Set V))).card = moonMoserBound (3 * k') := by
        have h1 := card_filter_mem_maximalIndepFinset_le G v
        change ((maximalIndepFinset G).filter fun I => v ∈ I).card ≤
          (maximalIndepFinset (G.induce (W : Set V))).card at h1
        have h2 := card_maximalIndepFinset_le (G.induce (W : Set V))
        rw [hW_card] at h2
        have hv_eq := hfib_eq v (Finset.mem_insert_self v _)
        have hsub : 3 * (k' + 1) - 3 = 3 * k' := by omega
        rw [hsub] at hv_eq
        omega
      obtain ⟨eW⟩ := ih (by omega) (G.induce (W : Set V)) hW_card hW_eq
      have hv_notW : v ∉ W := fun h => (Finset.mem_sdiff.mp h).right (Finset.mem_insert_self v _)
      have hu1_notW : u₁ ∉ W := fun h => (Finset.mem_sdiff.mp h).right
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₁).mpr hvu1))
      have hu2_notW : u₂ ∉ W := fun h => (Finset.mem_sdiff.mp h).right
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset v u₂).mpr hvu2))
      let e : V ≃ Fin (3 * (k' + 1)) :=
        { toFun := fun x =>
            if h : x ∈ W then ⟨(eW ⟨x, h⟩).val + 3, by omega⟩
            else if x = v then ⟨0, by omega⟩
            else if x = u₁ then ⟨1, by omega⟩
            else ⟨2, by omega⟩
          invFun := fun i =>
            if h0 : i.val = 0 then v
            else if h1 : i.val = 1 then u₁
            else if h2 : i.val = 2 then u₂
            else (eW.symm ⟨i.val - 3, by omega⟩).val
          left_inv := fun x => by
            by_cases hxW : x ∈ W
            · simp only [hxW, ↓reduceDIte]
              have h0 : ¬ (eW ⟨x, hxW⟩).val + 3 = 0 := by omega
              have h1 : ¬ (eW ⟨x, hxW⟩).val + 3 = 1 := by omega
              have h2 : ¬ (eW ⟨x, hxW⟩).val + 3 = 2 := by omega
              simp only [h0, h1, h2, ↓reduceDIte]
              have hfin : (⟨(eW ⟨x, hxW⟩).val + 3 - 3, by omega⟩ : Fin (3 * k')) =
                  eW ⟨x, hxW⟩ := Fin.ext (by dsimp only; omega)
              rw [hfin, eW.symm_apply_apply]
            · have hxNv : x ∈ Nv := by
                by_contra hnot
                exact hxW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
              rw [hNv_eq] at hxNv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxNv
              rcases hxNv with rfl | rfl | rfl
              · simp only [hv_notW, ↓reduceDIte, ↓reduceIte]
              · simp only [hu1_notW, ↓reduceDIte, hv_ne1.symm, ↓reduceIte,
                  (by decide : ¬ (1 : ℕ) = 0)]
              · simp only [hu2_notW, ↓reduceDIte, hv_ne2.symm, hu12.symm, ↓reduceIte,
                  (by decide : ¬ (2 : ℕ) = 0), (by decide : ¬ (2 : ℕ) = 1)]
          right_inv := fun i => by
            dsimp only
            by_cases h0 : i.val = 0
            · simp only [h0, ↓reduceDIte, hv_notW, ↓reduceIte]
              exact Fin.ext (by dsimp only; exact h0.symm)
            · simp only [h0, ↓reduceDIte]
              by_cases h1 : i.val = 1
              · simp only [h1, ↓reduceDIte, hu1_notW, hv_ne1.symm, ↓reduceIte]
                exact Fin.ext (by dsimp only; exact h1.symm)
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : i.val = 2
                · simp only [h2, ↓reduceDIte, hu2_notW, hv_ne2.symm, hu12.symm, ↓reduceIte]
                  exact Fin.ext (by dsimp only; exact h2.symm)
                · simp only [h2, ↓reduceDIte]
                  have hmemW : (eW.symm ⟨i.val - 3, by omega⟩).val ∈ W :=
                    (eW.symm ⟨i.val - 3, by omega⟩).property
                  simp only [hmemW, ↓reduceDIte, Subtype.coe_eta, eW.apply_symm_apply]
                  exact Fin.ext (by dsimp only; omega) }
      have hpart_mul : ∀ (m : ℕ) (i : Fin (3 * m)), moonMoserPart (3 * m) i = i.val / 3 := by
        intro m i
        have hnot : ¬ ((3 * m) % 3 = 1 ∧ 4 ≤ 3 * m) := by omega
        simp only [moonMoserPart, hnot, ↓reduceIte]
      have he_W : ∀ (x : V) (hx : x ∈ W), (e x).val = (eW ⟨x, hx⟩).val + 3 := by
        intro x hx
        simp only [e, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      have he_Nv : ∀ (x : V), x ∉ W → (e x).val < 3 := by
        intro x hx
        simp only [e, Equiv.coe_fn_mk, hx, ↓reduceDIte]
        split_ifs <;> dsimp only <;> omega
      have hcross_false : ∀ {x y : V}, x ∈ W → y ∉ W →
          ((x ≠ y ∧ (e x).val / 3 = (e y).val / 3) ↔ G.Adj x y) := by
        intro x y hxW hyW
        have hyNv : y ∈ Nv := by
          by_contra hnot
          exact hyW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩)
        have hxNv : x ∉ Nv := (Finset.mem_sdiff.mp hxW).right
        have hna : ¬ G.Adj x y := fun h => hno_cross y hyNv x hxNv h.symm
        have hne_div : (e x).val / 3 ≠ (e y).val / 3 := by
          have := he_W x hxW
          have := he_Nv y hyW
          omega
        exact iff_of_false (fun h => hne_div h.right) hna
      refine ⟨⟨e, fun {a b} => ?_⟩⟩
      change (e a ≠ e b ∧ moonMoserPart (3 * (k' + 1)) (e a) =
        moonMoserPart (3 * (k' + 1)) (e b)) ↔ G.Adj a b
      rw [hpart_mul (k' + 1) (e a), hpart_mul (k' + 1) (e b), ne_eq, e.injective.eq_iff]
      by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
      · have hWadj : G.Adj a b ↔
            (moonMoserIndepGraph (3 * k')).Adj (eW ⟨a, haW⟩) (eW ⟨b, hbW⟩) :=
          (eW.map_adj_iff (v := ⟨a, haW⟩) (w := ⟨b, hbW⟩)).symm
        rw [hWadj]
        change (a ≠ b ∧ (e a).val / 3 = (e b).val / 3) ↔
          eW ⟨a, haW⟩ ≠ eW ⟨b, hbW⟩ ∧
            moonMoserPart (3 * k') (eW ⟨a, haW⟩) = moonMoserPart (3 * k') (eW ⟨b, hbW⟩)
        rw [hpart_mul k', hpart_mul k', he_W a haW, he_W b hbW]
        have hne_iff : eW ⟨a, haW⟩ ≠ eW ⟨b, hbW⟩ ↔ a ≠ b := by
          rw [ne_eq, eW.injective.eq_iff, Subtype.mk.injEq]
        rw [hne_iff]
        constructor <;> rintro ⟨hne, hdiv⟩ <;> exact ⟨hne, by omega⟩
      · exact hcross_false haW hbW
      · have h := hcross_false hbW haW
        rw [G.adj_comm, eq_comm (a := a), eq_comm (a := (e a).val / 3)]
        exact h
      · have haNv : a ∈ Nv := by
          by_contra hnot
          exact haW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnot⟩)
        have hbNv : b ∈ Nv := by
          by_contra hnot
          exact hbW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnot⟩)
        have hdiv : (e a).val / 3 = (e b).val / 3 := by
          have := he_Nv a haW
          have := he_Nv b hbW
          omega
        rw [hdiv]
        simp only [and_true]
        exact ⟨fun hab => hNv_clique a haNv b hbNv hab, G.ne_of_adj⟩

/-- Moon–Moser exact uniqueness (`iff`) for `n = 3 * k` (`1 ≤ k`): a graph on `3 * k` vertices
has `3 ^ k` maximal cliques iff it is isomorphic to `moonMoserExtremalGraph (3 * k)` (`K_{3,…,3}`),
and has `3 ^ k` maximal independent sets iff it is isomorphic to `moonMoserIndepGraph (3 * k)`
(`k` disjoint triangles `k K_3`). -/
theorem card_maximalCliquesFinset_eq_iff_iso {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V = 3 * k) :
    ((maximalCliquesFinset G).card = moonMoserBound (3 * k) ↔
      Nonempty (G ≃g moonMoserExtremalGraph (3 * k))) ∧
    ((maximalIndepFinset G).card = moonMoserBound (3 * k) ↔
      Nonempty (G ≃g moonMoserIndepGraph (3 * k))) := by
  have hind : (maximalIndepFinset G).card = moonMoserBound (3 * k) ↔
      Nonempty (G ≃g moonMoserIndepGraph (3 * k)) := by
    constructor
    · exact card_maximalIndepFinset_eq_three_mul_iso k hk G hn
    · rintro ⟨e⟩
      rw [card_maximalIndepFinset_of_iso e,
        (card_maximalCliquesFinset_extremal (3 * k)).right.left]
  refine ⟨?_, hind⟩
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  rw [← maximalIndepFinset_compl_eq G]
  constructor
  · intro hcard
    obtain ⟨e⟩ := card_maximalIndepFinset_eq_three_mul_iso k hk Gᶜ hn hcard
    have hcompl := (card_maximalCliquesFinset_extremal (3 * k)).right.right
    refine ⟨⟨e.toEquiv, fun {a b} => ?_⟩⟩
    have h := e.map_adj_iff (v := a) (w := b)
    have hcompl_adj : (moonMoserIndepGraph (3 * k)).Adj (e a) (e b) ↔
        (moonMoserExtremalGraph (3 * k))ᶜ.Adj (e a) (e b) :=
      iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hcompl) (e a)) (e b))
    rw [hcompl_adj, SimpleGraph.compl_adj, SimpleGraph.compl_adj] at h
    by_cases hab : a = b
    · subst hab
      exact iff_of_false ((moonMoserExtremalGraph (3 * k)).loopless.irrefl _) (G.loopless.irrefl _)
    · have heab : e a ≠ e b := fun heq => hab (e.injective heq)
      rw [and_iff_right heab, and_iff_right hab] at h
      exact not_iff_not.mp h
  · rintro ⟨e⟩
    have hcompl := (card_maximalCliquesFinset_extremal (3 * k)).right.right
    have ec : Gᶜ ≃g moonMoserIndepGraph (3 * k) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} => by
          rw [hcompl, SimpleGraph.compl_adj, SimpleGraph.compl_adj]
          change e a ≠ e b ∧ ¬ (moonMoserExtremalGraph (3 * k)).Adj (e a) (e b) ↔
            a ≠ b ∧ ¬ G.Adj a b
          rw [e.map_adj_iff, ne_eq, e.injective.eq_iff] }
    rw [card_maximalIndepFinset_of_iso ec,
      (card_maximalCliquesFinset_extremal (3 * k)).right.left]

/-- Sharp non-uniqueness at `n = 4`: both `moonMoserExtremalGraph 4` (`E_4`) and
`SimpleGraph.turanGraph 4 2` (`C_4 = K_{2, 2}`) have `4 = moonMoserBound 4` maximal cliques and
are non-isomorphic. -/
theorem exists_noniso_moonMoser_four :
    (maximalCliquesFinset (moonMoserExtremalGraph 4)).card = moonMoserBound 4 ∧
    (maximalCliquesFinset (SimpleGraph.turanGraph 4 2)).card = moonMoserBound 4 ∧
    IsEmpty (moonMoserExtremalGraph 4 ≃g SimpleGraph.turanGraph 4 2) := by
  refine ⟨(card_maximalCliquesFinset_extremal 4).left, ?_, ?_⟩
  · have h4 : (maximalCliquesFinset (SimpleGraph.turanGraph 4 2)).card =
        ∏ c ∈ Finset.univ.image (fun u : Fin 4 => u.val % 2),
          (Finset.univ.filter fun u : Fin 4 => u.val % 2 = c).card :=
      card_maximalCliquesFinset_of_part (fun u : Fin 4 => u.val % 2) (SimpleGraph.turanGraph 4 2)
        (fun _ _ => Iff.rfl)
    rw [h4]
    decide
  · refine ⟨fun e => ?_⟩
    have hadj : (SimpleGraph.turanGraph 4 2).Adj 0 1 := by decide
    have hadj' : (moonMoserExtremalGraph 4).Adj (e.symm 0) (e.symm 1) := by
      rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
      exact hadj
    have hpart : ∀ u : Fin 4, moonMoserPart 4 u = 0 := by intro u; fin_cases u <;> decide
    exact hadj' (by rw [hpart, hpart])

/-! ### 4. Quantitative pure-`ℚ` Erdős–Stone (1946) and Erdős–Simonovits (1966) theorems -/

/-- Explicit computable recursive minimum-degree vertex threshold `M(p, T, c)` for the Erdős–Stone
induction, where `c = ⌈2 / γ⌉₊` bounds the inverse excess density. -/
@[expose] def erdosStoneMinDegThreshold : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | 1, T, c => T * c ^ T
  | p + 2, T, c =>
      max (erdosStoneMinDegThreshold (p + 1) (T * c) c)
        (c * ((p + 2) * (T * c) + T * ((T * c).choose T) ^ (p + 2)))

/-- Explicit computable vertex-count threshold `N₀(r, t, ε)` for the quantitative pure-`ℚ`
Erdős–Stone theorem: `c * erdosStoneMinDegThreshold r t c` with
`c = ⌈2 / min (ε / 2) ((4 * r)⁻¹)⌉₊`. -/
@[expose] def erdosStoneThreshold (r t : ℕ) (ε : ℚ) : ℕ :=
  let c : ℕ := Nat.ceil (2 / min (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹))
  c * erdosStoneMinDegThreshold r t c

private lemma one_le_erdosStoneMinDegThreshold :
    ∀ (p T c : ℕ), 1 ≤ T → 1 ≤ c → 1 ≤ erdosStoneMinDegThreshold p T c
  | 0, _, _, _, _ => le_rfl
  | 1, T, c, hT, hc => by
    simp only [erdosStoneMinDegThreshold]
    have : 1 ≤ c ^ T := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | p + 2, T, c, hT, hc => by
    simp only [erdosStoneMinDegThreshold]
    exact le_trans (one_le_erdosStoneMinDegThreshold (p + 1) (T * c) c
      (Nat.mul_pos (by omega) (by omega)) hc) (le_max_left _ _)

/-- Positivity of the explicit Erdős–Stone threshold `erdosStoneThreshold r t ε` for `r ≥ 1`,
`t ≥ 1`, and `ε > 0`. -/
theorem one_le_erdosStoneThreshold {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {ε : ℚ} (hε : 0 < ε) :
    1 ≤ erdosStoneThreshold r t ε := by
  unfold erdosStoneThreshold
  set γ : ℚ := min (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
  set c : ℕ := Nat.ceil (2 / γ)
  have hc_pos : 1 ≤ c := by
    have hlt : (0 : ℚ) < (c : ℚ) :=
      lt_of_lt_of_le (by positivity : (0 : ℚ) < 2 / γ) (Nat.le_ceil _)
    have hnat : 0 < c := by exact_mod_cast hlt
    omega
  have hM_pos : 1 ≤ erdosStoneMinDegThreshold r t c :=
    one_le_erdosStoneMinDegThreshold r t c ht hc_pos
  nlinarith

private lemma erdos_stone_min_degree : ∀ (p : ℕ), 1 ≤ p →
    ∀ (T : ℕ), 1 ≤ T → ∀ (γ : ℚ), 0 < γ → γ ≤ ((4 * p : ℕ) : ℚ)⁻¹ →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      erdosStoneMinDegThreshold p T (Nat.ceil (2 / γ)) ≤ Fintype.card V →
      (∀ v : V, (1 - (p : ℚ)⁻¹ + γ) * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ)) →
      SimpleGraph.completeEquipartiteGraph (p + 1) T ⊑ G := by
  intro p
  induction p with
  | zero => intro hp; omega
  | succ p' ih =>
    cases p' with
    | zero =>
      intro _ T hT γ hγ_pos hγ_le V _ G _ hm hdeg
      let _ : DecidableEq V := Classical.decEq V
      set c : ℕ := Nat.ceil (2 / γ)
      have hc_ge : (2 : ℚ) / γ ≤ (c : ℚ) := Nat.le_ceil _
      have hc_mul : (2 : ℚ) ≤ (c : ℚ) * γ := by
        have := (div_le_iff₀ hγ_pos).mp hc_ge
        linarith
      have hγ4 : γ ≤ (4 : ℚ)⁻¹ := by
        have h4 : ((4 * (0 + 1) : ℕ) : ℚ) = 4 := by norm_num
        rwa [h4] at hγ_le
      have hc8 : 8 ≤ c := by
        have h1 : (8 : ℚ) ≤ (c : ℚ) := by nlinarith
        exact_mod_cast h1
      have hc_pos : (0 : ℚ) < (c : ℚ) := by positivity
      simp only [erdosStoneMinDegThreshold] at hm
      set m : ℕ := Fintype.card V
      have hmc : T * c ≤ m := by
        have hpow : c ≤ c ^ T := by
          calc
            c = c ^ 1 := (pow_one c).symm
            _ ≤ c ^ T := Nat.pow_le_pow_right (by omega) hT
        nlinarith
      have hchoose_ge : ∀ v : V, (m.choose T : ℚ) ≤ (c : ℚ) ^ T * ((G.degree v).choose T : ℚ) := by
        intro v
        have hdv_q : γ * (m : ℚ) ≤ (G.degree v : ℚ) := by
          have := hdeg v
          simp only [Nat.cast_one, inv_one, sub_self, zero_add] at this
          exact this
        have hdv_2T : 2 * T ≤ G.degree v := by
          have h1 : (2 * T : ℚ) ≤ γ * (m : ℚ) := by
            have hmc_q : (T : ℚ) * (c : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmc
            nlinarith
          have h2 : (2 * T : ℚ) ≤ (G.degree v : ℚ) := le_trans h1 hdv_q
          exact_mod_cast h2
        have hprod_lb : ((m : ℚ) / (c : ℚ)) ^ T ≤
            (T.factorial : ℚ) * ((G.degree v).choose T : ℚ) := by
          have hdesc : (T.factorial : ℚ) * ((G.degree v).choose T : ℚ) =
              ∏ j ∈ Finset.range T, ((G.degree v - j : ℕ) : ℚ) := by
            norm_cast
            rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
          rw [hdesc]
          have hterm : ∀ j ∈ Finset.range T,
              (m : ℚ) / (c : ℚ) ≤ ((G.degree v - j : ℕ) : ℚ) := by
            intro j hj
            have hjT : j < T := Finset.mem_range.mp hj
            have hle_dv : j ≤ G.degree v := by omega
            rw [Nat.cast_sub hle_dv]
            have hhalf : (G.degree v : ℚ) / 2 ≤ (G.degree v : ℚ) - (j : ℚ) := by
              have hj_q : (j : ℚ) ≤ (T : ℚ) := by exact_mod_cast le_of_lt hjT
              have h2T_q : 2 * (T : ℚ) ≤ (G.degree v : ℚ) := by exact_mod_cast hdv_2T
              linarith
            have hmc_div : (m : ℚ) / (c : ℚ) ≤ (G.degree v : ℚ) / 2 := by
              rw [div_le_div_iff₀ hc_pos (by positivity : (0 : ℚ) < 2)]
              nlinarith
            exact le_trans hmc_div hhalf
          calc
            ((m : ℚ) / (c : ℚ)) ^ T = ∏ _j ∈ Finset.range T, ((m : ℚ) / (c : ℚ)) := by
              rw [Finset.prod_const, Finset.card_range]
            _ ≤ ∏ j ∈ Finset.range T, ((G.degree v - j : ℕ) : ℚ) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm
        have hprod_ub : (T.factorial : ℚ) * (m.choose T : ℚ) ≤ (m : ℚ) ^ T := by
          norm_cast
          rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
          simpa only [Finset.card_range] using
            Finset.prod_le_pow_card (Finset.range T) (fun j => m - j) m
              (fun j _ => Nat.sub_le m j)
        have hfact_pos : (0 : ℚ) < (T.factorial : ℚ) := by
          exact_mod_cast Nat.factorial_pos T
        have hpow_ne : ((c : ℚ) ^ T) ≠ 0 := by positivity
        have h1 : (m : ℚ) ^ T ≤
            (c : ℚ) ^ T * ((T.factorial : ℚ) * ((G.degree v).choose T : ℚ)) := by
          rw [div_pow] at hprod_lb
          have := (div_le_iff₀ (by positivity : (0 : ℚ) < (c : ℚ) ^ T)).mp hprod_lb
          linarith
        have h2 : (T.factorial : ℚ) * (m.choose T : ℚ) ≤
            (T.factorial : ℚ) * ((c : ℚ) ^ T * ((G.degree v).choose T : ℚ)) := by
          linarith
        exact le_of_mul_le_mul_left h2 hfact_pos
      have hsum_nat : T * m.choose T ≤ ∑ v : V, (G.degree v).choose T := by
        have hsum_q : (m : ℚ) * (m.choose T : ℚ) ≤
            (c : ℚ) ^ T * ∑ v : V, ((G.degree v).choose T : ℚ) := by
          rw [Finset.mul_sum]
          calc
            (m : ℚ) * (m.choose T : ℚ) = ∑ _v : V, (m.choose T : ℚ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ ∑ v : V, (c : ℚ) ^ T * ((G.degree v).choose T : ℚ) :=
              Finset.sum_le_sum fun v _ => hchoose_ge v
        have hm_q : (T : ℚ) * (c : ℚ) ^ T ≤ (m : ℚ) := by exact_mod_cast hm
        have hmul_le : (c : ℚ) ^ T * ((T : ℚ) * (m.choose T : ℚ)) ≤
            (c : ℚ) ^ T * ∑ v : V, ((G.degree v).choose T : ℚ) := by
          have hch_nonneg : (0 : ℚ) ≤ (m.choose T : ℚ) := by positivity
          have : (T : ℚ) * (c : ℚ) ^ T * (m.choose T : ℚ) ≤ (m : ℚ) * (m.choose T : ℚ) :=
            mul_le_mul_of_nonneg_right hm_q hch_nonneg
          linarith
        have hq := le_of_mul_le_mul_left hmul_le (by positivity : (0 : ℚ) < (c : ℚ) ^ T)
        exact_mod_cast hq
      have hdouble : ∑ A ∈ (Finset.univ : Finset V).powersetCard T,
          (Finset.univ.filter fun v : V => A ⊆ G.neighborFinset v).card =
            ∑ v : V, (G.degree v).choose T := by
        calc
          ∑ A ∈ (Finset.univ : Finset V).powersetCard T,
              (Finset.univ.filter fun v : V => A ⊆ G.neighborFinset v).card
              = ∑ A ∈ (Finset.univ : Finset V).powersetCard T,
                  ∑ v : V, if A ⊆ G.neighborFinset v then 1 else 0 := by
                refine Finset.sum_congr rfl fun A _ => Finset.card_filter _ _
          _ = ∑ v : V, ∑ A ∈ (Finset.univ : Finset V).powersetCard T,
                if A ⊆ G.neighborFinset v then 1 else 0 := Finset.sum_comm
          _ = ∑ v : V, (G.degree v).choose T := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [← Finset.card_filter]
                have hfilt : ((Finset.univ : Finset V).powersetCard T).filter
                    (fun A => A ⊆ G.neighborFinset v) = (G.neighborFinset v).powersetCard T := by
                  ext A
                  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                    true_and, and_comm]
                rw [hfilt, Finset.card_powersetCard, SimpleGraph.degree]
      have hpow_ne : ((Finset.univ : Finset V).powersetCard T).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
        exact Nat.choose_pos (by nlinarith)
      have hcard_pow : ((Finset.univ : Finset V).powersetCard T).card = m.choose T := by
        rw [Finset.card_powersetCard, Finset.card_univ]
      obtain ⟨A, hA_mem, hB_ge⟩ := Finset.exists_le_of_sum_le hpow_ne
        (f := fun _ => T)
        (g := fun A => (Finset.univ.filter fun v : V => A ⊆ G.neighborFinset v).card) (by
          rw [Finset.sum_const, smul_eq_mul, hcard_pow, mul_comm, hdouble]
          exact hsum_nat)
      have hA_card : A.card = T := (Finset.mem_powersetCard.mp hA_mem).right
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_ge
      have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
        intro a ha b hb
        have hb' := (Finset.mem_filter.mp (hB_sub hb)).right
        exact ((G.mem_neighborFinset b a).mp (hb' ha)).symm
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
        G.loopless.irrefl x (hAB_adj x hxA x hxB)
      have eA : Fin T ≃ {x : V // x ∈ A} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hA_card])
      have eB : Fin T ≃ {x : V // x ∈ B} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hB_card])
      refine ⟨⟨⟨fun p => if p.fst.val = 0 then (eA p.snd).val else (eB p.snd).val, ?_⟩, ?_⟩⟩
      · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj
        dsimp only
        fin_cases i₁ <;> fin_cases i₂
        · exact (hadj rfl).elim
        · simp only [↓reduceIte, (by decide : ¬ (1 : ℕ) = 0)]
          exact hAB_adj (eA j₁).val (eA j₁).property (eB j₂).val (eB j₂).property
        · simp only [↓reduceIte, (by decide : ¬ (1 : ℕ) = 0)]
          exact (hAB_adj (eA j₂).val (eA j₂).property (eB j₁).val (eB j₁).property).symm
        · exact (hadj rfl).elim
      · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
        change (if i₁.val = 0 then (eA j₁).val else (eB j₁).val) =
          (if i₂.val = 0 then (eA j₂).val else (eB j₂).val) at heq
        fin_cases i₁ <;> fin_cases i₂
        · simp only [↓reduceIte] at heq
          exact Prod.ext rfl (eA.injective (Subtype.ext heq))
        · simp only [↓reduceIte, (by decide : ¬ (1 : ℕ) = 0)] at heq
          exact (Finset.disjoint_left.mp hdisj (eA j₁).property (heq ▸ (eB j₂).property)).elim
        · simp only [↓reduceIte, (by decide : ¬ (1 : ℕ) = 0)] at heq
          exact (Finset.disjoint_left.mp hdisj (eA j₂).property (heq.symm ▸ (eB j₁).property)).elim
        · simp only [↓reduceIte, (by decide : ¬ (1 : ℕ) = 0)] at heq
          exact Prod.ext rfl (eB.injective (Subtype.ext heq))
    | succ q =>
      intro _ T hT γ hγ_pos hγ_le V _ G _ hm hdeg
      let _ : DecidableEq V := Classical.decEq V
      dsimp only [erdosStoneMinDegThreshold] at hm
      set p := q + 1
      have hp1 : 1 ≤ p := by omega
      have hγ_prev : γ ≤ ((4 * p : ℕ) : ℚ)⁻¹ := by
        refine le_trans hγ_le ?_
        have h4p_pos : (0 : ℚ) < ((4 * p : ℕ) : ℚ) := by positivity
        have hle_nat : ((4 * p : ℕ) : ℚ) ≤ ((4 * (p + 1) : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 4 * p ≤ 4 * (p + 1))
        exact (inv_le_inv₀ (by positivity) h4p_pos).mpr hle_nat
      set c : ℕ := Nat.ceil (2 / γ)
      have hc_ge : (2 : ℚ) / γ ≤ (c : ℚ) := Nat.le_ceil _
      have hc_mul : (2 : ℚ) ≤ (c : ℚ) * γ := by
        have := (div_le_iff₀ hγ_pos).mp hc_ge
        linarith
      have hc_pos_nat : 1 ≤ c := by
        have h8 : (8 : ℚ) ≤ (c : ℚ) := by
          have hle4 : γ ≤ (4 : ℚ)⁻¹ := by
            refine le_trans hγ_le ?_
            have : (4 : ℚ) ≤ ((4 * (p + 1) : ℕ) : ℚ) := by
              exact_mod_cast (by omega : 4 ≤ 4 * (p + 1))
            exact (inv_le_inv₀ (by positivity) (by positivity)).mpr this
          nlinarith
        have h8n : 8 ≤ c := by exact_mod_cast h8
        omega
      set S : ℕ := T * c
      have hS1 : 1 ≤ S := Nat.mul_pos (by omega) (by omega)
      have hTS : T ≤ S := Nat.le_mul_of_pos_right T (by omega)
      set m : ℕ := Fintype.card V
      have hdeg_prev : ∀ v : V, (1 - (p : ℚ)⁻¹ + γ) * (m : ℚ) ≤ (G.degree v : ℚ) := by
        intro v
        have hinv : (((p + 1 : ℕ) : ℚ))⁻¹ ≤ (p : ℚ)⁻¹ := by
          refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
          exact_mod_cast (by omega : p ≤ p + 1)
        have h1 : (1 - (p : ℚ)⁻¹ + γ) * (m : ℚ) ≤
            (1 - ((p + 1 : ℕ) : ℚ)⁻¹ + γ) * (m : ℚ) := by
          have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
          nlinarith
        exact le_trans h1 (hdeg v)
      obtain ⟨g⟩ := ih hp1 S hS1 γ hγ_pos hγ_prev G (le_trans (le_max_left _ _) hm) hdeg_prev
      let U : Fin (p + 1) → Finset V := fun i => Finset.univ.image fun j : Fin S => g (i, j)
      have hU_card : ∀ i : Fin (p + 1), (U i).card = S := by
        intro i
        have hinj : Function.Injective (fun j : Fin S => g (i, j)) :=
          fun j₁ j₂ h => (Prod.mk.inj (g.injective h)).right
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hU_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin (p + 1))) U := by
        intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hx₂
        exact hne (Prod.mk.inj (g.injective heq)).left.symm
      let Uall : Finset V := Finset.univ.biUnion U
      have hUall_card : Uall.card = (p + 1) * S := by
        rw [Finset.card_biUnion (fun i₁ _ i₂ _ h => hU_disj (Set.mem_univ i₁) (Set.mem_univ i₂) h)]
        simp_rw [hU_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      let W : Finset V := Finset.univ \ Uall
      have hW_card : W.card = m - (p + 1) * S := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hUall_card]
      let Wbad : Finset V :=
        W.filter fun w => ∃ i : Fin (p + 1), (G.neighborFinset w ∩ U i).card < T
      let Wgood : Finset V := W \ Wbad
      let N : Finset (V × V) := (Uall ×ˢ W).filter fun uw => ¬ G.Adj uw.fst uw.snd
      have hN_ub : (N.card : ℚ) ≤ (1 - ((p + 1 : ℕ) : ℚ) * γ) * (S : ℚ) * (m : ℚ) := by
        have hN_sum : N.card = ∑ u ∈ Uall, (W.filter fun w => ¬ G.Adj u w).card := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
        have hterm : ∀ u ∈ Uall,
            ((W.filter fun w => ¬ G.Adj u w).card : ℚ) ≤
              (((p + 1 : ℕ) : ℚ)⁻¹ - γ) * (m : ℚ) := by
          intro u _
          have hsub : (W.filter fun w => ¬ G.Adj u w) ⊆ Finset.univ \ G.neighborFinset u := by
            intro w hw
            have hna := (Finset.mem_filter.mp hw).right
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hnb => ?_⟩
            exact hna ((G.mem_neighborFinset u w).mp hnb)
          have hcard_le : (W.filter fun w => ¬ G.Adj u w).card ≤ m - G.degree u := by
            calc
              (W.filter fun w => ¬ G.Adj u w).card
                  ≤ (Finset.univ \ G.neighborFinset u).card := Finset.card_le_card hsub
              _ = m - G.degree u := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  SimpleGraph.degree]
          have hdeg_le_m : G.degree u ≤ m := le_of_lt (G.degree_lt_card_verts u)
          have hq1 : ((W.filter fun w => ¬ G.Adj u w).card : ℚ) ≤ (m : ℚ) - (G.degree u : ℚ) := by
            have := Nat.cast_le (α := ℚ).mpr hcard_le
            rwa [Nat.cast_sub hdeg_le_m] at this
          have hdu := hdeg u
          linarith
        rw [hN_sum, Nat.cast_sum]
        calc
          ∑ u ∈ Uall, ((W.filter fun w => ¬ G.Adj u w).card : ℚ)
              ≤ ∑ _u ∈ Uall, ((((p + 1 : ℕ) : ℚ)⁻¹ - γ) * (m : ℚ)) := Finset.sum_le_sum hterm
          _ = (Uall.card : ℚ) * ((((p + 1 : ℕ) : ℚ)⁻¹ - γ) * (m : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (1 - ((p + 1 : ℕ) : ℚ) * γ) * (S : ℚ) * (m : ℚ) := by
              rw [hUall_card, Nat.cast_mul]
              have hp_ne : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
              field_simp [hp_ne]
      have hN_lb : (Wbad.card : ℚ) * ((S : ℚ) - (T : ℚ)) ≤ (N.card : ℚ) := by
        have hN_sum : N.card = ∑ w ∈ W, (Uall.filter fun u => ¬ G.Adj u w).card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
        have hterm : ∀ w ∈ Wbad, S - T ≤ (Uall.filter fun u => ¬ G.Adj u w).card := by
          intro w hw
          obtain ⟨i, hi_lt⟩ := (Finset.mem_filter.mp hw).right
          have hsub : U i \ (G.neighborFinset w ∩ U i) ⊆ Uall.filter fun u => ¬ G.Adj u w := by
            intro u hu
            have hu1 := (Finset.mem_sdiff.mp hu).left
            have hu2 := (Finset.mem_sdiff.mp hu).right
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu1⟩, fun hadj => ?_⟩
            exact hu2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hadj.symm, hu1⟩)
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hU_card i] at hcard
          omega
        have hnat : Wbad.card * (S - T) ≤ N.card := by
          rw [hN_sum]
          calc
            Wbad.card * (S - T) = ∑ _w ∈ Wbad, (S - T) := by
              rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ w ∈ Wbad, (Uall.filter fun u => ¬ G.Adj u w).card := Finset.sum_le_sum hterm
            _ ≤ ∑ w ∈ W, (Uall.filter fun u => ¬ G.Adj u w).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ W)
        have hq := Nat.cast_le (α := ℚ).mpr hnat
        rwa [Nat.cast_mul, Nat.cast_sub hTS] at hq
      set x : ℚ := ((p + 1 : ℕ) : ℚ) * γ
      have hx_le : x ≤ (4 : ℚ)⁻¹ := by
        have hp_pos : (0 : ℚ) < ((p + 1 : ℕ) : ℚ) := by positivity
        have h1 : ((4 * (p + 1) : ℕ) : ℚ) * γ ≤ 1 := by
          have hnn : (0 : ℚ) ≤ ((4 * (p + 1) : ℕ) : ℚ) := by positivity
          have := mul_le_mul_of_nonneg_left hγ_le hnn
          rwa [mul_inv_cancel₀ (by positivity)] at this
        have hcast : ((4 * (p + 1) : ℕ) : ℚ) = 4 * ((p + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hcast] at h1
        linarith
      have hx_half_pos : (0 : ℚ) < 1 - x / 2 := by linarith
      have hST_lb : (1 - x / 2) * (S : ℚ) ≤ (S : ℚ) - (T : ℚ) := by
        have hSc : (S : ℚ) = (T : ℚ) * (c : ℚ) := by exact_mod_cast rfl
        have hγx : γ ≤ x := by
          have : (1 : ℚ) ≤ ((p + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ p + 1)
          nlinarith
        have hTle : (T : ℚ) ≤ (γ / 2) * (S : ℚ) := by
          rw [hSc]
          have hT0 : (0 : ℚ) ≤ (T : ℚ) := by positivity
          nlinarith
        nlinarith
      have hWbad_ub : (Wbad.card : ℚ) ≤ (1 - γ / 2) * (m : ℚ) := by
        have hsq : 1 - x ≤ (1 - x / 2) * (1 - x / 2) := by nlinarith [sq_nonneg (x / 2)]
        have hprod1 : (Wbad.card : ℚ) * ((1 - x / 2) * (S : ℚ)) ≤
            ((1 - x / 2) * (m : ℚ)) * ((1 - x / 2) * (S : ℚ)) := by
          have h1 : (Wbad.card : ℚ) * ((1 - x / 2) * (S : ℚ)) ≤
              (Wbad.card : ℚ) * ((S : ℚ) - (T : ℚ)) :=
            mul_le_mul_of_nonneg_left hST_lb (by positivity)
          have h2 : (1 - x) * (S : ℚ) * (m : ℚ) ≤
              ((1 - x / 2) * (m : ℚ)) * ((1 - x / 2) * (S : ℚ)) := by
            have hSm : (0 : ℚ) ≤ (S : ℚ) * (m : ℚ) := by positivity
            nlinarith
          exact le_trans (le_trans h1 hN_lb) (le_trans hN_ub h2)
        have hWbad_x : (Wbad.card : ℚ) ≤ (1 - x / 2) * (m : ℚ) :=
          le_of_mul_le_mul_right hprod1 (by positivity)
        have hγx : γ ≤ x := by
          have : (1 : ℚ) ≤ ((p + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ p + 1)
          nlinarith
        have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
        nlinarith
      have hWgood_ge : T * (S.choose T) ^ (p + 1) ≤ Wgood.card := by
        have hUall_le : (p + 1) * S ≤ m := by
          rw [← hUall_card]; exact Finset.card_le_univ _
        have hWbad_le : Wbad.card ≤ W.card := Finset.card_le_card (Finset.filter_subset _ W)
        have hWgood_card : Wgood.card = W.card - Wbad.card :=
          Finset.card_sdiff_of_subset (Finset.filter_subset _ W)
        have hm_ge2 : c * ((p + 1) * S + T * (S.choose T) ^ (p + 1)) ≤ m :=
          le_trans (le_max_right _ _) hm
        have hm_q : (c : ℚ) * (((p + 1) * S : ℚ) + (T * (S.choose T) ^ (p + 1) : ℚ)) ≤ (m : ℚ) := by
          exact_mod_cast hm_ge2
        have hWgood_q : (T * (S.choose T) ^ (p + 1) : ℚ) ≤ (Wgood.card : ℚ) := by
          rw [hWgood_card, Nat.cast_sub hWbad_le, hW_card, Nat.cast_sub hUall_le]
          have h1 : ((p + 1) * S : ℚ) + (T * (S.choose T) ^ (p + 1) : ℚ) ≤ (γ / 2) * (m : ℚ) := by
            have hsum0 : (0 : ℚ) ≤ ((p + 1) * S : ℚ) + (T * (S.choose T) ^ (p + 1) : ℚ) := by
              positivity
            nlinarith
          have hcast : (((p + 1) * S : ℕ) : ℚ) = ((p + 1) * S : ℚ) := by push_cast; ring
          rw [hcast]
          linarith
        exact_mod_cast hWgood_q
      let P : Finset (Fin (p + 1) → Finset V) :=
        Fintype.piFinset fun i : Fin (p + 1) => (U i).powersetCard T
      have hP_card : P.card = (S.choose T) ^ (p + 1) := by
        rw [Fintype.card_piFinset]
        simp_rw [Finset.card_powersetCard, hU_card, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hP_ne : P.Nonempty := by
        rw [← Finset.card_pos, hP_card]
        exact pow_pos (Nat.choose_pos hTS) _
      have hex_sub : ∀ w ∈ Wgood, ∃ A ∈ P, ∀ i : Fin (p + 1), A i ⊆ G.neighborFinset w ∩ U i := by
        intro w hw
        have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).left
        have hw_notbad : w ∉ Wbad := (Finset.mem_sdiff.mp hw).right
        have hgeT : ∀ i : Fin (p + 1), T ≤ (G.neighborFinset w ∩ U i).card := by
          intro i
          by_contra hlt
          push Not at hlt
          exact hw_notbad (Finset.mem_filter.mpr ⟨hwW, i, hlt⟩)
        have hch : ∀ i : Fin (p + 1),
            ∃ Ai : Finset V, Ai ⊆ G.neighborFinset w ∩ U i ∧ Ai.card = T :=
          fun i => Finset.exists_subset_card_eq (hgeT i)
        let A : Fin (p + 1) → Finset V := fun i => Classical.choose (hch i)
        have hA_spec : ∀ i, A i ⊆ G.neighborFinset w ∩ U i ∧ (A i).card = T :=
          fun i => Classical.choose_spec (hch i)
        refine ⟨A, Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_powersetCard.mpr
            ⟨Finset.Subset.trans (hA_spec i).left Finset.inter_subset_right,
              (hA_spec i).right⟩, fun i => (hA_spec i).left⟩
      let ψ : V → (Fin (p + 1) → Finset V) := fun w =>
        if h : w ∈ Wgood then Classical.choose (hex_sub w h) else fun _ => ∅
      have hψ_mem : ∀ w ∈ Wgood, ψ w ∈ P := fun w hw => by
        simp only [ψ, hw, ↓reduceDIte]
        exact (Classical.choose_spec (hex_sub w hw)).left
      have hψ_sub : ∀ w (hw : w ∈ Wgood) (i : Fin (p + 1)),
          ψ w i ⊆ G.neighborFinset w ∩ U i := fun w hw i => by
        simp only [ψ, hw, ↓reduceDIte]
        exact (Classical.choose_spec (hex_sub w hw)).right i
      have hsum_fib : ∑ A ∈ P, (Wgood.filter fun w => ψ w = A).card = Wgood.card :=
        (Finset.card_eq_sum_card_fiberwise hψ_mem).symm
      obtain ⟨A, hA_mem, hB_ge⟩ := Finset.exists_le_of_sum_le hP_ne
        (f := fun _ => T)
        (g := fun A => (Wgood.filter fun w => ψ w = A).card) (by
          rw [Finset.sum_const, smul_eq_mul, hP_card, mul_comm, hsum_fib]
          exact hWgood_ge)
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_ge
      have hA_sub : ∀ i : Fin (p + 1), A i ⊆ U i := fun i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hA_mem i)).left
      have hA_card : ∀ i : Fin (p + 1), (A i).card = T := fun i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hA_mem i)).right
      have hB_Wgood : ∀ b ∈ B, b ∈ Wgood ∧ ψ b = A := fun b hb =>
        Finset.mem_filter.mp (hB_sub hb)
      have hB_W : ∀ b ∈ B, b ∈ W := fun b hb => (Finset.mem_sdiff.mp (hB_Wgood b hb).left).left
      have hAB_adj : ∀ (i : Fin (p + 1)), ∀ a ∈ A i, ∀ b ∈ B, G.Adj a b := by
        intro i a ha b hb
        obtain ⟨hbW, hψb⟩ := hB_Wgood b hb
        have ha' : a ∈ G.neighborFinset b ∩ U i := hψ_sub b hbW i (hψb.symm ▸ ha)
        exact ((G.mem_neighborFinset b a).mp (Finset.mem_inter.mp ha').left).symm
      have hAA_adj : ∀ {i₁ i₂ : Fin (p + 1)}, i₁ ≠ i₂ →
          ∀ a₁ ∈ A i₁, ∀ a₂ ∈ A i₂, G.Adj a₁ a₂ := by
        intro i₁ i₂ hne a₁ ha₁ a₂ ha₂
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (hA_sub i₁ ha₁)
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (hA_sub i₂ ha₂)
        exact g.toHom.map_adj (v := (i₁, j₁)) (w := (i₂, j₂)) hne
      let parts : Fin (p + 2) → Finset V := Fin.lastCases B A
      have hparts_card : ∀ k : Fin (p + 2), (parts k).card = T := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · simpa only [parts, Fin.lastCases_last] using hB_card
        · intro i
          simpa only [parts, Fin.lastCases_castSucc] using hA_card i
      have hparts_adj : ∀ (k₁ k₂ : Fin (p + 2)), k₁ ≠ k₂ →
          ∀ x ∈ parts k₁, ∀ y ∈ parts k₂, G.Adj x y := by
        intro k₁ k₂
        refine Fin.lastCases ?_ (fun i₁ => ?_) k₁
        · refine Fin.lastCases ?_ (fun i₂ => ?_) k₂
          · intro h; exact (h rfl).elim
          · intro _ x hx y hy
            simp only [parts, Fin.lastCases_last, Fin.lastCases_castSucc] at hx hy
            exact (hAB_adj i₂ y hy x hx).symm
        · refine Fin.lastCases ?_ (fun i₂ => ?_) k₂
          · intro _ x hx y hy
            simp only [parts, Fin.lastCases_last, Fin.lastCases_castSucc] at hx hy
            exact hAB_adj i₁ x hx y hy
          · intro hne' x hx y hy
            simp only [parts, Fin.lastCases_castSucc] at hx hy
            exact hAA_adj (fun h => hne' (congrArg Fin.castSucc h)) x hx y hy
      have ePart : ∀ k : Fin (p + 2), Fin T ≃ {x : V // x ∈ parts k} := fun k =>
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hparts_card k])
      refine ⟨⟨⟨fun x => (ePart x.fst x.snd).val, ?_⟩, ?_⟩⟩
      · intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hadj
        exact hparts_adj k₁ k₂ hadj (ePart k₁ j₁).val (ePart k₁ j₁).property
          (ePart k₂ j₂).val (ePart k₂ j₂).property
      · intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
        change (ePart k₁ j₁).val = (ePart k₂ j₂).val at heq
        by_cases hk : k₁ = k₂
        · subst hk
          exact Prod.ext rfl ((ePart k₁).injective (Subtype.ext heq))
        · have hadj := hparts_adj k₁ k₂ hk (ePart k₁ j₁).val (ePart k₁ j₁).property
            (ePart k₂ j₂).val (ePart k₂ j₂).property
          exact (G.loopless.irrefl _ (heq ▸ hadj)).elim

private lemma erdos_stone_peeling {r t : ℕ} (hr : 1 ≤ r) {γ : ℚ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ ((4 * r : ℕ) : ℚ)⁻¹) {M : ℕ} (hM_pos : 1 ≤ M)
    (hM : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      M ≤ Fintype.card V →
      (∀ v : V, (1 - (r : ℚ)⁻¹ + γ) * (Fintype.card V : ℚ) ≤ (G.degree v : ℚ)) →
      SimpleGraph.completeEquipartiteGraph (r + 1) t ⊑ G)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_ge : Nat.ceil (2 / γ) * M ≤ Fintype.card V) :
    ∀ (k : ℕ) (S : Finset V), S.card = k → M ≤ k →
      γ * ((Fintype.card V : ℚ) ^ 2) + (1 - (r : ℚ)⁻¹ + γ) * ((k : ℚ) ^ 2) -
        ((Fintype.card V - k : ℕ) : ℚ) ≤ 2 * ((G.induce (S : Set V)).edgeFinset.card : ℚ) →
      SimpleGraph.completeEquipartiteGraph (r + 1) t ⊑ G := by
  let _ : DecidableEq V := Classical.decEq V
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hScard hMk hinv
    set n : ℕ := Fintype.card V
    set c : ℕ := Nat.ceil (2 / γ)
    set α : ℚ := 1 - (r : ℚ)⁻¹ + γ
    have hα_lt : α < 1 := by
      have hr_pos : (0 : ℚ) < (r : ℚ) := by positivity
      have h1 : ((4 * r : ℕ) : ℚ)⁻¹ < (r : ℚ)⁻¹ := by
        refine (inv_lt_inv₀ (by positivity) hr_pos).mpr ?_
        exact_mod_cast (by omega : r < 4 * r)
      linarith
    have hS_fcard : Fintype.card (S : Set V) = k := by
      change Fintype.card {x : V // x ∈ S} = k
      rw [Fintype.card_coe, hScard]
    by_cases hmindeg : ∀ v : {x : V // x ∈ (S : Set V)},
        α * (Fintype.card (S : Set V) : ℚ) ≤ ((G.induce (S : Set V)).degree v : ℚ)
    · exact (hM (G.induce (S : Set V)) (by rw [hS_fcard]; exact hMk) hmindeg).trans
        ⟨SimpleGraph.Copy.induce G (S : Set V)⟩
    · push Not at hmindeg
      obtain ⟨v, hv_lt⟩ := hmindeg
      rw [hS_fcard] at hv_lt
      have hk_gt_M : M < k := by
        by_contra hle
        have hkM : k = M := by omega
        have hce : (2 : ℚ) / γ ≤ (c : ℚ) := Nat.le_ceil _
        have hcγ : (2 : ℚ) ≤ (c : ℚ) * γ := by
          have := (div_le_iff₀ hγ_pos).mp hce
          linarith
        have hc8 : (8 : ℚ) ≤ (c : ℚ) := by
          have hγ4 : γ ≤ (4 : ℚ)⁻¹ := by
            refine le_trans hγ_le ?_
            have : (4 : ℚ) ≤ ((4 * r : ℕ) : ℚ) := by exact_mod_cast (by omega : 4 ≤ 4 * r)
            exact (inv_le_inv₀ (by positivity) (by positivity)).mpr this
          nlinarith
        have hn_q : (c : ℚ) * (M : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_ge
        have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_pos
        have hsub_le : ((n - M : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n M
        have hα_nonneg : (0 : ℚ) ≤ α := by
          have : (r : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
          linarith
        have hbig : (M : ℚ) ^ 2 < γ * (n : ℚ) ^ 2 + α * (M : ℚ) ^ 2 - ((n - M : ℕ) : ℚ) := by
          have hγn : 2 * (M : ℚ) ≤ γ * (n : ℚ) := by nlinarith
          have h1 : (M : ℚ) ≤ γ * (n : ℚ) - 1 := by linarith
          have h2 : (M : ℚ) * ((c : ℚ) * (M : ℚ)) ≤ (γ * (n : ℚ) - 1) * (n : ℚ) :=
            mul_le_mul h1 hn_q (by positivity) (by linarith)
          nlinarith
        have hub : 2 * ((G.induce (S : Set V)).edgeFinset.card : ℚ) ≤ (M : ℚ) ^ 2 := by
          have h1 := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
          rw [hS_fcard, hkM, Nat.choose_two_right] at h1
          have h2 : 2 * (G.induce (S : Set V)).edgeFinset.card ≤ M * (M - 1) :=
            le_trans (Nat.mul_le_mul_left 2 h1) (Nat.mul_div_le (M * (M - 1)) 2)
          have h3 : M * (M - 1) ≤ M ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul_left M (Nat.sub_le M 1)
          exact_mod_cast le_trans h2 h3
        rw [hkM] at hinv
        linarith
      let S' : Finset V := S.erase v.val
      have hS'_card : S'.card = k - 1 := by
        rw [Finset.card_erase_of_mem v.property, hScard]
      have hk_le_n : k ≤ n := by
        rw [← hScard]; exact Finset.card_le_univ S
      let eErase : G.induce (S' : Set V) ≃g
          (G.induce (S : Set V)).induce ({v}ᶜ : Set {x : V // x ∈ (S : Set V)}) :=
        { toFun := fun x =>
            ⟨⟨x.val, Finset.mem_of_mem_erase x.property⟩,
              fun h => (Finset.mem_erase.mp x.property).left (congrArg Subtype.val h)⟩
          invFun := fun y =>
            ⟨y.val.val, Finset.mem_erase.mpr ⟨fun h => y.property (Subtype.ext h), y.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have hedge : (G.induce (S' : Set V)).edgeFinset.card + (G.induce (S : Set V)).degree v =
          (G.induce (S : Set V)).edgeFinset.card := by
        have h1 := eErase.card_edgeFinset_eq
        rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
          SimpleGraph.card_edgeFinset_deleteIncidenceSet] at h1
        have h2 := (G.induce (S : Set V)).degree_le_card_edgeFinset v
        omega
      have hedge_q : ((G.induce (S' : Set V)).edgeFinset.card : ℚ) +
          ((G.induce (S : Set V)).degree v : ℚ) =
          ((G.induce (S : Set V)).edgeFinset.card : ℚ) := by
        exact_mod_cast hedge
      have hsub_step : ((n - (k - 1) : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 := by
        have hnat : n - (k - 1) = n - k + 1 := by omega
        exact_mod_cast hnat
      have hk1_q : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
      have hinv' : γ * ((n : ℚ) ^ 2) + α * (((k - 1 : ℕ) : ℚ) ^ 2) -
          ((n - (k - 1) : ℕ) : ℚ) ≤ 2 * ((G.induce (S' : Set V)).edgeFinset.card : ℚ) := by
        rw [hsub_step, hk1_q]
        nlinarith
      exact ih (k - 1) (by omega) S' hS'_card (by omega) hinv'

/-- P. Erdős and A. H. Stone's (1946) fundamental theorem of extremal graph theory (quantitative,
pure `ℚ`, zero `Real`): for every `r ≥ 1`, `t ≥ 1`, and rational `ε > 0`, every graph `G` on at
least `erdosStoneThreshold r t ε` vertices with `2 * |E(G)| ≥ (1 - 1 / r + ε) * |V(G)| ^ 2`
contains a copy of `SimpleGraph.completeEquipartiteGraph (r + 1) t`. -/
theorem erdos_stone_quantitative {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {ε : ℚ} (hε : 0 < ε)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : erdosStoneThreshold r t ε ≤ Fintype.card V)
    (hedge : (1 - (r : ℚ)⁻¹ + ε) * ((Fintype.card V : ℚ) ^ 2) ≤ 2 * (G.edgeFinset.card : ℚ)) :
    SimpleGraph.completeEquipartiteGraph (r + 1) t ⊑ G := by
  unfold erdosStoneThreshold at hn
  set γ : ℚ := min (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
  have hγ_le : γ ≤ ((4 * r : ℕ) : ℚ)⁻¹ := min_le_right _ _
  have h2γ_le : 2 * γ ≤ ε := by
    have := min_le_left (ε / 2) (((4 * r : ℕ) : ℚ)⁻¹)
    linarith
  set c : ℕ := Nat.ceil (2 / γ)
  have hc_pos : 1 ≤ c := by
    have hlt : (0 : ℚ) < (c : ℚ) :=
      lt_of_lt_of_le (by positivity : (0 : ℚ) < 2 / γ) (Nat.le_ceil _)
    have hnat : 0 < c := by exact_mod_cast hlt
    omega
  set M : ℕ := erdosStoneMinDegThreshold r t c
  have hM_pos : 1 ≤ M := one_le_erdosStoneMinDegThreshold r t c ht hc_pos
  have hM_le : M ≤ Fintype.card V := le_trans (Nat.le_mul_of_pos_left M (by omega)) hn
  have hedge_univ : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
      G.edgeFinset.card := by
    classical
    convert G.card_edgeFinset_induce_of_support_subset
      (s := ((Finset.univ : Finset V) : Set V)) (by simp only [Finset.coe_univ, Set.subset_univ])
  have hinv : γ * ((Fintype.card V : ℚ) ^ 2) +
      (1 - (r : ℚ)⁻¹ + γ) * ((Fintype.card V : ℚ) ^ 2) -
        ((Fintype.card V - Fintype.card V : ℕ) : ℚ) ≤
      2 * ((G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card : ℚ) := by
    rw [Nat.sub_self, Nat.cast_zero, sub_zero, hedge_univ]
    have hsq : (0 : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 := by positivity
    nlinarith
  exact erdos_stone_peeling hr hγ_pos hγ_le hM_pos
    (erdos_stone_min_degree r hr t ht γ hγ_pos hγ_le) G hn (Fintype.card V)
    Finset.univ Finset.card_univ hM_le hinv

/-- P. Erdős and M. Simonovits's (1966) chromatic-number Turán density pincer (pure `ℚ`): for any
finite graph `H` of exact chromatic number `r + 1` (`1 ≤ r`), (a) for every `ε > 0`, all
sufficiently large `H`-free graphs satisfy `2 * |E(G)| < (1 - 1 / r + ε) * |V(G)| ^ 2`, and
(b) for every `n : ℕ`, `SimpleGraph.turanGraph n r` is `H`-free with
`2 * SimpleGraph.turanNumber n r ≥ (1 - 1 / r) * n ^ 2 - r`. -/
theorem erdos_simonovits_chromatic_pincer {W : Type v} [Finite W] (H : SimpleGraph W)
    {r : ℕ} (hr : 1 ≤ r) (hcol : H.Colorable (r + 1)) (hnocol : ¬ H.Colorable r) :
    (∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → H.Free G →
        2 * (G.edgeFinset.card : ℚ) < (1 - (r : ℚ)⁻¹ + ε) * ((Fintype.card V : ℚ) ^ 2)) ∧
    (∀ n : ℕ, H.Free (SimpleGraph.turanGraph n r) ∧
      (1 - (r : ℚ)⁻¹) * ((n : ℚ) ^ 2) - (r : ℚ) ≤
        2 * (SimpleGraph.turanNumber n r : ℚ)) := by
  let _ : Fintype W := Fintype.ofFinite W
  constructor
  · intro ε hε
    set t : ℕ := Fintype.card W
    have ht : 1 ≤ t := by
      by_contra h0
      have hemp : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
      exact hnocol (SimpleGraph.Colorable.of_isEmpty r)
    refine ⟨erdosStoneThreshold r t ε, one_le_erdosStoneThreshold hr ht hε, ?_⟩
    intro V _ G _ hN₀ hfree
    by_contra hge
    push Not at hge
    obtain ⟨f⟩ := erdos_stone_quantitative.{u} hr ht hε G hN₀ hge
    obtain ⟨col⟩ := hcol
    have eW : W ≃ Fin t := Fintype.equivFin W
    refine hfree ⟨⟨⟨fun w => f (col w, eW w), fun {x y} hadj =>
      f.toHom.map_adj (col.valid hadj)⟩, fun x y h =>
        eW.injective (Prod.mk.inj (f.injective h)).right⟩⟩
  · intro n
    constructor
    · rintro ⟨f⟩
      exact hnocol ⟨SimpleGraph.Coloring.mk
        (fun w => ⟨(f w).val % r, Nat.mod_lt (f w).val (by omega)⟩)
        (fun {x y} hadj heq => f.toHom.map_adj hadj (congrArg Fin.val heq))⟩
    · set m : ℕ := n % r
      set q : ℕ := n / r
      have hdiv : r * q + m = n := Nat.div_add_mod n r
      have hm_le_r : m ≤ r := le_of_lt (Nat.mod_lt n (by omega))
      have hm_le_n : m ≤ n := Nat.mod_le n r
      have hsq_sub : n ^ 2 - m ^ 2 = r * (q * (r * q + 2 * m)) := by
        have h1 : n ^ 2 = r * (q * (r * q + 2 * m)) + m ^ 2 := by
          rw [← hdiv]; ring
        omega
      have hdvd2r : 2 * r ∣ (n ^ 2 - m ^ 2) * (r - 1) := by
        rw [hsq_sub]
        have heven : 2 ∣ q * (r * q + 2 * m) * (r - 1) := by
          rcases Nat.even_or_odd q with ⟨k, hq⟩ | ⟨k, hq⟩
          · rw [hq]
            refine ⟨k * (r * (k + k) + 2 * m) * (r - 1), ?_⟩; ring
          · rw [hq]
            rcases Nat.even_or_odd r with ⟨j, hrj⟩ | ⟨j, hrj⟩
            · rw [hrj]
              refine ⟨(2 * k + 1) * (j * (2 * k + 1) + m) * (j + j - 1), ?_⟩; ring
            · have hrm : r - 1 = 2 * j := by omega
              rw [hrm]
              refine ⟨(2 * k + 1) * (r * (2 * k + 1) + 2 * m) * j, ?_⟩; ring
        obtain ⟨k, hk⟩ := heven
        refine ⟨k, ?_⟩
        calc
          r * (q * (r * q + 2 * m)) * (r - 1)
              = r * (q * (r * q + 2 * m) * (r - 1)) := by ring
          _ = r * (2 * k) := by rw [hk]
          _ = 2 * r * k := by ring
      have h2r_tn : 2 * r * SimpleGraph.turanNumber n r =
          (n ^ 2 - m ^ 2) * (r - 1) + r * (m * (m - 1)) := by
        rw [SimpleGraph.turanNumber_eq, mul_add, Nat.mul_div_cancel' hdvd2r]
        have hch : 2 * m.choose 2 = m * (m - 1) := by
          rw [Nat.choose_two_right, mul_comm 2,
            Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)]
        calc
          (n ^ 2 - m ^ 2) * (r - 1) + 2 * r * m.choose 2
              = (n ^ 2 - m ^ 2) * (r - 1) + r * (2 * m.choose 2) := by ring
          _ = (n ^ 2 - m ^ 2) * (r - 1) + r * (m * (m - 1)) := by rw [hch]
      have h2r_q : 2 * (r : ℚ) * (SimpleGraph.turanNumber n r : ℚ) =
          ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) * ((r : ℚ) - 1) + (r : ℚ) * ((m : ℚ) * ((m : ℚ) - 1)) := by
        have hm2_le : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm_le_n 2
        have hmm_q : ((m * (m - 1) : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
          cases m with
          | zero => norm_num
          | succ m' =>
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m' + 1), Nat.cast_one]
        have hcast := congrArg (fun k : ℕ => (k : ℚ)) h2r_tn
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hm2_le,
          Nat.cast_sub hr, Nat.cast_pow, Nat.cast_one] at hcast
        rw [hcast, ← hmm_q, Nat.cast_mul]
      have hr_ne : (r : ℚ) ≠ 0 := by positivity
      have hr_pos : (0 : ℚ) < (r : ℚ) := by positivity
      have hm_q : (m : ℚ) ≤ (r : ℚ) := by exact_mod_cast hm_le_r
      have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
      have hmul_lb : ((r : ℚ) - 1) * ((n : ℚ) ^ 2) - (r : ℚ) ^ 2 ≤
          2 * (r : ℚ) * (SimpleGraph.turanNumber n r : ℚ) := by
        nlinarith [h2r_q]
      rw [← mul_le_mul_iff_right₀ hr_pos]
      have hLHS : (r : ℚ) * ((1 - (r : ℚ)⁻¹) * ((n : ℚ) ^ 2) - (r : ℚ)) =
          ((r : ℚ) - 1) * ((n : ℚ) ^ 2) - (r : ℚ) ^ 2 := by
        field_simp [hr_ne]
      linarith

/-! ### 5. R. Wenger's (1991) explicit algebraic bipartite `C_4`- & `C_6`-free graph (girth `8`) -/

/-- R. Wenger's (1991) algebraic bipartite graph `H₂(F)` on `Bool × (F × F × F)`. -/
@[expose] def wengerC6Graph (F : Type u) [Ring F] :
    SimpleGraph (Bool × (F × F × F)) where
  Adj
    | (false, (p₀, p₁, p₂)), (true, (l₀, l₁, l₂)) =>
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁
    | (true, (l₀, l₁, l₂)), (false, (p₀, p₁, p₂)) =>
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁
    | _, _ => False
  symm := ⟨fun u v h => by
    rcases u with ⟨_ | _, _, _, _⟩ <;> rcases v with ⟨_ | _, _, _, _⟩ <;> exact h⟩
  loopless := ⟨fun u h => by rcases u with ⟨_ | _, _, _, _⟩ <;> exact h⟩

/-- Adjacency characterization between the point (`false`) and line (`true`) parts of
`wengerC6Graph F`. -/
@[simp] theorem wengerC6Graph_adj_false_true {F : Type u} [Ring F]
    (p₀ p₁ p₂ l₀ l₁ l₂ : F) :
    (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (l₀, l₁, l₂)) ↔
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁ :=
  Iff.rfl

/-- Adjacency characterization between the line (`true`) and point (`false`) parts of
`wengerC6Graph F`. -/
@[simp] theorem wengerC6Graph_adj_true_false {F : Type u} [Ring F]
    (l₀ l₁ l₂ p₀ p₁ p₂ : F) :
    (wengerC6Graph F).Adj (true, (l₀, l₁, l₂)) (false, (p₀, p₁, p₂)) ↔
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁ :=
  Iff.rfl

/-- Vertices in the same bipartition side of `wengerC6Graph F` are non-adjacent. -/
@[simp] theorem wengerC6Graph_adj_same {F : Type u} [Ring F] (b : Bool) (p q : F × F × F) :
    ¬ (wengerC6Graph F).Adj (b, p) (b, q) := by
  cases b <;> exact id

/-- Computable decidability of adjacency in `wengerC6Graph F`. -/
instance instDecidableRelWengerC6Graph (F : Type u) [Ring F] [DecidableEq F] :
    DecidableRel (wengerC6Graph F).Adj
  | (false, (p₀, p₁, p₂)), (true, (l₀, l₁, l₂)) =>
    inferInstanceAs (Decidable (l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁))
  | (true, (l₀, l₁, l₂)), (false, (p₀, p₁, p₂)) =>
    inferInstanceAs (Decidable (l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁))
  | (false, _), (false, _) => isFalse id
  | (true, _), (true, _) => isFalse id

private lemma wengerAdj_fst_ne {F : Type u} [Ring F] {u v : Bool × (F × F × F)}
    (h : (wengerC6Graph F).Adj u v) : u.fst ≠ v.fst := by
  rcases u with ⟨_ | _, _, _, _⟩ <;> rcases v with ⟨_ | _, _, _, _⟩
  · exact False.elim h
  · exact Bool.false_ne_true
  · exact Bool.false_ne_true.symm
  · exact False.elim h

private lemma wengerAdj_fst_eq_not {F : Type u} [Ring F] {u v : Bool × (F × F × F)}
    (h : (wengerC6Graph F).Adj u v) : v.fst = !u.fst := by
  have hne := wengerAdj_fst_ne h
  cases hu : u.fst <;> cases hv : v.fst <;> rw [hu, hv] at hne
  · exact (hne rfl).elim
  · rfl
  · rfl
  · exact (hne rfl).elim

private lemma wenger_eq_of_common_true {F : Type u} [Ring F]
    {a₀ a₁ a₂ b₀ b₁ b₂ l₀ l₁ l₂ : F}
    (h₁ : (wengerC6Graph F).Adj (false, (a₀, a₁, a₂)) (true, (l₀, l₁, l₂)))
    (h₂ : (wengerC6Graph F).Adj (false, (b₀, b₁, b₂)) (true, (l₀, l₁, l₂)))
    (h0 : a₀ = b₀) : (a₀, a₁, a₂) = (b₀, b₁, b₂) := by
  subst h0
  have h11 : a₁ = b₁ := add_left_cancel (h₁.left.trans h₂.left.symm)
  have h12 : a₂ = b₂ := add_left_cancel (h₁.right.trans h₂.right.symm)
  subst h11; subst h12; rfl

private lemma wenger_eq_of_common_false {F : Type u} [Ring F]
    {p₀ p₁ p₂ x₀ x₁ x₂ y₀ y₁ y₂ : F}
    (h₁ : (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (x₀, x₁, x₂)))
    (h₂ : (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (y₀, y₁, y₂)))
    (h0 : x₀ = y₀) : (x₀, x₁, x₂) = (y₀, y₁, y₂) := by
  subst h0
  have h11 : x₁ = y₁ := add_right_cancel (h₁.left.trans h₂.left.symm)
  subst h11
  have h12 : x₂ = y₂ := add_right_cancel (h₁.right.trans h₂.right.symm)
  subst h12; rfl

/-- Exact vertex count `2 * q ^ 3`, exact `q`-regularity, and exact edge count `q ^ 4`
(`= (|V| / 2) ^ (4 / 3)`) of `wengerC6Graph F` over every finite field `F` (including
`char F = 2` and `char F = 3`). -/
theorem wengerC6Graph_card_deg_and_edges (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Bool × (F × F × F)) = 2 * Fintype.card F ^ 3 ∧
    (∀ v : Bool × (F × F × F), (wengerC6Graph F).degree v = Fintype.card F) ∧
    (wengerC6Graph F).edgeFinset.card = Fintype.card F ^ 4 := by
  have hcardV : Fintype.card (Bool × (F × F × F)) = 2 * Fintype.card F ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_bool]
    ring
  have hdeg : ∀ v : Bool × (F × F × F), (wengerC6Graph F).degree v = Fintype.card F := by
    rintro ⟨b, p₀, p₁, p₂⟩
    rw [SimpleGraph.degree, ← Finset.card_univ (α := F)]
    refine Finset.card_bij (fun w _ => w.snd.fst) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · rintro ⟨b₁, x₁, y₁, z₁⟩ h₁ ⟨b₂, x₂, y₂, z₂⟩ h₂ heq
      have ha₁ := ((wengerC6Graph F).mem_neighborFinset _ _).mp h₁
      have ha₂ := ((wengerC6Graph F).mem_neighborFinset _ _).mp h₂
      have hb₁ := wengerAdj_fst_eq_not ha₁
      have hb₂ := wengerAdj_fst_eq_not ha₂
      dsimp only at heq hb₁ hb₂
      subst hb₁; subst hb₂
      cases b
      · exact congrArg (Prod.mk true) (wenger_eq_of_common_false ha₁ ha₂ heq)
      · exact congrArg (Prod.mk false) (wenger_eq_of_common_true ha₁.symm ha₂.symm heq)
    · intro t _
      cases b with
      | false =>
        refine ⟨(true, (t, p₀ * t - p₁, p₀ * (p₀ * t - p₁) - p₂)),
          ((wengerC6Graph F).mem_neighborFinset _ _).mpr
            ⟨sub_add_cancel _ _, sub_add_cancel _ _⟩, rfl⟩
      | true =>
        refine ⟨(false, (t, t * p₀ - p₁, t * p₁ - p₂)),
          ((wengerC6Graph F).mem_neighborFinset _ _).mpr
            ⟨add_sub_cancel _ _, add_sub_cancel _ _⟩, rfl⟩
  have hedge : (wengerC6Graph F).edgeFinset.card = Fintype.card F ^ 4 := by
    have htw := (wengerC6Graph F).sum_degrees_eq_twice_card_edges
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardV] at htw
    have hpow : 2 * Fintype.card F ^ 3 * Fintype.card F = 2 * Fintype.card F ^ 4 := by ring
    omega
  exact ⟨hcardV, hdeg, hedge⟩

private lemma wengerC6Graph_shift_cycle_false (F : Type u) [Ring F] {k : ℕ}
    (h : SimpleGraph.cycleGraph (k + 2) ⊑ wengerC6Graph F) :
    ∃ g : Fin (k + 2) → Bool × (F × F × F),
      Function.Injective g ∧
      (∀ i : Fin (k + 2), (wengerC6Graph F).Adj (g i) (g (i + 1))) ∧
      (g 0).fst = false := by
  obtain ⟨f⟩ := h
  have hedge : ∀ i : Fin (k + 2), (wengerC6Graph F).Adj (f i) (f (i + 1)) := fun i =>
    f.toHom.map_adj (Or.inr (add_sub_cancel_left i 1))
  cases h0 : (f 0).fst
  · exact ⟨f, f.injective, hedge, h0⟩
  · refine ⟨fun i => f (i + 1), fun i j hij => add_right_cancel (f.injective hij),
      fun i => hedge (i + 1), ?_⟩
    have h01 : (wengerC6Graph F).Adj (f 0) (f (0 + 1)) := hedge 0
    rw [wengerAdj_fst_eq_not h01, h0]
    rfl

private lemma wengerC6Graph_no_odd_cycle (F : Type u) [Ring F] {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.cycleGraph (2 * m + 1)).Free (wengerC6Graph F) := by
  rintro ⟨f⟩
  have hstep : ∀ i : Fin (2 * m + 1), (f (i + 1)).fst = !(f i).fst := by
    intro i
    have hadj : (SimpleGraph.cycleGraph (2 * m + 1)).Adj i (i + 1) := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      have hsub : (i + 1 - i : Fin (2 * m + 1)) = 1 := add_sub_cancel_left i 1
      rw [hsub]
      change 1 % (2 * m + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    exact wengerAdj_fst_eq_not (f.toHom.map_adj hadj)
  let pt : ℕ → Fin (2 * m + 1) := fun k => ⟨k % (2 * m + 1), Nat.mod_lt k (by omega)⟩
  have hpt_succ : ∀ k : ℕ, pt (k + 1) = pt k + 1 := by
    intro k
    refine Fin.ext ?_
    change (k + 1) % (2 * m + 1) = (k % (2 * m + 1) + 1 % (2 * m + 1)) % (2 * m + 1)
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_add_mod]
  have hiter : ∀ k : ℕ, (f (pt k)).fst =
      if k % 2 = 0 then (f 0).fst else !(f 0).fst := by
    intro k
    induction k with
    | zero =>
      have hpt0 : pt 0 = 0 := Fin.ext (Nat.zero_mod _)
      rw [hpt0]
      simp only [Nat.zero_mod, ↓reduceIte]
    | succ k ih =>
      rw [hpt_succ k, hstep, ih]
      by_cases hk : k % 2 = 0
      · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, ↓reduceIte]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, ↓reduceIte, Bool.not_not]
  have hwrap := hiter (2 * m + 1)
  have hpt_wrap : pt (2 * m + 1) = 0 := Fin.ext (Nat.mod_self _)
  have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
  simp only [hpt_wrap, hodd, ↓reduceIte] at hwrap
  cases h0 : (f 0).fst <;> rw [h0] at hwrap <;> exact Bool.noConfusion hwrap

private lemma wengerC6Graph_no_C4 (F : Type u) [Field F] :
    (SimpleGraph.cycleGraph 4).Free (wengerC6Graph F) := by
  intro hcopy
  obtain ⟨g, hg_inj, hg_adj, h0f⟩ := wengerC6Graph_shift_cycle_false F hcopy
  have e01 : (wengerC6Graph F).Adj (g 0) (g 1) := hg_adj 0
  have e12 : (wengerC6Graph F).Adj (g 1) (g 2) := hg_adj 1
  have e23 : (wengerC6Graph F).Adj (g 2) (g 3) := hg_adj 2
  have e30 : (wengerC6Graph F).Adj (g 3) (g 0) := hg_adj 3
  have h1t : (g 1).fst = true := by rw [wengerAdj_fst_eq_not e01, h0f]; rfl
  have h2f : (g 2).fst = false := by rw [wengerAdj_fst_eq_not e12, h1t]; rfl
  have h3t : (g 3).fst = true := by rw [wengerAdj_fst_eq_not e23, h2f]; rfl
  rcases hp0 : g 0 with ⟨b0, a₀, a₁, a₂⟩
  rcases hp1 : g 1 with ⟨b1, x₀, x₁, x₂⟩
  rcases hp2 : g 2 with ⟨b2, b₀, b₁, b₂⟩
  rcases hp3 : g 3 with ⟨b3, y₀, y₁, y₂⟩
  rw [hp0] at h0f; dsimp only at h0f; subst h0f
  rw [hp1] at h1t; dsimp only at h1t; subst h1t
  rw [hp2] at h2f; dsimp only at h2f; subst h2f
  rw [hp3] at h3t; dsimp only at h3t; subst h3t
  rw [hp0, hp1] at e01
  rw [hp1, hp2] at e12
  rw [hp2, hp3] at e23
  rw [hp3, hp0] at e30
  have hprod : (a₀ - b₀) * (x₀ - y₀) = 0 := by
    have hcalc : (a₀ - b₀) * (x₀ - y₀) =
        (a₀ * x₀ - b₀ * x₀ + b₀ * y₀ - a₀ * y₀) := by ring
    rw [hcalc, ← e01.left, ← e12.left, ← e23.left, ← e30.left]
    ring
  rcases mul_eq_zero.mp hprod with hab | hxy
  · have heq := wenger_eq_of_common_true e01 e12.symm (sub_eq_zero.mp hab)
    exact (by decide : (0 : Fin 4) ≠ 2) (hg_inj (by rw [hp0, hp2, heq]))
  · have heq := wenger_eq_of_common_false e01 e30.symm (sub_eq_zero.mp hxy)
    exact (by decide : (1 : Fin 4) ≠ 3) (hg_inj (by rw [hp1, hp3, heq]))

private lemma wengerC6Graph_no_C6 (F : Type u) [Field F] :
    (SimpleGraph.cycleGraph 6).Free (wengerC6Graph F) := by
  intro hcopy
  obtain ⟨g, hg_inj, hg_adj, h0f⟩ := wengerC6Graph_shift_cycle_false F hcopy
  have e01 : (wengerC6Graph F).Adj (g 0) (g 1) := hg_adj 0
  have e12 : (wengerC6Graph F).Adj (g 1) (g 2) := hg_adj 1
  have e23 : (wengerC6Graph F).Adj (g 2) (g 3) := hg_adj 2
  have e34 : (wengerC6Graph F).Adj (g 3) (g 4) := hg_adj 3
  have e45 : (wengerC6Graph F).Adj (g 4) (g 5) := hg_adj 4
  have e50 : (wengerC6Graph F).Adj (g 5) (g 0) := hg_adj 5
  have h1t : (g 1).fst = true := by rw [wengerAdj_fst_eq_not e01, h0f]; rfl
  have h2f : (g 2).fst = false := by rw [wengerAdj_fst_eq_not e12, h1t]; rfl
  have h3t : (g 3).fst = true := by rw [wengerAdj_fst_eq_not e23, h2f]; rfl
  have h4f : (g 4).fst = false := by rw [wengerAdj_fst_eq_not e34, h3t]; rfl
  have h5t : (g 5).fst = true := by rw [wengerAdj_fst_eq_not e45, h4f]; rfl
  rcases hp0 : g 0 with ⟨b0, a₀, a₁, a₂⟩
  rcases hp1 : g 1 with ⟨b1, x₀, x₁, x₂⟩
  rcases hp2 : g 2 with ⟨b2, b₀, b₁, b₂⟩
  rcases hp3 : g 3 with ⟨b3, y₀, y₁, y₂⟩
  rcases hp4 : g 4 with ⟨b4, c₀, c₁, c₂⟩
  rcases hp5 : g 5 with ⟨b5, z₀, z₁, z₂⟩
  rw [hp0] at h0f; dsimp only at h0f; subst h0f
  rw [hp1] at h1t; dsimp only at h1t; subst h1t
  rw [hp2] at h2f; dsimp only at h2f; subst h2f
  rw [hp3] at h3t; dsimp only at h3t; subst h3t
  rw [hp4] at h4f; dsimp only at h4f; subst h4f
  rw [hp5] at h5t; dsimp only at h5t; subst h5t
  rw [hp0, hp1] at e01
  rw [hp1, hp2] at e12
  rw [hp2, hp3] at e23
  rw [hp3, hp4] at e34
  rw [hp4, hp5] at e45
  rw [hp5, hp0] at e50
  have hab : a₀ ≠ b₀ := fun heq => by
    have h := wenger_eq_of_common_true e01 e12.symm heq
    exact (by decide : (0 : Fin 6) ≠ 2) (hg_inj (by rw [hp0, hp2, h]))
  have hac : a₀ ≠ c₀ := fun heq => by
    have h := wenger_eq_of_common_true e50.symm e45 heq
    exact (by decide : (0 : Fin 6) ≠ 4) (hg_inj (by rw [hp0, hp4, h]))
  have hxz : x₀ ≠ z₀ := fun heq => by
    have h := wenger_eq_of_common_false e01 e50.symm heq
    exact (by decide : (1 : Fin 6) ≠ 5) (hg_inj (by rw [hp1, hp5, h]))
  have hA : a₀ * (x₀ - z₀) + b₀ * (y₀ - x₀) + c₀ * (z₀ - y₀) = 0 := by
    have hsum : a₀ * (x₀ - z₀) + b₀ * (y₀ - x₀) + c₀ * (z₀ - y₀) =
        (a₀ * x₀ - b₀ * x₀ + b₀ * y₀ - c₀ * y₀ + c₀ * z₀ - a₀ * z₀) := by ring
    rw [hsum, ← e01.left, ← e12.left, ← e23.left, ← e34.left, ← e45.left, ← e50.left]
    ring
  have hB : a₀ ^ 2 * (x₀ - z₀) + b₀ ^ 2 * (y₀ - x₀) + c₀ ^ 2 * (z₀ - y₀) = 0 := by
    have hdx : x₁ - z₁ = a₀ * (x₀ - z₀) := by
      have : x₁ - z₁ = (x₁ + a₁) - (z₁ + a₁) := by ring
      rw [this, e01.left, e50.left]; ring
    have hdy : y₁ - x₁ = b₀ * (y₀ - x₀) := by
      have : y₁ - x₁ = (y₁ + b₁) - (x₁ + b₁) := by ring
      rw [this, e23.left, e12.left]; ring
    have hdz : z₁ - y₁ = c₀ * (z₀ - y₀) := by
      have : z₁ - y₁ = (z₁ + c₁) - (y₁ + c₁) := by ring
      rw [this, e45.left, e34.left]; ring
    have hB1 : a₀ * (x₁ - z₁) + b₀ * (y₁ - x₁) + c₀ * (z₁ - y₁) = 0 := by
      have hsum : a₀ * (x₁ - z₁) + b₀ * (y₁ - x₁) + c₀ * (z₁ - y₁) =
          (a₀ * x₁ - b₀ * x₁ + b₀ * y₁ - c₀ * y₁ + c₀ * z₁ - a₀ * z₁) := by ring
      rw [hsum, ← e01.right, ← e12.right, ← e23.right, ← e34.right, ← e45.right, ← e50.right]
      ring
    rw [hdx, hdy, hdz] at hB1
    calc
      a₀ ^ 2 * (x₀ - z₀) + b₀ ^ 2 * (y₀ - x₀) + c₀ ^ 2 * (z₀ - y₀)
          = a₀ * (a₀ * (x₀ - z₀)) + b₀ * (b₀ * (y₀ - x₀)) + c₀ * (c₀ * (z₀ - y₀)) := by ring
      _ = 0 := hB1
  have hzero : (a₀ - c₀) * (a₀ - b₀) * (x₀ - z₀) = 0 := by
    have hident : (a₀ - c₀) * (a₀ - b₀) * (x₀ - z₀) =
        (a₀ ^ 2 * (x₀ - z₀) + b₀ ^ 2 * (y₀ - x₀) + c₀ ^ 2 * (z₀ - y₀)) -
        (b₀ + c₀) * (a₀ * (x₀ - z₀) + b₀ * (y₀ - x₀) + c₀ * (z₀ - y₀)) := by ring
    rw [hident, hB, hA]
    ring
  have hne : (a₀ - c₀) * (a₀ - b₀) * (x₀ - z₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hab)) (sub_ne_zero.mpr hxz)
  exact hne hzero

private def wengerC8Verts (F : Type u) [Ring F] : Fin 8 → Bool × (F × F × F)
  | ⟨0, _⟩ => (false, (0, 0, 0))
  | ⟨1, _⟩ => (true, (0, 0, 0))
  | ⟨2, _⟩ => (false, (-1, 0, 0))
  | ⟨3, _⟩ => (true, (1, -1, 1))
  | ⟨4, _⟩ => (false, (0, 1, -1))
  | ⟨5, _⟩ => (true, (0, -1, 1))
  | ⟨6, _⟩ => (false, (-1, 1, 0))
  | ⟨7, _⟩ => (true, (-1, 0, 0))

/-- Exact girth `8` (bipartite, `egirth = 8`, `girth = 8`, every `C_k` for `3 ≤ k ≤ 7` forbidden,
and explicit `C_8` copy present) of `wengerC6Graph F` over EVERY field `F` of arbitrary
characteristic (including `ZMod 2`, `ZMod 3`, and `ℚ`). -/
theorem wengerC6Graph_bipartite_and_exact_girth_eight (F : Type u) [Field F] :
    (wengerC6Graph F).IsBipartite ∧
    (wengerC6Graph F).egirth = 8 ∧
    (wengerC6Graph F).girth = 8 ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ 7 → (SimpleGraph.cycleGraph k).Free (wengerC6Graph F)) ∧
    SimpleGraph.cycleGraph 8 ⊑ wengerC6Graph F := by
  have hbip : (wengerC6Graph F).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v => if v.fst then (1 : Fin 2) else (0 : Fin 2))
      (fun {u v} hadj => by
        have hne := wengerAdj_fst_ne hadj
        cases hu : u.fst <;> cases hv : v.fst <;> rw [hu, hv] at hne
        · exact (hne rfl).elim
        · decide
        · decide
        · exact (hne rfl).elim)⟩
  have hno37 : ∀ k : ℕ, 3 ≤ k → k ≤ 7 → (SimpleGraph.cycleGraph k).Free (wengerC6Graph F) := by
    intro k hk3 hk7
    match k with
    | 3 => exact wengerC6Graph_no_odd_cycle F (m := 1) (by omega)
    | 4 => exact wengerC6Graph_no_C4 F
    | 5 => exact wengerC6Graph_no_odd_cycle F (m := 2) (by omega)
    | 6 => exact wengerC6Graph_no_C6 F
    | 7 => exact wengerC6Graph_no_odd_cycle F (m := 3) (by omega)
  have hC8 : SimpleGraph.cycleGraph 8 ⊑ wengerC6Graph F := by
    refine ⟨⟨⟨wengerC8Verts F, ?_⟩, ?_⟩⟩
    · intro i j hadj
      fin_cases i <;> fin_cases j <;>
        simp only [SimpleGraph.cycleGraph_adj] at hadj <;>
        first
        | (exfalso; revert hadj; decide)
        | (dsimp only [wengerC6Graph, wengerC8Verts]; constructor <;> ring)
    · intro i j hij
      change wengerC8Verts F i = wengerC8Verts F j at hij
      have h10 : (1 : F) ≠ 0 := one_ne_zero
      have hm10 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      fin_cases i <;> fin_cases j <;>
        simp only [wengerC8Verts, Prod.mk.injEq, reduceCtorEq, false_and,
          true_and, and_true] at hij ⊢ <;>
        first
        | exact False.elim (hm10 hij.left)
        | exact False.elim (hm10 hij.left.symm)
        | exact False.elim (h10 hij.left)
        | exact False.elim (h10 hij.left.symm)
        | exact False.elim (hm10 hij.right.left)
        | exact False.elim (hm10 hij.right.left.symm)
        | exact False.elim (hm10 hij)
        | exact False.elim (hm10 hij.symm)
        | exact False.elim (h10 hij)
        | exact False.elim (h10 hij.symm)
  have hegirth : (wengerC6Graph F).egirth = 8 := by
    apply le_antisymm
    · obtain ⟨v, p, hp, hlen⟩ :=
        (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp hC8
      simpa only [hlen, Nat.cast_ofNat] using hp.egirth_le_length
    · rw [SimpleGraph.le_egirth]
      intro a w hw
      have h3 : 3 ≤ w.length := hw.three_le_length
      have h8 : 8 ≤ w.length := by
        by_contra hlt
        have hk7 : w.length ≤ 7 := by omega
        exact hno37 w.length h3 hk7
          ((SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr ⟨a, w, hw, rfl⟩)
      exact_mod_cast h8
  have hgirth : (wengerC6Graph F).girth = 8 := by
    rw [SimpleGraph.girth, hegirth]
    rfl
  exact ⟨hbip, hegirth, hgirth, hno37, hC8⟩

end Cslib.SimpleGraph.ErdosStoneMoonMoser
