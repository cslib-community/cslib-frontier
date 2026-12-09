/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Multiset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# Bondy–Chvátal–Erdős Hamiltonian theory, Rédei–Landau tournaments, and Edmonds–Gallai

Zero-`Real` formalization of three classical combinatorial graph-theory pillars:

1. **Hamiltonian closure, degree sequences, and connectivity–independence criteria:**
   Ore–Bondy–Chvátal 2-opt edge-addition invariance (`isHamiltonian_iff_addSingleEdge`),
   Bondy–Chvátal closure equivalence (`isHamiltonian_iff_bondyChvatalClosure`), Ore's
   (`ore_isHamiltonian`) and Dirac's (`dirac_isHamiltonian`) theorems, Chvátal's exact
   degree-sequence theorem (`chvatal_degree_sequence_isHamiltonian`) paired with his extremal
   non-Hamiltonian graphs (`chvatalExtremalGraph`, `chvatalExtremalGraph_sharp`), and the
   Chvátal–Erdős Hamiltonian cycle and path theorems (`chvatal_erdos_isHamiltonian`,
   `chvatal_erdos_hasHamiltonianPath`) on `SimpleGraph.IsVertexConnected`.
2. **Tournament parity, vertex-pancyclicity, and score sequences:**
   Berge's universal digraph-complement Hamiltonian-path parity theorem
   (`digraph_hamPath_card_mod_two_eq_compl`), Rédei's odd-Hamiltonian-path theorem for finite
   tournaments (`redei_odd_tournament_hamPaths_fin`, `redei_exists_and_odd_tournament_hamPaths`),
   Camion's strong-connectivity characterization and Moon's vertex-pancyclicity theorem
   (`camion_and_moon_tournament_iff`), and Landau's complete score-sequence majorization
   characterization (`landau_score_sequence_iff`).
3. **Edmonds–Gallai matching structure and Petersen's cubic matching theorem:**
   The canonical Gallai–Edmonds partition `(gallaiD, gallaiA, gallaiC)` with factor-critical
   odd components, maximum-matching structure, and Tutte–Berge barrier identity
   (`edmonds_gallai_decomposition`, Edmonds 1965, *Paths, trees, and flowers*; [Schrijver2003],
   Vol. A, §24.4b), yielding Petersen's (1891) theorem that every finite `3`-regular simple graph
   with at most `2` bridges has a perfect matching (`petersen_perfectMatching_of_bridges_le_two`,
   `petersen_perfectMatching_of_bridgeless`), together with Sylvester's `16`-vertex `3`-bridge
   cubic sharpness graph (`sylvesterThreeBridgeCubicGraph`,
   `sylvesterThreeBridgeCubicGraph_no_perfectMatching`).

## Relation to existing modules

This module builds directly on zero-`Real` `SimpleGraph.IsVertexConnected`
(`VertexConnectivity`) and `SimpleGraph.Subgraph.IsMaximumMatching` (`Berge`), complementing
`TutteBerge` (Tutte–Berge duality via `Subgraph.IsMatching`), `CubicMatching` (the `7/8`
vertex-coverage lower bound via `TutteBerge`), and `Layouts/BridgelessCubic` (bridgeless
multigraphs via `Real`). Matchings, Gallai–Edmonds partitions, and induced connected components are
defined computably on `Finset (Sym2 V)` and `Finset V`, and exported bridge theorems connect them
directly to Mathlib's `SimpleGraph.Walk.IsHamiltonian`,
`SimpleGraph.Subgraph.{IsMatching,IsPerfectMatching}`, `SimpleGraph.Subgraph.IsMaximumMatching`,
and `SimpleGraph.ConnectedComponent`.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.addSingleEdge`: adding a single edge between two
  vertices of a `SimpleGraph`.
* `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalStep`,
  `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalClosureAux`,
  `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalClosure`: synchronous Bondy–Chvátal
  closure step and iterated canonical closure.
* `Cslib.Combinatorics.HamiltonianAndGallai.sortedDegrees`: nondecreasing sorted degree sequence.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatalExtremalGraph`: Chvátal's extremal
  non-Hamiltonian graph `(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` on `Fin n`.
* `Cslib.Combinatorics.HamiltonianAndGallai.HasHamiltonianPath`: nonempty spanning simple path
  (Hamiltonian path) existence in a finite simple graph.
* `Cslib.Combinatorics.HamiltonianAndGallai.IsTournament`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsDigraphHamPath`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsStronglyConnDigraph`,
  `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleOfLength`,
  `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleThrough`,
  `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore`: tournament, directed Hamiltonian path,
  strong connectivity, directed `ℓ`-cycle (and cycle through a vertex), and computable out-degree
  score definitions.
* `Cslib.Combinatorics.HamiltonianAndGallai.IsEdgeMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.matchedFinset`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsPerfEdgeMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.maxMatchingSize`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsMaxEdgeMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.gallaiD`,
  `Cslib.Combinatorics.HamiltonianAndGallai.gallaiA`,
  `Cslib.Combinatorics.HamiltonianAndGallai.gallaiC`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsFactorCritical`,
  `Cslib.Combinatorics.HamiltonianAndGallai.iterInducedNbh`,
  `Cslib.Combinatorics.HamiltonianAndGallai.inducedCompFinsets`: computable `Finset`-based
  matching API, Gallai–Edmonds partition, factor-criticality, and induced connected components.
* `Cslib.Combinatorics.HamiltonianAndGallai.sylvesterThreeBridgeCubicGraph`: Sylvester's
  `16`-vertex `3`-bridge cubic graph with no perfect matching.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_addSingleEdge`: Ore–Bondy–Chvátal
  2-opt edge-addition invariance.
* `Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_bondyChvatalClosure`: Bondy–Chvátal
  Hamiltonian closure equivalence.
* `Cslib.Combinatorics.HamiltonianAndGallai.ore_isHamiltonian`,
  `Cslib.Combinatorics.HamiltonianAndGallai.dirac_isHamiltonian`: Ore's and Dirac's theorems.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_degree_sequence_isHamiltonian`,
  `Cslib.Combinatorics.HamiltonianAndGallai.chvatalExtremalGraph_sharp`: Chvátal's exact
  degree-sequence theorem and sharpness.
* `Cslib.Combinatorics.HamiltonianAndGallai.hasHamiltonianPath_iff_exists_walk_isHamiltonian`:
  bridge between `HasHamiltonianPath` and `SimpleGraph.Walk.IsHamiltonian`.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_isHamiltonian`,
  `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_hasHamiltonianPath`: Chvátal–Erdős
  Hamiltonian cycle and path theorems on `SimpleGraph.IsVertexConnected`.
* `Cslib.Combinatorics.HamiltonianAndGallai.digraph_hamPath_card_mod_two_eq_compl`: Berge's
  digraph-complement Hamiltonian-path parity theorem.
* `Cslib.Combinatorics.HamiltonianAndGallai.redei_odd_tournament_hamPaths_fin`,
  `Cslib.Combinatorics.HamiltonianAndGallai.redei_exists_and_odd_tournament_hamPaths`: Rédei's
  odd-Hamiltonian-path tournament theorem.
* `Cslib.Combinatorics.HamiltonianAndGallai.camion_and_moon_tournament_iff`: Camion's
  strong-connectivity characterization and Moon's vertex-pancyclicity theorem.
* `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore_eq_ncard`,
  `Cslib.Combinatorics.HamiltonianAndGallai.landau_score_sequence_iff`: computable-to-`Set.ncard`
  out-degree bridge and Landau's tournament score-sequence characterization.
* `Cslib.Combinatorics.HamiltonianAndGallai.edmonds_gallai_decomposition`: Edmonds–Gallai
  canonical matching structure theorem.
* `Cslib.Combinatorics.HamiltonianAndGallai.isEdgeMatching_iff_exists_subgraph_isMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.exists_isPerfEdgeMatching_iff_exists_isPerfectMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.isMaximumMatching_ncard_eq_maxMatchingSize`,
  `Cslib.Combinatorics.HamiltonianAndGallai.isMaxEdgeMatching_iff_exists_isMaximumMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.mem_gallaiD_iff_exists_isMaximumMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.mem_inducedCompFinsets_iff_exists_connectedComponent`,
  `Cslib.Combinatorics.HamiltonianAndGallai.card_inducedCompFinsets_eq_natCard_connectedComponent`:
  bridges connecting the computable `Finset` matching/component API to `SimpleGraph.Subgraph`
  matchings (`Berge`) and `SimpleGraph.ConnectedComponent`.
* `Cslib.Combinatorics.HamiltonianAndGallai.petersen_perfectMatching_of_bridges_le_two`,
  `Cslib.Combinatorics.HamiltonianAndGallai.petersen_perfectMatching_of_bridgeless`,
  `Cslib.Combinatorics.HamiltonianAndGallai.sylvesterThreeBridgeCubicGraph_no_perfectMatching`:
  Petersen's (1891) `≤ 2`-bridge and bridgeless cubic matching theorems, and Sylvester's
  `3`-bridge sharpness graph.

## References

* G. A. Dirac, *Some theorems on abstract graphs*, Proc. London Math. Soc. (3) **2** (1952),
  69–81.
* O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly **67** (1960), no. 1, 55.
* V. Chvátal, *On Hamilton's ideals*, J. Combin. Theory Ser. B **12** (1972), no. 2, 163–168.
* V. Chvátal and P. Erdős, *A note on Hamiltonian circuits*, Discrete Math. **2** (1972), no. 2,
  111–113.
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. **15** (1976), no. 2,
  111–135.
* L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Sci. Szeged **7** (1934), 39–43.
* C. Berge, *Graphs and Hypergraphs*, North-Holland, Amsterdam, 1973, Ch. 10, §2.
* P. Camion, *Chemins et circuits hamiltoniens des graphes complets*, C. R. Acad. Sci. Paris
  **249** (1959), 2151–2152.
* J. W. Moon, *On subtournaments of a tournament*, Canad. Math. Bull. **9** (1966), no. 3,
  297–301.
* H. G. Landau, *On dominance relations and the structure of animal societies: III. The condition
  for a score structure*, Bull. Math. Biophys. **15** (1953), 143–148.
* T. Gallai, *Kritische Graphen II*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **8** (1963),
  373–395; *Maximale Systeme unabhängiger Kanten*, ibid. **9** (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. **17** (1965), 449–467.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §24.4b (pp. 423–425).
* J. Petersen, *Die Theorie der regulären graphs*, Acta Math. **15** (1891), 193–220.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### 1. Bondy–Chvátal closure, Ore, Dirac, Chvátal degree sequence, & Chvátal–Erdős -/

private lemma eq_of_add_mod_eq {a b r n : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + r) % n = (b + r) % n) : a = b := by
  have hmod : ∀ x < n, (x + r % n) % n = if x + r % n < n then x + r % n else x + r % n - n := by
    intro x hx
    have hr : r % n < n := Nat.mod_lt r (by omega)
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc (x + r % n) % n = ((x + r % n - n) + n) % n := by congr 1; omega
        _ = (x + r % n - n) % n := Nat.add_mod_right _ _
        _ = x + r % n - n := Nat.mod_eq_of_lt (by omega)
  have h' : (a + r % n) % n = (b + r % n) % n := by
    rw [Nat.add_mod a (r % n), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod b (r % n), Nat.mod_mod, ← Nat.add_mod]
    exact h
  rw [hmod a ha, hmod b hb] at h'
  split_ifs at h' <;> omega

private lemma add_succ_mod_ne {i r n : ℕ} (hi : i + 1 < n) (hr : r < n) :
    (i + 1 + r) % n ≠ r := fun h => by
  have h0 : (i + 1 + r) % n = (0 + r) % n := by rw [Nat.zero_add, Nat.mod_eq_of_lt hr]; exact h
  have := eq_of_add_mod_eq hi (by omega) h0
  omega

private lemma isHamiltonian_iff_exists_cycEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔
      ∃ f : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  set n := Fintype.card V with hn
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard,
    SimpleGraph.isContained_iff_exists_le_comap]
  constructor
  · rintro ⟨f, hle⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin n⟩
    refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
    have hadj : (SimpleGraph.cycleGraph n).Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      have hi := i.isLt
      simp only [Fin.val_sub]
      by_cases hlast : i.val + 1 = n
      · have hmod : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod]
        have hsub : n - i.val + 0 = 1 := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : (n - i.val + (i.val + 1)) % n = 1 := by
          have : n - i.val + (i.val + 1) = n + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        exact this
    exact hle hadj
  · rintro ⟨f, hadj⟩
    refine ⟨f.toEmbedding, fun a b hab => ?_⟩
    rw [SimpleGraph.cycleGraph_adj'] at hab
    have hstep : ∀ x y : Fin n, (x - y).val = 1 →
        x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro x y hxy
      simp only [Fin.val_sub] at hxy
      apply Fin.ext
      apply eq_of_add_mod_eq x.isLt (Nat.mod_lt _ (by omega)) (r := n - y.val)
      rw [Nat.add_comm x.val, hxy, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : y.val + 1 + (n - y.val) = n + 1 := by have := y.isLt; omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rcases hab with h | h
    · rw [hstep a b h]; exact (hadj b).symm
    · rw [hstep b a h]; exact hadj a

/-- Adding a single edge between vertices `u` and `v` in `G`. -/
@[expose] def addSingleEdge {V : Type u} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x) (fun ⟨hne, _⟩ => hne rfl)⟩

instance instDecidableRelAddSingleEdgeAdj {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (addSingleEdge G u v).Adj :=
  fun _ _ => by unfold addSingleEdge; dsimp only; infer_instance

private lemma le_addSingleEdge {V : Type u} (G : SimpleGraph V) (u v : V) :
    G ≤ addSingleEdge G u v :=
  fun _ _ h => Or.inl h

/-- **Ore–Bondy–Chvátal edge-addition invariance** (Ore 1960; Bondy–Chvátal 1976; exact locators not
verified offline): for `3 ≤ Fintype.card V` and distinct `u, v` with
`Fintype.card V ≤ G.degree u + G.degree v`, `G` is Hamiltonian iff `addSingleEdge G u v` is
Hamiltonian. -/
theorem isHamiltonian_iff_addSingleEdge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian ↔ (addSingleEdge G u v).IsHamiltonian := by
  refine ⟨SimpleGraph.IsHamiltonian.mono (le_addSingleEdge G u v), fun hH => ?_⟩
  by_cases hadjuv : G.Adj u v
  · have hEq : addSingleEdge G u v = G := by
      ext x y
      simp only [addSingleEdge]
      constructor
      · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact h
        · exact hadjuv
        · exact hadjuv.symm
      · exact Or.inl
    rwa [hEq] at hH
  · set n := Fintype.card V with hn
    rw [isHamiltonian_iff_exists_cycEquiv _ hcard] at hH ⊢
    obtain ⟨f, hf⟩ := hH
    by_cases hall : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
    · exact ⟨f, hall⟩
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hk_new := (hf k).resolve_left hk
    -- Build a bijection g : Fin n ≃ V with g 0 = u, g (n - 1) = v, and consecutive G-edges.
    have hg_ex : ∃ g : Fin n ≃ V, g ⟨0, by omega⟩ = u ∧ g ⟨n - 1, by omega⟩ = v ∧
        ∀ i : Fin (n - 1), G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := by
      have hother : ∀ j : Fin n, j ≠ k →
          G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
        intro j hjk
        rcases hf j with h | ⟨_, hpair⟩
        · exact h
        · exfalso
          have hfk := hk_new.right
          have h1 : f j = u ∧ f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = v ∨
              f j = v ∧ f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = u := hpair
          have hno2 : j = ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ →
              ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = k → False := by
            intro h1' h2'
            have hv1 : j.val = (k.val + 1) % n := congrArg Fin.val h1'
            have hv2 : (j.val + 1) % n = k.val := congrArg Fin.val h2'
            have h20 : (2 + k.val) % n = (0 + k.val) % n := by
              calc (2 + k.val) % n = (k.val + 1 + 1) % n := by congr 1; omega
                _ = ((k.val + 1) % n + 1) % n := (Nat.mod_add_mod ..).symm
                _ = k.val := by rw [← hv1, hv2]
                _ = (0 + k.val) % n := by rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
            have h2eq0 : 2 = 0 := eq_of_add_mod_eq (n := n) (by omega) (by omega) h20
            omega
          rcases hfk with ⟨hku, hkv⟩ | ⟨hkv, hku⟩ <;> rcases h1 with ⟨hju, hjv⟩ | ⟨hjv, hju⟩
          · exact hjk (f.injective (hju.trans hku.symm))
          · exact hno2 (f.injective (hjv.trans hkv.symm)) (f.injective (hju.trans hku.symm))
          · exact hno2 (f.injective (hju.trans hku.symm)) (f.injective (hjv.trans hkv.symm))
          · exact hjk (f.injective (hjv.trans hkv.symm))
      let rot : Equiv.Perm (Fin n) :=
        { toFun := fun i => ⟨(i.val + k.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          invFun := fun i => ⟨(i.val + n - (k.val + 1) % n) % n, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i => by
            ext; dsimp only
            have hi := i.isLt; have hklt := k.isLt
            have h1 : ((i.val + k.val + 1) % n + n - (k.val + 1) % n) % n = i.val := by
              by_cases hkn : k.val + 1 = n
              · rw [hkn, Nat.mod_self]
                have h2 : i.val + k.val + 1 = i.val + n := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
                simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
              · have hkm : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hkm]
                by_cases hs : i.val + k.val + 1 < n
                · rw [Nat.mod_eq_of_lt hs]
                  have : i.val + k.val + 1 + n - (k.val + 1) = i.val + n := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
                · have hmod : (i.val + k.val + 1) % n = i.val + k.val + 1 - n := by
                    calc (i.val + k.val + 1) % n
                        = ((i.val + k.val + 1 - n) + n) % n := by congr 1; omega
                      _ = (i.val + k.val + 1 - n) % n := Nat.add_mod_right _ _
                      _ = i.val + k.val + 1 - n := Nat.mod_eq_of_lt (by omega)
                  rw [hmod]
                  have : i.val + k.val + 1 - n + n - (k.val + 1) = i.val := by omega
                  rw [this, Nat.mod_eq_of_lt hi]
            exact h1
          right_inv := fun i => by
            ext; dsimp only
            have hi := i.isLt; have hklt := k.isLt
            by_cases hkn : k.val + 1 = n
            · rw [hkn, Nat.mod_self]
              simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
              have : i.val + k.val + 1 = i.val + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hkm : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hkm]
              by_cases hlt : i.val < k.val + 1
              · have hmod : (i.val + n - (k.val + 1)) % n = i.val + n - (k.val + 1) :=
                  Nat.mod_eq_of_lt (by omega)
                rw [hmod]
                have : i.val + n - (k.val + 1) + k.val + 1 = i.val + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
              · have hmod : (i.val + n - (k.val + 1)) % n = i.val - (k.val + 1) := by
                  calc (i.val + n - (k.val + 1)) % n
                      = ((i.val - (k.val + 1)) + n) % n := by congr 1; omega
                    _ = (i.val - (k.val + 1)) % n := Nat.add_mod_right _ _
                    _ = i.val - (k.val + 1) := Nat.mod_eq_of_lt (by omega)
                rw [hmod]
                have : i.val - (k.val + 1) + k.val + 1 = i.val := by omega
                rw [this, Nat.mod_eq_of_lt hi] }
      let g0 : Fin n ≃ V := rot.trans f
      have hg0_step : ∀ i : Fin (n - 1),
          G.Adj (g0 ⟨i.val, by omega⟩) (g0 ⟨i.val + 1, by omega⟩) := by
        intro i
        have hne : rot ⟨i.val, by omega⟩ ≠ k := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [rot, Equiv.coe_fn_mk] at hv
          have hi := i.isLt
          exact add_succ_mod_ne (i := i.val) (r := k.val) (n := n) (by omega) k.isLt
            (by simpa only [Nat.add_right_comm] using hv)
        have hnext : rot ⟨i.val + 1, by omega⟩ =
            ⟨((rot ⟨i.val, by omega⟩).val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [rot, Equiv.coe_fn_mk]
          symm
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        change G.Adj (f (rot ⟨i.val, by omega⟩)) (f (rot ⟨i.val + 1, by omega⟩))
        rw [hnext]
        exact hother _ hne
      have hg0_zero : g0 ⟨0, by omega⟩ = f ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        simp only [g0, rot, Equiv.trans_apply, Equiv.coe_fn_mk]
        congr 1; ext; dsimp only; simp only [Nat.zero_add]
      have hg0_last : g0 ⟨n - 1, by omega⟩ = f k := by
        simp only [g0, rot, Equiv.trans_apply, Equiv.coe_fn_mk]; congr 1; ext; dsimp only
        have hklt := k.isLt
        have : n - 1 + k.val + 1 = k.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
      rcases hk_new.right with ⟨hku, hkv⟩ | ⟨hkv, hku⟩
      · let rev : Equiv.Perm (Fin n) :=
          { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
            invFun := fun i => ⟨n - 1 - i.val, by omega⟩
            left_inv := fun i => by ext; dsimp only; omega
            right_inv := fun i => by ext; dsimp only; omega }
        refine ⟨rev.trans g0, ?_, ?_, fun i => ?_⟩
        · simp only [Equiv.trans_apply, rev, Equiv.coe_fn_mk]
          have h0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [h0, hg0_last, hku]
        · simp only [Equiv.trans_apply, rev, Equiv.coe_fn_mk]
          have h0 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
            ext; dsimp only; omega
          rw [h0, hg0_zero, hkv]
        · simp only [Equiv.trans_apply, rev, Equiv.coe_fn_mk]
          have hi := i.isLt
          have hstep := hg0_step ⟨n - 2 - i.val, by omega⟩
          have h1 : (⟨n - 2 - i.val, by omega⟩ : Fin n) = ⟨n - 1 - (i.val + 1), by omega⟩ := by
            ext; dsimp only; omega
          have h2 : (⟨n - 2 - i.val + 1, by omega⟩ : Fin n) = ⟨n - 1 - i.val, by omega⟩ := by
            ext; dsimp only; omega
          rw [h1, h2] at hstep
          exact hstep.symm
      · exact ⟨g0, hg0_zero.trans hku, hg0_last.trans hkv, hg0_step⟩
    obtain ⟨g, hgu, hgv, hg_step⟩ := hg_ex
    let A : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i => G.Adj u (g ⟨i.val + 1, by omega⟩)
    let B : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i => G.Adj v (g ⟨i.val, by omega⟩)
    have hdeg_card : ∀ (x : V) (idx₀ : Fin n) (φ : Fin (n - 1) → Fin n),
        g idx₀ = x → Function.Injective φ →
        (∀ j : Fin n, j ≠ idx₀ → ∃ i : Fin (n - 1), φ i = j) →
        (Finset.univ.filter fun i : Fin (n - 1) => G.Adj x (g (φ i))).card = G.degree x := by
      intro x idx₀ φ hgx hφ_inj hφ_surj
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun i _ => g (φ i)) ?_ ?_ ?_
      · intro i hi
        exact (G.mem_neighborFinset x _).mpr (Finset.mem_filter.mp hi).right
      · intro _ _ _ _ h
        exact hφ_inj (g.injective h)
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwne : g.symm w ≠ idx₀ := by
          intro h0
          have hwx : w = x := by rw [← g.apply_symm_apply w, h0, hgx]
          exact G.loopless.irrefl x (hwx ▸ hw)
        obtain ⟨i, hi⟩ := hφ_surj (g.symm w) hwne
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hi, g.apply_symm_apply]; exact hw
        · rw [hi, g.apply_symm_apply]
    have hAcard : A.card = G.degree u :=
      hdeg_card u ⟨0, by omega⟩ (fun i => ⟨i.val + 1, by omega⟩) hgu
        (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j hj => ⟨⟨j.val - 1, by have := j.isLt; omega⟩,
          Fin.ext (by
            have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
            dsimp only; omega)⟩)
    have hBcard : B.card = G.degree v :=
      hdeg_card v ⟨n - 1, by omega⟩ (fun i => ⟨i.val, by omega⟩) hgv
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, by
            have := j.isLt
            have hne : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
            omega⟩,
          Fin.ext rfl⟩)
    have hinter : (A ∩ B).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hle : (A ∪ B).card ≤ n - 1 := by
        calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (n - 1))).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = n - 1 := Fintype.card_fin (n - 1)
      rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard] at hle
      omega
    obtain ⟨i, hi⟩ := hinter
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
    have hiA : G.Adj u (g ⟨i.val + 1, by omega⟩) := hi.left.right
    have hiB : G.Adj v (g ⟨i.val, by omega⟩) := hi.right.right
    let σFun : Fin n → Fin n := fun j =>
      if hj : j.val ≤ i.val then j else ⟨n - 1 - (j.val - (i.val + 1)), by omega⟩
    have hσ_invol : Function.Involutive σFun := fun j => by
      dsimp only [σFun]
      by_cases h1 : j.val ≤ i.val
      · simp only [h1, ↓reduceDIte]
      · have h2 : ¬ (n - 1 - (j.val - (i.val + 1)) ≤ i.val) := by
          have := j.isLt; have := i.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        ext; dsimp only; have := j.isLt; have := i.isLt; omega
    let σ : Equiv.Perm (Fin n) := hσ_invol.toPerm
    refine ⟨σ.trans g, fun j => ?_⟩
    simp only [Equiv.trans_apply, σ, Function.Involutive.coe_toPerm, σFun, ← hn]
    have hjlt := j.isLt
    have hilt := i.isLt
    by_cases hlt : j.val < i.val
    · have hmod : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : j.val ≤ i.val := by omega
      have h2 : (j.val + 1) % n ≤ i.val := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hj1 : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨j.val + 1, by omega⟩ := by ext; exact hmod
      rw [hj1]
      exact hg_step ⟨j.val, by omega⟩
    · by_cases heqi : j.val = i.val
      · have hmod : (j.val + 1) % n = i.val + 1 := by
          rw [heqi, Nat.mod_eq_of_lt (by omega)]
        have h1 : j.val ≤ i.val := by omega
        have h2 : ¬ ((j.val + 1) % n ≤ i.val) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hj0 : j = ⟨i.val, by omega⟩ := Fin.ext heqi
        have hj1 : (⟨n - 1 - ((j.val + 1) % n - (i.val + 1)), by omega⟩ : Fin n) =
            ⟨n - 1, by omega⟩ := by ext; dsimp only; omega
        have hlhs : g j = g ⟨i.val, by omega⟩ := congrArg g hj0
        have hrhs : g ⟨n - 1 - ((j.val + 1) % n - (i.val + 1)), by omega⟩ = v := by
          rw [hj1, hgv]
        rw [hlhs, hrhs]
        exact hiB.symm
      · by_cases hlast : j.val = n - 1
        · have hmod : (j.val + 1) % n = 0 := by
            have : j.val + 1 = n := by omega
            rw [this, Nat.mod_self]
          have h1 : ¬ (j.val ≤ i.val) := by omega
          have h2 : (j.val + 1) % n ≤ i.val := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hj0 : (⟨n - 1 - (j.val - (i.val + 1)), by omega⟩ : Fin n) =
              ⟨i.val + 1, by omega⟩ := by ext; dsimp only; omega
          have hj1 : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨0, by omega⟩ := by ext; exact hmod
          rw [hj0, hj1, hgu]
          exact hiA.symm
        · have hmod : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : ¬ (j.val ≤ i.val) := by omega
          have h2 : ¬ ((j.val + 1) % n ≤ i.val) := by omega
          simp only [h1, h2, ↓reduceDIte]
          set t := n - 1 - ((j.val + 1) % n - (i.val + 1)) with ht
          have htlt : t < n - 1 := by omega
          have hstep := hg_step ⟨t, htlt⟩
          have hidx1 : (⟨t, by omega⟩ : Fin n) =
              ⟨n - 1 - ((j.val + 1) % n - (i.val + 1)), by omega⟩ := by ext; rfl
          have hidx2 : (⟨t + 1, by omega⟩ : Fin n) =
              ⟨n - 1 - (j.val - (i.val + 1)), by omega⟩ := by ext; dsimp only; omega
          rw [hidx1, hidx2] at hstep
          exact hstep.symm

/-- One synchronous step of the Bondy–Chvátal closure, adjoining all pairs with degree sum at
least `Fintype.card V`. -/
@[expose] def bondyChvatalStep {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v)
  symm := ⟨fun _ _ h =>
    h.elim (fun a => Or.inl a.symm) (fun ⟨hne, hd⟩ => Or.inr ⟨hne.symm, by omega⟩)⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x) (fun ⟨hne, _⟩ => hne rfl)⟩

instance instDecidableRelBondyChvatalStepAdj {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (bondyChvatalStep G).Adj :=
  fun _ _ => by unfold bondyChvatalStep; dsimp only; infer_instance

/-- Iterated Bondy–Chvátal step carrying its computable `DecidableRel` instance. -/
@[expose] def bondyChvatalClosureAux {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Σ' H : SimpleGraph V, DecidableRel H.Adj
  | 0 => ⟨G, inferInstance⟩
  | k + 1 =>
    let s := bondyChvatalClosureAux G k
    letI := s.snd
    ⟨bondyChvatalStep s.fst, inferInstance⟩

/-- The canonical Bondy–Chvátal closure of `G`, iterated `(Fintype.card V) ^ 2` steps. -/
@[expose] def bondyChvatalClosure {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V :=
  (bondyChvatalClosureAux G (Fintype.card V * Fintype.card V)).fst

instance instDecidableRelBondyChvatalClosureAdj {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (bondyChvatalClosure G).Adj :=
  (bondyChvatalClosureAux G (Fintype.card V * Fintype.card V)).snd

private lemma le_bondyChvatalStep {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G ≤ bondyChvatalStep G :=
  fun _ _ h => Or.inl h

private lemma degree_le_of_le {V : Type u} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw => ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hle hw

private lemma isHamiltonian_iff_bondyChvatalStep {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ (bondyChvatalStep G).IsHamiltonian := by
  have haux : ∀ E : Finset (Sym2 V),
      (∀ e ∈ E, ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v) →
      (G.IsHamiltonian ↔ (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsHamiltonian) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      have hbot : G ⊔ SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = G := by
        ext x y
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_empty,
          Set.mem_empty_iff_false, false_and, or_false]
      rw [hbot]
    | @insert e E he ih =>
      intro hE
      obtain ⟨u, v, rfl, huv, hdeg⟩ := hE e (Finset.mem_insert_self e E)
      have hE' : ∀ e' ∈ E,
          ∃ u' v' : V, e' = s(u', v') ∧ u' ≠ v' ∧ Fintype.card V ≤ G.degree u' + G.degree v' :=
        fun e' he' => hE e' (Finset.mem_insert_of_mem he')
      let H := G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      classical
      have hdegH : Fintype.card V ≤ H.degree u + H.degree v :=
        le_trans hdeg (Nat.add_le_add (degree_le_of_le le_sup_left u)
          (degree_le_of_le le_sup_left v))
      have hEq : G ⊔ SimpleGraph.fromEdgeSet ((insert s(u, v) E : Finset (Sym2 V)) : Set (Sym2 V)) =
          addSingleEdge H u v := by
        ext x y
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert,
          Set.mem_insert_iff, Finset.mem_coe, addSingleEdge, H, Sym2.eq_iff]
        exact ⟨fun h => h.elim (fun hG => Or.inl (Or.inl hG))
            (fun ⟨h', hne⟩ => h'.elim (fun huv' => Or.inr ⟨hne, huv'⟩)
              (fun hE' => Or.inl (Or.inr ⟨hE', hne⟩))),
          fun h => h.elim (fun h' => h'.elim Or.inl (fun ⟨hE', hne⟩ => Or.inr ⟨Or.inr hE', hne⟩))
            (fun ⟨hne, huv'⟩ => Or.inr ⟨Or.inl huv', hne⟩)⟩
      rw [hEq, ih hE']
      exact isHamiltonian_iff_addSingleEdge H hcard huv hdegH
  let E := (bondyChvatalStep G).edgeFinset \ G.edgeFinset
  have hE : ∀ e ∈ E, ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v := by
    intro e he
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rcases he.left with h | ⟨hne, hd⟩
      · exact False.elim (he.right h)
      · exact ⟨x, y, rfl, hne, hd⟩
  have hEq : G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) = bondyChvatalStep G := by
    ext x y
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, E,
      Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | ⟨⟨h1, _⟩, _⟩)
      · exact Or.inl h
      · exact h1
    · intro h
      by_cases hG : G.Adj x y
      · exact Or.inl hG
      · exact Or.inr ⟨⟨h, hG⟩, (bondyChvatalStep G).ne_of_adj h⟩
  rw [← hEq]
  exact haux E hE

private lemma le_bondyChvatalClosureAux {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, G ≤ (bondyChvatalClosureAux G k).fst
  | 0 => le_rfl
  | k + 1 =>
    let s := bondyChvatalClosureAux G k
    letI := s.snd
    (le_bondyChvatalClosureAux G k).trans (le_bondyChvatalStep s.fst)

private lemma bondyChvatalClosureAux_step_mono {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (bondyChvatalClosureAux G k).fst ≤ (bondyChvatalClosureAux G (k + 1)).fst :=
  let s := bondyChvatalClosureAux G k
  letI := s.snd
  le_bondyChvatalStep s.fst

private lemma bondyChvatalStep_congr {V : Type u} [Fintype V]
    {H₁ H₂ : SimpleGraph V} [d1 : DecidableRel H₁.Adj] [d2 : DecidableRel H₂.Adj] (h : H₁ = H₂) :
    @bondyChvatalStep V _ H₁ d1 = @bondyChvatalStep V _ H₂ d2 := by
  subst h
  have hd : d1 = d2 := Subsingleton.elim d1 d2
  subst hd
  rfl

private lemma bondyChvatalClosureAux_stationary {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hstat : (bondyChvatalClosureAux G (k + 1)).fst = (bondyChvatalClosureAux G k).fst) :
    ∀ j : ℕ, (bondyChvatalClosureAux G (k + j)).fst = (bondyChvatalClosureAux G k).fst
  | 0 => rfl
  | j + 1 => by
    have ih := bondyChvatalClosureAux_stationary G hstat j
    have heq : (bondyChvatalClosureAux G (k + (j + 1))).fst =
        (bondyChvatalClosureAux G (k + 1)).fst :=
      @bondyChvatalStep_congr V _
        (bondyChvatalClosureAux G (k + j)).fst (bondyChvatalClosureAux G k).fst
        (bondyChvatalClosureAux G (k + j)).snd (bondyChvatalClosureAux G k).snd ih
    exact heq.trans hstat

private lemma bondyChvatalClosure_isFixedPoint {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    ∀ u v : V, u ≠ v → ¬ (bondyChvatalClosure G).Adj u v →
      (bondyChvatalClosure G).degree u + (bondyChvatalClosure G).degree v < Fintype.card V := by
  classical
  set n := Fintype.card V with hn
  have hex : ∃ k < n * n,
      (bondyChvatalClosureAux G (k + 1)).fst = (bondyChvatalClosureAux G k).fst := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ k ≤ n * n, k ≤ (bondyChvatalClosureAux G k).fst.edgeFinset.card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hklt : k < n * n := by omega
        have hne := hnone k hklt
        set s := bondyChvatalClosureAux G k
        set s' := bondyChvatalClosureAux G (k + 1)
        have hsub : s.fst.edgeFinset ⊂ s'.fst.edgeFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun heq => hne ?_⟩
          · rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono (bondyChvatalClosureAux_step_mono G k) he
          · ext x y
            have hx : s(x, y) ∈ s.fst.edgeFinset ↔ s(x, y) ∈ s'.fst.edgeFinset := by rw [heq]
            simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hx.symm
        have hlt := Finset.card_lt_card hsub
        have ihk := ih (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ihk hlt)
    have hbig := hgrow (n * n) le_rfl
    set s := bondyChvatalClosureAux G (n * n)
    have hsum : 2 * s.fst.edgeFinset.card = ∑ v : V, s.fst.degree v :=
      (SimpleGraph.sum_degrees_eq_twice_card_edges s.fst).symm
    have hdeg_le : ∀ v : V, s.fst.degree v ≤ n - 1 := by
      intro v
      have h1 := s.fst.degree_lt_card_verts v
      omega
    have hsum_le : ∑ v : V, s.fst.degree v ≤ n * (n - 1) := by
      calc ∑ v : V, s.fst.degree v ≤ ∑ _v : V, (n - 1) :=
            Finset.sum_le_sum fun v _ => hdeg_le v
        _ = n * (n - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hle_sq : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hpos_sq : 0 < n * n := Nat.mul_pos (by omega) (by omega)
    have hlt_sq : n * (n - 1) < 2 * (n * n) := by omega
    omega
  obtain ⟨k, hklt, hstat⟩ := hex
  have hcl : (bondyChvatalClosureAux G (n * n + 1)).fst = bondyChvatalClosure G := by
    have h1 := bondyChvatalClosureAux_stationary G hstat (n * n - k)
    have h2 := bondyChvatalClosureAux_stationary G hstat (n * n + 1 - k)
    have e1 : k + (n * n - k) = n * n := by omega
    have e2 : k + (n * n + 1 - k) = n * n + 1 := by omega
    rw [e1] at h1; rw [e2] at h2
    exact h2.trans h1.symm
  intro u v huv hnot
  by_contra hge
  push Not at hge
  have hadj : (bondyChvatalClosureAux G (n * n + 1)).fst.Adj u v := Or.inr ⟨huv, hge⟩
  rw [hcl] at hadj
  exact hnot hadj

/-- **Bondy–Chvátal closure theorem** (Bondy–Chvátal 1976; exact locators not verified offline):
`bondyChvatalClosure G` has no non-adjacent pair of degree sum at least `Fintype.card V`, and for
`3 ≤ Fintype.card V`, `G` is Hamiltonian iff `bondyChvatalClosure G` is Hamiltonian. -/
theorem isHamiltonian_iff_bondyChvatalClosure {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    (∀ u v : V, u ≠ v → ¬ (bondyChvatalClosure G).Adj u v →
      (bondyChvatalClosure G).degree u + (bondyChvatalClosure G).degree v < Fintype.card V) ∧
    (G.IsHamiltonian ↔ (bondyChvatalClosure G).IsHamiltonian) := by
  refine ⟨bondyChvatalClosure_isFixedPoint G hcard, ?_⟩
  have haux : ∀ k : ℕ, G.IsHamiltonian ↔ (bondyChvatalClosureAux G k).fst.IsHamiltonian := by
    intro k
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      exact ih.trans (@isHamiltonian_iff_bondyChvatalStep V _ _
        (bondyChvatalClosureAux G k).fst (bondyChvatalClosureAux G k).snd hcard)
  exact haux (Fintype.card V * Fintype.card V)

/-- **Ore's theorem** (Ore 1960; exact locators not verified offline): a finite simple graph on
at least `3` vertices whose non-adjacent pairs have degree sum at least `Fintype.card V` is
Hamiltonian. -/
theorem ore_isHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  have ⟨hfix, hiff⟩ := isHamiltonian_iff_bondyChvatalClosure G hcard
  have htop : bondyChvatalClosure G = ⊤ := by
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h => (bondyChvatalClosure G).ne_of_adj h, fun huv => ?_⟩
    by_contra hnot
    have hle : G ≤ bondyChvatalClosure G := le_bondyChvatalClosureAux G _
    have hGnot : ¬ G.Adj u v := fun h => hnot (hle h)
    have h1 := hore u v huv hGnot
    have h2 := hfix u v huv hnot
    have hdu := degree_le_of_le hle u
    have hdv := degree_le_of_le hle v
    omega
  rw [hiff, htop]
  exact SimpleGraph.isHamiltonian_top hcard

/-- **Dirac's theorem** (Dirac 1952; exact locators not verified offline): a finite simple graph
on at least `3` vertices satisfying `Fintype.card V ≤ 2 * G.degree v` for every vertex `v` (i.e.
minimum degree at least `⌈|V| / 2⌉`) is Hamiltonian. -/
theorem dirac_isHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hdir : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.IsHamiltonian :=
  ore_isHamiltonian G hcard fun u v _ _ => by
    have hu := hdir u
    have hv := hdir v
    omega

/-- Computable nondecreasing sorted degree sequence of `G`. -/
@[expose] def sortedDegrees {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) : ℕ :=
  (((Finset.univ : Finset V).val.map fun v => G.degree v).sort (· ≤ ·)).get
    ⟨i.val, by
      rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]
      exact i.isLt⟩

private lemma list_pairwise_le_get_le_iff_lt_countP {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (t : ℕ) (i : Fin L.length) :
    L.get i ≤ t ↔ i.val < L.countP (fun x => decide (x ≤ t)) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a tl ih =>
    rw [List.pairwise_cons] at hsort
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.countP_cons, decide_eq_true_eq]
      by_cases hat : a ≤ t
      · simp only [hat, ite_true]
        exact ⟨fun _ => Nat.succ_pos _, fun _ => trivial⟩
      · simp only [hat, ite_false, Nat.add_zero]
        have hzero : tl.countP (fun x => decide (x ≤ t)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          simp only [decide_eq_true_eq]
          have := hsort.left x hx
          omega
        rw [hzero]
        exact ⟨fun h => False.elim h, fun h => False.elim (Nat.not_lt_zero 0 h)⟩
    | succ j =>
      simp only [List.get_eq_getElem, List.getElem_cons_succ, List.countP_cons, decide_eq_true_eq]
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih hsort.right ⟨j, hj⟩
      simp only [List.get_eq_getElem] at hrec
      by_cases hat : a ≤ t
      · simp only [hat, ite_true]
        rw [hrec]
        omega
      · simp only [hat, ite_false, Nat.add_zero]
        have hzero : tl.countP (fun x => decide (x ≤ t)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          simp only [decide_eq_true_eq]
          have := hsort.left x hx
          omega
        rw [hzero]
        have hnot : ¬ (tl[j] ≤ t) := by
          have := hsort.left tl[j] (List.getElem_mem hj)
          omega
        exact ⟨fun h => False.elim (hnot h), fun h => False.elim (Nat.not_lt_zero _ h)⟩

private lemma sortedDegrees_le_iff {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) (t : ℕ) :
    sortedDegrees G i ≤ t ↔ i.val < (Finset.univ.filter fun v : V => G.degree v ≤ t).card := by
  let m : Multiset ℕ := (Finset.univ : Finset V).val.map fun v => G.degree v
  let L : List ℕ := m.sort (· ≤ ·)
  have hlen : L.length = Fintype.card V := by
    rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]
  have hsort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort m (· ≤ ·)
  have hcount : L.countP (fun x => decide (x ≤ t)) =
      (Finset.univ.filter fun v : V => G.degree v ≤ t).card := by
    have h1 : L.countP (fun x => decide (x ≤ t)) =
        (L.filter (fun x => decide (x ≤ t))).length := List.countP_eq_length_filter
    rw [h1]
    have h2 : (L.filter (fun x => decide (x ≤ t))).length =
        (Multiset.filter (fun x => x ≤ t) (L : Multiset ℕ)).card := by
      rw [Multiset.filter_coe, Multiset.coe_card]
    rw [h2, Multiset.sort_eq]
    simp only [m, Multiset.filter_map, Multiset.card_map, Finset.filter_val, Finset.card_def]
    rfl
  have hiL : i.val < L.length := by rw [hlen]; exact i.isLt
  have hkey := list_pairwise_le_get_le_iff_lt_countP hsort t ⟨i.val, hiL⟩
  rw [hcount] at hkey
  exact hkey

private lemma sortedDegrees_mono_graph {V : Type u} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : G ≤ H) (i : Fin (Fintype.card V)) :
    sortedDegrees G i ≤ sortedDegrees H i := by
  rw [sortedDegrees_le_iff]
  have hiH : i.val < (Finset.univ.filter fun v : V => H.degree v ≤ sortedDegrees H i).card :=
    (sortedDegrees_le_iff H i (sortedDegrees H i)).mp le_rfl
  refine lt_of_lt_of_le hiH (Finset.card_le_card fun v hv => ?_)
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨Finset.mem_univ v, le_trans (degree_le_of_le hle v) hv.right⟩

/-- **Chvátal's degree-sequence theorem** (Chvátal 1972; exact locators not verified offline):
under Chvátal's implication on the sorted degree sequence, `bondyChvatalClosure G = ⊤` and `G` is
Hamiltonian. -/
theorem chvatal_degree_sequence_isHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hchv : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : 2 * m < Fintype.card V) →
      sortedDegrees G ⟨m - 1, by omega⟩ ≤ m →
      Fintype.card V - m ≤ sortedDegrees G ⟨Fintype.card V - 1 - m, by omega⟩) :
    bondyChvatalClosure G = ⊤ ∧ G.IsHamiltonian := by
  set H := bondyChvatalClosure G with hHdef
  have hGH : G ≤ H := le_bondyChvatalClosureAux G _
  have ⟨hfix, hiff⟩ := isHamiltonian_iff_bondyChvatalClosure G hcard
  have hchvH : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : 2 * m < Fintype.card V) →
      sortedDegrees H ⟨m - 1, by omega⟩ ≤ m →
      Fintype.card V - m ≤ sortedDegrees H ⟨Fintype.card V - 1 - m, by omega⟩ := by
    intro m hm1 hm2 hle
    have hleG : sortedDegrees G ⟨m - 1, by omega⟩ ≤ m :=
      le_trans (sortedDegrees_mono_graph hGH _) hle
    exact le_trans (hchv m hm1 hm2 hleG) (sortedDegrees_mono_graph hGH _)
  have htop : H = ⊤ := by
    by_contra hne
    set n := Fintype.card V with hn
    let nonAdj : Finset (V × V) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p => p.fst ≠ p.snd ∧ ¬ H.Adj p.fst p.snd
    have hnonempty : nonAdj.Nonempty := by
      have : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v := by
        by_contra hall
        push Not at hall
        apply hne
        ext u v
        simp only [SimpleGraph.top_adj]
        exact ⟨fun h => H.ne_of_adj h, hall u v⟩
      obtain ⟨u, v, huv, hnot⟩ := this
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, huv, hnot⟩⟩
    obtain ⟨⟨u0, v0⟩, hp, hmax⟩ :=
      Finset.exists_max_image nonAdj (fun p => H.degree p.fst + H.degree p.snd) hnonempty
    rw [Finset.mem_filter] at hp
    have hmax_pair : ∀ x y : V, x ≠ y → ¬ H.Adj x y →
        H.degree x + H.degree y ≤ H.degree u0 + H.degree v0 := by
      intro x y hxy hnot
      exact hmax (x, y) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy, hnot⟩)
    -- Order (u, v) so H.degree u ≤ H.degree v
    have hpair : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧ H.degree u ≤ H.degree v ∧
        ∀ x y : V, x ≠ y → ¬ H.Adj x y → H.degree x + H.degree y ≤ H.degree u + H.degree v := by
      by_cases hle : H.degree u0 ≤ H.degree v0
      · exact ⟨u0, v0, hp.right.left, hp.right.right, hle, hmax_pair⟩
      · refine ⟨v0, u0, hp.right.left.symm, fun h => hp.right.right h.symm, by omega,
          fun x y hxy hnot => ?_⟩
        have := hmax_pair x y hxy hnot
        omega
    obtain ⟨u, v, huv, hnotuv, hduv, hmax'⟩ := hpair
    have hsumlt : H.degree u + H.degree v < n := hfix u v huv hnotuv
    set m := H.degree u with hmdef
    have h2m : 2 * m < n := by omega
    by_cases hm0 : m = 0
    · -- m = 0: hchvH at 1 forces ≥ 2 universal vertices, contradicting degree u = 0
      have hle1 : sortedDegrees H ⟨0, by omega⟩ ≤ 1 := by
        rw [sortedDegrees_le_iff]
        have hu : u ∈ Finset.univ.filter (fun w : V => H.degree w ≤ 1) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ u, by omega⟩
        exact Finset.card_pos.mpr ⟨u, hu⟩
      have hge : n - 1 ≤ sortedDegrees H ⟨n - 1 - 1, by omega⟩ := hchvH 1 le_rfl (by omega) hle1
      have hlt_card : (Finset.univ.filter fun w : V => H.degree w ≤ n - 2).card ≤ n - 2 := by
        by_contra hgt
        push Not at hgt
        have hsd := (sortedDegrees_le_iff H ⟨n - 1 - 1, by omega⟩ (n - 2)).mpr (by
          dsimp only; omega)
        omega
      have hcomp : (Finset.univ.filter fun w : V => n - 1 ≤ H.degree w).card ≥ 2 := by
        have hpart : (Finset.univ.filter fun w : V => H.degree w ≤ n - 2).card +
            (Finset.univ.filter fun w : V => ¬ (H.degree w ≤ n - 2)).card = n := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
        have hEq : (Finset.univ.filter fun w : V => ¬ (H.degree w ≤ n - 2)) =
            (Finset.univ.filter fun w : V => n - 1 ≤ H.degree w) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hEq] at hpart
        omega
      have hexw : ∃ w : V, w ≠ u ∧ n - 1 ≤ H.degree w := by
        have h1 : ((Finset.univ.filter fun w : V => n - 1 ≤ H.degree w).erase u).Nonempty := by
          rw [← Finset.card_pos]
          have h2 := Finset.pred_card_le_card_erase
            (s := Finset.univ.filter fun w : V => n - 1 ≤ H.degree w) (a := u)
          omega
        obtain ⟨w, hw⟩ := h1
        rw [Finset.mem_erase, Finset.mem_filter] at hw
        exact ⟨w, hw.left, hw.right.right⟩
      obtain ⟨w, hwu, hdw⟩ := hexw
      have hnb : H.neighborFinset w = Finset.univ.erase w := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hx).symm, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
            SimpleGraph.card_neighborFinset_eq_degree]
          exact hdw
      have huw : u ∈ H.neighborFinset w := by
        rw [hnb]; exact Finset.mem_erase.mpr ⟨hwu.symm, Finset.mem_univ u⟩
      have hadj : H.Adj u w := ((H.mem_neighborFinset w u).mp huw).symm
      have hpos : 0 < H.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset u w).mpr hadj⟩
      omega
    · have hm1 : 1 ≤ m := by omega
      have hsub1 : (Finset.univ.erase v \ H.neighborFinset v) ⊆
          Finset.univ.filter (fun w : V => H.degree w ≤ m) := by
        intro w hw
        rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        have hle := hmax' w v hw.left.left (fun h => hw.right h.symm)
        omega
      have hcard1 : m ≤ (Finset.univ.filter fun w : V => H.degree w ≤ m).card := by
        have hnbsub : H.neighborFinset v ⊆ Finset.univ.erase v := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hw).symm, Finset.mem_univ w⟩
        have hsdiff := Finset.card_sdiff_add_card_eq_card hnbsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          SimpleGraph.card_neighborFinset_eq_degree] at hsdiff
        have hle := Finset.card_le_card hsub1
        omega
      have hsd1 : sortedDegrees H ⟨m - 1, by omega⟩ ≤ m := by
        rw [sortedDegrees_le_iff]; dsimp only; omega
      have hsd2 : n - m ≤ sortedDegrees H ⟨n - 1 - m, by omega⟩ := hchvH m hm1 h2m hsd1
      have hsub2 : (Finset.univ \ H.neighborFinset u) ⊆
          Finset.univ.filter (fun w : V => H.degree w ≤ n - 1 - m) := by
        intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        by_cases hwu : w = u
        · rw [hwu]; omega
        · have hle := hmax' u w (Ne.symm hwu) hw.right
          omega
      have hcard2 : n - m ≤ (Finset.univ.filter fun w : V => H.degree w ≤ n - 1 - m).card := by
        have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (H.neighborFinset u))
        rw [Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree] at hsdiff
        have hle := Finset.card_le_card hsub2
        omega
      have hsd_le : sortedDegrees H ⟨n - 1 - m, by omega⟩ ≤ n - 1 - m := by
        rw [sortedDegrees_le_iff]; dsimp only; omega
      omega
  refine ⟨htop, ?_⟩
  rw [hiff, ← hHdef, htop]
  exact SimpleGraph.isHamiltonian_top hcard

/-- Chvátal's extremal non-Hamiltonian graph `(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` on `Fin n`. -/
@[expose] def chvatalExtremalGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ((m ≤ u.val ∧ m ≤ v.val) ∨ (u.val < m ∧ n - m ≤ v.val) ∨ (v.val < m ∧ n - m ≤ u.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

instance instDecidableRelChvatalExtremalGraphAdj (n m : ℕ) :
    DecidableRel (chvatalExtremalGraph n m).Adj :=
  fun _ _ => by unfold chvatalExtremalGraph; dsimp only; infer_instance

private lemma chvatalExtremalGraph_degree {n m : ℕ} (hm2 : 2 * m < n) (v : Fin n) :
    (chvatalExtremalGraph n m).degree v =
      if v.val < m then m else if v.val < n - m then n - m - 1 else n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hvlt := v.isLt
  by_cases h1 : v.val < m
  · simp only [h1, ite_true]
    have hnb : (chvatalExtremalGraph n m).neighborFinset v =
        Finset.univ.filter fun w : Fin n => n - m ≤ w.val := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chvatalExtremalGraph]
      constructor
      · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
      · intro hw
        refine ⟨fun h => by rw [h] at h1; omega, Or.inr (Or.inl ⟨h1, hw⟩)⟩
    rw [hnb]
    refine (Finset.card_bij (fun (w : Fin n) _ => (⟨w.val - (n - m), by omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin m)
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      have hv := congrArg Fin.val hab; dsimp only at hv
      ext; omega
    · intro j _
      refine ⟨⟨j.val + (n - m), by omega⟩, ?_, by ext; dsimp only; omega⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · by_cases h2 : v.val < n - m
    · simp only [h1, h2, ite_false, ite_true]
      have hnb : (chvatalExtremalGraph n m).neighborFinset v =
          (Finset.univ.filter fun w : Fin n => m ≤ w.val).erase v := by
        ext w
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          chvatalExtremalGraph]
        constructor
        · rintro ⟨hne, ⟨_, hw⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
          · exact ⟨hne.symm, hw⟩
          · omega
          · omega
        · rintro ⟨hne, hw⟩
          exact ⟨hne.symm, Or.inl ⟨by omega, hw⟩⟩
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)]
      have hcard : (Finset.univ.filter fun w : Fin n => m ≤ w.val).card = n - m := by
        refine (Finset.card_bij (fun (w : Fin n) _ => (⟨w.val - m, by omega⟩ : Fin (n - m)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin (n - m))
        · intro a ha b hb hab
          rw [Finset.mem_filter] at ha hb
          have hv := congrArg Fin.val hab; dsimp only at hv
          ext; omega
        · intro j _
          refine ⟨⟨j.val + m, by omega⟩, ?_, by ext; dsimp only; omega⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      rw [hcard]
    · simp only [h1, h2, ite_false]
      have hnb : (chvatalExtremalGraph n m).neighborFinset v = Finset.univ.erase v := by
        ext w
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, chvatalExtremalGraph]
        constructor
        · rintro ⟨hne, _⟩; exact hne.symm
        · intro hne
          refine ⟨hne.symm, ?_⟩
          by_cases hw : w.val < m
          · exact Or.inr (Or.inr ⟨hw, by omega⟩)
          · exact Or.inl ⟨by omega, by omega⟩
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private lemma mod_succ_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective fun i : Fin n => (⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
  intro a b hab
  have hv := congrArg Fin.val hab; dsimp only at hv
  have ha := a.isLt; have hb := b.isLt
  ext
  by_cases ha1 : a.val + 1 = n <;> by_cases hb1 : b.val + 1 = n
  · omega
  · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- **Sharpness of Chvátal's theorem** (Chvátal 1972; exact locators not verified offline):
for `1 ≤ m` and `2 * m < n`, `chvatalExtremalGraph n m` has sorted degrees
`(m^m, (n - m - 1)^{n - 2m}, (n - 1)^m)` and is not Hamiltonian. -/
theorem chvatalExtremalGraph_sharp {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m < n) :
    (∀ i : Fin n, sortedDegrees (chvatalExtremalGraph n m) (i.cast (Fintype.card_fin n).symm) =
      if i.val < m then m else if i.val < n - m then n - m - 1 else n - 1) ∧
    ¬ (chvatalExtremalGraph n m).IsHamiltonian := by
  let G := chvatalExtremalGraph n m
  constructor
  · intro i
    set d : Fin n → ℕ := fun v =>
      if v.val < m then m else if v.val < n - m then n - m - 1 else n - 1 with hd_def
    have hdeg : ∀ v : Fin n, G.degree v = d v := chvatalExtremalGraph_degree hm2
    have hmono : Monotone d := by
      intro a b hab
      dsimp only [d]
      split_ifs <;> omega
    have hcard_lt : ∀ t : ℕ, (Finset.univ.filter fun v : Fin n => d v ≤ t).card =
        (if t < m then 0 else if t < n - m - 1 then m else if t < n - 1 then n - m else n) := by
      intro t
      have hfilter_lt : ∀ k ≤ n,
          (Finset.univ.filter fun v : Fin n => v.val < k).card = k := by
        intro k hk
        refine (Finset.card_bij (fun (v : Fin n) (hv : v ∈ Finset.univ.filter fun v : Fin n =>
            v.val < k) => (⟨v.val, (Finset.mem_filter.mp hv).right⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin k)
        · intro a _ b _ h
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext hv
        · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
            by ext; rfl⟩
      split_ifs with htm htnm htn1
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _; dsimp only [d]; split_ifs <;> omega
      · have hEq : (Finset.univ.filter fun v : Fin n => d v ≤ t) =
            Finset.univ.filter fun v : Fin n => v.val < m := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
          split_ifs <;> omega
        rw [hEq, hfilter_lt m (by omega)]
      · have hEq : (Finset.univ.filter fun v : Fin n => d v ≤ t) =
            Finset.univ.filter fun v : Fin n => v.val < n - m := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
          split_ifs <;> omega
        rw [hEq, hfilter_lt (n - m) (by omega)]
      · have hEq : (Finset.univ.filter fun v : Fin n => d v ≤ t) = Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, d]
          split_ifs <;> omega
        rw [hEq, Finset.card_univ, Fintype.card_fin]
    have hle_iff : ∀ t : ℕ,
        sortedDegrees G (i.cast (Fintype.card_fin n).symm) ≤ t ↔
          i.val < (if t < m then 0 else if t < n - m - 1 then m
            else if t < n - 1 then n - m else n) := by
      intro t
      rw [sortedDegrees_le_iff]
      simp only [Fin.val_cast, hdeg, hcard_lt]
    have hle_self : sortedDegrees G (i.cast (Fintype.card_fin n).symm) ≤ d i := by
      rw [hle_iff]
      have hi := i.isLt
      dsimp only [d]
      split_ifs <;> omega
    have hge_self : d i ≤ sortedDegrees G (i.cast (Fintype.card_fin n).symm) := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < d i := by dsimp only [d]; split_ifs <;> omega
      have hle' : sortedDegrees G (i.cast (Fintype.card_fin n).symm) ≤ d i - 1 := by omega
      rw [hle_iff] at hle'
      have hi := i.isLt
      dsimp only [d] at hle' ⊢
      split_ifs at hle' <;> omega
    exact le_antisymm hle_self hge_self
  · intro hHam
    have hcard : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    rw [isHamiltonian_iff_exists_cycEquiv G hcard] at hHam
    obtain ⟨f0, hf0⟩ := hHam
    let eFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
    let f : Fin n ≃ Fin n := eFin.trans f0
    have hf : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have h := hf0 (eFin i)
      have heq : eFin ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
          ⟨((eFin i).val + 1) % Fintype.card (Fin n), Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [eFin, finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fintype.card_fin]
      change G.Adj (f0 (eFin i)) (f0 (eFin ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
      rw [heq]
      exact h
    let next : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hnext_inj : Function.Injective next := mod_succ_injective (by omega)
    let I : Finset (Fin n) := Finset.univ.filter fun i => (f i).val < m
    let J : Finset (Fin n) := Finset.univ.filter fun i => n - m ≤ (f i).val
    let K : Finset (Fin n) := Finset.univ.filter fun i => m ≤ (f i).val ∧ (f i).val < n - m
    have hIcard : I.card = m := by
      refine (Finset.card_bij (fun (i : Fin n) (hi : i ∈ I) =>
          (⟨(f i).val, (Finset.mem_filter.mp hi).right⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin m)
      · intro a ha b hb hab
        have hv := congrArg Fin.val hab; dsimp only at hv
        exact f.injective (Fin.ext hv)
      · intro j _
        refine ⟨f.symm ⟨j.val, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [f.apply_symm_apply]; exact j.isLt
        · ext; dsimp only; rw [f.apply_symm_apply]
    have hJcard : J.card = m := by
      refine (Finset.card_bij (fun (i : Fin n) _ => (⟨(f i).val - (n - m), by omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin m)
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        have hv := congrArg Fin.val hab; dsimp only at hv
        exact f.injective (Fin.ext (by omega))
      · intro j _
        refine ⟨f.symm ⟨j.val + (n - m), by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [f.apply_symm_apply]; dsimp only; omega
        · ext; dsimp only; rw [f.apply_symm_apply]; dsimp only; omega
    have hKnonempty : K.Nonempty := by
      refine ⟨f.symm ⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [f.apply_symm_apply]; dsimp only; omega
    have hJnonempty : J.Nonempty := Finset.card_pos.mp (by omega)
    have hI_to_J : ∀ i ∈ I, next i ∈ J := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases (hf i).right with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hexK : ∃ i0 ∈ K, next i0 ∉ K := by
      by_contra hall
      push Not at hall
      obtain ⟨k0, hk0⟩ := hKnonempty
      have hstep : ∀ t : ℕ, ⟨(k0.val + t) % n, Nat.mod_lt _ (by omega)⟩ ∈ K := by
        intro t
        induction t with
        | zero =>
          have : (⟨(k0.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = k0 := by
            ext; dsimp only; simp only [Nat.add_zero, Nat.mod_eq_of_lt k0.isLt]
          rw [this]; exact hk0
        | succ t ih =>
          have hn' := hall _ ih
          convert hn' using 1
          ext; dsimp only [next]
          symm
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      obtain ⟨j0, hj0⟩ := hJnonempty
      have hj0K : j0 ∈ K := by
        have h1 := hstep (n - k0.val + j0.val)
        convert h1 using 1
        ext; dsimp only
        have hklt := k0.isLt; have hjlt := j0.isLt
        have : k0.val + (n - k0.val + j0.val) = n + j0.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hjlt]
      rw [Finset.mem_filter] at hj0 hj0K
      omega
    obtain ⟨i0, hi0K, hnexti0⟩ := hexK
    have hi0_to_J : next i0 ∈ J := by
      rw [Finset.mem_filter] at hi0K hnexti0 ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hadj := hf i0
      rcases hadj.right with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · by_contra hlt
        exact hnexti0 ⟨Finset.mem_univ _, h, by omega⟩
      · omega
      · omega
    have hi0_not_I : i0 ∉ I := by
      rw [Finset.mem_filter] at hi0K ⊢
      omega
    have hsub : (insert i0 I).image next ⊆ J := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hi0_to_J
      · exact hI_to_J x hx
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hnext_inj, Finset.card_insert_of_notMem hi0_not_I,
      hIcard, hJcard] at hcard_le
    omega

/-- Existence of a spanning simple path (Hamiltonian path) in a finite simple graph `G`
(requiring `l ≠ []` so empty graphs do not satisfy it vacuously). -/
@[expose] def HasHamiltonianPath {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain G.Adj

private lemma exists_walk_of_isChain {V : Type u} {G : SimpleGraph V} :
    ∀ (l : List V) (_ : l ≠ []), l.IsChain G.Adj →
      ∃ (u v : V) (p : G.Walk u v), p.support = l
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, _ => ⟨a, a, SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: tl, _, hch => by
      rw [List.isChain_cons_cons] at hch
      obtain ⟨u, v, p, hsupp⟩ :=
        exists_walk_of_isChain (b :: tl) (List.cons_ne_nil _ _) hch.right
      have hu : u = b := by
        have h1 : p.support.head? = (b :: tl).head? := congrArg List.head? hsupp
        rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil p),
          SimpleGraph.Walk.head_support, List.head?_cons] at h1
        exact Option.some.inj h1
      subst hu
      exact ⟨a, v, SimpleGraph.Walk.cons hch.left p,
        by simp only [SimpleGraph.Walk.support_cons, hsupp]⟩

/-- Bridge between `HasHamiltonianPath G` and Mathlib's `SimpleGraph.Walk.IsHamiltonian`. -/
theorem hasHamiltonianPath_iff_exists_walk_isHamiltonian {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    HasHamiltonianPath G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · rintro ⟨l, hne, hnd, hlen, hch⟩
    obtain ⟨u, v, p, hsupp⟩ := exists_walk_of_isChain l hne hch
    refine ⟨u, v, p, fun a => ?_⟩
    rw [hsupp]
    have htoF : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_card l.toFinset ((List.toFinset_card_of_nodup hnd).trans hlen)
    have ha : a ∈ l := List.mem_toFinset.mp (htoF ▸ Finset.mem_univ a)
    exact List.count_eq_one_of_mem hnd ha
  · rintro ⟨u, v, p, hp⟩
    have hnd : p.support.Nodup := List.nodup_iff_count_le_one.mpr fun a => (hp a).le
    have htoF : p.support.toFinset = Finset.univ := by
      ext a
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact List.count_pos_iff.mp (by rw [hp a]; exact Nat.zero_lt_one)
    have hlen : p.support.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd, htoF, Finset.card_univ]
    exact ⟨p.support, SimpleGraph.Walk.support_ne_nil p, hnd, hlen, p.isChain_adj_support⟩

private lemma isVertexConnected_iff_finset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    G.IsVertexConnected k ↔
      k < Fintype.card V ∧
        ∀ S : Finset V, S.card < k →
          (G.induce ((Finset.univ \ S : Finset V) : Set V)).Connected := by
  constructor
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard,
      fun S hS => ?_⟩
    have hcoe : ((Finset.univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by
      ext x; simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
        Finset.mem_coe, true_and, Set.mem_compl_iff]
    rw [hcoe]
    exact hsep (S : Set V) (by simpa only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] using hS)
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard,
      fun X hX => ?_⟩
    let S : Finset V := (Set.toFinite X).toFinset
    have hSX : (S : Set V) = X := Set.Finite.coe_toFinset _
    have hScard : S.card < k := by
      have h1 : (S.card : ℕ∞) < k := by
        rwa [← Set.encard_coe_eq_coe_finsetCard, hSX]
      exact Nat.cast_lt.mp h1
    have hcoe : Xᶜ = ((Finset.univ \ S : Finset V) : Set V) := by
      ext x; simp only [← hSX, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_sdiff,
        Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and]
    rw [hcoe]
    exact hsep S hScard

private lemma list_isChain_of_getElem {V : Type u} {R : V → V → Prop} {l : List V}
    (h : ∀ (i : ℕ) (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi)) :
    l.IsChain R := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.isChain_singleton a
    | cons b tl' =>
      refine List.IsChain.cons_cons (h 0 (by simp)) (ih fun i hi => ?_)
      exact h (i + 1) (by simpa using Nat.succ_lt_succ hi)

private lemma exists_simple_path_in_induce {V : Type u}
    (G : SimpleGraph V) (S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hreach : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ Q : List V, Q.Nodup ∧ 1 ≤ Q.length ∧ (∀ x ∈ Q, x ∈ S) ∧
      Q.IsChain G.Adj ∧
      (∀ hne : Q ≠ [], Q.head hne = u ∧ Q.getLast hne = v) := by
  classical
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  let Q := p.val.support.map Subtype.val
  have hnodup : Q.Nodup := p.property.support_nodup.map Subtype.val_injective
  have hlen : 1 ≤ Q.length := by
    simp only [Q, List.length_map, SimpleGraph.Walk.length_support]; omega
  have hmem : ∀ x ∈ Q, x ∈ S := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hchain : Q.IsChain G.Adj := by
    have h1 := p.val.isChain_adj_support
    refine list_isChain_of_getElem fun i hi => ?_
    rw [List.length_map] at hi
    have h2 : (G.induce (S : Set V)).Adj (p.val.support[i]'(by omega)) (p.val.support[i + 1]'hi) :=
      h1.getElem i hi
    simp only [Q, List.getElem_map]
    exact h2
  refine ⟨Q, hnodup, hlen, hmem, hchain, fun hne => ?_⟩
  refine ⟨?_, ?_⟩
  · simp only [Q, List.head_map, SimpleGraph.Walk.head_support]
  · simp only [Q, List.getLast_map, SimpleGraph.Walk.getLast_support]

private lemma exists_cycle_of_minDegree_ge_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ C : List V, C.Nodup ∧ 3 ≤ C.length ∧
      ∀ i : Fin C.length,
        G.Adj (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
  classical
  have hexP : ∃ k : ℕ, (∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = k) ∧
      ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ k := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
      ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = k
    have hS : S.Nonempty := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        [v0], List.nodup_singleton v0, List.isChain_singleton v0, rfl⟩⟩
      have := Fintype.card_pos_iff.mpr ⟨v0⟩
      omega
    refine ⟨S.max' hS, ?_, fun l hnd hc => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).right
    · have hlen : l.length ≤ Fintype.card V :=
        (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
      exact Finset.le_max' S l.length
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), l, hnd, hc, rfl⟩)
  obtain ⟨k, ⟨P, hPnd, hPch, hPlen⟩, hPmax⟩ := hexP
  have hPpos : 0 < P.length := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have h1 := hPmax [v0] (List.nodup_singleton v0) (List.isChain_singleton v0)
    simp only [List.length_singleton] at h1
    omega
  let v0 := P[0]'hPpos
  have hnb_mem : ∀ w : V, G.Adj v0 w → w ∈ P := by
    intro w hadj
    by_contra hw
    have hnd' : (w :: P).Nodup := List.nodup_cons.mpr ⟨hw, hPnd⟩
    have hch' : (w :: P).IsChain G.Adj := by
      cases hP : P with
      | nil => simp [hP] at hPpos
      | cons a tl =>
        have ha : a = v0 := by simp [v0, hP]
        rw [hP] at hPch
        exact List.IsChain.cons_cons (ha ▸ hadj.symm) hPch
    have h1 := hPmax (w :: P) hnd' hch'
    simp only [List.length_cons] at h1
    omega
  have hP2 : 2 ≤ P.length := by
    have hpos := hdeg v0
    have hne : (G.neighborFinset v0).Nonempty := by
      rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw⟩ := hne
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwm := hnb_mem w hw
    have hwne : w ≠ v0 := (G.ne_of_adj hw).symm
    by_contra hlt
    have hlen1 : P.length = 1 := by omega
    cases hP : P with
    | nil => simp [hP] at hlen1
    | cons a tl =>
      cases tl with
      | nil =>
        rw [hP] at hwm
        have hwa : w = a := List.mem_singleton.mp hwm
        have hav : a = v0 := by simp [v0, hP]
        exact hwne (hwa.trans hav)
      | cons _ _ => simp [hP] at hlen1
  have hex_nb : ∃ w : V, G.Adj v0 w ∧ w ≠ P[1]'(by omega) := by
    have hpos : 0 < ((G.neighborFinset v0).erase (P[1]'(by omega))).card := by
      have h1 := Finset.pred_card_le_card_erase
        (s := G.neighborFinset v0) (a := P[1]'(by omega))
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      have := hdeg v0
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.right, hw.left⟩
  obtain ⟨w, hvw, hw1⟩ := hex_nb
  obtain ⟨j, hjlt, hjw⟩ := List.mem_iff_getElem.mp (hnb_mem w hvw)
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · have hwv0 : w = v0 := hjw.symm
      exact G.loopless.irrefl v0 (hwv0 ▸ hvw)
    · exact hw1 hjw.symm
  let C := P.take (j + 1)
  have hClen : C.length = j + 1 := List.length_take_of_le (by omega)
  refine ⟨C, hPnd.take, by omega, fun i => ?_⟩
  have hilt := i.isLt
  by_cases hlast : i.val = j
  · have hmod : (i.val + 1) % C.length = 0 := by
      have : i.val + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    have h1 : C[i.val]'hilt = w := by
      simp only [C, List.getElem_take]
      have hget : P[i.val]'(by omega) = P[j]'hjlt := by congr 1
      exact hget.trans hjw
    have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = v0 := by
      simp only [C, List.getElem_take, hmod, v0]
    rw [h1, h2]
    exact hvw.symm
  · have hmod : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : C[i.val]'hilt = P[i.val]'(by omega) := List.getElem_take
    have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        P[i.val + 1]'(by omega) := by
      simp only [C, List.getElem_take, hmod]
    rw [h1, h2]
    exact hPch.getElem i.val (by omega)

private lemma list_isChain_append_of_adj {V : Type u} {R : V → V → Prop} {l₁ l₂ : List V}
    (h1 : l₁.IsChain R) (h2 : l₂.IsChain R) (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ [])
    (hadj : R (l₁.getLast hne1) (l₂.head hne2)) : (l₁ ++ l₂).IsChain R := by
  refine list_isChain_of_getElem fun i hi => ?_
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1.getElem i hlt
  · by_cases heq : i + 1 = l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hsub : i + 1 - l₁.length = 0 := by omega
      simp only [hsub]
      rw [← List.head_eq_getElem_zero hne2]
      have hlast : l₁[i]'(by omega) = l₁.getLast hne1 := by
        rw [List.getLast_eq_getElem hne1]; congr 1; omega
      rw [hlast]
      exact hadj
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [hstep]
      exact h2.getElem (i - l₁.length) (by omega)

private lemma list_isChain_reverse_symm {V : Type u} {G : SimpleGraph V} {l : List V}
    (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  refine list_isChain_of_getElem fun i hi => ?_
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := h.getElem (l.length - 1 - (i + 1)) (by omega)
  have heq : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  simp only [heq] at hstep
  exact hstep.symm

private lemma cyc_of_isChain_and_wrap {V : Type u} {G : SimpleGraph V} {L : List V}
    (hpos : 0 < L.length) (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (List.ne_nil_of_length_pos hpos))
      (L.head (List.ne_nil_of_length_pos hpos))) :
    ∀ j : Fin L.length,
      G.Adj (L[j.val]'j.isLt) (L[(j.val + 1) % L.length]'(Nat.mod_lt _ hpos)) := by
  intro j
  have hj := j.isLt
  by_cases hlast : j.val + 1 = L.length
  · have hmod : (j.val + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
    simp only [hmod]
    have hne := List.ne_nil_of_length_pos hpos
    rw [← List.head_eq_getElem_zero hne]
    have h1 : L[j.val]'hj = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]; congr 1; omega
    rw [h1]
    exact hwrap
  · have hmod : (j.val + 1) % L.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    exact hch.getElem j.val (by omega)

/-- **Chvátal–Erdős Hamiltonian cycle theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`SimpleGraph.IsVertexConnected`) on at least `3` vertices
and every independent set has size at most `k`, then `G` is Hamiltonian. -/
theorem chvatal_erdos_isHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hconn : G.IsVertexConnected k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k) :
    G.IsHamiltonian := by
  classical
  have hconn := (isVertexConnected_iff_finset G k).mp hconn
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hk0 : k = 0
  · exfalso
    obtain ⟨v0⟩ := hneV
    have h1 := hind {v0} (fun x hx y hy hxy => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact False.elim (hxy (hx.trans hy.symm)))
    rw [Finset.card_singleton, hk0] at h1
    omega
  by_cases hk1 : k = 1
  · have htop : G = ⊤ := by
      ext u v
      simp only [SimpleGraph.top_adj]
      refine ⟨fun h => G.ne_of_adj h, fun huv => ?_⟩
      by_contra hnot
      have hI : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact hnot
        · exact fun h => hnot h.symm
        · exact False.elim (hxy rfl)
      have hle := hind {u, v} hI
      rw [Finset.card_pair huv, hk1] at hle
      omega
    rw [htop]
    exact SimpleGraph.isHamiltonian_top hcard
  have hk2 : 2 ≤ k := by omega
  have hdeg_ge : ∀ v : V, k ≤ G.degree v := by
    intro v
    by_contra hlt
    push Not at hlt
    let S := G.neighborFinset v
    have hScard : S.card < k := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    have hUconn := hconn.right S hScard
    have hvU : v ∈ Finset.univ \ S := by
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨Finset.mem_univ v, G.loopless.irrefl v⟩
    have hUcard : 2 ≤ (Finset.univ \ S).card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ] at hs
      have := hconn.left
      omega
    obtain ⟨w, hwU, hwne⟩ : ∃ w ∈ Finset.univ \ S, w ≠ v := by
      have hpos : 0 < ((Finset.univ \ S).erase v).card := by
        rw [Finset.card_erase_of_mem hvU]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase] at hw
      exact ⟨w, hw.right, hw.left⟩
    obtain ⟨walk⟩ := hUconn ⟨v, hvU⟩ ⟨w, hwU⟩
    cases walk with
    | nil => exact hwne rfl
    | @cons _ z _ hadj _ =>
      have hzU : z.val ∈ Finset.univ \ S := z.property
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hzU
      exact hzU.right hadj
  let isCyc : List V → Prop := fun C =>
    C.Nodup ∧ 3 ≤ C.length ∧
      ∀ i : Fin C.length,
        G.Adj (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
  have hexC : ∃ ℓ : ℕ, (∃ C : List V, isCyc C ∧ C.length = ℓ) ∧
      ∀ C : List V, isCyc C → C.length ≤ ℓ := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun ℓ =>
      ∃ C : List V, isCyc C ∧ C.length = ℓ
    have hS : S.Nonempty := by
      obtain ⟨C0, hnd, h3, hadj⟩ :=
        exists_cycle_of_minDegree_ge_two G (fun v => le_trans hk2 (hdeg_ge v))
      have hlen : C0.length ≤ Fintype.card V :=
        (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
      exact ⟨C0.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        C0, ⟨hnd, h3, hadj⟩, rfl⟩⟩
    refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).right, fun C hC => ?_⟩
    have hlen : C.length ≤ Fintype.card V :=
      (List.toFinset_card_of_nodup hC.left).symm.trans_le (Finset.card_le_univ _)
    exact Finset.le_max' S C.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C, hC, rfl⟩)
  obtain ⟨ℓ, ⟨C, ⟨hCnd, hC3, hCadj⟩, hClen⟩, hCmax⟩ := hexC
  by_cases hfull : ℓ = Fintype.card V
  · rw [isHamiltonian_iff_exists_cycEquiv G hcard]
    have hlenV : C.length = Fintype.card V := hClen.trans hfull
    let fFun : Fin (Fintype.card V) → V := fun i => C[i.val]'(by omega)
    have hfinj : Function.Injective fFun := by
      intro a b hab
      have hinj := List.nodup_iff_injective_getElem.mp hCnd
      have heq : (⟨a.val, by omega⟩ : Fin C.length) = ⟨b.val, by omega⟩ := hinj hab
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Fin.ext hv
    have hfbij : Function.Bijective fFun :=
      (Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hfinj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective fFun hfbij, fun i => ?_⟩
    have h := hCadj ⟨i.val, by omega⟩
    dsimp only [Equiv.ofBijective_apply, fFun]
    convert h using 2
    simp only [hlenV]
  · exfalso
    have hltV : C.toFinset.card < Fintype.card V := by
      have hle : C.toFinset.card ≤ Fintype.card V := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      have hc : C.toFinset.card = ℓ := (List.toFinset_card_of_nodup hCnd).trans hClen
      omega
    let U : Finset V := Finset.univ \ C.toFinset
    have hUne : U.Nonempty := by
      rw [← Finset.card_pos]
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.toFinset)
      rw [Finset.card_univ] at hs
      change 0 < (Finset.univ \ C.toFinset).card
      omega
    obtain ⟨h0, hh0U⟩ := hUne
    let H : Finset V :=
      Finset.univ.filter fun v => ∃ hv : v ∈ U, (G.induce (U : Set V)).Reachable ⟨h0, hh0U⟩ ⟨v, hv⟩
    have hh0H : h0 ∈ H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0U, SimpleGraph.Reachable.refl _⟩
    have hHU : H ⊆ U := fun v hv => (Finset.mem_filter.mp hv).right.fst
    have hHclosed : ∀ u ∈ H, ∀ w ∈ U, G.Adj u w → w ∈ H := by
      intro u hu w hw hadj
      obtain ⟨huU, hr⟩ := (Finset.mem_filter.mp hu).right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw,
        hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    have hHpath : ∀ h1 ∈ H, ∀ h2 ∈ H,
        ∃ Q : List V, Q.Nodup ∧ 1 ≤ Q.length ∧ (∀ x ∈ Q, x ∈ H) ∧ Q.IsChain G.Adj ∧
          (∀ hne : Q ≠ [], Q.head hne = h1 ∧ Q.getLast hne = h2) := by
      intro h1 hh1 h2 hh2
      obtain ⟨hh1U, hr1⟩ := (Finset.mem_filter.mp hh1).right
      obtain ⟨hh2U, hr2⟩ := (Finset.mem_filter.mp hh2).right
      obtain ⟨Q, hQnd, hQ1, hQU, hQch, hQend⟩ :=
        exists_simple_path_in_induce G U hh1U hh2U (hr1.symm.trans hr2)
      refine ⟨Q, hQnd, hQ1, fun x hx => ?_, hQch, hQend⟩
      have hne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨j, hjlt, hjx⟩ := List.mem_iff_getElem.mp hx
      have hreach_j : ∀ t (ht : t < Q.length), (Q[t]'ht) ∈ H := by
        intro t
        induction t with
        | zero =>
          intro ht
          have : Q[0]'ht = h1 := by
            rw [← List.head_eq_getElem_zero hne]; exact (hQend hne).left
          rw [this]; exact hh1
        | succ t iht =>
          intro ht
          exact hHclosed _ (iht (by omega)) _ (hQU _ (List.getElem_mem ht))
            (hQch.getElem t ht)
      rw [← hjx]; exact hreach_j j hjlt
    let rotC (r : ℕ) : List V :=
      (List.finRange C.length).map fun i => C[(i.val + r) % C.length]'(Nat.mod_lt _ (by omega))
    have hrotC_len : ∀ r, (rotC r).length = C.length := fun r => by
      simp only [rotC, List.length_map, List.length_finRange]
    have hrotC_get : ∀ r (i : ℕ) (hi : i < C.length),
        (rotC r)[i]'(by rw [hrotC_len]; exact hi) =
          C[(i + r) % C.length]'(Nat.mod_lt _ (by omega)) := by
      intro r i hi
      simp only [rotC, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hrotC_nd : ∀ r, (rotC r).Nodup := by
      intro r
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      dsimp only at hab
      have ha : a.val < C.length := by rw [← hrotC_len r]; exact a.isLt
      have hb : b.val < C.length := by rw [← hrotC_len r]; exact b.isLt
      have ha_eq : (rotC r)[a.val]'a.isLt = C[(a.val + r) % C.length]'(Nat.mod_lt _ (by omega)) :=
        hrotC_get r a.val ha
      have hb_eq : (rotC r)[b.val]'b.isLt = C[(b.val + r) % C.length]'(Nat.mod_lt _ (by omega)) :=
        hrotC_get r b.val hb
      rw [ha_eq, hb_eq] at hab
      have hinj := List.nodup_iff_injective_getElem.mp hCnd
      have heq := congrArg Fin.val (hinj (a₁ := ⟨(a.val + r) % C.length, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨(b.val + r) % C.length, Nat.mod_lt _ (by omega)⟩) hab)
      dsimp only at heq
      exact Fin.ext (eq_of_add_mod_eq ha hb heq)
    have hrotC_mem : ∀ r x, x ∈ rotC r ↔ x ∈ C := by
      intro r x
      simp only [rotC, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact List.getElem_mem _
      · intro hx
        obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hx
        refine ⟨⟨(j + C.length - r % C.length) % C.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
        congr 1
        have hrm := Nat.mod_lt r (by omega : 0 < C.length)
        calc ((j + C.length - r % C.length) % C.length + r) % C.length
            = ((j + C.length - r % C.length) % C.length + r % C.length) % C.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (j + C.length - r % C.length + r % C.length) % C.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (j + C.length) % C.length := by congr 1; omega
          _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    have hrotC_adj : ∀ r (i : ℕ) (hi : i < C.length),
        G.Adj ((rotC r)[i]'(by rw [hrotC_len]; exact hi))
          ((rotC r)[(i + 1) % C.length]'(by rw [hrotC_len]; exact Nat.mod_lt _ (by omega))) := by
      intro r i hi
      rw [hrotC_get r i hi, hrotC_get r ((i + 1) % C.length) (Nat.mod_lt _ (by omega))]
      have h := hCadj ⟨(i + r) % C.length, Nat.mod_lt _ (by omega)⟩
      convert h using 2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((i + r) % C.length + 1) % C.length = (i + r + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h2]; congr 1; omega
    have hrotC_chain : ∀ r, (rotC r).IsChain G.Adj := fun r =>
      list_isChain_of_getElem fun i hi => by
        rw [hrotC_len] at hi
        have h := hrotC_adj r i (by omega)
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
        simpa only [hmod] using h
    let X : Finset (Fin C.length) :=
      Finset.univ.filter fun i => ∃ h ∈ H, G.Adj (C[i.val]'i.isLt) h
    have hno_consec : ∀ i : Fin C.length,
        i ∈ X → ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ ∉ X := by
      intro i hi hi1
      rw [Finset.mem_filter] at hi hi1
      obtain ⟨h1, hh1, hadj1⟩ := hi.right
      obtain ⟨h2, hh2, hadj2⟩ := hi1.right
      obtain ⟨Q, hQnd, hQ1, hQH, hQch, hQend⟩ := hHpath h1 hh1 h2 hh2
      have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
      let R := rotC (i.val + 1)
      have hRlen : R.length = C.length := hrotC_len (i.val + 1)
      have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hRhead : R.head hRne = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
        rw [List.head_eq_getElem_zero hRne]
        dsimp only [R]
        have hget := hrotC_get (i.val + 1) 0 (by omega)
        convert hget using 1
        congr 1; simp only [Nat.zero_add]
      have hRlast : R.getLast hRne = C[i.val]'i.isLt := by
        rw [List.getLast_eq_getElem hRne]
        dsimp only [R]
        have hlen' : R.length - 1 < C.length := by omega
        have hget := hrotC_get (i.val + 1) (R.length - 1) hlen'
        convert hget using 1
        congr 1
        have hilt := i.isLt
        have : R.length - 1 + (i.val + 1) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
      let C' := R ++ Q
      have hC'len : C'.length = C.length + Q.length := by simp only [C', List.length_append, hRlen]
      have hC'nd : C'.Nodup := List.nodup_append.mpr ⟨hrotC_nd _, hQnd, fun a ha b hb hab => by
        have haC : a ∈ C := (hrotC_mem (i.val + 1) a).mp ha
        have hbU : b ∈ U := hHU (hQH b hb)
        rw [Finset.mem_sdiff, List.mem_toFinset] at hbU
        exact hbU.right (hab ▸ haC)⟩
      have hC'ch : C'.IsChain G.Adj :=
        list_isChain_append_of_adj (hrotC_chain _) hQch hRne hQne
          (by rw [hRlast, (hQend hQne).left]; exact hadj1)
      have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
        rw [List.getLast_append_of_ne_nil hC'ne hQne, List.head_append_of_ne_nil hRne,
          (hQend hQne).right, hRhead]
        exact hadj2.symm
      have hle := hCmax C' ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩
      omega
    have hX_le : k ≤ X.card := by
      let S : Finset V := X.image fun i => C[i.val]'i.isLt
      have hScard : S.card = X.card := by
        refine Finset.card_image_of_injective X fun a b hab => ?_
        exact List.nodup_iff_injective_getElem.mp hCnd hab
      have hXlt : X.card < C.length := by
        let nextC : Fin C.length → Fin C.length :=
          fun i => ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩
        have hnext_inj : Function.Injective nextC := mod_succ_injective (by omega)
        have hsub : X.image nextC ⊆ Finset.univ \ X := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno_consec x hx⟩
        have hle := Finset.card_le_card hsub
        have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
        rw [Finset.card_image_of_injective X hnext_inj] at hle
        rw [Finset.card_univ, Fintype.card_fin] at hsdiff
        omega
      by_contra hlt
      push Not at hlt
      have hU'conn := hconn.right S (by omega)
      have hexC' : ∃ i : Fin C.length, i ∉ X := by
        by_contra hall
        push Not at hall
        have : X = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hXlt
        omega
      obtain ⟨ic, hic⟩ := hexC'
      have hcnotS : C[ic.val]'ic.isLt ∉ S := by
        intro hcS
        rw [Finset.mem_image] at hcS
        obtain ⟨j, hjX, hjEq⟩ := hcS
        have heq : j = ic := List.nodup_iff_injective_getElem.mp hCnd hjEq
        exact hic (heq ▸ hjX)
      have hh0notS : h0 ∉ S := by
        intro hh0S
        rw [Finset.mem_image] at hh0S
        obtain ⟨j, _, hjEq⟩ := hh0S
        have hh0C : h0 ∈ C := hjEq ▸ List.getElem_mem j.isLt
        rw [Finset.mem_sdiff, List.mem_toFinset] at hh0U
        exact hh0U.right hh0C
      have hreach := hU'conn ⟨h0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh0notS⟩⟩
        ⟨C[ic.val]'ic.isLt, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotS⟩⟩
      obtain ⟨w⟩ := hreach
      have hExit : ∀ {a b : {v : V // v ∈ (Finset.univ \ S : Finset V)}}
          (p : (G.induce ((Finset.univ \ S : Finset V) : Set V)).Walk a b),
          a.val ∈ H → b.val ∉ H → ∃ u ∈ H, ∃ v ∈ Finset.univ \ S, v ∉ H ∧ G.Adj u v := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact False.elim (hb ha)
        | @cons x y z hadj q ih =>
          intro hx hz
          by_cases hy : y.val ∈ H
          · exact ih hy hz
          · exact ⟨x.val, hx, y.val, y.property, hy, hadj⟩
      have hcnotH : C[ic.val]'ic.isLt ∉ H := by
        intro hcH
        have hcU := hHU hcH
        rw [Finset.mem_sdiff, List.mem_toFinset] at hcU
        exact hcU.right (List.getElem_mem ic.isLt)
      obtain ⟨u, huH, v, hvS, hvnotH, huv⟩ := hExit w hh0H hcnotH
      by_cases hvC : v ∈ C
      · obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hvC
        have hjX : ⟨j, hjlt⟩ ∈ X :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huH, hjEq.symm ▸ huv.symm⟩
        have hvInS : v ∈ S := Finset.mem_image.mpr ⟨⟨j, hjlt⟩, hjX, hjEq⟩
        exact (Finset.mem_sdiff.mp hvS).right hvInS
      · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          rw [List.mem_toFinset]; exact hvC⟩
        exact hvnotH (hHclosed u huH v hvU huv)
    let succC : Fin C.length → V :=
      fun i => C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    have hsuccC_inj : Function.Injective succC := fun a b hab =>
      mod_succ_injective (by omega)
        (List.nodup_iff_injective_getElem.mp hCnd
          (a₁ := ⟨(a.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩)
          (a₂ := ⟨(b.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩) hab)
    let I : Finset V := insert h0 (X.image succC)
    have hh0_not_img : h0 ∉ X.image succC := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨j, _, hjEq⟩ := hmem
      have hh0C : h0 ∈ C := hjEq ▸ List.getElem_mem _
      rw [Finset.mem_sdiff, List.mem_toFinset] at hh0U
      exact hh0U.right hh0C
    have hIcard : I.card = X.card + 1 := by
      rw [Finset.card_insert_of_notMem hh0_not_img, Finset.card_image_of_injective X hsuccC_inj]
    have hIindep : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy hadj
      simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image]
        at hx hy
      rcases hx with hx0 | ⟨i, hiX, rfl⟩ <;> rcases hy with hy0 | ⟨j, hjX, rfl⟩
      · exact hxy (hx0.trans hy0.symm)
      · rw [hx0] at hadj
        exact hno_consec j hjX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hh0H, hadj.symm⟩)
      · rw [hy0] at hadj
        exact hno_consec i hiX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hh0H, hadj⟩)
      · have hij : i ≠ j := fun h => hxy (h ▸ rfl)
        obtain ⟨h1, hh1, hadj1⟩ := (Finset.mem_filter.mp hiX).right
        obtain ⟨h2, hh2, hadj2⟩ := (Finset.mem_filter.mp hjX).right
        obtain ⟨Q, hQnd, hQ1, hQH, hQch, hQend⟩ := hHpath h1 hh1 h2 hh2
        have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
        set R := rotC i.val with hRdef
        have hRlen : R.length = C.length := hrotC_len i.val
        set d := (j.val + C.length - i.val) % C.length with hd_def
        have hdlt : d < C.length := Nat.mod_lt _ (by omega)
        have hilt := i.isLt; have hjlt := j.isLt
        have hd_mod : (d + i.val) % C.length = j.val := by
          rw [hd_def, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j.val + C.length - i.val + i.val = j.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        have hd_ne0 : d ≠ 0 := by
          intro h0'
          rw [h0', Nat.zero_add, Nat.mod_eq_of_lt hilt] at hd_mod
          exact hij (Fin.ext hd_mod)
        have hd_ne1 : d ≠ 1 := by
          intro h1'
          rw [h1'] at hd_mod
          have hjEq : j = ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := by
            ext; rw [← hd_mod]; congr 1; omega
          exact hno_consec i hiX (hjEq ▸ hjX)
        have hd_nelast : d ≠ C.length - 1 := by
          intro hlast
          have hiEq : i = ⟨(j.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := by
            ext
            dsimp only
            have h1 : (j.val + 1) % C.length = ((d + i.val) % C.length + 1) % C.length := by
              rw [hd_mod]
            have h2 : ((d + i.val) % C.length + 1) % C.length = (d + i.val + 1) % C.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, h2, hlast]
            have h3 : C.length - 1 + i.val + 1 = i.val + C.length := by omega
            rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
          exact hno_consec j hjX (hiEq ▸ hiX)
        have hd2 : 2 ≤ d := by omega
        have hd_ub : d + 2 ≤ C.length := by omega
        let r0 := R[0]'(by omega)
        let P1 := (R.take (d + 1)).drop 1
        let P2 := R.drop (d + 1)
        have hP1len : P1.length = d := by
          simp only [P1, List.length_drop, List.length_take, hRlen]; omega
        have hP2len : P2.length = C.length - (d + 1) := by
          simp only [P2, List.length_drop, hRlen]
        have hRsplit : R = r0 :: (P1 ++ P2) := by
          have h1 : R = R.take (d + 1) ++ P2 := (List.take_append_drop (d + 1) R).symm
          have h2 : R.take (d + 1) = r0 :: P1 := by
            have hne' : R.take (d + 1) ≠ [] :=
              List.ne_nil_of_length_pos (by simp only [List.length_take, hRlen]; omega)
            have hhead : (R.take (d + 1)).head hne' = r0 := by
              rw [List.head_eq_getElem_zero hne', List.getElem_take]
            have htail : (R.take (d + 1)).tail = P1 := by
              simp only [P1, List.drop_one]
            rw [← hhead, ← htail, List.cons_head_tail hne']
          rw [h1, h2, List.cons_append]
        have hP1ne : P1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hP2ne : P2 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hP1rev_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP1ne
        have hr0_eq : r0 = C[i.val]'i.isLt := by
          have hget : (rotC i.val)[0]'(by rw [hrotC_len]; omega) =
              C[(0 + i.val) % C.length]'(Nat.mod_lt _ (by omega)) :=
            hrotC_get i.val 0 (by omega)
          have h1 : r0 = (rotC i.val)[0]'(by rw [hrotC_len]; omega) := rfl
          rw [h1, hget]; congr 1; simp only [Nat.zero_add, Nat.mod_eq_of_lt hilt]
        have hP1head : P1.head hP1ne = succC i := by
          rw [List.head_eq_getElem_zero hP1ne]
          dsimp only [P1, succC]
          rw [List.getElem_drop, List.getElem_take]
          have hget := hrotC_get i.val (1 + 0) (by omega)
          change (rotC i.val)[1 + 0]'(by rw [hrotC_len]; omega) = _
          rw [hget]
          congr 1; simp only [Nat.add_comm]
        have hP1last : P1.getLast hP1ne = C[j.val]'j.isLt := by
          rw [List.getLast_eq_getElem hP1ne]
          dsimp only [P1]
          rw [List.getElem_drop, List.getElem_take]
          have hidx : 1 + (P1.length - 1) = d := by omega
          have h1 : R[1 + (P1.length - 1)]'(by omega) =
              (rotC i.val)[d]'(by rw [hrotC_len]; exact hdlt) := by
            simp only [R, hidx]
          rw [h1, hrotC_get i.val d hdlt]
          congr 1
        have hP2head : P2.head hP2ne = succC j := by
          rw [List.head_eq_getElem_zero hP2ne]
          dsimp only [P2, succC]
          rw [List.getElem_drop]
          have hget := hrotC_get i.val (d + 1 + 0) (by omega)
          change (rotC i.val)[d + 1 + 0]'(by rw [hrotC_len]; omega) = _
          rw [hget]
          congr 1
          calc (d + 1 + 0 + i.val) % C.length
              = ((d + i.val) + 1) % C.length := by congr 1; omega
            _ = ((d + i.val) % C.length + 1 % C.length) % C.length := Nat.add_mod _ _ _
            _ = (j.val + 1 % C.length) % C.length := by rw [hd_mod]
            _ = (j.val % C.length + 1 % C.length) % C.length := by
                rw [Nat.mod_eq_of_lt hjlt]
            _ = (j.val + 1) % C.length := (Nat.add_mod j.val 1 C.length).symm
        have hP2last : P2.getLast hP2ne = R[C.length - 1]'(by omega) := by
          rw [List.getLast_eq_getElem hP2ne]
          dsimp only [P2]; rw [List.getElem_drop]; congr 1; rw [hP2len]; omega
        let C' := (r0 :: Q) ++ (P1.reverse ++ P2)
        have hC'len : C'.length = C.length + Q.length := by
          simp only [C', List.length_append, List.length_cons, List.length_reverse, hP1len, hP2len]
          omega
        have hRperm_nd : (r0 :: (P1.reverse ++ P2)).Nodup := by
          have hRnd : R.Nodup := hRdef ▸ hrotC_nd i.val
          rw [hRsplit] at hRnd
          rw [List.nodup_cons] at hRnd ⊢
          refine ⟨?_, ?_⟩
          · intro hmem
            rw [List.mem_append, List.mem_reverse] at hmem
            exact hRnd.left (List.mem_append.mpr hmem)
          · rw [List.nodup_append] at hRnd ⊢
            refine ⟨List.nodup_reverse.mpr hRnd.right.left, hRnd.right.right.left,
              fun a ha b hb => ?_⟩
            exact hRnd.right.right.right a (List.mem_reverse.mp ha) b hb
        have hC'nd : C'.Nodup := by
          have hdisjQ : ∀ x ∈ Q, x ∉ r0 :: (P1.reverse ++ P2) := by
            intro x hxQ hxR
            have hxC : x ∈ C := by
              rw [← hrotC_mem i.val, ← hRdef, hRsplit]
              rw [List.mem_cons] at hxR ⊢
              rcases hxR with rfl | hxR
              · exact Or.inl rfl
              · rw [List.mem_append, List.mem_reverse] at hxR
                exact Or.inr (List.mem_append.mpr hxR)
            have hxU : x ∈ U := hHU (hQH x hxQ)
            rw [Finset.mem_sdiff, List.mem_toFinset] at hxU
            exact hxU.right hxC
          rw [List.nodup_append]
          refine ⟨List.nodup_cons.mpr ⟨fun hr0Q => hdisjQ r0 hr0Q (List.mem_cons_self ..), hQnd⟩,
            (List.nodup_cons.mp hRperm_nd).right, fun a ha b hb hab => ?_⟩
          rw [List.mem_cons] at ha
          rcases ha with rfl | haQ
          · exact (List.nodup_cons.mp hRperm_nd).left (hab ▸ hb)
          · exact hdisjQ a haQ (List.mem_cons_of_mem _ (hab ▸ hb))
        have hr0Q_ch : (r0 :: Q).IsChain G.Adj := by
          cases hQ : Q with
          | nil => exact False.elim (hQne hQ)
          | cons q0 qt =>
            have hq0 : q0 = h1 := by
              have := (hQend hQne).left; simp only [hQ, List.head_cons] at this; exact this
            rw [hQ] at hQch
            exact List.IsChain.cons_cons (by rw [hr0_eq, hq0]; exact hadj1) hQch
        have hP1rev_ch : P1.reverse.IsChain G.Adj :=
          list_isChain_reverse_symm (((hrotC_chain i.val).take _).drop 1)
        have hP2_ch : P2.IsChain G.Adj := (hrotC_chain i.val).drop _
        have hP12_ch : (P1.reverse ++ P2).IsChain G.Adj :=
          list_isChain_append_of_adj hP1rev_ch hP2_ch hP1rev_ne hP2ne (by
            rw [List.getLast_reverse, hP1head, hP2head]; exact hadj)
        have hC'ch : C'.IsChain G.Adj :=
          list_isChain_append_of_adj hr0Q_ch hP12_ch (List.cons_ne_nil r0 Q)
            (List.append_ne_nil_of_right_ne_nil _ hP2ne) (by
              rw [List.getLast_cons hQne, List.head_append_of_ne_nil hP1rev_ne,
                List.head_reverse, (hQend hQne).right, hP1last]
              exact hadj2.symm)
        have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
          have hlastC' : C'.getLast hC'ne = P2.getLast hP2ne := by
            have h1 : C'.getLast hC'ne = (P1.reverse ++ P2).getLast
                (List.append_ne_nil_of_right_ne_nil _ hP2ne) :=
              List.getLast_append_of_ne_nil hC'ne (List.append_ne_nil_of_right_ne_nil _ hP2ne)
            have h2 : (P1.reverse ++ P2).getLast (List.append_ne_nil_of_right_ne_nil _ hP2ne) =
                P2.getLast hP2ne :=
              List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hP2ne) hP2ne
            exact h1.trans h2
          have hheadC' : C'.head hC'ne = r0 := rfl
          rw [hlastC', hheadC', hP2last]
          have hwrap := hrotC_adj i.val (C.length - 1) (by omega)
          have hmod0 : (C.length - 1 + 1) % C.length = 0 := by
            have : C.length - 1 + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          simpa only [hmod0] using hwrap
        have hle := hCmax C' ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩
        omega
    have hle := hind I hIindep
    omega

/-- **Chvátal–Erdős Hamiltonian path theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`SimpleGraph.IsVertexConnected`) and every independent
set has size at most `k + 1`, then `G` has a Hamiltonian path. -/
theorem chvatal_erdos_hasHamiltonianPath {V : Type u} [Fintype V]
    (G : SimpleGraph V) {k : ℕ}
    (hconn : G.IsVertexConnected k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k + 1) :
    HasHamiltonianPath G := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  by_cases h1 : Fintype.card V = 1
  · obtain ⟨v0⟩ := hneV
    exact ⟨[v0], List.cons_ne_nil v0 [], List.nodup_singleton v0, by rw [List.length_singleton, h1],
      List.isChain_singleton v0⟩
  have h2 : 2 ≤ Fintype.card V := by
    have := Fintype.card_pos_iff.mpr hneV
    omega
  let coneG : SimpleGraph (Option V) :=
    { Adj := fun x y =>
        match x, y with
        | none, none => False
        | none, some _ => True
        | some _, none => True
        | some u, some v => G.Adj u v
      symm := ⟨fun x y h => by
        cases x with
        | none => cases y with
          | none => exact h
          | some _ => trivial
        | some _ => cases y with
          | none => trivial
          | some _ => exact h.symm⟩
      loopless := ⟨fun x h => by
        cases x with
        | none => exact h
        | some v => exact G.loopless.irrefl v h⟩ }
  have hcardCone : 3 ≤ Fintype.card (Option V) := by
    rw [Fintype.card_option]; omega
  have hconnCone : coneG.IsVertexConnected (k + 1) := by
    rw [isVertexConnected_iff_finset]
    refine ⟨by rw [Fintype.card_option]; have := hconnF.left; omega, fun S hS => ?_⟩
    by_cases hnone : (none : Option V) ∈ S
    · let S' : Finset V := Finset.univ.filter fun v : V => some v ∈ S
      have hS'card : S'.card + 1 = S.card := by
        have hbij : (S.erase none).card = S'.card := by
          refine Finset.card_bij (fun x hx => Option.get x ?_) ?_ ?_ ?_
          · exact Option.isSome_iff_ne_none.mpr (Finset.mem_erase.mp hx).left
          · intro x hx
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [Option.some_get]
            exact (Finset.mem_erase.mp hx).right
          · intro x hx y hy hxy
            have hx' := Option.isSome_iff_ne_none.mpr (Finset.mem_erase.mp hx).left
            have hy' := Option.isSome_iff_ne_none.mpr (Finset.mem_erase.mp hy).left
            rw [← Option.some_get hx', ← Option.some_get hy', hxy]
          · intro v hv
            rw [Finset.mem_filter] at hv
            exact ⟨some v, Finset.mem_erase.mpr ⟨Option.some_ne_none v, hv.right⟩, rfl⟩
        rw [← hbij, Finset.card_erase_add_one hnone]
      have hGconn := hconnF.right S' (by omega)
      refine
        { preconnected := fun a b => ?_
          nonempty := ?_ }
      · have ha : a.val ≠ none := fun h => (Finset.mem_sdiff.mp a.property).right (h ▸ hnone)
        have hb : b.val ≠ none := fun h => (Finset.mem_sdiff.mp b.property).right (h ▸ hnone)
        cases ha' : a.val with
        | none => exact False.elim (ha ha')
        | some u =>
          cases hb' : b.val with
          | none => exact False.elim (hb hb')
          | some v =>
            have hu : u ∈ Finset.univ \ S' := by
              rw [Finset.mem_sdiff, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp a.property).right ?_⟩
              rw [ha']; exact h.right
            have hv : v ∈ Finset.univ \ S' := by
              rw [Finset.mem_sdiff, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp b.property).right ?_⟩
              rw [hb']; exact h.right
            obtain ⟨w⟩ := hGconn ⟨u, hu⟩ ⟨v, hv⟩
            let fHom : G.induce ((Finset.univ \ S' : Finset V) : Set V) →g
                coneG.induce ((Finset.univ \ S : Finset (Option V)) : Set (Option V)) :=
              { toFun := fun x => ⟨some x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs =>
                  (Finset.mem_sdiff.mp x.property).right
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩⟩
                map_rel' := fun h => h }
            have hr := (w.map fHom).reachable
            have heqa : fHom ⟨u, hu⟩ = a := Subtype.ext ha'.symm
            have heqb : fHom ⟨v, hv⟩ = b := Subtype.ext hb'.symm
            rwa [heqa, heqb] at hr
      · obtain ⟨⟨u, hu⟩⟩ := hGconn.nonempty
        exact ⟨⟨some u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs =>
          (Finset.mem_sdiff.mp hu).right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩⟩⟩
    · have hnoneU : (none : Option V) ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone⟩
      let root : {x : Option V // x ∈ (Finset.univ \ S : Finset (Option V))} := ⟨none, hnoneU⟩
      have hreach_root : ∀ x, (coneG.induce ((Finset.univ \ S : Finset (Option V)) :
          Set (Option V))).Reachable root x := by
        intro x
        cases hx : x.val with
        | none =>
          have : root = x := Subtype.ext hx.symm
          rw [this]
        | some v =>
          refine SimpleGraph.Adj.reachable ?_
          change coneG.Adj none x.val
          rw [hx]; trivial
      exact
        { preconnected := fun a b => (hreach_root a).symm.trans (hreach_root b)
          nonempty := ⟨root⟩ }
  have hindCone : ∀ I : Finset (Option V), coneG.IsIndepSet (I : Set (Option V)) →
      I.card ≤ k + 1 := by
    intro I hI
    by_cases hnone : (none : Option V) ∈ I
    · have hsub : I ⊆ {none} := by
        intro x hx
        rw [Finset.mem_singleton]
        by_contra hne
        cases hx' : x with
        | none => exact hne hx'
        | some v =>
          have hadj : coneG.Adj none x := by rw [hx']; trivial
          exact hI (Finset.mem_coe.mpr hnone) (Finset.mem_coe.mpr hx)
            (fun h => hne h.symm) hadj
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    · let I' : Finset V := Finset.univ.filter fun v : V => some v ∈ I
      have hcardEq : I.card = I'.card := by
        refine Finset.card_bij (fun x hx => Option.get x ?_) ?_ ?_ ?_
        · exact Option.isSome_iff_ne_none.mpr (fun h => hnone (h ▸ hx))
        · intro x hx
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [Option.some_get]; exact hx
        · intro x hx y hy hxy
          have hx' := Option.isSome_iff_ne_none.mpr (fun h => hnone (h ▸ hx))
          have hy' := Option.isSome_iff_ne_none.mpr (fun h => hnone (h ▸ hy))
          rw [← Option.some_get hx', ← Option.some_get hy', hxy]
        · intro v hv
          rw [Finset.mem_filter] at hv
          exact ⟨some v, hv.right, rfl⟩
      rw [hcardEq]
      refine hind I' fun u hu v hv huv hadj => ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact hI (Finset.mem_coe.mpr hu.right) (Finset.mem_coe.mpr hv.right)
        (fun h => huv (Option.some.inj h)) hadj
  have hHam := chvatal_erdos_isHamiltonian coneG hcardCone hconnCone hindCone
  rw [isHamiltonian_iff_exists_cycEquiv coneG hcardCone] at hHam
  set N := Fintype.card (Option V) with hN
  obtain ⟨f, hf⟩ := hHam
  have hNeq : N = Fintype.card V + 1 := Fintype.card_option
  let r := f.symm none
  have hfr : f r = none := f.apply_symm_apply none
  have hne_none : ∀ j : Fin (Fintype.card V),
      f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩ ≠ none := by
    intro j heq
    have hv := congrArg Fin.val (f.injective (heq.trans hfr.symm)); dsimp only at hv
    have hjlt := j.isLt
    exact add_succ_mod_ne (i := j.val) (r := r.val) (n := N) (by omega) r.isLt
      (by rw [← hv]; congr 1; omega)
  let pathElem : Fin (Fintype.card V) → V := fun j =>
    Option.get (f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩)
      (Option.isSome_iff_ne_none.mpr (hne_none j))
  have hsome_path : ∀ j : Fin (Fintype.card V),
      some (pathElem j) = f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩ :=
    fun j => Option.some_get _
  let l : List V := (List.finRange (Fintype.card V)).map pathElem
  have hlne : l ≠ [] :=
    List.ne_nil_of_length_pos (by simp only [l, List.length_map, List.length_finRange]; omega)
  refine ⟨l, hlne, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    simp only [l, List.length_map, List.length_finRange] at ha hb
    dsimp only at hab
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hab
    have hsome : f ⟨(r.val + 1 + a.val) % N, Nat.mod_lt _ (by omega)⟩ =
        f ⟨(r.val + 1 + b.val) % N, Nat.mod_lt _ (by omega)⟩ := by
      have ha' := hsome_path ⟨a.val, ha⟩
      have hb' := hsome_path ⟨b.val, hb⟩
      rw [← ha', ← hb', congrArg some hab]
    have hidx := congrArg Fin.val (f.injective hsome); dsimp only at hidx
    exact Fin.ext (eq_of_add_mod_eq (n := N) (by omega) (by omega) (r := r.val + 1)
      (by simpa only [Nat.add_comm] using hidx))
  · simp only [l, List.length_map, List.length_finRange]
  · refine list_isChain_of_getElem fun i hi => ?_
    simp only [l, List.length_map, List.length_finRange] at hi
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hadj : coneG.Adj (f ⟨(r.val + 1 + i) % N, Nat.mod_lt _ (by omega)⟩)
        (f ⟨((r.val + 1 + i) % N + 1) % N, Nat.mod_lt _ (by omega)⟩) :=
      hf ⟨(r.val + 1 + i) % N, Nat.mod_lt _ (by omega)⟩
    have hstep : (⟨((r.val + 1 + i) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        ⟨(r.val + 1 + (i + 1)) % N, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hstep] at hadj
    have h1 := hsome_path ⟨i, by omega⟩
    have h2 := hsome_path ⟨i + 1, hi⟩
    rw [← h1, ← h2] at hadj
    exact hadj

/-! ### 2. Berge parity, Rédei's (1934) odd-path theorem, Camion–Moon, & Landau (1953) `iff` -/

/-- A tournament relation: irreflexive and oriented uniquely on every unordered pair of distinct
vertices. -/
structure IsTournament {V : Type u} (T : V → V → Prop) : Prop where
  /-- No vertex beats itself. -/
  irrefl : ∀ v : V, ¬ T v v
  /-- Between every pair of distinct vertices, exactly one directed arc is present. -/
  complete : ∀ u v : V, u ≠ v → (T u v ↔ ¬ T v u)

/-- A permutation `p : Equiv.Perm (Fin n)` is a directed Hamiltonian path of `D`. -/
@[expose] def IsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin (n - 1), D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

instance instDecidablePredIsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) [DecidableRel D] :
    DecidablePred (IsDigraphHamPath D) :=
  fun _ => by unfold IsDigraphHamPath; infer_instance

private lemma even_card_of_involutive_ne {α : Type*} (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  classical
  suffices h : ∀ m : ℕ, ∀ s : Finset α, s.card = m →
      (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) → Even s.card from
    h s.card s rfl hmem hinv hne
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hcard hmem hinv hne
    by_cases hemp : s = ∅
    · rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    have hfx : f x ∈ s := hmem x hx
    have hne_x : f x ≠ x := hne x hx
    let s' := (s.erase x).erase (f x)
    have hfx_in : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
    have hcard' : s'.card + 2 = s.card := by
      have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_in
      have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      omega
    have hmem' : ∀ z ∈ s', f z ∈ s' := by
      intro z hz
      rw [Finset.mem_erase, Finset.mem_erase] at hz ⊢
      refine ⟨fun h1 => hz.right.left ?_, fun h2 => hz.left ?_, hmem z hz.right.right⟩
      · calc z = f (f z) := (hinv z hz.right.right).symm
          _ = f (f x) := congrArg f h1
          _ = x := hinv x hx
      · calc z = f (f z) := (hinv z hz.right.right).symm
          _ = f x := congrArg f h2
    have hinv' : ∀ z ∈ s', f (f z) = z := fun z hz =>
      hinv z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    have hne' : ∀ z ∈ s', f z ≠ z := fun z hz =>
      hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    have hev := ih s'.card (by omega) s' rfl hmem' hinv' hne'
    obtain ⟨k, hk⟩ := hev
    exact ⟨k + 1, by omega⟩

private def bergeBlockSwap (n a b : ℕ) (hab : a + b ≤ n) : Equiv.Perm (Fin n) where
  toFun j :=
    if h1 : j.val < b then ⟨j.val + a, by omega⟩
    else if h2 : j.val < a + b then ⟨j.val - b, by omega⟩
    else j
  invFun j :=
    if h1 : j.val < a then ⟨j.val + b, by omega⟩
    else if h2 : j.val < a + b then ⟨j.val - a, by omega⟩
    else j
  left_inv j := by
    dsimp only
    by_cases h1 : j.val < b
    · have ha1 : ¬ (j.val + a < a) := by omega
      have ha2 : j.val + a < a + b := by omega
      simp only [h1, ha1, ha2, ↓reduceDIte]
      ext; dsimp only; omega
    · by_cases h2 : j.val < a + b
      · have ha1 : j.val - b < a := by omega
        simp only [h1, h2, ha1, ↓reduceDIte]
        ext; dsimp only; omega
      · have ha1 : ¬ (j.val < a) := by omega
        simp only [h1, h2, ha1, ↓reduceDIte]
  right_inv j := by
    dsimp only
    by_cases h1 : j.val < a
    · have hb1 : ¬ (j.val + b < b) := by omega
      have hb2 : j.val + b < a + b := by omega
      simp only [h1, hb1, hb2, ↓reduceDIte]
      ext; dsimp only; omega
    · by_cases h2 : j.val < a + b
      · have hb1 : j.val - a < b := by omega
        simp only [h1, h2, hb1, ↓reduceDIte]
        ext; dsimp only; omega
      · have hb1 : ¬ (j.val < b) := by omega
        simp only [h1, h2, hb1, ↓reduceDIte]

private def bergeFirstBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h : (Finset.univ \ S).Nonempty then ((Finset.univ \ S).min' h).val else n - 1

private def bergeSecondBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h1 : (Finset.univ \ S).Nonempty then
    let r := (Finset.univ \ S).min' h1
    if h2 : ((Finset.univ \ S).erase r).Nonempty then
      (((Finset.univ \ S).erase r).min' h2).val
    else n - 1
  else n - 1

private def bergePhi (n : ℕ) (x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1)) × Equiv.Perm (Fin n) :=
  if hlt : bergeFirstBreak n x.fst < bergeSecondBreak n x.fst ∧
      bergeSecondBreak n x.fst ≤ n - 1 then
    let r := bergeFirstBreak n x.fst
    let s := bergeSecondBreak n x.fst
    let a := r + 1
    let b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ x.fst)
    (S', (bergeBlockSwap n a b (by omega)).trans x.snd)
  else x

/-- **Berge's digraph-complement parity theorem** (Berge 1973; exact locators not verified
offline): the number of directed Hamiltonian paths of `D` has the same parity as that of its
complement `fun u v => u ≠ v ∧ ¬ D u v`. -/
theorem digraph_hamPath_card_mod_two_eq_compl {n : ℕ}
    (D : Fin n → Fin n → Prop) [DecidableRel D] :
    (Finset.univ.filter (IsDigraphHamPath D)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (fun u v => u ≠ v ∧ ¬ D u v))).card % 2 := by
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  suffices hZ : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) by
    have hv := congrArg ZMod.val hZ
    simpa only [ZMod.val_natCast] using hv
  have hD_ind : ∀ p : Equiv.Perm (Fin n),
      (if IsDigraphHamPath D p then (1 : ZMod 2) else 0) =
        ∏ i : Fin (n - 1),
          (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) := by
    intro p
    have hstep : ∀ i : Fin (n - 1),
        (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) =
          if D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0 := by
      intro i
      have hne : p ⟨i.val, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val (p.injective h); dsimp only at hv; omega
      by_cases hD : D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
      · have hnotE : ¬ E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := fun h => h.right hD
        simp only [hD, hnotE, ite_true, ite_false, add_zero]
      · have hE : E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := ⟨hne, hD⟩
        simp only [hD, hE, ite_true, ite_false]
        decide
    simp only [hstep]
    by_cases hP : IsDigraphHamPath D p
    · simp only [hP, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [hP i, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      unfold IsDigraphHamPath at hP
      push Not at hP
      obtain ⟨i, hi⟩ := hP
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])
  have hprod_S : ∀ (p : Equiv.Perm (Fin n)) (S : Finset (Fin (n - 1))),
      (∏ i ∈ S, if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) =
        if ∀ i ∈ S, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0 := by
    intro p S
    split_ifs with hS
    · exact Finset.prod_eq_one fun i hi => by simp only [hS i hi, ↓reduceIte]
    · push Not at hS
      obtain ⟨i, hiS, hiE⟩ := hS
      exact Finset.prod_eq_zero hiS (by simp only [hiE, ↓reduceIte])
  let Ω : Finset (Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun x =>
      x.fst ≠ Finset.univ ∧
        ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)
  have hsum_eq : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) + (Ω.card : ZMod 2) := by
    have h1 : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
        ∑ p : Equiv.Perm (Fin n), if IsDigraphHamPath D p then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_boole]
    rw [h1]
    simp_rw [hD_ind, Finset.prod_one_add, hprod_S]
    rw [Finset.sum_comm]
    have hpow : (Finset.univ : Finset (Fin (n - 1))).powerset = Finset.univ := by
      ext S; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ]
    rw [hpow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (n - 1))))]
    congr 1
    · rw [Finset.sum_boole]
      have hEq : (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
          ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
            E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)) =
          Finset.univ.filter (IsDigraphHamPath E) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_imp_iff, IsDigraphHamPath]
      rw [hEq]
    · have hcardΩ : (Ω.card : ZMod 2) = ∑ x ∈ Ω, (1 : ZMod 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcardΩ]
      have hΩ_eq : Ω = ((Finset.univ.erase (Finset.univ : Finset (Fin (n - 1)))).biUnion fun S =>
          (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
            ∀ i ∈ S, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)).image fun p => (S, p)) := by
        ext ⟨S, p⟩
        simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
          Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hSne, hE⟩
          exact ⟨S, hSne, p, hE, rfl, rfl⟩
        · rintro ⟨S', hSne, p', hE, rfl, rfl⟩
          exact ⟨hSne, hE⟩
      rw [hΩ_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_image, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
        intro p₁ _ p₂ _ h; exact (Prod.mk.inj h).right
      · intro S₁ _ S₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨p₁, _, rfl⟩ := hx1
        obtain ⟨p₂, _, heq⟩ := hx2
        exact hne (Prod.mk.inj heq).left.symm
  rw [hsum_eq]
  suffices hΩeven : Even Ω.card by
    obtain ⟨k, hk⟩ := hΩeven
    have hk2 : (Ω.card : ZMod 2) = 0 := by
      rw [hk, Nat.cast_add]
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this _
    rw [hk2, add_zero]
  by_cases hn2 : n < 2
  · have hΩempty : Ω = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ⟨S, p⟩ hx
      rw [Finset.mem_filter] at hx
      apply hx.right.left
      ext i
      have := i.isLt
      omega
    rw [hΩempty, Finset.card_empty]
    exact ⟨0, rfl⟩
  have hbreaks : ∀ S : Finset (Fin (n - 1)), S ≠ Finset.univ →
      (Finset.univ \ S).Nonempty ∧
      bergeFirstBreak n S < bergeSecondBreak n S ∧ bergeSecondBreak n S ≤ n - 1 ∧
      (∀ i : Fin (n - 1), i.val < bergeFirstBreak n S → i ∈ S) ∧
      (∀ h : bergeFirstBreak n S < n - 1, (⟨bergeFirstBreak n S, h⟩ : Fin (n - 1)) ∉ S) ∧
      (∀ i : Fin (n - 1), bergeFirstBreak n S < i.val → i.val < bergeSecondBreak n S → i ∈ S) ∧
      (∀ h : bergeSecondBreak n S < n - 1, (⟨bergeSecondBreak n S, h⟩ : Fin (n - 1)) ∉ S) := by
    intro S hSne
    have hne : (Finset.univ \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hSne (Finset.eq_univ_iff_forall.mpr fun i => hempty (Finset.mem_univ i))
    set r0 := (Finset.univ \ S).min' hne with hr0_def
    have hr_eq : bergeFirstBreak n S = r0.val := by
      simp only [bergeFirstBreak, hne, ↓reduceDIte, hr0_def]
    have hr0_notS : r0 ∉ S := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).right
    have hr0_min : ∀ i : Fin (n - 1), i.val < r0.val → i ∈ S := by
      intro i hi
      by_contra hiS
      have hle := Finset.min'_le _ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩)
      have hval : r0.val ≤ i.val := hle
      omega
    refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [bergeSecondBreak, hne, ↓reduceDIte, hr_eq]
      split_ifs with h2
      · have hmem := Finset.min'_mem _ h2
        rw [Finset.mem_erase] at hmem
        have hle : r0 ≤ ((Finset.univ \ S).erase r0).min' h2 :=
          Finset.min'_le _ _ hmem.right
        have hne' : ((Finset.univ \ S).erase r0).min' h2 ≠ r0 := hmem.left
        have hval_le : r0.val ≤ (((Finset.univ \ S).erase r0).min' h2).val := hle
        have hval_ne : (((Finset.univ \ S).erase r0).min' h2).val ≠ r0.val :=
          fun heq => hne' (Fin.ext heq)
        change r0.val < (((Finset.univ \ S).erase r0).min' h2).val
        omega
      · exact r0.isLt
    · simp only [bergeSecondBreak, hne, ↓reduceDIte]
      split_ifs with h2
      · exact le_of_lt (((Finset.univ \ S).erase r0).min' h2).isLt
      · exact le_rfl
    · intro i hi; rw [hr_eq] at hi; exact hr0_min i hi
    · intro h
      have : (⟨bergeFirstBreak n S, h⟩ : Fin (n - 1)) = r0 := Fin.ext hr_eq
      rw [this]; exact hr0_notS
    · intro i hi1 hi2
      rw [hr_eq] at hi1
      simp only [bergeSecondBreak, hne, ↓reduceDIte] at hi2
      by_contra hiS
      have hi_er : i ∈ (Finset.univ \ S).erase r0 :=
        Finset.mem_erase.mpr ⟨fun h => by rw [h] at hi1; omega,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
      have h2 : ((Finset.univ \ S).erase r0).Nonempty := ⟨i, hi_er⟩
      have hi2' : i.val < (((Finset.univ \ S).erase r0).min' h2).val := by
        simpa only [← hr0_def, h2, ↓reduceDIte] using hi2
      have hle : (((Finset.univ \ S).erase r0).min' h2).val ≤ i.val := Finset.min'_le _ i hi_er
      omega
    · intro h
      simp only [bergeSecondBreak, hne, ↓reduceDIte] at h ⊢
      split_ifs at h with h2
      · have hmem := Finset.mem_erase.mp (Finset.min'_mem _ h2)
        have hnotS := (Finset.mem_sdiff.mp hmem.right).right
        have heq : (⟨if h2 : ((Finset.univ \ S).erase r0).Nonempty then
            (((Finset.univ \ S).erase r0).min' h2).val else n - 1, by
            split_ifs with h2'
            · exact (((Finset.univ \ S).erase r0).min' h2').isLt
            · omega⟩ : Fin (n - 1)) =
            ((Finset.univ \ S).erase r0).min' h2 := by
          ext; dsimp only; split_ifs with h2'
          · rfl
          · exact False.elim (h2' h2)
        rw [heq]; exact hnotS
      · omega
  have hS'_breaks : ∀ S : Finset (Fin (n - 1)), S ≠ Finset.univ →
      let r := bergeFirstBreak n S
      let s := bergeSecondBreak n S
      let b := s - r
      let S' : Finset (Fin (n - 1)) :=
        Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
      S' ≠ Finset.univ ∧ bergeFirstBreak n S' = b - 1 ∧ bergeSecondBreak n S' = s := by
    intro S hSne
    obtain ⟨hne, hrs, hsn, hlt_r, hr_not, hbtwn, hs_not⟩ := hbreaks S hSne
    dsimp only
    set r := bergeFirstBreak n S
    set s := bergeSecondBreak n S
    set b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
    have hb1_lt : b - 1 < n - 1 := by omega
    have hb1_notS' : (⟨b - 1, hb1_lt⟩ : Fin (n - 1)) ∉ S' := by
      intro hmem; rw [Finset.mem_filter] at hmem; exact hmem.right.left rfl
    have hS'ne : S' ≠ Finset.univ := fun heq => hb1_notS' (heq ▸ Finset.mem_univ _)
    have hne' : (Finset.univ \ S').Nonempty :=
      ⟨⟨b - 1, hb1_lt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb1_notS'⟩⟩
    have hr' : bergeFirstBreak n S' = b - 1 := by
      simp only [bergeFirstBreak, hne', ↓reduceDIte]
      have hle : ((Finset.univ \ S').min' hne').val ≤ b - 1 :=
        Finset.min'_le (Finset.univ \ S') ⟨b - 1, hb1_lt⟩
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb1_notS'⟩)
      have hge : b - 1 ≤ ((Finset.univ \ S').min' hne').val := by
        by_contra hlt
        have hmem := Finset.min'_mem _ hne'
        rw [Finset.mem_sdiff] at hmem
        exact hmem.right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Or.inl (by omega)⟩)
      omega
    have hs' : bergeSecondBreak n S' = s := by
      simp only [bergeSecondBreak, hne', ↓reduceDIte]
      have hmin_eq : (Finset.univ \ S').min' hne' = ⟨b - 1, hb1_lt⟩ := by
        ext; dsimp only; rw [← hr']; simp only [bergeFirstBreak, hne', ↓reduceDIte]
      by_cases hslt : s < n - 1
      · have hs_notS' : (⟨s, hslt⟩ : Fin (n - 1)) ∉ S' := by
          intro hmem
          rw [Finset.mem_filter] at hmem
          rcases hmem.right.right with hlt' | hS'
          · dsimp only at hlt'; omega
          · exact hs_not hslt hS'
        have hs_in : (⟨s, hslt⟩ : Fin (n - 1)) ∈ (Finset.univ \ S').erase
            ((Finset.univ \ S').min' hne') := by
          rw [Finset.mem_erase, hmin_eq]
          refine ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs_notS'⟩⟩
        have h2 : ((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).Nonempty :=
          ⟨⟨s, hslt⟩, hs_in⟩
        simp only [h2, ↓reduceDIte]
        have hle : (((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).min' h2).val ≤ s :=
          Finset.min'_le ((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')) ⟨s, hslt⟩ hs_in
        have hge : s ≤ (((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).min' h2).val := by
          by_contra hlt
          have hmem := Finset.min'_mem _ h2
          rw [Finset.mem_erase, Finset.mem_sdiff] at hmem
          have hne_b : (((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).min' h2).val ≠
              b - 1 := fun heq =>
            hmem.left (Fin.ext (heq.trans (congrArg Fin.val hmin_eq).symm))
          exact hmem.right.right (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hne_b, Or.inl (by omega)⟩)
        omega
      · have hs_eq : s = n - 1 := by omega
        have hnot2 : ¬ ((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).Nonempty := by
          rintro ⟨i, hi⟩
          rw [Finset.mem_erase, hmin_eq, Finset.mem_sdiff] at hi
          have hne_b : i.val ≠ b - 1 := fun heq => hi.left (Fin.ext heq)
          exact hi.right.right (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hne_b, Or.inl (by have := i.isLt; omega)⟩)
        simp only [hnot2, ↓reduceDIte]
        exact hs_eq.symm
    exact ⟨hS'ne, hr', hs'⟩
  have hphi_eq : ∀ S : Finset (Fin (n - 1)), ∀ p : Equiv.Perm (Fin n), S ≠ Finset.univ →
      let r := bergeFirstBreak n S
      let s := bergeSecondBreak n S
      let a := r + 1
      let b := s - r
      let S' : Finset (Fin (n - 1)) :=
        Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
      ∀ hab : a + b ≤ n, bergePhi n (S, p) = (S', (bergeBlockSwap n a b hab).trans p) := by
    intro S p hSne
    obtain ⟨_, hrs, hsn, _, _, _, _⟩ := hbreaks S hSne
    dsimp only
    intro hab
    unfold bergePhi
    dsimp only
    split_ifs with hcond'
    · rfl
    · exact False.elim (hcond' ⟨hrs, hsn⟩)
  refine even_card_of_involutive_ne Ω (bergePhi n) ?_ ?_ ?_
  · intro ⟨S, p⟩ hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hSne, hpE⟩ := hx.right
    obtain ⟨_, hrs, hsn, hlt_r, _, hbtwn, hs_not⟩ := hbreaks S hSne
    set r := bergeFirstBreak n S with hr_def
    set s := bergeSecondBreak n S with hs_def
    set a := r + 1 with ha_def
    set b := s - r with hb_def
    rw [hphi_eq S p hSne (by omega)]
    rw [Finset.mem_filter]
    have ⟨hS'ne, _, _⟩ := hS'_breaks S hSne
    refine ⟨Finset.mem_univ _, hS'ne, fun i hi => ?_⟩
    rw [Finset.mem_filter] at hi
    obtain ⟨hne_b, hior⟩ := hi.right
    have hilt := i.isLt
    simp only [Equiv.trans_apply, bergeBlockSwap, Equiv.coe_fn_mk,
      ← hr_def, ← hs_def, ← ha_def, ← hb_def]
    by_cases h1 : i.val < b - 1
    · have h1a : i.val < b := by omega
      have h1b : i.val + 1 < b := by omega
      simp only [h1a, h1b, ↓reduceDIte]
      have hia_in : (⟨i.val + a, by omega⟩ : Fin (n - 1)) ∈ S :=
        hbtwn ⟨i.val + a, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hE := hpE ⟨i.val + a, by omega⟩ hia_in
      convert hE using 2; ext; dsimp only; omega
    · by_cases h2 : i.val < s
      · have h2a : ¬ (i.val < b) := by omega
        have h2b : i.val < a + b := by omega
        have h2c : ¬ (i.val + 1 < b) := by omega
        have h2d : i.val + 1 < a + b := by omega
        simp only [h2a, h2b, h2c, h2d, ↓reduceDIte]
        have hib_in : (⟨i.val - b, by omega⟩ : Fin (n - 1)) ∈ S :=
          hlt_r ⟨i.val - b, by omega⟩ (by dsimp only; omega)
        have hE := hpE ⟨i.val - b, by omega⟩ hib_in
        convert hE using 2; ext; dsimp only; omega
      · have hiS : i ∈ S := hior.resolve_left h2
        have hne_s : i.val ≠ s := fun heq => hs_not (by omega) (by
          have : (⟨s, by omega⟩ : Fin (n - 1)) = i := Fin.ext heq.symm
          rw [this]; exact hiS)
        have h3a : ¬ (i.val < b) := by omega
        have h3b : ¬ (i.val < a + b) := by omega
        have h3c : ¬ (i.val + 1 < b) := by omega
        have h3d : ¬ (i.val + 1 < a + b) := by omega
        simp only [h3a, h3b, h3c, h3d, ↓reduceDIte]
        exact hpE i hiS
  · intro ⟨S, p⟩ hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hSne, _⟩ := hx.right
    obtain ⟨_, hrs, hsn, hlt_r, hr_not, hbtwn, _⟩ := hbreaks S hSne
    set r := bergeFirstBreak n S
    set s := bergeSecondBreak n S
    set a := r + 1
    set b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
    have ⟨hS'ne, hr', hs'⟩ := hS'_breaks S hSne
    have ha' : bergeFirstBreak n S' + 1 = b := by rw [hr']; omega
    have hb' : bergeSecondBreak n S' - bergeFirstBreak n S' = a := by rw [hr', hs']; omega
    rw [hphi_eq S p hSne (by omega)]
    rw [hphi_eq S' ((bergeBlockSwap n a b (by omega)).trans p) hS'ne (by omega)]
    ext1
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs'' : bergeSecondBreak n S' = s := hs'
      have hb'' : bergeSecondBreak n S' - bergeFirstBreak n S' - 1 = r := by omega
      rw [hb'', hs'']
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hner, hlt | ⟨_, hlt' | hiS⟩⟩
        · by_cases hi_r : i.val < r
          · exact hlt_r i hi_r
          · exact hbtwn i (by omega) hlt
        · by_cases hi_r : i.val < r
          · exact hlt_r i hi_r
          · exact hbtwn i (by omega) hlt'
        · exact hiS
      · intro hiS
        have hner : i.val ≠ r := fun heq => hr_not (by omega) (by
          have : (⟨r, by omega⟩ : Fin (n - 1)) = i := Fin.ext heq.symm
          rw [this]; exact hiS)
        by_cases hilt : i.val < s
        · exact ⟨hner, Or.inl hilt⟩
        · exact ⟨hner, Or.inr ⟨by omega, Or.inr hiS⟩⟩
    · ext j
      simp only [Equiv.trans_apply]
      congr 1
      have hswap : bergeBlockSwap n (bergeFirstBreak n S' + 1)
          (bergeSecondBreak n S' - bergeFirstBreak n S') (by omega) j =
          (bergeBlockSwap n a b (by omega)).symm j := by
        simp only [bergeBlockSwap, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ha', hb']
        have hcomm : b + a = a + b := Nat.add_comm b a
        simp only [hcomm]
      rw [hswap, Equiv.apply_symm_apply]
  · intro ⟨S, p⟩ hx heq
    rw [Finset.mem_filter] at hx
    obtain ⟨hSne, _⟩ := hx.right
    obtain ⟨_, hrs, hsn, _, _, _, _⟩ := hbreaks S hSne
    rw [hphi_eq S p hSne (by omega)] at heq
    have hpEq := (Prod.mk.inj heq).right
    have h0 := Equiv.congr_fun hpEq ⟨0, by omega⟩
    simp only [Equiv.trans_apply, bergeBlockSwap, Equiv.coe_fn_mk] at h0
    have hbpos : 0 < bergeSecondBreak n S - bergeFirstBreak n S := by omega
    simp only [hbpos, ↓reduceDIte] at h0
    have hinj := congrArg Fin.val (p.injective h0)
    dsimp only at hinj
    omega

private lemma tour_flip_parity {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T)
    {a b : Fin n} (hab : T a b) :
    let T' : Fin n → Fin n → Prop := fun u v =>
      if u = a ∧ v = b then False else if u = b ∧ v = a then True else T u v
    (Finset.univ.filter (IsDigraphHamPath T)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath T')).card % 2 := by
  intro T'
  have hne : a ≠ b := fun h => hT.irrefl a (h ▸ hab)
  have hnotba : ¬ T b a := (hT.complete a b hne).mp hab
  let D : Fin n → Fin n → Prop := fun u v => T u v ∧ ¬ (u = a ∧ v = b)
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  let revP : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
      invFun := fun i => ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i => by ext; dsimp only; omega
      right_inv := fun i => by ext; dsimp only; omega }
  have hrev_invol : ∀ p : Equiv.Perm (Fin n), revP.trans (revP.trans p) = p := fun p => by
    ext i
    simp only [Equiv.trans_apply, revP, Equiv.coe_fn_mk]
    apply congrArg (fun x => (p x).val)
    apply Fin.ext
    dsimp only
    have := i.isLt; omega
  have hrev_inj : Function.Injective (fun p : Equiv.Perm (Fin n) => revP.trans p) :=
    fun p₁ p₂ h => by
      have h' := congrArg (fun q => revP.trans q) h
      rwa [hrev_invol, hrev_invol] at h'
  let usesArc (x y : Fin n) (p : Equiv.Perm (Fin n)) : Prop :=
    ∃ i : Fin (n - 1), p ⟨i.val, by omega⟩ = x ∧ p ⟨i.val + 1, by omega⟩ = y
  have : DecidablePred (usesArc a b) := fun _ => inferInstanceAs (Decidable (∃ _, _))
  have : DecidablePred (usesArc b a) := fun _ => inferInstanceAs (Decidable (∃ _, _))
  let HE := Finset.univ.filter (IsDigraphHamPath E)
  let HE0 := HE.filter fun p => ¬ usesArc a b p ∧ ¬ usesArc b a p
  let HEab := HE.filter (usesArc a b)
  let HEba := HE.filter (usesArc b a)
  have hnot_both : ∀ p : Equiv.Perm (Fin n), ¬ (usesArc a b p ∧ usesArc b a p) := by
    rintro p ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩
    have h1 := congrArg Fin.val (p.injective (hi1.trans hj2.symm))
    have h2 := congrArg Fin.val (p.injective (hi2.trans hj1.symm))
    dsimp only at h1 h2; omega
  have hHE_eq : HE = HE0 ∪ HEab ∪ HEba := by
    ext p
    simp only [Finset.mem_union, HE0, HEab, HEba, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hab' : usesArc a b p
      · exact Or.inl (Or.inr ⟨hp, hab'⟩)
      · by_cases hba' : usesArc b a p
        · exact Or.inr ⟨hp, hba'⟩
        · exact Or.inl (Or.inl ⟨hp, hab', hba'⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint HE0 HEab := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_filter] at h1 h2; exact h1.right.left h2.right
  have hdisj2 : Disjoint (HE0 ∪ HEab) HEba := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_filter] at h2
    rw [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · rw [Finset.mem_filter] at h1; exact h1.right.right h2.right
    · rw [Finset.mem_filter] at h1; exact hnot_both p ⟨h1.right, h2.right⟩
  have hHE_card : HE.card = HE0.card + HEab.card + HEba.card := by
    rw [hHE_eq, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hE_iff : ∀ u v : Fin n, u ≠ v →
      (E u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ D v u) := by
    intro u v huv
    dsimp only [E, D]
    by_cases h1 : u = a ∧ v = b
    · constructor
      · intro _; exact Or.inl h1
      · intro _; exact ⟨huv, fun h => h.right h1⟩
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨hu, hv⟩
        subst hu; subst hv
        constructor
        · intro _; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · intro _; exact ⟨huv, fun h => hnotba h.left⟩
      · have h3 : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have hcomp := hT.complete u v huv
        constructor
        · intro ⟨_, hnotD⟩
          have hnotT : ¬ T u v := fun hTuv => hnotD ⟨hTuv, h1⟩
          exact Or.inr (Or.inr ⟨by
            by_contra hnotTvu; exact hnotT (hcomp.mpr hnotTvu), h3⟩)
        · rintro (h | h | ⟨hTvu, _⟩)
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · refine ⟨huv, fun ⟨hTuv, _⟩ => (hcomp.mp hTuv) hTvu⟩
  -- Step reversal helper: i <-> n - 2 - i
  have hrev_step : ∀ (p : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      (revP.trans p) ⟨i.val, by omega⟩ = p ⟨(n - 2 - i.val) + 1, by omega⟩ ∧
      (revP.trans p) ⟨i.val + 1, by omega⟩ = p ⟨n - 2 - i.val, by omega⟩ := by
    intro p i
    have hi := i.isLt
    simp only [Equiv.trans_apply, revP, Equiv.coe_fn_mk]
    constructor <;> (congr 1; ext; dsimp only; omega)
  have hrev_E : ∀ (p : Equiv.Perm (Fin n)), IsDigraphHamPath E p → ∀ i : Fin (n - 1),
      let j : Fin (n - 1) := ⟨n - 2 - i.val, by omega⟩
      (p ⟨j.val, by omega⟩ = a ∧ p ⟨j.val + 1, by omega⟩ = b) ∨
      (p ⟨j.val, by omega⟩ = b ∧ p ⟨j.val + 1, by omega⟩ = a) ∨
      D ((revP.trans p) ⟨i.val, by omega⟩) ((revP.trans p) ⟨i.val + 1, by omega⟩) := by
    intro p hp i j
    have hEj := hp j
    have hne_p : p ⟨j.val, by omega⟩ ≠ p ⟨j.val + 1, by omega⟩ :=
      fun h => by have := congrArg Fin.val (p.injective h); dsimp only at this; omega
    rw [hE_iff _ _ hne_p] at hEj
    have hpair := hrev_step p i
    rwa [hpair.left, hpair.right]
  have hrev_uses : ∀ (p : Equiv.Perm (Fin n)) (x y : Fin n),
      usesArc x y p → usesArc y x (revP.trans p) := by
    rintro p x y ⟨j, hj1, hj2⟩
    have hjlt := j.isLt
    have hpair := hrev_step p ⟨n - 2 - j.val, by omega⟩
    refine ⟨⟨n - 2 - j.val, by omega⟩, ?_, ?_⟩
    · rw [hpair.left]; convert hj2 using 2; ext; dsimp only; omega
    · rw [hpair.right]; convert hj1 using 2; ext; dsimp only; omega
  have hT_iff : ∀ u v : Fin n, T u v ↔ (u = a ∧ v = b) ∨ D u v := by
    intro u v; dsimp only [D]
    by_cases h : u = a ∧ v = b
    · rcases h with ⟨rfl, rfl⟩; simp [hab]
    · simp [h]
  have hT'_iff : ∀ u v : Fin n, T' u v ↔ (u = b ∧ v = a) ∨ D u v := by
    intro u v; dsimp only [T', D]
    by_cases h1 : u = a ∧ v = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne]
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne.symm]
      · simp [h1, h2]
  have hE_rev : ∀ (q : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      E ((revP.trans q) ⟨i.val, by omega⟩) ((revP.trans q) ⟨i.val + 1, by omega⟩) ↔
      let j := n - 2 - i.val
      (q ⟨j + 1, by omega⟩ = a ∧ q ⟨j, by omega⟩ = b) ∨
      (q ⟨j + 1, by omega⟩ = b ∧ q ⟨j, by omega⟩ = a) ∨
      D (q ⟨j, by omega⟩) (q ⟨j + 1, by omega⟩) := by
    intro q i
    have hpair := hrev_step q i
    rw [hpair.left, hpair.right]
    have hne_q : q ⟨(n - 2 - i.val) + 1, by omega⟩ ≠ q ⟨n - 2 - i.val, by omega⟩ :=
      fun h => by have := congrArg Fin.val (q.injective h); dsimp only at this; omega
    exact hE_iff _ _ hne_q
  -- Bijection 1: HE0 ↔ HamPath(D) via revP
  have hcard0 : HE0.card = (Finset.univ.filter (IsDigraphHamPath D)).card := by
    refine Finset.card_bij (fun p _ => revP.trans p) ?_ (fun _ _ _ _ h => hrev_inj h) ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rcases hrev_E p hp.left.right i with ⟨ha, hb⟩ | ⟨hb, ha⟩ | hD
      · exact False.elim (hp.right.left ⟨⟨n - 2 - i.val, by omega⟩, ha, hb⟩)
      · exact False.elim (hp.right.right ⟨⟨n - 2 - i.val, by omega⟩, hb, ha⟩)
      · exact hD
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨revP.trans q, ?_, hrev_invol q⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i => (hE_rev q i).mpr (Or.inr (Or.inr
        (hq.right ⟨n - 2 - i.val, by omega⟩)))⟩, ?_, ?_⟩
      · intro huse
        obtain ⟨j, hj1, hj2⟩ := hrev_uses _ a b huse
        rw [hrev_invol] at hj1 hj2
        have hDj := hq.right j; rw [hj1, hj2] at hDj; exact hnotba hDj.left
      · intro huse
        obtain ⟨j, hj1, hj2⟩ := hrev_uses _ b a huse
        rw [hrev_invol] at hj1 hj2
        have hDj := hq.right j; rw [hj1, hj2] at hDj; exact hDj.right ⟨rfl, rfl⟩
  -- Unified Bijections 2 & 3: HE.filter (usesArc y x) ↔ HamPath(R) \ HamPath(D) via revP
  have hcard_added : ∀ (R : Fin n → Fin n → Prop) [DecidableRel R] (x y : Fin n)
      [DecidablePred (usesArc y x)],
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (∀ u v : Fin n, R u v ↔ (u = x ∧ v = y) ∨ D u v) →
      ¬ D x y →
      (HE.filter (usesArc y x)).card =
        ((Finset.univ.filter (IsDigraphHamPath R)) \
          (Finset.univ.filter (IsDigraphHamPath D))).card := by
    intro R _ x y _ hxy hR_iff hnotD_xy
    refine Finset.card_bij (fun p _ => revP.trans p) ?_ (fun _ _ _ _ h => hrev_inj h) ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · have hpair := hrev_step p i
        rcases hrev_E p hp.left.right i with ⟨ha, hb⟩ | ⟨hb, ha⟩ | hD
        · rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · exact False.elim
              (hnot_both p ⟨⟨⟨n - 2 - i.val, by omega⟩, ha, hb⟩, hxa ▸ hyb ▸ hp.right⟩)
          · exact (hR_iff _ _).mpr
              (Or.inl ⟨(hpair.left.trans hb).trans hxb.symm, (hpair.right.trans ha).trans hya.symm⟩)
        · rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · exact (hR_iff _ _).mpr
              (Or.inl ⟨(hpair.left.trans ha).trans hxa.symm, (hpair.right.trans hb).trans hyb.symm⟩)
          · exact False.elim
              (hnot_both p ⟨hxb ▸ hya ▸ hp.right, ⟨⟨n - 2 - i.val, by omega⟩, hb, ha⟩⟩)
        · exact (hR_iff _ _).mpr (Or.inr hD)
      · rintro ⟨_, hD⟩
        obtain ⟨j, hj1, hj2⟩ := hrev_uses p y x hp.right
        have hDj := hD j; rw [hj1, hj2] at hDj; exact hnotD_xy hDj
    · intro q hq
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hq
      have hqR := hq.left.right
      have hqnotD : ¬ IsDigraphHamPath D q := fun h => hq.right ⟨Finset.mem_univ _, h⟩
      unfold IsDigraphHamPath at hqnotD
      push Not at hqnotD
      obtain ⟨j0, hj0⟩ := hqnotD
      have hj0_xy : q ⟨j0.val, by omega⟩ = x ∧ q ⟨j0.val + 1, by omega⟩ = y :=
        ((hR_iff _ _).mp (hqR j0)).resolve_right hj0
      refine ⟨revP.trans q, ?_, hrev_invol q⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i => (hE_rev q i).mpr ?_⟩, hrev_uses q x y ⟨j0, hj0_xy⟩⟩
      rcases (hR_iff _ _).mp (hqR ⟨n - 2 - i.val, by omega⟩) with ⟨hx, hy⟩ | hD
      · rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact Or.inr (Or.inl ⟨hy.trans hyb, hx.trans hxa⟩)
        · exact Or.inl ⟨hy.trans hya, hx.trans hxb⟩
      · exact Or.inr (Or.inr hD)
  have hcard_ba : HEba.card =
      ((Finset.univ.filter (IsDigraphHamPath T)) \
        (Finset.univ.filter (IsDigraphHamPath D))).card :=
    hcard_added T a b (Or.inl ⟨rfl, rfl⟩) hT_iff (fun h => h.right ⟨rfl, rfl⟩)
  have hcard_ab : HEab.card =
      ((Finset.univ.filter (IsDigraphHamPath T')) \
        (Finset.univ.filter (IsDigraphHamPath D))).card :=
    hcard_added T' b a (Or.inr ⟨rfl, rfl⟩) hT'_iff (fun h => hnotba h.left)
  have hsubT :
      Finset.univ.filter (IsDigraphHamPath D) ⊆ Finset.univ.filter (IsDigraphHamPath T) :=
    fun _ hp => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i => (hT_iff _ _).mpr (Or.inr ((Finset.mem_filter.mp hp).right i))⟩
  have hsubT' : Finset.univ.filter (IsDigraphHamPath D) ⊆
      Finset.univ.filter (IsDigraphHamPath T') :=
    fun _ hp => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i => (hT'_iff _ _).mpr (Or.inr ((Finset.mem_filter.mp hp).right i))⟩
  have hsT := Finset.card_sdiff_add_card_eq_card hsubT
  have hsT' := Finset.card_sdiff_add_card_eq_card hsubT'
  have hberge := digraph_hamPath_card_mod_two_eq_compl D
  change (Finset.univ.filter (IsDigraphHamPath D)).card % 2 = HE.card % 2 at hberge
  rw [hHE_card, hcard0, hcard_ab, hcard_ba] at hberge
  omega

/-- **Rédei's odd-Hamiltonian-path theorem on `Fin n`** (Rédei 1934; exact locators not verified
offline): every tournament on `Fin n` (`1 ≤ n`) has an odd number of directed Hamiltonian paths. -/
theorem redei_odd_tournament_hamPaths_fin {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T) :
    Odd (Finset.univ.filter (IsDigraphHamPath T)).card := by
  -- Strong induction on the number of backward arcs (i < j with T j i)
  suffices h : ∀ m : ℕ, ∀ (T : Fin n → Fin n → Prop) [DecidableRel T], IsTournament T →
      ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T x.snd x.fst).card = m →
      Odd (Finset.univ.filter (IsDigraphHamPath T)).card from
    h _ T hT rfl
  intro m
  induction m with
  | zero =>
    intro T _ hT hzero
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
    have htrans : ∀ i j : Fin n, i < j → T i j := by
      intro i j hij
      have hnot : ¬ (i < j ∧ T j i) := fun hpair =>
        hzero (i, j) (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hpair⟩)
      have hnotji : ¬ T j i := fun h => hnot ⟨hij, h⟩
      exact (hT.complete i j (ne_of_lt hij)).mpr hnotji
    have hlt_of_T : ∀ u v : Fin n, T u v → u < v := by
      intro u v huv
      by_contra hge
      have hle : v ≤ u := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hT.irrefl v huv
      · exact ((hT.complete v u (ne_of_lt hlt)).mp (htrans v u hlt)) huv
    have hfilter_eq : Finset.univ.filter (IsDigraphHamPath T) = {1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        have hstep : ∀ i : Fin (n - 1), (p ⟨i.val, by omega⟩).val < (p ⟨i.val + 1, by omega⟩).val :=
          fun i => hlt_of_T _ _ (hp i)
        have hge : ∀ k (hk : k < n), k ≤ (p ⟨k, hk⟩).val := by
          intro k
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := hstep ⟨k, by omega⟩
            dsimp only at h2
            omega
        have hle : ∀ d (hd : d < n), (p ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d := by
          intro d
          induction d with
          | zero => intro _; have := (p ⟨n - 1 - 0, by omega⟩).isLt; omega
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := hstep ⟨n - 1 - (d + 1), by omega⟩
            dsimp only at h2
            have hidx : (⟨n - 1 - (d + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at h2
            omega
        ext i
        simp only [Equiv.Perm.one_apply]
        have h1 := hge i.val i.isLt
        have h2 := hle (n - 1 - i.val) (by omega)
        have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
          ext; dsimp only; omega
        rw [hidx] at h2
        have h1' : i.val ≤ (p i).val := h1
        omega
      · rintro rfl i
        exact htrans ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by
          change i.val < i.val + 1; omega)
    rw [hfilter_eq, Finset.card_singleton]
    exact odd_one
  | succ m ih =>
    intro T _ hT hcard
    have hne : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T x.snd x.fst).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨i0, j0⟩, hij0⟩ := hne
    rw [Finset.mem_filter] at hij0
    obtain ⟨hij_lt, hTji⟩ := hij0.right
    let T' : Fin n → Fin n → Prop := fun u v =>
      if u = j0 ∧ v = i0 then False else if u = i0 ∧ v = j0 then True else T u v
    have hT' : IsTournament T' := by
      refine ⟨fun v => ?_, fun u v huv => ?_⟩
      · dsimp only [T']
        have h1 : ¬ (v = j0 ∧ v = i0) := fun h => ne_of_lt hij_lt (h.right.symm.trans h.left)
        have h2 : ¬ (v = i0 ∧ v = j0) := fun h => ne_of_lt hij_lt (h.left.symm.trans h.right)
        simp only [h1, h2, ite_false]
        exact hT.irrefl v
      · dsimp only [T']
        by_cases h1 : u = j0 ∧ v = i0
        · rcases h1 with ⟨hu, hv⟩; rw [hu, hv]
          have h2 : ¬ (i0 = j0 ∧ j0 = i0) := fun h => ne_of_lt hij_lt h.left
          simp only [h2, and_self, ite_true, ite_false, not_true_eq_false]
        · by_cases h2 : u = i0 ∧ v = j0
          · rcases h2 with ⟨hu, hv⟩; rw [hu, hv]
            have h3 : ¬ (i0 = j0 ∧ j0 = i0) := fun h => ne_of_lt hij_lt h.left
            simp only [h3, and_self, ite_true, ite_false, not_false_eq_true]
          · have h3 : ¬ (v = j0 ∧ u = i0) := fun h => h2 ⟨h.right, h.left⟩
            have h4 : ¬ (v = i0 ∧ u = j0) := fun h => h1 ⟨h.right, h.left⟩
            simp only [h1, h2, h3, h4, ite_false]
            exact hT.complete u v huv
    have hinv_eq : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst) =
        ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
          x.fst < x.snd ∧ T x.snd x.fst).erase (i0, j0) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        Finset.mem_erase, ne_eq, Prod.mk.injEq, T']
      by_cases huv : u = i0 ∧ v = j0
      · rcases huv with ⟨hu, hv⟩; rw [hu, hv]
        simp only [and_self, not_true_eq_false, false_and, ite_true, and_false]
      · have hnot1 : ¬ (v = j0 ∧ u = i0) := fun h => huv ⟨h.right, h.left⟩
        constructor
        · rintro ⟨hlt, hT'vu⟩
          have hnot2' : ¬ (v = i0 ∧ u = j0) := fun ⟨hv, hu⟩ => by
            rw [hv, hu] at hlt; exact lt_asymm hij_lt hlt
          simp only [hnot1, hnot2', ite_false] at hT'vu
          exact ⟨huv, hlt, hT'vu⟩
        · rintro ⟨_, hlt, hTvu⟩
          have hnot2' : ¬ (v = i0 ∧ u = j0) := fun ⟨hv, hu⟩ => by
            rw [hv, hu] at hlt; exact lt_asymm hij_lt hlt
          simp only [hnot1, hnot2', ite_false]
          exact ⟨hlt, hTvu⟩
    have hcard' : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst).card = m := by
      rw [hinv_eq]
      have hmem0 : (i0, j0) ∈ (Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
          x.fst < x.snd ∧ T x.snd x.fst :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij_lt, hTji⟩
      have h1 := Finset.card_erase_add_one hmem0
      omega
    have hodd' := ih T' hT' hcard'
    have hpar := tour_flip_parity hn T hT hTji
    dsimp only at hpar
    have hodd_T' : (Finset.univ.filter (IsDigraphHamPath T')).card % 2 = 1 :=
      Nat.odd_iff.mp hodd'
    rw [Nat.odd_iff]
    exact hpar.trans hodd_T'

/-- **Rédei's odd-Hamiltonian-path theorem on arbitrary finite types** (Rédei 1934; exact locators
not verified offline): every tournament on a nonempty finite type has a directed Hamiltonian path,
and under every enumeration `e : Fin (Fintype.card V) ≃ V` the number of directed Hamiltonian
paths is odd. -/
theorem redei_exists_and_odd_tournament_hamPaths {V : Type u} [Fintype V]
    [Nonempty V] (T : V → V → Prop) [DecidableRel T] (hT : IsTournament T) :
    (∃ l : List V, l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain T) ∧
      ∀ e : Fin (Fintype.card V) ≃ V,
        Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ‹Nonempty V›
  have hodd : ∀ e : Fin (Fintype.card V) ≃ V,
      Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card := by
    intro e
    have hTe : IsTournament (fun i j => T (e i) (e j)) :=
      ⟨fun i => hT.irrefl (e i),
        fun i j hij => hT.complete (e i) (e j) (fun h => hij (e.injective h))⟩
    exact redei_odd_tournament_hamPaths_fin hn (fun i j => T (e i) (e j)) hTe
  refine ⟨?_, hodd⟩
  let e' : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have ho := hodd e'
  have hpos : 0 < (Finset.univ.filter (IsDigraphHamPath fun i j => T (e' i) (e' j))).card := by
    obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  let l : List V := (List.finRange (Fintype.card V)).map fun i => e' (p i)
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    simp only [l, List.length_map, List.length_finRange] at ha hb
    dsimp only at hab
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hab
    have heq := congrArg Fin.val (p.injective (e'.injective hab))
    dsimp only at heq
    exact Fin.ext heq
  · simp only [l, List.length_map, List.length_finRange]
  · refine list_isChain_of_getElem fun i hi => ?_
    simp only [l, List.length_map, List.length_finRange] at hi
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact hp.right ⟨i, by omega⟩

/-- Strong connectivity of a directed relation `T`: every vertex reaches every vertex. -/
@[expose] def IsStronglyConnDigraph {V : Type u} (T : V → V → Prop) : Prop :=
  ∀ u v : V, Relation.ReflTransGen T u v

/-- Existence of a nonempty simple directed cycle of length `ℓ` in `T`. -/
@[expose] def HasDirCycleOfLength {V : Type u} (T : V → V → Prop) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), l ≠ [] ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

/-- Existence of a simple directed cycle of length `ℓ` passing through vertex `v` in `T`. -/
@[expose] def HasDirCycleThrough {V : Type u} (T : V → V → Prop) (v : V) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), v ∈ l ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

private lemma exists_arc_out_of_subset {V : Type u} (T : V → V → Prop)
    (hconn : IsStronglyConnDigraph T) {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v, v ∉ S ∧ T u v := by
  have hreach := hconn a b
  induction hreach with
  | refl => exact False.elim (hb ha)
  | @tail y z _ hyz ih =>
    by_cases hy : y ∈ S
    · exact ⟨y, hy, z, hb, hyz⟩
    · exact ih hy

/-- **Camion's theorem and Moon's vertex-pancyclicity theorem** (Camion 1959; Moon 1966,
Theorem 1; exact locators not verified offline): a finite tournament on at least `3` vertices is
strongly connected iff it has a directed Hamiltonian cycle, and in that case every vertex `v`
belongs to a simple directed cycle of every length `3 ≤ ℓ ≤ Fintype.card V`. -/
theorem camion_and_moon_tournament_iff {V : Type u} [Fintype V]
    (T : V → V → Prop) (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V) :
    (IsStronglyConnDigraph T ↔ HasDirCycleOfLength T (Fintype.card V)) ∧
      (IsStronglyConnDigraph T →
        ∀ (v : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V → HasDirCycleThrough T v ℓ) := by
  classical
  have hmoon : IsStronglyConnDigraph T →
      ∀ (v0 : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V → HasDirCycleThrough T v0 ℓ := by
    intro hconn v0 ℓ h3 hle
    -- Induct on d := ℓ - 3 while keeping `v0` fixed at index `0` of the cycle
    suffices h : ∀ d : ℕ, d + 3 ≤ Fintype.card V →
        ∃ (l : List V) (hlen : l.length = d + 3),
          l[0]'(by omega) = v0 ∧ l.Nodup ∧
            ∀ i : Fin (d + 3), T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
              (l[(i.val + 1) % (d + 3)]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)) by
      obtain ⟨l, hlen, hl0, hnd, hadj⟩ := h (ℓ - 3) (by omega)
      have heq : ℓ - 3 + 3 = ℓ := by omega
      rw [← heq]
      exact ⟨l, hlen, hl0 ▸ List.getElem_mem (by omega), hnd, hadj⟩
    intro d
    induction d with
    | zero =>
      intro _
      -- Pick another vertex w0 ≠ v0
      have hw_ex : ∃ w0 : V, w0 ≠ v0 := by
        have hpos : 0 < ((Finset.univ : Finset V).erase v0).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]; omega
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hpos
        exact ⟨w0, (Finset.mem_erase.mp hw0).left⟩
      obtain ⟨w0, hw0⟩ := hw_ex
      obtain ⟨u1, hu1, x0, hx0, hux0⟩ :=
        exists_arc_out_of_subset T hconn (S := {v0}) (Set.mem_singleton v0) hw0
      rw [Set.mem_singleton_iff] at hu1
      rw [hu1] at hux0
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        exists_arc_out_of_subset T hconn (S := {z : V | T v0 z}) hux0 (hT.irrefl v0)
      have hyne : y ≠ v0 := fun heq => by
        rw [heq] at hxy
        exact ((hT.complete v0 x (fun h => hT.irrefl v0 (h ▸ hx))).mp hx) hxy
      have hyv0 : T y v0 := (hT.complete y v0 hyne).mpr hy
      have hxv0 : x ≠ v0 := fun h => hT.irrefl v0 (h ▸ hx)
      have hxyne : x ≠ y := fun h => hT.irrefl x (h ▸ hxy)
      refine ⟨[v0, x, y], rfl, rfl, ?_, fun i => ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hxv0.symm, hyne.symm⟩, hxyne⟩
      · fin_cases i
        · exact hx
        · exact hxy
        · exact hyv0
    | succ d ih =>
      intro hle
      obtain ⟨C, hClen, hC0v, hCnd, hCadj⟩ := ih (by omega)
      set m := d + 3 with hm
      have h3m : 3 ≤ m := by omega
      have hCadj_wrap : T (C[m - 1]'(by omega)) (C[0]'(by omega)) := by
        have h := hCadj ⟨m - 1, by omega⟩
        have hmodm : (m - 1 + 1) % m = 0 := by
          have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        simpa only [← hm, hmodm] using h
      have hCadj_step : ∀ j (hj : j + 1 < m), T (C[j]'(by omega)) (C[j + 1]'(by omega)) := by
        intro j hj
        have h := hCadj ⟨j, by omega⟩
        have hmodm : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj
        simpa only [← hm, hmodm] using h
      have hC'_tail_adj : ∀ (C' : List V) (hC'len : C'.length = m + 1) (t0 : ℕ),
          1 ≤ t0 →
          C'[0]'(by omega) = C[0]'(by omega) →
          (∀ t (ht1 : t0 ≤ t) (ht2 : t < m + 1), C'[t]'(by omega) = C[t - 1]'(by omega)) →
          ∀ i : Fin (m + 1), t0 ≤ i.val →
            T (C'[i.val]'(by omega))
              (C'[(i.val + 1) % (m + 1)]'(by
                have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega)) := by
        intro C' hC'len t0 ht0 hC'0_eq hshift i hi0
        have hilt := i.isLt
        by_cases hlast : i.val = m
        · have hmod : (i.val + 1) % (m + 1) = 0 := by
            have : i.val + 1 = m + 1 := by omega
            rw [this, Nat.mod_self]
          have g1 : C'[i.val]'(by omega) = C[m - 1]'(by omega) := by
            rw [hshift i.val hi0 hilt]; congr 1; omega
          have g2 : C'[(i.val + 1) % (m + 1)]'(by
              have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega) =
              C[0]'(by omega) := by
            simpa only [hmod] using hC'0_eq
          rw [g1, g2]; exact hCadj_wrap
        · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have g1 : C'[i.val]'(by omega) = C[i.val - 1]'(by omega) := hshift i.val hi0 hilt
          have g2 : C'[(i.val + 1) % (m + 1)]'(by
              have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega) =
              C[i.val]'(by omega) := by
            simp only [hmod]
            exact hshift (i.val + 1) (by omega) (by omega)
          rw [g1, g2]
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using
            hCadj_step (i.val - 1) (by omega)
      -- Some vertex lies outside C
      have hex_out : ∃ x : V, x ∉ C := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ C.toFinset := fun x _ =>
          List.mem_toFinset.mpr (hall x)
        have hle' := Finset.card_le_card hsub
        rw [Finset.card_univ, List.toFinset_card_of_nodup hCnd, hClen] at hle'
        omega
      -- Helper: build cycle from C with one vertex x inserted after index k
      by_cases hmixed : ∃ x : V, x ∉ C ∧
          (∃ i : Fin m, T (C[i.val]'(by omega)) x) ∧
          (∃ j : Fin m, T x (C[j.val]'(by omega)))
      · obtain ⟨x, hxC, ⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hmixed
        -- Find k : Fin m with T C[k] x and T x C[(k+1)%m]
        have hex_k : ∃ k : Fin m,
            T (C[k.val]'(by omega)) x ∧
            T x (C[(k.val + 1) % m]'(by
              have := Nat.mod_lt (k.val + 1) (by omega : 0 < m); omega)) := by
          by_contra hnone
          push Not at hnone
          have hall : ∀ t : ℕ, T (C[(i0.val + t) % m]'(by
              have := Nat.mod_lt (i0.val + t) (by omega : 0 < m); omega)) x := by
            intro t
            induction t with
            | zero =>
              have hmod : (i0.val + 0) % m = i0.val := by
                rw [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt]
              convert hi0 using 2
            | succ t iht =>
              have hnot := hnone ⟨(i0.val + t) % m, Nat.mod_lt _ (by omega)⟩
              have hnot_next : ¬ T x (C[((i0.val + t) % m + 1) % m]'(by
                  have := Nat.mod_lt ((i0.val + t) % m + 1) (by omega : 0 < m); omega)) :=
                fun h => hnot iht h
              have hne_cx : C[((i0.val + t) % m + 1) % m]'(by
                  have := Nat.mod_lt ((i0.val + t) % m + 1) (by omega : 0 < m); omega) ≠ x :=
                fun h => hxC (h ▸ List.getElem_mem _)
              have hTnext := (hT.complete _ x hne_cx).mpr hnot_next
              have hmod : (i0.val + (t + 1)) % m = ((i0.val + t) % m + 1) % m := by
                symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              convert hTnext using 2
          have hstep := hall (m - i0.val + j0.val)
          have hmod : (i0.val + (m - i0.val + j0.val)) % m = j0.val := by
            have : i0.val + (m - i0.val + j0.val) = m + j0.val := by
              have := i0.isLt; omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j0.isLt]
          have hTjx : T (C[j0.val]'(by omega)) x := by
            have heq : C[(i0.val + (m - i0.val + j0.val)) % m]'(by
                have := Nat.mod_lt (i0.val + (m - i0.val + j0.val)) (by omega : 0 < m); omega) =
                C[j0.val]'(by omega) := by congr 1
            rwa [heq] at hstep
          have hne_jx : C[j0.val]'(by omega) ≠ x := fun h => hxC (h ▸ List.getElem_mem _)
          exact ((hT.complete _ x hne_jx).mp hTjx) hj0
        obtain ⟨k, hk1, hk2⟩ := hex_k
        let C' : List V := C.take (k.val + 1) ++ x :: C.drop (k.val + 1)
        have hC'len : C'.length = m + 1 := by
          simp only [C', List.length_append, List.length_cons, List.length_take, List.length_drop,
            hClen]
          have := k.isLt; omega
        have hC'nd : C'.Nodup := by
          have hsplit : C = C.take (k.val + 1) ++ C.drop (k.val + 1) :=
            (List.take_append_drop (k.val + 1) C).symm
          have hCnd' := hCnd
          rw [hsplit, List.nodup_append] at hCnd'
          rw [List.nodup_append]
          refine ⟨hCnd'.left, List.nodup_cons.mpr ⟨fun hx => hxC (List.mem_of_mem_drop hx),
            hCnd'.right.left⟩, fun a ha b hb hab => ?_⟩
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hxC (hab ▸ List.mem_of_mem_take ha)
          · exact hCnd'.right.right a ha b hb hab
        have hC'0 : C'[0]'(by omega) = v0 := by
          simp only [C']
          rw [List.getElem_append_left (by rw [List.length_take, hClen]; omega), List.getElem_take]
          exact hC0v
        refine ⟨C', hC'len, hC'0, hC'nd, fun i => ?_⟩
        have hilt := i.isLt
        have hklt := k.isLt
        have htlen : (C.take (k.val + 1)).length = k.val + 1 := by
          rw [List.length_take, hClen]; omega
        by_cases h1 : i.val < k.val
        · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have g1 : C'[i.val]'(by omega) = C[i.val]'(by omega) := by
            simp only [C']; rw [List.getElem_append_left (by omega), List.getElem_take]
          have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = C[i.val + 1]'(by omega) := by
            simp only [C', hmod]; rw [List.getElem_append_left (by omega), List.getElem_take]
          rw [g1, g2]
          have h := hCadj ⟨i.val, by omega⟩
          dsimp only at h
          have hmodm : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simpa only [← hm, hmodm] using h
        · by_cases h2 : i.val = k.val
          · have hmod : (i.val + 1) % (m + 1) = k.val + 1 := by
              rw [h2, Nat.mod_eq_of_lt (by omega)]
            have g1 : C'[i.val]'(by omega) = C[k.val]'(by omega) := by
              simp only [C']; rw [List.getElem_append_left (by omega), List.getElem_take]
              congr 1
            have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = x := by
              simp only [C', hmod]
              rw [List.getElem_append_right (by omega)]
              have hsub : k.val + 1 - (C.take (k.val + 1)).length = 0 := by omega
              simp only [hsub, List.getElem_cons_zero]
            rw [g1, g2]; exact hk1
          · by_cases h3 : i.val = k.val + 1
            · have g1 : C'[i.val]'(by omega) = x := by
                simp only [C']; rw [List.getElem_append_right (by omega)]
                have hsub : i.val - (C.take (k.val + 1)).length = 0 := by omega
                simp only [hsub, List.getElem_cons_zero]
              by_cases hlast : k.val + 1 = m
              · have hmod : (i.val + 1) % (m + 1) = 0 := by
                  have : i.val + 1 = m + 1 := by omega
                  rw [this, Nat.mod_self]
                have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = C[0]'(by omega) := by
                  simp only [C', hmod]
                  rw [List.getElem_append_left (by omega), List.getElem_take]
                rw [g1, g2]
                have hmodm : (k.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
                simpa only [hmodm] using hk2
              · have hmod : (i.val + 1) % (m + 1) = k.val + 2 := by
                  have : i.val + 1 = k.val + 2 := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
                have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = C[k.val + 1]'(by omega) := by
                  simp only [C', hmod]
                  rw [List.getElem_append_right (by omega)]
                  have hsub : k.val + 2 - (C.take (k.val + 1)).length = 1 := by omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
                rw [g1, g2]
                have hmodm : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                simpa only [hmodm] using hk2
            · refine hC'_tail_adj C' hC'len (k.val + 2) (by omega) (hC'0.trans hC0v.symm)
                (fun t ht1 ht2 => by
                  simp only [C']; rw [List.getElem_append_right (by omega)]
                  have hsub : t - (C.take (k.val + 1)).length = (t - 1 - (k.val + 1)) + 1 := by
                    omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                  congr 1; omega)
                i (by omega)
      · -- Case 2: Every vertex outside C either beats all of C (A) or is beaten by all of C (B)
        let A : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, T x c}
        let B : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, T c x}
        have hpart : ∀ x : V, x ∉ C → x ∈ A ∨ x ∈ B := by
          intro x hxC
          by_cases hex : ∃ i : Fin m, T (C[i.val]'(by omega)) x
          · right
            refine ⟨hxC, fun c hc => ?_⟩
            obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hc
            have hnot : ¬ T x (C[j]'hjlt) := fun htx =>
              hmixed ⟨x, hxC, hex, ⟨⟨j, by omega⟩, htx⟩⟩
            have hne : C[j]'hjlt ≠ x := fun h => hxC (h ▸ List.getElem_mem hjlt)
            exact (hT.complete _ x hne).mpr hnot
          · left
            refine ⟨hxC, fun c hc => ?_⟩
            obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hc
            have hnot : ¬ T (C[j]'hjlt) x := fun h => hex ⟨⟨j, by omega⟩, h⟩
            have hne : x ≠ C[j]'hjlt := fun h => hxC (h.symm ▸ List.getElem_mem hjlt)
            exact (hT.complete x _ hne).mpr hnot
        obtain ⟨x0, hx0⟩ := hex_out
        have hC0 : C[0]'(by omega) ∈ C := List.getElem_mem (by omega)
        -- B is nonempty (an arc leaves {c | c ∈ C} toward x0)
        obtain ⟨c1, hc1, b0, hb0C, hc1b0⟩ :=
          exists_arc_out_of_subset T hconn (S := {v : V | v ∈ C}) hC0 hx0
        have hb0B : b0 ∈ B := by
          rcases hpart b0 hb0C with hA | hB
          · exfalso
            have hne : b0 ≠ c1 := fun h => hb0C (h ▸ hc1)
            exact ((hT.complete b0 c1 hne).mp (hA.right c1 hc1)) hc1b0
          · exact hB
        -- An arc leaves B toward C[0] ∉ B; its target cannot be in C (every c ∈ C beats b ∈ B).
        have hC0notB : C[0]'(by omega) ∉ B := fun h => h.left hC0
        obtain ⟨b, hbB, a, haNotB, hba⟩ :=
          exists_arc_out_of_subset T hconn (S := B) hb0B hC0notB
        have haNotC : a ∉ C := fun haC => by
          have hne : a ≠ b := fun h => hbB.left (h ▸ haC)
          exact ((hT.complete a b hne).mp (hbB.right a haC)) hba
        have haA : a ∈ A := (hpart a haNotC).resolve_right haNotB
        have hne_ba : b ≠ a := fun h => hT.irrefl b (h ▸ hba)
        -- Construct (m+1)-cycle: [C[0], b, a] ++ C.drop 2
        let C' : List V := C[0]'(by omega) :: b :: a :: C.drop 2
        have hC'len : C'.length = m + 1 := by
          simp only [C', List.length_cons, List.length_drop, hClen]; omega
        have hC'nd : C'.Nodup := by
          have hdrop_nd : (C.drop 2).Nodup := hCnd.drop
          have hc0_not_drop : C[0]'(by omega) ∉ C.drop 2 := by
            intro hmem
            obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hmem
            rw [List.getElem_drop] at hjEq
            have hinj := List.nodup_iff_injective_getElem.mp hCnd
            have heq := congrArg Fin.val (hinj
              (a₁ := ⟨2 + j, by rw [List.length_drop] at hjlt; omega⟩)
              (a₂ := ⟨0, by omega⟩) hjEq)
            dsimp only at heq; omega
          simp only [C', List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨fun h => hbB.left (h ▸ hC0), fun h => haA.left (h ▸ hC0), hc0_not_drop⟩,
            ⟨hne_ba, fun h => hbB.left (List.mem_of_mem_drop h)⟩,
            ⟨fun h => haA.left (List.mem_of_mem_drop h), hdrop_nd⟩⟩
        refine ⟨C', hC'len, hC0v, hC'nd, fun i => ?_⟩
        have hilt := i.isLt
        by_cases h0 : i.val = 0
        · have g1 : C'[i.val]'(by rw [hC'len]; omega) = C[0]'(by omega) := by
            simp only [C', h0, List.getElem_cons_zero]
          have g2 : C'[(i.val + 1) % (m + 1)]'(by
              rw [hC'len]; exact Nat.mod_lt _ (by omega)) = b := by
            have hmod : (i.val + 1) % (m + 1) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
            simp only [C', hmod, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [g1, g2]
          exact hbB.right _ hC0
        · by_cases h1 : i.val = 1
          · have g1 : C'[i.val]'(by rw [hC'len]; omega) = b := by
              simp only [C', h1, List.getElem_cons_succ, List.getElem_cons_zero]
            have g2 : C'[(i.val + 1) % (m + 1)]'(by
                rw [hC'len]; exact Nat.mod_lt _ (by omega)) = a := by
              have hmod : (i.val + 1) % (m + 1) = 2 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
              simp only [C', hmod, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [g1, g2]
            exact hba
          · by_cases h2 : i.val = 2
            · have g1 : C'[i.val]'(by rw [hC'len]; omega) = a := by
                simp only [C', h2, List.getElem_cons_succ, List.getElem_cons_zero]
              have g2 : C'[(i.val + 1) % (m + 1)]'(by rw [hC'len]; exact Nat.mod_lt _ (by omega)) =
                  C[2]'(by omega) := by
                have hmod : (i.val + 1) % (m + 1) = 3 := by
                  rw [h2]; exact Nat.mod_eq_of_lt (by omega)
                simp only [C', hmod, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
              rw [g1, g2]
              exact haA.right _ (List.getElem_mem (by rw [hClen]; omega))
            · refine hC'_tail_adj C' hC'len 3 (by omega) rfl
                (fun t ht1 ht2 => by
                  have hidx : C'[t]'(by rw [hC'len]; omega) =
                      C'[(t - 3) + 3]'(by rw [hC'len]; omega) := by congr 1; omega
                  rw [hidx]; simp only [C', List.getElem_cons_succ, List.getElem_drop]
                  congr 1; omega)
                i (by omega)
  refine ⟨⟨fun hconn => ?_, fun hham => ?_⟩, hmoon⟩
  · obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨l, hlen, hv0, hnd, hadj⟩ := hmoon hconn v0 (Fintype.card V) hcard le_rfl
    exact ⟨l, hlen, List.ne_nil_of_mem hv0, hnd, hadj⟩
  obtain ⟨l, hlen, _, hnd, hadj⟩ := hham
  have hmem : ∀ v : V, v ∈ l := by
    have htoF : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_card l.toFinset ((List.toFinset_card_of_nodup hnd).trans hlen)
    intro v
    exact List.mem_toFinset.mp (htoF ▸ Finset.mem_univ v)
  intro u v
  obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp (hmem u)
  obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp (hmem v)
  set n := Fintype.card V with hn
  have hsteps : ∀ t : ℕ, Relation.ReflTransGen T (l[i]'hilt)
      (l[(i + t) % n]'(by have := Nat.mod_lt (i + t) (by omega : 0 < n); omega)) := by
    intro t
    induction t with
    | zero =>
      have hmod : (i + 0) % n = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      have heq : l[(i + 0) % n]'(by have := Nat.mod_lt (i + 0) (by omega : 0 < n); omega) =
          l[i]'hilt := by congr 1
      rw [heq]
    | succ t iht =>
      have hstep := hadj ⟨(i + t) % n, Nat.mod_lt _ (by omega)⟩
      dsimp only at hstep
      have hmod : ((i + t) % n + 1) % n = (i + (t + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      refine iht.tail ?_
      have heq : l[(i + (t + 1)) % n]'(by
          have := Nat.mod_lt (i + (t + 1)) (by omega : 0 < n); omega) =
          l[((i + t) % n + 1) % n]'(by
            have := Nat.mod_lt ((i + t) % n + 1) (by omega : 0 < n); omega) := by
        congr 1; exact hmod.symm
      rw [heq]
      exact hstep
  have hreach := hsteps (n - i + j)
  have hmod : (i + (n - i + j)) % n = j := by
    have : i + (n - i + j) = n + j := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have heq : l[(i + (n - i + j)) % n]'(by
      have := Nat.mod_lt (i + (n - i + j)) (by omega : 0 < n); omega) = l[j]'hjlt := by
    congr 1
  rwa [heq] at hreach

/-- Out-degree score of vertex `v` in a finite directed relation `T`. -/
@[expose] def tourOutScore {V : Type u} [Fintype V] (T : V → V → Prop) [DecidableRel T]
    (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => T v w).card

/-- `tourOutScore T v` equals `Set.ncard {w : V | T v w}`. -/
theorem tourOutScore_eq_ncard {V : Type u} [Fintype V] (T : V → V → Prop) [DecidableRel T]
    (v : V) : tourOutScore T v = Set.ncard {w : V | T v w} := by
  have hcoe : ((Finset.univ.filter fun w : V => T v w : Finset V) : Set V) = {w : V | T v w} := by
    ext w
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [← hcoe, Set.ncard_coe_finset]
  rfl

private def IsBoolTournament {n : ℕ} (T : Fin n → Fin n → Bool) : Prop :=
  (∀ v : Fin n, T v v = false) ∧ ∀ u v : Fin n, u ≠ v → T u v = !T v u

private def boolTourOutScore {n : ℕ} (T : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => T i j = true)).card

private lemma bool_tour_subsum {n : ℕ} {T : Fin n → Fin n → Bool} (hT : IsBoolTournament T)
    (k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
      T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card = k * (k - 1) / 2 := by
  have h2 : 2 * ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
      T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card = k * (k - 1) := by
    let P : Finset (Fin k × Fin k) := (Finset.univ ×ˢ Finset.univ).filter fun p => p.fst ≠ p.snd
    let A : Finset (Fin k × Fin k) := P.filter fun p =>
      T ⟨p.fst.val, by omega⟩ ⟨p.snd.val, by omega⟩ = true
    let B : Finset (Fin k × Fin k) := P.filter fun p =>
      T ⟨p.fst.val, by omega⟩ ⟨p.snd.val, by omega⟩ = false
    have hA_eq : A.card = ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
        T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card := by
      have hbiU : A = Finset.univ.biUnion fun i : Fin k =>
          (Finset.univ.filter fun j : Fin k =>
            T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).image fun j => (i, j) := by
        ext ⟨i, j⟩
        simp only [A, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
          true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hTij⟩; exact ⟨i, j, hTij, rfl, rfl⟩
        · rintro ⟨i', j', hTij, rfl, rfl⟩
          refine ⟨fun heq => ?_, hTij⟩
          rw [heq, hT.left] at hTij; cases hTij
      rw [hbiU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (fun _ _ h =>
          (Prod.mk.inj h).right)
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨j₁, _, rfl⟩ := hx1
        obtain ⟨j₂, _, heq⟩ := hx2
        exact hne (Prod.mk.inj heq).left.symm
    have hAB_card : A.card = B.card := by
      refine Finset.card_bij (fun p _ => (p.snd, p.fst)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp ⊢
        have hij : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; exact hp.left.right (Fin.ext hv)
        refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Ne.symm hp.left.right⟩, ?_⟩
        have hcomp := hT.right ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hij.symm
        rw [hp.right] at hcomp; exact hcomp
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        have h1 := Prod.mk.inj h
        exact Prod.ext h1.right h1.left
      · intro ⟨i, j⟩ hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have hij : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; exact hp.left.right (Fin.ext hv.symm)
        refine ⟨(j, i), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Ne.symm hp.left.right⟩, ?_⟩
        have hcomp := hT.right ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hij
        rw [hp.right] at hcomp; exact hcomp
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rw [Finset.mem_filter] at h1 h2; rw [h1.right] at h2; cases h2.right
    have hunion : A ∪ B = P := by
      ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      cases T ⟨p.fst.val, by omega⟩ ⟨p.snd.val, by omega⟩ <;> tauto
    have hPcard : P.card = k * (k - 1) := by
      have hbiU : P = Finset.univ.biUnion fun i : Fin k =>
          (Finset.univ.erase i).image fun j => (i, j) := by
        ext ⟨i, j⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
          and_true, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · intro hne; exact ⟨i, j, hne.symm, rfl, rfl⟩
        · rintro ⟨i', j', hne, rfl, rfl⟩; exact hne.symm
      rw [hbiU, Finset.card_biUnion]
      · trans ∑ _i : Fin k, (k - 1)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).right),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, heq⟩ := hx2
        exact hne (Prod.mk.inj heq).left.symm
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, hPcard, ← hAB_card, hA_eq] at htot
    omega
  omega

private lemma landau_score_sequence_iff_bool {n : ℕ} {s : Fin n → ℕ} (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  constructor
  · rintro ⟨T, hT, hscore⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [← bool_tour_subsum hT k hk]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hscore ⟨i.val, by omega⟩]
      unfold boolTourOutScore
      refine Finset.card_le_card_of_injOn (fun j : Fin k => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro a _ b _ h
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext hv
    · have hsub := bool_tour_subsum hT n le_rfl
      rw [← hsub]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hscore i]; rfl
  · suffices h : ∀ n : ℕ, ∀ s : Fin n → ℕ, Monotone s →
        (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) →
        (∑ i : Fin n, s i = n * (n - 1) / 2) →
        ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i by
      rintro ⟨hpre, htot⟩
      exact h n s hmono hpre htot
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      by_cases hn0 : n = 0
      · subst hn0
        intro s _ _ _
        exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
      by_cases hn1 : n = 1
      · subst hn1
        intro s _ _ htot
        refine ⟨fun _ _ => false, ⟨fun _ => rfl, fun u v huv => ?_⟩, fun i => ?_⟩
        · exact False.elim (huv (Subsingleton.elim u v))
        · have hs0 : s 0 = 0 := by
            simpa only [Fin.sum_univ_one] using htot
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi, hs0]; rfl
      have hn2 : 2 ≤ n := by omega
      suffices hinner : ∀ m : ℕ, ∀ s : Fin n → ℕ, s ⟨0, by omega⟩ = m → Monotone s →
          (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) →
          (∑ i : Fin n, s i = n * (n - 1) / 2) →
          ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧
            ∀ i : Fin n, boolTourOutScore T i = s i by
        intro s hmono hpre htot
        exact hinner (s ⟨0, by omega⟩) s rfl hmono hpre htot
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro s hs0 hmono hpre htot
        by_cases htight : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            ∃ hk : k ≤ n, ∑ i : Fin k, s ⟨i.val, by omega⟩ = k * (k - 1) / 2
        · obtain ⟨k, hk1, hkn, _, heq⟩ := htight
          have hsk_ge : k ≤ s ⟨k, hkn⟩ := by
            have hkp1 := hpre (k + 1) (by omega)
            have hsplit : ∑ i : Fin (k + 1), s ⟨i.val, by omega⟩ =
                (∑ i : Fin k, s ⟨i.val, by omega⟩) + s ⟨k, hkn⟩ := by
              rw [Fin.sum_univ_castSucc]
              rfl
            rw [hsplit, heq] at hkp1
            simp only [Nat.add_sub_cancel] at hkp1
            have hdiff : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
              have h2k : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
              obtain ⟨q, hq⟩ := h2k
              have h1 : (k + 1) * k = 2 * (q + k) := by
                have : (k + 1) * k = k * (k - 1) + 2 * k := by
                  cases k with
                  | zero => omega
                  | succ k' => simp only [Nat.add_sub_cancel]; ring
                omega
              rw [h1, hq]
              omega
            omega
          let s1 : Fin k → ℕ := fun i => s ⟨i.val, by omega⟩
          let s2 : Fin (n - k) → ℕ := fun j => s ⟨k + j.val, by omega⟩ - k
          have hs1_mono : Monotone s1 := fun a b hab => hmono hab
          have hs2_mono : Monotone s2 := fun a b hab => by
            dsimp only [s2]
            have hle : s ⟨k + a.val, by omega⟩ ≤ s ⟨k + b.val, by omega⟩ :=
              hmono (by change k + a.val ≤ k + b.val; exact Nat.add_le_add_left hab k)
            omega
          have hs1_pre : ∀ r : ℕ, (hr : r ≤ k) →
              r * (r - 1) / 2 ≤ ∑ i : Fin r, s1 ⟨i.val, by omega⟩ := fun r hr =>
            hpre r (by omega)
          have hsum_shift : ∀ r : ℕ, (hr : r ≤ n - k) →
              (∑ i : Fin (k + r), s ⟨i.val, by omega⟩) =
                (∑ i : Fin k, s ⟨i.val, by omega⟩) +
                  (∑ j : Fin r, s ⟨k + j.val, by omega⟩) := by
            intro r
            induction r with
            | zero =>
              intro _
              simp only [Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty]
            | succ r ihr =>
              intro hr
              have h1 : ∑ i : Fin (k + (r + 1)), s ⟨i.val, by omega⟩ =
                  (∑ i : Fin (k + r), s ⟨i.val, by omega⟩) + s ⟨k + r, by omega⟩ := by
                have hcs := Fin.sum_univ_castSucc (fun i : Fin (k + r + 1) => s ⟨i.val, by omega⟩)
                have heq' : ∑ i : Fin (k + (r + 1)), s ⟨i.val, by omega⟩ =
                    ∑ i : Fin (k + r + 1), s ⟨i.val, by omega⟩ :=
                  Fintype.sum_equiv (finCongr (Nat.add_assoc k r 1).symm) _ _ fun _ => rfl
                rw [heq', hcs]; rfl
              have h2 : ∑ j : Fin (r + 1), s ⟨k + j.val, by omega⟩ =
                  (∑ j : Fin r, s ⟨k + j.val, by omega⟩) + s ⟨k + r, by omega⟩ := by
                rw [Fin.sum_univ_castSucc]
                rfl
              rw [h1, h2, ihr (by omega), Nat.add_assoc]
          have hs2_ge_k : ∀ j : Fin (n - k), k ≤ s ⟨k + j.val, by omega⟩ := fun j =>
            le_trans hsk_ge (hmono (by change k ≤ k + j.val; omega))
          have hs2_sum : ∀ r : ℕ, (hr : r ≤ n - k) →
              (∑ j : Fin r, s2 ⟨j.val, by omega⟩) + r * k =
                ∑ j : Fin r, s ⟨k + j.val, by omega⟩ := by
            intro r hr
            have h1 : ∑ j : Fin r, (s2 ⟨j.val, by omega⟩ + k) =
                ∑ j : Fin r, s ⟨k + j.val, by omega⟩ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hge : k ≤ s ⟨k + j.val, by omega⟩ := hs2_ge_k ⟨j.val, by omega⟩
              dsimp only [s2]; omega
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul] at h1
            exact h1
          have htri_ident : ∀ a b : ℕ,
              (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
            intro a b
            obtain ⟨qa, hqa⟩ := (Nat.even_mul_pred_self a).two_dvd
            obtain ⟨qb, hqb⟩ := (Nat.even_mul_pred_self b).two_dvd
            have hsum2 : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
              cases a with
              | zero => simp
              | succ a' =>
                cases b with
                | zero => simp
                | succ b' =>
                  simp only [Nat.add_succ_sub_one, Nat.add_zero]
                  ring
            rw [hsum2, hqa, hqb]
            omega
          have hs2_pre : ∀ r : ℕ, (hr : r ≤ n - k) →
              r * (r - 1) / 2 ≤ ∑ j : Fin r, s2 ⟨j.val, by omega⟩ := by
            intro r hr
            have h1 := hpre (k + r) (by omega)
            rw [hsum_shift r hr, heq, ← hs2_sum r hr, htri_ident k r] at h1
            have hcomm : r * k = k * r := Nat.mul_comm r k
            omega
          have hs2_tot : ∑ j : Fin (n - k), s2 j = (n - k) * (n - k - 1) / 2 := by
            have h1 := hsum_shift (n - k) le_rfl
            have hkn_eq : k + (n - k) = n := by omega
            have htot' : ∑ i : Fin (k + (n - k)), s ⟨i.val, by omega⟩ = n * (n - 1) / 2 := by
              rw [← htot]
              refine Fintype.sum_equiv (finCongr hkn_eq) _ _ fun i => rfl
            rw [htot', heq, ← hs2_sum (n - k) le_rfl] at h1
            have htri := htri_ident k (n - k)
            rw [hkn_eq] at htri
            have hcomm : (n - k) * k = k * (n - k) := Nat.mul_comm _ _
            have hs2_eq : ∑ j : Fin (n - k), s2 ⟨j.val, by omega⟩ = ∑ j : Fin (n - k), s2 j := rfl
            rw [hs2_eq] at h1
            omega
          obtain ⟨T1, hT1, hsc1⟩ := ihn k hkn s1 hs1_mono hs1_pre heq
          obtain ⟨T2, hT2, hsc2⟩ := ihn (n - k) (by omega) s2 hs2_mono hs2_pre hs2_tot
          -- Glue T1 on < k and T2 on ≥ k with all arcs directed from ≥ k to < k
          let T : Fin n → Fin n → Bool := fun u v =>
            if hu : u.val < k then
              if hv : v.val < k then T1 ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
            else
              if hv : v.val < k then true else T2 ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩
          refine ⟨T, ⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
          · dsimp only [T]
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]; exact hT1.left _
            · simp only [hv, ↓reduceDIte]; exact hT2.left _
          · dsimp only [T]
            by_cases hu : u.val < k <;> by_cases hv : v.val < k
            · simp only [hu, hv, ↓reduceDIte]
              exact hT1.right _ _ (fun h => huv (Fin.ext (by
                have hval := congrArg Fin.val h; dsimp only at hval; exact hval)))
            · simp only [hu, hv, ↓reduceDIte]; rfl
            · simp only [hu, hv, ↓reduceDIte]; rfl
            · simp only [hu, hv, ↓reduceDIte]
              exact hT2.right _ _ (fun h => huv (Fin.ext (by
                have hval := congrArg Fin.val h; dsimp only at hval; omega)))
          · unfold boolTourOutScore
            dsimp only [T]
            by_cases hi : i.val < k
            · simp only [hi, ↓reduceDIte]
              have hcard_eq : (Finset.univ.filter fun j : Fin n =>
                  (if hv : j.val < k then T1 ⟨i.val, hi⟩ ⟨j.val, hv⟩ else false) = true).card =
                  boolTourOutScore T1 ⟨i.val, hi⟩ := by
                unfold boolTourOutScore
                refine Finset.card_bij (fun j hj => ⟨j.val, by
                    rw [Finset.mem_filter] at hj
                    by_contra hge; simp only [hge, ↓reduceDIte] at hj; cases hj.right⟩) ?_ ?_ ?_
                · intro j hj
                  rw [Finset.mem_filter] at hj ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hjlt : j.val < k := by
                    by_contra hge; simp only [hge, ↓reduceDIte] at hj; cases hj.right
                  simpa only [hjlt, ↓reduceDIte] using hj.right
                · intro a _ b _ h
                  have hval := congrArg Fin.val h; dsimp only at hval; exact Fin.ext hval
                · intro j hj
                  rw [Finset.mem_filter] at hj
                  refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, by simp only [j.isLt, ↓reduceDIte]; exact hj.right⟩
              rw [hcard_eq, hsc1 ⟨i.val, hi⟩]
            · simp only [hi, ↓reduceDIte]
              let A1 : Finset (Fin n) := Finset.univ.filter fun j => j.val < k
              let A2 : Finset (Fin n) := Finset.univ.filter fun j =>
                ¬ (j.val < k) ∧ T2 ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ = true
              have hunion : (Finset.univ.filter fun j : Fin n =>
                  (if hv : j.val < k then true else
                    T2 ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩) = true) = A1 ∪ A2 := by
                ext j
                simp only [A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hj : j.val < k <;> simp only [hj, ↓reduceDIte, true_and, false_and,
                  not_true_eq_false, not_false_eq_true, or_false, false_or]
              have hdisj : Disjoint A1 A2 := by
                rw [Finset.disjoint_left]; intro j h1 h2
                rw [Finset.mem_filter] at h1 h2; exact h2.right.left h1.right
              have hA1 : A1.card = k := by
                refine (Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).right⟩ :
                    Fin k)) (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin k)
                · intro a _ b _ h
                  have hval := congrArg Fin.val h; dsimp only at hval; exact Fin.ext hval
                · intro j _; exact ⟨⟨j.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
              have hA2 : A2.card = boolTourOutScore T2 ⟨i.val - k, by omega⟩ := by
                unfold boolTourOutScore
                refine Finset.card_bij (fun j _ => ⟨j.val - k, by omega⟩) ?_ ?_ ?_
                · intro j hj
                  rw [Finset.mem_filter] at hj ⊢
                  exact ⟨Finset.mem_univ _, hj.right.right⟩
                · intro a ha b hb h
                  rw [Finset.mem_filter] at ha hb
                  have hv := congrArg Fin.val h; dsimp only at hv
                  exact Fin.ext (by omega)
                · intro j hj
                  rw [Finset.mem_filter] at hj
                  refine ⟨⟨k + j.val, by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, by ext; dsimp only; omega⟩
                  have hjk : (⟨k + j.val - k, by omega⟩ : Fin (n - k)) = j :=
                    Fin.ext (by dsimp only; omega)
                  rw [hjk]; exact hj.right
              rw [hunion, Finset.card_union_of_disjoint hdisj, hA1, hA2, hsc2]
              have hge := hs2_ge_k ⟨i.val - k, by omega⟩
              dsimp only [s2]
              have heq_i : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := by
                ext; dsimp only; omega
              rw [heq_i] at hge ⊢
              omega
        · push Not at htight
          have hslack : ∀ k : ℕ, 1 ≤ k → (hkn : k < n) →
              k * (k - 1) / 2 + 1 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩ := by
            intro k hk1 hkn
            have hle := hpre k (by omega)
            have hne := htight k hk1 hkn (by omega)
            omega
          have hs0_pos : 1 ≤ s ⟨0, by omega⟩ := by
            have h1 := hslack 1 le_rfl (by omega)
            rw [Fin.sum_univ_one] at h1
            exact h1
          let s' : Fin n → ℕ := fun i =>
            if i.val = 0 then s i - 1
            else if i.val = n - 1 then s i + 1
            else s i
          have hs'_mono : Monotone s' := by
            intro a b hab
            have hle : s a ≤ s b := hmono hab
            have halt := a.isLt; have hblt := b.isLt
            dsimp only [s']
            split_ifs <;> omega
          have hs'_tot : ∑ i : Fin n, s' i = n * (n - 1) / 2 := by
            have h0_in : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
            have hlast_in : (⟨n - 1, by omega⟩ : Fin n) ∈
                (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
              Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ h0_in, ← Finset.add_sum_erase _ _ hlast_in]
            rw [← htot, ← Finset.add_sum_erase _ s h0_in, ← Finset.add_sum_erase _ s hlast_in]
            have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
                ⟨n - 1, by omega⟩, s' i =
                ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
                  ⟨n - 1, by omega⟩, s i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hi
              have hne1 : i.val ≠ n - 1 := fun h => hi.left (Fin.ext h)
              have hne0 : i.val ≠ 0 := fun h => hi.right.left (Fin.ext h)
              simp only [s', hne0, hne1, ite_false]
            rw [hrest]
            have hs'0 : s' ⟨0, by omega⟩ = s ⟨0, by omega⟩ - 1 := by simp only [s', ite_true]
            have hs'last : s' ⟨n - 1, by omega⟩ = s ⟨n - 1, by omega⟩ + 1 := by
              have hne0 : n - 1 ≠ 0 := by omega
              simp only [s', hne0, ite_false, ite_true]
            rw [hs'0, hs'last]
            omega
          have hs'_pre : ∀ k : ℕ, (hk : k ≤ n) →
              k * (k - 1) / 2 ≤ ∑ i : Fin k, s' ⟨i.val, by omega⟩ := by
            intro k hk
            by_cases hk0 : k = 0
            · subst hk0; simp
            by_cases hkn : k = n
            · have heq' : ∑ i : Fin k, s' ⟨i.val, by omega⟩ = ∑ i : Fin n, s' i :=
                Fintype.sum_equiv (finCongr hkn) _ _ fun _ => rfl
              rw [heq', hs'_tot, hkn]
            · have hk1 : 1 ≤ k := by omega
              have hkltn : k < n := by omega
              have h0_in : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
              have hsum_s' : ∑ i : Fin k, s' ⟨i.val, by omega⟩ + 1 =
                  ∑ i : Fin k, s ⟨i.val, by omega⟩ := by
                rw [← Finset.add_sum_erase _ _ h0_in, ← Finset.add_sum_erase _ _ h0_in]
                have hrest : ∑ i ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩,
                    s' ⟨i.val, by omega⟩ =
                    ∑ i ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩,
                      s ⟨i.val, by omega⟩ := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  rw [Finset.mem_erase] at hi
                  have hne0 : i.val ≠ 0 := fun h => hi.left (Fin.ext h)
                  have hnelast : i.val ≠ n - 1 := by have := i.isLt; omega
                  simp only [s', hne0, hnelast, ite_false]
                rw [hrest]
                have hs'0 : s' ⟨0, by omega⟩ = s ⟨0, by omega⟩ - 1 := by simp only [s', ite_true]
                have h0_eq :
                    (⟨(⟨0, by omega⟩ : Fin k).val, by omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
                rw [h0_eq, hs'0]
                omega
              have h1 := hslack k hk1 hkltn
              omega
          have hs'0_eq : s' ⟨0, by omega⟩ = m - 1 := by
            simp only [s', ite_true]; omega
          obtain ⟨T', hT', hsc'⟩ := ihm (m - 1) (by omega) s' hs'0_eq hs'_mono hs'_pre hs'_tot
          let v0 : Fin n := ⟨0, by omega⟩
          let vn : Fin n := ⟨n - 1, by omega⟩
          have hv0n : v0 ≠ vn := fun h => by
            have := congrArg Fin.val h; dsimp only [v0, vn] at this; omega
          have hflip_one : ∀ (T0 : Fin n → Fin n → Bool), IsBoolTournament T0 →
              ∀ a b : Fin n, T0 a b = true →
                let T1 : Fin n → Fin n → Bool := fun u v =>
                  if u = a ∧ v = b then false else if u = b ∧ v = a then true else T0 u v
                IsBoolTournament T1 ∧
                (∀ i : Fin n, boolTourOutScore T1 i =
                  if i = a then boolTourOutScore T0 a - 1
                  else if i = b then boolTourOutScore T0 b + 1
                  else boolTourOutScore T0 i) := by
            intro T0 hT0 a b hab
            have hab_ne : a ≠ b := fun h => by rw [h, hT0.left] at hab; cases hab
            have hba_false : T0 b a = false := by
              have := hT0.right b a hab_ne.symm; rw [hab] at this; exact this
            intro T1
            refine ⟨⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
            · dsimp only [T1]
              have h1 : ¬ (v = a ∧ v = b) := fun h => hab_ne (h.left.symm.trans h.right)
              have h2 : ¬ (v = b ∧ v = a) := fun h => hab_ne (h.right.symm.trans h.left)
              simp only [h1, h2, ite_false]; exact hT0.left v
            · dsimp only [T1]
              by_cases h1 : u = a ∧ v = b
              · rcases h1 with ⟨hu, hv⟩; rw [hu, hv]
                have h2 : ¬ (b = a ∧ a = b) := fun h => hab_ne h.right
                simp only [h2, ↓reduceIte, and_self]; rfl
              · by_cases h2 : u = b ∧ v = a
                · rcases h2 with ⟨hu, hv⟩; rw [hu, hv]
                  have h3 : ¬ (b = a ∧ a = b) := fun h => hab_ne h.right
                  simp only [h3, ↓reduceIte, and_self]; rfl
                · have h3 : ¬ (v = a ∧ u = b) := fun h => h2 ⟨h.right, h.left⟩
                  have h4 : ¬ (v = b ∧ u = a) := fun h => h1 ⟨h.right, h.left⟩
                  simp only [h1, h2, h3, h4, ite_false]; exact hT0.right u v huv
            · unfold boolTourOutScore
              by_cases hia : i = a
              · subst hia
                simp only [ite_true]
                have hEq : (Finset.univ.filter fun j : Fin n => T1 i j = true) =
                    (Finset.univ.filter fun j : Fin n => T0 i j = true).erase b := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T1]
                  by_cases hjb : j = b
                  · subst hjb
                    simp only [ite_true, ne_eq, not_true_eq_false, false_and, Bool.false_eq_true]
                  · have h2 : ¬ (i = b ∧ j = i) := fun h => hab_ne h.left
                    simp only [hjb, h2, ite_false]
                    exact ⟨fun h => ⟨hjb, h⟩, fun h => h.right⟩
                have hmem_b : b ∈ Finset.univ.filter fun j : Fin n => T0 i j = true :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
                rw [hEq, Finset.card_erase_of_mem hmem_b]
              · by_cases hib : i = b
                · subst hib
                  simp only [hia, ite_false, ite_true]
                  have hEq : (Finset.univ.filter fun j : Fin n => T1 i j = true) =
                      insert a (Finset.univ.filter fun j : Fin n => T0 i j = true) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, T1]
                    by_cases hja : j = a
                    · subst hja
                      have h1 : ¬ (i = j ∧ j = i) := fun h => hab_ne h.right
                      simp only [h1, ite_false, ite_true, true_or]
                    · have h1 : ¬ (i = a ∧ j = i) := fun h => hia h.left
                      simp only [h1, hja, ite_false, false_or]
                  have ha_not : a ∉ Finset.univ.filter fun j : Fin n => T0 i j = true := by
                    rw [Finset.mem_filter]; intro h; rw [hba_false] at h; cases h.right
                  rw [hEq, Finset.card_insert_of_notMem ha_not]
                · simp only [hia, hib, ite_false]
                  congr 1; ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, T1, hia, hib, false_and,
                    ite_false]
          have hsc'_vn : boolTourOutScore T' vn = s vn + 1 := by
            have h := hsc' vn
            have hne0 : n - 1 ≠ 0 := by omega
            have heql : vn.val = n - 1 := rfl
            simp only [s', heql, hne0, ite_false, ite_true] at h
            exact h
          have hsc'_v0 : boolTourOutScore T' v0 = s v0 - 1 := by
            have h := hsc' v0
            have heq0 : v0.val = 0 := rfl
            simp only [s', heq0, ite_true] at h
            exact h
          by_cases hdir : T' vn v0 = true
          · obtain ⟨hT1, hsc1⟩ := hflip_one T' hT' vn v0 hdir
            refine ⟨_, hT1, fun i => ?_⟩
            rw [hsc1 i]
            by_cases hin : i = vn
            · subst hin
              simp only [ite_true, hsc'_vn]; omega
            · by_cases hi0 : i = v0
              · subst hi0
                have hpos0 : 1 ≤ s v0 := hs0_pos
                simp only [hin, ite_false, ite_true, hsc'_v0]; omega
              · simp only [hin, hi0, ite_false, hsc' i]
                have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                have hnelast : i.val ≠ n - 1 := fun h => hin (Fin.ext h)
                simp only [s', hne0, hnelast, ite_false]
          · let W1 := Finset.univ.filter fun w : Fin n => T' vn w = true
            let W2 := Finset.univ.filter fun w : Fin n => T' v0 w = true
            have hW1 : W1.card = s vn + 1 := hsc'_vn
            have hW2 : W2.card = s v0 - 1 := hsc'_v0
            have hle_s : s v0 ≤ s vn := hmono (Fin.le_def.mpr (by change 0 ≤ n - 1; omega))
            have hdiff_ne : (W1 \ W2).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
              have := Finset.card_le_card hempty
              omega
            obtain ⟨w, hw⟩ := hdiff_ne
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hw
            have hvnw : T' vn w = true := hw.left.right
            have hv0w_false : T' v0 w = false := by
              cases h : T' v0 w
              · rfl
              · exact False.elim (hw.right ⟨Finset.mem_univ _, h⟩)
            have hw_ne_v0 : w ≠ v0 := fun h => by rw [h] at hvnw; exact hdir hvnw
            have hw_ne_vn : w ≠ vn := fun h => by rw [h, hT'.left] at hvnw; cases hvnw
            have hwv0 : T' w v0 = true := by
              have := hT'.right w v0 hw_ne_v0; rw [hv0w_false] at this; exact this
            obtain ⟨hT1, hsc1⟩ := hflip_one T' hT' vn w hvnw
            set T1 : Fin n → Fin n → Bool := fun u v =>
              if u = vn ∧ v = w then false else if u = w ∧ v = vn then true else T' u v
            have hT1_wv0 : T1 w v0 = true := by
              have h1 : ¬ (w = vn ∧ v0 = w) := fun h => hw_ne_vn h.left
              dsimp only [T1]
              simp only [h1, hv0n, and_false, ↓reduceIte]
              exact hwv0
            obtain ⟨hT2, hsc2⟩ := hflip_one T1 hT1 w v0 hT1_wv0
            refine ⟨_, hT2, fun i => ?_⟩
            rw [hsc2 i]
            by_cases hiw : i = w
            · subst hiw
              simp only [ite_true, hsc1 i, hw_ne_vn, ite_false, hsc' i]
              have hne0 : i.val ≠ 0 := fun h => hw_ne_v0 (Fin.ext h)
              have hnelast : i.val ≠ n - 1 := fun h => hw_ne_vn (Fin.ext h)
              simp only [s', hne0, hnelast, ite_false]
              omega
            · by_cases hi0 : i = v0
              · subst hi0
                simp only [hiw, ite_false, ite_true, hsc1 v0, hv0n, hsc'_v0]
                have hpos0 : 1 ≤ s v0 := hs0_pos
                omega
              · simp only [hiw, hi0, ite_false, hsc1 i]
                by_cases hin : i = vn
                · subst hin
                  simp only [ite_true, hsc'_vn]; omega
                · simp only [hin, ite_false, hsc' i]
                  have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                  have hnelast : i.val ≠ n - 1 := fun h => hin (Fin.ext h)
                  simp only [s', hne0, hnelast, ite_false]

/-- **Landau's score-sequence theorem** (Landau 1953; exact locators not verified offline): a
nondecreasing sequence `s : Fin n → ℕ` is the out-degree sequence of a tournament (`IsTournament`)
iff its prefix sums satisfy `k * (k - 1) / 2 ≤ ∑ i : Fin k, s i` for all `k ≤ n` with equality at
`k = n`. -/
theorem landau_score_sequence_iff {n : ℕ} {s : Fin n → ℕ} (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Prop, IsTournament T ∧
        ∀ i : Fin n, Set.ncard {j : Fin n | T i j} = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  classical
  rw [← landau_score_sequence_iff_bool hmono]
  constructor
  · rintro ⟨T, hT, hscore⟩
    refine ⟨fun u v => decide (T u v), ⟨fun v => decide_eq_false (hT.irrefl v),
      fun u v huv => ?_⟩, fun i => ?_⟩
    · by_cases h : T u v
      · have hnv : ¬ T v u := (hT.complete u v huv).mp h
        simp only [decide_eq_true_eq.mpr h, decide_eq_false hnv, Bool.not_false]
      · have hv : T v u := (hT.complete v u huv.symm).mpr h
        simp only [decide_eq_false h, decide_eq_true_eq.mpr hv, Bool.not_true]
    · rw [← hscore i, ← tourOutScore_eq_ncard T i]
      unfold boolTourOutScore tourOutScore
      congr 1
  · rintro ⟨Tb, hTb, hscore⟩
    let T : Fin n → Fin n → Prop := fun u v => Tb u v = true
    have hT : IsTournament T := by
      refine ⟨fun v h => ?_, fun u v huv => ?_⟩
      · dsimp only [T] at h; rw [hTb.left v] at h; cases h
      · have hcomp := hTb.right u v huv
        dsimp only [T]
        cases hvu : Tb v u
        · simp only [hvu, Bool.not_false] at hcomp
          simp only [hcomp, Bool.false_eq_true, not_false_eq_true]
        · simp only [hvu, Bool.not_true] at hcomp
          simp only [hcomp, Bool.false_eq_true, not_true_eq_false]
    refine ⟨T, hT, fun i => ?_⟩
    rw [← tourOutScore_eq_ncard T i]
    exact hscore i

/-! ### 3. Edmonds–Gallai (1963/1965) structure theorem & Petersen's (1891) theorem -/

/-- A finset of edges `M ⊆ G.edgeFinset` whose distinct elements are pairwise vertex-disjoint. -/
@[expose] def IsEdgeMatching {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

instance instDecidablePredIsEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsEdgeMatching G) :=
  fun _ => by unfold IsEdgeMatching; infer_instance

/-- The finset of vertices incident to some edge in `M`. -/
@[expose] def matchedFinset {V : Type u} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v : V => ∃ e ∈ M, v ∈ e)

/-- A perfect edge matching covering all vertices of `G`. -/
@[expose] def IsPerfEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧ matchedFinset M = Finset.univ

/-- The maximum cardinality `ν(G)` of an edge matching in `G`. -/
@[expose] def maxMatchingSize {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((G.edgeFinset.powerset.filter (IsEdgeMatching G)).image Finset.card).max'
    (Finset.image_nonempty.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, Finset.empty_subset _,
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩)

/-- An edge matching of `G` attaining `maxMatchingSize G`. -/
@[expose] def IsMaxEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧ M.card = maxMatchingSize G

instance instDecidablePredIsMaxEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsMaxEdgeMatching G) :=
  fun _ => by unfold IsMaxEdgeMatching; infer_instance

/-- The Gallai–Edmonds set `D(G)` of vertices missed by at least one maximum matching of `G`. -/
@[expose] def gallaiD {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V =>
    ∃ M ∈ G.edgeFinset.powerset.filter (IsMaxEdgeMatching G), v ∉ matchedFinset M)

/-- The Gallai–Edmonds set `A(G)` of vertices outside `D(G)` having a neighbor in `D(G)`. -/
@[expose] def gallaiA {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (Finset.univ \ gallaiD G).filter (fun a : V => ∃ d ∈ gallaiD G, G.Adj a d)

/-- The Gallai–Edmonds set `C(G)` of remaining vertices outside `D(G) ∪ A(G)`. -/
@[expose] def gallaiC {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ \ (gallaiD G ∪ gallaiA G)

/-- A finite simple graph `H` is factor-critical if it is nonempty and deleting any single vertex
leaves a graph with a perfect matching. -/
@[expose] def IsFactorCritical {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  Nonempty W ∧ ∀ v : W,
    letI : DecidableRel (H.induce ((Finset.univ.erase v : Finset W) : Set W)).Adj :=
      fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
    ∃ M, IsPerfEdgeMatching (H.induce ((Finset.univ.erase v : Finset W) : Set W)) M

/-- Iterated neighborhood expansion inside `S` for computing connected components of `G[S]`. -/
@[expose] def iterInducedNbh {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ → Finset V → Finset V
  | 0, A => A
  | k + 1, A => iterInducedNbh G S k (A ∪ A.biUnion fun u => S.filter fun v => G.Adj u v)

/-- The finset of vertex sets of connected components of the induced subgraph `G[S]`. -/
@[expose] def inducedCompFinsets {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Finset V) :=
  S.image fun v => iterInducedNbh G S S.card {v}

/-! #### Section 3 private helpers: induced components, matchings, & symmetric-difference flips -/

private lemma iterInducedNbh_subset {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (k : ℕ) (A : Finset V), A ⊆ S → iterInducedNbh G S k A ⊆ S
  | 0, _, hA => hA
  | k + 1, A, hA => by
    refine iterInducedNbh_subset G S k _ ?_
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hA hx
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨_, _, hv⟩ := hx
      exact (Finset.mem_filter.mp hv).left

private lemma subset_iterInducedNbh {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (k : ℕ) (A : Finset V), A ⊆ iterInducedNbh G S k A
  | 0, _ => Finset.Subset.refl _
  | k + 1, _ => Finset.Subset.trans Finset.subset_union_left (subset_iterInducedNbh G S k _)

private lemma iterInducedNbh_mono_init {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (k : ℕ) {A B : Finset V}, A ⊆ B → iterInducedNbh G S k A ⊆ iterInducedNbh G S k B
  | 0, _, _, hAB => hAB
  | k + 1, A, B, hAB => by
    refine iterInducedNbh_mono_init G S k ?_
    intro x hx
    rw [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hAB hx)
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨u, hu, hv⟩ := hx
      exact Or.inr (Finset.mem_biUnion.mpr ⟨u, hAB hu, hv⟩)

private lemma iterInducedNbh_add {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (j k : ℕ) (A : Finset V),
      iterInducedNbh G S (j + k) A = iterInducedNbh G S k (iterInducedNbh G S j A)
  | 0, k, A => by simp only [Nat.zero_add, iterInducedNbh]
  | j + 1, k, A => by
    have : j + 1 + k = (j + k) + 1 := by omega
    rw [this]
    exact iterInducedNbh_add G S j k _

private lemma iterInducedNbh_fixed {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {A : Finset V}
    (hfix : A ∪ A.biUnion (fun u => S.filter fun v => G.Adj u v) = A) :
    ∀ k : ℕ, iterInducedNbh G S k A = A
  | 0 => rfl
  | k + 1 => by
    simp only [iterInducedNbh, hfix]
    exact iterInducedNbh_fixed G S hfix k

private lemma iterInducedNbh_closed_of_card {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∀ u ∈ iterInducedNbh G S S.card {v}, ∀ w ∈ S, G.Adj u w →
      w ∈ iterInducedNbh G S S.card {v} := by
  let step : Finset V → Finset V := fun A => A ∪ A.biUnion fun u => S.filter fun w => G.Adj u w
  have hex : ∃ k < S.card, step (iterInducedNbh G S k {v}) = iterInducedNbh G S k {v} := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ k ≤ S.card, k + 1 ≤ (iterInducedNbh G S k {v}).card := by
      intro k
      induction k with
      | zero => intro _; simp only [iterInducedNbh, Finset.card_singleton, le_refl]
      | succ k ih =>
        intro hk
        have hstep_eq : iterInducedNbh G S (k + 1) {v} = step (iterInducedNbh G S k {v}) := by
          have : k + 1 = k + 1 := rfl
          rw [iterInducedNbh_add G S k 1 {v}]
          rfl
        have hsub : iterInducedNbh G S k {v} ⊂ step (iterInducedNbh G S k {v}) := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.subset_union_left, (hnone k (by omega)).symm⟩
        rw [hstep_eq]
        have hlt := Finset.card_lt_card hsub
        have ihk := ih (by omega)
        omega
    have hbig := hgrow S.card le_rfl
    have hle : (iterInducedNbh G S S.card {v}).card ≤ S.card :=
      Finset.card_le_card
        (iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv))
    omega
  obtain ⟨k, hklt, hfix⟩ := hex
  have hstat : iterInducedNbh G S S.card {v} = iterInducedNbh G S k {v} := by
    have : S.card = k + (S.card - k) := by omega
    rw [this, iterInducedNbh_add, iterInducedNbh_fixed G S hfix]
  rw [hstat]
  intro u hu w hw hadj
  rw [← hfix]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨u, hu, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩)

private lemma mem_iterInducedNbh_reachable {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∀ (k : ℕ) (A : Finset V), (∀ x ∈ A, ∃ hx : x ∈ S,
        (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨x, hx⟩) →
      ∀ w ∈ iterInducedNbh G S k A,
        ∃ hw : w ∈ S, (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩
  | 0, A, hA, w, hw => hA w hw
  | k + 1, A, hA, w, hw => by
    refine mem_iterInducedNbh_reachable G S hv k _ ?_ w hw
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hA x hx
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨u, hu, hfx⟩ := hx
      rw [Finset.mem_filter] at hfx
      obtain ⟨huS, hr⟩ := hA u hu
      exact ⟨hfx.left, hr.trans (SimpleGraph.Adj.reachable hfx.right)⟩

private lemma mem_iterInducedNbh_iff_reachable {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    w ∈ iterInducedNbh G S S.card {v} ↔ (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  constructor
  · intro hmem
    have hA : ∀ x ∈ ({v} : Finset V), ∃ hx : x ∈ S,
        (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨x, hx⟩ := by
      intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact ⟨hv, SimpleGraph.Reachable.refl _⟩
    exact (mem_iterInducedNbh_reachable G S hv S.card {v} hA w hmem).snd
  · rintro ⟨p⟩
    have hwalk : ∀ {a b : {x : V // x ∈ S}} (q : (G.induce (S : Set V)).Walk a b),
        a.val ∈ iterInducedNbh G S S.card {v} → b.val ∈ iterInducedNbh G S S.card {v} := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons x y z hadj q' ih =>
        intro hx
        exact ih (iterInducedNbh_closed_of_card G S hv x.val hx y.val y.property hadj)
    exact hwalk p (subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v))

private lemma iterInducedNbh_eq_of_mem {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v u : V} (hv : v ∈ S)
    (hu : u ∈ iterInducedNbh G S S.card {v}) :
    iterInducedNbh G S S.card {u} = iterInducedNbh G S S.card {v} := by
  have huS : u ∈ S :=
    iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv) hu
  have hru : (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨u, huS⟩ :=
    (mem_iterInducedNbh_iff_reachable G S hv huS).mp hu
  ext w
  by_cases hwS : w ∈ S
  · rw [mem_iterInducedNbh_iff_reachable G S huS hwS, mem_iterInducedNbh_iff_reachable G S hv hwS]
    exact ⟨fun hr => hru.trans hr, fun hr => hru.symm.trans hr⟩
  · constructor <;> intro hmem
    · exact False.elim (hwS (iterInducedNbh_subset G S S.card {u}
        (Finset.singleton_subset_iff.mpr huS) hmem))
    · exact False.elim (hwS (iterInducedNbh_subset G S S.card {v}
        (Finset.singleton_subset_iff.mpr hv) hmem))

private lemma mem_inducedCompFinsets_props {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {K : Finset V}
    (hK : K ∈ inducedCompFinsets G S) :
    K.Nonempty ∧ K ⊆ S ∧ (∀ u ∈ K, ∀ w ∈ S, G.Adj u w → w ∈ K) ∧
      (G.induce (K : Set V)).Connected := by
  rw [inducedCompFinsets, Finset.mem_image] at hK
  obtain ⟨v, hvS, rfl⟩ := hK
  have hvK : v ∈ iterInducedNbh G S S.card {v} :=
    subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)
  have hsub : iterInducedNbh G S S.card {v} ⊆ S :=
    iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hvS)
  have hclosed := iterInducedNbh_closed_of_card G S hvS
  refine ⟨⟨v, hvK⟩, hsub, hclosed,
    { preconnected := fun a b => ?_, nonempty := ⟨⟨v, hvK⟩⟩ }⟩
  have haS : a.val ∈ S := hsub a.property
  have hbS : b.val ∈ S := hsub b.property
  have hrS : (G.induce (S : Set V)).Reachable ⟨a.val, haS⟩ ⟨b.val, hbS⟩ :=
    ((mem_iterInducedNbh_iff_reachable G S hvS haS).mp a.property).symm.trans
      ((mem_iterInducedNbh_iff_reachable G S hvS hbS).mp b.property)
  obtain ⟨p⟩ := hrS
  have hlift : ∀ {x y : {z : V // z ∈ S}} (q : (G.induce (S : Set V)).Walk x y)
      (hx : x.val ∈ iterInducedNbh G S S.card {v}) (hy : y.val ∈ iterInducedNbh G S S.card {v}),
      (G.induce ((iterInducedNbh G S S.card {v} : Finset V) : Set V)).Reachable
        ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
    | @cons x1 x2 x3 hadj q' ih =>
      intro hx1 hx3
      have hx2 : x2.val ∈ iterInducedNbh G S S.card {v} :=
        hclosed x1.val hx1 x2.val x2.property hadj
      have hadj' : (G.induce ((iterInducedNbh G S S.card {v} : Finset V) : Set V)).Adj
          ⟨x1.val, hx1⟩ ⟨x2.val, hx2⟩ := hadj
      exact (SimpleGraph.Adj.reachable hadj').trans (ih hx2 hx3)
  exact hlift p a.property b.property

private lemma inducedCompFinsets_pairwiseDisjoint {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ K₁ ∈ inducedCompFinsets G S, ∀ K₂ ∈ inducedCompFinsets G S, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
  intro K₁ hK₁ K₂ hK₂ hne
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [inducedCompFinsets, Finset.mem_image] at hK₁ hK₂
  obtain ⟨v₁, hv₁, rfl⟩ := hK₁
  obtain ⟨v₂, hv₂, rfl⟩ := hK₂
  have e1 := iterInducedNbh_eq_of_mem G S hv₁ hu1
  have e2 := iterInducedNbh_eq_of_mem G S hv₂ hu2
  exact hne (e1.symm.trans e2)

private lemma inducedCompFinsets_biUnion {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (inducedCompFinsets G S).biUnion id = S := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨K, hK, hvK⟩
    exact (mem_inducedCompFinsets_props G S hK).right.left hvK
  · intro hvS
    exact ⟨iterInducedNbh G S S.card {v}, Finset.mem_image.mpr ⟨v, hvS, rfl⟩,
      subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)⟩

private lemma exists_unique_comp_of_mem {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∃ K ∈ inducedCompFinsets G S, v ∈ K := by
  exact ⟨iterInducedNbh G S S.card {v}, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
    subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)⟩

private lemma matching_card_le_max {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    M.card ≤ maxMatchingSize G := by
  unfold maxMatchingSize
  exact Finset.le_max' _ M.card (Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hM.left, hM⟩, rfl⟩)

private lemma exists_isMaxEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ M : Finset (Sym2 V), IsMaxEdgeMatching G M := by
  have hmem := Finset.max'_mem
    ((G.edgeFinset.powerset.filter (IsEdgeMatching G)).image Finset.card)
    (Finset.image_nonempty.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, Finset.empty_subset _,
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩)
  rw [Finset.mem_image] at hmem
  obtain ⟨M, hMf, hMcard⟩ := hmem
  rw [Finset.mem_filter] at hMf
  exact ⟨M, hMf.right, hMcard⟩

private lemma matchedFinset_card_eq_two_mul {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    (matchedFinset M).card = 2 * M.card := by
  induction M using Finset.induction_on with
  | empty =>
    have hempty : matchedFinset (∅ : Finset (Sym2 V)) = ∅ := by
      ext v; simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, false_and, exists_false]
    rw [hempty, Finset.card_empty, Finset.card_empty]
  | @insert e M heM ih =>
    have hM' : IsEdgeMatching G M :=
      ⟨Finset.Subset.trans (Finset.subset_insert e M) hM.left,
        fun e₁ h1 e₂ h2 => hM.right e₁ (Finset.mem_insert_of_mem h1) e₂
          (Finset.mem_insert_of_mem h2)⟩
    have ih' := ih hM'
    have heG : e ∈ G.edgeFinset := hM.left (Finset.mem_insert_self e M)
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
      have huv : u ≠ v := G.ne_of_adj heG
      have huM : u ∉ matchedFinset M := by
        intro hu
        rw [matchedFinset, Finset.mem_filter] at hu
        obtain ⟨e', he'M, hue'⟩ := hu.right
        have hne : s(u, v) ≠ e' := fun h => heM (h ▸ he'M)
        exact hM.right s(u, v) (Finset.mem_insert_self ..) e' (Finset.mem_insert_of_mem he'M)
          hne u ⟨Sym2.mem_mk_left u v, hue'⟩
      have hvM : v ∉ matchedFinset M := by
        intro hv
        rw [matchedFinset, Finset.mem_filter] at hv
        obtain ⟨e', he'M, hve'⟩ := hv.right
        have hne : s(u, v) ≠ e' := fun h => heM (h ▸ he'M)
        exact hM.right s(u, v) (Finset.mem_insert_self ..) e' (Finset.mem_insert_of_mem he'M)
          hne v ⟨Sym2.mem_mk_right u v, hve'⟩
      have hEq : matchedFinset (insert s(u, v) M) = insert u (insert v (matchedFinset M)) := by
        ext x
        simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨e', rfl | he'M, hxe'⟩
          · rcases Sym2.mem_iff.mp hxe' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨e', he'M, hxe'⟩)
        · rintro (hx | hx | ⟨e', he'M, hxe'⟩)
          · exact ⟨s(u, v), Or.inl rfl, hx ▸ Sym2.mem_mk_left u v⟩
          · exact ⟨s(u, v), Or.inl rfl, hx ▸ Sym2.mem_mk_right u v⟩
          · exact ⟨e', Or.inr he'M, hxe'⟩
      rw [hEq, Finset.card_insert_of_notMem (by
          rw [Finset.mem_insert]; push Not; exact ⟨huv, huM⟩),
        Finset.card_insert_of_notMem hvM, Finset.card_insert_of_notMem heM, ih']
      omega

private lemma isEdgeMatching_insert {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    {u v : V} (hadj : G.Adj u v) (hu : u ∉ matchedFinset M) (hv : v ∉ matchedFinset M) :
    IsEdgeMatching G (insert s(u, v) M) ∧ s(u, v) ∉ M := by
  have hnotM : s(u, v) ∉ M := fun hmem =>
    hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s(u, v), hmem, Sym2.mem_mk_left u v⟩)
  refine ⟨⟨Finset.insert_subset_iff.mpr
      ⟨(G.mem_edgeFinset).mpr hadj, hM.left⟩, fun e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩ => ?_⟩, hnotM⟩
  rw [Finset.mem_insert] at h1 h2
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact hne rfl
  · rcases Sym2.mem_iff.mp hw1 with rfl | rfl
    · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, h2, hw2⟩)
    · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, h2, hw2⟩)
  · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
    · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, h1, hw1⟩)
    · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, h1, hw1⟩)
  · exact hM.right e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩

private lemma isPerfEdgeMatching_iff_two_mul_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    IsPerfEdgeMatching G M ↔ 2 * M.card = Fintype.card V := by
  constructor
  · rintro ⟨_, hcov⟩
    rw [← matchedFinset_card_eq_two_mul hM, hcov, Finset.card_univ]
  · intro hcard
    refine ⟨hM, Finset.eq_univ_of_card _ ?_⟩
    rw [matchedFinset_card_eq_two_mul hM, hcard]

private lemma edgeMatching_subset {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M' : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (hsub : M' ⊆ M) : IsEdgeMatching G M' :=
  ⟨hsub.trans hM.left, fun e₁ h1 e₂ h2 => hM.right e₁ (hsub h1) e₂ (hsub h2)⟩

private lemma edgeMatching_eq_of_mk_mem {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) {x y₁ y₂ : V}
    (h1 : s(x, y₁) ∈ M) (h2 : s(x, y₂) ∈ M) : y₁ = y₂ := by
  by_contra hne
  have hne_e : s(x, y₁) ≠ s(x, y₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, hy1⟩
    · exact hne h
    · exact G.loopless.irrefl x (hy1 ▸ (SimpleGraph.mem_edgeFinset (G := G)).mp (hM.left h1))
  exact hM.right _ h1 _ h2 hne_e x ⟨Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩

private lemma disjoint_matchedFinset_of_disjoint {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M₁ M₂ : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (h1 : M₁ ⊆ M) (h2 : M₂ ⊆ M) (hdisj : Disjoint M₁ M₂) :
    Disjoint (matchedFinset M₁) (matchedFinset M₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨e₁, he₁, hve₁⟩ := (Finset.mem_filter.mp hv1).right
  obtain ⟨e₂, he₂, hve₂⟩ := (Finset.mem_filter.mp hv2).right
  have hne : e₁ ≠ e₂ := fun heq => Finset.disjoint_left.mp hdisj he₁ (heq ▸ he₂)
  exact hM.right e₁ (h1 he₁) e₂ (h2 he₂) hne v ⟨hve₁, hve₂⟩

private lemma card_inter_matchedFinset_of_cross {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M' : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (hsub : M' ⊆ M) {S T : Finset V} (hdisj : Disjoint S T)
    (hcross : ∀ e ∈ M', ∃ s ∈ S, ∃ t ∈ T, e = s(s, t)) :
    (S ∩ matchedFinset M').card = M'.card := by
  classical
  refine Finset.card_bij (fun s hs =>
      ((Finset.mem_filter.mp (Finset.mem_inter.mp hs).right).right).choose) ?_ ?_ ?_
  · intro s hs
    exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hs).right).right).choose_spec.left
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hsp1 := ((Finset.mem_filter.mp (Finset.mem_inter.mp hs₁).right).right).choose_spec
    have hsp2 := ((Finset.mem_filter.mp (Finset.mem_inter.mp hs₂).right).right).choose_spec
    obtain ⟨s0, _, t0, ht0, he_eq⟩ := hcross _ hsp1.left
    have hs1e : s₁ ∈ s(s0, t0) := he_eq ▸ hsp1.right
    have hs2e : s₂ ∈ s(s0, t0) := he_eq ▸ (hEq ▸ hsp2.right)
    have h1ne : s₁ ≠ t0 := fun h =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hs₁).left (h ▸ ht0)
    have h2ne : s₂ ≠ t0 := fun h =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hs₂).left (h ▸ ht0)
    rcases Sym2.mem_iff.mp hs1e with rfl | h1
    · exact (Sym2.mem_iff.mp hs2e).resolve_right h2ne |>.symm
    · exact False.elim (h1ne h1)
  · intro e he
    obtain ⟨s, hsS, t, _, he_eq⟩ := hcross e he
    have hs_in : s ∈ S ∩ matchedFinset M' := Finset.mem_inter.mpr
      ⟨hsS, Finset.mem_filter.mpr ⟨Finset.mem_univ s, e, he, he_eq ▸ Sym2.mem_mk_left s t⟩⟩
    refine ⟨s, hs_in, ?_⟩
    have hch := ((Finset.mem_filter.mp (Finset.mem_inter.mp hs_in).right).right).choose_spec
    by_contra hne
    exact hM.right _ (hsub hch.left) _ (hsub he) hne s ⟨hch.right, he_eq ▸ Sym2.mem_mk_left s t⟩

private lemma inducedCompFinsets_congr_graph {V : Type u} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [d1 : DecidableRel G₁.Adj] [d2 : DecidableRel G₂.Adj]
    (h : G₁ = G₂) (S : Finset V) :
    @inducedCompFinsets V _ G₁ d1 S = @inducedCompFinsets V _ G₂ d2 S := by
  subst h
  have hd : d1 = d2 := Subsingleton.elim d1 d2
  subst hd
  rfl

private lemma card_le_edges_add_comps {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fintype.card V ≤ H.edgeFinset.card + (inducedCompFinsets H Finset.univ).card := by
  classical
  suffices h : ∀ E : Finset (Sym2 V), (∀ e ∈ E, ¬ e.IsDiag) →
      let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      Fintype.card V ≤ E.card + (inducedCompFinsets G Finset.univ).card by
    have hnd : ∀ e ∈ H.edgeFinset, ¬ e.IsDiag := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      exact H.not_isDiag_of_mem_edgeSet he
    have h1 := h H.edgeFinset hnd
    have hEq : SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 V)) = H := by
      ext x y
      simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.left, fun h => ⟨h, H.ne_of_adj h⟩⟩
    have hcomp_eq : (inducedCompFinsets (SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 V)))
        Finset.univ).card = (inducedCompFinsets H Finset.univ).card :=
      congrArg Finset.card (inducedCompFinsets_congr_graph hEq Finset.univ)
    dsimp only at h1
    rw [hcomp_eq] at h1
    exact h1
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _
    dsimp only
    have hbot : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = ⊥ := by
      ext x y; simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_empty, Set.mem_empty_iff_false,
        false_and, SimpleGraph.bot_adj]
    have hsing : ∀ v : V, iterInducedNbh
        (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)))
        Finset.univ (Finset.univ : Finset V).card {v} = {v} := by
      intro v
      ext w
      rw [mem_iterInducedNbh_iff_reachable _ _ (Finset.mem_univ v) (Finset.mem_univ w),
        Finset.mem_singleton]
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ =>
          change (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).Adj _ _ at hadj
          rw [hbot] at hadj; exact False.elim hadj
      · rintro rfl; exact SimpleGraph.Reachable.refl _
    have hcomp_card : (inducedCompFinsets
        (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))) Finset.univ).card =
        Fintype.card V := by
      rw [inducedCompFinsets]
      have hEq : (Finset.univ.image fun v : V =>
          iterInducedNbh (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)))
            Finset.univ (Finset.univ : Finset V).card {v}) =
          Finset.univ.image fun v : V => ({v} : Finset V) := by
        ext K; simp only [Finset.mem_image, Finset.mem_univ, true_and, hsing]
      rw [hEq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    rw [Finset.card_empty, Nat.zero_add, hcomp_card]
  | @insert e E heE ih =>
    intro hnd
    dsimp only
    have ih' : Fintype.card V ≤ E.card +
        (inducedCompFinsets (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) Finset.univ).card :=
      ih fun e' he' => hnd e' (Finset.mem_insert_of_mem he')
    set G0 := SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) with hG0def
    set G1 := SimpleGraph.fromEdgeSet ((insert e E : Finset (Sym2 V)) : Set (Sym2 V)) with hG1def
    induction e using Sym2.ind with
    | _ u v =>
      have hcomp_bound : (inducedCompFinsets G0 Finset.univ).card ≤
          (inducedCompFinsets G1 Finset.univ).card + 1 := by
        let comp0 : V → Finset V := fun x =>
          iterInducedNbh G0 Finset.univ (Finset.univ : Finset V).card {x}
        let comp1 : V → Finset V := fun x =>
          iterInducedNbh G1 Finset.univ (Finset.univ : Finset V).card {x}
        have hdrop_inj : ∀ K₁ ∈ (inducedCompFinsets G0 Finset.univ).erase (comp0 v),
            ∀ K₂ ∈ (inducedCompFinsets G0 Finset.univ).erase (comp0 v),
            ∀ (x₁ : V) (hx₁ : x₁ ∈ K₁) (x₂ : V) (hx₂ : x₂ ∈ K₂),
            comp1 x₁ = comp1 x₂ → K₁ = K₂ := by
          intro K₁ hK₁ K₂ hK₂ x₁ hx₁ x₂ hx₂ hsame
          rw [Finset.mem_erase] at hK₁ hK₂
          have hx1_in : x₁ ∈ comp1 x₂ :=
            hsame ▸ subset_iterInducedNbh G1 _ _ _ (Finset.mem_singleton_self _)
          have hr1 : (G1.induce ((Finset.univ : Finset V) : Set V)).Reachable
              ⟨x₂, Finset.mem_univ _⟩ ⟨x₁, Finset.mem_univ _⟩ :=
            (mem_iterInducedNbh_iff_reachable G1 Finset.univ
              (Finset.mem_univ _) (Finset.mem_univ _)).mp hx1_in
          have hwalk_dich : ∀ {a b : {z : V // z ∈ (Finset.univ : Finset V)}}
              (p : (G1.induce ((Finset.univ : Finset V) : Set V)).Walk a b),
              (G0.induce ((Finset.univ : Finset V) : Set V)).Reachable a b ∨
              ((G0.induce ((Finset.univ : Finset V) : Set V)).Reachable a ⟨u, Finset.mem_univ _⟩ ∨
                (G0.induce ((Finset.univ : Finset V) : Set V)).Reachable a ⟨v, Finset.mem_univ _⟩) ∧
              ((G0.induce ((Finset.univ : Finset V) : Set V)).Reachable b ⟨u, Finset.mem_univ _⟩ ∨
                (G0.induce ((Finset.univ : Finset V) : Set V)).Reachable
                  b ⟨v, Finset.mem_univ _⟩) := by
            intro a b p
            induction p with
            | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
            | @cons x y z hadj q ihq =>
              have hstep : G0.Adj x.val y.val ∨
                  (x.val = u ∧ y.val = v) ∨ (x.val = v ∧ y.val = u) := by
                have h1 : G1.Adj x.val y.val := hadj
                simp only [G1, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert, Set.mem_insert_iff,
                  Finset.mem_coe, Sym2.eq_iff] at h1
                rcases h1.left with hpair | hE
                · exact Or.inr hpair
                · exact Or.inl ⟨hE, h1.right⟩
              rcases hstep with hG0 | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
              · have hxy0 : (G0.induce ((Finset.univ : Finset V) : Set V)).Reachable x y :=
                  SimpleGraph.Adj.reachable hG0
                rcases ihq with hyz0 | ⟨hyuv, hzuv⟩
                · exact Or.inl (hxy0.trans hyz0)
                · exact Or.inr ⟨hyuv.elim (fun h => Or.inl (hxy0.trans h))
                    (fun h => Or.inr (hxy0.trans h)), hzuv⟩
              · right
                have hxu' : x = ⟨u, Finset.mem_univ _⟩ := Subtype.ext hxu
                have hyv' : y = ⟨v, Finset.mem_univ _⟩ := Subtype.ext hyv
                refine ⟨Or.inl (hxu' ▸ SimpleGraph.Reachable.refl _), ?_⟩
                rcases ihq with hyz0 | ⟨_, hzuv⟩
                · exact Or.inr (hyz0.symm.trans (hyv' ▸ SimpleGraph.Reachable.refl _))
                · exact hzuv
              · right
                have hxv' : x = ⟨v, Finset.mem_univ _⟩ := Subtype.ext hxv
                have hyu' : y = ⟨u, Finset.mem_univ _⟩ := Subtype.ext hyu
                refine ⟨Or.inr (hxv' ▸ SimpleGraph.Reachable.refl _), ?_⟩
                rcases ihq with hyz0 | ⟨_, hzuv⟩
                · exact Or.inl (hyz0.symm.trans (hyu' ▸ SimpleGraph.Reachable.refl _))
                · exact hzuv
          obtain ⟨p⟩ := hr1
          have hK_eq_of : ∀ K ∈ inducedCompFinsets G0 Finset.univ, ∀ x ∈ K, K = comp0 x := by
            intro K hK x hx
            rw [inducedCompFinsets, Finset.mem_image] at hK
            obtain ⟨w, _, rfl⟩ := hK
            exact (iterInducedNbh_eq_of_mem G0 Finset.univ (Finset.mem_univ w) hx).symm
          have hK1_eq : K₁ = comp0 x₁ := hK_eq_of K₁ hK₁.right x₁ hx₁
          have hK2_eq : K₂ = comp0 x₂ := hK_eq_of K₂ hK₂.right x₂ hx₂
          have hfinish : (G0.induce ((Finset.univ : Finset V) : Set V)).Reachable
              ⟨x₂, Finset.mem_univ _⟩ ⟨x₁, Finset.mem_univ _⟩ → K₁ = K₂ := by
            intro hr0
            rw [hK1_eq, hK2_eq]
            have hx1_in0 : x₁ ∈ comp0 x₂ :=
              (mem_iterInducedNbh_iff_reachable G0 Finset.univ (Finset.mem_univ _)
                (Finset.mem_univ _)).mpr hr0
            exact iterInducedNbh_eq_of_mem G0 Finset.univ (Finset.mem_univ _) hx1_in0
          rcases hwalk_dich p with hr0 | ⟨hx2uv, hx1uv⟩
          · exact hfinish hr0
          · have hnotv : ∀ K x, K ≠ comp0 v → K = comp0 x →
                ¬ (G0.induce ((Finset.univ : Finset V) : Set V)).Reachable
                    ⟨x, Finset.mem_univ _⟩ ⟨v, Finset.mem_univ _⟩ := by
              intro K x hKne hKeq hrv
              have hmem : x ∈ comp0 v :=
                (mem_iterInducedNbh_iff_reachable G0 Finset.univ (Finset.mem_univ _)
                  (Finset.mem_univ _)).mpr hrv.symm
              exact hKne (hKeq.trans (iterInducedNbh_eq_of_mem G0 Finset.univ
                (Finset.mem_univ _) hmem))
            have hru1 := hx1uv.resolve_right (hnotv K₁ x₁ hK₁.left hK1_eq)
            have hru2 := hx2uv.resolve_right (hnotv K₂ x₂ hK₂.left hK2_eq)
            exact hfinish (hru2.trans hru1.symm)
        let liftComp : Finset V → Finset V := fun K =>
          if hne : K.Nonempty then comp1 hne.choose else ∅
        have hle_er : ((inducedCompFinsets G0 Finset.univ).erase (comp0 v)).card ≤
            (inducedCompFinsets G1 Finset.univ).card := by
          refine Finset.card_le_card_of_injOn liftComp ?_ ?_
          · intro K hK
            rw [Finset.mem_coe, Finset.mem_erase] at hK
            have hne := (mem_inducedCompFinsets_props G0 Finset.univ hK.right).left
            simp only [liftComp, hne, ↓reduceDIte]
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨hne.choose, Finset.mem_univ _, rfl⟩)
          · intro K₁ hK₁ K₂ hK₂ hEq
            rw [Finset.mem_coe] at hK₁ hK₂
            have hne1 := (mem_inducedCompFinsets_props G0 Finset.univ
              (Finset.mem_erase.mp hK₁).right).left
            have hne2 := (mem_inducedCompFinsets_props G0 Finset.univ
              (Finset.mem_erase.mp hK₂).right).left
            simp only [liftComp, hne1, hne2, ↓reduceDIte] at hEq
            exact hdrop_inj K₁ hK₁ K₂ hK₂ hne1.choose hne1.choose_spec
              hne2.choose hne2.choose_spec hEq
        have hv_mem : comp0 v ∈ inducedCompFinsets G0 Finset.univ :=
          Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
        have her := Finset.card_erase_add_one hv_mem
        omega
      rw [Finset.card_insert_of_notMem heE]
      have hG0c : (inducedCompFinsets
          (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) Finset.univ).card =
          (inducedCompFinsets G0 Finset.univ).card := rfl
      have hG1c : (inducedCompFinsets
          (SimpleGraph.fromEdgeSet ((insert s(u, v) E : Finset (Sym2 V)) : Set (Sym2 V)))
          Finset.univ).card = (inducedCompFinsets G1 Finset.univ).card := rfl
      rw [hG0c] at ih'
      rw [hG1c]
      omega

private lemma card_sub_one_le_edges_of_connected {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) :
    Fintype.card V - 1 ≤ H.edgeFinset.card := by
  classical
  have h1 := card_le_edges_add_comps H
  obtain ⟨v0⟩ := hconn.nonempty
  have hcomp_one : (inducedCompFinsets H Finset.univ).card = 1 := by
    have hcomp_eq : ∀ v : V, iterInducedNbh H Finset.univ (Finset.univ : Finset V).card {v} =
        Finset.univ := by
      intro v
      ext w
      simp only [Finset.mem_univ, iff_true]
      rw [mem_iterInducedNbh_iff_reachable H Finset.univ (Finset.mem_univ v) (Finset.mem_univ w)]
      obtain ⟨p⟩ := hconn v w
      let fHom : H →g H.induce ((Finset.univ : Finset V) : Set V) :=
        { toFun := fun x => ⟨x, Finset.mem_univ x⟩, map_rel' := fun h => h }
      exact (p.map fHom).reachable
    have hEq : inducedCompFinsets H Finset.univ = {Finset.univ} := by
      ext K
      simp only [inducedCompFinsets, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨v, hv⟩ => hv ▸ hcomp_eq v, fun hK => ⟨v0, hK ▸ hcomp_eq v0⟩⟩
    rw [hEq, Finset.card_singleton]
  omega

private lemma symmDiff_component_flip_one {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsEdgeMatching G M₁) (hM₂ : IsEdgeMatching G M₂)
    (Q : Finset V) (E_Q : Finset (Sym2 V))
    (hEQ_def : E_Q = (symmDiff M₁ M₂).filter fun e => ∀ v ∈ e, v ∈ Q)
    (hEQ_iff : ∀ e ∈ symmDiff M₁ M₂, (e ∈ E_Q ↔ ∃ v ∈ e, v ∈ Q)) :
    let M₁' := symmDiff M₁ E_Q
    let D₁ := Q.filter fun v => v ∈ matchedFinset M₁ ∧ v ∉ matchedFinset M₂
    let D₂ := Q.filter fun v => v ∈ matchedFinset M₂ ∧ v ∉ matchedFinset M₁
    IsEdgeMatching G M₁' ∧
    (∀ v : V, v ∈ matchedFinset M₁' ↔
      if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁) ∧
    2 * M₁'.card + D₁.card = 2 * M₁.card + D₂.card := by
  intro M₁' D₁ D₂
  have hinc : ∀ v : V, ∀ e : Sym2 V, v ∈ e →
      (e ∈ M₁' ↔ if v ∈ Q then e ∈ M₂ else e ∈ M₁) := by
    intro v e hve
    simp only [M₁', Finset.mem_symmDiff]
    by_cases hvQ : v ∈ Q
    · have hEQ_mem : e ∈ E_Q ↔ e ∈ symmDiff M₁ M₂ :=
        ⟨fun h => (Finset.mem_filter.mp (by rwa [hEQ_def] at h)).left,
          fun h => (hEQ_iff e h).mpr ⟨v, hve, hvQ⟩⟩
      simp only [hvQ, ite_true, hEQ_mem, Finset.mem_symmDiff]
      by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;> simp [h1, h2]
    · have hnotEQ : e ∉ E_Q := fun h => by
        rw [hEQ_def] at h; exact hvQ ((Finset.mem_filter.mp h).right v hve)
      simp only [hvQ, ite_false, hnotEQ, not_false_eq_true, and_true, false_and, or_false]
  have hM₁' : IsEdgeMatching G M₁' := by
    refine ⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩
    · rcases Finset.mem_symmDiff.mp he with ⟨he1, _⟩ | ⟨heEQ, _⟩
      · exact hM₁.left he1
      · rcases Finset.mem_symmDiff.mp (Finset.mem_filter.mp (by rwa [hEQ_def] at heEQ)).left with
          ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hM₁.left h1
        · exact hM₂.left h2
    · rw [hinc v e₁ hv1] at h1; rw [hinc v e₂ hv2] at h2
      by_cases hvQ : v ∈ Q <;> simp only [hvQ, ite_true, ite_false] at h1 h2
      · exact hM₂.right e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
      · exact hM₁.right e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
  have hcov : ∀ v : V, v ∈ matchedFinset M₁' ↔
      if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁ := fun v => by
    by_cases hvQ : v ∈ Q <;>
      simp only [hvQ, ite_true, ite_false, matchedFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] <;>
      exact ⟨fun ⟨e, he, hve⟩ =>
          ⟨e, by simpa only [hvQ, ite_true, ite_false] using (hinc v e hve).mp he, hve⟩,
        fun ⟨e, he, hve⟩ =>
          ⟨e, (hinc v e hve).mpr (by simpa only [hvQ, ite_true, ite_false] using he), hve⟩⟩
  have hcard : 2 * M₁'.card + D₁.card = 2 * M₁.card + D₂.card := by
    rw [← matchedFinset_card_eq_two_mul hM₁', ← matchedFinset_card_eq_two_mul hM₁]
    have hdisj1 : Disjoint (matchedFinset M₁') D₁ := Finset.disjoint_left.mpr fun v hv1 hvD => by
      rw [hcov v] at hv1; rw [Finset.mem_filter] at hvD
      simp only [hvD.left, ite_true] at hv1; exact hvD.right.right hv1
    have hdisj2 : Disjoint (matchedFinset M₁) D₂ :=
      Finset.disjoint_left.mpr fun v hv1 hvD => (Finset.mem_filter.mp hvD).right.right hv1
    have hunion : matchedFinset M₁' ∪ D₁ = matchedFinset M₁ ∪ D₂ := by
      ext v; simp only [Finset.mem_union, hcov v, D₁, D₂, Finset.mem_filter]
      by_cases hvQ : v ∈ Q <;> by_cases h1 : v ∈ matchedFinset M₁ <;>
        by_cases h2 : v ∈ matchedFinset M₂ <;> simp [hvQ, h1, h2]
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
  exact ⟨hM₁', hcov, hcard⟩

/-- Symmetric-difference component flip for two edge matchings `M₁, M₂` of `G`:
flipping `M₁` on a connected component `Q` of `H = fromEdgeSet (symmDiff M₁ M₂)` produces a valid
matching `M₁'` matching `M₂`'s vertices on `Q` and `M₁`'s vertices outside `Q`, with
`D₁(Q).card + D₂(Q).card ≤ 2` and `2 * M₁'.card + D₁(Q).card = 2 * M₁.card + D₂(Q).card`. -/
private lemma symmDiff_component_flip {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsEdgeMatching G M₁) (hM₂ : IsEdgeMatching G M₂) :
    let H : SimpleGraph V :=
      SimpleGraph.fromEdgeSet ((symmDiff M₁ M₂ : Finset (Sym2 V)) : Set (Sym2 V))
    ∀ [DecidableRel H.Adj], ∀ Q ∈ inducedCompFinsets H Finset.univ,
      let E_Q := (symmDiff M₁ M₂).filter fun e => ∀ v ∈ e, v ∈ Q
      let M₁' := symmDiff M₁ E_Q
      let M₂' := symmDiff M₂ E_Q
      let D₁ := Q.filter fun v => v ∈ matchedFinset M₁ ∧ v ∉ matchedFinset M₂
      let D₂ := Q.filter fun v => v ∈ matchedFinset M₂ ∧ v ∉ matchedFinset M₁
      IsEdgeMatching G M₁' ∧ IsEdgeMatching G M₂' ∧
      (∀ v : V, v ∈ matchedFinset M₁' ↔
        if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁) ∧
      (∀ v : V, v ∈ matchedFinset M₂' ↔
        if v ∈ Q then v ∈ matchedFinset M₁ else v ∈ matchedFinset M₂) ∧
      2 * M₁'.card + D₁.card = 2 * M₁.card + D₂.card ∧
      2 * M₂'.card + D₂.card = 2 * M₂.card + D₁.card ∧
      D₁.card + D₂.card ≤ 2 := by
  intro H _ Q hQ E_Q M₁' M₂' D₁ D₂
  have ⟨hQne, _, hQclosed, hQconn⟩ := mem_inducedCompFinsets_props H Finset.univ hQ
  have hsd_not_diag : ∀ e ∈ symmDiff M₁ M₂, ¬ e.IsDiag := by
    intro e he
    have heG : e ∈ G.edgeFinset := by
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hM₁.left h1
      · exact hM₂.left h2
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp heG)
  have hH_adj : ∀ u v : V, H.Adj u v ↔ s(u, v) ∈ symmDiff M₁ M₂ := by
    intro u v
    simp only [H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h => h.left, fun h => ⟨h, fun heq => ?_⟩⟩
    subst heq; exact hsd_not_diag s(u, u) h (Sym2.mk_isDiag_iff.mpr rfl)
  -- For e ∈ symmDiff M₁ M₂, e ∈ E_Q iff ∃ v ∈ e, v ∈ Q
  have hEQ_iff : ∀ e ∈ symmDiff M₁ M₂, (e ∈ E_Q ↔ ∃ v ∈ e, v ∈ Q) := by
    intro e he
    simp only [E_Q, Finset.mem_filter, he, true_and]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro hall; exact ⟨x, Sym2.mem_mk_left x y, hall x (Sym2.mem_mk_left x y)⟩
      · rintro ⟨w, hwe, hwQ⟩ z hze
        have hadj : H.Adj x y := (hH_adj x y).mpr he
        rcases Sym2.mem_iff.mp hwe with hw1 | hw1 <;> rcases Sym2.mem_iff.mp hze with hz1 | hz1
        · rw [hz1, ← hw1]; exact hwQ
        · rw [hz1]; exact hQclosed x (hw1 ▸ hwQ) y (Finset.mem_univ y) hadj
        · rw [hz1]; exact hQclosed y (hw1 ▸ hwQ) x (Finset.mem_univ x) hadj.symm
        · rw [hz1, ← hw1]; exact hwQ
  obtain ⟨hM₁', hcov1, hcard1⟩ := symmDiff_component_flip_one hM₁ hM₂ Q E_Q rfl hEQ_iff
  obtain ⟨hM₂', hcov2, hcard2⟩ := symmDiff_component_flip_one hM₂ hM₁ Q E_Q
    (by simp only [E_Q, symmDiff_comm]) (by simpa only [symmDiff_comm] using hEQ_iff)
  have hD_bound : D₁.card + D₂.card ≤ 2 := by
    classical
    let HQ := H.induce (Q : Set V)
    have hconn_edges := card_sub_one_le_edges_of_connected HQ hQconn
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges HQ
    have hcardQ : Fintype.card {x : V // x ∈ (Q : Set V)} = Q.card := by
      simp only [Finset.mem_coe, Fintype.card_coe]
    rw [hcardQ] at hconn_edges
    have hdeg_le2 : ∀ x : {v : V // v ∈ (Q : Set V)}, HQ.degree x ≤ 2 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let S1 := (HQ.neighborFinset x).filter fun y => s(x.val, y.val) ∈ M₁
      let S2 := (HQ.neighborFinset x).filter fun y => s(x.val, y.val) ∈ M₂
      have hsub : HQ.neighborFinset x ⊆ S1 ∪ S2 := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_union]
        rcases Finset.mem_symmDiff.mp ((hH_adj x.val y.val).mp hy) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨(HQ.mem_neighborFinset x y).mpr hy, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨(HQ.mem_neighborFinset x y).mpr hy, h2⟩)
      have hS_le : ∀ {M : Finset (Sym2 V)}, IsEdgeMatching G M →
          ((HQ.neighborFinset x).filter fun y => s(x.val, y.val) ∈ M).card ≤ 1 := fun hM =>
        Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ =>
          Subtype.ext (edgeMatching_eq_of_mk_mem hM
            (Finset.mem_filter.mp hy₁).right (Finset.mem_filter.mp hy₂).right)
      calc (HQ.neighborFinset x).card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
        _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
        _ ≤ 2 := by have h1 : S1.card ≤ 1 := hS_le hM₁; have h2 : S2.card ≤ 1 := hS_le hM₂; omega
    have hdeg_le1 : ∀ x : {v : V // v ∈ (Q : Set V)}, x.val ∈ D₁ ∪ D₂ → HQ.degree x ≤ 1 := by
      intro x hxD
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
      have h1 : s(x.val, y₁.val) ∈ symmDiff M₁ M₂ := (hH_adj x.val y₁.val).mp hy₁
      have h2 : s(x.val, y₂.val) ∈ symmDiff M₁ M₂ := (hH_adj x.val y₂.val).mp hy₂
      have hmem_of_not : ∀ {A B : Finset (Sym2 V)} {y : V},
          s(x.val, y) ∈ symmDiff A B → x.val ∉ matchedFinset B → s(x.val, y) ∈ A := by
        intro A B y hsd hnotB
        rcases Finset.mem_symmDiff.mp hsd with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact ha
        · exact False.elim (hnotB (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, s(x.val, y), hb, Sym2.mem_mk_left ..⟩))
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hxD
      rcases hxD with ⟨_, _, hnot2⟩ | ⟨_, _, hnot1⟩
      · exact Subtype.ext (edgeMatching_eq_of_mk_mem hM₁
          (hmem_of_not h1 hnot2) (hmem_of_not h2 hnot2))
      · exact Subtype.ext (edgeMatching_eq_of_mk_mem hM₂
          (hmem_of_not (symmDiff_comm M₁ M₂ ▸ h1) hnot1)
          (hmem_of_not (symmDiff_comm M₁ M₂ ▸ h2) hnot1))
    let DQ : Finset {v : V // v ∈ (Q : Set V)} := Finset.univ.filter fun x => x.val ∈ D₁ ∪ D₂
    have hDQ_card : DQ.card = D₁.card + D₂.card := by
      have hdisjD : Disjoint D₁ D₂ := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rw [Finset.mem_filter] at h1 h2; exact h2.right.right h1.right.left
      rw [← Finset.card_union_of_disjoint hdisjD]
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).right
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv
        have hvQ : v ∈ Q := by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hv
          exact hv.elim (fun h => h.left) (fun h => h.left)
        exact ⟨⟨v, hvQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hsum_le : ∑ x : ↥(Q : Set V), HQ.degree x + DQ.card ≤ 2 * Q.card := by
      have hpt : ∀ x : ↥(Q : Set V),
          HQ.degree x + (if x ∈ DQ then 1 else 0) ≤ 2 := by
        intro x
        by_cases hx : x ∈ DQ
        · simp only [hx, ite_true]
          have h1 := hdeg_le1 x (Finset.mem_filter.mp hx).right
          omega
        · simp only [hx, ite_false, Nat.add_zero]
          exact hdeg_le2 x
      calc ∑ x : ↥(Q : Set V), HQ.degree x + DQ.card
          = ∑ x : ↥(Q : Set V), HQ.degree x +
              ∑ x : ↥(Q : Set V), (if x ∈ DQ then 1 else 0) := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        _ = ∑ x : ↥(Q : Set V), (HQ.degree x + if x ∈ DQ then 1 else 0) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ _x : ↥(Q : Set V), 2 := Finset.sum_le_sum fun x _ => hpt x
        _ = 2 * Q.card := by
            rw [Finset.sum_const, Finset.card_univ, hcardQ, smul_eq_mul, Nat.mul_comm]
    rw [hsum, hDQ_card] at hsum_le
    have hQpos : 1 ≤ Q.card := Finset.card_pos.mpr hQne
    omega
  exact ⟨hM₁', hM₂', hcov1, hcov2, hcard1, hcard2, hD_bound⟩

private lemma gallai_partition_props {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (gallaiD G) (gallaiA G) ∧ Disjoint (gallaiD G) (gallaiC G) ∧
      Disjoint (gallaiA G) (gallaiC G) ∧ gallaiD G ∪ gallaiA G ∪ gallaiC G = Finset.univ ∧
      ∀ d ∈ gallaiD G, ∀ c ∈ gallaiC G, ¬ G.Adj d c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxD hxA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).left).right hxD
  · rw [Finset.disjoint_left]; intro x hxD hxC
    exact (Finset.mem_sdiff.mp hxC).right (Finset.mem_union_left _ hxD)
  · rw [Finset.disjoint_left]; intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxC).right (Finset.mem_union_right _ hxA)
  · ext x
    simp only [Finset.mem_union, gallaiC, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  · intro d hd c hc hadj
    have hnotDA : c ∉ gallaiD G ∪ gallaiA G := (Finset.mem_sdiff.mp hc).right
    have hcnotD : c ∉ gallaiD G := fun h => hnotDA (Finset.mem_union_left _ h)
    have hcA : c ∈ gallaiA G := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcnotD⟩, d, hd, hadj.symm⟩
    exact hnotDA (Finset.mem_union_right _ hcA)

private lemma mem_gallaiD_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ gallaiD G ↔ ∃ M : Finset (Sym2 V), IsMaxEdgeMatching G M ∧ v ∉ matchedFinset M := by
  simp only [gallaiD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨M, ⟨_, hmax⟩, hv⟩; exact ⟨M, hmax, hv⟩
  · rintro ⟨M, hmax, hv⟩; exact ⟨M, ⟨hmax.left.left, hmax⟩, hv⟩

private lemma sdiff_matchedFinset_eq_biUnion_gallaiD {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M) :
    Finset.univ \ matchedFinset M =
      (inducedCompFinsets G (gallaiD G)).biUnion fun K => K \ matchedFinset M := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hvM
    have hvD : v ∈ gallaiD G := (mem_gallaiD_iff G v).mpr ⟨M, hM, hvM⟩
    obtain ⟨K, hK, hvK⟩ := exists_unique_comp_of_mem G (gallaiD G) hvD
    exact ⟨K, hK, hvK, hvM⟩
  · rintro ⟨_, _, _, hvM⟩; exact hvM

/-- Base case of Edmonds–Gallai when `gallaiA G = ∅`: every component of `G[D]` is factor-critical
and odd, and `2 * ν(G) + |comp(D)| = |V|`. -/
private lemma edmonds_gallai_base {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : gallaiA G = ∅) :
    (∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card) ∧
    (2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card = Fintype.card V) := by
  classical
  -- Key claim: no max matching M misses 2 distinct vertices in the same component K of G[D]
  have hmiss_le_one : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      ∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
        ∀ x ∈ K, ∀ z ∈ K, x ∉ matchedFinset M → z ∉ matchedFinset M → x = z := by
    intro K hK
    have ⟨_, hKD, hKclosed, _⟩ := mem_inducedCompFinsets_props G (gallaiD G) hK
    -- By strong induction on BFS step count d with z ∈ iterInducedNbh G K d {x}
    suffices hdist : ∀ d : ℕ, ∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
        ∀ x ∈ K, ∀ z ∈ K, x ∉ matchedFinset M → z ∉ matchedFinset M →
          z ∈ iterInducedNbh G K d {x} → x = z by
      intro M hM x hx z hz hxM hzM
      have hreach : (G.induce (K : Set V)).Reachable ⟨x, hx⟩ ⟨z, hz⟩ :=
        (mem_inducedCompFinsets_props G (gallaiD G) hK).right.right.right.preconnected
          ⟨x, hx⟩ ⟨z, hz⟩
      have hmem_nbh : z ∈ iterInducedNbh G K K.card {x} :=
        (mem_iterInducedNbh_iff_reachable G K hx hz).mpr hreach
      exact hdist K.card M hM x hx z hz hxM hzM hmem_nbh
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro M hM x hx z hz hxM hzM hmem
      cases d with
      | zero =>
        simp only [iterInducedNbh, Finset.mem_singleton] at hmem
        exact hmem.symm
      | succ r =>
        by_contra hxz
        -- Unpack iterInducedNbh G K (r + 1) {x} = iterInducedNbh G K r (step {x})
        -- Either z ∈ iterInducedNbh G K r {x} (by ih), or ∃ y ∈ K, G.Adj x y and reach in r steps
        have hstep_union : ∀ (k : ℕ) (A : Finset V),
            iterInducedNbh G K k A = A.biUnion fun w => iterInducedNbh G K k {w} := by
          intro k
          induction k with
          | zero =>
            intro A; ext w
            simp only [iterInducedNbh, Finset.mem_biUnion, Finset.mem_singleton]
            exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨a, ha, hwa⟩ => hwa ▸ ha⟩
          | succ k ihk =>
            intro A
            rw [iterInducedNbh, ihk]
            ext w
            simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨a, ha | ⟨u, hu, haK, huadj⟩, hw⟩
              · refine ⟨a, ha, ?_⟩
                have hsub : iterInducedNbh G K k {a} ⊆ iterInducedNbh G K (k + 1) {a} := by
                  rw [iterInducedNbh]
                  exact iterInducedNbh_mono_init G K k Finset.subset_union_left
                exact hsub hw
              · refine ⟨u, hu, ?_⟩
                rw [iterInducedNbh]
                have hsub : {a} ⊆ ({u} ∪ ({u} : Finset V).biUnion fun u' =>
                    K.filter fun v => G.Adj u' v) := by
                  rw [Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_biUnion]
                  exact Or.inr ⟨u, Finset.mem_singleton_self u, Finset.mem_filter.mpr ⟨haK, huadj⟩⟩
                exact iterInducedNbh_mono_init G K k hsub hw
            · rintro ⟨u, hu, hw⟩
              have hw' : w ∈ iterInducedNbh G K k
                  ({u} ∪ ({u} : Finset V).biUnion fun u' => K.filter fun v => G.Adj u' v) := hw
              rw [ihk] at hw'
              rw [Finset.mem_biUnion] at hw'
              obtain ⟨a, ha, hwa⟩ := hw'
              rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion] at ha
              rcases ha with ha_eq | ⟨u', hu', hfa⟩
              · exact ⟨a, Or.inl (ha_eq ▸ hu), hwa⟩
              · rw [Finset.mem_singleton] at hu'
                rw [Finset.mem_filter] at hfa
                exact ⟨a, Or.inr ⟨u, hu, hfa.left, hu' ▸ hfa.right⟩, hwa⟩
        have hmem' : z ∈ ({x} ∪ ({x} : Finset V).biUnion fun u =>
            K.filter fun v => G.Adj u v).biUnion fun w => iterInducedNbh G K r {w} := by
          rw [← hstep_union r]; exact hmem
        rw [Finset.mem_biUnion] at hmem'
        obtain ⟨y, hy_step, hzy⟩ := hmem'
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion] at hy_step
        rcases hy_step with hyx | ⟨x', hx', hfy⟩
        · exact hxz (ih r (Nat.lt_succ_self r) M hM x hx z hz hxM hzM (hyx ▸ hzy))
        · rw [Finset.mem_singleton] at hx'
          rw [Finset.mem_filter] at hfy
          have hyK : y ∈ K := hfy.left
          have hxy : G.Adj x y := hx' ▸ hfy.right
          have hyM : y ∈ matchedFinset M := by
            by_contra hyNot
            have ⟨hM_ins, hnotM⟩ := isEdgeMatching_insert hM.left hxy hxM hyNot
            have hle := matching_card_le_max G hM_ins
            rw [Finset.card_insert_of_notMem hnotM, hM.right] at hle
            omega
          obtain ⟨N, hN, hyN⟩ := (mem_gallaiD_iff G y).mp (hKD hyK)
          let H := SimpleGraph.fromEdgeSet ((symmDiff M N : Finset (Sym2 V)) : Set (Sym2 V))
          obtain ⟨Q, hQ, hyQ⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ y)
          set E_Q := (symmDiff M N).filter fun e => ∀ v ∈ e, v ∈ Q
          set M' := symmDiff M E_Q
          set N' := symmDiff N E_Q
          obtain ⟨hM', hN', hcovM', _, hcardM', hcardN', hDle⟩ :=
            symmDiff_component_flip G hM.left hN.left Q hQ
          let D₁ := Q.filter fun v => v ∈ matchedFinset M ∧ v ∉ matchedFinset N
          let D₂ := Q.filter fun v => v ∈ matchedFinset N ∧ v ∉ matchedFinset M
          have hcardM'' : 2 * M'.card + D₁.card = 2 * M.card + D₂.card := hcardM'
          have hcardN'' : 2 * N'.card + D₂.card = 2 * N.card + D₁.card := hcardN'
          have hDle' : D₁.card + D₂.card ≤ 2 := hDle
          have hyD1 : y ∈ D₁ := Finset.mem_filter.mpr ⟨hyQ, hyM, hyN⟩
          have hD1_ge : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨y, hyD1⟩
          have hM'_le : M'.card ≤ maxMatchingSize G := matching_card_le_max G hM'
          have hN'_le : N'.card ≤ maxMatchingSize G := matching_card_le_max G hN'
          have hMeq : M.card = maxMatchingSize G := hM.right
          have hNeq : N.card = maxMatchingSize G := hN.right
          have hD1_eq : D₁.card = 1 := by omega
          have hD2_eq : D₂.card = 1 := by omega
          have hM'_max : IsMaxEdgeMatching G M' := ⟨hM', by omega⟩
          obtain ⟨t, htD2⟩ := Finset.card_pos.mp (by omega : 0 < D₂.card)
          have hD2_sing : D₂ = {t} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨htD2, fun w hw =>
              Finset.card_le_one.mp (le_of_eq hD2_eq) w hw t htD2⟩
          have hmiss_M' : ∀ v : V, v ∉ matchedFinset M → (v ∉ matchedFinset M' ↔ v ≠ t) := by
            intro v hvM
            rw [hcovM' v]
            by_cases hvQ : v ∈ Q
            · simp only [hvQ, ite_true]
              constructor
              · intro hvN hvt; subst hvt
                exact hvN (Finset.mem_filter.mp htD2).right.left
              · intro hne hvN
                have hvD2 : v ∈ D₂ := Finset.mem_filter.mpr ⟨hvQ, hvN, hvM⟩
                rw [hD2_sing, Finset.mem_singleton] at hvD2
                exact hne hvD2
            · simp only [hvQ, ite_false]
              refine ⟨fun _ hvt => hvQ (hvt ▸ (Finset.mem_filter.mp htD2).left), fun _ => hvM⟩
          have hy_miss_M' : y ∉ matchedFinset M' := by
            rw [hcovM' y]; simp only [hyQ, ite_true]; exact hyN
          by_cases htz : t = z
          · have hx_miss_M' : x ∉ matchedFinset M' := (hmiss_M' x hxM).mpr (htz ▸ hxz)
            have ⟨hM_ins, hnotM'⟩ := isEdgeMatching_insert hM'_max.left hxy hx_miss_M' hy_miss_M'
            have hle := matching_card_le_max G hM_ins
            rw [Finset.card_insert_of_notMem hnotM', hM'_max.right] at hle
            omega
          · have hz_miss_M' : z ∉ matchedFinset M' :=
              (hmiss_M' z hzM).mpr (Ne.symm htz)
            have hyz : y = z := ih r (Nat.lt_succ_self r) M' hM'_max y hyK z hz
              hy_miss_M' hz_miss_M' hzy
            exact hzM (hyz ▸ hyM)
  have hK_isolated :
      ∀ K ∈ inducedCompFinsets G (gallaiD G), ∀ u ∈ K, ∀ w : V, G.Adj u w → w ∈ K := by
    intro K hK u hu w hadj
    have ⟨_, hKD, hKclosed, _⟩ := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hwD : w ∈ gallaiD G := by
      by_contra hnotD
      have hwA : w ∈ gallaiA G := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnotD⟩, u, hKD hu, hadj.symm⟩
      rw [hA] at hwA; exact Finset.notMem_empty _ hwA
    exact hKclosed u hu w hwD hadj
  have hFC : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card := by
    intro K hK
    have ⟨hKne, hKD, _, _⟩ := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hFC_K : @IsFactorCritical _ _ _ (G.induce (K : Set V))
        (fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))) := by
      refine ⟨⟨⟨hKne.choose, hKne.choose_spec⟩⟩, fun v => ?_⟩
      obtain ⟨M, hM, hvM⟩ := (mem_gallaiD_iff G v.val).mp (hKD v.property)
      let MK := M.filter fun e => ∀ w ∈ e, w ∈ K
      have hMK_no_v : ∀ e ∈ MK, v.val ∉ e := fun e he hve =>
        hvM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).left, hve⟩)
      let liftV (w : V) (hwK : w ∈ K) (hwne : w ≠ v.val) :
          {x : {y : V // y ∈ (K : Set V)} //
            x ∈ ((Finset.univ.erase v : Finset {y : V // y ∈ (K : Set V)}) : Set _)} :=
        ⟨⟨w, hwK⟩, Finset.mem_erase.mpr ⟨fun h => hwne (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      let Msub : Finset (Sym2 {x : {y : V // y ∈ (K : Set V)} //
          x ∈ ((Finset.univ.erase v : Finset {y : V // y ∈ (K : Set V)}) : Set _)}) :=
        Finset.univ.filter fun e => e.map (fun x => x.val.val) ∈ MK
      refine ⟨Msub, ⟨?_, ?_⟩, ?_⟩
      · intro e he
        rw [Finset.mem_filter] at he
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset]
          have hmemM := (Finset.mem_filter.mp he.right).left
          have hmemG : s(a.val.val, b.val.val) ∈ G.edgeFinset := hM.left.left hmemM
          exact (SimpleGraph.mem_edgeFinset (G := G)).mp hmemG
      · intro e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩
        rw [Finset.mem_filter] at h1 h2
        have hinj : Function.Injective (fun x : {x : {y : V // y ∈ (K : Set V)} //
            x ∈ ((Finset.univ.erase v : Finset {y : V // y ∈ (K : Set V)}) : Set _)} =>
            x.val.val) :=
          fun a b h => Subtype.ext (Subtype.ext h)
        have hne' : e₁.map (fun x => x.val.val) ≠ e₂.map (fun x => x.val.val) :=
          fun h => hne (Sym2.map.injective hinj h)
        exact hM.left.right _ (Finset.mem_filter.mp h1.right).left
          _ (Finset.mem_filter.mp h2.right).left hne' w.val.val
          ⟨Sym2.mem_map.mpr ⟨w, hw1, rfl⟩, Sym2.mem_map.mpr ⟨w, hw2, rfl⟩⟩
      · ext x
        simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hxne : x.val.val ≠ v.val := fun h =>
          (Finset.mem_erase.mp x.property).left (Subtype.ext h)
        have hxM : x.val.val ∈ matchedFinset M := by
          by_contra hnot
          exact hxne (hmiss_le_one K hK M hM x.val.val x.val.property v.val v.property hnot hvM)
        rw [matchedFinset, Finset.mem_filter] at hxM
        obtain ⟨e, heM, hxe⟩ := hxM.right
        induction e using Sym2.ind with
        | _ a b =>
          have habG : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hM.left.left heM)
          have haK : a ∈ K := by
            rcases Sym2.mem_iff.mp hxe with hx_eq | hx_eq
            · exact hx_eq ▸ x.val.property
            · exact hK_isolated K hK b (hx_eq ▸ x.val.property) a habG.symm
          have hbK : b ∈ K := by
            rcases Sym2.mem_iff.mp hxe with hx_eq | hx_eq
            · exact hK_isolated K hK a (hx_eq ▸ x.val.property) b habG
            · exact hx_eq ▸ x.val.property
          have heMK : s(a, b) ∈ MK := Finset.mem_filter.mpr ⟨heM, fun w hw => by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          have hane : a ≠ v.val := fun h => hMK_no_v _ heMK (h ▸ Sym2.mem_mk_left a b)
          have hbne : b ≠ v.val := fun h => hMK_no_v _ heMK (h ▸ Sym2.mem_mk_right a b)
          refine ⟨s(liftV a haK hane, liftV b hbK hbne), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, heMK⟩, ?_⟩
          rw [Sym2.mem_iff]
          rcases Sym2.mem_iff.mp hxe with hx_eq | hx_eq
          · left; exact Subtype.ext (Subtype.ext hx_eq)
          · right; exact Subtype.ext (Subtype.ext hx_eq)
    refine ⟨hFC_K, ?_⟩
    obtain ⟨v0⟩ := hFC_K.left
    obtain ⟨M0, hM0⟩ := hFC_K.right v0
    have h2 : 2 * M0.card = Fintype.card {x : {y : V // y ∈ (K : Set V)} //
        x ∈ ((Finset.univ.erase v0 : Finset {y : V // y ∈ (K : Set V)}) : Set _)} := by
      have hcardM := matchedFinset_card_eq_two_mul hM0.left
      rw [hM0.right, Finset.card_univ] at hcardM
      exact hcardM.symm
    have hcard_er : Fintype.card {x : {y : V // y ∈ (K : Set V)} //
        x ∈ ((Finset.univ.erase v0 : Finset {y : V // y ∈ (K : Set V)}) : Set _)} =
        K.card - 1 := by
      have hcardK : Fintype.card ↥(K : Set V) = K.card := by
        rw [← Finset.card_univ]
        exact Finset.card_bij (fun x _ => x.val) (fun x _ => x.property)
          (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
      simp only [Finset.mem_coe, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v0),
        Finset.card_univ, hcardK]
    rw [hcard_er] at h2
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
    exact ⟨M0.card, by omega⟩
  refine ⟨hFC, ?_⟩
  obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
  have hmiss_each : ∀ K ∈ inducedCompFinsets G (gallaiD G), (K \ matchedFinset M).card = 1 := by
    intro K hK
    have hodd := (hFC K hK).right
    have hle1 : (K \ matchedFinset M).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx z hz
      rw [Finset.mem_sdiff] at hx hz
      exact hmiss_le_one K hK M hM x hx.left z hz.left hx.right hz.right
    have hne0 : (K \ matchedFinset M).card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      let MK := M.filter fun e => ∀ w ∈ e, w ∈ K
      have hMK_m : IsEdgeMatching G MK :=
        ⟨Finset.Subset.trans (Finset.filter_subset ..) hM.left.left,
          fun e₁ h1 e₂ h2 => hM.left.right e₁ (Finset.mem_filter.mp h1).left
            e₂ (Finset.mem_filter.mp h2).left⟩
      have hcovK : matchedFinset MK = K := by
        ext w
        simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, MK]
        constructor
        · rintro ⟨e, ⟨_, hall⟩, hwe⟩; exact hall w hwe
        · intro hwK
          have hwM := h0 hwK
          rw [matchedFinset, Finset.mem_filter] at hwM
          obtain ⟨e, heM, hwe⟩ := hwM.right
          refine ⟨e, ⟨heM, fun z hze => ?_⟩, hwe⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hM.left.left heM)
            rcases Sym2.mem_iff.mp hwe with hw1 | hw1 <;> rcases Sym2.mem_iff.mp hze with hz1 | hz1
            · rw [hz1, ← hw1]; exact hwK
            · rw [hz1]; exact hK_isolated K hK a (hw1 ▸ hwK) b hab
            · rw [hz1]; exact hK_isolated K hK b (hw1 ▸ hwK) a hab.symm
            · rw [hz1, ← hw1]; exact hwK
      have hev := matchedFinset_card_eq_two_mul hMK_m
      rw [hcovK] at hev
      obtain ⟨q, hq⟩ := hodd
      omega
    omega
  -- Every vertex outside gallaiD G is matched by M
  have hunm_card : (Finset.univ \ matchedFinset M).card =
      (inducedCompFinsets G (gallaiD G)).card := by
    rw [sdiff_matchedFinset_eq_biUnion_gallaiD G hM, Finset.card_biUnion]
    · trans ∑ _K ∈ inducedCompFinsets G (gallaiD G), 1
      · exact Finset.sum_congr rfl fun K hK => hmiss_each K hK
      · rw [Finset.sum_const, smul_eq_mul, mul_one]
    · intro K₁ hK₁ K₂ hK₂ hne
      exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne)
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchedFinset M))
  rw [Finset.card_univ, hunm_card, matchedFinset_card_eq_two_mul hM.left, hM.right] at hsdiff
  omega

/-- **Schrijver's Stability Lemma** (after [Schrijver2003], Vol. A, §24.4b): deleting any vertex
`a ∈ gallaiA G` drops `maxMatchingSize` by `1` and preserves `gallaiD` verbatim. -/
private lemma schrijver_stability {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (ha : a ∈ gallaiA G)
    (G' : SimpleGraph {v : V // v ∈ (Finset.univ.erase a : Finset V)})
    [DecidableRel G'.Adj] (hG' : G' = G.induce ((Finset.univ.erase a : Finset V) : Set V)) :
    maxMatchingSize G' + 1 = maxMatchingSize G ∧
    ∀ x : {v : V // v ∈ (Finset.univ.erase a : Finset V)}, x ∈ gallaiD G' ↔ x.val ∈ gallaiD G := by
  classical
  have hG'_adj : ∀ x y : {v : V // v ∈ (Finset.univ.erase a : Finset V)},
      G'.Adj x y ↔ G.Adj x.val y.val := fun x y => by rw [hG']; rfl
  have hanotD : a ∉ gallaiD G := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).left).right
  obtain ⟨d0, hd0D, had0⟩ := (Finset.mem_filter.mp ha).right
  let embEdge : Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hlift_M : ∀ M' : Finset (Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)}),
      IsEdgeMatching G' M' →
      IsEdgeMatching G (M'.map embEdge) ∧ (M'.map embEdge).card = M'.card ∧
      a ∉ matchedFinset (M'.map embEdge) ∧
      ∀ x : {v : V // v ∈ (Finset.univ.erase a : Finset V)},
        x.val ∈ matchedFinset (M'.map embEdge) ↔ x ∈ matchedFinset M' := by
    intro M' hM'
    refine ⟨⟨?_, ?_⟩, Finset.card_map embEdge, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      induction e' using Sym2.ind with
      | _ x y =>
        have hxy : G'.Adj x y := SimpleGraph.mem_edgeFinset.mp (hM'.left he')
        exact SimpleGraph.mem_edgeFinset.mpr ((hG'_adj x y).mp hxy)
    · intro e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
      rw [Finset.mem_map] at h1 h2
      obtain ⟨e₁', he₁', rfl⟩ := h1
      obtain ⟨e₂', he₂', rfl⟩ := h2
      obtain ⟨x, hx1, rfl⟩ := Sym2.mem_map.mp hv1
      obtain ⟨y, hy2, hyx⟩ := Sym2.mem_map.mp hv2
      have hxy : y = x := Subtype.ext hyx
      exact hM'.right e₁' he₁' e₂' he₂' (fun h => hne (h ▸ rfl)) x ⟨hx1, hxy ▸ hy2⟩
    · intro haM
      rw [matchedFinset, Finset.mem_filter] at haM
      obtain ⟨e, he, hae⟩ := haM.right
      rw [Finset.mem_map] at he
      obtain ⟨e', _, rfl⟩ := he
      obtain ⟨x, _, hxa⟩ := Sym2.mem_map.mp hae
      exact (Finset.mem_erase.mp x.property).left hxa
    · intro x
      simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, hxe⟩
        obtain ⟨y, hye', hyx⟩ := Sym2.mem_map.mp hxe
        have hEq : y = x := Subtype.ext hyx
        exact ⟨e', he', hEq ▸ hye'⟩
      · rintro ⟨e', he', hxe'⟩
        exact ⟨embEdge e', ⟨e', he', rfl⟩, Sym2.mem_map.mpr ⟨x, hxe', rfl⟩⟩
  have hrestrict_M : ∀ M : Finset (Sym2 V), IsEdgeMatching G M → a ∉ matchedFinset M →
      ∃ M' : Finset (Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)}),
        IsEdgeMatching G' M' ∧ M'.map embEdge = M := by
    intro M hM haM
    let M' : Finset (Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)}) :=
      Finset.univ.filter fun e' => embEdge e' ∈ M
    refine ⟨M', ⟨?_, ?_⟩, ?_⟩
    · intro e' he'
      rw [Finset.mem_filter] at he'
      induction e' using Sym2.ind with
      | _ x y =>
        have hmemG : s(x.val, y.val) ∈ G.edgeFinset := hM.left he'.right
        exact SimpleGraph.mem_edgeFinset.mpr
          ((hG'_adj x y).mpr (SimpleGraph.mem_edgeFinset.mp hmemG))
    · intro e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩
      rw [Finset.mem_filter] at h1 h2
      exact hM.right _ h1.right _ h2.right (fun h => hne (embEdge.injective h)) x.val
        ⟨Sym2.mem_map.mpr ⟨x, hx1, rfl⟩, Sym2.mem_map.mpr ⟨x, hx2, rfl⟩⟩
    · ext e
      simp only [Finset.mem_map, M', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro heM
        induction e using Sym2.ind with
        | _ u v =>
          have hune : u ≠ a := fun h => haM (Finset.mem_filter.mpr
            ⟨Finset.mem_univ a, s(u, v), heM, h ▸ Sym2.mem_mk_left u v⟩)
          have hvne : v ≠ a := fun h => haM (Finset.mem_filter.mpr
            ⟨Finset.mem_univ a, s(u, v), heM, h ▸ Sym2.mem_mk_right u v⟩)
          refine ⟨s(⟨u, Finset.mem_erase.mpr ⟨hune, Finset.mem_univ _⟩⟩,
            ⟨v, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ _⟩⟩), heM, rfl⟩
  have hrestrict_max : ∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
      ∃ ea ∈ M, ∃ M' : Finset (Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)}),
        IsEdgeMatching G' M' ∧ M'.map embEdge = M.erase ea := by
    intro M hM
    have haM : a ∈ matchedFinset M := by
      by_contra hnot; exact hanotD ((mem_gallaiD_iff G a).mpr ⟨M, hM, hnot⟩)
    obtain ⟨ea, heaM, haea⟩ := (Finset.mem_filter.mp haM).right
    have hMer : IsEdgeMatching G (M.erase ea) :=
      edgeMatching_subset hM.left (Finset.erase_subset ..)
    have ha_not_er : a ∉ matchedFinset (M.erase ea) := by
      intro hmem
      obtain ⟨e', he', hae'⟩ := (Finset.mem_filter.mp hmem).right
      rw [Finset.mem_erase] at he'
      exact hM.left.right e' he'.right ea heaM he'.left a ⟨hae', haea⟩
    obtain ⟨M', hM', hM'eq⟩ := hrestrict_M (M.erase ea) hMer ha_not_er
    exact ⟨ea, heaM, M', hM', hM'eq⟩
  have hnu : maxMatchingSize G' + 1 = maxMatchingSize G := by
    obtain ⟨M', hM'⟩ := exists_isMaxEdgeMatching G'
    have ⟨hMl, hMlcard, haMl, _⟩ := hlift_M M' hM'.left
    have hle : maxMatchingSize G' ≤ maxMatchingSize G := by
      rw [← hM'.right, ← hMlcard]; exact matching_card_le_max G hMl
    have hlt : maxMatchingSize G' < maxMatchingSize G := by
      by_contra hge
      have heq : maxMatchingSize G' = maxMatchingSize G := by omega
      have hcard_eq : (M'.map embEdge).card = maxMatchingSize G := by
        rw [hMlcard, hM'.right, heq]
      exact hanotD ((mem_gallaiD_iff G a).mpr ⟨M'.map embEdge, ⟨hMl, hcard_eq⟩, haMl⟩)
    obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
    obtain ⟨ea, heaM, M0', hM0', hM0eq⟩ := hrestrict_max M hM
    have hcard_er : M0'.card = maxMatchingSize G - 1 := by
      have h1 : (M0'.map embEdge).card = M0'.card := Finset.card_map embEdge
      rw [hM0eq, Finset.card_erase_of_mem heaM, hM.right] at h1
      exact h1.symm
    have hge' := matching_card_le_max G' hM0'
    omega
  refine ⟨hnu, fun x => ⟨fun hxD' => ?_, fun hxD => ?_⟩⟩
  · by_cases hxd : x.val = d0
    · exact hxd ▸ hd0D
    obtain ⟨M1', hM1', hxM1'⟩ := (mem_gallaiD_iff G' x).mp hxD'
    have ⟨hM1, hM1card, haM1, hcov1⟩ := hlift_M M1' hM1'.left
    set M1 := M1'.map embEdge
    have hM1_sz : M1.card = maxMatchingSize G - 1 := by rw [hM1card, hM1'.right]; omega
    have hxM1 : x.val ∉ matchedFinset M1 := fun h => hxM1' ((hcov1 x).mp h)
    obtain ⟨M2, hM2, hd0M2⟩ := (mem_gallaiD_iff G d0).mp hd0D
    let H := SimpleGraph.fromEdgeSet ((symmDiff M1 M2 : Finset (Sym2 V)) : Set (Sym2 V))
    obtain ⟨P, hP, haP⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ a)
    obtain ⟨hM1P, hM2P, hcov1P, _, hcard1P, hcard2P, hDP_le⟩ :=
      symmDiff_component_flip G hM1 hM2.left P hP
    let D1P := P.filter fun v => v ∈ matchedFinset M1 ∧ v ∉ matchedFinset M2
    let D2P := P.filter fun v => v ∈ matchedFinset M2 ∧ v ∉ matchedFinset M1
    have hother_le : ∀ Q ∈ inducedCompFinsets H Finset.univ, Q ≠ P →
        (Q.filter fun v => v ∈ matchedFinset M2 ∧ v ∉ matchedFinset M1).card ≤
          (Q.filter fun v => v ∈ matchedFinset M1 ∧ v ∉ matchedFinset M2).card := by
      intro Q hQ hQne
      have ha_notQ : a ∉ Q := fun haQ =>
        Finset.disjoint_left.mp (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP hQne)
          haQ haP
      obtain ⟨hM1Q, _, hcov1Q, _, hcard1Q, _, _⟩ := symmDiff_component_flip G hM1 hM2.left Q hQ
      have ha_notM1Q :
          a ∉ matchedFinset (symmDiff M1 ((symmDiff M1 M2).filter fun e => ∀ v ∈ e, v ∈ Q)) := by
        rw [hcov1Q a]; simp only [ha_notQ, ite_false]; exact haM1
      obtain ⟨MQ', hMQ', hMQeq⟩ := hrestrict_M _ hM1Q ha_notM1Q
      have hMQle : MQ'.card ≤ maxMatchingSize G' := matching_card_le_max G' hMQ'
      have hcard_eq :
          MQ'.card = (symmDiff M1 ((symmDiff M1 M2).filter fun e => ∀ v ∈ e, v ∈ Q)).card := by
        rw [← Finset.card_map embEdge, hMQeq]
      omega
    have hall_le : ∀ Q ∈ inducedCompFinsets H Finset.univ,
        (Q.filter fun v => v ∈ matchedFinset M1 ∧ v ∉ matchedFinset M2).card ≤
          (Q.filter fun v => v ∈ matchedFinset M2 ∧ v ∉ matchedFinset M1).card := by
      intro Q hQ
      obtain ⟨_, hM2Q, _, _, _, hcard2Q, _⟩ := symmDiff_component_flip G hM1 hM2.left Q hQ
      have hle := matching_card_le_max G hM2Q
      have hM2eq := hM2.right
      omega
    have hsum_diff : ∑ Q ∈ inducedCompFinsets H Finset.univ,
        (Q.filter fun v => v ∈ matchedFinset M2 ∧ v ∉ matchedFinset M1).card =
        ∑ Q ∈ inducedCompFinsets H Finset.univ,
          (Q.filter fun v => v ∈ matchedFinset M1 ∧ v ∉ matchedFinset M2).card + 2 := by
      have hsum_filter : ∀ (A B : Finset V),
          ∑ Q ∈ inducedCompFinsets H Finset.univ, (Q.filter fun v => v ∈ A ∧ v ∉ B).card =
            (A \ B).card := by
        intro A B
        have hbiU : A \ B = (inducedCompFinsets H Finset.univ).biUnion fun Q =>
            Q.filter fun v => v ∈ A ∧ v ∉ B := by
          have hU := inducedCompFinsets_biUnion H Finset.univ
          ext v
          rw [Finset.mem_sdiff, Finset.mem_biUnion]
          constructor
          · intro hv
            have hvU : v ∈ (inducedCompFinsets H Finset.univ).biUnion id := by
              rw [hU]; exact Finset.mem_univ v
            obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.mp hvU
            exact ⟨Q, hQ, Finset.mem_filter.mpr ⟨hvQ, hv⟩⟩
          · rintro ⟨_, _, hv⟩; exact (Finset.mem_filter.mp hv).right
        rw [hbiU, Finset.card_biUnion]
        intro Q₁ hQ₁ Q₂ hQ₂ hne
        exact Disjoint.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
          (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q₁ hQ₁ Q₂ hQ₂ hne)
      rw [hsum_filter, hsum_filter]
      have hc1 := Finset.card_sdiff_add_card_inter (matchedFinset M1) (matchedFinset M2)
      have hc2 := Finset.card_sdiff_add_card_inter (matchedFinset M2) (matchedFinset M1)
      rw [Finset.inter_comm] at hc2
      rw [matchedFinset_card_eq_two_mul hM1] at hc1
      rw [matchedFinset_card_eq_two_mul hM2.left, hM2.right] at hc2
      omega
    have hrest_eq : ∑ Q ∈ (inducedCompFinsets H Finset.univ).erase P,
        (Q.filter fun v => v ∈ matchedFinset M2 ∧ v ∉ matchedFinset M1).card =
        ∑ Q ∈ (inducedCompFinsets H Finset.univ).erase P,
          (Q.filter fun v => v ∈ matchedFinset M1 ∧ v ∉ matchedFinset M2).card := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.mem_erase] at hQ
      exact le_antisymm (hother_le Q hQ.right hQ.left) (hall_le Q hQ.right)
    have hDP_diff : D2P.card = D1P.card + 2 := by
      rw [← Finset.add_sum_erase _ _ hP, ← Finset.add_sum_erase _ _ hP, hrest_eq] at hsum_diff
      change D2P.card + _ = D1P.card + _ + 2 at hsum_diff
      omega
    have hDP_le' : D1P.card + D2P.card ≤ 2 := hDP_le
    have hD1P0 : D1P.card = 0 := by omega
    have hD2P2 : D2P.card = 2 := by omega
    -- If x.val ∉ P, flipping M1 on P gives a max matching of G still missing x.val!
    by_cases hxP : x.val ∈ P
    · -- x.val ∈ P; now look at d0 ∉ matchedFinset M2
      have hfinish : ∀ M0 : Finset (Sym2 V), IsEdgeMatching G M0 →
          M0.card = maxMatchingSize G - 1 →
          a ∉ matchedFinset M0 → d0 ∉ matchedFinset M0 → x.val ∉ matchedFinset M0 →
          x.val ∈ gallaiD G := by
        intro M0 hM0 hM0card ha0 hd0 hx0
        have ⟨hins, hnot_in⟩ := isEdgeMatching_insert hM0 had0 ha0 hd0
        refine (mem_gallaiD_iff G x.val).mpr ⟨insert s(a, d0) M0, ⟨hins, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hnot_in, hM0card]; omega
        · intro hx_in
          obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hx_in).right
          rcases Finset.mem_insert.mp he with rfl | he
          · rcases Sym2.mem_iff.mp hxe with hxa | hxd'
            · exact (Finset.mem_erase.mp x.property).left hxa
            · exact hxd hxd'
          · exact hx0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hxe⟩)
      by_cases hd0M1 : d0 ∈ matchedFinset M1
      · obtain ⟨Q, hQ, hd0Q⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ d0)
        have hQneP : Q ≠ P := by
          intro heq
          have hd0D1P : d0 ∈ D1P := Finset.mem_filter.mpr ⟨heq ▸ hd0Q, hd0M1, hd0M2⟩
          have hpos := Finset.card_pos.mpr ⟨d0, hd0D1P⟩
          omega
        have ha_notQ : a ∉ Q := fun haQ =>
          Finset.disjoint_left.mp
            (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP hQneP) haQ haP
        have hx_notQ : x.val ∉ Q := fun hxQ =>
          Finset.disjoint_left.mp
            (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP hQneP) hxQ hxP
        obtain ⟨hM1Q, _, hcov1Q, _, hcard1Q, _, _⟩ := symmDiff_component_flip G hM1 hM2.left Q hQ
        set M1Q := symmDiff M1 ((symmDiff M1 M2).filter fun e => ∀ v ∈ e, v ∈ Q)
        have hD1Q_eq_D2Q : (Q.filter fun v => v ∈ matchedFinset M2 ∧ v ∉ matchedFinset M1).card =
            (Q.filter fun v => v ∈ matchedFinset M1 ∧ v ∉ matchedFinset M2).card :=
          le_antisymm (hother_le Q hQ hQneP) (hall_le Q hQ)
        have hM1Q_card : M1Q.card = maxMatchingSize G - 1 := by omega
        have hd0_not : d0 ∉ matchedFinset M1Q := by
          rw [hcov1Q d0]; simp only [hd0Q, ite_true]; exact hd0M2
        have ha_not : a ∉ matchedFinset M1Q := by
          rw [hcov1Q a]; simp only [ha_notQ, ite_false]; exact haM1
        have hx_not : x.val ∉ matchedFinset M1Q := by
          rw [hcov1Q x.val]; simp only [hx_notQ, ite_false]; exact hxM1
        exact hfinish M1Q hM1Q hM1Q_card ha_not hd0_not hx_not
      · exact hfinish M1 hM1 hM1_sz haM1 hd0M1 hxM1
    · set M1P := symmDiff M1 ((symmDiff M1 M2).filter fun e => ∀ v ∈ e, v ∈ P)
      have hcard1P' : 2 * M1P.card + D1P.card = 2 * M1.card + D2P.card := hcard1P
      refine (mem_gallaiD_iff G x.val).mpr ⟨M1P, ⟨hM1P, by omega⟩, ?_⟩
      rw [hcov1P x.val]; simp only [hxP, ite_false]; exact hxM1
  · -- Forward inclusion: x.val ∈ gallaiD G → x ∈ gallaiD G'
    obtain ⟨M, hM, hxM⟩ := (mem_gallaiD_iff G x.val).mp hxD
    obtain ⟨ea, heaM, M', hM', hM'eq⟩ := hrestrict_max M hM
    have hM'card : M'.card = maxMatchingSize G' := by
      have h1 : (M'.map embEdge).card = M'.card := Finset.card_map embEdge
      rw [hM'eq, Finset.card_erase_of_mem heaM, hM.right] at h1
      omega
    refine (mem_gallaiD_iff G' x).mpr ⟨M', ⟨hM', hM'card⟩, fun hxM' => ?_⟩
    have hx_er : x.val ∈ matchedFinset (M.erase ea) := by
      rw [← hM'eq]; exact (hlift_M M' hM').right.right.right x |>.mpr hxM'
    rw [matchedFinset, Finset.mem_filter] at hx_er
    obtain ⟨e, he, hxe⟩ := hx_er.right
    exact hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, Finset.mem_of_mem_erase he, hxe⟩)

private lemma card_subtype_erase_univ {W : Type u} [Fintype W] [DecidableEq W] (u : W)
    [Fintype {x : W // x ∈ (Finset.univ.erase u : Finset W)}] :
    Fintype.card {x : W // x ∈ (Finset.univ.erase u : Finset W)} = Fintype.card W - 1 := by
  rw [← Finset.card_univ]
  have hbij : (Finset.univ : Finset {x : W // x ∈ (Finset.univ.erase u : Finset W)}).card =
      (Finset.univ.erase u : Finset W).card :=
    Finset.card_bij (fun x _ => x.val) (fun x _ => x.property)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

private lemma isFactorCritical_of_iso {W₁ W₂ : Type u} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (e : W₁ ≃ W₂) (hadj : ∀ x y : W₁, H₁.Adj x y ↔ H₂.Adj (e x) (e y))
    (hFC : IsFactorCritical H₁) : IsFactorCritical H₂ := by
  refine ⟨⟨e hFC.left.some⟩, fun v => ?_⟩
  let u := e.symm v
  obtain ⟨M₁, hM₁⟩ := hFC.right u
  let liftU : {x : W₁ // x ∈ (Finset.univ.erase u : Finset W₁)} →
      {y : W₂ // y ∈ (Finset.univ.erase v : Finset W₂)} := fun x =>
    ⟨e x.val, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.property).left
      (by rw [← e.symm_apply_apply x.val, h]), Finset.mem_univ _⟩⟩
  have hlift_inj : Function.Injective liftU := fun a b h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  let emb : Sym2 _ ↪ Sym2 _ := ⟨Sym2.map liftU, Sym2.map.injective hlift_inj⟩
  have hM₂_valid : @IsEdgeMatching _ _ (H₂.induce ((Finset.univ.erase v : Finset W₂) : Set W₂))
      (fun a b => inferInstanceAs (Decidable (H₂.Adj a.val b.val))) (M₁.map emb) := by
    refine ⟨fun ed hed => ?_, fun e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩ => ?_⟩
    · rw [Finset.mem_map] at hed; obtain ⟨e', he', rfl⟩ := hed
      induction e' using Sym2.ind with
      | _ x y =>
        have hxy : H₁.Adj x.val y.val := SimpleGraph.mem_edgeFinset.mp (hM₁.left.left he')
        exact SimpleGraph.mem_edgeFinset.mpr ((hadj x.val y.val).mp hxy)
    · rw [Finset.mem_map] at h1 h2
      obtain ⟨e₁', he₁', rfl⟩ := h1; obtain ⟨e₂', he₂', rfl⟩ := h2
      obtain ⟨x₁, hx₁, hxw1⟩ := Sym2.mem_map.mp hw1
      obtain ⟨x₂, hx₂, hxw2⟩ := Sym2.mem_map.mp hw2
      have hxEq : x₂ = x₁ := hlift_inj (hxw2.trans hxw1.symm)
      exact hM₁.left.right e₁' he₁' e₂' he₂' (fun h => hne (h ▸ rfl)) x₁ ⟨hx₁, hxEq ▸ hx₂⟩
  refine ⟨M₁.map emb, hM₂_valid, Finset.eq_univ_of_card _ ?_⟩
  have h2M₁ :
      2 * M₁.card = Fintype.card ↥((Finset.univ.erase u : Finset W₁) : Set W₁) := by
    have hcardM := matchedFinset_card_eq_two_mul hM₁.left
    rw [hM₁.right, Finset.card_univ] at hcardM
    exact hcardM.symm
  rw [matchedFinset_card_eq_two_mul hM₂_valid, Finset.card_map, h2M₁]
  have hcardW : Fintype.card W₁ = Fintype.card W₂ := Fintype.card_congr e
  have hc1 : Fintype.card ↥((Finset.univ.erase u : Finset W₁) : Set W₁) = Fintype.card W₁ - 1 :=
    card_subtype_erase_univ u
  have hc2 : Fintype.card ↥((Finset.univ.erase v : Finset W₂) : Set W₂) = Fintype.card W₂ - 1 :=
    card_subtype_erase_univ v
  rw [hc1, hc2, hcardW]

private lemma edmonds_gallai_ind_step {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a : W} (haA : a ∈ gallaiA H)
    (hIH : ∀ {W' : Type u} [Fintype W'] [DecidableEq W']
      (G' : SimpleGraph W') [DecidableRel G'.Adj], (gallaiA G').card + 1 = (gallaiA H).card →
      (∀ K' ∈ inducedCompFinsets G' (gallaiD G'),
        (letI : DecidableRel (G'.induce (K' : Set W')).Adj :=
          fun a b => inferInstanceAs (Decidable (G'.Adj a.val b.val))
         IsFactorCritical (G'.induce (K' : Set W'))) ∧ Odd K'.card) ∧
      (2 * maxMatchingSize G' + (inducedCompFinsets G' (gallaiD G')).card =
        Fintype.card W' + (gallaiA G').card)) :
    (∀ K ∈ inducedCompFinsets H (gallaiD H),
      (letI : DecidableRel (H.induce (K : Set W)).Adj :=
        fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
       IsFactorCritical (H.induce (K : Set W))) ∧ Odd K.card) ∧
    (2 * maxMatchingSize H + (inducedCompFinsets H (gallaiD H)).card =
      Fintype.card W + (gallaiA H).card) := by
  suffices hstep : ∀ (H' : SimpleGraph {v : W // v ∈ (Finset.univ.erase a : Finset W)})
      [DecidableRel H'.Adj],
      H' = H.induce ((Finset.univ.erase a : Finset W) : Set W) →
      (∀ K ∈ inducedCompFinsets H (gallaiD H),
        (letI : DecidableRel (H.induce (K : Set W)).Adj :=
          fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
         IsFactorCritical (H.induce (K : Set W))) ∧ Odd K.card) ∧
      (2 * maxMatchingSize H + (inducedCompFinsets H (gallaiD H)).card =
        Fintype.card W + (gallaiA H).card) from
    @hstep (H.induce ((Finset.univ.erase a : Finset W) : Set W))
      (fun x y => inferInstanceAs (Decidable (H.Adj x.val y.val))) rfl
  intro H' _ hH'
  have hH'_adj : ∀ x y : {v : W // v ∈ (Finset.univ.erase a : Finset W)},
      H'.Adj x y ↔ H.Adj x.val y.val := fun x y => by rw [hH']; rfl
  have ⟨hnu, hD_iff⟩ := schrijver_stability H haA H' hH'
  have hanotD : a ∉ gallaiD H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).left).right
  have hA_iff : ∀ x : {v : W // v ∈ (Finset.univ.erase a : Finset W)},
      x ∈ gallaiA H' ↔ x.val ∈ (gallaiA H).erase a := by
    intro x
    simp only [gallaiA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨hxnotD', d, hdD', hadj⟩
      exact ⟨(Finset.mem_erase.mp x.property).left, fun h => hxnotD' ((hD_iff x).mpr h),
        d.val, (hD_iff d).mp hdD', (hH'_adj x d).mp hadj⟩
    · rintro ⟨_, hxnotD, d, hdD, hadj⟩
      have hdne : d ≠ a := fun h => hanotD (h ▸ hdD)
      let d' : {v : W // v ∈ (Finset.univ.erase a : Finset W)} :=
        ⟨d, Finset.mem_erase.mpr ⟨hdne, Finset.mem_univ d⟩⟩
      exact ⟨fun h => hxnotD ((hD_iff x).mp h), d', (hD_iff d').mpr hdD, (hH'_adj x d').mpr hadj⟩
  have hA'_card : (gallaiA H').card + 1 = (gallaiA H).card := by
    have hbij : (gallaiA H').card = ((gallaiA H).erase a).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact (hA_iff x).mp hx
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro v hv
        have hvne : v ≠ a := (Finset.mem_erase.mp hv).left
        refine ⟨⟨v, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩⟩, (hA_iff _).mpr hv, rfl⟩
    rw [hbij, Finset.card_erase_add_one haA]
  have ⟨hFC', hTB'⟩ := hIH H' hA'_card
  have hcomp_lift : ∀ x : {v : W // v ∈ (Finset.univ.erase a : Finset W)},
      x ∈ gallaiD H' →
      (iterInducedNbh H' (gallaiD H') (gallaiD H').card {x}).image Subtype.val =
        iterInducedNbh H (gallaiD H) (gallaiD H).card {x.val} := by
    intro x hxD'
    have hxD : x.val ∈ gallaiD H := (hD_iff x).mp hxD'
    ext w
    simp only [Finset.mem_image]
    by_cases hwD : w ∈ gallaiD H
    · have hwne : w ≠ a := fun h => hanotD (h ▸ hwD)
      let w' : {v : W // v ∈ (Finset.univ.erase a : Finset W)} :=
        ⟨w, Finset.mem_erase.mpr ⟨hwne, Finset.mem_univ w⟩⟩
      have hwD' : w' ∈ gallaiD H' := (hD_iff w').mpr hwD
      rw [mem_iterInducedNbh_iff_reachable H (gallaiD H) hxD hwD]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyEq : y = w' := Subtype.ext rfl
        rw [hyEq] at hy
        have hr' := (mem_iterInducedNbh_iff_reachable H' (gallaiD H') hxD' hwD').mp hy
        obtain ⟨p⟩ := hr'
        let fHom : H'.induce (gallaiD H' : Set _) →g H.induce (gallaiD H : Set W) :=
          { toFun := fun z => ⟨z.val.val, (hD_iff z.val).mp z.property⟩
            map_rel' := fun h => (hH'_adj _ _).mp h }
        exact (p.map fHom).reachable
      · intro hr
        refine ⟨w', (mem_iterInducedNbh_iff_reachable H' (gallaiD H') hxD' hwD').mpr ?_, rfl⟩
        obtain ⟨p⟩ := hr
        let gHom : H.induce (gallaiD H : Set W) →g H'.induce (gallaiD H' : Set _) :=
          { toFun := fun z =>
              let z' : {v : W // v ∈ (Finset.univ.erase a : Finset W)} :=
                ⟨z.val, Finset.mem_erase.mpr
                  ⟨fun h => hanotD (h ▸ z.property), Finset.mem_univ _⟩⟩
              ⟨z', (hD_iff z').mpr z.property⟩
            map_rel' := fun h => (hH'_adj _ _).mpr h }
        exact (p.map gHom).reachable
    · constructor
      · rintro ⟨y, hy, rfl⟩
        have hyD' := iterInducedNbh_subset H' (gallaiD H') (gallaiD H').card {x}
          (Finset.singleton_subset_iff.mpr hxD') hy
        exact False.elim (hwD ((hD_iff y).mp hyD'))
      · intro hw
        exact False.elim (hwD (iterInducedNbh_subset H (gallaiD H) (gallaiD H).card {x.val}
          (Finset.singleton_subset_iff.mpr hxD) hw))
  have hcomp_card_eq : (inducedCompFinsets H' (gallaiD H')).card =
      (inducedCompFinsets H (gallaiD H)).card := by
    refine Finset.card_bij (fun K' _ => K'.image Subtype.val) ?_ ?_ ?_
    · intro K' hK'
      rw [inducedCompFinsets, Finset.mem_image] at hK' ⊢
      obtain ⟨x, hxD', rfl⟩ := hK'
      exact ⟨x.val, (hD_iff x).mp hxD', (hcomp_lift x hxD').symm⟩
    · intro K₁' _ K₂' _ hEq
      ext x
      have h1 : x.val ∈ K₁'.image Subtype.val ↔ x.val ∈ K₂'.image Subtype.val := by rw [hEq]
      simpa only [Finset.mem_image, Subtype.val_injective.eq_iff, exists_eq_right] using h1
    · intro K hK
      rw [inducedCompFinsets, Finset.mem_image] at hK
      obtain ⟨v, hvD, rfl⟩ := hK
      have hvne : v ≠ a := fun h => hanotD (h ▸ hvD)
      let x : {u : W // u ∈ (Finset.univ.erase a : Finset W)} :=
        ⟨v, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩⟩
      have hxD' : x ∈ gallaiD H' := (hD_iff x).mpr hvD
      exact ⟨iterInducedNbh H' (gallaiD H') (gallaiD H').card {x},
        Finset.mem_image.mpr ⟨x, hxD', rfl⟩, hcomp_lift x hxD'⟩
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [inducedCompFinsets, Finset.mem_image] at hK
    obtain ⟨v, hvD, rfl⟩ := hK
    have hvne : v ≠ a := fun h => hanotD (h ▸ hvD)
    let x : {u : W // u ∈ (Finset.univ.erase a : Finset W)} :=
      ⟨v, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩⟩
    have hxD' : x ∈ gallaiD H' := (hD_iff x).mpr hvD
    let K' := iterInducedNbh H' (gallaiD H') (gallaiD H').card {x}
    have hK' : K' ∈ inducedCompFinsets H' (gallaiD H') := Finset.mem_image.mpr ⟨x, hxD', rfl⟩
    have hKeq : K'.image Subtype.val = iterInducedNbh H (gallaiD H) (gallaiD H).card {v} :=
      hcomp_lift x hxD'
    have ⟨hFC_K', hOdd_K'⟩ := hFC' K' hK'
    have hcard_K : (iterInducedNbh H (gallaiD H) (gallaiD H).card {v}).card = K'.card := by
      rw [← hKeq, Finset.card_image_of_injective K' Subtype.val_injective]
    refine ⟨?_, hcard_K ▸ hOdd_K'⟩
    let eK : ↥(K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)}) ≃
        ↥((iterInducedNbh H (gallaiD H) (gallaiD H).card {v} : Finset W) : Set W) :=
      { toFun := fun z => ⟨z.val.val, by
          rw [Finset.mem_coe, ← hKeq]; exact Finset.mem_image_of_mem Subtype.val z.property⟩
        invFun := fun u =>
          have huK' : u.val ∈ K'.image Subtype.val := by rw [hKeq]; exact u.property
          have hu_ne : u.val ≠ a := by
            obtain ⟨z, _, hzEq⟩ := Finset.mem_image.mp huK'
            rw [← hzEq]; exact (Finset.mem_erase.mp z.property).left
          let u' : {u : W // u ∈ (Finset.univ.erase a : Finset W)} :=
            ⟨u.val, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩⟩
          ⟨u', by
            obtain ⟨z, hzK', hzEq⟩ := Finset.mem_image.mp huK'
            have : u' = z := Subtype.ext hzEq.symm
            rw [this]; exact hzK'⟩
        left_inv := fun z => Subtype.ext (Subtype.ext rfl)
        right_inv := fun u => Subtype.ext rfl }
    have hhadj : ∀ x y : ↥(K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)}),
        (H'.induce (K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)})).Adj x y ↔
        (H.induce ((iterInducedNbh H (gallaiD H) (gallaiD H).card {v} : Finset W) : Set W)).Adj
          (eK x) (eK y) :=
      fun x y => hH'_adj x.val y.val
    exact @isFactorCritical_of_iso _ _ _ _ _ _
      (H'.induce (K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)}))
      (fun a b => inferInstanceAs (Decidable (H'.Adj a.val b.val)))
      (H.induce ((iterInducedNbh H (gallaiD H) (gallaiD H).card {v} : Finset W) : Set W))
      (fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val)))
      eK hhadj hFC_K'
  · rw [card_subtype_erase_univ a, hcomp_card_eq] at hTB'
    have hposW : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
    omega

/-- **Edmonds–Gallai structure theorem** (Gallai 1963/1964; Edmonds 1965; exact locators not
verified offline): characterizes the canonical `(gallaiD G, gallaiA G, gallaiC G)` partition,
factor-critical odd components of `G[D]`, the exact structure of every maximum matching, and the
Tutte–Berge barrier identity `2 * ν(G) + |comp(D)| = |V| + |A|`. -/
theorem edmonds_gallai_decomposition {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Disjoint (gallaiD G) (gallaiA G) ∧ Disjoint (gallaiD G) (gallaiC G) ∧
      Disjoint (gallaiA G) (gallaiC G) ∧ gallaiD G ∪ gallaiA G ∪ gallaiC G = Finset.univ ∧
      ∀ d ∈ gallaiD G, ∀ c ∈ gallaiC G, ¬ G.Adj d c) ∧
    (∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card) ∧
    (∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
      (∀ c ∈ gallaiC G, ∃ c' ∈ gallaiC G, s(c, c') ∈ M) ∧
      (∀ a₁ ∈ gallaiA G, ∀ a₂ ∈ gallaiA G, s(a₁, a₂) ∉ M) ∧
      (∀ a ∈ gallaiA G, ∀ c ∈ gallaiC G, s(a, c) ∉ M) ∧
      (∀ a ∈ gallaiA G, ∃ K ∈ inducedCompFinsets G (gallaiD G), ∃ d ∈ K, s(a, d) ∈ M) ∧
      (∀ K ∈ inducedCompFinsets G (gallaiD G),
        (M.filter (fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d))).card ≤ 1 ∧
        2 * (M.filter (fun e => ∀ v ∈ e, v ∈ K)).card = K.card - 1)) ∧
    (2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card =
      Fintype.card V + (gallaiA G).card) := by
  have hAC : ∀ k : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], (gallaiA H).card = k →
      (∀ K ∈ inducedCompFinsets H (gallaiD H),
        (letI : DecidableRel (H.induce (K : Set W)).Adj :=
          fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
         IsFactorCritical (H.induce (K : Set W))) ∧ Odd K.card) ∧
      (2 * maxMatchingSize H + (inducedCompFinsets H (gallaiD H)).card =
        Fintype.card W + (gallaiA H).card) := by
    intro k
    induction k with
    | zero =>
      intro W _ _ H _ hk0
      have hAemp : gallaiA H = ∅ := Finset.card_eq_zero.mp hk0
      have ⟨hFC, hTB⟩ := edmonds_gallai_base H hAemp
      exact ⟨hFC, by rw [hk0, Nat.add_zero]; exact hTB⟩
    | succ k ih =>
      intro W _ _ H _ hk
      have hAne : (gallaiA H).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haA⟩ := hAne
      refine edmonds_gallai_ind_step H haA ?_
      intro W' _ _ G' _ hcard
      exact ih G' (by omega)
  have hpart := gallai_partition_props G
  have ⟨hFC, hTB⟩ := hAC (gallaiA G).card G rfl
  refine ⟨hpart, hFC, fun M hM => ?_, hTB⟩
  -- Clause (b): Zero-slack counting across C, A, and components of G[D]!
  classical
  have hdisjDA := hpart.left
  have hdisjDC := hpart.right.left
  have hdisjAC := hpart.right.right.left
  have huniv := hpart.right.right.right.left
  have hnoDC := hpart.right.right.right.right
  -- Every vertex outside gallaiD G is matched by M
  have hcov_notD : ∀ v : V, v ∉ gallaiD G → v ∈ matchedFinset M := by
    intro v hv
    by_contra hnot
    exact hv ((mem_gallaiD_iff G v).mpr ⟨M, hM, hnot⟩)
  -- For each K ∈ comp(D): A-K edges cK, unmatched uK, and internal edges mK
  let cK (K : Finset V) : ℕ := (M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d)).card
  let uK (K : Finset V) : ℕ := (K \ matchedFinset M).card
  let mK (K : Finset V) : ℕ := (M.filter fun e => ∀ v ∈ e, v ∈ K).card
  -- Identity inside each K: 2 * mK K + cK K + uK K = K.card
  have hK_ident : ∀ K ∈ inducedCompFinsets G (gallaiD G), 2 * mK K + cK K + uK K = K.card := by
    intro K hK
    have ⟨_, hKD, hKclosed, _⟩ := mem_inducedCompFinsets_props G (gallaiD G) hK
    let MK := M.filter fun e => ∀ v ∈ e, v ∈ K
    let AK := M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d)
    have hMK_m : IsEdgeMatching G MK := edgeMatching_subset hM.left (Finset.filter_subset ..)
    -- Partition K into matchedFinset MK, K ∩ matchedFinset AK, and K \ matchedFinset M
    have hK_part : K = matchedFinset MK ∪ (K ∩ matchedFinset AK) ∪ (K \ matchedFinset M) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro hvK
        by_cases hvM : v ∈ matchedFinset M
        · rw [matchedFinset, Finset.mem_filter] at hvM
          obtain ⟨e, heM, hve⟩ := hvM.right
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hM.left.left heM)
            -- Find the partner w of v on edge s(x, y)
            have hpartner : ∃ w : V, s(x, y) = s(v, w) ∧ G.Adj v w := by
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨y, rfl, hxy⟩
              · exact ⟨x, Sym2.eq_swap, hxy.symm⟩
            obtain ⟨w, heq_e, hvw⟩ := hpartner
            by_cases hwD : w ∈ gallaiD G
            · have hwK : w ∈ K := hKclosed v hvK w hwD hvw
              left; left
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, s(x, y),
                Finset.mem_filter.mpr ⟨heM, fun z hz => ?_⟩, hve⟩
              rw [heq_e] at hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
            · have hwA : w ∈ gallaiA G := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwD⟩, v, hKD hvK, hvw.symm⟩
              left; right
              refine ⟨hvK, Finset.mem_filter.mpr ⟨Finset.mem_univ v, s(x, y),
                Finset.mem_filter.mpr ⟨heM, w, hwA, v, hvK, heq_e.trans Sym2.eq_swap⟩, hve⟩⟩
        · exact Or.inr ⟨hvK, hvM⟩
      · rintro ((h | ⟨hvK, _⟩) | ⟨hvK, _⟩)
        · rw [matchedFinset, Finset.mem_filter] at h
          obtain ⟨e, he, hve⟩ := h.right
          exact (Finset.mem_filter.mp he).right v hve
        · exact hvK
        · exact hvK
    have hd1 : Disjoint (matchedFinset MK) (K ∩ matchedFinset AK) := by
      refine Disjoint.mono_right Finset.inter_subset_right
        (disjoint_matchedFinset_of_disjoint hM.left (Finset.filter_subset ..)
          (Finset.filter_subset ..) (Finset.disjoint_left.mpr fun e h1 h2 => ?_))
      obtain ⟨a, haA, d, _, rfl⟩ := (Finset.mem_filter.mp h2).right
      exact Finset.disjoint_left.mp hdisjDA
        (hKD ((Finset.mem_filter.mp h1).right a (Sym2.mem_mk_left a d))) haA
    have hd2 : Disjoint (matchedFinset MK ∪ (K ∩ matchedFinset AK)) (K \ matchedFinset M) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [Finset.mem_sdiff] at h2
      rw [Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · rw [matchedFinset, Finset.mem_filter] at h1
        obtain ⟨e, he, hve⟩ := h1.right
        exact h2.right (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).left, hve⟩)
      · rw [Finset.mem_inter, matchedFinset, Finset.mem_filter] at h1
        obtain ⟨e, he, hve⟩ := h1.right.right
        exact h2.right (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).left, hve⟩)
    -- (K ∩ matchedFinset AK).card = AK.card = cK K
    have hKAK_card : (K ∩ matchedFinset AK).card = cK K :=
      card_inter_matchedFinset_of_cross hM.left (Finset.filter_subset ..)
        (Disjoint.mono_left hKD hdisjDA) fun e he => by
          obtain ⟨a, haA, d, hdK, he_eq⟩ := (Finset.mem_filter.mp he).right
          exact ⟨d, hdK, a, haA, he_eq.trans Sym2.eq_swap⟩
    have hcard_K := congrArg Finset.card hK_part
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      matchedFinset_card_eq_two_mul hMK_m, hKAK_card] at hcard_K
    exact hcard_K.symm
  -- Since Odd K.card, 1 ≤ cK K + uK K for every K ∈ comp(D)
  have hc_add_u_ge : ∀ K ∈ inducedCompFinsets G (gallaiD G), 1 ≤ cK K + uK K := by
    intro K hK
    have hid := hK_ident K hK
    obtain ⟨q, hq⟩ := (hFC K hK).right
    omega
  -- Sum uK K = |comp(D)| - |A| (equivalently |A| + ∑ uK = |comp(D)|)
  have hsum_u : (gallaiA G).card + ∑ K ∈ inducedCompFinsets G (gallaiD G), uK K =
      (inducedCompFinsets G (gallaiD G)).card := by
    have hunm_card : (Finset.univ \ matchedFinset M).card =
        ∑ K ∈ inducedCompFinsets G (gallaiD G), uK K := by
      rw [sdiff_matchedFinset_eq_biUnion_gallaiD G hM, Finset.card_biUnion]
      intro K₁ hK₁ K₂ hK₂ hne
      exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne)
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchedFinset M))
    rw [Finset.card_univ, hunm_card, matchedFinset_card_eq_two_mul hM.left, hM.right] at hsdiff
    omega
  -- Sum cK K + 2*|M_AA| + |M_AC| ≤ |A| (actually =)
  let M_AD := M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ gallaiD G, e = s(a, d)
  let M_AA := M.filter fun e => ∃ a₁ ∈ gallaiA G, ∃ a₂ ∈ gallaiA G, e = s(a₁, a₂)
  let M_AC := M.filter fun e => ∃ a ∈ gallaiA G, ∃ c ∈ gallaiC G, e = s(a, c)
  have hsum_c : ∑ K ∈ inducedCompFinsets G (gallaiD G), cK K = M_AD.card := by
    have hbiU : M_AD = (inducedCompFinsets G (gallaiD G)).biUnion fun K =>
        M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d) := by
      ext e
      simp only [M_AD, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨heM, a, haA, d, hdD, rfl⟩
        obtain ⟨K, hK, hdK⟩ := exists_unique_comp_of_mem G (gallaiD G) hdD
        exact ⟨K, hK, heM, a, haA, d, hdK, rfl⟩
      · rintro ⟨K, hK, heM, a, haA, d, hdK, rfl⟩
        exact ⟨heM, a, haA, d, (mem_inducedCompFinsets_props G (gallaiD G) hK).right.left hdK, rfl⟩
    rw [hbiU, Finset.card_biUnion]
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨a₁, ha₁, d₁, hd₁, rfl⟩ := h1.right
    obtain ⟨a₂, ha₂, d₂, hd₂, heq⟩ := h2.right
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne) hd₁ hd₂
    · exact Finset.disjoint_left.mp hdisjDA
        ((mem_inducedCompFinsets_props G (gallaiD G) hK₂).right.left hd₂) ha₁
  -- Partition A by the type of M-edge incident to each a ∈ A
  let A_AD := gallaiA G ∩ matchedFinset M_AD
  let A_AA := gallaiA G ∩ matchedFinset M_AA
  let A_AC := gallaiA G ∩ matchedFinset M_AC
  have hA_disj_of : ∀ {M₁ M₂ : Finset (Sym2 V)}, M₁ ⊆ M → M₂ ⊆ M → Disjoint M₁ M₂ →
      Disjoint (gallaiA G ∩ matchedFinset M₁) (gallaiA G ∩ matchedFinset M₂) :=
    fun h1 h2 hd => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (disjoint_matchedFinset_of_disjoint hM.left h1 h2 hd)
  have hA_disj1 : Disjoint A_AD A_AA :=
    hA_disj_of (Finset.filter_subset ..) (Finset.filter_subset ..)
      (Finset.disjoint_left.mpr fun _ h1 h2 => by
        obtain ⟨_, _, d₁, hd₁, rfl⟩ := (Finset.mem_filter.mp h1).right
        obtain ⟨a₂, ha₂, a₃, ha₃, heq⟩ := (Finset.mem_filter.mp h2).right
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.disjoint_left.mp hdisjDA hd₁ ha₃
        · exact Finset.disjoint_left.mp hdisjDA hd₁ ha₂)
  have hA_disj2 : Disjoint (A_AD ∪ A_AA) A_AC := by
    refine Finset.disjoint_union_left.mpr
      ⟨hA_disj_of (Finset.filter_subset ..) (Finset.filter_subset ..)
        (Finset.disjoint_left.mpr fun _ h1 h2 => ?_),
       hA_disj_of (Finset.filter_subset ..) (Finset.filter_subset ..)
        (Finset.disjoint_left.mpr fun _ h1 h2 => ?_)⟩
    · obtain ⟨a₁, ha₁, d₁, hd₁, rfl⟩ := (Finset.mem_filter.mp h1).right
      obtain ⟨_, _, c₂, hc₂, heq⟩ := (Finset.mem_filter.mp h2).right
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp hdisjDC hd₁ hc₂
      · exact Finset.disjoint_left.mp hdisjAC ha₁ hc₂
    · obtain ⟨a₁, ha₁, a₃, ha₃, rfl⟩ := (Finset.mem_filter.mp h1).right
      obtain ⟨_, _, c₂, hc₂, heq⟩ := (Finset.mem_filter.mp h2).right
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp hdisjAC ha₃ hc₂
      · exact Finset.disjoint_left.mp hdisjAC ha₁ hc₂
  have hA_sub : A_AD ∪ A_AA ∪ A_AC ⊆ gallaiA G :=
    Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      Finset.inter_subset_left
  have hAAD_card : A_AD.card = M_AD.card :=
    card_inter_matchedFinset_of_cross hM.left (Finset.filter_subset ..) hdisjDA.symm
      fun _ he => (Finset.mem_filter.mp he).right
  have hAAA_card : A_AA.card = 2 * M_AA.card := by
    have hMAA_m : IsEdgeMatching G M_AA := edgeMatching_subset hM.left (Finset.filter_subset ..)
    have hEq : A_AA = matchedFinset M_AA := by
      ext v
      simp only [A_AA, Finset.mem_inter, and_iff_right_iff_imp, matchedFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro ⟨e, he, hve⟩
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := (Finset.mem_filter.mp he).right
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> assumption
    rw [hEq, matchedFinset_card_eq_two_mul hMAA_m]
  have hAAC_card : A_AC.card = M_AC.card :=
    card_inter_matchedFinset_of_cross hM.left (Finset.filter_subset ..) hdisjAC
      fun _ he => (Finset.mem_filter.mp he).right
  have hA_card_bound : M_AD.card + 2 * M_AA.card + M_AC.card ≤ (gallaiA G).card := by
    have hle := Finset.card_le_card hA_sub
    rw [Finset.card_union_of_disjoint hA_disj2, Finset.card_union_of_disjoint hA_disj1,
      hAAD_card, hAAA_card, hAAC_card] at hle
    exact hle
  -- Zero-slack squeeze!
  have hsum_ge : (inducedCompFinsets G (gallaiD G)).card ≤
      ∑ K ∈ inducedCompFinsets G (gallaiD G), (cK K + uK K) := by
    calc (inducedCompFinsets G (gallaiD G)).card
        = ∑ _K ∈ inducedCompFinsets G (gallaiD G), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ K ∈ inducedCompFinsets G (gallaiD G), (cK K + uK K) :=
          Finset.sum_le_sum fun K hK => hc_add_u_ge K hK
  rw [Finset.sum_add_distrib, hsum_c] at hsum_ge
  have hMAA_zero : M_AA.card = 0 := by omega
  have hMAC_zero : M_AC.card = 0 := by omega
  have hnoAA : ∀ a₁ ∈ gallaiA G, ∀ a₂ ∈ gallaiA G, s(a₁, a₂) ∉ M := by
    intro a₁ ha₁ a₂ ha₂ hmem
    have : s(a₁, a₂) ∈ M_AA := Finset.mem_filter.mpr ⟨hmem, a₁, ha₁, a₂, ha₂, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨_, this⟩
    omega
  have hnoAC : ∀ a ∈ gallaiA G, ∀ c ∈ gallaiC G, s(a, c) ∉ M := by
    intro a haA c hcC hmem
    have : s(a, c) ∈ M_AC := Finset.mem_filter.mpr ⟨hmem, a, haA, c, hcC, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨_, this⟩
    omega
  have hcu_eq_one : ∀ K ∈ inducedCompFinsets G (gallaiD G), cK K + uK K = 1 := by
    intro K hK
    have hsum_eq : ∑ K' ∈ inducedCompFinsets G (gallaiD G), (cK K' + uK K') =
        (inducedCompFinsets G (gallaiD G)).card := by
      rw [Finset.sum_add_distrib, hsum_c]; omega
    by_contra hne
    have hge2 : 2 ≤ cK K + uK K := by have := hc_add_u_ge K hK; omega
    have hrest : (inducedCompFinsets G (gallaiD G)).card - 1 ≤
        ∑ K' ∈ (inducedCompFinsets G (gallaiD G)).erase K, (cK K' + uK K') := by
      calc (inducedCompFinsets G (gallaiD G)).card - 1
          = ((inducedCompFinsets G (gallaiD G)).erase K).card :=
            (Finset.card_erase_of_mem hK).symm
        _ = ∑ _K' ∈ (inducedCompFinsets G (gallaiD G)).erase K, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K' ∈ (inducedCompFinsets G (gallaiD G)).erase K, (cK K' + uK K') :=
            Finset.sum_le_sum fun K' hK' => hc_add_u_ge K' (Finset.mem_of_mem_erase hK')
    rw [← Finset.add_sum_erase _ _ hK] at hsum_eq
    have hpos := Finset.card_pos.mpr ⟨K, hK⟩
    omega
  refine ⟨?_, hnoAA, hnoAC, ?_, ?_⟩
  · -- Every c ∈ C is matched to some c' ∈ C
    intro c hcC
    have hcnotD : c ∉ gallaiD G := fun h => Finset.disjoint_left.mp hdisjDC h hcC
    have hcM := hcov_notD c hcnotD
    rw [matchedFinset, Finset.mem_filter] at hcM
    obtain ⟨e, heM, hce⟩ := hcM.right
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hM.left.left heM)
      have hpartner : ∃ w : V, s(c, w) ∈ M ∧ G.Adj c w := by
        rcases Sym2.mem_iff.mp hce with rfl | rfl
        · exact ⟨y, heM, hxy⟩
        · exact ⟨x, Sym2.eq_swap ▸ heM, hxy.symm⟩
      obtain ⟨w, hcwM, hcw⟩ := hpartner
      have hwC : w ∈ gallaiC G := by
        have hw_u : w ∈ gallaiD G ∪ gallaiA G ∪ gallaiC G := huniv ▸ Finset.mem_univ w
        rw [Finset.mem_union, Finset.mem_union] at hw_u
        rcases hw_u with (hwD | hwA) | hwC
        · exact False.elim (hnoDC w hwD c hcC hcw.symm)
        · exact False.elim (hnoAC w hwA c hcC (Sym2.eq_swap ▸ hcwM))
        · exact hwC
      exact ⟨w, hwC, hcwM⟩
  · -- Every a ∈ A is matched to some d ∈ K ∈ comp(D)
    intro a haA
    have hanotD : a ∉ gallaiD G := fun h => Finset.disjoint_left.mp hdisjDA h haA
    have haM := hcov_notD a hanotD
    rw [matchedFinset, Finset.mem_filter] at haM
    obtain ⟨e, heM, hae⟩ := haM.right
    induction e using Sym2.ind with
    | _ x y =>
      have hpartner : ∃ w : V, s(a, w) ∈ M := by
        rcases Sym2.mem_iff.mp hae with rfl | rfl
        · exact ⟨y, heM⟩
        · exact ⟨x, Sym2.eq_swap ▸ heM⟩
      obtain ⟨w, hawM⟩ := hpartner
      have hwD : w ∈ gallaiD G := by
        have hw_u : w ∈ gallaiD G ∪ gallaiA G ∪ gallaiC G := huniv ▸ Finset.mem_univ w
        rw [Finset.mem_union, Finset.mem_union] at hw_u
        rcases hw_u with (hwD | hwA) | hwC
        · exact hwD
        · exact False.elim (hnoAA a haA w hwA hawM)
        · exact False.elim (hnoAC a haA w hwC hawM)
      obtain ⟨K, hK, hwK⟩ := exists_unique_comp_of_mem G (gallaiD G) hwD
      exact ⟨K, hK, w, hwK, hawM⟩
  · -- For every K ∈ comp(D), cK K ≤ 1 ∧ 2 * mK K = K.card - 1
    intro K hK
    have h1 := hcu_eq_one K hK
    have hid := hK_ident K hK
    dsimp only [cK, mK] at h1 hid
    exact ⟨by omega, by omega⟩

/-! #### Bridges to `SimpleGraph.Subgraph` matchings (`Berge`) and `ConnectedComponent` -/

/-- Bridge between computable edge-finset matchings `IsEdgeMatching G M` and Mathlib's
`SimpleGraph.Subgraph.IsMatching`. -/
theorem isEdgeMatching_iff_exists_subgraph_isMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    IsEdgeMatching G M ↔
      ∃ S : G.Subgraph, S.IsMatching ∧
        S.edgeSet = (M : Set (Sym2 V)) ∧ S.verts = (matchedFinset M : Set V) := by
  constructor
  · intro hM
    let S : G.Subgraph :=
      { verts := (matchedFinset M : Set V)
        Adj := fun u v => s(u, v) ∈ M
        adj_sub := fun h => SimpleGraph.mem_edgeFinset.mp (hM.left h)
        edge_vert := fun {u v} h => Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s(u, v), h, Sym2.mem_mk_left u v⟩)
        symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩ }
    refine ⟨S, ?_, ?_, rfl⟩
    · intro v hv
      have hvM : v ∈ matchedFinset M := Finset.mem_coe.mp hv
      obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp hvM).right
      induction e using Sym2.ind with
      | _ x y =>
        have hpartner : ∃ w : V, s(v, w) ∈ M := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact ⟨y, heM⟩
          · exact ⟨x, Sym2.eq_swap ▸ heM⟩
        obtain ⟨w, hvw⟩ := hpartner
        refine ⟨w, hvw, fun w' hvw' => ?_⟩
        by_cases heq : s(v, w') = s(v, w)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨hv_eq, _⟩
          · exact h
          · exact False.elim (G.ne_of_adj (S.adj_sub hvw) hv_eq)
        · exact False.elim (hM.right s(v, w') hvw' s(v, w) hvw heq v
            ⟨Sym2.mem_mk_left v w', Sym2.mem_mk_left v w⟩)
    · ext e
      induction e using Sym2.ind with
      | _ x y => exact Iff.rfl
  · rintro ⟨S, hSm, hE, _⟩
    refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr
        (S.edgeSet_subset (hE.symm ▸ Finset.mem_coe.mpr he)),
      fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hadj1 : S.Adj x₁ y₁ :=
          SimpleGraph.Subgraph.mem_edgeSet.mp (hE.symm ▸ Finset.mem_coe.mpr h1)
        have hadj2 : S.Adj x₂ y₂ :=
          SimpleGraph.Subgraph.mem_edgeSet.mp (hE.symm ▸ Finset.mem_coe.mpr h2)
        have hp1 : ∃ w₁ : V, S.Adj v w₁ ∧ s(x₁, y₁) = s(v, w₁) := by
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl
          · exact ⟨y₁, hadj1, rfl⟩
          · exact ⟨x₁, hadj1.symm, Sym2.eq_swap⟩
        have hp2 : ∃ w₂ : V, S.Adj v w₂ ∧ s(x₂, y₂) = s(v, w₂) := by
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact ⟨y₂, hadj2, rfl⟩
          · exact ⟨x₂, hadj2.symm, Sym2.eq_swap⟩
        obtain ⟨w₁, hw1, he1⟩ := hp1
        obtain ⟨w₂, hw2, he2⟩ := hp2
        have hw : w₁ = w₂ := hSm.eq_of_adj_left hw1 hw2
        exact hne (he1.trans (hw ▸ he2.symm))

private lemma subgraph_isMatching_to_finset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : G.Subgraph} (hS : S.IsMatching) :
    ∃ M : Finset (Sym2 V), IsEdgeMatching G M ∧
      S.edgeSet = (M : Set (Sym2 V)) ∧ S.verts = (matchedFinset M : Set V) ∧
      M.card = S.edgeSet.ncard := by
  let M : Finset (Sym2 V) := (Set.toFinite S.edgeSet).toFinset
  have hE : S.edgeSet = (M : Set (Sym2 V)) := (Set.Finite.coe_toFinset _).symm
  have hV : S.verts = (matchedFinset M : Set V) := by
    ext v
    simp only [Finset.mem_coe, matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨w, hvw, _⟩ := hS hv
      exact ⟨s(v, w), Finset.mem_coe.mp (hE ▸ SimpleGraph.Subgraph.mem_edgeSet.mpr hvw),
        Sym2.mem_mk_left v w⟩
    · rintro ⟨e, heM, hve⟩
      have heS : e ∈ S.edgeSet := hE.symm ▸ Finset.mem_coe.mpr heM
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : S.Adj x y := SimpleGraph.Subgraph.mem_edgeSet.mp heS
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact S.edge_vert hadj
        · exact S.edge_vert hadj.symm
  have hM : IsEdgeMatching G M :=
    (isEdgeMatching_iff_exists_subgraph_isMatching G M).mpr ⟨S, hS, hE, hV⟩
  have hcard : M.card = S.edgeSet.ncard := by
    rw [hE, Set.ncard_coe_finset]
  exact ⟨M, hM, hE, hV, hcard⟩

/-- Bridge between computable perfect edge matchings (`IsPerfEdgeMatching`) and Mathlib's
`SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem exists_isPerfEdgeMatching_iff_exists_isPerfectMatching {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ M : Finset (Sym2 V), IsPerfEdgeMatching G M) ↔
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨M, hM, hcov⟩
    obtain ⟨S, hSm, _, hV⟩ := (isEdgeMatching_iff_exists_subgraph_isMatching G M).mp hM
    refine ⟨S, hSm, fun v => ?_⟩
    rw [hV, hcov, Finset.coe_univ]
    exact Set.mem_univ v
  · rintro ⟨S, hSm, hSp⟩
    obtain ⟨M, hM, _, hV, _⟩ := subgraph_isMatching_to_finset hSm
    refine ⟨M, hM, ?_⟩
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_coe.mp (hV ▸ hSp v)

/-- Every maximum `Subgraph` matching (`SimpleGraph.Subgraph.IsMaximumMatching`) has edge
cardinality equal to `maxMatchingSize G`. -/
theorem isMaximumMatching_ncard_eq_maxMatchingSize {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : G.Subgraph} (hM : M.IsMaximumMatching) :
    M.edgeSet.ncard = maxMatchingSize G := by
  obtain ⟨Mf, hMf, _, _, hMfcard⟩ := subgraph_isMatching_to_finset hM.isMatching
  have hle : M.edgeSet.ncard ≤ maxMatchingSize G := hMfcard ▸ matching_card_le_max G hMf
  obtain ⟨N, hNm, hNcard⟩ := exists_isMaxEdgeMatching G
  obtain ⟨S, hSm, hSE, _⟩ := (isEdgeMatching_iff_exists_subgraph_isMatching G N).mp hNm
  have hge : maxMatchingSize G ≤ M.edgeSet.ncard := by
    have hSmax := (SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mp hM).right S hSm
    rw [hSE, Set.ncard_coe_finset, hNcard] at hSmax
    exact hSmax
  omega

/-- Bridge between computable maximum edge matchings (`IsMaxEdgeMatching`) and
`SimpleGraph.Subgraph.IsMaximumMatching`. -/
theorem isMaxEdgeMatching_iff_exists_isMaximumMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    IsMaxEdgeMatching G M ↔
      ∃ S : G.Subgraph, S.IsMaximumMatching ∧
        S.edgeSet = (M : Set (Sym2 V)) ∧ S.verts = (matchedFinset M : Set V) := by
  constructor
  · rintro ⟨hM, hcard⟩
    obtain ⟨S, hSm, hSE, hSV⟩ := (isEdgeMatching_iff_exists_subgraph_isMatching G M).mp hM
    refine ⟨S, SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mpr ⟨hSm, fun S' hS' => ?_⟩,
      hSE, hSV⟩
    obtain ⟨M', hM', _, _, hM'card⟩ := subgraph_isMatching_to_finset hS'
    rw [hSE, Set.ncard_coe_finset, hcard, ← hM'card]
    exact matching_card_le_max G hM'
  · rintro ⟨S, hSmax, hSE, hSV⟩
    refine ⟨(isEdgeMatching_iff_exists_subgraph_isMatching G M).mpr
      ⟨S, hSmax.isMatching, hSE, hSV⟩, ?_⟩
    rw [← Set.ncard_coe_finset, ← hSE]
    exact isMaximumMatching_ncard_eq_maxMatchingSize hSmax

/-- Bridge characterizing `gallaiD G` via `SimpleGraph.Subgraph.IsMaximumMatching`: a vertex lies
in `gallaiD G` iff some maximum matching of `G` leaves it uncovered. -/
theorem mem_gallaiD_iff_exists_isMaximumMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ gallaiD G ↔ ∃ M : G.Subgraph, M.IsMaximumMatching ∧ v ∉ M.verts := by
  rw [mem_gallaiD_iff]
  constructor
  · rintro ⟨M, hM, hv⟩
    obtain ⟨S, hSmax, _, hSV⟩ := (isMaxEdgeMatching_iff_exists_isMaximumMatching G M).mp hM
    exact ⟨S, hSmax, fun h => hv (Finset.mem_coe.mp (hSV ▸ h))⟩
  · rintro ⟨S, hSmax, hv⟩
    obtain ⟨M, _, hSE, hSV, _⟩ := subgraph_isMatching_to_finset hSmax.isMatching
    exact ⟨M, (isMaxEdgeMatching_iff_exists_isMaximumMatching G M).mpr ⟨S, hSmax, hSE, hSV⟩,
      fun h => hv (hSV ▸ Finset.mem_coe.mpr h)⟩

/-- Component-support correspondence between `inducedCompFinsets G S` and Mathlib's
`(G.induce (S : Set V)).ConnectedComponent`. -/
theorem mem_inducedCompFinsets_iff_exists_connectedComponent {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S K : Finset V) :
    K ∈ inducedCompFinsets G S ↔
      ∃ c : (G.induce (S : Set V)).ConnectedComponent, (K : Set V) = Subtype.val '' c.supp := by
  have hsupp_eq : ∀ (v : V) (hv : v ∈ S),
      ((iterInducedNbh G S S.card {v} : Finset V) : Set V) =
        Subtype.val '' ((G.induce (S : Set V)).connectedComponentMk ⟨v, hv⟩).supp := by
    intro v hv
    ext w
    simp only [Finset.mem_coe, Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · intro hw
      have hwS : w ∈ S :=
        iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv) hw
      have hreach := (mem_iterInducedNbh_iff_reachable G S hv hwS).mp hw
      exact ⟨⟨w, hwS⟩, SimpleGraph.ConnectedComponent.sound hreach.symm, rfl⟩
    · rintro ⟨⟨w, hwS⟩, hcc, rfl⟩
      have hreach := (SimpleGraph.ConnectedComponent.exact hcc).symm
      exact (mem_iterInducedNbh_iff_reachable G S hv hwS).mpr hreach
  constructor
  · intro hK
    rw [inducedCompFinsets, Finset.mem_image] at hK
    obtain ⟨v, hvS, rfl⟩ := hK
    exact ⟨(G.induce (S : Set V)).connectedComponentMk ⟨v, hvS⟩, hsupp_eq v hvS⟩
  · rintro ⟨c, hc⟩
    obtain ⟨⟨v, hvS⟩, rfl⟩ := c.exists_rep
    have hKeq : K = iterInducedNbh G S S.card {v} :=
      Finset.coe_injective (hc.trans (hsupp_eq v hvS).symm)
    rw [hKeq, inducedCompFinsets]
    exact Finset.mem_image.mpr ⟨v, hvS, rfl⟩

/-- Cardinality bridge between `inducedCompFinsets G S` and Mathlib's
`(G.induce (S : Set V)).ConnectedComponent`. -/
theorem card_inducedCompFinsets_eq_natCard_connectedComponent {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (inducedCompFinsets G S).card = Nat.card (G.induce (S : Set V)).ConnectedComponent := by
  let φ : (G.induce (S : Set V)).ConnectedComponent →
      {K : Finset V // K ∈ inducedCompFinsets G S} :=
    SimpleGraph.ConnectedComponent.lift
      (fun x => ⟨iterInducedNbh G S S.card {x.val}, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩)
      (fun x y hxy _ => Subtype.ext <|
        (iterInducedNbh_eq_of_mem G S x.property
          ((mem_iterInducedNbh_iff_reachable G S x.property y.property).mpr ⟨hxy⟩)).symm)
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ hEq
      obtain ⟨x₁, rfl⟩ := c₁.exists_rep
      obtain ⟨x₂, rfl⟩ := c₂.exists_rep
      have hset : iterInducedNbh G S S.card {x₁.val} = iterInducedNbh G S S.card {x₂.val} :=
        congrArg Subtype.val hEq
      have hx2 : x₂.val ∈ iterInducedNbh G S S.card {x₁.val} := by
        rw [hset]
        exact subset_iterInducedNbh G S S.card {x₂.val} (Finset.mem_singleton_self x₂.val)
      exact SimpleGraph.ConnectedComponent.sound
        ((mem_iterInducedNbh_iff_reachable G S x₁.property x₂.property).mp hx2)
    · rintro ⟨K, hK⟩
      rw [inducedCompFinsets, Finset.mem_image] at hK
      obtain ⟨v, hvS, rfl⟩ := hK
      exact ⟨(G.induce (S : Set V)).connectedComponentMk ⟨v, hvS⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Petersen's `≤ 2`-bridge theorem** (Petersen 1891; exact locators not verified offline):
every finite `3`-regular simple graph with at most `2` bridges has a perfect matching. -/
theorem petersen_perfectMatching_of_bridges_le_two {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ B : Finset (Sym2 V), B ⊆ G.edgeFinset → (∀ e ∈ B, G.IsBridge e) → B.card ≤ 2) :
    ∃ M : Finset (Sym2 V), IsPerfEdgeMatching G M := by
  classical
  obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
  by_cases hperf : 2 * maxMatchingSize G = Fintype.card V
  · exact ⟨M, (isPerfEdgeMatching_iff_two_mul_card hM.left).mpr (by rw [hM.right, hperf])⟩
  exfalso
  have hle_V : 2 * maxMatchingSize G ≤ Fintype.card V := by
    rw [← hM.right, ← matchedFinset_card_eq_two_mul hM.left, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hlt_V : 2 * maxMatchingSize G < Fintype.card V := by omega
  have ⟨hpart, hFC, _, hTB⟩ := edmonds_gallai_decomposition G
  have hdisjDA := hpart.left
  have huniv := hpart.right.right.right.left
  have hnoDC := hpart.right.right.right.right
  -- Even |V| from handshaking lemma: 3 * |V| = 2 * |E|
  have hevenV : Even (Fintype.card V) := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
    have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      trans ∑ _v : V, 3
      · exact Finset.sum_congr rfl fun v _ => hreg v
      · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    rw [h3] at hsum
    exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩
  set t := (inducedCompFinsets G (gallaiD G)).card with ht_def
  set aCard := (gallaiA G).card with ha_def
  have hdiff2 : aCard + 2 ≤ t := by
    obtain ⟨q, hq⟩ := hevenV
    omega
  -- Cut edges from each K ∈ comp(D) to A
  let cutE (K : Finset V) : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e => ∃ d ∈ K, ∃ a ∈ gallaiA G, e = s(d, a)
  -- Every edge leaving K goes to gallaiA G
  have hK_adj_A : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      ∀ u ∈ K, ∀ w : V, G.Adj u w → w ∉ K → w ∈ gallaiA G := by
    intro K hK u hu w hadj hwK
    have ⟨_, hKD, hKclosed, _⟩ := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hw_u : w ∈ gallaiD G ∪ gallaiA G ∪ gallaiC G := huniv ▸ Finset.mem_univ w
    rw [Finset.mem_union, Finset.mem_union] at hw_u
    rcases hw_u with (hwD | hwA) | hwC
    · exact False.elim (hwK (hKclosed u hu w hwD hadj))
    · exact hwA
    · exact False.elim (hnoDC u (hKD hu) w hwC hadj)
  have hcut_odd : ∀ K ∈ inducedCompFinsets G (gallaiD G), Odd (cutE K).card := by
    intro K hK
    have ⟨_, hKD, _, _⟩ := mem_inducedCompFinsets_props G (gallaiD G) hK
    let GK := G.induce (K : Set V)
    have hGK_sum := SimpleGraph.sum_degrees_eq_twice_card_edges GK
    have hdeg_split : ∀ x : {v : V // v ∈ (K : Set V)},
        G.degree x.val = GK.degree x + (gallaiA G |>.filter fun a => G.Adj x.val a).card := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      let NK := (G.neighborFinset x.val).filter fun w => w ∈ K
      let NA := (G.neighborFinset x.val).filter fun w => w ∉ K
      have hcard_split : NK.card + NA.card = (G.neighborFinset x.val).card :=
        Finset.card_filter_add_card_filter_not (s := G.neighborFinset x.val) (p := (· ∈ K))
      have hNK : NK.card = (GK.neighborFinset x).card := by
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).right⟩) ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset]
          exact (G.mem_neighborFinset x.val w).mp (Finset.mem_filter.mp hw).left
        · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          exact ⟨y.val, Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset x.val y.val).mpr hy, y.property⟩, Subtype.ext rfl⟩
      have hNA : NA = (gallaiA G).filter fun a => G.Adj x.val a := by
        ext w
        simp only [NA, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hadj, hwK⟩; exact ⟨hK_adj_A K hK x.val x.property w hadj hwK, hadj⟩
        · rintro ⟨hwA, hadj⟩
          exact ⟨hadj, fun hwK => Finset.disjoint_left.mp hdisjDA (hKD hwK) hwA⟩
      rw [← hcard_split, hNK, hNA]
    have hcut_eq : (cutE K).card =
        ∑ x : {v : V // v ∈ (K : Set V)}, ((gallaiA G).filter fun a => G.Adj x.val a).card := by
      have hbiU : cutE K = Finset.univ.biUnion fun x : {v : V // v ∈ (K : Set V)} =>
          ((gallaiA G).filter fun a => G.Adj x.val a).image fun a => s(x.val, a) := by
        ext e
        simp only [cutE, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨heG, d, hdK, a, haA, rfl⟩
          exact ⟨⟨d, hdK⟩, a, ⟨haA, SimpleGraph.mem_edgeFinset.mp heG⟩, rfl⟩
        · rintro ⟨x, a, ⟨haA, hadj⟩, rfl⟩
          exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj, x.val, x.property, a, haA, rfl⟩
      rw [hbiU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ fun a₁ a₂ h => ?_
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
        · exact h
        · rfl
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro e h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨a₁, ha₁, rfl⟩ := h1
        obtain ⟨a₂, ha₂, heq⟩ := h2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hx, _⟩ | ⟨_, hx⟩
        · exact hne (Subtype.ext hx.symm)
        · have hx1A : x₁.val ∈ gallaiA G := by
            rw [← hx]; exact (Finset.mem_filter.mp ha₂).left
          exact Finset.disjoint_left.mp hdisjDA (hKD x₁.property) hx1A
    have htot_K : 3 * K.card = 2 * GK.edgeFinset.card + (cutE K).card := by
      have h1 : ∑ x : {v : V // v ∈ (K : Set V)}, G.degree x.val = 3 * K.card := by
        trans ∑ _x : {v : V // v ∈ (K : Set V)}, 3
        · exact Finset.sum_congr rfl fun x _ => hreg x.val
        · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
          simp only [Finset.mem_coe, Fintype.card_coe]
      rw [← h1, ← hGK_sum, hcut_eq]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hdeg_split x
    obtain ⟨q, hq⟩ := (hFC K hK).right
    exact ⟨3 * q + 1 - GK.edgeFinset.card, by omega⟩
  have hbridge_of_one : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      ∀ e : Sym2 V, cutE K = {e} → G.IsBridge e := by
    intro K hK e hcut
    have he_mem : e ∈ cutE K := hcut ▸ Finset.mem_singleton_self e
    obtain ⟨_, d, hdK, a, haA, rfl⟩ := Finset.mem_filter.mp he_mem
    have ⟨_, hKD, _, _⟩ := mem_inducedCompFinsets_props G (gallaiD G) hK
    have ha_notK : a ∉ K := fun haK => Finset.disjoint_left.mp hdisjDA (hKD haK) haA
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {x y : V} (q : (G.deleteEdges {s(d, a)}).Walk x y), x ∈ K → y ∈ K := by
      intro x y q
      induction q with
      | nil => intro hx; exact hx
      | @cons u v w hadj q' ih =>
        intro huK
        apply ih
        by_contra hv_notK
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hadjG : G.Adj u v := hadj.left
        have hne_e : s(u, v) ≠ s(d, a) := fun h => hadj.right (Set.mem_singleton_iff.mpr h)
        have hvA : v ∈ gallaiA G := hK_adj_A K hK u huK v hadjG hv_notK
        have huv_cut : s(u, v) ∈ cutE K :=
          Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadjG, u, huK, v, hvA, rfl⟩
        rw [hcut, Finset.mem_singleton] at huv_cut
        exact hne_e huv_cut
    exact ha_notK (hstay p hdK)
  have hcutE_disj : ∀ K₁ ∈ inducedCompFinsets G (gallaiD G),
      ∀ K₂ ∈ inducedCompFinsets G (gallaiD G), K₁ ≠ K₂ → Disjoint (cutE K₁) (cutE K₂) := by
    intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨d₁, hd₁, a₁, ha₁, rfl⟩ := h1.right
    obtain ⟨d₂, hd₂, a₂, ha₂, heq⟩ := h2.right
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hd_eq, _⟩ | ⟨hda, _⟩
    · exact Finset.disjoint_left.mp
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne) hd₁ (hd_eq ▸ hd₂)
    · exact Finset.disjoint_left.mp hdisjDA
        ((mem_inducedCompFinsets_props G (gallaiD G) hK₁).right.left hd₁) (hda ▸ ha₂)
  let S₁ := (inducedCompFinsets G (gallaiD G)).filter fun K => (cutE K).card = 1
  have hS1_le : S₁.card ≤ 2 := by
    let B : Finset (Sym2 V) := S₁.biUnion cutE
    have hB_sub : B ⊆ G.edgeFinset := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨K, _, heK⟩ := he
      exact (Finset.mem_filter.mp heK).left
    have hB_br : ∀ e ∈ B, G.IsBridge e := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨K, hKS1, heK⟩ := he
      rw [Finset.mem_filter] at hKS1
      have hsing : cutE K = {e} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨heK, fun e' he' =>
          Finset.card_le_one.mp (le_of_eq hKS1.right) e' he' e heK⟩
      exact hbridge_of_one K hKS1.left e hsing
    have hB_card : B.card = S₁.card := by
      rw [Finset.card_biUnion]
      · trans ∑ _K ∈ S₁, 1
        · exact Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).right
        · rw [Finset.sum_const, smul_eq_mul, mul_one]
      · exact fun K₁ hK₁ K₂ hK₂ hne =>
          hcutE_disj K₁ (Finset.mem_filter.mp hK₁).left K₂ (Finset.mem_filter.mp hK₂).left hne
    rw [← hB_card]
    exact hbr B hB_sub hB_br
  have hsum_lb : 3 * t ≤ (∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card) + 2 * S₁.card := by
    have hpt : ∀ K ∈ inducedCompFinsets G (gallaiD G),
        3 ≤ (cutE K).card + if K ∈ S₁ then 2 else 0 := by
      intro K hK
      obtain ⟨q, hq⟩ := hcut_odd K hK
      by_cases h1 : K ∈ S₁
      · simp only [h1, ite_true]; omega
      · simp only [h1, ite_false, Nat.add_zero]
        have hne1 : (cutE K).card ≠ 1 := fun h => h1 (Finset.mem_filter.mpr ⟨hK, h⟩)
        omega
    calc 3 * t = ∑ _K ∈ inducedCompFinsets G (gallaiD G), 3 := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ K ∈ inducedCompFinsets G (gallaiD G), ((cutE K).card + if K ∈ S₁ then 2 else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card) +
          ∑ K ∈ inducedCompFinsets G (gallaiD G), (if K ∈ S₁ then 2 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card) + 2 * S₁.card := by
          congr 1
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset ..),
            Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_ub : ∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card ≤ 3 * aCard := by
    let allCut := (inducedCompFinsets G (gallaiD G)).biUnion cutE
    have hall_card : allCut.card = ∑ K ∈ inducedCompFinsets G (gallaiD G), (cutE K).card := by
      rw [Finset.card_biUnion]
      exact hcutE_disj
    rw [← hall_card]
    have hsub : allCut ⊆ (gallaiA G).biUnion fun a =>
        (G.neighborFinset a).image fun w => s(a, w) := by
      intro e he
      rw [Finset.mem_biUnion] at he ⊢
      obtain ⟨K, _, heK⟩ := he
      obtain ⟨heG, d, _, a, haA, rfl⟩ := Finset.mem_filter.mp heK
      exact ⟨a, haA, Finset.mem_image.mpr
        ⟨d, (G.mem_neighborFinset a d).mpr (SimpleGraph.mem_edgeFinset.mp heG).symm, Sym2.eq_swap⟩⟩
    calc allCut.card
        ≤ ((gallaiA G).biUnion fun a => (G.neighborFinset a).image fun w => s(a, w)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ gallaiA G, ((G.neighborFinset a).image fun w => s(a, w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ gallaiA G, (G.neighborFinset a).card :=
          Finset.sum_le_sum fun a _ => Finset.card_image_le
      _ = ∑ a ∈ gallaiA G, G.degree a :=
          Finset.sum_congr rfl fun a _ => G.card_neighborFinset_eq_degree (v := a)
      _ = 3 * aCard := by
          trans ∑ _a ∈ gallaiA G, 3
          · exact Finset.sum_congr rfl fun a _ => hreg a
          · rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- **Petersen's theorem** (Petersen 1891): every finite bridgeless `3`-regular simple graph has a
perfect matching. -/
theorem petersen_perfectMatching_of_bridgeless {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ M : Finset (Sym2 V), IsPerfEdgeMatching G M :=
  petersen_perfectMatching_of_bridges_le_two G hreg fun B hsub hB => by
    have hB0 : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
      hbr e (SimpleGraph.mem_edgeFinset.mp (hsub he)) (hB e he)
    rw [hB0, Finset.card_empty]
    exact Nat.zero_le 2

/-- Sylvester's `16`-vertex `3`-bridge cubic graph: hub `0` joined to `1, 6, 11` of three
`5`-vertex subdivided-`K_4` lobes `{b, b + 1, b + 2, b + 3, b + 4}` (`b ∈ {1, 6, 11}`). -/
@[expose] def sylvesterThreeBridgeCubicGraph : SimpleGraph (Fin 16) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 6 ∨ v.val = 11)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 6 ∨ u.val = 11)) ∨
    (1 ≤ u.val ∧ 1 ≤ v.val ∧ (u.val - 1) / 5 = (v.val - 1) / 5 ∧ u ≠ v ∧
      let a := (u.val - 1) % 5
      let b := (v.val - 1) % 5
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
        (1 ≤ a ∧ 1 ≤ b ∧ ¬ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))))
  symm := ⟨fun _ _ h => by
    rcases h with h | h | ⟨hu, hv, hq, hne, hl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨hv, hu, hq.symm, hne.symm, ?_⟩)
      rcases hl with hl | hl | ⟨ha, hb, hnot⟩
      · exact Or.inr (Or.inl hl)
      · exact Or.inl hl
      · refine Or.inr (Or.inr ⟨hb, ha, fun hpair => hnot ?_⟩)
        rcases hpair with hpair | hpair
        · exact Or.inr ⟨hpair.right, hpair.left⟩
        · exact Or.inl ⟨hpair.right, hpair.left⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h0, hv⟩ | ⟨h0, hu⟩ | ⟨_, _, _, hne, _⟩
    · omega
    · omega
    · exact hne rfl⟩

instance instDecidableRelSylvesterThreeBridgeCubicGraphAdj :
    DecidableRel sylvesterThreeBridgeCubicGraph.Adj :=
  fun _ _ => by unfold sylvesterThreeBridgeCubicGraph; dsimp only; infer_instance

/-- **Exact `3`-bridge sharpness of Petersen's (1891) theorem:** `sylvesterThreeBridgeCubicGraph`
is `3`-regular, connected, has exactly `3` bridges, has `maxMatchingSize = 7`, and admits no
perfect matching. -/
theorem sylvesterThreeBridgeCubicGraph_no_perfectMatching :
    sylvesterThreeBridgeCubicGraph.IsRegularOfDegree 3 ∧
      sylvesterThreeBridgeCubicGraph.Connected ∧
      (∃ B : Finset (Sym2 (Fin 16)), B.card = 3 ∧
        ∀ e : Sym2 (Fin 16), sylvesterThreeBridgeCubicGraph.IsBridge e ↔ e ∈ B) ∧
      maxMatchingSize sylvesterThreeBridgeCubicGraph = 7 ∧
      ¬ ∃ M, IsPerfEdgeMatching sylvesterThreeBridgeCubicGraph M := by
  let G := sylvesterThreeBridgeCubicGraph
  have hreg : G.IsRegularOfDegree 3 := by
    intro v
    fin_cases v <;> decide
  let lobePred : Fin 5 → Fin 5 → Prop := fun a c =>
    (a.val = 0 ∧ (c.val = 1 ∨ c.val = 2)) ∨ (c.val = 0 ∧ (a.val = 1 ∨ a.val = 2)) ∨
      (a ≠ c ∧ 1 ≤ a.val ∧ 1 ≤ c.val ∧ ¬ ((a.val = 1 ∧ c.val = 2) ∨ (a.val = 2 ∧ c.val = 1)))
  -- Polymorphic 5-vertex lobe adjacency (shared by connectivity and lobe-bypass proofs)
  have hlobe_adj : ∀ (q : Fin 3) (a c : Fin 5),
      let v : Fin 5 → Fin 16 := fun r => ⟨q.val * 5 + 1 + r.val, by
        have := q.isLt; have := r.isLt; omega⟩
      lobePred a c → G.Adj (v a) (v c) := by
    intro q a c v hcond
    have hq := q.isLt; have ha := a.isLt; have hc := c.isLt
    have hmod_a : (q.val * 5 + 1 + a.val - 1) % 5 = a.val := by omega
    have hmod_c : (q.val * 5 + 1 + c.val - 1) % 5 = c.val := by omega
    have hne_ac : a ≠ c := by
      rcases hcond with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩ | ⟨hne, _⟩
      · exact fun h => by rw [h] at h0; omega
      · exact fun h => by rw [h] at h0; omega
      · exact fun h => by rw [h] at h1; omega
      · exact fun h => by rw [h] at h1; omega
      · exact hne
    have hne_v : v a ≠ v c := fun h => hne_ac (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [v] at hv; omega))
    refine Or.inr (Or.inr ⟨by dsimp only [v]; omega, by dsimp only [v]; omega,
      by dsimp only [v]; omega, hne_v, ?_⟩)
    dsimp only [v]; rw [hmod_a, hmod_c]
    rcases hcond with h | h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hconn : G.Connected := by
    have h0 : ∀ v : Fin 16, G.Reachable 0 v := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; exact SimpleGraph.Reachable.refl 0
      · have hvpos : 1 ≤ v.val := Nat.pos_of_ne_zero (fun h => hv0 (Fin.ext h))
        let q : Fin 3 := ⟨(v.val - 1) / 5, by have := v.isLt; omega⟩
        let r : Fin 5 := ⟨(v.val - 1) % 5, Nat.mod_lt _ (by decide)⟩
        let lv : Fin 5 → Fin 16 := fun r => ⟨q.val * 5 + 1 + r.val, by
          have := q.isLt; have := r.isLt; omega⟩
        have hveq : v = lv r := by ext; dsimp only [lv, q, r]; omega
        rw [hveq]
        have h0_lv0 : G.Reachable 0 (lv 0) :=
          SimpleGraph.Adj.reachable (Or.inl ⟨rfl, by dsimp only [lv]; have := q.isLt; omega⟩)
        have h01 : G.Reachable 0 (lv 1) :=
          h0_lv0.trans (SimpleGraph.Adj.reachable (hlobe_adj q 0 1 (by decide)))
        have hreach_r : ∀ r0 : Fin 5, G.Reachable 0 (lv r0) := fun r0 => by
          fin_cases r0
          · exact h0_lv0
          · exact h01
          · exact h0_lv0.trans (SimpleGraph.Adj.reachable (hlobe_adj q 0 2 (by decide)))
          · exact h01.trans (SimpleGraph.Adj.reachable (hlobe_adj q 1 3 (by decide)))
          · exact h01.trans (SimpleGraph.Adj.reachable (hlobe_adj q 1 4 (by decide)))
        exact hreach_r r
    exact { preconnected := fun u v => (h0 u).symm.trans (h0 v), nonempty := ⟨0⟩ }
  -- Exact bridge set B = {s(0, 1), s(0, 6), s(0, 11)}
  have hbridges : ∃ B : Finset (Sym2 (Fin 16)), B.card = 3 ∧
      ∀ e : Sym2 (Fin 16), G.IsBridge e ↔ e ∈ B := by
    let B : Finset (Sym2 (Fin 16)) := {s(0, 1), s(0, 6), s(0, 11)}
    refine ⟨B, by decide, fun e => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      -- Helper: any edge s(0, b) for b ∈ {1, 6, 11} disconnects its 5-vertex lobe from 0
      have hbr_spoke : ∀ (b : Fin 16), (b = 1 ∨ b = 6 ∨ b = 11) → G.IsBridge s(0, b) := by
        intro b hb
        rw [SimpleGraph.isBridge_iff]
        intro hreach
        obtain ⟨p⟩ := hreach
        let L : Finset (Fin 16) := Finset.univ.filter fun x =>
          1 ≤ x.val ∧ (x.val - 1) / 5 = (b.val - 1) / 5
        have hstay : ∀ {x y : Fin 16} (q : (G.deleteEdges {s(0, b)}).Walk x y), x ∉ L → y ∉ L := by
          intro x y q
          induction q with
          | nil => intro hx; exact hx
          | @cons x1 x2 x3 hadj q' ih =>
            intro hx1
            apply ih
            intro hx2
            rw [SimpleGraph.deleteEdges_adj] at hadj
            have hadjG : G.Adj x1 x2 := hadj.left
            have hne_e : s(x1, x2) ≠ s(0, b) := fun h => hadj.right (Set.mem_singleton_iff.mpr h)
            have hx2L : 1 ≤ x2.val ∧ (x2.val - 1) / 5 = (b.val - 1) / 5 :=
              (Finset.mem_filter.mp hx2).right
            rcases hadjG with ⟨hx1_0, hx2_hub⟩ | ⟨hx2_0, _⟩ | ⟨hx1_1, _, hq, _, _⟩
            · have hx1_eq : x1 = 0 := Fin.ext hx1_0
              have hx2_eq : x2 = b := by
                rcases hb with rfl | rfl | rfl <;>
                  (rcases hx2_hub with h | h | h <;> (ext; omega))
              exact hne_e (by rw [hx1_eq, hx2_eq])
            · omega
            · exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_1, hq.trans hx2L.right⟩)
        have h0notL : (0 : Fin 16) ∉ L := by
          intro h; have := (Finset.mem_filter.mp h).right.left; omega
        have hbL : b ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases hb with rfl | rfl | rfl <;> decide, rfl⟩
        exact hstay p h0notL hbL
      have hnot_br_lobe : ∀ (x y : Fin 16), G.Adj x y → s(x, y) ∉ B → ¬ G.IsBridge s(x, y) := by
        intro x y hxy hnotB hbr_xy
        rw [SimpleGraph.isBridge_iff] at hbr_xy
        have hne0 : x ≠ 0 ∧ y ≠ 0 := by
          refine ⟨fun hx0 => ?_, fun hy0 => ?_⟩
          · subst hx0
            rcases hxy with ⟨_, h | h | h⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
            · exact hnotB (by have : y = 1 := Fin.ext h; rw [this]; decide)
            · exact hnotB (by have : y = 6 := Fin.ext h; rw [this]; decide)
            · exact hnotB (by have : y = 11 := Fin.ext h; rw [this]; decide)
            · omega
            · omega
          · subst hy0
            rcases hxy with ⟨h0, _⟩ | ⟨_, h | h | h⟩ | ⟨_, h1, _⟩
            · omega
            · exact hnotB (by have : x = 1 := Fin.ext h; rw [this]; decide)
            · exact hnotB (by have : x = 6 := Fin.ext h; rw [this]; decide)
            · exact hnotB (by have : x = 11 := Fin.ext h; rw [this]; decide)
            · omega
        have hsame : 1 ≤ x.val ∧ 1 ≤ y.val ∧ (x.val - 1) / 5 = (y.val - 1) / 5 := by
          rcases hxy with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hx1, hy1, hq, _, _⟩
          · exact False.elim (hne0.left (Fin.ext h0))
          · exact False.elim (hne0.right (Fin.ext h0))
          · exact ⟨hx1, hy1, hq⟩
        have hqlt : (x.val - 1) / 5 < 3 := by have := x.isLt; omega
        let q : Fin 3 := ⟨(x.val - 1) / 5, hqlt⟩
        let v : Fin 5 → Fin 16 := fun r => ⟨q.val * 5 + 1 + r.val, by
          have := q.isLt; have := r.isLt; omega⟩
        have hv_inj : Function.Injective v := fun r1 r2 h => Fin.ext (by
          have hv := congrArg Fin.val h; dsimp only [v] at hv; omega)
        let a : Fin 5 := ⟨(x.val - 1) % 5, Nat.mod_lt _ (by decide)⟩
        let c : Fin 5 := ⟨(y.val - 1) % 5, Nat.mod_lt _ (by decide)⟩
        have hxa : x = v a := by ext; dsimp only [v, q, a]; omega
        have hyc : y = v c := by ext; dsimp only [v, q, c]; omega
        have hstep_del : ∀ r1 r2 : Fin 5, G.Adj (v r1) (v r2) →
            s(r1, r2) ≠ s(a, c) → (G.deleteEdges {s(x, y)}).Reachable (v r1) (v r2) := by
          intro r1 r2 hadj hne
          refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨hadj, fun heq => hne ?_⟩
          rw [hxa, hyc] at heq
          exact Sym2.map.injective hv_inj heq
        have hbypass_gen : ∀ (a0 c0 : Fin 5), lobePred a0 c0 →
            (∀ r1 r2 : Fin 5, G.Adj (v r1) (v r2) →
              s(r1, r2) ≠ s(a0, c0) → (G.deleteEdges {s(x, y)}).Reachable (v r1) (v r2)) →
            (G.deleteEdges {s(x, y)}).Reachable (v a0) (v c0) := by
          have h01 : G.Adj (v 0) (v 1) := hlobe_adj q 0 1 (by decide)
          have h02 : G.Adj (v 0) (v 2) := hlobe_adj q 0 2 (by decide)
          have h13 : G.Adj (v 1) (v 3) := hlobe_adj q 1 3 (by decide)
          have h14 : G.Adj (v 1) (v 4) := hlobe_adj q 1 4 (by decide)
          have h23 : G.Adj (v 2) (v 3) := hlobe_adj q 2 3 (by decide)
          have h24 : G.Adj (v 2) (v 4) := hlobe_adj q 2 4 (by decide)
          have h34 : G.Adj (v 3) (v 4) := hlobe_adj q 3 4 (by decide)
          have hlt_cases : ∀ a0 c0 : Fin 5, a0.val < c0.val → lobePred a0 c0 →
              (a0 = 0 ∧ c0 = 1) ∨ (a0 = 0 ∧ c0 = 2) ∨ (a0 = 1 ∧ c0 = 3) ∨
              (a0 = 1 ∧ c0 = 4) ∨ (a0 = 2 ∧ c0 = 3) ∨ (a0 = 2 ∧ c0 = 4) ∨
              (a0 = 3 ∧ c0 = 4) := by decide
          have hbypass_lt : ∀ (a0 c0 : Fin 5), a0.val < c0.val → lobePred a0 c0 →
              (∀ r1 r2 : Fin 5, G.Adj (v r1) (v r2) →
                s(r1, r2) ≠ s(a0, c0) → (G.deleteEdges {s(x, y)}).Reachable (v r1) (v r2)) →
              (G.deleteEdges {s(x, y)}).Reachable (v a0) (v c0) := by
            intro a0 c0 hlt hadj0 hst
            rcases hlt_cases a0 c0 hlt hadj0 with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ((hst 0 2 h02 (by decide)).trans (hst 2 3 h23 (by decide))).trans
                (hst 3 1 h13.symm (by decide))
            · exact ((hst 0 1 h01 (by decide)).trans (hst 1 3 h13 (by decide))).trans
                (hst 3 2 h23.symm (by decide))
            · exact (hst 1 4 h14 (by decide)).trans (hst 4 3 h34.symm (by decide))
            · exact (hst 1 3 h13 (by decide)).trans (hst 3 4 h34 (by decide))
            · exact (hst 2 4 h24 (by decide)).trans (hst 4 3 h34.symm (by decide))
            · exact (hst 2 3 h23 (by decide)).trans (hst 3 4 h34 (by decide))
            · exact (hst 3 1 h13.symm (by decide)).trans (hst 1 4 h14 (by decide))
          intro a0 c0 hadj0 hst
          rcases lt_trichotomy a0.val c0.val with hlt | heq | hgt
          · exact hbypass_lt a0 c0 hlt hadj0 hst
          · exfalso; obtain rfl : a0 = c0 := Fin.ext heq
            rcases hadj0 with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩ | ⟨hne, _⟩
            · omega
            · omega
            · omega
            · omega
            · exact hne rfl
          · refine (hbypass_lt c0 a0 hgt ?_ fun r1 r2 hadj hne =>
                hst r1 r2 hadj (fun h => hne (h.trans Sym2.eq_swap))).symm
            rcases hadj0 with h | h | ⟨hne, ha, hc, hnot⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hne.symm, hc, ha, fun hpair =>
                hnot (hpair.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
                  (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩)
        have hadj_ac : lobePred a c := by
          rcases hxy with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, hne_xy, hl⟩
          · exact False.elim (hne0.left (Fin.ext h0))
          · exact False.elim (hne0.right (Fin.ext h0))
          · have hne_ac : a ≠ c := fun h => hne_xy (by rw [hxa, hyc, h])
            rcases hl with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨hne_ac, h⟩)
        have hbypass_ac := hbypass_gen a c hadj_ac hstep_del
        rw [← hxa, ← hyc] at hbypass_ac
        exact hbr_xy hbypass_ac
      constructor
      · intro hbr_uv
        by_contra hnotB
        by_cases hadj : G.Adj u v
        · exact hnot_br_lobe u v hadj hnotB hbr_uv
        · -- Non-edge: G.deleteEdges {s(u, v)} = G, which is connected!
          have hdelEq : G.deleteEdges {s(u, v)} = G := by
            ext x y
            rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            refine ⟨fun h => h.left, fun h => ⟨h, fun heq => ?_⟩⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj h
            · exact hadj h.symm
          rw [SimpleGraph.isBridge_iff, hdelEq] at hbr_uv
          exact hbr_uv (hconn u v)
      · intro hmemB
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmemB
        rcases hmemB with h | h | h
        · rw [h]; exact hbr_spoke 1 (Or.inl rfl)
        · rw [h]; exact hbr_spoke 6 (Or.inr (Or.inl rfl))
        · rw [h]; exact hbr_spoke 11 (Or.inr (Or.inr rfl))
  -- Exact maxMatchingSize G = 7
  have hnu7 : maxMatchingSize G = 7 := by
    -- Lower bound: explicit 7-edge matching
    let M7 : Finset (Sym2 (Fin 16)) :=
      {s(0, 1), s(2, 4), s(3, 5), s(6, 7), s(8, 9), s(11, 12), s(13, 14)}
    have hM7_sub : M7 ⊆ G.edgeFinset := by
      intro e he
      simp only [M7, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact SimpleGraph.mem_edgeFinset.mpr (by decide)
    have hM7_disj : ∀ e₁ ∈ M7, ∀ e₂ ∈ M7, e₁ ≠ e₂ → ∀ v : Fin 16, ¬ (v ∈ e₁ ∧ v ∈ e₂) := by
      let edgeOf : Fin 16 → Sym2 (Fin 16) := fun v =>
        match v.val with
        | 0 | 1 => s(0, 1)
        | 2 | 4 => s(2, 4)
        | 3 | 5 => s(3, 5)
        | 6 | 7 => s(6, 7)
        | 8 | 9 => s(8, 9)
        | 11 | 12 => s(11, 12)
        | 13 | 14 => s(13, 14)
        | _ => s(0, 0)
      have hedgeOf : ∀ e ∈ M7, ∀ v ∈ e, edgeOf v = e := by
        intro e he v hv
        simp only [M7, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl)
      intro e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
      exact hne ((hedgeOf e₁ h1 v hv1).symm.trans (hedgeOf e₂ h2 v hv2))
    have hM7_card : M7.card = 7 := by decide
    have hge7 : 7 ≤ maxMatchingSize G := by
      rw [← hM7_card]; exact matching_card_le_max G ⟨hM7_sub, hM7_disj⟩
    -- Upper bound: Tutte–Berge deleting {0} leaves 3 disjoint 5-vertex lobes
    have hle7 : maxMatchingSize G ≤ 7 := by
      obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
      rw [← hM.right]
      let L (q : Fin 3) : Finset (Fin 16) :=
        Finset.univ.filter fun v => 1 ≤ v.val ∧ (v.val - 1) / 5 = q.val
      have hL_card : ∀ q : Fin 3, (L q).card = 5 := by
        intro q; fin_cases q <;> decide
      -- Any lobe L q with no M-edge connecting 0 to L q has ≥ 1 unmatched vertex!
      have hL_unm : ∀ q : Fin 3, (∀ v ∈ L q, s(0, v) ∉ M) → ∃ u ∈ L q, u ∉ matchedFinset M := by
        intro q hno0
        by_contra hall
        push Not at hall
        let Mq := M.filter fun e => ∀ w ∈ e, w ∈ L q
        have hMq_m : IsEdgeMatching G Mq := edgeMatching_subset hM.left (Finset.filter_subset ..)
        have hcov : matchedFinset Mq = L q := by
          ext v
          simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Mq]
          constructor
          · rintro ⟨e, ⟨_, hall'⟩, hve⟩; exact hall' v hve
          · intro hvL
            have hvM := hall v hvL
            rw [matchedFinset, Finset.mem_filter] at hvM
            obtain ⟨e, heM, hve⟩ := hvM.right
            refine ⟨e, ⟨heM, fun w hwe => ?_⟩, hve⟩
            induction e using Sym2.ind with
            | _ x y =>
              have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hM.left.left heM)
              have hxy_in : x ∈ L q ∧ y ∈ L q := by
                rcases Sym2.mem_iff.mp hve with hvx | hvy
                · have hxL : x ∈ L q := hvx ▸ hvL
                  refine ⟨hxL, ?_⟩
                  have hxL' := (Finset.mem_filter.mp hxL).right
                  rcases hxy with ⟨h0, _⟩ | ⟨hy0, _⟩ | ⟨_, hy1, hq_eq, _, _⟩
                  · omega
                  · exfalso; exact hno0 x hxL (by
                      have hy_eq : y = 0 := Fin.ext hy0
                      rw [hy_eq, Sym2.eq_swap] at heM; exact heM)
                  · exact Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, hy1, hq_eq.symm.trans hxL'.right⟩
                · have hyL : y ∈ L q := hvy ▸ hvL
                  refine ⟨?_, hyL⟩
                  have hyL' := (Finset.mem_filter.mp hyL).right
                  rcases hxy with ⟨hx0, _⟩ | ⟨h0, _⟩ | ⟨hx1, _, hq_eq, _, _⟩
                  · exfalso; exact hno0 y hyL (by
                      have hx_eq : x = 0 := Fin.ext hx0
                      rw [hx_eq] at heM; exact heM)
                  · omega
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hq_eq.trans hyL'.right⟩
              rcases Sym2.mem_iff.mp hwe with rfl | rfl
              · exact hxy_in.left
              · exact hxy_in.right
        have h2 := matchedFinset_card_eq_two_mul hMq_m
        rw [hcov, hL_card q] at h2
        omega
      -- At most 1 lobe q : Fin 3 can have an M-edge to 0
      let hit := (Finset.univ : Finset (Fin 3)).filter fun q => ∃ v ∈ L q, s(0, v) ∈ M
      have hhit_le : hit.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro q₁ hq₁ q₂ hq₂
        obtain ⟨v₁, hv₁, hm₁⟩ := (Finset.mem_filter.mp hq₁).right
        obtain ⟨v₂, hv₂, hm₂⟩ := (Finset.mem_filter.mp hq₂).right
        have hv_eq : v₁ = v₂ := edgeMatching_eq_of_mk_mem hM.left hm₁ hm₂
        subst hv_eq
        exact Fin.ext
          ((Finset.mem_filter.mp hv₁).right.right.symm.trans (Finset.mem_filter.mp hv₂).right.right)
      -- So at least 2 lobes in univ \ hit each have an unmatched vertex (pairwise disjoint!)
      let miss := (Finset.univ : Finset (Fin 3)) \ hit
      have hmiss_card : 2 ≤ miss.card := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hit)
        rw [Finset.card_univ, Fintype.card_fin] at hs
        change 2 ≤ ((Finset.univ : Finset (Fin 3)) \ hit).card
        omega
      have hunm_ge2 : 2 ≤ (Finset.univ \ matchedFinset M).card := by
        have hsub :
            miss.biUnion (fun q => L q \ matchedFinset M) ⊆ Finset.univ \ matchedFinset M := by
          intro v hv
          rw [Finset.mem_biUnion] at hv
          obtain ⟨q, _, hvq⟩ := hv
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hvq).right⟩
        have hcard_biU : (miss.biUnion fun q => L q \ matchedFinset M).card =
            ∑ q ∈ miss, (L q \ matchedFinset M).card := by
          rw [Finset.card_biUnion]
          intro q₁ _ q₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro v h1 h2
          rw [Finset.mem_sdiff, Finset.mem_filter] at h1 h2
          exact hne (Fin.ext (h1.left.right.right.symm.trans h2.left.right.right))
        have hge_each : ∀ q ∈ miss, 1 ≤ (L q \ matchedFinset M).card := by
          intro q hq
          have hno0 : ∀ v ∈ L q, s(0, v) ∉ M := fun v hv hm =>
            (Finset.mem_sdiff.mp hq).right (Finset.mem_filter.mpr ⟨Finset.mem_univ q, v, hv, hm⟩)
          obtain ⟨u, huL, huM⟩ := hL_unm q hno0
          exact Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huL, huM⟩⟩
        calc 2 ≤ miss.card := hmiss_card
          _ = ∑ _q ∈ miss, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ q ∈ miss, (L q \ matchedFinset M).card := Finset.sum_le_sum hge_each
          _ = (miss.biUnion fun q => L q \ matchedFinset M).card := hcard_biU.symm
          _ ≤ (Finset.univ \ matchedFinset M).card := Finset.card_le_card hsub
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchedFinset M))
      rw [Finset.card_univ, Fintype.card_fin, matchedFinset_card_eq_two_mul hM.left] at hs
      omega
    exact le_antisymm hle7 hge7
  refine ⟨hreg, hconn, hbridges, hnu7, ?_⟩
  rintro ⟨M, hM⟩
  have h2 := (isPerfEdgeMatching_iff_two_mul_card hM.left).mp hM
  rw [Fintype.card_fin] at h2
  have hle := matching_card_le_max G hM.left
  omega

end Cslib.Combinatorics.HamiltonianAndGallai
