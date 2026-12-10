/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig
import Mathlib.Tactic.FinCases

/-!
# Tests, concrete witnesses, and axiom audits for `GallaiMilgramGallaiRoyRobbinsAndKonig`

Verifies ordinary-`import` transparency, zero-`Real`/`Complex` closure (`assert_not_exists Real`,
`assert_not_exists Complex`), concrete binder-free witnesses across all four pillars (Gallai–Milgram
with strict `dirCycleFour` gap, Dilworth poset equality, Rédei tournament path; Gallai–Roy–Hasse–
Vitaver on `K₃` and `Empty`; Robbins strong orientations on `Empty`, `K₃`, `K₂`, and edgeless `K̄₂`;
Gallai twins, Kőnig–Egerváry, Kőnig `Δ`-edge-coloring on `P₃`, `K₂,₃`, and edgeless graphs, and
Kőnig–Frobenius–Birkhoff regular `ℕ`-matrix decompositions), and `#guard_msgs` standard-axiom checks
for all 30 public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.GallaiMilgramGallaiRoyRobbinsAndKonig

open scoped BigOperators
open Cslib.Combinatorics.GallaiMilgramRobbins

/-! ### 1. Client-side `@[expose]` definitional transparency checks -/

/-- Definitional `@[expose]` check for `IsGraphOrientation`. -/
example :
    IsGraphOrientation (⊥ : SimpleGraph (Fin 2)) (fun _ _ => False) ↔
      (∀ u v : Fin 2, (⊥ : SimpleGraph (Fin 2)).Adj u v ↔ False ∨ False) ∧
        ∀ _ _ : Fin 2, ¬ (False ∧ False) :=
  Iff.rfl

/-- Definitional `@[expose]` check for `IsDigraphIndepSet`. -/
example :
    IsDigraphIndepSet (fun _ _ : Fin 2 => False) ∅ ↔
      ∀ u ∈ (∅ : Finset (Fin 2)), ∀ v ∈ (∅ : Finset (Fin 2)), u ≠ v → ¬ False ∧ ¬ False :=
  Iff.rfl

/-! ### 2. Pillar 1: Gallai–Milgram, Dilworth, `dirCycleFour`, and Rédei witnesses -/

/-- The directed 4-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
@[expose] def dirCycleFour (i j : Fin 4) : Prop := j = i + 1

instance instDecidableRelDirCycleFour : DecidableRel dirCycleFour := by
  unfold dirCycleFour; infer_instance

/-- Strict gap `1 < 2` in Gallai–Milgram on the directed 4-cycle `dirCycleFour`. -/
theorem dirCycleFour_strict_gallai_milgram_gap :
    minDirPathCover dirCycleFour = 1 ∧ digraphIndepNum dirCycleFour = 2 := by
  constructor
  · refine le_antisymm ?_ ?_
    · have hcov : IsVertexDisjointDirPathCover dirCycleFour {[(0 : Fin 4), 1, 2, 3]} := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_singleton.mp hp]
          refine ⟨List.cons_ne_nil _ _, by decide, ?_⟩
          simp only [List.isChain_cons_cons, dirCycleFour, List.isChain_singleton, and_true]
          decide
        · intro p₁ hp₁ p₂ hp₂ hne
          rw [Finset.mem_singleton.mp hp₁, Finset.mem_singleton.mp hp₂] at hne
          exact absurd rfl hne
        · intro v
          refine ⟨[(0 : Fin 4), 1, 2, 3], Finset.mem_singleton_self _, ?_⟩
          fin_cases v <;> decide
      have hle := (minDirPathCover_spec dirCycleFour).right _ hcov
      simpa only [Finset.card_singleton] using hle
    · rcases (minDirPathCover_spec dirCycleFour).left with ⟨P, hP, hcard⟩
      rcases hP.right.right (0 : Fin 4) with ⟨p, hp, _⟩
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨p, hp⟩
  · refine le_antisymm ?_ ?_
    · rcases (digraphIndepNum_spec dirCycleFour).left with ⟨S, hSind, hcard⟩
      rw [← hcard]
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      have hcompl : ((Finset.univ : Finset (Fin 4)) \ S).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
        omega
      have hex_adj : ∃ i : Fin 4, i ∈ S ∧ i + 1 ∈ S := by
        by_contra hnone
        push Not at hnone
        have hsub : S.image (· + (1 : Fin 4)) ⊆ Finset.univ \ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone x hxS⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective S (add_left_injective (1 : Fin 4))] at hle
        omega
      rcases hex_adj with ⟨i, hiS, hi1S⟩
      have hne : i ≠ i + 1 := by fin_cases i <;> decide
      exact (hSind i hiS (i + 1) hi1S hne).left rfl
    · have hind : IsDigraphIndepSet dirCycleFour {(0 : Fin 4), 2} := by
        intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact absurd rfl huv
      have hle := (digraphIndepNum_spec dirCycleFour).right _ hind
      have hc : ({(0 : Fin 4), 2} : Finset (Fin 4)).card = 2 := by decide
      omega

/-- Empty digraph relation on `Empty`. -/
@[expose] def emptyRel (a _ : Empty) : Prop := a.elim

instance instDecidableRelEmpty : DecidableRel emptyRel := fun a _ => a.elim

/-- Empty digraph boundary witness: `minDirPathCover = digraphIndepNum = 0`. -/
theorem empty_digraph_witness :
    minDirPathCover emptyRel = 0 ∧ digraphIndepNum emptyRel = 0 := by
  have hcov : minDirPathCover emptyRel = 0 := by
    have hspec := (minDirPathCover_spec emptyRel).right ∅
      ⟨fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _), fun v => v.elim⟩
    simp only [Finset.card_empty, Nat.le_zero] at hspec
    exact hspec
  have hind : digraphIndepNum emptyRel = 0 := by
    rcases (digraphIndepNum_spec emptyRel).left with ⟨S, _, hS⟩
    have hSe : S = ∅ := Finset.eq_empty_of_isEmpty S
    rw [hSe, Finset.card_empty] at hS
    exact hS.symm
  exact ⟨hcov, hind⟩

/-- `dirCycleFour` exhibits the strict gap `1 < 2`, a Hamiltonian path in `allDirPaths`, and
subinit cover refinement from the singleton cover. -/
theorem dirCycleFour_witness :
    minDirPathCover dirCycleFour ≤ digraphIndepNum dirCycleFour ∧
    minDirPathCover dirCycleFour = 1 ∧
    digraphIndepNum dirCycleFour = 2 ∧
    ([(0 : Fin 4), 1, 2, 3] ∈ allDirPaths dirCycleFour) ∧
    pathCoverInitFinset ({[(0 : Fin 4), 1, 2, 3]} : Finset (List (Fin 4))) = {0} ∧
    ∃ P' : Finset (List (Fin 4)), IsVertexDisjointDirPathCover dirCycleFour P' ∧
      P'.card ≤ 2 := by
  have hle := gallai_milgram_minDirPathCover_le dirCycleFour
  rcases dirCycleFour_strict_gallai_milgram_gap with ⟨h1, h2⟩
  have hmem : ([(0 : Fin 4), 1, 2, 3] ∈ allDirPaths dirCycleFour) := by
    rw [mem_allDirPaths_iff]
    refine ⟨List.cons_ne_nil _ _, by decide, ?_⟩
    simp only [List.isChain_cons_cons, dirCycleFour, List.isChain_singleton, and_true]
    decide
  have hsing : IsVertexDisjointDirPathCover dirCycleFour
      (Finset.univ.image fun v : Fin 4 => [v]) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩
    · intro p₁ hp₁ p₂ hp₂ hne v ⟨hv₁, hv₂⟩
      rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, rfl⟩
      have h12 : v₁ = v₂ := (List.mem_singleton.mp hv₁).symm.trans (List.mem_singleton.mp hv₂)
      exact hne (congrArg (fun x => [x]) h12)
    · intro v
      exact ⟨[v], Finset.mem_image_of_mem _ (Finset.mem_univ v), List.mem_singleton.mpr rfl⟩
  rcases gallai_milgram_exists_subinit_cover dirCycleFour hsing with ⟨P', hP', hcard, _⟩
  rw [h2] at hcard
  exact ⟨hle, h1, h2, hmem, by decide, P', hP', hcard⟩

/-- The 3-element V-poset (`0 < 2`, `1 < 2`) on `Fin 3`. -/
@[expose] def vPosetRel (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)

instance instDecidableRelVPoset : DecidableRel vPosetRel := by
  unfold vPosetRel; infer_instance

/-- Dilworth exact equality witness on the 3-element V-poset: `minDirPathCover = 2`. -/
theorem vPoset_dilworth_witness :
    minDirPathCover vPosetRel = digraphIndepNum vPosetRel ∧ digraphIndepNum vPosetRel = 2 := by
  have htrans : ∀ u v w : Fin 3, vPosetRel u v → vPosetRel v w → vPosetRel u w := by
    intro u v w h1 h2
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [vPosetRel] at h1 h2
  have heq : minDirPathCover vPosetRel = digraphIndepNum vPosetRel :=
    gallai_milgram_dilworth_eq vPosetRel htrans
  have hind2 : digraphIndepNum vPosetRel = 2 := by
    refine le_antisymm ?_ ?_
    · rcases (digraphIndepNum_spec vPosetRel).left with ⟨S, hSind, hScard⟩
      rw [← hScard]
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
        have hle : S.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ S
        simp only [Finset.card_fin, Fintype.card_fin] at hle ⊢
        omega)
      have h02 := hSind 0 (hSu ▸ Finset.mem_univ 0) 2 (hSu ▸ Finset.mem_univ 2) (by decide)
      exact h02.left (Or.inl ⟨rfl, rfl⟩)
    · have hind : IsDigraphIndepSet vPosetRel {(0 : Fin 3), 1} := by
        intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact absurd rfl huv
      have hle := (digraphIndepNum_spec vPosetRel).right _ hind
      have hc : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2 := by decide
      omega
  exact ⟨heq, hind2⟩

/-- Cyclic 3-tournament `0 → 1 → 2 → 0` on `Fin 3`. -/
@[expose] def cycTour3 (i j : Fin 3) : Prop := j = i + 1

instance instDecidableRelCycTour3 : DecidableRel cycTour3 := by
  unfold cycTour3; infer_instance

/-- Rédei tournament Hamiltonian path witness on `cycTour3`. -/
theorem redei_cycTour3_witness :
    digraphIndepNum cycTour3 = 1 ∧ minDirPathCover cycTour3 = 1 ∧
      ∃ p : List (Fin 3), p.Nodup ∧ p.IsChain cycTour3 ∧ p.length = 3 := by
  have htour : ∀ u v : Fin 3, u ≠ v → cycTour3 u v ∨ cycTour3 v u := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [cycTour3] at huv ⊢
  simpa only [Fintype.card_fin] using redei_hamiltonian_path_of_gallai_milgram cycTour3 htour

/-! ### 3. Pillar 2: Gallai–Roy–Hasse–Vitaver witnesses -/

/-- `K₃` with cyclic orientation `cycTour3` has `maxDirPathVertices = 3` and is `3`-colorable
(but not `2`-colorable), and the empty graph is `0`-colorable. -/
theorem gallai_roy_witnesses :
    IsGraphOrientation (⊤ : SimpleGraph (Fin 3)) cycTour3 ∧
    maxDirPathVertices cycTour3 = 3 ∧
    (⊤ : SimpleGraph (Fin 3)).Colorable 3 ∧
    ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 ∧
    (⊥ : SimpleGraph Empty).Colorable 0 := by
  have hor : IsGraphOrientation (⊤ : SimpleGraph (Fin 3)) cycTour3 := by
    refine ⟨fun u v => ?_, fun u v ⟨h1, h2⟩ => ?_⟩
    · fin_cases u <;> fin_cases v <;> simp [cycTour3]
    · fin_cases u <;> fin_cases v <;> simp [cycTour3] at h1 h2
  have hmax : maxDirPathVertices cycTour3 = 3 := by
    refine le_antisymm ?_ ?_
    · rcases (maxDirPathVertices_spec cycTour3).right with ⟨l, hnod, _, hlen⟩
      rw [← hlen]
      have hcard : l.length ≤ Fintype.card (Fin 3) := hnod.length_le_card
      simpa only [Fintype.card_fin] using hcard
    · have hle := (maxDirPathVertices_spec cycTour3).left [(0 : Fin 3), 1, 2] (by decide) (by
        simp only [List.isChain_cons_cons, cycTour3, List.isChain_singleton, and_true]; decide)
      simpa only [List.length_cons, List.length_nil] using hle
  have hcol3 : (⊤ : SimpleGraph (Fin 3)).Colorable 3 := by
    have h := gallai_roy_colorable_maxDirPathVertices (⊤ : SimpleGraph (Fin 3)) cycTour3 hor
    rw [hmax] at h
    exact h
  have hnot2 : ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
    rintro ⟨χ⟩
    have h01 : χ 0 ≠ χ 1 := χ.valid (by decide)
    have h02 : χ 0 ≠ χ 2 := χ.valid (by decide)
    have h12 : χ 1 ≠ χ 2 := χ.valid (by decide)
    have c0 := (χ 0).isLt
    have c1 := (χ 1).isLt
    have c2 := (χ 2).isLt
    have : (χ 0).val ≠ (χ 1).val := fun h => h01 (Fin.ext h)
    have : (χ 0).val ≠ (χ 2).val := fun h => h02 (Fin.ext h)
    have : (χ 1).val ≠ (χ 2).val := fun h => h12 (Fin.ext h)
    omega
  have hemp : (⊥ : SimpleGraph Empty).Colorable 0 := by
    rw [gallai_roy_colorable_iff_exists_orientation]
    refine ⟨emptyRel, instDecidableRelEmpty,
      ⟨fun a => a.elim, fun a => a.elim⟩, ?_⟩
    rcases (maxDirPathVertices_spec emptyRel).right with ⟨l, _, _, hlen⟩
    cases l with
    | nil => rw [← hlen]; exact le_rfl
    | cons a _ => exact a.elim
  exact ⟨hor, hmax, hcol3, hnot2, hemp⟩

/-! ### 4. Pillar 3: Robbins's strong orientation theorem witnesses -/

/-- Robbins's theorem separates strongly orientable (`Empty`, `K₃`) from non-strongly-orientable
(`K₂` with a bridge, `⊥` on `Fin 2` disconnected) graphs. -/
theorem robbins_witnesses :
    (∃ D : Empty → Empty → Prop, IsGraphOrientation (⊥ : SimpleGraph Empty) D ∧
      ∀ u v : Empty, Relation.ReflTransGen D u v) ∧
    (∃ D : Fin 3 → Fin 3 → Prop, IsGraphOrientation (⊤ : SimpleGraph (Fin 3)) D ∧
      ∀ u v : Fin 3, Relation.ReflTransGen D u v) ∧
    ¬ (∃ D : Fin 2 → Fin 2 → Prop, IsGraphOrientation (⊤ : SimpleGraph (Fin 2)) D ∧
      ∀ u v : Fin 2, Relation.ReflTransGen D u v) ∧
    ¬ (∃ D : Fin 2 → Fin 2 → Prop, IsGraphOrientation (⊥ : SimpleGraph (Fin 2)) D ∧
      ∀ u v : Fin 2, Relation.ReflTransGen D u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [robbins_strong_orientation_iff]
    exact ⟨Or.inr inferInstance, fun e => e.ind (fun u _ => u.elim)⟩
  · rw [robbins_strong_orientation_iff]
    refine ⟨Or.inl (SimpleGraph.connected_top), fun e hbr => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hbr (h ▸ SimpleGraph.Reachable.refl u)
      obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
        fin_cases u <;> fin_cases v <;> simp at huv
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
      have h1 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(u, v)}).Adj u w := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hwu.symm, fun h => ?_⟩
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwv h2
        · exact huv h1
      have h2 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(u, v)}).Adj w v := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hwv, fun h => ?_⟩
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwu h1
        · exact hwv h1
      exact (SimpleGraph.isBridge_iff.mp hbr) (h1.reachable.trans h2.reachable)
  · rw [robbins_strong_orientation_iff]
    rintro ⟨_, hnob⟩
    refine hnob s((0 : Fin 2), 1) ?_
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨w⟩
    cases w with
    | @cons _ b _ h0b _ =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h0b
      fin_cases b
      · exact h0b.left rfl
      · exact h0b.right rfl
  · rw [robbins_strong_orientation_iff]
    rintro ⟨hconn | hemp, _⟩
    · obtain ⟨w⟩ := hconn (0 : Fin 2) 1
      cases w with
      | cons h _ => exact h
    · exact hemp.false 0

/-! ### 5. Pillar 4: Gallai twins, Kőnig–Egerváry, Kőnig `Δ`-edge-coloring, & Birkhoff–Kőnig -/

/-- The 3-vertex path graph `P₃` (`0 — 1 — 2`) on `Fin 3`. -/
@[expose] def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp_all⟩

instance instDecidableRelPathThree : DecidableRel pathThreeGraph.Adj := by
  intro u v; unfold pathThreeGraph; dsimp only; infer_instance

/-- On `P₃`, `α = 2`, `τ = 1`, `ν = 1`, `ρ = 2`, satisfying both Gallai identities, Kőnig–Egerváry
duality, and Kőnig's exact `Δ = 2` edge-coloring index on `pathThreeGraph.lineGraph`. -/
theorem pathThree_gallai_konig_witness :
    pathThreeGraph.indepNum = 2 ∧
    pathThreeGraph.vertexCoverNum = 1 ∧
    (∃ M : pathThreeGraph.Subgraph, M.IsMaximumMatching ∧ M.edgeSet.ncard = 1) ∧
    minEdgeCoverCard pathThreeGraph = 2 ∧
    pathThreeGraph.lineGraph.chromaticNumber = 2 ∧
    pathThreeGraph.lineGraph.Colorable 2 ∧
    ¬ pathThreeGraph.lineGraph.Colorable 1 := by
  have hbip : pathThreeGraph.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v : Fin 3 => if v = 1 then (1 : Fin 2) else 0)
      fun {u v} huv => by fin_cases u <;> fin_cases v <;> simp_all [pathThreeGraph]⟩
  have hdeg : ∀ v : Fin 3, 1 ≤ pathThreeGraph.degree v := by
    intro v
    have hcard : pathThreeGraph.degree v = (pathThreeGraph.neighborFinset v).card :=
      (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    rw [hcard]
    fin_cases v <;> decide
  have hmaxd : pathThreeGraph.maxDegree = 2 := by
    refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_) ?_
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases v <;> decide
    · have h1 := pathThreeGraph.degree_le_maxDegree 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
      have hc : (pathThreeGraph.neighborFinset 1).card = 2 := by decide
      omega
  have hτ : pathThreeGraph.vertexCoverNum = 1 := by
    refine le_antisymm ?_ ?_
    · have hcov : pathThreeGraph.IsVertexCover ({(1 : Fin 3)} : Set (Fin 3)) := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [pathThreeGraph]
      simpa only [Set.encard_singleton] using hcov.vertexCoverNum_le
    · rcases pathThreeGraph.vertexCoverNum_exists with ⟨C, hCcard, hC⟩
      rw [← hCcard]
      have h01 : pathThreeGraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
      have hne : C.Nonempty := by
        rcases hC h01 with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      exact Set.one_le_encard_iff_nonempty.mpr hne
  obtain ⟨M, hM⟩ := pathThreeGraph.exists_isMaximumMatching
  have hg1 := gallai_indepNum_add_vertexCoverNum pathThreeGraph
  have hke := konig_egervary_bipartite_duality pathThreeGraph hbip hM
  have hcol := konig_bipartite_edgeColorable_and_index pathThreeGraph hbip
  have hα : pathThreeGraph.indepNum = 2 := by
    rw [hτ, Fintype.card_fin] at hg1
    have hcast : ((pathThreeGraph.indepNum + 1 : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hg1
    have hnat : pathThreeGraph.indepNum + 1 = 3 := Nat.cast_injective hcast
    omega
  have hν : M.edgeSet.ncard = 1 := by
    have h1 : (M.edgeSet.ncard : ℕ∞) = ((1 : ℕ) : ℕ∞) := by
      simpa only [hτ, Nat.cast_one] using hke.left
    exact Nat.cast_injective h1
  have hρ : minEdgeCoverCard pathThreeGraph = 2 := by
    have := hke.right hdeg; omega
  have hidx : pathThreeGraph.lineGraph.chromaticNumber = 2 := by
    rw [hcol.right.left, hmaxd]; rfl
  have hc2 : pathThreeGraph.lineGraph.Colorable 2 := (hcol.right.right 2).mpr (by omega)
  have hnc1 : ¬ pathThreeGraph.lineGraph.Colorable 1 := by
    rw [hcol.right.right 1]; omega
  exact ⟨hα, hτ, ⟨M, hM, hν⟩, hρ, hidx, hc2, hnc1⟩

/-- On the non-bipartite odd cycle `K₃`, both Gallai twin identities hold
(`α + τ = 1 + 2 = 3`, `ν + ρ = 1 + 2 = 3`), while Kőnig–Egerváry strictly fails
(`ν = 1 < 2 = τ`). -/
theorem completeThree_nonbipartite_gallai_witness :
    (⊤ : SimpleGraph (Fin 3)).indepNum = 1 ∧
    (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 ∧
    (∃ M : (⊤ : SimpleGraph (Fin 3)).Subgraph, M.IsMaximumMatching ∧ M.edgeSet.ncard = 1) ∧
    minEdgeCoverCard (⊤ : SimpleGraph (Fin 3)) = 2 := by
  have hdeg : ∀ v : Fin 3, 1 ≤ (⊤ : SimpleGraph (Fin 3)).degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  have hα : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
    refine le_antisymm ?_ ?_
    · rcases (⊤ : SimpleGraph (Fin 3)).exists_isNIndepSet_indepNum with ⟨S, hS⟩
      rw [← hS.card_eq]
      by_contra hgt
      have h1lt : 1 < S.card := by omega
      rcases Finset.one_lt_card.mp h1lt with ⟨u, hu, v, hv, huv⟩
      exact hS.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv huv
    · have hind : (⊤ : SimpleGraph (Fin 3)).IsIndepSet ({(0 : Fin 3)} : Finset (Fin 3)) := by
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
        exact absurd (hu.trans hv.symm) huv
      simpa only [Finset.card_singleton] using hind.card_le_indepNum
  have hτ : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
    have hg1 := gallai_indepNum_add_vertexCoverNum (⊤ : SimpleGraph (Fin 3))
    have hfin : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum ≠ ⊤ :=
      SimpleGraph.vertexCoverNum_ne_top_of_finite
    rcases ENat.ne_top_iff_exists.mp hfin with ⟨τ, hτ_eq⟩
    rw [hα, ← hτ_eq, Fintype.card_fin] at hg1
    have hcast : ((1 + τ : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hg1
    have hnat : 1 + τ = 3 := Nat.cast_injective hcast
    have hτ2 : τ = 2 := by omega
    rw [← hτ_eq, hτ2]
    rfl
  obtain ⟨M, hM⟩ := (⊤ : SimpleGraph (Fin 3)).exists_isMaximumMatching
  have hν : M.edgeSet.ncard = 1 := by
    refine le_antisymm ?_ ?_
    · have h2 := hM.isMatching.ncard_verts_eq_two_mul
      have hle : M.verts.ncard ≤ 3 := by
        calc M.verts.ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _)
          _ = 3 := by rw [Set.ncard_univ, Nat.card_fin]
      omega
    · let H : (⊤ : SimpleGraph (Fin 3)).Subgraph :=
        { verts := {(0 : Fin 3), 1}
          Adj := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
          adj_sub := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
          edge_vert := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
          symm := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩ }
      have hH_mat : H.IsMatching := by
        rintro v (rfl | rfl)
        · refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun w hw => ?_⟩
          rcases hw with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · simp at h
        · refine ⟨0, Or.inr ⟨rfl, rfl⟩, fun w hw => ?_⟩
          rcases hw with ⟨h, _⟩ | ⟨_, rfl⟩
          · simp at h
          · rfl
      have hH_ge : 1 ≤ H.edgeSet.ncard :=
        (Set.ncard_pos (s := H.edgeSet)).mpr ⟨s(0, 1), Or.inl ⟨rfl, rfl⟩⟩
      exact hH_ge.trans ((SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mp hM).right H hH_mat)
  have hg2 := gallai_maxMatch_add_minEdgeCoverCard (⊤ : SimpleGraph (Fin 3)) hdeg hM
  simp only [Fintype.card_fin] at hg2
  exact ⟨hα, hτ, ⟨M, hM, hν⟩, by omega⟩

/-- Complete bipartite graph `K_{2, 3}` on `Fin 2 ⊕ Fin 3`. -/
@[expose] def k23Graph : SimpleGraph (Fin 2 ⊕ Fin 3) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨fun u v h => h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

instance instDecidableRelK23 : DecidableRel k23Graph.Adj := by
  intro u v; unfold k23Graph; dsimp only; infer_instance

/-- Complete bipartite graph `K_{2, 3}` has `k23Graph.lineGraph.chromaticNumber = 3`. -/
theorem k23_konig_edgeColoring_witness :
    k23Graph.lineGraph.Colorable 3 ∧
    k23Graph.lineGraph.chromaticNumber = 3 ∧
    ¬ k23Graph.lineGraph.Colorable 2 := by
  have hbip : k23Graph.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v)
      fun {u v} huv => by cases u <;> cases v <;> simp [k23Graph] at huv ⊢⟩
  have hmaxd : k23Graph.maxDegree = 3 := by
    refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_) ?_
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      cases v with
      | inl i => fin_cases i; all_goals decide
      | inr j => fin_cases j; all_goals decide
    · have h0 := k23Graph.degree_le_maxDegree (Sum.inl 0)
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h0
      have hc : (k23Graph.neighborFinset (Sum.inl 0)).card = 3 := by decide
      omega
  have hcol := konig_bipartite_edgeColorable_and_index k23Graph hbip
  refine ⟨(hcol.right.right 3).mpr (by omega), by rw [hcol.right.left, hmaxd]; rfl, ?_⟩
  rw [hcol.right.right 2]; omega

/-- Edgeless boundary (`Δ = 0`): `(⊥ : SimpleGraph (Fin 2)).lineGraph` is `0`-colorable with
chromatic number `0`. -/
theorem edgeless_konig_edgeColoring_witness :
    (⊥ : SimpleGraph (Fin 2)).lineGraph.Colorable 0 ∧
    (⊥ : SimpleGraph (Fin 2)).lineGraph.chromaticNumber = 0 := by
  have hbip : (⊥ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) fun h => False.elim h⟩
  have hcol := konig_bipartite_edgeColorable_and_index (⊥ : SimpleGraph (Fin 2)) hbip
  have hmax0 : (⊥ : SimpleGraph (Fin 2)).maxDegree = 0 := SimpleGraph.maxDegree_bot_eq_zero
  rw [hmax0] at hcol
  exact ⟨hcol.left, by simpa only [Nat.cast_zero] using hcol.right.left⟩

/-- Kőnig–Frobenius–Birkhoff `ℕ`-matrix witnesses: `2`-regular `3 × 3` matrix, repeated-entry
`2`-regular `2 × 2` matrix, empty `0 × 0` matrix, and non-regular exclusion. -/
theorem birkhoff_natMatrix_witnesses :
    (∃ σ : Fin 2 → Equiv.Perm (Fin 3),
      (Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] : Matrix (Fin 3) (Fin 3) ℕ) =
        ∑ r : Fin 2, ((σ r).toPEquiv.toMatrix : Matrix (Fin 3) (Fin 3) ℕ)) ∧
    (∃ σ : Fin 2 → Equiv.Perm (Fin 2),
      (Matrix.of ![![2, 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) ℕ) =
        ∑ r : Fin 2, ((σ r).toPEquiv.toMatrix : Matrix (Fin 2) (Fin 2) ℕ)) ∧
    (∃ σ : Fin 3 → Equiv.Perm (Fin 0),
      (0 : Matrix (Fin 0) (Fin 0) ℕ) =
        ∑ r : Fin 3, ((σ r).toPEquiv.toMatrix : Matrix (Fin 0) (Fin 0) ℕ)) ∧
    ¬ (∃ σ : Fin 1 → Equiv.Perm (Fin 2),
      (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℕ) =
        ∑ r : Fin 1, ((σ r).toPEquiv.toMatrix : Matrix (Fin 2) (Fin 2) ℕ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [konig_birkhoff_permNatMatrix_sum_iff]
    exact ⟨fun i => by fin_cases i <;> decide, fun j => by fin_cases j <;> decide⟩
  · rw [konig_birkhoff_permNatMatrix_sum_iff]
    exact ⟨fun i => by fin_cases i <;> decide, fun j => by fin_cases j <;> decide⟩
  · rw [konig_birkhoff_permNatMatrix_sum_iff]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  · rw [konig_birkhoff_permNatMatrix_sum_iff]
    rintro ⟨hrow, _⟩
    have h1 := hrow 1
    revert h1; decide

/-! ### 6. Exhaustive `#guard_msgs #print axioms` audit across all 30 public declarations -/

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.IsVertexDisjointDirPathCover' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsVertexDisjointDirPathCover

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.instDecidableIsVertexDisjointDirPathCover'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsVertexDisjointDirPathCover

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.pathCoverInitFinset' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pathCoverInitFinset

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.IsDigraphIndepSet' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsDigraphIndepSet

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.instDecidableIsDigraphIndepSet' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsDigraphIndepSet

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.digraphIndepNum' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digraphIndepNum

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.allDirPaths' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allDirPaths

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.minDirPathCover' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minDirPathCover

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.mem_allDirPaths_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_allDirPaths_iff

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.minDirPathCover_spec' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minDirPathCover_spec

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.digraphIndepNum_spec' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digraphIndepNum_spec

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.gallai_milgram_exists_subinit_cover'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gallai_milgram_exists_subinit_cover

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.gallai_milgram_minDirPathCover_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gallai_milgram_minDirPathCover_le

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.gallai_milgram_dilworth_eq' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gallai_milgram_dilworth_eq

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.redei_hamiltonian_path_of_gallai_milgram'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms redei_hamiltonian_path_of_gallai_milgram

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.IsGraphOrientation'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IsGraphOrientation

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.maxDirPathVertices' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maxDirPathVertices

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.maxDirPathVertices_spec' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maxDirPathVertices_spec

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.gallai_roy_colorable_maxDirPathVertices'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gallai_roy_colorable_maxDirPathVertices

/-- info:
  'Cslib.Combinatorics.GallaiMilgramRobbins.gallai_roy_colorable_iff_exists_orientation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gallai_roy_colorable_iff_exists_orientation

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.robbins_strong_orientation_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms robbins_strong_orientation_iff

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.IsFinsetEdgeCover' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsFinsetEdgeCover

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.instDecidableIsFinsetEdgeCover' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsFinsetEdgeCover

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.minEdgeCoverCard' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minEdgeCoverCard

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.minEdgeCoverCard_spec' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minEdgeCoverCard_spec

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.gallai_indepNum_add_vertexCoverNum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gallai_indepNum_add_vertexCoverNum

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.gallai_maxMatch_add_minEdgeCoverCard'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gallai_maxMatch_add_minEdgeCoverCard

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.konig_egervary_bipartite_duality'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms konig_egervary_bipartite_duality

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.konig_bipartite_edgeColorable_and_index'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms konig_bipartite_edgeColorable_and_index

/-- info: 'Cslib.Combinatorics.GallaiMilgramRobbins.konig_birkhoff_permNatMatrix_sum_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms konig_birkhoff_permNatMatrix_sum_iff

end CslibFrontierTests.GallaiMilgramGallaiRoyRobbinsAndKonig
