/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs

/-!
# Client tests and axiom audits for chordal and perfect graphs

Concrete binder-free witnesses across all parts of `ChordalDiracGavrilAndLovaszPerfectGraphs`,
exercising every conjunct of every public theorem plus exhaustive `#guard_msgs #print axioms`
audits on all `40` public declarations (`19` definitions, `4` instances, and `17` theorems).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.ChordalAndPerfectGraphs

open Cslib.Combinatorics.ChordalAndPerfectGraphs

/-! ### 1. Computable kernel-decided witnesses -/

theorem empty_chordal_and_perfect :
    IsChordalGraph (⊥ : SimpleGraph Empty) ∧ IsBergePerfect (⊥ : SimpleGraph Empty) := by
  decide

theorem fin1_chordal_and_perfect :
    IsChordalGraph (⊥ : SimpleGraph (Fin 1)) ∧ IsBergePerfect (⊥ : SimpleGraph (Fin 1)) := by
  decide

theorem fin3_bot_and_top_chordal_perfect :
    IsChordalGraph (⊥ : SimpleGraph (Fin 3)) ∧
      IsBergePerfect (⊥ : SimpleGraph (Fin 3)) ∧
      IsChordalGraph (⊤ : SimpleGraph (Fin 3)) ∧
      IsBergePerfect (⊤ : SimpleGraph (Fin 3)) := by
  decide

theorem cycle4_perfect_and_not_chordal :
    IsBergePerfect (SimpleGraph.cycleGraph 4) ∧
      ¬ IsChordalGraph (SimpleGraph.cycleGraph 4) := by
  obtain ⟨_, _, _, _, _, _, _, _, hc4⟩ := oddHole_and_oddAntihole_imperfect (k := 2) (by decide)
  exact hc4

/-- Diamond graph `K_4 - e` on `Fin 4` (missing edge `{0, 3}`). -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ h => ⟨h.left.symm, fun h' => h.right (h'.symm.imp And.symm And.symm)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable adjacency decidability for `diamondGraph`. -/
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

theorem diamond_isChordal : IsChordalGraph diamondGraph := by
  refine (dirac_fulkerson_gross_chordal_iff diamondGraph).left.2 ⟨Equiv.refl (Fin 4), ?_⟩
  unfold IsPerfectElimOrder
  decide

theorem diamond_isBergePerfect : IsBergePerfect diamondGraph :=
  (chordal_and_cochordal_isBergePerfect diamond_isChordal).left

/-! ### 2. Dirac, Fulkerson–Gross, tree Helly, and Gavril witnesses -/

theorem diamond_dirac_minSep_isClique_witness :
    IsMinVertexSeparator diamondGraph 0 3 {1, 2} ∧
      diamondGraph.IsClique (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (∀ u v : Fin 4, ∀ K : Finset (Fin 4),
        IsMinVertexSeparator diamondGraph u v K → diamondGraph.IsClique (K : Set (Fin 4))) := by
  have hall := (dirac_isChordalGraph_iff_minSep_isClique diamondGraph).1 diamond_isChordal
  have hsep : diamondGraph.IsVertexSeparator 0 3 {1, 2} := by
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
    refine ⟨by decide, by decide, fun p => ?_⟩
    cases p with
    | @cons _ w _ h0w q =>
      have hw : w ∈ ({1, 2} : Finset (Fin 4)) := by
        fin_cases w <;> first | exact absurd h0w (by decide) | decide
      exact ⟨w, List.mem_cons_of_mem _ q.start_mem_support, hw⟩
  have hmin : IsMinVertexSeparator diamondGraph 0 3 {1, 2} := by
    refine ⟨hsep, fun K' hsub hsep' => ?_⟩
    have hnot_all : ¬ ((1 : Fin 4) ∈ K' ∧ (2 : Fin 4) ∈ K') := fun ⟨h1, h2⟩ => by
      have hsup : ({1, 2} : Finset (Fin 4)) ⊆ K' :=
        Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2)
      exact hsub.not_subset hsup
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk] at hsep'
    by_cases h1 : (1 : Fin 4) ∈ K'
    · have h2 : (2 : Fin 4) ∉ K' := fun h => hnot_all ⟨h1, h⟩
      let p : diamondGraph.Walk 0 3 :=
        SimpleGraph.Walk.cons (v := 2) (by decide)
          (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil)
      obtain ⟨z, hz, hzK⟩ := hsep'.right.right p
      simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hsep'.left hzK
      · exact h2 hzK
      · exact hsep'.right.left hzK
    · let p : diamondGraph.Walk 0 3 :=
        SimpleGraph.Walk.cons (v := 1) (by decide)
          (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil)
      obtain ⟨z, hz, hzK⟩ := hsep'.right.right p
      simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hsep'.left hzK
      · exact h1 hzK
      · exact hsep'.right.left hzK
  exact ⟨hmin, hall 0 3 {1, 2} hmin, hall⟩

theorem diamond_dirac_two_nonadj_simplicial_in :
    ∃ x y : Fin 4, x ≠ y ∧ ¬ diamondGraph.Adj x y ∧
      IsSimplicialIn diamondGraph Finset.univ x ∧
      IsSimplicialIn diamondGraph Finset.univ y := by
  refine dirac_two_nonadj_simplicial_in diamond_isChordal ?_
  intro hclq
  exact absurd (hclq (Finset.mem_univ (0 : Fin 4)) (Finset.mem_univ (3 : Fin 4)) (by decide))
    (by decide)

theorem fin3_and_diamond_dirac_two_simplicial_vertices :
    (∃ x y : Fin 3, x ≠ y ∧
      IsSimplicialVertex (⊤ : SimpleGraph (Fin 3)) x ∧
      IsSimplicialVertex (⊤ : SimpleGraph (Fin 3)) y) ∧
    (∃ x y : Fin 4, x ≠ y ∧ ¬ diamondGraph.Adj x y ∧
      IsSimplicialVertex diamondGraph x ∧ IsSimplicialVertex diamondGraph y) := by
  have hk3 :=
    (dirac_two_simplicial_vertices fin3_bot_and_top_chordal_perfect.right.right.left (by decide))
      |>.left
  have hd := (dirac_two_simplicial_vertices diamond_isChordal (by decide)).right fun htop => by
    have hadj : diamondGraph.Adj (0 : Fin 4) (3 : Fin 4) := by rw [htop]; decide
    exact absurd hadj (by decide)
  exact ⟨hk3, hd⟩

theorem diamond_fulkerson_gross_peo_simplicial_and_gavril :
    (∃ σ : Fin 4 ≃ Fin 4, IsPerfectElimOrder diamondGraph σ) ∧
      (∀ S : Finset (Fin 4), S.Nonempty → ∃ v ∈ S, IsSimplicialIn diamondGraph S v) ∧
      HasSubtreeIntersectionRep diamondGraph := by
  obtain ⟨hpeo, hsimp⟩ := dirac_fulkerson_gross_chordal_iff diamondGraph
  exact ⟨hpeo.1 diamond_isChordal, hsimp.1 diamond_isChordal,
    (gavril_chordal_iff_subtree_intersection diamondGraph).1 diamond_isChordal⟩

/-- Path tree `P_3` (`0 - 1 - 2`) on `Fin 3` for a concrete tree Helly witness. -/
@[expose] def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun x h => absurd h (by revert x; decide)⟩

/-- Computable adjacency decidability for `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj :=
  fun u v => inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

theorem path3_chordal_and_perfect_decide :
    IsChordalGraph path3Graph ∧ IsBergePerfect path3Graph := by
  decide

private theorem path3Graph_isTree : path3Graph.IsTree := by
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · have h1 : ∀ w : Fin 3, path3Graph.Reachable w 1 := by
      intro w
      fin_cases w
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h1 u).trans (h1 v).symm
  · intro u p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have hcard : p.support.tail.length ≤ 3 := by
      have hsub := hnd.length_le_card
      simpa using hsub
    have htail_len : p.support.tail.length = p.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hlen3 : p.length = 3 := by omega
    have hv0 : p.getVert 0 = u := SimpleGraph.Walk.getVert_zero p
    have hv3 : p.getVert 3 = u := by
      have := SimpleGraph.Walk.getVert_length p
      rwa [hlen3] at this
    have ha01 : path3Graph.Adj u (p.getVert 1) := by
      have h := SimpleGraph.Walk.adj_getVert_succ p (i := 0) (by omega)
      rwa [hv0] at h
    have ha12 : path3Graph.Adj (p.getVert 1) (p.getVert 2) :=
      SimpleGraph.Walk.adj_getVert_succ p (i := 1) (by omega)
    have ha20 : path3Graph.Adj (p.getVert 2) u := by
      have h := SimpleGraph.Walk.adj_getVert_succ p (i := 2) (by omega)
      rwa [hv3] at h
    have hnot_tri : ∀ a b c : Fin 3,
        ¬ (path3Graph.Adj a b ∧ path3Graph.Adj b c ∧ path3Graph.Adj c a) := by decide
    exact hnot_tri u (p.getVert 1) (p.getVert 2) ⟨ha01, ha12, ha20⟩

theorem path3_helly_three_subtrees :
    ∃ w : Fin 3, ∀ i : Fin 3,
      w ∈ (match i with | 0 => ({0, 1} : Finset (Fin 3)) | 1 => {1, 2} | 2 => {0, 1, 2}) := by
  let U : Fin 3 → Finset (Fin 3) := fun i =>
    match i with | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 1, 2}
  refine helly_subtrees_of_isTree path3Graph_isTree U ?_ ?_
  · intro i
    fin_cases i
    · refine ⟨by decide, fun x hx y hy => ?_⟩
      fin_cases x <;> fin_cases y
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil,
          fun z hz => by simp_all [U]⟩
      · exact absurd hy (by decide)
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> decide⟩
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
      · exact absurd hy (by decide)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
    · refine ⟨by decide, fun x hx y hy => ?_⟩
      fin_cases x <;> fin_cases y
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact absurd hy (by decide)
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil,
          fun z hz => by simp_all [U]⟩
      · exact absurd hy (by decide)
      · exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> decide⟩
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp_all [U]⟩
    · refine ⟨by decide, fun x _ y _ => ?_⟩
      obtain ⟨p⟩ := path3Graph_isTree.connected x y
      exact ⟨p, fun z _ => by fin_cases z <;> decide⟩
  · intro i j
    refine ⟨1, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
    · fin_cases i <;> decide
    · fin_cases j <;> decide

/-! ### 3. Berge invariants, Mathlib bridge, Lovász Replication & Perfect Graph Theorem -/

theorem diamond_invariants_and_mathlib_bridge :
    inducedCliqueNum diamondGraph Finset.univ = diamondGraph.cliqueNum ∧
      inducedIndepNum diamondGraph Finset.univ = diamondGraph.indepNum ∧
      (inducedChromNum diamondGraph Finset.univ : ℕ∞) = diamondGraph.chromaticNumber ∧
      inducedCliqueNum diamondGraph Finset.univ = 3 ∧
      inducedIndepNum diamondGraph Finset.univ = 2 ∧
      inducedChromNum diamondGraph Finset.univ = 3 := by
  obtain ⟨hωb, hαb, hχb⟩ := inducedGraphInvariants_univ_eq_mathlib diamondGraph
  have hω : inducedCliqueNum diamondGraph Finset.univ = 3 := by decide
  have hα : inducedIndepNum diamondGraph Finset.univ = 2 := by decide
  have hχ : inducedChromNum diamondGraph Finset.univ = 3 := by
    rw [diamond_isBergePerfect Finset.univ, hω]
  exact ⟨hωb, hαb, hχb, hω, hα, hχ⟩

theorem diamond_invariants_basic_witness :
    inducedCliqueNum diamondGraph ∅ = 0 ∧
      inducedIndepNum diamondGraph ∅ = 0 ∧
      inducedChromNum diamondGraph ∅ = 0 ∧
      inducedCliqueNum diamondGraph Finset.univ ≤ inducedChromNum diamondGraph Finset.univ ∧
      (Finset.univ : Finset (Fin 4)).card ≤
        inducedIndepNum diamondGraph Finset.univ * inducedChromNum diamondGraph Finset.univ ∧
      inducedCliqueNum diamondGraphᶜ Finset.univ = inducedIndepNum diamondGraph Finset.univ ∧
      inducedIndepNum diamondGraphᶜ Finset.univ = inducedCliqueNum diamondGraph Finset.univ :=
  inducedGraphInvariants_basic diamondGraph Finset.univ

theorem cycle4_replicated_isBergePerfect :
    IsBergePerfect (replicateVertexGraph (SimpleGraph.cycleGraph 4) 0) :=
  lovasz_replication_isBergePerfect cycle4_perfect_and_not_chordal.left 0

theorem diamond_lovasz_product_and_compl :
    (∀ S : Finset (Fin 4),
        S.card ≤ inducedCliqueNum diamondGraph S * inducedIndepNum diamondGraph S) ∧
      IsBergePerfect diamondGraphᶜ ∧
      IsBergePerfect (SimpleGraph.cycleGraph 4)ᶜ := by
  have hprod := (lovasz_isBergePerfect_iff_card_le diamondGraph).1 diamond_isBergePerfect
  have hd_compl := (lovasz_perfect_graph_theorem diamondGraph).1 diamond_isBergePerfect
  have hc4_compl :=
    (lovasz_perfect_graph_theorem (SimpleGraph.cycleGraph 4)).1 cycle4_perfect_and_not_chordal.left
  exact ⟨hprod, hd_compl, hc4_compl⟩

/-! ### 4. Classical perfect classes, Földes–Hammer split graphs, interval/AT, & odd holes -/

theorem diamond_chordal_cochordal_perfect :
    IsBergePerfect diamondGraph ∧ IsBergePerfect diamondGraphᶜ ∧
      ∀ S : Finset (Fin 4), inducedChromNum diamondGraphᶜ S = inducedIndepNum diamondGraph S :=
  chordal_and_cochordal_isBergePerfect diamond_isChordal

theorem cycle4_bipartite_cobipartite_perfect :
    IsBergePerfect (SimpleGraph.cycleGraph 4) ∧ IsBergePerfect (SimpleGraph.cycleGraph 4)ᶜ := by
  refine bipartite_and_cobipartite_isBergePerfect ?_
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v hadj
  fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide

theorem fin4_top_comparability_and_cocomparability_perfect :
    IsBergePerfect (⊤ : SimpleGraph (Fin 4)) ∧ IsBergePerfect (⊤ : SimpleGraph (Fin 4))ᶜ := by
  refine comparability_and_cocomparability_isBergePerfect
    ⟨fun a b => a.val < b.val, fun _ => Nat.lt_irrefl _, fun _ _ _ => Nat.lt_trans, ?_⟩
  intro x y
  simp only [SimpleGraph.top_adj, ne_eq]
  constructor
  · intro hne
    have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
    omega
  · rintro (h | h) <;> (intro heq; subst heq; omega)

theorem diamond_and_cycle4_foldes_hammer_split :
    IsSplitGraph diamondGraph ∧
      (IsChordalGraph diamondGraph ∧ IsChordalGraph diamondGraphᶜ) ∧
      (IsTwoK2Free diamondGraph ∧
        ∀ L : List (Fin 4), IsInducedHole diamondGraph L → L.length ≠ 4 ∧ L.length ≠ 5) ∧
      IsBergePerfect diamondGraph ∧
      ¬ IsSplitGraph (SimpleGraph.cycleGraph 4) := by
  have hsplit : IsSplitGraph diamondGraph := by
    refine ⟨{1, 2}, ?_, ?_⟩
    · intro x hx y hy hne
      fin_cases x <;> fin_cases y <;> simp_all [diamondGraph]
    · intro x hx y hy
      fin_cases x <;> fin_cases y <;> simp_all [diamondGraph]
  obtain ⟨hchord, hforb, hperf⟩ := foldes_hammer_split_graph_iff diamondGraph
  have hnot_c4 : ¬ IsSplitGraph (SimpleGraph.cycleGraph 4) := fun hs =>
    cycle4_perfect_and_not_chordal.right
      ((foldes_hammer_split_graph_iff (SimpleGraph.cycleGraph 4)).left.1 hs).left
  exact ⟨hsplit, hchord.1 hsplit, hforb.1 hsplit, hperf hsplit, hnot_c4⟩

/-- Claw graph `K_{1,3}` on `Fin 4` (center `0`, leaves `1, 2, 3`). -/
@[expose] def clawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Computable adjacency decidability for `clawGraph`. -/
instance instDecidableRelClawGraphAdj : DecidableRel clawGraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

theorem claw_interval_and_subdividedClaw_separation :
    (IsIntervalGraph clawGraph ∧ IsChordalGraph clawGraph ∧ IsBergePerfect clawGraph ∧
      IsComparabilityGraph clawGraphᶜ ∧
      ∀ a b c : Fin 4, ¬ IsAsteroidalTriple clawGraph a b c) ∧
    (subdividedClawGraph.IsTree ∧ IsChordalGraph subdividedClawGraph ∧
      IsBergePerfect subdividedClawGraph ∧
      IsAsteroidalTriple subdividedClawGraph 4 5 6 ∧ ¬ IsIntervalGraph subdividedClawGraph) := by
  have hint : IsIntervalGraph clawGraph := by
    let l : Fin 4 → ℤ := fun i => match i with | 0 => -5 | 1 => -5 | 2 => 0 | 3 => 4
    let r : Fin 4 → ℤ := fun i => match i with | 0 => 5 | 1 => -4 | 2 => 1 | 3 => 5
    refine ⟨l, r, fun v => by fin_cases v <;> decide, fun u v huv => ?_⟩
    fin_cases u <;> fin_cases v <;> simp [clawGraph, l, r] at huv ⊢
  obtain ⟨hclaw_fn, hsep_claw⟩ := intervalGraph_chordal_perfect_atFree_and_separation clawGraph
  obtain ⟨hch, hpf, hcc, hat⟩ := hclaw_fn hint
  exact ⟨⟨hint, hch, hpf, hcc, hat⟩, hsep_claw⟩

theorem cycle5_and_cycle7_oddHole_oddAntihole_imperfect :
    (inducedCliqueNum (SimpleGraph.cycleGraph 5) Finset.univ = 2 ∧
      inducedIndepNum (SimpleGraph.cycleGraph 5) Finset.univ = 2 ∧
      inducedChromNum (SimpleGraph.cycleGraph 5) Finset.univ = 3 ∧
      ¬ IsBergePerfect (SimpleGraph.cycleGraph 5) ∧
      inducedCliqueNum (SimpleGraph.cycleGraph 5)ᶜ Finset.univ = 2 ∧
      inducedIndepNum (SimpleGraph.cycleGraph 5)ᶜ Finset.univ = 2 ∧
      inducedChromNum (SimpleGraph.cycleGraph 5)ᶜ Finset.univ = 3 ∧
      ¬ IsBergePerfect (SimpleGraph.cycleGraph 5)ᶜ) ∧
    (inducedCliqueNum (SimpleGraph.cycleGraph 7) Finset.univ = 2 ∧
      inducedIndepNum (SimpleGraph.cycleGraph 7) Finset.univ = 3 ∧
      inducedChromNum (SimpleGraph.cycleGraph 7) Finset.univ = 3 ∧
      ¬ IsBergePerfect (SimpleGraph.cycleGraph 7) ∧
      inducedCliqueNum (SimpleGraph.cycleGraph 7)ᶜ Finset.univ = 3 ∧
      inducedIndepNum (SimpleGraph.cycleGraph 7)ᶜ Finset.univ = 2 ∧
      inducedChromNum (SimpleGraph.cycleGraph 7)ᶜ Finset.univ = 4 ∧
      ¬ IsBergePerfect (SimpleGraph.cycleGraph 7)ᶜ) ∧
    (IsBergePerfect (SimpleGraph.cycleGraph 4) ∧
      ¬ IsChordalGraph (SimpleGraph.cycleGraph 4)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, ac4⟩ :=
    oddHole_and_oddAntihole_imperfect (k := 2) (by decide)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, _⟩ :=
    oddHole_and_oddAntihole_imperfect (k := 3) (by decide)
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, ac4⟩

/-! ### 5. Exhaustive axiom verification across all `40` public declarations -/

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsInducedHole'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsInducedHole

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsChordalGraph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsChordalGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.instDecidableIsChordalGraph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsChordalGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSimplicialIn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSimplicialIn

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSimplicialVertex'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSimplicialVertex

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsPerfectElimOrder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsPerfectElimOrder

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsMinVertexSeparator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsMinVertexSeparator

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_isChordalGraph_iff_minSep_isClique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirac_isChordalGraph_iff_minSep_isClique

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_two_nonadj_simplicial_in'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirac_two_nonadj_simplicial_in

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_two_simplicial_vertices'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirac_two_simplicial_vertices

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_fulkerson_gross_chordal_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirac_fulkerson_gross_chordal_iff

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSubtreeFinset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSubtreeFinset

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.helly_subtrees_of_isTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms helly_subtrees_of_isTree

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.HasSubtreeIntersectionRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasSubtreeIntersectionRep

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.gavril_chordal_iff_subtree_intersection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gavril_chordal_iff_subtree_intersection

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedCliqueNum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inducedCliqueNum

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedIndepNum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inducedIndepNum

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedChromNum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inducedChromNum

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsBergePerfect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBergePerfect

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.instDecidableIsBergePerfect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsBergePerfect

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedGraphInvariants_basic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inducedGraphInvariants_basic

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedGraphInvariants_univ_eq_mathlib'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inducedGraphInvariants_univ_eq_mathlib

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.replicateVertexGraph'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms replicateVertexGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.instDecidableRelReplicateVertexGraphAdj'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableRelReplicateVertexGraphAdj

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_replication_isBergePerfect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lovasz_replication_isBergePerfect

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_isBergePerfect_iff_card_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lovasz_isBergePerfect_iff_card_le

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_perfect_graph_theorem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lovasz_perfect_graph_theorem

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.chordal_and_cochordal_isBergePerfect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chordal_and_cochordal_isBergePerfect

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.bipartite_and_cobipartite_isBergePerfect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bipartite_and_cobipartite_isBergePerfect

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsComparabilityGraph'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsComparabilityGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.comparability_and_cocomparability_isBergePerfect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms comparability_and_cocomparability_isBergePerfect

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsSplitGraph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSplitGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsTwoK2Free'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsTwoK2Free

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.foldes_hammer_split_graph_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms foldes_hammer_split_graph_iff

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsIntervalGraph'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsIntervalGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.IsAsteroidalTriple'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAsteroidalTriple

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.subdividedClawGraph'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms subdividedClawGraph

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.instDecidableRelSubdividedClawGraphAdj'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableRelSubdividedClawGraphAdj

/--
info:
'Cslib.Combinatorics.ChordalAndPerfectGraphs.intervalGraph_chordal_perfect_atFree_and_separation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intervalGraph_chordal_perfect_atFree_and_separation

/--
info: 'Cslib.Combinatorics.ChordalAndPerfectGraphs.oddHole_and_oddAntihole_imperfect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddHole_and_oddAntihole_imperfect

end CslibFrontierTests.ChordalAndPerfectGraphs

end
