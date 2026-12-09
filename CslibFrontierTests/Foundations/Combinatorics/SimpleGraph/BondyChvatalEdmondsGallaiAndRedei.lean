/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

assert_not_exists Real

/-!
# Verification tests for `BondyChvatalEdmondsGallaiAndRedei`

Concrete finite non-vacuity witnesses, `assert_not_exists Real` verification, and exhaustive
`#print axioms` audits for all 26 public theorems in
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei`.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei

open Cslib.Combinatorics.HamiltonianAndGallai

/-! ### 1. Bondy–Chvátal closure, Ore, Dirac, Chvátal degree sequence & sharpness, Chvátal–Erdős -/

private def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> omega⟩

private instance : DecidableRel c4Graph.Adj :=
  fun _ _ => by unfold c4Graph; dsimp only; infer_instance

/-- 5-vertex graph `K_5` minus edges `{0, 1}` and `{0, 2}`: degrees `(2, 3, 3, 4, 4)`, failing
Dirac (`5 ≤ 2 * 2` is false) while satisfying Ore (`2 + 3 = 5 ≥ 5`). -/
private def ore5Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun h' => h h'.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance : DecidableRel ore5Graph.Adj :=
  fun _ _ => by unfold ore5Graph; dsimp only; infer_instance

/-- 5-vertex graph `K_5` minus edges `{0, 1}`, `{0, 2}`, `{1, 3}`: sorted degrees `(2, 2, 3, 3, 4)`
with non-adjacent degree-`2` pair `(0, 1)`, failing both Dirac and Ore while triggering Chvátal's
antecedent `d_1 = 2 ≤ 2` non-vacuously (`5 - 2 = 3 ≤ d_2 = 3`). -/
private def chvatal5Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧
    ¬ ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
       (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun h' => h (by
    rcases h' with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr ⟨h3.right, h3.left⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h4.right, h4.left⟩)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance : DecidableRel chvatal5Graph.Adj :=
  fun _ _ => by unfold chvatal5Graph; dsimp only; infer_instance

/-- Concrete `C_4` and non-Dirac `ore5Graph` witnesses for Ore–Bondy–Chvátal edge addition,
Bondy–Chvátal closure, Ore, and Dirac. -/
example :
    (c4Graph.IsHamiltonian ↔ (addSingleEdge c4Graph 0 2).IsHamiltonian) ∧
    (c4Graph.IsHamiltonian ↔ (bondyChvatalClosure c4Graph).IsHamiltonian) ∧
    c4Graph.IsHamiltonian ∧
    (¬ ∀ v : Fin 5, Fintype.card (Fin 5) ≤ 2 * ore5Graph.degree v) ∧
    ore5Graph.IsHamiltonian := by
  have hcard4 : 3 ≤ Fintype.card (Fin 4) := by decide
  have hdeg4 : Fintype.card (Fin 4) ≤ c4Graph.degree 0 + c4Graph.degree 2 := by decide
  have hcard5 : 3 ≤ Fintype.card (Fin 5) := by decide
  exact ⟨isHamiltonian_iff_addSingleEdge c4Graph hcard4 (u := (0 : Fin 4)) (v := 2)
      (by decide) hdeg4,
    (isHamiltonian_iff_bondyChvatalClosure c4Graph hcard4).right,
    dirac_isHamiltonian c4Graph hcard4 (by decide),
    by decide,
    ore_isHamiltonian ore5Graph hcard5 (by decide)⟩

/-- Concrete non-Dirac, non-Ore Chvátal degree-sequence witness `chvatal5Graph` (sorted degrees
`(2, 2, 3, 3, 4)`, triggering `d_1 = 2 ≤ 2` non-vacuously) contrasted with Chvátal's extremal
non-Hamiltonian graphs `chvatalExtremalGraph 5 1` (degrees `1,3,3,3,4`) and
`chvatalExtremalGraph 5 2` (degrees `2,2,2,4,4`). -/
example :
    (¬ ∀ v : Fin 5, Fintype.card (Fin 5) ≤ 2 * chvatal5Graph.degree v) ∧
    (¬ ∀ u v : Fin 5, u ≠ v → ¬ chvatal5Graph.Adj u v →
      Fintype.card (Fin 5) ≤ chvatal5Graph.degree u + chvatal5Graph.degree v) ∧
    (sortedDegrees chvatal5Graph ⟨1, by decide⟩ ≤ 2) ∧
    (bondyChvatalClosure chvatal5Graph = ⊤ ∧ chvatal5Graph.IsHamiltonian) ∧
    ((∀ i : Fin 5,
        sortedDegrees (chvatalExtremalGraph 5 1) (i.cast (Fintype.card_fin 5).symm) =
          if i.val < 1 then 1 else if i.val < 4 then 3 else 4) ∧
      ¬ (chvatalExtremalGraph 5 1).IsHamiltonian) ∧
    ((∀ i : Fin 5,
        sortedDegrees (chvatalExtremalGraph 5 2) (i.cast (Fintype.card_fin 5).symm) =
          if i.val < 2 then 2 else if i.val < 3 then 2 else 4) ∧
      ¬ (chvatalExtremalGraph 5 2).IsHamiltonian) := by
  have hmult : ((Finset.univ : Finset (Fin 5)).val.map fun v => chvatal5Graph.degree v) =
      (([2, 2, 3, 3, 4] : List ℕ) : Multiset ℕ) := by
    have huniv : (Finset.univ : Finset (Fin 5)).val =
        (([0, 1, 2, 3, 4] : List (Fin 5)) : Multiset (Fin 5)) := by decide
    have hdegList : ([0, 1, 2, 3, 4] : List (Fin 5)).map (fun v => chvatal5Graph.degree v) =
        [2, 2, 3, 3, 4] := by decide
    rw [huniv, Multiset.map_coe, hdegList]
  have hsort :
      (((Finset.univ : Finset (Fin 5)).val.map fun v => chvatal5Graph.degree v).sort (· ≤ ·)) =
        [2, 2, 3, 3, 4] := by
    have hperm :
        (((Finset.univ : Finset (Fin 5)).val.map fun v => chvatal5Graph.degree v).sort (· ≤ ·)).Perm
          [2, 2, 3, 3, 4] :=
      Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ _).trans hmult)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Multiset.pairwise_sort _ _) (by decide)
  have hsd : ∀ j : Fin (Fintype.card (Fin 5)),
      sortedDegrees chvatal5Graph j =
        ([2, 2, 3, 3, 4] : List ℕ)[j.val]'(by
          have hj : j.val < 5 := by simpa only [Fintype.card_fin] using j.isLt
          exact hj) := by
    intro j
    unfold sortedDegrees
    simp only [hsort, List.get_eq_getElem]
  refine ⟨by decide, by decide, by rw [hsd]; decide, ?_,
    chvatalExtremalGraph_sharp (n := 5) (m := 1) (by decide) (by decide),
    chvatalExtremalGraph_sharp (n := 5) (m := 2) (by decide) (by decide)⟩
  refine chvatal_degree_sequence_isHamiltonian chvatal5Graph (by decide) ?_
  intro m hm1 hm2 hant
  have hcard5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl
  · rw [hsd] at hant
    have h0 : ([2, 2, 3, 3, 4] : List ℕ)[(⟨1 - 1, by omega⟩ : Fin (Fintype.card (Fin 5))).val]'(by
        change 1 - 1 < 5; omega) = 2 := rfl
    rw [h0] at hant; omega
  · rw [hsd]
    have h2 : ([2, 2, 3, 3, 4] : List ℕ)[(⟨Fintype.card (Fin 5) - 1 - 2, by omega⟩ :
        Fin (Fintype.card (Fin 5))).val]'(by
        change Fintype.card (Fin 5) - 1 - 2 < 5; omega) =
        ([2, 2, 3, 3, 4] : List ℕ)[2]'(by decide) := by congr 1
    rw [h2]
    change Fintype.card (Fin 5) - 2 ≤ 3
    omega

/-- Concrete Chvátal–Erdős Hamiltonian cycle and path witnesses on `K_4` (`k = 3`) and `K_1`
(`k = 0`) using `SimpleGraph.IsVertexConnected`, plus the `SimpleGraph.Walk.IsHamiltonian` bridge
and non-vacuity on the empty graph. -/
example :
    (⊤ : SimpleGraph (Fin 4)).IsHamiltonian ∧
    (∃ (u v : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u v), p.IsHamiltonian) ∧
    HasHamiltonianPath (⊥ : SimpleGraph (Fin 1)) ∧
    ¬ HasHamiltonianPath (⊥ : SimpleGraph Empty) := by
  have hconn4 : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by
    refine ⟨by
        rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        exact Nat.cast_lt.mpr (by decide),
      fun X hX => ?_⟩
    have hXcard : (Set.toFinite X).toFinset.card < 3 := by
      have h1 : ((Set.toFinite X).toFinset.card : ℕ∞) < (3 : ℕ) := by
        simpa only [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset] using hX
      exact Nat.cast_lt.mp h1
    have hne : (Finset.univ \ (Set.toFinite X).toFinset : Finset (Fin 4)).Nonempty := by
      rw [← Finset.card_pos]
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Set.toFinite X).toFinset)
      have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := Finset.card_fin 4
      omega
    have hvX : hne.choose ∈ Xᶜ := by
      have h := Finset.mem_sdiff.mp hne.choose_spec
      intro hx; exact h.right ((Set.Finite.mem_toFinset _).mpr hx)
    refine { preconnected := fun x y => ?_, nonempty := ⟨⟨hne.choose, hvX⟩⟩ }
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show x.val ≠ y.val from fun h => hxy (Subtype.ext h))
  have hind4 : ∀ I : Finset (Fin 4), (⊤ : SimpleGraph (Fin 4)).IsIndepSet (I : Set (Fin 4)) →
      I.card ≤ 3 := by
    intro I hI
    have hle1 : I.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      exact hI ha hb hne hne
    omega
  have hconn1 : (⊥ : SimpleGraph (Fin 1)).IsVertexConnected 0 :=
    SimpleGraph.isVertexConnected_zero.mpr ⟨0⟩
  have hind1 : ∀ I : Finset (Fin 1), (⊥ : SimpleGraph (Fin 1)).IsIndepSet (I : Set (Fin 1)) →
      I.card ≤ 0 + 1 := by
    intro I _
    calc I.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 1 := Finset.card_fin 1
  have hhamPath4 : HasHamiltonianPath (⊤ : SimpleGraph (Fin 4)) :=
    chvatal_erdos_hasHamiltonianPath (⊤ : SimpleGraph (Fin 4)) hconn4
      (fun I hI => Nat.le_succ_of_le (hind4 I hI))
  have hnotEmpty : ¬ HasHamiltonianPath (⊥ : SimpleGraph Empty) := by
    rintro ⟨l, hne, _, hlen, _⟩
    have hlen0 : l.length = 0 := hlen.trans Fintype.card_eq_zero
    exact hne (List.eq_nil_of_length_eq_zero hlen0)
  exact ⟨chvatal_erdos_isHamiltonian (⊤ : SimpleGraph (Fin 4)) (by decide) hconn4 hind4,
    (hasHamiltonianPath_iff_exists_walk_isHamiltonian (⊤ : SimpleGraph (Fin 4))).mp hhamPath4,
    chvatal_erdos_hasHamiltonianPath (⊥ : SimpleGraph (Fin 1)) hconn1 hind1,
    hnotEmpty⟩

/-! ### 2. 5-vertex tournaments (Berge parity, Rédei, Camion–Moon) and Landau score sequences -/

private def regTour5 (i j : Fin 5) : Prop :=
  (j.val + 5 - i.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 2

private instance : DecidableRel regTour5 :=
  fun _ _ => by unfold regTour5; infer_instance

private def transTour5 (i j : Fin 5) : Prop := i.val < j.val

private instance : DecidableRel transTour5 :=
  fun _ _ => by unfold transTour5; infer_instance

/-- Concrete 5-vertex regular tournament (strongly connected, vertex-pancyclic with directed 3-,
4-, and 5-cycles through every vertex, odd Hamiltonian path count, computable score bridge, and
Berge complement parity) contrasted with the 5-vertex transitive tournament (not strongly
connected, no directed 5-cycle, still odd path count). -/
example :
    ((Finset.univ.filter (IsDigraphHamPath regTour5)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (fun u v => u ≠ v ∧ ¬ regTour5 u v))).card % 2) ∧
    Odd (Finset.univ.filter (IsDigraphHamPath regTour5)).card ∧
    (∃ l : List (Fin 5), l.Nodup ∧ l.length = Fintype.card (Fin 5) ∧ l.IsChain regTour5) ∧
    (∀ v : Fin 5, HasDirCycleThrough regTour5 v 3 ∧ HasDirCycleThrough regTour5 v 4 ∧
      HasDirCycleThrough regTour5 v 5) ∧
    (tourOutScore regTour5 0 = 2 ∧ Set.ncard {w : Fin 5 | regTour5 0 w} = 2) ∧
    Odd (Finset.univ.filter (IsDigraphHamPath transTour5)).card ∧
    ¬ HasDirCycleOfLength transTour5 5 ∧
    ¬ HasDirCycleOfLength transTour5 0 := by
  have hregT : IsTournament regTour5 := ⟨by decide, by decide⟩
  have htransT : IsTournament transTour5 := ⟨by decide, by decide⟩
  have hstep : ∀ i : Fin 5, regTour5 i ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by decide
  have hreach_k : ∀ (k : ℕ) (u : Fin 5),
      Relation.ReflTransGen regTour5 u ⟨(u.val + k) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro k
    induction k with
    | zero =>
      intro u
      have hu : (⟨(u.val + 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = u := by
        ext; dsimp only; omega
      rw [hu]
    | succ k ih =>
      intro u
      have h1 := ih u
      have h2 := hstep ⟨(u.val + k) % 5, Nat.mod_lt _ (by decide)⟩
      have hmod : ((u.val + k) % 5 + 1) % 5 = (u.val + (k + 1)) % 5 := by omega
      have heq : (⟨((u.val + k) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
          ⟨(u.val + (k + 1)) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
      rw [heq] at h2
      exact Relation.ReflTransGen.tail h1 h2
  have hstrong : IsStronglyConnDigraph regTour5 := by
    intro u v
    have h := hreach_k ((v.val + 5 - u.val) % 5) u
    have hv : (⟨(u.val + (v.val + 5 - u.val) % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = v := by
      ext; dsimp only; omega
    rwa [hv] at h
  have hcm_reg := camion_and_moon_tournament_iff regTour5 hregT (by decide)
  have hcm_trans := camion_and_moon_tournament_iff transTour5 htransT (by decide)
  have hnot_strong : ¬ IsStronglyConnDigraph transTour5 := by
    intro hs
    have hle : ∀ a b : Fin 5, Relation.ReflTransGen transTour5 a b → a.val ≤ b.val := by
      intro a b h
      induction h with
      | refl => exact le_rfl
      | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt hbc)
    have h40 := hle 4 0 (hs 4 0)
    omega
  have hsc0 : tourOutScore regTour5 0 = 2 := by decide
  refine ⟨digraph_hamPath_card_mod_two_eq_compl regTour5,
    redei_odd_tournament_hamPaths_fin (by decide) regTour5 hregT,
    (redei_exists_and_odd_tournament_hamPaths regTour5 hregT).left,
    fun v => ⟨hcm_reg.right hstrong v 3 (by decide) (by decide),
      hcm_reg.right hstrong v 4 (by decide) (by decide),
      hcm_reg.right hstrong v 5 (by decide) (by decide)⟩,
    ⟨hsc0, (tourOutScore_eq_ncard regTour5 0).symm.trans hsc0⟩,
    redei_odd_tournament_hamPaths_fin (by decide) transTour5 htransT,
    fun hcyc => hnot_strong (hcm_trans.left.mpr hcyc),
    fun ⟨_, hlen, hne, _, _⟩ => hne (List.eq_nil_of_length_eq_zero hlen)⟩

private def sGood : Fin 5 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3

private def sBad : Fin 5 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4

/-- Concrete 5-vertex Landau score-sequence realization (`(1, 2, 2, 2, 3)`) and refutation
(`(0, 0, 2, 4, 4)`, failing Landau majorization at `k = 2`) directly on `IsTournament`. -/
example :
    (∃ T : Fin 5 → Fin 5 → Prop,
      IsTournament T ∧ ∀ i : Fin 5, Set.ncard {j : Fin 5 | T i j} = sGood i) ∧
    ¬ (∃ T : Fin 5 → Fin 5 → Prop,
      IsTournament T ∧ ∀ i : Fin 5, Set.ncard {j : Fin 5 | T i j} = sBad i) := by
  have hmono1 : Monotone sGood := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [sGood]
  have hmono2 : Monotone sBad := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [sBad]
  constructor
  · rw [landau_score_sequence_iff hmono1]
    refine ⟨fun k hk => ?_, by decide⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : 0 * (0 - 1) / 2 ≤ ∑ i : Fin 0, sGood ⟨i.val, by omega⟩)
    · exact (by decide : 1 * (1 - 1) / 2 ≤ ∑ i : Fin 1, sGood ⟨i.val, by omega⟩)
    · exact (by decide : 2 * (2 - 1) / 2 ≤ ∑ i : Fin 2, sGood ⟨i.val, by omega⟩)
    · exact (by decide : 3 * (3 - 1) / 2 ≤ ∑ i : Fin 3, sGood ⟨i.val, by omega⟩)
    · exact (by decide : 4 * (4 - 1) / 2 ≤ ∑ i : Fin 4, sGood ⟨i.val, by omega⟩)
    · exact (by decide : 5 * (5 - 1) / 2 ≤ ∑ i : Fin 5, sGood ⟨i.val, by omega⟩)
  · rw [landau_score_sequence_iff hmono2]
    rintro ⟨hpre, _⟩
    have h2 := hpre 2 (by decide)
    exact (by decide : ¬ (2 * (2 - 1) / 2 ≤ ∑ i : Fin 2, sBad ⟨i.val, by omega⟩)) h2

/-! ### 3. Edmonds–Gallai decomposition, matching/component bridges, Petersen, & Sylvester -/

/-- `K_{1,3} ⊔ K_2` on `Fin 6`: star center `0` adjacent to `{1, 2, 3}`, plus disjoint edge
`{4, 5}`, giving nonempty `gallaiD = {1, 2, 3}`, `gallaiA = {0}`, and `gallaiC = {4, 5}`. -/
private def star3UnionK2 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

private instance : DecidableRel star3UnionK2.Adj :=
  fun _ _ => by unfold star3UnionK2; dsimp only; infer_instance

/-- Concrete Edmonds–Gallai decomposition witness on `K_{1,3} ⊔ K_2` with all three parts
`gallaiD`, `gallaiA`, and `gallaiC` nonempty, plus bridges to `SimpleGraph.Subgraph` matchings
and `SimpleGraph.ConnectedComponent`. -/
example :
    gallaiD star3UnionK2 = {1, 2, 3} ∧
    gallaiA star3UnionK2 = {0} ∧
    gallaiC star3UnionK2 = {4, 5} ∧
    maxMatchingSize star3UnionK2 = 2 ∧
    (inducedCompFinsets star3UnionK2 (gallaiD star3UnionK2)).card = 3 ∧
    Nat.card (star3UnionK2.induce (gallaiD star3UnionK2 : Set (Fin 6))).ConnectedComponent = 3 ∧
    (2 * maxMatchingSize star3UnionK2 +
        (inducedCompFinsets star3UnionK2 (gallaiD star3UnionK2)).card =
      Fintype.card (Fin 6) + (gallaiA star3UnionK2).card) ∧
    (∃ M : star3UnionK2.Subgraph, M.IsMaximumMatching ∧ M.edgeSet.ncard = 2 ∧
      (1 : Fin 6) ∉ M.verts) ∧
    (∃ c : (star3UnionK2.induce (gallaiD star3UnionK2 : Set (Fin 6))).ConnectedComponent,
      (({1} : Finset (Fin 6)) : Set (Fin 6)) = Subtype.val '' c.supp) := by
  have hEG := edmonds_gallai_decomposition star3UnionK2
  have hD : gallaiD star3UnionK2 = {1, 2, 3} := by decide
  have hA : gallaiA star3UnionK2 = {0} := by decide
  have hC : gallaiC star3UnionK2 = {4, 5} := by decide
  have hnu : maxMatchingSize star3UnionK2 = 2 := by decide
  have hcomp : (inducedCompFinsets star3UnionK2 (gallaiD star3UnionK2)).card = 3 := by decide
  have hnatCard :
      Nat.card (star3UnionK2.induce (gallaiD star3UnionK2 : Set (Fin 6))).ConnectedComponent = 3 :=
    (card_inducedCompFinsets_eq_natCard_connectedComponent star3UnionK2
      (gallaiD star3UnionK2)).symm.trans hcomp
  have h1D : (1 : Fin 6) ∈ gallaiD star3UnionK2 := by rw [hD]; decide
  obtain ⟨M, hMmax, h1notM⟩ := (mem_gallaiD_iff_exists_isMaximumMatching star3UnionK2 1).mp h1D
  have hMcard : M.edgeSet.ncard = 2 :=
    (isMaximumMatching_ncard_eq_maxMatchingSize hMmax).trans hnu
  have hcomp1 :
      ({1} : Finset (Fin 6)) ∈ inducedCompFinsets star3UnionK2 (gallaiD star3UnionK2) := by
    decide
  have hc1 := (mem_inducedCompFinsets_iff_exists_connectedComponent star3UnionK2
    (gallaiD star3UnionK2) {1}).mp hcomp1
  exact ⟨hD, hA, hC, hnu, hcomp, hnatCard, hEG.right.right.right,
    ⟨M, hMmax, hMcard, h1notM⟩, hc1⟩

/-- `10`-vertex `3`-regular `1`-bridge dumbbell: two `5`-vertex subdivided-`K_4` lobes
`{0, 1, 2, 3, 4}` and `{5, 6, 7, 8, 9}` joined by the unique bridge `s(0, 5)`. -/
private def dumbbell10 : SimpleGraph (Fin 10) where
  Adj u v :=
    (u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 0) ∨
    (u.val / 5 = v.val / 5 ∧ u ≠ v ∧
      let a := u.val % 5
      let b := v.val % 5
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
        (1 ≤ a ∧ 1 ≤ b ∧ ¬ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hq, hne, hl⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · refine Or.inr (Or.inr ⟨hq.symm, hne.symm, ?_⟩)
      rcases hl with hl | hl | ⟨ha, hb, hnot⟩
      · exact Or.inr (Or.inl hl)
      · exact Or.inl hl
      · exact Or.inr (Or.inr ⟨hb, ha, fun hp => hnot (by
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩)⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h0, h5⟩ | ⟨h5, h0⟩ | ⟨_, hne, _⟩
    · omega
    · omega
    · exact hne rfl⟩

private instance : DecidableRel dumbbell10.Adj :=
  fun _ _ => by unfold dumbbell10; dsimp only; infer_instance

/-- Disconnected bridgeless `3`-regular graph `K_4 ⊔ K_4` on `Fin 8`, witnessing that
`petersen_perfectMatching_of_bridgeless` covers disconnected bridgeless cubic graphs where
Mathlib's `IsBridge` holds on non-edges between distinct components. -/
private def k4DisjointK4 : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ u.val / 4 = v.val / 4
  symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.symm⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

private instance : DecidableRel k4DisjointK4.Adj :=
  fun _ _ => by unfold k4DisjointK4; dsimp only; infer_instance

/-- Concrete `1`-bridge `3`-regular witness (`dumbbell10`) exercising Petersen's `≤ 2`-bridge
theorem and the `SimpleGraph.Subgraph.IsPerfectMatching` bridge, alongside bridgeless `K_4`,
disconnected bridgeless `K_4 ⊔ K_4`, and Sylvester's `16`-vertex `3`-bridge cubic sharpness graph
(`ν = 7 < 8`). -/
example :
    dumbbell10.IsRegularOfDegree 3 ∧
    dumbbell10.IsBridge s((0 : Fin 10), 5) ∧
    (∃ M : Finset (Sym2 (Fin 10)), IsPerfEdgeMatching dumbbell10 M) ∧
    (∃ M : dumbbell10.Subgraph, M.IsPerfectMatching) ∧
    (∃ M : Finset (Sym2 (Fin 4)), IsPerfEdgeMatching (⊤ : SimpleGraph (Fin 4)) M) ∧
    k4DisjointK4.IsRegularOfDegree 3 ∧
    k4DisjointK4.IsBridge s((0 : Fin 8), 4) ∧
    (∃ M : Finset (Sym2 (Fin 8)), IsPerfEdgeMatching k4DisjointK4 M) ∧
    sylvesterThreeBridgeCubicGraph.IsRegularOfDegree 3 ∧
    sylvesterThreeBridgeCubicGraph.Connected ∧
    (∃ B : Finset (Sym2 (Fin 16)), B.card = 3 ∧
      ∀ e : Sym2 (Fin 16), sylvesterThreeBridgeCubicGraph.IsBridge e ↔ e ∈ B) ∧
    maxMatchingSize sylvesterThreeBridgeCubicGraph = 7 ∧
    ¬ ∃ M, IsPerfEdgeMatching sylvesterThreeBridgeCubicGraph M := by
  have hreg10 : dumbbell10.IsRegularOfDegree 3 := by
    intro v; fin_cases v <;> decide
  have hbr05 : dumbbell10.IsBridge s((0 : Fin 10), 5) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {x y : Fin 10} (q : (dumbbell10.deleteEdges {s(0, 5)}).Walk x y),
        x.val < 5 → y.val < 5 := by
      intro x y q
      induction q with
      | nil => intro hx; exact hx
      | @cons u v w hadj _ ih =>
        intro hu
        apply ih
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hG := hadj.left
        have hne05 : s(u, v) ≠ s((0 : Fin 10), 5) := fun h =>
          hadj.right (Set.mem_singleton_iff.mpr h)
        rcases hG with ⟨hu0, hv5⟩ | ⟨hu5, _⟩ | ⟨hq, _, _⟩
        · exfalso; apply hne05
          have : u = 0 := Fin.ext hu0
          have : v = 5 := Fin.ext hv5
          subst_vars; rfl
        · omega
        · omega
    have h5lt5 := hstay p (by decide)
    omega
  have honly05 : ∀ e ∈ dumbbell10.edgeFinset, dumbbell10.IsBridge e → e = s((0 : Fin 10), 5) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      intro hbr
      by_contra hne05
      have hadj : dumbbell10.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hlobe : u.val / 5 = v.val / 5 := by
        rcases hadj with ⟨hu0, hv5⟩ | ⟨hu5, hv0⟩ | ⟨hq, _, _⟩
        · exfalso; apply hne05
          have : u = 0 := Fin.ext hu0; have : v = 5 := Fin.ext hv5; subst_vars; rfl
        · exfalso; apply hne05
          have : u = 5 := Fin.ext hu5; have : v = 0 := Fin.ext hv0; subst_vars; exact Sym2.eq_swap
        · exact hq
      have hreach : (dumbbell10.deleteEdges {s(u, v)}).Reachable u v := by
        let k : ℕ := u.val / 5
        have hk : k < 2 := by omega
        let p : (j : ℕ) → j < 5 → Fin 10 := fun j hj => ⟨5 * k + j, by omega⟩
        have hstep : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5),
            dumbbell10.Adj (p i hi) (p j hj) →
            ¬ ((i = u.val % 5 ∧ j = v.val % 5) ∨ (i = v.val % 5 ∧ j = u.val % 5)) →
            (dumbbell10.deleteEdges {s(u, v)}).Reachable (p i hi) (p j hj) := by
          intro i j hi hj hadj_ij hne_ij
          refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj_ij, fun h => ?_⟩)
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
          apply hne_ij
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
            dsimp only [p] at h1v h2v; omega
          · right
            have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
            dsimp only [p] at h1v h2v; omega
        have hlobeAdj : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5),
            i ≠ j →
            ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2)) ∨
              (1 ≤ i ∧ 1 ≤ j ∧ ¬ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))) →
            dumbbell10.Adj (p i hi) (p j hj) := by
          intro i j hi hj hne hcond
          refine Or.inr (Or.inr ⟨by dsimp only [p]; omega,
            fun h => hne (by have hv := congrArg Fin.val h; dsimp only [p] at hv; omega), ?_⟩)
          have h1 : (p i hi).val % 5 = i := by dsimp only [p]; omega
          have h2 : (p j hj).val % 5 = j := by dsimp only [p]; omega
          simpa only [h1, h2] using hcond
        have hu_p : u = p (u.val % 5) (by omega) := Fin.ext (by dsimp only [p, k]; omega)
        have hv_p : v = p (v.val % 5) (by omega) := Fin.ext (by dsimp only [p, k]; omega)
        have hstep' : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5),
            i ≠ j →
            ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2)) ∨
              (1 ≤ i ∧ 1 ≤ j ∧ ¬ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))) →
            ¬ ((i = u.val % 5 ∧ j = v.val % 5) ∨ (i = v.val % 5 ∧ j = u.val % 5)) →
            (dumbbell10.deleteEdges {s(u, v)}).Reachable (p i hi) (p j hj) :=
          fun i j hi hj hne hcond hne_uv => hstep i j hi hj (hlobeAdj i j hi hj hne hcond) hne_uv
        have hpair : ∀ (a b : ℕ) (ha : a < 5) (hb : b < 5),
            ((a = u.val % 5 ∧ b = v.val % 5) ∨ (a = v.val % 5 ∧ b = u.val % 5)) → a < b →
            dumbbell10.Adj (p a ha) (p b hb) →
            (dumbbell10.deleteEdges {s(u, v)}).Reachable (p a ha) (p b hb) := by
          intro a b ha hb hab_eq hlt hadj_ab
          have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
              (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) := by
            rcases hadj_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, hl⟩
            · dsimp only [p] at h1 h2; omega
            · dsimp only [p] at h1 h2; omega
            · have h1 : (p a ha).val % 5 = a := by dsimp only [p]; omega
              have h2 : (p b hb).val % 5 = b := by dsimp only [p]; omega
              simp only [h1, h2] at hl; omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hstep' 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              ((hstep' 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
                (hstep' 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)))
          · exact (hstep' 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              ((hstep' 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
                (hstep' 3 2 (by omega) (by omega) (by omega) (by omega) (by omega)))
          · exact (hstep' 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hstep' 4 3 (by omega) (by omega) (by omega) (by omega) (by omega))
          · exact (hstep' 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hstep' 3 4 (by omega) (by omega) (by omega) (by omega) (by omega))
          · exact (hstep' 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hstep' 4 3 (by omega) (by omega) (by omega) (by omega) (by omega))
          · exact (hstep' 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hstep' 3 4 (by omega) (by omega) (by omega) (by omega) (by omega))
          · exact (hstep' 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hstep' 1 4 (by omega) (by omega) (by omega) (by omega) (by omega))
        have hne_mod : u.val % 5 ≠ v.val % 5 := fun h =>
          dumbbell10.ne_of_adj hadj (Fin.ext (by omega))
        have hgoal : (dumbbell10.deleteEdges {s(u, v)}).Reachable
            (p (u.val % 5) (by omega)) (p (v.val % 5) (by omega)) := by
          by_cases hlt : u.val % 5 < v.val % 5
          · exact hpair (u.val % 5) (v.val % 5) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) hlt
              (by rwa [← hu_p, ← hv_p])
          · exact (hpair (v.val % 5) (u.val % 5) (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)
              (by omega) (by rw [← hu_p, ← hv_p]; exact hadj.symm)).symm
        simpa only [← hu_p, ← hv_p] using hgoal
      exact (SimpleGraph.isBridge_iff.mp hbr) hreach
  have hpm10 : ∃ M : Finset (Sym2 (Fin 10)), IsPerfEdgeMatching dumbbell10 M :=
    petersen_perfectMatching_of_bridges_le_two dumbbell10 hreg10 fun B hBsub hB => by
      have hsub : B ⊆ {s((0 : Fin 10), 5)} := fun e he =>
        Finset.mem_singleton.mpr (honly05 e (hBsub he) (hB e he))
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_singleton]; decide)
  have hreg4 : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    intro v; fin_cases v <;> decide
  have hnobridge4 : ∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet,
      ¬ (⊤ : SimpleGraph (Fin 4)).IsBridge e := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.isBridge_iff, not_not]
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · have hex : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by
          fin_cases u <;> fin_cases v <;> decide
        obtain ⟨w, hwu, hwv⟩ := hex
        have hadj1 : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, v)}).Adj u w := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hwu.symm, fun h => ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hwv h
          · exact huv h
        have hadj2 : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, v)}).Adj w v := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hwv, fun h => ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hwu h
          · exact huv h.symm
        exact hadj1.reachable.trans hadj2.reachable
  have hreg8 : k4DisjointK4.IsRegularOfDegree 3 := by
    intro v; fin_cases v <;> decide
  have hbr04 : k4DisjointK4.IsBridge s((0 : Fin 8), 4) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {x y : Fin 8} (q : (k4DisjointK4.deleteEdges {s(0, 4)}).Walk x y),
        x.val < 4 → y.val < 4 := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons u v w hadj _ ih =>
        intro hu
        have hcomp : u.val / 4 = v.val / 4 := (SimpleGraph.deleteEdges_adj.mp hadj).left.right
        exact ih (by omega)
    have h4 : (4 : Fin 8).val < 4 := hstay p (by decide)
    omega
  have hnobridge8 : ∀ e ∈ k4DisjointK4.edgeSet, ¬ k4DisjointK4.IsBridge e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv_adj : k4DisjointK4.Adj u v := he
      have huv : u ≠ v := huv_adj.left
      have hdiv : u.val / 4 = v.val / 4 := huv_adj.right
      rw [SimpleGraph.isBridge_iff, not_not]
      have hex : ∃ w : Fin 8, w.val / 4 = u.val / 4 ∧ w ≠ u ∧ w ≠ v := by
        fin_cases u <;> fin_cases v <;> decide
      obtain ⟨w, hwdiv, hwu, hwv⟩ := hex
      have hadj1 : (k4DisjointK4.deleteEdges {s(u, v)}).Adj u w := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨⟨hwu.symm, hwdiv.symm⟩, fun h => ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hwv h
        · exact huv h
      have hadj2 : (k4DisjointK4.deleteEdges {s(u, v)}).Adj w v := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨⟨hwv, hwdiv.trans hdiv⟩, fun h => ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · exact hwu h
        · exact huv h.symm
      exact hadj1.reachable.trans hadj2.reachable
  have hsyl := sylvesterThreeBridgeCubicGraph_no_perfectMatching
  exact ⟨hreg10, hbr05, hpm10,
    (exists_isPerfEdgeMatching_iff_exists_isPerfectMatching dumbbell10).mp hpm10,
    petersen_perfectMatching_of_bridgeless (⊤ : SimpleGraph (Fin 4)) hreg4 hnobridge4,
    hreg8, hbr04, petersen_perfectMatching_of_bridgeless k4DisjointK4 hreg8 hnobridge8,
    hsyl.left, hsyl.right.left, hsyl.right.right.left,
    hsyl.right.right.right.left, hsyl.right.right.right.right⟩

/-! ### 4. Exhaustive axiom audits (100% of all 26 public theorems) -/

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_addSingleEdge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isHamiltonian_iff_addSingleEdge

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_bondyChvatalClosure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isHamiltonian_iff_bondyChvatalClosure

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.ore_isHamiltonian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ore_isHamiltonian

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.dirac_isHamiltonian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirac_isHamiltonian

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.chvatal_degree_sequence_isHamiltonian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chvatal_degree_sequence_isHamiltonian

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.chvatalExtremalGraph_sharp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chvatalExtremalGraph_sharp

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.hasHamiltonianPath_iff_exists_walk_isHamiltonian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasHamiltonianPath_iff_exists_walk_isHamiltonian

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_isHamiltonian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chvatal_erdos_isHamiltonian

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_hasHamiltonianPath'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chvatal_erdos_hasHamiltonianPath

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.digraph_hamPath_card_mod_two_eq_compl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms digraph_hamPath_card_mod_two_eq_compl

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.redei_odd_tournament_hamPaths_fin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms redei_odd_tournament_hamPaths_fin

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.redei_exists_and_odd_tournament_hamPaths'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms redei_exists_and_odd_tournament_hamPaths

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.camion_and_moon_tournament_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms camion_and_moon_tournament_iff

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore_eq_ncard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tourOutScore_eq_ncard

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.landau_score_sequence_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms landau_score_sequence_iff

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.edmonds_gallai_decomposition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edmonds_gallai_decomposition

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.isEdgeMatching_iff_exists_subgraph_isMatching'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isEdgeMatching_iff_exists_subgraph_isMatching

/--
info:
'Cslib.Combinatorics.HamiltonianAndGallai.exists_isPerfEdgeMatching_iff_exists_isPerfectMatching'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isPerfEdgeMatching_iff_exists_isPerfectMatching

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.isMaximumMatching_ncard_eq_maxMatchingSize'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMaximumMatching_ncard_eq_maxMatchingSize

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.isMaxEdgeMatching_iff_exists_isMaximumMatching'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMaxEdgeMatching_iff_exists_isMaximumMatching

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.mem_gallaiD_iff_exists_isMaximumMatching'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_gallaiD_iff_exists_isMaximumMatching

/--
info:
'Cslib.Combinatorics.HamiltonianAndGallai.mem_inducedCompFinsets_iff_exists_connectedComponent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_inducedCompFinsets_iff_exists_connectedComponent

/--
info:
'Cslib.Combinatorics.HamiltonianAndGallai.card_inducedCompFinsets_eq_natCard_connectedComponent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_inducedCompFinsets_eq_natCard_connectedComponent

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.petersen_perfectMatching_of_bridges_le_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms petersen_perfectMatching_of_bridges_le_two

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.petersen_perfectMatching_of_bridgeless'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms petersen_perfectMatching_of_bridgeless

/--
info: 'Cslib.Combinatorics.HamiltonianAndGallai.sylvesterThreeBridgeCubicGraph_no_perfectMatching'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylvesterThreeBridgeCubicGraph_no_perfectMatching

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei
