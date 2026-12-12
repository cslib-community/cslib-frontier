/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hoffman–Singleton Theorem and Explicit Girth-5 Moore Graphs

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) classification of girth-`5` Moore
graphs to degrees `k ∈ {2, 3, 7, 57}` (Hoffman–Singleton, 1960), together with explicit
constructions of `C_5` (`k = 2`), Kneser's Petersen graph `KG(5, 2)` (`k = 3`), and Robertson's
pentagon–pentagram Hoffman–Singleton graph (`k = 7`, `#V = 50`, `#E = 175`).

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.IsMooreGraphGirthFive`: girth-`5` Moore graph predicate.
* `Cslib.Combinatorics.MooreAndFriendship.PetersenMooreVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.petersenMooreGraph`: Kneser Petersen graph `KG(5, 2)`.
* `Cslib.Combinatorics.MooreAndFriendship.HoffmanSingletonVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonAdj`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonGraph`: `50`-vertex Hoffman–Singleton
  graph.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_iff_isStronglyRegular`:
  equivalence between girth-`5` Moore graphs of degree `k` and `SRG(k ^ 2 + 1, k, 0, 1)` with
  `2 ≤ k`.
* `Cslib.Combinatorics.MooreAndFriendship.exists_isMooreGraphGirthFive_iff_local`: local
  characterization via triangle-freeness, no universal vertex, and unique common neighbors for
  distinct non-adjacent vertices.
* `Cslib.Combinatorics.MooreAndFriendship.hoffman_singleton_classification`: every girth-`5` Moore
  graph satisfies `k ∈ {2, 3, 7, 57}` and `#V ∈ {5, 10, 50, 3250}`.
* `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_cycleGraph_five`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_petersenMooreGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_hoffmanSingletonGraph`: explicit
  realizations for `k = 2, 3, 7`.

## Implementation notes

* The local characterization separates into two clean structural lemmas:
  `degree_eq_of_nonadj_of_local_moore` (distinct non-adjacent vertices have equal degree) and
  `degree_eq_two_of_adj_ne_degree_of_local_moore` (adjacent vertices of unequal degree would each
  have degree `2`), yielding regularity immediately.
* Verification of Robertson's `50`-vertex `hoffmanSingletonGraph` avoids brute-force `50 × 50`
  computation by factoring affine-line and pentagon/pentagram counting identities over `ZMod 5`
  (`hoffmanSingletonGraph_isRegular`, `hoffmanSingletonGraph_commonNeighborCard_inl_inr`,
  `hoffmanSingletonGraph_commonNeighborCard`).

## References

* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3* (1960).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators

universe u

/-! ### 1. Girth-5 Moore graphs and Hoffman–Singleton classification -/

section MooreGraphGirthFive

variable {V : Type u} [Fintype V]

/-- `G` is a Moore graph of girth `5` and degree `k`: `2 ≤ k`, `k`-regular, `#V = k ^ 2 + 1`,
triangle-free (`CliqueFree 3`), and `C_4`-free (`commonNeighborCard G u w ≤ 1` for `u ≠ w`). -/
structure IsMooreGraphGirthFive (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  /-- Degree at least `2`. -/
  two_le : 2 ≤ k
  /-- Regularity of degree `k`. -/
  regular : G.IsRegularOfDegree k
  /-- Vertex count attains the diameter-`2` Moore bound `k ^ 2 + 1`. -/
  card_eq : Fintype.card V = k ^ 2 + 1
  /-- No triangles (`CliqueFree 3`). -/
  triangleFree : G.CliqueFree 3
  /-- No `4`-cycles (`commonNeighborCard G u w ≤ 1` for `u ≠ w`). -/
  c4Free : ∀ u w : V, u ≠ w → commonNeighborCard G u w ≤ 1

private theorem commonNeighborCard_adj_eq_zero_of_cliqueFree_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3) {u w : V}
    (hadj : G.Adj u w) : commonNeighborCard G u w = 0 := by
  classical
  unfold commonNeighborCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨huz, hwz⟩
  exact htri {u, w, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, huz, hwz⟩)

private theorem cliqueFree_three_of_adj_common_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ u w : V, G.Adj u w → commonNeighborCard G u w = 0) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, w, z, hadj, huz, hwz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hc := h0 u w hadj
  unfold commonNeighborCard at hc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  exact hc (Finset.mem_univ z) ⟨huz, hwz⟩

/-- Equivalence between girth-`5` Moore graphs of degree `k` and `SRG(k ^ 2 + 1, k, 0, 1)` with
`2 ≤ k`. -/
theorem isMooreGraphGirthFive_iff_isStronglyRegular
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsMooreGraphGirthFive G k ↔ 2 ≤ k ∧ IsStronglyRegular G (k ^ 2 + 1) k 0 1 := by
  classical
  refine ⟨fun hG => ⟨hG.two_le, hG.card_eq, hG.regular,
      fun u w hadj => commonNeighborCard_adj_eq_zero_of_cliqueFree_three hG.triangleFree hadj,
      ?_⟩, ?_⟩
  · -- Double-count edges between `N(u)` and `M = ({u} ∪ N(u))ᶜ` to force `commonNeighborCard = 1`.
    intro u w hne hnadj
    let N : Finset V := G.neighborFinset u
    let M : Finset V := (insert u N)ᶜ
    have hN : N.card = k := (G.card_neighborFinset_eq_degree u).trans (hG.regular u)
    have hM : M.card = k * (k - 1) := by
      rw [Finset.card_compl, hG.card_eq,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), hN]
      have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hG.two_le
      zify [hk1, show k + 1 ≤ k ^ 2 + 1 by nlinarith]
      ring
    have hwM : w ∈ M := by
      simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
        not_or]
      exact ⟨hne.symm, hnadj⟩
    have hsumL : ∑ x ∈ N, (G.neighborFinset x ∩ M).card = k * (k - 1) := by
      have hterm : ∀ x ∈ N, (G.neighborFinset x ∩ M).card = k - 1 := by
        intro x hx
        have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
        have heq : G.neighborFinset x ∩ M = (G.neighborFinset x).erase u := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
            not_or]
          refine ⟨fun ⟨hzx, hzu, _⟩ => ⟨hzu, hzx⟩, fun ⟨hzu, hzx⟩ => ⟨hzx, hzu, fun huz => ?_⟩⟩
          exact hG.triangleFree {u, x, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hux, huz, hzx⟩)
        rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hux.symm),
          G.card_neighborFinset_eq_degree, hG.regular x]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hN, smul_eq_mul]
    have hsumR : ∑ y ∈ M, commonNeighborCard G u y = k * (k - 1) := by
      have hswap : ∑ y ∈ M, commonNeighborCard G u y =
          ∑ x ∈ N, (G.neighborFinset x ∩ M).card := by
        simp only [MooreAndFriendship.commonNeighborCard_eq_card_inter, Finset.card_eq_sum_ones]
        calc
          ∑ y ∈ M, ∑ x ∈ G.neighborFinset u ∩ G.neighborFinset y, 1
            = ∑ y ∈ M, ∑ x ∈ N, if G.Adj x y then 1 else 0 :=
              Finset.sum_congr rfl fun y _ => by
                rw [← Finset.sum_filter]
                congr 1
                ext x
                simp [N, SimpleGraph.mem_neighborFinset, G.adj_comm]
          _ = ∑ x ∈ N, ∑ y ∈ M, if G.Adj x y then 1 else 0 := Finset.sum_comm
          _ = ∑ x ∈ N, ∑ y ∈ G.neighborFinset x ∩ M, 1 :=
              Finset.sum_congr rfl fun x _ => by
                rw [← Finset.sum_filter]
                congr 1
                ext y
                simp [SimpleGraph.mem_neighborFinset, and_comm]
      exact hswap.trans hsumL
    have hle1 : ∀ y ∈ M, commonNeighborCard G u y ≤ 1 := by
      intro y hy
      simp only [M, Finset.mem_compl, Finset.mem_insert, not_or] at hy
      exact hG.c4Free u y (Ne.symm hy.left)
    by_contra hne1
    have hlt1 : commonNeighborCard G u w < 1 := lt_of_le_of_ne (hle1 w hwM) hne1
    have hlt_sum : ∑ y ∈ M, commonNeighborCard G u y < ∑ _y ∈ M, 1 :=
      Finset.sum_lt_sum hle1 ⟨w, hwM, hlt1⟩
    rw [hsumR, Finset.sum_const, hM, smul_eq_mul, mul_one] at hlt_sum
    exact lt_irrefl _ hlt_sum
  · rintro ⟨hk2, hSRG⟩
    refine ⟨hk2, hSRG.regular, hSRG.card_eq, cliqueFree_three_of_adj_common_zero hSRG.adj_common,
      fun u w hne => ?_⟩
    by_cases hadj : G.Adj u w
    · rw [hSRG.adj_common u w hadj]
      exact Nat.zero_le 1
    · rw [hSRG.nonadj_common u w hne hadj]

/-- In a triangle-free graph where distinct non-adjacent vertices have a unique common neighbor,
`G.degree a ≤ G.degree b` for distinct non-adjacent `a, b`. -/
private theorem degree_le_of_nonadj_of_local_moore
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hmu : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1)
    {a b : V} (hab : a ≠ b) (hnab : ¬ G.Adj a b) :
    G.degree a ≤ G.degree b := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hmu a b hab hnab)
  have hz_mem : z ∈ Finset.univ.filter fun y => G.Adj a y ∧ G.Adj b y := by
    rw [hz]
    exact Finset.mem_singleton_self z
  obtain ⟨_, haz, hbz⟩ := Finset.mem_filter.mp hz_mem
  have hz_uniq : ∀ y : V, G.Adj a y → G.Adj b y → y = z := fun y hay hby => by
    have hy : y ∈ ({z} : Finset V) := hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hay, hby⟩
    exact Finset.mem_singleton.mp hy
  -- Build an injection from `N(a) \ {z}` into `N(b) \ {z}` via unique common neighbors.
  have hinj_ex : ∀ x ∈ (G.neighborFinset a).erase z,
      ∃ y ∈ (G.neighborFinset b).erase z, G.Adj x y := by
    intro x hx
    obtain ⟨hxz, hax⟩ := Finset.mem_erase.mp hx
    rw [SimpleGraph.mem_neighborFinset] at hax
    have hxb_ne : x ≠ b := fun h => hnab (h ▸ hax)
    have hxb_nadj : ¬ G.Adj x b := fun h => hxz (hz_uniq x hax h.symm)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hmu x b hxb_ne hxb_nadj)
    have hy_mem : y ∈ Finset.univ.filter fun t => G.Adj x t ∧ G.Adj b t := by
      rw [hy]
      exact Finset.mem_singleton_self y
    obtain ⟨_, hxy, hby⟩ := Finset.mem_filter.mp hy_mem
    have hyz : y ≠ z := fun hy_eq => by
      subst hy_eq
      exact htri {a, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hax, haz, hxy⟩)
    exact ⟨y, Finset.mem_erase.mpr ⟨hyz, (G.mem_neighborFinset b y).mpr hby⟩, hxy⟩
  choose f hf_mem hf_adj using fun x (hx : x ∈ (G.neighborFinset a).erase z) => hinj_ex x hx
  let g : V → V := fun x => if hx : x ∈ (G.neighborFinset a).erase z then f x hx else z
  have hg_maps :
      Set.MapsTo g ((G.neighborFinset a).erase z) ((G.neighborFinset b).erase z) := by
    intro x hx
    rw [Finset.mem_coe] at hx ⊢
    dsimp only [g]
    simpa only [hx, ↓reduceDIte] using hf_mem x hx
  have hg_inj : Set.InjOn g ((G.neighborFinset a).erase z) := by
    intro x₁ hx₁ x₂ hx₂ hg_eq
    simp only [Finset.mem_coe] at hx₁ hx₂
    dsimp only [g] at hg_eq
    simp only [hx₁, hx₂, ↓reduceDIte] at hg_eq
    let y := f x₁ hx₁
    have hy_b : y ∈ (G.neighborFinset b).erase z := hf_mem x₁ hx₁
    obtain ⟨hyz, hby⟩ := Finset.mem_erase.mp hy_b
    rw [SimpleGraph.mem_neighborFinset] at hby
    have hay_ne : a ≠ y := fun h => hnab (h ▸ hby).symm
    have hay_nadj : ¬ G.Adj a y := fun h => hyz (hz_uniq y h hby)
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hmu a y hay_ne hay_nadj)
    have hx₁_c : x₁ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (G.mem_neighborFinset a x₁).mp (Finset.mem_of_mem_erase hx₁),
        (hf_adj x₁ hx₁).symm⟩
    have hx₂_c : x₂ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (G.mem_neighborFinset a x₂).mp (Finset.mem_of_mem_erase hx₂),
        (hg_eq ▸ hf_adj x₂ hx₂).symm⟩
    exact (Finset.mem_singleton.mp hx₁_c).trans (Finset.mem_singleton.mp hx₂_c).symm
  have hcard_le := Finset.card_le_card_of_injOn g hg_maps hg_inj
  have hza : z ∈ G.neighborFinset a := (G.mem_neighborFinset a z).mpr haz
  have hzb : z ∈ G.neighborFinset b := (G.mem_neighborFinset b z).mpr hbz
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  finset_card

/-- In a triangle-free graph where distinct non-adjacent vertices have a unique common neighbor,
distinct non-adjacent vertices have equal degree. -/
private theorem degree_eq_of_nonadj_of_local_moore
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hmu : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1)
    {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    G.degree u = G.degree w :=
  le_antisymm (degree_le_of_nonadj_of_local_moore htri hmu hne hnadj)
    (degree_le_of_nonadj_of_local_moore htri hmu hne.symm fun h => hnadj h.symm)

/-- Under the local Moore hypotheses, if two adjacent vertices had unequal degree then the first
would have degree `2`. -/
private theorem degree_eq_two_of_adj_ne_degree_of_local_moore
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hnonuniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ G.Adj u w)
    (hmu : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1)
    {u w : V} (hadj : G.Adj u w) (hne_deg : G.degree u ≠ G.degree w) :
    G.degree u = 2 := by
  classical
  have hdeg_nonadj := fun {a b : V} (hab : a ≠ b) (hnab : ¬ G.Adj a b) =>
    degree_eq_of_nonadj_of_local_moore htri hmu hab hnab
  obtain ⟨a₀, ha₀_ne, ha₀_nadj⟩ := hnonuniv u
  obtain ⟨b₀, hb₀_ne, hb₀_nadj⟩ := hnonuniv w
  have hb_adj_u : ∀ b : V, b ≠ w → ¬ G.Adj w b → G.Adj u b := by
    intro b hb_ne hb_nadj
    have hdb : G.degree b = G.degree w := hdeg_nonadj hb_ne fun h => hb_nadj h.symm
    have hbu : b ≠ u := fun h => hb_nadj (h ▸ hadj.symm)
    by_contra hnub
    exact hne_deg ((hdeg_nonadj hbu fun h => hnub h.symm).symm.trans hdb)
  have hab_adj : ∀ a b : V, a ≠ u → ¬ G.Adj u a → b ≠ w → ¬ G.Adj w b → G.Adj a b := by
    intro a b ha_ne ha_nadj hb_ne hb_nadj
    have hda : G.degree a = G.degree u := hdeg_nonadj ha_ne fun h => ha_nadj h.symm
    have hdb : G.degree b = G.degree w := hdeg_nonadj hb_ne fun h => hb_nadj h.symm
    have hab_ne : a ≠ b := fun h => by
      have h_eq : G.degree a = G.degree b := by rw [h]
      exact hne_deg (hda.symm.trans (h_eq.trans hdb))
    by_contra hnab
    exact hne_deg (hda.symm.trans ((hdeg_nonadj hab_ne hnab).trans hdb))
  -- Show `N(u) \ {w} = {b₀}`, forcing `G.degree u = 2`.
  have hBw_eq : (G.neighborFinset u).erase w = {b₀} := by
    ext b
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hbw, hub⟩ => ?_, fun hb_eq => ?_⟩
    · have hnwb : ¬ G.Adj w b := fun hwb =>
        htri {u, w, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, hub, hwb⟩)
      by_contra hbb₀
      have hnb_b₀ : ¬ G.Adj b b₀ := fun hbb =>
        htri {u, b, b₀} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨hub, hb_adj_u b₀ hb₀_ne hb₀_nadj, hbb⟩)
      have hc1 := hmu b b₀ hbb₀ hnb_b₀
      have hsub2 : ({u, a₀} : Finset V) ⊆
          Finset.univ.filter fun z => G.Adj b z ∧ G.Adj b₀ z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hub.symm, (hb_adj_u b₀ hb₀_ne hb₀_nadj).symm⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hab_adj a₀ b ha₀_ne ha₀_nadj hbw hnwb).symm,
            (hab_adj a₀ b₀ ha₀_ne ha₀_nadj hb₀_ne hb₀_nadj).symm⟩
      have hle2 := Finset.card_le_card hsub2
      rw [Finset.card_pair ha₀_ne.symm] at hle2
      unfold commonNeighborCard at hc1
      omega
    · rw [hb_eq]
      exact ⟨hb₀_ne, hb_adj_u b₀ hb₀_ne hb₀_nadj⟩
  have hc := congrArg Finset.card hBw_eq
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr hadj),
    G.card_neighborFinset_eq_degree, Finset.card_singleton] at hc
  have hpos : 1 ≤ G.degree u := MooreAndFriendship.one_le_degree_of_adj hadj
  omega

/-- **Local characterization of girth-`5` Moore graphs:** a finite nonempty graph is a girth-`5`
Moore graph for some `k` iff it is triangle-free, has no universal vertex, and every two distinct
non-adjacent vertices have a unique common neighbor. -/
theorem exists_isMooreGraphGirthFive_iff_local [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ k : ℕ, IsMooreGraphGirthFive G k) ↔
      G.CliqueFree 3 ∧ (∀ u : V, ∃ w : V, w ≠ u ∧ ¬ G.Adj u w) ∧
        ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hG⟩
    obtain ⟨hk2, hSRG⟩ := (isMooreGraphGirthFive_iff_isStronglyRegular G k).mp hG
    refine ⟨hG.triangleFree, fun u => ?_, hSRG.nonadj_common⟩
    have hcard_lt : (insert u (G.neighborFinset u)).card < Fintype.card V := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
        G.card_neighborFinset_eq_degree, hG.regular u, hG.card_eq]
      nlinarith
    have hpos : 0 < ((insert u (G.neighborFinset u))ᶜ).card := by
      rw [Finset.card_compl]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hw
    exact ⟨w, hw.left, hw.right⟩
  · -- Deduce regularity, rule out `k = 1`, and compute `#V = k² + 1` via rectangular counting.
    rintro ⟨htri, hnonuniv, hmu⟩
    have hdeg_all : ∀ u w : V, G.degree u = G.degree w := by
      intro u w
      by_cases huw : u = w
      · rw [huw]
      · by_cases hadj : G.Adj u w
        · by_contra hne_deg
          exact hne_deg
            ((degree_eq_two_of_adj_ne_degree_of_local_moore htri hnonuniv hmu hadj hne_deg).trans
              (degree_eq_two_of_adj_ne_degree_of_local_moore htri hnonuniv hmu hadj.symm
                (Ne.symm hne_deg)).symm)
        · exact degree_eq_of_nonadj_of_local_moore htri hmu huw hadj
    obtain ⟨u₀⟩ := ‹Nonempty V›
    let k := G.degree u₀
    have hreg : G.IsRegularOfDegree k := fun v => hdeg_all v u₀
    obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := hnonuniv u₀
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (hmu u₀ w₀ hw₀_ne.symm hw₀_nadj)
    have hz₀_mem : z₀ ∈ Finset.univ.filter fun z => G.Adj u₀ z ∧ G.Adj w₀ z := by
      rw [hz₀]
      exact Finset.mem_singleton_self z₀
    obtain ⟨_, hu₀z₀, _⟩ := Finset.mem_filter.mp hz₀_mem
    have hk1 : 1 ≤ k := hreg u₀ ▸ MooreAndFriendship.one_le_degree_of_adj hu₀z₀
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk_eq1 : k = 1 := by omega
      have hnb_u₀ : G.neighborFinset u₀ = {z₀} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(G.mem_neighborFinset u₀ z₀).mpr hu₀z₀, fun x hx => ?_⟩
        have hc : (G.neighborFinset u₀).card = 1 := by
          rw [G.card_neighborFinset_eq_degree, hreg u₀, hk_eq1]
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc
        have hx_c : x = c := Finset.mem_singleton.mp (hc_eq ▸ hx)
        have hz_c : z₀ = c :=
          Finset.mem_singleton.mp (hc_eq ▸ (G.mem_neighborFinset u₀ z₀).mpr hu₀z₀)
        exact hx_c.trans hz_c.symm
      obtain ⟨y, hy_ne, hy_nadj⟩ := hnonuniv z₀
      have hy_ne_u₀ : u₀ ≠ y := fun h => hy_nadj (h ▸ hu₀z₀.symm)
      have hnadj_u₀y : ¬ G.Adj u₀ y := fun h => by
        have hy_in : y ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ y).mpr h
        rw [hnb_u₀, Finset.mem_singleton] at hy_in
        exact hy_ne hy_in
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hmu u₀ y hy_ne_u₀ hnadj_u₀y)
      have hx_mem : x ∈ Finset.univ.filter fun t => G.Adj u₀ t ∧ G.Adj y t := by
        rw [hx]
        exact Finset.mem_singleton_self x
      obtain ⟨_, hu₀x, hyx⟩ := Finset.mem_filter.mp hx_mem
      have hx_eq : x = z₀ :=
        Finset.mem_singleton.mp (hnb_u₀ ▸ (G.mem_neighborFinset u₀ x).mpr hu₀x)
      exact hy_nadj (hx_eq ▸ hyx.symm)
    have hkv : k + 1 < Fintype.card V :=
      hreg u₀ ▸ MooreAndFriendship.degree_add_one_lt_card_of_nonadj hw₀_ne hw₀_nadj
    have hSRG0 : IsStronglyRegular G (Fintype.card V) k 0 1 :=
      ⟨rfl, hreg, fun u w hadj => commonNeighborCard_adj_eq_zero_of_cliqueFree_three htri hadj,
        hmu⟩
    obtain ⟨_, hrect, _, _, _⟩ := hSRG0.degree_mul_eq_and_compl hk1 hkv
    have hcard_eq : Fintype.card V = k ^ 2 + 1 := by
      have hr : k * (k - 1) = Fintype.card V - (k + 1) := by
        rw [← Nat.sub_sub]
        simpa only [Nat.sub_zero, mul_one] using hrect
      have hk_le : k + 1 ≤ Fintype.card V := by omega
      zify [hk1, hk_le] at hr
      have hr' : (Fintype.card V : ℤ) = (k : ℤ) ^ 2 + 1 := by linear_combination -hr
      exact_mod_cast hr'
    exact ⟨k, (isMooreGraphGirthFive_iff_isStronglyRegular G k).mpr
      ⟨hk2, hcard_eq ▸ hSRG0⟩⟩

/-- **Hoffman–Singleton Theorem (1960):** every girth-`5` Moore graph of degree `k` has
`k ∈ {2, 3, 7, 57}` (`#V ∈ {5, 10, 50, 3250}`; existence at `k = 57` remains open). -/
theorem hoffman_singleton_classification
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsMooreGraphGirthFive G k) :
    (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57) ∧
      (Fintype.card V = 5 ∨ Fintype.card V = 10 ∨ Fintype.card V = 50 ∨ Fintype.card V = 3250) := by
  obtain ⟨hk2, hSRG⟩ := (isMooreGraphGirthFive_iff_isStronglyRegular G k).mp hG
  have hk1 : 1 ≤ k := by omega
  have hkv : k + 1 < k ^ 2 + 1 := by nlinarith
  obtain ⟨_, hcases⟩ := hSRG.rationality_and_multiplicity_integrality hk1 hkv (by decide)
  have hk_vals : k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
    rcases hcases with ⟨_, _, _, hk_eq, _⟩ | ⟨d, mp, mm, hd1, _, _, hdsq, _, htr⟩
    · exact Or.inl hk_eq
    · have hdsq' : (d : ℤ) ^ 2 = 4 * (k : ℤ) - 3 := by
        simp only [srgDiscriminant, Nat.cast_zero, Nat.cast_one] at hdsq
        linarith
      have htr' : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = (k : ℤ) ^ 2 - 2 * (k : ℤ) := by
        simp only [srgTraceOrth, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
          Nat.cast_pow] at htr
        linarith
      have hd_dvd : (d : ℤ) ∣ 15 := by
        have h16 : (d : ℤ) * (16 * ((mp : ℤ) - (mm : ℤ)) - ((d : ℤ) ^ 3 - 2 * (d : ℤ))) =
            -15 := by
          linear_combination 16 * htr' - ((d : ℤ) ^ 2 + 4 * (k : ℤ) - 5) * hdsq'
        exact ⟨-(16 * ((mp : ℤ) - (mm : ℤ)) - ((d : ℤ) ^ 3 - 2 * (d : ℤ))),
          by linear_combination h16⟩
      have hd_nat : d ∣ 15 := Int.natCast_dvd_natCast.mp hd_dvd
      have hd_le : d ≤ 15 := Nat.le_of_dvd (by decide) hd_nat
      interval_cases d <;> omega
  refine ⟨hk_vals, ?_⟩
  rcases hk_vals with rfl | rfl | rfl | rfl <;> simp only [hG.card_eq] <;> decide

end MooreGraphGirthFive

/-! ### 2. Explicit realizations: `C_5`, Petersen (`k = 3`), and Hoffman–Singleton (`k = 7`) -/

section Realizations

/-- The `5`-cycle `C_5` realizes the `k = 2, #V = 5` girth-`5` Moore graph. -/
theorem isMooreGraphGirthFive_cycleGraph_five :
    IsMooreGraphGirthFive (SimpleGraph.cycleGraph 5) 2 := by
  refine (isMooreGraphGirthFive_iff_isStronglyRegular (SimpleGraph.cycleGraph 5) 2).mpr
    ⟨by decide, rfl, ?_, ?_, ?_⟩
  · intro v
    revert v
    decide
  · intro u w
    revert u w
    decide
  · intro u w
    revert u w
    decide

/-- Vertex type `{S : Finset (Fin 5) // S.card = 2}` of the Kneser Petersen graph (`#V = 10`). -/
abbrev PetersenMooreVertex : Type := {S : Finset (Fin 5) // S.card = 2}

/-- The Petersen graph `KG(5, 2)` on `2`-subsets of `Fin 5`, adjacent iff disjoint. -/
@[expose] def petersenMooreGraph : SimpleGraph PetersenMooreVertex where
  Adj A B := Disjoint A.val B.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by
    have h0 : A.val = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp h
    have hc := A.property
    rw [h0, Finset.card_empty] at hc
    exact absurd hc (by decide)⟩

/-- Computable decidable adjacency for `petersenMooreGraph`. -/
instance instDecidableRelPetersenMooreGraphAdj : DecidableRel petersenMooreGraph.Adj :=
  fun A B => inferInstanceAs (Decidable (Disjoint A.val B.val))

/-- `petersenMooreGraph` is strongly regular with parameters `SRG(10, 3, 0, 1)`. -/
private theorem isStronglyRegular_petersenMooreGraph :
    IsStronglyRegular petersenMooreGraph 10 3 0 1 := by
  have hcard : Fintype.card PetersenMooreVertex = 10 := by
    have heq : Fintype.card PetersenMooreVertex =
        ((Finset.univ : Finset (Fin 5)).powersetCard 2).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun A => ⟨A.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.property⟩⟩
          invFun := fun B => ⟨B.val, (Finset.mem_powersetCard.mp B.property).right⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hreg : petersenMooreGraph.IsRegularOfDegree 3 := by
    intro A
    have hbij : (petersenMooreGraph.neighborFinset A).card =
        ((A.valᶜ).powersetCard 2).card := by
      refine Finset.card_bij (fun B _ => B.val) ?_ ?_ ?_
      · intro B hB
        rw [SimpleGraph.mem_neighborFinset] at hB
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_compl_iff_disjoint_left.mpr hB, B.property⟩
      · intro B₁ _ B₂ _ hval
        exact Subtype.ext hval
      · intro S hS
        obtain ⟨hsub, hsc⟩ := Finset.mem_powersetCard.mp hS
        exact ⟨⟨S, hsc⟩,
          (petersenMooreGraph.mem_neighborFinset A ⟨S, hsc⟩).mpr
            (Finset.subset_compl_iff_disjoint_left.mp hsub), rfl⟩
    rw [← petersenMooreGraph.card_neighborFinset_eq_degree, hbij, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin, A.property]
    decide
  -- Verify `λ = 0` and `μ = 1` on `2`-subsets of `Fin 5`.
  refine ⟨hcard, hreg, ?_, ?_⟩
  · intro A B hadj
    unfold commonNeighborCard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C _ ⟨hAC, hBC⟩
    have hAB : Disjoint A.val B.val := hadj
    have hAC' : Disjoint A.val C.val := hAC
    have hBC' : Disjoint B.val C.val := hBC
    have hA := A.property
    have hB := B.property
    have hC := C.property
    have h5 := Fintype.card_fin 5
    finset_card
  · intro A B hne hnadj
    have hne_val : A.val ≠ B.val := fun h => hne (Subtype.ext h)
    have hinter_pos : 0 < (A.val ∩ B.val).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnadj)
    have hinter_lt : (A.val ∩ B.val).card < 2 := by
      by_contra hge
      have heq_inter : A.val ∩ B.val = A.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
          rw [A.property]
          omega)
      have hsub : A.val ⊆ B.val := heq_inter ▸ Finset.inter_subset_right
      have heq_AB : A.val = B.val :=
        Finset.eq_of_subset_of_card_le hsub (by rw [A.property, B.property])
      exact hne_val heq_AB
    have hunion_card : (A.val ∪ B.val).card = 3 := by
      have hie := Finset.card_union_add_card_inter A.val B.val
      rw [A.property, B.property] at hie
      omega
    let C₀ : Finset (Fin 5) := (A.val ∪ B.val)ᶜ
    have hC₀_card : C₀.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hunion_card]
    have hfilt : (Finset.univ.filter fun C : PetersenMooreVertex =>
        petersenMooreGraph.Adj A C ∧ petersenMooreGraph.Adj B C) = {⟨C₀, hC₀_card⟩} := by
      ext C
      rw [Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff]
      dsimp only [petersenMooreGraph]
      refine ⟨fun ⟨_, hAC, hBC⟩ => ?_, fun hC => ⟨Finset.mem_univ _, ?_⟩⟩
      · have hsub : C.val ⊆ C₀ :=
          Finset.subset_compl_iff_disjoint_left.mpr (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hC₀_card, C.property])
      · rw [hC]
        exact Finset.disjoint_union_left.mp
          (Finset.subset_compl_iff_disjoint_left.mp (Finset.Subset.refl C₀))
    unfold commonNeighborCard
    rw [hfilt, Finset.card_singleton]

/-- `petersenMooreGraph` realizes the `k = 3, #V = 10, #E = 15` girth-`5` Moore graph. -/
theorem isMooreGraphGirthFive_petersenMooreGraph :
    IsMooreGraphGirthFive petersenMooreGraph 3 ∧
      petersenMooreGraph.edgeFinset.card = 15 := by
  have hSRG := isStronglyRegular_petersenMooreGraph
  have hmoore : IsMooreGraphGirthFive petersenMooreGraph 3 :=
    (isMooreGraphGirthFive_iff_isStronglyRegular petersenMooreGraph 3).mpr ⟨by decide, hSRG⟩
  refine ⟨hmoore, ?_⟩
  have hdeg_sum := petersenMooreGraph.sum_degrees_eq_twice_card_edges
  simp only [hSRG.regular.degree_eq, Finset.sum_const, Finset.card_univ, hSRG.card_eq,
    smul_eq_mul] at hdeg_sum
  omega

/-- Vertex type `(ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)` (`#V = 50`) of the Hoffman–Singleton
graph. -/
abbrev HoffmanSingletonVertex : Type :=
  (ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)

/-- Boolean adjacency predicate of Robertson's pentagon–pentagram Hoffman–Singleton graph. -/
@[expose] def hoffmanSingletonAdj : HoffmanSingletonVertex → HoffmanSingletonVertex → Bool
  | .inl p, .inl q => decide (p.fst = q.fst ∧ (q.snd - p.snd = 1 ∨ p.snd - q.snd = 1))
  | .inr p, .inr q => decide (p.fst = q.fst ∧ (q.snd - p.snd = 2 ∨ p.snd - q.snd = 2))
  | .inl p, .inr q => decide (q.snd = p.fst * q.fst + p.snd)
  | .inr q, .inl p => decide (q.snd = p.fst * q.fst + p.snd)

/-- The `50`-vertex, `7`-regular, `175`-edge Hoffman–Singleton graph. -/
@[expose] def hoffmanSingletonGraph : SimpleGraph HoffmanSingletonVertex where
  Adj u w := hoffmanSingletonAdj u w = true
  symm := ⟨fun u w h => by
    cases u <;> cases w <;>
      simpa only [hoffmanSingletonAdj, decide_eq_true_eq, eq_comm, or_comm] using h⟩
  loopless := ⟨fun u h => by
    -- Dispatch on the two halves (`inl`/`inr`), separating same-fiber vs. cross-fiber pairs.
  cases u with
    | inl p =>
      simp only [hoffmanSingletonAdj, decide_eq_true_eq, sub_self] at h
      exact absurd h.right (by decide)
    | inr q =>
      simp only [hoffmanSingletonAdj, decide_eq_true_eq, sub_self] at h
      exact absurd h.right (by decide)⟩

/-- Computable decidable adjacency for `hoffmanSingletonGraph`. -/
instance instDecidableRelHoffmanSingletonGraphAdj : DecidableRel hoffmanSingletonGraph.Adj :=
  fun u w => inferInstanceAs (Decidable (hoffmanSingletonAdj u w = true))

/-! #### `ZMod 5` affine-geometry helpers for `hoffmanSingletonGraph` -/

private theorem hoffmanSingleton_filter_card_sum
    (P : HoffmanSingletonVertex → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => P (.inl p)).card +
      (Finset.univ.filter fun q : ZMod 5 × ZMod 5 => P (.inr q)).card := by
  have h1 : (Finset.univ.filter P).card = ∑ x : HoffmanSingletonVertex, if P x then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have h2 : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => P (.inl p)).card =
      ∑ p : ZMod 5 × ZMod 5, if P (.inl p) then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have h3 : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 => P (.inr q)).card =
      ∑ q : ZMod 5 × ZMod 5, if P (.inr q) then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [h1, h2, h3]
  exact Fintype.sum_sum_type fun x => if P x then 1 else 0

private theorem zmod5_pair_fst_filter_card
    (i₀ : ZMod 5) (Q : ZMod 5 → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => i₀ = p.fst ∧ Q p.snd).card =
      (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun p _ => p.snd) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).right.right⟩
  · intro p₁ hp₁ p₂ hp₂ hs
    have h1 := (Finset.mem_filter.mp hp₁).right.left
    have h2 := (Finset.mem_filter.mp hp₂).right.left
    exact Prod.ext (h1.symm.trans h2) hs
  · intro x hx
    exact ⟨(i₀, x), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hx).right⟩, rfl⟩

private theorem zmod5_line_graph_card (f : ZMod 5 → ZMod 5) :
    (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.snd = f p.fst).card = 5 := by
  have hc : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.snd = f p.fst).card =
      (Finset.univ : Finset (ZMod 5)).card := by
    refine Finset.card_bij (fun p _ => p.fst) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hf_eq
      have h1 := (Finset.mem_filter.mp hp₁).right
      have h2 := (Finset.mem_filter.mp hp₂).right
      exact Prod.ext hf_eq (h1.trans (by rw [hf_eq, ← h2]))
    · intro x _
      exact ⟨(x, f x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hc, Finset.card_univ, ZMod.card 5]

private theorem zmod5_step_eq_card (x₀ y₀ y₁ c : ZMod 5) :
    (Finset.univ.filter fun r : ZMod 5 × ZMod 5 =>
      (x₀ = r.fst ∧ (r.snd - y₀ = c ∨ y₀ - r.snd = c)) ∧ r.snd = y₁).card =
      if (y₁ - y₀ = c ∨ y₀ - y₁ = c) then 1 else 0 := by
  split_ifs with hc
  · refine Finset.card_eq_one.mpr ⟨(x₀, y₁), ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
    exact ⟨fun ⟨⟨hf, _⟩, hs⟩ => ⟨hf.symm, hs⟩,
      fun ⟨hf, hs⟩ => by
        rw [hf, hs]
        exact ⟨⟨rfl, hc⟩, rfl⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ ⟨⟨_, hst⟩, hs⟩
    rw [hs] at hst
    exact hc hst

private theorem zmod5_two_lines_inter_card (m₁ b₁ m₂ b₂ : ZMod 5) (hm : m₁ ≠ m₂) :
    (Finset.univ.filter fun r : ZMod 5 × ZMod 5 =>
      r.snd = m₁ * r.fst + b₁ ∧ r.snd = m₂ * r.fst + b₂).card = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let x₀ : ZMod 5 := (m₁ - m₂)⁻¹ * (b₂ - b₁)
  have hdiff0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
  refine Finset.card_eq_one.mpr ⟨(x₀, m₁ * x₀ + b₁), ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hr1, hr2⟩ => ?_⟩
  · have hx : (m₁ - m₂) * r.fst = b₂ - b₁ := by linear_combination -h1 + h2
    have hrx : r.fst = x₀ := by
      dsimp only [x₀]
      rw [← hx, inv_mul_cancel_left₀ hdiff0]
    exact ⟨hrx, by
      rw [← hrx]
      exact h1⟩
  · rw [hr1, hr2]
    refine ⟨rfl, ?_⟩
    dsimp only [x₀]
    field_simp [hdiff0]
    ring

private theorem hoffmanSingletonGraph_isRegular :
    hoffmanSingletonGraph.IsRegularOfDegree 7 := by
  have h1_ne0 : (1 : ZMod 5) ≠ 0 := fun h => by cases h
  have h2_ne0 : (2 : ZMod 5) ≠ 0 := fun h => by cases h
  have hpent_deg : ∀ c j : ZMod 5, c ≠ 0 →
      (Finset.univ.filter fun j' : ZMod 5 => j' - j = c ∨ j - j' = c).card = 2 := by
    decide +revert
  intro u
  rw [← hoffmanSingletonGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, hoffmanSingleton_filter_card_sum]
  -- Dispatch on the two halves (`inl`/`inr`), separating same-fiber vs. cross-fiber pairs.
  cases u with
  | inl p =>
    simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
    rw [zmod5_pair_fst_filter_card p.fst (fun j' => j' - p.snd = 1 ∨ p.snd - j' = 1),
      hpent_deg 1 p.snd h1_ne0, zmod5_line_graph_card (fun a => p.fst * a + p.snd)]
  | inr q =>
    simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
    have heq_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => q.snd = p.fst * q.fst + p.snd) =
        Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.snd = q.snd - p.fst * q.fst := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
    rw [heq_inl, zmod5_line_graph_card (fun i => q.snd - i * q.fst),
      zmod5_pair_fst_filter_card q.fst (fun b' => b' - q.snd = 2 ∨ q.snd - b' = 2),
      hpent_deg 2 q.snd h2_ne0]

private theorem hoffmanSingletonGraph_commonNeighborCard_inl_inr (p q : ZMod 5 × ZMod 5) :
    commonNeighborCard hoffmanSingletonGraph (.inl p) (.inr q) =
      if hoffmanSingletonGraph.Adj (.inl p) (.inr q) then 0 else 1 := by
  have hcross_cn : ∀ δ : ZMod 5,
      (if (δ = 1 ∨ -δ = 1) then 1 else 0) + (if (-δ = 2 ∨ δ = 2) then 1 else 0) =
        if δ = 0 then 0 else 1 := by
    decide +revert
  unfold commonNeighborCard
  rw [hoffmanSingleton_filter_card_sum]
  simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
  -- Split common neighbors across the pentagon (`inl`) and pentagram (`inr`) halves by `δ`.
  let δ : ZMod 5 := q.snd - (p.fst * q.fst + p.snd)
  have hc1 : (Finset.univ.filter fun p' : ZMod 5 × ZMod 5 =>
      (p.fst = p'.fst ∧ (p'.snd - p.snd = 1 ∨ p.snd - p'.snd = 1)) ∧
        q.snd = p'.fst * q.fst + p'.snd).card = if (δ = 1 ∨ -δ = 1) then 1 else 0 := by
    have hf1 : (Finset.univ.filter fun p' : ZMod 5 × ZMod 5 =>
        (p.fst = p'.fst ∧ (p'.snd - p.snd = 1 ∨ p.snd - p'.snd = 1)) ∧
          q.snd = p'.fst * q.fst + p'.snd) =
        Finset.univ.filter fun p' : ZMod 5 × ZMod 5 =>
          (p.fst = p'.fst ∧ (p'.snd - p.snd = 1 ∨ p.snd - p'.snd = 1)) ∧
            p'.snd = p.snd + δ := by
      ext p'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hf, hs⟩, hq⟩ =>
          ⟨⟨hf, hs⟩, by
            rw [← hf] at hq
            dsimp only [δ]
            linear_combination -hq⟩,
        fun ⟨⟨hf, hs⟩, hq⟩ => ⟨⟨hf, hs⟩, by
          rw [← hf, hq]
          dsimp only [δ]
          ring⟩⟩
    have hd1 : p.snd + δ - p.snd = δ := by ring
    have hd2 : p.snd - (p.snd + δ) = -δ := by ring
    rw [hf1, zmod5_step_eq_card p.fst p.snd (p.snd + δ) 1, hd1, hd2]
  have hc2 : (Finset.univ.filter fun q' : ZMod 5 × ZMod 5 =>
      q'.snd = p.fst * q'.fst + p.snd ∧
        (q.fst = q'.fst ∧ (q'.snd - q.snd = 2 ∨ q.snd - q'.snd = 2))).card =
      if (-δ = 2 ∨ δ = 2) then 1 else 0 := by
    have hf2 : (Finset.univ.filter fun q' : ZMod 5 × ZMod 5 =>
        q'.snd = p.fst * q'.fst + p.snd ∧
          (q.fst = q'.fst ∧ (q'.snd - q.snd = 2 ∨ q.snd - q'.snd = 2))) =
        Finset.univ.filter fun q' : ZMod 5 × ZMod 5 =>
          (q.fst = q'.fst ∧ (q'.snd - q.snd = 2 ∨ q.snd - q'.snd = 2)) ∧
            q'.snd = q.snd - δ := by
      ext q'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hq, hf, hs⟩ =>
          ⟨⟨hf, hs⟩, by
            rw [← hf] at hq
            dsimp only [δ]
            linear_combination hq⟩,
        fun ⟨⟨hf, hs⟩, hq⟩ => ⟨by
          rw [← hf, hq]
          dsimp only [δ]
          ring, hf, hs⟩⟩
    have hd1 : q.snd - δ - q.snd = -δ := by ring
    have hd2 : q.snd - (q.snd - δ) = δ := by ring
    rw [hf2, zmod5_step_eq_card q.fst q.snd (q.snd - δ) 2, hd1, hd2]
  rw [hc1, hc2, hcross_cn δ]
  have hδ0 : δ = 0 ↔ q.snd = p.fst * q.fst + p.snd :=
    ⟨fun h => by
      dsimp only [δ] at h
      linear_combination h,
     fun h => by
      dsimp only [δ]
      linear_combination h⟩
  by_cases h : q.snd = p.fst * q.fst + p.snd
  · simp only [h, hδ0.mpr h, ↓reduceIte]
  · have hn0 : δ ≠ 0 := fun hc => h (hδ0.mp hc)
    simp only [h, hn0, ↓reduceIte]

private theorem hoffmanSingletonGraph_commonNeighborCard_comm
    (u w : HoffmanSingletonVertex) :
    commonNeighborCard hoffmanSingletonGraph u w =
      commonNeighborCard hoffmanSingletonGraph w u := by
  unfold commonNeighborCard
  congr 1
  ext z
  simp [and_comm]

private theorem hoffmanSingletonGraph_commonNeighborCard
    (u w : HoffmanSingletonVertex) (hne : u ≠ w) :
    commonNeighborCard hoffmanSingletonGraph u w =
      if hoffmanSingletonGraph.Adj u w then 0 else 1 := by
  have h1_ne0 : (1 : ZMod 5) ≠ 0 := fun h => by cases h
  have h2_ne0 : (2 : ZMod 5) ≠ 0 := fun h => by cases h
  have hpent_cn : ∀ c j₁ j₂ : ZMod 5, c ≠ 0 → j₁ ≠ j₂ →
      (Finset.univ.filter fun j : ZMod 5 =>
        (j - j₁ = c ∨ j₁ - j = c) ∧ (j - j₂ = c ∨ j₂ - j = c)).card =
        if (j₂ - j₁ = c ∨ j₁ - j₂ = c) then 0 else 1 := by
    decide +revert
  have hsame_fst_step : ∀ (c : ZMod 5) (p₁ p₂ : ZMod 5 × ZMod 5), p₁.fst = p₂.fst →
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
        (p₁.fst = p.fst ∧ (p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c)) ∧
          (p₂.fst = p.fst ∧ (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c))).card =
        (Finset.univ.filter fun x : ZMod 5 =>
          (x - p₁.snd = c ∨ p₁.snd - x = c) ∧ (x - p₂.snd = c ∨ p₂.snd - x = c)).card := by
    intro c p₁ p₂ hfst
    have heq_f : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
        (p₁.fst = p.fst ∧ (p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c)) ∧
          (p₂.fst = p.fst ∧ (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c))) =
        Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
          p₁.fst = p.fst ∧ ((p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c) ∧
            (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c)) := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun ⟨h0, ⟨h1, h2⟩, ⟨_, h4⟩⟩ => ⟨h0, h1, h2, h4⟩,
        fun ⟨h0, h1, h2, h4⟩ => ⟨h0, ⟨h1, h2⟩, ⟨hfst ▸ h1, h4⟩⟩⟩
    rw [heq_f, zmod5_pair_fst_filter_card p₁.fst (fun x => (x - p₁.snd = c ∨ p₁.snd - x = c) ∧
      (x - p₂.snd = c ∨ p₂.snd - x = c))]
  have hdiff_fst_zero : ∀ (c : ZMod 5) (p₁ p₂ : ZMod 5 × ZMod 5), p₁.fst ≠ p₂.fst →
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
        (p₁.fst = p.fst ∧ (p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c)) ∧
          (p₂.fst = p.fst ∧ (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c))).card = 0 := by
    intro c p₁ p₂ hfst
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact hfst (h1.trans h2.symm)
  -- Dispatch on the two halves (`inl`/`inr`), separating same-fiber vs. cross-fiber pairs.
  cases u with
  | inl p₁ =>
    cases w with
    | inl p₂ =>
      unfold commonNeighborCard
      rw [hoffmanSingleton_filter_card_sum]
      simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
      by_cases hfst : p₁.fst = p₂.fst
      · have hsnd_ne : p₁.snd ≠ p₂.snd := fun hs => hne (congrArg Sum.inl (Prod.ext hfst hs))
        have hc_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
            (p₁.fst = p.fst ∧ (p.snd - p₁.snd = 1 ∨ p₁.snd - p.snd = 1)) ∧
              (p₂.fst = p.fst ∧ (p.snd - p₂.snd = 1 ∨ p₂.snd - p.snd = 1))).card =
            if (p₂.snd - p₁.snd = 1 ∨ p₁.snd - p₂.snd = 1) then 0 else 1 := by
          rw [hsame_fst_step 1 p₁ p₂ hfst, hpent_cn 1 p₁.snd p₂.snd h1_ne0 hsnd_ne]
        have hc_inr : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 =>
            q.snd = p₁.fst * q.fst + p₁.snd ∧ q.snd = p₂.fst * q.fst + p₂.snd).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _ ⟨h1, h2⟩
          rw [← hfst] at h2
          exact hsnd_ne (by linear_combination -h1 + h2)
        rw [hc_inl, hc_inr, add_zero]
        simp only [hfst, true_and]
      · rw [hdiff_fst_zero 1 p₁ p₂ hfst, zmod5_two_lines_inter_card p₁.fst p₁.snd p₂.fst p₂.snd
          hfst, zero_add]
        simp only [hfst, false_and, ↓reduceIte]
    | inr q => exact hoffmanSingletonGraph_commonNeighborCard_inl_inr p₁ q
  | inr q₁ =>
    cases w with
    | inl p =>
      rw [hoffmanSingletonGraph_commonNeighborCard_comm]
      simp only [hoffmanSingletonGraph.adj_comm]
      exact hoffmanSingletonGraph_commonNeighborCard_inl_inr p q₁
    | inr q₂ =>
      unfold commonNeighborCard
      rw [hoffmanSingleton_filter_card_sum]
      simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
      by_cases hfst : q₁.fst = q₂.fst
      · have hsnd_ne : q₁.snd ≠ q₂.snd := fun hs => hne (congrArg Sum.inr (Prod.ext hfst hs))
        have hc_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
            q₁.snd = p.fst * q₁.fst + p.snd ∧ q₂.snd = p.fst * q₂.fst + p.snd).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ ⟨h1, h2⟩
          rw [← hfst] at h2
          exact hsnd_ne (h1.trans h2.symm)
        have hc_inr : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 =>
            (q₁.fst = q.fst ∧ (q.snd - q₁.snd = 2 ∨ q₁.snd - q.snd = 2)) ∧
              (q₂.fst = q.fst ∧ (q.snd - q₂.snd = 2 ∨ q₂.snd - q.snd = 2))).card =
            if (q₂.snd - q₁.snd = 2 ∨ q₁.snd - q₂.snd = 2) then 0 else 1 := by
          rw [hsame_fst_step 2 q₁ q₂ hfst, hpent_cn 2 q₁.snd q₂.snd h2_ne0 hsnd_ne]
        rw [hc_inl, hc_inr, zero_add]
        simp only [hfst, true_and]
      · have hc_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
            q₁.snd = p.fst * q₁.fst + p.snd ∧ q₂.snd = p.fst * q₂.fst + p.snd).card = 1 := by
          have hf : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
              q₁.snd = p.fst * q₁.fst + p.snd ∧ q₂.snd = p.fst * q₂.fst + p.snd) =
              Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
                p.snd = -q₁.fst * p.fst + q₁.snd ∧ p.snd = -q₂.fst * p.fst + q₂.snd := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => ⟨by linear_combination -h1, by linear_combination -h2⟩,
              fun ⟨h1, h2⟩ => ⟨by linear_combination -h1, by linear_combination -h2⟩⟩
          rw [hf]
          exact zmod5_two_lines_inter_card (-q₁.fst) q₁.snd (-q₂.fst) q₂.snd (neg_inj.not.mpr hfst)
        rw [hc_inl, hdiff_fst_zero 2 q₁ q₂ hfst, add_zero]
        simp only [hfst, false_and, ↓reduceIte]

/-- Any strongly regular graph with `1 ≤ mu` has diameter at most `2`. -/
private theorem IsStronglyRegular.edist_le_two_of_pos_mu {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hmu : 1 ≤ mu) (u w : V) :
    G.edist u w ≤ 2 := by
  classical
  by_cases huw : u = w
  · subst huw
    simp
  · by_cases hadj : G.Adj u w
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      decide
    · have hc : 0 < commonNeighborCard G u w := by
        rw [hG.nonadj_common u w huw hadj]
        exact hmu
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hc
      obtain ⟨_, huz, hwz⟩ := Finset.mem_filter.mp hz
      refine (SimpleGraph.edist_le (SimpleGraph.Walk.cons huz
        (SimpleGraph.Walk.cons hwz.symm SimpleGraph.Walk.nil))).trans_eq ?_
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
      rfl

/-- `hoffmanSingletonGraph` is a girth-`5` Moore graph of degree `7` (`#V = 50, #E = 175`,
`SRG(50, 7, 0, 1)`, diameter `2`), proved by `ZMod 5` linear algebra. -/
theorem isMooreGraphGirthFive_hoffmanSingletonGraph :
    IsMooreGraphGirthFive hoffmanSingletonGraph 7 ∧
      IsStronglyRegular hoffmanSingletonGraph 50 7 0 1 ∧
      hoffmanSingletonGraph.edgeFinset.card = 175 ∧
      ∀ u w : HoffmanSingletonVertex, hoffmanSingletonGraph.edist u w ≤ 2 := by
  have hcard : Fintype.card HoffmanSingletonVertex = 50 := by
    rw [Fintype.card_sum, Fintype.card_prod, ZMod.card 5]
  have hreg : hoffmanSingletonGraph.IsRegularOfDegree 7 := hoffmanSingletonGraph_isRegular
  have hSRG : IsStronglyRegular hoffmanSingletonGraph 50 7 0 1 :=
    ⟨hcard, hreg,
      fun u w hadj => by
        rw [hoffmanSingletonGraph_commonNeighborCard u w hadj.ne]
        simp only [hadj, ↓reduceIte],
      fun u w hne hnadj => by
        rw [hoffmanSingletonGraph_commonNeighborCard u w hne]
        simp only [hnadj, ↓reduceIte]⟩
  have hmoore : IsMooreGraphGirthFive hoffmanSingletonGraph 7 :=
    (isMooreGraphGirthFive_iff_isStronglyRegular hoffmanSingletonGraph 7).mpr ⟨by decide, hSRG⟩
  have hedges : hoffmanSingletonGraph.edgeFinset.card = 175 := by
    have hdeg_sum := hoffmanSingletonGraph.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hdeg_sum
    omega
  exact ⟨hmoore, hSRG, hedges, hSRG.edist_le_two_of_pos_mu (by decide)⟩

end Realizations

end Cslib.Combinatorics.MooreAndFriendship
