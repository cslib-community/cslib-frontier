/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.Gadget

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

/-!
# Correctness of the Circle-Graph `[1, 2]`-Domination Gadget Reduction

Intermediate step toward Theorem 2 (`NP`-completeness of `[1, 2]`-domination on circle graphs) of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (§3, pp. 18–22), not Theorem 2
itself. This module proves the two combinatorial correctness directions (after §3, Lemmas 12–13)
for the circle-graph gadget construction `reductionGraph φ` and bound
`reductionBound φ = 7 * m + 2 * t` on `CNF.IsExactThreeDistinct` formulas `φ` (`m = φ.length`
clauses, `t = repetitionCount φ` variable repetitions):

* **Forward completeness (`sat_imp_dom`, after §3 Lemma 12, pp. 21–22):** any satisfying
  assignment of `φ` yields a `[1, 2]`-dominating set `D`
  (`IsOneTwoDominatingSet (reductionGraph φ) D`) of size *exactly* `reductionBound φ` (hence at
  most `reductionBound φ`).
* **Reverse soundness (`dom_imp_sat`, after §3 Lemma 13, p. 22):** any `[1, 2]`-dominating set `D`
  of `reductionGraph φ` with `D.card ≤ reductionBound φ` yields a satisfying assignment of `φ`.
  In an isolated all-false clause gadget, a size-7 `[1, 2]`-dominating set may use one chord of
  `a_j^2` (`7` or `8`); `dom_allFalse_isolated` shows that any incoming or outgoing consistency
  chord attached to the false slot of literal 2 would then acquire three selected neighbors
  (`s_e`, `f_j^2`, and that `a_j^2` chord), so literal 2's variable occurs uniquely in `φ` and can
  be flipped independently to satisfy clause `j`.

**Remaining gap (`roadmap/complexity.md`).** Completing Theorem 2 requires defining the encoded
circle-graph `[1, 2]`-domination decision problem, certifying `ComputableInPolyTime` for the
encoded reduction from `EUThreeSAT`, and proving `NP` membership and `NP`-completeness; this
remaining work is tracked in `roadmap/complexity.md` under *Circle-graph `[1, 2]`-domination
NP-completeness*.

## Main results

* `Cslib.Complexity.CircleOneTwoDomination.sat_imp_dom`: forward completeness step toward Theorem 2
  (after §3, Lemma 12).
* `Cslib.Complexity.CircleOneTwoDomination.dom_imp_sat`: reverse soundness step toward Theorem 2
  (after §3, Lemma 13).

## References

* [M. Alambardar Meybodi and A. Poureidi, *On $[1, 2]$-Domination in Interval and Circle Graphs*,
  DMTCS 26:3 #6 (2024)][AlambardarMeybodiPoureidi2024], §3, Theorem 2 and Lemmas 12–13 (pp. 18–22).
-/

public section

namespace Cslib.Complexity.CircleOneTwoDomination

open Cslib.Logic.PL Cslib.Complexity

/-! ### 1. Shared Clause-Bucket and Neighbor Helpers -/

private def connCenters (φ : CNF ℕ) : Finset ℕ :=
  ((Finset.range (3 * φ.length)).filter fun idx ↦ (nextOcc φ idx).isSome).biUnion fun idx ↦
    {34 * φ.length + 5 * (2 * idx + 0) + 1, 34 * φ.length + 5 * (2 * idx + 1) + 1}

private lemma card_connCenters (φ : CNF ℕ) :
    (connCenters φ).card = 2 * repetitionCount φ := by
  unfold connCenters
  rw [Finset.card_biUnion]
  · trans ∑ _ ∈ (Finset.range (3 * φ.length)).filter fun idx ↦ (nextOcc φ idx).isSome, 2
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_pair (by omega)
    · simp only [Finset.sum_const, smul_eq_mul, mul_comm 2]
      exact congrArg (· * 2) (repetitionCount_eq_card_filter φ).symm
  · intro i1 _ i2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> omega

private def clauseLift (j : ℕ) (S : Finset (Fin 34)) : Finset ℕ :=
  S.image fun g : Fin 34 ↦ 34 * j + g.val

private lemma clauseLift_div {j x : ℕ} {S : Finset (Fin 34)} (hx : x ∈ clauseLift j S) :
    x / 34 = j ∧ x < 34 * (j + 1) := by
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨by omega, by omega⟩

private lemma clauseLift_disjoint {j : ℕ} {S T : Finset (Fin 34)} (h : Disjoint S T) :
    Disjoint (clauseLift j S) (clauseLift j T) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨g2, hg2, hge⟩ := Finset.mem_image.mp hx2
  exact Finset.disjoint_left.mp h hg1 ((show g2 = g1 from Fin.ext (by omega)) ▸ hg2)

private def blitFin (r : Fin 3) : Finset (Fin 34) :=
  {⟨6 * r.val, by omega⟩, ⟨6 * r.val + 3, by omega⟩,
   ⟨6 * r.val + 4, by omega⟩, ⟨6 * r.val + 5, by omega⟩}

private def b5List : List (Fin 34) :=
  [1, 2, 7, 8, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29]

private def bclauseFin : Finset (Fin 34) :=
  blitFin 0 ∪ blitFin 1 ∪ blitFin 2 ∪ {21, 30} ∪ b5List.toFinset

private theorem not_adj_clause_claw {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {v iu bu qu : ℕ} (hv : v < 34 * φ.length) (hiu : iu < 3 * φ.length)
    (hnu : (nextOcc φ iu).isSome = true) (hbu : bu < 2) (hqu1 : 1 ≤ qu) (hqu : qu < 5)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj v (34 * φ.length + 5 * (2 * iu + bu) + qu)) :
    False := by
  have hclaw := (claw_adj_iff hφ hiu hnu hbu hqu1 hqu (mem_redVertices_iff.mpr (Or.inl hv))).mp hadj
  split_ifs at hclaw
  · rcases hclaw with h | h | h | h <;> omega
  · omega

private theorem not_adj_conn_clause_of_non_slot {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {j iu bu : ℕ} (hj : j < φ.length) (hiu : iu < 3 * φ.length)
    (hnu : (nextOcc φ iu).isSome = true) (hbu : bu < 2) {g : Fin 34}
    (hbad : ∀ r : Fin 3, ∀ fl : Bool,
      g.val ≠ 6 * r.val + (if fl then 0 else 5) ∧
      g.val ≠ 6 * r.val + 1 ∧ g.val ≠ 6 * r.val + 2)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj (34 * j + g.val)
      (34 * φ.length + 5 * (2 * iu + bu) + 0)) : False := by
  obtain ⟨iu', hnu_eq⟩ := Option.isSome_iff_exists.mp hnu
  have hcr := (adj_conn_clause_iff hφ hiu hnu_eq hbu hj g).mp hadj.symm
  rcases hcr with ⟨_, h1 | ⟨s, _, h2 | h2⟩⟩ | ⟨_, h1 | ⟨s, _, h2 | h2⟩⟩
  · exact (hbad ⟨iu % 3, Nat.mod_lt _ (by decide)⟩ _).1 h1
  · exact (hbad s false).2.1 h2
  · exact (hbad s false).2.2 h2
  · exact (hbad ⟨iu' % 3, Nat.mod_lt _ (by decide)⟩ _).1 h1
  · exact (hbad s false).2.1 h2
  · exact (hbad s false).2.2 h2

private theorem clause_neighbor_of_not_conn {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {j : ℕ} (hj : j < φ.length) (g : Fin 34) {u : ℕ} (hu : u ∈ redVertices φ)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj (34 * j + g.val) u)
    (hno_e : ∀ iu < 3 * φ.length, (nextOcc φ iu).isSome → ∀ bu < 2,
      u = 34 * φ.length + 5 * (2 * iu + bu) + 0 → False) :
    ∃ g' : Fin 34, u = 34 * j + g'.val ∧ clauseAdj g g' = true := by
  rcases mem_redVertices_iff.mp hu with hu_cl | ⟨iu, hiu, hnu, bu, hbu, qu, hqu, rfl⟩
  · let g' : Fin 34 := ⟨u % 34, Nat.mod_lt _ (by decide)⟩
    have hu_eq : u = 34 * (u / 34) + g'.val := by dsimp [g']; omega
    have hne : 34 * j + g.val ≠ 34 * (u / 34) + g'.val :=
      hu_eq ▸ (reductionGraph φ).toSimpleGraph.ne_of_adj hadj
    have hcc := (adj_clause_clause hj (by omega) g g' hne).mp (hu_eq ▸ hadj)
    exact ⟨g', by rw [← hcc.1] at hu_eq; exact hu_eq, hcc.2⟩
  · exfalso
    rcases (show qu = 0 ∨ 1 ≤ qu by omega) with rfl | hqu1
    · exact hno_e iu hiu hnu bu hbu rfl
    · exact not_adj_clause_claw hφ (by omega) hiu hnu hbu hqu1 hqu hadj

private theorem clause_neighbor_of_no_conn {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD_sub : ∀ v ∈ D, v ∈ redVertices φ)
    (he_not_D : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * φ.length + 5 * (2 * idx + b) + 0 ∉ D)
    {j : ℕ} (hj : j < φ.length) (g : Fin 34) {u : ℕ} (huD : u ∈ D)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj (34 * j + g.val) u) :
    ∃ g' : Fin 34, u = 34 * j + g'.val ∧ clauseAdj g g' = true :=
  clause_neighbor_of_not_conn hφ hj g (hD_sub u huD) hadj
    fun iu hiu hnu bu hbu heq ↦ he_not_D iu hiu hnu bu hbu (heq ▸ huD)

private theorem clause_neighbor_of_non_slot {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {j : ℕ} (hj : j < φ.length) {g : Fin 34}
    (hbad : ∀ r : Fin 3, ∀ fl : Bool,
      g.val ≠ 6 * r.val + (if fl then 0 else 5) ∧
      g.val ≠ 6 * r.val + 1 ∧ g.val ≠ 6 * r.val + 2)
    {u : ℕ} (hu : u ∈ redVertices φ)
    (hadj : (reductionGraph φ).toSimpleGraph.Adj (34 * j + g.val) u) :
    ∃ g' : Fin 34, u = 34 * j + g'.val ∧ clauseAdj g g' = true :=
  clause_neighbor_of_not_conn hφ hj g hu hadj
    fun _ hiu hnu _ hbu heq ↦ not_adj_conn_clause_of_non_slot hφ hj hiu hnu hbu hbad (heq ▸ hadj)

private theorem card_clause_neighbors_eq {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD_sub : ∀ v ∈ D, v ∈ redVertices φ)
    (he_not_D : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * φ.length + 5 * (2 * idx + b) + 0 ∉ D)
    {j : ℕ} (hj : j < φ.length) {L : List (Fin 34)} (hL_nodup : L.Nodup)
    (hL_iff : ∀ g : Fin 34, 34 * j + g.val ∈ D ↔ g ∈ L) (v : Fin 34) :
    letI := Classical.propDecidable
    (D.filter ((reductionGraph φ).toSimpleGraph.Adj (34 * j + v.val))).card =
      (L.filter (clauseAdj v)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (hL_nodup.filter _)]
  refine Finset.card_bij (fun (u : ℕ) _ ↦ (⟨u % 34, Nat.mod_lt _ (by decide)⟩ : Fin 34))
    (fun u hu ↦ ?_) (fun u1 hu1 u2 hu2 heq ↦ ?_) (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter] at hu
    obtain ⟨g', rfl, hadj⟩ := clause_neighbor_of_no_conn hφ hD_sub he_not_D hj v hu.1 hu.2
    have hmod : (⟨(34 * j + g'.val) % 34, Nat.mod_lt _ (by decide)⟩ : Fin 34) = g' :=
      Fin.ext (by dsimp; omega)
    rw [hmod, List.mem_toFinset, List.mem_filter]
    exact ⟨(hL_iff g').mp hu.1, hadj⟩
  · simp only [Finset.mem_filter] at hu1 hu2
    obtain ⟨g1, rfl, _⟩ := clause_neighbor_of_no_conn hφ hD_sub he_not_D hj v hu1.1 hu1.2
    obtain ⟨g2, rfl, _⟩ := clause_neighbor_of_no_conn hφ hD_sub he_not_D hj v hu2.1 hu2.2
    have hm := congrArg Fin.val heq; dsimp at hm; omega
  · rw [List.mem_toFinset, List.mem_filter] at hg
    have hvg : v ≠ g := fun h ↦ by
      rw [h, clauseAdj_irrefl] at hg; exact Bool.false_ne_true hg.2
    refine ⟨34 * j + g.val, Finset.mem_filter.mpr ⟨(hL_iff g).mpr hg.1,
      (adj_clause_clause hj hj v g (by have := Fin.val_ne_of_ne hvg; omega)).mpr ⟨rfl, hg.2⟩⟩,
      Fin.ext (by dsimp; omega)⟩

private theorem claw_center_mem_of_leaves {G : Graph} {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet G D) {c l0 l1 l2 : ℕ}
    (hc : c ∈ G.vertices) (hl01 : l0 ≠ l1) (hl02 : l0 ≠ l2) (hl12 : l1 ≠ l2)
    (hlv : ∀ l ∈ ([l0, l1, l2] : List ℕ), l ∈ G.vertices)
    (hadj_c : ∀ l ∈ ([l0, l1, l2] : List ℕ), G.toSimpleGraph.Adj c l)
    (honly : ∀ l ∈ ([l0, l1, l2] : List ℕ), ∀ u ∈ G.vertices, G.toSimpleGraph.Adj l u → u = c) :
    c ∈ D := by
  classical
  obtain ⟨hD_sub, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph G D).mp hD
  by_contra hnot
  have hleaf_in : ∀ l ∈ ([l0, l1, l2] : List ℕ), l ∈ D := by
    intro l hl
    by_contra hlnot
    obtain ⟨u, hu⟩ :=
      Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_dom l (hlv l hl) hlnot).1)
    simp only [Finset.mem_filter] at hu
    exact hnot (honly l hl u (hD_sub u hu.1) hu.2 ▸ hu.1)
  have h3 : ({l0, l1, l2} : Finset ℕ) ⊆ D.filter (G.toSimpleGraph.Adj c) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> exact ⟨hleaf_in _ (by simp), hadj_c _ (by simp)⟩
  have hc3 : ({l0, l1, l2} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hl01, hl02]), Finset.card_pair hl12]
  have := (Finset.card_le_card h3).trans (hD_dom c hc hnot).2
  omega

private theorem clause_claw_center_mem {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD : IsOneTwoDominatingSet (reductionGraph φ) D)
    {j : ℕ} (hj : j < φ.length) {c l0 l1 l2 : Fin 34}
    (hl01 : l0 ≠ l1) (hl02 : l0 ≠ l2) (hl12 : l1 ≠ l2)
    (honly : ∀ l ∈ ([l0, l1, l2] : List (Fin 34)), ∀ g : Fin 34, clauseAdj l g = true ↔ g = c)
    (hnon_slot : ∀ l ∈ ([l0, l1, l2] : List (Fin 34)), ∀ r : Fin 3, ∀ fl : Bool,
      l.val ≠ 6 * r.val + (if fl then 0 else 5) ∧ l.val ≠ 6 * r.val + 1 ∧ l.val ≠ 6 * r.val + 2) :
    34 * j + c.val ∈ D := by
  have hmem_fin : ∀ l ∈ ([34 * j + l0.val, 34 * j + l1.val, 34 * j + l2.val] : List ℕ),
      ∃ lf ∈ ([l0, l1, l2] : List (Fin 34)), l = 34 * j + lf.val := by
    intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨l0, by simp, rfl⟩
    · exact ⟨l1, by simp, rfl⟩
    · exact ⟨l2, by simp, rfl⟩
  refine claw_center_mem_of_leaves hD (l0 := 34 * j + l0.val) (l1 := 34 * j + l1.val)
    (l2 := 34 * j + l2.val) (mem_redVertices_iff.mpr (Or.inl (by omega)))
    (by have := Fin.val_ne_of_ne hl01; omega) (by have := Fin.val_ne_of_ne hl02; omega)
    (by have := Fin.val_ne_of_ne hl12; omega)
    (fun l hl ↦ by
      obtain ⟨lf, _, rfl⟩ := hmem_fin l hl
      exact mem_redVertices_iff.mpr (Or.inl (by omega)))
    (fun l hl ↦ by
      obtain ⟨lf, hlf, rfl⟩ := hmem_fin l hl
      have hne : lf ≠ c := fun h ↦ by
        have := (honly lf hlf c).mpr rfl
        rw [h, clauseAdj_irrefl] at this; exact Bool.false_ne_true this
      exact ((adj_clause_clause hj hj lf c (by have := Fin.val_ne_of_ne hne; omega)).mpr
        ⟨rfl, (honly lf hlf c).mpr rfl⟩).symm)
    (fun l hl u hu hadj ↦ by
      obtain ⟨lf, hlf, rfl⟩ := hmem_fin l hl
      obtain ⟨g', rfl, hca⟩ := clause_neighbor_of_non_slot hφ hj (hnon_slot lf hlf) hu hadj
      rw [(honly lf hlf g').mp hca])

private theorem claw_centers_mem {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD : IsOneTwoDominatingSet (reductionGraph φ) D) :
    (∀ j < φ.length, 34 * j + 21 ∈ D) ∧
    (∀ j < φ.length, 34 * j + 30 ∈ D) ∧
    (∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * φ.length + 5 * (2 * idx + b) + 1 ∈ D) := by
  let m := φ.length
  refine ⟨fun j hj ↦ clause_claw_center_mem hφ hD hj (c := 21) (l0 := 18) (l1 := 19) (l2 := 20)
      (by decide) (by decide) (by decide) clause_c_leaves_only.1 (by decide),
    fun j hj ↦ clause_claw_center_mem hφ hD hj (c := 30) (l0 := 31) (l1 := 32) (l2 := 33)
      (by decide) (by decide) (by decide) clause_c_leaves_only.2 (by decide),
    fun idx hidx hnext b hb ↦ ?_⟩
  have hmem_v : ∀ q < 5, 34 * m + 5 * (2 * idx + b) + q ∈ redVertices φ := fun q hq ↦
    mem_redVertices_iff.mpr (Or.inr ⟨idx, hidx, hnext, b, hb, q, hq, rfl⟩)
  have hleaf_q : ∀ l ∈ ([34 * m + 5 * (2 * idx + b) + 2, 34 * m + 5 * (2 * idx + b) + 3,
      34 * m + 5 * (2 * idx + b) + 4] : List ℕ),
      ∃ q, 2 ≤ q ∧ q < 5 ∧ l = 34 * m + 5 * (2 * idx + b) + q := by
    intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨2, by decide, by decide, rfl⟩
    · exact ⟨3, by decide, by decide, rfl⟩
    · exact ⟨4, by decide, by decide, rfl⟩
  refine claw_center_mem_of_leaves hD (l0 := 34 * m + 5 * (2 * idx + b) + 2)
    (l1 := 34 * m + 5 * (2 * idx + b) + 3) (l2 := 34 * m + 5 * (2 * idx + b) + 4)
    (hmem_v 1 (by decide)) (by omega) (by omega) (by omega)
    (fun l hl ↦ by obtain ⟨q, _, hq5, rfl⟩ := hleaf_q l hl; exact hmem_v q hq5)
    (fun l hl ↦ by
      obtain ⟨q, hq2, hq5, rfl⟩ := hleaf_q l hl
      exact (claw_adj_iff hφ hidx hnext hb (by omega) hq5 (hmem_v 1 (by decide))).mpr
        (by simp [show q ≠ 1 by omega, m]))
    (fun l hl u hu hadj ↦ by
      obtain ⟨q, hq2, hq5, rfl⟩ := hleaf_q l hl
      have hEq := (claw_adj_iff hφ hidx hnext hb (by omega) hq5 hu).mp hadj.symm
      simpa [show q ≠ 1 by omega, m] using hEq)

private theorem list_range_split {n k : ℕ} (hk : k < n) :
    List.range n = List.range k ++ k :: (List.range n).drop (k + 1) := by
  conv_lhs => rw [← List.take_append_drop k (List.range n)]
  rw [List.take_range, min_eq_left (le_of_lt hk), List.drop_eq_getElem_cons (by simp [hk]),
    List.getElem_range]

private theorem nextOcc_max_prev_eq {φ : CNF ℕ} {target : ℕ} (htarget : target < 3 * φ.length)
    (hSne : ((Finset.range target).filter fun p ↦
      (literalAt φ p).1 = (literalAt φ target).1).Nonempty) :
    nextOcc φ (((Finset.range target).filter fun p ↦
      (literalAt φ p).1 = (literalAt φ target).1).max' hSne) = some target := by
  set S := (Finset.range target).filter fun p ↦ (literalAt φ p).1 = (literalAt φ target).1
  have hpm := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hpm
  unfold nextOcc
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hpm.1, hpm.2.symm⟩,
    List.range target, (List.range (3 * φ.length)).drop (target + 1),
    list_range_split htarget, ?_⟩
  intro mid hmid
  simp only [List.mem_range] at hmid
  rw [Bool.not_eq_true', Bool.and_eq_false_iff]
  simp only [decide_eq_false_iff_not, not_lt]
  by_cases hle : mid ≤ S.max' hSne
  · exact Or.inl hle
  · right; intro heq
    have : mid ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmid, heq.trans hpm.2⟩
    have := Finset.le_max' S mid this
    omega

private theorem allFalse_forces_a1 {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {D : Finset ℕ} (hD : IsOneTwoDominatingSet (reductionGraph φ) D)
    {j : ℕ} (hj : j < φ.length)
    (hc1 : 34 * j + 21 ∈ D) (hc2 : 34 * j + 30 ∈ D)
    (hf0 : 34 * j + 5 ∈ D) (hf1 : 34 * j + 11 ∈ D) (hf2 : 34 * j + 17 ∈ D)
    {g1 g2 : Fin 34} (hg1 : g1 ∈ b5List) (hg2 : g2 ∈ b5List)
    (hv12 : 34 * j + g1.val ≠ 34 * j + g2.val)
    (hv1D : 34 * j + g1.val ∈ D) (hv2D : 34 * j + g2.val ∈ D)
    (hD_clause_mem : ∀ v : Fin 34, 34 * j + v.val ∈ D →
      v ∈ ([5, 11, 17, 21, 30, g1, g2] : List (Fin 34)))
    (he_not_D : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * φ.length + 5 * (2 * idx + b) + 0 ∉ D) :
    34 * j + 7 ∈ D ∨ 34 * j + 8 ∈ D := by
  classical
  obtain ⟨hD_sub, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mp hD
  have hnodup7 : ([5, 11, 17, 21, 30, g1, g2] : List (Fin 34)).Nodup := by
    have hnd5 : ∀ a ∈ b5List,
        a.val ≠ 5 ∧ a.val ≠ 11 ∧ a.val ≠ 17 ∧ a.val ≠ 21 ∧ a.val ≠ 30 := by decide
    have ha1 := hnd5 g1 hg1; have ha2 := hnd5 g2 hg2
    have hg12 : g1 ≠ g2 := fun h ↦ hv12 (by rw [h])
    simp [List.nodup_cons, Fin.ext_iff, hg12]; omega
  have hL_iff : ∀ g : Fin 34, 34 * j + g.val ∈ D ↔
      g ∈ ([5, 11, 17, 21, 30, g1, g2] : List (Fin 34)) := fun g ↦
    ⟨hD_clause_mem g, fun hg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hc1
      · exact hc2
      · exact hv1D
      · exact hv2D⟩
  have hclause_ok : ∀ v : Fin 34, v ∉ ([5, 11, 17, 21, 30, g1, g2] : List (Fin 34)) →
      let c := (([5, 11, 17, 21, 30, g1, g2] : List (Fin 34)).filter (clauseAdj v)).length
      1 ≤ c ∧ c ≤ 2 := by
    intro v hv_not
    rw [← card_clause_neighbors_eq hφ hD_sub he_not_D hj hnodup7 hL_iff v]
    exact hD_dom (34 * j + v.val) (mem_redVertices_iff.mpr (Or.inl (by omega)))
      (fun hmem ↦ hv_not (hD_clause_mem v hmem))
  rcases clause_all_false_forces_a1 g1 hg1 g2 hg2 hclause_ok with rfl | rfl | rfl | rfl
  · exact Or.inl hv1D
  · exact Or.inr hv1D
  · exact Or.inl hv2D
  · exact Or.inr hv2D

/-! ### 2. Forward Completeness -/

/-- Intermediate step toward Theorem 2 of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (after §3, Lemma 12, pp. 21–22),
not Theorem 2 (`NP`-completeness) itself: if `φ` is a satisfiable exact-three distinct-variable
formula, then `reductionGraph φ` admits a `[1, 2]`-dominating set of size *exactly*
`reductionBound φ = 7 * φ.length + 2 * repetitionCount φ`. Polynomial-time computability of the
encoded reduction map and `NP` membership remain open (tracked in `roadmap/complexity.md`). -/
theorem sat_imp_dom {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) (hsat : φ.Satisfiable) :
    ∃ D : Finset ℕ, IsOneTwoDominatingSet (reductionGraph φ) D ∧
      D.card = reductionBound φ := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let m := φ.length
  let evalIdx (idx : ℕ) : Bool := Literal.eval σ (literalAt φ idx)
  let cList (j : ℕ) : List (Fin 34) :=
    clauseDomList (evalIdx (3 * j)) (evalIdx (3 * j + 1)) (evalIdx (3 * j + 2))
  let Dclause : Finset ℕ := (Finset.range m).biUnion fun j ↦ clauseLift j (cList j).toFinset
  let D := Dclause ∪ connCenters φ
  have hcl_sat : ∀ j < m, evalIdx (3 * j) = true ∨ evalIdx (3 * j + 1) = true ∨
      evalIdx (3 * j + 2) = true := by
    intro j hj
    have hc := (CNF.eval_eq_true_iff σ φ).mp hσ (φ[j]) (List.getElem_mem hj)
    have hlen := (hφ (φ[j]) (List.getElem_mem hj)).1
    obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff σ (φ[j])).mp hc
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hl
    have hev : evalIdx (3 * j + r) = true := by
      simp [evalIdx, literalAt_getElem φ hj (by omega) hr, hlv]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl hev
    · exact Or.inr (Or.inl hev)
    · exact Or.inr (Or.inr hev)
  have hD_sub : ∀ v ∈ D, v ∈ redVertices φ := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨j, hj, hg⟩ := Finset.mem_biUnion.mp hv1
      have := (clauseLift_div hg).2; simp only [Finset.mem_range] at hj
      exact mem_redVertices_iff.mpr (Or.inl (by omega))
    · obtain ⟨idx, hidx, hmem⟩ := Finset.mem_biUnion.mp hv2
      simp only [Finset.mem_filter, Finset.mem_range] at hidx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact mem_redVertices_iff.mpr
          (Or.inr ⟨idx, hidx.1, hidx.2, 0, by decide, 1, by decide, rfl⟩)
      · exact mem_redVertices_iff.mpr
          (Or.inr ⟨idx, hidx.1, hidx.2, 1, by decide, 1, by decide, rfl⟩)
  have hD_card : D.card = reductionBound φ := by
    have hdisj : Disjoint Dclause (connCenters φ) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨j, hj, hg⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hx2
      have := (clauseLift_div hg).2; simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h <;> omega
    have hc1 : Dclause.card = 7 * m := by
      rw [Finset.card_biUnion]
      · trans ∑ _ ∈ Finset.range m, 7
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_range] at hj
          rw [clauseLift, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega))]
          have hval := clauseDomList_valid _ _ _ (hcl_sat j hj)
          rw [List.toFinset_card_of_nodup hval.1, hval.2.1]
        · simp [mul_comm]
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact hne ((clauseLift_div hx1).1.symm.trans (clauseLift_div hx2).1)
    rw [Finset.card_union_of_disjoint hdisj, hc1, card_connCenters]; rfl
  have he_not_D : ∀ idx < 3 * m, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * m + 5 * (2 * idx + b) + 0 ∉ D := by
    intro idx _ _ b hb hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨j, hj, hg⟩ := Finset.mem_biUnion.mp h1
      have := (clauseLift_div hg).2; simp only [Finset.mem_range] at hj; omega
    · obtain ⟨_, _, hmem'⟩ := Finset.mem_biUnion.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h | h <;> omega
  have hclause_mem_D : ∀ j < m, ∀ h : Fin 34, 34 * j + h.val ∈ D ↔ h ∈ cList j := by
    intro j hj h
    constructor
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨ju, _, hgu⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨gu, hgu_mem, hgeq⟩ := Finset.mem_image.mp hgu
        have hju_eq : ju = j := by omega
        have hgu_eq : gu = h := Fin.ext (by omega)
        subst hju_eq hgu_eq; exact List.mem_toFinset.mp hgu_mem
      · obtain ⟨_, _, hmem'⟩ := Finset.mem_biUnion.mp h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
        rcases hmem' with h' | h' <;> omega
    · intro hmem
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_image.mpr ⟨h, List.mem_toFinset.mpr hmem, rfl⟩⟩)
  have hD_dom : ∀ v ∈ redVertices φ, v ∉ D →
      1 ≤ (D.filter ((reductionGraph φ).toSimpleGraph.Adj v)).card ∧
      (D.filter ((reductionGraph φ).toSimpleGraph.Adj v)).card ≤ 2 := by
    intro v hv hvD
    rcases mem_redVertices_iff.mp hv with hv_cl | ⟨idx, hidx, hnext, b, hb, q, hq, rfl⟩
    · -- Case 1: clause vertex `v = 34 * j + g`
      let j := v / 34
      let g : Fin 34 := ⟨v % 34, Nat.mod_lt _ (by decide)⟩
      have hv_eq : v = 34 * j + g.val := by dsimp [j, g]; omega
      have hj : j < m := by omega
      have hval := clauseDomList_valid _ _ _ (hcl_sat j hj)
      rw [hv_eq, card_clause_neighbors_eq hφ hD_sub he_not_D hj hval.1 (hclause_mem_D j hj) g]
      exact hval.2.2 g (fun hmem ↦ hvD (hv_eq ▸ (hclause_mem_D j hj g).mpr hmem))
    · -- Case 2: connection block vertex `(idx, b, q)`
      rcases (show q = 0 ∨ q = 1 ∨ (2 ≤ q ∧ q < 5) by omega) with rfl | rfl | ⟨hq2, hq5⟩
      · -- `q = 0` (`e`): neighbors in `D` are `s_e` plus exactly one `{t, f}` endpoint
        obtain ⟨idx', hnext_eq⟩ := Option.isSome_iff_exists.mp hnext
        obtain ⟨_, hidx', hvar_eq, hcl_lt, _⟩ := nextOcc_spec hφ hnext_eq
        let isTrue := decide (b = 0)
        let isTrue' :=
          if decide ((literalAt φ idx).2 = (literalAt φ idx').2) then !isTrue else isTrue
        let e := 34 * m + 5 * (2 * idx + b) + 0
        let se := 34 * m + 5 * (2 * idx + b) + 1
        let ep1 := 34 * (idx / 3) + (6 * (idx % 3) + (if isTrue then 0 else 5))
        let ep2 := 34 * (idx' / 3) + (6 * (idx' % 3) + (if isTrue' then 0 else 5))
        have hse_in : se ∈ D.filter ((reductionGraph φ).toSimpleGraph.Adj e) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hnext⟩,
              ?_⟩), (claw_adj_iff hφ hidx hnext hb (by decide) (by decide) hv).mpr (by simp)⟩
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp [se, m]
        have hlit_mem : ∀ k < 3 * m, ∀ fl : Bool,
            34 * (k / 3) + (6 * (k % 3) + (if fl then 0 else 5)) ∈ D ↔ evalIdx k = fl := by
          intro k hk fl
          have hlt : 6 * (k % 3) + (if fl then 0 else 5) < 34 := by
            cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          have h1 := hclause_mem_D (k / 3) (by omega) ⟨6 * (k % 3) + (if fl then 0 else 5), hlt⟩
          rw [clauseDomList_tf_mem _ _ _ ⟨k % 3, Nat.mod_lt _ (by decide)⟩ fl] at h1
          rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hr | hr | hr
          · simpa [hr, show 3 * (k / 3) = k by omega] using h1
          · simpa [hr, show 3 * (k / 3) + 1 = k by omega] using h1
          · simpa [hr, show 3 * (k / 3) + 2 = k by omega] using h1
        have hexor : (evalIdx idx = isTrue ∧ evalIdx idx' ≠ isTrue') ∨
            (evalIdx idx ≠ isTrue ∧ evalIdx idx' = isTrue') := by
          simp only [evalIdx, Literal.eval, isTrue', hvar_eq]
          cases σ (literalAt φ idx).1 <;> cases (literalAt φ idx).2 <;>
            cases (literalAt φ idx').2 <;> cases isTrue <;> decide
        have hsub : D.filter ((reductionGraph φ).toSimpleGraph.Adj e) ⊆
            (if evalIdx idx = isTrue then {se, ep1} else {se, ep2}) := by
          intro u hu
          simp only [Finset.mem_filter] at hu
          rcases Finset.mem_union.mp hu.1 with hu_cl | hu_conn
          · obtain ⟨j, hj, hg⟩ := Finset.mem_biUnion.mp hu_cl
            obtain ⟨g, hg_mem, rfl⟩ := Finset.mem_image.mp hg
            simp only [Finset.mem_range] at hj
            have hcr := (adj_conn_clause_iff hφ hidx hnext_eq hb hj g).mp hu.2
            have hno_a : ∀ s : Fin 3, g.val ≠ 6 * s.val + 1 ∧ g.val ≠ 6 * s.val + 2 := fun s ↦ by
              have hgm := List.mem_toFinset.mp hg_mem
              exact ⟨fun h ↦ clauseDomList_no_a _ _ _ s 0
                  (by rwa [show (⟨6 * s.val + 1 + (0 : Fin 2).val, by omega⟩ : Fin 34) = g from
                    Fin.ext (by dsimp; omega)]),
                fun h ↦ clauseDomList_no_a _ _ _ s 1
                  (by rwa [show (⟨6 * s.val + 1 + (1 : Fin 2).val, by omega⟩ : Fin 34) = g from
                    Fin.ext (by dsimp; omega)])⟩
            rcases hcr with ⟨rfl, h1 | ⟨s, _, h2 | h2⟩⟩ | ⟨rfl, h1 | ⟨s, _, h2 | h2⟩⟩
            · have he1 : 34 * (idx / 3) + g.val = ep1 := by dsimp [ep1]; rw [h1]
              rw [he1] at hu ⊢
              simp [(hlit_mem idx hidx isTrue).mp hu.1]
            · exact absurd h2 (hno_a s).1
            · exact absurd h2 (hno_a s).2
            · have he2 : 34 * (idx' / 3) + g.val = ep2 := by dsimp [ep2]; rw [h1]
              rw [he2] at hu ⊢
              have hev2 : evalIdx idx' = isTrue' := (hlit_mem idx' hidx' isTrue').mp hu.1
              rcases hexor with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact absurd hev2 h2'
              · simp [h1']
            · exact absurd h2 (hno_a s).1
            · exact absurd h2 (hno_a s).2
          · obtain ⟨iu, hiu, hmem⟩ := Finset.mem_biUnion.mp hu_conn
            simp only [Finset.mem_filter, Finset.mem_range] at hiu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            have hse_of : ∀ bu < 2, u = 34 * m + 5 * (2 * iu + bu) + 1 →
                u ∈ (if evalIdx idx = isTrue then ({se, ep1} : Finset ℕ) else {se, ep2}) := by
              intro bu hbu rfl
              have hclaw :=
                (claw_adj_iff hφ hiu.1 hiu.2 hbu (by decide) (by decide) hv).mp hu.2
              simp only [↓reduceIte] at hclaw
              rcases hclaw with h | h | h | h
              · have hse_eq : 34 * m + 5 * (2 * iu + bu) + 1 = se := by dsimp [se]; omega
                rw [hse_eq]; split_ifs <;> simp
              all_goals omega
            rcases hmem with rfl | rfl
            · exact hse_of 0 (by decide) rfl
            · exact hse_of 1 (by decide) rfl
        have hpair_sub : ∀ ep, ep ∈ D → (reductionGraph φ).toSimpleGraph.Adj e ep →
            ({se, ep} : Finset ℕ) ⊆ D.filter ((reductionGraph φ).toSimpleGraph.Adj e) := by
          intro ep hepD hepAdj u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hse_in
          · exact Finset.mem_filter.mpr ⟨hepD, hepAdj⟩
        have hsup : (if evalIdx idx = isTrue then ({se, ep1} : Finset ℕ) else {se, ep2}) ⊆
            D.filter ((reductionGraph φ).toSimpleGraph.Adj e) := by
          split_ifs with hev1
          · exact hpair_sub ep1 ((hlit_mem idx hidx isTrue).mpr hev1)
              ((adj_conn_clause_iff hφ hidx hnext_eq hb (by omega)
                ⟨6 * (idx % 3) + (if isTrue then 0 else 5), by
                  cases isTrue <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).mpr
                (Or.inl ⟨rfl, Or.inl rfl⟩))
          · have hev2 : evalIdx idx' = isTrue' := by
              rcases hexor with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h hev1
              · exact h
            exact hpair_sub ep2 ((hlit_mem idx' hidx' isTrue').mpr hev2)
              ((adj_conn_clause_iff hφ hidx hnext_eq hb (by omega)
                ⟨6 * (idx' % 3) + (if isTrue' then 0 else 5), by
                  cases isTrue' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).mpr
                (Or.inr ⟨rfl, Or.inl rfl⟩))
        rw [Finset.Subset.antisymm hsub hsup]
        split_ifs
        · rw [Finset.card_pair (by
            dsimp [se, ep1]; cases isTrue <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)]
          exact ⟨by decide, le_rfl⟩
        · rw [Finset.card_pair (by
            dsimp [se, ep2]
            cases isTrue' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)]
          exact ⟨by decide, le_rfl⟩
      · -- `q = 1`: `s_e ∈ D`, contradicting `v ∉ D`
        exfalso; apply hvD
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hnext⟩, ?_⟩)
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp
      · -- `q ∈ {2, 3, 4}`: sole neighbor in `D` is `s_e`
        have hq1 : q ≠ 1 := by omega
        have hfilt_eq : D.filter ((reductionGraph φ).toSimpleGraph.Adj
            (34 * m + 5 * (2 * idx + b) + q)) = {34 * m + 5 * (2 * idx + b) + 1} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨huD, hadj⟩ ↦ ?_,
            fun h ↦ h ▸ ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hnext⟩,
               by rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp [m]⟩), ?_⟩⟩
          · have hEq := (claw_adj_iff hφ hidx hnext hb (by omega : 1 ≤ q) hq5
              (hD_sub u huD)).mp hadj.symm
            simpa [hq1, m] using hEq
          · have hmem1 : 34 * m + 5 * (2 * idx + b) + 1 ∈ redVertices φ :=
              mem_redVertices_iff.mpr (Or.inr ⟨idx, hidx, hnext, b, hb, 1, by decide, rfl⟩)
            exact ((claw_adj_iff hφ hidx hnext hb (by omega : 1 ≤ q) hq5 hmem1).mpr
              (by simp [hq1, m])).symm
        rw [hfilt_eq, Finset.card_singleton]; exact ⟨le_rfl, by decide⟩
  exact ⟨D, (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mpr ⟨hD_sub, hD_dom⟩,
    hD_card⟩

/-! ### 3. Reverse Soundness Phases and Main Soundness Theorem -/

private def chosenTrue (D : Finset ℕ) (idx : ℕ) : Bool :=
  decide (34 * (idx / 3) + 6 * (idx % 3) ∈ D)

private structure DomBucketData (φ : CNF ℕ) (D : Finset ℕ) : Prop where
  hc1_mem : ∀ j < φ.length, 34 * j + 21 ∈ D
  hc2_mem : ∀ j < φ.length, 34 * j + 30 ∈ D
  hs_mem : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
    34 * φ.length + 5 * (2 * idx + b) + 1 ∈ D
  hBall_eq_D : ((Finset.range φ.length).biUnion fun j ↦ D ∩ clauseLift j bclauseFin) ∪
      connCenters φ = D
  hBlit_eq_one : ∀ j < φ.length, ∀ r : Fin 3, (D ∩ clauseLift j (blitFin r)).card = 1
  hB5_eq_two : ∀ j < φ.length, (D ∩ clauseLift j b5List.toFinset).card = 2
  he_not_D : ∀ idx < 3 * φ.length, (nextOcc φ idx).isSome → ∀ b < 2,
    34 * φ.length + 5 * (2 * idx + b) + 0 ∉ D
  htf_xor : ∀ j < φ.length, ∀ r < 3,
    (34 * j + 6 * r ∈ D ∧ 34 * j + 6 * r + 5 ∉ D) ∨
    (34 * j + 6 * r ∉ D ∧ 34 * j + 6 * r + 5 ∈ D)

private lemma tf_mem_of_chosenTrue {φ : CNF ℕ} {D : Finset ℕ} (hb : DomBucketData φ D)
    {k : ℕ} (hk : k < 3 * φ.length) {fl : Bool} (hck : chosenTrue D k = fl) :
    34 * (k / 3) + (6 * (k % 3) + (if fl then 0 else 5)) ∈ D := by
  rcases hb.htf_xor (k / 3) (by omega) (k % 3) (Nat.mod_lt _ (by decide)) with ⟨ht, _⟩ | ⟨ht, hf⟩
  · have : fl = true := by rw [← hck]; simp [chosenTrue, ht]
    simpa [this] using ht
  · have : fl = false := by rw [← hck]; simp [chosenTrue, ht]
    simpa [this, Nat.add_assoc] using hf

private theorem dom_bucket_data {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D)
    (hD_card : D.card ≤ reductionBound φ) :
    DomBucketData φ D := by
  classical
  obtain ⟨hD_sub, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mp hD
  let m := φ.length
  let G := (reductionGraph φ).toSimpleGraph
  obtain ⟨hc1_mem, hc2_mem, hs_mem⟩ := claw_centers_mem hφ hD
  have hBlit_ge : ∀ j < m, ∀ r : Fin 3, 1 ≤ (D ∩ clauseLift j (blitFin r)).card := by
    intro j hj r
    let pa : Fin 34 := ⟨6 * r.val + 3, by omega⟩
    by_cases hpa : 34 * j + pa.val ∈ D
    · exact Finset.one_le_card.mpr ⟨_, Finset.mem_inter.mpr ⟨hpa,
        Finset.mem_image.mpr ⟨pa, by simp [blitFin, pa], rfl⟩⟩⟩
    · have hpav : 34 * j + pa.val ∈ redVertices φ := mem_redVertices_iff.mpr (Or.inl (by omega))
      obtain ⟨u, hu⟩ :=
        Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_dom _ hpav hpa).1)
      simp only [Finset.mem_filter] at hu
      have hbad : ∀ r1 r2 : Fin 3, ∀ fl : Bool,
          6 * r1.val + 3 ≠ 6 * r2.val + (if fl then 0 else 5) ∧
          6 * r1.val + 3 ≠ 6 * r2.val + 1 ∧ 6 * r1.val + 3 ≠ 6 * r2.val + 2 := by decide
      obtain ⟨g', rfl, hca⟩ :=
        clause_neighbor_of_non_slot hφ hj (g := pa) (hbad r) (hD_sub u hu.1) hu.2
      have hpn := clause_p_neighbors r 0 g' hca
      refine Finset.one_le_card.mpr ⟨34 * j + g'.val, Finset.mem_inter.mpr ⟨hu.1,
        Finset.mem_image.mpr ⟨g', ?_, rfl⟩⟩⟩
      rcases hpn with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
      · simp [blitFin, Fin.ext_iff, h]
  have hB5_ge : ∀ j < m, 2 ≤ (D ∩ clauseLift j b5List.toFinset).card := by
    intro j hj
    have hdom_uw : ∀ u ∈ ([23, 24, 25, 26, 27, 28] : List (Fin 34)),
        ∃ w ∈ D ∩ clauseLift j b5List.toFinset,
          w = 34 * j + u.val ∨ G.Adj (34 * j + u.val) w := by
      intro u hu
      by_cases huD : 34 * j + u.val ∈ D
      · have huB5 : u ∈ b5List := by
          have : ∀ x ∈ ([23, 24, 25, 26, 27, 28] : List (Fin 34)), x ∈ b5List := by decide
          exact this u hu
        exact ⟨34 * j + u.val, Finset.mem_inter.mpr ⟨huD, Finset.mem_image.mpr
          ⟨u, List.mem_toFinset.mpr huB5, rfl⟩⟩, Or.inl rfl⟩
      · have huv : 34 * j + u.val ∈ redVertices φ := mem_redVertices_iff.mpr (Or.inl (by omega))
        obtain ⟨w, hw⟩ :=
          Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_dom _ huv huD).1)
        simp only [Finset.mem_filter] at hw
        have hbad : ∀ u' ∈ ([23, 24, 25, 26, 27, 28] : List (Fin 34)), ∀ r : Fin 3, ∀ fl : Bool,
            u'.val ≠ 6 * r.val + (if fl then 0 else 5) ∧ u'.val ≠ 6 * r.val + 1 ∧
              u'.val ≠ 6 * r.val + 2 := by decide
        obtain ⟨g', rfl, hca⟩ :=
          clause_neighbor_of_non_slot hφ hj (hbad u hu) (hD_sub w hw.1) hw.2
        exact ⟨34 * j + g'.val, Finset.mem_inter.mpr ⟨hw.1, Finset.mem_image.mpr
          ⟨g', List.mem_toFinset.mpr (clause_uw_neighbors_in_B5 u hu g' hca), rfl⟩⟩, Or.inr hw.2⟩
    by_contra hlt2; push Not at hlt2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (by omega : (D ∩ clauseLift j b5List.toFinset).card ≤ 1) with h0 | h1
    · obtain ⟨w, hw, _⟩ := hdom_uw 23 (by simp)
      rw [Finset.card_eq_zero.mp h0] at hw; exact Finset.notMem_empty w hw
    · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
      have hw_mem : w ∈ clauseLift j b5List.toFinset :=
        (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw_mem
      obtain ⟨u, hu, hug, hna⟩ := clause_no_single_dom_uw g
      obtain ⟨w', hw', hdom⟩ := hdom_uw u hu
      rw [hw_eq, Finset.mem_singleton] at hw'; subst hw'
      rcases hdom with heq | hadj
      · exact hug (Fin.ext (by omega))
      · have := ((adj_clause_clause hj hj u g (by have := Fin.val_ne_of_ne hug; omega)).mp hadj).2
        rw [hna] at this; exact Bool.false_ne_true this
  have hBclause_sum : ∀ j < m, (D ∩ clauseLift j bclauseFin).card =
      (D ∩ clauseLift j (blitFin 0)).card + (D ∩ clauseLift j (blitFin 1)).card +
      (D ∩ clauseLift j (blitFin 2)).card + 2 + (D ∩ clauseLift j b5List.toFinset).card := by
    intro j hj
    have hd_lift : ∀ {S T : Finset (Fin 34)}, Disjoint S T →
        Disjoint (D ∩ clauseLift j S) (D ∩ clauseLift j T) := fun h ↦
      (clauseLift_disjoint h).mono Finset.inter_subset_right Finset.inter_subset_right
    have hc_eq : (D ∩ clauseLift j {21, 30}).card = 2 := by
      have hsub_c : clauseLift j {21, 30} ⊆ D := by
        intro x hx; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact hc1_mem j hj
        · exact hc2_mem j hj
      rw [Finset.inter_eq_right.mpr hsub_c, clauseLift,
        Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega)),
        Finset.card_pair (by decide)]
    have hcard_u : ∀ {S T : Finset (Fin 34)}, Disjoint S T →
        (D ∩ clauseLift j (S ∪ T)).card =
          (D ∩ clauseLift j S).card + (D ∩ clauseLift j T).card := fun h ↦ by
      rw [clauseLift, Finset.image_union, Finset.inter_union_distrib_left]
      exact Finset.card_union_of_disjoint (hd_lift h)
    dsimp only [bclauseFin]
    rw [hcard_u (by decide), hcard_u (by decide), hcard_u (by decide), hcard_u (by decide), hc_eq]
  have hBclause_ge : ∀ j < m, 7 ≤ (D ∩ clauseLift j bclauseFin).card := by
    intro j hj
    have := hBclause_sum j hj
    have := hBlit_ge j hj 0; have := hBlit_ge j hj 1; have := hBlit_ge j hj 2
    have := hB5_ge j hj; omega
  have hDconn_sub : connCenters φ ⊆ D := by
    intro x hx
    obtain ⟨idx, hidx, hmem⟩ := Finset.mem_biUnion.mp hx
    simp only [Finset.mem_filter, Finset.mem_range] at hidx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hs_mem idx hidx.1 hidx.2 0 (by decide)
    · exact hs_mem idx hidx.1 hidx.2 1 (by decide)
  let Ball := ((Finset.range m).biUnion fun j ↦ D ∩ clauseLift j bclauseFin) ∪ connCenters φ
  have hBall_sub : Ball ⊆ D := Finset.union_subset
    (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left) hDconn_sub
  have hBall_card :
      Ball.card = (∑ j ∈ Finset.range m, (D ∩ clauseLift j bclauseFin).card) +
        (connCenters φ).card := by
    have hdisj_all :
        Disjoint ((Finset.range m).biUnion fun j ↦ D ∩ clauseLift j bclauseFin)
          (connCenters φ) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hx2
      have := (clauseLift_div (Finset.mem_inter.mp hxj).2).2
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> omega
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_biUnion]
    intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hne ((clauseLift_div (Finset.mem_inter.mp hx1).2).1.symm.trans
      (clauseLift_div (Finset.mem_inter.mp hx2).2).1)
  have hsum_ge : 7 * m ≤ ∑ j ∈ Finset.range m, (D ∩ clauseLift j bclauseFin).card := by
    calc 7 * m = ∑ _ ∈ Finset.range m, 7 := by simp [mul_comm]
      _ ≤ ∑ j ∈ Finset.range m, (D ∩ clauseLift j bclauseFin).card :=
        Finset.sum_le_sum fun j hj ↦ hBclause_ge j (Finset.mem_range.mp hj)
  have hBall_eq_D : Ball = D := Finset.eq_of_subset_of_card_le hBall_sub (by
    rw [hBall_card, card_connCenters]; dsimp only [reductionBound] at hD_card; omega)
  have hBclause_eq : ∀ j < m, (D ∩ clauseLift j bclauseFin).card = 7 := by
    intro j hj
    by_contra hne
    have hgt : 7 < (D ∩ clauseLift j bclauseFin).card := by have := hBclause_ge j hj; omega
    have hsum_gt : 7 * m < ∑ i ∈ Finset.range m, (D ∩ clauseLift i bclauseFin).card := by
      calc 7 * m = ∑ _ ∈ Finset.range m, 7 := by simp [mul_comm]
        _ < ∑ i ∈ Finset.range m, (D ∩ clauseLift i bclauseFin).card :=
          Finset.sum_lt_sum (fun i hi ↦ hBclause_ge i (Finset.mem_range.mp hi))
            ⟨j, Finset.mem_range.mpr hj, hgt⟩
    have hle := Finset.card_le_card hBall_sub
    rw [hBall_card, card_connCenters] at hle
    dsimp only [reductionBound] at hD_card; omega
  have hBlit_eq_one : ∀ j < m, ∀ r : Fin 3, (D ∩ clauseLift j (blitFin r)).card = 1 := by
    intro j hj r
    have := hBclause_eq j hj; have := hBclause_sum j hj
    have := hBlit_ge j hj 0; have := hBlit_ge j hj 1; have := hBlit_ge j hj 2
    have := hB5_ge j hj
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr with rfl | rfl | rfl <;> omega
  have hB5_eq_two : ∀ j < m, (D ∩ clauseLift j b5List.toFinset).card = 2 := by
    intro j hj
    have := hBclause_eq j hj; have := hBclause_sum j hj
    have := hBlit_eq_one j hj 0; have := hBlit_eq_one j hj 1; have := hBlit_eq_one j hj 2
    omega
  have he_not_D : ∀ idx < 3 * m, (nextOcc φ idx).isSome → ∀ b < 2,
      34 * m + 5 * (2 * idx + b) + 0 ∉ D := by
    intro idx _ _ b hb hmem
    rw [← hBall_eq_D] at hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp h1
      have := (clauseLift_div (Finset.mem_inter.mp hxj).2).2
      simp only [Finset.mem_range] at hj; omega
    · obtain ⟨_, _, hmem'⟩ := Finset.mem_biUnion.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h | h <;> omega
  have htf_xor : ∀ j < m, ∀ r < 3,
      (34 * j + 6 * r ∈ D ∧ 34 * j + 6 * r + 5 ∉ D) ∨
      (34 * j + 6 * r ∉ D ∧ 34 * j + 6 * r + 5 ∈ D) := by
    intro j hj r hr
    let rf : Fin 3 := ⟨r, hr⟩
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (hBlit_eq_one j hj rf)
    have hx_in : x ∈ D ∩ clauseLift j (blitFin rf) := hx_eq ▸ Finset.mem_singleton_self x
    have hxD : x ∈ D := (Finset.mem_inter.mp hx_in).1
    obtain ⟨gx, hgx, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx_in).2
    have hnot_other : ∀ g : Fin 34, g ∈ blitFin rf → g ≠ gx → 34 * j + g.val ∉ D :=
      fun g hg hne hgD ↦ by
        have : 34 * j + g.val ∈ D ∩ clauseLift j (blitFin rf) :=
          Finset.mem_inter.mpr ⟨hgD, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩
        rw [hx_eq, Finset.mem_singleton] at this
        exact hne (Fin.ext (by omega))
    have hp_contra : ∀ (q : Fin 2), 34 * j + (6 * r + 3 + q.val) ∉ D →
        34 * j + 6 * r ∉ D → 34 * j + 6 * r + 5 ∉ D → False := by
      intro q hp_not ht_not hf_not
      let pq : Fin 34 := ⟨6 * r + 3 + q.val, by omega⟩
      have hpv : 34 * j + pq.val ∈ redVertices φ := mem_redVertices_iff.mpr (Or.inl (by omega))
      obtain ⟨u, hu⟩ :=
        Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_dom _ hpv hp_not).1)
      simp only [Finset.mem_filter] at hu
      obtain ⟨g', rfl, hca⟩ := clause_neighbor_of_no_conn hφ hD_sub he_not_D hj pq hu.1 hu.2
      have hpn := clause_p_neighbors rf q g' hca
      dsimp [rf] at hpn
      rcases hpn with h | h
      · exact ht_not (by convert hu.1 using 1; omega)
      · exact hf_not (by convert hu.1 using 1; omega)
    have hno5 (h : (⟨6 * r + 5, by omega⟩ : Fin 34) ≠ gx) : 34 * j + 6 * r + 5 ∉ D := by
      simpa [Nat.add_assoc] using hnot_other ⟨6 * r + 5, by omega⟩ (by simp [blitFin, rf]) h
    simp only [blitFin, Finset.mem_insert, Finset.mem_singleton] at hgx
    rcases hgx with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hxD, hno5 (by simp [Fin.ext_iff, rf])⟩
    · exact False.elim (hp_contra 1
        (hnot_other ⟨6 * r + 4, by omega⟩ (by simp [blitFin, rf]) (by simp [Fin.ext_iff, rf]))
        (hnot_other ⟨6 * r, by omega⟩ (by simp [blitFin, rf]) (by simp [Fin.ext_iff, rf]))
        (hno5 (by simp [Fin.ext_iff, rf])))
    · exact False.elim (hp_contra 0
        (hnot_other ⟨6 * r + 3, by omega⟩ (by simp [blitFin, rf]) (by simp [Fin.ext_iff, rf]))
        (hnot_other ⟨6 * r, by omega⟩ (by simp [blitFin, rf]) (by simp [Fin.ext_iff, rf]))
        (hno5 (by simp [Fin.ext_iff, rf])))
    · exact Or.inr ⟨hnot_other ⟨6 * r, by omega⟩ (by simp [blitFin, rf])
        (by simp [Fin.ext_iff, rf]), by simpa [Nat.add_assoc] using hxD⟩
  exact ⟨hc1_mem, hc2_mem, hs_mem, hBall_eq_D, hBlit_eq_one, hB5_eq_two, he_not_D, htf_xor⟩

private theorem dom_base_assignment {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D) (hb : DomBucketData φ D) :
    ∃ σ₀ : ℕ → Bool, ∀ idx < 3 * φ.length,
      (σ₀ (literalAt φ idx).1 == (literalAt φ idx).2) = chosenTrue D idx := by
  classical
  obtain ⟨_, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mp hD
  let m := φ.length
  let G := (reductionGraph φ).toSimpleGraph
  have hlink_consistent : ∀ idx idx', nextOcc φ idx = some idx' →
      (if decide ((literalAt φ idx).2 = (literalAt φ idx').2)
       then chosenTrue D idx' = chosenTrue D idx
       else chosenTrue D idx' = !chosenTrue D idx) := by
    intro idx idx' hnext
    obtain ⟨hidx_lt, hidx'_lt, _, hcl_lt, _⟩ := nextOcc_spec hφ hnext
    have hidx : idx < 3 * m := hidx_lt.trans hidx'_lt
    have hforbid : ∀ b < 2,
        let isTrue := decide (b = 0)
        let isTrue' :=
          if decide ((literalAt φ idx).2 = (literalAt φ idx').2) then !isTrue else isTrue
        ¬ (chosenTrue D idx = isTrue ∧ chosenTrue D idx' = isTrue') := by
      intro b hbt isTrue isTrue' ⟨hc1, hc2⟩
      let e := 34 * m + 5 * (2 * idx + b) + 0
      let se := 34 * m + 5 * (2 * idx + b) + 1
      let ep1 := 34 * (idx / 3) + (6 * (idx % 3) + (if isTrue then 0 else 5))
      let ep2 := 34 * (idx' / 3) + (6 * (idx' % 3) + (if isTrue' then 0 else 5))
      have hev : e ∈ redVertices φ :=
        mem_redVertices_iff.mpr (Or.inr ⟨idx, hidx, by simp [hnext], b, hbt, 0, by decide, rfl⟩)
      have h3 : ({se, ep1, ep2} : Finset ℕ) ⊆ D.filter (G.Adj e) := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hu ⊢
        rcases hu with rfl | rfl | rfl
        · exact ⟨hb.hs_mem idx hidx (by simp [hnext]) b hbt,
            (claw_adj_iff hφ hidx (by simp [hnext]) hbt (by decide) (by decide) hev).mpr
              (by simp [e, m])⟩
        · exact ⟨tf_mem_of_chosenTrue hb hidx hc1,
            (adj_conn_clause_iff hφ hidx hnext hbt (by omega)
              ⟨6 * (idx % 3) + (if isTrue then 0 else 5), by
                cases isTrue <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).mpr
              (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
        · exact ⟨tf_mem_of_chosenTrue hb hidx'_lt hc2,
            (adj_conn_clause_iff hφ hidx hnext hbt (by omega)
              ⟨6 * (idx' % 3) + (if isTrue' then 0 else 5), by
                cases isTrue' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).mpr
              (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
      have hc3 : ({se, ep1, ep2} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, se, ep1, ep2]
          cases isTrue <;> cases isTrue' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega),
          Finset.card_pair (by
            dsimp [ep1, ep2]
            cases isTrue <;> cases isTrue' <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)]
      have := (Finset.card_le_card h3).trans
        (hD_dom e hev (hb.he_not_D idx hidx (by simp [hnext]) b hbt)).2
      omega
    have h0 := hforbid 0 (by decide); have h1 := hforbid 1 (by decide)
    simp only [decide_true, Bool.not_true] at h0 h1
    split_ifs at h0 h1 ⊢ <;> cases hci : chosenTrue D idx <;>
      cases hci' : chosenTrue D idx' <;> simp_all
  let firstOcc (x : ℕ) : Option ℕ :=
    (List.range (3 * m)).find? fun idx ↦ decide ((literalAt φ idx).1 = x)
  let σ₀ (x : ℕ) : Bool :=
    match firstOcc x with
    | some idx => if chosenTrue D idx then (literalAt φ idx).2 else !(literalAt φ idx).2
    | none => false
  refine ⟨σ₀, fun idx ↦ ?_⟩
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx
    let x := (literalAt φ idx).1
    by_cases hearlier : ∃ prev < idx, (literalAt φ prev).1 = x
    · let S := (Finset.range idx).filter fun p ↦ (literalAt φ p).1 = x
      have hSne : S.Nonempty := by
        obtain ⟨p, hp1, hp2⟩ := hearlier
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1, hp2⟩⟩
      let prev := S.max' hSne
      have hprev_mem := Finset.max'_mem S hSne
      simp only [S, Finset.mem_filter, Finset.mem_range] at hprev_mem
      have hcons := hlink_consistent prev idx (nextOcc_max_prev_eq hidx hSne)
      have hih := ih prev hprev_mem.1 (hprev_mem.1.trans hidx)
      rw [hprev_mem.2] at hih
      dsimp [x] at hprev_mem hih ⊢
      split_ifs at hcons with hpol
      · rw [decide_eq_true_iff] at hpol; rw [hpol] at hih; rw [hcons, ← hih]
      · have hpol' : (literalAt φ idx).2 = !(literalAt φ prev).2 := by
          cases h1 : (literalAt φ prev).2 <;> cases h2 : (literalAt φ idx).2 <;> simp_all
        rw [hpol', hcons, ← hih]
        cases σ₀ (literalAt φ idx).1 <;> cases (literalAt φ prev).2 <;> decide
    · push Not at hearlier
      have hfirst : firstOcc x = some idx := by
        unfold firstOcc
        rw [List.find?_eq_some_iff_append]
        refine ⟨by simp [x], List.range idx, (List.range (3 * m)).drop (idx + 1),
          list_range_split hidx, ?_⟩
        intro mid hmid; simp only [List.mem_range] at hmid; simp [hearlier mid hmid]
      dsimp only [σ₀]; rw [hfirst]; dsimp only
      cases chosenTrue D idx <;> cases (literalAt φ idx).2 <;> simp

private theorem dom_allFalse_isolated {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D) (hb : DomBucketData φ D)
    {j : ℕ} (hj : j < φ.length)
    (hfalse0 : chosenTrue D (3 * j) = false) (hfalse1 : chosenTrue D (3 * j + 1) = false)
    (hfalse2 : chosenTrue D (3 * j + 2) = false)
    {idx : ℕ} (hidx : idx < 3 * φ.length)
    (hvar : (literalAt φ idx).1 = (literalAt φ (3 * j + 1)).1) :
    idx = 3 * j + 1 := by
  classical
  obtain ⟨_, hD_dom⟩ := (isOneTwoDominatingSet_iff_toSimpleGraph (reductionGraph φ) D).mp hD
  let m := φ.length
  let G := (reductionGraph φ).toSimpleGraph
  have hf_of : ∀ r < 3, chosenTrue D (3 * j + r) = false → 34 * j + (6 * r + 5) ∈ D := by
    intro r hr hf
    have h := tf_mem_of_chosenTrue hb (k := 3 * j + r) (by omega) hf
    simpa [show (3 * j + r) / 3 = j by omega, show (3 * j + r) % 3 = r by omega] using h
  have hf0 : 34 * j + 5 ∈ D := hf_of 0 (by decide) hfalse0
  have hf1 : 34 * j + 11 ∈ D := hf_of 1 (by decide) hfalse1
  have hf2 : 34 * j + 17 ∈ D := hf_of 2 (by decide) hfalse2
  obtain ⟨v1, v2, hv12, hB5_eq⟩ := Finset.card_eq_two.mp (hb.hB5_eq_two j hj)
  have hv1m : v1 ∈ D ∩ clauseLift j b5List.toFinset := by rw [hB5_eq]; simp
  have hv2m : v2 ∈ D ∩ clauseLift j b5List.toFinset := by rw [hB5_eq]; simp
  obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv1m).2
  obtain ⟨g2, hg2, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv2m).2
  have ha1_in : 34 * j + 7 ∈ D ∨ 34 * j + 8 ∈ D := by
    have hD_clause_mem : ∀ v : Fin 34, 34 * j + v.val ∈ D →
        v ∈ ([5, 11, 17, 21, 30, g1, g2] : List (Fin 34)) := by
      intro v hmem
      rw [← hb.hBall_eq_D] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨j', _, hxj⟩ := Finset.mem_biUnion.mp h1
        have hxb := (Finset.mem_inter.mp hxj).2
        have hj_eq : j' = j := by have := (clauseLift_div hxb).1; omega
        rw [hj_eq] at hxj hxb
        have hD_in : 34 * j + v.val ∈ D := (Finset.mem_inter.mp hxj).1
        have hblit_eq : ∀ r : Fin 3, 34 * j + (6 * r.val + 5) ∈ D →
            v ∈ blitFin r → v.val = 6 * r.val + 5 := by
          intro r hfr hvr
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hb.hBlit_eq_one j hj r)
          have hz1 : 34 * j + (6 * r.val + 5) ∈ ({z} : Finset ℕ) :=
            hz ▸ Finset.mem_inter.mpr ⟨hfr, Finset.mem_image.mpr
              ⟨⟨6 * r.val + 5, by omega⟩, by simp [blitFin], rfl⟩⟩
          have hz2 : 34 * j + v.val ∈ ({z} : Finset ℕ) :=
            hz ▸ Finset.mem_inter.mpr ⟨hD_in, Finset.mem_image.mpr ⟨v, hvr, rfl⟩⟩
          simp only [Finset.mem_singleton] at hz1 hz2; omega
        obtain ⟨gv, hgv, hveq⟩ := Finset.mem_image.mp hxb
        have hgv_eq : gv = v := Fin.ext (by omega)
        rw [hgv_eq] at hgv
        simp only [bclauseFin, Finset.mem_union] at hgv
        rcases hgv with (((h0 | h1') | h2') | hc) | h5
        · rw [show v = 5 from Fin.ext (hblit_eq 0 hf0 h0)]; simp
        · rw [show v = 11 from Fin.ext (hblit_eq 1 hf1 h1')]; simp
        · rw [show v = 17 from Fin.ext (hblit_eq 2 hf2 h2')]; simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> simp
        · have : 34 * j + v.val ∈ D ∩ clauseLift j b5List.toFinset :=
            Finset.mem_inter.mpr ⟨hD_in, Finset.mem_image.mpr ⟨v, h5, rfl⟩⟩
          rw [hB5_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · rw [show v = g1 from Fin.ext (by omega)]; simp
          · rw [show v = g2 from Fin.ext (by omega)]; simp
      · obtain ⟨_, _, hmem'⟩ := Finset.mem_biUnion.mp h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
        rcases hmem' with h | h <;> omega
    exact allFalse_forces_a1 hφ hD hj (hb.hc1_mem j hj) (hb.hc2_mem j hj)
      hf0 hf1 hf2 (List.mem_toFinset.mp hg1) (List.mem_toFinset.mp hg2)
      hv12 (Finset.mem_inter.mp hv1m).1 (Finset.mem_inter.mp hv2m).1 hD_clause_mem hb.he_not_D
  by_contra hne_idx
  have hconn_contrad : ∀ (i1 b1 : ℕ), i1 < 3 * m → b1 < 2 →
      ∀ i2, nextOcc φ i1 = some i2 →
      let isT1 := decide (b1 = 0)
      let isT2 := if decide ((literalAt φ i1).2 = (literalAt φ i2).2) then !isT1 else isT1
      ((i1 = 3 * j + 1 ∧ isT1 = false) ∨ (i2 = 3 * j + 1 ∧ isT2 = false)) → False := by
    intro i1 b1 hi1 hb1 i2 hnext1 isT1 isT2 hattach
    let e := 34 * m + 5 * (2 * i1 + b1) + 0
    let se := 34 * m + 5 * (2 * i1 + b1) + 1
    have hev : e ∈ redVertices φ :=
      mem_redVertices_iff.mpr (Or.inr ⟨i1, hi1, by simp [hnext1], b1, hb1, 0, by decide, rfl⟩)
    have hse_adj : G.Adj e se :=
      (claw_adj_iff hφ hi1 (by simp [hnext1]) hb1 (by decide) (by decide) hev).mpr (by simp [e, m])
    have hf1_adj : G.Adj e (34 * j + 11) := by
      rcases hattach with ⟨hi1_eq, hisT1⟩ | ⟨hi2_eq, hisT2⟩
      · dsimp only [isT1] at hisT1
        exact (adj_conn_clause_iff hφ hi1 hnext1 hb1 hj 11).mpr
          (Or.inl ⟨by omega, Or.inl (by simp [hisT1, hi1_eq])⟩)
      · dsimp only [isT2, isT1] at hisT2
        exact (adj_conn_clause_iff hφ hi1 hnext1 hb1 hj 11).mpr
          (Or.inr ⟨by omega, Or.inl (by rw [hisT2]; simp [hi2_eq])⟩)
    have ha_contra : ∀ a : Fin 34, a.val = 7 ∨ a.val = 8 → 34 * j + a.val ∈ D → False := by
      intro a ha_val haD
      have ha_adj : G.Adj e (34 * j + a.val) := by
        rcases hattach with ⟨hi1_eq, hisT1⟩ | ⟨hi2_eq, hisT2⟩
        · dsimp only [isT1] at hisT1
          exact (adj_conn_clause_iff hφ hi1 hnext1 hb1 hj a).mpr
            (Or.inl ⟨by omega, Or.inr ⟨1, by simp [hisT1, hi1_eq], ha_val⟩⟩)
        · dsimp only [isT2, isT1] at hisT2
          exact (adj_conn_clause_iff hφ hi1 hnext1 hb1 hj a).mpr
            (Or.inr ⟨by omega, Or.inr ⟨1, by rw [hisT2]; simp [hi2_eq], ha_val⟩⟩)
      have h3 : ({se, 34 * j + 11, 34 * j + a.val} : Finset ℕ) ⊆ D.filter (G.Adj e) := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hu ⊢
        rcases hu with rfl | rfl | rfl
        · exact ⟨hb.hs_mem i1 hi1 (by simp [hnext1]) b1 hb1, hse_adj⟩
        · exact ⟨hf1, hf1_adj⟩
        · exact ⟨haD, ha_adj⟩
      have hc3 : ({se, 34 * j + 11, 34 * j + a.val} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [se]; omega),
          Finset.card_pair (by rcases ha_val with h | h <;> omega)]
      have := (Finset.card_le_card h3).trans
        (hD_dom e hev (hb.he_not_D i1 hi1 (by simp [hnext1]) b1 hb1)).2
      omega
    rcases ha1_in with ha7 | ha8
    · exact ha_contra 7 (Or.inl rfl) ha7
    · exact ha_contra 8 (Or.inr rfl) ha8
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · let S := (Finset.range (3 * j + 1)).filter fun p ↦
      (literalAt φ p).1 = (literalAt φ (3 * j + 1)).1
    have hSne : S.Nonempty := ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hvar⟩⟩
    let prev := S.max' hSne
    have hpm := Finset.max'_mem S hSne
    simp only [S, Finset.mem_filter, Finset.mem_range] at hpm
    have hnext_prev : nextOcc φ prev = some (3 * j + 1) := nextOcc_max_prev_eq (by omega) hSne
    by_cases hpol : (literalAt φ prev).2 = (literalAt φ (3 * j + 1)).2
    · exact hconn_contrad prev 0 (hpm.1.trans (by omega)) (by decide) (3 * j + 1) hnext_prev
        (Or.inr ⟨rfl, by simp [hpol]⟩)
    · exact hconn_contrad prev 1 (hpm.1.trans (by omega)) (by decide) (3 * j + 1) hnext_prev
        (Or.inr ⟨rfl, by simp [hpol]⟩)
  · have hne_find : ((List.range (3 * m)).find? fun idx' ↦
        decide (3 * j + 1 < idx') && decide ((literalAt φ idx').1 =
          (literalAt φ (3 * j + 1)).1)).isSome := by
      rw [List.find?_isSome]
      exact ⟨idx, List.mem_range.mpr hidx, by simp [hgt, hvar]⟩
    obtain ⟨i2, hnext_eq⟩ := Option.isSome_iff_exists.mp hne_find
    exact hconn_contrad (3 * j + 1) 1 (by omega) (by decide) i2 hnext_eq (Or.inl ⟨rfl, by decide⟩)

/-- Intermediate step toward Theorem 2 of
[Alambardar Meybodi and Poureidi][AlambardarMeybodiPoureidi2024] (after §3, Lemma 13, p. 22), not
Theorem 2 (`NP`-completeness) itself: if `reductionGraph φ` admits a `[1, 2]`-dominating set of
size at most `reductionBound φ = 7 * φ.length + 2 * repetitionCount φ`, then `φ` is satisfiable.
Polynomial-time computability of the encoded reduction map and `NP` membership remain open
(tracked in `roadmap/complexity.md`). -/
theorem dom_imp_sat {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) {D : Finset ℕ}
    (hD : IsOneTwoDominatingSet (reductionGraph φ) D)
    (hD_card : D.card ≤ reductionBound φ) :
    φ.Satisfiable := by
  let m := φ.length
  have hb : DomBucketData φ D := dom_bucket_data hφ hD hD_card
  obtain ⟨σ₀, hσ₀_match⟩ := dom_base_assignment hφ hD hb
  let isAllFalseIso (j : ℕ) : Bool :=
    decide (j < m) && !chosenTrue D (3 * j) && !chosenTrue D (3 * j + 1) &&
      !chosenTrue D (3 * j + 2)
  let σ (x : ℕ) : Bool :=
    match (List.range m).find? fun j ↦
        isAllFalseIso j && decide ((literalAt φ (3 * j + 1)).1 = x) with
    | some j => (literalAt φ (3 * j + 1)).2
    | none => σ₀ x
  have hiso_unique : ∀ j < m, isAllFalseIso j = true →
      ∀ idx < 3 * m, (literalAt φ idx).1 = (literalAt φ (3 * j + 1)).1 → idx = 3 * j + 1 := by
    intro j hj hiso idx hidx hvar
    simp only [isAllFalseIso, Bool.and_eq_true, Bool.not_eq_true'] at hiso
    exact dom_allFalse_isolated hφ hD hb hj hiso.1.1.2 hiso.1.2 hiso.2 hidx hvar
  refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have hlen := (hφ (φ[j]) (List.getElem_mem hj)).1
  rw [Clause.eval_eq_true_iff σ]
  by_cases hsome : chosenTrue D (3 * j) = true ∨ chosenTrue D (3 * j + 1) = true ∨
      chosenTrue D (3 * j + 2) = true
  · have hex_r : ∃ r < 3, chosenTrue D (3 * j + r) = true := by
      rcases hsome with h | h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
    obtain ⟨r, hr, htr⟩ := hex_r
    refine ⟨(φ[j])[r]'(by omega), List.getElem_mem _, ?_⟩
    rw [← literalAt_getElem φ hj hr (by omega)]
    have hσ_eq : σ (literalAt φ (3 * j + r)).1 = σ₀ (literalAt φ (3 * j + r)).1 := by
      unfold σ
      cases hf : (List.range m).find? fun j' ↦
          isAllFalseIso j' && decide ((literalAt φ (3 * j' + 1)).1 =
            (literalAt φ (3 * j + r)).1) with
      | none => rfl
      | some j' =>
        exfalso
        have hm' := List.mem_of_find?_eq_some hf
        have hp' := List.find?_some hf
        simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm' hp'
        have heq_idx := hiso_unique j' hm' hp'.1 (3 * j + r) (by omega) hp'.2.symm
        have hj_eq : j' = j := by omega
        have hr_eq : r = 1 := by omega
        subst hj_eq hr_eq
        simp [isAllFalseIso, htr] at hp'
    rw [hσ_eq]
    have hm := hσ₀_match (3 * j + r) (by omega)
    rw [htr] at hm; exact beq_iff_eq.mp hm
  · push Not at hsome
    have hiso_j : isAllFalseIso j = true := by
      simp only [isAllFalseIso, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨⟨hj, Bool.eq_false_iff.mpr hsome.1⟩, Bool.eq_false_iff.mpr hsome.2.1⟩,
        Bool.eq_false_iff.mpr hsome.2.2⟩
    refine ⟨(φ[j])[1]'(by omega), List.getElem_mem _, ?_⟩
    rw [← literalAt_getElem φ hj (by decide) (by omega)]
    have hfind : ((List.range m).find? fun j' ↦
        isAllFalseIso j' && decide ((literalAt φ (3 * j' + 1)).1 =
          (literalAt φ (3 * j + 1)).1)).isSome := by
      rw [List.find?_isSome]; exact ⟨j, List.mem_range.mpr hj, by simp [hiso_j]⟩
    obtain ⟨j', hj'_eq⟩ := Option.isSome_iff_exists.mp hfind
    have hm' := List.mem_of_find?_eq_some hj'_eq
    have hp' := List.find?_some hj'_eq
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm' hp'
    have hidx_eq := hiso_unique j' hm' hp'.1 (3 * j + 1) (by omega) hp'.2.symm
    have hj_eq : j' = j := by omega
    rw [hj_eq] at hj'_eq
    dsimp only [σ]; rw [hj'_eq]

end Cslib.Complexity.CircleOneTwoDomination
