/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.MatchingCore

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma

/-!
# Edmonds–Gallai Matching Decomposition Theorem

Zero-`Real` formalization of the Gallai–Edmonds matching structure theorem
(`edmonds_gallai_decomposition`), following Schrijver's stability-lemma proof ([Schrijver2003],
Vol. A, §24.4b).

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.edmonds_gallai_decomposition`: characterizes the
  canonical partition `(gallaiD G, gallaiA G, gallaiC G)`, proves every component of `G[D]` is
  factor-critical and odd, describes the exact structure of every maximum edge matching across
  `D`, `A`, and `C`, and establishes the Tutte–Berge barrier identity
  `2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card =`
  `Fintype.card V + (gallaiA G).card`.

## Implementation notes

The proof proceeds by induction on `(gallaiA G).card`:
* **Base case (`edmonds_gallai_base`, `gallaiA G = ∅`):** strong induction on BFS distance in
  `iterInducedNbh` paired with `symmDiff_component_flip` shows no maximum matching misses two
  distinct vertices of the same component `K` of `G[D]`, yielding factor-criticality, oddness of
  each `K`, and `2 * ν(G) + |comp(D)| = |V|`.
* **Stability step (`schrijver_stability`, `edmonds_gallai_ind_step`):** deleting any vertex
  `a ∈ gallaiA G` reduces `maxMatchingSize` by `1` while preserving `gallaiD` verbatim, so
  `|gallaiA|` drops by `1` and components of `G[D]` lift isomorphically (`isFactorCritical_of_iso`).
* **Maximum-matching structure:** zero-slack counting across `D`, `A`, and `C` forces every vertex
  of `C` to match within `C`, every vertex of `A` to match into a distinct component of `G[D]`, and
  every component `K` of `G[D]` to carry `(K.card - 1) / 2` internal matching edges.

## References

* T. Gallai, *Kritische Graphen II*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **8** (1963),
  373–395; *Maximale Systeme unabhängiger Kanten*, ibid. **9** (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. **17** (1965), 449–467.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §24.4b (pp. 423–425).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

private lemma inducedCompFinsets_biUnion {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (inducedCompFinsets G S).biUnion id = S := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨K, hK, hvK⟩
    exact (mem_inducedCompFinsets_props G S hK).subset hvK
  · intro hvS
    exact ⟨iterInducedNbh G S S.card {v}, Finset.mem_image.mpr ⟨v, hvS, rfl⟩,
      subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)⟩

private lemma exists_unique_comp_of_mem {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∃ K ∈ inducedCompFinsets G S, v ∈ K :=
  ⟨iterInducedNbh G S S.card {v}, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
    subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)⟩

section EdmondsGallai

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma isEdgeMatching_insert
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

private lemma disjoint_matchedFinset_of_disjoint
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M₁ M₂ : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (h1 : M₁ ⊆ M) (h2 : M₂ ⊆ M) (hdisj : Disjoint M₁ M₂) :
    Disjoint (matchedFinset M₁) (matchedFinset M₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨e₁, he₁, hve₁⟩ := (Finset.mem_filter.mp hv1).right
  obtain ⟨e₂, he₂, hve₂⟩ := (Finset.mem_filter.mp hv2).right
  have hne : e₁ ≠ e₂ := fun heq => Finset.disjoint_left.mp hdisj he₁ (heq ▸ he₂)
  exact hM.right e₁ (h1 he₁) e₂ (h2 he₂) hne v ⟨hve₁, hve₂⟩

private lemma card_inter_matchedFinset_of_cross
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

private lemma sdiff_matchedFinset_eq_biUnion_gallaiD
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
  · rintro ⟨_, _, _, hvM⟩
    exact hvM

/-- Base case of Edmonds–Gallai when `gallaiA G = ∅`: every component of `G[D]` is factor-critical
and odd, and `2 * ν(G) + |comp(D)| = |V|`. -/
private lemma edmonds_gallai_base
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : gallaiA G = ∅) :
    (∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card) ∧
    (2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card = Fintype.card V) := by
  classical
  -- Phase 1: show no maximum matching `M` misses two distinct vertices of the same component `K`.
  have hmiss_le_one : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      ∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
        ∀ x ∈ K, ∀ z ∈ K, x ∉ matchedFinset M → z ∉ matchedFinset M → x = z := by
    intro K hK
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hKD := hKprops.subset
    -- Strong induction on BFS step count `d` with `z ∈ iterInducedNbh G K d {x}`.
    suffices hdist : ∀ d : ℕ, ∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
        ∀ x ∈ K, ∀ z ∈ K, x ∉ matchedFinset M → z ∉ matchedFinset M →
          z ∈ iterInducedNbh G K d {x} → x = z by
      intro M hM x hx z hz hxM hzM
      have hreach : (G.induce (K : Set V)).Reachable ⟨x, hx⟩ ⟨z, hz⟩ :=
        hKprops.connected.preconnected ⟨x, hx⟩ ⟨z, hz⟩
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
        have hstep_union : ∀ (k : ℕ) (A : Finset V),
            iterInducedNbh G K k A = A.biUnion fun w => iterInducedNbh G K k {w} := by
          intro k
          induction k with
          | zero =>
            intro A
            ext w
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
          rw [← hstep_union r]
          exact hmem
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
          obtain ⟨Q, hQ, hyQ⟩ :=
            exists_unique_comp_of_mem (symmDiffGraph M N) Finset.univ (Finset.mem_univ y)
          have hflip := symmDiff_component_flip G hM.left hN.left hQ
          set E_Q := edgesWithin (symmDiff M N) Q
          set M' := symmDiff M E_Q
          set N' := symmDiff N E_Q
          set D₁ := matchedOnlyIn M N Q
          set D₂ := matchedOnlyIn N M Q
          have hyD1 : y ∈ D₁ := Finset.mem_filter.mpr ⟨hyQ, hyM, hyN⟩
          have hD1_ge : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨y, hyD1⟩
          have hM'_le : M'.card ≤ maxMatchingSize G := matching_card_le_max G hflip.isMatching₁
          have hN'_le : N'.card ≤ maxMatchingSize G := matching_card_le_max G hflip.isMatching₂
          have hMeq : M.card = maxMatchingSize G := hM.right
          have hNeq : N.card = maxMatchingSize G := hN.right
          have hcardM' : 2 * M'.card + D₁.card = 2 * M.card + D₂.card := hflip.card_eq₁
          have hcardN' : 2 * N'.card + D₂.card = 2 * N.card + D₁.card := hflip.card_eq₂
          have hDle : D₁.card + D₂.card ≤ 2 := hflip.card_diff_le_two
          have hD1_eq : D₁.card = 1 := by omega
          have hD2_eq : D₂.card = 1 := by omega
          have hM'_max : IsMaxEdgeMatching G M' := ⟨hflip.isMatching₁, by omega⟩
          obtain ⟨t, htD2⟩ := Finset.card_pos.mp (by omega : 0 < D₂.card)
          have hD2_sing : D₂ = {t} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨htD2, fun w hw =>
              Finset.card_le_one.mp (le_of_eq hD2_eq) w hw t htD2⟩
          have hmiss_M' : ∀ v : V, v ∉ matchedFinset M → (v ∉ matchedFinset M' ↔ v ≠ t) := by
            intro v hvM
            rw [hflip.mem_matched₁ v]
            by_cases hvQ : v ∈ Q
            · simp only [hvQ, ite_true]
              constructor
              · intro hvN hvt
                subst hvt
                exact hvN (Finset.mem_filter.mp htD2).right.left
              · intro hne hvN
                have hvD2 : v ∈ D₂ := Finset.mem_filter.mpr ⟨hvQ, hvN, hvM⟩
                rw [hD2_sing, Finset.mem_singleton] at hvD2
                exact hne hvD2
            · simp only [hvQ, ite_false]
              refine ⟨fun _ hvt => hvQ (hvt ▸ (Finset.mem_filter.mp htD2).left), fun _ => hvM⟩
          have hy_miss_M' : y ∉ matchedFinset M' := by
            rw [hflip.mem_matched₁ y]
            simp only [hyQ, ite_true]
            exact hyN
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
  -- Phase 2: since `A(G) = ∅`, each component `K` of `G[D]` is isolated and factor-critical (odd).
  have hK_isolated :
      ∀ K ∈ inducedCompFinsets G (gallaiD G), ∀ u ∈ K, ∀ w : V, G.Adj u w → w ∈ K := by
    intro K hK u hu w hadj
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hwD : w ∈ gallaiD G := by
      by_contra hnotD
      have hwA : w ∈ gallaiA G := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnotD⟩, u, hKprops.subset hu, hadj.symm⟩
      rw [hA] at hwA
      exact Finset.notMem_empty _ hwA
    exact hKprops.closed u hu w hwD hadj
  have hFC : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card := by
    intro K hK
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hFC_K : @IsFactorCritical _ _ _ (G.induce (K : Set V))
        (fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))) := by
      refine ⟨⟨⟨hKprops.nonempty.choose, hKprops.nonempty.choose_spec⟩⟩, fun v => ?_⟩
      obtain ⟨M, hM, hvM⟩ := (mem_gallaiD_iff G v.val).mp (hKprops.subset v.property)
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
          · left
            exact Subtype.ext (Subtype.ext hx_eq)
          · right
            exact Subtype.ext (Subtype.ext hx_eq)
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
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKprops.nonempty
    exact ⟨M0.card, by omega⟩
  -- Phase 3: each odd component `K` has exactly one unmatched vertex in any maximum matching `M`.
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
        · rintro ⟨e, ⟨_, hall⟩, hwe⟩
          exact hall w hwe
        · intro hwK
          have hwM := h0 hwK
          rw [matchedFinset, Finset.mem_filter] at hwM
          obtain ⟨e, heM, hwe⟩ := hwM.right
          refine ⟨e, ⟨heM, fun z hze => ?_⟩, hwe⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hM.left.left heM)
            rcases Sym2.mem_iff.mp hwe with hw1 | hw1 <;> rcases Sym2.mem_iff.mp hze with hz1 | hz1
            · rw [hz1, ← hw1]
              exact hwK
            · rw [hz1]
              exact hK_isolated K hK a (hw1 ▸ hwK) b hab
            · rw [hz1]
              exact hK_isolated K hK b (hw1 ▸ hwK) a hab.symm
            · rw [hz1, ← hw1]
              exact hwK
      have hev := matchedFinset_card_eq_two_mul hMK_m
      rw [hcovK] at hev
      obtain ⟨q, hq⟩ := hodd
      omega
    omega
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
private lemma schrijver_stability
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (ha : a ∈ gallaiA G)
    (G' : SimpleGraph {v : V // v ∈ (Finset.univ.erase a : Finset V)})
    [DecidableRel G'.Adj] (hG' : G' = G.induce ((Finset.univ.erase a : Finset V) : Set V)) :
    maxMatchingSize G' + 1 = maxMatchingSize G ∧
    ∀ x : {v : V // v ∈ (Finset.univ.erase a : Finset V)}, x ∈ gallaiD G' ↔ x.val ∈ gallaiD G := by
  classical
  have hG'_adj : ∀ x y : {v : V // v ∈ (Finset.univ.erase a : Finset V)},
      G'.Adj x y ↔ G.Adj x.val y.val := by
    intro x y
    rw [hG']
    rfl
  have hanotD : a ∉ gallaiD G := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).left).right
  obtain ⟨d0, hd0D, had0⟩ := (Finset.mem_filter.mp ha).right
  let embEdge : Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  -- Phase 1: lift matchings from `G' = G - a` to `G` and restrict `a`-avoiding matchings back.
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
      · rintro ⟨e', he', rfl⟩
        exact he'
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
      by_contra hnot
      exact hanotD ((mem_gallaiD_iff G a).mpr ⟨M, hM, hnot⟩)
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
  -- Phase 2: prove `ν(G') + 1 = ν(G)` using `a ∉ D(G)`.
  have hnu : maxMatchingSize G' + 1 = maxMatchingSize G := by
    obtain ⟨M', hM'⟩ := exists_isMaxEdgeMatching G'
    have ⟨hMl, hMlcard, haMl, _⟩ := hlift_M M' hM'.left
    have hle : maxMatchingSize G' ≤ maxMatchingSize G := by
      rw [← hM'.right, ← hMlcard]
      exact matching_card_le_max G hMl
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
  -- Phase 3: show `x ∈ D(G') ↔ x.val ∈ D(G)` by flipping components of `symmDiff M1 M2`.
  refine ⟨hnu, fun x => ⟨fun hxD' => ?_, fun hxD => ?_⟩⟩
  · by_cases hxd : x.val = d0
    · exact hxd ▸ hd0D
    obtain ⟨M1', hM1', hxM1'⟩ := (mem_gallaiD_iff G' x).mp hxD'
    have ⟨hM1, hM1card, haM1, hcov1⟩ := hlift_M M1' hM1'.left
    set M1 := M1'.map embEdge
    have hM1_sz : M1.card = maxMatchingSize G - 1 := by
      rw [hM1card, hM1'.right]
      omega
    have hxM1 : x.val ∉ matchedFinset M1 := fun h => hxM1' ((hcov1 x).mp h)
    obtain ⟨M2, hM2, hd0M2⟩ := (mem_gallaiD_iff G d0).mp hd0D
    let H := symmDiffGraph M1 M2
    obtain ⟨P, hP, haP⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ a)
    have hflipP := symmDiff_component_flip G hM1 hM2.left hP
    let D1P := matchedOnlyIn M1 M2 P
    let D2P := matchedOnlyIn M2 M1 P
    have hother_le : ∀ Q ∈ inducedCompFinsets H Finset.univ, Q ≠ P →
        (matchedOnlyIn M2 M1 Q).card ≤ (matchedOnlyIn M1 M2 Q).card := by
      intro Q hQ hQne
      have ha_notQ : a ∉ Q := fun haQ =>
        Finset.disjoint_left.mp (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP hQne)
          haQ haP
      have hflipQ := symmDiff_component_flip G hM1 hM2.left hQ
      have ha_notM1Q : a ∉ matchedFinset (symmDiff M1 (edgesWithin (symmDiff M1 M2) Q)) := by
        rw [hflipQ.mem_matched₁ a]
        simp only [ha_notQ, ite_false]
        exact haM1
      obtain ⟨MQ', hMQ', hMQeq⟩ := hrestrict_M _ hflipQ.isMatching₁ ha_notM1Q
      have hMQle : MQ'.card ≤ maxMatchingSize G' := matching_card_le_max G' hMQ'
      have hcard_eq : MQ'.card = (symmDiff M1 (edgesWithin (symmDiff M1 M2) Q)).card := by
        rw [← Finset.card_map embEdge, hMQeq]
      have hcard1Q := hflipQ.card_eq₁
      omega
    have hall_le : ∀ Q ∈ inducedCompFinsets H Finset.univ,
        (matchedOnlyIn M1 M2 Q).card ≤ (matchedOnlyIn M2 M1 Q).card := by
      intro Q hQ
      have hflipQ := symmDiff_component_flip G hM1 hM2.left hQ
      have hle := matching_card_le_max G hflipQ.isMatching₂
      have hM2eq := hM2.right
      have hcard2Q := hflipQ.card_eq₂
      omega
    have hsum_diff : ∑ Q ∈ inducedCompFinsets H Finset.univ, (matchedOnlyIn M2 M1 Q).card =
        ∑ Q ∈ inducedCompFinsets H Finset.univ, (matchedOnlyIn M1 M2 Q).card + 2 := by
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
              rw [hU]
              exact Finset.mem_univ v
            obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.mp hvU
            exact ⟨Q, hQ, Finset.mem_filter.mpr ⟨hvQ, hv⟩⟩
          · rintro ⟨_, _, hv⟩
            exact (Finset.mem_filter.mp hv).right
        rw [hbiU, Finset.card_biUnion]
        intro Q₁ hQ₁ Q₂ hQ₂ hne
        exact Disjoint.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
          (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q₁ hQ₁ Q₂ hQ₂ hne)
      rw [hsum_filter, hsum_filter]
      have hc1 : (matchedFinset M1).card = 2 * M1.card := matchedFinset_card_eq_two_mul hM1
      have hc2 : (matchedFinset M2).card = 2 * maxMatchingSize G := by
        rw [matchedFinset_card_eq_two_mul hM2.left, hM2.right]
      finset_card [matchedFinset M1, matchedFinset M2]
    have hrest_eq : ∑ Q ∈ (inducedCompFinsets H Finset.univ).erase P, (matchedOnlyIn M2 M1 Q).card =
        ∑ Q ∈ (inducedCompFinsets H Finset.univ).erase P, (matchedOnlyIn M1 M2 Q).card := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.mem_erase] at hQ
      exact le_antisymm (hother_le Q hQ.right hQ.left) (hall_le Q hQ.right)
    have hDP_diff : D2P.card = D1P.card + 2 := by
      rw [← Finset.add_sum_erase _ _ hP, ← Finset.add_sum_erase _ _ hP, hrest_eq] at hsum_diff
      change D2P.card + _ = D1P.card + _ + 2 at hsum_diff
      omega
    have hDP_le' : D1P.card + D2P.card ≤ 2 := hflipP.card_diff_le_two
    have hD1P0 : D1P.card = 0 := by omega
    have hD2P2 : D2P.card = 2 := by omega
    by_cases hxP : x.val ∈ P
    · have hfinish : ∀ M0 : Finset (Sym2 V), IsEdgeMatching G M0 →
          M0.card = maxMatchingSize G - 1 →
          a ∉ matchedFinset M0 → d0 ∉ matchedFinset M0 → x.val ∉ matchedFinset M0 →
          x.val ∈ gallaiD G := by
        intro M0 hM0 hM0card ha0 hd0 hx0
        have ⟨hins, hnot_in⟩ := isEdgeMatching_insert hM0 had0 ha0 hd0
        refine (mem_gallaiD_iff G x.val).mpr ⟨insert s(a, d0) M0, ⟨hins, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hnot_in, hM0card]
          omega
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
        have hflipQ := symmDiff_component_flip G hM1 hM2.left hQ
        set M1Q := symmDiff M1 (edgesWithin (symmDiff M1 M2) Q)
        have hD1Q_eq_D2Q : (matchedOnlyIn M2 M1 Q).card = (matchedOnlyIn M1 M2 Q).card :=
          le_antisymm (hother_le Q hQ hQneP) (hall_le Q hQ)
        have hcard1Q : 2 * M1Q.card + (matchedOnlyIn M1 M2 Q).card =
            2 * M1.card + (matchedOnlyIn M2 M1 Q).card := hflipQ.card_eq₁
        have hM1Q_card : M1Q.card = maxMatchingSize G - 1 := by omega
        have hd0_not : d0 ∉ matchedFinset M1Q := by
          rw [hflipQ.mem_matched₁ d0]
          simp only [hd0Q, ite_true]
          exact hd0M2
        have ha_not : a ∉ matchedFinset M1Q := by
          rw [hflipQ.mem_matched₁ a]
          simp only [ha_notQ, ite_false]
          exact haM1
        have hx_not : x.val ∉ matchedFinset M1Q := by
          rw [hflipQ.mem_matched₁ x.val]
          simp only [hx_notQ, ite_false]
          exact hxM1
        exact hfinish M1Q hflipQ.isMatching₁ hM1Q_card ha_not hd0_not hx_not
      · exact hfinish M1 hM1 hM1_sz haM1 hd0M1 hxM1
    · set M1P := symmDiff M1 (edgesWithin (symmDiff M1 M2) P)
      have hcard1P' : 2 * M1P.card + D1P.card = 2 * M1.card + D2P.card := hflipP.card_eq₁
      refine (mem_gallaiD_iff G x.val).mpr ⟨M1P, ⟨hflipP.isMatching₁, by omega⟩, ?_⟩
      rw [hflipP.mem_matched₁ x.val]
      simp only [hxP, ite_false]
      exact hxM1
  · obtain ⟨M, hM, hxM⟩ := (mem_gallaiD_iff G x.val).mp hxD
    obtain ⟨ea, heaM, M', hM', hM'eq⟩ := hrestrict_max M hM
    have hM'card : M'.card = maxMatchingSize G' := by
      have h1 : (M'.map embEdge).card = M'.card := Finset.card_map embEdge
      rw [hM'eq, Finset.card_erase_of_mem heaM, hM.right] at h1
      omega
    refine (mem_gallaiD_iff G' x).mpr ⟨M', ⟨hM', hM'card⟩, fun hxM' => ?_⟩
    have hx_er : x.val ∈ matchedFinset (M.erase ea) := by
      rw [← hM'eq]
      exact (hlift_M M' hM').right.right.right x |>.mpr hxM'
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
    · rw [Finset.mem_map] at hed
      obtain ⟨e', he', rfl⟩ := hed
      induction e' using Sym2.ind with
      | _ x y =>
        have hxy : H₁.Adj x.val y.val := SimpleGraph.mem_edgeFinset.mp (hM₁.left.left he')
        exact SimpleGraph.mem_edgeFinset.mpr ((hadj x.val y.val).mp hxy)
    · rw [Finset.mem_map] at h1 h2
      obtain ⟨e₁', he₁', rfl⟩ := h1
      obtain ⟨e₂', he₂', rfl⟩ := h2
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
      H'.Adj x y ↔ H.Adj x.val y.val := by
    intro x y
    rw [hH']
    rfl
  -- Apply Schrijver's stability lemma and transport `A(H')` and `comp(D(H'))`.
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
      · intro x hx
        exact (hA_iff x).mp hx
      · intro x₁ _ x₂ _ h
        exact Subtype.ext h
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
          rw [Finset.mem_coe, ← hKeq]
          exact Finset.mem_image_of_mem Subtype.val z.property⟩
        invFun := fun u =>
          have huK' : u.val ∈ K'.image Subtype.val := by
            rw [hKeq]
            exact u.property
          have hu_ne : u.val ≠ a := by
            obtain ⟨z, _, hzEq⟩ := Finset.mem_image.mp huK'
            rw [← hzEq]
            exact (Finset.mem_erase.mp z.property).left
          let u' : {u : W // u ∈ (Finset.univ.erase a : Finset W)} :=
            ⟨u.val, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩⟩
          ⟨u', by
            obtain ⟨z, hzK', hzEq⟩ := Finset.mem_image.mp huK'
            have huz : u' = z := Subtype.ext hzEq.symm
            rw [huz]
            exact hzK'⟩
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
theorem edmonds_gallai_decomposition (G : SimpleGraph V) [DecidableRel G.Adj] :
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
  -- Phase 1: prove factor-criticality and the Tutte–Berge barrier identity by induction on `|A|`.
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
      refine ⟨hFC, ?_⟩
      rw [hk0, Nat.add_zero]
      exact hTB
    | succ k ih =>
      intro W _ _ H _ hk
      have hAne : (gallaiA H).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haA⟩ := hAne
      refine edmonds_gallai_ind_step H haA ?_
      intro W' _ _ G' _ hcard
      exact ih G' (by omega)
  have hpart := gallai_partition_props G
  have ⟨hFC, hTB⟩ := hAC (gallaiA G).card G rfl
  refine ⟨⟨hpart.disjoint_DA, hpart.disjoint_DC, hpart.disjoint_AC, hpart.union_eq_univ,
    hpart.no_edge_DC⟩, hFC, fun M hM => ?_, hTB⟩
  -- Phase 2: zero-slack counting across `C`, `A`, and the odd components of `G[D]`.
  classical
  have hdisjDA := hpart.disjoint_DA
  have hdisjDC := hpart.disjoint_DC
  have hdisjAC := hpart.disjoint_AC
  have huniv := hpart.union_eq_univ
  have hnoDC := hpart.no_edge_DC
  have hcov_notD : ∀ v : V, v ∉ gallaiD G → v ∈ matchedFinset M := by
    intro v hv
    by_contra hnot
    exact hv ((mem_gallaiD_iff G v).mpr ⟨M, hM, hnot⟩)
  let cK (K : Finset V) : ℕ := (M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d)).card
  let uK (K : Finset V) : ℕ := (K \ matchedFinset M).card
  let mK (K : Finset V) : ℕ := (M.filter fun e => ∀ v ∈ e, v ∈ K).card
  have hK_ident : ∀ K ∈ inducedCompFinsets G (gallaiD G), 2 * mK K + cK K + uK K = K.card := by
    intro K hK
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hKD := hKprops.subset
    have hKclosed := hKprops.closed
    let MK := M.filter fun e => ∀ v ∈ e, v ∈ K
    let AK := M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d)
    have hMK_m : IsEdgeMatching G MK := edgeMatching_subset hM.left (Finset.filter_subset ..)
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
            have hpartner : ∃ w : V, s(x, y) = s(v, w) ∧ G.Adj v w := by
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨y, rfl, hxy⟩
              · exact ⟨x, Sym2.eq_swap, hxy.symm⟩
            obtain ⟨w, heq_e, hvw⟩ := hpartner
            by_cases hwD : w ∈ gallaiD G
            · have hwK : w ∈ K := hKclosed v hvK w hwD hvw
              left
              left
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, s(x, y),
                Finset.mem_filter.mpr ⟨heM, fun z hz => ?_⟩, hve⟩
              rw [heq_e] at hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
            · have hwA : w ∈ gallaiA G := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwD⟩, v, hKD hvK, hvw.symm⟩
              left
              right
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
      rw [Finset.disjoint_left]
      intro v h1 h2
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
    have hKAK_card : (K ∩ matchedFinset AK).card = cK K :=
      card_inter_matchedFinset_of_cross hM.left (Finset.filter_subset ..)
        (Disjoint.mono_left hKD hdisjDA) fun e he => by
          obtain ⟨a, haA, d, hdK, he_eq⟩ := (Finset.mem_filter.mp he).right
          exact ⟨d, hdK, a, haA, he_eq.trans Sym2.eq_swap⟩
    have hcard_K := congrArg Finset.card hK_part
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      matchedFinset_card_eq_two_mul hMK_m, hKAK_card] at hcard_K
    exact hcard_K.symm
  have hc_add_u_ge : ∀ K ∈ inducedCompFinsets G (gallaiD G), 1 ≤ cK K + uK K := by
    intro K hK
    have hid := hK_ident K hK
    obtain ⟨q, hq⟩ := (hFC K hK).right
    omega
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
        exact ⟨heM, a, haA, d, (mem_inducedCompFinsets_props G (gallaiD G) hK).subset hdK, rfl⟩
    rw [hbiU, Finset.card_biUnion]
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨a₁, ha₁, d₁, hd₁, rfl⟩ := h1.right
    obtain ⟨a₂, ha₂, d₂, hd₂, heq⟩ := h2.right
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne) hd₁ hd₂
    · exact Finset.disjoint_left.mp hdisjDA
        ((mem_inducedCompFinsets_props G (gallaiD G) hK₂).subset hd₂) ha₁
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
  -- Zero-slack squeeze forces `M_AA = ∅`, `M_AC = ∅`, and `cK K + uK K = 1` for every `K`.
  have hsum_ge : (inducedCompFinsets G (gallaiD G)).card ≤
      ∑ K ∈ inducedCompFinsets G (gallaiD G), (cK K + uK K) := by
    calc
      (inducedCompFinsets G (gallaiD G)).card
          = ∑ _K ∈ inducedCompFinsets G (gallaiD G), 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ K ∈ inducedCompFinsets G (gallaiD G), (cK K + uK K) :=
            Finset.sum_le_sum fun K hK => hc_add_u_ge K hK
  rw [Finset.sum_add_distrib, hsum_c] at hsum_ge
  have hMAA_zero : M_AA.card = 0 := by omega
  have hMAC_zero : M_AC.card = 0 := by omega
  have hnoAA : ∀ a₁ ∈ gallaiA G, ∀ a₂ ∈ gallaiA G, s(a₁, a₂) ∉ M := by
    intro a₁ ha₁ a₂ ha₂ hmem
    have hmem' : s(a₁, a₂) ∈ M_AA := Finset.mem_filter.mpr ⟨hmem, a₁, ha₁, a₂, ha₂, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨_, hmem'⟩
    omega
  have hnoAC : ∀ a ∈ gallaiA G, ∀ c ∈ gallaiC G, s(a, c) ∉ M := by
    intro a haA c hcC hmem
    have hmem' : s(a, c) ∈ M_AC := Finset.mem_filter.mpr ⟨hmem, a, haA, c, hcC, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨_, hmem'⟩
    omega
  have hcu_eq_one : ∀ K ∈ inducedCompFinsets G (gallaiD G), cK K + uK K = 1 := by
    intro K hK
    have hsum_eq : ∑ K' ∈ inducedCompFinsets G (gallaiD G), (cK K' + uK K') =
        (inducedCompFinsets G (gallaiD G)).card := by
      rw [Finset.sum_add_distrib, hsum_c]
      omega
    by_contra hne
    have hge1 := hc_add_u_ge K hK
    have hge2 : 2 ≤ cK K + uK K := by omega
    have hrest : (inducedCompFinsets G (gallaiD G)).card - 1 ≤
        ∑ K' ∈ (inducedCompFinsets G (gallaiD G)).erase K, (cK K' + uK K') := by
      calc
        (inducedCompFinsets G (gallaiD G)).card - 1
            = ((inducedCompFinsets G (gallaiD G)).erase K).card :=
              (Finset.card_erase_of_mem hK).symm
        _ = ∑ _K' ∈ (inducedCompFinsets G (gallaiD G)).erase K, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K' ∈ (inducedCompFinsets G (gallaiD G)).erase K, (cK K' + uK K') :=
              Finset.sum_le_sum fun K' hK' => hc_add_u_ge K' (Finset.mem_of_mem_erase hK')
    rw [← Finset.add_sum_erase _ _ hK] at hsum_eq
    have hpos := Finset.card_pos.mpr ⟨K, hK⟩
    omega
  -- Phase 3: read off the matching constraints on `C`, `A`, and every component `K` of `G[D]`.
  refine ⟨?_, hnoAA, hnoAC, ?_, ?_⟩
  · intro c hcC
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
  · intro a haA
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
  · intro K hK
    have h1 := hcu_eq_one K hK
    have hid := hK_ident K hK
    dsimp only [cK, mK] at h1 hid
    exact ⟨by omega, by omega⟩

end EdmondsGallai

end Cslib.Combinatorics.HamiltonianAndGallai
