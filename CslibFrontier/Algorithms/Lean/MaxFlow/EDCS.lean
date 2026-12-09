/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Edge-Degree Constrained Subgraphs (EDCS), Truncated Hopcroft–Karp, and Lazy Epoch Stability

Pure combinatorial theory of **Edge-Degree Constrained Subgraphs (EDCS)** in bipartite graphs
([BernsteinStein2015], Section 3, Definition 1 & Section 3.1, Theorem 3; [BernsteinStein2016];
[AssadiBernstein2019], Definition 1 & Section 3, Lemma 8), together with the `(K + 1) / K`
approximation guarantee of `K`-phase truncated Hopcroft–Karp augmentation ([HopcroftKarp1973]) and
lazy periodic epoch approximation stability under edge insertions and deletions ([GuptaPeng2013],
Section 3.2, Lemma 3.1).

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.EDCS.degLeft`, `degRight`, `edgeSet`, `IsSubgraph`, `IsEDCS`:
  bipartite degree, edge-set, subgraph, and `(beta, betaLo)`-EDCS predicates.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.extremalSubgraph`, `extremalGraph`: explicit 3-block
  `3k × 3k` bipartite family witnessing tightness of the `3/2` EDCS matching ratio.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_matching_approx`: pure-`ℕ` Cauchy–Schwarz + König
  ([Koenig1931]) proof that `2 * betaLo * |M_G| ≤ (2 * beta + betaLo) * |M_H|` for every
  `(beta, betaLo)`-EDCS `H` of `G` with `betaLo ≤ beta`.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_extremal_three_half_tight`: exact `3/2` sharpness
  witness (`μ(G) = 3k`, `μ(H) = 2k`).
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.card_edgeSet_le_beta_mul_maxMatching`, `edcs_card_le`:
  König sparsity bounds `|E(H)| ≤ beta * |M_H|` and `|E(H)| ≤ beta * |M_G|`.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.truncated_hk_approx`: `K`-phase Hopcroft–Karp produces a
  matching `M₀` satisfying `K * |M'| ≤ (K + 1) * |M₀|` for every matching `M'`.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.epoch_approx_preserved`: lazy epoch preservation of the
  matching approximation ratio across `d ≤ ⌊|M₀| / R⌋` updates (`R ≥ 2`).

## References

* [A. Bernstein and C. Stein, *Fully Dynamic Matching in Bipartite Graphs*][BernsteinStein2015]
* [A. Bernstein and C. Stein, *Faster Fully Dynamic Matchings with Small Approximation
  Ratios*][BernsteinStein2016]
* [S. Assadi and A. Bernstein, *Towards a Unified Theory of Sparsification for Matching
  Problems*][AssadiBernstein2019]
* [M. Gupta and R. Peng, *Fully Dynamic `(1 + ε)`-Approximate Matchings*][GuptaPeng2013]
* [J. E. Hopcroft and R. M. Karp, *An `n^{5/2}` Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [D. König, *Gráfok és mátrixok*][Koenig1931]
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow.EDCS

open Cslib.Algorithms.Lean.MaxFlow

/-! ## Pure Combinatorial EDCS Theory -/

section Combinatorial

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Left-vertex degree of `u` in the bipartite graph `H`. -/
@[expose] def degLeft (H : L × R → Bool) (u : L) : ℕ :=
  (Finset.univ.filter fun v : R => H (u, v) = true).card

/-- Right-vertex degree of `v` in the bipartite graph `H`. -/
@[expose] def degRight (H : L × R → Bool) (v : R) : ℕ :=
  (Finset.univ.filter fun u : L => H (u, v) = true).card

/-- Finset of edges present in the bipartite graph `G`. -/
@[expose] def edgeSet (G : L × R → Bool) : Finset (L × R) :=
  Finset.univ.filter fun e => G e = true

/-- `H` is a subgraph of `G`. -/
@[expose] def IsSubgraph (H G : L × R → Bool) : Prop :=
  ∀ e, H e = true → G e = true

/-- `H` is a `(beta, betaLo)`-Edge-Degree Constrained Subgraph (EDCS) of `G`
([BernsteinStein2015], Definition 1; [AssadiBernstein2019], Definition 1). -/
structure IsEDCS (G H : L × R → Bool) (beta betaLo : ℕ) : Prop where
  /-- Every edge of `H` belongs to `G`. -/
  sub : IsSubgraph H G
  /-- Property (P1): every edge in `H` has degree sum at most `beta`. -/
  upper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta
  /-- Property (P2): every edge in `G \ H` has degree sum at least `betaLo`. -/
  lower : ∀ u v, G (u, v) = true → H (u, v) = false → betaLo ≤ degLeft H u + degRight H v

private theorem nat_sq_sum_le_card_mul_sum_sq {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  zify
  simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := fun x => (f x : ℤ))

omit [Fintype L] [Fintype R] in
private theorem card_filter_mem_le_of_injOn {α β : Type*} [DecidableEq β]
    {M : Finset α} {f : α → β} {S : Finset β}
    (hinj : Set.InjOn f (M : Set α)) :
    (M.filter fun e => f e ∈ S).card ≤ S.card := by
  have hinj' : Set.InjOn f ((M.filter fun e => f e ∈ S) : Set α) :=
    hinj.mono fun _ h => (Finset.mem_filter.mp h).1
  rw [← Finset.card_image_of_injOn hinj']
  exact Finset.card_le_card fun x hx => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp he).2

private theorem card_filter_swap (p : L × R → Prop) [DecidablePred p] :
    (Finset.univ.filter fun e : R × L => p e.swap).card =
      (Finset.univ.filter fun e : L × R => p e).card :=
  Finset.card_bij (fun e _ => e.swap)
    (fun _ h => by simpa using h)
    (fun _ _ _ _ h => Prod.swap_injective h)
    (fun e h => ⟨e.swap, by simpa using h, Prod.swap_swap e⟩)

private theorem card_edgeSet_filter_fst [DecidableEq L]
    (H : L × R → Bool) (S : Finset L) :
    ((edgeSet H).filter fun e => e.fst ∈ S).card = ∑ u ∈ S, degLeft H u := by
  have hfib : ((edgeSet H).filter fun e => e.fst ∈ S).card =
      ∑ u ∈ S, (((edgeSet H).filter fun e => e.fst ∈ S).filter fun e => e.fst = u).card :=
    Finset.card_eq_sum_card_fiberwise fun e he => (Finset.mem_filter.mp he).2
  rw [hfib]
  refine Finset.sum_congr rfl fun u hu => ?_
  refine Finset.card_bij (fun e _ => e.snd) ?_ ?_ ?_
  · intro ⟨u', v⟩ he
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨⟨hH, _⟩, rfl⟩
    exact hH
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
    simp only [Finset.mem_filter] at h₁ h₂
    cases h₁.2; cases h₂.2; cases hv; rfl
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨(u, v), by simp [edgeSet, hv, hu], rfl⟩

private theorem card_edgeSet_filter_snd [DecidableEq R]
    (H : L × R → Bool) (S : Finset R) :
    ((edgeSet H).filter fun e => e.snd ∈ S).card = ∑ v ∈ S, degRight H v := by
  have hdeg : ∀ v : R, degRight H v = degLeft (fun p : R × L => H p.swap) v := fun _ => rfl
  simp only [hdeg]
  rw [← card_edgeSet_filter_fst (fun p : R × L => H p.swap) S]
  simp only [edgeSet, Finset.filter_filter]
  exact (card_filter_swap (fun e : L × R => H e = true ∧ e.snd ∈ S)).symm

private theorem sum_degLeft_sq_add_cross_sq_le [DecidableEq L] [DecidableEq R]
    {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    (ZL : Finset L) (CR : Finset R)
    (hEL_to_CR : ∀ e ∈ (edgeSet H).filter (fun e => e.fst ∈ ZL), e.snd ∈ CR) :
    let EL := (edgeSet H).filter fun e => e.fst ∈ ZL
    ∑ u ∈ ZL, (degLeft H u) ^ 2 +
      ∑ v ∈ CR, ((EL.filter fun e => e.snd = v).card) ^ 2 ≤ EL.card * beta := by
  intro EL
  have hdCR_le : ∀ v, (EL.filter fun e => e.snd = v).card ≤ degRight H v := fun v => by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ⟨u, v'⟩ he
      simp only [EL, edgeSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hH, _⟩, rfl⟩
      exact hH
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      cases h₁.2; cases h₂.2; cases hu; rfl
  have h1 : ∑ e ∈ EL, (degLeft H e.fst + degRight H e.snd) ≤ EL.card * beta := by
    calc ∑ e ∈ EL, (degLeft H e.fst + degRight H e.snd)
        ≤ ∑ _e ∈ EL, beta := Finset.sum_le_sum fun ⟨u, v⟩ he =>
            hupper u v (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      _ = EL.card * beta := by rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_add_distrib] at h1
  have hfL : ∑ e ∈ EL, degLeft H e.fst = ∑ u ∈ ZL, (degLeft H u) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun e he =>
      (Finset.mem_filter.mp he).2)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun e he => congrArg (degLeft H) (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, sq]
    congr 1
    have hfib : (EL.filter fun e => e.fst = u) =
        (edgeSet H).filter fun e => e.fst ∈ ({u} : Finset L) := by
      ext e
      simp only [EL, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hE, _⟩, heq⟩ => ⟨hE, heq⟩, fun ⟨hE, heq⟩ => ⟨⟨hE, heq ▸ hu⟩, heq⟩⟩
    rw [hfib, card_edgeSet_filter_fst, Finset.sum_singleton]
  have hfR : ∑ v ∈ CR, ((EL.filter fun e => e.snd = v).card) ^ 2 ≤
      ∑ e ∈ EL, degRight H e.snd := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) hEL_to_CR]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_congr rfl fun e he => congrArg (degRight H) (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, sq]
    exact Nat.mul_le_mul_left _ (hdCR_le v)
  omega

private theorem sum_degRight_sq_add_cross_sq_le [DecidableEq L] [DecidableEq R]
    {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    (ZR : Finset R) (CL : Finset L)
    (hER_to_CL : ∀ e ∈ (edgeSet H).filter (fun e => e.snd ∈ ZR), e.fst ∈ CL) :
    let ER := (edgeSet H).filter fun e => e.snd ∈ ZR
    ∑ v ∈ ZR, (degRight H v) ^ 2 +
      ∑ u ∈ CL, ((ER.filter fun e => e.fst = u).card) ^ 2 ≤ ER.card * beta := by
  intro ER
  let H' : R × L → Bool := fun p => H p.swap
  have hupper' : ∀ v u, H' (v, u) = true → degLeft H' v + degRight H' u ≤ beta :=
    fun v u h => Nat.add_comm _ _ ▸ hupper u v h
  let ER' := (edgeSet H').filter fun e => e.fst ∈ ZR
  have hmap : ∀ e ∈ ER', e.snd ∈ CL := fun ⟨v, u⟩ he =>
    hER_to_CL (u, v) (by simpa [ER', H', edgeSet] using he)
  have h := sum_degLeft_sq_add_cross_sq_le hupper' ZR CL hmap
  dsimp only at h
  have hcard_eq : ER'.card = ER.card := by
    simp only [ER', ER, H', edgeSet, Finset.filter_filter]
    exact card_filter_swap fun e : L × R => H e = true ∧ e.snd ∈ ZR
  have hfib_eq : ∀ u : L, (ER'.filter fun e => e.snd = u).card =
      (ER.filter fun e => e.fst = u).card := fun u => by
    simp only [ER', ER, H', edgeSet, Finset.filter_filter]
    exact card_filter_swap fun e : L × R => (H e = true ∧ e.snd ∈ ZR) ∧ e.fst = u
  have hdeg : ∀ v : R, degLeft H' v = degRight H v := fun _ => rfl
  change ∑ v ∈ ZR, (degLeft H' v) ^ 2 +
      ∑ u ∈ CL, ((ER'.filter fun e => e.snd = u).card) ^ 2 ≤ ER'.card * beta at h
  simpa only [hdeg, hcard_eq, hfib_eq] using h

omit [Fintype L] [Fintype R] in
private theorem card_matching_filter_cover [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching G M) (C : VertexCover L R) :
    M.card ≤ (M.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right).card + C.size := by
  have hpart : M.card =
      (M.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right).card +
      (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hhit : (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)).card ≤ C.size := by
    have hsub : (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)) ⊆
        (M.filter fun e => e.fst ∈ C.left) ∪ (M.filter fun e => e.snd ∈ C.right) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_union] at he ⊢
      by_cases hl : e.fst ∈ C.left
      · exact Or.inl ⟨he.1, hl⟩
      · exact Or.inr ⟨he.1, by tauto⟩
    have hL : (M.filter fun e => e.fst ∈ C.left).card ≤ C.left.card :=
      card_filter_mem_le_of_injOn hM.injOn_fst
    have hR : (M.filter fun e => e.snd ∈ C.right).card ≤ C.right.card :=
      card_filter_mem_le_of_injOn hM.injOn_snd
    calc (M.filter fun e => ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)).card
        ≤ ((M.filter fun e => e.fst ∈ C.left) ∪ (M.filter fun e => e.snd ∈ C.right)).card :=
          Finset.card_le_card hsub
      _ ≤ (M.filter fun e => e.fst ∈ C.left).card + (M.filter fun e => e.snd ∈ C.right).card :=
          Finset.card_union_le _ _
      _ ≤ C.left.card + C.right.card := Nat.add_le_add hL hR
  omega

/-- Pure-`ℕ` EDCS matching approximation theorem via König's theorem ([Koenig1931]) and
Cauchy–Schwarz ([BernsteinStein2015], Theorem 3; [AssadiBernstein2019], Lemma 8): every
`(beta, betaLo)`-EDCS `H` of `G` with `betaLo ≤ beta` satisfies
`2 * betaLo * |M_G| ≤ (2 * beta + betaLo) * |M_H|`. -/
theorem edcs_matching_approx {G H : L × R → Bool} {beta betaLo : ℕ}
    (hEDCS : IsEDCS G H beta betaLo) (hbeta : betaLo ≤ beta)
    {M_H M_G : Finset (L × R)}
    (hMH : IsMaxMatching H M_H)
    (hMG : IsMatching G M_G) :
    2 * betaLo * M_G.card ≤ (2 * beta + betaLo) * M_H.card := by
  classical
  obtain ⟨M₀, C, hM₀, hCmin, hKonig⟩ := exists_maxMatching_eq_minVertexCover H
  have hCeq : C.size = M_H.card := by
    have h1 := hM₀.2 M_H hMH.1
    have h2 := hMH.2 M₀ hM₀.1
    omega
  let M_out := M_G.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right
  have hMG_le : M_G.card ≤ M_out.card + C.size := card_matching_filter_cover hMG C
  by_cases hk0 : M_out.card = 0
  · rw [hk0, Nat.zero_add, hCeq] at hMG_le
    nlinarith
  have hk_pos : 0 < M_out.card := Nat.pos_of_ne_zero hk0
  have hMout_notH : ∀ e ∈ M_out, H e = false := fun ⟨u, v⟩ he => by
    have ⟨_, huC, hvC⟩ := Finset.mem_filter.mp he
    exact Bool.eq_false_iff.mpr fun hHuv => (hCmin.1 u v hHuv).elim huC hvC
  have hMout_injL : Set.InjOn Prod.fst (M_out : Set (L × R)) :=
    hMG.injOn_fst.mono fun _ h => (Finset.mem_filter.mp h).1
  have hMout_injR : Set.InjOn Prod.snd (M_out : Set (L × R)) :=
    hMG.injOn_snd.mono fun _ h => (Finset.mem_filter.mp h).1
  let ZL := M_out.image Prod.fst
  let ZR := M_out.image Prod.snd
  have hZL_card : ZL.card = M_out.card := Finset.card_image_of_injOn hMout_injL
  have hZR_card : ZR.card = M_out.card := Finset.card_image_of_injOn hMout_injR
  let EL := (edgeSet H).filter fun e => e.fst ∈ ZL
  let ER := (edgeSet H).filter fun e => e.snd ∈ ZR
  have hEL_card : EL.card = ∑ u ∈ ZL, degLeft H u := card_edgeSet_filter_fst H ZL
  have hER_card : ER.card = ∑ v ∈ ZR, degRight H v := card_edgeSet_filter_snd H ZR
  let m := EL.card + ER.card
  have hm_ge : M_out.card * betaLo ≤ m := by
    have hsum_lo : ∑ e ∈ M_out, betaLo ≤ ∑ e ∈ M_out, (degLeft H e.fst + degRight H e.snd) :=
      Finset.sum_le_sum fun ⟨u, v⟩ he =>
        hEDCS.lower u v (hMG.1 (u, v) (Finset.mem_filter.mp he).1) (hMout_notH (u, v) he)
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.sum_image (f := degLeft H) (g := Prod.fst) (fun _ h₁ _ h₂ eq => hMout_injL h₁ h₂ eq),
      ← Finset.sum_image (f := degRight H) (g := Prod.snd)
        (fun _ h₁ _ h₂ eq => hMout_injR h₁ h₂ eq)]
      at hsum_lo
    dsimp only [m, ZL, ZR] at hEL_card hER_card ⊢
    omega
  by_cases hm0 : m = 0
  · have : betaLo = 0 := (Nat.mul_eq_zero.mp (Nat.le_zero.mp (hm0 ▸ hm_ge))).resolve_left hk0
    simp [this]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hEL_to_CR : ∀ e ∈ EL, e.snd ∈ C.right := fun ⟨u, v⟩ he => by
    simp only [EL, edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he.2
    exact (hCmin.1 _ v he.1).resolve_left (Finset.mem_filter.mp he').2.1
  have hER_to_CL : ∀ e ∈ ER, e.fst ∈ C.left := fun ⟨u, v⟩ he => by
    simp only [ER, edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he.2
    exact (hCmin.1 u _ he.1).resolve_right (Finset.mem_filter.mp he').2.2
  let dCR : R → ℕ := fun v => (EL.filter fun e => e.snd = v).card
  let dCL : L → ℕ := fun u => (ER.filter fun e => e.fst = u).card
  have hsum_dCR : ∑ v ∈ C.right, dCR v = EL.card :=
    (Finset.card_eq_sum_card_fiberwise hEL_to_CR).symm
  have hsum_dCL : ∑ u ∈ C.left, dCL u = ER.card :=
    (Finset.card_eq_sum_card_fiberwise hER_to_CL).symm
  have hP1_EL := sum_degLeft_sq_add_cross_sq_le hEDCS.upper ZL C.right hEL_to_CR
  have hP1_ER := sum_degRight_sq_add_cross_sq_le hEDCS.upper ZR C.left hER_to_CL
  set A := ∑ u ∈ ZL, (degLeft H u) ^ 2 + ∑ v ∈ ZR, (degRight H v) ^ 2
  set B := ∑ u ∈ C.left, (dCL u) ^ 2 + ∑ v ∈ C.right, (dCR v) ^ 2
  have hCS_Z : m ^ 2 ≤ (2 * M_out.card) * A := by
    simpa only [Finset.card_disjSum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
      hZL_card, hZR_card, ← two_mul, ← hEL_card, ← hER_card, m, A] using
      nat_sq_sum_le_card_mul_sum_sq (ZL.disjSum ZR) (Sum.elim (degLeft H) (degRight H))
  have hCS_C : m ^ 2 ≤ C.size * B := by
    simpa only [Finset.card_disjSum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
      hsum_dCL, hsum_dCR, Nat.add_comm ER.card EL.card, VertexCover.size, m, B] using
      nat_sq_sum_le_card_mul_sum_sq (C.left.disjSum C.right) (Sum.elim dCL dCR)
  have hAB : A + B ≤ m * beta := by
    have : EL.card * beta + ER.card * beta = m * beta := (Nat.add_mul EL.card ER.card beta).symm
    dsimp only [A, B, dCL, dCR, EL, ER] at hP1_EL hP1_ER this ⊢
    omega
  have hcancel_m : (C.size + 2 * M_out.card) * m ≤ 2 * M_out.card * C.size * beta := by
    apply Nat.le_of_mul_le_mul_right _ hm_pos
    have h1 := Nat.mul_le_mul_left C.size hCS_Z
    have h2 := Nat.mul_le_mul_left (2 * M_out.card) hCS_C
    have h3 := Nat.mul_le_mul_left (2 * M_out.card * C.size) hAB
    nlinarith
  have hcancel_k : (C.size + 2 * M_out.card) * betaLo ≤ 2 * C.size * beta := by
    apply Nat.le_of_mul_le_mul_right _ hk_pos
    have hplug := (Nat.mul_le_mul_left (C.size + 2 * M_out.card) hm_ge).trans hcancel_m
    nlinarith
  rw [← hCeq]
  nlinarith

omit [Fintype L] [Fintype R] in
private theorem sum_le_mul_card_of_le {α : Type*} (S : Finset α) (f : α → ℕ) {beta : ℕ}
    (hf : ∀ x, f x ≤ beta) : ∑ x ∈ S, f x ≤ beta * S.card :=
  (Finset.sum_le_sum fun x _ => hf x).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- König sparsity bound: any subgraph `H` satisfying (P1) with upper bound `beta` has at most
`beta * |M_H|` edges. -/
theorem card_edgeSet_le_beta_mul_maxMatching {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    {M_H : Finset (L × R)} (hMH : IsMaxMatching H M_H) :
    (edgeSet H).card ≤ beta * M_H.card := by
  classical
  obtain ⟨M₀, C, hM₀, hCmin, hKonig⟩ := exists_maxMatching_eq_minVertexCover H
  have hCeq : C.size = M_H.card := by
    have h1 := hM₀.2 M_H hMH.1
    have h2 := hMH.2 M₀ hM₀.1
    omega
  have hdegL : ∀ u : L, degLeft H u ≤ beta := fun u => by
    by_cases h0 : degLeft H u = 0
    · omega
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have := hupper u v (Finset.mem_filter.mp hv).2
      omega
  have hdegR : ∀ v : R, degRight H v ≤ beta := fun v => by
    by_cases h0 : degRight H v = 0
    · omega
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have := hupper u v (Finset.mem_filter.mp hu).2
      omega
  have hsub : edgeSet H ⊆
      ((edgeSet H).filter fun e => e.fst ∈ C.left) ∪
      ((edgeSet H).filter fun e => e.snd ∈ C.right) := by
    intro ⟨u, v⟩ he
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    rcases hCmin.1 u v he with hu | hv
    · exact Or.inl ⟨he, hu⟩
    · exact Or.inr ⟨he, hv⟩
  have hL : ((edgeSet H).filter fun e => e.fst ∈ C.left).card ≤ beta * C.left.card :=
    (card_edgeSet_filter_fst H C.left).symm ▸ sum_le_mul_card_of_le C.left (degLeft H) hdegL
  have hR : ((edgeSet H).filter fun e => e.snd ∈ C.right).card ≤ beta * C.right.card :=
    (card_edgeSet_filter_snd H C.right).symm ▸ sum_le_mul_card_of_le C.right (degRight H) hdegR
  calc (edgeSet H).card
      ≤ (((edgeSet H).filter fun e => e.fst ∈ C.left) ∪
          ((edgeSet H).filter fun e => e.snd ∈ C.right)).card := Finset.card_le_card hsub
    _ ≤ ((edgeSet H).filter fun e => e.fst ∈ C.left).card +
        ((edgeSet H).filter fun e => e.snd ∈ C.right).card := Finset.card_union_le _ _
    _ ≤ beta * C.left.card + beta * C.right.card := Nat.add_le_add hL hR
    _ = beta * C.size := by unfold VertexCover.size; rw [Nat.mul_add]
    _ = beta * M_H.card := by rw [hCeq]

/-- EDCS sparsity bound: any `(beta, betaLo)`-EDCS `H` of `G` has at most `beta * |M_G|`
edges. -/
theorem edcs_card_le {G H : L × R → Bool} {beta betaLo : ℕ}
    (hEDCS : IsEDCS G H beta betaLo) {M_G : Finset (L × R)} (hMG : IsMaxMatching G M_G) :
    (edgeSet H).card ≤ beta * M_G.card := by
  obtain ⟨M_H, _, hMH, _, _⟩ := exists_maxMatching_eq_minVertexCover H
  have h1 := card_edgeSet_le_beta_mul_maxMatching hEDCS.upper hMH
  have hMH_in_G : IsMatching G M_H := ⟨fun e he => hEDCS.sub e (hMH.1.1 e he), hMH.1.2⟩
  have hle : M_H.card ≤ M_G.card := hMG.2 M_H hMH_in_G
  exact h1.trans (Nat.mul_le_mul_left beta hle)

end Combinatorial

/-! ## Explicit `3/2` Sharpness Witness (`G_ext(k, k)`) -/

/-- Explicit 3-block extremal EDCS subgraph `H_ext(k)` on `Fin (3 * k) × Fin (3 * k)`:
`L = A₁ ⊔ X ⊔ A₃`, `R = B₁ ⊔ Y ⊔ B₃` with complete bipartite cores `X × B₁` and `A₁ × Y`,
and matchings `A₁ ↔ B₃` and `A₃ ↔ B₁`. -/
@[expose] def extremalSubgraph (k : ℕ) : Fin (3 * k) × Fin (3 * k) → Bool := fun p =>
  let u := p.fst.val
  let v := p.snd.val
  decide (
    (k ≤ u ∧ u < 2 * k ∧ v < k) ∨
    (u < k ∧ k ≤ v ∧ v < 2 * k) ∨
    (u < k ∧ v = 2 * k + u) ∨
    (v < k ∧ u = 2 * k + v))

/-- Explicit 3-block extremal bipartite graph `G_ext(k)` adding the matching `X ↔ Y` to
`extremalSubgraph k`. -/
@[expose] def extremalGraph (k : ℕ) : Fin (3 * k) × Fin (3 * k) → Bool := fun p =>
  let u := p.fst.val
  let v := p.snd.val
  extremalSubgraph k p || decide (k ≤ u ∧ u < 2 * k ∧ v = u)

private theorem card_fin_interval {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b).card = b - a := by
  have hcard : (Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b).card =
      (Finset.range (b - a)).card := by
    refine Finset.card_bij (fun v _ => v.val - a) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_range.mpr (by omega)
    · intro v₁ h₁ v₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Fin.ext (by omega)
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      refine ⟨⟨a + i, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  simpa only [Finset.card_range] using hcard

private theorem degLeft_extremalSubgraph (k : ℕ) (u : Fin (3 * k)) :
    degLeft (extremalSubgraph k) u =
      if u.val < k then k + 1 else if u.val < 2 * k then k else 1 := by
  have hu := u.isLt
  unfold degLeft
  split_ifs with h1 h2
  · have hset : (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        insert ⟨2 * k + u.val, by omega⟩
          (Finset.univ.filter fun v : Fin (3 * k) => k ≤ v.val ∧ v.val < 2 * k) := by
      ext v
      simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro (⟨_, _, _⟩ | ⟨_, hlo, hhi⟩ | ⟨_, hv⟩ | ⟨_, _⟩)
        · omega
        · exact Or.inr ⟨hlo, hhi⟩
        · exact Or.inl hv
        · omega
      · rintro (hv | ⟨hlo, hhi⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, hv⟩))
        · exact Or.inr (Or.inl ⟨h1, hlo, hhi⟩)
    have hnotMem : (⟨2 * k + u.val, by omega⟩ : Fin (3 * k)) ∉
        Finset.univ.filter (fun v : Fin (3 * k) => k ≤ v.val ∧ v.val < 2 * k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset, Finset.card_insert_of_notMem hnotMem,
      card_fin_interval (n := 3 * k) (a := k) (b := 2 * k) (by omega) (by omega)]
    omega
  · have hset : (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        Finset.univ.filter fun v : Fin (3 * k) => 0 ≤ v.val ∧ v.val < k := by
      ext v
      simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      omega
    rw [hset, card_fin_interval (n := 3 * k) (a := 0) (b := k) (by omega) (by omega)]
    omega
  · have hset : (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        {⟨u.val - 2 * k, by omega⟩} := by
      ext v
      simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.card_singleton]

private theorem extremalSubgraph_symm (k : ℕ) (u v : Fin (3 * k)) :
    extremalSubgraph k (u, v) = extremalSubgraph k (v, u) := by
  simp only [extremalSubgraph, decide_eq_decide]
  tauto

private theorem degRight_extremalSubgraph (k : ℕ) (v : Fin (3 * k)) :
    degRight (extremalSubgraph k) v =
      if v.val < k then k + 1 else if v.val < 2 * k then k else 1 := by
  have hsymm : degRight (extremalSubgraph k) v = degLeft (extremalSubgraph k) v := by
    unfold degRight degLeft
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extremalSubgraph_symm]
  rw [hsymm]
  exact degLeft_extremalSubgraph k v

/-- Exact `3/2` sharpness witness for EDCS matching approximation: for every `k : ℕ`,
`extremalSubgraph k` is a `(2 * k + 1, 2 * k)`-EDCS of `extremalGraph k` with maximum matching
sizes `μ(G) = 3 * k` and `μ(H) = 2 * k`. -/
theorem edcs_extremal_three_half_tight (k : ℕ) :
    IsEDCS (extremalGraph k) (extremalSubgraph k) (2 * k + 1) (2 * k) ∧
    (∃ M_G, IsMaxMatching (extremalGraph k) M_G ∧ M_G.card = 3 * k) ∧
    (∃ M_H, IsMaxMatching (extremalSubgraph k) M_H ∧ M_H.card = 2 * k) := by
  let partner : Fin (3 * k) → Fin (3 * k) := fun u =>
    if h1 : u.val < k then ⟨2 * k + u.val, by omega⟩
    else if h2 : u.val < 2 * k then u
    else ⟨u.val - 2 * k, by omega⟩
  have hpart_inj : Function.Injective partner := fun u₁ u₂ heq => by
    dsimp only [partner] at heq
    split_ifs at heq <;> simp only [Fin.ext_iff] at heq <;> exact Fin.ext (by omega)
  have hmk_match : ∀ {G : Fin (3 * k) × Fin (3 * k) → Bool} (S : Finset (Fin (3 * k))),
      (∀ u ∈ S, G (u, partner u) = true) →
      IsMatching G (S.image fun u => (u, partner u)) ∧
        (S.image fun u => (u, partner u)).card = S.card := fun S hG => by
    refine ⟨⟨fun e he => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he; exact hG u hu,
      fun _ _ _ h₁ h₂ => by
        obtain ⟨_, _, he₁⟩ := Finset.mem_image.mp h₁
        obtain ⟨_, _, he₂⟩ := Finset.mem_image.mp h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he₂
        rfl,
      fun _ _ _ h₁ h₂ => by
        obtain ⟨_, _, he₁⟩ := Finset.mem_image.mp h₁
        obtain ⟨_, _, he₂⟩ := Finset.mem_image.mp h₂
        obtain ⟨rfl, hv₁⟩ := Prod.mk.inj he₁
        obtain ⟨rfl, hv₂⟩ := Prod.mk.inj he₂
        exact hpart_inj (hv₁.trans hv₂.symm)⟩,
      Finset.card_image_of_injective S fun _ _ h => (Prod.mk.inj h).1⟩
  refine ⟨⟨fun e he => by simp [extremalGraph, he], fun u v hH => by
      rw [degLeft_extremalSubgraph, degRight_extremalSubgraph]
      simp only [extremalSubgraph, decide_eq_true_eq] at hH
      split_ifs <;> omega,
    fun u v hG hH => by
      rw [degLeft_extremalSubgraph, degRight_extremalSubgraph]
      simp only [extremalGraph, hH, Bool.false_or, decide_eq_true_eq] at hG
      split_ifs <;> omega⟩, ?_, ?_⟩
  · obtain ⟨hMG, hcard⟩ := hmk_match (G := extremalGraph k) Finset.univ fun u _ => by
      dsimp only [extremalGraph, extremalSubgraph, partner]
      split_ifs <;> simp <;> omega
    have hcard' : (Finset.univ.image fun u => (u, partner u)).card = 3 * k := by simpa using hcard
    exact ⟨_, ⟨hMG, fun M' hM' => by rw [hcard']; simpa using hM'.card_le_card_left⟩, hcard'⟩
  · let S : Finset (Fin (3 * k)) := Finset.univ.filter fun u => u.val < k ∨ 2 * k ≤ u.val
    obtain ⟨hMH, hcard⟩ := hmk_match (G := extremalSubgraph k) S fun u hu => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      dsimp only [extremalSubgraph, partner]
      split_ifs <;> simp <;> omega
    have hlt : (Finset.univ.filter fun u : Fin (3 * k) => u.val < k).card = k := by
      simpa using card_fin_interval (n := 3 * k) (a := 0) (b := k) (by omega) (by omega)
    have hge : (Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val).card = k := by
      have h := card_fin_interval (n := 3 * k) (a := 2 * k) (b := 3 * k) (by omega) (by omega)
      have heq : (Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val) =
          Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val ∧ u.val < 3 * k := by ext u; simp
      rw [heq, h]
      omega
    have hScard : S.card = 2 * k := by
      have hun : S = (Finset.univ.filter fun u : Fin (3 * k) => u.val < k) ∪
          (Finset.univ.filter fun u : Fin (3 * k) => 2 * k ≤ u.val) := by ext u; simp [S]
      rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega),
        hlt, hge]
      omega
    let C : VertexCover (Fin (3 * k)) (Fin (3 * k)) :=
      ⟨Finset.univ.filter fun u => u.val < k, Finset.univ.filter fun v => v.val < k⟩
    have hCcov : IsVertexCover (extremalSubgraph k) C := fun u v hH => by
      simp only [extremalSubgraph, decide_eq_true_eq] at hH
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact ⟨_, ⟨hMH, fun M' hM' => by
      rw [hcard, hScard, show 2 * k = C.size by simp only [VertexCover.size, C, hlt]; omega]
      exact card_le_size_of_matching_vertexCover hM' hCcov⟩, hcard.trans hScard⟩

/-! ## Truncated `K`-Phase Hopcroft–Karp and Lazy Epoch Preservation -/

private theorem hkLoop_truncated_approx {m r : ℕ} {G : Fin m × Fin r → Bool}
    {adj : Fin m → List (Fin r)} (hadj : BipAdjValid G adj) :
    ∀ (fuel t : ℕ) (mate : Vector (Option (Fin m)) r),
      IsMatching G (mateMatching mate) →
      NoShortAug G (mateMatching mate) t →
      let res := hkLoop G adj fuel t mate
      IsMatching G (mateMatching res.mate) ∧
        ∀ M' : Finset (Fin m × Fin r), IsMatching G M' →
          (t + fuel) * M'.card ≤ (t + fuel + 1) * (mateMatching res.mate).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro t mate hM hno
    dsimp only [hkLoop]
    refine ⟨hM, fun M' hM' => ?_⟩
    simpa only [Nat.add_zero] using card_mul_le_of_noShortAug hM hM' hno
  | succ fuel ih =>
    intro t mate hM hno
    dsimp only [hkLoop]
    set b := hkBfs G adj mate with hb_def
    have hb_spec := hkBfs_spec hadj (mate := mate)
    rw [← hb_def] at hb_spec
    by_cases hf : b.found = true
    · rw [ite_eq_left hf]
      obtain ⟨v, hv_alt, hv_free⟩ := hb_spec.found_true hf
      have ht_le : t ≤ b.k := by
        by_contra hlt
        exact hv_free (hno b.k (by omega) hv_alt)
      obtain ⟨N, hN, hmate_aug⟩ := hkPhase_spec hadj hM hb_spec.exact
      have hM' : IsMatching G (mateMatching (hkPhase G adj mate b.dist b.k)) :=
        hmate_aug ▸ hN.isMatching_augment hM
      have hno' : NoShortAug G (mateMatching (hkPhase G adj mate b.dist b.k)) (t + 1) := by
        have hno_bk := hN.noShortAug_augment hb_spec.noShort
        rw [← hmate_aug] at hno_bk
        exact hno_bk.mono (by omega)
      have hrec := ih (t + 1) (hkPhase G adj mate b.dist b.k) hM' hno'
      refine ⟨hrec.1, fun M' hM'' => ?_⟩
      have hring : t + (fuel + 1) = (t + 1) + fuel := by omega
      simpa only [hring] using hrec.2 M' hM''
    · have hf_false : b.found = false := Bool.eq_false_iff.mpr hf
      rw [ite_eq_right hf]
      have hbf := hb_spec.found_false hf_false
      have hmax : IsMaxMatching G (mateMatching mate) :=
        (isMaxMatching_isMinVertexCover_of_stable hM hbf.1 hbf.2.1).1
      refine ⟨hM, fun M' hM' => ?_⟩
      have hle : M'.card ≤ (mateMatching mate).card := hmax.2 M' hM'
      nlinarith

/-- Running at most `K` phases of Hopcroft–Karp ([HopcroftKarp1973]) from the empty matching
produces a matching `M₀` satisfying `K * |M'| ≤ (K + 1) * |M₀|` for every matching `M'` of `G`. -/
theorem truncated_hk_approx {m r : ℕ} {G : Fin m × Fin r → Bool}
    {adj : Fin m → List (Fin r)} (hadj : BipAdjValid G adj) (K : ℕ) :
    let res := hkLoop G adj K 0 (Vector.replicate r none)
    IsMatching G (mateMatching res.mate) ∧
      ∀ M' : Finset (Fin m × Fin r), IsMatching G M' →
        K * M'.card ≤ (K + 1) * (mateMatching res.mate).card := by
  have hM0 : IsMatching G (mateMatching (Vector.replicate r (none : Option (Fin m)))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; simp [mateMatching] at he
    · intro u v₁ v₂ h₁; simp [mateMatching] at h₁
    · intro u₁ u₂ v h₁; simp [mateMatching] at h₁
  have hno0 : NoShortAug G (mateMatching (Vector.replicate r (none : Option (Fin m)))) 0 :=
    fun j hj => absurd hj (Nat.not_lt_zero j)
  simpa only [Nat.zero_add] using hkLoop_truncated_approx hadj K 0 _ hM0 hno0

/-- Given a matching `M'` of `G_curr`, there is a matching `M_old` of `G₀` satisfying
`|M'| ≤ |M_old| + |E(G_curr) \ E(G₀)|`. -/
theorem exists_matching_split_old {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G₀ G_curr : L × R → Bool} {M' : Finset (L × R)}
    (hM' : IsMatching G_curr M') :
    ∃ M_old : Finset (L × R), IsMatching G₀ M_old ∧
      M'.card ≤ M_old.card + (edgeSet G_curr \ edgeSet G₀).card := by
  refine ⟨M' ∩ edgeSet G₀,
    ⟨fun e he => (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2,
     fun u v₁ v₂ h₁ h₂ => hM'.2.1 u v₁ v₂ (Finset.mem_inter.mp h₁).1 (Finset.mem_inter.mp h₂).1,
     fun u₁ u₂ v h₁ h₂ =>
       hM'.2.2 u₁ u₂ v (Finset.mem_inter.mp h₁).1 (Finset.mem_inter.mp h₂).1⟩, ?_⟩
  have hsub : M' ⊆ edgeSet G_curr := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'.1 e he⟩
  finset_card

/-- Lazy epoch preservation lemma ([GuptaPeng2013], Section 3.2, Lemma 3.1): if `M₀` satisfies
`A * |M'| ≤ B * |M₀|` for all matchings `M'` of `G₀`, and at most `d ≤ |M₀| / R` (`R ≥ 2`) edge
updates occur so `|M₀| ≤ |M_curr| + d` and `|E(G_curr) \ E(G₀)| ≤ d`, then every matching `M'` of
`G_curr` satisfies `A * (R - 1) * |M'| ≤ (R * B + A) * |M_curr|`. -/
theorem epoch_approx_preserved {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G₀ G_curr : L × R → Bool} {M₀ M_curr : Finset (L × R)} {A B epochR d : ℕ}
    (hR : 2 ≤ epochR)
    (hd_le : d * epochR ≤ M₀.card)
    (hM_loss : M₀.card ≤ M_curr.card + d)
    (hG_add : (edgeSet G_curr \ edgeSet G₀).card ≤ d)
    (hEpoch0 : ∀ M' : Finset (L × R), IsMatching G₀ M' → A * M'.card ≤ B * M₀.card)
    {M' : Finset (L × R)} (hM' : IsMatching G_curr M') :
    A * (epochR - 1) * M'.card ≤ (epochR * B + A) * M_curr.card := by
  obtain ⟨M'_old, hM'_old, hsplit⟩ := exists_matching_split_old (G₀ := G₀) hM'
  have hM'_le : M'.card ≤ M'_old.card + d := hsplit.trans (Nat.add_le_add_left hG_add _)
  have hA_old : A * M'_old.card ≤ B * M₀.card := hEpoch0 M'_old hM'_old
  have hM0_curr : (epochR - 1) * M₀.card ≤ epochR * M_curr.card := by
    have h1 : epochR * M₀.card ≤ epochR * M_curr.card + epochR * d := by nlinarith
    have h2 : (epochR - 1) * M₀.card + M₀.card = epochR * M₀.card := by
      cases epochR with
      | zero => omega
      | succ r => simp [Nat.succ_mul]
    nlinarith
  have hRpos : 0 < epochR := by omega
  apply Nat.le_of_mul_le_mul_left _ hRpos
  have hstep1 : epochR * (A * (epochR - 1) * M'.card) ≤
      epochR * (epochR - 1) * (A * M'_old.card) + A * (epochR - 1) * (d * epochR) := by
    have : A * (epochR - 1) * M'.card ≤ A * (epochR - 1) * (M'_old.card + d) :=
      Nat.mul_le_mul_left _ hM'_le
    have : epochR * (A * (epochR - 1) * M'.card) ≤
        epochR * (A * (epochR - 1) * (M'_old.card + d)) :=
      Nat.mul_le_mul_left _ this
    nlinarith
  have hstep2 : epochR * (epochR - 1) * (A * M'_old.card) + A * (epochR - 1) * (d * epochR) ≤
      (epochR * B + A) * ((epochR - 1) * M₀.card) := by
    have h1 : epochR * (epochR - 1) * (A * M'_old.card) ≤
        epochR * (epochR - 1) * (B * M₀.card) := Nat.mul_le_mul_left _ hA_old
    have h2 : A * (epochR - 1) * (d * epochR) ≤ A * (epochR - 1) * M₀.card :=
      Nat.mul_le_mul_left _ hd_le
    nlinarith
  have hstep3 : (epochR * B + A) * ((epochR - 1) * M₀.card) ≤
      epochR * ((epochR * B + A) * M_curr.card) := by
    have := Nat.mul_le_mul_left (epochR * B + A) hM0_curr
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

end Cslib.Algorithms.Lean.MaxFlow.EDCS

end
