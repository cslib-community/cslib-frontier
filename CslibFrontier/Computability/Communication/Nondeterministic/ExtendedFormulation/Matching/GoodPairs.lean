/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Nondeterministic.ExtendedFormulation.Matching.Sampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Good and small pairs and the `O(1 / k^2)` overlap bound

This module provides matching-specific intermediate definitions and bounds for the exponential
extension-complexity lower bound on the matching polytope: the classification of pairs `(T, H)`
into good, small, and bad pairs, an exclusive-probability averaging bound, a combinatorial overlap
argument, and good-pair and small-pair expectation bounds. These intermediate results follow the
arguments in T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM
64(6):1-19 (2017), `arXiv:1311.2369v4`, Sections 3.3-3.4 (pp. 11-14) and Section 3.6 (p. 16)
(cited here as source passages for the arguments).

Three domain and scope differences relative to the source passages are recorded explicitly:

* **Predicate domain:** in Rothvoss v4 (pp. 11-12, 16), the good/small/bad definitions are stated
  for bipartite triples (`H ⊆ C × D` with `|H| = 3`), whereas `IsMGood`, `IsUGood`, `IsGood`,
  `IsSmall`, `IsUBad`, `IsMBad`, and `IsBad` accept arbitrary edge finsets
  `H : Finset (CompleteEdge (Fin P.n))`.
* **Exclusive-probability bound:** the source argument in Rothvoss v4 (Section 3.3, Lemma 8, p. 12)
  treats bipartite matchings of size three (`|H| = 3`), whereas `IsMGood.pMEx_bounds` holds for
  every admissible odd size `ℓ` (`Odd ℓ` and `H ∈ bipartiteMatchings T.C T.D ℓ`).
* **Indicator split before `(*)`:** on p. 12 of Rothvoss v4, the star `(*)` labels the subsequent
  numerical bound (which incorporates the good-pair, small-pair, and bad-pair terms), whereas
  `mu_three_le_good_add_small_add_bad` proves the preceding indicator inequality splitting
  `mu P 3 R` into the good-pair, small-pair, and bad-pair expectation terms.

## Main definitions

* `cdMatchings`, `cdMatchingsEx`: all `k`-matchings inside `E(C ∪ D)` (perfect matchings of
  `C ∪ D`), and those whose `C × D` intersection equals a prescribed edge finset `H`.
* `IsMGood`, `IsUGood`, `IsGood`: matching-good, cut-good, and good predicates on arbitrary edge
  finsets `H : Finset (CompleteEdge (Fin P.n))`, following the bipartite-triple definitions in
  Rothvoss v4 (Section 3.3, Definitions 1-2, pp. 11-12).
* `IsSmall`, `IsUBad`, `IsMBad`, `IsBad`: small, `U`-bad, `M`-bad, and bad predicates on arbitrary
  edge finsets `H : Finset (CompleteEdge (Fin P.n))`, following the bipartite-triple definitions in
  Rothvoss v4 (Section 3.3, p. 12, and Section 3.6, p. 16).

## Main results

* `pMEx_eq_avg_cdMatchingsEx`, `IsMGood.pMEx_bounds`: averaging `p_{M, T}(F)` over
  `F ∈ cdMatchingsEx T H` gives the intermediate bound
  `(1 / (1 + ε)) * p_{M, T}(H) ≤ p_{M, T}^{ex}(H) ≤ (1 + ε) * p_{M, T}(H)` for every admissible odd
  size `ℓ` (following the size-three argument in Rothvoss v4, Section 3.3, Lemma 8, p. 12).
* `mu_three_le_good_add_small_add_bad`, `small_pair_expectation_le`: the indicator inequality
  splitting `μ_3(R)` into good, small, and bad expectation terms (the step preceding the starred
  numerical bound `(*)` in Rothvoss v4, Section 3.3, p. 12) and the `2 ^ (-δ * m)` small-pair
  expectation bound (p. 12).
* `two_le_card_inter_of_pUEx_pos_of_isMGood`, `good_prob_le`: any two good `3`-submatchings
  `H, H' ⊆ F` of a `k`-matching `F ⊆ C × D` overlap in at least two edges when `μ_1(R) = 0`,
  yielding the intermediate fraction bound `Pr_{H ~ (F choose 3)}[IsGood R ε T H] ≤ 100 / k^2`
  (following the counting argument in Rothvoss v4, Section 3.4, Lemma 9, p. 13).
* `avgBipartiteMatching_eq_avg_powersetCard`, `good_pair_expectation_le`: double-counting
  averaging over `ℓ`-submatchings of `k`-matchings and the intermediate good-pair expectation
  bound `E_T[E_{|H|=3}[1_GOOD * pMEx * pUEx]] ≤ (200 / k^2) * μ_k(R)` for `ε ≤ 1 / 8` (following
  the averaging argument in Rothvoss v4, Section 3.4, Eq. (3), pp. 13-14).

## References

* T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
  (2017), `arXiv:1311.2369v4`, Sections 3.3-3.4 (pp. 11-14) and Section 3.6 (p. 16) (source
  passages for the arguments).
* Builds on `Sampling.lean`, `Partition.lean`, and `Polytope.lean` in this directory
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching

section CDMatchings

variable {P : RothvossParams}

open scoped Classical in
/-- All `P.k`-matchings inside `E(T.C ∪ T.D)`, i.e., perfect matchings of `T.C ∪ T.D`. -/
noncomputable def cdMatchings (T : RothvossPartition P) :
    Finset (Finset (CompleteEdge (Fin P.n))) :=
  ((internalEdges (T.C ∪ T.D)).powersetCard P.k).filter IsMatching

open scoped Classical in
/-- All `P.k`-matchings `F ⊆ E(T.C ∪ T.D)` whose `C × D` intersection is exactly `H`. -/
noncomputable def cdMatchingsEx (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Finset (Finset (CompleteEdge (Fin P.n))) :=
  (cdMatchings T).filter fun F => F ∩ bipartiteEdges T.C T.D = H

/-- Membership characterization for `cdMatchings T`. -/
@[simp, scoped grind =]
theorem mem_cdMatchings_iff {T : RothvossPartition P} {F : Finset (CompleteEdge (Fin P.n))} :
    F ∈ cdMatchings T ↔ IsMatching F ∧ F ⊆ internalEdges (T.C ∪ T.D) ∧ F.card = P.k := by
  classical simp [cdMatchings, Finset.mem_powersetCard, and_comm]

/-- Membership characterization for `cdMatchingsEx T H`. -/
@[simp, scoped grind =]
theorem mem_cdMatchingsEx_iff {T : RothvossPartition P}
    {H F : Finset (CompleteEdge (Fin P.n))} :
    F ∈ cdMatchingsEx T H ↔ F ∈ cdMatchings T ∧ F ∩ bipartiteEdges T.C T.D = H := by
  classical simp [cdMatchingsEx]

private theorem bipartiteMatchings_subset_cdMatchings (T : RothvossPartition P) :
    bipartiteMatchings T.C T.D P.k ⊆ cdMatchings T := fun _ hF => by
  obtain ⟨hFm, hFbip, hFc⟩ := mem_bipartiteMatchings_iff.1 hF
  exact mem_cdMatchings_iff.2
    ⟨hFm, hFbip.trans (bipartiteEdges_subset_internalEdges_union T.C T.D), hFc⟩

private theorem incidentVertices_eq_C_union_D_of_mem_cdMatchings {T : RothvossPartition P}
    {F : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ cdMatchings T) :
    incidentVertices F = T.C ∪ T.D := by
  obtain ⟨hFm, hFsub, hFc⟩ := mem_cdMatchings_iff.1 hF
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
    exact mem_internalEdges_iff.1 (hFsub he) v hve
  · rw [Finset.card_union_of_disjoint T.hCD_disj, T.hC_card, T.hD_card,
      hFm.card_incidentVertices, hFc]
    omega

/-- For `M ∈ MallRespect T`, its restriction to `E(T.C ∪ T.D)` lies in `cdMatchings T`. -/
theorem inter_internalEdges_CD_mem_cdMatchings {T : RothvossPartition P}
    {M : Finset (CompleteEdge (Fin P.n))} (hM : M ∈ MallRespect T) :
    M ∩ internalEdges (T.C ∪ T.D) ∈ cdMatchings T := by
  obtain ⟨hMpm, hMedges⟩ := mem_mallRespect_iff.1 hM
  have hsub_m : IsMatching (M ∩ internalEdges (T.C ∪ T.D)) :=
    hMpm.isMatching.subset Finset.inter_subset_left
  have hV : incidentVertices (M ∩ internalEdges (T.C ∪ T.D)) = T.C ∪ T.D := by
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
      exact mem_internalEdges_iff.1 (Finset.mem_inter.1 he).2 v hve
    · obtain ⟨e, heM, hve⟩ := (isPerfectMatching_iff.1 hMpm).2 v
      refine mem_incidentVertices_iff.2 ⟨e, Finset.mem_inter.2 ⟨heM, ?_⟩, hve⟩
      rcases T.mem_edges_iff.1 (hMedges heM) with ⟨i, hi⟩ | hCD | ⟨i, hi⟩
      · exfalso
        have hvA : v ∈ T.A i := mem_internalEdges_iff.1 hi v hve
        rcases Finset.mem_union.1 hv with hvC | hvD
        · exact Finset.disjoint_left.1 (T.hAC_disj i) hvA hvC
        · exact Finset.disjoint_left.1 (T.hAD_disj i) hvA hvD
      · exact hCD
      · exfalso
        have hvB : v ∈ T.B i := mem_internalEdges_iff.1 hi v hve
        rcases Finset.mem_union.1 hv with hvC | hvD
        · exact Finset.disjoint_left.1 (T.hBC_disj i) hvB hvC
        · exact Finset.disjoint_left.1 (T.hBD_disj i) hvB hvD
  have hcard : (M ∩ internalEdges (T.C ∪ T.D)).card = P.k := by
    have h1 := hsub_m.card_incidentVertices
    rw [hV, Finset.card_union_of_disjoint T.hCD_disj, T.hC_card, T.hD_card] at h1
    omega
  exact mem_cdMatchings_iff.2 ⟨hsub_m, Finset.inter_subset_right, hcard⟩

/-- For `F ∈ cdMatchings T`, `M ∈ mallExt T F` iff `M ∈ MallRespect T` and
`M ∩ E(T.C ∪ T.D) = F`. -/
theorem mem_mallExt_iff_inter_internalEdges_CD {T : RothvossPartition P}
    {F M : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ cdMatchings T) :
    M ∈ mallExt T F ↔ M ∈ MallRespect T ∧ M ∩ internalEdges (T.C ∪ T.D) = F := by
  rw [mem_mallExt_iff]
  refine and_congr_right fun hM => ⟨fun hFM => ?_, fun h => h ▸ Finset.inter_subset_left⟩
  have hMF := inter_internalEdges_CD_mem_cdMatchings hM
  exact (Finset.eq_of_subset_of_card_le
    (Finset.subset_inter hFM (mem_cdMatchings_iff.1 hF).2.1)
    (by rw [(mem_cdMatchings_iff.1 hMF).2.2, (mem_cdMatchings_iff.1 hF).2.2])).symm

private theorem swapCD_mem_mallExt {T : RothvossPartition P}
    {F₁ F₂ M : Finset (CompleteEdge (Fin P.n))}
    (hF₁ : F₁ ∈ cdMatchings T) (hF₂ : F₂ ∈ cdMatchings T) (hM : M ∈ mallExt T F₁) :
    (M \ F₁) ∪ F₂ ∈ mallExt T F₂ := by
  obtain ⟨hMR, hMCD⟩ := (mem_mallExt_iff_inter_internalEdges_CD hF₁).1 hM
  obtain ⟨hMpm, hMedges⟩ := mem_mallRespect_iff.1 hMR
  obtain ⟨hF₂m, hF₂sub, _⟩ := mem_cdMatchings_iff.1 hF₂
  have hVF₂ := incidentVertices_eq_C_union_D_of_mem_cdMatchings hF₂
  have hrem_notin : ∀ e ∈ M \ F₁, e ∉ internalEdges (T.C ∪ T.D) := fun e he hCD =>
    (Finset.mem_sdiff.1 he).2 (hMCD ▸ Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 he).1, hCD⟩)
  have hdisj : Disjoint (incidentVertices (M \ F₁)) (incidentVertices F₂) :=
    Finset.disjoint_left.2 fun v hv₁ hv₂ => by
      obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv₁
      have hvCD : v ∈ T.C ∪ T.D := hVF₂ ▸ hv₂
      rcases T.mem_edges_iff.1 (hMedges (Finset.mem_sdiff.1 he).1) with ⟨i, hi⟩ | hCD | ⟨i, hi⟩
      · have hvA : v ∈ T.A i := mem_internalEdges_iff.1 hi v hve
        exact (Finset.mem_union.1 hvCD).elim
          (Finset.disjoint_left.1 (T.hAC_disj i) hvA) (Finset.disjoint_left.1 (T.hAD_disj i) hvA)
      · exact hrem_notin e he hCD
      · have hvB : v ∈ T.B i := mem_internalEdges_iff.1 hi v hve
        exact (Finset.mem_union.1 hvCD).elim
          (Finset.disjoint_left.1 (T.hBC_disj i) hvB) (Finset.disjoint_left.1 (T.hBD_disj i) hvB)
  refine mem_mallExt_iff.2 ⟨mem_mallRespect_iff.2 ⟨isPerfectMatching_iff.2
    ⟨(hMpm.isMatching.subset Finset.sdiff_subset).union hF₂m hdisj, fun v => ?_⟩, ?_⟩,
    Finset.subset_union_right⟩
  · by_cases hv : v ∈ T.C ∪ T.D
    · obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 (hVF₂.symm ▸ hv)
      exact ⟨e, Finset.mem_union_right _ he, hve⟩
    · obtain ⟨e, heM, hve⟩ := (isPerfectMatching_iff.1 hMpm).2 v
      refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨heM, fun heF₁ => ?_⟩), hve⟩
      exact hv (mem_internalEdges_iff.1 ((mem_cdMatchings_iff.1 hF₁).2.1 heF₁) v hve)
  · intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · exact hMedges (Finset.mem_sdiff.1 h1).1
    · exact T.mem_edges_iff.2 (.inr (.inl (hF₂sub h2)))

private theorem swapCD_inv {T : RothvossPartition P} {F₁ F₂ M : Finset (CompleteEdge (Fin P.n))}
    (hF₁ : F₁ ∈ cdMatchings T) (hF₂ : F₂ ∈ cdMatchings T) (hM : M ∈ mallExt T F₁) :
    (((M \ F₁) ∪ F₂) \ F₂) ∪ F₁ = M := by
  have hdisj : Disjoint (M \ F₁) F₂ := Finset.disjoint_left.2 fun e he he₂ => by
    have hMCD := ((mem_mallExt_iff_inter_internalEdges_CD hF₁).1 hM).2
    exact (Finset.mem_sdiff.1 he).2
      (hMCD ▸ Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 he).1, (mem_cdMatchings_iff.1 hF₂).2.1 he₂⟩)
  rw [Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset (mem_mallExt_iff.1 hM).2]

/-- Every `F ∈ cdMatchings T` has the same number of extensions in `MallRespect T`. -/
theorem card_mallExt_const_of_mem_cdMatchings {T : RothvossPartition P}
    {F₁ F₂ : Finset (CompleteEdge (Fin P.n))}
    (hF₁ : F₁ ∈ cdMatchings T) (hF₂ : F₂ ∈ cdMatchings T) :
    (mallExt T F₁).card = (mallExt T F₂).card :=
  Finset.card_bij (fun M _ => (M \ F₁) ∪ F₂) (fun _ hM => swapCD_mem_mallExt hF₁ hF₂ hM)
    (fun M₁ h₁ M₂ h₂ heq => by
      rw [← swapCD_inv hF₁ hF₂ h₁, ← swapCD_inv hF₁ hF₂ h₂, heq])
    (fun M' hM' => ⟨(M' \ F₂) ∪ F₁, swapCD_mem_mallExt hF₂ hF₁ hM', swapCD_inv hF₂ hF₁ hM'⟩)

/-- Every `F ∈ cdMatchings T` extends to at least one matching in `MallRespect T`. -/
theorem mallExt_nonempty_of_mem_cdMatchings {T : RothvossPartition P}
    {F : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ cdMatchings T) :
    (mallExt T F).Nonempty := by
  obtain ⟨F₀, hF₀⟩ := bipartiteMatchings_nonempty T.hCD_disj T.hC_card.ge T.hD_card.ge
  obtain ⟨M₀, hM₀⟩ := mallExtEx_nonempty P.hk_odd hF₀
  rw [mallExtEx_eq_mallExt_of_card_k hF₀] at hM₀
  exact ⟨(M₀ \ F₀) ∪ F, swapCD_mem_mallExt (bipartiteMatchings_subset_cdMatchings T hF₀) hF hM₀⟩

/-- For odd `ℓ` and `H ∈ bipartiteMatchings T.C T.D ℓ`, `cdMatchingsEx T H` is nonempty. -/
theorem cdMatchingsEx_nonempty {T : RothvossPartition P} {ℓ : ℕ} (hℓ_odd : Odd ℓ)
    {H : Finset (CompleteEdge (Fin P.n))} (hH : H ∈ bipartiteMatchings T.C T.D ℓ) :
    (cdMatchingsEx T H).Nonempty := by
  obtain ⟨M, hM⟩ := mallExtEx_nonempty hℓ_odd hH
  obtain ⟨hMR, hMbip⟩ := mem_mallExtEx_iff.1 hM
  refine ⟨M ∩ internalEdges (T.C ∪ T.D),
    mem_cdMatchingsEx_iff.2 ⟨inter_internalEdges_CD_mem_cdMatchings hMR, ?_⟩⟩
  rw [Finset.inter_assoc, Finset.inter_eq_right.2 (bipartiteEdges_subset_internalEdges_union _ _),
    hMbip]

private theorem mallExtEx_eq_biUnion_cdMatchingsEx (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) :
    mallExtEx T H = (cdMatchingsEx T H).biUnion (mallExt T) := by
  ext M
  simp only [mem_mallExtEx_iff, Finset.mem_biUnion, mem_cdMatchingsEx_iff]
  constructor
  · intro ⟨hMR, hMbip⟩
    refine ⟨M ∩ internalEdges (T.C ∪ T.D),
      ⟨inter_internalEdges_CD_mem_cdMatchings hMR, ?_⟩,
      mem_mallExt_iff.2 ⟨hMR, Finset.inter_subset_left⟩⟩
    rw [Finset.inter_assoc, Finset.inter_eq_right.2 (bipartiteEdges_subset_internalEdges_union _ _),
      hMbip]
  · intro ⟨F, ⟨hF, hFbip⟩, hMF⟩
    obtain ⟨hMR, hMCD⟩ := (mem_mallExt_iff_inter_internalEdges_CD hF).1 hMF
    refine ⟨hMR, ?_⟩
    rw [← hFbip, ← hMCD, Finset.inter_assoc,
      Finset.inter_eq_right.2 (bipartiteEdges_subset_internalEdges_union _ _)]

/-- Exclusive probability `pMEx R T H` equals the uniform average of `pM R T F` over all
`F ∈ cdMatchingsEx T H` for any edge finset `H : Finset (CompleteEdge (Fin P.n))`, following the
averaging step in Rothvoss v4 (Section 3.3, proof of Lemma 8, p. 12). -/
theorem pMEx_eq_avg_cdMatchingsEx (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) :
    pMEx R T H = (∑ F ∈ cdMatchingsEx T H, pM R T F) / ((cdMatchingsEx T H).card : ℝ) := by
  rcases (cdMatchingsEx T H).eq_empty_or_nonempty with hemp | ⟨F₀, hF₀⟩
  · rw [pMEx_eq, mallExtEx_eq_biUnion_cdMatchingsEx, hemp]
    simp
  have hF₀cd : F₀ ∈ cdMatchings T := (mem_cdMatchingsEx_iff.1 hF₀).1
  have hdisj : (cdMatchingsEx T H : Set (Finset (CompleteEdge (Fin P.n)))).PairwiseDisjoint
      (mallExt T) := fun F₁ h₁ F₂ h₂ hne =>
    Finset.disjoint_left.2 fun M hM₁ hM₂ => hne <|
      ((mem_mallExt_iff_inter_internalEdges_CD (mem_cdMatchingsEx_iff.1 h₁).1).1 hM₁).2.symm.trans
        ((mem_mallExt_iff_inter_internalEdges_CD (mem_cdMatchingsEx_iff.1 h₂).1).1 hM₂).2
  set c : ℝ := ((mallExt T F₀).card : ℝ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.2 (mallExt_nonempty_of_mem_cdMatchings hF₀cd).card_pos.ne'
  have hnum : (((mallExtEx T H).filter (· ∈ R.matchings)).card : ℝ) =
      c * ∑ F ∈ cdMatchingsEx T H, pM R T F := by
    rw [mallExtEx_eq_biUnion_cdMatchingsEx, Finset.filter_biUnion,
      Finset.card_biUnion (fun F₁ h₁ F₂ h₂ hne =>
        (hdisj h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFc : ((mallExt T F).card : ℝ) = c :=
      Nat.cast_inj.2 (card_mallExt_const_of_mem_cdMatchings (mem_cdMatchingsEx_iff.1 hF).1 hF₀cd)
    rw [pM_eq, hFc, mul_div_cancel₀ _ hc]
  have hden : ((mallExtEx T H).card : ℝ) = ((cdMatchingsEx T H).card : ℝ) * c := by
    rw [mallExtEx_eq_biUnion_cdMatchingsEx, Finset.card_biUnion hdisj]
    have hconst : ∀ F ∈ cdMatchingsEx T H, (mallExt T F).card = (mallExt T F₀).card := fun F hF =>
      card_mallExt_const_of_mem_cdMatchings (mem_cdMatchingsEx_iff.1 hF).1 hF₀cd
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
  rw [pMEx_eq, hnum, hden, mul_comm ((cdMatchingsEx T H).card : ℝ) c,
    mul_div_mul_left _ _ hc]

end CDMatchings

section GoodSmallBad

variable {P : RothvossParams}

/-- Matching-good predicate on a partition `T` and arbitrary edge finset
`H : Finset (CompleteEdge (Fin P.n))`: `0 < (1 / (1 + ε)) * pM R T H` and
`(1 / (1 + ε)) * pM R T H ≤ pM R T F ≤ (1 + ε) * pM R T H` for every `k`-matching
`F ∈ cdMatchings T` containing `H`. Follows the `M`-good definition in Rothvoss v4 (Section 3.3,
Definition 1, p. 11), whose source domain is bipartite triples `H ⊆ C × D` (`|H| = 3`). -/
def IsMGood (R : MatchingRectangle P) (ε : ℝ) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Prop :=
  0 < (1 / (1 + ε)) * pM R T H ∧
    ∀ F ∈ cdMatchings T, H ⊆ F →
      (1 / (1 + ε)) * pM R T H ≤ pM R T F ∧ pM R T F ≤ (1 + ε) * pM R T H

/-- Cut-good predicate on a partition `T` and arbitrary edge finset
`H : Finset (CompleteEdge (Fin P.n))`:
`0 < (1 / (1 + ε)) * pUEx R T (V(H) ∩ C) ≤ pUEx R T C ≤ (1 + ε) * pUEx R T (V(H) ∩ C)`.
Follows the `U`-good definition in Rothvoss v4 (Section 3.3, Definition 2, p. 12), whose source
domain is bipartite triples `H ⊆ C × D` (`|H| = 3`). -/
def IsUGood (R : MatchingRectangle P) (ε : ℝ) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Prop :=
  0 < (1 / (1 + ε)) * pUEx R T (incidentVertices H ∩ T.C) ∧
    (1 / (1 + ε)) * pUEx R T (incidentVertices H ∩ T.C) ≤ pUEx R T T.C ∧
    pUEx R T T.C ≤ (1 + ε) * pUEx R T (incidentVertices H ∩ T.C)

/-- Good-pair predicate on a partition `T` and arbitrary edge finset
`H : Finset (CompleteEdge (Fin P.n))`: holds iff `(T, H)` is both `M`-good and `U`-good.
Follows the good-pair definition in Rothvoss v4 (Section 3.3, p. 12), whose source domain is
bipartite triples `H ⊆ C × D` (`|H| = 3`). -/
def IsGood (R : MatchingRectangle P) (ε : ℝ) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Prop :=
  IsMGood R ε T H ∧ IsUGood R ε T H

/-- Small-pair predicate at exponent `δ` on a partition `T` and arbitrary edge finset
`H : Finset (CompleteEdge (Fin P.n))`: holds iff `pMEx R T H ≤ 2 ^ (-δ * m)` or
`pUEx R T (V(H) ∩ C) ≤ 2 ^ (-δ * m)`. Follows the small-pair definition in Rothvoss v4
(Section 3.3, p. 12), whose source domain is bipartite triples `H ⊆ C × D` (`|H| = 3`). -/
def IsSmall (R : MatchingRectangle P) (δ : ℝ) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Prop :=
  pMEx R T H ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ)) ∨
    pUEx R T (incidentVertices H ∩ T.C) ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ))

/-- `U`-bad predicate on a partition `T` and arbitrary edge finset
`H : Finset (CompleteEdge (Fin P.n))`: holds iff `(T, H)` is neither small nor `U`-good.
Follows the `U`-bad definition in Rothvoss v4 (Section 3.6, p. 16), whose source domain is
bipartite triples `H ⊆ C × D` (`|H| = 3`). -/
def IsUBad (R : MatchingRectangle P) (ε δ : ℝ) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Prop :=
  ¬ IsSmall R δ T H ∧ ¬ IsUGood R ε T H

/-- `M`-bad predicate on a partition `T` and arbitrary edge finset
`H : Finset (CompleteEdge (Fin P.n))`: holds iff `(T, H)` is neither small nor `M`-good.
Follows the `M`-bad definition in Rothvoss v4 (Section 3.6, p. 16), whose source domain is
bipartite triples `H ⊆ C × D` (`|H| = 3`). -/
def IsMBad (R : MatchingRectangle P) (ε δ : ℝ) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Prop :=
  ¬ IsSmall R δ T H ∧ ¬ IsMGood R ε T H

/-- Bad-pair predicate on a partition `T` and arbitrary edge finset
`H : Finset (CompleteEdge (Fin P.n))`: holds iff `(T, H)` is neither small nor good.
Follows the bad-pair definition in Rothvoss v4 (Section 3.3, p. 12), whose source domain is
bipartite triples `H ⊆ C × D` (`|H| = 3`). -/
def IsBad (R : MatchingRectangle P) (ε δ : ℝ) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : Prop :=
  ¬ IsSmall R δ T H ∧ ¬ IsGood R ε T H

/-- Unfolding characterization of `IsMGood`. -/
theorem isMGood_iff {R : MatchingRectangle P} {ε : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} :
    IsMGood R ε T H ↔
      0 < (1 / (1 + ε)) * pM R T H ∧
        ∀ F ∈ cdMatchings T, H ⊆ F →
          (1 / (1 + ε)) * pM R T H ≤ pM R T F ∧ pM R T F ≤ (1 + ε) * pM R T H := by
  rfl

/-- Unfolding characterization of `IsUGood`. -/
theorem isUGood_iff {R : MatchingRectangle P} {ε : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} :
    IsUGood R ε T H ↔
      0 < (1 / (1 + ε)) * pUEx R T (incidentVertices H ∩ T.C) ∧
        (1 / (1 + ε)) * pUEx R T (incidentVertices H ∩ T.C) ≤ pUEx R T T.C ∧
        pUEx R T T.C ≤ (1 + ε) * pUEx R T (incidentVertices H ∩ T.C) := by
  rfl

/-- Unfolding characterization of `IsGood`. -/
@[scoped grind =]
theorem isGood_iff {R : MatchingRectangle P} {ε : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} :
    IsGood R ε T H ↔ IsMGood R ε T H ∧ IsUGood R ε T H := by
  rfl

/-- Unfolding characterization of `IsSmall`. -/
theorem isSmall_iff {R : MatchingRectangle P} {δ : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} :
    IsSmall R δ T H ↔
      pMEx R T H ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ)) ∨
        pUEx R T (incidentVertices H ∩ T.C) ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ)) := by
  rfl

/-- Unfolding characterization of `IsUBad`. -/
@[scoped grind =]
theorem isUBad_iff {R : MatchingRectangle P} {ε δ : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} :
    IsUBad R ε δ T H ↔ ¬ IsSmall R δ T H ∧ ¬ IsUGood R ε T H := by
  rfl

/-- Unfolding characterization of `IsMBad`. -/
@[scoped grind =]
theorem isMBad_iff {R : MatchingRectangle P} {ε δ : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} :
    IsMBad R ε δ T H ↔ ¬ IsSmall R δ T H ∧ ¬ IsMGood R ε T H := by
  rfl

/-- Unfolding characterization of `IsBad`. -/
@[scoped grind =]
theorem isBad_iff {R : MatchingRectangle P} {ε δ : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} :
    IsBad R ε δ T H ↔ ¬ IsSmall R δ T H ∧ ¬ IsGood R ε T H := by
  rfl

private theorem pos_factors_of_one_div_mul_pos {a b : ℝ} (hb : 0 ≤ b)
    (h : 0 < (1 / a) * b) : 0 < a ∧ 0 < b := by
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => by simp [← h0] at h
  have ha_inv : 0 < 1 / a := pos_of_mul_pos_left h hb_pos.le
  exact ⟨one_div_pos.1 ha_inv, hb_pos⟩

/-- Matching-specific intermediate exclusive-probability bound: if `(T, H)` is `M`-good for an
odd-cardinality bipartite matching `H ∈ bipartiteMatchings T.C T.D ℓ`, then
`(1 / (1 + ε)) * pM R T H ≤ pMEx R T H ≤ (1 + ε) * pM R T H`. Follows the averaging argument in
Rothvoss v4 (Section 3.3, Lemma 8, p. 12), where the source statement treats size three
(`|H| = 3`) whereas this Lean bound covers every admissible odd size `ℓ`. -/
theorem IsMGood.pMEx_bounds {R : MatchingRectangle P} {ε : ℝ} {T : RothvossPartition P}
    {ℓ : ℕ} (hℓ_odd : Odd ℓ) {H : Finset (CompleteEdge (Fin P.n))}
    (hH : H ∈ bipartiteMatchings T.C T.D ℓ) (hgood : IsMGood R ε T H) :
    (1 / (1 + ε)) * pM R T H ≤ pMEx R T H ∧ pMEx R T H ≤ (1 + ε) * pM R T H := by
  rw [pMEx_eq_avg_cdMatchingsEx R T H]
  have hne := cdMatchingsEx_nonempty hℓ_odd hH
  have hcard_pos : (0 : ℝ) < ((cdMatchingsEx T H).card : ℝ) := Nat.cast_pos.2 hne.card_pos
  have hbd : ∀ F ∈ cdMatchingsEx T H,
      (1 / (1 + ε)) * pM R T H ≤ pM R T F ∧ pM R T F ≤ (1 + ε) * pM R T H := fun F hF => by
    obtain ⟨hFcd, hFbip⟩ := mem_cdMatchingsEx_iff.1 hF
    exact hgood.2 F hFcd (hFbip ▸ Finset.inter_subset_left)
  constructor
  · rw [le_div_iff₀ hcard_pos]
    calc (1 / (1 + ε)) * pM R T H * ((cdMatchingsEx T H).card : ℝ)
        = ∑ _F ∈ cdMatchingsEx T H, (1 / (1 + ε)) * pM R T H := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ F ∈ cdMatchingsEx T H, pM R T F := Finset.sum_le_sum fun F hF => (hbd F hF).1
  · rw [div_le_iff₀ hcard_pos]
    calc ∑ F ∈ cdMatchingsEx T H, pM R T F
        ≤ ∑ _F ∈ cdMatchingsEx T H, (1 + ε) * pM R T H :=
            Finset.sum_le_sum fun F hF => (hbd F hF).2
      _ = (1 + ε) * pM R T H * ((cdMatchingsEx T H).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem isGood_or_isSmall_or_isBad (R : MatchingRectangle P) (ε δ : ℝ)
    (T : RothvossPartition P) (H : Finset (CompleteEdge (Fin P.n))) :
    IsGood R ε T H ∨ IsSmall R δ T H ∨ IsBad R ε δ T H := by
  by_cases hG : IsGood R ε T H
  · exact .inl hG
  · by_cases hS : IsSmall R δ T H
    · exact .inr (.inl hS)
    · exact .inr (.inr ⟨hS, hG⟩)

/-- An arbitrary edge-finset pair `(T, H)` is bad iff it is `U`-bad or `M`-bad, matching the
decomposition used for bipartite triples in Rothvoss v4 (Section 3.6, p. 16). -/
theorem isBad_iff_isUBad_or_isMBad (R : MatchingRectangle P) (ε δ : ℝ)
    (T : RothvossPartition P) (H : Finset (CompleteEdge (Fin P.n))) :
    IsBad R ε δ T H ↔ IsUBad R ε δ T H ∨ IsMBad R ε δ T H := by
  simp only [isBad_iff, isUBad_iff, isMBad_iff, isGood_iff]
  tauto

open scoped Classical in
private theorem one_le_good_add_small_add_bad (R : MatchingRectangle P) (ε δ : ℝ)
    (T : RothvossPartition P) (H : Finset (CompleteEdge (Fin P.n))) :
    (1 : ℝ) ≤ (if IsGood R ε T H then 1 else 0) + (if IsSmall R δ T H then 1 else 0) +
      (if IsBad R ε δ T H then 1 else 0) := by
  rcases isGood_or_isSmall_or_isBad R ε δ T H with hG | hS | hB <;>
    split_ifs <;> simp_all

open scoped Classical in
/-- Matching-specific intermediate indicator inequality: `μ_3(R)` is bounded above by the sum of
the good-pair, small-pair, and bad-pair expectations over uniform partitions `T` and bipartite
triples `H`. In Rothvoss v4 (Section 3.3, p. 12), this is the indicator inequality immediately
preceding the starred display `(*)`, which labels the subsequent numerical bound incorporating
the good-pair, small-pair, and bad-pair terms. -/
theorem mu_three_le_good_add_small_add_bad (R : MatchingRectangle P) (ε δ : ℝ) :
    mu P 3 R ≤
      avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
        (if IsGood R ε T H then (1 : ℝ) else 0) * pMEx R T H *
          pUEx R T (incidentVertices H ∩ T.C)) +
      avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
        (if IsSmall R δ T H then (1 : ℝ) else 0) * pMEx R T H *
          pUEx R T (incidentVertices H ∩ T.C)) +
      avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
        (if IsBad R ε δ T H then (1 : ℝ) else 0) * pMEx R T H *
          pUEx R T (incidentVertices H ∩ T.C)) := by
  rw [mu_three_eq_avg, ← avgPartition_add, ← avgPartition_add]
  refine avgPartition_mono fun T => ?_
  rw [← avgBipartiteMatching_add, ← avgBipartiteMatching_add]
  refine avgBipartiteMatching_mono fun H _ => ?_
  have h1 := one_le_good_add_small_add_bad R ε δ T H
  have hprod : 0 ≤ pMEx R T H * pUEx R T (incidentVertices H ∩ T.C) :=
    mul_nonneg (pMEx_nonneg R T H) (pUEx_nonneg R T _)
  have hmul := mul_le_mul_of_nonneg_right h1 hprod
  linarith

private theorem pMEx_mul_pUEx_le_of_isSmall {R : MatchingRectangle P} {δ : ℝ}
    {T : RothvossPartition P} {H : Finset (CompleteEdge (Fin P.n))} (hsmall : IsSmall R δ T H) :
    pMEx R T H * pUEx R T (incidentVertices H ∩ T.C) ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ)) := by
  rcases hsmall with hM | hU
  · calc pMEx R T H * pUEx R T (incidentVertices H ∩ T.C)
        ≤ pMEx R T H * 1 := mul_le_mul_of_nonneg_left (pUEx_le_one R T _) (pMEx_nonneg R T H)
      _ = pMEx R T H := mul_one _
      _ ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ)) := hM
  · calc pMEx R T H * pUEx R T (incidentVertices H ∩ T.C)
        ≤ 1 * pUEx R T (incidentVertices H ∩ T.C) :=
            mul_le_mul_of_nonneg_right (pMEx_le_one R T H) (pUEx_nonneg R T _)
      _ = pUEx R T (incidentVertices H ∩ T.C) := one_mul _
      _ ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ)) := hU

open scoped Classical in
/-- Matching-specific intermediate small-pair expectation bound: the expected contribution of small
pairs `(T, H)` to `μ_3(R)` is at most `2 ^ (-δ * m)`, following the small-pair estimate in
Rothvoss v4 (Section 3.3, p. 12). -/
theorem small_pair_expectation_le (R : MatchingRectangle P) (δ : ℝ) :
    avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
      (if IsSmall R δ T H then (1 : ℝ) else 0) * pMEx R T H *
        pUEx R T (incidentVertices H ∩ T.C)) ≤
      (2 : ℝ) ^ (-δ * (P.m : ℝ)) := by
  have hle : ∀ T : RothvossPartition P,
      avgBipartiteMatching T 3 (fun H =>
        (if IsSmall R δ T H then (1 : ℝ) else 0) * pMEx R T H *
          pUEx R T (incidentVertices H ∩ T.C)) ≤ (2 : ℝ) ^ (-δ * (P.m : ℝ)) := fun T => by
    have h3k : 3 ≤ P.k := le_trans (by decide) P.hk_ge
    have hne : (bipartiteMatchings T.C T.D 3).Nonempty :=
      bipartiteMatchings_nonempty T.hCD_disj (T.hC_card ▸ h3k) (T.hD_card ▸ h3k)
    calc _ ≤ avgBipartiteMatching T 3 (fun _ => (2 : ℝ) ^ (-δ * (P.m : ℝ))) := by
          refine avgBipartiteMatching_mono fun H _ => ?_
          split_ifs with hS
          · simpa only [one_mul] using pMEx_mul_pUEx_le_of_isSmall hS
          · simp only [zero_mul]
            exact Real.rpow_nonneg (by positivity) _
      _ = (2 : ℝ) ^ (-δ * (P.m : ℝ)) := avgBipartiteMatching_const hne _
  calc _ ≤ avgPartition P (fun _ => (2 : ℝ) ^ (-δ * (P.m : ℝ))) := avgPartition_mono hle
    _ = (2 : ℝ) ^ (-δ * (P.m : ℝ)) := avgPartition_const P _

/-- Non-vacuity witness: the full rectangle `⟨Uall P, Mall P⟩` is good at `ε = 1 / 8`, and the
empty rectangle `⟨∅, ∅⟩` is small at `δ = 1`. -/
private example (P : RothvossParams) (T : RothvossPartition P)
    {H : Finset (CompleteEdge (Fin P.n))} (hH : H ∈ bipartiteMatchings T.C T.D 3) :
    IsGood ⟨Uall P, Mall P⟩ (1 / 8) T H ∧ IsSmall ⟨∅, ∅⟩ 1 T H := by
  have hpM (S : Finset (CompleteEdge (Fin P.n))) (hne : (mallExt T S).Nonempty) :
      pM ⟨Uall P, Mall P⟩ T S = 1 := by
    have hfilt : (mallExt T S).filter (· ∈ Mall P) = mallExt T S :=
      Finset.filter_eq_self.2 fun _ hM =>
        mem_mall_iff.2 (mem_mallRespect_iff.1 (mem_mallExt_iff.1 hM).1).1
    rw [pM_eq, hfilt, div_self (Nat.cast_ne_zero.2 hne.card_pos.ne')]
  have hpU (c : Finset (Fin P.n)) (hne : (uallExtEx T c).Nonempty) :
      pUEx ⟨Uall P, Mall P⟩ T c = 1 := by
    have hfilt : (uallExtEx T c).filter (· ∈ Uall P) = uallExtEx T c :=
      Finset.filter_eq_self.2 fun _ hU =>
        mem_uall_iff.2 (mem_uallRespect_iff.1 (mem_uallExtEx_iff.1 hU).1).1
    rw [pUEx_eq, hfilt, div_self (Nat.cast_ne_zero.2 hne.card_pos.ne')]
  have hHne : (mallExt T H).Nonempty :=
    let ⟨M, hM⟩ := mallExtEx_nonempty ⟨1, rfl⟩ hH
    ⟨M, mem_mallExt_iff.2 ⟨(mem_mallExtEx_iff.1 hM).1,
      (mem_mallExtEx_iff.1 hM).2 ▸ Finset.inter_subset_left⟩⟩
  have hUne : (uallExtEx T (incidentVertices H ∩ T.C)).Nonempty :=
    uallExtEx_nonempty Finset.inter_subset_right
      (.inl (card_incidentVertices_inter_bipartite T.hCD_disj hH).1)
  have hCne : (uallExtEx T T.C).Nonempty :=
    uallExtEx_nonempty (Finset.Subset.refl _) (.inr T.hC_card)
  refine ⟨⟨⟨?_, fun F hF _ => ?_⟩, ?_, ?_, ?_⟩, .inl ?_⟩
  · rw [hpM H hHne]
    norm_num
  · rw [hpM H hHne, hpM F (mallExt_nonempty_of_mem_cdMatchings hF)]
    norm_num
  · rw [hpU _ hUne]
    norm_num
  · rw [hpU _ hUne, hpU _ hCne]
    norm_num
  · rw [hpU _ hUne, hpU _ hCne]
    norm_num
  · rw [show pMEx ⟨∅, ∅⟩ T H = 0 by simp [pMEx_eq]]
    exact Real.rpow_nonneg (by positivity) _

/-- Non-vacuity witness: `⟨uallExtEx T (V(H) ∩ C), Mall P⟩` is `U`-bad and bad at
`ε = 1 / 8`, `δ = 1`. -/
private example (P : RothvossParams) (T : RothvossPartition P)
    {H : Finset (CompleteEdge (Fin P.n))} (hH : H ∈ bipartiteMatchings T.C T.D 3) :
    IsUBad ⟨uallExtEx T (incidentVertices H ∩ T.C), Mall P⟩ (1 / 8) 1 T H ∧
      IsBad ⟨uallExtEx T (incidentVertices H ∩ T.C), Mall P⟩ (1 / 8) 1 T H := by
  let R : MatchingRectangle P := ⟨uallExtEx T (incidentVertices H ∩ T.C), Mall P⟩
  have hM1 : pMEx R T H = 1 := by
    have hfilt : (mallExtEx T H).filter (· ∈ Mall P) = mallExtEx T H :=
      Finset.filter_eq_self.2 fun _ hM =>
        mem_mall_iff.2 (mem_mallRespect_iff.1 (mem_mallExtEx_iff.1 hM).1).1
    rw [pMEx_eq, hfilt, div_self (Nat.cast_ne_zero.2 (mallExtEx_nonempty ⟨1, rfl⟩ hH).card_pos.ne')]
  have hU1 : pUEx R T (incidentVertices H ∩ T.C) = 1 := by
    have hUne : (uallExtEx T (incidentVertices H ∩ T.C)).Nonempty :=
      uallExtEx_nonempty Finset.inter_subset_right
        (.inl (card_incidentVertices_inter_bipartite T.hCD_disj hH).1)
    rw [pUEx_eq, Finset.filter_eq_self.2 fun _ h => h,
      div_self (Nat.cast_ne_zero.2 hUne.card_pos.ne')]
  have hUC0 : pUEx R T T.C = 0 := by
    have hemp : (uallExtEx T T.C).filter (· ∈ R.cuts) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun U hU hU' => by
        have h1 : P.k = 3 := by
          rw [← T.hC_card, ← (mem_uallExtEx_iff.1 hU).2, (mem_uallExtEx_iff.1 hU').2,
            (card_incidentVertices_inter_bipartite T.hCD_disj hH).1]
        have := P.hk_ge
        omega
    rw [pUEx_eq, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  have hlt : (2 : ℝ) ^ (-(1 : ℝ) * (P.m : ℝ)) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    rw [neg_one_mul]
    exact neg_lt_zero.2 (Nat.cast_pos.2 P.hm_pos)
  have hns : ¬ IsSmall R 1 T H := by
    rw [isSmall_iff, hM1, hU1]
    exact not_or.2 ⟨not_le.2 hlt, not_le.2 hlt⟩
  have hnu : ¬ IsUGood R (1 / 8) T H := fun hU => by
    have hpos := lt_of_lt_of_le hU.1 hU.2.1
    rw [hUC0] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨⟨hns, hnu⟩, ⟨hns, fun hG => hnu hG.2⟩⟩

/-- Non-vacuity witness: `⟨Uall P, mallExtEx T H⟩` is `M`-bad at `ε = 1 / 8`, `δ = 1`. -/
private example (P : RothvossParams) (T : RothvossPartition P)
    {F H : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ bipartiteMatchings T.C T.D P.k)
    (hH : H ∈ F.powersetCard 3) :
    IsMBad ⟨Uall P, mallExtEx T H⟩ (1 / 8) 1 T H := by
  obtain ⟨hFm, hFbip, hFc⟩ := mem_bipartiteMatchings_iff.1 hF
  obtain ⟨hHF, hHc⟩ := Finset.mem_powersetCard.1 hH
  have hHbip : H ∈ bipartiteMatchings T.C T.D 3 :=
    mem_bipartiteMatchings_iff.2 ⟨hFm.subset hHF, hHF.trans hFbip, hHc⟩
  let R : MatchingRectangle P := ⟨Uall P, mallExtEx T H⟩
  have hM1 : pMEx R T H = 1 := by
    rw [pMEx_eq, Finset.filter_eq_self.2 fun _ h => h,
      div_self (Nat.cast_ne_zero.2 (mallExtEx_nonempty ⟨1, rfl⟩ hHbip).card_pos.ne')]
  have hU1 : pUEx R T (incidentVertices H ∩ T.C) = 1 := by
    have hUne := uallExtEx_nonempty Finset.inter_subset_right
      (.inl (card_incidentVertices_inter_bipartite T.hCD_disj hHbip).1)
    rw [pUEx_eq, Finset.filter_eq_self.2 fun _ hU =>
        mem_uall_iff.2 (mem_uallRespect_iff.1 (mem_uallExtEx_iff.1 hU).1).1,
      div_self (Nat.cast_ne_zero.2 hUne.card_pos.ne')]
  have hlt : (2 : ℝ) ^ (-(1 : ℝ) * (P.m : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by linarith [show (0 : ℝ) < P.m from Nat.cast_pos.2 P.hm_pos])
  have hMF0 : pM R T F = 0 := by
    have hemp : (mallExt T F).filter (· ∈ R.matchings) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun M hMF hMH => by
        have hsub : F ⊆ H := (mem_mallExtEx_iff.1 hMH).2 ▸
          Finset.subset_inter (mem_mallExt_iff.1 hMF).2 hFbip
        have hle := Finset.card_le_card hsub
        have := P.hk_ge
        omega
    rw [pM_eq, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  refine ⟨?_, fun hM => ?_⟩
  · rw [isSmall_iff, hM1, hU1]
    exact not_or.2 ⟨not_le.2 hlt, not_le.2 hlt⟩
  · exact (hMF0 ▸ lt_of_lt_of_le hM.1
      (hM.2 F (bipartiteMatchings_subset_cdMatchings T hF) hHF).1).false

end GoodSmallBad

section OverlapAndGoodBound

variable {P : RothvossParams}

private theorem mem_bipartiteMatchings_of_mem_powersetCard {T : RothvossPartition P} {ℓ : ℕ}
    {F H : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ bipartiteMatchings T.C T.D P.k)
    (hH : H ∈ F.powersetCard ℓ) : H ∈ bipartiteMatchings T.C T.D ℓ := by
  obtain ⟨hFm, hFbip, _⟩ := mem_bipartiteMatchings_iff.1 hF
  obtain ⟨hHF, hHc⟩ := Finset.mem_powersetCard.1 hH
  exact mem_bipartiteMatchings_iff.2 ⟨hFm.subset hHF, hHF.trans hFbip, hHc⟩

private theorem exists_distinct_C_vertices_of_card_inter_le_one {T : RothvossPartition P}
    {F H H' : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ bipartiteMatchings T.C T.D P.k)
    (hH : H ∈ F.powersetCard 3) (hH' : H' ∈ F.powersetCard 3) (hinter : (H ∩ H').card ≤ 1) :
    ∃ u ∈ incidentVertices H ∩ T.C, ∃ v ∈ incidentVertices H ∩ T.C,
      u ≠ v ∧ u ∉ incidentVertices H' ∧ v ∉ incidentVertices H' := by
  obtain ⟨hFm, hFbip, _⟩ := mem_bipartiteMatchings_iff.1 hF
  obtain ⟨hHF, hHc⟩ := Finset.mem_powersetCard.1 hH
  have := Finset.card_sdiff_add_card_inter H H'
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < (H \ H').card)
  have getC : ∀ e ∈ H \ H', ∃ u ∈ incidentVertices H ∩ T.C,
      u ∈ e.val ∧ u ∉ incidentVertices H' := fun e he => by
    obtain ⟨heH, heH'⟩ := Finset.mem_sdiff.1 he
    obtain ⟨u, huC, v, _, hval⟩ := mem_bipartiteEdges_iff.1 (hFbip (hHF heH))
    have hue : u ∈ e.val := hval ▸ Sym2.mem_mk_left u v
    exact ⟨u, Finset.mem_inter.2 ⟨mem_incidentVertices_iff.2 ⟨e, heH, hue⟩, huC⟩, hue, fun h =>
      let ⟨e', he', hue'⟩ := mem_incidentVertices_iff.1 h
      heH' ((hFm.eq_of_mem (hHF heH) ((Finset.mem_powersetCard.1 hH').1 he') hue hue') ▸ he')⟩
  obtain ⟨u, huH, hue₁, huH'⟩ := getC e₁ he₁
  obtain ⟨v, hvH, hve₂, hvH'⟩ := getC e₂ he₂
  exact ⟨u, huH, v, hvH, fun h => hne (hFm.eq_of_mem (hHF (Finset.mem_sdiff.1 he₁).1)
    (hHF (Finset.mem_sdiff.1 he₂).1) hue₁ (h ▸ hve₂)), huH', hvH'⟩

private theorem exists_cdMatching_extending {T : RothvossPartition P}
    {H' : Finset (CompleteEdge (Fin P.n))} (hH' : H' ∈ bipartiteMatchings T.C T.D 3)
    {u v : Fin P.n} (huC : u ∈ T.C) (hvC : v ∈ T.C) (huv : u ≠ v)
    (huH' : u ∉ incidentVertices H') (hvH' : v ∉ incidentVertices H') :
    ∃ Fstar ∈ cdMatchings T, H' ⊆ Fstar ∧ mkEdge huv ∈ Fstar := by
  obtain ⟨hH'm, hH'bip, hH'c⟩ := mem_bipartiteMatchings_iff.1 hH'
  have hH'CD := hH'bip.trans (bipartiteEdges_subset_internalEdges_union T.C T.D)
  have hsub : incidentVertices H' ∪ {u, v} ⊆ T.C ∪ T.D := Finset.union_subset
    (fun w hw => let ⟨_, he, hwe⟩ := mem_incidentVertices_iff.1 hw
      mem_internalEdges_iff.1 (hH'CD he) w hwe)
    (Finset.insert_subset (Finset.mem_union_left _ huC)
      (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hvC)))
  have hCD : (T.C ∪ T.D).card = 2 * P.k := by
    rw [Finset.card_union_of_disjoint T.hCD_disj, T.hC_card, T.hD_card, two_mul]
  obtain ⟨Mrem, hMrem_m, hMrem_in, hMrem_v⟩ := exists_isMatching_incidentVertices_eq
    (show Even ((T.C ∪ T.D) \ (incidentVertices H' ∪ {u, v})).card by
      rw [Finset.card_sdiff_of_subset hsub, hCD,
        Finset.card_union_of_disjoint (Finset.disjoint_insert_right.2
          ⟨huH', Finset.disjoint_singleton_right.2 hvH'⟩),
        hH'm.card_incidentVertices, hH'c, Finset.card_pair huv]
      have := P.hk_ge
      exact ⟨P.k - 4, by omega⟩)
  have hVe : incidentVertices ({mkEdge huv} : Finset (CompleteEdge (Fin P.n))) = {u, v} := by
    ext w
    simp [mem_incidentVertices_iff]
  have hFm : IsMatching (H' ∪ {mkEdge huv} ∪ Mrem) :=
    (hH'm.union (isMatching_iff.2 fun _ h₁ _ h₂ _ _ _ =>
      (Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm)
      (hVe.symm ▸ Finset.disjoint_insert_right.2
        ⟨huH', Finset.disjoint_singleton_right.2 hvH'⟩)).union
      hMrem_m (by
        rw [incidentVertices_union, hVe, hMrem_v]
        exact Finset.disjoint_sdiff)
  have hFc : (H' ∪ {mkEdge huv} ∪ Mrem).card = P.k := by
    have h1 := hFm.card_incidentVertices
    rw [incidentVertices_union, incidentVertices_union, hVe, hMrem_v,
      Finset.union_sdiff_of_subset hsub, hCD] at h1
    omega
  refine ⟨_, mem_cdMatchings_iff.2 ⟨hFm, Finset.union_subset (Finset.union_subset hH'CD
      (Finset.singleton_subset_iff.2 ((mkEdge_mem_internalEdges_iff huv).2
        ⟨Finset.mem_union_left _ huC, Finset.mem_union_left _ hvC⟩)))
      (hMrem_in.trans (internalEdges_mono Finset.sdiff_subset)), hFc⟩,
    Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩

private theorem card_inter_cutEdges_eq_one_of_edge_in_C {T : RothvossPartition P}
    {M : Finset (CompleteEdge (Fin P.n))} {U : Finset (Fin P.n)}
    (hM : M ∈ MallRespect T) (hU : U ∈ UallRespect T) (hUC_card : (U ∩ T.C).card = 3)
    {u v : Fin P.n} (hu : u ∈ U ∩ T.C) (hv : v ∈ U ∩ T.C) (huv : u ≠ v)
    (heM : mkEdge huv ∈ M) : (M ∩ cutEdges U).card = 1 := by
  have hge := (mem_mallRespect_iff.1 hM).1.one_le_card_cut
    (odd_card_of_mem_uall (mem_uall_iff.2 (mem_uallRespect_iff.1 hU).1))
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 (show ((U ∩ T.C) \ {u, v}).card = 1 by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)),
      hUC_card, Finset.card_pair huv])
  have hcov : ∀ e ∈ M ∩ cutEdges U, w ∈ e.val := fun e he => by
    obtain ⟨heM', hcut⟩ := Finset.mem_inter.1 he
    obtain ⟨x, hxU, y, _, hval⟩ := mem_cutEdges_iff.1 hcut
    have hxe : x ∈ e.val := hval ▸ Sym2.mem_mk_left x y
    have hxC : x ∈ T.C := (Finset.mem_union.1 (mem_internalEdges_iff.1
      (inter_cutEdges_subset_internalEdges_CD hM hU he) x hxe)).resolve_right fun hxD =>
      (Finset.mem_union.1 ((mem_uallRespect_iff.1 hU).2.1 hxU)).elim
        (fun h => Finset.disjoint_left.1 T.disjoint_unionA_D h hxD)
        (fun h => Finset.disjoint_left.1 T.hCD_disj h hxD)
    have hnot_uv : x ∉ ({u, v} : Finset (Fin P.n)) := fun h =>
      let heq := (mem_mallRespect_iff.1 hM).1.isMatching.eq_of_mem heM' heM hxe
        ((mem_mkEdge_iff huv).2 (by simpa using h))
      ((mkEdge_mem_cutEdges_iff huv).1 (heq ▸ hcut))
        (by simp [(Finset.mem_inter.1 hu).1, (Finset.mem_inter.1 hv).1])
    exact Finset.mem_singleton.1 (hw_eq ▸ Finset.mem_sdiff.2
      ⟨Finset.mem_inter.2 ⟨hxU, hxC⟩, hnot_uv⟩) ▸ hxe
  exact le_antisymm (Finset.card_le_one.2 fun e₁ h₁ e₂ h₂ =>
    (mem_mallRespect_iff.1 hM).1.isMatching.eq_of_mem
      (Finset.mem_inter.1 h₁).1 (Finset.mem_inter.1 h₂).1 (hcov e₁ h₁) (hcov e₂ h₂)) hge

/-- Matching-specific intermediate overlap bound: if `μ_1(R) = 0`,
`F ∈ bipartiteMatchings T.C T.D P.k`, and `H, H' ⊆ F` are `3`-submatchings with
`0 < pUEx R T (V(H) ∩ C)` (in particular `IsUGood R ε T H`) and `IsMGood R ε T H'`, then
`2 ≤ (H ∩ H').card`, following the overlap argument in Rothvoss v4 (Section 3.4, proof of
Lemma 9, p. 13). -/
theorem two_le_card_inter_of_pUEx_pos_of_isMGood {R : MatchingRectangle P} {ε : ℝ}
    (hR : mu P 1 R = 0) {T : RothvossPartition P} {F H H' : Finset (CompleteEdge (Fin P.n))}
    (hF : F ∈ bipartiteMatchings T.C T.D P.k)
    (hH : H ∈ F.powersetCard 3) (hH' : H' ∈ F.powersetCard 3)
    (hpU : 0 < pUEx R T (incidentVertices H ∩ T.C)) (hM' : IsMGood R ε T H') :
    2 ≤ (H ∩ H').card := by
  by_contra hlt
  obtain ⟨u, huH, v, hvH, huv, huH', hvH'⟩ :=
    exists_distinct_C_vertices_of_card_inter_le_one hF hH hH' (by omega)
  obtain ⟨Fstar, hFstar, hH'Fstar, heFstar⟩ := exists_cdMatching_extending
    (mem_bipartiteMatchings_of_mem_powersetCard hF hH')
    (Finset.mem_inter.1 huH).2 (Finset.mem_inter.1 hvH).2 huv huH' hvH'
  obtain ⟨M, hMFstar, hMR⟩ :=
    exists_mem_of_pM_pos (lt_of_lt_of_le hM'.1 (hM'.2 Fstar hFstar hH'Fstar).1)
  obtain ⟨U, hUH, hUR⟩ := exists_mem_of_pUEx_pos hpU
  obtain ⟨hM_resp, hFstar_sub⟩ := mem_mallExt_iff.1 hMFstar
  obtain ⟨hU_resp, hUC_eq⟩ := mem_uallExtEx_iff.1 hUH
  have hUC_card : (U ∩ T.C).card = 3 := by
    rw [hUC_eq, (card_incidentVertices_inter_bipartite T.hCD_disj
      (mem_bipartiteMatchings_of_mem_powersetCard hF hH)).1]
  have hcut1 : (M ∩ cutEdges U).card = 1 :=
    card_inter_cutEdges_eq_one_of_edge_in_C hM_resp hU_resp hUC_card
      (hUC_eq.symm ▸ huH) (hUC_eq.symm ▸ hvH) huv (hFstar_sub heFstar)
  exact (mu_eq_zero_iff 1 R).1 hR U M (mem_qSet_iff.2
    ⟨mem_uall_iff.2 (mem_uallRespect_iff.1 hU_resp).1,
      mem_mall_iff.2 (mem_mallRespect_iff.1 hM_resp).1, hcut1⟩) ⟨hUR, hMR⟩

private theorem card_overlap_ge_two_le {α : Type*} [DecidableEq α] {F H' : Finset α}
    (hH' : H' ∈ F.powersetCard 3) :
    ((F.powersetCard 3).filter fun H => 2 ≤ (H ∩ H').card).card ≤ 3 * F.card := by
  have hsub : ((F.powersetCard 3).filter fun H => 2 ≤ (H ∩ H').card) ⊆
      ((H'.powersetCard 2) ×ˢ F).image fun p => insert p.2 p.1 := fun H hH => by
    obtain ⟨hHF3, hinter⟩ := Finset.mem_filter.1 hH
    obtain ⟨hHF, hHc⟩ := Finset.mem_powersetCard.1 hHF3
    obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hinter
    obtain ⟨e, he⟩ := (Finset.sdiff_nonempty (s := H) (t := S)).2 fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨heH, heS⟩ := Finset.mem_sdiff.1 he
    refine Finset.mem_image.2 ⟨(S, e), Finset.mem_product.2
      ⟨Finset.mem_powersetCard.2 ⟨hSsub.trans Finset.inter_subset_right, hSc⟩, hHF heH⟩, ?_⟩
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset heH (hSsub.trans Finset.inter_subset_left))
      (by rw [Finset.card_insert_of_notMem heS, hSc, hHc])
  calc _ ≤ (((H'.powersetCard 2) ×ˢ F).image fun p => insert p.2 p.1).card :=
          Finset.card_le_card hsub
    _ ≤ ((H'.powersetCard 2) ×ˢ F).card := Finset.card_image_le
    _ = 3 * F.card := by
          rw [Finset.card_product, Finset.card_powersetCard, (Finset.mem_powersetCard.1 hH').2,
            show Nat.choose 3 2 = 3 by decide]

private theorem three_mul_div_choose_three_le {k : ℕ} (hk : 7 ≤ k) :
    (3 * (k : ℝ)) / ((k.choose 3 : ℕ) : ℝ) ≤ 100 / (k : ℝ) ^ 2 := by
  have hdesc : k * (k - 1) * (k - 2) = 6 * k.choose 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero] at h
    calc k * (k - 1) * (k - 2) = (k - 2) * ((k - 1) * (k * 1)) := by ring
      _ = 6 * k.choose 3 := h
  have hnat : 3 * k * k ^ 2 ≤ 100 * k.choose 3 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : (7 + a) * (6 + a) * (5 + a) = 6 * (7 + a).choose 3 := by
      rwa [show 7 + a - 1 = 6 + a by omega, show 7 + a - 2 = 5 + a by omega] at hdesc
    have h6 : 6 * (3 * (7 + a) * (7 + a) ^ 2) ≤ 6 * (100 * (7 + a).choose 3) :=
      calc 6 * (3 * (7 + a) * (7 + a) ^ 2)
          ≤ 6 * (3 * (7 + a) * (7 + a) ^ 2) + (7 + a) * (82 * a ^ 2 + 848 * a + 2118) :=
              Nat.le_add_right _ _
        _ = 100 * ((7 + a) * (6 + a) * (5 + a)) := by ring
        _ = 6 * (100 * (7 + a).choose 3) := by
              rw [h1]
              ring
    omega
  rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.choose_pos (by omega)))
    (pow_pos (Nat.cast_pos.2 (by omega)) 2)]
  exact_mod_cast hnat

open scoped Classical in
/-- Matching-specific intermediate good-submatching fraction bound: for any rectangle `R` with
`μ_1(R) = 0`, any partition `T`, and any `k`-matching `F ∈ bipartiteMatchings T.C T.D P.k`, at
most a `100 / k^2` fraction of `3`-submatchings `H ⊆ F` satisfy `IsGood R ε T`, following the
counting argument in Rothvoss v4 (Section 3.4, Lemma 9, p. 13). -/
theorem good_prob_le {R : MatchingRectangle P} (hR : mu P 1 R = 0) (ε : ℝ)
    {T : RothvossPartition P} {F : Finset (CompleteEdge (Fin P.n))}
    (hF : F ∈ bipartiteMatchings T.C T.D P.k) :
    (((F.powersetCard 3).filter (IsGood R ε T)).card : ℝ) / ((F.powersetCard 3).card : ℝ) ≤
      100 / (P.k : ℝ) ^ 2 := by
  by_cases hne : ((F.powersetCard 3).filter (IsGood R ε T)).Nonempty
  · obtain ⟨H', hH'⟩ := hne
    obtain ⟨hH'3, hH'good⟩ := Finset.mem_filter.1 hH'
    have hsub : (F.powersetCard 3).filter (IsGood R ε T) ⊆
        (F.powersetCard 3).filter fun H => 2 ≤ (H ∩ H').card := fun H hH =>
      let ⟨hH3, hHgood⟩ := Finset.mem_filter.1 hH
      Finset.mem_filter.2 ⟨hH3, two_le_card_inter_of_pUEx_pos_of_isMGood hR hF hH3 hH'3
        (pos_factors_of_one_div_mul_pos (pUEx_nonneg R T _) hHgood.2.1).2 hH'good.1⟩
    have hFc : F.card = P.k := (mem_bipartiteMatchings_iff.1 hF).2.2
    have hnum : (((F.powersetCard 3).filter (IsGood R ε T)).card : ℝ) ≤ 3 * (P.k : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (hFc ▸ card_overlap_ge_two_le hH'3)
    calc _ ≤ (3 * (P.k : ℝ)) / ((P.k.choose 3 : ℕ) : ℝ) := by
          rw [Finset.card_powersetCard, hFc]
          exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      _ ≤ 100 / (P.k : ℝ) ^ 2 := three_mul_div_choose_three_le P.hk_ge
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem card_k_extensions_const {T : RothvossPartition P} {ℓ : ℕ}
    {H₁ H₂ : Finset (CompleteEdge (Fin P.n))}
    (h₁ : H₁ ∈ bipartiteMatchings T.C T.D ℓ) (h₂ : H₂ ∈ bipartiteMatchings T.C T.D ℓ) :
    ((bipartiteMatchings T.C T.D P.k).filter (H₁ ⊆ ·)).card =
      ((bipartiteMatchings T.C T.D P.k).filter (H₂ ⊆ ·)).card := by
  obtain ⟨σ, hT, hH⟩ := exists_perm_partition_bipartiteMatching h₁ h₂
  have hC : T.C.map σ.toEmbedding = T.C := (T.C_map σ).symm.trans (congrArg RothvossPartition.C hT)
  have hD : T.D.map σ.toEmbedding = T.D := (T.D_map σ).symm.trans (congrArg RothvossPartition.D hT)
  have hCD : mapEdges σ (bipartiteEdges T.C T.D) = bipartiteEdges T.C T.D := by
    rw [mapEdges_bipartiteEdges, hC, hD]
  let e : Finset (CompleteEdge (Fin P.n)) ≃ Finset (CompleteEdge (Fin P.n)) :=
    ⟨mapEdges σ, mapEdges σ.symm, mapEdges_symm_mapEdges σ, mapEdges_mapEdges_symm σ⟩
  refine Finset.card_equiv e fun F => ?_
  change F ∈ (bipartiteMatchings T.C T.D P.k).filter (H₁ ⊆ ·) ↔
    mapEdges σ F ∈ (bipartiteMatchings T.C T.D P.k).filter (H₂ ⊆ ·)
  have hsub (F : Finset (CompleteEdge (Fin P.n))) :
      mapEdges σ F ⊆ bipartiteEdges T.C T.D ↔ F ⊆ bipartiteEdges T.C T.D := by
    conv_lhs => rw [← hCD]
    exact mapEdges_subset_iff
  simp only [Finset.mem_filter, mem_bipartiteMatchings_iff, isMatching_mapEdges_iff, card_mapEdges,
    ← hH, mapEdges_subset_iff, hsub]

private theorem sum_powersetCard_eq_sum_bipartiteMatchings {M : Type*} [AddCommMonoid M]
    (T : RothvossPartition P) (ℓ : ℕ) (g : Finset (CompleteEdge (Fin P.n)) → M) :
    ∑ F ∈ bipartiteMatchings T.C T.D P.k, ∑ H ∈ F.powersetCard ℓ, g H =
      ∑ H ∈ bipartiteMatchings T.C T.D ℓ,
        ((bipartiteMatchings T.C T.D P.k).filter (H ⊆ ·)).card • g H := by
  have hrew (F : Finset (CompleteEdge (Fin P.n))) (hF : F ∈ bipartiteMatchings T.C T.D P.k) :
      F.powersetCard ℓ = (bipartiteMatchings T.C T.D ℓ).filter (· ⊆ F) := by
    obtain ⟨hFm, hFbip, _⟩ := mem_bipartiteMatchings_iff.1 hF
    ext H
    simp only [Finset.mem_powersetCard, Finset.mem_filter, mem_bipartiteMatchings_iff]
    exact ⟨fun ⟨hHF, hHc⟩ => ⟨⟨hFm.subset hHF, hHF.trans hFbip, hHc⟩, hHF⟩,
      fun ⟨⟨_, _, hHc⟩, hHF⟩ => ⟨hHF, hHc⟩⟩
  calc ∑ F ∈ bipartiteMatchings T.C T.D P.k, ∑ H ∈ F.powersetCard ℓ, g H
      = ∑ F ∈ bipartiteMatchings T.C T.D P.k, ∑ H ∈ bipartiteMatchings T.C T.D ℓ,
          if H ⊆ F then g H else 0 := Finset.sum_congr rfl fun F hF => by
            rw [hrew F hF, Finset.sum_filter]
    _ = ∑ H ∈ bipartiteMatchings T.C T.D ℓ, ∑ F ∈ bipartiteMatchings T.C T.D P.k,
          if H ⊆ F then g H else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun H _ => by
          rw [← Finset.sum_filter, Finset.sum_const]

/-- **Double-counting averaging identity**: for any partition `T` and any `ℓ : ℕ`, averaging `f`
uniformly over `bipartiteMatchings T.C T.D ℓ` equals averaging uniformly over `k`-matchings
`F ∈ bipartiteMatchings T.C T.D P.k` and then over `ℓ`-submatchings `H ∈ F.powersetCard ℓ`. -/
theorem avgBipartiteMatching_eq_avg_powersetCard (T : RothvossPartition P) (ℓ : ℕ)
    (f : Finset (CompleteEdge (Fin P.n)) → ℝ) :
    avgBipartiteMatching T ℓ f =
      avgBipartiteMatching T P.k fun F =>
        (∑ H ∈ F.powersetCard ℓ, f H) / ((F.powersetCard ℓ).card : ℝ) := by
  by_cases hℓ : ℓ ≤ P.k
  · obtain ⟨F₀, hF₀⟩ := bipartiteMatchings_nonempty T.hCD_disj T.hC_card.ge T.hD_card.ge
    obtain ⟨H₀, hH₀sub, hH₀c⟩ := Finset.exists_subset_card_eq
      ((mem_bipartiteMatchings_iff.1 hF₀).2.2.symm ▸ hℓ)
    have hH₀ : H₀ ∈ bipartiteMatchings T.C T.D ℓ :=
      mem_bipartiteMatchings_of_mem_powersetCard hF₀ (Finset.mem_powersetCard.2 ⟨hH₀sub, hH₀c⟩)
    set cK : ℝ := ((bipartiteMatchings T.C T.D P.k).card : ℝ)
    set cL : ℝ := ((bipartiteMatchings T.C T.D ℓ).card : ℝ)
    set cCh : ℝ := ((P.k.choose ℓ : ℕ) : ℝ)
    set cExt : ℝ := (((bipartiteMatchings T.C T.D P.k).filter (H₀ ⊆ ·)).card : ℝ)
    have hcK : cK ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨F₀, hF₀⟩).ne'
    have hcL : cL ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨H₀, hH₀⟩).ne'
    have hcCh : cCh ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hℓ).ne'
    have hcount : cK * cCh = cL * cExt := by
      have hnat := sum_powersetCard_eq_sum_bipartiteMatchings T ℓ (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hnat
      rw [Finset.sum_congr rfl (fun F hF => by
          rw [Finset.card_powersetCard, (mem_bipartiteMatchings_iff.1 hF).2.2]),
        Finset.sum_const, smul_eq_mul,
        Finset.sum_congr rfl (fun H hH => card_k_extensions_const hH hH₀),
        Finset.sum_const, smul_eq_mul] at hnat
      simpa [cK, cCh, cL, cExt] using congrArg (Nat.cast (R := ℝ)) hnat
    have hsum : (∑ F ∈ bipartiteMatchings T.C T.D P.k, ∑ H ∈ F.powersetCard ℓ, f H) =
        cExt * ∑ H ∈ bipartiteMatchings T.C T.D ℓ, f H := by
      rw [sum_powersetCard_eq_sum_bipartiteMatchings, Finset.mul_sum]
      exact Finset.sum_congr rfl fun H hH => by
        rw [nsmul_eq_mul, Nat.cast_inj.2 (card_k_extensions_const hH hH₀)]
    have hR : (∑ F ∈ bipartiteMatchings T.C T.D P.k,
        (∑ H ∈ F.powersetCard ℓ, f H) / ((F.powersetCard ℓ).card : ℝ)) =
        (∑ F ∈ bipartiteMatchings T.C T.D P.k, ∑ H ∈ F.powersetCard ℓ, f H) / cCh := by
      calc _ = ∑ F ∈ bipartiteMatchings T.C T.D P.k, (∑ H ∈ F.powersetCard ℓ, f H) * cCh⁻¹ :=
            Finset.sum_congr rfl fun F hF => by
              rw [Finset.card_powersetCard, (mem_bipartiteMatchings_iff.1 hF).2.2, div_eq_mul_inv]
        _ = _ := by rw [← Finset.sum_mul, div_eq_mul_inv]
    rw [avgBipartiteMatching_eq, avgBipartiteMatching_eq, hR, hsum, div_div]
    change (∑ H ∈ bipartiteMatchings T.C T.D ℓ, f H) / cL =
      (cExt * ∑ H ∈ bipartiteMatchings T.C T.D ℓ, f H) / (cCh * cK)
    rw [div_eq_div_iff hcL (mul_ne_zero hcCh hcK)]
    linear_combination (∑ H ∈ bipartiteMatchings T.C T.D ℓ, f H) * hcount
  · have hemp : bipartiteMatchings T.C T.D ℓ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun H hH => by
        have h1 := (card_incidentVertices_inter_bipartite T.hCD_disj hH).1
        have h2 : (incidentVertices H ∩ T.C).card ≤ P.k :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq T.hC_card
        omega
    have hzero : ∑ F ∈ bipartiteMatchings T.C T.D P.k,
        (∑ H ∈ F.powersetCard ℓ, f H) / ((F.powersetCard ℓ).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun F hF => by
        have hFlt : F.card < ℓ := by
          rw [(mem_bipartiteMatchings_iff.1 hF).2.2]
          omega
        simp [Finset.powersetCard_eq_empty.2 hFlt]
    rw [avgBipartiteMatching_eq, avgBipartiteMatching_eq, hemp, hzero]
    simp

private theorem good_term_le_two_mul {R : MatchingRectangle P} {ε : ℝ} (hε : ε ≤ 1 / 8)
    {T : RothvossPartition P} {F H : Finset (CompleteEdge (Fin P.n))}
    (hF : F ∈ bipartiteMatchings T.C T.D P.k) (hH : H ∈ F.powersetCard 3)
    (hgood : IsGood R ε T H) :
    pMEx R T H * pUEx R T (incidentVertices H ∩ T.C) ≤ 2 * (pM R T F * pU R T T.C) := by
  have hH_bip : H ∈ bipartiteMatchings T.C T.D 3 :=
    mem_bipartiteMatchings_of_mem_powersetCard hF hH
  have hpos : 0 < 1 + ε := (pos_factors_of_one_div_mul_pos (pM_nonneg R T H) hgood.1.1).1
  have hM1 : pMEx R T H ≤ (1 + ε) * pM R T H := (hgood.1.pMEx_bounds ⟨1, rfl⟩ hH_bip).2
  have hM2 : pM R T H ≤ (1 + ε) * pM R T F := by
    have h := (hgood.1.2 F (bipartiteMatchings_subset_cdMatchings T hF)
      (Finset.mem_powersetCard.1 hH).1).1
    rw [one_div, inv_mul_le_iff₀ hpos] at h
    exact h
  have hM : pMEx R T H ≤ (1 + ε) ^ 2 * pM R T F := by
    calc pMEx R T H ≤ (1 + ε) * pM R T H := hM1
      _ ≤ (1 + ε) * ((1 + ε) * pM R T F) := mul_le_mul_of_nonneg_left hM2 hpos.le
      _ = (1 + ε) ^ 2 * pM R T F := by ring
  have hU : pUEx R T (incidentVertices H ∩ T.C) ≤ (1 + ε) * pU R T T.C := by
    have h := hgood.2.2.1
    rw [one_div, inv_mul_le_iff₀ hpos, pUEx_C_eq_pU_C] at h
    exact h
  have hcube : (1 + ε) ^ 3 ≤ 2 := by
    have h1 : (1 + ε) ^ 3 ≤ (9 / 8 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hpos.le (by linarith) 3
    linarith [show (9 / 8 : ℝ) ^ 3 ≤ 2 by norm_num]
  calc pMEx R T H * pUEx R T (incidentVertices H ∩ T.C)
      ≤ ((1 + ε) ^ 2 * pM R T F) * ((1 + ε) * pU R T T.C) :=
          mul_le_mul hM hU (pUEx_nonneg R T _) (mul_nonneg (sq_nonneg _) (pM_nonneg R T F))
    _ = (1 + ε) ^ 3 * (pM R T F * pU R T T.C) := by ring
    _ ≤ 2 * (pM R T F * pU R T T.C) :=
          mul_le_mul_of_nonneg_right hcube (mul_nonneg (pM_nonneg R T F) (pU_nonneg R T T.C))

open scoped Classical in
/-- Matching-specific intermediate good-pair expectation bound: for any rectangle `R` with
`μ_1(R) = 0` and `ε ≤ 1 / 8`, the expected contribution of good pairs to `μ_3(R)` is at most
`(200 / k^2) * μ_k(R)`, following the averaging argument in Rothvoss v4 (Section 3.4, Eq. (3),
pp. 13-14). -/
theorem good_pair_expectation_le {R : MatchingRectangle P} (hR : mu P 1 R = 0)
    {ε : ℝ} (hε : ε ≤ 1 / 8) :
    avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
      (if IsGood R ε T H then (1 : ℝ) else 0) * pMEx R T H *
        pUEx R T (incidentVertices H ∩ T.C)) ≤
      (200 / (P.k : ℝ) ^ 2) * mu P P.k R := by
  rw [mu_k_eq_avg, ← avgPartition_const_mul]
  refine avgPartition_mono fun T => ?_
  rw [avgBipartiteMatching_eq_avg_powersetCard T 3, ← avgBipartiteMatching_const_mul]
  refine avgBipartiteMatching_mono fun F hF => ?_
  have hpoint : ∀ H ∈ F.powersetCard 3,
      (if IsGood R ε T H then (1 : ℝ) else 0) * pMEx R T H *
        pUEx R T (incidentVertices H ∩ T.C) ≤
      (2 * (pM R T F * pU R T T.C)) * (if IsGood R ε T H then (1 : ℝ) else 0) := fun H hH => by
    split_ifs with hgood
    · simpa only [one_mul, mul_one] using good_term_le_two_mul hε hF hH hgood
    · simp
  have havg : (∑ H ∈ F.powersetCard 3, (if IsGood R ε T H then (1 : ℝ) else 0) * pMEx R T H *
        pUEx R T (incidentVertices H ∩ T.C)) / ((F.powersetCard 3).card : ℝ) ≤
      2 * (pM R T F * pU R T T.C) *
        ((((F.powersetCard 3).filter (IsGood R ε T)).card : ℝ) /
          ((F.powersetCard 3).card : ℝ)) := by
    calc _ ≤ (∑ H ∈ F.powersetCard 3, (2 * (pM R T F * pU R T T.C)) *
            (if IsGood R ε T H then (1 : ℝ) else 0)) / ((F.powersetCard 3).card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_boole, mul_div_assoc]
  have hprob := good_prob_le hR ε hF
  calc _ ≤ 2 * (pM R T F * pU R T T.C) * (100 / (P.k : ℝ) ^ 2) :=
        havg.trans (mul_le_mul_of_nonneg_left hprob
          (mul_nonneg (by norm_num) (mul_nonneg (pM_nonneg R T F) (pU_nonneg R T T.C))))
    _ = 200 / (P.k : ℝ) ^ 2 * (pM R T F * pU R T T.C) := by ring

end OverlapAndGoodBound

end Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching
