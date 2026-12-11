/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cut-Rank Submodularity, Ground-Set Caps, and Bipartite Matroid Connectivity

Establishes general linear-algebraic properties of `Matrix.blockRank` and `Matrix.cutRank` over
an arbitrary field `K`, without assuming matrix symmetry:

* **Block-rank and cut-rank submodularity** (`Matrix.blockRank_union_inter_add_inter_union_le`,
  `Matrix.cutRank_submodular`): for any matrix `M` over a field `K` (possibly asymmetric, e.g.
  directed DAG adjacency matrices), `M.cutRank (X ∪ Y) + M.cutRank (X ∩ Y) ≤ M.cutRank X +
  M.cutRank Y` ([Oum2022, Section 2, Proposition 2.1]; [OumSurvey2016, Sections 2.1 & 2.3]), and
  for symmetric matrices posimodularity
  `M.cutRank (X \ Y) + M.cutRank (Y \ X) ≤ M.cutRank X + M.cutRank Y`
  (`Matrix.IsSymm.cutRank_sdiff_add_sdiff_le`).
* **Ground-set and input-subset caps** (`Matrix.two_mul_cutRank_le_card`,
  `Matrix.sum_cutRank_le_card_of_subset`, `Matrix.sum_cutRank_le_card`): tautological
  `2 * M.cutRank X ≤ |ι|` and pairwise-disjoint block sum `∑ j ∈ s, M.cutRank (P j) ≤ |I|` for
  any subset `I` inside an ambient graph or DAG.
* **Vertex-addition unit increment** (`Matrix.cutRank_submatrix_some_le`,
  `Matrix.cutRank_le_cutRank_submatrix_some_add_one`): adding one row and column (e.g. a gate
  vertex of arbitrary fan-in) changes `cutRank` by at most `1`.
* **Bipartite block decomposition and systematic matroid connectivity**
  (`Matrix.cutRank_fromBlocks_zero`, `Matrix.colConnectivity_fromCols_one_eq_cutRank`,
  `Matrix.colConnectivity_submodular`): over every field `K`, the unshifted column-space
  connectivity `colConnectivity (fromCols 1 B) A` of the systematic matrix `[I | B]` equals the
  bipartite cut-rank `(fromBlocks 0 B Bᵀ 0).cutRank A` ([Oum2022, Section 1, p. 3], originally
  introduced for binary matroids in [Oum2005]), and column-space connectivity is always symmetric
  submodular.

## Main definitions

* `Matrix.colRank`: column-space rank `H.blockRank Set.univ S` of a column subset `S`.
* `Matrix.colConnectivity`: linear matroid connectivity `H.colRank S + H.colRank Sᶜ - H.colRank
  Set.univ`.

## Main results

* `Matrix.blockRank_union_inter_add_inter_union_le`: general block-rank submodularity over any
  field ([Oum2022, Section 2, Proposition 2.1]).
* `Matrix.cutRank_submodular`: cut-rank submodularity for arbitrary (possibly asymmetric) square
  matrices ([OumSurvey2016, Sections 2.1 & 2.3]).
* `Matrix.IsSymm.cutRank_sdiff_add_sdiff_le`: posimodularity of cut-rank for symmetric matrices.
* `Matrix.two_mul_cutRank_le_card`, `Matrix.sum_cutRank_le_card_of_subset`,
  `Matrix.sum_cutRank_le_card`: `O(|ι|)` and `O(|I|)` cut-rank caps.
* `Matrix.cutRank_submatrix_some_le`, `Matrix.cutRank_le_cutRank_submatrix_some_add_one`:
  one-vertex insertion changes cut-rank by `0` or `1`.
* `Matrix.cutRank_fromBlocks_zero`, `Matrix.colRank_fromCols_one`,
  `Matrix.colConnectivity_fromCols_one_eq_cutRank`, `Matrix.colConnectivity_submodular`:
  bipartite cut-rank decomposition and systematic matroid connectivity equivalence
  ([Oum2022, Section 1, p. 3]; cf. [Oum2005]).

## References

* [S. Oum, *Rank-width and vertex-minors*][Oum2005]
* [S. Oum, *Rank connectivity and pivot-minors of graphs*][Oum2022]
* [S. Oum, *Rank-width: Algorithmic and structural results*][OumSurvey2016]
-/

@[expose] public section

namespace Matrix

open Module Set Submodule

variable {m n ι K : Type*} [Field K]

/-! ### Private row-span and column-restriction kernel helpers -/

private abbrev blockRowSpan (M : Matrix m n K) (S : Set m) (T : Set n) : Submodule K (T → K) :=
  span K (range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row)

private abbrev blockColKer (M : Matrix m n K) (S : Set m) {T' T : Set n} (h : T' ⊆ T) :
    Submodule K (T → K) :=
  blockRowSpan M S T ⊓ LinearMap.ker (LinearMap.funLeft K K (inclusion h))

private theorem blockRowSpan_mono_left (M : Matrix m n K) {A B : Set m} (T : Set n)
    (h : A ⊆ B) : blockRowSpan M A T ≤ blockRowSpan M B T :=
  span_mono <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, h i.property⟩, rfl⟩

private theorem blockRowSpan_union_left (M : Matrix m n K) (S₁ S₂ : Set m) (T : Set n) :
    blockRowSpan M (S₁ ∪ S₂) T = blockRowSpan M S₁ T ⊔ blockRowSpan M S₂ T := by
  dsimp only [blockRowSpan]
  rw [← span_union]
  congr 1
  ext v
  exact ⟨fun ⟨⟨i, h⟩, e⟩ => h.elim (fun h => Or.inl ⟨⟨i, h⟩, e⟩) (fun h => Or.inr ⟨⟨i, h⟩, e⟩),
    fun h => h.elim (fun ⟨i, e⟩ => ⟨⟨i, Or.inl i.property⟩, e⟩)
      (fun ⟨i, e⟩ => ⟨⟨i, Or.inr i.property⟩, e⟩)⟩

private theorem blockRank_add_finrank_blockColKer [Finite n] (M : Matrix m n K)
    (S : Set m) {T' T : Set n} (h : T' ⊆ T) :
    M.blockRank S T' + finrank K (blockColKer M S h) = M.blockRank S T := by
  let π := (LinearMap.funLeft K K (inclusion h)).domRestrict (blockRowSpan M S T)
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_domRestrict, ← M.span_range_row_submatrix_eq_map S h] at hrn
  have hm : (LinearMap.ker π).map (blockRowSpan M S T).subtype = blockColKer M S h := by
    ext v
    exact ⟨fun ⟨w, hw, he⟩ => he ▸ ⟨w.property, hw⟩, fun ⟨a, b⟩ => ⟨⟨v, a⟩, b, rfl⟩⟩
  rw [← hm, Submodule.finrank_map_subtype_eq]
  exact hrn

private theorem blockRank_eq_of_eq_zero_off [Finite n] (M : Matrix m n K)
    (S : Set m) {T' T : Set n} (h : T' ⊆ T)
    (hzero : ∀ i ∈ S, ∀ j ∈ T, j ∉ T' → M i j = 0) :
    M.blockRank S T = M.blockRank S T' := by
  have hbot : blockColKer M S h = ⊥ := eq_bot_iff.mpr fun v ⟨hv, hker⟩ => by
    have hsupp : ∀ w ∈ blockRowSpan M S T, ∀ j : T, (j : n) ∉ T' → w j = 0 := by
      intro w hw j hj'
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hzero i i.property j.val j.property hj'
      | zero => rfl
      | add _ _ _ _ ha hb => simp only [Pi.add_apply, ha, hb, add_zero]
      | smul _ _ _ ha => simp only [Pi.smul_apply, smul_eq_mul, ha, mul_zero]
    rw [Submodule.mem_bot]
    funext ⟨j, hj⟩
    by_cases hj' : j ∈ T'
    · exact congrFun (LinearMap.mem_ker.mp hker) ⟨j, hj'⟩
    · exact hsupp v hv ⟨j, hj⟩ hj'
  have hsum := blockRank_add_finrank_blockColKer M S h
  rw [hbot, finrank_bot, add_zero] at hsum
  exact hsum.symm

/-! ### General block-rank and cut-rank submodularity -/

/-- **Block-rank submodularity** ([Oum2022, Section 2, Proposition 2.1]) over any field `K`
(symmetry not required):
`M.blockRank (S₁ ∪ S₂) (T₁ ∩ T₂) + M.blockRank (S₁ ∩ S₂) (T₁ ∪ T₂) ≤
M.blockRank S₁ T₁ + M.blockRank S₂ T₂`. -/
theorem blockRank_union_inter_add_inter_union_le [Finite n] (M : Matrix m n K)
    (S₁ S₂ : Set m) (T₁ T₂ : Set n) :
    M.blockRank (S₁ ∪ S₂) (T₁ ∩ T₂) + M.blockRank (S₁ ∩ S₂) (T₁ ∪ T₂) ≤
      M.blockRank S₁ T₁ + M.blockRank S₂ T₂ := by
  let hI0 : T₁ ∩ T₂ ⊆ T₁ ∪ T₂ := inter_subset_left.trans subset_union_left
  let K0 := blockColKer M (S₁ ∩ S₂) hI0
  let K1 := blockColKer M S₁ (inter_subset_left : T₁ ∩ T₂ ⊆ T₁)
  let K2 := blockColKer M S₂ (inter_subset_right : T₁ ∩ T₂ ⊆ T₂)
  have h1 : M.blockRank S₁ (T₁ ∩ T₂) + finrank K K1 = M.blockRank S₁ T₁ :=
    blockRank_add_finrank_blockColKer M S₁ inter_subset_left
  have h2 : M.blockRank S₂ (T₁ ∩ T₂) + finrank K K2 = M.blockRank S₂ T₂ :=
    blockRank_add_finrank_blockColKer M S₂ inter_subset_right
  have h0 : M.blockRank (S₁ ∩ S₂) (T₁ ∩ T₂) + finrank K K0 = M.blockRank (S₁ ∩ S₂) (T₁ ∪ T₂) :=
    blockRank_add_finrank_blockColKer M (S₁ ∩ S₂) hI0
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq
    (blockRowSpan M S₁ (T₁ ∩ T₂)) (blockRowSpan M S₂ (T₁ ∩ T₂))
  have hle := Submodule.finrank_mono
    (le_inf (blockRowSpan_mono_left M (T₁ ∩ T₂) (inter_subset_left : S₁ ∩ S₂ ⊆ S₁))
      (blockRowSpan_mono_left M (T₁ ∩ T₂) (inter_subset_right : S₁ ∩ S₂ ⊆ S₂)))
  have hP1 : M.blockRank (S₁ ∪ S₂) (T₁ ∩ T₂) + M.blockRank (S₁ ∩ S₂) (T₁ ∩ T₂) ≤
      M.blockRank S₁ (T₁ ∩ T₂) + M.blockRank S₂ (T₁ ∩ T₂) := by
    change finrank K (blockRowSpan M (S₁ ∪ S₂) (T₁ ∩ T₂)) +
        finrank K (blockRowSpan M (S₁ ∩ S₂) (T₁ ∩ T₂)) ≤
      finrank K (blockRowSpan M S₁ (T₁ ∩ T₂)) + finrank K (blockRowSpan M S₂ (T₁ ∩ T₂))
    rw [blockRowSpan_union_left]
    omega
  let r1 := (LinearMap.funLeft K K (inclusion (subset_union_left : T₁ ⊆ T₁ ∪ T₂))).domRestrict K0
  let r2 := (LinearMap.funLeft K K (inclusion (subset_union_right : T₂ ⊆ T₁ ∪ T₂))).comp
    (K0.subtype.comp (LinearMap.ker r1).subtype)
  have hmem : ∀ {S : Set m} {T : Set n} (hS : S₁ ∩ S₂ ⊆ S) (hT : T ⊆ T₁ ∪ T₂) (hI : T₁ ∩ T₂ ⊆ T)
      (v : K0), LinearMap.funLeft K K (inclusion hT) v.val ∈ blockColKer M S hI :=
    fun hS hT _ v =>
      ⟨blockRowSpan_mono_left M _ hS (by
        rw [show blockRowSpan M (S₁ ∩ S₂) _ = (blockRowSpan M (S₁ ∩ S₂) (T₁ ∪ T₂)).map _ from
          M.span_range_row_submatrix_eq_map (S₁ ∩ S₂) hT]
        exact mem_map_of_mem v.property.1), v.property.2⟩
  have hb : finrank K (LinearMap.range r1) ≤ finrank K K1 :=
    Submodule.finrank_mono fun _ ⟨v, e⟩ =>
      e ▸ hmem inter_subset_left subset_union_left inter_subset_left v
  have hc : finrank K (LinearMap.ker r1) ≤ finrank K K2 :=
    (LinearMap.finrank_range_of_inj (f := r2) fun u v huv => by
      ext ⟨j, hj | hj⟩
      · exact (congrFun (LinearMap.mem_ker.mp u.property) ⟨j, hj⟩).trans
          (congrFun (LinearMap.mem_ker.mp v.property) ⟨j, hj⟩).symm
      · exact congrFun huv ⟨j, hj⟩).symm.le.trans
      (Submodule.finrank_mono fun _ ⟨v, e⟩ =>
        e ▸ hmem inter_subset_right subset_union_right inter_subset_right v.val)
  have ha := LinearMap.finrank_range_add_finrank_ker r1
  omega

/-- **Cut-rank submodularity** ([OumSurvey2016, Sections 2.1 & 2.3]; cf. [Oum2005]) for any
(possibly asymmetric) square matrix `M` over a field `K`. -/
theorem cutRank_submodular [Finite ι] (M : Matrix ι ι K) (X Y : Set ι) :
    M.cutRank (X ∪ Y) + M.cutRank (X ∩ Y) ≤ M.cutRank X + M.cutRank Y := by
  simpa only [cutRank, compl_union, compl_inter] using
    M.blockRank_union_inter_add_inter_union_le X Y Xᶜ Yᶜ

/-- **Posimodularity** of cut-rank for symmetric matrices:
`M.cutRank (X \ Y) + M.cutRank (Y \ X) ≤ M.cutRank X + M.cutRank Y`. -/
theorem IsSymm.cutRank_sdiff_add_sdiff_le [Finite ι] {M : Matrix ι ι K} (hM : M.IsSymm)
    (X Y : Set ι) :
    M.cutRank (X \ Y) + M.cutRank (Y \ X) ≤ M.cutRank X + M.cutRank Y := by
  have hsub := M.cutRank_submodular X Yᶜ
  have h1 : (X ∪ Yᶜ)ᶜ = Y \ X := by
    rw [compl_union, compl_compl, inter_comm, sdiff_eq]
  rw [hM.cutRank_compl Y, ← hM.cutRank_compl (X ∪ Yᶜ), h1, ← sdiff_eq] at hsub
  omega

/-! ### Normalization, ground-set caps, and vertex-addition unit increment -/

/-- The cut-rank of the empty set is `0`. -/
@[simp]
theorem cutRank_empty [Finite ι] (M : Matrix ι ι K) : M.cutRank ∅ = 0 :=
  Nat.eq_zero_of_le_zero <| by simpa only [ncard_empty] using M.cutRank_le_ncard ∅

/-- The cut-rank of the full ground set is `0`. -/
@[simp]
theorem cutRank_univ [Finite ι] (M : Matrix ι ι K) : M.cutRank Set.univ = 0 := by
  rw [← M.cutRank_transpose_compl Set.univ, compl_univ, Mᵀ.cutRank_empty]

/-- The cut-rank of `X` is at most the size of its complement `Xᶜ`. -/
theorem cutRank_le_ncard_compl [Finite ι] (M : Matrix ι ι K) (X : Set ι) :
    M.cutRank X ≤ Xᶜ.ncard :=
  M.cutRank_transpose_compl X ▸ Mᵀ.cutRank_le_ncard Xᶜ

/-- Tautological `|ι| / 2` cut-rank cap on any finite ground set `ι`. -/
theorem two_mul_cutRank_le_card [Fintype ι] (M : Matrix ι ι K) (X : Set ι) :
    2 * M.cutRank X ≤ Fintype.card ι := by
  have h1 := M.cutRank_le_ncard X
  have h2 := M.cutRank_le_ncard_compl X
  have h3 : X.ncard + Xᶜ.ncard = Fintype.card ι := by
    rw [← ncard_union_eq disjoint_compl_right, union_compl_self, ncard_univ,
      Nat.card_eq_fintype_card]
  omega

/-- Pairwise disjoint blocks contained in `I` have cut-rank sum at most `|I|` (even when `M` is
the adjacency matrix of a larger `(N + S)`-vertex DAG). -/
theorem sum_cutRank_le_card_of_subset [Finite ι] (M : Matrix ι ι K) {α : Type*} (s : Finset α)
    (P : α → Finset ι) (I : Finset ι) (hd : (s : Set α).PairwiseDisjoint P)
    (hs : ∀ j ∈ s, P j ⊆ I) :
    ∑ j ∈ s, M.cutRank (P j : Set ι) ≤ I.card := by
  classical
  exact ((Finset.sum_le_sum fun j _ => by
      simpa only [Set.ncard_coe_finset] using M.cutRank_le_ncard (P j : Set ι)).trans_eq
    (Finset.card_biUnion hd).symm).trans (Finset.card_le_card (Finset.biUnion_subset.mpr hs))

/-- Pairwise disjoint subsets of `ι` have cut-rank sum at most `|ι|`. -/
theorem sum_cutRank_le_card [Fintype ι] (M : Matrix ι ι K) {α : Type*} (s : Finset α)
    (P : α → Finset ι) (hd : (s : Set α).PairwiseDisjoint P) :
    ∑ j ∈ s, M.cutRank (P j : Set ι) ≤ Fintype.card ι :=
  M.sum_cutRank_le_card_of_subset s P Finset.univ hd fun _ _ => Finset.subset_univ _

/-- Deleting a vertex (`none : Option ι`) does not increase cut-rank. -/
theorem cutRank_submatrix_some_le [Finite ι] (M : Matrix (Option ι) (Option ι) K)
    (X : Set (Option ι)) :
    (M.submatrix some some).cutRank (some ⁻¹' X) ≤ M.cutRank X := by
  rw [cutRank, cutRank, M.blockRank_submatrix (Option.some_injective ι) (Option.some_injective ι)]
  exact M.blockRank_mono (image_preimage_subset some X)
    (by simpa only [preimage_compl] using image_preimage_subset some Xᶜ)

/-- Adding one vertex (`none : Option ι`) increases cut-rank by at most `1`, regardless of its
fan-in or incident edges (gate-semantics blindness of graph adjacency cut-rank). -/
theorem cutRank_le_cutRank_submatrix_some_add_one [Finite ι] (M : Matrix (Option ι) (Option ι) K)
    (X : Set (Option ι)) :
    M.cutRank X ≤ (M.submatrix some some).cutRank (some ⁻¹' X) + 1 := by
  rw [cutRank, cutRank, M.blockRank_submatrix (Option.some_injective ι) (Option.some_injective ι)]
  have hEq : ∀ S : Set (Option ι), S \ (some '' (some ⁻¹' S)) ⊆ {none} := by
    rintro S (x | x) hx
    · exact mem_singleton none
    · exact absurd ⟨x, hx.1, rfl⟩ hx.2
  have hCard : ∀ S : Set (Option ι), (S \ (some '' (some ⁻¹' S))).ncard ≤ 1 := fun S =>
    (ncard_le_ncard (hEq S)).trans (by simp only [ncard_singleton, le_refl])
  by_cases hnone : none ∈ X
  · have hcompl : some '' (some ⁻¹' X)ᶜ = Xᶜ := by
      ext (x | x)
      · simp only [mem_image, mem_compl_iff, mem_preimage, reduceCtorEq, and_false, exists_false,
          hnone, not_true_eq_false]
      · simp only [mem_image, mem_compl_iff, mem_preimage, Option.some.injEq, exists_eq_right]
    rw [hcompl]
    exact (M.blockRank_le_add_ncard_sdiff Xᶜ (image_preimage_subset some X)).trans
      (Nat.add_le_add_left (hCard X) _)
  · have hsame : some '' (some ⁻¹' X) = X := by
      ext (x | x)
      · simp only [mem_image, mem_preimage, reduceCtorEq, and_false, exists_false, hnone]
      · simp only [mem_image, mem_preimage, Option.some.injEq, exists_eq_right]
    rw [hsame, ← M.blockRank_transpose X Xᶜ, ← M.blockRank_transpose X (some '' (some ⁻¹' X)ᶜ)]
    have hsub : some '' (some ⁻¹' X)ᶜ ⊆ Xᶜ := by
      simpa only [preimage_compl] using image_preimage_subset some Xᶜ
    have hdiff : (Xᶜ \ (some '' (some ⁻¹' X)ᶜ)).ncard ≤ 1 := by
      simpa only [preimage_compl] using hCard Xᶜ
    exact (Mᵀ.blockRank_le_add_ncard_sdiff X hsub).trans (Nat.add_le_add_left hdiff _)

/-! ### Bipartite block decomposition and systematic matroid connectivity -/

/-- Exact cut-rank decomposition of a block off-diagonal (bipartite) matrix `fromBlocks 0 B C 0`. -/
theorem cutRank_fromBlocks_zero [Finite m] [Finite n] (B : Matrix m n K) (C : Matrix n m K)
    (A : Set (m ⊕ n)) :
    (fromBlocks (0 : Matrix m m K) B C (0 : Matrix n n K)).cutRank A =
      B.blockRank (Sum.inl ⁻¹' A) (Sum.inr ⁻¹' Aᶜ) +
        C.blockRank (Sum.inr ⁻¹' A) (Sum.inl ⁻¹' Aᶜ) := by
  set M := fromBlocks (0 : Matrix m m K) B C (0 : Matrix n n K)
  set S₁ : Set m := Sum.inl ⁻¹' A
  set S₂ : Set n := Sum.inr ⁻¹' A
  set T₁ : Set m := Sum.inl ⁻¹' Aᶜ
  set T₂ : Set n := Sum.inr ⁻¹' Aᶜ
  have hA : A = (Sum.inl '' S₁) ∪ (Sum.inr '' S₂) := by
    ext (i | j)
    · simp only [mem_union, mem_image, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        exists_eq_right, or_false, mem_preimage, S₁]
    · simp only [mem_union, mem_image, Sum.inr.injEq, reduceCtorEq, and_false, exists_false,
        exists_eq_right, false_or, mem_preimage, S₂]
  have hB : M.blockRank (Sum.inl '' S₁) Aᶜ = B.blockRank S₁ T₂ := by
    rw [blockRank_eq_of_eq_zero_off M (Sum.inl '' S₁) (image_preimage_subset Sum.inr Aᶜ)]
    · rw [← M.blockRank_submatrix Sum.inl_injective Sum.inr_injective]
      rfl
    · rintro _ ⟨i, _, rfl⟩ (k | j) hj hj'
      · rfl
      · exact absurd ⟨j, hj, rfl⟩ hj'
  have hC : M.blockRank (Sum.inr '' S₂) Aᶜ = C.blockRank S₂ T₁ := by
    rw [blockRank_eq_of_eq_zero_off M (Sum.inr '' S₂) (image_preimage_subset Sum.inl Aᶜ)]
    · rw [← M.blockRank_submatrix Sum.inr_injective Sum.inl_injective]
      rfl
    · rintro _ ⟨j, _, rfl⟩ (i | k) hj hj'
      · exact absurd ⟨i, hj, rfl⟩ hj'
      · rfl
  refine le_antisymm ?_ ?_
  · rw [cutRank, ← hB, ← hC]
    change finrank K (blockRowSpan M A Aᶜ) ≤
      finrank K (blockRowSpan M (Sum.inl '' S₁) Aᶜ) +
        finrank K (blockRowSpan M (Sum.inr '' S₂) Aᶜ)
    have hsplit : blockRowSpan M A Aᶜ =
        blockRowSpan M (Sum.inl '' S₁) Aᶜ ⊔ blockRowSpan M (Sum.inr '' S₂) Aᶜ :=
      (congrArg (fun S => blockRowSpan M S Aᶜ) hA).trans (blockRowSpan_union_left M _ _ _)
    rw [hsplit]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (blockRowSpan M (Sum.inl '' S₁) Aᶜ) (blockRowSpan M (Sum.inr '' S₂) Aᶜ)
    omega
  · rw [cutRank, ← hB, ← hC]
    have hdisj : Disjoint (Sum.inr '' T₂ : Set (m ⊕ n)) (Sum.inl '' T₁) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ => by cases h1.trans h2.symm
    refine M.add_blockRank_le_of_disjoint (hA ▸ subset_union_left) (hA ▸ subset_union_right)
      hdisj ?_ ?_
    · rintro _ ⟨i, _, rfl⟩ (k | j) hj hj'
      · rfl
      · exact absurd ⟨j, hj, rfl⟩ hj'
    · rintro _ ⟨j, _, rfl⟩ (i | k) hj hj'
      · exact absurd ⟨i, hj, rfl⟩ hj'
      · rfl

/-- Column-space rank of a subset `S` of columns of `H : Matrix m n K`. -/
noncomputable def colRank (H : Matrix m n K) (S : Set n) : ℕ :=
  H.blockRank Set.univ S

/-- Linear matroid connectivity `λ_H(S) = rk(S) + rk(Sᶜ) - rk(univ)` of `H : Matrix m n K`. -/
noncomputable def colConnectivity (H : Matrix m n K) (S : Set n) : ℕ :=
  H.colRank S + H.colRank Sᶜ - H.colRank Set.univ

/-- Column-space connectivity is symmetric under complementation. -/
theorem colConnectivity_compl (H : Matrix m n K) (S : Set n) :
    H.colConnectivity Sᶜ = H.colConnectivity S := by
  simp only [colConnectivity, compl_compl, add_comm]

/-- Column-space rank is submodular on subsets of columns. -/
theorem colRank_submodular [Finite m] [Finite n] (H : Matrix m n K) (X Y : Set n) :
    H.colRank (X ∪ Y) + H.colRank (X ∩ Y) ≤ H.colRank X + H.colRank Y := by
  have h := Hᵀ.blockRank_union_inter_add_inter_union_le X Y Set.univ Set.univ
  simp only [inter_self, union_self, blockRank_transpose] at h
  exact h

/-- Column-space connectivity is submodular on subsets of columns over every field `K`. -/
theorem colConnectivity_submodular [Finite m] [Finite n] (H : Matrix m n K) (X Y : Set n) :
    H.colConnectivity (X ∪ Y) + H.colConnectivity (X ∩ Y) ≤
      H.colConnectivity X + H.colConnectivity Y := by
  have hsub1 := H.colRank_submodular X Y
  have hsub2 := H.colRank_submodular Xᶜ Yᶜ
  rw [← compl_inter, ← compl_union, add_comm (H.colRank (X ∩ Y)ᶜ)] at hsub2
  have hcov : ∀ S : Set n, H.colRank Set.univ ≤ H.colRank S + H.colRank Sᶜ := fun S => by
    have h1 := H.colRank_submodular S Sᶜ
    have h0 : H.colRank ∅ = 0 := by
      rw [colRank, ← blockRank_transpose]
      exact Nat.eq_zero_of_le_zero <| by simpa only [ncard_empty] using Hᵀ.blockRank_le_ncard ∅ _
    rw [union_compl_self, inter_compl_self, h0, add_zero] at h1
    exact h1
  have hU1 := hcov (X ∪ Y)
  have hU2 := hcov (X ∩ Y)
  have hUX := hcov X
  have hUY := hcov Y
  simp only [colConnectivity]
  omega

private theorem finrank_blockColKer_fromCols_one [Finite m] [DecidableEq m]
    (B : Matrix m n K) (A : Set (m ⊕ n)) :
    finrank K (blockColKer (fromCols (1 : Matrix m m K) B)ᵀ A
      (subset_univ (Sum.inl ⁻¹' A)ᶜ)) = (Sum.inl ⁻¹' A).ncard := by
  classical
  set H := fromCols (1 : Matrix m m K) B
  set Y : Set m := Sum.inl ⁻¹' A
  have := Fintype.ofFinite m
  have := Fintype.ofFinite Y
  have hmemRow : ∀ v : ↥(Set.univ : Set m) → K,
      (∀ k : ↥Yᶜ, v ⟨k.val, trivial⟩ = 0) → v ∈ blockRowSpan Hᵀ A Set.univ := fun v hv => by
    have hv_eq : v = ∑ i : Y, v ⟨i.val, trivial⟩ •
        (Hᵀ.submatrix ((↑) : A → m ⊕ n) ((↑) : ↥(Set.univ : Set m) → m)).row
          ⟨Sum.inl i.val, i.property⟩ := by
      ext ⟨k, _⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply, submatrix_apply,
        transpose_apply, fromCols_apply_inl, Matrix.one_apply, H]
      by_cases hk : k ∈ Y
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp only [↓reduceIte, mul_one]
        · intro i _ hik
          have hne : k ≠ i.val := fun e => hik (Subtype.ext e.symm)
          simp only [hne, ↓reduceIte, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [hv ⟨k, hk⟩, Finset.sum_eq_zero]
        intro i _
        have hne : k ≠ i.val := fun e => hk (e ▸ i.property)
        simp only [hne, ↓reduceIte, mul_zero]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨_, rfl⟩)
  let e : blockColKer Hᵀ A (subset_univ Yᶜ) ≃ₗ[K] (Y → K) :=
    { toFun := fun v i => v.val ⟨i.val, trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun k => if h : k.val ∈ Y then w ⟨k.val, h⟩ else 0,
          ⟨hmemRow _ fun k => dite_eq_right (show k.val ∉ Y from k.property),
            LinearMap.mem_ker.mpr <| funext fun k =>
              dite_eq_right (show k.val ∉ Y from k.property)⟩⟩
      left_inv := fun v => Subtype.ext <| funext fun ⟨k, _⟩ => by
        dsimp only
        by_cases hk : k ∈ Y
        · exact dite_eq_left hk
        · exact (dite_eq_right hk).trans
            (congrFun (LinearMap.mem_ker.mp v.property.2) ⟨k, hk⟩).symm
      right_inv := fun w => funext fun i => dite_eq_left i.property }
  rw [e.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Column-space rank of `A ⊆ m ⊕ n` in the systematic matrix `[I_m | B]` equals
`|inl ⁻¹' A| + B.blockRank (inl ⁻¹' Aᶜ) (inr ⁻¹' A)`. -/
theorem colRank_fromCols_one [Finite m] [Finite n] [DecidableEq m]
    (B : Matrix m n K) (A : Set (m ⊕ n)) :
    (fromCols (1 : Matrix m m K) B).colRank A =
      (Sum.inl ⁻¹' A).ncard + B.blockRank (Sum.inl ⁻¹' Aᶜ) (Sum.inr ⁻¹' A) := by
  set H := fromCols (1 : Matrix m m K) B
  set Y : Set m := Sum.inl ⁻¹' A
  set X : Set n := Sum.inr ⁻¹' A
  have hH : H.colRank A = Hᵀ.blockRank A Set.univ := (H.blockRank_transpose Set.univ A).symm
  have hker := blockRank_add_finrank_blockColKer Hᵀ A (subset_univ Yᶜ)
  have hB : Hᵀ.blockRank A Yᶜ = B.blockRank Yᶜ X := by
    rw [← B.blockRank_transpose Yᶜ X, blockRank, blockRank]
    have hspan : span K (range (Hᵀ.submatrix ((↑) : A → m ⊕ n) ((↑) : ↥Yᶜ → m)).row) =
        span K (range (Bᵀ.submatrix ((↑) : X → n) ((↑) : ↥Yᶜ → m)).row) := by
      refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
      · rintro _ ⟨⟨(i | j), hmem⟩, rfl⟩
        · have h0 : (Hᵀ.submatrix ((↑) : A → m ⊕ n) ((↑) : ↥Yᶜ → m)).row ⟨Sum.inl i, hmem⟩ = 0 := by
            ext ⟨k, hk⟩
            have hki : k ≠ i := fun e => hk (e ▸ hmem)
            exact Matrix.one_apply_ne hki
          rw [h0]
          exact Submodule.zero_mem _
        · exact subset_span ⟨⟨j, hmem⟩, rfl⟩
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact subset_span ⟨⟨Sum.inr j, hj⟩, rfl⟩
    rw [hspan]
  have hfin := finrank_blockColKer_fromCols_one B A
  have hY' : Yᶜ = Sum.inl ⁻¹' Aᶜ := rfl
  rw [hH, ← hker, hB, hfin, hY', add_comm]

/-- **Systematic matroid connectivity equals bipartite cut-rank** ([Oum2022, Section 1, p. 3];
originally introduced for binary matroids in [Oum2005]) over every field `K`: the unshifted linear
matroid connectivity of `[I_m | B]` equals the cut-rank of `fromBlocks 0 B Bᵀ 0`. -/
theorem colConnectivity_fromCols_one_eq_cutRank [Finite m] [Finite n] [DecidableEq m]
    (B : Matrix m n K) (A : Set (m ⊕ n)) :
    (fromCols (1 : Matrix m m K) B).colConnectivity A =
      (fromBlocks (0 : Matrix m m K) B Bᵀ (0 : Matrix n n K)).cutRank A := by
  have hA := colRank_fromCols_one B A
  have hAc := colRank_fromCols_one B Aᶜ
  have hU := colRank_fromCols_one B Set.univ
  have hU0 : B.blockRank (Sum.inl ⁻¹' (Set.univ : Set (m ⊕ n))ᶜ)
      (Sum.inr ⁻¹' (Set.univ : Set (m ⊕ n))) = 0 := by
    rw [compl_univ, preimage_empty]
    exact Nat.eq_zero_of_le_zero <| by simpa only [ncard_empty] using B.blockRank_le_ncard ∅ _
  rw [preimage_univ, hU0, add_zero] at hU
  have hcard : (Sum.inl ⁻¹' A).ncard + (Sum.inl ⁻¹' Aᶜ).ncard = (Set.univ : Set m).ncard := by
    rw [preimage_compl, ← ncard_union_eq disjoint_compl_right, union_compl_self]
  rw [colConnectivity, hA, hAc, hU, compl_compl, cutRank_fromBlocks_zero,
    B.blockRank_transpose (Sum.inl ⁻¹' Aᶜ) (Sum.inr ⁻¹' A)]
  omega

end Matrix
