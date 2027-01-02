/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.ShrunkSubspace
public import CslibFrontier.Init
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker -- shake: keep
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolynomialDegree

/-!
# Second generalized Wong sequences and rank-augmenting blow-up shifts

This module formalizes the second generalized Wong sequence `wongSeq B A₀` of a matrix tuple
`B : ι → Matrix α α K` relative to `A₀ : Matrix α α K`, its stabilization within `|α|` steps,
its shrunk-subspace characterization (IKQS Lemma 9 / IQS Fact 2.1), an elementary
polynomial-minor proof of the two-matrix pencil rank criterion (IKQS Fact 11 / IQS Fact 2.2)
requiring no Kronecker-Weierstrass normal form, the IQS 2017 Algorithm 2 augmenting shift step
into `B^{[d * d']}`, and the concrete `3 × 3` skew-symmetric separation witness
(`maxRank = 2`, `ncRank = 3`, `blowUpRank 2 2 = 6`).

## Main definitions

* `Cslib.NoncommutativeRank.wongSeq`: the second generalized Wong sequence `W_0 = ⊥`,
  `W_{k+1} = imageSubspace B (W_k.comap A₀.mulVecLin)`.
* `Cslib.NoncommutativeRank.wongSeqLimit`: the stabilized Wong limit `wongSeq B A₀ |α|`.
* `Cslib.NoncommutativeRank.skewSym3`: the standard basis of `3 × 3` skew-symmetric matrices.

## Main results

* `Cslib.NoncommutativeRank.wongSeq_mono`, `Cslib.NoncommutativeRank.wongSeq_stabilize`,
  `Cslib.NoncommutativeRank.imageSubspace_comap_wongSeqLimit`: monotonicity and stabilization of
  `wongSeq` by step `|α|`.
* `Cslib.NoncommutativeRank.isShrunkSubspace_comap_wongSeqLimit`,
  `Cslib.NoncommutativeRank.wongSeqLimit_le_range_iff`: IKQS Lemma 9 / IQS Fact 2.1
  ([IvanyosKarpinskiQiaoSantha2015, Lemma 9, arXiv:1307.6429v2 p. 8];
  [IvanyosQiaoSubrahmanyam2017, Fact 2.1, arXiv:1508.00690v2 p. 9]).
* `Cslib.NoncommutativeRank.exists_add_smul_rank_gt_of_not_wongSeqLimit_le`,
  `Cslib.NoncommutativeRank.exists_add_smul_rank_gt_iff_not_wongSeqLimit_le`: elementary
  polynomial-minor proof of IKQS Fact 11 / IQS Fact 2.2
  ([IvanyosKarpinskiQiaoSantha2015, Fact 11, arXiv:1307.6429v2 p. 10];
  [IvanyosQiaoSubrahmanyam2017, Fact 2.2, arXiv:1508.00690v2 p. 9]).
* `Cslib.NoncommutativeRank.exists_blowUp_rank_gt_of_not_wongSeqLimit_le`: IQS 2017 Algorithm 2
  augmenting shift step ([IvanyosQiaoSubrahmanyam2017, Algorithm 2 and Theorem 5.10,
  arXiv:1508.00690v2 pp. 18-20]).
* `Cslib.NoncommutativeRank.maxRank_skewSym3`, `Cslib.NoncommutativeRank.ncRank_skewSym3`,
  `Cslib.NoncommutativeRank.blowUpRank_skewSym3_two`: concrete `3 × 3` skew-symmetric witness.

## References

* [G. Ivanyos, M. Karpinski, Y. Qiao, and M. Santha, *Generalized Wong sequences and their
  applications to Edmonds' problems*][IvanyosKarpinskiQiaoSantha2015], J. Comput. Syst. Sci.
  81(7):1373-1386, 2015 (arXiv:1307.6429v2).
* [G. Ivanyos, Y. Qiao, and K. V. Subrahmanyam, *Non-commutative Edmonds' problem and matrix
  semi-invariants*][IvanyosQiaoSubrahmanyam2017], Comput. Complexity 26(3):717-763, 2017
  (arXiv:1508.00690v2).

## Attribution

Builds read-only on `CslibFrontier/Foundations/LinearAlgebra/Matrix/Kronecker.lean` (Karn Seth),
`CslibFrontier/Foundations/LinearAlgebra/Matrix/KroneckerRank.lean` (Samuel Schlesinger),
`CslibFrontier/Foundations/LinearAlgebra/Matrix/PolynomialDegree.lean` (Mayank Rathee),
`CslibFrontier/Foundations/Algebra/Polynomial/RootCount.lean` (Erik Demaine, Samuel Schlesinger),
and `CslibFrontier/Foundations/LinearAlgebra/FinrankMap.lean` (Daniel M. Borkhus).
-/

public section

namespace Cslib.NoncommutativeRank

open Matrix Polynomial
open scoped BigOperators Kronecker

/-! ### Second generalized Wong sequence: monotonicity and stabilization -/

section WongBasics

variable {K : Type*} [Field K] {ι α : Type*} [Fintype α]

/-- The `k`-th subspace of the second generalized Wong sequence of `B` with respect to `A₀`:
`W_0 = ⊥`, `W_{k+1} = B(A₀⁻¹(W_k))`. -/
def wongSeq (B : ι → Matrix α α K) (A₀ : Matrix α α K) : ℕ → Submodule K (α → K)
  | 0 => ⊥
  | k + 1 => imageSubspace B ((wongSeq B A₀ k).comap A₀.mulVecLin)

/-- Base case `wongSeq B A₀ 0 = ⊥`. -/
@[simp, scoped grind =]
theorem wongSeq_zero (B : ι → Matrix α α K) (A₀ : Matrix α α K) :
    wongSeq B A₀ 0 = ⊥ := by
  rw [wongSeq]

/-- Step equation `wongSeq B A₀ (k + 1) = imageSubspace B ((wongSeq B A₀ k).comap A₀.mulVecLin)`. -/
@[simp, scoped grind =]
theorem wongSeq_succ (B : ι → Matrix α α K) (A₀ : Matrix α α K) (k : ℕ) :
    wongSeq B A₀ (k + 1) = imageSubspace B ((wongSeq B A₀ k).comap A₀.mulVecLin) := by
  rw [wongSeq]

/-- The stabilized limit `wongSeq B A₀ |α|` of the second generalized Wong sequence. -/
def wongSeqLimit (B : ι → Matrix α α K) (A₀ : Matrix α α K) : Submodule K (α → K) :=
  wongSeq B A₀ (Fintype.card α)

/-- Defining equation for `wongSeqLimit`. -/
@[scoped grind =]
theorem wongSeqLimit_eq (B : ι → Matrix α α K) (A₀ : Matrix α α K) :
    wongSeqLimit B A₀ = wongSeq B A₀ (Fintype.card α) := by
  rw [wongSeqLimit]

/-- `wongSeq B A₀` is monotonically increasing. -/
theorem wongSeq_mono (B : ι → Matrix α α K) (A₀ : Matrix α α K) : Monotone (wongSeq B A₀) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wongSeq_succ, wongSeq_succ]
    exact imageSubspace_mono B (Submodule.comap_mono ih)

/-- Once two consecutive Wong subspaces coincide, all subsequent terms remain equal. -/
theorem wongSeq_eq_of_eq_succ (B : ι → Matrix α α K) (A₀ : Matrix α α K) {k : ℕ}
    (hk : wongSeq B A₀ (k + 1) = wongSeq B A₀ k) (j : ℕ) :
    wongSeq B A₀ (k + j) = wongSeq B A₀ k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, wongSeq_succ, ih, ← wongSeq_succ, hk]

/-- Strictly increasing Wong subspaces increase in dimension by at least `1` per step. -/
private theorem le_finrank_wongSeq_of_ne (B : ι → Matrix α α K) (A₀ : Matrix α α K) {k : ℕ}
    (hne : ∀ j < k, wongSeq B A₀ (j + 1) ≠ wongSeq B A₀ j) :
    k ≤ Module.finrank K (wongSeq B A₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))
    have hlt : wongSeq B A₀ k < wongSeq B A₀ (k + 1) :=
      lt_of_le_of_ne (wongSeq_mono B A₀ (Nat.le_succ k)) (hne k (Nat.lt_succ_self k)).symm
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- The second generalized Wong sequence stabilizes by step `|α|`. -/
theorem wongSeq_stabilize (B : ι → Matrix α α K) (A₀ : Matrix α α K) {k : ℕ}
    (hk : Fintype.card α ≤ k) :
    wongSeq B A₀ k = wongSeqLimit B A₀ := by
  have hex : ∃ m ≤ Fintype.card α, wongSeq B A₀ (m + 1) = wongSeq B A₀ m := by
    by_contra h
    push Not at h
    have hge := le_finrank_wongSeq_of_ne B A₀ (k := Fintype.card α + 1)
      (fun j hj => h j (Nat.lt_succ_iff.mp hj))
    have hle : Module.finrank K (wongSeq B A₀ (Fintype.card α + 1)) ≤ Fintype.card α := by
      simpa [Module.finrank_fintype_fun_eq_card] using
        Submodule.finrank_le (wongSeq B A₀ (Fintype.card α + 1))
    omega
  obtain ⟨m, hmle, hmeq⟩ := hex
  have h1 : wongSeq B A₀ k = wongSeq B A₀ m := by
    have heq : k = m + (k - m) := by omega
    rw [heq, wongSeq_eq_of_eq_succ B A₀ hmeq]
  have h2 : wongSeqLimit B A₀ = wongSeq B A₀ m := by
    have heq : Fintype.card α = m + (Fintype.card α - m) := by omega
    rw [wongSeqLimit_eq, heq, wongSeq_eq_of_eq_succ B A₀ hmeq]
  exact h1.trans h2.symm

/-- Every term of the Wong sequence is contained in `wongSeqLimit B A₀`. -/
theorem wongSeq_le_wongSeqLimit (B : ι → Matrix α α K) (A₀ : Matrix α α K) (k : ℕ) :
    wongSeq B A₀ k ≤ wongSeqLimit B A₀ := by
  by_cases hk : k ≤ Fintype.card α
  · exact wongSeq_mono B A₀ hk
  · rw [wongSeq_stabilize B A₀ (le_of_not_ge hk)]

/-- Fixed-point equation `B(A₀⁻¹(wongSeqLimit B A₀)) = wongSeqLimit B A₀`. -/
@[simp, scoped grind =]
theorem imageSubspace_comap_wongSeqLimit (B : ι → Matrix α α K) (A₀ : Matrix α α K) :
    imageSubspace B ((wongSeqLimit B A₀).comap A₀.mulVecLin) = wongSeqLimit B A₀ := by
  rw [wongSeqLimit_eq, ← wongSeq_succ, wongSeq_stabilize B A₀ (Nat.le_succ _), wongSeqLimit_eq]

end WongBasics

/-! ### IKQS Lemma 9 / IQS Fact 2.1: shrunk-subspace equivalence -/

section IKQSLemma9

variable {K : Type*} [Field K] {ι α : Type*} [Fintype α]

/-- Rank-nullity identity for the preimage `W.comap A₀.mulVecLin` whenever `W ≤ range A₀`. -/
private theorem finrank_comap_of_le_range (A₀ : Matrix α α K) {W : Submodule K (α → K)}
    (hW : W ≤ LinearMap.range A₀.mulVecLin) :
    Module.finrank K (W.comap A₀.mulVecLin) =
      Module.finrank K W + (Fintype.card α - A₀.rank) := by
  set U := W.comap A₀.mulVecLin
  have hmap : U.map A₀.mulVecLin = W := by
    refine le_antisymm (Submodule.map_comap_le _ _) fun w hw => ?_
    obtain ⟨v, hv⟩ := hW hw
    exact ⟨v, by simpa [U, hv] using hw, hv⟩
  have hker_le : LinearMap.ker A₀.mulVecLin ≤ U := fun v hv => by
    change A₀ *ᵥ v ∈ W
    rw [show A₀ *ᵥ v = 0 from hv]
    exact W.zero_mem
  have hrn1 := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker A₀.mulVecLin U
  have hrn2 := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
  rw [hmap, inf_eq_right.mpr hker_le] at hrn1
  rw [A₀.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hrn2
  omega

/-- Forward direction of IKQS Lemma 9 / IQS Fact 2.1 (with explicit witness): if
`wongSeqLimit B A₀ ≤ range A₀`, then `(wongSeqLimit B A₀).comap A₀.mulVecLin` is an
`(|α| - A₀.rank)`-shrunk subspace of `B`. -/
theorem isShrunkSubspace_comap_wongSeqLimit (B : ι → Matrix α α K) (A₀ : Matrix α α K)
    (h : wongSeqLimit B A₀ ≤ LinearMap.range A₀.mulVecLin) :
    IsShrunkSubspace B (Fintype.card α - A₀.rank) ((wongSeqLimit B A₀).comap A₀.mulVecLin) := by
  rw [isShrunkSubspace_iff, imageSubspace_comap_wongSeqLimit, finrank_comap_of_le_range A₀ h]

/-- **IKQS Lemma 9 / IQS Fact 2.1** ([IvanyosKarpinskiQiaoSantha2015, Lemma 9, p. 8];
[IvanyosQiaoSubrahmanyam2017, Fact 2.1, p. 9]): when `A₀ ∈ span B`, the second Wong limit lies in
`range A₀` if and only if `B` has an `(|α| - A₀.rank)`-shrunk subspace. -/
theorem wongSeqLimit_le_range_iff {B : ι → Matrix α α K} {A₀ : Matrix α α K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range B)) :
    wongSeqLimit B A₀ ≤ LinearMap.range A₀.mulVecLin ↔
      HasShrunkSubspace B (Fintype.card α - A₀.rank) := by
  rw [hasShrunkSubspace_iff]
  constructor
  · intro h
    exact ⟨_, isShrunkSubspace_comap_wongSeqLimit B A₀ h⟩
  · rintro ⟨U, hU⟩
    rw [isShrunkSubspace_iff] at hU
    have hmap_le : U.map A₀.mulVecLin ≤ imageSubspace B U :=
      map_le_imageSubspace_of_mem_span hA₀ U
    have hrnU := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker A₀.mulVecLin U
    have hrnA := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
    rw [A₀.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hrnA
    have hker_inj := Submodule.finrank_mono (inf_le_right : U ⊓ LinearMap.ker A₀.mulVecLin ≤ _)
    have hfin_le := Submodule.finrank_mono hmap_le
    have hmap_eq : U.map A₀.mulVecLin = imageSubspace B U :=
      Submodule.eq_of_le_of_finrank_eq hmap_le (by omega)
    have hker_le : LinearMap.ker A₀.mulVecLin ≤ U := by
      have hker_fin : Module.finrank K ↥(U ⊓ LinearMap.ker A₀.mulVecLin) =
          Module.finrank K (LinearMap.ker A₀.mulVecLin) := by omega
      exact (Submodule.eq_of_le_of_finrank_eq inf_le_right hker_fin) ▸ inf_le_left
    have hwong_le : ∀ k, wongSeq B A₀ k ≤ imageSubspace B U := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [wongSeq_succ]
        refine imageSubspace_mono B fun v hv => ?_
        obtain ⟨u, hu, huv⟩ := (hmap_eq ▸ ih hv : A₀ *ᵥ v ∈ U.map A₀.mulVecLin)
        have hdiff : v - u ∈ LinearMap.ker A₀.mulVecLin := by
          change A₀ *ᵥ (v - u) = 0
          have huv' : A₀ *ᵥ u = A₀ *ᵥ v := huv
          rw [Matrix.mulVec_sub, huv', sub_self]
        simpa [sub_add_cancel] using U.add_mem (hker_le hdiff) hu
    exact (hwong_le (Fintype.card α)).trans (hmap_eq ▸ LinearMap.map_le_range)

end IKQSLemma9

/-! ### Wong augmenting chains and IKQS Fact 11 / IQS Fact 2.2 -/

section WongChainAndFact11

variable {K : Type*} [Field K] {ι α : Type*} [Fintype α]

/-- A length-`l` Wong pre-chain for `(B, A₀)`: `v 0 ∈ ker A₀` and
`A₀ *ᵥ v (j + 1) = B (seq j) *ᵥ v j` for `j + 1 < l`. -/
private structure WongPreChain (B : ι → Matrix α α K) (A₀ : Matrix α α K) (l : ℕ) where
  hl : 0 < l
  seq : Fin l → ι
  vec : Fin l → α → K
  ker_zero : A₀ *ᵥ vec ⟨0, hl⟩ = 0
  step : ∀ (j : ℕ) (hj : j + 1 < l),
    A₀ *ᵥ vec ⟨j + 1, hj⟩ = B (seq ⟨j, Nat.lt_of_succ_lt hj⟩) *ᵥ vec ⟨j, Nat.lt_of_succ_lt hj⟩

/-- Terminal output vector `B (seq (l - 1)) *ᵥ vec (l - 1)` of a Wong pre-chain. -/
private def WongPreChain.out {B : ι → Matrix α α K} {A₀ : Matrix α α K} {l : ℕ}
    (c : WongPreChain B A₀ l) : α → K :=
  B (c.seq ⟨l - 1, Nat.sub_lt c.hl one_pos⟩) *ᵥ c.vec ⟨l - 1, Nat.sub_lt c.hl one_pos⟩

/-- Every step of a Wong pre-chain lies in the corresponding Wong subspace. -/
private theorem WongPreChain.out_mem_wongSeq {B : ι → Matrix α α K} {A₀ : Matrix α α K} {l : ℕ}
    (c : WongPreChain B A₀ l) : c.out ∈ wongSeq B A₀ l := by
  have hmem : ∀ (j : ℕ) (hj : j < l),
      B (c.seq ⟨j, hj⟩) *ᵥ c.vec ⟨j, hj⟩ ∈ wongSeq B A₀ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [wongSeq_succ]
      exact mulVec_mem_imageSubspace (c.seq ⟨0, hj⟩) (by simp [c.ker_zero])
    | succ j ih =>
      intro hj
      rw [wongSeq_succ]
      refine mulVec_mem_imageSubspace (c.seq ⟨j + 1, hj⟩) ?_
      change A₀ *ᵥ c.vec ⟨j + 1, hj⟩ ∈ wongSeq B A₀ (j + 1)
      rw [c.step j hj]
      exact ih (Nat.lt_of_succ_lt hj)
  have hsub : l - 1 + 1 = l := Nat.sub_add_cancel c.hl
  simpa [WongPreChain.out, hsub] using hmem (l - 1) (Nat.sub_lt c.hl one_pos)

/-- Extend a length-`l` Wong pre-chain by one step `(i, x)` with `A₀ *ᵥ x = c.out`. -/
private def WongPreChain.snoc {B : ι → Matrix α α K} {A₀ : Matrix α α K} {l : ℕ}
    (c : WongPreChain B A₀ l) (i : ι) (x : α → K) (hx : A₀ *ᵥ x = c.out) :
    WongPreChain B A₀ (l + 1) where
  hl := Nat.succ_pos l
  seq := Fin.snoc c.seq i
  vec := Fin.snoc c.vec x
  ker_zero := by
    have h0 : (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) = (⟨0, c.hl⟩ : Fin l).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact c.ker_zero
  step j hj := by
    by_cases hjl : j + 1 < l
    · have h1 : (⟨j + 1, hj⟩ : Fin (l + 1)) = (⟨j + 1, hjl⟩ : Fin l).castSucc := rfl
      have h2 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (l + 1)) =
          (⟨j, Nat.lt_of_succ_lt hjl⟩ : Fin l).castSucc := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact c.step j hjl
    · have h1 : (⟨j + 1, hj⟩ : Fin (l + 1)) = Fin.last l := Fin.ext (show j + 1 = l by omega)
      have h2 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (l + 1)) =
          (⟨l - 1, Nat.sub_lt c.hl one_pos⟩ : Fin l).castSucc :=
        Fin.ext (show j = l - 1 by omega)
      rw [h1, h2, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hx

/-- As long as all earlier Wong subspaces lie in `range A₀`, `wongSeq B A₀ k` is spanned by
outputs of Wong pre-chains of length `≤ k`. -/
private theorem wongSeq_le_span_preChain (B : ι → Matrix α α K) (A₀ : Matrix α α K) :
    ∀ k, (∀ j < k, wongSeq B A₀ j ≤ LinearMap.range A₀.mulVecLin) →
      wongSeq B A₀ k ≤ Submodule.span K
        {y | ∃ l ≤ k, ∃ c : WongPreChain B A₀ l, y = c.out}
  | 0, _ => by simp
  | k + 1, hle => by
    have hih := wongSeq_le_span_preChain B A₀ k (fun j hj => hle j (Nat.lt_succ_of_lt hj))
    rw [wongSeq_succ, imageSubspace_le_iff]
    rintro i _ ⟨x, hx, rfl⟩
    let S := Submodule.span K {y | ∃ l ≤ k + 1, ∃ c : WongPreChain B A₀ l, y = c.out}
    have hgen : ∀ y ∈ Submodule.span K {y | ∃ l ≤ k, ∃ c : WongPreChain B A₀ l, y = c.out},
        ∃ z : α → K, A₀ *ᵥ z = y ∧ B i *ᵥ z ∈ S := by
      intro y hy
      refine Submodule.span_induction
        (motive := fun y _ => ∃ z : α → K, A₀ *ᵥ z = y ∧ B i *ᵥ z ∈ S) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨l, hlk, c, rfl⟩
        obtain ⟨z, hz⟩ := hle k (Nat.lt_succ_self k) (wongSeq_mono B A₀ hlk c.out_mem_wongSeq)
        refine ⟨z, hz, Submodule.subset_span ⟨l + 1, Nat.succ_le_succ hlk, c.snoc i z hz, ?_⟩⟩
        change B i *ᵥ z =
          B (Fin.snoc (α := fun _ => ι) c.seq i (Fin.last l)) *ᵥ
            Fin.snoc (α := fun _ => α → K) c.vec z (Fin.last l)
        simp
      · exact ⟨0, by simp, by simp⟩
      · rintro _ _ _ _ ⟨z₁, hz₁, hB₁⟩ ⟨z₂, hz₂, hB₂⟩
        exact ⟨z₁ + z₂, by rw [Matrix.mulVec_add, hz₁, hz₂],
          (Matrix.mulVec_add (B i) z₁ z₂).symm ▸ S.add_mem hB₁ hB₂⟩
      · rintro r _ _ ⟨z, hz, hB⟩
        exact ⟨r • z, by rw [Matrix.mulVec_smul, hz],
          (Matrix.mulVec_smul (B i) r z).symm ▸ S.smul_mem r hB⟩
    obtain ⟨z, hz, hBz⟩ := hgen _ (hih hx)
    let c1 : WongPreChain B A₀ 1 :=
      { hl := one_pos, seq := fun _ => i, vec := fun _ => x - z,
        ker_zero := by rw [Matrix.mulVec_sub, hz, Matrix.mulVecLin_apply, sub_self],
        step := fun _ hj => absurd hj (by omega) }
    have hBxz : B i *ᵥ (x - z) ∈ S :=
      Submodule.subset_span ⟨1, Nat.succ_le_succ (Nat.zero_le k), c1, rfl⟩
    have hsplit : B i *ᵥ x = B i *ᵥ (x - z) + B i *ᵥ z := by
      rw [← Matrix.mulVec_add, sub_add_cancel]
    change B i *ᵥ x ∈ S
    rw [hsplit]
    exact S.add_mem hBxz hBz

/-- Whenever `wongSeq B A₀ k ≰ range A₀`, there is a Wong pre-chain of length `l ≤ k` whose
terminal output escapes `range A₀`. -/
private theorem exists_escaping_wongPreChain (B : ι → Matrix α α K) (A₀ : Matrix α α K)
    {k : ℕ} (hnot : ¬ wongSeq B A₀ k ≤ LinearMap.range A₀.mulVecLin) :
    ∃ l ≤ k, ∃ c : WongPreChain B A₀ l, c.out ∉ LinearMap.range A₀.mulVecLin := by
  classical
  have hex : ∃ m, ¬ wongSeq B A₀ m ≤ LinearMap.range A₀.mulVecLin := ⟨k, hnot⟩
  let m := Nat.find hex
  have hm_not : ¬ wongSeq B A₀ m ≤ LinearMap.range A₀.mulVecLin := Nat.find_spec hex
  have hm_le : m ≤ k := Nat.find_min' hex hnot
  have hprev : ∀ j < m, wongSeq B A₀ j ≤ LinearMap.range A₀.mulVecLin := fun j hj =>
    not_not.mp (Nat.find_min hex hj)
  have hspan := wongSeq_le_span_preChain B A₀ m hprev
  by_contra hall
  push Not at hall
  have hle : Submodule.span K {y | ∃ l ≤ m, ∃ c : WongPreChain B A₀ l, y = c.out} ≤
      LinearMap.range A₀.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hlm, c, rfl⟩
    exact hall l (hlm.trans hm_le) c
  exact hm_not (hspan.trans hle)

/-- Telescoping polynomial-vector identity for a single-matrix Wong pre-chain:
`(A₀ - t • C) *ᵥ (∑ j, t ^ j • v_j) = -(t ^ l) • c.out`. -/
private theorem wongChain_telescope (A₀ C : Matrix α α K) {l : ℕ}
    (c : WongPreChain (fun _ : Unit => C) A₀ l) (t : K) :
    (A₀ - t • C) *ᵥ (∑ j : Fin l, t ^ j.val • c.vec j) = -(t ^ l) • c.out := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.hl.ne'
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.smul_sum]
  simp_rw [Matrix.mulVec_smul, smul_smul]
  have h1 : ∑ j : Fin (k + 1), t ^ j.val • (A₀ *ᵥ c.vec j) =
      ∑ j : Fin k, t ^ (j.val + 1) • (C *ᵥ c.vec j.castSucc) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [show c.vec 0 = c.vec ⟨0, c.hl⟩ from rfl, c.ker_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ]
    rw [show c.vec j.succ = c.vec ⟨j.val + 1, j.succ.isLt⟩ from rfl, c.step j.val j.succ.isLt]
    rfl
  have h2 : ∑ j : Fin (k + 1), (t * t ^ j.val) • (C *ᵥ c.vec j) =
      ∑ j : Fin k, t ^ (j.val + 1) • (C *ᵥ c.vec j.castSucc) + t ^ (k + 1) • c.out := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_castSucc, ← pow_succ']
    · rw [Fin.val_last, ← pow_succ']
      rfl
  rw [h1, h2, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]

/-- **Elementary polynomial-minor proof of IKQS Fact 11 / IQS Fact 2.2**
([IvanyosKarpinskiQiaoSantha2015, Fact 11, p. 10]; [IvanyosQiaoSubrahmanyam2017, Fact 2.2, p. 9]):
if the second Wong sequence for the single matrix `C` relative to `A₀` escapes `range A₀` and
`A₀.rank + 1 < |K|`, then `A₀ + t • C` has rank strictly greater than `A₀.rank` for some `t ∈ K`. -/
theorem exists_add_smul_rank_gt_of_not_wongSeqLimit_le (A₀ C : Matrix α α K)
    (hnot : ¬ wongSeqLimit (fun _ : Unit => C) A₀ ≤ LinearMap.range A₀.mulVecLin)
    (hcard : ((A₀.rank + 1 : ℕ) : ℕ∞) < ENat.card K) :
    ∃ t : K, A₀.rank < (A₀ + t • C).rank := by
  obtain ⟨l, _, c, hescape⟩ := exists_escaping_wongPreChain (fun _ : Unit => C) A₀ hnot
  obtain ⟨w, hli⟩ := linearIndependent_snoc_of_not_mem_range A₀ hescape
  let col0 : Fin (A₀.rank + 1) → (α → K) := Fin.snoc (fun j => A₀ *ᵥ w j) c.out
  let col1 : Fin (A₀.rank + 1) → (α → K) := Fin.snoc (fun j => C *ᵥ w j) 0
  let B0 : Matrix α (Fin (A₀.rank + 1)) K := Matrix.of fun x k => col0 k x
  obtain ⟨row', hdet0'⟩ :=
    exists_row_submatrix_det_ne_zero B0 ((show B0.col = col0 from rfl) ▸ hli)
  let d : Fin (A₀.rank + 1) → ℕ := Fin.snoc (fun _ => 1) 0
  let N : Matrix (Fin (A₀.rank + 1)) (Fin (A₀.rank + 1)) K[X] := Matrix.of fun a k =>
    if k.val < A₀.rank then
      Polynomial.C (col0 k (row' a)) - Polynomial.C (col1 k (row' a)) * Polynomial.X
    else Polynomial.C (col0 k (row' a))
  have hp_deg : N.det.natDegree ≤ A₀.rank := by
    simpa [Fin.sum_univ_castSucc, d] using Cslib.ForMathlib.Matrix.natDegree_det_le_sum N d
      fun a k => Fin.lastCases (by simp [N, d]) (fun j => by
        simp only [N, d, Matrix.of_apply, Fin.val_castSucc, j.isLt, ↓reduceIte, Fin.snoc_castSucc]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))) k
  have hp0 : (Polynomial.evalRingHom 0) N.det ≠ 0 := by
    have hmap0 : (Polynomial.evalRingHom 0).mapMatrix N = B0.submatrix row' id :=
      Matrix.ext fun a k =>
        Fin.lastCases (by simp [N, B0]) (fun j => by simp [N, B0, j.isLt]) k
    exact (RingHom.map_det (Polynomial.evalRingHom 0) N).symm ▸ hmap0.symm ▸ hdet0'
  have hq_deg : (Polynomial.X * N.det).natDegree ≤ A₀.rank + 1 := Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add Polynomial.natDegree_X_le hp_deg).trans_eq (Nat.add_comm 1 A₀.rank))
  have ⟨s, hs⟩ : ∃ s : Finset K, (Polynomial.X * N.det).natDegree < s.card := by
    rcases finite_or_infinite K with _ | _
    · let _ := Fintype.ofFinite K
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hcard
      exact ⟨Finset.univ, hq_deg.trans_lt hcard⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (A₀.rank + 2)
      exact ⟨s, by omega⟩
  obtain ⟨t, _, htq⟩ := Polynomial.exists_mem_eval_ne_zero_of_natDegree_lt
    (mul_ne_zero Polynomial.X_ne_zero fun h0 => hp0 (by simp [h0])) hs
  let vLast : α → K := (-(t ^ l))⁻¹ • ∑ j : Fin l, t ^ j.val • c.vec j
  have hvLast : (A₀ - t • C) *ᵥ vLast = c.out := by
    have ht0 : t ≠ 0 := fun h0 => htq (by simp [h0])
    simp only [vLast, Matrix.mulVec_smul, wongChain_telescope A₀ C c t, smul_smul,
      inv_mul_cancel₀ (neg_ne_zero.mpr (pow_ne_zero l ht0)), one_smul]
  let Vmat : Matrix α (Fin (A₀.rank + 1)) K :=
    Matrix.of fun x k => Fin.snoc (α := fun _ => _) w vLast k x
  have hsub_eq :
      ((A₀ - t • C) * Vmat).submatrix row' id = (Polynomial.evalRingHom t).mapMatrix N := by
    ext a k
    change ((A₀ - t • C) *ᵥ Fin.snoc (α := fun _ => α → K) w vLast k) (row' a) = _
    refine Fin.lastCases (by simp [hvLast, N, col0]) (fun j => ?_) k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Fin.snoc_castSucc, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, N, Matrix.of_apply,
      Fin.val_castSucc, j.isLt, ↓reduceIte, col0, col1, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have heval : ((Polynomial.evalRingHom t).mapMatrix N).det ≠ 0 :=
    (RingHom.map_det (Polynomial.evalRingHom t) N).symm ▸
      fun h0 => htq (by simp [show N.det.eval t = 0 from h0])
  refine ⟨-t, ?_⟩
  rw [neg_smul, ← sub_eq_add_neg]
  exact (Nat.lt_succ_self A₀.rank).trans_le <|
    (show A₀.rank + 1 = (((A₀ - t • C) * Vmat).submatrix row' id).rank by
      rw [hsub_eq, Matrix.rank_of_det_ne_zero heval, Fintype.card_fin]).trans_le
      ((Matrix.rank_submatrix_le_of_finite_width _ _ _).trans (Matrix.rank_mul_le_left _ _))

/-- **IKQS Fact 11 / IQS Fact 2.2 (full equivalence)** over any field with `|K| > |α|`:
some linear combination `A₀ + t • C` exceeds `A₀.rank` if and only if the second Wong limit of `C`
relative to `A₀` escapes `range A₀`. -/
theorem exists_add_smul_rank_gt_iff_not_wongSeqLimit_le (A₀ C : Matrix α α K)
    (hcard : (Fintype.card α : ℕ∞) < ENat.card K) :
    (∃ t : K, A₀.rank < (A₀ + t • C).rank) ↔
      ¬ wongSeqLimit (fun _ : Unit => C) A₀ ≤ LinearMap.range A₀.mulVecLin := by
  constructor
  · rintro ⟨t, ht⟩ hle
    set W := wongSeqLimit (fun _ : Unit => C) A₀
    set U := W.comap A₀.mulVecLin
    have hmap : U.map (A₀ + t • C).mulVecLin ≤ W := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec]
      refine W.add_mem hu (W.smul_mem t ?_)
      have hC := mulVec_mem_imageSubspace (A := fun _ : Unit => C) () hu
      rwa [imageSubspace_comap_wongSeqLimit] at hC
    have hbound := finrank_range_le_finrank_map_add_codim (A₀ + t • C).mulVecLin U
    have hU : Module.finrank K U = Module.finrank K W + (Fintype.card α - A₀.rank) :=
      finrank_comap_of_le_range A₀ hle
    have hUle : Module.finrank K U ≤ Fintype.card α := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U
    have hWle := Submodule.finrank_mono hmap
    have hrk_le : A₀.rank ≤ Fintype.card α := Matrix.rank_le_card_width A₀
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hbound
    omega
  · intro hnot
    have hlt : A₀.rank < Fintype.card α := by
      by_contra hge
      have heq : A₀.rank = Fintype.card α := le_antisymm (Matrix.rank_le_card_width A₀) (by omega)
      have htop : LinearMap.range A₀.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq
        (A₀.finrank_range_mulVecLin.trans (heq.trans (Module.finrank_fintype_fun_eq_card K).symm))
      exact hnot (htop ▸ le_top)
    exact exists_add_smul_rank_gt_of_not_wongSeqLimit_le A₀ C hnot
      (lt_of_le_of_lt (Nat.cast_le.mpr hlt) hcard)

end WongChainAndFact11

/-! ### IQS 2017 Algorithm 2: augmenting shift step into `B^{[d * d']}` -/

section IQSAlg2

variable {K : Type*} [Field K] {ι α : Type*} [Fintype α]

/-- On a `d`-th blow-up space `blowUpBasis B d`, every positive Wong subspace is a `blockLift d`,
so its dimension is a multiple of `d` and strict increases jump by at least `d`. -/
private theorem mul_le_finrank_wongSeq_blowUp (B : ι → Matrix α α K) {d : ℕ}
    (A₀ : Matrix (Fin d × α) (Fin d × α) K) {k : ℕ}
    (hne : ∀ j < k, wongSeq (blowUpBasis B d) A₀ (j + 1) ≠ wongSeq (blowUpBasis B d) A₀ j) :
    k * d ≤ Module.finrank K (wongSeq (blowUpBasis B d) A₀ k) := by
  have hdvd : ∀ m, d ∣ Module.finrank K (wongSeq (blowUpBasis B d) A₀ m) := fun m => by
    cases m with
    | zero => exact ⟨0, by simp⟩
    | succ _ =>
      rw [wongSeq_succ, imageSubspace_blowUpBasis, finrank_blockLift]
      exact dvd_mul_right d _
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))
    have hfin := Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne
      (wongSeq_mono _ _ (Nat.le_succ k)) (hne k (Nat.lt_succ_self k)).symm
    obtain ⟨q0, hq0⟩ := hdvd k
    obtain ⟨q1, hq1⟩ := hdvd (k + 1)
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · omega
    · have hlt : q0 < q1 := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
      have hk_le : k ≤ q0 :=
        Nat.le_of_mul_le_mul_right (Nat.mul_comm d q0 ▸ (hq0 ▸ hprev)) hdpos
      have hstep : d * (k + 1) ≤ d * q1 := Nat.mul_le_mul_left d (by omega)
      rw [hq1, Nat.succ_mul]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at hstep
      omega

/-- **IQS 2017 blow-up Wong stabilization bound** ([IvanyosQiaoSubrahmanyam2017, Algorithm 2
Line 3, arXiv:1508.00690v2 p. 18]): on a `d`-th blow-up, if `A₀.rank = r * d`, then the Wong limit
lies in `range A₀` if and only if the `(r + 1)`-th Wong subspace already lies in `range A₀`. -/
theorem wongSeqLimit_blowUpBasis_le_range_iff (B : ι → Matrix α α K) {d r : ℕ}
    (A₀ : Matrix (Fin d × α) (Fin d × α) K) (hrk : A₀.rank = r * d) :
    wongSeqLimit (blowUpBasis B d) A₀ ≤ LinearMap.range A₀.mulVecLin ↔
      wongSeq (blowUpBasis B d) A₀ (r + 1) ≤ LinearMap.range A₀.mulVecLin := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have htop : LinearMap.range A₀.mulVecLin = ⊤ :=
      Submodule.eq_top_iff'.mpr fun v => ⟨0, Subsingleton.elim _ _⟩
    simp [htop]
  constructor
  · exact le_trans (wongSeq_le_wongSeqLimit _ _ _)
  · intro hle
    have hex : ∃ j ≤ r,
        wongSeq (blowUpBasis B d) A₀ (j + 1) = wongSeq (blowUpBasis B d) A₀ j := by
      by_contra h
      push Not at h
      have hge := mul_le_finrank_wongSeq_blowUp B A₀ (k := r + 1)
        (fun j hj => h j (Nat.lt_succ_iff.mp hj))
      have hfin_le : Module.finrank K (wongSeq (blowUpBasis B d) A₀ (r + 1)) ≤ r * d := by
        simpa [A₀.finrank_range_mulVecLin, hrk] using Submodule.finrank_mono hle
      rw [Nat.succ_mul] at hge
      omega
    obtain ⟨j, hjle, hjeq⟩ := hex
    refine le_trans ?_ hle
    by_cases hcard : j ≤ Fintype.card (Fin d × α)
    · have heq : Fintype.card (Fin d × α) = j + (Fintype.card (Fin d × α) - j) := by omega
      rw [wongSeqLimit_eq, heq, wongSeq_eq_of_eq_succ _ _ hjeq]
      exact wongSeq_mono _ _ (by omega)
    · rw [wongSeqLimit_eq]
      exact wongSeq_mono _ _ (by omega)

/-- Cyclic-shift lifting of an escaping Wong pre-chain of length `l ≤ d'` into a two-matrix
instance `(1 ⊗ₖ A₀, ∑ Z_j ⊗ₖ C_{c.seq j})` whose Wong limit escapes `range (1 ⊗ₖ A₀)`. -/
private theorem not_wongSeqLimit_shift_le_range {ι' β : Type*} [Fintype β]
    (C : ι' → Matrix β β K) (A₀ : Matrix β β K) {l d' : ℕ} (hd' : 0 < d')
    (c : WongPreChain C A₀ l) (hescape : c.out ∉ LinearMap.range A₀.mulVecLin) (hl_le : l ≤ d') :
    ¬ wongSeqLimit (fun _ : Unit => ∑ j : Fin l,
        Matrix.single ⟨(j.val + 1) % d', Nat.mod_lt _ hd'⟩
          ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩ (1 : K) ⊗ₖ C (c.seq j))
        ((1 : Matrix (Fin d') (Fin d') K) ⊗ₖ A₀) ≤
      LinearMap.range ((1 : Matrix (Fin d') (Fin d') K) ⊗ₖ A₀).mulVecLin := by
  classical
  set A' : Matrix (Fin d' × β) (Fin d' × β) K := (1 : Matrix (Fin d') (Fin d') K) ⊗ₖ A₀
  set C' : Matrix (Fin d' × β) (Fin d' × β) K := ∑ j : Fin l,
    Matrix.single ⟨(j.val + 1) % d', Nat.mod_lt _ hd'⟩
      ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩ (1 : K) ⊗ₖ C (c.seq j)
  intro hle
  let emb : Fin d' → (β → K) → (Fin d' × β → K) := fun a v p =>
    (Pi.single a (1 : K) : Fin d' → K) p.1 * v p.2
  have hA'emb : ∀ a v, A' *ᵥ emb a v = emb a (A₀ *ᵥ v) := fun a v => by
    simp only [A', emb, Cslib.ForMathlib.Matrix.kronecker_mulVec_mul, Matrix.one_mulVec]
  have hC'emb : ∀ (j : Fin l) v, C' *ᵥ emb ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩ v =
      emb ⟨(j.val + 1) % d', Nat.mod_lt _ hd'⟩ (C (c.seq j) *ᵥ v) := fun j v => by
    rw [Matrix.sum_mulVec, Finset.sum_eq_single j]
    · simp only [emb, Cslib.ForMathlib.Matrix.kronecker_mulVec_mul, Matrix.single_mulVec_eq,
        Pi.single_eq_same, mul_one, one_smul]
    · intro j' _ hj'
      have hne : (⟨j'.val, lt_of_lt_of_le j'.isLt hl_le⟩ : Fin d') ≠
          ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩ :=
        fun h => hj' (Fin.ext (congrArg (Fin.val : Fin d' → ℕ) h))
      rw [Cslib.ForMathlib.Matrix.kronecker_mulVec_mul]
      exact funext fun _ => by simp [hne]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hwong_mem : ∀ (j : ℕ) (hj : j < l),
      C' *ᵥ emb ⟨j, lt_of_lt_of_le hj hl_le⟩ (c.vec ⟨j, hj⟩) ∈
        wongSeq (fun _ : Unit => C') A' (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact (wongSeq_succ (fun _ : Unit => C') A' 0).symm ▸ mulVec_mem_imageSubspace ()
        (show A' *ᵥ _ = 0 from funext fun _ => by simp [hA'emb, c.ker_zero, emb])
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.lt_of_succ_lt hj)
      have hmod : (⟨(j + 1) % d', Nat.mod_lt _ hd'⟩ : Fin d') = ⟨j + 1, lt_of_lt_of_le hj hl_le⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le hj hl_le))
      rw [hC'emb ⟨j, Nat.lt_of_succ_lt hj⟩, hmod] at hprev
      exact (wongSeq_succ (fun _ : Unit => C') A' (j + 1)).symm ▸ mulVec_mem_imageSubspace ()
        (by simpa [Matrix.mulVecLin_apply, hA'emb, c.step j hj] using hprev)
  obtain ⟨y, hy⟩ := hle (wongSeq_le_wongSeqLimit (fun _ : Unit => C') A' l
    (Nat.sub_add_cancel c.hl ▸ hwong_mem (l - 1) (Nat.sub_lt c.hl one_pos)))
  rw [hC'emb ⟨l - 1, Nat.sub_lt c.hl one_pos⟩] at hy
  refine hescape ⟨fun q => y (⟨(l - 1 + 1) % d', Nat.mod_lt _ hd'⟩, q), funext fun q => ?_⟩
  have hq := congrFun hy (⟨(l - 1 + 1) % d', Nat.mod_lt _ hd'⟩, q)
  rw [Matrix.mulVecLin_apply, Cslib.ForMathlib.Matrix.one_kronecker_mulVec_apply] at hq
  simpa [emb, WongPreChain.out] using hq

/-- **IQS 2017 Algorithm 2 augmenting shift step** ([IvanyosQiaoSubrahmanyam2017, Algorithm 2 and
Theorem 5.10, arXiv:1508.00690v2 pp. 18-20]): if `A₀ = blowUp B T₀` has rank `r * d` and
`wongSeqLimit (blowUpBasis B d) A₀ ≰ range A₀`, then for every `d' > r` (in particular `d' = r + 1`)
over any field with `|K| > r * d * d' + 1`, there exists `T''` of size `(d * d') × (d * d')` such
that `(blowUp B T'').rank > r * d * d'`. -/
theorem exists_blowUp_rank_gt_of_not_wongSeqLimit_le [Fintype ι] (B : ι → Matrix α α K)
    {d r d' : ℕ} (hd' : r < d') (T₀ : ι → Matrix (Fin d) (Fin d) K)
    (hrk : (blowUp B T₀).rank = r * d)
    (hnot : ¬ wongSeqLimit (blowUpBasis B d) (blowUp B T₀) ≤
      LinearMap.range (blowUp B T₀).mulVecLin)
    (hcard : ((r * d * d' + 1 : ℕ) : ℕ∞) < ENat.card K) :
    ∃ T'' : ι → Matrix (Fin (d * d')) (Fin (d * d')) K,
      r * d * d' < (blowUp B T'').rank := by
  classical
  set A₀ := blowUp B T₀
  obtain ⟨l, hl_le, c, hescape⟩ := exists_escaping_wongPreChain (blowUpBasis B d) A₀
    fun h => hnot ((wongSeqLimit_blowUpBasis_le_range_iff B A₀ hrk).2 h)
  have hl_le_d' : l ≤ d' := hl_le.trans hd'
  have hd'_pos : 0 < d' := Nat.lt_of_lt_of_le c.hl hl_le_d'
  let Z : Fin l → Matrix (Fin d') (Fin d') K := fun j =>
    Matrix.single ⟨(j.val + 1) % d', Nat.mod_lt _ hd'_pos⟩ ⟨j.val, lt_of_lt_of_le j.isLt hl_le_d'⟩ 1
  let A' := (1 : Matrix (Fin d') (Fin d') K) ⊗ₖ A₀
  let C' := ∑ j : Fin l, Z j ⊗ₖ blowUpBasis B d (c.seq j)
  have hA'rk : A'.rank = r * d * d' := by
    rw [Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_fin, hrk]
    ring
  obtain ⟨t, ht⟩ := exists_add_smul_rank_gt_of_not_wongSeqLimit_le A' C'
    (not_wongSeqLimit_shift_le_range (blowUpBasis B d) A₀ hd'_pos c hescape hl_le_d')
    (hA'rk ▸ hcard)
  let e : Fin (d * d') ≃ Fin d' × Fin d :=
    (finCongr (Nat.mul_comm d d')).trans finProdFinEquiv.symm
  let term : Fin l → ι → Matrix (Fin d' × Fin d) (Fin d' × Fin d) K := fun j i =>
    match c.seq j with
    | (a, b, i') => if i' = i then Z j ⊗ₖ Matrix.single a b (1 : K) else 0
  let T'' : ι → Matrix (Fin (d * d')) (Fin (d * d')) K := fun i => Matrix.of fun p q =>
    ((1 : Matrix (Fin d') (Fin d') K) ⊗ₖ T₀ i + t • ∑ j : Fin l, term j i) (e p) (e q)
  let idxE := (Equiv.prodCongr e (Equiv.refl α)).trans (Equiv.prodAssoc _ _ _)
  have hsub : (A' + t • C').submatrix idxE idxE = blowUp B T'' := by
    ext ⟨p, x⟩ ⟨q, y⟩
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A', C',
      A₀, blowUp_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, T'', Matrix.of_apply, idxE,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.prodAssoc_apply, Finset.mul_sum, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases hseq : c.seq j with ⟨a, b, i₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [term, hseq, ↓reduceIte, blowUpBasis_apply, Matrix.kroneckerMap_apply]
        ring
      · exact fun i _ hi => by simp [term, hseq, Ne.symm hi]
      · exact fun h => absurd (Finset.mem_univ _) h
  exact ⟨T'', hsub ▸ (Matrix.rank_submatrix (A' + t • C') idxE idxE).symm ▸ (hA'rk ▸ ht)⟩

end IQSAlg2

/-! ### Concrete `3 × 3` skew-symmetric separation witness (`maxRank = 2`, `ncRank = 3`) -/

section SkewSym3Witness

/-- The standard basis of `3 × 3` skew-symmetric matrices over any ring `R`:
`S₀ = E₀₁ - E₁₀`, `S₁ = E₀₂ - E₂₀`, `S₂ = E₁₂ - E₂₁`. -/
def skewSym3 (R : Type*) [Ring R] : Fin 3 → Matrix (Fin 3) (Fin 3) R :=
  ![!![0, 1, 0; -1, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; -1, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, -1, 0]]

/-- Explicit matrix formula for `skewSym3 R 0`. -/
@[simp, scoped grind =]
theorem skewSym3_zero (R : Type*) [Ring R] :
    skewSym3 R 0 = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  simp [skewSym3]

/-- Explicit matrix formula for `skewSym3 R 1`. -/
@[simp, scoped grind =]
theorem skewSym3_one (R : Type*) [Ring R] :
    skewSym3 R 1 = !![0, 0, 1; 0, 0, 0; -1, 0, 0] := by
  simp [skewSym3]

/-- Explicit matrix formula for `skewSym3 R 2`. -/
@[simp, scoped grind =]
theorem skewSym3_two (R : Type*) [Ring R] :
    skewSym3 R 2 = !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
  simp [skewSym3]

variable {K : Type*} [Field K]

private theorem rank_skewSym3_zero : (skewSym3 K 0).rank = 2 := by
  have hdet : ((skewSym3 K 0).submatrix (Fin.castLE (by decide) : Fin 2 → Fin 3)
      (Fin.castLE (by decide) : Fin 2 → Fin 3)).det = 1 := by
    simp [Matrix.det_fin_two]
  have hrk_sub : ((skewSym3 K 0).submatrix (Fin.castLE (by decide) : Fin 2 → Fin 3)
      (Fin.castLE (by decide) : Fin 2 → Fin 3)).rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero (hdet.symm ▸ one_ne_zero), Fintype.card_fin]
  have hge : 2 ≤ (skewSym3 K 0).rank := by
    calc 2 = ((skewSym3 K 0).submatrix (Fin.castLE (by decide) : Fin 2 → Fin 3)
            (Fin.castLE (by decide) : Fin 2 → Fin 3)).rank := hrk_sub.symm
      _ ≤ (skewSym3 K 0).rank := Matrix.rank_submatrix_le_of_finite_width (skewSym3 K 0)
            (Fin.castLE (by decide) : Fin 2 → Fin 3) (Fin.castLE (by decide) : Fin 2 → Fin 3)
  have hker : 1 ≤ Module.finrank K (LinearMap.ker (skewSym3 K 0).mulVecLin) := by
    have hspan : Submodule.span K ({![0, 0, (1 : K)]} : Set (Fin 3 → K)) ≤
        LinearMap.ker (skewSym3 K 0).mulVecLin := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hne : (![0, 0, (1 : K)] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
    simpa [finrank_span_singleton hne] using Submodule.finrank_mono hspan
  have hrn := LinearMap.finrank_range_add_finrank_ker (skewSym3 K 0).mulVecLin
  rw [(skewSym3 K 0).finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  omega

/-- Every `3 × 3` skew-symmetric matrix has rank at most `2`, and `skewSym3 K 0` attains
rank `2`. -/
theorem maxRank_skewSym3 : maxRank (skewSym3 K) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ := exists_rank_sum_smul_eq_maxRank (skewSym3 K)
    rw [← hc]
    set M := ∑ i : Fin 3, c i • skewSym3 K i
    by_cases h0 : c = 0
    · simp [M, h0]
    · let v : Fin 3 → K := ![c 2, -c 1, c 0]
      have hv0 : v ≠ 0 := fun hv => h0 <| funext fun i => by
        fin_cases i
        · exact congrFun hv 2
        · exact neg_eq_zero.mp (congrFun hv 1)
        · exact congrFun hv 0
      have hMv : M *ᵥ v = 0 := by
        funext i
        fin_cases i <;>
          simp [M, v, Fin.sum_univ_three, Matrix.mulVec, dotProduct] <;> ring
      have hker : 1 ≤ Module.finrank K (LinearMap.ker M.mulVecLin) := by
        have hspan : Submodule.span K ({v} : Set (Fin 3 → K)) ≤ LinearMap.ker M.mulVecLin := by
          rw [Submodule.span_le, Set.singleton_subset_iff]
          exact hMv
        simpa [finrank_span_singleton hv0] using Submodule.finrank_mono hspan
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [M.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      omega
  · have hcomb : ∑ i : Fin 3, (if i = 0 then (1 : K) else 0) • skewSym3 K i = skewSym3 K 0 := by
      simp
    exact rank_skewSym3_zero (K := K) ▸ hcomb ▸ rank_sum_smul_le_maxRank (skewSym3 K) _

/-- For every nonzero vector `u ∈ K^3`, the joint image `imageSubspace (skewSym3 K) (span {u})`
has dimension at least `2`. -/
private theorem finrank_imageSubspace_skewSym3_ge_two {u : Fin 3 → K} (hu : u ≠ 0) :
    2 ≤ Module.finrank K (imageSubspace (skewSym3 K) (Submodule.span K {u})) := by
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun x i => (skewSym3 K i *ᵥ u) x
  have hcol_le : Submodule.span K (Set.range M.col) ≤
      imageSubspace (skewSym3 K) (Submodule.span K {u}) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mulVec_mem_imageSubspace i (Submodule.subset_span rfl)
  have hminor : ∀ (r c : Fin 2 → Fin 3), (M.submatrix r c).det ≠ 0 →
      2 ≤ Module.finrank K (imageSubspace (skewSym3 K) (Submodule.span K {u})) := by
    intro r c hdet
    have hrk : (M.submatrix r c).rank = 2 := by
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
    have hMle : 2 ≤ M.rank :=
      hrk ▸ Matrix.rank_submatrix_le_of_finite_width M r c
    rw [← M.finrank_span_range_col] at hMle
    exact hMle.trans (Submodule.finrank_mono hcol_le)
  by_cases ha : u 0 ≠ 0
  · refine hminor ![1, 2] ![0, 1] ?_
    have hdet : (M.submatrix ![1, 2] ![0, 1]).det = u 0 * u 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, M,
        Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        skewSym3_zero, skewSym3_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    exact hdet.symm ▸ mul_ne_zero ha ha
  · push Not at ha
    by_cases hb : u 1 ≠ 0
    · refine hminor ![0, 2] ![0, 2] ?_
      have hdet : (M.submatrix ![0, 2] ![0, 2]).det = -(u 1 * u 1) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, M,
          Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          skewSym3_zero, skewSym3_two, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      exact hdet.symm ▸ neg_ne_zero.mpr (mul_ne_zero hb hb)
    · push Not at hb
      have hc : u 2 ≠ 0 := fun hc0 => hu <| funext fun idx => by
        fin_cases idx
        · exact ha
        · exact hb
        · exact hc0
      refine hminor ![0, 1] ![1, 2] ?_
      have hdet : (M.submatrix ![0, 1] ![1, 2]).det = u 2 * u 2 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, M,
          Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          skewSym3_one, skewSym3_two, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      exact hdet.symm ▸ mul_ne_zero hc hc

/-- The `3 × 3` skew-symmetric tuple has full noncommutative rank `3` over every field `K`,
strictly separating `maxRank = 2` from `ncRank = 3`. -/
theorem ncRank_skewSym3 : ncRank (skewSym3 K) = 3 := by
  have hfull : IsFullNCRank (skewSym3 K) := by
    rw [isFullNCRank_iff_forall_finrank_le]
    intro U
    have hUle : Module.finrank K U ≤ 3 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U
    by_cases h0 : Module.finrank K U = 0
    · omega
    · by_cases h1 : Module.finrank K U ≤ 2
      · have hne : U ≠ ⊥ := fun h => h0 (by simp [h])
        obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hspan : Submodule.span K {u} ≤ U :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU)
        have h2 := finrank_imageSubspace_skewSym3_ge_two hu0
        have hmono := Submodule.finrank_mono (imageSubspace_mono (skewSym3 K) hspan)
        omega
      · have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq <| by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          omega
        rw [hUtop]
        have htop : imageSubspace (skewSym3 K) ⊤ = ⊤ := by
          rw [eq_top_iff]
          intro w _
          have hw : w = w 0 • (skewSym3 K 0 *ᵥ ![0, 1, 0]) +
              w 1 • (skewSym3 K 2 *ᵥ ![0, 0, 1]) +
              w 2 • (-(skewSym3 K 1 *ᵥ ![1, 0, 0])) := by
            funext i
            fin_cases i <;> simp
          rw [hw]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact Submodule.smul_mem _ _ (mulVec_mem_imageSubspace 0 trivial)
          · exact Submodule.smul_mem _ _ (mulVec_mem_imageSubspace 2 trivial)
          · exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (mulVec_mem_imageSubspace 1 trivial))
        rw [htop]
  simpa [isFullNCRank_iff] using hfull

/-- The `2 × 2` blow-up of `skewSym3 K` attains full rank `6` over every field `K`, witnessed by
the block matrix `[[S₀, S₂], [S₁, S₀]]`. -/
theorem blowUpRank_skewSym3_two : blowUpRank (skewSym3 K) 2 2 = 6 := by
  refine le_antisymm (by simpa using blowUpRank_le_left (skewSym3 K) 2 2) ?_
  let T : Fin 3 → Matrix (Fin 2) (Fin 2) K := fun i =>
    match i with
    | ⟨0, _⟩ => !![1, 0; 0, 1]
    | ⟨1, _⟩ => !![0, 0; 1, 0]
    | ⟨2, _⟩ => !![0, 1; 0, 0]
  have hinj : LinearMap.ker (blowUp (skewSym3 K) T).mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have h : ∀ (a : Fin 2) (x : Fin 3), (blowUp (skewSym3 K) T *ᵥ v) (a, x) = 0 := fun a x =>
      congrFun hv (a, x)
    have h00 : v (0, 1) = 0 := by
      simpa [Matrix.mulVec, dotProduct, blowUp_apply, T, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] using h 0 0
    have h01 : -v (0, 0) + v (1, 2) = 0 := by
      simpa [Matrix.mulVec, dotProduct, blowUp_apply, T, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] using h 0 1
    have h02 : -v (1, 1) = 0 := by
      simpa [Matrix.mulVec, dotProduct, blowUp_apply, T, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] using h 0 2
    have h10 : v (0, 2) + v (1, 1) = 0 := by
      simpa [Matrix.mulVec, dotProduct, blowUp_apply, T, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] using h 1 0
    have h11 : -v (1, 0) = 0 := by
      simpa [Matrix.mulVec, dotProduct, blowUp_apply, T, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] using h 1 1
    have h12 : -v (0, 0) = 0 := by
      simpa [Matrix.mulVec, dotProduct, blowUp_apply, T, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] using h 1 2
    have hv00 : v (0, 0) = 0 := neg_eq_zero.mp h12
    have hv11 : v (1, 1) = 0 := neg_eq_zero.mp h02
    have hv10 : v (1, 0) = 0 := neg_eq_zero.mp h11
    have hv02 : v (0, 2) = 0 := by simpa [hv11] using h10
    have hv12 : v (1, 2) = 0 := by simpa [hv00] using h01
    funext ⟨a, x⟩
    fin_cases a <;> fin_cases x
    · exact hv00
    · exact h00
    · exact hv02
    · exact hv10
    · exact hv11
    · exact hv12
  have hrk : (blowUp (skewSym3 K) T).rank = 6 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (blowUp (skewSym3 K) T).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hinj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hrn
    exact hrn
  exact hrk ▸ rank_blowUp_le_blowUpRank (skewSym3 K) T

/-- The second Wong sequence of `skewSym3 K` relative to `skewSym3 K 0` escapes
`range (skewSym3 K 0)`, witnessing the absence of a `1`-shrunk subspace. -/
theorem not_wongSeqLimit_skewSym3_le :
    ¬ wongSeqLimit (skewSym3 K) (skewSym3 K 0) ≤ LinearMap.range (skewSym3 K 0).mulVecLin := by
  rw [wongSeqLimit_le_range_iff (Submodule.subset_span ⟨0, rfl⟩), Fintype.card_fin,
    rank_skewSym3_zero, ← isFullNCRank_iff_not_hasShrunkSubspace, isFullNCRank_iff,
    ncRank_skewSym3, Fintype.card_fin]

end SkewSym3Witness

end Cslib.NoncommutativeRank
