/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Init
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic.TFAE
import CslibFrontier.Foundations.Data.Code.GeneratorMatrix
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSGenerator
import Mathlib.Data.Finset.Sum

/-!
# Square minors of a systematic MDS generator

When a selection of coordinates of a systematic generator contains an identity
column, vanishing on that coordinate forces the corresponding message symbol
to vanish. The remaining parity coordinates test the square submatrix on the
remaining message symbols.

## Main results

* `Cslib.Code.MacWilliamsGleason.isMDSCode_systematic_iff_totallyRegular`: the square-minor test.
* `Cslib.Code.MacWilliamsGleason.IsMDSCode.exists_map_funCongrLeft_eq`: every `k` coordinates form
  an information set.
* `Cslib.Code.MacWilliamsGleason.isMDSCode_tfae`: the characterizations by generator matrices,
  parity-check matrices, the dual code and systematic generators.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 4.2 and Proposition 11.4][Roth2006]
-/

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset Matrix

private theorem systematic_mds_iff_zero_test
    {F : Type*} [Field F] [DecidableEq F] {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) :
    IsMDSCode (LinearMap.range (((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix
      id finSumFinEquiv.symm).vecMulLinear)) ↔
      ∀ (I : Finset (Fin k)) (J : Finset (Fin r)), I.card + J.card = k →
        ∀ x : Fin k → F, (∀ i ∈ I, x i = 0) → (∀ j ∈ J, (x ᵥ* A) j = 0) →
          x = 0 := by
  classical
  let e : Fin k ⊕ Fin r ≃ Fin (k + r) := finSumFinEquiv
  let G := (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix id e.symm
  let C := LinearMap.range G.vecMulLinear
  have hG (x : Fin k → F) :
      G.vecMulLinear x = (Sum.elim x (x ᵥ* A)) ∘ e.symm := by
    rw [Matrix.vecMulLinear_apply, show G =
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix (Equiv.refl _) e.symm from rfl,
      Matrix.submatrix_vecMul_equiv]
    change (x ᵥ* Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A) ∘ e.symm = _
    rw [Matrix.vecMul_fromCols, Matrix.vecMul_one]
  have hleft (x : Fin k → F) (i : Fin k) : G.vecMulLinear x (e (.inl i)) = x i := by
    simp only [hG, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  have hright (x : Fin k → F) (j : Fin r) : G.vecMulLinear x (e (.inr j)) = (x ᵥ* A) j := by
    simp only [hG, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  have hGi : Function.Injective G.vecMulLinear := by
    intro x y h
    exact funext fun i => (hleft x i).symm.trans ((congrFun h (e (.inl i))).trans (hleft y i))
  have hk : Module.finrank F C = k :=
    (LinearMap.finrank_range_of_inj hGi).trans (Module.finrank_fin_fun F)
  change IsMDSCode C ↔ _
  rw [isMDSCode_iff_injOn_restrict, hk]
  constructor
  · intro h I J hIJ x hxI hxJ
    let S := (I.disjSum J).map e.toEmbedding
    have hS : S.card = k := by simpa only [S, card_map, card_disjSum] using hIJ
    apply hGi
    rw [map_zero]
    refine h S hS ⟨x, rfl⟩ C.zero_mem ?_
    funext i
    have hi := mem_map_equiv.mp i.property
    have hz : G.vecMulLinear x i.val = 0 := by
      rw [hG]
      rcases hcase : e.symm i.val with j | j
      · simpa only [Function.comp_apply, hcase, Sum.elim_inl] using
          hxI j (inl_mem_disjSum.mp (hcase ▸ hi))
      · simpa only [Function.comp_apply, hcase, Sum.elim_inr] using
          hxJ j (inr_mem_disjSum.mp (hcase ▸ hi))
    exact hz
  · rintro h S hS _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ heq
    let T := S.map e.symm.toEmbedding
    have hT : T.toLeft.card + T.toRight.card = k := by
      rw [card_toLeft_add_card_toRight, card_map, hS]
    have hz (i : S) : G.vecMulLinear (x - y) i.val = 0 := by
      rw [map_sub, Pi.sub_apply, sub_eq_zero]
      exact congrFun heq i
    have hxy : x - y = 0 := h T.toLeft T.toRight hT (x - y)
      (fun i hi => (hleft (x - y) i).symm.trans (hz ⟨_, mem_map_equiv.mp (mem_toLeft.mp hi)⟩))
      (fun j hj => (hright (x - y) j).symm.trans (hz ⟨_, mem_map_equiv.mp (mem_toRight.mp hj)⟩))
    exact congrArg G.vecMulLinear (sub_eq_zero.mp hxy)

/-- The systematic generator [I | A] presents an MDS code exactly when
every square submatrix of A is nonsingular, as in [Roth2006],
Chapter 4, Problem 4.2, p. 119. The sum order puts the identity columns first. -/
theorem isMDSCode_systematic_iff_totallyRegular
    {F : Type*} [Field F] [DecidableEq F] {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) :
    IsMDSCode (LinearMap.range (((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix
      id finSumFinEquiv.symm).vecMulLinear)) ↔
      A.IsTotallyRegular := by
  classical
  rw [systematic_mds_iff_zero_test]
  constructor
  · intro h s f g hf hg
    have hinj : Function.Injective (A.submatrix f g).vecMulLinear := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      let I := univ \ univ.image f
      let J := univ.image g
      have hIJ : I.card + J.card = k := by
        have hfk : (univ.image f).card ≤ k := by
          simpa only [Fintype.card_fin] using card_le_univ (univ.image f)
        simp only [I, J, card_univ_sdiff, Fintype.card_fin, card_image_of_injective _ hf,
          card_univ, card_image_of_injective _ hg] at hfk ⊢
        omega
      have hz : f.extend x 0 = 0 := h I J hIJ (f.extend x 0)
        (fun i hi => Function.extend_apply' _ _ _ (by simpa [I] using (mem_sdiff.mp hi).2))
        (fun j hj => by
          obtain ⟨l, _, rfl⟩ := mem_image.mp hj
          rw [Matrix.extend_zero_vecMul hf]
          exact congrFun hx l)
      exact funext fun i => by simpa only [hf.extend_apply, Pi.zero_apply] using congrFun hz (f i)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.vecMul_injective_iff_isUnit.mp hinj)).ne_zero
  · intro h I J hIJ x hxI hxJ
    let S := univ \ I
    have hcard : S.card ≤ J.card := by
      simp only [S, card_univ_sdiff, Fintype.card_fin]
      omega
    exact h.transpose.eq_zero_of_mulVec_eq_zero hcard
      (fun i hi => hxI i (by simpa [S] using hi))
      (by simpa only [Matrix.mulVec_transpose] using hxJ)

/-- Permuting the coordinates of a linear code preserves the MDS property. -/
theorem isMDSCode_map_funCongrLeft_iff {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (e : Fin m ≃ Fin n) (C : Submodule F (Fin n → F)) :
    IsMDSCode (C.map (LinearEquiv.funCongrLeft F F e).toLinearMap) ↔ IsMDSCode C := by
  rw [isMDSCode_iff_le_minDist, isMDSCode_iff_le_minDist, minDist_map_funCongrLeft,
    LinearEquiv.finrank_map_eq, show m = n by simpa using Fintype.card_congr e]

/-- Every choice of `k` coordinates of an MDS code of dimension `k` is an information set, and the
parity block `A` of the resulting generator matrix `(I | A)` has nonsingular square submatrices.
The bijection `e` lists the `k` information coordinates and then the other coordinates. -/
theorem IsMDSCode.exists_map_funCongrLeft_eq {F : Type*} [Field F] [DecidableEq F] {n k r : ℕ}
    {C : Submodule F (Fin n → F)} (hC : IsMDSCode C) (hk : Module.finrank F C = k)
    (e : Fin k ⊕ Fin r ≃ Fin n) :
    ∃ A : Matrix (Fin k) (Fin r) F, A.IsTotallyRegular ∧
      C.map (LinearEquiv.funCongrLeft F F e).toLinearMap =
        LinearMap.range (fromCols (1 : Matrix (Fin k) (Fin k) F) A).vecMulLinear := by
  classical
  let b := Module.finBasisOfFinrankEq F C hk
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun i => (b i : Fin n → F)
  have hrow : LinearIndependent F G.row := b.linearIndependent.map' C.subtype C.ker_subtype
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rw [_root_.range_vecMulLinear]
    change Submodule.span F (Set.range (C.subtype ∘ b)) = C
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, C.range_subtype]
  have hcol := (isMDSCode_range_vecMulLinear_iff G (Matrix.vecMul_injective_iff.mpr hrow)).mp
    (hrange.symm ▸ hC) (univ.map (Function.Embedding.inl.trans e.toEmbedding)) (by simp)
  have hf : LinearIndependent F (fun j : Fin k => (G.submatrix id e).col (.inl j)) :=
    hcol.comp (fun j => ⟨e (.inl j), by simp⟩) fun i j hij => by
      simpa using congrArg Subtype.val hij
  obtain ⟨A, hA⟩ := (exists_range_fromCols_one_eq_iff_linearIndependent (G.submatrix id e)).mpr hf
  have hmap : C.map (LinearEquiv.funCongrLeft F F e).toLinearMap =
      LinearMap.range (fromCols (1 : Matrix (Fin k) (Fin k) F) A).vecMulLinear := by
    rw [hA, ← hrange, ← LinearMap.range_comp]
    rfl
  refine ⟨A, (isMDSCode_systematic_iff_totallyRegular A).mp ?_, hmap⟩
  have h := (isMDSCode_map_funCongrLeft_iff (finSumFinEquiv.symm.trans e) C).mpr hC
  convert h using 1
  rw [show (LinearEquiv.funCongrLeft F F (finSumFinEquiv.symm.trans e)).toLinearMap =
    (LinearEquiv.funCongrLeft F F finSumFinEquiv.symm).toLinearMap ∘ₗ
      (LinearEquiv.funCongrLeft F F e).toLinearMap from rfl, Submodule.map_comp, hmap,
    ← LinearMap.range_comp]
  rfl

/-- **Characterizations of linear MDS codes**, [Roth2006], Proposition 11.4, p. 335. For a code of
length `k + r` and dimension `k` with any generator matrix `G` and any parity-check matrix `H`, the
following are equivalent: the code is MDS, every `r` columns of `H` are linearly independent,
every `k` columns of `G` are linearly independent, the dual code is MDS, and there is a generator
matrix `(I | A)` in which every square submatrix of `A` is nonsingular. -/
theorem isMDSCode_tfae {F κ : Type*} [Field F] [DecidableEq F] {k r : ℕ}
    {C : Submodule F (Fin (k + r) → F)} (G : Matrix (Fin k) (Fin (k + r)) F)
    (hG : Function.Injective G.vecMulLinear) (hGC : LinearMap.range G.vecMulLinear = C)
    (H : Matrix κ (Fin (k + r)) F) (hHC : parityCheckCode H = C) :
    List.TFAE [IsMDSCode C,
      ∀ S : Finset (Fin (k + r)), #S = r → LinearIndependent F fun j : S => H.col j,
      ∀ S : Finset (Fin (k + r)), #S = k → LinearIndependent F fun j : S => G.col j,
      IsMDSCode (Cslib.BitString.orthogonal C),
      ∃ A : Matrix (Fin k) (Fin r) F, A.IsTotallyRegular ∧
        LinearMap.range ((fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix id
          finSumFinEquiv.symm).vecMulLinear = C] := by
  have hk : Module.finrank F C = k := by
    rw [← hGC, LinearMap.finrank_range_of_inj hG, Module.finrank_fin_fun]
  tfae_have 1 ↔ 2 := by
    rw [isMDSCode_iff_le_minDist, hk, Nat.add_sub_cancel_left, ← hHC,
      le_minDist_parityCheckCode_iff_linearIndepOn]
    refine ⟨fun h S hS => h S (by omega), fun h S hS => ?_⟩
    obtain ⟨T, hST, hT⟩ := exists_superset_card_eq (s := S) (n := r) (by omega) (by simp)
    have hT : LinearIndepOn F H.col (T : Set (Fin (k + r))) := h T hT
    exact hT.mono hST
  tfae_have 1 ↔ 3 := by
    rw [← hGC]
    exact isMDSCode_range_vecMulLinear_iff G hG
  tfae_have 1 ↔ 4 := (isMDSCode_orthogonal_iff C).symm
  tfae_have 1 → 5 := by
    intro h
    obtain ⟨A, hA, hmap⟩ := h.exists_map_funCongrLeft_eq hk finSumFinEquiv
    refine ⟨A, hA, ?_⟩
    have := congrArg (Submodule.map
      (LinearEquiv.funCongrLeft F F (finSumFinEquiv (m := k) (n := r)).symm).toLinearMap) hmap
    rw [← Submodule.map_comp, ← LinearMap.range_comp] at this
    refine Eq.trans ?_ (this.symm.trans ?_)
    · rfl
    · convert Submodule.map_id C
      ext x i
      simp
  tfae_have 5 → 1 := by
    rintro ⟨A, hA, rfl⟩
    exact (isMDSCode_systematic_iff_totallyRegular A).mpr hA
  tfae_finish

-- The binary repetition code passes the minor criterion. Replacing its
-- parity block by zero fails on the one-by-one minor.
private example :
    let G (A : Matrix (Fin 1) (Fin 1) (ZMod 2)) :=
      (Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) A).submatrix id finSumFinEquiv.symm
    IsMDSCode (LinearMap.range (G 1).vecMulLinear) ∧
      ¬ IsMDSCode (LinearMap.range (G 0).vecMulLinear) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  dsimp only
  rw [isMDSCode_systematic_iff_totallyRegular, isMDSCode_systematic_iff_totallyRegular]
  constructor
  · intro s f g hf _
    have hs : s ≤ 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    cases s with
    | zero => simp
    | succ s =>
      have : s = 0 := by omega
      subst s
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, Subsingleton.elim (f 0) (g 0),
        Matrix.one_apply_eq]
      exact one_ne_zero
  · intro h
    exact h.apply_ne_zero 0 0 rfl

end Cslib.Code.MacWilliamsGleason
