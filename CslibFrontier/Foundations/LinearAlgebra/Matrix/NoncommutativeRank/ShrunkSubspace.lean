/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolynomialDegree
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Shrunk subspaces, noncommutative matrix rank, and tensor blow-ups

This module develops the foundational linear-algebraic theory of noncommutative matrix rank
(`ncRank`), shrunk subspaces, Hall-blockers / `r`-decomposability, and rectangular tensor blow-ups
for tuples of square matrices `A : ι → Matrix α α K` over an arbitrary field `K`.

## Main definitions

* `Cslib.NoncommutativeRank.imageSubspace`: joint image `⨆ i, U.map (A i).mulVecLin` of a
  subspace `U` under a matrix tuple `A`.
* `Cslib.NoncommutativeRank.IsShrunkSubspace`, `Cslib.NoncommutativeRank.HasShrunkSubspace`:
  `c`-shrunk subspaces satisfying `finrank (imageSubspace A U) + c ≤ finrank U`.
* `Cslib.NoncommutativeRank.ncRank`, `Cslib.NoncommutativeRank.IsFullNCRank`: noncommutative rank
  defined via `Nat.findGreatest` (avoiding `sInf` empty-set defaults) and full noncommutative rank.
* `Cslib.NoncommutativeRank.maxRank`: commutative maximum rank of linear combinations
  `∑ i, c i • A i`.
* `Cslib.NoncommutativeRank.blowUp`, `Cslib.NoncommutativeRank.blowUpRank`,
  `Cslib.NoncommutativeRank.blowUpBasis`: rectangular tensor blow-ups `∑ i, T i ⊗ₖ A i`, their
  maximum rank, and the standard `d × d` blow-up spanning tuple.
* `Cslib.NoncommutativeRank.blockLift`, `Cslib.NoncommutativeRank.sliceSpan`: block-lifted
  subspaces `K^d ⊗ U` and slice spans for blow-up modules.

## Main results

* `Cslib.NoncommutativeRank.hasShrunkSubspace_iff_ncRank_add_le`,
  `Cslib.NoncommutativeRank.isFullNCRank_iff_not_hasShrunkSubspace`,
  `Cslib.NoncommutativeRank.ncRank_transpose`: exact shrunk-subspace and transpose
  characterizations of `ncRank`.
* `Cslib.NoncommutativeRank.hasShrunkSubspace_iff_exists_zeroBlock`,
  `Cslib.NoncommutativeRank.ncRank_le_iff_exists_zeroBlock`: Hall-blocker and `r`-decomposability
  equivalences ([GargGurvitsOliveiraWigderson2020, Theorem 1.17]; the `c = 1` case is Theorem
  1.4(5)-(6); [FortinReutenauer2004]).
* `Cslib.NoncommutativeRank.rank_blowUp_le`,
  `Cslib.NoncommutativeRank.blowUpRank_le_of_hasShrunkSubspace`,
  `Cslib.NoncommutativeRank.blowUpRank_le_ncRank_mul`,
  `Cslib.NoncommutativeRank.maxRank_le_ncRank`: blow-up and commutative rank upper bounds.
* `Cslib.NoncommutativeRank.isBlowUpBimodule_iff`,
  `Cslib.NoncommutativeRank.imageSubspace_blowUpBasis`,
  `Cslib.NoncommutativeRank.hasShrunkSubspace_blowUpBasis_descent`,
  `Cslib.NoncommutativeRank.ncRank_blowUpBasis`: bimodule characterization of blow-up matrix spaces
  and shrunk-subspace descent from `A^{[d]}` to `A` dividing by `d`
  ([IvanyosQiaoSubrahmanyam2017, Propositions 5.1-5.2, arXiv:1508.00690v2 pp. 15-16]).
* `Cslib.NoncommutativeRank.exists_eval_pencil_rank_gt`,
  `Cslib.NoncommutativeRank.ncRank_le_two_mul_maxRank`: shared polynomial-pencil rank-increase
  engine and the Fortin-Reutenauer factor-2 bound `ncRank A ≤ 2 * maxRank A` whenever
  `(maxRank A : ℕ∞) < ENat.card K` ([FortinReutenauer2004];
  [GargGurvitsOliveiraWigderson2020, Theorem 1.20, p. 10]).

## References

* [H. Derksen and V. Makam, *Polynomial degree bounds for matrix
  semi-invariants*][DerksenMakam2017], Adv. Math. 310:44-63, 2017 (arXiv:1512.03393v1).
* [M. Fortin and C. Reutenauer, *Commutative/noncommutative rank of linear matrices and subspaces
  of matrices of low rank*][FortinReutenauer2004], Sem. Lothar. Combin. 52:B52f, 2004.
* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Found. Comput. Math. 20(2):223-290, 2020
  (arXiv:1511.03730v4).
* [G. Ivanyos, Y. Qiao, and K. V. Subrahmanyam, *Non-commutative Edmonds' problem and matrix
  semi-invariants*][IvanyosQiaoSubrahmanyam2017], Comput. Complexity 26(3):717-763, 2017
  (arXiv:1508.00690v2).
* [G. Ivanyos, Y. Qiao, and K. V. Subrahmanyam, *Constructive non-commutative rank computation is
  in deterministic polynomial time*][IvanyosQiaoSubrahmanyam2018], Comput. Complexity
  27(4):561-593, 2018 (arXiv:1512.03531v6).

## Attribution

Builds on `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean` (Samuel Schlesinger,
Karn Seth, Sam McGuire), `CslibFrontier/Foundations/LinearAlgebra/FinrankMap.lean`
(Daniel M. Borkhus, Samuel Schlesinger),
`CslibFrontier/Foundations/LinearAlgebra/Matrix/PolynomialDegree.lean` (Mayank Rathee),
and `CslibFrontier/Foundations/Algebra/Polynomial/RootCount.lean`
(Erik Demaine, Samuel Schlesinger).
-/

public section

namespace Cslib.NoncommutativeRank

open Matrix
open scoped BigOperators Kronecker

/-! ### Joint image subspace -/

section ImageSubspace

variable {K : Type*} [Field K] {ι α β : Type*} [Fintype β]

/-- The joint image subspace `∑ i, A i (U)` of a subspace `U` under a matrix tuple `A`. -/
def imageSubspace (A : ι → Matrix α β K) (U : Submodule K (β → K)) : Submodule K (α → K) :=
  ⨆ i : ι, U.map (A i).mulVecLin

/-- Defining equation for `imageSubspace`. -/
@[scoped grind =]
theorem imageSubspace_eq (A : ι → Matrix α β K) (U : Submodule K (β → K)) :
    imageSubspace A U = ⨆ i : ι, U.map (A i).mulVecLin := by
  rw [imageSubspace]

/-- The joint image of the zero subspace is zero. -/
@[simp, scoped grind =]
theorem imageSubspace_bot (A : ι → Matrix α β K) :
    imageSubspace A (⊥ : Submodule K (β → K)) = ⊥ := by
  simp [imageSubspace]

/-- `imageSubspace A U ≤ W` holds if and only if each matrix maps `U` into `W`. -/
@[simp, scoped grind =]
theorem imageSubspace_le_iff (A : ι → Matrix α β K) (U : Submodule K (β → K))
    (W : Submodule K (α → K)) :
    imageSubspace A U ≤ W ↔ ∀ i, U.map (A i).mulVecLin ≤ W := by
  rw [imageSubspace_eq, iSup_le_iff]

/-- Applying any member matrix `A i` to a vector in `U` lands in `imageSubspace A U`. -/
theorem mulVec_mem_imageSubspace {A : ι → Matrix α β K} {U : Submodule K (β → K)}
    (i : ι) {u : β → K} (hu : u ∈ U) :
    A i *ᵥ u ∈ imageSubspace A U :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hu)

/-- `imageSubspace A` is monotone in the subspace argument. -/
theorem imageSubspace_mono (A : ι → Matrix α β K) : Monotone (imageSubspace A) := by
  intro U V hUV
  rw [imageSubspace_le_iff]
  exact fun i => (Submodule.map_mono hUV).trans (le_iSup (fun j => V.map (A j).mulVecLin) i)

/-- `imageSubspace A` distributes over finite joins of subspaces. -/
@[simp, scoped grind =]
theorem imageSubspace_sup (A : ι → Matrix α β K) (U V : Submodule K (β → K)) :
    imageSubspace A (U ⊔ V) = imageSubspace A U ⊔ imageSubspace A V := by
  simp only [imageSubspace, Submodule.map_sup, iSup_sup_eq]

/-- Any matrix in the linear span of `A` maps `U` into `imageSubspace A U`. -/
theorem map_le_imageSubspace_of_mem_span {A : ι → Matrix α β K} {M : Matrix α β K}
    (hM : M ∈ Submodule.span K (Set.range A)) (U : Submodule K (β → K)) :
    U.map M.mulVecLin ≤ imageSubspace A U := by
  refine Submodule.span_induction (motive := fun N _ => U.map N.mulVecLin ≤ imageSubspace A U)
    ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨i, rfl⟩
    exact le_iSup (fun j => U.map (A j).mulVecLin) i
  · simp [Matrix.mulVecLin_zero]
  · intro X Y _ _ hX hY
    rintro _ ⟨u, hu, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hX ⟨u, hu, rfl⟩) (hY ⟨u, hu, rfl⟩)
  · intro c X _ hX
    rintro _ ⟨u, hu, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (hX ⟨u, hu, rfl⟩)

end ImageSubspace

/-! ### Shrunk subspaces and noncommutative rank -/

section ShrunkAndNCRank

variable {K : Type*} [Field K] {ι α : Type*} [Fintype α]

/-- A subspace `U` is `c`-shrunk by `A` if `dim (A · U) + c ≤ dim U`. -/
def IsShrunkSubspace (A : ι → Matrix α α K) (c : ℕ) (U : Submodule K (α → K)) : Prop :=
  Module.finrank K (imageSubspace A U) + c ≤ Module.finrank K U

/-- Defining equivalence for `IsShrunkSubspace`. -/
@[scoped grind =]
theorem isShrunkSubspace_iff (A : ι → Matrix α α K) (c : ℕ) (U : Submodule K (α → K)) :
    IsShrunkSubspace A c U ↔
      Module.finrank K (imageSubspace A U) + c ≤ Module.finrank K U :=
  Iff.rfl

/-- The zero subspace is always `0`-shrunk. -/
@[simp]
theorem isShrunkSubspace_bot_zero (A : ι → Matrix α α K) :
    IsShrunkSubspace A 0 (⊥ : Submodule K (α → K)) := by
  simp [IsShrunkSubspace]

/-- A tuple `A` has a `c`-shrunk subspace if some subspace `U` satisfies
`IsShrunkSubspace A c U`. -/
def HasShrunkSubspace (A : ι → Matrix α α K) (c : ℕ) : Prop :=
  ∃ U : Submodule K (α → K), IsShrunkSubspace A c U

/-- Defining equivalence for `HasShrunkSubspace`. -/
@[scoped grind =]
theorem hasShrunkSubspace_iff (A : ι → Matrix α α K) (c : ℕ) :
    HasShrunkSubspace A c ↔ ∃ U : Submodule K (α → K), IsShrunkSubspace A c U :=
  Iff.rfl

/-- Every matrix tuple has a `0`-shrunk subspace (namely `⊥`). -/
@[simp]
theorem hasShrunkSubspace_zero (A : ι → Matrix α α K) : HasShrunkSubspace A 0 :=
  ⟨⊥, isShrunkSubspace_bot_zero A⟩

/-- Having a `c`-shrunk subspace is downward-closed in `c`. -/
theorem HasShrunkSubspace.mono {A : ι → Matrix α α K} {c c' : ℕ}
    (hcc' : c' ≤ c) (h : HasShrunkSubspace A c) : HasShrunkSubspace A c' := by
  obtain ⟨U, hU⟩ := h
  exact ⟨U, le_trans (Nat.add_le_add_left hcc' _) hU⟩

/-- Any shrinkage `c` is bounded above by the ambient dimension `|α|`. -/
theorem HasShrunkSubspace.le_card {A : ι → Matrix α α K} {c : ℕ}
    (h : HasShrunkSubspace A c) : c ≤ Fintype.card α := by
  obtain ⟨U, hU⟩ := h
  rw [isShrunkSubspace_iff] at hU
  have hle : Module.finrank K U ≤ Fintype.card α := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U
  omega

/-- The noncommutative rank of a square matrix tuple `A`, defined as `|α|` minus the maximum
shrinkage `Nat.findGreatest (HasShrunkSubspace A) |α|`. -/
noncomputable def ncRank (A : ι → Matrix α α K) : ℕ :=
  open scoped Classical in
  Fintype.card α - Nat.findGreatest (HasShrunkSubspace A) (Fintype.card α)

/-- Defining equation for `ncRank`. -/
@[scoped grind =]
theorem ncRank_eq (A : ι → Matrix α α K) :
    open scoped Classical in
    ncRank A = Fintype.card α - Nat.findGreatest (HasShrunkSubspace A) (Fintype.card α) := by
  rw [ncRank]

/-- `ncRank A` never exceeds the ambient matrix dimension `|α|`. -/
theorem ncRank_le_card (A : ι → Matrix α α K) : ncRank A ≤ Fintype.card α := by
  rw [ncRank_eq]
  exact Nat.sub_le _ _

scoped grind_pattern ncRank_le_card => ncRank A

/-- `A` has a `c`-shrunk subspace if and only if `ncRank A + c ≤ |α|`. -/
theorem hasShrunkSubspace_iff_ncRank_add_le (A : ι → Matrix α α K) (c : ℕ) :
    HasShrunkSubspace A c ↔ ncRank A + c ≤ Fintype.card α := by
  classical
  set k := Nat.findGreatest (HasShrunkSubspace A) (Fintype.card α)
  have hk_le : k ≤ Fintype.card α := Nat.findGreatest_le (Fintype.card α)
  have hk_has : HasShrunkSubspace A k :=
    Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) (hasShrunkSubspace_zero A)
  constructor
  · intro hc
    have hck : c ≤ k := Nat.le_findGreatest hc.le_card hc
    rw [ncRank_eq]
    omega
  · intro hle
    have hck : c ≤ k := by
      rw [ncRank_eq] at hle
      omega
    exact hk_has.mono hck

/-- `ncRank A ≤ r` holds if and only if `A` has an `(|α| - r)`-shrunk subspace. -/
theorem ncRank_le_iff_hasShrunkSubspace (A : ι → Matrix α α K) (r : ℕ) :
    ncRank A ≤ r ↔ HasShrunkSubspace A (Fintype.card α - r) := by
  rw [hasShrunkSubspace_iff_ncRank_add_le]
  have hle := ncRank_le_card A
  omega

/-- A tuple has noncommutative rank zero if and only if every matrix in the tuple is zero. -/
theorem ncRank_eq_zero_iff (A : ι → Matrix α α K) : ncRank A = 0 ↔ ∀ i, A i = 0 := by
  constructor
  · intro h0 i
    obtain ⟨U, hU⟩ := (hasShrunkSubspace_iff_ncRank_add_le A (Fintype.card α)).mpr (by omega)
    rw [isShrunkSubspace_iff] at hU
    have hUle : Module.finrank K U ≤ Fintype.card α := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [Module.finrank_fintype_fun_eq_card]
      omega
    have himg : imageSubspace A ⊤ = ⊥ := by
      refine Submodule.finrank_eq_zero.mp ?_
      rw [← hUtop]
      omega
    have hmap : LinearMap.range (A i).mulVecLin = ⊥ := by
      rw [← Submodule.map_top]
      exact le_antisymm (((imageSubspace_le_iff A ⊤ ⊥).mp himg.le) i) bot_le
    exact Matrix.rank_eq_zero_iff.mp (by rw [← Matrix.finrank_range_mulVecLin, hmap, finrank_bot])
  · intro hA
    have himg : imageSubspace A ⊤ = ⊥ := by
      rw [eq_bot_iff, imageSubspace_le_iff]
      intro i
      simp [hA i]
    have hsh : HasShrunkSubspace A (Fintype.card α) :=
      ⟨⊤, by rw [isShrunkSubspace_iff, himg, finrank_bot, zero_add, finrank_top,
        Module.finrank_fintype_fun_eq_card]⟩
    have hle := (hasShrunkSubspace_iff_ncRank_add_le A (Fintype.card α)).mp hsh
    omega

/-- A matrix tuple has full noncommutative rank when `ncRank A = |α|`. -/
def IsFullNCRank (A : ι → Matrix α α K) : Prop :=
  ncRank A = Fintype.card α

/-- Defining equivalence for `IsFullNCRank`. -/
@[scoped grind =]
theorem isFullNCRank_iff (A : ι → Matrix α α K) :
    IsFullNCRank A ↔ ncRank A = Fintype.card α :=
  Iff.rfl

/-- `A` has full noncommutative rank if and only if it has no `1`-shrunk subspace. -/
theorem isFullNCRank_iff_not_hasShrunkSubspace (A : ι → Matrix α α K) :
    IsFullNCRank A ↔ ¬ HasShrunkSubspace A 1 := by
  rw [isFullNCRank_iff, hasShrunkSubspace_iff_ncRank_add_le]
  have hle := ncRank_le_card A
  omega

/-- `A` has full noncommutative rank if and only if no subspace shrinks under `imageSubspace A`. -/
theorem isFullNCRank_iff_forall_finrank_le (A : ι → Matrix α α K) :
    IsFullNCRank A ↔
      ∀ U : Submodule K (α → K), Module.finrank K U ≤ Module.finrank K (imageSubspace A U) := by
  rw [isFullNCRank_iff_not_hasShrunkSubspace, hasShrunkSubspace_iff]
  push Not
  refine forall_congr' fun U => ?_
  rw [isShrunkSubspace_iff]
  omega

end ShrunkAndNCRank

/-! ### Hall-blockers, `r`-decomposability, and transpose invariance -/

section HallBlocker

variable {K : Type*} [Field K] {ι α : Type*}

/-- Subspace of vectors supported on a coordinate finset `S`. -/
private def coordSubspace (S : Finset α) : Submodule K (α → K) where
  carrier := {v | ∀ a ∉ S, v a = 0}
  add_mem' {_ _} hu hv a ha := by simp [hu a ha, hv a ha]
  zero_mem' _ _ := rfl
  smul_mem' _ {_} hv a ha := by simp [hv a ha]

private theorem finrank_coordSubspace (S : Finset α) :
    Module.finrank K (coordSubspace (K := K) S) = S.card := by
  classical
  let e : coordSubspace (K := K) S ≃ₗ[K] (S → K) :=
    { toFun := fun v a => v.val a.val
      invFun := fun f => ⟨fun a => if h : a ∈ S then f ⟨a, h⟩ else 0, fun a ha => by simp [ha]⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext <| funext fun a =>
        if ha : a ∈ S then by simp [ha] else by simp [ha, v.property a ha]
      right_inv := fun f => funext fun a => by simp [a.property] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private theorem finrank_map_of_isUnit [Fintype α] [DecidableEq α]
    {P : Matrix α α K} (hP : IsUnit P) (U : Submodule K (α → K)) :
    Module.finrank K (U.map P.mulVecLin) = Module.finrank K U := by
  obtain ⟨u, rfl⟩ := hP
  have hinj : Function.Injective (u : Matrix α α K).mulVecLin := fun x y h => by
    simpa [Matrix.mulVec_mulVec] using congrArg ((↑u⁻¹ : Matrix α α K) *ᵥ ·) h
  exact (Submodule.equivMapOfInjective _ hinj U).symm.finrank_eq

/-- Any subspace `U ≤ (α → K)` is the image of `coordSubspace C` under an invertible matrix `Q`,
with `C.card = finrank U`. -/
private theorem exists_unit_cols_eq_submodule [Fintype α] [DecidableEq α]
    (U : Submodule K (α → K)) :
    ∃ (Q : Matrix α α K) (C : Finset α), IsUnit Q ∧ C.card = Module.finrank K U ∧
      ∀ v, Q *ᵥ v ∈ U ↔ ∀ b ∉ C, v b = 0 := by
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  have hsum : Module.finrank K U + Module.finrank K V = Fintype.card α := by
    rw [Submodule.finrank_add_eq_of_isCompl hUV, Module.finrank_fintype_fun_eq_card]
  let idx : Fin (Module.finrank K U) ⊕ Fin (Module.finrank K V) ≃ α :=
    Fintype.equivOfCardEq (by simp [hsum])
  let bU := Module.finBasis K U
  let bV := Module.finBasis K V
  let e : (α → K) ≃ₗ[K] (α → K) :=
    ((LinearEquiv.funCongrLeft K K idx).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ K K)).trans
      ((bU.equivFun.symm.prodCongr bV.equivFun.symm).trans (Submodule.prodEquivOfIsCompl U V hUV))
  let Q : Matrix α α K := LinearMap.toMatrix' e.toLinearMap
  let C : Finset α := Finset.univ.image (idx ∘ Sum.inl)
  refine ⟨Q, C, ⟨⟨Q, LinearMap.toMatrix' e.symm.toLinearMap,
    by simp [Q, ← LinearMap.toMatrix'_comp], by simp [Q, ← LinearMap.toMatrix'_comp]⟩, rfl⟩,
    by rw [Finset.card_image_of_injective _ (idx.injective.comp Sum.inl_injective),
      Finset.card_univ, Fintype.card_fin], fun v => ?_⟩
  rw [show Q *ᵥ v = e v by simp [Q]]
  have hmem : e v ∈ U ↔ bV.equivFun.symm (fun k => v (idx (Sum.inr k))) = 0 := by
    change (bU.equivFun.symm (fun j => v (idx (Sum.inl j))) : α → K) +
      (bV.equivFun.symm (fun k => v (idx (Sum.inr k))) : α → K) ∈ U ↔ _
    rw [Submodule.add_mem_iff_right _ (Submodule.coe_mem _)]
    exact ⟨fun h => Subtype.ext (Submodule.disjoint_def.mp hUV.disjoint _ h (Submodule.coe_mem _)),
      fun h => by simp [h]⟩
  rw [hmem, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun h b hb => ?_, fun h => funext fun k => h (idx (Sum.inr k)) (by simp [C])⟩
  obtain ⟨j | k, rfl⟩ := idx.surjective b
  · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hb
  · exact congrFun h k

/-- **Hall-blocker characterization of shrunk subspaces**
([GargGurvitsOliveiraWigderson2020, Theorem 1.17]; the `c = 1` case is Theorem 1.4(5)-(6)): `A`
has a `c`-shrunk subspace if and only if left and right invertible basis changes produce a common
`R × C` zero block in all `P * A i * Q` with `|α| + c ≤ |R| + |C|`. -/
theorem hasShrunkSubspace_iff_exists_zeroBlock [Fintype α] [DecidableEq α]
    (A : ι → Matrix α α K) (c : ℕ) :
    HasShrunkSubspace A c ↔
      ∃ (P Q : Matrix α α K), IsUnit P ∧ IsUnit Q ∧
        ∃ (R C : Finset α), Fintype.card α + c ≤ R.card + C.card ∧
          ∀ i, ∀ a ∈ R, ∀ b ∈ C, (P * A i * Q) a b = 0 := by
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨Q, C, hQ, hCcard, hQmem⟩ := exists_unit_cols_eq_submodule (K := K) U
    obtain ⟨_, Rcomp, ⟨uP, rfl⟩, hRcard, hPmem⟩ :=
      exists_unit_cols_eq_submodule (K := K) (imageSubspace A U)
    refine ⟨(↑uP⁻¹ : Matrix α α K), Q, (uP⁻¹).isUnit, hQ, Rcompᶜ, C, ?_, fun i a ha b hb => ?_⟩
    · have hle : Module.finrank K (imageSubspace A U) ≤ Fintype.card α := by
        simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (imageSubspace A U)
      rw [Finset.card_compl, hRcard, hCcard]
      have := (isShrunkSubspace_iff A c U).1 hU
      omega
    · have hcol : Q *ᵥ Pi.single b 1 ∈ U := (hQmem _).2 fun b' hb' =>
        Pi.single_eq_of_ne (fun h : b' = b => hb' (h ▸ hb)) _
      have hmul : (uP : Matrix α α K) *ᵥ ((↑uP⁻¹ : Matrix α α K) *ᵥ
          (A i *ᵥ (Q *ᵥ Pi.single b 1))) ∈ imageSubspace A U := by
        simpa [Matrix.mulVec_mulVec] using mulVec_mem_imageSubspace i hcol
      have hzero := (hPmem _).1 hmul a (Finset.mem_compl.1 ha)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hzero
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hzero
  · rintro ⟨P, Q, hP, hQ, R, C, hcard, hzero⟩
    let U : Submodule K (α → K) := (coordSubspace (K := K) C).map Q.mulVecLin
    have hPimg : (imageSubspace A U).map P.mulVecLin ≤ coordSubspace (K := K) Rᶜ := by
      rw [Submodule.map_le_iff_le_comap, imageSubspace_le_iff]
      rintro i _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ a ha
      change (P *ᵥ (A i *ᵥ (Q *ᵥ v))) a = 0
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ =>
        if hb : b ∈ C then by simp [hzero i a (by simpa using ha) b hb] else by simp [hv b hb]
    have hUfin : Module.finrank K U = C.card :=
      (finrank_map_of_isUnit hQ _).trans (finrank_coordSubspace C)
    have himgFin : Module.finrank K (imageSubspace A U) ≤ Fintype.card α - R.card :=
      (finrank_map_of_isUnit hP _).symm.trans_le <| (Submodule.finrank_mono hPimg).trans_eq <|
        (finrank_coordSubspace Rᶜ).trans (Finset.card_compl R)
    have hRle : R.card ≤ Fintype.card α := Finset.card_le_univ R
    exact ⟨U, (isShrunkSubspace_iff A c U).2 (by omega)⟩

/-- **`r`-decomposability equivalence** ([GargGurvitsOliveiraWigderson2020, Theorem 1.17];
[FortinReutenauer2004]): `ncRank A ≤ r` if and only if invertible `P, Q` create a common `R × C`
zero block in all `P * A i * Q` with `2 * |α| ≤ |R| + |C| + r`. -/
theorem ncRank_le_iff_exists_zeroBlock [Fintype α] [DecidableEq α]
    (A : ι → Matrix α α K) (r : ℕ) :
    ncRank A ≤ r ↔
      ∃ (P Q : Matrix α α K), IsUnit P ∧ IsUnit Q ∧
        ∃ (R C : Finset α), 2 * Fintype.card α ≤ R.card + C.card + r ∧
          ∀ i, ∀ a ∈ R, ∀ b ∈ C, (P * A i * Q) a b = 0 := by
  rw [ncRank_le_iff_hasShrunkSubspace, hasShrunkSubspace_iff_exists_zeroBlock]
  constructor
  · rintro ⟨P, Q, hP, hQ, R, C, hcard, hzero⟩
    exact ⟨P, Q, hP, hQ, R, C, by omega, hzero⟩
  · rintro ⟨P, Q, hP, hQ, R, C, hcard, hzero⟩
    by_cases hr : r ≤ Fintype.card α
    · exact ⟨P, Q, hP, hQ, R, C, by omega, hzero⟩
    · refine ⟨1, 1, isUnit_one, isUnit_one, ∅, Finset.univ, ?_, fun _ _ ha => by simp at ha⟩
      simp only [Finset.card_empty, Finset.card_univ, zero_add]
      omega

private theorem isUnit_transpose [Fintype α] [DecidableEq α] {M : Matrix α α K} (hM : IsUnit M) :
    IsUnit Mᵀ := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨⟨(u : Matrix α α K)ᵀ, (↑u⁻¹ : Matrix α α K)ᵀ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Transposing every matrix in `A` preserves the existence of a `c`-shrunk subspace. -/
theorem hasShrunkSubspace_transpose_iff [Fintype α] (A : ι → Matrix α α K) (c : ℕ) :
    HasShrunkSubspace (fun i => (A i)ᵀ) c ↔ HasShrunkSubspace A c := by
  classical
  have forward : ∀ (B : ι → Matrix α α K),
      HasShrunkSubspace B c → HasShrunkSubspace (fun i => (B i)ᵀ) c := by
    intro B hB
    rw [hasShrunkSubspace_iff_exists_zeroBlock] at hB ⊢
    obtain ⟨P, Q, hP, hQ, R, C, hcard, hzero⟩ := hB
    refine ⟨Qᵀ, Pᵀ, isUnit_transpose hQ, isUnit_transpose hP, C, R, by omega, ?_⟩
    intro i b hb a ha
    have hmul : (Qᵀ * (B i)ᵀ * Pᵀ) b a = (P * B i * Q) a b := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mul_assoc,
        Matrix.transpose_apply]
    rw [hmul]
    exact hzero i a ha b hb
  exact ⟨fun h => by simpa using forward (fun i => (A i)ᵀ) h, forward A⟩

/-- Noncommutative rank is invariant under transposing all matrices in the tuple. -/
@[simp]
theorem ncRank_transpose [Fintype α] (A : ι → Matrix α α K) :
    ncRank (fun i => (A i)ᵀ) = ncRank A := by
  classical
  simp only [ncRank_eq]
  congr 1
  congr 1
  funext c
  exact propext (hasShrunkSubspace_transpose_iff A c)

end HallBlocker

/-! ### Commutative maximum rank, tensor blow-ups, and block subspaces -/

section BlowUp

variable {K : Type*} [Field K] {ι α : Type*}

/-- The commutative maximum rank of a matrix tuple `A`, defined via `Nat.findGreatest`. -/
noncomputable def maxRank [Fintype ι] [Fintype α] (A : ι → Matrix α α K) : ℕ :=
  open scoped Classical in
  Nat.findGreatest (fun r => ∃ c : ι → K, (∑ i : ι, c i • A i).rank = r) (Fintype.card α)

/-- Defining equation for `maxRank`. -/
@[scoped grind =]
theorem maxRank_eq [Fintype ι] [Fintype α] (A : ι → Matrix α α K) :
    open scoped Classical in
    maxRank A =
      Nat.findGreatest (fun r => ∃ c : ι → K, (∑ i : ι, c i • A i).rank = r) (Fintype.card α) := by
  rw [maxRank]

/-- `maxRank A` never exceeds the ambient matrix dimension `|α|`. -/
theorem maxRank_le_card [Fintype ι] [Fintype α] (A : ι → Matrix α α K) :
    maxRank A ≤ Fintype.card α := by
  classical
  rw [maxRank_eq]
  exact Nat.findGreatest_le (Fintype.card α)

scoped grind_pattern maxRank_le_card => maxRank A

/-- Every linear combination `∑ i, c i • A i` has rank at most `maxRank A`. -/
theorem rank_sum_smul_le_maxRank [Fintype ι] [Fintype α] (A : ι → Matrix α α K) (c : ι → K) :
    (∑ i : ι, c i • A i).rank ≤ maxRank A := by
  classical
  rw [maxRank_eq]
  exact Nat.le_findGreatest (Matrix.rank_le_card_width _) ⟨c, rfl⟩

/-- `maxRank A` is attained by some linear combination `∑ i, c i • A i`. -/
theorem exists_rank_sum_smul_eq_maxRank [Fintype ι] [Fintype α] (A : ι → Matrix α α K) :
    ∃ c : ι → K, (∑ i : ι, c i • A i).rank = maxRank A := by
  classical
  rw [maxRank_eq]
  have h0 : ∃ c : ι → K, (∑ i : ι, c i • A i).rank = 0 := ⟨0, by simp⟩
  exact Nat.findGreatest_spec (P := fun r => ∃ c : ι → K, (∑ i : ι, c i • A i).rank = r)
    (Nat.zero_le (Fintype.card α)) h0

/-- Rectangular tensor blow-up `∑ i, T i ⊗ₖ A i` of a matrix tuple `A` by matrices `T`. -/
def blowUp {R : Type*} [CommSemiring R] [Fintype ι] {β γ : Type*}
    (A : ι → Matrix α α R) (T : ι → Matrix β γ R) : Matrix (β × α) (γ × α) R :=
  ∑ i : ι, T i ⊗ₖ A i

/-- Defining equation for `blowUp`. -/
@[scoped grind =]
theorem blowUp_eq {R : Type*} [CommSemiring R] [Fintype ι] {β γ : Type*}
    (A : ι → Matrix α α R) (T : ι → Matrix β γ R) :
    blowUp A T = ∑ i : ι, T i ⊗ₖ A i := by
  rw [blowUp]

/-- Entrywise formula for `blowUp A T`. -/
@[simp, scoped grind =]
theorem blowUp_apply {R : Type*} [CommSemiring R] [Fintype ι] {β γ : Type*}
    (A : ι → Matrix α α R) (T : ι → Matrix β γ R) (a : β) (x : α) (b : γ) (y : α) :
    blowUp A T (a, x) (b, y) = ∑ i : ι, T i a b * A i x y := by
  simp [blowUp, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- Blowing up by the zero tuple produces the zero matrix. -/
@[simp, scoped grind =]
theorem blowUp_zero {R : Type*} [CommSemiring R] [Fintype ι] {β γ : Type*}
    (A : ι → Matrix α α R) :
    blowUp A (0 : ι → Matrix β γ R) = 0 := by
  simp [blowUp]

/-- `blowUp A` is additive in the coefficient tuple `T`. -/
@[simp, scoped grind =]
theorem blowUp_add {R : Type*} [CommSemiring R] [Fintype ι] {β γ : Type*}
    (A : ι → Matrix α α R) (T₁ T₂ : ι → Matrix β γ R) :
    blowUp A (T₁ + T₂) = blowUp A T₁ + blowUp A T₂ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [Finset.sum_add_distrib, add_mul]

/-- `blowUp A` is homogeneous in the coefficient tuple `T`. -/
@[simp, scoped grind =]
theorem blowUp_smul {R : Type*} [CommSemiring R] [Fintype ι] {β γ : Type*}
    (A : ι → Matrix α α R) (c : R) (T : ι → Matrix β γ R) :
    blowUp A (c • T) = c • blowUp A T := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [Finset.mul_sum, mul_assoc]

/-- Maximum rank of a `p × q` tensor blow-up of `A`, defined via `Nat.findGreatest`
([DerksenMakam2017, §2]). -/
noncomputable def blowUpRank [Fintype ι] [Fintype α] (A : ι → Matrix α α K) (p q : ℕ) : ℕ :=
  open scoped Classical in
  Nat.findGreatest
    (fun r => ∃ T : ι → Matrix (Fin p) (Fin q) K, (blowUp A T).rank = r)
    (min (p * Fintype.card α) (q * Fintype.card α))

/-- Defining equation for `blowUpRank`. -/
@[scoped grind =]
theorem blowUpRank_eq [Fintype ι] [Fintype α] (A : ι → Matrix α α K) (p q : ℕ) :
    open scoped Classical in
    blowUpRank A p q =
      Nat.findGreatest
        (fun r => ∃ T : ι → Matrix (Fin p) (Fin q) K, (blowUp A T).rank = r)
        (min (p * Fintype.card α) (q * Fintype.card α)) := by
  rw [blowUpRank]

/-- `blowUpRank A p q` is bounded by `p * |α|`. -/
theorem blowUpRank_le_left [Fintype ι] [Fintype α] (A : ι → Matrix α α K) (p q : ℕ) :
    blowUpRank A p q ≤ p * Fintype.card α := by
  classical
  rw [blowUpRank_eq]
  exact (Nat.findGreatest_le _).trans (min_le_left _ _)

scoped grind_pattern blowUpRank_le_left => blowUpRank A p q

/-- `blowUpRank A p q` is bounded by `q * |α|`. -/
theorem blowUpRank_le_right [Fintype ι] [Fintype α] (A : ι → Matrix α α K) (p q : ℕ) :
    blowUpRank A p q ≤ q * Fintype.card α := by
  classical
  rw [blowUpRank_eq]
  exact (Nat.findGreatest_le _).trans (min_le_right _ _)

scoped grind_pattern blowUpRank_le_right => blowUpRank A p q

/-- Every `p × q` blow-up `blowUp A T` has rank at most `blowUpRank A p q`. -/
theorem rank_blowUp_le_blowUpRank [Fintype ι] [Fintype α] (A : ι → Matrix α α K) {p q : ℕ}
    (T : ι → Matrix (Fin p) (Fin q) K) :
    (blowUp A T).rank ≤ blowUpRank A p q := by
  classical
  rw [blowUpRank_eq]
  refine Nat.le_findGreatest ?_ ⟨T, rfl⟩
  rw [le_min_iff]
  exact ⟨by simpa using Matrix.rank_le_card_height (blowUp A T),
    by simpa using Matrix.rank_le_card_width (blowUp A T)⟩

/-- `blowUpRank A p q` is attained by some `p × q` matrix tuple `T`. -/
theorem exists_rank_blowUp_eq_blowUpRank [Fintype ι] [Fintype α] (A : ι → Matrix α α K)
    (p q : ℕ) :
    ∃ T : ι → Matrix (Fin p) (Fin q) K, (blowUp A T).rank = blowUpRank A p q := by
  classical
  rw [blowUpRank_eq]
  have h0 : ∃ T : ι → Matrix (Fin p) (Fin q) K, (blowUp A T).rank = 0 := ⟨0, by simp⟩
  exact Nat.findGreatest_spec
    (P := fun r => ∃ T : ι → Matrix (Fin p) (Fin q) K, (blowUp A T).rank = r)
    (Nat.zero_le _) h0

/-- The `1 × 1` blow-up rank coincides with the commutative maximum rank `maxRank A`. -/
@[simp, scoped grind =]
theorem blowUpRank_one_one [Fintype ι] [Fintype α] (A : ι → Matrix α α K) :
    blowUpRank A 1 1 = maxRank A := by
  have hreindex : ∀ c : ι → K,
      (blowUp A (fun i => Matrix.of fun (_ _ : Fin 1) => c i)).rank =
        (∑ i : ι, c i • A i).rank := by
    intro c
    have hsub : (blowUp A (fun i => Matrix.of fun (_ _ : Fin 1) => c i)).submatrix
        (Equiv.uniqueProd α (Fin 1)).symm (Equiv.uniqueProd α (Fin 1)).symm =
        ∑ i : ι, c i • A i := by
      ext x y
      simp [Matrix.sum_apply]
    rw [← hsub, Matrix.rank_submatrix]
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A 1 1
    rw [← hT]
    have hTeq : T = fun i => Matrix.of fun (_ _ : Fin 1) => T i 0 0 := by
      funext i
      ext a b
      rw [Fin.eq_zero a, Fin.eq_zero b]
      rfl
    rw [hTeq, hreindex]
    exact rank_sum_smul_le_maxRank A (fun i => T i 0 0)
  · obtain ⟨c, hc⟩ := exists_rank_sum_smul_eq_maxRank A
    rw [← hc, ← hreindex c]
    exact rank_blowUp_le_blowUpRank A _

/-- The standard spanning tuple `E_{a, b} ⊗ₖ A i` for the `d × d` blow-up space `A^{[d]}`. -/
def blowUpBasis {R : Type*} [CommSemiring R] (A : ι → Matrix α α R) (d : ℕ) :
    (Fin d × Fin d × ι) → Matrix (Fin d × α) (Fin d × α) R :=
  fun ⟨a, b, i⟩ => Matrix.single a b (1 : R) ⊗ₖ A i

/-- Defining equation for `blowUpBasis`. -/
@[simp, scoped grind =]
theorem blowUpBasis_apply {R : Type*} [CommSemiring R] (A : ι → Matrix α α R) (d : ℕ)
    (a b : Fin d) (i : ι) :
    blowUpBasis A d (a, b, i) = Matrix.single a b (1 : R) ⊗ₖ A i := by
  rw [blowUpBasis]

/-- Every `d × d` blow-up `blowUp A T` lies in the `K`-span of `blowUpBasis A d`. -/
theorem blowUp_mem_span_blowUpBasis [Fintype ι] (A : ι → Matrix α α K) {d : ℕ}
    (T : ι → Matrix (Fin d) (Fin d) K) :
    blowUp A T ∈ Submodule.span K (Set.range (blowUpBasis A d)) := by
  have hT : blowUp A T = ∑ i : ι, ∑ a : Fin d, ∑ b : Fin d,
      T i a b • blowUpBasis A d (a, b, i) := by
    ext ⟨a', x⟩ ⟨b', y⟩
    simp only [blowUp_apply, Matrix.sum_apply, Matrix.smul_apply, blowUpBasis_apply,
      Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ b') h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro h
      exact absurd (Finset.mem_univ a') h
  rw [hT]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b, i), rfl⟩)

/-- The block-lifted subspace `K^d ⊗ U = {w : Fin d × α → K | ∀ a, (w (a, ·)) ∈ U}`. -/
def blockLift (d : ℕ) (U : Submodule K (α → K)) : Submodule K (Fin d × α → K) where
  carrier := {w | ∀ a : Fin d, (fun x => w (a, x)) ∈ U}
  add_mem' {_ _} hu hv a := U.add_mem (hu a) (hv a)
  zero_mem' _ := U.zero_mem
  smul_mem' c {_} hv a := U.smul_mem c (hv a)

/-- Membership criterion for `blockLift`. -/
@[simp, scoped grind =]
theorem mem_blockLift {d : ℕ} {U : Submodule K (α → K)} {w : Fin d × α → K} :
    w ∈ blockLift d U ↔ ∀ a : Fin d, (fun x => w (a, x)) ∈ U :=
  Iff.rfl

/-- `blockLift d ⊥ = ⊥`. -/
@[simp, scoped grind =]
theorem blockLift_bot (d : ℕ) : blockLift d (⊥ : Submodule K (α → K)) = ⊥ := by
  ext w
  simp [funext_iff, Prod.forall]

/-- `blockLift d ⊤ = ⊤`. -/
@[simp, scoped grind =]
theorem blockLift_top (d : ℕ) : blockLift d (⊤ : Submodule K (α → K)) = ⊤ := by
  ext w
  simp

/-- `blockLift d` is monotone in the underlying subspace. -/
theorem blockLift_mono (d : ℕ) : Monotone (blockLift (K := K) (α := α) d) :=
  fun _ _ h _ hw a => h (hw a)

/-- The dimension of `blockLift d U` is `d * dim U`. -/
@[simp]
theorem finrank_blockLift [Finite α] (d : ℕ) (U : Submodule K (α → K)) :
    Module.finrank K (blockLift d U) = d * Module.finrank K U := by
  let _ := Fintype.ofFinite α
  let e : blockLift d U ≃ₗ[K] (Fin d → U) :=
    { toFun := fun w a => ⟨fun x => w.val (a, x), w.property a⟩
      invFun := fun f => ⟨fun p => (f p.1).val p.2, fun a => (f a).property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The linear projection extracting the `b`-th block slice of a vector in `Fin d × α → K`. -/
private def sliceLin (d : ℕ) (b : Fin d) : (Fin d × α → K) →ₗ[K] (α → K) where
  toFun v x := v (b, x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear embedding placing a vector in `α → K` into the `a`-th block of `Fin d × α → K`. -/
private def embedBlockLin (d : ℕ) (a : Fin d) : (α → K) →ₗ[K] (Fin d × α → K) where
  toFun u p := if p.1 = a then u p.2 else 0
  map_add' u v := by
    funext ⟨a', x⟩
    by_cases h : a' = a
    · simp [h]
    · simp [h]
  map_smul' c u := by
    funext ⟨a', x⟩
    by_cases h : a' = a
    · simp [h]
    · simp [h]

/-- The subspace of `α → K` spanned by all `d` block slices of vectors in `W ≤ (Fin d × α → K)`. -/
def sliceSpan {d : ℕ} (W : Submodule K (Fin d × α → K)) : Submodule K (α → K) :=
  ⨆ b : Fin d, W.map (sliceLin d b)

/-- `sliceSpan W ≤ U` if and only if every slice of every vector in `W` lies in `U`. -/
@[simp, scoped grind =]
theorem sliceSpan_le_iff {d : ℕ} (W : Submodule K (Fin d × α → K)) (U : Submodule K (α → K)) :
    sliceSpan W ≤ U ↔ ∀ v ∈ W, ∀ b : Fin d, (fun x => v (b, x)) ∈ U := by
  simp only [sliceSpan, iSup_le_iff, Submodule.map_le_iff_le_comap]
  exact ⟨fun h v hv b => h b hv, fun h b v hv => h v hv b⟩

/-- Every block slice of a vector in `W` belongs to `sliceSpan W`. -/
theorem slice_mem_sliceSpan {d : ℕ} {W : Submodule K (Fin d × α → K)} {v : Fin d × α → K}
    (hv : v ∈ W) (b : Fin d) :
    (fun x => v (b, x)) ∈ sliceSpan W :=
  (sliceSpan_le_iff W (sliceSpan W)).mp le_rfl v hv b

/-- Every subspace `W` is contained in the block lift of its slice span. -/
theorem le_blockLift_sliceSpan {d : ℕ} (W : Submodule K (Fin d × α → K)) :
    W ≤ blockLift d (sliceSpan W) :=
  fun _ hv b => slice_mem_sliceSpan hv b

/-- For `0 < d`, taking the slice span of `blockLift d U` recovers `U`. -/
@[simp, scoped grind =]
theorem sliceSpan_blockLift {d : ℕ} (hd : 0 < d) (U : Submodule K (α → K)) :
    sliceSpan (blockLift d U) = U := by
  refine le_antisymm ((sliceSpan_le_iff _ _).mpr fun v hv b => hv b) ?_
  intro u hu
  let a0 : Fin d := ⟨0, hd⟩
  have hmem : (fun p : Fin d × α => u p.2) ∈ blockLift d U := fun _ => hu
  exact slice_mem_sliceSpan hmem a0

end BlowUp

/-! ### Blow-up rank upper bound and `maxRank ≤ ncRank` -/

section UpperBounds

variable {K : Type*} [Field K] {ι α : Type*} [Fintype α]

/-- Rectangular blow-up rank upper bound from an arbitrary subspace `U`
([DerksenMakam2017, §2]). -/
theorem rank_blowUp_le [Fintype ι] (A : ι → Matrix α α K) (U : Submodule K (α → K))
    {p q : ℕ} (T : ι → Matrix (Fin p) (Fin q) K) :
    (blowUp A T).rank ≤
      p * Module.finrank K (imageSubspace A U) + q * (Fintype.card α - Module.finrank K U) := by
  have hmap : (blockLift q U).map (blowUp A T).mulVecLin ≤ blockLift p (imageSubspace A U) := by
    rintro _ ⟨v, hv, rfl⟩ a
    change (fun x => (blowUp A T *ᵥ v) (a, x)) ∈ imageSubspace A U
    have hslice : (fun x => (blowUp A T *ᵥ v) (a, x)) =
        ∑ i : ι, ∑ b : Fin q, T i a b • (A i *ᵥ fun y => v (b, y)) := by
      funext x
      simp only [Matrix.mulVec, dotProduct, blowUp_apply, Fintype.sum_prod_type, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hslice]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (mulVec_mem_imageSubspace i (hv b))
  have hbound :=
    Cslib.ForMathlib.LinearMap.finrank_range_le_finrank_map_add_codim (blowUp A T).mulVecLin
      (blockLift q U)
  have hle_img : Module.finrank K ((blockLift q U).map (blowUp A T).mulVecLin) ≤
      p * Module.finrank K (imageSubspace A U) := by
    simpa [finrank_blockLift] using Submodule.finrank_mono hmap
  have hUle : Module.finrank K U ≤ Fintype.card α := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, finrank_blockLift] at hbound
  have hmul : q * Fintype.card α - q * Module.finrank K U =
      q * (Fintype.card α - Module.finrank K U) := (Nat.mul_sub_left_distrib _ _ _).symm
  omega

/-- **Blow-up upper bound**: a `c`-shrunk subspace forces `blowUpRank A d d ≤ (|α| - c) * d`. -/
theorem blowUpRank_le_of_hasShrunkSubspace [Fintype ι] {A : ι → Matrix α α K} {c : ℕ}
    (h : HasShrunkSubspace A c) (d : ℕ) :
    blowUpRank A d d ≤ (Fintype.card α - c) * d := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨T, hT⟩ := exists_rank_blowUp_eq_blowUpRank A d d
  rw [← hT]
  have hbound := rank_blowUp_le A U T
  have hUle : Module.finrank K U ≤ Fintype.card α := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U
  rw [isShrunkSubspace_iff] at hU
  have hsum : Module.finrank K (imageSubspace A U) + (Fintype.card α - Module.finrank K U) ≤
      Fintype.card α - c := by omega
  calc (blowUp A T).rank
      ≤ d * Module.finrank K (imageSubspace A U) + d * (Fintype.card α - Module.finrank K U) :=
        hbound
    _ = d * (Module.finrank K (imageSubspace A U) + (Fintype.card α - Module.finrank K U)) :=
        (Nat.mul_add _ _ _).symm
    _ ≤ d * (Fintype.card α - c) := Nat.mul_le_mul_left d hsum
    _ = (Fintype.card α - c) * d := Nat.mul_comm _ _

/-- For every `d`, the `d × d` blow-up rank is at most `ncRank A * d`. -/
theorem blowUpRank_le_ncRank_mul [Fintype ι] (A : ι → Matrix α α K) (d : ℕ) :
    blowUpRank A d d ≤ ncRank A * d := by
  have hsh : HasShrunkSubspace A (Fintype.card α - ncRank A) :=
    (ncRank_le_iff_hasShrunkSubspace A (ncRank A)).mp le_rfl
  have hle := blowUpRank_le_of_hasShrunkSubspace hsh d
  have hcard := ncRank_le_card A
  rwa [Nat.sub_sub_self hcard] at hle

/-- Commutative maximum rank never exceeds noncommutative rank: `maxRank A ≤ ncRank A`. -/
theorem maxRank_le_ncRank [Fintype ι] (A : ι → Matrix α α K) : maxRank A ≤ ncRank A := by
  simpa using blowUpRank_le_ncRank_mul A 1

scoped grind_pattern maxRank_le_ncRank => maxRank A

end UpperBounds

/-! ### IQS 2017 Propositions 5.1-5.2: blow-up bimodules and shrunk-subspace descent -/

section IQSProp5

variable {K : Type*} [Field K] {ι α : Type*}

/-- Block decomposition of a matrix on `Fin d × α` into `∑ a, ∑ b, E_{a, b} ⊗ₖ M_{a, b}`. -/
private theorem eq_sum_single_kronecker_block {d : ℕ} (M : Matrix (Fin d × α) (Fin d × α) K) :
    M = ∑ a : Fin d, ∑ b : Fin d,
      Matrix.single a b (1 : K) ⊗ₖ (Matrix.of fun x y => M (a, x) (b, y)) := by
  ext ⟨a', x⟩ ⟨b', y⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ b') h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h
    exact absurd (Finset.mem_univ a') h

/-- Block-extraction identity for IQS 2017 Proposition 5.1: summing
`(E_{k, a} ⊗ₖ 1) * M * (E_{b, k} ⊗ₖ 1)` over `k` recovers `1 ⊗ₖ M_{a, b}`. -/
private theorem sum_single_kron_mul_single_kron [Fintype α] [DecidableEq α] {d : ℕ}
    (M : Matrix (Fin d × α) (Fin d × α) K) (a b : Fin d) :
    (1 : Matrix (Fin d) (Fin d) K) ⊗ₖ (Matrix.of fun x y => M (a, x) (b, y)) =
      ∑ k : Fin d, (Matrix.single k a (1 : K) ⊗ₖ (1 : Matrix α α K)) * M *
        (Matrix.single b k (1 : K) ⊗ₖ (1 : Matrix α α K)) := by
  ext ⟨r, x⟩ ⟨s, y⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and, mul_ite, ite_mul,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hrs : r = s
  · subst hrs
    simp
  · simp [hrs, Ne.symm hrs]

/-- **IQS 2017 Proposition 5.1** ([IvanyosQiaoSubrahmanyam2017, arXiv:1508.00690v2 p. 15]):
a subspace `S ≤ M_{d|α|}(K)` is a `d × d` blow-up space `M_d(K) ⊗ B` if and only if it is a
sub-bimodule under left and right multiplication by `M_d(K) ⊗ I_{|α|}`. -/
theorem isBlowUpBimodule_iff [Fintype α] [DecidableEq α] {d : ℕ}
    (S : Submodule K (Matrix (Fin d × α) (Fin d × α) K)) :
    (∃ B : Submodule K (Matrix α α K),
      S = Submodule.span K
        {M | ∃ (X : Matrix (Fin d) (Fin d) K), ∃ Y ∈ B, M = X ⊗ₖ Y}) ↔
      ∀ (X Y : Matrix (Fin d) (Fin d) K), ∀ M ∈ S,
        (X ⊗ₖ (1 : Matrix α α K)) * M * (Y ⊗ₖ (1 : Matrix α α K)) ∈ S := by
  constructor
  · rintro ⟨B, rfl⟩ X Y M hM
    refine Submodule.span_induction
      (motive := fun N _ => (X ⊗ₖ (1 : Matrix α α K)) * N * (Y ⊗ₖ (1 : Matrix α α K)) ∈ _)
      ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨Z, W, hW, rfl⟩
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      exact Submodule.subset_span ⟨X * Z * Y, W, hW, rfl⟩
    · simp
    · intro M₁ M₂ _ _ h₁ h₂
      simpa [Matrix.mul_add, Matrix.add_mul] using Submodule.add_mem _ h₁ h₂
    · intro c N _ hN
      simpa [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c hN
  · intro hbimod
    let B : Submodule K (Matrix α α K) :=
      { carrier := {Y | (1 : Matrix (Fin d) (Fin d) K) ⊗ₖ Y ∈ S}
        add_mem' := fun {_ _} h₁ h₂ => by simpa [Matrix.kronecker_add] using S.add_mem h₁ h₂
        zero_mem' := by simp
        smul_mem' := fun c {_} h => by simpa [Matrix.kronecker_smul] using S.smul_mem c h }
    refine ⟨B, le_antisymm ?_ ?_⟩
    · intro M hM
      rw [eq_sum_single_kronecker_block M]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
        Submodule.subset_span ⟨Matrix.single a b (1 : K), Matrix.of fun x y => M (a, x) (b, y),
          ?_, rfl⟩
      change (1 : Matrix (Fin d) (Fin d) K) ⊗ₖ _ ∈ S
      rw [sum_single_kron_mul_single_kron]
      exact S.sum_mem fun k _ => hbimod _ _ M hM
    · rw [Submodule.span_le]
      rintro _ ⟨X, Y, hY, rfl⟩
      have h := hbimod X 1 _ hY
      rwa [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at h

/-- Action of a blow-up basis matrix `(E_{a, b} ⊗ₖ A i)` on a vector `v`. -/
private theorem blowUpBasis_mulVec [Fintype α] (A : ι → Matrix α α K) (d : ℕ)
    (a b : Fin d) (i : ι) (v : Fin d × α → K) :
    blowUpBasis A d (a, b, i) *ᵥ v = embedBlockLin d a (A i *ᵥ sliceLin d b v) := by
  funext ⟨a', x⟩
  simp only [Matrix.mulVec, dotProduct, blowUpBasis_apply, Matrix.kroneckerMap_apply,
    Matrix.single, Matrix.of_apply, Fintype.sum_prod_type, embedBlockLin, sliceLin,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a' = a
  · subst ha
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun y _ => by simp [hb'.symm]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · rw [ite_eq_right ha]
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm ha]

/-- **Vector-space companion to IQS 2017 Proposition 5.1**: the joint image of any subspace `W`
under `blowUpBasis A d` equals `blockLift d (imageSubspace A (sliceSpan W))`. -/
theorem imageSubspace_blowUpBasis [Fintype α] (A : ι → Matrix α α K) (d : ℕ)
    (W : Submodule K (Fin d × α → K)) :
    imageSubspace (blowUpBasis A d) W = blockLift d (imageSubspace A (sliceSpan W)) := by
  refine le_antisymm ?_ ?_
  · rw [imageSubspace_le_iff]
    rintro ⟨a, b, i⟩ _ ⟨v, hv, rfl⟩ a'
    change (fun x => (blowUpBasis A d (a, b, i) *ᵥ v) (a', x)) ∈ imageSubspace A (sliceSpan W)
    rw [blowUpBasis_mulVec]
    by_cases ha : a' = a
    · subst ha
      simpa [embedBlockLin, sliceLin] using
        mulVec_mem_imageSubspace (A := A) i (slice_mem_sliceSpan hv b)
    · have h0 : (fun x => embedBlockLin d a (A i *ᵥ sliceLin d b v) (a', x)) = 0 := by
        funext x
        simp [embedBlockLin, ha]
      rw [h0]
      exact Submodule.zero_mem _
  · intro w hw
    have hwsum : w = ∑ a : Fin d, embedBlockLin d a (fun x => w (a, x)) := by
      funext ⟨a', x⟩
      simp only [Finset.sum_apply, embedBlockLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single a']
      · simp
      · intro a _ ha
        simp [ha.symm]
      · intro h
        exact absurd (Finset.mem_univ a') h
    rw [hwsum]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hle : imageSubspace A (sliceSpan W) ≤
        (imageSubspace (blowUpBasis A d) W).comap (embedBlockLin d a) := by
      rw [imageSubspace_le_iff]
      intro i
      rw [Submodule.map_le_iff_le_comap, sliceSpan_le_iff]
      intro v hv b
      have hmv := mulVec_mem_imageSubspace (A := blowUpBasis A d) (a, b, i) hv
      rwa [blowUpBasis_mulVec] at hmv
    exact hle (hw a)

/-- **IQS 2017 Proposition 5.2** ([IvanyosQiaoSubrahmanyam2017, arXiv:1508.00690v2 pp. 15-16]):
if the `d`-th blow-up `A^{[d]}` has a `c`-shrunk subspace (with `0 < d`), then it has a
`c'`-shrunk subspace with `c ≤ c'` and `d ∣ c'`, and `A` has a `(c' / d)`-shrunk subspace. -/
theorem hasShrunkSubspace_blowUpBasis_descent [Fintype α] {A : ι → Matrix α α K} {d c : ℕ}
    (hd : 0 < d) (h : HasShrunkSubspace (blowUpBasis A d) c) :
    ∃ c' : ℕ, c ≤ c' ∧ d ∣ c' ∧
      HasShrunkSubspace (blowUpBasis A d) c' ∧ HasShrunkSubspace A (c' / d) := by
  obtain ⟨W, hW⟩ := h
  let U := sliceSpan W
  let q := Module.finrank K U - Module.finrank K (imageSubspace A U)
  have hWle : Module.finrank K W ≤ d * Module.finrank K U := by
    simpa [finrank_blockLift] using Submodule.finrank_mono (le_blockLift_sliceSpan W)
  have himgW : Module.finrank K (imageSubspace (blowUpBasis A d) W) =
      d * Module.finrank K (imageSubspace A U) := by
    rw [imageSubspace_blowUpBasis, finrank_blockLift]
  rw [isShrunkSubspace_iff, himgW] at hW
  have hle_mul : d * Module.finrank K (imageSubspace A U) + c ≤ d * Module.finrank K U :=
    hW.trans hWle
  have hq : Module.finrank K (imageSubspace A U) + q = Module.finrank K U := by
    have hlt : Module.finrank K (imageSubspace A U) ≤ Module.finrank K U :=
      Nat.le_of_mul_le_mul_left (by omega) hd
    omega
  refine ⟨d * q, ?_, dvd_mul_right d q, ?_, ?_⟩
  · have : d * Module.finrank K (imageSubspace A U) + d * q = d * Module.finrank K U := by
      rw [← Nat.mul_add, hq]
    omega
  · refine ⟨blockLift d U, ?_⟩
    rw [isShrunkSubspace_iff, imageSubspace_blowUpBasis, sliceSpan_blockLift hd,
      finrank_blockLift, finrank_blockLift, ← Nat.mul_add, hq]
  · refine ⟨U, ?_⟩
    rw [isShrunkSubspace_iff, Nat.mul_div_right _ hd, hq]

/-- Taking the `d`-th blow-up scales noncommutative rank by exactly `d`. -/
@[simp, scoped grind =]
theorem ncRank_blowUpBasis [Fintype α] (A : ι → Matrix α α K) (d : ℕ) :
    ncRank (blowUpBasis A d) = ncRank A * d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using ncRank_le_card (blowUpBasis A 0)
  have hcard : Fintype.card (Fin d × α) = d * Fintype.card α := by simp
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU⟩ := (ncRank_le_iff_hasShrunkSubspace A (ncRank A)).mp le_rfl
    have hshD : HasShrunkSubspace (blowUpBasis A d) (d * (Fintype.card α - ncRank A)) := by
      refine ⟨blockLift d U, ?_⟩
      rw [isShrunkSubspace_iff, imageSubspace_blowUpBasis, sliceSpan_blockLift hd,
        finrank_blockLift, finrank_blockLift, ← Nat.mul_add]
      exact Nat.mul_le_mul_left d hU
    have hle := (hasShrunkSubspace_iff_ncRank_add_le (blowUpBasis A d) _).mp hshD
    rw [hcard] at hle
    have hnc := ncRank_le_card A
    have hsub : d * Fintype.card α - d * ncRank A = d * (Fintype.card α - ncRank A) :=
      (Nat.mul_sub_left_distrib _ _ _).symm
    have hmul : ncRank A * d = d * ncRank A := Nat.mul_comm _ _
    omega
  · have hshD : HasShrunkSubspace (blowUpBasis A d)
        (Fintype.card (Fin d × α) - ncRank (blowUpBasis A d)) :=
      (ncRank_le_iff_hasShrunkSubspace (blowUpBasis A d) _).mp le_rfl
    obtain ⟨_, hc_le, ⟨q, rfl⟩, _, hqA⟩ := hasShrunkSubspace_blowUpBasis_descent hd hshD
    rw [Nat.mul_div_right q hd] at hqA
    have hmul : d * ncRank A + d * q ≤ d * Fintype.card α := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left d ((hasShrunkSubspace_iff_ncRank_add_le A q).mp hqA)
    have hncD := ncRank_le_card (blowUpBasis A d)
    rw [hcard] at hc_le hncD
    have hcomm : ncRank A * d = d * ncRank A := Nat.mul_comm _ _
    omega

end IQSProp5

/-! ### Fortin-Reutenauer factor-2 bound -/

section FortinReutenauer

open Polynomial

variable {K : Type*} [Field K]

/-- **Polynomial-pencil rank-increase lemma**: given square matrices `M, B`, a vector
`v ∉ range M`, a finite excluded set `s : Finset K`, and a family `vLast : K → α → K` satisfying
`(t • M + B) *ᵥ vLast t = v` for all `t ∉ s`, whenever `M.rank + s.card < ENat.card K` there
exists `t ∉ s` with `M.rank < (t • M + B).rank`. -/
theorem exists_eval_pencil_rank_gt {α : Type*} [Fintype α]
    (M B : Matrix α α K) (v : α → K) (hv : v ∉ LinearMap.range M.mulVecLin)
    (s : Finset K) (vLast : K → α → K)
    (hvLast : ∀ t : K, t ∉ s → (t • M + B) *ᵥ vLast t = v)
    (hcard : ((M.rank + s.card : ℕ) : ℕ∞) < ENat.card K) :
    ∃ t : K, t ∉ s ∧ M.rank < (t • M + B).rank := by
  classical
  obtain ⟨w, hli⟩ := Cslib.ForMathlib.Matrix.linearIndependent_snoc_of_not_mem_range M hv
  let col0 : Fin (M.rank + 1) → (α → K) := Fin.snoc (fun j => M *ᵥ w j) v
  let col1 : Fin (M.rank + 1) → (α → K) := Fin.snoc (fun j => B *ᵥ w j) 0
  let B0 : Matrix α (Fin (M.rank + 1)) K := Matrix.of fun x k => col0 k x
  obtain ⟨row', hdet0'⟩ := Cslib.ForMathlib.Matrix.exists_row_submatrix_det_ne_zero B0
    ((show B0.col = col0 from rfl) ▸ hli)
  let d : Fin (M.rank + 1) → ℕ := Fin.snoc (fun _ => 1) 0
  let N₀ : Matrix _ _ K[X] := Matrix.of fun a k => C (col0 k (row' a)) + C (col1 k (row' a)) * X
  let N : Matrix _ _ K[X] := Matrix.of fun a k => reflect (d k) (N₀ a k)
  have hdeg0 : ∀ a k, (N₀ a k).natDegree ≤ d k := fun a k => Fin.lastCases (by simp [N₀, d, col1])
    (fun j => (natDegree_add_le _ _).trans <| max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp [d]))) k
  have hp0 : (evalRingHom 0) N₀.det ≠ 0 := by
    rw [RingHom.map_det, show (evalRingHom 0).mapMatrix N₀ = B0.submatrix row' id from
      Matrix.ext fun a k => by simp [N₀, B0]]
    exact hdet0'
  have hdet_eq : N.det = reflect (∑ k, d k) N₀.det := by
    have href_prod : ∀ (u : Finset (Fin (M.rank + 1))) (σ : Equiv.Perm (Fin (M.rank + 1))),
        reflect (∑ k ∈ u, d k) (∏ k ∈ u, N₀ (σ k) k) = ∏ k ∈ u, N (σ k) k := fun u σ =>
      Finset.induction_on u (by simp) fun a u ha ih => by
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
        exact reflect_mul _ _ (hdeg0 (σ a) a)
          ((natDegree_prod_le u _).trans (Finset.sum_le_sum fun k _ => hdeg0 (σ k) k))
    rw [Matrix.det_apply, Matrix.det_apply]
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans
      (map_sum (AddMonoidHom.mk ⟨reflect (∑ k, d k), reflect_zero⟩ fun _ _ => reflect_add _ _ _)
        (fun σ => Equiv.Perm.sign σ • ∏ i, N₀ (σ i) i) Finset.univ).symm
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs, href_prod, reflect_neg]
  have hp_deg : N.det.natDegree ≤ M.rank := by
    simpa [Fin.sum_univ_castSucc, d] using Cslib.ForMathlib.Matrix.natDegree_det_le_sum N d
      fun a k => natDegree_reflect_le.trans (max_le le_rfl (hdeg0 a k))
  let fS : K[X] := ∏ a ∈ s, (X - C a)
  have hq_deg : (fS * N.det).natDegree ≤ M.rank + s.card := natDegree_mul_le.trans <|
    (Nat.add_le_add ((natDegree_prod_le s _).trans (by simp)) hp_deg).trans_eq (Nat.add_comm _ _)
  obtain ⟨t, htq⟩ := Cslib.ForMathlib.Polynomial.exists_eval_ne_zero_of_natDegree_lt_card
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero a)
      (hdet_eq.symm ▸ reflect_eq_zero_iff.not.mpr fun h0 => hp0 (by simp [h0])))
    (lt_of_le_of_lt (Nat.cast_le.mpr hq_deg) hcard)
  have hts : t ∉ s := fun h => htq (by simp [eval_prod, Finset.prod_eq_zero h])
  let Vmat : Matrix _ _ K := Matrix.of fun x k => Fin.snoc (α := fun _ => _) w (vLast t) k x
  have hsub_eq : ((t • M + B) * Vmat).submatrix row' id = (evalRingHom t).mapMatrix N := by
    ext a k
    change ((t • M + B) *ᵥ Fin.snoc (α := fun _ => α → K) w (vLast t) k) (row' a) = _
    refine Fin.lastCases (by simp [hvLast t hts, N, N₀, d, col0, col1]) (fun j => ?_) k
    have hN : N a j.castSucc =
        C (col0 j.castSucc (row' a)) * X + C (col1 j.castSucc (row' a)) := by
      simp [N, N₀, d, reflect_add, reflect_C]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Fin.snoc_castSucc, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hN, col0, col1,
      coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X]
    ring
  have heval : ((evalRingHom t).mapMatrix N).det ≠ 0 :=
    (RingHom.map_det (evalRingHom t) N).symm ▸
      fun h0 => htq (by simp [show N.det.eval t = 0 from h0])
  exact ⟨t, hts, (Nat.lt_succ_self M.rank).trans_le <|
    (show M.rank + 1 = (((t • M + B) * Vmat).submatrix row' id).rank by
      rw [hsub_eq, Matrix.rank_of_det_ne_zero heval, Fintype.card_fin]).trans_le
      ((Matrix.rank_submatrix_le_of_finite_width _ _ _).trans (Matrix.rank_mul_le_left _ _))⟩

/-- If `M` attains `maxRank A` and `|K| > maxRank A`, then every `A i` maps `ker M` into
`range M`. -/
private theorem imageSubspace_ker_le_range_of_rank_eq_maxRank {ι α : Type*}
    [Fintype ι] [Fintype α]
    (A : ι → Matrix α α K) (c : ι → K) (hc : (∑ i : ι, c i • A i).rank = maxRank A)
    (hcard : (maxRank A : ℕ∞) < ENat.card K) :
    imageSubspace A (LinearMap.ker (∑ i : ι, c i • A i).mulVecLin) ≤
      LinearMap.range (∑ i : ι, c i • A i).mulVecLin := by
  classical
  set M := ∑ i : ι, c i • A i
  rw [imageSubspace_le_iff]
  rintro i _ ⟨u, hu, rfl⟩
  by_contra hnot
  obtain ⟨t, _, ht⟩ := exists_eval_pencil_rank_gt M (A i) (A i *ᵥ u) hnot ∅ (fun _ => u)
    (fun _ _ => by simp [Matrix.add_mulVec, Matrix.smul_mulVec, show M *ᵥ u = 0 from hu])
    (by simpa [hc] using hcard)
  have hle_max : (t • M + A i).rank ≤ maxRank A := by
    have hcomb : ∑ j : ι, (t * c j + if j = i then 1 else 0) • A j = t • M + A i := by
      simp [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, M]
    exact hcomb ▸ rank_sum_smul_le_maxRank A _
  omega

/-- **Fortin-Reutenauer factor-2 bound** ([FortinReutenauer2004];
[GargGurvitsOliveiraWigderson2020, Theorem 1.20, p. 10]): over any field with `|K| > maxRank A`
(in particular every infinite field), `ncRank A ≤ 2 * maxRank A`. -/
theorem ncRank_le_two_mul_maxRank {ι α : Type*} [Fintype ι] [Fintype α]
    (A : ι → Matrix α α K) (hcard : (maxRank A : ℕ∞) < ENat.card K) :
    ncRank A ≤ 2 * maxRank A := by
  classical
  by_cases h2r : 2 * maxRank A ≤ Fintype.card α
  · obtain ⟨c, hc⟩ := exists_rank_sum_smul_eq_maxRank A
    set M := ∑ i : ι, c i • A i
    have himg : imageSubspace A (LinearMap.ker M.mulVecLin) ≤ LinearMap.range M.mulVecLin :=
      imageSubspace_ker_le_range_of_rank_eq_maxRank A c hc hcard
    have hfin_img : Module.finrank K (imageSubspace A (LinearMap.ker M.mulVecLin)) ≤ maxRank A := by
      calc Module.finrank K (imageSubspace A (LinearMap.ker M.mulVecLin))
          ≤ Module.finrank K (LinearMap.range M.mulVecLin) := Submodule.finrank_mono himg
        _ = maxRank A := M.finrank_range_mulVecLin.trans hc
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [M.finrank_range_mulVecLin, hc, Module.finrank_fintype_fun_eq_card] at hrn
    rw [ncRank_le_iff_hasShrunkSubspace]
    refine ⟨LinearMap.ker M.mulVecLin, ?_⟩
    rw [isShrunkSubspace_iff]
    omega
  · exact (ncRank_le_card A).trans (le_of_not_ge h2r)

end FortinReutenauer

end Cslib.NoncommutativeRank
