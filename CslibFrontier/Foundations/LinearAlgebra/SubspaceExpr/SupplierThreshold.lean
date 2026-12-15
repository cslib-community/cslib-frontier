/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.DimOfRank
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierSubmodFamily
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The threshold rank of a supplier value

**[OpenAI2026HamiltonianPermanent, Lemma 9.1].** For an additive supplier value, the rank takes
values in `[0, dim E]`, adds on direct sums, is unchanged on merging equal labels or adding unused
ambient dimensions, is monotone under adding suppliers, enlarging subspaces and increasing biases,
is unchanged by independent positive dilations of the labels, and has diminishing increments under
adjoining suppliers to any list (`Cslib.SubspaceExpr.SupplierValue.rank_submod`).

On labeled scalar matrices, with one supplier per column and the unrestricted label `none` read
as `(0, 1)`, these are the properties packaged by `Cslib.SubspaceExpr.ThresholdRank`
(`Cslib.SubspaceExpr.AdditiveSupplierValue.toThresholdRank`); Proposition 9.2 then gives the
dimension calculus of subspace expressions for every additive supplier value.

## Main definitions

* `Cslib.SubspaceExpr.AdditiveSupplierValue.toThresholdRank`.

## Main results

* `Cslib.SubspaceExpr.AdditiveSupplierValue.rank_pi` handles finite products.
* `Cslib.SubspaceExpr.AdditiveSupplierValue.toDimCalculus` gives the resulting calculus.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 9.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology Module

namespace Cslib.SubspaceExpr

variable {K : Type} [Field K]

/-- Grouping the suppliers by label commutes with linear images. -/
theorem labSum_map {E E' σ Λ : Type} [AddCommGroup E] [Module K E]
    [AddCommGroup E'] [Module K E']
    (f : E →ₗ[K] E') (A : σ → Submodule K E) (lab : σ → Λ) (ℓ : Λ) :
    labSum (fun s => (A s).map f) lab ℓ = (labSum A lab ℓ).map f := by
  simp only [labSum, Submodule.map_iSup]

/-- A supplier value whose evaluations add on direct sums, as required by the
block-diagonal law for threshold rank. -/
structure AdditiveSupplierValue (K : Type) [Field K] {Y : Type} [TopologicalSpace Y]
    (C : SiteCone Y) extends SupplierValue.{0, 0} K C where
  /-- Direct sums of two spaces with their suppliers add values. -/
  val_prod : ∀ {E₁ E₂ : Type} [AddCommGroup E₁] [Module K E₁] [FiniteDimensional K E₁]
    [AddCommGroup E₂] [Module K E₂] [FiniteDimensional K E₂] {σ₁ σ₂ : Type} [Fintype σ₁]
    [Fintype σ₂] (A₁ : σ₁ → Submodule K E₁) (A₂ : σ₂ → Submodule K E₂) (lab₁ : σ₁ → Y × ℝ)
    (lab₂ : σ₂ → Y × ℝ), ⨆ s, A₁ s = ⊤ → ⨆ s, A₂ s = ⊤ →
      val (Sum.elim (fun s => (A₁ s).map (LinearMap.inl K E₁ E₂))
        (fun s => (A₂ s).map (LinearMap.inr K E₁ E₂))) (Sum.elim lab₁ lab₂) =
        val A₁ lab₁ + val A₂ lab₂
  /-- Finite direct sums of spaces with their suppliers add values. -/
  val_pi : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)] {σ : ι → Type} [∀ i, Fintype (σ i)]
    (A : ∀ i, σ i → Submodule K (E i)) (lab : ∀ i, σ i → Y × ℝ), (∀ i, ⨆ s, A i s = ⊤) →
      val (fun x : Σ i, σ i => (A x.1 x.2).map (LinearMap.single K E x.1))
        (fun x => lab x.1 x.2) = ∑ i, val (A i) (lab i)

namespace AdditiveSupplierValue

open SupplierValue

variable {Y : Type} [TopologicalSpace Y] {C : SiteCone Y} (V : AdditiveSupplierValue K C)
variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ : Type} [Fintype σ]

private theorem rightDeriv_add {f g : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) :
    derivWithin (f + g) (Ioi 0) 0 = derivWithin f (Ioi 0) 0 + derivWithin g (Ioi 0) 0 :=
  ((hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)).add
    (hg.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))).derivWithin
    (uniqueDiffWithinAt_Ioi 0)

/-- **The threshold rank adds on direct sums.** -/
theorem rank_prod {E₂ : Type} [AddCommGroup E₂] [Module K E₂] [FiniteDimensional K E₂]
    {σ₂ : Type} [Fintype σ₂] (A₁ : σ → Submodule K E) (A₂ : σ₂ → Submodule K E₂)
    (lab₁ : σ → Y × ℝ) (lab₂ : σ₂ → Y × ℝ) :
    V.rank (Sum.elim (fun s => (A₁ s).map (LinearMap.inl K E E₂))
      (fun s => (A₂ s).map (LinearMap.inr K E E₂))) (Sum.elim lab₁ lab₂) =
      V.rank A₁ lab₁ + V.rank A₂ lab₂ := by
  have hroot : ∀ s, V.rootVal (Sum.elim (fun s => (A₁ s).map (LinearMap.inl K E E₂))
      (fun s => (A₂ s).map (LinearMap.inr K E E₂))) (Sum.elim lab₁ lab₂) s =
      V.rootVal A₁ lab₁ s + V.rootVal A₂ lab₂ s := fun s => by
    rw [rootVal, rootVal, rootVal, ← V.val_prod _ _ _ _ (iSup_root A₁) (iSup_root A₂)]
    refine V.val_congr _ _ _ _ fun ℓ => ?_
    simp only [labSum_sumElim, labSum_map]
    by_cases hℓ : (C.tip, s) = ℓ
    · subst hℓ
      simp only [labSum_unit_self, sup_top_eq, Submodule.map_top, LinearMap.sup_range_inl_inr]
    · simp only [labSum_unit_of_ne _ hℓ, sup_bot_eq]
  have hfun : V.rootVal (Sum.elim (fun s => (A₁ s).map (LinearMap.inl K E E₂))
      (fun s => (A₂ s).map (LinearMap.inr K E E₂))) (Sum.elim lab₁ lab₂) =
      V.rootVal A₁ lab₁ + V.rootVal A₂ lab₂ := funext hroot
  rw [rank, rank, rank, hfun, rightDeriv_add (V.convexOn_rootVal A₁ lab₁)
    (V.convexOn_rootVal A₂ lab₂), Module.finrank_prod]
  push_cast
  ring

section

variable (A : σ → Submodule K E) (lab : σ → Y × ℝ)

/-- **Unused ambient dimensions do not change the rank**: if every supplier lies in `P`, the rank
in `E` is the rank in `P`. -/
theorem rank_restrict (P : Submodule K E) (hA : ∀ s, A s ≤ P) :
    V.rank A lab = V.rank (fun s => (A s).comap P.subtype) lab := by
  obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
  set φ := (Submodule.prodEquivOfIsCompl P Q hPQ).symm
  have hmap : ∀ s, (A s).map φ.toLinearMap =
      ((A s).comap P.subtype).map (LinearMap.inl K P Q) := fun s => by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.inl_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(⟨x, hA s hx⟩ : P), hx, ?_⟩
      exact (Submodule.prodEquivOfIsCompl_symm_apply_left P Q hPQ ⟨x, hA s hx⟩).symm
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, Submodule.prodEquivOfIsCompl_symm_apply_left P Q hPQ z⟩
  rw [← V.rank_map A lab φ]
  simp only [hmap]
  rw [V.rank_congr (fun s => ((A s).comap P.subtype).map (LinearMap.inl K P Q)) lab
    (Sum.elim (fun s => ((A s).comap P.subtype).map (LinearMap.inl K P Q))
      (fun e : Empty => (⊥ : Submodule K Q).map (LinearMap.inr K P Q))) (Sum.elim lab Empty.elim)
    fun ℓ => by
      rw [labSum_sumElim]
      have : labSum (fun e : Empty => (⊥ : Submodule K Q).map (LinearMap.inr K P Q))
          (Empty.elim : Empty → Y × ℝ) ℓ = ⊥ := by simp [labSum]
      rw [this, sup_bot_eq],
    V.rank_prod, V.rank_empty (σ := Empty), add_zero]

theorem rank_le_finrank_of_le (P : Submodule K E) (hA : ∀ s, A s ≤ P) :
    V.rank A lab ≤ finrank K P := by
  rw [V.rank_restrict A lab P hA]
  exact V.rank_le _ _

/-- **The tip calculation**: suppliers all labeled `(0, 1)` have rank the dimension of their sum
[OpenAI2026HamiltonianPermanent, Section 9.1]. -/
theorem rank_tip : V.rank A (fun _ => (C.tip, 1)) = finrank K ↥(⨆ s, A s) := by
  rw [V.rank_restrict A _ (⨆ s, A s) fun s => le_iSup A s]
  refine V.rank_tip_of_spans _ zero_lt_one ?_
  refine Submodule.map_injective_of_injective (⨆ s, A s).injective_subtype ?_
  rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
  exact iSup_congr fun s => Submodule.map_comap_eq_of_le
    ((le_iSup A s).trans (Submodule.range_subtype _).ge)

end

/-! ### Finite direct sums -/

omit [TopologicalSpace Y] in
theorem labSum_sigma {ι : Type} {τ : ι → Type} {E' : Type} [AddCommGroup E'] [Module K E']
    (B : ∀ i, τ i → Submodule K E') (l : ∀ i, τ i → Y × ℝ) (ℓ : Y × ℝ) :
    labSum (fun x : Σ i, τ i => B x.1 x.2) (fun x => l x.1 x.2) ℓ = ⨆ i, labSum (B i) (l i) ℓ := by
  simp only [labSum, iSup_sigma]

/-- The rooted value adds on a finite direct sum, with the same root bias on each summand. -/
theorem rootVal_pi {ι : Type} [Fintype ι] [DecidableEq ι] {Eᵢ : ι → Type}
    [∀ i, AddCommGroup (Eᵢ i)]
    [∀ i, Module K (Eᵢ i)] [∀ i, FiniteDimensional K (Eᵢ i)] {τ : ι → Type}
    [∀ i, Fintype (τ i)] (A : ∀ i, τ i → Submodule K (Eᵢ i)) (lab : ∀ i, τ i → Y × ℝ) (s : ℝ) :
    V.rootVal (fun x : Σ i, τ i => (A x.1 x.2).map (LinearMap.single K Eᵢ x.1))
      (fun x => lab x.1 x.2) s = ∑ i, V.rootVal (A i) (lab i) s := by
  rw [rootVal]
  simp only [rootVal]
  rw [← V.val_pi (fun i => Sum.elim (A i) fun _ : Unit => (⊤ : Submodule K (Eᵢ i)))
    (fun i => Sum.elim (lab i) fun _ => (C.tip, s)) fun i => iSup_root (A i)]
  refine V.val_congr _ _ _ _ fun ℓ => ?_
  rw [labSum_sumElim, labSum_sigma (fun i (x : τ i) => (A i x).map (LinearMap.single K Eᵢ i)),
    labSum_sigma (fun i (x : τ i ⊕ Unit) => ((Sum.elim (A i) fun _ : Unit => ⊤) x).map
      (LinearMap.single K Eᵢ i)) (fun i => Sum.elim (lab i) fun _ => (C.tip, s))]
  simp only [labSum_map]
  by_cases hℓ : (C.tip, s) = ℓ
  · subst hℓ
    simp only [labSum_sumElim, labSum_unit_self, sup_top_eq, Submodule.map_top]
    rw [LinearMap.iSup_range_single]
  · simp only [labSum_sumElim, labSum_unit_of_ne _ hℓ, sup_bot_eq]

/-- **The threshold rank adds on finite direct sums.** -/
theorem rank_pi {ι : Type} [Fintype ι] [DecidableEq ι] {Eᵢ : ι → Type} [∀ i, AddCommGroup (Eᵢ i)]
    [∀ i, Module K (Eᵢ i)] [∀ i, FiniteDimensional K (Eᵢ i)] {τ : ι → Type}
    [∀ i, Fintype (τ i)] (A : ∀ i, τ i → Submodule K (Eᵢ i)) (lab : ∀ i, τ i → Y × ℝ) :
    V.rank (fun x : Σ i, τ i => (A x.1 x.2).map (LinearMap.single K Eᵢ x.1))
      (fun x => lab x.1 x.2) = ∑ i, V.rank (A i) (lab i) := by
  have hfun : V.rootVal (fun x : Σ i, τ i => (A x.1 x.2).map (LinearMap.single K Eᵢ x.1))
      (fun x => lab x.1 x.2) = fun s => ∑ i, V.rootVal (A i) (lab i) s :=
    funext (V.rootVal_pi A lab)
  have hd : HasDerivWithinAt (fun s => ∑ i, V.rootVal (A i) (lab i) s)
      (∑ i, derivWithin (V.rootVal (A i) (lab i)) (Ioi 0) 0) (Ioi 0) 0 :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (V.convexOn_rootVal (A i) (lab i)).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  rw [rank, hfun, hd.derivWithin (uniqueDiffWithinAt_Ioi 0), Module.finrank_pi_fintype]
  simp only [rank, Finset.sum_sub_distrib]
  push_cast
  rfl

/-! ### Labeled matrices -/

/-- The unrestricted label `none` is read as `(0, 1)`. -/
@[expose] def labOf (C : SiteCone Y) (o : Option (Y × ℝ)) : Y × ℝ := o.getD (C.tip, 1)

/-- The suppliers of the columns of a matrix. -/
@[expose] def colSub {e τ : Type} (B : Matrix e τ K) (s : τ) : Submodule K (e → K) :=
  K ∙ fun r => B r s

/-- The threshold rank of a labeled matrix, one supplier per column. -/
@[expose] noncomputable def matRank {e τ : Type} [Fintype e] [Fintype τ]
    (lab : τ → Option (Y × ℝ)) (B : Matrix e τ K) : ℝ :=
  V.rank (colSub B) fun s => labOf C (lab s)

theorem labSum_colSub {e τ : Type} (lab : τ → Option (Y × ℝ)) (B : Matrix e τ K) (ℓ : Y × ℝ) :
    labSum (colSub B) (fun s => labOf C (lab s)) ℓ =
      ⨆ (j : Option (Y × ℝ)) (_ : labOf C j = ℓ), spanOf lab B j := by
  refine le_antisymm (iSup₂_le fun s hs => le_iSup₂_of_le (lab s) hs ?_)
    (iSup₂_le fun j hj => ?_)
  · rw [colSub, Submodule.span_singleton_le_iff_mem]
    exact col_mem_spanOf lab B s
  · rw [spanOf, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have h := le_labSum (colSub B) (fun s => labOf C (lab s)) s
    simp only [hs, hj] at h
    exact h (Submodule.mem_span_singleton_self _)

theorem matRank_mono {e τ τ' : Type} [Fintype e] [Fintype τ] [Fintype τ']
    (lab : τ → Option (Y × ℝ)) (B : Matrix e τ K) (lab' : τ' → Option (Y × ℝ))
    (B' : Matrix e τ' K) (h : ∀ j, spanOf lab B j ≤ spanOf lab' B' j) :
    V.matRank lab B ≤ V.matRank lab' B' :=
  V.rank_mono _ _ _ _ fun ℓ => by
    rw [labSum_colSub, labSum_colSub]
    exact iSup₂_mono fun j _ => h j

theorem colSub_map {e e' τ : Type} (B : Matrix e τ K) (B' : Matrix e' τ K)
    (φ : (e → K) →ₗ[K] (e' → K))
    (h : ∀ s, φ (fun r => B r s) = fun r => B' r s) (s : τ) :
    (colSub B s).map φ = colSub B' s := by
  rw [colSub, colSub, Submodule.map_span, Set.image_singleton, h]

theorem matRank_reindex {e e' τ : Type} [Fintype e] [Fintype e'] [Fintype τ] (ρ : e' ≃ e)
    (lab : τ → Option (Y × ℝ)) (B : Matrix e τ K) :
    V.matRank lab (B.submatrix ρ id) = V.matRank lab B := by
  rw [matRank, matRank, ← V.rank_map (colSub B) _ (LinearEquiv.funCongrLeft K K ρ)]
  congr 1
  funext s
  exact (colSub_map B (B.submatrix ρ id) (LinearEquiv.funCongrLeft K K ρ).toLinearMap
    (fun s => rfl) s).symm

theorem matRank_mul {e τ : Type} [Fintype e] [DecidableEq e] [Fintype τ] (G G' : Matrix e e K)
    (hG : G' * G = 1) (lab : τ → Option (Y × ℝ)) (B : Matrix e τ K) :
    V.matRank lab (G * B) = V.matRank lab B := by
  have hG' : G * G' = 1 := mul_eq_one_comm.mp hG
  let φ : (e → K) ≃ₗ[K] (e → K) := LinearEquiv.ofLinearMap (f := Matrix.mulVecLin G)
    (g := Matrix.mulVecLin G')
    (by rw [← Matrix.mulVecLin_mul, hG', Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hG, Matrix.mulVecLin_one])
  rw [matRank, matRank, ← V.rank_map (colSub B) _ φ]
  congr 1
  funext s
  refine (colSub_map B _ _ (fun s => ?_) s).symm
  funext r
  simp [φ, Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matRank_none {e τ : Type} [Fintype e] [Fintype τ] (lab : τ → Option (Y × ℝ))
    (B : Matrix e τ K) (h : ∀ s, lab s = none) :
    V.matRank lab B = finrank K (spanOf lab B none) := by
  have hlab : (fun s => labOf C (lab s)) = fun _ => (C.tip, 1) := funext fun s => by
    simp [labOf, h s]
  have hspan : (⨆ s, colSub B s) = spanOf lab B none := by
    rw [spanOf, show {x | ∃ s, lab s = none ∧ x = fun r => B r s} =
      Set.range fun s r => B r s from Set.ext fun x => by simp [h, eq_comm],
      Submodule.span_range_eq_iSup]
    rfl
  rw [matRank, hlab, V.rank_tip, hspan]

theorem matRank_le_none {e τ : Type} [Fintype e] [Fintype τ] (lab : τ → Option (Y × ℝ))
    (B : Matrix e τ K) (h : ∀ s, (fun r => B r s) ∈ spanOf lab B none) :
    V.matRank lab B ≤ finrank K (spanOf lab B none) :=
  V.rank_le_finrank_of_le _ _ _ fun s => (Submodule.span_singleton_le_iff_mem _ _).mpr (h s)

theorem matRank_submod {e τ τ' υ : Type} [Fintype e] [Fintype τ] [Fintype τ'] [Fintype υ]
    (lab : τ → Option (Y × ℝ)) (B : Matrix e τ K) (lab' : τ' → Option (Y × ℝ))
    (B' : Matrix e τ' K) (labC : υ → Option (Y × ℝ)) (Cm : Matrix e υ K)
    (h : ∀ j, spanOf lab B j ≤ spanOf lab' B' j) :
    V.matRank (Sum.elim lab' labC) (Matrix.fromCols B' Cm) - V.matRank lab' B' ≤
      V.matRank (Sum.elim lab labC) (Matrix.fromCols B Cm) - V.matRank lab B := by
  have hcols : ∀ {τ₀ : Type} (B₀ : Matrix e τ₀ K), colSub (Matrix.fromCols B₀ Cm) =
      Sum.elim (colSub B₀) (colSub Cm) := fun B₀ => funext fun x => by
    rcases x with s | s <;> rfl
  have hlabs : ∀ {τ₀ : Type} (lab₀ : τ₀ → Option (Y × ℝ)),
      (fun x => labOf C (Sum.elim lab₀ labC x)) =
        Sum.elim (fun s => labOf C (lab₀ s)) fun s => labOf C (labC s) := fun lab₀ =>
    funext fun x => by rcases x with s | s <;> rfl
  rw [matRank, matRank, matRank, matRank, hcols, hcols, hlabs, hlabs]
  exact V.rank_submod _ _ _ _ (fun ℓ => by
    rw [labSum_colSub, labSum_colSub]
    exact iSup₂_mono fun j _ => h j) _ _

theorem matRank_blockDiagonal {ι : Type} [Fintype ι] [DecidableEq ι] {e τ : ι → Type}
    [∀ i, Fintype (e i)] [∀ i, Fintype (τ i)] (lab : ∀ i, τ i → Option (Y × ℝ))
    (B : ∀ i, Matrix (e i) (τ i) K) :
    V.matRank (fun x : Σ i, τ i => lab x.1 x.2) (Matrix.blockDiagonal' B) =
      ∑ i, V.matRank (lab i) (B i) := by
  simp only [matRank]
  rw [← V.rank_pi (fun i => colSub (B i)) (fun i s => labOf C (lab i s)),
    ← V.rank_map _ _ (LinearEquiv.piCurry K fun i (_ : e i) => K)]
  congr 1
  funext x
  obtain ⟨i, s⟩ := x
  rw [colSub, colSub, Submodule.map_span, Submodule.map_span, Set.image_singleton,
    Set.image_singleton]
  congr 2
  funext i' r
  by_cases h : i' = i
  · subst h
    simp [Sigma.curry]
  · simp [Sigma.curry, Matrix.blockDiagonal'_apply', h]

/-- **The threshold rank of a supplier value** [OpenAI2026HamiltonianPermanent, Lemma 9.1], on
labeled matrices with the unrestricted label read as `(0, 1)`. -/
@[expose] noncomputable def toThresholdRank : ThresholdRank K (Y × ℝ) where
  rank lab B := V.matRank lab B
  rank_mono lab B lab' B' h := V.matRank_mono lab B lab' B' h
  rank_reindex ρ lab B := V.matRank_reindex ρ lab B
  rank_mul G G' hG lab B := V.matRank_mul G G' hG lab B
  rank_blockDiagonal lab B := V.matRank_blockDiagonal lab B
  rank_none lab B h := V.matRank_none lab B h
  rank_le_none lab B h := V.matRank_le_none lab B h
  rank_submod lab B lab' B' labC Cm h := V.matRank_submod lab B lab' B' labC Cm h

/-- **The dimension calculus of a supplier value** [OpenAI2026HamiltonianPermanent,
Proposition 9.2], from its threshold rank (Lemma 9.1). -/
@[expose] noncomputable def toDimCalculus : DimCalculus K (Y × ℝ) :=
  V.toThresholdRank.toDimCalculus

end AdditiveSupplierValue

end Cslib.SubspaceExpr
