/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Defs
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.FirstErrorless
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.QualityAndPeikert
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart

import CslibFrontier.Foundations.MeasureTheory.Function.Round
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.Probability.Gaussian.PeikertSample
import CslibFrontier.Foundations.Probability.Gaussian.Poisson

/-!
# Extended LWE Reduction Helpers (Internal)

Shared ZMod matrix equivalences, tuple-splitting equivalences, `firstErrorless` vector-map forms,
and reduction kernel definitions (`sigmaF`, `extLWERedBtilde`, `extLWERedOut`, `extLWERedStep`,
`extLWERedKernel`) used across `EllipsoidTiling`, `RealReduction`, `UnifReduction`, and
`ExtendedLWE`.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section

scoped instance countable_gridLattice (m q : ℕ) : Countable (gridLattice m q) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-! ### ZMod matrix equivalences and tuple-splitting helpers -/

private lemma isUnit_det_zmod {m : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) : IsUnit (U.map (Int.cast : ℤ → ZMod q)).det := by
  have hdet : (U.map (Int.cast : ℤ → ZMod q)).det = (Int.castRingHom (ZMod q)) U.det :=
    ((Int.castRingHom (ZMod q)).map_det U).symm
  rw [hdet]
  exact hU.map (Int.castRingHom (ZMod q))

/-- Linear bijection on `Fin m → ZMod q` induced by a unimodular integer matrix `U`. -/
@[expose] noncomputable def zmodMatEquiv {m : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) :
    (Fin m → ZMod q) ≃ (Fin m → ZMod q) :=
  let Uq : Matrix (Fin m) (Fin m) (ZMod q) := U.map Int.cast
  let Vq := Uq⁻¹
  { toFun := (Uq *ᵥ ·)
    invFun := (Vq *ᵥ ·)
    left_inv := fun v => by
      dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Uq (isUnit_det_zmod q U hU),
        Matrix.one_mulVec]
    right_inv := fun v => by
      dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Uq (isUnit_det_zmod q U hU),
        Matrix.one_mulVec] }

private noncomputable def zmodMatVecEquiv {m n : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) :
    (Fin m → Fin n → ZMod q) ≃ (Fin m → Fin n → ZMod q) :=
  let Uq : Matrix (Fin m) (Fin m) (ZMod q) := U.map Int.cast
  let Vq := Uq⁻¹
  { toFun := fun a i => ∑ j, Uq i j • a j
    invFun := fun a i => ∑ j, Vq i j • a j
    left_inv := fun a => by
      have hV := Matrix.nonsing_inv_mul Uq (isUnit_det_zmod q U hU)
      ext i l; simp only [Vq, Uq, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
      calc ∑ j, (Vq i j * ∑ k, Uq j k * a k l)
          = ∑ k, (∑ j, Vq i j * Uq j k) * a k l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
        _ = ∑ k, (1 : Matrix (Fin m) (Fin m) (ZMod q)) i k * a k l :=
              Finset.sum_congr rfl fun k _ => by rw [← Matrix.mul_apply, hV]
        _ = a i l := by simp [Matrix.one_apply]
    right_inv := fun a => by
      have hUinv := Matrix.mul_nonsing_inv Uq (isUnit_det_zmod q U hU)
      ext i l; simp only [Vq, Uq, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
      calc ∑ j, (Uq i j * ∑ k, Vq j k * a k l)
          = ∑ k, (∑ j, Uq i j * Vq j k) * a k l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
        _ = ∑ k, (1 : Matrix (Fin m) (Fin m) (ZMod q)) i k * a k l :=
              Finset.sum_congr rfl fun k _ => by rw [← Matrix.mul_apply, hUinv]
        _ = a i l := by simp [Matrix.one_apply] }

/-- Multiplication by a unimodular integer matrix `U` preserves the uniform measure on
`Fin m → Fin n → ZMod q`. -/
lemma map_zmodMat_uniform {m n : ℕ} (q : ℕ) [NeZero q] (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) :
    Measure.map (fun a : Fin m → Fin n → ZMod q => fun i => ∑ j, (U i j : ZMod q) • a j)
        (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure := by
  let e := zmodMatVecEquiv (n := n) q U hU
  change Measure.map e _ = _
  rw [PMF.toMeasure_map (⇑e) _ (measurable_of_countable _)]
  congr 1; ext a
  rw [PMF.map_apply, tsum_eq_single (e.symm a)]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro b hb; simp [show a ≠ e b from fun h => hb (by rw [h, e.symm_apply_apply])]

/-- Equivalence splitting `Fin m → α` into head (`j = 0`) and tail (`Fin (m - 1)`). -/
@[expose] def finProdTailSplit {α : Type*} (m : ℕ) [NeZero m] :
    (α × (Fin (m - 1) → α)) ≃ (Fin m → α) :=
  { toFun := fun p j => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by omega⟩
    invFun := fun a => (a ⟨0, NeZero.pos m⟩, fun k => a ⟨k.val + 1, by omega⟩)
    left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext k; simp)
    right_inv := fun a => by
      ext j; have hlt := j.isLt
      by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte]
      · exact congrArg a (Fin.ext hj.symm)
      · exact congrArg a (Fin.ext (by dsimp; omega)) }

/-- Sum equivalence splitting `Fin m` into `0` (`Unit`) and `Fin (m - 1)`. -/
@[expose] def unitFinPredEquiv (m : ℕ) [NeZero m] : Unit ⊕ Fin (m - 1) ≃ Fin m where
  toFun := Sum.elim (fun _ => ⟨0, NeZero.pos m⟩) (fun k => ⟨k.val + 1, by omega⟩)
  invFun j := if hj : j.val = 0 then Sum.inl () else Sum.inr ⟨j.val - 1, by omega⟩
  left_inv x := by rcases x with _ | k <;> simp
  right_inv j := by
    by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
    · exact Fin.ext hj.symm
    · exact Fin.ext (by dsimp; omega)

/-- Splits `∑ j : Fin m, f j * finProdTailSplit m (x0, x') j` into head `x0` and tail `x'`. -/
lemma sum_mul_finProdTailSplit {R : Type*} [Semiring R] (m : ℕ) [NeZero m]
    (f : Fin m → R) (x0 : R) (x' : Fin (m - 1) → R) :
    ∑ j : Fin m, f j * finProdTailSplit m (x0, x') j =
      f ⟨0, NeZero.pos m⟩ * x0 + ∑ k : Fin (m - 1), f ⟨k.val + 1, by omega⟩ * x' k := by
  rw [← Equiv.sum_comp (unitFinPredEquiv m), Fintype.sum_sum_type, Finset.univ_unique]
  simp [unitFinPredEquiv, finProdTailSplit]

private lemma map_finProdTailSplit_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (m : ℕ) [NeZero m] :
    Measure.map (finProdTailSplit (α := α) m)
        ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure.prod
          (Measure.pi fun _ : Fin (m - 1) =>
            (Cslib.Probability.PMF.uniformOfFintype α).toMeasure)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → α)).toMeasure := by
  let e := finProdTailSplit (α := α) m
  let μ0 := (Cslib.Probability.PMF.uniformOfFintype α).toMeasure
  have hprod_pi : μ0.prod (Measure.pi fun _ : Fin (m - 1) => μ0) =
      (Cslib.Probability.PMF.uniformOfFintype (α × (Fin (m - 1) → α))).toMeasure := by
    refine Measure.ext_of_singleton fun ⟨x, y⟩ => ?_
    rw [PMF.toMeasure_apply_singleton _ (x, y) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ x (measurableSet_singleton _)]
    dsimp only [μ0]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_pow,
      ← ENNReal.inv_pow]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [hprod_pi, PMF.toMeasure_map (⇑e) _ (measurable_of_countable _)]
  congr 1; ext a
  rw [PMF.map_apply, tsum_eq_single (e.symm a)]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply, ← pow_succ',
      Nat.sub_add_cancel (NeZero.one_le (n := m))]
  · intro b hb; simp [show a ≠ e b from fun h => hb (by rw [h, e.symm_apply_apply])]

/-- Pushed-forward product representation of `firstErrorlessRealVec m q s (torusGaussian α)`. -/
lemma firstErrorlessRealVec_eq_map {n m q : ℕ} [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) (α : ℝ) :
    firstErrorlessRealVec m q s (torusGaussian α) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        (Measure.pi fun _ : Fin (m - 1) =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun p j =>
          (p.fst j, ZMod.toAddCircle (p.fst j ⬝ᵥ s) +
            if hj : j.val = 0 then 0
            else ((p.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)) := by
  let μ_a0 := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure
  let μ_a_rest := Measure.pi fun _ : Fin (m - 1) => μ_a0
  let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
  have h1 : torusLWELaw q s (torusGaussian α) =
      (μ_a0.prod (gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun p => (p.fst, ZMod.toAddCircle (p.fst ⬝ᵥ s) + (p.snd : UnitAddCircle))) := by
    unfold torusLWELaw torusGaussian
    rw [Measure.map_map_prod_right _ _ QuotientAddGroup.continuous_mk.measurable (by fun_prop)]
  have hpi_torus : (Measure.pi fun _ : Fin (m - 1) => torusLWELaw q s (torusGaussian α)) =
      (μ_a_rest.prod μ_g).map
        (fun p k => (p.fst k, ZMod.toAddCircle (p.fst k ⬝ᵥ s) + (p.snd k : UnitAddCircle))) := by
    rw [congrArg Measure.pi (funext fun _ => h1), ← Measure.pi_map_pi (fun _ => by fun_prop),
      ← (measurePreserving_arrowProdEquivProdArrow _ _ (Fin (m - 1)) _ _).symm.map_eq,
      Measure.map_map (by fun_prop) (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).symm.measurable]
    rfl
  have h0_law : torusLWELaw q s (Measure.dirac 0) =
      μ_a0.map (fun a0 => (a0, ZMod.toAddCircle (a0 ⬝ᵥ s))) := by
    rw [torusLWELaw, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · μ_a0) (funext fun a0 => by simp)
  rw [firstErrorlessRealVec, firstErrorlessReal, h0_law, hpi_torus,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  symm
  rw [← map_finProdTailSplit_uniform (α := Fin n → ZMod q) m,
    Measure.map_map_prod_left _ _ (measurable_of_countable _) (by fun_prop)]
  exact congrArg (Measure.map · _) (funext fun p => funext fun j => by
    by_cases hj : j = 0
    · subst hj; simp [finProdTailSplit, MeasurableEquiv.prodAssoc]
    · simp [hj, finProdTailSplit, MeasurableEquiv.prodAssoc])

/-- Pushed-forward product representation of `firstErrorlessUnifVec n m q`. -/
lemma firstErrorlessUnifVec_eq_map (n m q : ℕ) [NeZero q] [NeZero m] :
    firstErrorlessUnifVec n m q =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          (Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)))).map
        fun ⟨a, u0, rest⟩ j =>
          (a j, if hj : j.val = 0 then ZMod.toAddCircle u0 else rest ⟨j.val - 1, by omega⟩) := by
  have _ := ModulusSwitch.isProbabilityMeasure_volume_unitAddCircle
  let μ_a0 := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure
  let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
  let μ_a_rest := Measure.pi fun _ : Fin (m - 1) => μ_a0
  let μ_haar := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
  have hpi_unif : (Measure.pi fun _ : Fin (m - 1) =>
        μ_a0.prod (volume : Measure UnitAddCircle)) =
      (μ_a_rest.prod μ_haar).map (fun p k => (p.fst k, p.snd k)) :=
    (measurePreserving_arrowProdEquivProdArrow _ _ (Fin (m - 1)) _ _).symm.map_eq.symm
  have hfirst : firstErrorlessFirstUnif n q =
      (μ_a0.prod μ_u0).map (fun p => (p.fst, ZMod.toAddCircle p.snd)) := by
    have hmap := Measure.map_prod_map μ_a0 μ_u0 (f := id) (g := ZMod.toAddCircle)
      measurable_id (measurable_of_countable _)
    rw [Measure.map_id] at hmap
    exact hmap
  let sw : ((Fin n → ZMod q) × (Fin (m - 1) → Fin n → ZMod q)) ×
        (ZMod q × (Fin (m - 1) → UnitAddCircle)) →
      ((Fin n → ZMod q) × ZMod q) × ((Fin (m - 1) → Fin n → ZMod q) ×
        (Fin (m - 1) → UnitAddCircle)) :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hswap : ((μ_a0.prod μ_a_rest).prod (μ_u0.prod μ_haar)).map sw =
      (μ_a0.prod μ_u0).prod (μ_a_rest.prod μ_haar) := by
    have hsw : Measurable sw := by fun_prop
    refine (Measure.prod_eq fun A B hA hB => ?_).symm
    rw [Measure.map_apply hsw (hA.prod hB), Measure.prod_apply (hsw (hA.prod hB))]
    have hs : ∀ x : (Fin n → ZMod q) × (Fin (m - 1) → Fin n → ZMod q),
        (μ_u0.prod μ_haar) (Prod.mk x ⁻¹' (sw ⁻¹' (A ×ˢ B))) =
          μ_u0 (Prod.mk x.1 ⁻¹' A) * μ_haar (Prod.mk x.2 ⁻¹' B) := fun x => by
      rw [show Prod.mk x ⁻¹' (sw ⁻¹' (A ×ˢ B)) = (Prod.mk x.1 ⁻¹' A) ×ˢ (Prod.mk x.2 ⁻¹' B) from
        by ext q; simp [sw], Measure.prod_prod]
    simp_rw [hs]
    rw [lintegral_prod_mul (measurable_measure_prodMk_left hA).aemeasurable
      (measurable_measure_prodMk_left hB).aemeasurable, ← Measure.prod_apply hA,
      ← Measure.prod_apply hB]
  rw [firstErrorlessUnifVec, firstErrorlessUnif, hfirst, hpi_unif,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ← hswap,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  symm
  rw [← map_finProdTailSplit_uniform (α := Fin n → ZMod q) m,
    Measure.map_map_prod_left _ _ (measurable_of_countable _) (by fun_prop)]
  exact congrArg (Measure.map · _) (funext fun p => funext fun j => by
    dsimp only [finProdTailSplit, Function.comp_def, Prod.map_apply, Equiv.coe_fn_mk, sw]
    by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte])

/-- Columns `1..m-1` of an invertible matrix `U` are injective. -/
lemma dropFirstCol_mulVec_inj {m : ℕ} {U : Matrix (Fin m) (Fin m) ℤ}
    (hU : IsUnit U.det) (v : Fin (m - 1) → ℝ)
    (hv : ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ v = 0) : v = 0 := by
  by_cases hm : m = 0
  · subst hm; exact funext fun k => Fin.elim0 k
  · have : NeZero m := ⟨hm⟩
    let Ur : Matrix (Fin m) (Fin m) ℝ := U.map Int.cast
    let x : Fin m → ℝ := finProdTailSplit m (0, v)
    have hx : Ur *ᵥ x = 0 := by
      ext i
      have hvi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Ur, Matrix.map_apply, dropFirstCol, Pi.zero_apply]
        at hvi ⊢
      rw [sum_mul_finProdTailSplit m (fun j => (U i j : ℝ)) 0 v, mul_zero, zero_add]
      exact hvi
    have hdet : IsUnit Ur.det := by
      rw [show Ur.det = (U.det : ℝ) from ((Int.castRingHom ℝ).map_det U).symm]
      exact hU.map (Int.castRingHom ℝ)
    have hx0 : x = 0 := by
      have h := congrArg (Ur⁻¹ *ᵥ ·) hx
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
    ext k
    have hne : (⟨k.val + 1, by omega⟩ : Fin m) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simpa [x, finProdTailSplit, hne] using congrFun hx0 ⟨k.val + 1, by omega⟩

/-! ### Reduction kernel `extLWERedKernel` and lattice-shift helpers -/

/-- Covariance matrix `(α ^ 2 / (2 * π)) • (ξ ^ 2 • I - U' * U'ᵀ)` for the continuous Gaussian
perturbation `f`. -/
@[expose] noncomputable def sigmaF {m : ℕ} (ξ α : ℝ)
    (U : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  (α ^ 2 / (2 * Real.pi)) •
    (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) -
      ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) * ((dropFirstCol U).map (Int.cast : ℤ → ℝ))ᵀ)

/-- Shifted lattice target `U * b' + f` lifted into `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def extLWERedBtilde {m n q : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) (f : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i =>
    liftCircle ((∑ j : Fin m, (U i j) • (x_fe j).snd) + (f i : UnitAddCircle))

/-- Output map producing `(a, b mod q, hint)` from a sampled lattice point `y_shift`. -/
@[expose] noncomputable def extLWERedOut {m n : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (z : Fin m → ℤ) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) (f : Fin m → ℝ)
    (y_shift : ↥(gridLattice m q)) :
    (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ :=
  (fun i => (∑ j : Fin m, (U i j : ZMod q) • (x_fe j).fst, gridMod q y_shift.val i),
    round ((q : ℝ) * ∑ i : Fin m,
      (y_shift.val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ)))

private lemma measurable_extLWERedBtilde {m n q : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) :
    Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedBtilde U p.fst p.snd := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => liftCircle_measurable.comp (Measurable.add ?_ ?_))
  · exact Finset.measurable_sum Finset.univ fun j _ => (continuous_zsmul (U i j)).measurable.comp
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))
  · exact QuotientAddGroup.continuous_mk.measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_extLWERedOut_joint {m n : ℕ} (q : ℕ) [NeZero q]
    (U : Matrix (Fin m) (Fin m) ℤ) (z : Fin m → ℤ) (y : ↥(gridLattice m q)) :
    Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedOut q U z p.fst p.snd y := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_countable (fun a : Fin m → Fin n → ZMod q =>
        fun i => (∑ j, (U i j : ZMod q) • a j, gridMod q y.val i))).comp
      (measurable_pi_iff.mpr fun j =>
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
  · refine MeasureTheory.measurable_round.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ => Measurable.mul
        (Measurable.add (Measurable.sub measurable_const
          ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).measurable.comp
            (measurable_extLWERedBtilde U)))
          ((measurable_pi_apply i).comp measurable_snd)) measurable_const))

/-- Single-step discrete-Gaussian rounding kernel conditioned on perturbation `f`. -/
@[expose] noncomputable def extLWERedStep {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ)) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
      (extLWERedBtilde U p.fst p.snd)).toMeasure).map
    (extLWERedOut q U z p.fst p.snd)

/-- Measurability of `extLWERedStep` in the sample-perturbation pair `(x_fe, f)`. -/
lemma measurable_extLWERedStep {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable (extLWERedStep (n := n) q z U hs_p) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedStep q z U hs_p p S) =
      fun p => ∑' y : ↥(gridLattice m q),
        if extLWERedOut q U z p.fst p.snd y ∈ S then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (extLWERedBtilde U p.fst p.snd)) y else 0 := funext fun p => by
    rw [extLWERedStep, Measure.map_apply (measurable_of_countable _) hS,
      PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.tsum fun y => Measurable.ite ((measurable_extLWERedOut_joint q U z y) hS) ?_
    measurable_const
  have hd : Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (extLWERedBtilde U p.fst p.snd)).toMeasure {y} :=
    (Measure.measurable_coe (measurableSet_singleton y)).comp
      ((Cslib.ForMathlib.ZLattice.measurable_discreteGaussian_measure (gridLattice m q) s_p
        hs_p).comp (measurable_extLWERedBtilde U))
  simpa only [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)] using hd

private lemma isProbabilityMeasure_extLWERedStep {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ)) :
    IsProbabilityMeasure (extLWERedStep q z U hs_p p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

/-- Reduction Markov kernel mapping first-is-errorless LWE samples `(a'_j, b'_j)_{j < m}` to
`extLWE` samples `(a_i, b_i)_{i < m}, hint` using quality-`ξ` unimodular basis `U` and hint `z`. -/
@[expose] noncomputable def extLWERedKernel {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  (gaussianVec (sigmaF ξ α U)).bind fun f => extLWERedStep q z U hs_p (x_fe, f)

/-- Measurability of `extLWERedKernel` in its input sample tuple `x_fe`. -/
lemma measurable_extLWERedKernel {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable (extLWERedKernel (n := n) q z ξ α U hs_p) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hm := measurable_extLWERedStep (n := n) q z U hs_p
  have hcur : ∀ x_fe, extLWERedKernel q z ξ α U hs_p x_fe S =
      ∫⁻ f, extLWERedStep q z U hs_p (x_fe, f) S ∂gaussianVec (sigmaF ξ α U) := fun x_fe => by
    have hmf : Measurable fun f : Fin m → ℝ => extLWERedStep q z U hs_p (x_fe, f) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [extLWERedKernel, Measure.bind_apply hS hmf.aemeasurable]
  simp_rw [hcur]
  exact Measurable.lintegral_prod_right ((Measure.measurable_coe hS).comp hm)

instance instIsProbabilityMeasure_extLWERedKernel {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (extLWERedKernel q z ξ α U hs_p x_fe) := by
  refine ⟨?_⟩
  have hm : Measurable fun f : Fin m → ℝ => extLWERedStep q z U hs_p (x_fe, f) :=
    (measurable_extLWERedStep (n := n) q z U hs_p).comp (measurable_const.prodMk measurable_id)
  have hp (f : Fin m → ℝ) := isProbabilityMeasure_extLWERedStep (n := n) q z U hs_p (x_fe, f)
  rw [extLWERedKernel, Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  simp [fun f => (hp f).measure_univ]

/-- Rewrites kernel composition `extLWERedKernel ∘ₘ μ` as a `bind` over `μ × gaussianVec`. -/
lemma extLWERedKernel_bind_eq {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (μ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :
    (extLWERedKernel q z ξ α U hs_p) ∘ₘ μ =
      (μ.prod (gaussianVec (sigmaF ξ α U))).bind (extLWERedStep q z U hs_p) := by
  ext S hS
  have hm_step := measurable_extLWERedStep (n := n) q z U hs_p
  rw [Measure.bind_apply hS (measurable_extLWERedKernel q z ξ α U hs_p).aemeasurable,
    Measure.bind_apply hS hm_step.aemeasurable,
    lintegral_prod (fun p => extLWERedStep q z U hs_p p S)
      ((Measure.measurable_coe hS).comp hm_step).aemeasurable]
  refine lintegral_congr fun x_fe => ?_
  have hmf : Measurable fun f : Fin m → ℝ => extLWERedStep q z U hs_p (x_fe, f) :=
    hm_step.comp (measurable_const.prodMk measurable_id)
  rw [extLWERedKernel, Measure.bind_apply hS hmf.aemeasurable]

/-- Measurability of pushing a discrete Gaussian sample through a function of countable base
data and the lattice point. -/
lemma measurable_discreteGaussian_map {γ α β E : Type*} [MeasurableSpace γ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (a_of : γ → α) (ha : Measurable a_of) (c : γ → E) (hc : Measurable c)
    (F : α × ↥L → β) :
    Measurable fun g : γ =>
      ((ZLattice.discreteGaussian L s hs (c g)).toMeasure).map (fun y => F (a_of g, y)) := by
  classical
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun g : γ =>
      ((ZLattice.discreteGaussian L s hs (c g)).toMeasure).map (fun y => F (a_of g, y)) S) =
      fun g => ∑' y : ↥L, if F (a_of g, y) ∈ S then (ZLattice.discreteGaussian L s hs (c g)) y
        else 0 := funext fun g => by
    rw [Measure.map_apply (measurable_of_countable _) hS,
      PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.tsum fun y => Measurable.ite
    (((measurable_of_countable fun a => F (a, y)).comp ha) hS) ?_ measurable_const
  have hd := (Measure.measurable_coe (measurableSet_singleton y)).comp
    ((Cslib.ForMathlib.ZLattice.measurable_discreteGaussian_measure L s hs).comp hc)
  simpa only [Function.comp_def, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
    using hd

/-- Product-form measurability of mapping a discrete Gaussian over `(a, x) : α × E`. -/
lemma measurable_discreteGaussian_map_const {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (F : α × ↥L → β) :
    Measurable fun p : α × E =>
      ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map (fun y => F (p.fst, y)) :=
  measurable_discreteGaussian_map L s hs Prod.fst measurable_fst Prod.snd measurable_snd F

/-- Commutes `Measure.map F` into a `bind` over a randomized discrete Gaussian center. -/
lemma bind_prod_discreteGaussian_map_eq {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (μ : Measure α) (ν : Measure E) [IsProbabilityMeasure ν] (F : α × ↥L → β) :
    (μ.prod (ν.bind fun x => (ZLattice.discreteGaussian L s hs x).toMeasure)).map F =
      (μ.prod ν).bind fun p =>
        ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map fun y => F (p.fst, y) := by
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hmG := Cslib.ForMathlib.ZLattice.measurable_discreteGaussian_measure L s hs
  have hmK := measurable_discreteGaussian_map_const L s hs F
  have _ : IsProbabilityMeasure
      (ν.bind fun x => (ZLattice.discreteGaussian L s hs x).toMeasure) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hmG.aemeasurable]; simp⟩
  ext S hS
  rw [Measure.map_apply (measurable_of_countable F) hS, Measure.bind_apply hS hmK.aemeasurable,
    Measure.prod_apply ((measurable_of_countable F) hS),
    lintegral_prod (fun p => ((ZLattice.discreteGaussian L s hs p.snd).toMeasure.map
      fun y => F (p.fst, y)) S) ((Measure.measurable_coe hS).comp hmK).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.bind_apply (((measurable_of_countable F) hS).preimage measurable_prodMk_left)
    hmG.aemeasurable]
  exact lintegral_congr fun x => by rw [Measure.map_apply (measurable_of_countable _) hS]; rfl

-- game-spelling: exempt[ennreal-in-signature] (internal lintegral helper for UnifReduction)
/-- Collapses a finite group sum over `u0 : G` matching `u0 + f y0 = v0` with a product
`lintegral` against `volume.withDensity w`. -/
lemma sum_lintegral_prod_withDensity_collapse {G U' E K I : Type*}
    [AddCommGroup G] [Fintype G] [Countable K] [MeasurableSpace U'] [MeasureSpace E]
    (μ : Measure U') (w : E → ENNReal) (hm_w : Measurable w)
    [SFinite (volume.withDensity w)] (P : ℤ → Prop) (v0 : G) (f : ℤ → G)
    [d1 : ∀ u0 y0, Decidable (P y0 ∧ u0 + f y0 = v0)] [d2 : DecidablePred P]
    (W : U' × E → I → ENNReal) (idx : ℤ → K → I)
    (hm_W : ∀ y : I, Measurable fun p : U' × E => W p y) :
    (∑ u0 : G, ∫⁻ p : U' × E, ∑' y0 : ℤ,
      @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0
        ∂(μ.prod (volume.withDensity w))) =
      ∑' y0 : ℤ, @ite ENNReal (P y0) (d2 y0) (∫⁻ u' : U', ∑' k : K,
        ∫⁻ x : E, W (u', x) (idx y0 k) * w x ∂volume ∂μ) 0 := by
  have hm_ite (u0 : G) (y0 : ℤ) : Measurable fun p : U' × E =>
      @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0 := by
    split_ifs <;> [exact Measurable.tsum fun k => hm_W (idx y0 k); exact measurable_const]
  rw [← lintegral_finsetSum _ fun u0 _ => Measurable.tsum (hm_ite u0)]
  have hcollapse (p : U' × E) :
      (∑ u0 : G, ∑' y0 : ℤ, @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0)
        (∑' k : K, W p (idx y0 k)) 0) =
      ∑' y0 : ℤ, @ite ENNReal (P y0) (d2 y0) (∑' k : K, W p (idx y0 k)) 0 := by
    have hsum : (∑ u0 : G, ∑' y0 : ℤ,
        @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0) =
        ∑' u0 : G, ∑' y0 : ℤ,
          @ite ENNReal (P y0 ∧ u0 + f y0 = v0) (d1 u0 y0) (∑' k : K, W p (idx y0 k)) 0 :=
      (tsum_fintype _).symm
    rw [hsum, tsum_comm]
    refine tsum_congr fun y0 => ?_
    rw [tsum_fintype]
    by_cases hy0 : P y0
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0)]
      rw [Finset.sum_eq_single (v0 - f y0)]
      · simp [hy0]
      · intro u0 _ hne
        simp [show ¬ (P y0 ∧ u0 + f y0 = v0) from fun h => hne (eq_sub_of_add_eq h.2)]
      · exact fun h => absurd (Finset.mem_univ _) h
    · simp [hy0]
  simp_rw [hcollapse]
  rw [lintegral_tsum fun y0 => by
    by_cases hy0 : P y0
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0)]
      exact (Measurable.tsum fun k => hm_W (idx y0 k)).aemeasurable
    · simp only [hy0, ↓reduceIte]; exact aemeasurable_const]
  refine tsum_congr fun y0 => ?_
  by_cases hy0 : P y0
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hy0),
      lintegral_prod _ (Measurable.tsum fun k => hm_W (idx y0 k)).aemeasurable]
    refine lintegral_congr fun u' => ?_
    have hm_x (k : K) : Measurable fun x : E => W (u', x) (idx y0 k) :=
      (hm_W (idx y0 k)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_tsum fun k => (hm_x k).aemeasurable]
    exact tsum_congr fun k => by
      rw [lintegral_withDensity_eq_lintegral_mul volume hm_w (hm_x k)]
      exact lintegral_congr fun x => mul_comm _ _
  · simp [hy0]

/-- Poisson lower bound `t ^ m / covolume (gridLattice m q) ≤ gaussianMass (gridLattice m q) t 0`.
-/
lemma gridLattice_gaussianMass_zero_ge (m q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
    t ^ m / ZLattice.covolume (gridLattice m q) volume ≤
      ZLattice.gaussianMass (gridLattice m q) t 0 := by
  let L := gridLattice m q
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have _ := ZLattice.discreteTopology_dualSubmodule L
  have hp := ZLattice.gaussianMass_zero_poisson_eq L t ht
  have hdual : 1 ≤ ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin m))) L) (1 / t) 0 := by
    have := ZLattice.gaussianMass_zero_sub_one_nonneg
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin m))) L) (1 / t)
      (one_div_pos.mpr ht)
    linarith
  rw [finrank_euclideanSpace_fin] at hp
  calc t ^ m / ZLattice.covolume L volume = (t ^ m / ZLattice.covolume L volume) * 1 :=
        (mul_one _).symm
    _ ≤ (t ^ m / ZLattice.covolume L volume) * _ := mul_le_mul_of_nonneg_left hdual
        (div_nonneg (pow_nonneg ht.le m) (ZLattice.covolume_pos L volume).le)
    _ = ZLattice.gaussianMass L t 0 := by rw [hp]

private lemma dropFirstCol_mulVec_dotProduct_zero {m : ℕ} {z : Fin m → ℤ} {ξ : ℝ}
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (v : Fin (m - 1) → ℝ) :
    ∑ i : Fin m, ((((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ v) i) * (z i : ℝ) = 0 := by
  simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := congrArg (Int.cast (R := ℝ)) (hU.right.left j)
  push_cast at hj
  calc ∑ i : Fin m, ((dropFirstCol U i j : ℤ) : ℝ) * v j * (z i : ℝ)
      = (∑ i : Fin m, (z i : ℝ) * ((dropFirstCol U i j : ℤ) : ℝ)) * v j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hj, zero_mul]

/-- Common lattice-shift normalization for `extLWERedOut`: shifting by `v_lat ∈ gridLattice m q`
cancels the mod-`q` residue `w_int` in `extLWERedBtilde` and projects orthogonally onto
`extHint q z y.val`. -/
lemma extLWERedOut_shift {m n : ℕ} (q : ℕ) [NeZero q]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle)
    (w_int : Fin m → ℤ) (b_shift : Fin m → ZMod q)
    (hb_shift : ∀ i : Fin m, (w_int i : ZMod q) = b_shift i)
    (u'_vec g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ)
    (hmk : ∀ i : Fin m,
      ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
        ((fracVecLin q w_int i +
          WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_vec + g') + f) i : ℝ) :
          UnitAddCircle)) :
    let x : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_vec + g') + f)
    ∃ v_lat : ↥(gridLattice m q),
      extLWERedBtilde U x_fe f = x + v_lat.val ∧
      ∀ y : ↥(gridLattice m q),
        extLWERedOut q U z x_fe f (y + v_lat) =
          (fun i => (∑ j : Fin m, (U i j : ZMod q) • (x_fe j).fst,
            b_shift i + gridMod q y.val i), extHint q z y.val) := by
  intro x
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let w : EuclideanSpace ℝ (Fin m) := fracVecLin q w_int
  have hk_exists : ∀ i : Fin m, ∃ k : ℤ, (extLWERedBtilde U x_fe f) i - (w i + x i) = k :=
    fun i => by
      have h0 : (((extLWERedBtilde U x_fe f) i - (w i + x i) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, hmk i, sub_self]
      rcases AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0) with
        ⟨k, hk⟩
      exact ⟨k, by simpa using hk.symm⟩
  choose k hk using hk_exists
  let v_vec : EuclideanSpace ℝ (Fin m) := w + fracVecLin q (fun i => q * k i)
  have hv_mem : v_vec ∈ gridLattice m q := add_mem
    ((ModulusSwitch.mem_gridLattice_iff w).mpr ⟨w_int, rfl⟩)
    ((ModulusSwitch.mem_gridLattice_iff _).mpr ⟨fun i => q * k i, rfl⟩)
  have hbt_eq (i : Fin m) : (extLWERedBtilde U x_fe f) i = x i + v_vec i := by
    have hqi : (fracVecLin q (fun j => q * k j)) i = (k i : ℝ) := by
      simp [fracVecLin, toVecℤ, inv_mul_cancel_left₀ hq]
    have hki := hk i
    simp only [v_vec, PiLp.add_apply, hqi] at hki ⊢; linarith
  refine ⟨⟨v_vec, hv_mem⟩, by ext i; exact hbt_eq i, fun y => Prod.ext ?_ ?_⟩
  · ext i
    · rfl
    · dsimp only [extLWERedOut]
      rw [Submodule.coe_add, gridMod_add_of_mem q y.property hv_mem,
        show v_vec = fracVecLin q (fun i => w_int i + q * k i) from
          by ext j; simp [v_vec, w, fracVecLin, toVecℤ, mul_add],
        Pi.add_apply, gridMod_fracVecLin, add_comm]
      congr 1; simp [hb_shift i]
  · dsimp only [extLWERedOut]
    have hy_eq (i : Fin m) : (q : ℝ) * y.val i = (gridCoord q y.val i : ℝ) := by
      conv_lhs => rw [← fracVecLin_gridCoord_of_mem q y.property]
      simp [fracVecLin, toVecℤ, mul_inv_cancel_left₀ hq]
    have hpt (i : Fin m) :
        ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) =
          y.val i - ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_vec + g')) i := by
      rw [Submodule.coe_add, PiLp.add_apply, hbt_eq i]; simp only [x, Pi.add_apply]; ring
    have hsum_eq : (q : ℝ) * ∑ i : Fin m,
        ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ) =
        ((extHint q z y.val : ℤ) : ℝ) := by
      simp_rw [hpt, sub_mul, Finset.sum_sub_distrib, dropFirstCol_mulVec_dotProduct_zero hU,
        sub_zero, Finset.mul_sum]
      push_cast [extHint]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hy_eq i]
    rw [hsum_eq, round_intCast]

end

end Cslib.Crypto.LWE.ExtendedLWE
