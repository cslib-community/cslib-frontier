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
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers

import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.EllipsoidTiling
import CslibFrontier.Foundations.MeasureTheory.Integral.PeriodicTiling
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.PeikertSample
import CslibFrontier.Foundations.Probability.Gaussian.Periodization
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Extended LWE Uniform-Distribution Reduction (Internal)

Total-variation bound between the pushed-forward uniform `FirstErrorless` distribution under
`extLWERedKernel` and `extLWEUnifSample`.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.ProbabilityTheory
open Cslib.ForMathlib.ZLattice

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
/-! ## Uniform `FirstErrorless` Pushforward and TV Bound -/

private lemma isProbabilityMeasure_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma extLWERedBtilde_unif_eq {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (a' : Fin m → Fin n → ZMod q) (u0 : ZMod q)
    (u' : Fin (m - 1) → UnitAddCircle) (g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ) (i : Fin m) :
    let b' : Fin m → UnitAddCircle := fun j =>
      if hj : j.val = 0 then ZMod.toAddCircle u0
      else u' ⟨j.val - 1, by omega⟩ + ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)
    let x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle := fun j => (a' j, b' j)
    let w0 : EuclideanSpace ℝ (Fin m) :=
      fracVecLin q fun k => U k ⟨0, NeZero.pos m⟩ * (u0.val : ℤ)
    let Tu' : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ fun k => liftCircle (u' k))
    let x : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ g' + f)
    ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
      ((w0 i + Tu' i + x i : ℝ) : UnitAddCircle) := by
  intro b' x_fe w0 Tu' x
  have hsplit : ∑ j : Fin m, (U i j) • b' j =
      (U i ⟨0, NeZero.pos m⟩) • ZMod.toAddCircle u0 +
      (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • u' k) +
      (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • ((g' k : ℝ) : UnitAddCircle)) := by
    rw [← Equiv.sum_comp (unitFinPredEquiv m), Fintype.sum_sum_type, Finset.univ_unique]
    simp [unitFinPredEquiv, b', Finset.sum_add_distrib, add_assoc]
  have hs1 : (U i ⟨0, NeZero.pos m⟩) • ZMod.toAddCircle u0 = ((w0 i : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, ← QuotientAddGroup.mk_zsmul]
    congr 1
    simp [w0, fracVecLin, toVecℤ, zsmul_eq_mul]
    ring
  have hs2 : (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • u' k) =
      ((Tu' i : ℝ) : UnitAddCircle) := by
    have hsub (k : Fin (m - 1)) : (U i ⟨k.val + 1, by omega⟩) • u' k =
        (((U i ⟨k.val + 1, by omega⟩ : ℝ) * liftCircle (u' k) : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [← coe_liftCircle (u' k)]
      rw [← QuotientAddGroup.mk_zsmul]
      congr 1
      simp [zsmul_eq_mul]
    simp_rw [hsub]
    simp [Tu', Matrix.mulVec, dotProduct, dropFirstCol, QuotientAddGroup.mk_sum]
  have hs3 : (∑ k : Fin (m - 1), (U i ⟨k.val + 1, by omega⟩) • ((g' k : ℝ) : UnitAddCircle)) =
      ((((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ g') i : ℝ) : UnitAddCircle) := by
    simp [Matrix.mulVec, dotProduct, dropFirstCol, QuotientAddGroup.mk_sum]
  rw [show ((extLWERedBtilde U x_fe f) i : UnitAddCircle) = _ from coe_liftCircle _,
    hsplit, hs1, hs2, hs3, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_add]
  congr 1
  simp [x]
  ring

private lemma measurable_unif_red_kernel {n m q : ℕ} [NeZero q] [NeZero m]
    (z : Fin m → ℤ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) =>
      ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure).map
        fun y =>
          (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
            gridMod q y.val i), extHint q z y.val) :=
  measurable_discreteGaussian_map (gridLattice m q) s_p hs_p
    (fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) => (p.fst, p.snd.fst))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
        EuclideanSpace ℝ (Fin m))) =>
      WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.snd.snd.fst) + p.snd.snd.snd)
    (((PiLp.continuous_toLp 2 _).measurable.comp
      ((LinearMap.continuous_on_pi
        ((dropFirstCol U).map (Int.cast : ℤ → ℝ)).mulVecLin).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).add
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (fun (p : ((Fin m → Fin n → ZMod q) × ZMod q) × ↥(gridLattice m q)) =>
      (fun i => (p.fst.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.fst.snd +
        gridMod q p.snd.val i), extHint q z p.snd.val))

private lemma firstErrorlessUnifVec_split_eq (n m q : ℕ) [NeZero q] [NeZero m] (α : ℝ) :
    let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_h := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
    let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
    firstErrorlessUnifVec n m q = (μ_a.prod (μ_u0.prod (μ_h.prod μ_g))).map
      fun p j => (p.fst j, if hj : j.val = 0 then ZMod.toAddCircle p.snd.fst
        else p.snd.snd.fst ⟨j.val - 1, by omega⟩ +
          ((p.snd.snd.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)) := by
  intro μ_a μ_u0 μ_h μ_g
  let Φ_h : (Fin (m - 1) → UnitAddCircle) × (Fin (m - 1) → ℝ) → Fin (m - 1) → UnitAddCircle :=
    fun p j => p.fst j + (p.snd j : UnitAddCircle)
  have hhaar : (μ_h.prod μ_g).map Φ_h = μ_h := by
    refine Measure.map_prod_eq_of_ae μ_h μ_g (by fun_prop) (.of_forall fun g => ?_)
    change Measure.map (fun u j => u j + (g j : UnitAddCircle)) μ_h = μ_h
    rw [Measure.pi_map_pi (f := fun j u => u + (g j : UnitAddCircle)) fun _ =>
      (measurable_id.add measurable_const).aemeasurable]
    exact congrArg Measure.pi (funext fun j =>
      (measurePreserving_add_right (volume : Measure UnitAddCircle) (g j : UnitAddCircle)).map_eq)
  rw [firstErrorlessUnifVec_eq_map]
  conv_lhs =>
    rw [show (Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)) =
        Measure.map Φ_h (μ_h.prod μ_g) from hhaar.symm,
      show (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          (Measure.map Φ_h (μ_h.prod μ_g)) =
          (μ_u0.prod (μ_h.prod μ_g)).map (Prod.map id Φ_h)
        from Measure.map_id.symm.trans (Measure.map_map_prod_right μ_u0 (μ_h.prod μ_g)
          (by fun_prop : Measurable Φ_h) measurable_id),
      show (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure.prod
          ((μ_u0.prod (μ_h.prod μ_g)).map (Prod.map id Φ_h)) =
          (μ_a.prod (μ_u0.prod (μ_h.prod μ_g))).map (Prod.map id (Prod.map id Φ_h))
        from Measure.map_id.symm.trans (Measure.map_map_prod_right μ_a (μ_u0.prod (μ_h.prod μ_g))
          (by fun_prop : Measurable (Prod.map id Φ_h)) measurable_id),
      Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma firstErrorlessUnifVec_prod_split_eq {n m q : ℕ} [NeZero q] [NeZero m]
    (α : ℝ) (ν_f : Measure (Fin m → ℝ)) [SFinite ν_f] :
    let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_h := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
    let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
    let Φ_fe : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → UnitAddCircle) ×
        (Fin (m - 1) → ℝ))) → Fin m → (Fin n → ZMod q) × UnitAddCircle :=
      fun p j => (p.fst j, if hj : j.val = 0 then ZMod.toAddCircle p.snd.fst
        else p.snd.snd.fst ⟨j.val - 1, by omega⟩ +
          ((p.snd.snd.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))
    (firstErrorlessUnifVec n m q).prod ν_f =
      (μ_a.prod (μ_u0.prod (μ_h.prod (μ_g.prod ν_f)))).map
        (fun p => (Φ_fe (p.fst, (p.snd.fst, (p.snd.snd.fst, p.snd.snd.snd.fst))),
          p.snd.snd.snd.snd)) := by
  intro μ_a μ_u0 μ_h μ_g Φ_fe
  have h2 : (μ_u0.prod (μ_h.prod μ_g)).prod ν_f = (μ_u0.prod (μ_h.prod (μ_g.prod ν_f))).map
      (fun p : ZMod q × ((Fin (m - 1) → UnitAddCircle) × ((Fin (m - 1) → ℝ) × (Fin m → ℝ))) =>
        ((p.fst, (p.snd.fst, p.snd.snd.fst)), p.snd.snd.snd)) := by
    rw [← (measurePreserving_prodAssoc μ_u0 (μ_h.prod μ_g) ν_f).symm.map_eq,
      ← (measurePreserving_prodAssoc μ_h μ_g ν_f).symm.map_eq,
      Measure.map_map_prod_right μ_u0 (μ_h.prod (μ_g.prod ν_f))
        MeasurableEquiv.prodAssoc.symm.measurable (by fun_prop)]
    rfl
  rw [firstErrorlessUnifVec_split_eq n m q α,
    ← Measure.map_id (μ := (Measure.map Φ_fe (μ_a.prod (μ_u0.prod (μ_h.prod μ_g)))).prod ν_f),
    Measure.map_map_prod_left (μ_a.prod (μ_u0.prod (μ_h.prod μ_g))) ν_f (by fun_prop) measurable_id,
    ← (measurePreserving_prodAssoc μ_a (μ_u0.prod (μ_h.prod μ_g)) ν_f).symm.map_eq, h2,
    Measure.map_map_prod_right μ_a (μ_u0.prod (μ_h.prod (μ_g.prod ν_f)))
      (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma unif_red_mid_map_eq {n m q : ℕ} [NeZero q]
    {z : Fin m → ℤ} {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_h := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
    let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
    let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
    let ν_f := gaussianVec (sigmaF ξ α U)
    (μ_a.prod (μ_u0.prod (μ_h.prod (μ_g.prod ν_f)))).map (fun p =>
        (fun i => ∑ j, (U i j : ZMod q) • p.fst j, (p.snd.fst,
          (fun j => liftCircle (p.snd.snd.fst j),
            WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.snd.snd.snd.fst +
              p.snd.snd.snd.snd))))) =
      μ_a.prod (μ_u0.prod (μ_ioc.prod (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))))) := by
  intro μ_a μ_u0 μ_h μ_ioc μ_g ν_f
  have _ : IsProbabilityMeasure ν_f :=
    ProbabilityTheory.isProbabilityMeasure_gaussianVec (sigmaF ξ α U)
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  let Ψ_a := fun (a' : Fin m → Fin n → ZMod q) i => ∑ j, (U i j : ZMod q) • a' j
  let Ψ_u' := fun (u' : Fin (m - 1) → UnitAddCircle) j => liftCircle (u' j)
  let Ψ_x := fun (p : (Fin (m - 1) → ℝ) × (Fin m → ℝ)) =>
    WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.fst + p.snd)
  have hm_u' : Measurable Ψ_u' := measurable_pi_iff.mpr fun j =>
    liftCircle_measurable.comp (measurable_pi_apply j)
  have hm_x : Measurable Ψ_x := by dsimp only [Ψ_x]; fun_prop
  have h4 : (μ_h.prod (μ_g.prod ν_f)).map (Prod.map Ψ_u' Ψ_x) =
      μ_ioc.prod (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) := by
    rw [← Measure.map_prod_map _ _ hm_u' hm_x,
      show Measure.map Ψ_u' μ_h = μ_ioc from by
        change Measure.map (fun u' j => liftCircle (u' j))
          (Measure.pi fun _ => (volume : Measure UnitAddCircle)) = _
        rw [Measure.pi_map_pi (f := fun _ u => liftCircle u) fun _ =>
          liftCircle_measurable.aemeasurable, liftCircle_map_volume]]
    dsimp only [Ψ_x, μ_g, ν_f, sigmaF]
    rw [gaussianVec_ellipsoid_add_eq_gaussianWeight ((dropFirstCol U).map (Int.cast : ℤ → ℝ))
        hξ hα hU.right.right]
  change (μ_a.prod (μ_u0.prod (μ_h.prod (μ_g.prod ν_f)))).map
    (Prod.map Ψ_a (Prod.map id (Prod.map Ψ_u' Ψ_x))) = _
  rw [← Measure.map_prod_map _ _ (measurable_of_countable Ψ_a)
      (measurable_id.prodMap (hm_u'.prodMap hm_x)),
    map_zmodMat_uniform (n := n) q U hU.left,
    ← Measure.map_prod_map _ _ measurable_id (hm_u'.prodMap hm_x), Measure.map_id, h4]

private lemma extLWERedKernel_comp_firstErrorlessUnifVec {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    (extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          ((Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
            (volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
              ENNReal.ofReal (gaussianWeight (ξ * α) x /
                (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))))).bind
        fun (a', (u0, (u', x))) =>
          ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
              (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ u') + x)).toMeasure).map
            fun y =>
              (fun i => (a' i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
                gridMod q y.val i), extHint q z y.val) := by
  have _ : IsProbabilityMeasure (gaussianVec (sigmaF ξ α U)) :=
    ProbabilityTheory.isProbabilityMeasure_gaussianVec (sigmaF ξ α U)
  have hm_fe : Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q ×
      ((Fin (m - 1) → UnitAddCircle) × ((Fin (m - 1) → ℝ) × (Fin m → ℝ)))) =>
      ((fun j : Fin m => (p.fst j, if hj : j.val = 0 then ZMod.toAddCircle p.snd.fst
        else p.snd.snd.fst ⟨j.val - 1, by omega⟩ +
          ((p.snd.snd.snd.fst ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))),
        p.snd.snd.snd.snd) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun j =>
      ((measurable_pi_apply j).comp measurable_fst).prodMk ?_) (by fun_prop)
    by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte]
    · exact (measurable_of_countable ZMod.toAddCircle).comp (measurable_fst.comp measurable_snd)
    · exact ((measurable_pi_apply _).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).add
        (QuotientAddGroup.continuous_mk.measurable.comp ((measurable_pi_apply _).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hm_mid : Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q ×
      ((Fin (m - 1) → UnitAddCircle) × ((Fin (m - 1) → ℝ) × (Fin m → ℝ)))) =>
      (fun i => ∑ j, (U i j : ZMod q) • p.fst j, (p.snd.fst,
        (fun j => liftCircle (p.snd.snd.fst j), WithLp.toLp 2
          ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.snd.snd.snd.fst +
            p.snd.snd.snd.snd)))) :=
    ((measurable_of_countable fun a' : Fin m → Fin n → ZMod q => fun i =>
        ∑ j, (U i j : ZMod q) • a' j).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_iff.mpr fun j => liftCircle_measurable.comp ((measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk (by fun_prop)))
  rw [extLWERedKernel_bind_eq, firstErrorlessUnifVec_prod_split_eq α _,
    Measure.bind_map hm_fe.aemeasurable (measurable_extLWERedStep q z U hs_p).aemeasurable,
    ← unif_red_mid_map_eq hξ hα U hU,
    Measure.bind_map hm_mid.aemeasurable (measurable_unif_red_kernel z U hs_p).aemeasurable]
  congr 1
  funext ⟨a', ⟨u0, ⟨u', ⟨g', f⟩⟩⟩⟩
  let u'_lift : Fin (m - 1) → ℝ := fun j => liftCircle (u' j)
  have htx : WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_lift + g') + f) =
      WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ u'_lift) +
        WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ g' + f) := by
    ext i
    simp only [PiLp.add_apply, Matrix.mulVec_add, Pi.add_apply]
    ring
  obtain ⟨v_0, hbt, hout⟩ := extLWERedOut_shift q hU
    (fun j => (a' j, if hj : j.val = 0 then ZMod.toAddCircle u0
      else u' ⟨j.val - 1, by omega⟩ + ((g' ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)))
    (fun k => U k ⟨0, NeZero.pos m⟩ * (u0.val : ℤ))
    (fun k => (U k ⟨0, NeZero.pos m⟩ : ZMod q) * u0) (fun _ => by
      push_cast
      simp) u'_lift g' f
    fun i => by
      rw [extLWERedBtilde_unif_eq q U a' u0 u' g' f i]
      congr 1
      simp only [Matrix.mulVec_add, Pi.add_apply, u'_lift]
      ring
  dsimp only [Function.comp_apply, extLWERedStep]
  rw [hbt, htx, ← ZLattice.map_add_discreteGaussian (gridLattice m q) s_p hs_p _ v_0,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact congrArg (fun f => Measure.map f _) (funext hout)

private noncomputable def latticeUCoordsEquiv {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsUnit U.det) :
    (ℤ × (Fin (m - 1) → ℤ)) ≃ ↥(gridLattice m q) :=
  let V := U⁻¹
  { toFun := fun p =>
      ⟨fracVecLin q (U *ᵥ finProdTailSplit m p), (ModulusSwitch.mem_gridLattice_iff _).mpr ⟨_, rfl⟩⟩
    invFun := fun y => (finProdTailSplit m).symm (V *ᵥ gridCoord q y.val)
    left_inv := fun p => by
      have hV := Matrix.nonsing_inv_mul U hU
      simp [V, gridCoord_fracVecLin, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    right_inv := fun y => by
      dsimp only
      have hUinv := Matrix.mul_nonsing_inv U hU
      rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec]
      exact Subtype.ext (fracVecLin_gridCoord_of_mem q y.property) }

private lemma latticeUCoordsEquiv_hint_and_mod {m : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (y0 : ℤ) (y' : Fin (m - 1) → ℤ) :
    let e := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    extHint q z (e (y0, y')).val = c0 * y0 ∧
      gridMod q (e (y0, y')).val =
        (U.map (Int.cast : ℤ → ZMod q)) *ᵥ
          finProdTailSplit m ((y0 : ZMod q), fun j => (y' j : ZMod q)) := by
  intro e c0
  refine ⟨?_, ?_⟩
  · change extHint q z (fracVecLin q (U *ᵥ finProdTailSplit m (y0, y'))) = c0 * y0
    simp only [extHint, gridCoord_fracVecLin, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ i : Fin m, U i j * finProdTailSplit m (y0, y') j * z i
        = ∑ j : Fin m, (∑ i : Fin m, U i j * z i) * finProdTailSplit m (y0, y') j :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = c0 * y0 + ∑ k : Fin (m - 1), (∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i) * y' k :=
          sum_mul_finProdTailSplit m (fun j => ∑ i : Fin m, U i j * z i) y0 y'
      _ = c0 * y0 := by
          have hz0 : ∑ k : Fin (m - 1),
              (∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i) * y' k = 0 :=
            Finset.sum_eq_zero fun k _ => by
              have hk' : ∑ i : Fin m, U i ⟨k.val + 1, by omega⟩ * z i = 0 := by
                simpa [dropFirstCol, mul_comm] using hU.right.left k
              rw [hk', zero_mul]
          rw [hz0, add_zero]
  · change gridMod q (fracVecLin q (U *ᵥ finProdTailSplit m (y0, y'))) = _
    rw [gridMod_fracVecLin]
    ext i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    by_cases hj : j = 0
    · subst hj; simp [finProdTailSplit]
    · simp [finProdTailSplit, hj]

private lemma extLWEUnifSample_singleton_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ t : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (ht : 0 < t) (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let a_vec : Fin m → Fin n → ZMod q := fun i => (ω.fst i).fst
    extLWEUnifSample n m q ht z {ω} =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure {a_vec} *
        ((q : ENNReal)⁻¹ ^ m *
          ∑' y0 : ℤ, if c0 * y0 = ω.snd then
            ∑' y' : Fin (m - 1) → ℤ,
              (ZLattice.discreteGaussian (gridLattice m q) t ht 0) (eL (y0, y')) else 0) := by
  intro eL c0 a_vec
  have _ : Countable ↥(gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  unfold extLWEUnifSample
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω),
    Measure.prod_apply ((measurable_of_countable _) (measurableSet_singleton ω))]
  have hslice (au : Fin m → (Fin n → ZMod q) × ZMod q) :
      ((ZLattice.discreteGaussian (gridLattice m q) t ht 0).toMeasure
        (Prod.mk au ⁻¹' ((fun p => (p.fst, extHint q z p.snd.val)) ⁻¹' {ω}))) =
        if au = ω.fst then ∑' y : ↥(gridLattice m q), if extHint q z y.val = ω.snd then
          (ZLattice.discreteGaussian (gridLattice m q) t ht 0) y else 0 else 0 := by
    by_cases hau : au = ω.fst
    · subst hau; simp only [↓reduceIte]
      rw [show Prod.mk ω.fst ⁻¹' ((fun p : (Fin m → (Fin n → ZMod q) × ZMod q) ×
            ↥(gridLattice m q) => (p.fst, extHint q z p.snd.val)) ⁻¹' {ω}) =
          (fun y : ↥(gridLattice m q) => extHint q z y.val) ⁻¹' {ω.snd} from by
          ext y; simp [Prod.ext_iff],
        PMF.toMeasure_apply _ ((measurable_of_countable _) (measurableSet_singleton ω.snd))]
      exact tsum_congr fun y => by by_cases hy : extHint q z y.val = ω.snd <;> simp [hy]
    · simp only [hau, ↓reduceIte]
      rw [show Prod.mk au ⁻¹' ((fun p : (Fin m → (Fin n → ZMod q) × ZMod q) ×
            ↥(gridLattice m q) => (p.fst, extHint q z p.snd.val)) ⁻¹' {ω}) = ∅ from
          Set.eq_empty_of_forall_notMem fun y h => hau (congrArg Prod.fst h), measure_empty]
  simp_rw [hslice]
  rw [lintegral_fintype]; simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hcard_ab :
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → (Fin n → ZMod q) × ZMod q)) ω.fst =
        (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure {a_vec} *
          (q : ENNReal)⁻¹ ^ m := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
    simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ENNReal.inv_pow, mul_pow]
    rw [ENNReal.mul_inv
          (Or.inl (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))))
        (Or.inl (ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)))),
      ENNReal.inv_pow, ENNReal.inv_pow, ENNReal.inv_pow]
  rw [hcard_ab, PMF.toMeasure_apply_singleton _ a_vec (measurableSet_singleton _),
    mul_comm _ (_ * _), mul_assoc]
  congr 2
  rw [← eL.tsum_eq, tsum_prod']
  refine tsum_congr fun y0 => ?_
  simp_rw [show ∀ y', (if extHint q z (eL (y0, y')).val = ω.snd then
      (ZLattice.discreteGaussian (gridLattice m q) t ht 0) (eL (y0, y')) else 0) =
      if c0 * y0 = ω.snd then
        (ZLattice.discreteGaussian (gridLattice m q) t ht 0) (eL (y0, y')) else 0 from
    fun y' => by rw [(latticeUCoordsEquiv_hint_and_mod q hU y0 y').1]]
  by_cases hy0 : c0 * y0 = ω.snd <;> simp [hy0]

private lemma unif_fiber_indicator_sum {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ s_p : ℝ} (hs_p : 0 < s_p) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsQualityBasis z ξ U) (u0 : ZMod q) (b_vec : Fin m → ZMod q) (h : ℤ)
    (c_ctr : EuclideanSpace ℝ (Fin m)) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let v_pair := (finProdTailSplit m).symm ((U.map (Int.cast : ℤ → ZMod q))⁻¹ *ᵥ b_vec)
    ∑' y : ↥(gridLattice m q),
        (if (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i) = b_vec ∧
            extHint q z y.val = h then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr) y else 0) =
      ∑' y0 : ℤ, if c0 * y0 = h ∧ u0 + (y0 : ZMod q) = v_pair.fst then
        ∑' k' : Fin (m - 1) → ℤ,
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr)
            (eL (y0, fun j => q * k' j + (v_pair.snd j).val))
        else 0 := by
  intro eL c0 v_pair
  have hb_iff (y0 : ℤ) (y' : Fin (m - 1) → ℤ) :
      ((fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q (eL (y0, y')).val i) = b_vec) ↔
        u0 + (y0 : ZMod q) = v_pair.fst ∧ (fun j => (y' j : ZMod q)) = v_pair.snd := by
    have hUcol : (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0) =
        (U.map (Int.cast : ℤ → ZMod q)) *ᵥ finProdTailSplit m (u0, 0) := by
      ext i
      simpa [Matrix.mulVec, dotProduct] using
        (sum_mul_finProdTailSplit m (fun j => (U i j : ZMod q)) u0 0).symm
    have hsum_fin : finProdTailSplit m (u0, 0) +
        finProdTailSplit m ((y0 : ZMod q), fun j => (y' j : ZMod q)) =
        finProdTailSplit m (u0 + (y0 : ZMod q), fun j => (y' j : ZMod q)) := by
      ext j; by_cases hj : j = 0 <;> simp [finProdTailSplit, hj]
    rw [show (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q (eL (y0, y')).val i) =
        (fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0) + gridMod q (eL (y0, y')).val from rfl,
      (latticeUCoordsEquiv_hint_and_mod q hU y0 y').2, hUcol, ← Matrix.mulVec_add, hsum_fin]
    change (zmodMatEquiv q U hU.left) (finProdTailSplit m (u0 + (y0 : ZMod q),
      fun j => (y' j : ZMod q))) = b_vec ↔ _
    rw [← Equiv.eq_symm_apply (zmodMatEquiv q U hU.left),
      ← Equiv.eq_symm_apply (finProdTailSplit m)]
    exact Prod.ext_iff
  rw [← eL.tsum_eq, tsum_prod']
  refine tsum_congr fun y0 => ?_
  refine Eq.trans (tsum_congr fun y' => if_congr (and_congr (hb_iff y0 y') (iff_of_eq (congrArg
    (· = h) (latticeUCoordsEquiv_hint_and_mod q hU y0 y').1))) rfl rfl) ?_
  by_cases hy0 : c0 * y0 = h ∧ u0 + (y0 : ZMod q) = v_pair.fst
  · have hy0' : (∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i) * y0 = h := hy0.1
    simp only [hy0, hy0', true_and, and_true, ↓reduceIte]
    let emb : (Fin (m - 1) → ℤ) → (Fin (m - 1) → ℤ) := fun k' j => q * k' j + (v_pair.snd j).val
    have hemb_inj : Function.Injective emb := fun k₁ k₂ hkeq => funext fun j =>
      mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (NeZero.ne q)) (by linarith [congrFun hkeq j])
    have hrange (y' : Fin (m - 1) → ℤ) :
        (fun j => (y' j : ZMod q)) = v_pair.snd ↔ y' ∈ Set.range emb := by
      refine ⟨fun hy' => ?_, fun ⟨k', hk'⟩ => hk' ▸ funext fun j => by simp [emb]⟩
      have hdvd (j : Fin (m - 1)) : (q : ℤ) ∣ (y' j - (v_pair.snd j).val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [congrFun hy' j]
      choose k' hk' using hdvd; exact ⟨k', funext fun j => by linarith [hk' j]⟩
    have hsupp : Function.support (fun w : Fin (m - 1) → ℤ =>
        if (fun j => (w j : ZMod q)) = v_pair.snd then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr) (eL (y0, w)) else 0) ⊆
        Set.range emb := fun y' hy' => (hrange y').mp (by
      rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy'; exact hy'.1)
    rw [← hemb_inj.tsum_eq hsupp]; exact tsum_congr fun k' => by simp [emb]
  · have h0 (y' : Fin (m - 1) → ℤ) :
        (if (u0 + (y0 : ZMod q) = v_pair.fst ∧ (fun j => (y' j : ZMod q)) = v_pair.snd) ∧
            c0 * y0 = h then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p c_ctr) (eL (y0, y')) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hbad => absurd ⟨hbad.2, hbad.1.1⟩ hy0
    rw [ite_eq_right_iff.mpr fun h => absurd h hy0, tsum_congr h0, tsum_zero]

private lemma extLWERedKernel_unif_fiber {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) (hm_coe : Measurable fun p :
      (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m))) =>
      (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure).map
        fun y => (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
          gridMod q y.val i), extHint q z y.val)) {ω}) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let a_vec : Fin m → Fin n → ZMod q := fun i => (ω.fst i).fst
    let b_vec : Fin m → ZMod q := fun i => (ω.fst i).snd
    let v' := ((finProdTailSplit m).symm ((U.map (Int.cast : ℤ → ZMod q))⁻¹ *ᵥ b_vec)).snd
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
    let ν_x : Measure (EuclideanSpace ℝ (Fin m)) := volume.withDensity fun x => ENNReal.ofReal
      (gaussianWeight (ξ * α) x / (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
    (∫⁻ y : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)),
      (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ y.snd.fst) +
          y.snd.snd)).toMeasure).map
        fun y_1 => (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * y.fst +
          gridMod q y_1.val i), extHint q z y_1.val)) {ω} ∂(μ_u0.prod (μ_ioc.prod ν_x))) =
      (q : ENNReal)⁻¹ * ∑' y0 : ℤ, if c0 * y0 = ω.snd then
        ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ, ∫⁻ x : EuclideanSpace ℝ (Fin m),
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ u') + x))
            (eL (y0, fun j => q * k' j + (v' j).val)) *
            ENNReal.ofReal (gaussianWeight (ξ * α) x /
              (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume ∂μ_ioc else 0 := by
  classical
  intro eL c0 a_vec b_vec v' μ_u0 μ_ioc ν_x
  have _ : Countable ↥(gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ : IsProbabilityMeasure ν_x :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  let v0 := ((finProdTailSplit m).symm ((U.map (Int.cast : ℤ → ZMod q))⁻¹ *ᵥ b_vec)).fst
  have hm_sl : Measurable fun y : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)) =>
      (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p (WithLp.toLp 2
        ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ y.snd.fst) + y.snd.snd)).toMeasure).map
        fun y_1 => (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * y.fst +
          gridMod q y_1.val i), extHint q z y_1.val)) {ω} := hm_coe.comp (measurable_prodMk_left)
  rw [lintegral_prod _ hm_sl.aemeasurable, lintegral_fintype]
  have hterm_u0 (u0 : ZMod q) :
      (∫⁻ p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m),
        ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.fst) + p.snd)).toMeasure.map
            fun y => (fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
              gridMod q y.val i), extHint q z y.val)) {ω} ∂(μ_ioc.prod ν_x)) * μ_u0 {u0} =
        (q : ENNReal)⁻¹ * ∫⁻ p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m),
          ∑' y0 : ℤ, if c0 * y0 = ω.snd ∧ u0 + (y0 : ZMod q) = v0 then ∑' k' : Fin (m - 1) → ℤ,
            (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
              (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.fst) + p.snd))
              (eL (y0, fun j => q * k' j + (v' j).val)) else 0 ∂(μ_ioc.prod ν_x) := by
    rw [show μ_u0 {u0} = (q : ENNReal)⁻¹ by
      simp [μ_u0, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card], mul_comm]
    refine congrArg ((q : ENNReal)⁻¹ * ·) (lintegral_congr fun p => ?_)
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω),
      PMF.toMeasure_apply _ ((measurable_of_countable _) (measurableSet_singleton ω))]
    simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
      show ∀ y : ↥(gridLattice m q), ((fun i => (a_vec i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 +
          gridMod q y.val i)) = ω.fst) ↔
          ((fun i => (U i ⟨0, NeZero.pos m⟩ : ZMod q) * u0 + gridMod q y.val i) = b_vec) from
        fun _ => by simp [funext_iff, Prod.ext_iff, a_vec, b_vec]]
    exact unif_fiber_indicator_sum hs_p U hU u0 b_vec ω.snd _
  rw [Finset.sum_congr rfl fun u0 _ => hterm_u0 u0, ← Finset.mul_sum]; congr 1
  have hm_pt (y : ↥(gridLattice m q)) :
      Measurable fun p : (Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m) =>
        (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.fst) + p.snd)) y := by
    simpa only [Function.comp_def, Pi.add_apply, Matrix.mulVecLin_apply,
        PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
      using (Measure.measurable_coe (measurableSet_singleton y)).comp
        ((measurable_discreteGaussian_measure (gridLattice m q) s_p hs_p).comp
          (((PiLp.continuous_toLp 2 _).measurable.comp ((LinearMap.continuous_on_pi
            ((dropFirstCol U).map (Int.cast : ℤ → ℝ)).mulVecLin).measurable.comp
              measurable_fst)).add measurable_snd))
  let w : EuclideanSpace ℝ (Fin m) → ENNReal := fun x => ENNReal.ofReal
    (gaussianWeight (ξ * α) x / (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  have hm_w : Measurable w :=
    ENNReal.measurable_ofReal.comp ((continuous_gaussianWeight _).measurable.div_const _)
  have _ : SFinite (volume.withDensity w) := (inferInstance : SFinite ν_x)
  convert sum_lintegral_prod_withDensity_collapse μ_ioc w hm_w (fun y0 => c0 * y0 = ω.snd) v0
    (Int.cast (R := ZMod q)) (fun p y => (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
      (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.fst) + p.snd)) y)
    (fun y0 (k' : Fin (m - 1) → ℤ) => eL (y0, fun j => q * k' j + (v' j).val)) hm_pt using 1

private lemma extLWERedKernel_unif_singleton_eq {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    let eL := latticeUCoordsEquiv q U hU.left
    let c0 : ℤ := ∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i
    let a_vec : Fin m → Fin n → ZMod q := fun i => (ω.fst i).fst
    let b_vec : Fin m → ZMod q := fun i => (ω.fst i).snd
    let v' := ((finProdTailSplit m).symm ((U.map (Int.cast : ℤ → ZMod q))⁻¹ *ᵥ b_vec)).snd
    ((extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)) {ω} =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure {a_vec} *
        ((q : ENNReal)⁻¹ * ∑' y0 : ℤ, if c0 * y0 = ω.snd then
          ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
            ∫⁻ x : EuclideanSpace ℝ (Fin m),
              (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
                (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ u') + x))
                (eL (y0, fun j => q * k' j + (v' j).val)) *
                ENNReal.ofReal (gaussianWeight (ξ * α) x /
                  (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume
            ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1))
          else 0) := by
  classical
  intro eL c0 a_vec b_vec v'
  let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
  let μ_ioc := Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)
  let ν_x : Measure (EuclideanSpace ℝ (Fin m)) := volume.withDensity fun x => ENNReal.ofReal
    (gaussianWeight (ξ * α) x / (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  have _ := isProbabilityMeasure_restrict_Ioc_zero_one
  have _ : IsProbabilityMeasure μ_ioc := inferInstance
  have _ : IsProbabilityMeasure ν_x :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  rw [extLWERedKernel_comp_firstErrorlessUnifVec hξ hα hs_p U hU,
    Measure.bind_apply (measurableSet_singleton ω)
      (measurable_unif_red_kernel z U hs_p).aemeasurable]
  have hm_coe : Measurable fun p : (Fin m → Fin n → ZMod q) × (ZMod q × ((Fin (m - 1) → ℝ) ×
      EuclideanSpace ℝ (Fin m))) =>
      (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.snd.snd.fst) +
          p.snd.snd.snd)).toMeasure).map
        fun y => (fun i => (p.fst i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * p.snd.fst +
          gridMod q y.val i), extHint q z y.val)) {ω} :=
    (Measure.measurable_coe (measurableSet_singleton ω)).comp (measurable_unif_red_kernel z U hs_p)
  rw [lintegral_prod _ hm_coe.aemeasurable, lintegral_fintype]
  have hslice (a : Fin m → Fin n → ZMod q) :
      (∫⁻ y : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m)),
        (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ y.snd.fst) +
            y.snd.snd)).toMeasure).map
          fun y_1 => (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * y.fst +
            gridMod q y_1.val i), extHint q z y_1.val)) {ω} ∂(μ_u0.prod (μ_ioc.prod ν_x))) =
        if a = a_vec then
          (q : ENNReal)⁻¹ * ∑' y0 : ℤ, if c0 * y0 = ω.snd then
            ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ, ∫⁻ x : EuclideanSpace ℝ (Fin m),
              (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
                (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ u') + x))
                (eL (y0, fun j => q * k' j + (v' j).val)) *
                ENNReal.ofReal (gaussianWeight (ξ * α) x /
                  (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume ∂μ_ioc else 0
        else 0 := by
    by_cases ha : a = a_vec
    · subst ha; simpa only [↓reduceIte] using extLWERedKernel_unif_fiber hξ hα hs_p U hU ω hm_coe
    · simp only [ha, ↓reduceIte]
      have h0 (y : ZMod q × ((Fin (m - 1) → ℝ) × EuclideanSpace ℝ (Fin m))) :
          (((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ y.snd.fst) +
              y.snd.snd)).toMeasure).map
            fun y_1 => (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) * y.fst +
              gridMod q y_1.val i), extHint q z y_1.val)) {ω} = 0 := by
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω),
          show ((fun y_1 : ↥(gridLattice m q) => (fun i => (a i, (U i ⟨0, NeZero.pos m⟩ : ZMod q) *
              y.fst + gridMod q y_1.val i), extHint q z y_1.val)) ⁻¹' {ω}) = ∅ from
            Set.eq_empty_of_forall_notMem fun y_1 heq => ha (funext fun i =>
              congrArg Prod.fst (congrFun (congrArg Prod.fst heq) i)), measure_empty]
      simp only [h0, lintegral_zero]
  rw [Finset.sum_congr rfl fun a _ => congrArg (· * μ_a {a}) (hslice a)]
  simp_rw [ite_mul, zero_mul]; rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; rw [mul_comm]

private lemma unif_red_tiling_eq {m q : ℕ} [NeZero q] [NeZero m]
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsUnit U.det) {t c_p : ℝ} (hc_p : 0 ≤ c_p)
    (v' : Fin (m - 1) → ZMod q) (y0 : ℤ) :
    let eL := latticeUCoordsEquiv q U hU
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
    (∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (c_p * gaussianWeight t ((eL (y0, fun j => q * k' j + (v' j).val)).val -
        WithLp.toLp 2 (U' *ᵥ u')))
      ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1))) =
      ENNReal.ofReal c_p * ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
        (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
  intro eL U' col0
  let H : (Fin (m - 1) → ℤ) → (Fin (m - 1) → ℝ) → ENNReal := fun k' u' =>
    ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2
      ((y0 / (q : ℝ)) • col0 + U' *ᵥ fun j => (k' j : ℝ) + (v' j).val / q - u' j)))
  have heq (u' : Fin (m - 1) → ℝ) (k' : Fin (m - 1) → ℤ) :
      ENNReal.ofReal (c_p * gaussianWeight t ((eL (y0, fun j => q * k' j + (v' j).val)).val -
        WithLp.toLp 2 (U' *ᵥ u'))) = ENNReal.ofReal c_p * H k' u' := by
    rw [← ENNReal.ofReal_mul hc_p]; congr 2; congr 1; ext i
    change (q : ℝ)⁻¹ * ((∑ j : Fin m,
      U i j * finProdTailSplit m (y0, fun j => q * k' j + (v' j).val) j : ℤ) : ℝ) -
      ∑ j : Fin (m - 1), U' i j * u' j = _
    rw [sum_mul_finProdTailSplit m (fun j => U i j) y0 _]; push_cast
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    simp only [col0, U', Matrix.map_apply, dropFirstCol, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by field_simp
  simp_rw [heq]; simp_rw [ENNReal.tsum_mul_left]
  have hmG : Measurable fun w' : Fin (m - 1) → ℝ =>
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) :=
    ENNReal.measurable_ofReal.comp ((continuous_gaussianWeight t).measurable.comp
      ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_const.add
        (LinearMap.continuous_on_pi U'.mulVecLin).measurable)))
  rw [lintegral_const_mul _ (Measurable.tsum fun k' => show Measurable (H k') from hmG.comp
    (measurable_pi_iff.mpr fun j => measurable_const.sub (measurable_pi_apply j)))]
  exact congrArg (ENNReal.ofReal c_p * ·)
    (Cslib.ForMathlib.MeasureTheory.torus_tiling_pi _ hmG fun j => ((v' j).val : ℝ) / q)

private lemma unif_red_const_le (m q : ℕ) [NeZero q] [NeZero m] {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    let L := gridLattice m q
    let c_p : ℝ := ZLattice.covolume L volume / (t ^ m * (1 + ε))
    ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ m *
        ENNReal.ofReal ((ZLattice.gaussianMass L t 0)⁻¹ * ((1 + ε) * (q : ℝ) ^ (m - 1))) ≤
      (q : ENNReal)⁻¹ * ENNReal.ofReal c_p := by
  intro L c_p
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hmass_t_pos := ZLattice.gaussianMass_pos L t ht 0
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [show (q : ENNReal)⁻¹ = ENNReal.ofReal (q : ℝ)⁻¹ from by
      rw [← ENNReal.ofReal_natCast q, ENNReal.ofReal_inv_of_pos hq_pos],
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hq_pos.le), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by positivity)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hq_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h12 : 1 - 2 * ε ≤ 1 / (1 + ε) ^ 2 := (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
    (by nlinarith [sq_nonneg ε, mul_nonneg hε.le (sq_nonneg ε)])
  have hmass_inv : (ZLattice.gaussianMass L t 0)⁻¹ ≤ ZLattice.covolume L volume / t ^ m := by
    rw [inv_eq_one_div, div_le_div_iff₀ hmass_t_pos (pow_pos ht m)]
    have h0 := mul_le_mul_of_nonneg_right (gridLattice_gaussianMass_zero_ge m q ht) hcov_pos.le
    rw [div_mul_cancel₀ _ hcov_pos.ne'] at h0; linarith
  have hqpow : (q : ℝ)⁻¹ ^ m = (q : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos m), pow_succ']
  calc (1 - 2 * ε) * (q : ℝ)⁻¹ ^ m *
        ((ZLattice.gaussianMass L t 0)⁻¹ * ((1 + ε) * (q : ℝ) ^ (m - 1)))
      ≤ (1 / (1 + ε) ^ 2) * (q : ℝ)⁻¹ ^ m *
          ((ZLattice.covolume L volume / t ^ m) * ((1 + ε) * (q : ℝ) ^ (m - 1))) := by gcongr
    _ = (q : ℝ)⁻¹ * c_p := by
        dsimp only [c_p]; rw [hqpow, inv_pow]
        field_simp [hq_pos.ne', ht.ne', (by linarith : (1 + ε) ≠ 0)]

private lemma unif_red_y0_le {m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    (v' : Fin (m - 1) → ZMod q) (y0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let L := gridLattice m q
    let eL := latticeUCoordsEquiv q U hU.left
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    ENNReal.ofReal (1 - 2 * ε) * ((q : ENNReal)⁻¹ ^ m *
        ∑' y' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian L t ht 0) (eL (y0, y'))) ≤
      (q : ENNReal)⁻¹ *
        ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
          ∫⁻ x : EuclideanSpace ℝ (Fin m),
            (ZLattice.discreteGaussian L s_p hs_p
              (WithLp.toLp 2 (U' *ᵥ u') + x))
              (eL (y0, fun j => q * k' j + (v' j).val)) *
              ENNReal.ofReal (gaussianWeight (ξ * α) x /
                (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume
          ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  intro t ht L eL U'
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have hmass_t_pos := ZLattice.gaussianMass_pos L t ht 0
  let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
  let c_p : ℝ := ZLattice.covolume L volume / (t ^ m * (1 + ε))
  have hc_p : 0 ≤ c_p := div_nonneg (ZLattice.covolume_pos L volume).le (by positivity)
  have hpeikert (u' : Fin (m - 1) → ℝ) (k' : Fin (m - 1) → ℤ) :
      ENNReal.ofReal (c_p * gaussianWeight t ((eL (y0, fun j => q * k' j + (v' j).val)).val -
          WithLp.toLp 2 (U' *ᵥ u'))) ≤
        ∫⁻ x : EuclideanSpace ℝ (Fin m),
          (ZLattice.discreteGaussian L s_p hs_p (WithLp.toLp 2 (U' *ᵥ u') + x))
            (eL (y0, fun j => q * k' j + (v' j).val)) *
            ENNReal.ofReal (gaussianWeight (ξ * α) x /
              (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ∂volume := by
    simpa only [finrank_euclideanSpace_fin] using
      peikert_sample_lower_bound_center L (mul_pos hξ hα) hs_p ht (Real.sq_sqrt (by positivity))
        hε hη_s (WithLp.toLp 2 (U' *ᵥ u')) (eL (y0, fun j => q * k' j + (v' j).val))
  have hsum_disc : (∑' y' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian L t ht 0) (eL (y0, y'))) =
      ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
        ∑' y' : Fin (m - 1) → ℤ, ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val) := by
    simp_rw [ZLattice.discreteGaussian_apply, sub_zero, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos hmass_t_pos,
      mul_comm _ (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹)]
    rw [ENNReal.tsum_mul_left]
  calc ENNReal.ofReal (1 - 2 * ε) * ((q : ENNReal)⁻¹ ^ m *
        ∑' y' : Fin (m - 1) → ℤ, (ZLattice.discreteGaussian L t ht 0) (eL (y0, y')))
      ≤ (ENNReal.ofReal (1 - 2 * ε) * (q : ENNReal)⁻¹ ^ m *
          ENNReal.ofReal ((ZLattice.gaussianMass L t 0)⁻¹ * ((1 + ε) * (q : ℝ) ^ (m - 1)))) *
          ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
          rw [hsum_disc]
          have hriem : ∑' y' : Fin (m - 1) → ℤ,
                ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val) ≤
              ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) * ∫⁻ w' : Fin (m - 1) → ℝ,
                ENNReal.ofReal (gaussianWeight t
                  (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume :=
            ellipsoid_riemann_sum_le hξ hα hs_p hε hη_α hU y0
          have h1 : ENNReal.ofReal (1 - 2 * ε) * ((q : ENNReal)⁻¹ ^ m *
                (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ * ∑' y' : Fin (m - 1) → ℤ,
                  ENNReal.ofReal (gaussianWeight t (eL (y0, y')).val))) ≤
              ENNReal.ofReal (1 - 2 * ε) * ((q : ENNReal)⁻¹ ^ m *
                (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹ *
                  (ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) * ∫⁻ w' : Fin (m - 1) → ℝ,
                    ENNReal.ofReal (gaussianWeight t
                      (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume))) := by
            gcongr
          refine h1.trans_eq ?_
          rw [← mul_assoc (ENNReal.ofReal (ZLattice.gaussianMass L t 0)⁻¹),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hmass_t_pos.le)]
          ac_rfl
    _ ≤ ((q : ENNReal)⁻¹ * ENNReal.ofReal c_p) * ∫⁻ w' : Fin (m - 1) → ℝ,
          ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w')))
            ∂volume := mul_le_mul_of_nonneg_right (unif_red_const_le m q ht hε hεhalf) zero_le
    _ ≤ _ := by
          rw [mul_assoc, ← unif_red_tiling_eq hU.left hc_p v' y0]
          exact mul_le_mul_of_nonneg_left
            (lintegral_mono fun u' => tsum_le_tsum fun k' => hpeikert u' k') zero_le

/-- Total-variation bound between the pushed-forward uniform `FirstErrorless` distribution under
`extLWERedKernel` and `extLWEUnifSample` ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 4.7 proof, pp. 15-16). -/
lemma tvDist_extLWERedKernel_unif_le {n m q : ℕ} [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    tvDist ((extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q))
      (extLWEUnifSample n m q ht z) ≤ 4 * ε := by
  intro t ht
  have _ : IsProbabilityMeasure
      ((extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)) :=
    isProbabilityMeasure_bind (measurable_extLWERedKernel q z ξ α U hs_p).aemeasurable
      (.of_forall fun _ => inferInstance)
  by_cases hεhalf : ε ≤ 1 / 2
  · have hle (ω : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
        ENNReal.ofReal (1 - 2 * ε) * extLWEUnifSample n m q ht z {ω} ≤
          ((extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)) {ω} := by
      let v' := ((finProdTailSplit m).symm
        ((U.map (Int.cast : ℤ → ZMod q))⁻¹ *ᵥ fun i => (ω.fst i).snd)).snd
      rw [extLWEUnifSample_singleton_eq hU ht ω,
        extLWERedKernel_unif_singleton_eq hξ hα hs_p U hU ω,
        ← mul_assoc, mul_comm (ENNReal.ofReal (1 - 2 * ε)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      simp only [← ENNReal.tsum_mul_left, mul_ite, mul_zero]
      refine tsum_le_tsum fun y0 => ?_
      by_cases hy0 : (∑ i : Fin m, U i ⟨0, NeZero.pos m⟩ * z i) * y0 = ω.snd
      · simp only [hy0, ↓reduceIte]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        exact unif_red_y0_le hξ hα hs_p hε hεhalf hη_s hη_α U hU v' y0
      · simp only [hy0, ↓reduceIte, le_refl]
    have hc : Cslib.Probability.CloseTo
        ((extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessUnifVec n m q)).toPMF
        (extLWEUnifSample n m q ht z).toPMF (ENNReal.ofReal (2 * ε)) :=
      Cslib.Probability.CloseTo.of_le_apply (by linarith : (0 : ℝ) ≤ 2 * ε) fun ω => by
        simpa only [Measure.toPMF_apply] using hle ω
    rw [Cslib.Probability.closeTo_ofReal_iff_tvDist_le (by linarith : (0 : ℝ) ≤ 2 * ε),
      Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at hc
    linarith
  · refine tvDist_le_add.trans ?_
    rw [probReal_univ, probReal_univ]
    linarith [not_le.mp hεhalf]

end

end Cslib.Crypto.LWE.ExtendedLWE
