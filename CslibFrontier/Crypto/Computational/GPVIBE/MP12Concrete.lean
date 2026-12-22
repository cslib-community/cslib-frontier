/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
public import CslibFrontier.Crypto.Computational.GPVIBE.Concrete
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.Uniform
import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete MP12 Trapdoor Instantiation for `GPVIBE`

Discharges the concrete MP12 trapdoor obligations (correctness, `hkey`, `hpre`, `hsyn`),
strict-PPT coordinatewise `gpvSampleZVec` composition, and concrete / finite-control /
`DecisionLWE` IND-ID-CPA bounds for `gpvMPTrapdoorIdeal` (`#13801`). The underlying `gpvMPFullBasis`
norm bounds live in `CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre`, and the 1-D
`ZLattice.intLatticeReal` smoothing-parameter bounds live in
`CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter`.

## Scope and limitations

* `gpvMPTrapdoorIdeal` is `noncomputable` (rejection-truncated ideal `SampleD` over
  `gpvMPFullBasis` quantized by a lookup table of size `N`, requiring exponential quantization
  precision `N κ ≥ 2 ^ κ * (2 * bound κ + 1) ^ m` in the asymptotic theorem); PPT realization of
  `trapGen` / `samplePre` remains tracked in `#6861`, `#1213`, and `#640`.
* Only the reduction's simulator preimage sampler `gpvSampleZVec` carries `IsPPTOn`.
* `gpvMPTrapdoorIdeal_correct` proves correctness for stateless `gpvIBE`, whereas the IND-ID-CPA
  bounds target `gpvIBEGame` (`IBESim.lean`), whose `gpvIBEHandler` memoizes `Extract(id)` in
  `kCache`; reconciliation and source-checked `CslibFrontierResults/` registration remain tracked in
  `#13801` item 3.
* Only bibliographic metadata was checked locally for `[MicciancioPeikert2012]` and
  `[GentryPeikertVaikuntanathan2008]`.
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open Cslib.Crypto.GPVSignature Cslib.Crypto.LWE.Trapdoor
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix Cslib.Probability.PMF

/-! ### 1. `gpvIntGaussian`, MP12 correctness, `hkey`, and `hpre` -/

section ConcreteTrapdoorObligations

/-- Coordinatewise i.i.d. centered discrete Gaussian on `Fin m → ℤ` of width `s`. -/
@[expose] noncomputable def gpvIntGaussian (m : ℕ) (s : ℝ) (hs : 0 < s) : PMF (Fin m → ℤ) :=
  PMF.piFin fun _ : Fin m => ZLattice.discreteGaussianInt s hs 0

theorem gpvIntGaussian_apply (m : ℕ) (s : ℝ) (hs : 0 < s) (e : Fin m → ℤ) :
    gpvIntGaussian m s hs e = ENNReal.ofReal (gaussianWeight s (gpvIntToEuclid e)) /
        ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m) := by
  have hZ1 := ZLattice.gaussianMass_pos ZLattice.intLatticeReal s hs 0
  rw [gpvIntGaussian, PMF.piFin_apply]
  simp_rw [ZLattice.discreteGaussianInt_apply, ← ENNReal.ofReal_div_of_pos hZ1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => div_nonneg (gaussianWeight_pos _ _).le hZ1.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos hZ1 m), Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 2
  simp only [gaussianWeight, EuclideanSpace.norm_sq_eq, gpvIntToEuclid, Real.norm_eq_abs, sq_abs,
    sub_zero, ← Real.exp_sum, Finset.mul_sum, Finset.sum_div]

private theorem mem_support_gpvIntGaussian {m : ℕ} {s : ℝ} {hs : 0 < s} (e : Fin m → ℤ) :
    e ∈ (gpvIntGaussian m s hs).support := by
  rw [PMF.mem_support_iff, gpvIntGaussian_apply, ne_eq, ENNReal.div_eq_zero_iff]
  rintro (h0 | htop)
  · exact (ENNReal.ofReal_pos.mpr (gaussianWeight_pos s _)).ne' h0
  · exact ENNReal.ofReal_ne_top htop

private noncomputable def gpvKernelFiberEquiv {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)}
    (ht : castVector w t ᵥ* A = u) :
    gpvKernelLattice A ≃ {v : Fin m → ℤ // castVector w v ᵥ* A = u} where
  toFun z := ⟨fun i => Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i, by
    obtain ⟨v, hv0, hv⟩ := (mem_gpvKernelLattice_iff A _).mp z.property
    rw [show castVector w (fun i => Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i) =
        castVector w v + castVector w t from funext fun i => by
      simp [castVector, show (z : EuclideanSpace ℝ (Fin m)) i = (v i : ℝ) from hv ▸ rfl,
        Int.floor_intCast], _root_.Matrix.add_vecMul, hv0, ht, zero_add]⟩
  invFun v := ⟨gpvIntToEuclid (v.val - t), (mem_gpvKernelLattice_iff A _).mpr ⟨v.val - t, by
    rw [show castVector w (v.val - t) = castVector w v.val - castVector w t from
      funext fun _ => Int.cast_sub _ _, _root_.Matrix.sub_vecMul, v.property, ht, sub_self], rfl⟩⟩
  left_inv z := Subtype.ext (PiLp.ext fun i => by
    obtain ⟨v, -, hv⟩ := (mem_gpvKernelLattice_iff A _).mp z.property
    change ((Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i - t i : ℤ) : ℝ) = _
    rw [add_sub_cancel_right, show (z : EuclideanSpace ℝ (Fin m)) i = (v i : ℝ) from hv ▸ rfl,
      Int.floor_intCast])
  right_inv v := Subtype.ext (funext fun i => by
    change Int.floor ((v.val i - t i : ℤ) : ℝ) + t i = v.val i
    rw [Int.floor_intCast, sub_add_cancel])

/-- Conditioning `gpvIntGaussian m s hs` on `castVector w e ᵥ* A = u` matches `gpvCosetGaussian`
whenever `castVector w t ᵥ* A = u`. -/
theorem gpvCondPre_gpvIntGaussian_eq_cosetGaussian {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (s : ℝ) (hs : 0 < s)
    {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)} (ht : castVector w t ᵥ* A = u) :
    gpvCondPre (gpvIntGaussian m s hs) A u = gpvCosetGaussian A s hs t := by
  have hZ1pow : 0 < ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m :=
    pow_pos (ZLattice.gaussianMass_pos ZLattice.intLatticeReal s hs 0) m
  have hu : u ∈ (gpvSyndromeDist (gpvIntGaussian m s hs) A).support := by
    rw [gpvSyndromeDist, gpvJointDist, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨t, mem_support_gpvIntGaussian t, ht⟩
  have hterm (z : gpvKernelLattice A) :
      gpvIntGaussian m s hs (gpvKernelFiberEquiv A ht z).val =
        ENNReal.ofReal (gaussianWeight s ((z : EuclideanSpace ℝ (Fin m)) - -gpvIntToEuclid t)) /
          ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m) := by
    rw [gpvIntGaussian_apply]
    refine congrArg (· / _) (congrArg ENNReal.ofReal (congrArg (gaussianWeight s) (PiLp.ext fun i =>
      ?_)))
    obtain ⟨v, -, hv⟩ := (mem_gpvKernelLattice_iff A _).mp z.property
    have hc : (z : EuclideanSpace ℝ (Fin m)) i = (v i : ℝ) := hv ▸ rfl
    change ((Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i : ℤ) : ℝ) = _
    rw [hc, Int.floor_intCast, Int.cast_add, ← hc, sub_neg_eq_add, PiLp.add_apply]
    rfl
  have hsyn : gpvSyndromeDist (gpvIntGaussian m s hs) A u =
      ENNReal.ofReal (ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t)) /
        ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m) := by
    rw [gpvSyndromeDist, gpvJointDist, PMF.map_comp, PMF.map_apply]
    trans ∑' v : {v : Fin m → ℤ // castVector w v ᵥ* A = u}, gpvIntGaussian m s hs v.val
    · refine (tsum_congr fun v => ?_).trans
        (tsum_subtype {v : Fin m → ℤ | castVector w v ᵥ* A = u} (gpvIntGaussian m s hs)).symm
      by_cases h : castVector w v ᵥ* A = u
      · simp [gpvSyndromeOf, h]
      · simp [gpvSyndromeOf, h, Ne.symm h]
    rw [← (gpvKernelFiberEquiv A ht).tsum_eq]
    refine (tsum_congr hterm).trans ?_
    simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos s _).le)
      (ZLattice.summable_gaussianWeight (gpvKernelLattice A) s hs _)]
    rfl
  refine Cslib.Probability.PMF.eq_of_le fun e => ?_
  rw [gpvCondPre, PMF.conditionalSnd_apply _ u hu]
  by_cases he : castVector w e ᵥ* A = u
  · have hj : gpvJointDist (gpvIntGaussian m s hs) A (u, e) = gpvIntGaussian m s hs e := by
      rw [gpvJointDist, PMF.map_apply]
      exact (tsum_eq_single e fun v hv => ite_eq_right fun h => hv (congrArg Prod.snd h).symm).trans
        (by simp [gpvSyndromeOf, he])
    change gpvJointDist _ _ _ / gpvSyndromeDist _ _ _ ≤ _
    rw [hj, gpvIntGaussian_apply, hsyn, gpvCosetGaussian_apply s hs t e (he.trans ht.symm)]
    have hm_pos := ZLattice.gaussianMass_pos (gpvKernelLattice A) s hs (-gpvIntToEuclid t)
    simp_rw [← ENNReal.ofReal_div_of_pos hZ1pow]
    rw [← ENNReal.ofReal_div_of_pos (div_pos hm_pos hZ1pow), ← ENNReal.ofReal_div_of_pos hm_pos]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp [hZ1pow.ne', hm_pos.ne']))
  · rw [show gpvJointDist (gpvIntGaussian m s hs) A (u, e) = 0 by
      rw [gpvJointDist, PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun v => ite_eq_right fun h =>
        he ((congrArg (gpvSyndromeOf A) (Prod.mk.inj h).2).trans (Prod.mk.inj h).1.symm),
      ENNReal.zero_div]
    exact bot_le

private theorem gaussianMass_gpvKernelLattice_div_le {n m w : ℕ}
    {A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) {s tw ε : ℝ} (hs : 0 < s) (hst : s < tw) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s / ‖gramSchmidt ℝ T.vecs i‖)
    (c : EuclideanSpace ℝ (Fin m)) :
    ZLattice.gaussianMass (gpvKernelLattice A) tw c /
        ZLattice.gaussianMass (gpvKernelLattice A) s c ≤ ((tw / s) * ((1 + ε) / (1 - ε))) ^ m := by
  by_cases hm : m = 0
  · subst hm
    have hmass (t : ℝ) : ZLattice.gaussianMass (gpvKernelLattice A) t c = 1 := by
      rw [ZLattice.gaussianMass, tsum_eq_single (0 : gpvKernelLattice A) fun z hz =>
          absurd (Subtype.ext (PiLp.ext fun i => i.elim0)) hz,
        show ((0 : gpvKernelLattice A) : EuclideanSpace ℝ (Fin 0)) - c = 0 from
          PiLp.ext fun i => i.elim0]
      simp [gaussianWeight]
    rw [hmass tw, hmass s, div_one, pow_zero]
  have hne : NeZero m := ⟨hm⟩
  have hdisc : DiscreteTopology ↥(Submodule.span ℤ (Set.range T.vecs)) :=
    T.span_eq.symm ▸ inferInstance
  have hproj : gramSchmidtProj T.vecs c = c := gramSchmidtProj_eq_self_of_mem_span
    ((T.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])) ▸ Submodule.mem_top)
  have h_s := Cslib.Algorithms.LatticeReduction.gaussianMass_proj_mem_Icc T.vecs T.linearIndependent
    s hs ε hε0 hε1 hη c
  have h_tw := Cslib.Algorithms.LatticeReduction.gaussianMass_proj_mem_Icc T.vecs
    T.linearIndependent tw (hs.trans hst) ε hε0 hε1
    (fun i => (hη i).trans (div_le_div_of_nonneg_right hst.le (norm_nonneg _))) c
  rw [T.span_eq, hproj] at h_s h_tw
  have hA_tw : (∏ i : Fin m, tw / ‖gramSchmidt ℝ T.vecs i‖) =
      (tw / s) ^ m * ∏ i : Fin m, s / ‖gramSchmidt ℝ T.vecs i‖ := by
    simp_rw [show ∀ i : Fin m, tw / ‖gramSchmidt ℝ T.vecs i‖ =
        (tw / s) * (s / ‖gramSchmidt ℝ T.vecs i‖) from fun i =>
      (div_mul_div_cancel₀ (a := tw) (c := ‖gramSchmidt ℝ T.vecs i‖) hs.ne').symm,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAs_pos : 0 < ∏ i : Fin m, s / ‖gramSchmidt ℝ T.vecs i‖ := Finset.prod_pos fun i _ =>
    div_pos hs (norm_pos_iff.mpr (gramSchmidt_ne_zero i T.linearIndependent))
  refine (div_le_div₀ (mul_nonneg (Finset.prod_nonneg fun i _ =>
      div_nonneg (hs.trans hst).le (norm_nonneg _)) (pow_nonneg (by linarith only [hε0]) m))
    h_tw.2 (mul_pos hAs_pos (pow_pos (sub_pos.mpr hε1) m)) h_s.1).trans_eq ?_
  rw [hA_tw, mul_pow]
  simp_rw [div_pow]
  field_simp [hAs_pos.ne', (sub_pos.mpr hε1).ne']

/-- Explicit `CloseTo` preimage-sampling error bound for `gpvMPTrapdoorIdeal`. -/
@[expose] noncomputable def gpvMPPreimageError (n mbar w bound N : ℕ) (s ε : ℝ) : ℝ≥0 :=
  Real.toNNReal (((2 * bound + 1 : ℕ) : ℝ) ^ (mbar + n * w) / (N : ℝ) +
    Real.exp (-3 * Real.pi * ((bound : ℝ) + 1) ^ 2 / (4 * s ^ 2)) *
      (2 * ((1 + ε) / (1 - ε))) ^ (mbar + n * w) +
    2 * (1 - ((1 - ε) / (1 + ε)) ^ (mbar + n * w)))

/-- MP12 trapdoor correctness instantiation (`gpvIBE_correct` on `gpvMPTrapdoorIdeal`). -/
theorem gpvMPTrapdoorIdeal_correct {n mbar w η_R bound N η : ℕ} (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (ID : Type) (H : ID → Fin n → ZMod (2 ^ w))
    (hw : 0 < w) (hbound : max 1 (n * w * η_R) ≤ bound)
    (hdec : 4 * ((mbar + n * w) * (bound * η) + η) < 2 ^ w) :
    (gpvIBE (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η H).Correct :=
  gpvIBE_correct (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) H hw
    (gpvMPTrapdoorIdeal_samplesShortPreimages n mbar w η_R bound N hN s hs hbound) hdec

/-- LHL public-key closeness `hkey` for `gpvMPTrapdoorIdeal`. -/
theorem gpvMPTrapdoorIdeal_hkey {n mbar w η_R bound N : ℕ} (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (hηR : 1 ≤ η_R) :
    CloseTo ((ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  let eMat : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ≃
      _root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)) :=
    { toFun := gpvMPToDualRegevMatrix
      invFun M j p := M ((finSumFinEquiv.symm.trans
        ((Equiv.refl (Fin mbar)).sumCongr finProdFinEquiv.symm)).symm p) j
      left_inv A := by
        ext j p
        simp only [gpvMPToDualRegevMatrix, Equiv.apply_symm_apply]
      right_inv M := by
        ext i j
        simp only [gpvMPToDualRegevMatrix, Equiv.symm_apply_apply] }
  have hunif :
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))).map
          gpvMPToDualRegevMatrix =
      PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))) := by
    rw [← PMF.map_id (PMF.uniformOfFintype _)]
    relabel_uniform eMat
  rw [show (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).map Prod.fst =
      ((ProbComp.eval (genTrap n mbar w η_R 1)).map Prod.fst).map gpvMPToDualRegevMatrix by
    simp only [gpvMPTrapdoorIdeal_trapGen, genTrap, untaggedMatrix, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def], ← hunif]
  exact (closeTo_genTrap_fst_uniform n mbar w hηR 1).map gpvMPToDualRegevMatrix

/-- Preimage closeness `hpre` for `gpvMPTrapdoorIdeal` relative to `gpvIntGaussian`, holding for
every syndrome `u : Fin n → ZMod (2 ^ w)` (no support guard required). -/
theorem gpvMPTrapdoorIdeal_hpre {n mbar w η_R bound N : ℕ} (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (hbound : max 1 (n * w * η_R) ≤ bound)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hsη : Real.sqrt (gpvMPBasisNormSqBound n mbar w η_R) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s) :
    ∀ keys ∈ (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).support,
      ∀ u : Fin n → ZMod (2 ^ w),
        CloseTo
          (ProbComp.eval ((gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).samplePre keys.2 u))
          (gpvCondPre (gpvIntGaussian (mbar + n * w) s hs) keys.1 u)
          (gpvMPPreimageError n mbar w bound N s ε) := by
  rintro ⟨A, ⟨Abar, R⟩⟩ hkeys u
  have hsup := (mem_support_gpvMPTrapdoorIdeal_trapGen_iff n mbar w η_R bound N hN s hs A
    ⟨Abar, R⟩).mp hkeys
  have hη := gpvMP_smoothingParameter_div_le Abar R hsup.1
    (mul_one (_ : _root_.Matrix _ _ _)) hsη
  have hclose := gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian n mbar w η_R bound N hN s hs
    hbound hkeys u ε hε0 hε1 hη
  dsimp only at hclose
  rw [← gpvCondPre_gpvIntGaussian_eq_cosetGaussian A s hs
    (hsup.2 ▸ gpvCastVector_mpInvertSyndrome_vecMul Abar R (mul_one _) u)] at hclose
  let T := gpvMPFullBasis Abar R (mul_one (1 : _root_.Matrix _ _ _))
  let t := gpvMPInvertSyndrome 1 R u
  have htail : (gpvSamplePreIdeal T s hs t).toOuterMeasure
      {e | ∀ i : Fin (mbar + n * w), (e i).natAbs ≤ bound}ᶜ ≤
      ENNReal.ofReal (Real.exp (-3 * Real.pi * ((bound : ℝ) + 1) ^ 2 / (4 * s ^ 2)) *
          (2 * ((1 + ε) / (1 - ε))) ^ (mbar + n * w)) +
        ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ (mbar + n * w)) :=
    (((gpvSamplePreIdeal T s hs t).toOuterMeasure.mono fun e he => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at he
      obtain ⟨i, hi⟩ := he
      have hc : (bound : ℝ) + 1 ≤ ‖(e i : ℝ)‖ := by
        rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hi
      exact hc.trans (PiLp.norm_apply_le (gpvIntToEuclid e) i)).trans
      (gpvSamplePreIdeal_tail_le T s hs (2 * s) (by linarith only [hs]) ε hε0 hε1 hη t
        ((bound : ℝ) + 1) (by positivity))).trans (add_le_add (ENNReal.ofReal_le_ofReal (by
      rw [show -Real.pi * (1 / s ^ 2 - 1 / (2 * s) ^ 2) * ((bound : ℝ) + 1) ^ 2 =
          -3 * Real.pi * ((bound : ℝ) + 1) ^ 2 / (4 * s ^ 2) by
        field_simp [hs.ne']
        ring]
      have hdiv := gaussianMass_gpvKernelLattice_div_le T (tw := 2 * s) hs (by linarith only [hs])
        hε0 hε1 hη (-gpvIntToEuclid t)
      rw [mul_div_cancel_right₀ 2 hs.ne'] at hdiv
      exact mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le)) le_rfl)
  have hsm_nn : 0 ≤ 1 - ((1 - ε) / (1 + ε)) ^ (mbar + n * w) := sub_nonneg.mpr <|
    pow_le_one₀ (div_nonneg (by linarith only [hε1]) (by linarith only [hε0]))
      ((div_le_one (by linarith only [hε0])).mpr (by linarith only [hε0]))
  refine hclose.mono ((add_le_add (add_le_add le_rfl htail) le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) hsm_nn,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hsm_nn]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end ConcreteTrapdoorObligations

/-! ### 2. `hsyn` for `gpvIntGaussian`, strict-PPT `sampleZ` composition, and advantage bounds -/

section SyndromeAndSecurity

private theorem uniform_vecMul_zero_le {n m w : ℕ} (d : Fin m → ZMod (2 ^ w)) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map (d ᵥ* ·) 0).toReal ≤
      (Fintype.card (Fin n → ZMod (2 ^ w)) : ℝ)⁻¹ + if ∀ i, 2 ∣ (d i).val then 1 else 0 := by
  by_cases h2 : ∀ i, 2 ∣ (d i).val
  · simp only [eq_true h2, ↓reduceIte]
    linarith only [PMF.toReal_apply_le_one
        ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map (d ᵥ* ·)) 0,
      show (0 : ℝ) ≤ (Fintype.card (Fin n → ZMod (2 ^ w)) : ℝ)⁻¹ by positivity]
  · simp only [eq_false h2, ↓reduceIte, add_zero]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp h2
    obtain ⟨u, hu⟩ : IsUnit (d i₀) := ZMod.natCast_zmod_val (d i₀) ▸
      ZMod.coe_unitOfCoprime (d i₀).val
        (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hi₀).symm.pow_right w) ▸ Units.isUnit _
    let f : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →+ (Fin n → ZMod (2 ^ w)) :=
      ⟨⟨(d ᵥ* ·), _root_.Matrix.vecMul_zero d⟩, fun A B => _root_.Matrix.vecMul_add A B d⟩
    rw [show (d ᵥ* ·) = f from rfl, PMF.uniformOfFintype_map_addHom f fun y =>
        ⟨fun i j => if i = i₀ then (u⁻¹ : (ZMod (2 ^ w))ˣ) * y j else 0, funext fun j => by
          simp [f, _root_.Matrix.vecMul, dotProduct, ← hu, ← mul_assoc]⟩,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem two_dvd_zmod_sub_iff_cast {w : ℕ} (hw : 0 < w) (a b : ZMod (2 ^ w)) :
    2 ∣ (a - b).val ↔ ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) a =
      ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) b := by
  have hcast (x : ZMod (2 ^ w)) :
      (x.val : ZMod 2) = ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) x := by
    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [← ZMod.natCast_eq_zero_iff, hcast, map_sub, sub_eq_zero]

private noncomputable def intLatticeRealBasis : Module.Basis Unit ℤ ↥ZLattice.intLatticeReal :=
  Module.Basis.ofEquivFun
    { toFun := fun v _ => ZLattice.intLatticeRealEquiv.symm v
      invFun := fun f => ZLattice.intLatticeRealEquiv (f ())
      left_inv := ZLattice.intLatticeRealEquiv.apply_symm_apply
      right_inv := fun f => funext fun u =>
        (Subsingleton.elim u ()).symm ▸ ZLattice.intLatticeRealEquiv.symm_apply_apply (f ())
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_zsmul _ _ _ }

private theorem collisionProbability_piFin_zmod2_le {m : ℕ} (s : ℝ) (hs : 0 < s) {ε_even : ℝ}
    (hε0 : 0 < ε_even) (hε1 : ε_even < 1)
    (hη : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s) :
    let μ₂ : PMF (ZMod 2) := (ZLattice.discreteGaussianInt s hs 0).map Int.cast
    PMF.collisionProbability (PMF.piFin fun _ : Fin m => μ₂) ≤
      ((1 / 2 : ℝ) * (1 + (ε_even / (1 - ε_even)) ^ 2)) ^ m := by
  intro μ₂
  have hclose := (ZLattice.closeTo_map_coefficientMod_discreteGaussian_uniform
    ZLattice.intLatticeReal intLatticeRealBasis 2 s hs 0 ε_even hε0 hε1
    (by simpa only [Nat.cast_ofNat] using hη)).map (Equiv.funUnique Unit (ZMod 2))
  rw [PMF.map_comp, PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit (ZMod 2))] at hclose
  have hμ₂ : (ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0).map
      (Equiv.funUnique Unit (ZMod 2) ∘
        ZLattice.coefficientMod ZLattice.intLatticeReal intLatticeRealBasis 2) = μ₂ := by
    dsimp only [μ₂]
    rw [ZLattice.discreteGaussianInt_eq_map, PMF.map_comp]
    rfl
  rw [hμ₂] at hclose
  have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : (μ₂ 0).toReal + (μ₂ 1).toReal = 1 := by
    simpa [hz2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] using PMF.sum_toReal μ₂
  have hpt (x : ZMod 2) : (μ₂ x).toReal ≤ 1 / 2 + ε_even / (2 * (1 - ε_even)) := by
    have hx := hclose {x}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ZMod.card] at hx
    ennreal_to_real at hx
    linarith only [hx]
  have hstep : (μ₂ 0).toReal ^ 2 + (μ₂ 1).toReal ^ 2 ≤
      (1 / 2 : ℝ) * (1 + (ε_even / (1 - ε_even)) ^ 2) := by
    have hsq : ((μ₂ 0).toReal - 1 / 2) ^ 2 ≤ (ε_even / (2 * (1 - ε_even))) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (div_nonneg hε0.le (mul_nonneg (by norm_num) (sub_nonneg.mpr hε1.le)))]
        exact abs_sub_le_iff.mpr ⟨by linarith only [hpt 0], by linarith only [hpt 1, hsum]⟩)
    have hid : (μ₂ 0).toReal ^ 2 + (μ₂ 1).toReal ^ 2 = 1 / 2 + 2 * ((μ₂ 0).toReal - 1 / 2) ^ 2 := by
      nlinarith only [hsum]
    rw [hid]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) _).trans_eq
      (by field_simp [(sub_pos.mpr hε1).ne'])
  rw [PMF.collisionProbability_eq_sum]
  simp_rw [PMF.piFin_apply, ENNReal.toReal_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : ZMod 2) => (μ₂ a).toReal ^ 2),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hz2, Finset.sum_pair (by decide)]
  exact pow_le_pow_left₀ (by positivity) hstep m

/-- Explicit `L₂`-to-`L₁` syndrome-uniformity closeness bound `hsyn` for `gpvIntGaussian`. -/
@[expose] noncomputable def gpvMPSyndromeError (n mbar w : ℕ) (ε_even : ℝ) : ℝ≥0 :=
  Real.toNNReal ((1 / 2 : ℝ) *
    Real.sqrt ((1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ (mbar + n * w)))

/-- Leftover-hash syndrome uniformity `hsyn` for `gpvIntGaussian (mbar + n * w) s hs`
(holds for all `w : ℕ`, including `w = 0`). -/
theorem gpvIntGaussian_hsyn {n mbar w : ℕ}
    (s : ℝ) (hs : 0 < s) {ε_even : ℝ} (hε0 : 0 < ε_even) (hε1 : ε_even < 1)
    (hη : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)))).bind
        fun A => (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)))).bind
        fun A => (gpvSyndromeDist (gpvIntGaussian (mbar + n * w) s hs) A).map (A, ·))
      (gpvMPSyndromeError n mbar w ε_even) := by
  classical
  let m := mbar + n * w
  let Mat := _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))
  let Syn := Fin n → ZMod (2 ^ w)
  let seed := PMF.uniformOfFintype Mat
  let P := (gpvIntGaussian m s hs).map (castVector w)
  rw [show (seed.bind fun A => (gpvSyndromeDist (gpvIntGaussian m s hs) A).map (A, ·)) =
      seededHash seed P (fun A x => x ᵥ* A) by
    simp only [seededHash, gpvSyndromeDist, gpvJointDist, P, PMF.map_comp]
    rfl]
  by_cases hw : w = 0
  · subst hw
    have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    rw [seededHash_eq_uniform_of_subsingleton]
    exact (CloseTo.refl _).mono bot_le
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  let μ₂ : PMF (ZMod 2) := (ZLattice.discreteGaussianInt s hs 0).map Int.cast
  let cast₂ := ZMod.castHom (dvd_pow_self 2 hwpos.ne') (ZMod 2)
  have hmap2 : P.map (fun x i => cast₂ (x i)) = PMF.piFin fun _ : Fin m => μ₂ :=
    (PMF.map_comp _ _ _).trans <|
      (PMF.piFin_map (fun _ : Fin m => ZLattice.discreteGaussianInt s hs 0)
        (fun _ z => cast₂ (Int.cast z))).symm.trans <|
      congrArg PMF.piFin (funext fun _ => congrArg (PMF.map · _) (funext (map_intCast cast₂)))
  have havg_cp : ∑ A : Mat, (seed A).toReal * PMF.collisionProbability (P.map (· ᵥ* A)) ≤
      (Fintype.card Syn : ℝ)⁻¹ + PMF.collisionProbability (PMF.piFin fun _ : Fin m => μ₂) := by
    rw [sum_mul_collisionProbability_map seed P (fun A x => x ᵥ* A)]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ((le_of_eq <| (Finset.sum_congr rfl fun A _ => by
          simp [_root_.Matrix.sub_vecMul, eq_comm (a := (0 : Syn)), sub_eq_zero]).trans
        (PMF.map_apply_toReal seed ((x - y) ᵥ* ·) 0).symm).trans
        (uniform_vecMul_zero_le (x - y))) (by positivity)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal P, Syn, ZMod.card]
    · rw [← hmap2, PMF.collisionProbability_map]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hiff : (∀ i, 2 ∣ ((x - y) i).val) ↔ (fun i => cast₂ (x i)) = fun i => cast₂ (y i) :=
        ⟨fun h => funext fun i => (two_dvd_zmod_sub_iff_cast hwpos (x i) (y i)).mp (h i),
         fun h i => (two_dvd_zmod_sub_iff_cast hwpos (x i) (y i)).mpr (congrFun h i)⟩
      by_cases h : ∀ i, 2 ∣ ((x - y) i).val
      · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte, mul_one]
      · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte, mul_zero]
  have hsq : (2 * dist (seed.bind fun A => (PMF.uniformOfFintype Syn).map (A, ·))
      (seededHash seed P (fun A x => x ᵥ* A))) ^ 2 ≤
      (1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ m := by
    rw [dist_comm, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    calc 4 * dist (seededHash seed P (fun A x => x ᵥ* A))
            (seed.bind fun A => (PMF.uniformOfFintype Syn).map (A, ·)) ^ 2
        ≤ Fintype.card Syn * ((Fintype.card Syn : ℝ)⁻¹ +
            PMF.collisionProbability (PMF.piFin fun _ : Fin m => μ₂)) - 1 :=
          (four_mul_dist_seededHash_uniform_sq_le seed P (fun A x => x ᵥ* A)).trans (by gcongr)
      _ ≤ (2 ^ w : ℝ) ^ n * ((1 / 2 : ℝ) * (1 + (ε_even / (1 - ε_even)) ^ 2)) ^ m := by
          have hc : (Fintype.card Syn : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          rw [mul_add, mul_inv_cancel₀ hc, add_sub_cancel_left]
          simpa [Syn, ZMod.card] using mul_le_mul_of_nonneg_left
            (collisionProbability_piFin_zmod2_le s hs hε0 hε1 hη) (by positivity)
      _ = (1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ m := by
          rw [mul_pow, show m = mbar + n * w from rfl, pow_add, pow_mul,
            mul_comm ((1 / 2 : ℝ) ^ mbar), ← mul_assoc, ← mul_assoc,
            show (2 ^ w : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ w = 1 by
              rw [← pow_mul, ← pow_mul, mul_comm n w, ← mul_pow]
              norm_num, one_mul]
  exact closeTo_of_dist_le (ε := gpvMPSyndromeError n mbar w ε_even) (by
    rw [gpvMPSyndromeError, Real.coe_toNNReal _ (by positivity)]
    linarith only [Real.le_sqrt_of_sq_le hsq])

/-- Concrete MP12 fixed-parameter security bound instantiating `gpvIBE_advantage_le_concreteError`
on `gpvMPTrapdoorIdeal`.

Scope and limitations (`#13801`, `#6861`, `#1213`, `#640`):
* `gpvMPTrapdoorIdeal` is `noncomputable` (rejection-truncated ideal `SampleD` quantized over a
  lookup table of size `N`), and `gpvIBELWEProb` on the right-hand side is noncomputable without an
  `IsPPT` distinguisher certificate (PPT reduction lives in
  `gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin` and
  `gpvMPTrapdoorIdeal_negligible_of_decisionLWE`).
* `gpvIBEGame` answers `Extract(id)` queries through `gpvIBEHandler`, which memoizes keys in
  `kCache`, whereas `gpvMPTrapdoorIdeal_correct` certifies stateless `gpvIBE.keyGen`; reconciliation
  and `CslibFrontierResults/` registration remain tracked in `#13801` item 3. -/
theorem gpvMPTrapdoorIdeal_advantage_le_concreteError {n mbar w η_R bound N η q₁ q₂ : ℕ}
    (hN : 0 < N) (s : ℝ) (hs : 0 < s) (hηR : 1 ≤ η_R)
    (hbound : max 1 (n * w * η_R) ≤ bound) {ε ε_even : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεe0 : 0 < ε_even) (hεe1 : ε_even < 1) (hsη : Real.sqrt (gpvMPBasisNormSqBound n mbar w η_R) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (hη2 : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s)
    {ID : Type} [DecidableEq ID] (adv : GPVIBEAdversary n (mbar + n * w) w ID)
    (hq : adv.QueryBounded q₁ q₂) :
    Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η adv false)
        (gpvIBEGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η adv true) ≤
      gpvIBEConcreteError q₁ q₂ (lhlBound n mbar w) (gpvMPPreimageError n mbar w bound N s ε)
        (gpvMPSyndromeError n mbar w ε_even)
        (gpvIBELWEProb η q₁ (gpvIntGaussian (mbar + n * w) s hs) adv) :=
  gpvIBE_advantage_le_concreteError _ (gpvIntGaussian (mbar + n * w) s hs) adv hq
    (gpvMPTrapdoorIdeal_hkey hN s hs hηR)
    (fun keys hkeys u _ => gpvMPTrapdoorIdeal_hpre hN s hs hbound hε0 hε1 hsη keys hkeys u)
    (gpvIntGaussian_hsyn s hs hεe0 hεe1 hη2)

/-- Strict-PPT 1-D discrete-Gaussian coordinatewise sampler `D_prog` realizing `gpvIntGaussian`. -/
@[expose] noncomputable def gpvSampleZVec (m : ℕ) (inp : SampleZInput) : ProbComp (List ℤ) :=
  OracleComp.replicate m (sampleZ inp)

/-- Coordinatewise `CloseTo` error of `sampleZ inp` against `discreteGaussianInt`. -/
@[expose] noncomputable def gpvSampleZCoordError (inp : SampleZInput) (ε : ℝ) : ℝ≥0 :=
  Real.toNNReal ((1 - 1 / (16 * (2 * (inp.tail : ℝ) + 6))) ^ inp.maxTrials +
    (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec +
    (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)))

/-- Uniform strict-PPT certificate for `gpvSampleZVec`. -/
theorem isPPTOn_gpvSampleZVec {m : ℕ → ℕ} {inp : ℕ → SampleZInput}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc) :
    IsPPTOn encUnary (encList encIntBin) (fun κ => gpvSampleZVec (m κ) (inp κ)) :=
  (isPPTOn_sampleZ.preprocess hinp).replicate hm

/-- Vector `CloseTo` guarantee pairing `gpvIntGaussian` with `gpvSampleZVec`. -/
theorem gpvIntGaussian_closeTo_gpvSampleZVec (m : ℕ) (inp : SampleZInput) (hcenter : inp.center = 0)
    (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ Real.sqrt (inp.sSq : ℝ))
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo
      (gpvIntGaussian m (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)))
      ((ProbComp.eval (gpvSampleZVec m inp)).map (gpvVecOfList m))
      ((m : ℝ≥0) * gpvSampleZCoordError inp ε) := by
  have hcoord := (closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le inp hsSq hs1 ht
    hε hε_le hη hprec).symm
  rw [hcenter, Rat.cast_zero] at hcoord
  have hvec : (ProbComp.eval (gpvSampleZVec m inp)).map (gpvVecOfList m) =
      PMF.piFin fun _ : Fin m => ProbComp.eval (sampleZ inp) := by
    rw [gpvSampleZVec, ProbComp.eval_replicate_iid, ← PMF.piFin_const, PMF.map_comp]
    exact (congrArg (PMF.map · _) (show gpvVecOfList m ∘ List.ofFn = id from funext fun f =>
      funext fun i => by simp [gpvVecOfList, List.getD_eq_getElem?_getD])).trans (PMF.map_id _)
  have hcoord_nn : 0 ≤ (1 - 1 / (16 * (2 * (inp.tail : ℝ) + 6))) ^ inp.maxTrials +
      (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec +
      (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) :=
    add_nonneg (add_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) inp.tail]))) _) (by positivity))
      (mul_nonneg (div_nonneg (by linarith only [hε]) (by linarith only [hε_le])) (by positivity))
  rw [hvec, gpvIntGaussian, gpvSampleZCoordError, ENNReal.coe_natCast]
  refine (CloseTo.piFin fun _ => hcoord).mono (le_of_eq ?_)
  rw [ENNReal.ofReal_eq_coe_nnreal hcoord_nn, Real.toNNReal_of_nonneg hcoord_nn]

/-- Finite-control word-level IND-ID-CPA advantage bound on `gpvMPTrapdoorIdeal` and strict-PPT
`gpvSampleZVec`.

Scope and limitations (`#13801`, `#6861`, `#1213`, `#640`):
* Only the reduction's simulator preimage sampler `gpvSampleZVec` and the constructed LWE
  distinguisher carry `IsPPTOn` / `IsPPT` certificates; `gpvMPTrapdoorIdeal` itself remains
  `noncomputable` (rejection-truncated ideal `SampleD` quantized by a table of size `N`).
* `gpvIBEGame` serves `Extract(id)` queries through `gpvIBEHandler` (which memoizes keys in
  `kCache`), whereas `gpvMPTrapdoorIdeal_correct` certifies stateless `gpvIBE.keyGen`;
  reconciliation and `CslibFrontierResults/` registration remain tracked in `#13801` item 3. -/
theorem gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin {n mbar w η η_R bound N q₁ q₂ : ℕ → ℕ}
    (hN : ∀ κ, 0 < N κ) {inp : ℕ → SampleZInput} (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc)
    (hηR : ∀ κ, 1 ≤ η_R κ) (hbound : ∀ κ, max 1 (n κ * w κ * η_R κ) ≤ bound κ)
    (hcenter : ∀ κ, (inp κ).center = 0) (hsSq : ∀ κ, 0 < (inp κ).sSq)
    (ht : ∀ κ, 1 ≤ (inp κ).tail)
    (hprec : ∀ κ, 8 * (2 * (inp κ).tail + 6) ≤ 2 ^ (inp κ).prec) {ε ε_even ε_z : ℕ → ℝ}
    (hε0 : ∀ κ, 0 < ε κ) (hε1 : ∀ κ, ε κ < 1) (hεe0 : ∀ κ, 0 < ε_even κ)
    (hεe1 : ∀ κ, ε_even κ < 1) (hεz0 : ∀ κ, 0 < ε_z κ) (hεz_le : ∀ κ, ε_z κ ≤ 1 / 2)
    (hsη : ∀ κ, Real.sqrt (gpvMPBasisNormSqBound (n κ) (mbar κ) (w κ) (η_R κ)) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal (ε κ) ≤ Real.sqrt ((inp κ).sSq : ℝ))
    (hη2 : ∀ κ, 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal (ε_even κ) ≤
      Real.sqrt ((inp κ).sSq : ℝ))
    (hηz : ∀ κ, ZLattice.smoothingParameter ZLattice.intLatticeReal (ε_z κ) ≤
      Real.sqrt ((inp κ).sSq : ℝ))
    (adv : GPVWordAdversaryFamily) (hadv : adv.IsPPT)
    (hqb : ∀ κ, (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
      (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
      (adv.atParam κ)).QueryBounded (q₁ κ) (q₂ κ))
    {εLWE : ℕ → ControlTime.ControlProfile → NNReal}
    (hLWE : Game.IndistinguishableWithin (fun DLWE κ => LWE.realGame
        (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ => LWE.noiseLaw (w κ) (η κ)) (DLWE κ))
      (fun DLWE κ => LWE.randomGame (DLWE κ))
      (LWE.WithinLWEControl n (fun κ => mbar κ + n κ * w κ + 1) w) εLWE) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧ ∀ κ,
      Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ)
            (N κ) (hN κ) (Real.sqrt ((inp κ).sSq : ℝ))
            (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
          (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
            (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
            (adv.atParam κ)) false)
        (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ) (N κ) (hN κ)
            (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
          (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
            (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
            (adv.atParam κ)) true) ≤
        2 * lhlBound (n κ) (mbar κ) (w κ) + 2 * ↑(q₁ κ + q₂ κ) * gpvMPPreimageError (n κ) (mbar κ)
          (w κ) (bound κ) (N κ) (Real.sqrt ((inp κ).sSq : ℝ)) (ε κ) +
          2 * ↑(2 * q₁ κ + q₂ κ + 2) * gpvMPSyndromeError (n κ) (mbar κ) (w κ) (ε_even κ) +
          4 * ↑(q₁ κ + 1) * ↑(q₁ κ + q₂ κ) *
            (↑(mbar κ + n κ * w κ) * gpvSampleZCoordError (inp κ) (ε_z κ)) +
          4 * ↑(q₁ κ + 2) * εLWE κ B :=
  gpvIBE_advantage_le_of_lweControlWithin _ _ _ adv hn (by fun_prop) hw hq₁
    (isPPTOn_gpvSampleZVec (by fun_prop) hinp) hadv hqb
    (fun κ => gpvMPTrapdoorIdeal_hkey (hN κ) _ _ (hηR κ))
    (fun κ keys hkeys u _ =>
      gpvMPTrapdoorIdeal_hpre (hN κ) _ _ (hbound κ) (hε0 κ) (hε1 κ) (hsη κ) keys hkeys u)
    (fun κ => gpvIntGaussian_hsyn _ _ (hεe0 κ) (hεe1 κ) (hη2 κ))
    (fun κ => gpvIntGaussian_closeTo_gpvSampleZVec (mbar κ + n κ * w κ) (inp κ)
      (hcenter κ) (hsSq κ)
      (by
        have hhalf := ForMathlib.ZLattice.half_le_smoothingParameter_intLatticeReal
          (hεe0 κ) (hεe1 κ).le
        linarith only [hhalf, hη2 κ])
      (ht κ) (hεz0 κ) (hεz_le κ) (hηz κ) (hprec κ)) hLWE

private theorem exp_le_eight_inv_pow (k : ℕ) {x : ℝ} (hx : x ≤ (k : ℝ) * (-3 * Real.pi / 4)) :
    Real.exp x ≤ (1 / 8 : ℝ) ^ k := by
  have h8 : (8 : ℝ) < Real.exp (3 * Real.pi / 4) := by
    rw [← Real.log_lt_iff_lt_exp (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    cast_linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hbase : Real.exp (-3 * Real.pi / 4) ≤ 1 / 8 := by
    rw [show -3 * Real.pi / 4 = -(3 * Real.pi / 4) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [h8])
  exact ((Real.exp_le_exp.mpr hx).trans_eq (Real.exp_natCast_mul _ _)).trans
    (pow_le_pow_left₀ (Real.exp_pos _).le hbase k)

private theorem smoothingParameter_intLatticeReal_sixteenth_le_three_halves :
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 3 / 2 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hexp5 : (34 : ℝ) < Real.exp (27 * Real.pi / 16) := by
    calc (34 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < Real.exp (27 * Real.pi / 16) := Real.exp_lt_exp.mpr (by linarith only [Real.pi_gt_three])
  have hneg : Real.exp (-3 * Real.pi * (3 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4) < 1 / 34 := by
    rw [show (-3 * Real.pi * (3 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4 : ℝ) = -(27 * Real.pi / 16) by ring,
      Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp5
  have hwidth : 2 ^ Module.finrank ℝ ℝ *
      Real.exp (-3 * Real.pi * (3 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4) ≤
      (1 / 16 : ℝ) / (1 + (1 / 16 : ℝ)) := by
    rw [Module.finrank_self, pow_one]
    linarith only [hneg]
  exact ZLattice.smoothingParameter_le_of_dual_mass_le ZLattice.intLatticeReal (by norm_num)
    (ZLattice.gaussianMass_dual_sub_one_le_of_gap ZLattice.intLatticeReal (3 / 2) (by norm_num) 1
      one_pos (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
      (1 / 16 : ℝ) (by norm_num) hwidth)

private theorem one_sub_div_pow_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (m : ℕ) :
    1 - ((1 - ε) / (1 + ε)) ^ m ≤ 2 * (m : ℝ) * ε := by
  have hden : 0 < 1 + ε := by linarith only [hε0]
  have hstep : 1 - (1 - ε) / (1 + ε) ≤ 2 * ε := by
    have hinv : 1 - 2 * ε ≤ (1 - ε) / (1 + ε) := (le_div_iff₀ hden).mpr (by nlinarith only [hε0])
    linarith only [hinv]
  have hle1 : (1 - ε) / (1 + ε) ≤ 1 := (div_le_one hden).mpr (by linarith only [hε0])
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_le1 := pow_le_one₀ (div_nonneg (by linarith only [hε1]) hden.le) hle1 (n := k)
    have hprod := mul_le_mul hk_le1 hstep (sub_nonneg.mpr hle1) zero_le_one
    rw [show 1 - ((1 - ε) / (1 + ε)) ^ (k + 1) = (1 - ((1 - ε) / (1 + ε)) ^ k) +
      ((1 - ε) / (1 + ε)) ^ k * (1 - (1 - ε) / (1 + ε)) by
        rw [pow_succ]
        ring, Nat.cast_succ]
    linarith only [ih, hprod]

private theorem div_le_half_pow {a b : ℝ} {κ : ℕ} (hb : 0 < b) (h : (2 : ℝ) ^ κ * a ≤ b) :
    a / b ≤ (1 / 2 : ℝ) ^ κ :=
  (div_le_iff₀ hb).mpr <|
    (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (1 / 2) ^ κ)).trans_eq'
    (by
      rw [← mul_assoc, ← mul_pow]
      norm_num)

private theorem one_sub_halfPow_pos (κ : ℕ) : 0 < 1 - (1 / 2 : ℝ) ^ (κ + 1) :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero κ))

private theorem add_div_sub_halfPow_le_three (κ : ℕ) :
    (1 + (1 / 2 : ℝ) ^ (κ + 1)) / (1 - (1 / 2 : ℝ) ^ (κ + 1)) ≤ 3 := by
  have hp : (1 / 2 : ℝ) ^ (κ + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero κ)
  exact (div_le_iff₀ (one_sub_halfPow_pos κ)).mpr (by linarith only [hp])

/-- Asymptotic negligibility of `gpvMPPreimageError` at smoothing error `(1 / 2) ^ (κ + 1)`. -/
theorem negligible_gpvMPPreimageError {n mbar w bound N : ℕ → ℕ} {sSq : ℕ → ℚ}
    (hsSq : ∀ κ, 0 < sSq κ)
    (hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ)
    (hquant : ∀ᶠ κ in atTop, 2 ^ κ * (2 * bound κ + 1) ^ (mbar κ + n κ * w κ) ≤ N κ)
    (htail_pre : ∀ᶠ κ in atTop,
      ((mbar κ + n κ * w κ + (κ + 1) : ℕ) : ℝ) * sSq κ ≤ ((bound κ : ℝ) + 1) ^ 2) :
    Negligible fun κ => gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ)
      (Real.sqrt ((sSq κ : ℝ))) ((1 / 2 : ℝ) ^ (κ + 1)) := by
  have hbound : ∀ᶠ κ in atTop,
      (gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ)
        (Real.sqrt ((sSq κ : ℝ))) ((1 / 2 : ℝ) ^ (κ + 1)) : ℝ) ≤
      (1 / 2 : ℝ) ^ κ + (1 / 2 : ℝ) ^ κ + 2 * (↑(mbar κ + n κ * w κ) : ℝ) * (1 / 2 : ℝ) ^ κ := by
    filter_upwards [hquant, htail_pre] with κ hqκ htκ
    have hNκ : 0 < N κ := lt_of_lt_of_le (by positivity) hqκ
    have hsSq_pos : (0 : ℝ) < sSq κ := Rat.cast_pos.mpr (hsSq κ)
    have hpos12 := one_sub_halfPow_pos κ
    have hbase_nn : 0 ≤ 2 * ((1 + (1 / 2 : ℝ) ^ (κ + 1)) / (1 - (1 / 2 : ℝ) ^ (κ + 1))) := by
      positivity
    rw [gpvMPPreimageError, Real.coe_toNNReal _ (by
      have hsm : 0 ≤ 1 - ((1 - (1 / 2 : ℝ) ^ (κ + 1)) / (1 + (1 / 2 : ℝ) ^ (κ + 1))) ^
          (mbar κ + n κ * w κ) := sub_nonneg.mpr <|
        pow_le_one₀ (div_nonneg hpos12.le (by positivity))
          ((div_le_one (by positivity)).mpr
            (by linarith only [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (κ + 1)]))
      positivity)]
    have ht1 : ((2 * bound κ + 1 : ℕ) : ℝ) ^ (mbar κ + n κ * w κ) / (N κ : ℝ) ≤ (1 / 2 : ℝ) ^ κ :=
      div_le_half_pow (Nat.cast_pos.mpr hNκ) (by exact_mod_cast hqκ)
    have hexp_le : Real.exp (-3 * Real.pi * ((bound κ : ℝ) + 1) ^ 2 / (4 * (sSq κ : ℝ))) ≤
        (1 / 8 : ℝ) ^ (mbar κ + n κ * w κ + (κ + 1)) := by
      refine exp_le_eight_inv_pow (mbar κ + n κ * w κ + (κ + 1)) ?_
      have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hsSq_pos).mpr htκ)
        (by positivity : 0 ≤ 3 * Real.pi / 4)
      ring_nf at hmul ⊢
      linarith only [hmul]
    have ht2 : Real.exp (-3 * Real.pi * ((bound κ : ℝ) + 1) ^ 2 / (4 * (sSq κ : ℝ))) *
        (2 * ((1 + (1 / 2 : ℝ) ^ (κ + 1)) / (1 - (1 / 2 : ℝ) ^ (κ + 1)))) ^ (mbar κ + n κ * w κ) ≤
        (1 / 2 : ℝ) ^ κ := by
      have h8 : (1 / 8 : ℝ) ^ (mbar κ + n κ * w κ + (κ + 1)) * 8 ^ (mbar κ + n κ * w κ) =
          (1 / 8 : ℝ) ^ (κ + 1) := by
        rw [add_comm (mbar κ + n κ * w κ), pow_add, mul_assoc, ← mul_pow]
        norm_num
      refine ((mul_le_mul hexp_le
        (pow_le_pow_left₀ hbase_nn (by linarith only [add_div_sub_halfPow_le_three κ]) _)
        (pow_nonneg hbase_nn _) (by positivity)).trans_eq h8).trans ?_
      exact (pow_le_pow_left₀ (by positivity) (by norm_num) _).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
    have ht3 : 2 * (1 - ((1 - (1 / 2 : ℝ) ^ (κ + 1)) / (1 + (1 / 2 : ℝ) ^ (κ + 1))) ^
        (mbar κ + n κ * w κ)) ≤ 2 * (↑(mbar κ + n κ * w κ) : ℝ) * (1 / 2 : ℝ) ^ κ :=
      (mul_le_mul_of_nonneg_left (one_sub_div_pow_le (by positivity) (pow_lt_one₀ (by norm_num)
        (by norm_num) (Nat.succ_ne_zero κ)) _) (by norm_num)).trans_eq (by
          rw [pow_succ']
          ring)
    rw [Real.sq_sqrt hsSq_pos.le]
    linarith only [ht1, ht2, ht3]
  negligible eventually hbound

/-- Asymptotic negligibility of `gpvMPSyndromeError` at constant `ε_even = 1 / 16`. -/
theorem negligible_gpvMPSyndromeError {n mbar w : ℕ → ℕ}
    (hsyn_margin : ∀ᶠ κ in atTop, n κ * w κ ≤ mbar κ ∧ κ ≤ mbar κ) :
    Negligible fun κ => gpvMPSyndromeError (n κ) (mbar κ) (w κ) (1 / 16) := by
  have hbound : ∀ᶠ κ in atTop,
      (gpvMPSyndromeError (n κ) (mbar κ) (w κ) (1 / 16) : ℝ) ≤ (3 / 4 : ℝ) ^ κ := by
    filter_upwards [hsyn_margin] with κ ⟨hm1, hm2⟩
    rw [gpvMPSyndromeError, Real.coe_toNNReal _ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2)
      (by omega : mbar κ + n κ * w κ ≤ 2 * mbar κ)) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ mbar κ)
    rw [pow_mul, ← mul_pow] at hm
    have hpow2 : ((1 / 2 : ℝ) * (1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2) ^ 2) ^ mbar κ ≤
        ((3 / 4 : ℝ) ^ κ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (by norm_num : (1 / 2 : ℝ) *
        (1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2) ^ 2 ≤ (3 / 4) ^ 2) _).trans
      (by
        rw [← pow_mul, mul_comm 2, pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2) 2)
    have hsq := Real.sqrt_le_iff.mpr ⟨by positivity, hm.trans hpow2⟩
    linarith only [hsq, pow_pos (by norm_num : (0 : ℝ) < 3 / 4) κ]
  negligible eventually hbound

/-- Asymptotic negligibility of `(m κ : ℝ≥0) * gpvSampleZCoordError`. -/
theorem negligible_gpvSampleZCoordError {m : ℕ → ℕ} {inp : ℕ → SampleZInput}
    (hm_poly : PolynomiallyBounded m)
    (hz_tail : ∀ᶠ κ in atTop, κ + 1 ≤ (inp κ).tail)
    (hz_prec : ∀ᶠ κ in atTop, 2 ^ κ * (8 * (inp κ).tail + 24) ≤ 2 ^ (inp κ).prec)
    (hz_trials : ∀ᶠ κ in atTop, 16 * (2 * (inp κ).tail + 6) * κ ≤ (inp κ).maxTrials) :
    Negligible fun κ =>
      (m κ : ℝ≥0) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1)) := by
  have hbound : ∀ᶠ κ in atTop,
      ((m κ : ℝ≥0) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1)) : ℝ) ≤
      (m κ : ℝ) * ((1 / 2 : ℝ) ^ κ + (1 / 2 : ℝ) ^ κ + (1 / 2 : ℝ) ^ κ) := by
    filter_upwards [hz_tail, hz_prec, hz_trials] with κ hkt hkp hkM
    let den : ℝ := 16 * (2 * ((inp κ).tail : ℝ) + 6)
    have h16 : (16 : ℝ) ≤ den := by
      dsimp only [den]
      exact_mod_cast Nat.le_mul_of_pos_right 16 (Nat.succ_pos (2 * (inp κ).tail + 5))
    have hpos12 := one_sub_halfPow_pos κ
    have h1den : 1 / den ≤ 1 := by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) h16]
    have ht1 : (1 - 1 / den) ^ (inp κ).maxTrials ≤ (1 / 2 : ℝ) ^ κ :=
      (Real.one_sub_pow_le_exp h1den (by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        dsimp only [den]
        rw [mul_comm]
        exact_mod_cast hkM)).trans (Real.exp_le_half_pow κ le_rfl)
    have ht2 : (8 * ((inp κ).tail : ℝ) + 24) / (2 : ℝ) ^ (inp κ).prec ≤ (1 / 2 : ℝ) ^ κ :=
      div_le_half_pow (by positivity) (by exact_mod_cast hkp)
    have ht3 : (1 + (1 / 2 : ℝ) ^ (κ + 1)) / (1 - (1 / 2 : ℝ) ^ (κ + 1)) *
        (2 * Real.exp (-Real.pi * ((inp κ).tail : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ κ := by
      have hk1 : (κ : ℝ) + 1 ≤ (inp κ).tail := by exact_mod_cast hkt
      have harg : -Real.pi * ((inp κ).tail : ℝ) ^ 2 ≤ ((κ + 1 : ℕ) : ℝ) * (-3 * Real.pi / 4) := by
        have hmul := mul_le_mul_of_nonneg_left (by nlinarith only [hk1] :
          (3 / 4 : ℝ) * ((κ : ℝ) + 1) ≤ ((inp κ).tail : ℝ) ^ 2) Real.pi_pos.le
        rw [Nat.cast_succ]
        linarith only [hmul]
      have hexp : Real.exp (-Real.pi * ((inp κ).tail : ℝ) ^ 2) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ κ :=
        (exp_le_eight_inv_pow (κ + 1) harg).trans (by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) κ) (by norm_num))
      exact (mul_le_mul (add_div_sub_halfPow_le_three κ) (mul_le_mul_of_nonneg_left hexp
        (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (by norm_num)).trans
        (by linarith only [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) κ])
    rw [NNReal.coe_natCast, gpvSampleZCoordError, Real.coe_toNNReal _ (by
      have hsub : 0 ≤ 1 - 1 / den := sub_nonneg.mpr h1den
      dsimp only [den] at hsub
      positivity)]
    dsimp only [den] at ht1
    exact mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3]) (Nat.cast_nonneg _)
  negligible eventually hbound

/-- Asymptotic IND-ID-CPA security step for `gpvMPTrapdoorIdeal` and strict-PPT `gpvSampleZVec`
under `DecisionLWE`.

Scope and limitations (`#13801`, `#6861`, `#1213`, `#640`):
* Only the reduction's simulator preimage sampler `gpvSampleZVec` and the constructed LWE
  distinguisher carry `IsPPTOn` / `IsPPT` certificates; `gpvMPTrapdoorIdeal` itself remains
  `noncomputable` (rejection-truncated ideal `SampleD` quantized by a table of size `N`) and
  `hquant` requires exponential quantization precision `N κ ≥ 2 ^ κ * (2 * bound κ + 1) ^ m`.
* `gpvIBEGame` answers `Extract(id)` queries through `gpvIBEHandler` (which memoizes keys in
  `kCache`), whereas `gpvMPTrapdoorIdeal_correct` certifies stateless `gpvIBE.keyGen`;
  reconciliation and `CslibFrontierResults/` registration remain tracked in `#13801` item 3. -/
theorem gpvMPTrapdoorIdeal_negligible_of_decisionLWE {n mbar w η η_R bound N : ℕ → ℕ}
    (hN : ∀ κ, 0 < N κ) {inp : ℕ → SampleZInput} (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc)
    (hηR : ∀ κ, 1 ≤ η_R κ) (hbound : ∀ κ, max 1 (n κ * w κ * η_R κ) ≤ bound κ)
    (hcenter : ∀ κ, (inp κ).center = 0) (hsSq : ∀ κ, 0 < (inp κ).sSq)
    (ht : ∀ κ, 1 ≤ (inp κ).tail)
    (hprec : ∀ κ, 8 * (2 * (inp κ).tail + 6) ≤ 2 ^ (inp κ).prec)
    (hwidth_pre : ∀ κ, Real.sqrt (gpvMPBasisNormSqBound (n κ) (mbar κ) (w κ) (η_R κ)) *
      Real.sqrt ((κ : ℝ) + 3) ≤ Real.sqrt ((inp κ).sSq : ℝ))
    (hlhl_margin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hquant : ∀ᶠ κ in atTop, 2 ^ κ * (2 * bound κ + 1) ^ (mbar κ + n κ * w κ) ≤ N κ)
    (htail_pre : ∀ᶠ κ in atTop,
      ((mbar κ + n κ * w κ + (κ + 1) : ℕ) : ℝ) * (inp κ).sSq ≤ ((bound κ : ℝ) + 1) ^ 2)
    (hz_tail : ∀ᶠ κ in atTop, κ + 1 ≤ (inp κ).tail)
    (hz_prec : ∀ᶠ κ in atTop, 2 ^ κ * (8 * (inp κ).tail + 24) ≤ 2 ^ (inp κ).prec)
    (hz_trials : ∀ᶠ κ in atTop, 16 * (2 * (inp κ).tail + 6) * κ ≤ (inp κ).maxTrials)
    (hLWE : DecisionLWE n (fun κ => mbar κ + n κ * w κ + 1) w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    ∀ adv : GPVWordAdversaryFamily, adv.IsPPT → Negligible fun κ =>
      Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ)
            (N κ) (hN κ) (Real.sqrt ((inp κ).sSq : ℝ))
            (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
          (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
            (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
            (adv.atParam κ)) false)
        (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ) (N κ) (hN κ)
            (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
          (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
            (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
            (adv.atParam κ)) true) := by
  intro adv hadv
  have hm : ComputableInPolyTime (fun κ => mbar κ + n κ * w κ) encUnary encUnary := by fun_prop
  have hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ := hm.polynomiallyBounded
  have hnw_poly : PolynomiallyBounded fun κ => n κ * w κ := by
    obtain ⟨d, hd⟩ := hm_poly
    exact ⟨d, hd.mono fun κ hκ => (Nat.le_add_left (n κ * w κ) (mbar κ)).trans hκ⟩
  let s κ := Real.sqrt ((inp κ).sSq : ℝ)
  let hs κ : 0 < s κ := Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ)
  have h5 (κ : ℕ) : (5 : ℝ) ≤ gpvMPBasisNormSqBound (n κ) (mbar κ) (w κ) (η_R κ) :=
    le_max_of_le_left (by
      linarith only [show 0 ≤ 9 * (mbar κ : ℝ) * (η_R κ : ℝ) ^ 2 by positivity])
  have h3_le (κ : ℕ) : (3 : ℝ) ≤ s κ := by
    calc (3 : ℝ) = Real.sqrt 9 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt 5 * Real.sqrt 3 := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by norm_num)
      _ ≤ Real.sqrt (gpvMPBasisNormSqBound (n κ) (mbar κ) (w κ) (η_R κ)) *
            Real.sqrt ((κ : ℝ) + 3) :=
          mul_le_mul (Real.sqrt_le_sqrt (h5 κ))
            (Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) κ]))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ s κ := hwidth_pre κ
  have hηk (κ : ℕ) :
      ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ (κ + 1)) ≤
        Real.sqrt ((κ : ℝ) + 3) :=
    (ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le (κ + 1)).trans_eq
      (congrArg Real.sqrt (by
        rw [Nat.cast_succ, add_assoc]
        norm_num))
  have hsyn_margin : ∀ᶠ κ in atTop, n κ * w κ ≤ mbar κ ∧ κ ≤ mbar κ :=
    hlhl_margin.mono fun κ h =>
      ⟨(Nat.mul_comm (n κ) (w κ)).symm ▸ le_trans (Nat.le_add_right _ _) h, by omega⟩
  exact gpvIBE_negligible_of_decisionLWE (fun κ => gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ)
      (bound κ) (N κ) (hN κ) (s κ) (hs κ))
    (fun κ => gpvIntGaussian (mbar κ + n κ * w κ) (s κ) (hs κ))
    (fun κ => gpvSampleZVec (mbar κ + n κ * w κ) (inp κ)) hn hm hw (isPPTOn_gpvSampleZVec hm hinp)
    (ε_keyGen := fun κ => lhlBound (n κ) (mbar κ) (w κ))
    (ε_pre := fun κ => gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ) (s κ)
      ((1 / 2 : ℝ) ^ (κ + 1))) (ε_syn := fun κ => gpvMPSyndromeError (n κ) (mbar κ) (w κ) (1 / 16))
    (δ_D := fun κ =>
      (↑(mbar κ + n κ * w κ) : ℝ≥0) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1)))
    (fun κ => gpvMPTrapdoorIdeal_hkey (hN κ) _ _ (hηR κ))
    (fun κ keys hkeys u _ => gpvMPTrapdoorIdeal_hpre (hN κ) (s κ) (hs κ) (hbound κ) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero κ))
      ((mul_le_mul_of_nonneg_left (hηk κ) (Real.sqrt_nonneg _)).trans (hwidth_pre κ)) keys hkeys u)
    (fun κ => gpvIntGaussian_hsyn (s κ) (hs κ) (by norm_num) (by norm_num)
      (((mul_le_mul_of_nonneg_left smoothingParameter_intLatticeReal_sixteenth_le_three_halves
        (by norm_num)).trans (by norm_num : (2 : ℝ) * (3 / 2) ≤ 3)).trans (h3_le κ)))
    (fun κ => gpvIntGaussian_closeTo_gpvSampleZVec (mbar κ + n κ * w κ) (inp κ) (hcenter κ) (hsSq κ)
      ((by norm_num : (1 : ℝ) ≤ 3).trans (h3_le κ)) (ht κ) (by positivity)
      (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
      ((hηk κ).trans (((mul_le_mul_of_nonneg_right
        (Real.one_le_sqrt.mpr (by linarith only [h5 κ])) (Real.sqrt_nonneg _)).trans_eq'
        (one_mul _)).trans (hwidth_pre κ))) (hprec κ))
    (negligible_lhlBound hnw_poly hlhl_margin)
    (negligible_gpvMPPreimageError (sSq := fun κ => (inp κ).sSq) hsSq hm_poly hquant htail_pre)
    (negligible_gpvMPSyndromeError hsyn_margin)
    (negligible_gpvSampleZCoordError hm_poly hz_tail hz_prec hz_trials) hLWE adv hadv

end SyndromeAndSecurity

end Cslib.Crypto.GPVIBE
