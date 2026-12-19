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

import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.StatisticalDistance.L2Uniformity
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete MP12 Trapdoor Instantiation for `GPVIBE`

Discharges the concrete MP12 trapdoor obligations (`gpvMPBasisNormSqBound`, correctness, `hkey`,
`hpre`, `hsyn`) and concrete / finite-control / `DecisionLWE` IND-ID-CPA bounds for
`gpvMPTrapdoorIdeal` paired with strict-PPT `gpvSampleZVec` (`#13801`). Limitations:
`gpvMPTrapdoorIdeal` is `noncomputable` (`#6861`, `#1213`, `#640`), only `gpvSampleZVec` carries
`IsPPTOn`, stateless-vs-memoized key-oracle reconciliation is deferred to a follow-up, and only
bibliographic metadata was checked locally for `[MicciancioPeikert2012]`,
`[GentryPeikertVaikuntanathan2008]`.
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open Cslib.Crypto.GPVSignature Cslib.Crypto.LWE.Trapdoor
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix Cslib.Probability.PMF

/-! ### 1. MP12 full-basis Euclidean norm bound and `hη` discharge -/

section BasisNorms

/-- Uniform squared Euclidean norm bound for `gpvMPFullBasis` when `|R j p| ≤ η_R`. -/
@[expose] def gpvMPBasisNormSqBound (n mbar w η_R : ℕ) : ℝ :=
  max (9 * (mbar : ℝ) * (η_R : ℝ) ^ 2 + 5)
    ((mbar : ℝ) * (1 + (n : ℝ) * (w : ℝ) * (η_R : ℝ)) ^ 2 + (n : ℝ) * (w : ℝ))

private theorem sum_natAbs_gadgetBasis_col_le_three (n w : ℕ) (q : Fin n × Fin w) :
    ∑ p : Fin n × Fin w, (gadgetBasis w p q).natAbs ≤ 3 := by
  have h1 : (∑ p : Fin n × Fin w, if p.1 = q.1 ∧ p.2.val = q.2.val + 1 then 1 else 0) ≤ 1 := by
    by_cases hw : q.2.val + 1 < w
    · exact (Finset.sum_eq_single (q.1, ⟨q.2.val + 1, hw⟩) (fun p _ hp =>
        ite_eq_right fun ⟨h1, h2⟩ =>
        hp (Prod.ext h1 (Fin.ext h2))) fun h => (h (Finset.mem_univ _)).elim).trans_le (by simp)
    · exact (Finset.sum_eq_zero fun p _ => ite_eq_right fun ⟨_, h2⟩ =>
        hw (h2 ▸ p.2.isLt)).trans_le zero_le_one
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (f := fun p : Fin n × Fin w =>
      (gadgetBasis w p q).natAbs) (g := fun p => (if p = q then 2 else 0) +
        (if p.1 = q.1 ∧ p.2.val = q.2.val + 1 then 1 else 0)) fun p _ => by
    by_cases hp1 : p.1 = q.1
    · simp only [gadgetBasis_apply, hp1, ↓reduceIte, scalarBasis]
      by_cases hp2 : p.2.val = q.2.val
      · simp [Prod.ext hp1 (Fin.ext hp2)]
      · have hpq : p ≠ q := fun h => hp2 (congrArg (fun x => x.2.val) h)
        by_cases hsucc : p.2.val = q.2.val + 1
        · simp [hsucc, hpq]
        · simp [hp2, hsucc, hpq]
    · simp only [gadgetBasis_apply, hp1, ↓reduceIte, Int.natAbs_zero, false_and, add_zero,
        show p ≠ q from fun h => hp1 (congrArg Prod.fst h), le_refl]).trans_eq
      Finset.sum_add_distrib
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  omega

private theorem leftCol_top_sq_le {n mbar w η_R : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    (j : Fin mbar) (q : Fin n × Fin w) :
    (((extendedGadgetBasis w R (Sum.inl j) q : ℤ) : ℝ) ^ 2) ≤ 9 * (η_R : ℝ) ^ 2 := by
  rw [extendedGadgetBasis_eq_fromRows, _root_.Matrix.fromRows_apply_inl, _root_.Matrix.mul_apply,
    ← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hnat : (∑ p : Fin n × Fin w, R j p * gadgetBasis w p q).natAbs ≤ 3 * η_R :=
    (Int.natAbs_sum_le Finset.univ _).trans <| (Finset.sum_le_sum fun p _ =>
      (Int.natAbs_mul _ _).symm ▸ Nat.mul_le_mul_right _ (hR j p)).trans <|
      (Finset.mul_sum Finset.univ _ η_R).symm.le.trans ((Nat.mul_le_mul_left η_R
        (sum_natAbs_gadgetBasis_col_le_three n w q)).trans_eq (Nat.mul_comm _ _))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le (α := ℝ)).mpr hnat) 2).trans_eq ?_
  push_cast
  ring

private theorem rightCol_top_sq_le {n mbar w η_R : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (W : _root_.Matrix (Fin n × Fin w) (Fin mbar) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    (hW : ∀ p k, (W p k).natAbs ≤ 1) (j j₀ : Fin mbar) :
    ((((1 + R * W : _root_.Matrix (Fin mbar) (Fin mbar) ℤ) j j₀ : ℤ) : ℝ) ^ 2) ≤
      (1 + (n : ℝ) * (w : ℝ) * (η_R : ℝ)) ^ 2 := by
  have h1 : ((1 : _root_.Matrix (Fin mbar) (Fin mbar) ℤ) j j₀).natAbs ≤ 1 := by
    by_cases hjj : j = j₀
    · simp [Matrix.one_apply, hjj]
    · simp [hjj]
  have hmul : ((R * W) j j₀).natAbs ≤ n * w * η_R := by
    rw [_root_.Matrix.mul_apply]
    exact (Int.natAbs_sum_le Finset.univ _).trans <| (Finset.sum_le_sum fun p _ =>
      (Int.natAbs_mul _ _).symm ▸ Nat.mul_le_mul (hR j p) (hW p j₀)).trans_eq (by simp [mul_comm])
  rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 hmul)) 2

private theorem norm_sq_gpvIntToEuclid {m : ℕ} (v : Fin m → ℤ) :
    ‖gpvIntToEuclid v‖ ^ 2 = ∑ i : Fin m, (v i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [gpvIntToEuclid, Real.norm_eq_abs, sq_abs]

/-- Uniform squared Euclidean norm bound for every vector in `gpvMPFullBasis`. -/
theorem norm_sq_gpvMPFullBasis_vecs_le {n mbar w η_R : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (k : Fin (mbar + n * w)) :
    ‖(gpvMPFullBasis Abar R hH).vecs k‖ ^ 2 ≤ gpvMPBasisNormSqBound n mbar w η_R := by
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  let M := (extendedGadgetBasis w R).fromCols ((1 + R * W).fromRows W)
  let eRow : Fin (mbar + n * w) ≃ Fin mbar ⊕ (Fin n × Fin w) :=
    finSumFinEquiv.symm.trans ((Equiv.refl (Fin mbar)).sumCongr finProdFinEquiv.symm)
  let eCol : Fin (mbar + n * w) ≃ (Fin n × Fin w) ⊕ Fin mbar := (finCongr (Nat.add_comm _ _)).trans
    (finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr (Equiv.refl (Fin mbar))))
  rw [gpvMPFullBasis_vecs, norm_sq_gpvIntToEuclid]
  change ∑ i, ((M (eRow i) (eCol k) : ℤ) : ℝ) ^ 2 ≤ _
  rw [Fintype.sum_equiv eRow _ (fun r => ((M r (eCol k) : ℤ) : ℝ) ^ 2) (fun _ => rfl),
    Fintype.sum_sum_type]
  rcases eCol k with q | j₀
  · refine le_max_of_le_left (add_le_add ((Finset.sum_le_sum fun j _ =>
        leftCol_top_sq_le R hR j q).trans_eq (by simp [mul_comm, mul_left_comm])) ?_)
    simpa only [M, _root_.Matrix.fromCols_apply_inl, extendedGadgetBasis_eq_fromRows,
      _root_.Matrix.fromRows_apply_inr] using
      (by exact_mod_cast sum_sq_gadgetBasis_col_le_five (ι := Fin n) w q :
        ∑ p : Fin n × Fin w, ((gadgetBasis w p q : ℤ) : ℝ) ^ 2 ≤ 5)
  · refine le_max_of_le_right (add_le_add ((Finset.sum_le_sum fun j _ =>
        rightCol_top_sq_le R W hR (natAbs_gadgetDecompMatrix_le_one w _) j j₀).trans_eq
        (by simp)) ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun p _ => ?_).trans_eq
        (by simp [Fintype.card_prod, Fintype.card_fin])))
    rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast natAbs_gadgetDecompMatrix_le_one w _ p j₀) 2).trans_eq (one_pow 2)

/-- Uniform Euclidean norm bound for every basis vector of `gpvMPFullBasis`. -/
theorem norm_gpvMPFullBasis_vecs_le {n mbar w η_R : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (k : Fin (mbar + n * w)) :
    ‖(gpvMPFullBasis Abar R hH).vecs k‖ ≤ Real.sqrt (gpvMPBasisNormSqBound n mbar w η_R) :=
  Real.le_sqrt_of_sq_le (norm_sq_gpvMPFullBasis_vecs_le Abar R hR hH k)

/-- Uniform Gram–Schmidt norm bound for `gpvMPFullBasis`. -/
theorem norm_gramSchmidt_gpvMPFullBasis_le {n mbar w η_R : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (k : Fin (mbar + n * w)) :
    ‖gramSchmidt ℝ (gpvMPFullBasis Abar R hH).vecs k‖ ≤
      Real.sqrt (gpvMPBasisNormSqBound n mbar w η_R) :=
  (InnerProductSpace.norm_gramSchmidt_le ℝ (gpvMPFullBasis Abar R hH).vecs k).trans
    (norm_gpvMPFullBasis_vecs_le Abar R hR hH k)

/-- Parameter-only discharge of the Gram–Schmidt `hη` hypothesis for `gpvMPFullBasis`. -/
theorem gpvMP_smoothingParameter_div_le {n mbar w η_R : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    {s ε : ℝ} (hsη : Real.sqrt (gpvMPBasisNormSqBound n mbar w η_R) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s) (k : Fin (mbar + n * w)) :
    ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ (gpvMPFullBasis Abar R hH).vecs k‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr
    (gramSchmidt_ne_zero k (gpvMPFullBasis Abar R hH).linearIndependent)), mul_comm]
  exact (mul_le_mul_of_nonneg_right (norm_gramSchmidt_gpvMPFullBasis_le Abar R hR hH k)
    (ZLattice.smoothingParameter_nonneg _ _)).trans hsη

end BasisNorms

/-! ### 2. `gpvIntGaussian`, MP12 correctness, `hkey`, and `hpre` -/

section ConcreteTrapdoorObligations

/-- Coordinatewise i.i.d. centered discrete Gaussian on `Fin m → ℤ` of width `s`. -/
@[expose] noncomputable def gpvIntGaussian (m : ℕ) (s : ℝ) (hs : 0 < s) : PMF (Fin m → ℤ) :=
  PMF.piFin fun _ : Fin m => ZLattice.discreteGaussianInt s hs 0

theorem gpvIntGaussian_apply (m : ℕ) (s : ℝ) (hs : 0 < s) (e : Fin m → ℤ) :
    gpvIntGaussian m s hs e = ENNReal.ofReal (gaussianWeight s (gpvIntToEuclid e)) /
        ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m) := by
  have hZ1 := ZLattice.gaussianMass_pos ZLattice.intLatticeReal s hs 0
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (ENNReal.div_ne_top
    ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (pow_pos hZ1 m)).ne')).mp ?_
  rw [gpvIntGaussian, PMF.piFin_apply, ENNReal.toReal_prod, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (gaussianWeight_pos _ _).le, ENNReal.toReal_ofReal (pow_pos hZ1 m).le]
  simp_rw [ZLattice.discreteGaussianInt_apply, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (gaussianWeight_pos _ _).le, ENNReal.toReal_ofReal hZ1.le,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [gaussianWeight, Real.norm_eq_abs, sq_abs, sub_zero, ← Real.exp_sum,
    norm_sq_gpvIntToEuclid, Finset.mul_sum, Finset.sum_div]

private theorem mem_support_gpvIntGaussian {m : ℕ} {s : ℝ} {hs : 0 < s} (e : Fin m → ℤ) :
    e ∈ (gpvIntGaussian m s hs).support := by
  rw [PMF.mem_support_iff, gpvIntGaussian_apply, ne_eq, ENNReal.div_eq_zero_iff]
  rintro (h0 | htop)
  · exact (ENNReal.ofReal_pos.mpr (gaussianWeight_pos s _)).ne' h0
  · exact ENNReal.ofReal_ne_top htop

private theorem gpvCastVector_mpInvertSyndrome_vecMul {n mbar w : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (u : Fin n → ZMod (2 ^ w)) :
    castVector w (gpvMPInvertSyndrome 1 R u) ᵥ* gpvMPToDualRegevMatrix (untaggedMatrix w Abar R) =
      u := by
  let eRow : Fin (mbar + n * w) ≃ Fin mbar ⊕ (Fin n × Fin w) :=
    finSumFinEquiv.symm.trans ((Equiv.refl (Fin mbar)).sumCongr finProdFinEquiv.symm)
  funext j
  refine Eq.trans ?_ (congrFun (taggedMatrix_mulVec_invertSyndrome w Abar R (mul_one 1) u) j)
  simp only [_root_.Matrix.vecMul, _root_.Matrix.mulVec, dotProduct, castVector,
    gpvMPInvertSyndrome, gpvMPToDualRegevMatrix, Function.comp_apply]
  exact Fintype.sum_equiv eRow _ _ fun _ => mul_comm _ _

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

private theorem gaussianMass_span_mem_Icc {m : ℕ} [NeZero m]
    (B : Fin m → EuclideanSpace ℝ (Fin m)) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))] {s ε : ℝ} (hs : 0 < s) (hε0 : 0 < ε)
    (hε1 : ε < 1)
    (hη : ∀ i, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s / ‖gramSchmidt ℝ B i‖)
    (c : EuclideanSpace ℝ (Fin m)) :
    ZLattice.gaussianMass (Submodule.span ℤ (Set.range B)) s c ∈
      Set.Icc ((∏ i : Fin m, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ m)
        ((∏ i : Fin m, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ m) := by
  let L := Submodule.span ℤ (Set.range B)
  let P := Cslib.Algorithms.LatticeReduction.sampleD B hB s hs c
  let ZP (v : L) := ∏ i : Fin m, ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B i‖) (Cslib.Algorithms.LatticeReduction.sampleDCenter B hB c v i)
  have hsi (i : Fin m) : 0 < s / ‖gramSchmidt ℝ B i‖ :=
    div_pos hs (norm_pos_iff.mpr (gramSchmidt_ne_zero i hB))
  have hpm (α : ℝ) : (∏ i : Fin m, s / ‖gramSchmidt ℝ B i‖) * α ^ m =
      ∏ i : Fin m, (s / ‖gramSchmidt ℝ B i‖) * α := by
    simp [Finset.prod_mul_distrib, Finset.prod_const, Fintype.card_fin]
  have hZP (v : L) : ZP v ∈ Set.Icc ((∏ i : Fin m, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ m)
      ((∏ i : Fin m, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ m) := by
    have hstep (i : Fin m) := by
      simpa only [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] using
        ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le ZLattice.intLatticeReal
          (s / ‖gramSchmidt ℝ B i‖) (hsi i) ε hε0 (hη i)
          (Cslib.Algorithms.LatticeReduction.sampleDCenter B hB c v i)
    rw [hpm, hpm]
    exact ⟨Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hsi i).le (sub_nonneg.mpr hε1.le))
        fun i _ => (hstep i).1,
      Finset.prod_le_prod₀ (fun i _ => (ZLattice.gaussianMass_pos _ _ (hsi i) _).le)
        fun i _ => (hstep i).2⟩
  have hPsum : Summable fun v : L => (P v).toReal :=
    ENNReal.summable_toReal (P.tsum_coe.symm ▸ ENNReal.one_ne_top)
  have hPone : ∑' v : L, (P v).toReal = 1 := by
    have hcoe := P.tsum_coe
    ennreal_to_real at hcoe
    exact hcoe
  have hw_eq (v : L) :
      gaussianWeight s ((v : EuclideanSpace ℝ (Fin m)) - c) = (P v).toReal * ZP v := by
    have hproj : gramSchmidtProj B c = c := gramSchmidtProj_eq_self_of_mem_span
      ((hB.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])) ▸ Submodule.mem_top)
    rw [← hproj, Cslib.Algorithms.LatticeReduction.sampleD_apply_toReal_proj B hB s hs c v,
      div_mul_cancel₀ _ (Finset.prod_pos fun i _ =>
        ZLattice.gaussianMass_pos _ _ (hsi i) _).ne']
  have hsumW : Summable fun v : L => (P v).toReal * ZP v := by
    simpa only [← hw_eq] using ZLattice.summable_gaussianWeight L s hs c
  have hconst (x : ℝ) : x = ∑' v : L, (P v).toReal * x := by rw [tsum_mul_right, hPone, one_mul]
  rw [show ZLattice.gaussianMass L s c = ∑' v : L, (P v).toReal * ZP v from tsum_congr hw_eq]
  exact ⟨(hconst _).trans_le ((hPsum.mul_right _).tsum_le_tsum
      (fun v => mul_le_mul_of_nonneg_left (hZP v).1 ENNReal.toReal_nonneg) hsumW),
    (hsumW.tsum_le_tsum (fun v => mul_le_mul_of_nonneg_left (hZP v).2 ENNReal.toReal_nonneg)
      (hPsum.mul_right _)).trans_eq (hconst _).symm⟩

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
  · have hne : NeZero m := ⟨hm⟩
    have hdisc : DiscreteTopology ↥(Submodule.span ℤ (Set.range T.vecs)) :=
      T.span_eq.symm ▸ inferInstance
    have h_s := gaussianMass_span_mem_Icc T.vecs T.linearIndependent hs hε0 hε1 hη c
    have h_tw := gaussianMass_span_mem_Icc T.vecs T.linearIndependent (hs.trans hst) hε0 hε1
      (fun i => (hη i).trans (div_le_div_of_nonneg_right hst.le (norm_nonneg _))) c
    rw [T.span_eq] at h_s h_tw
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
  rw [show (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).map Prod.fst =
      ((ProbComp.eval (genTrap n mbar w η_R 1)).map Prod.fst).map gpvMPToDualRegevMatrix by
    simp only [gpvMPTrapdoorIdeal_trapGen, genTrap, untaggedMatrix, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def],
    ← PMF.uniformOfFintype_map_equiv eMat]
  exact (closeTo_genTrap_fst_uniform n mbar w hηR 1).map gpvMPToDualRegevMatrix

/-- Preimage closeness `hpre` for `gpvMPTrapdoorIdeal` relative to `gpvIntGaussian`. -/
theorem gpvMPTrapdoorIdeal_hpre {n mbar w η_R bound N : ℕ} (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (hbound : max 1 (n * w * η_R) ≤ bound)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hsη : Real.sqrt (gpvMPBasisNormSqBound n mbar w η_R) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s) :
    ∀ keys ∈ (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (gpvIntGaussian (mbar + n * w) s hs) keys.1).support,
        CloseTo
          (ProbComp.eval ((gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).samplePre keys.2 u))
          (gpvCondPre (gpvIntGaussian (mbar + n * w) s hs) keys.1 u)
          (gpvMPPreimageError n mbar w bound N s ε) := by
  rintro ⟨A, ⟨Abar, R⟩⟩ hkeys u _
  have hsup := (mem_support_gpvMPTrapdoorIdeal_trapGen_iff n mbar w η_R bound N hN s hs A
    ⟨Abar, R⟩).mp hkeys
  have hη := gpvMP_smoothingParameter_div_le Abar R hsup.1
    (mul_one (_ : _root_.Matrix _ _ _)) hsη
  have hclose := gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian n mbar w η_R bound N hN s hs
    hbound hkeys u ε hε0 hε1 hη
  dsimp only at hclose
  rw [← gpvCondPre_gpvIntGaussian_eq_cosetGaussian A s hs
    (hsup.2 ▸ gpvCastVector_mpInvertSyndrome_vecMul Abar R u)] at hclose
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

/-! ### 3. `hsyn` for `gpvIntGaussian`, strict-PPT `sampleZ` composition, and advantage bounds -/

section SyndromeAndSecurity

private theorem card_vecMul_eq_zero_of_exists_odd {n m w : ℕ}
    (d : Fin m → ZMod (2 ^ w)) (hodd : ∃ i₀ : Fin m, ¬ (2 ∣ (d i₀).val)) :
    (Finset.univ.filter fun A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) => d ᵥ* A = 0).card =
      (2 ^ w) ^ ((m - 1) * n) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hodd
  have hcop : Nat.Coprime (d i₀).val (2 ^ w) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hi₀).symm.pow_right w
  obtain ⟨u, hu⟩ : IsUnit (d i₀) := by
    rw [← ZMod.natCast_zmod_val (d i₀), ← ZMod.coe_unitOfCoprime (d i₀).val hcop]
    exact Units.isUnit _
  let uInv : ZMod (2 ^ w) := (u⁻¹ : (ZMod (2 ^ w))ˣ)
  have hvec (a : Fin m → ZMod (2 ^ w)) :
      d ⬝ᵥ a = 0 ↔ a i₀ = -uInv * ∑ i ∈ Finset.univ.erase i₀, d i * a i := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← hu, add_eq_zero_iff_eq_neg]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← one_mul (a i₀), ← show uInv * u = 1 from Units.inv_mul u, mul_assoc, h,
        mul_neg, neg_mul]
    · rw [h, neg_mul, mul_neg, ← mul_assoc, show (u : ZMod (2 ^ w)) * uInv = 1 from Units.mul_inv u,
        one_mul]
  let pick (f : {i : Fin m // i ≠ i₀} → ZMod (2 ^ w)) (i : Fin m) : ZMod (2 ^ w) :=
    if h : i = i₀ then -uInv * ∑ j : {j : Fin m // j ≠ i₀}, d j.val * f j else f ⟨i, h⟩
  have hsum (g : Fin m → ZMod (2 ^ w)) : ∑ j ∈ Finset.univ.erase i₀, d j * g j =
      ∑ j : {j : Fin m // j ≠ i₀}, d j.val * g j.val := Finset.sum_subtype (Finset.univ.erase i₀)
    (fun j => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j))) (fun j => d j * g j)
  let eCol : {a : Fin m → ZMod (2 ^ w) // d ⬝ᵥ a = 0} ≃ ({i : Fin m // i ≠ i₀} → ZMod (2 ^ w)) :=
    { toFun := fun a i => a.val i.val
      invFun := fun f => ⟨pick f, (hvec _).mpr (by
        rw [hsum]
        simp only [pick, ↓reduceDIte]
        exact congrArg (-uInv * ·) (Finset.sum_congr rfl fun j _ => by simp [j.property]))⟩
      left_inv := fun a => Subtype.ext (funext fun i => by
        by_cases h : i = i₀
        · subst h
          simp only [pick, ↓reduceDIte, (hvec a.val).mp a.property, hsum]
        · simp [pick, h])
      right_inv := fun f => funext fun i => by simp [pick, i.property] }
  let eMat : {A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) // d ᵥ* A = 0} ≃
      (Fin n → {a : Fin m → ZMod (2 ^ w) // d ⬝ᵥ a = 0}) :=
    ⟨fun A j => ⟨fun i => A.val i j, funext_iff.mp A.property j⟩,
      fun cols => ⟨fun i j => (cols j).val i, funext fun j => (cols j).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_subtype]
  change Fintype.card {A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) // d ᵥ* A = 0} = _
  rw [Fintype.card_congr eMat, Fintype.card_fun, Fintype.card_fin, Fintype.card_congr eCol,
    Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
    ← pow_mul]

private theorem two_dvd_zmod_sub_iff_cast {w : ℕ} (hw : 0 < w) (a b : ZMod (2 ^ w)) :
    2 ∣ (a - b).val ↔ ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) a =
      ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) b := by
  have hcast (x : ZMod (2 ^ w)) :
      (x.val : ZMod 2) = ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) x := by
    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [← ZMod.natCast_eq_zero_iff, hcast, map_sub, sub_eq_zero]

private theorem sum_map_sq_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : PMF α) (f : α → β) :
    ∑ b : β, (P.map f b).toReal ^ 2 =
      ∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal * (if f x = f y then (1 : ℝ) else 0) := by
  have hmap (b : β) : (P.map f b).toReal = ∑ x : α, if b = f x then (P x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      split
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top]
    exact Finset.sum_congr rfl fun x _ =>
      if hbf : b = f x then by simp [hbf] else by simp [hbf]
  simp_rw [hmap, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_one]
  simp_rw [eq_comm (a := f y)]

private theorem sum_piFin_zmod2_sq {m : ℕ} (μ₂ : PMF (ZMod 2)) :
    ∑ z : Fin m → ZMod 2, (PMF.piFin (fun _ : Fin m => μ₂) z).toReal ^ 2 =
      ((μ₂ 0).toReal ^ 2 + (1 - (μ₂ 0).toReal) ^ 2) ^ m := by
  have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h1 : (μ₂ 0).toReal + (μ₂ 1).toReal = 1 := by
    simpa [hz2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] using
      Cslib.Probability.PMF.sum_toReal μ₂
  simp_rw [show ∀ z : Fin m → ZMod 2, (PMF.piFin (fun _ : Fin m => μ₂) z).toReal ^ 2 =
      ∏ i : Fin m, (μ₂ (z i)).toReal ^ 2 from fun z => by
    simp [PMF.piFin_apply, ENNReal.toReal_prod, Finset.prod_pow]]
  rw [(Fintype.prod_sum (fun (_ : Fin m) (a : ZMod 2) => (μ₂ a).toReal ^ 2)).symm,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hz2, Finset.sum_pair (by decide),
    show (μ₂ 1).toReal = 1 - (μ₂ 0).toReal by linarith only [h1]]

private noncomputable def intLatticeRealBasis : Module.Basis Unit ℤ ↥ZLattice.intLatticeReal :=
  Module.Basis.ofEquivFun
    { toFun := fun v _ => ZLattice.intLatticeRealEquiv.symm v
      invFun := fun f => ZLattice.intLatticeRealEquiv (f ())
      left_inv := ZLattice.intLatticeRealEquiv.apply_symm_apply
      right_inv := fun f => funext fun u =>
        (Subsingleton.elim u ()).symm ▸ ZLattice.intLatticeRealEquiv.symm_apply_apply (f ())
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_zsmul _ _ _ }

private theorem map_castVector_gpvIntGaussian {m w : ℕ} (s : ℝ) (hs : 0 < s) :
    (gpvIntGaussian m s hs).map (castVector w) =
      PMF.piFin fun _ : Fin m =>
        (ZLattice.discreteGaussianInt s hs 0).map (Int.cast : ℤ → ZMod (2 ^ w)) := by
  let μ := ZLattice.discreteGaussianInt s hs 0
  let f : ℤ → ZMod (2 ^ w) := Int.cast
  change (PMF.piFin fun _ : Fin m => μ).map (fun e i => f (e i)) =
    PMF.piFin fun _ : Fin m => μ.map f
  induction m with
  | zero =>
    simp only [PMF.piFin, PMF.map, PMF.pure_bind]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ k ih =>
    rw [PMF.piFin, PMF.map_bind]
    conv_rhs => rw [PMF.piFin, PMF.map, PMF.bind_bind]
    refine congrArg (μ.bind ·) (funext fun a => ?_)
    conv_rhs => simp only [Function.comp_def, PMF.pure_bind]
    have hmap : ((PMF.piFin fun _ : Fin k => μ).map (Fin.cons a)).map (fun e i => f (e i)) =
        (PMF.piFin fun _ : Fin k => μ.map f).map (Fin.cons (f a)) := by
      rw [PMF.map_comp, ← ih, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i)
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hmap

private theorem pEven_sq_add_pOdd_sq_le (s : ℝ) (hs : 0 < s) {ε_even : ℝ}
    (hε0 : 0 < ε_even) (hε1 : ε_even < 1)
    (hη : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s) :
    let μ₂ : PMF (ZMod 2) := (ZLattice.discreteGaussianInt s hs 0).map Int.cast
    (μ₂ 0).toReal ^ 2 + (1 - (μ₂ 0).toReal) ^ 2 ≤
      (1 / 2 : ℝ) * (1 + (ε_even / (1 - ε_even)) ^ 2) := by
  intro μ₂
  have hclose := ZLattice.closeTo_map_coefficientMod_discreteGaussian_uniform
    ZLattice.intLatticeReal intLatticeRealBasis 2 s hs 0 ε_even hε0 hε1
    (by simpa only [Nat.cast_ofNat] using hη)
  have hclose2 : CloseTo μ₂ (PMF.uniformOfFintype (ZMod 2))
      (ENNReal.ofReal (ε_even / (2 * (1 - ε_even)))) := fun S => by
    have h1 := hclose {f | f () ∈ S}
    have hmap2 : (ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0).map
        (ZLattice.coefficientMod ZLattice.intLatticeReal intLatticeRealBasis 2) =
        μ₂.map (fun r (_ : Unit) => r) := by
      simp only [μ₂, ZLattice.discreteGaussianInt_eq_map, PMF.map_comp]
      rfl
    have hunit : PMF.uniformOfFintype (Unit → ZMod 2) =
        (PMF.uniformOfFintype (ZMod 2)).map (fun r (_ : Unit) => r) := by
      rw [← PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit (ZMod 2)).symm]
      rfl
    rw [hmap2, hunit, PMF.toOuterMeasure_map_apply (fun r (_ : Unit) => r) μ₂,
      PMF.toOuterMeasure_map_apply (fun r (_ : Unit) => r) (PMF.uniformOfFintype (ZMod 2))] at h1
    exact h1
  have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum_z2 : (μ₂ 0).toReal + (μ₂ 1).toReal = 1 := by
    have h := μ₂.tsum_coe
    rw [tsum_fintype, hz2, Finset.sum_pair (by decide)] at h
    ennreal_to_real at h
    exact h
  have hu (x : ZMod 2) : (PMF.uniformOfFintype (ZMod 2) x).toReal = 1 / 2 := by
    rw [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hdist := (closeTo_ofReal_iff_dist_le (div_nonneg hε0.le
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hε1.le)))).mp hclose2
  have habs : |(μ₂ 0).toReal - 1 / 2| ≤ ε_even / (2 * (1 - ε_even)) := by
    refine hdist.trans_eq' (Eq.symm ?_)
    rw [PMF.dist_eq, hz2, Finset.sum_pair (by decide), hu 0, hu 1,
      show (μ₂ 1).toReal - 1 / 2 = -((μ₂ 0).toReal - 1 / 2) by linarith only [hsum_z2], abs_neg]
    ring
  rw [show (μ₂ 0).toReal ^ 2 + (1 - (μ₂ 0).toReal) ^ 2 =
      1 / 2 + 2 * ((μ₂ 0).toReal - 1 / 2) ^ 2 by ring, ← sq_abs ((μ₂ 0).toReal - 1 / 2)]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    (by norm_num)) _).trans_eq (by field_simp [(sub_pos.mpr hε1).ne'])

/-- Explicit `L₂`-to-`L₁` syndrome-uniformity closeness bound `hsyn` for `gpvIntGaussian`. -/
@[expose] noncomputable def gpvMPSyndromeError (n mbar w : ℕ) (ε_even : ℝ) : ℝ≥0 :=
  Real.toNNReal ((1 / 2 : ℝ) *
    Real.sqrt ((1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ (mbar + n * w)))

private theorem sum_ite_vecMul_eq_zero_le {n m w : ℕ} (d : Fin m → ZMod (2 ^ w)) :
    ∑ A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)), (if d ᵥ* A = 0 then (1 : ℝ) else 0) ≤
      (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : ℝ) / (2 ^ w : ℝ) ^ n +
        if ∀ i, 2 ∣ (d i).val then
          (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : ℝ) else 0 := by
  by_cases h2 : ∀ i, 2 ∣ (d i).val
  · simp only [eq_true h2, ↓reduceIte]
    have hle : ∑ A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)),
        (if d ᵥ* A = 0 then (1 : ℝ) else 0) ≤
          Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :=
      (Finset.sum_le_sum fun A _ => show (if d ᵥ* A = 0 then (1 : ℝ) else 0) ≤ (1 : ℝ) by
        split_ifs
        · exact le_rfl
        · norm_num).trans_eq (by simp)
    linarith only [hle, show (0 : ℝ) ≤ (Fintype.card (_root_.Matrix (Fin m) (Fin n)
      (ZMod (2 ^ w))) : ℝ) / (2 ^ w : ℝ) ^ n by positivity]
  · simp only [eq_false h2, ↓reduceIte, add_zero]
    push Not at h2
    obtain ⟨i₀, hi₀⟩ := h2
    have hcardM : (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : ℝ) =
        (2 ^ w : ℝ) ^ (m * n) := by
      change (Fintype.card (Fin m → Fin n → ZMod (2 ^ w)) : ℝ) = _
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [← pow_mul, mul_comm n m]
    have hm1 : 1 ≤ m := i₀.pos
    rw [Finset.sum_boole, show (↑(Finset.univ.filter fun A :
        _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) => d ᵥ* A = 0).card : ℝ) =
        (2 ^ w : ℝ) ^ ((m - 1) * n) by exact_mod_cast card_vecMul_eq_zero_of_exists_odd d ⟨i₀, hi₀⟩,
      hcardM, show m * n = (m - 1) * n + n by
        rw [← Nat.sub_add_cancel hm1, Nat.add_mul, one_mul, Nat.sub_add_cancel hm1],
      pow_add, mul_div_cancel_right₀ _ (by positivity)]

private theorem gpvRealLaw_sq_sum_eq {n m w : ℕ} (s : ℝ) (hs : 0 < s) :
    let Mat := _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))
    let Syn := Fin n → ZMod (2 ^ w)
    let P := PMF.piFin fun _ : Fin m => (ZLattice.discreteGaussianInt s hs 0).map Int.cast
    let realLaw : PMF (Mat × Syn) := (PMF.uniformOfFintype Mat).bind fun A =>
      (gpvSyndromeDist (gpvIntGaussian m s hs) A).map (A, ·)
    ∑ p : Mat × Syn, (realLaw p).toReal ^ 2 = (Fintype.card Mat : ℝ)⁻¹ ^ 2 *
      ∑ x, ∑ y, (P x).toReal * (P y).toReal *
        ∑ A : Mat, if (x - y) ᵥ* A = 0 then (1 : ℝ) else 0 := by
  classical
  intro Mat Syn P realLaw
  have hlaw_sq (A : Mat) : ∑ u : Syn, (realLaw (A, u)).toReal ^ 2 = (Fintype.card Mat : ℝ)⁻¹ ^ 2 *
      ∑ x, ∑ y, (P x).toReal * (P y).toReal * (if (x - y) ᵥ* A = 0 then (1 : ℝ) else 0) := by
    have hmapA : gpvSyndromeDist (gpvIntGaussian m s hs) A = P.map (· ᵥ* A) := by
      dsimp only [P]
      rw [gpvSyndromeDist, gpvJointDist, PMF.map_comp, ← map_castVector_gpvIntGaussian s hs,
        PMF.map_comp]
      rfl
    have happly (u : Syn) : (realLaw (A, u)).toReal =
        (Fintype.card Mat : ℝ)⁻¹ * (P.map (· ᵥ* A) u).toReal := by
      rw [show realLaw (A, u) =
          PMF.uniformOfFintype Mat A * gpvSyndromeDist (gpvIntGaussian m s hs) A u
          from PMF.bind_map_prodMk_apply (PMF.uniformOfFintype Mat) _ (A, u), hmapA,
        PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    dsimp only [Syn]
    simp_rw [happly, mul_pow, ← Finset.mul_sum]
    rw [sum_map_sq_eq P (· ᵥ* A)]
    simp_rw [_root_.Matrix.sub_vecMul, sub_eq_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [hlaw_sq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm

private theorem gpvIntGaussian_hsyn_l2_bound {n mbar w : ℕ} (hw : 0 < w)
    (s : ℝ) (hs : 0 < s) {ε_even : ℝ} (hε0 : 0 < ε_even) (hε1 : ε_even < 1)
    (hη : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s) :
    let m := mbar + n * w
    let Mat := _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))
    let Syn := Fin n → ZMod (2 ^ w)
    let realLaw : PMF (Mat × Syn) := (PMF.uniformOfFintype Mat).bind fun A =>
      (gpvSyndromeDist (gpvIntGaussian m s hs) A).map (A, ·)
    (Fintype.card (Mat × Syn) : ℝ) * ∑ p : Mat × Syn, (realLaw p).toReal ^ 2 ≤
      1 + (1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ m := by
  classical
  intro m Mat Syn realLaw
  let μ₀ : PMF (ZMod (2 ^ w)) := (ZLattice.discreteGaussianInt s hs 0).map Int.cast
  let μ₂ : PMF (ZMod 2) := (ZLattice.discreteGaussianInt s hs 0).map Int.cast
  let P := PMF.piFin fun _ : Fin m => μ₀
  let cast₂ := ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2)
  have hM_pos : (0 : ℝ) < Fintype.card Mat := Nat.cast_pos.mpr Fintype.card_pos
  have hPsum1 : ∑ x, (P x).toReal = 1 := Cslib.Probability.PMF.sum_toReal P
  have hmap2 : P.map (fun x i => cast₂ (x i)) = PMF.piFin fun _ : Fin m => μ₂ := by
    have h1 : (gpvIntGaussian m s hs).map (castVector 1) = PMF.piFin fun _ : Fin m => μ₂ := by
      simpa only [μ₂, pow_one] using map_castVector_gpvIntGaussian (w := 1) s hs
    dsimp only [P, μ₀]
    rw [← h1, ← map_castVector_gpvIntGaussian s hs, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun _ => funext fun _ => map_intCast cast₂ _)
  have hbound_xy : ∑ x, ∑ y, (P x).toReal * (P y).toReal *
        ∑ A : Mat, (if (x - y) ᵥ* A = 0 then (1 : ℝ) else 0) ≤
      (Fintype.card Mat : ℝ) / (2 ^ w : ℝ) ^ n +
        (Fintype.card Mat : ℝ) * ((μ₂ 0).toReal ^ 2 + (1 - (μ₂ 0).toReal) ^ 2) ^ m := by
    dsimp only [Mat]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (sum_ite_vecMul_eq_zero_le (x - y))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hPsum1, one_mul]
    · have hiff (x y : Fin m → ZMod (2 ^ w)) : (∀ i, 2 ∣ ((x - y) i).val) ↔
          ((fun i => cast₂ (x i)) = fun i => cast₂ (y i)) :=
        ⟨fun h => funext fun i => (two_dvd_zmod_sub_iff_cast hw (x i) (y i)).mp (h i),
         fun he i => (two_dvd_zmod_sub_iff_cast hw (x i) (y i)).mpr (congrFun he i)⟩
      have h2 : ∑ x, ∑ y, (P x).toReal * (P y).toReal * (if ∀ i, 2 ∣ ((x - y) i).val then
            (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : ℝ) else 0) =
          (Fintype.card (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : ℝ) *
            ∑ x, ∑ y, (P x).toReal * (P y).toReal *
              (if (fun i => cast₂ (x i)) = (fun i => cast₂ (y i)) then (1 : ℝ) else 0) := by
        simp_rw [hiff, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          if he : (fun i => cast₂ (x i)) = fun i => cast₂ (y i) then by
            simp only [he, ↓reduceIte, mul_one]
            ring
          else by simp [he]
      rw [h2, ← sum_map_sq_eq P (fun x i => cast₂ (x i)), hmap2, sum_piFin_zmod2_sq]
  have hl1 : (Fintype.card (Mat × Syn) : ℝ) * ∑ p : Mat × Syn, (realLaw p).toReal ^ 2 ≤
      1 + (2 ^ w : ℝ) ^ n * ((μ₂ 0).toReal ^ 2 + (1 - (μ₂ 0).toReal) ^ 2) ^ m := by
    rw [gpvRealLaw_sq_sum_eq (n := n) (m := m) (w := w) s hs, Fintype.card_prod, Nat.cast_mul,
      show (Fintype.card Syn : ℝ) = (2 ^ w : ℝ) ^ n by simp [Syn, ZMod.card]]
    have hm1 := mul_le_mul_of_nonneg_left hbound_xy (by
      positivity : 0 ≤ ((Fintype.card Mat : ℝ) * (2 ^ w : ℝ) ^ n) * (Fintype.card Mat : ℝ)⁻¹ ^ 2)
    refine (hm1.trans_eq' (by ring)).trans_eq ?_
    simp_rw [mul_add, div_eq_mul_inv]
    field_simp [hM_pos.ne']
  have hpe := pow_le_pow_left₀ (by positivity) (pEven_sq_add_pOdd_sq_le s hs hε0 hε1 hη) m
  refine hl1.trans
    (add_le_add_right ((mul_le_mul_of_nonneg_left hpe (by positivity)).trans_eq ?_) 1)
  rw [mul_pow, show m = mbar + n * w from rfl, pow_add, pow_mul, mul_comm ((1 / 2 : ℝ) ^ mbar),
    ← mul_assoc, ← mul_assoc, show (2 ^ w : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ w = 1 by
      rw [← pow_mul, ← pow_mul, mul_comm n w, ← mul_pow]
      norm_num, one_mul]

/-- Leftover-hash syndrome uniformity `hsyn` for `gpvIntGaussian (mbar + n * w) s hs`. -/
theorem gpvIntGaussian_hsyn {n mbar w : ℕ} (hw : 0 < w)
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
  let realLaw : PMF (Mat × Syn) := (PMF.uniformOfFintype Mat).bind fun A =>
    (gpvSyndromeDist (gpvIntGaussian m s hs) A).map (A, ·)
  have hsum_v := Cslib.Probability.PMF.sum_toReal realLaw
  have hl2 := gpvIntGaussian_hsyn_l2_bound (n := n) (mbar := mbar) hw s hs hε0 hε1 hη
  change (Fintype.card (Mat × Syn) : ℝ) * ∑ p : Mat × Syn, (realLaw p).toReal ^ 2 ≤
      1 + (1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ m at hl2
  have hsqrt := Real.le_sqrt_of_sq_le
    ((sq_l1_sub_uniform_le _ hsum_v).trans
      ((sub_le_sub_right hl2 1).trans_eq (add_sub_cancel_left 1 _)))
  have hdist_le : dist ((PMF.uniformOfFintype Mat).bind fun A =>
      (PMF.uniformOfFintype Syn).map (A, ·)) realLaw ≤ (1 / 2 : ℝ) *
        Real.sqrt ((1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ m) := by
    rw [PMF.uniformOfFintype_prod Mat Syn, dist_comm, PMF.dist_eq,
      show ∑ p : Mat × Syn, |(realLaw p).toReal - (PMF.uniformOfFintype (Mat × Syn) p).toReal| =
        ∑ p : Mat × Syn, |(realLaw p).toReal - 1 / (Fintype.card (Mat × Syn) : ℝ)| from
      Finset.sum_congr rfl fun p _ => by simp [PMF.uniformOfFintype_apply]]
    linarith only [hsqrt]
  refine (closeTo_of_dist_le_ofReal hdist_le).mono ?_
  rw [gpvMPSyndromeError, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
  exact ENNReal.coe_le_coe.mpr ((Real.le_toNNReal_iff_coe_le (by positivity)).mpr le_rfl)

/-- Concrete MP12 security bound instantiating `gpvIBE_advantage_le_concreteError`. -/
theorem gpvMPTrapdoorIdeal_advantage_le_concreteError {n mbar w η_R bound N η q₁ q₂ : ℕ}
    (hN : 0 < N) (hw : 0 < w) (s : ℝ) (hs : 0 < s) (hηR : 1 ≤ η_R)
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
    (gpvMPTrapdoorIdeal_hkey hN s hs hηR) (gpvMPTrapdoorIdeal_hpre hN s hs hbound hε0 hε1 hsη)
    (gpvIntGaussian_hsyn hw s hs hεe0 hεe1 hη2)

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

private theorem eval_replicate_eq_piFin_map_ofFn {α : Type} (k : ℕ) (prog : ProbComp α) :
    ProbComp.eval (OracleComp.replicate k prog) =
      (PMF.piFin fun _ : Fin k => ProbComp.eval prog).map List.ofFn := by
  induction k with
  | zero => simp [OracleComp.replicate_zero, PMF.piFin]
  | succ k ih => simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map, ih,
      PMF.piFin, PMF.map, PMF.pure_bind, PMF.bind_bind, Function.comp_def, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]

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
    rw [gpvSampleZVec, eval_replicate_eq_piFin_map_ofFn, PMF.map_comp]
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

/-- Finite-control word-level IND-ID-CPA advantage bound on `gpvMPTrapdoorIdeal` and
`gpvSampleZVec`. -/
theorem gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin {n mbar w η η_R bound N q₁ q₂ : ℕ → ℕ}
    (hN : ∀ κ, 0 < N κ) {inp : ℕ → SampleZInput} (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc) (hw_pos : ∀ κ, 0 < w κ)
    (hηR : ∀ κ, 1 ≤ η_R κ) (hbound : ∀ κ, max 1 (n κ * w κ * η_R κ) ≤ bound κ)
    (hcenter : ∀ κ, (inp κ).center = 0) (hsSq : ∀ κ, 0 < (inp κ).sSq)
    (hs1 : ∀ κ, 1 ≤ Real.sqrt ((inp κ).sSq : ℝ)) (ht : ∀ κ, 1 ≤ (inp κ).tail)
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
    (fun κ => gpvMPTrapdoorIdeal_hpre (hN κ) _ _ (hbound κ) (hε0 κ) (hε1 κ) (hsη κ))
    (fun κ => gpvIntGaussian_hsyn (hw_pos κ) _ _ (hεe0 κ) (hεe1 κ) (hη2 κ))
    (fun κ => gpvIntGaussian_closeTo_gpvSampleZVec (mbar κ + n κ * w κ) (inp κ)
      (hcenter κ) (hsSq κ) (hs1 κ) (ht κ) (hεz0 κ) (hεz_le κ) (hηz κ) (hprec κ)) hLWE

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

/-- Explicit smoothing-parameter upper bound `η_{2^{-k}}(ℤ) ≤ √(k + 2)`. -/
theorem smoothingParameter_intLatticeReal_halfPow_le (k : ℕ) :
    ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ k) ≤
      Real.sqrt ((k : ℝ) + 2) := by
  have hs : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hexp : Real.exp (-3 * Real.pi * ((k : ℝ) + 2) / 4) ≤ (1 / 8 : ℝ) ^ (k + 2) :=
    exp_le_eight_inv_pow (k + 2) (le_of_eq (by
      push_cast
      ring))
  have hpow : (2 : ℝ) * (1 / 8 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k / (1 + (1 / 2 : ℝ) ^ k) := by
    have h82 : (1 / 8 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hle2 : (1 : ℝ) + (1 / 2 : ℝ) ^ k ≤ 2 := by
      linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (n := k)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [show (1 / 8 : ℝ) ^ (k + 2) = (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ k by ring,
      h82, hle2, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hwidth : 2 ^ Module.finrank ℝ ℝ *
      Real.exp (-3 * Real.pi * Real.sqrt ((k : ℝ) + 2) ^ 2 * (1 : ℝ) ^ 2 / 4) ≤
      ((1 / 2 : ℝ) ^ k) / (1 + (1 / 2 : ℝ) ^ k) := by
    rw [Module.finrank_self, pow_one, one_pow, mul_one, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2), hpow]
  exact ZLattice.smoothingParameter_le_of_dual_mass_le ZLattice.intLatticeReal hs
    (ZLattice.gaussianMass_dual_sub_one_le_of_gap ZLattice.intLatticeReal _ hs 1 one_pos
      (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
      ((1 / 2 : ℝ) ^ k) (by positivity) hwidth)

/-- Concrete smoothing-parameter bound `η_{1/16}(ℤ) ≤ 2`. -/
theorem smoothingParameter_intLatticeReal_sixteenth_le_two :
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 2 := by
  have h2 := exp_le_eight_inv_pow 4 (x := -3 * Real.pi * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4)
    (le_of_eq (by ring))
  have hwidth : 2 ^ Module.finrank ℝ ℝ * Real.exp (-3 * Real.pi * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4) ≤
      (1 / 16 : ℝ) / (1 + (1 / 16 : ℝ)) := by
    rw [Module.finrank_self, pow_one]
    linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)]
  exact ZLattice.smoothingParameter_le_of_dual_mass_le ZLattice.intLatticeReal (by norm_num)
    (ZLattice.gaussianMass_dual_sub_one_le_of_gap ZLattice.intLatticeReal 2 (by norm_num) 1 one_pos
      (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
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

private theorem negligible_half_pow : Negligible fun κ => ((1 / 2 : ℝ≥0) ^ κ) := by
  have hlhl := negligible_lhlBound (n := fun _ => 1) (mbar := fun κ => 2 * κ + 1) (w := fun _ => 1)
    ⟨0, Filter.Eventually.of_forall fun _ => by simp⟩
    (Filter.Eventually.of_forall fun κ => by omega)
  refine negligible_of_eventually_le (hlhl.polynomiallyBounded_mul (p := fun _ => 2)
    ⟨1, (Filter.eventually_ge_atTop 2).mono fun κ h => by simpa only [pow_one] using h⟩)
    (Filter.Eventually.of_forall fun κ => ?_)
  simp only [lhlBound, mul_one, pow_one]
  apply NNReal.coe_le_coe.mp
  push_cast
  rw [one_mul, mul_div_cancel₀ _ (by norm_num),
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by norm_num : 2 ≠ 0), Real.sq_sqrt (by positivity), ← pow_mul, pow_add, pow_one, one_div,
    inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_eq (by ring)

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
    (hN : ∀ κ, 0 < N κ) (hsSq : ∀ κ, 0 < sSq κ)
    (hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ)
    (hquant : ∀ᶠ κ in atTop, 2 ^ κ * (2 * bound κ + 1) ^ (mbar κ + n κ * w κ) ≤ N κ)
    (htail_pre : ∀ᶠ κ in atTop,
      ((mbar κ + n κ * w κ + (κ + 1) : ℕ) : ℝ) * sSq κ ≤ ((bound κ : ℝ) + 1) ^ 2) :
    Negligible fun κ => gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ)
      (Real.sqrt ((sSq κ : ℝ))) ((1 / 2 : ℝ) ^ (κ + 1)) := by
  refine negligible_of_eventually_le ((negligible_half_pow.add negligible_half_pow).add
    ((negligible_half_pow.polynomiallyBounded_mul hm_poly).polynomiallyBounded_mul
      (p := fun _ => 2) ⟨1, (Filter.eventually_ge_atTop 2).mono fun κ h => by
        simpa only [pow_one] using h⟩)) ?_
  filter_upwards [hquant, htail_pre] with κ hqκ htκ
  have hsSq_pos : (0 : ℝ) < sSq κ := Rat.cast_pos.mpr (hsSq κ)
  have hpos12 := one_sub_halfPow_pos κ
  have hbase_nn : 0 ≤ 2 * ((1 + (1 / 2 : ℝ) ^ (κ + 1)) / (1 - (1 / 2 : ℝ) ^ (κ + 1))) := by
    positivity
  rw [gpvMPPreimageError, Real.toNNReal_le_iff_le_coe]
  have ht1 : ((2 * bound κ + 1 : ℕ) : ℝ) ^ (mbar κ + n κ * w κ) / (N κ : ℝ) ≤ (1 / 2 : ℝ) ^ κ :=
    div_le_half_pow (Nat.cast_pos.mpr (hN κ)) (by exact_mod_cast hqκ)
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
      (mbar κ + n κ * w κ)) ≤ 2 * (↑(mbar κ + n κ * w κ : ℕ) * ((1 / 2 : ℝ) ^ κ)) :=
    (mul_le_mul_of_nonneg_left (one_sub_div_pow_le (by positivity) (pow_lt_one₀ (by norm_num)
      (by norm_num) (Nat.succ_ne_zero κ)) _) (by norm_num)).trans_eq (by
        rw [pow_succ']
        ring)
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.sq_sqrt hsSq_pos.le] at ht1 ⊢
  linarith only [ht1, ht2, ht3]

/-- Asymptotic negligibility of `gpvMPSyndromeError` at constant `ε_even = 1 / 16`. -/
theorem negligible_gpvMPSyndromeError {n mbar w : ℕ → ℕ}
    (hsyn_margin : ∀ᶠ κ in atTop, n κ * w κ ≤ mbar κ ∧ 3 * κ ≤ mbar κ) :
    Negligible fun κ => gpvMPSyndromeError (n κ) (mbar κ) (w κ) (1 / 16) := by
  refine negligible_of_eventually_le negligible_half_pow ?_
  filter_upwards [hsyn_margin] with κ ⟨hm1, hm2⟩
  rw [gpvMPSyndromeError, Real.toNNReal_le_iff_le_coe]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by norm_num : (1 : ℝ) ≤ 1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2)
    (by omega : mbar κ + n κ * w κ ≤ 2 * mbar κ)) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ mbar κ)
  rw [pow_mul, ← mul_pow] at hm
  have hpow2 : (3 / 5 : ℝ) ^ mbar κ ≤ ((1 / 2 : ℝ) ^ κ) ^ 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2).trans (by
      simpa only [← pow_mul, mul_comm 2 κ] using
        pow_le_pow_left₀ (by positivity) (by norm_num : (3 / 5 : ℝ) ^ 3 ≤ (1 / 2) ^ 2) κ)
  have hsq := Real.sqrt_le_iff.mpr
    ⟨by positivity, (hm.trans (pow_le_pow_left₀ (by positivity) (by norm_num) _)).trans hpow2⟩
  push_cast
  linarith only [hsq, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) κ]

/-- Asymptotic negligibility of `(mbar κ + n κ * w κ) * gpvSampleZCoordError`. -/
theorem negligible_gpvSampleZCoordError {n mbar w : ℕ → ℕ} {inp : ℕ → SampleZInput}
    (hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ)
    (hz_tail : ∀ᶠ κ in atTop, κ + 1 ≤ (inp κ).tail)
    (hz_prec : ∀ᶠ κ in atTop, 2 ^ κ * (8 * (inp κ).tail + 24) ≤ 2 ^ (inp κ).prec)
    (hz_trials : ∀ᶠ κ in atTop, 16 * (2 * (inp κ).tail + 6) * κ ≤ (inp κ).maxTrials) :
    Negligible fun κ =>
      (↑(mbar κ + n κ * w κ) : ℝ≥0) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1)) := by
  refine (negligible_of_eventually_le
    (negligible_half_pow.add
      (negligible_half_pow.add negligible_half_pow)) ?_).polynomiallyBounded_mul
    hm_poly
  filter_upwards [hz_tail, hz_prec, hz_trials] with κ hkt hkp hkM
  let den : ℝ := 16 * (2 * ((inp κ).tail : ℝ) + 6)
  have h16 : (16 : ℝ) ≤ den := by
    dsimp only [den]
    exact_mod_cast Nat.le_mul_of_pos_right 16 (Nat.succ_pos (2 * (inp κ).tail + 5))
  have hpos12 := one_sub_halfPow_pos κ
  rw [gpvSampleZCoordError, Real.toNNReal_le_iff_le_coe]
  have ht1 : (1 - 1 / den) ^ (inp κ).maxTrials ≤ (1 / 2 : ℝ) ^ κ := by
    have hkM' : (κ : ℝ) ≤ ((inp κ).maxTrials : ℝ) / den := (le_div_iff₀ (by positivity)).mpr (by
      dsimp only [den]
      rw [mul_comm]
      exact_mod_cast hkM)
    have hp1 : (1 - 1 / den) ^ (inp κ).maxTrials ≤ (Real.exp (-(1 / den))) ^ (inp κ).maxTrials :=
      pow_le_pow_left₀
        (by linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) h16])
        (by linarith only [Real.add_one_le_exp (-(1 / den))]) (inp κ).maxTrials
    rw [← Real.exp_natCast_mul, show (inp κ).maxTrials * -(1 / den) =
      -(((inp κ).maxTrials : ℝ) / den) by ring] at hp1
    exact hp1.trans ((Real.exp_le_exp (y := -(κ : ℝ)).mpr (by linarith only [hkM'])).trans (by
      rw [show -(κ : ℝ) = (κ : ℕ) * (-1 : ℝ) by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_neg_one_lt_d9]) κ))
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
  dsimp only [den] at ht1
  simp only [Pi.add_apply, NNReal.coe_add]
  push_cast at ht1 ht2 ht3 ⊢
  linarith only [ht1, ht2, ht3]

/-- Asymptotic IND-ID-CPA security step for `gpvMPTrapdoorIdeal` and `gpvSampleZVec` under
`DecisionLWE`. -/
theorem gpvMPTrapdoorIdeal_negligible_of_decisionLWE {n mbar w η η_R bound N : ℕ → ℕ}
    (hN : ∀ κ, 0 < N κ) {inp : ℕ → SampleZInput} (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc) (hw_pos : ∀ κ, 0 < w κ)
    (hηR : ∀ κ, 1 ≤ η_R κ) (hbound : ∀ κ, max 1 (n κ * w κ * η_R κ) ≤ bound κ)
    (hcenter : ∀ κ, (inp κ).center = 0) (hsSq : ∀ κ, 0 < (inp κ).sSq)
    (ht : ∀ κ, 1 ≤ (inp κ).tail)
    (hprec : ∀ κ, 8 * (2 * (inp κ).tail + 6) ≤ 2 ^ (inp κ).prec)
    (hwidth_pre : ∀ κ, Real.sqrt (gpvMPBasisNormSqBound (n κ) (mbar κ) (w κ) (η_R κ)) *
      Real.sqrt ((κ : ℝ) + 3) ≤ Real.sqrt ((inp κ).sSq : ℝ))
    (hwidth_syn : ∀ κ, 4 ≤ Real.sqrt ((inp κ).sSq : ℝ))
    (hlhl_margin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hsyn_margin : ∀ᶠ κ in atTop, n κ * w κ ≤ mbar κ ∧ 3 * κ ≤ mbar κ)
    (hquant : ∀ᶠ κ in atTop, 2 ^ κ * (2 * bound κ + 1) ^ (mbar κ + n κ * w κ) ≤ N κ)
    (htail_pre : ∀ᶠ κ in atTop,
      ((mbar κ + n κ * w κ + (κ + 1) : ℕ) : ℝ) * (inp κ).sSq ≤ ((bound κ : ℝ) + 1) ^ 2)
    (hz_tail : ∀ᶠ κ in atTop, κ + 1 ≤ (inp κ).tail)
    (hz_prec : ∀ᶠ κ in atTop, 2 ^ κ * (8 * (inp κ).tail + 24) ≤ 2 ^ (inp κ).prec)
    (hz_trials : ∀ᶠ κ in atTop, 16 * (2 * (inp κ).tail + 6) * κ ≤ (inp κ).maxTrials)
    (hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ)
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
  have hnw_poly : PolynomiallyBounded fun κ => n κ * w κ := by
    obtain ⟨d, hd⟩ := hm_poly
    exact ⟨d, hd.mono fun κ hκ => (Nat.le_add_left (n κ * w κ) (mbar κ)).trans hκ⟩
  let s κ := Real.sqrt ((inp κ).sSq : ℝ)
  let hs κ : 0 < s κ := Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ)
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
    (fun κ => gpvMPTrapdoorIdeal_hpre (hN κ) (s κ) (hs κ) (hbound κ) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero κ))
      ((mul_le_mul_of_nonneg_left ((smoothingParameter_intLatticeReal_halfPow_le (κ + 1)).trans_eq
        (congrArg Real.sqrt (by
          rw [Nat.cast_succ, add_assoc]
          norm_num)))
        (Real.sqrt_nonneg _)).trans (hwidth_pre κ)))
    (fun κ => gpvIntGaussian_hsyn (hw_pos κ) (s κ) (hs κ) (by norm_num) (by norm_num)
      (((mul_le_mul_of_nonneg_left smoothingParameter_intLatticeReal_sixteenth_le_two
        (by norm_num)).trans (by norm_num : (2 : ℝ) * 2 ≤ 4)).trans (hwidth_syn κ)))
    (fun κ => gpvIntGaussian_closeTo_gpvSampleZVec (mbar κ + n κ * w κ) (inp κ) (hcenter κ) (hsSq κ)
      ((by norm_num : (1 : ℝ) ≤ 4).trans (hwidth_syn κ)) (ht κ) (by positivity)
      (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
      ((smoothingParameter_intLatticeReal_halfPow_le (κ + 1)).trans (by
        have h1 : 1 ≤ Real.sqrt (gpvMPBasisNormSqBound (n κ) (mbar κ) (w κ) (η_R κ)) :=
          Real.one_le_sqrt.mpr (le_max_of_le_left (by
            have hnn : 0 ≤ 9 * (mbar κ : ℝ) * (η_R κ : ℝ) ^ 2 := by positivity
            linarith only [hnn]))
        rw [show Real.sqrt (((κ + 1 : ℕ) : ℝ) + 2) = Real.sqrt ((κ : ℝ) + 3) from
          congrArg Real.sqrt (by
            rw [Nat.cast_succ, add_assoc]
            norm_num)]
        exact ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq' (one_mul _)).trans
          (hwidth_pre κ))) (hprec κ))
    (negligible_lhlBound hnw_poly hlhl_margin)
    (negligible_gpvMPPreimageError (sSq := fun κ => (inp κ).sSq) hN hsSq hm_poly hquant htail_pre)
    (negligible_gpvMPSyndromeError hsyn_margin)
    (negligible_gpvSampleZCoordError hm_poly hz_tail hz_prec hz_trials) hLWE adv hadv

end SyndromeAndSecurity

end Cslib.Crypto.GPVIBE
