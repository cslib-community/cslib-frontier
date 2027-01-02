/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.SphericalOperators
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.WeightedReverseHolder
public import CslibFrontier.Foundations.Probability.SphericalMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.OrnsteinUhlenbeck
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Foundations.Probability.MarkovKernel
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Harmonics, Fischer Decomposition, and Orthogonal Spectral Bounds

Provides intermediate spherical-harmonics and spectral operator infrastructure on `S^{n - 1}` (with
`sphereMeasure n`) for the follow-up spherical two-function reverse hypercontractivity and density
Frankl-Rödl module (`SphericalReverseHC.lean`): establishes harmonic orthogonality via Gaussian
integration by parts, orthogonal invariance of the formal Laplacian, the eigenfunction action
`A_r H_k = G_{k, n}(r) H_k`, Fischer harmonic decomposition, Stone-Weierstrass `L²` harmonic
density on `S^{n - 1}`, Markov properties and swap symmetry of `sphericalPairMeasure` and
`sphericalAvgOp`, the Parseval spectral `L²` operator norm principle, and the orthogonal spectral
bound `‖A_0 f - E[f]‖₂ ≤ (1 / (n - 1)) ‖f‖₂`. The published two-function spherical reverse
hypercontractivity and density Frankl-Rödl theorem endpoints of [GuruswamiLi2025] and
[GuruswamiLi2026] remain in follow-up modules rather than this infrastructure file.

## Main definitions and results

* `harmonic_orthogonal_sphereMeasure`, `orthogonalPolyComp`, `laplacian_orthogonalPolyComp`,
  `sphericalAvgOp_harmonic`: harmonic orthogonality, `O(d)`-invariance of `laplacian`, and the
  intermediate `A_r` eigenfunction identity (following [GuruswamiLi2025, Lemma 2.1, p. 5]).
* `fischerInner`, `exists_harmonic_decomp_on_sphere`, `exists_harmonic_sum_L2_approx`:
  Fischer harmonic decomposition and `L²` density of harmonic polynomials on `S^{d - 1}`.
* `sphericalPairMeasure`, `measurePreserving_sphericalAvgMap`, `integral_sphericalAvgOp`,
  `lpMean_sphericalAvgOp_le`, `integral_mul_sphericalAvgOp_comm`, `sphericalPairMeasure_map_swap`:
  Markov, `L^p` contraction, self-adjointness, and swap-symmetry properties of `A_r`.
* `integral_sq_weighted_harmonic_sum_sphereMeasure`, `spectral_L2_bound_of_eigenvalue_bound`,
  `abs_sphericalGegenbauer_le_sq_add_inv`, `abs_sphericalGegenbauer_zero_le`,
  `sphericalAvgOp_zero_L2_bound`: Parseval spectral principle and intermediate orthogonal `A_0`
  spectral bound (following [RegevKlartag2011, Section 5] and [GuruswamiLi2026, Lemma 2.6, p. 8]).

## References

* [O. Regev, B. Klartag, *Quantum one-way communication can be exponentially stronger than
  classical communication*][RegevKlartag2011]
* [V. Guruswami, S. Li, *Density Frankl-Rödl on the Sphere*][GuruswamiLi2025]
* [V. Guruswami, S. Li, *Multivariate Reverse Hypercontractivity on the Sphere and Robust Hardness
  of Promise CSPs*][GuruswamiLi2026] (unrefereed preprint, arXiv:2612.25490v2 / ECCC TR26-374)
* Existing in-repo foundations reused read-only: `SphericalMeasure` (Samuel Schlesinger, Will
  Oursler), `SphericalDesign` (Abdulrahman Diaa), `OrnsteinUhlenbeck` and `PolynomialDense`
  (Vincent Liew), and transitively `Gegenbauer`, `Tridiagonal`, and `DoubleFactorial` (Abdulrahman
  Diaa), `NoiseOperator`, `Correlated`, `Borell`, `CDF`, `CentralLimit`, and
  `ReverseHypercontractivity` (Vincent Liew), `MixedOperator` (Aviv Bar Natan), `Wishart`,
  `SchurPosDef`, and `TotalVariation.Integral` (Anthropic, PBC, Abdulrahman Diaa), `LogConvex`
  (Bolton Bailey), `Chebyshev` and `BlockDiagonalOrder` (Christian Reitwiessner), `Hamming`
  (Johannes Bausch), `PiDensity` (Matthew Doty), `Gaussian.Real` (Davide Paglieri), `Degrees`
  (lean-canny contributors, Erik Demaine), `MonomialProd` (Phillipp Schoppmann), `Multilinear` and
  `Embedding` (Brandon Weeks, Karn Seth), `PMF` and `Moments` (Josha Dekker, Devon Tuma, Kexing
  Ying, Karn Seth, Renfei Zhou), and `Flip` (OpenAI).
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open MeasureTheory ProbabilityTheory Finset Filter Real
open Cslib.ForMathlib.ProbabilityTheory
open Cslib.ForMathlib.SphericalDesign
open scoped BigOperators Topology ENNReal RealInnerProductSpace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1
local notation "γE[" n "]" => stdGaussian (EuclideanSpace ℝ (Fin n))

/-! ### Polynomial evaluation on `S^{d - 1}` -/

/-- Polynomial evaluation `u ↦ MvPolynomial.eval u.ofLp P` is continuous on `Euc[d]`. -/
theorem continuous_eval_ofLp {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Continuous (fun u : Euc[d] => MvPolynomial.eval u.ofLp P) := by
  simp_rw [MvPolynomial.eval_eq']
  refine continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).pow _)

/-- Coefficient-sum bound for `|P(u)|` on the unit sphere `‖u‖ = 1`. -/
theorem abs_eval_le_of_norm_eq_one {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {u : Euc[d]}
    (hu : ‖u‖ = 1) : |MvPolynomial.eval u.ofLp P| ≤ ∑ α ∈ P.support, |P.coeff α| := by
  rw [MvPolynomial.eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [abs_mul, abs_prod]
  refine mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    fun i _ => ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u i).trans_eq hu)

/-- Every multivariate polynomial is integrable on `sphereMeasure d`. -/
theorem integrable_eval_sphereMeasure {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun u : Euc[d] => MvPolynomial.eval u.ofLp P) (sphereMeasure d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (integrable_const (MvPolynomial.eval 0 P)).congr
      (ae_of_all _ fun _ => congrArg (fun x => MvPolynomial.eval x P) (Subsingleton.elim _ _))
  · exact Integrable.of_bound (continuous_eval_ofLp P).aestronglyMeasurable
      (∑ α ∈ P.support, |P.coeff α|) ((ae_norm_eq_one_sphereMeasure hd).mono fun _ hu =>
        abs_eval_le_of_norm_eq_one P hu)

/-- Odd-degree homogeneous polynomials have zero integral over `sphereMeasure m`. -/
theorem integral_eval_homog_odd_sphereMeasure {m j : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : P.IsHomogeneous j) (hj : Odd j) :
    ∫ y : Euc[m], MvPolynomial.eval y.ofLp P ∂sphereMeasure m = 0 := by
  have hneg := (measurePreserving_neg_sphereMeasure m).integral_comp'
    (fun y : Euc[m] => MvPolynomial.eval y.ofLp P)
  have hevn (y : Euc[m]) : MvPolynomial.eval (-y).ofLp P = -MvPolynomial.eval y.ofLp P := by
    have hs := hP.eval_smul (-1 : ℝ) y.ofLp
    rw [hj.neg_one_pow, neg_one_smul, neg_one_mul] at hs
    simpa using hs
  simp only [MeasurableEquiv.neg_apply, hevn, integral_neg] at hneg
  linarith

/-! ### Harmonic orthogonality and `A_r` eigenfunctions -/

private theorem hasDerivAt_eval_update {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ)
    (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (Function.update z i s) P)
      (MvPolynomial.eval (Function.update z i t) (MvPolynomial.pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasDerivAt_const t a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    by_cases hji : j = i
    · subst hji
      simpa only [map_mul, MvPolynomial.eval_X, Function.update_self, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, map_add, map_one, mul_one] using hp.fun_mul (hasDerivAt_id' t)
    · simpa only [map_mul, MvPolynomial.eval_X, Function.update_of_ne hji, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne hji, map_add, map_zero, mul_zero, add_zero] using
        hp.fun_mul (hasDerivAt_const t (z j))

private theorem integral_pi_gaussianReal_eval_ou {d j : ℕ} {P Q : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous j) :
    ((j : ℝ) * ∫ z : Fin d → ℝ, MvPolynomial.eval z P * MvPolynomial.eval z Q ∂γ[Fin d]) -
        ∫ z : Fin d → ℝ, MvPolynomial.eval z (laplacian P) * MvPolynomial.eval z Q ∂γ[Fin d] =
      ∑ i : Fin d, ∫ z : Fin d → ℝ,
        MvPolynomial.eval z (MvPolynomial.pderiv i P) *
          MvPolynomial.eval z (MvPolynomial.pderiv i Q) ∂γ[Fin d] := by
  have hd (R : MvPolynomial (Fin d) ℝ) (i : Fin d) (z : Fin d → ℝ) :
      deriv (fun t => MvPolynomial.eval (Function.update z i t) R) =
        fun t => MvPolynomial.eval (Function.update z i t) (MvPolynomial.pderiv i R) :=
    funext fun t => (hasDerivAt_eval_update R z i t).deriv
  have hint (A B : MvPolynomial (Fin d) ℝ) :
      Integrable (fun z : Fin d → ℝ => MvPolynomial.eval z A * MvPolynomial.eval z B) γ[Fin d] :=
    (ProbabilityTheory.memLp_eval_pi_gaussianReal A).integrable_mul
      (ProbabilityTheory.memLp_eval_pi_gaussianReal B)
  have hOU := integral_sum_mul_deriv_update_sub_mul_pi_gaussianReal
    (f := fun z : Fin d → ℝ => MvPolynomial.eval z P)
    (g := fun z : Fin d → ℝ => MvPolynomial.eval z Q)
    (fun i z => hd P i z ▸ fun t =>
      (hasDerivAt_eval_update (MvPolynomial.pderiv i P) z i t).differentiableAt)
    (fun i z t => (hasDerivAt_eval_update Q z i t).differentiableAt)
    (fun i => by simpa [hd] using hint (MvPolynomial.pderiv i P) Q)
    (fun i => by
      simp_rw [hd, Function.update_eq_self]
      exact (hint (MvPolynomial.X i * MvPolynomial.pderiv i P) Q).congr
        (ae_of_all _ fun _ => by simp [map_mul]))
    (fun i => by simpa [hd] using hint (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) Q)
    (fun i => by simpa [hd] using hint (MvPolynomial.pderiv i P) (MvPolynomial.pderiv i Q))
  simp_rw [hd, Function.update_eq_self] at hOU
  rw [← hOU, ← integral_const_mul,
    ← integral_sub ((hint P Q).const_mul (j : ℝ)) (hint (laplacian P) Q)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have heuler := congrArg (MvPolynomial.eval z) hP.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at heuler
  simp only [laplacian, map_sum, Finset.sum_sub_distrib, heuler]
  ring

private theorem integral_stdGaussian_eval_eq_mul_sphereMeasure {d k : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) :
    ∫ z : Fin d → ℝ, MvPolynomial.eval z P ∂γ[Fin d] =
      (∫ u : Euc[d], MvPolynomial.eval u.ofLp P ∂sphereMeasure d) *
        ∫ g : Euc[d], ‖g‖ ^ k ∂γE[d] := by
  have h1 := integral_map (measurePreserving_toLp_pi_gaussianReal (Fin d)).aemeasurable
    (f := fun x : Euc[d] => MvPolynomial.eval x.ofLp P)
    (continuous_eval_ofLp P).aestronglyMeasurable
  have h2 := integral_map (measurePreserving_norm_smul_sphereMeasure hd).aemeasurable
    (f := fun x : Euc[d] => MvPolynomial.eval x.ofLp P)
    (continuous_eval_ofLp P).aestronglyMeasurable
  rw [(measurePreserving_toLp_pi_gaussianReal (Fin d)).map_eq] at h1
  rw [(measurePreserving_norm_smul_sphereMeasure hd).map_eq] at h2
  rw [← h1, h2]
  simpa only [show ∀ p : Euc[d] × Euc[d],
      MvPolynomial.eval (‖p.2‖ • p.1).ofLp P = MvPolynomial.eval p.1.ofLp P * ‖p.2‖ ^ k from
    fun p => by simpa [smul_eq_mul, mul_comm] using hP.eval_smul ‖p.2‖ p.1.ofLp] using
    integral_prod_mul (μ := sphereMeasure d) (ν := γE[d])
      (f := fun u : Euc[d] => MvPolynomial.eval u.ofLp P) (g := fun g : Euc[d] => ‖g‖ ^ k)

/-- **Orthogonality of spherical harmonics of distinct degrees** on `S^{d - 1}`. -/
theorem harmonic_orthogonal_sphereMeasure {d j k : ℕ} (hd : 1 ≤ d)
    {P Q : MvPolynomial (Fin d) ℝ} (hPj : P.IsHomogeneous j) (hQk : Q.IsHomogeneous k)
    (hPh : IsHarmonic P) (hQh : IsHarmonic Q) (hjk : j ≠ k) :
    ∫ u : Euc[d], MvPolynomial.eval u.ofLp P * MvPolynomial.eval u.ofLp Q ∂sphereMeasure d = 0 := by
  rw [IsHarmonic] at hPh hQh
  have h1 := integral_pi_gaussianReal_eval_ou (Q := Q) hPj
  have h2 := integral_pi_gaussianReal_eval_ou (Q := P) hQk
  simp only [hPh, hQh, map_zero, zero_mul, integral_zero, sub_zero] at h1 h2
  rw [integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _), Finset.sum_congr rfl fun _ _ =>
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)] at h2
  have hG0 : ∫ z : Fin d → ℝ, MvPolynomial.eval z (P * Q) ∂γ[Fin d] = 0 := by
    simp only [map_mul]
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Nat.cast_injective.ne hjk) : (j : ℝ) - (k : ℝ) ≠ 0)
      (by linarith)
  rw [integral_stdGaussian_eval_eq_mul_sphereMeasure hd (hPj.mul hQk)] at hG0
  have hrad_pos : 0 < ∫ g : Euc[d], ‖g‖ ^ (j + k) ∂γE[d] :=
    (integral_pos_iff_support_of_nonneg (fun _ => by positivity)
      (integrable_norm_pow_stdGaussian (E := Euc[d]) (j + k))).mpr <|
      zero_lt_one.trans_le <|
        ((prob_compl_eq_one_iff (measurableSet_singleton 0)).mpr
          (stdGaussian_singleton_zero_eq_zero hd)) ▸ measure_mono fun _ hg =>
            pow_ne_zero _ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hg))
  simpa only [map_mul] using (mul_eq_zero.mp hG0).resolve_right hrad_pos.ne'

/-- Orthogonal change of variables on multivariate polynomials: `(U · P)(u) = P(U u)`. -/
noncomputable def orthogonalPolyComp {d : ℕ} (U : Euc[d] ≃ₗᵢ[ℝ] Euc[d]) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval fun i =>
    ∑ j : Fin d, MvPolynomial.C ((U (EuclideanSpace.single j 1)) i) * MvPolynomial.X j

/-- Defining action of `orthogonalPolyComp U` on coordinate variables `X i`. -/
theorem orthogonalPolyComp_X {d : ℕ} (U : Euc[d] ≃ₗᵢ[ℝ] Euc[d]) (i : Fin d) :
    orthogonalPolyComp U (MvPolynomial.X i) =
      ∑ j : Fin d, MvPolynomial.C ((U (EuclideanSpace.single j 1)) i) * MvPolynomial.X j := by
  simp [orthogonalPolyComp]

/-- Evaluation law for `orthogonalPolyComp`. -/
@[simp, scoped grind =]
theorem eval_orthogonalPolyComp {d : ℕ} (U : Euc[d] ≃ₗᵢ[ℝ] Euc[d])
    (P : MvPolynomial (Fin d) ℝ) (u : Euc[d]) :
    MvPolynomial.eval u.ofLp (orthogonalPolyComp U P) = MvPolynomial.eval (U u).ofLp P := by
  have hUi (i : Fin d) :
      (U u) i = ∑ j : Fin d, (U (EuclideanSpace.single j 1)) i * u j := by
    have hu : u = ∑ j : Fin d, u j • EuclideanSpace.single j (1 : ℝ) :=
      PiLp.ext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  induction P using MvPolynomial.induction_on with
  | C a => simp [orthogonalPolyComp]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [orthogonalPolyComp, hUi]

/-- `orthogonalPolyComp` preserves homogeneity degree. -/
theorem isHomogeneous_orthogonalPolyComp {d k : ℕ} (U : Euc[d] ≃ₗᵢ[ℝ] Euc[d])
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) :
    (orthogonalPolyComp U P).IsHomogeneous k := by
  have hL (i : Fin d) : (orthogonalPolyComp U (MvPolynomial.X i)).IsHomogeneous 1 := by
    rw [orthogonalPolyComp, MvPolynomial.aeval_X]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℝ j)
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  rw [orthogonalPolyComp, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← MvPolynomial.C_mul']
  have hdeg : ∑ i : Fin d, α i = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP (MvPolynomial.mem_support_iff.mp hα)
  have hprod :
      (α.prod fun i e => (orthogonalPolyComp U (MvPolynomial.X i)) ^ e).IsHomogeneous k := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), ← hdeg]
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i => (orthogonalPolyComp U (MvPolynomial.X i)) ^ α i) (fun i => α i)
      fun i _ => by simpa using (hL i).pow (α i)
  simpa [orthogonalPolyComp] using (MvPolynomial.isHomogeneous_C _ _).mul hprod

/-- **Orthogonal invariance of the formal Laplacian**: `Δ(P ∘ U) = (Δ P) ∘ U`. -/
theorem laplacian_orthogonalPolyComp {d : ℕ} (U : Euc[d] ≃ₗᵢ[ℝ] Euc[d])
    (P : MvPolynomial (Fin d) ℝ) :
    laplacian (orthogonalPolyComp U P) = orthogonalPolyComp U (laplacian P) := by
  have hp (a : Fin d) (R : MvPolynomial (Fin d) ℝ) :
      MvPolynomial.pderiv a (orthogonalPolyComp U R) =
        ∑ i : Fin d, MvPolynomial.C ((U (EuclideanSpace.single a 1)) i) *
          orthogonalPolyComp U (MvPolynomial.pderiv i R) := by
    induction R using MvPolynomial.induction_on with
    | C r => simp [orthogonalPolyComp]
    | add p q hp' hq' => simp only [map_add, hp', hq', mul_add, Finset.sum_add_distrib]
    | mul_X p j hp' =>
      have hL : MvPolynomial.pderiv a (orthogonalPolyComp U (MvPolynomial.X j)) =
          MvPolynomial.C ((U (EuclideanSpace.single a 1)) j) := by
        simp only [orthogonalPolyComp, MvPolynomial.aeval_X, map_sum, MvPolynomial.pderiv_C_mul]
        rw [Finset.sum_eq_single a (fun _ _ h => by simp [MvPolynomial.pderiv_X_of_ne h]) (by simp)]
        simp
      rw [map_mul, MvPolynomial.pderiv_mul, hp', hL]
      simp_rw [MvPolynomial.pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) ?_
      rw [Finset.sum_eq_single j
        (fun _ _ h => by simp [MvPolynomial.pderiv_X_of_ne h.symm]) (by simp)]
      simp [mul_comm]
  have hgram (i j : Fin d) :
      ∑ a : Fin d, (U (EuclideanSpace.single a 1)) i * (U (EuclideanSpace.single a 1)) j =
        if i = j then 1 else 0 := by
    have hcoord (a k : Fin d) :
        (U (EuclideanSpace.single a 1)) k = (U.symm (EuclideanSpace.single k 1)) a := by
      have h := U.inner_map_map (U.symm (EuclideanSpace.single k 1)) (EuclideanSpace.single a 1)
      rw [U.apply_symm_apply] at h
      simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
    have hi := U.symm.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at hi
    simp_rw [hcoord]
    simpa [RCLike.inner_apply, mul_comm, Pi.single_apply] using hi
  rw [laplacian]
  simp_rw [hp, map_sum, MvPolynomial.pderiv_C_mul, hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a j => MvPolynomial.C ((U (EuclideanSpace.single a 1)) _) *
      (MvPolynomial.C ((U (EuclideanSpace.single a 1)) j) * _)),
    ← mul_assoc, ← MvPolynomial.C_mul, ← Finset.sum_mul, ← map_sum, hgram]
  rw [laplacian, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun _ _ h => by simp [h.symm]) (by simp)]
  simp

private theorem finSuccEquiv_harmonic_props {m k : ℕ} {Q : MvPolynomial (Fin (m + 1)) ℝ}
    (hQ : Q.IsHomogeneous k) (hQh : IsHarmonic Q) :
    let c := fun l => (MvPolynomial.finSuccEquiv ℝ m Q).coeff l
    (∀ j ≤ k, (c (k - j)).IsHomogeneous j) ∧
      (∀ l, laplacian (c l) = -(((l + 2) * (l + 1) : ℕ) : ℝ) • c (l + 2)) ∧
      ∀ (a b : ℝ) (y : Fin m → ℝ), MvPolynomial.eval (Fin.cons a (b • y)) Q =
        ∑ l ∈ Finset.range (k + 1), a ^ l * b ^ (k - l) * MvPolynomial.eval y (c l) := by
  intro c
  have hdeg (l : ℕ) (α : Fin m →₀ ℕ) (h : (c l).coeff α ≠ 0) :
      l + (Finsupp.weight (1 : Fin m → ℕ)) α = k := by
    have h1 := hQ (by rwa [← MvPolynomial.finSuccEquiv_coeff_coeff])
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_succ] using h1
  have hch (l : ℕ) (hl : l ≤ k) : (c l).IsHomogeneous (k - l) :=
    fun α hα => Nat.eq_sub_of_add_eq' (hdeg l α hα)
  refine ⟨fun j hj => by simpa [Nat.sub_sub_self hj] using hch (k - j) (Nat.sub_le k j),
    fun l => MvPolynomial.ext _ _ fun α => ?_, fun a b y => ?_⟩
  · have h0 := congrArg (fun R : MvPolynomial (Fin (m + 1)) ℝ => R.coeff (α.cons l)) hQh
    rw [laplacian, MvPolynomial.coeff_sum, Fin.sum_univ_succ] at h0
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_pderiv,
      show ∀ (β : Fin m →₀ ℕ) n, β.cons n + Finsupp.single 0 1 = β.cons (n + 1) from fun _ _ =>
        Finsupp.ext <| Fin.cases (by simp) fun _ => by simp,
      show ∀ (β : Fin m →₀ ℕ) n j, β.cons n + Finsupp.single j.succ 1 =
        (β + Finsupp.single j 1).cons n from fun _ _ _ =>
          Finsupp.ext <| Fin.cases (by simp) fun _ => by simp [Finsupp.single_apply],
      Finsupp.cons_zero, Finsupp.cons_succ, ← MvPolynomial.finSuccEquiv_coeff_coeff] at h0
    simp only [laplacian, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
      smul_eq_mul, MvPolynomial.coeff_pderiv]
    cast_linarith [h0]
  · rw [MvPolynomial.eval_eq_eval_mv_eval, Polynomial.eval_eq_sum_range' <|
      Polynomial.natDegree_map_le.trans_lt <| Nat.lt_succ_of_le <|
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun l hl => MvPolynomial.ext _ _ fun α =>
          by_contra fun h => by linarith [hdeg l α (by simpa using h)]]
    exact Finset.sum_congr rfl fun l hl => by
      rw [Polynomial.coeff_map, (hch l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).eval_smul b y]
      ring

private theorem integral_sphereMeasure_finSuccEquiv_even {m k : ℕ} (hm : 1 ≤ m)
    {Q : MvPolynomial (Fin (m + 1)) ℝ} (hQ : Q.IsHomogeneous k) (hQh : IsHarmonic Q)
    (a : ℕ) (ha : 2 * a ≤ k) :
    ∫ y : Euc[m], MvPolynomial.eval y.ofLp ((MvPolynomial.finSuccEquiv ℝ m Q).coeff (k - 2 * a))
      ∂sphereMeasure m =
      (-1 : ℝ) ^ a * (Nat.choose k (2 * a) : ℝ) * sphereCoordEvenMoment m a *
        MvPolynomial.eval (EuclideanSpace.single 0 (1 : ℝ)).ofLp Q := by
  obtain ⟨hch, hclap, heval⟩ := finSuccEquiv_harmonic_props hQ hQh
  induction a with
  | zero =>
    refine (integral_congr_ae (g := fun _ =>
        MvPolynomial.eval (EuclideanSpace.single 0 (1 : ℝ)).ofLp Q)
      (ae_of_all _ fun y : Euc[m] => ?_)).trans (by simp)
    have he0 : (EuclideanSpace.single 0 (1 : ℝ) : Euc[m + 1]).ofLp =
        Fin.cons 1 ((0 : ℝ) • y.ofLp) := funext <| Fin.cases (by simp) fun _ => by simp
    rw [he0, heval 1 0 y.ofLp, Finset.sum_eq_single k (fun l hl hlk => by
      simp [zero_pow (by grind [Finset.mem_range.mp hl] : k - l ≠ 0)]) (by simp)]
    simp
  | succ a ih =>
    have hG := integral_pi_gaussianReal_eval_ou (Q := 1) (hch (2 * (a + 1)) ha)
    rw [hclap (k - 2 * (a + 1)), show k - 2 * (a + 1) + 2 = k - 2 * a by omega,
      show k - 2 * (a + 1) + 1 = k - 2 * a - 1 by omega, MvPolynomial.smul_eq_C_mul] at hG
    simp only [map_one, mul_one, MvPolynomial.pderiv_one, map_zero, mul_zero, integral_zero,
      Finset.sum_const_zero, sub_eq_zero, map_mul, MvPolynomial.eval_C, integral_const_mul,
      integral_stdGaussian_eval_eq_mul_sphereMeasure hm (hch (2 * (a + 1)) ha),
      integral_stdGaussian_eval_eq_mul_sphereMeasure hm (hch (2 * a) (by omega)),
      stdGaussian_integral_norm_pow_even_succ hm a, ih (by omega)] at hG
    have hc : (k.choose (2 * (a + 1)) : ℝ) * (((2 * a + 2) * (2 * a + 1) : ℕ) : ℝ) =
        (((k - 2 * a) * (k - 2 * a - 1) : ℕ) : ℝ) * (k.choose (2 * a) : ℝ) := by
      exact_mod_cast (by grind [Nat.choose_succ_right_eq k (2 * a + 1),
        Nat.choose_succ_right_eq k (2 * a)] : _ = _)
    rw [sphereCoordEvenMoment_succ]
    apply mul_left_cancel₀ (by positivity : ((m + 2 * a : ℕ) : ℝ) ≠ 0)
    field_simp
    apply mul_right_cancel₀ (mul_ne_zero (stdGaussian_integral_norm_pow_even_ne_zero hm a)
      (by positivity : ((2 * (a + 1) : ℕ) : ℝ) ≠ 0))
    push_cast [pow_succ] at hG hc ⊢
    linear_combination hG + (-1 : ℝ) ^ a * sphereCoordEvenMoment m a *
      MvPolynomial.eval (EuclideanSpace.single 0 (1 : ℝ) : Euc[m + 1]).ofLp Q *
      (∫ g : Euc[m], ‖g‖ ^ (2 * a) ∂γE[m]) * hc

/-- **Spherical harmonic eigenfunctions of `sphericalAvgOp`** (intermediate eigenvalue action
following [GuruswamiLi2025, Lemma 2.1, p. 5]): for every degree-`k` homogeneous harmonic
polynomial `P`, `A_r P(u) = G_{k, m + 1}(r) P(u)`. -/
theorem sphericalAvgOp_harmonic {m k : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin (m + 1)) ℝ}
    (hP : P.IsHomogeneous k) (hPh : IsHarmonic P) {r : ℝ} (hr : |r| ≤ 1)
    {u : Euc[m + 1]} (hu : ‖u‖ = 1) :
    sphericalAvgOp (m + 1) r (fun x => MvPolynomial.eval x.ofLp P) u =
      sphericalGegenbauer (m + 1) k r * MvPolynomial.eval u.ofLp P := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_e0 (Nat.succ_pos m) hu
  have hU0 : U (EuclideanSpace.single 0 1) = u := hU
  let Q := orthogonalPolyComp U P
  have hQ : Q.IsHomogeneous k := isHomogeneous_orthogonalPolyComp U hP
  have hQh : IsHarmonic Q := by rw [IsHarmonic, laplacian_orthogonalPolyComp, hPh, map_zero]
  obtain ⟨hch, _, heval⟩ := finSuccEquiv_harmonic_props hQ hQh
  rw [sphericalAvgOp_eq_integral_of_map_e0 r _ U hU0, ← hU0, ← eval_orthogonalPolyComp U P]
  simp_rw [show ∀ y : Euc[m], MvPolynomial.eval (r • U (EuclideanSpace.single 0 1) + √(1 - r ^ 2) •
        U (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp))).ofLp P =
        ∑ l ∈ Finset.range (k + 1), r ^ l * √(1 - r ^ 2) ^ (k - l) *
          MvPolynomial.eval y.ofLp ((MvPolynomial.finSuccEquiv ℝ m Q).coeff l) from fun y => by
      rw [← map_smul, ← map_smul, ← map_add, ← eval_orthogonalPolyComp U P]
      simpa [show (r • (EuclideanSpace.single 0 (1 : ℝ) : Euc[m + 1]) + √(1 - r ^ 2) •
          WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp)).ofLp =
          Fin.cons r (√(1 - r ^ 2) • y.ofLp) from funext <|
            Fin.cases (by simp) fun _ => by simp] using heval r √(1 - r ^ 2) y.ofLp,
    integral_finsetSum _ fun l _ => (integrable_eval_sphereMeasure _).const_mul _,
    integral_const_mul]
  rw [← Finset.sum_range_reflect (fun l => r ^ l * √(1 - r ^ 2) ^ (k - l) *
      ∫ y : Euc[m], MvPolynomial.eval y.ofLp ((MvPolynomial.finSuccEquiv ℝ m Q).coeff l)
        ∂sphereMeasure m) (k + 1),
    ← Finset.sum_subset (s₁ := (Finset.range (k / 2 + 1)).image (2 * ·))
      (fun _ hx => Finset.mem_range.mpr (by
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        grind [Finset.mem_range.mp ha]))
      fun j hj hnot => by
        rw [Nat.add_sub_cancel, integral_eval_homog_odd_sphereMeasure
          (hch j (by grind [Finset.mem_range.mp hj]))
          (Nat.not_even_iff_odd.mp fun ⟨a, ha⟩ => hnot <| Finset.mem_image.mpr
            ⟨a, Finset.mem_range.mpr (by grind [Finset.mem_range.mp hj]), by omega⟩), mul_zero],
    Finset.sum_image (fun _ _ _ _ h => by omega), sphericalGegenbauer_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h2a : 2 * a ≤ k := by grind [Finset.mem_range.mp ha]
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
    integral_sphereMeasure_finSuccEquiv_even hm hQ hQh a h2a, Nat.sub_sub_self h2a, pow_mul,
    Real.sq_sqrt (by nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2])]
  ring

/-! ### `L²` inequalities, Fischer harmonic decomposition, and `L²` harmonic density -/

private theorem lpMean_two_eq_eLpNorm_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : lpMean μ 2 f = (eLpNorm f 2 μ).toReal := by
  rw [lpMean_two,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => sq_nonneg _) hf.integrable_sq.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine congrArg (fun x => x.toReal ^ (2 : ℝ)⁻¹) (lintegral_congr fun x => ?_)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Cauchy-Schwarz inequality `|∫ a * b ∂μ| ≤ lpMean μ 2 a * lpMean μ 2 b`. -/
theorem abs_integral_mul_le_lpMean_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ lpMean μ 2 a * lpMean μ 2 b := by
  refine abs_integral_le_integral_abs.trans <|
    (integral_mono (ha.integrable_mul hb).abs (ha.norm.integrable_mul hb.norm) fun _ => by
      simp [abs_mul]).trans ?_
  simpa [lpMean_two, Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using ha.norm) (by simpa [Real.norm_eq_abs] using hb.norm)

/-- `L²` triangle inequality for `lpMean μ 2`. -/
theorem lpMean_two_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    lpMean μ 2 (fun x => f x + g x) ≤ lpMean μ 2 f + lpMean μ 2 g := by
  have hsq : ∫ x, (f x + g x) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) + 2 * (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
    have hfg : Integrable (fun x => 2 * (f x * g x)) μ := (hf.integrable_mul hg).const_mul 2
    have h1 : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := hf.integrable_sq.add hfg
    rw [← integral_const_mul, ← integral_add hf.integrable_sq hfg,
      ← integral_add h1 hg.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  rw [← sq_le_sq₀ (lpMean_nonneg _ _ _) (add_nonneg (lpMean_nonneg _ _ _) (lpMean_nonneg _ _ _)),
    lpMean_two_sq, hsq, add_sq, lpMean_two_sq, lpMean_two_sq]
  linarith [(abs_le.mp (abs_integral_mul_le_lpMean_two hf hg)).2]

private theorem memLp_two_harmonic_sum {d : ℕ} (N : ℕ)
    (H : ℕ → MvPolynomial (Fin d) ℝ) :
    MemLp (fun u : Euc[d] => ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u.ofLp (H k)) 2
      (sphereMeasure d) :=
  memLp_finsetSum _ fun k _ =>
    (memLp_two_iff_integrable_sq (continuous_eval_ofLp _).aestronglyMeasurable).mpr
      (by simpa [sq] using integrable_eval_sphereMeasure (H k * H k))

/-- Fischer inner product `∑_α (∏_i α_i!) P_α Q_α` on `MvPolynomial (Fin d) ℝ`. -/
noncomputable def fischerInner {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ α ∈ P.support, (∏ i : Fin d, ((α i).factorial : ℝ)) * P.coeff α * Q.coeff α

/-- Unfolding `fischerInner P Q` as its explicit monomial-support sum. -/
theorem fischerInner_eq_sum {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    fischerInner P Q =
      ∑ α ∈ P.support, (∏ i : Fin d, ((α i).factorial : ℝ)) * P.coeff α * Q.coeff α := by rfl

/-- Positive-definiteness of `fischerInner`: `fischerInner P P = 0 ↔ P = 0`. -/
@[simp, scoped grind =]
theorem fischerInner_self_eq_zero_iff {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    fischerInner P P = 0 ↔ P = 0 := by
  refine ⟨fun h => MvPolynomial.ext _ _ fun α => ?_, fun h => by simp [h, fischerInner]⟩
  by_cases hα : α ∈ P.support
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun β _ => by
      rw [mul_assoc, ← sq]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _)).mp h α hα
    rw [mul_assoc, ← sq] at hall
    simpa using sq_eq_zero_iff.mp ((mul_eq_zero.mp hall).resolve_left
      (Finset.prod_pos fun _ _ => by positivity : (0 : ℝ) < ∏ i : Fin d, ((α i).factorial : ℝ)).ne')
  · simpa using MvPolynomial.notMem_support_iff.mp hα

/-- Adjointness of multiplication by `∑ X_i²` and `laplacian` under `fischerInner`. -/
theorem fischerInner_mul_sqNorm {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    fischerInner ((∑ i : Fin d, MvPolynomial.X i ^ 2) * P) Q = fischerInner P (laplacian Q) := by
  have hsub (A B : MvPolynomial (Fin d) ℝ) (s : Finset (Fin d →₀ ℕ)) (hs : A.support ⊆ s) :
      fischerInner A B = ∑ α ∈ s, (∏ i : Fin d, ((α i).factorial : ℝ)) * A.coeff α * B.coeff α :=
    Finset.sum_subset hs fun α _ hα => by simp [MvPolynomial.notMem_support_iff.mp hα]
  have hadd (A₁ A₂ B : MvPolynomial (Fin d) ℝ) :
      fischerInner (A₁ + A₂) B = fischerInner A₁ B + fischerInner A₂ B := by
    rw [hsub (A₁ + A₂) B _ MvPolynomial.support_add, hsub A₁ B _ Finset.subset_union_left,
      hsub A₂ B _ Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [AddMonoidAlgebra.coeff_add, add_apply]
      ring
  have hX (i : Fin d) (A B : MvPolynomial (Fin d) ℝ) :
      fischerInner (MvPolynomial.X i * A) B = fischerInner A (MvPolynomial.pderiv i B) := by
    symm
    refine Finset.sum_nbij (fun β : Fin d →₀ ℕ => β + Finsupp.single i 1)
      (fun β hβ => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul']
        simp [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff.mp hβ])
      (fun _ _ _ _ h => add_right_cancel h) (fun α hα => ?_) fun (β : Fin d →₀ ℕ) _ => ?_
    · have hα' := MvPolynomial.mem_support_iff.mp hα
      rw [MvPolynomial.coeff_X_mul'] at hα'
      have hi : i ∈ α.support := by
        by_contra h
        exact hα' (by simp [h])
      exact ⟨α - Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr (by simpa [hi] using hα'),
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))⟩
    · have hprod : ∏ j : Fin d, (((β + Finsupp.single i 1 : Fin d →₀ ℕ) j).factorial : ℝ) =
          ((β i + 1 : ℕ) : ℝ) * ∏ j : Fin d, ((β j).factorial : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => ((β j).factorial : ℝ)) (Finset.mem_univ i)]
        simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
          Nat.cast_mul, mul_assoc]
        exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun j hj => by
          rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]))
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_X_mul', hprod,
        ite_eq_left (Finsupp.mem_support_iff.mpr (by simp)), add_tsub_cancel_right]
      push_cast
      ring
  have hsum_left (f : Fin d → MvPolynomial (Fin d) ℝ) :
      fischerInner (∑ i : Fin d, f i) Q = ∑ i : Fin d, fischerInner (f i) Q := by
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp [fischerInner]
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
  rw [Finset.sum_mul, hsum_left, laplacian, fischerInner]
  simp_rw [sq, mul_assoc, hX, fischerInner]
  rw [← Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [MvPolynomial.coeff_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The formal Laplacian lowers homogeneity degree by `2`. -/
theorem isHomogeneous_laplacian {d n : ℕ} {R : MvPolynomial (Fin d) ℝ}
    (hR : R.IsHomogeneous (n + 2)) : (laplacian R).IsHomogeneous n :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    MvPolynomial.IsHomogeneous.pderiv (i := i) (MvPolynomial.IsHomogeneous.pderiv (i := i) hR)

/-- Homogeneous polynomials of degree `< 2` are harmonic. -/
theorem isHarmonic_of_isHomogeneous_lt_two {d n : ℕ} (hn : n < 2) {R : MvPolynomial (Fin d) ℝ}
    (hR : R.IsHomogeneous n) : IsHarmonic R := by
  rw [IsHarmonic]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [laplacian, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  suffices h0 : R.coeff (m + Finsupp.single i 1 + Finsupp.single i 1) = 0 by simp [h0]
  by_contra hne
  have hw := hR hne
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hw
  simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hw
  omega

/-- **Homogeneous harmonic decomposition on `S^{d - 1}`** (Fischer decomposition). -/
theorem exists_harmonic_decomp_homog_on_sphere {d k : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) :
    ∃ H : ℕ → MvPolynomial (Fin d) ℝ,
      (∀ j ≤ k, (H j).IsHomogeneous j ∧ IsHarmonic (H j)) ∧
      ∀ u : Euc[d], ‖u‖ = 1 →
        MvPolynomial.eval u.ofLp P =
          ∑ j ∈ Finset.range (k + 1), MvPolynomial.eval u.ofLp (H j) := by
  let sqP : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, MvPolynomial.X i ^ 2
  have hsq_eval (u : Euc[d]) : MvPolynomial.eval u.ofLp sqP = ‖u‖ ^ 2 := by
    simp [sqP, EuclideanSpace.real_norm_sq_eq]
  induction k using Nat.strong_induction_on generalizing P with
  | _ k ih =>
    by_cases hk : k < 2
    · refine ⟨fun j => if j = k then P else 0, fun j _ => ?_, fun u _ => by
        rw [Finset.sum_eq_single k (fun _ _ h => by simp [h]) (by simp)]
        simp⟩
      dsimp only
      split_ifs with hjk
      · exact hjk ▸ ⟨hP, isHarmonic_of_isHomogeneous_lt_two hk hP⟩
      · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, by simp [IsHarmonic, laplacian]⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hsq_hom : sqP.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
        simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
      let V := MvPolynomial.homogeneousSubmodule (Fin d) ℝ m
      let Φ : V →ₗ[ℝ] V :=
        { toFun := fun Q => ⟨laplacian (sqP * Q.val),
            isHomogeneous_laplacian (add_comm 2 m ▸ hsq_hom.mul Q.property)⟩
          map_add' := fun _ _ => Subtype.ext (by simp [laplacian, mul_add, Finset.sum_add_distrib])
          map_smul' := fun _ _ => Subtype.ext (by simp [laplacian, Finset.smul_sum]) }
      have hΦ_inj : Function.Injective Φ := fun Q₁ Q₂ hQ => by
        have hmul0 : sqP * (Q₁.val - Q₂.val) = 0 := (fischerInner_self_eq_zero_iff _).mp (by
          rw [fischerInner_mul_sqNorm, show laplacian (sqP * (Q₁.val - Q₂.val)) = 0 by
            rw [mul_sub, laplacian]
            simp only [map_sub, Finset.sum_sub_distrib, sub_eq_zero]
            exact congrArg Subtype.val hQ, fischerInner]
          simp)
        have hsq_ne : sqP ≠ 0 := fun h => by
          have := congrArg (MvPolynomial.eval (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)).ofLp) h
          rw [hsq_eval, map_zero] at this
          simp at this
        exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hsq_ne))
      have : Module.Finite ℝ V :=
        Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin d) ℝ m)
      obtain ⟨⟨Q, hQ⟩, hΦQ⟩ :=
        LinearMap.injective_iff_surjective.mp hΦ_inj ⟨laplacian P, isHomogeneous_laplacian hP⟩
      obtain ⟨H₀, hH₀, hev₀⟩ := ih m (by omega) hQ
      refine ⟨fun j => if j = m + 2 then P - sqP * Q else if j ≤ m then H₀ j else 0,
        fun j _ => ?_, fun u hu => ?_⟩
      · dsimp only
        split_ifs with hj2 hjm
        · refine hj2 ▸ ⟨hP.sub (add_comm 2 m ▸ hsq_hom.mul hQ), ?_⟩
          simp only [IsHarmonic, laplacian, map_sub, Finset.sum_sub_distrib, sub_eq_zero]
          exact (congrArg Subtype.val hΦQ).symm
        · exact hH₀ j hjm
        · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, by simp [IsHarmonic, laplacian]⟩
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        dsimp only
        rw [ite_eq_left rfl, ite_eq_right (by omega : m + 1 ≠ m + 2),
          ite_eq_right (by omega : ¬m + 1 ≤ m), map_zero, add_zero,
          Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_range.mp hj
            rw [ite_eq_right (by omega), ite_eq_left (by omega)],
          ← hev₀ u hu, map_sub, map_mul, hsq_eval, hu, one_pow, one_mul]
        ring

/-- **Harmonic polynomial decomposition on `S^{d - 1}`**: every polynomial agrees on `S^{d - 1}`
with a finite sum of homogeneous harmonic polynomials of distinct degrees. -/
theorem exists_harmonic_decomp_on_sphere {d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin d) ℝ) :
    ∃ (N : ℕ) (H : ℕ → MvPolynomial (Fin d) ℝ),
      (∀ j ≤ N, (H j).IsHomogeneous j ∧ IsHarmonic (H j)) ∧
      ∀ u : Euc[d], ‖u‖ = 1 →
        MvPolynomial.eval u.ofLp P =
          ∑ j ∈ Finset.range (N + 1), MvPolynomial.eval u.ofLp (H j) := by
  let N := P.totalDegree
  choose Hk hHk hevk using fun k =>
    exists_harmonic_decomp_homog_on_sphere hd (MvPolynomial.homogeneousComponent_isHomogeneous k P)
  refine ⟨N, fun j => ∑ k ∈ Finset.range (N + 1), if j ≤ k then Hk k j else 0,
    fun j _ => ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
      split_ifs with hjk
      · exact (hHk k j hjk).1
      · exact MvPolynomial.isHomogeneous_zero _ _ _, by
      rw [IsHarmonic, laplacian]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by
        split_ifs with hjk
        · exact (hHk k j hjk).2
        · simp⟩, fun u hu => ?_⟩
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hevk k u hu, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]
  · exact Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  · intro j _ hj
    rw [ite_eq_right (fun hjk => hj (Finset.mem_range.mpr (by omega))), map_zero]

private theorem exists_mvPoly_near_continuous_on_sphere {d : ℕ} (g : C(Euc[d], ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ,
      ∀ u : Euc[d], ‖u‖ = 1 → |MvPolynomial.eval u.ofLp P - g u| < ε := by
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(Euc[d], ℝ) :=
    MvPolynomial.aeval fun i : Fin d => ⟨fun u : Euc[d] => u i, PiLp.continuous_apply 2 _ i⟩
  have hφ (P : MvPolynomial (Fin d) ℝ) (u : Euc[d]) : φ P u = MvPolynomial.eval u.ofLp P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add a b ha hb => simp only [map_add, add_apply, ha, hb]
    | mul_X a i ha => simp [φ, ha]
  have hsep : φ.range.SeparatesPoints := fun u v huv => by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact huv (PiLp.ext hall)
    exact ⟨_, ⟨φ (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, by simpa [φ] using hi⟩
  obtain ⟨_, ⟨P, rfl⟩, hp⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hsep g
      (isCompact_sphere (0 : Euc[d]) 1) hε
  exact ⟨P, fun u hu => by
    simpa [hφ, Real.dist_eq] using hp u (by simpa [Metric.mem_sphere] using hu)⟩

/-- **`L²` density of harmonic polynomials on `S^{d - 1}`** (via Stone-Weierstrass). -/
theorem exists_harmonic_sum_L2_approx {d : ℕ} (hd : 1 ≤ d) {f : Euc[d] → ℝ}
    (hf : MemLp f 2 (sphereMeasure d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (H : ℕ → MvPolynomial (Fin d) ℝ),
      (∀ k ≤ N, (H k).IsHomogeneous k ∧ IsHarmonic (H k)) ∧
      lpMean (sphereMeasure d) 2
        (fun u => f u - ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u.ofLp (H k)) < ε := by
  obtain ⟨g, hfg, hg_mem⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)).ne'
  obtain ⟨P, hP⟩ := exists_mvPoly_near_continuous_on_sphere g.toContinuousMap
    (by linarith : 0 < ε / 4)
  obtain ⟨N, H, hH, hH_eq⟩ := exists_harmonic_decomp_on_sphere hd P
  refine ⟨N, H, hH, ?_⟩
  let S (u : Euc[d]) : ℝ := ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u.ofLp (H k)
  have hS_mem := memLp_two_harmonic_sum N H
  have hgp : lpMean (sphereMeasure d) 2 (⇑g - S) ≤ ε / 4 := by
    rw [lpMean_two]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by linarith))
    simpa [integral_const] using integral_mono_ae (hg_mem.sub hS_mem).integrable_sq
      (integrable_const ((ε / 4) ^ 2)) ((ae_norm_eq_one_sphereMeasure hd).mono fun u hu => by
        have h1 : |g u - S u| < ε / 4 := by
          dsimp only [S]
          rw [← hH_eq u hu, abs_sub_comm]
          exact hP u hu
        dsimp only [Pi.sub_apply]
        nlinarith [sq_abs (g u - S u), abs_nonneg (g u - S u)])
  have htri : lpMean (sphereMeasure d) 2 (fun u => f u - S u) ≤
      lpMean (sphereMeasure d) 2 (f - ⇑g) + lpMean (sphereMeasure d) 2 (⇑g - S) := by
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using
      lpMean_two_add_le (hf.sub hg_mem) (hg_mem.sub hS_mem)
  have hfgR : lpMean (sphereMeasure d) 2 (f - ⇑g) ≤ ε / 2 := by
    rw [lpMean_two_eq_eLpNorm_toReal (hf.sub hg_mem)]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hfg
  linarith

/-! ### `sphericalPairMeasure` and Markov properties of `sphericalAvgOp` -/

/-- Integrating a weighted sum of homogeneous harmonics over `sphereMeasure d` extracts the
constant (degree-`0`) term. -/
theorem integral_weighted_harmonic_sum_sphereMeasure {d N : ℕ} (hd : 1 ≤ d)
    {H : ℕ → MvPolynomial (Fin d) ℝ} (hH : ∀ k ≤ N, (H k).IsHomogeneous k ∧ IsHarmonic (H k))
    (w : ℕ → ℝ) (u₀ : Euc[d]) :
    ∫ u, (∑ k ∈ Finset.range (N + 1), w k * MvPolynomial.eval u.ofLp (H k)) ∂sphereMeasure d =
      w 0 * MvPolynomial.eval u₀.ofLp (H 0) := by
  rw [integral_finsetSum _ fun k _ => (integrable_eval_sphereMeasure (H k)).const_mul (w k),
    Finset.sum_eq_single 0 (fun k hk hk0 => by
      have h0 := harmonic_orthogonal_sphereMeasure hd
        (hH k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1 (MvPolynomial.isHomogeneous_one _ _)
        (hH k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 (by simp [IsHarmonic, laplacian]) hk0
      simp only [map_one, mul_one] at h0
      rw [integral_const_mul, h0, mul_zero]) (by simp), integral_const_mul]
  have hH0 (x : Euc[d]) : MvPolynomial.eval x.ofLp (H 0) = MvPolynomial.eval u₀.ofLp (H 0) := by
    have h1 := (hH 0 (Nat.zero_le N)).1.eval_smul 0 x.ofLp
    have h2 := (hH 0 (Nat.zero_le N)).1.eval_smul 0 u₀.ofLp
    simp only [pow_zero, one_mul, zero_smul] at h1 h2
    exact h1.symm.trans h2
  rw [integral_congr_ae (ae_of_all _ hH0), integral_const]
  simp

/-- Action of `sphericalAvgOp` on a finite sum of homogeneous harmonic polynomials. -/
theorem sphericalAvgOp_harmonic_sum {m N : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1)
    {H : ℕ → MvPolynomial (Fin (m + 1)) ℝ}
    (hH : ∀ k ≤ N, (H k).IsHomogeneous k ∧ IsHarmonic (H k)) {u : Euc[m + 1]} (hu : ‖u‖ = 1) :
    sphericalAvgOp (m + 1) r
        (fun v => ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval v.ofLp (H k)) u =
      ∑ k ∈ Finset.range (N + 1),
        sphericalGegenbauer (m + 1) k r * MvPolynomial.eval u.ofLp (H k) := by
  have hi (k : ℕ) : Integrable (fun y : Euc[m] =>
      MvPolynomial.eval (sphericalAvgMap m r (u, y)).ofLp (H k)) (sphereMeasure m) :=
    Integrable.of_bound ((continuous_eval_ofLp (H k)).measurable.comp
      ((measurable_sphericalAvgMap m r).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (∑ α ∈ (H k).support, |(H k).coeff α|) ((ae_norm_eq_one_sphereMeasure hm).mono fun _ hy =>
        abs_eval_le_of_norm_eq_one (H k) (norm_and_inner_sphericalAvgMap hr hu hy).1)
  rw [sphericalAvgOp_succ, integral_finsetSum _ fun k _ => hi k]
  exact Finset.sum_congr rfl fun k hk =>
    (sphericalAvgOp_succ m r (fun x => MvPolynomial.eval x.ofLp (H k)) u).symm.trans <|
      sphericalAvgOp_harmonic hm (hH k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
        (hH k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 hr hu

/-- Joint law on `S^m × S^m` of pairs `(X, Y)` with fixed inner product `⟪X, Y⟫ = r`. -/
noncomputable def sphericalPairMeasure (m : ℕ) (r : ℝ) : Measure (Euc[m + 1] × Euc[m + 1]) :=
  ((sphereMeasure (m + 1)).prod (sphereMeasure m)).map fun p => (p.1, sphericalAvgMap m r p)

/-- Defining pushforward formula for `sphericalPairMeasure m r`. -/
theorem sphericalPairMeasure_eq_map (m : ℕ) (r : ℝ) :
    sphericalPairMeasure m r =
      ((sphereMeasure (m + 1)).prod (sphereMeasure m)).map
        fun p => (p.1, sphericalAvgMap m r p) := by rfl

/-- `sphericalPairMeasure m r` is a probability measure. -/
instance isProbabilityMeasure_sphericalPairMeasure (m : ℕ) (r : ℝ) :
    IsProbabilityMeasure (sphericalPairMeasure m r) :=
  ⟨by rw [sphericalPairMeasure, Measure.map_apply
    (measurable_fst.prodMk (measurable_sphericalAvgMap m r)) .univ, Set.preimage_univ,
    measure_univ]⟩

/-- The first marginal of `sphericalPairMeasure m r` is `sphereMeasure (m + 1)`. -/
@[simp, scoped grind =]
theorem sphericalPairMeasure_map_fst (m : ℕ) (r : ℝ) :
    (sphericalPairMeasure m r).map Prod.fst = sphereMeasure (m + 1) := by
  rw [sphericalPairMeasure, Measure.map_map measurable_fst
    (measurable_fst.prodMk (measurable_sphericalAvgMap m r))]
  simp [Function.comp_def]

/-- Almost every pair under `sphericalPairMeasure m r` lies on `S^m × S^m` with `⟪x, y⟫ = r`. -/
theorem sphericalPairMeasure_ae_inner {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1) :
    ∀ᵐ p ∂sphericalPairMeasure m r, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = r := by
  have hmset : MeasurableSet
      {p : Euc[m + 1] × Euc[m + 1] | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = r} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).inter <|
      (measurableSet_eq_fun (by fun_prop) measurable_const).inter
        (measurableSet_eq_fun
          (continuous_inner.measurable.comp (measurable_fst.prodMk measurable_snd))
          measurable_const)
  rw [sphericalPairMeasure, ae_map_iff
    (measurable_fst.prodMk (measurable_sphericalAvgMap m r)).aemeasurable hmset]
  have h1 := (MeasureTheory.measurePreserving_fst (μ := sphereMeasure (m + 1))
    (ν := sphereMeasure m)).quasiMeasurePreserving.ae (ae_norm_eq_one_sphereMeasure (by omega))
  have h2 := (MeasureTheory.measurePreserving_snd (μ := sphereMeasure (m + 1))
    (ν := sphereMeasure m)).quasiMeasurePreserving.ae (ae_norm_eq_one_sphereMeasure hm)
  exact (h1.and h2).mono fun _ ⟨hx, hy⟩ => ⟨hx, norm_and_inner_sphericalAvgMap hr hx hy⟩

/-- `sphericalAvgMap m r` preserves `sphereMeasure (m + 1)`. -/
theorem measurePreserving_sphericalAvgMap {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1) :
    MeasurePreserving (sphericalAvgMap m r)
      ((sphereMeasure (m + 1)).prod (sphereMeasure m)) (sphereMeasure (m + 1)) := by
  refine ⟨measurable_sphericalAvgMap m r,
    Measure.ext_of_integral_eq_on_compactlySupported fun F => ?_⟩
  let μ := (sphereMeasure (m + 1)).prod (sphereMeasure m)
  have hF_bd (x : Euc[m + 1]) : ‖F x‖ ≤ ‖F.toBoundedContinuousFunction‖ :=
    F.toBoundedContinuousFunction.norm_coe_le_norm x
  have hF_prod : Integrable (fun p => F (sphericalAvgMap m r p)) μ := Integrable.of_bound
    (F.continuous.measurable.comp (measurable_sphericalAvgMap m r)).aestronglyMeasurable _
    (ae_of_all _ fun _ => hF_bd _)
  have hF_int : Integrable (fun x => F x) (sphereMeasure (m + 1)) :=
    Integrable.of_bound F.continuous.aestronglyMeasurable _ (ae_of_all _ hF_bd)
  have hnorm_ae : ∀ᵐ p ∂μ, ‖sphericalAvgMap m r p‖ = 1 :=
    (((MeasureTheory.measurePreserving_fst (μ := sphereMeasure (m + 1))
        (ν := sphereMeasure m)).quasiMeasurePreserving.ae
        (ae_norm_eq_one_sphereMeasure (by omega))).and
      ((MeasureTheory.measurePreserving_snd (μ := sphereMeasure (m + 1))
        (ν := sphereMeasure m)).quasiMeasurePreserving.ae
        (ae_norm_eq_one_sphereMeasure hm))).mono fun _ ⟨hx, hy⟩ =>
          (norm_and_inner_sphericalAvgMap hr hx hy).1
  rw [integral_map (measurable_sphericalAvgMap m r).aemeasurable
    (f := fun x => F x) F.continuous.aestronglyMeasurable]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨P, hP⟩ := exists_mvPoly_near_continuous_on_sphere F.toContinuousMap
    (by linarith : 0 < ε / 2)
  obtain ⟨N, H, hH, hH_eq⟩ := exists_harmonic_decomp_on_sphere (by omega) P
  have hP_prod : Integrable (fun p => MvPolynomial.eval (sphericalAvgMap m r p).ofLp P) μ :=
    Integrable.of_bound
      ((continuous_eval_ofLp P).measurable.comp
        (measurable_sphericalAvgMap m r)).aestronglyMeasurable
      (∑ α ∈ P.support, |P.coeff α|) (hnorm_ae.mono fun _ h => abs_eval_le_of_norm_eq_one P h)
  have hpoly_eq : ∫ p, MvPolynomial.eval (sphericalAvgMap m r p).ofLp P ∂μ =
      ∫ u, MvPolynomial.eval u.ofLp P ∂sphereMeasure (m + 1) := by
    rw [integral_prod _ hP_prod]
    simp_rw [← sphericalAvgOp_succ m r (fun v => MvPolynomial.eval v.ofLp P)]
    rw [integral_congr_ae (g := fun u => ∑ k ∈ Finset.range (N + 1),
          sphericalGegenbauer (m + 1) k r * MvPolynomial.eval u.ofLp (H k))
        ((ae_norm_eq_one_sphereMeasure (by omega)).mono fun u hu => by
          dsimp only
          rw [← sphericalAvgOp_harmonic_sum hm hr hH hu, sphericalAvgOp_succ, sphericalAvgOp_succ]
          exact integral_congr_ae ((ae_norm_eq_one_sphereMeasure hm).mono fun _ hy =>
            hH_eq _ (norm_and_inner_sphericalAvgMap hr hu hy).1)),
      integral_congr_ae ((ae_norm_eq_one_sphereMeasure (by omega)).mono fun u hu => hH_eq u hu),
      integral_weighted_harmonic_sum_sphereMeasure (by omega) hH
        (fun k => sphericalGegenbauer (m + 1) k r) 0, sphericalGegenbauer_zero,
      show (∫ u, (∑ j ∈ Finset.range (N + 1), MvPolynomial.eval u.ofLp (H j))
          ∂sphereMeasure (m + 1)) = MvPolynomial.eval (0 : Euc[m + 1]).ofLp (H 0) by
        simpa only [one_mul] using
          integral_weighted_harmonic_sum_sphereMeasure (by omega) hH (fun _ => 1) 0, one_mul]
  have hdiff_le {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
      {a b : α → ℝ} (ha : Integrable a ν) (hb : Integrable b ν)
      (h : ∀ᵐ x ∂ν, |a x - b x| ≤ ε / 2) : |∫ x, a x ∂ν - ∫ x, b x ∂ν| ≤ ε / 2 :=
    (integral_sub ha hb).symm ▸ abs_integral_le_integral_abs.trans <|
      (integral_mono_ae (ha.sub hb).abs (integrable_const (ε / 2)) h).trans (by simp)
  have hd1 := hdiff_le hP_prod hF_prod (hnorm_ae.mono fun _ h => (hP _ h).le)
  have hd2 := hdiff_le (integrable_eval_sphereMeasure P) hF_int
    ((ae_norm_eq_one_sphereMeasure (by omega)).mono fun u hu => (hP u hu).le)
  rw [hpoly_eq, abs_sub_comm] at hd1
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ p, F (sphericalAvgMap m r p) ∂μ)
    (∫ u, MvPolynomial.eval u.ofLp P ∂sphereMeasure (m + 1)) (∫ u, F u ∂sphereMeasure (m + 1))]

/-- The second marginal of `sphericalPairMeasure m r` is `sphereMeasure (m + 1)`. -/
@[scoped grind =]
theorem sphericalPairMeasure_map_snd {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1) :
    (sphericalPairMeasure m r).map Prod.snd = sphereMeasure (m + 1) := by
  rw [sphericalPairMeasure, Measure.map_map measurable_snd
    (measurable_fst.prodMk (measurable_sphericalAvgMap m r))]
  exact (measurePreserving_sphericalAvgMap hm hr).map_eq

/-- Mass conservation of `sphericalAvgOp`. -/
theorem integral_sphericalAvgOp {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1)
    {f : Euc[m + 1] → ℝ} (hf : Integrable f (sphereMeasure (m + 1))) :
    ∫ u, sphericalAvgOp (m + 1) r f u ∂sphereMeasure (m + 1) =
      ∫ u, f u ∂sphereMeasure (m + 1) := by
  simp_rw [sphericalAvgOp_succ]
  exact integral_kernel_eq (measurePreserving_sphericalAvgMap hm hr) hf

/-- Bilinear pair-measure representation of `sphericalAvgOp`. -/
theorem integral_sphericalPairMeasure_mul {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1)
    {f g : Euc[m + 1] → ℝ} (hf : MemLp f 2 (sphereMeasure (m + 1)))
    (hg : MemLp g 2 (sphereMeasure (m + 1))) :
    ∫ p, f p.1 * g p.2 ∂sphericalPairMeasure m r =
      ∫ u, f u * sphericalAvgOp (m + 1) r g u ∂sphereMeasure (m + 1) := by
  have hint : Integrable (fun p : Euc[m + 1] × Euc[m + 1] => f p.1 * g p.2)
      (sphericalPairMeasure m r) :=
    (hf.comp_measurePreserving ⟨measurable_fst, sphericalPairMeasure_map_fst m r⟩).integrable_mul
      (hg.comp_measurePreserving ⟨measurable_snd, sphericalPairMeasure_map_snd hm hr⟩)
  have hmp : MeasurePreserving (fun p : Euc[m + 1] × Euc[m] => (p.1, sphericalAvgMap m r p))
      ((sphereMeasure (m + 1)).prod (sphereMeasure m)) (sphericalPairMeasure m r) :=
    ⟨measurable_fst.prodMk (measurable_sphericalAvgMap m r), rfl⟩
  rw [sphericalPairMeasure, integral_map hmp.aemeasurable hint.aestronglyMeasurable,
    integral_prod (fun p : Euc[m + 1] × Euc[m] => f p.1 * g (sphericalAvgMap m r p))
      (hmp.integrable_comp_of_integrable hint)]
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only
    rw [sphericalAvgOp_succ, integral_const_mul])

/-- `L^p` contraction of `sphericalAvgOp` for `1 ≤ p`, `1 ≤ m`, `|r| ≤ 1`. -/
theorem lpMean_sphericalAvgOp_le {m : ℕ} (hm : 1 ≤ m) {r p : ℝ} (hr : |r| ≤ 1) (hp : 1 ≤ p)
    {f : Euc[m + 1] → ℝ} (hfm : Measurable f)
    (hfp : Integrable (fun u => |f u| ^ p) (sphereMeasure (m + 1))) :
    lpMean (sphereMeasure (m + 1)) p (sphericalAvgOp (m + 1) r f) ≤
      lpMean (sphereMeasure (m + 1)) p f := by
  simpa only [← sphericalAvgOp_succ] using
    (lpMean_kernel_le (measurePreserving_sphericalAvgMap hm hr) hp hfm hfp).2

/-- `sphericalAvgOp` maps `L²(σ_{m + 1})` into `L²(σ_{m + 1})` with `‖A_r f‖₂ ≤ ‖f‖₂`. -/
theorem memLp_two_sphericalAvgOp {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1)
    {f : Euc[m + 1] → ℝ} (hf : MemLp f 2 (sphereMeasure (m + 1))) :
    MemLp (sphericalAvgOp (m + 1) r f) 2 (sphereMeasure (m + 1)) ∧
      lpMean (sphereMeasure (m + 1)) 2 (sphericalAvgOp (m + 1) r f) ≤
        lpMean (sphereMeasure (m + 1)) 2 f := by
  simpa only [← sphericalAvgOp_succ] using
    memLp_two_kernel_le (measurePreserving_sphericalAvgMap hm hr) hf

/-- Almost-everywhere linearity of `sphericalAvgOp` on differences of `L²` functions. -/
theorem sphericalAvgOp_sub_ae {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1)
    {a b : Euc[m + 1] → ℝ} (ha : MemLp a 2 (sphereMeasure (m + 1)))
    (hb : MemLp b 2 (sphereMeasure (m + 1))) :
    sphericalAvgOp (m + 1) r (a - b) =ᵐ[sphereMeasure (m + 1)]
      fun u => sphericalAvgOp (m + 1) r a u - sphericalAvgOp (m + 1) r b u := by
  simpa only [← sphericalAvgOp_succ] using kernel_sub_ae (measurePreserving_sphericalAvgMap hm hr)
    (ha.integrable one_le_two) (hb.integrable one_le_two)

private theorem integral_mul_sphericalAvgOp_harmonic_sum {m NA NB : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : |r| ≤ 1) {A B : ℕ → MvPolynomial (Fin (m + 1)) ℝ}
    (hA : ∀ j ≤ NA, (A j).IsHomogeneous j ∧ IsHarmonic (A j))
    (hB : ∀ k ≤ NB, (B k).IsHomogeneous k ∧ IsHarmonic (B k)) :
    ∫ u, (∑ j ∈ Finset.range (NA + 1), MvPolynomial.eval u.ofLp (A j)) *
        sphericalAvgOp (m + 1) r (fun v => ∑ k ∈ Finset.range (NB + 1),
          MvPolynomial.eval v.ofLp (B k)) u ∂sphereMeasure (m + 1) =
      ∫ u, (∑ k ∈ Finset.range (NB + 1), MvPolynomial.eval u.ofLp (B k)) *
        sphericalAvgOp (m + 1) r (fun v => ∑ j ∈ Finset.range (NA + 1),
          MvPolynomial.eval v.ofLp (A j)) u ∂sphereMeasure (m + 1) := by
  have hrew (X Y : ℕ → MvPolynomial (Fin (m + 1)) ℝ) (NX NY : ℕ)
      (hY : ∀ k ≤ NY, (Y k).IsHomogeneous k ∧ IsHarmonic (Y k)) :
      ∫ u, (∑ j ∈ Finset.range (NX + 1), MvPolynomial.eval u.ofLp (X j)) *
          sphericalAvgOp (m + 1) r (fun v => ∑ k ∈ Finset.range (NY + 1),
            MvPolynomial.eval v.ofLp (Y k)) u ∂sphereMeasure (m + 1) =
        ∑ j ∈ Finset.range (NX + 1), ∑ k ∈ Finset.range (NY + 1),
          sphericalGegenbauer (m + 1) k r * ∫ u, MvPolynomial.eval u.ofLp (X j) *
            MvPolynomial.eval u.ofLp (Y k) ∂sphereMeasure (m + 1) := by
    rw [integral_congr_ae ((ae_norm_eq_one_sphereMeasure (Nat.succ_pos m)).mono fun _ hu =>
      congrArg (_ * ·) (sphericalAvgOp_harmonic_sum hm hr hY hu))]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hi (j k : ℕ) : Integrable (fun u : Euc[m + 1] => MvPolynomial.eval u.ofLp (X j) *
        (sphericalGegenbauer (m + 1) k r * MvPolynomial.eval u.ofLp (Y k)))
        (sphereMeasure (m + 1)) := by
      simpa [map_mul, mul_left_comm] using
        (integrable_eval_sphereMeasure (X j * Y k)).const_mul (sphericalGegenbauer (m + 1) k r)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
    exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun k _ => hi j k).trans <|
      Finset.sum_congr rfl fun k _ => (integral_congr_ae (ae_of_all _ fun _ =>
        mul_left_comm _ _ _)).trans (integral_const_mul _ _)
  rw [hrew A B NA NB hB, hrew B A NB NA hA]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  rcases eq_or_ne j k with rfl | hjk
  · exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))
  · have h1 := hA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h2 := hB k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [harmonic_orthogonal_sphereMeasure (Nat.succ_pos m) h1.1 h2.1 h1.2 h2.2 hjk,
      harmonic_orthogonal_sphereMeasure (Nat.succ_pos m) h2.1 h1.1 h2.2 h1.2 hjk.symm,
      mul_zero, mul_zero]

private theorem abs_integral_mul_sphericalAvgOp_sub_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1)
    {a₁ a₂ b₁ b₂ : Euc[m + 1] → ℝ} (ha₁ : MemLp a₁ 2 (sphereMeasure (m + 1)))
    (ha₂ : MemLp a₂ 2 (sphereMeasure (m + 1))) (hb₁ : MemLp b₁ 2 (sphereMeasure (m + 1)))
    (hb₂ : MemLp b₂ 2 (sphereMeasure (m + 1))) :
    |∫ u, a₁ u * sphericalAvgOp (m + 1) r b₁ u ∂sphereMeasure (m + 1) -
      ∫ u, a₂ u * sphericalAvgOp (m + 1) r b₂ u ∂sphereMeasure (m + 1)| ≤
        lpMean (sphereMeasure (m + 1)) 2 (a₁ - a₂) * lpMean (sphereMeasure (m + 1)) 2 b₁ +
        lpMean (sphereMeasure (m + 1)) 2 a₂ * lpMean (sphereMeasure (m + 1)) 2 (b₁ - b₂) := by
  have hAb₁ := memLp_two_sphericalAvgOp hm hr hb₁
  have hAsub := memLp_two_sphericalAvgOp hm hr (hb₁.sub hb₂)
  have hL := (abs_integral_mul_le_lpMean_two (ha₁.sub ha₂) hAb₁.1).trans
    (mul_le_mul_of_nonneg_left hAb₁.2 (lpMean_nonneg _ _ _))
  have hR := (abs_integral_mul_le_lpMean_two ha₂ hAsub.1).trans
    (mul_le_mul_of_nonneg_left hAsub.2 (lpMean_nonneg _ _ _))
  simp only [Pi.sub_apply, sub_mul] at hL
  rw [integral_sub (f := fun u => a₁ u * _) (g := fun u => a₂ u * _)
      (ha₁.integrable_mul hAb₁.1) (ha₂.integrable_mul hAb₁.1)] at hL
  rw [integral_congr_ae ((sphericalAvgOp_sub_ae hm hr hb₁ hb₂).mono fun u hu => by
      dsimp only at hu
      rw [hu, mul_sub]),
    integral_sub (f := fun u => a₂ u * _) (g := fun u => a₂ u * _)
      (ha₂.integrable_mul hAb₁.1) (ha₂.integrable_mul (memLp_two_sphericalAvgOp hm hr hb₂).1)] at hR
  linarith [abs_sub_le (∫ u, a₁ u * sphericalAvgOp (m + 1) r b₁ u ∂sphereMeasure (m + 1))
    (∫ u, a₂ u * sphericalAvgOp (m + 1) r b₁ u ∂sphereMeasure (m + 1))
    (∫ u, a₂ u * sphericalAvgOp (m + 1) r b₂ u ∂sphereMeasure (m + 1))]

/-- Self-adjointness of `sphericalAvgOp` on `L²(sphereMeasure (m + 1))`. -/
theorem integral_mul_sphericalAvgOp_comm {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1)
    {f g : Euc[m + 1] → ℝ} (hf : MemLp f 2 (sphereMeasure (m + 1)))
    (hg : MemLp g 2 (sphereMeasure (m + 1))) :
    ∫ u, f u * sphericalAvgOp (m + 1) r g u ∂sphereMeasure (m + 1) =
      ∫ u, sphericalAvgOp (m + 1) r f u * g u ∂sphereMeasure (m + 1) := by
  rw [integral_congr_ae (g := fun u => g u * sphericalAvgOp (m + 1) r f u)
    (ae_of_all _ fun _ => mul_comm _ _)]
  refine eq_of_forall_dist_le fun ε hε => ?_
  set M := lpMean (sphereMeasure (m + 1)) 2 f + lpMean (sphereMeasure (m + 1)) 2 g + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (add_nonneg (lpMean_nonneg _ _ _) (lpMean_nonneg _ _ _)) zero_lt_one
  set δ := min 1 (ε / (4 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨NA, A, hA, hfp⟩ := exists_harmonic_sum_L2_approx (Nat.succ_pos m) hf hδ
  obtain ⟨NB, B, hB, hgq⟩ := exists_harmonic_sum_L2_approx (Nat.succ_pos m) hg hδ
  set p : Euc[m + 1] → ℝ := fun u => ∑ j ∈ Finset.range (NA + 1), MvPolynomial.eval u.ofLp (A j)
  set q : Euc[m + 1] → ℝ := fun u => ∑ k ∈ Finset.range (NB + 1), MvPolynomial.eval u.ofLp (B k)
  have hp := memLp_two_harmonic_sum NA A
  have hq := memLp_two_harmonic_sum NB B
  have htri {a b : Euc[m + 1] → ℝ} (ha : MemLp a 2 (sphereMeasure (m + 1)))
      (hb : MemLp b 2 (sphereMeasure (m + 1))) :
      lpMean (sphereMeasure (m + 1)) 2 b ≤
        lpMean (sphereMeasure (m + 1)) 2 a + lpMean (sphereMeasure (m + 1)) 2 (a - b) := by
    have hsym : lpMean (sphereMeasure (m + 1)) 2 (b - a) =
        lpMean (sphereMeasure (m + 1)) 2 (a - b) := by
      simpa only [lpMean_two, Pi.sub_apply] using
        congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun _ => by ring))
    simpa only [Pi.sub_apply, add_sub_cancel, hsym] using lpMean_two_add_le ha (hb.sub ha)
  have h1 := abs_integral_mul_sphericalAvgOp_sub_le hm hr hf hp hg hq
  have h2 := abs_integral_mul_sphericalAvgOp_sub_le hm hr hg hq hf hp
  rw [integral_mul_sphericalAvgOp_harmonic_sum hm hr hA hB] at h1
  rw [abs_sub_comm] at h2
  have hδM : 4 * (δ * M) ≤ ε := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (min_le_right 1 (ε / (4 * M))) hM.le) (by norm_num)).trans_eq (by field_simp [hM.ne'])
  have hpM : lpMean (sphereMeasure (m + 1)) 2 p ≤ M := by
    linarith [htri hf hp, show lpMean (sphereMeasure (m + 1)) 2 (f - p) < δ from hfp,
      min_le_left (1 : ℝ) (ε / (4 * M)), lpMean_nonneg (sphereMeasure (m + 1)) 2 g]
  have hqM : lpMean (sphereMeasure (m + 1)) 2 q ≤ M := by
    linarith [htri hg hq, show lpMean (sphereMeasure (m + 1)) 2 (g - q) < δ from hgq,
      min_le_left (1 : ℝ) (ε / (4 * M)), lpMean_nonneg (sphereMeasure (m + 1)) 2 f]
  rw [Real.dist_eq]
  nlinarith [abs_sub_le (∫ u, f u * sphericalAvgOp (m + 1) r g u ∂sphereMeasure (m + 1))
      (∫ u, q u * sphericalAvgOp (m + 1) r p u ∂sphereMeasure (m + 1))
      (∫ u, g u * sphericalAvgOp (m + 1) r f u ∂sphereMeasure (m + 1)),
    show lpMean (sphereMeasure (m + 1)) 2 (f - p) < δ from hfp,
    show lpMean (sphereMeasure (m + 1)) 2 (g - q) < δ from hgq,
    lpMean_nonneg (sphereMeasure (m + 1)) 2 f, lpMean_nonneg (sphereMeasure (m + 1)) 2 g,
    lpMean_nonneg (sphereMeasure (m + 1)) 2 p, lpMean_nonneg (sphereMeasure (m + 1)) 2 q,
    lpMean_nonneg (sphereMeasure (m + 1)) 2 (f - p),
    lpMean_nonneg (sphereMeasure (m + 1)) 2 (g - q)]

/-- **Swap symmetry of `sphericalPairMeasure m r`**: `(X, Y)` and `(Y, X)` have the same joint
distribution on `S^m × S^m` for all `1 ≤ m` and `|r| ≤ 1`. -/
@[scoped grind =]
theorem sphericalPairMeasure_map_swap {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1) :
    (sphericalPairMeasure m r).map Prod.swap = sphericalPairMeasure m r := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]
  have hmeas {s t : Set Euc[m + 1]} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      (sphericalPairMeasure m r (s ×ˢ t)).toReal =
        ∫ u, s.indicator (fun _ => (1 : ℝ)) u *
          sphericalAvgOp (m + 1) r (t.indicator fun _ => (1 : ℝ)) u ∂sphereMeasure (m + 1) := by
    rw [← integral_sphericalPairMeasure_mul hm hr
      (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _)))
      (memLp_indicator_const 2 ht.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))),
      show (fun p : Euc[m + 1] × Euc[m + 1] => s.indicator (fun _ => (1 : ℝ)) p.1 *
          t.indicator (fun _ => (1 : ℝ)) p.2) = (s ×ˢ t).indicator 1 from funext fun p => by
        by_cases h1 : p.1 ∈ s <;> by_cases h2 : p.2 ∈ t <;> simp [h1, h2],
      integral_indicator_one (hs.prod ht), Measure.real]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    hmeas hB hA, hmeas hA hB, integral_mul_sphericalAvgOp_comm hm hr
      (memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _)))
      (memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _)))]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-! ### Spectral `L²` norm principle and orthogonal `A_0` spectral bound -/

/-- Parseval/Pythagorean identity for finite weighted sums of homogeneous harmonics on
`S^{d - 1}`. -/
theorem integral_sq_weighted_harmonic_sum_sphereMeasure {d N : ℕ} (hd : 1 ≤ d)
    {H : ℕ → MvPolynomial (Fin d) ℝ} (hH : ∀ k ≤ N, (H k).IsHomogeneous k ∧ IsHarmonic (H k))
    (w : ℕ → ℝ) :
    ∫ u, (∑ k ∈ Finset.range (N + 1), w k * MvPolynomial.eval u.ofLp (H k)) ^ 2 ∂sphereMeasure d =
      ∑ k ∈ Finset.range (N + 1), w k ^ 2 *
        ∫ u, MvPolynomial.eval u.ofLp (H k) ^ 2 ∂sphereMeasure d := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hi (j k : ℕ) : Integrable (fun u : Euc[d] => (w j * MvPolynomial.eval u.ofLp (H j)) *
      (w k * MvPolynomial.eval u.ofLp (H k))) (sphereMeasure d) := by
    simpa [map_mul, mul_assoc, mul_left_comm] using
      (integrable_eval_sphereMeasure (H j * H k)).const_mul (w j * w k)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => hi j k, Finset.sum_eq_single j]
  · rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  · intro k hk hkj
    have h1 := hH j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h2 := hH k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [show (∫ u, w j * MvPolynomial.eval u.ofLp (H j) *
          (w k * MvPolynomial.eval u.ofLp (H k)) ∂sphereMeasure d) =
        (w j * w k) * ∫ u, MvPolynomial.eval u.ofLp (H j) *
          MvPolynomial.eval u.ofLp (H k) ∂sphereMeasure d by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ => by ring),
      harmonic_orthogonal_sphereMeasure hd h1.1 h2.1 h1.2 h2.2 hkj.symm, mul_zero]
  · exact fun h => absurd hj h

/-- Spectral `L²` operator norm principle on `S^m`: if `T` is `L²`-Lipschitz and acts as
multiplication by `μ k` on degree-`k` harmonics with `|μ k| ≤ C`, then `‖T f‖₂ ≤ C ‖f‖₂`. -/
theorem spectral_L2_bound_of_eigenvalue_bound {m : ℕ}
    {T : (Euc[m + 1] → ℝ) → Euc[m + 1] → ℝ} {μ : ℕ → ℝ} {C M : ℝ}
    (hμ : ∀ k, |μ k| ≤ C)
    (hmem : ∀ f, MemLp f 2 (sphereMeasure (m + 1)) → MemLp (T f) 2 (sphereMeasure (m + 1)))
    (hsub : ∀ f g, MemLp f 2 (sphereMeasure (m + 1)) → MemLp g 2 (sphereMeasure (m + 1)) →
      lpMean (sphereMeasure (m + 1)) 2 (fun u => T f u - T g u) ≤
        M * lpMean (sphereMeasure (m + 1)) 2 (fun u => f u - g u))
    (hsum : ∀ (N : ℕ) (H : ℕ → MvPolynomial (Fin (m + 1)) ℝ),
      (∀ k ≤ N, (H k).IsHomogeneous k ∧ IsHarmonic (H k)) →
      ∀ᵐ u ∂sphereMeasure (m + 1),
        T (fun v => ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval v.ofLp (H k)) u =
          ∑ k ∈ Finset.range (N + 1), μ k * MvPolynomial.eval u.ofLp (H k))
    {f : Euc[m + 1] → ℝ} (hf : MemLp f 2 (sphereMeasure (m + 1))) :
    lpMean (sphereMeasure (m + 1)) 2 (T f) ≤ C * lpMean (sphereMeasure (m + 1)) 2 f := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hμ 0)
  have hM : 0 ≤ M := by
    have h10 := hsub (fun _ => 1) (fun _ => 0) (memLp_const 1) (memLp_const 0)
    have h1 : lpMean (sphereMeasure (m + 1)) 2 (fun _ : Euc[m + 1] => (1 : ℝ) - 0) = 1 := by
      simp [lpMean_two]
    rw [h1, mul_one] at h10
    exact (lpMean_nonneg _ _ _).trans h10
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (M + C + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨N, H, hH, happrox⟩ := exists_harmonic_sum_L2_approx (Nat.succ_pos m) hf hδ
  let p (u : Euc[m + 1]) : ℝ := ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u.ofLp (H k)
  have hp_mem := memLp_two_harmonic_sum N H
  have hTp : lpMean (sphereMeasure (m + 1)) 2 (T p) ≤ C * lpMean (sphereMeasure (m + 1)) 2 p := by
    rw [lpMean_two, integral_congr_ae ((hsum N H hH).mono fun _ h => congrArg (· ^ 2) h),
      lpMean_two, integral_sq_weighted_harmonic_sum_sphereMeasure (Nat.succ_pos m) hH μ,
      show ∫ u, p u ^ 2 ∂sphereMeasure (m + 1) = ∑ k ∈ Finset.range (N + 1),
        ∫ u, MvPolynomial.eval u.ofLp (H k) ^ 2 ∂sphereMeasure (m + 1) by
          simpa [p] using
            integral_sq_weighted_harmonic_sum_sphereMeasure (Nat.succ_pos m) hH (fun _ => 1),
      ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun _ => sq_nonneg _))
    rw [← sq_abs (μ k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hμ k) 2
  have htri1 : lpMean (sphereMeasure (m + 1)) 2 (T f) ≤
      lpMean (sphereMeasure (m + 1)) 2 (fun u => T f u - T p u) +
        lpMean (sphereMeasure (m + 1)) 2 (T p) := by
    simpa only [sub_add_cancel] using lpMean_two_add_le (f := fun u => T f u - T p u) (g := T p)
      ((hmem f hf).sub (hmem p hp_mem)) (hmem p hp_mem)
  have htri2 : lpMean (sphereMeasure (m + 1)) 2 p ≤
      lpMean (sphereMeasure (m + 1)) 2 f +
        lpMean (sphereMeasure (m + 1)) 2 (fun u => f u - p u) := by
    have hpf : lpMean (sphereMeasure (m + 1)) 2 (fun u => p u - f u) =
        lpMean (sphereMeasure (m + 1)) 2 (fun u => f u - p u) := by
      rw [lpMean_two, lpMean_two]
      exact congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun _ => by ring))
    simpa only [add_sub_cancel, hpf] using
      lpMean_two_add_le (f := f) (g := fun u => p u - f u) hf (hp_mem.sub hf)
  have hsub_bd := (hsub f p hf hp_mem).trans (mul_le_mul_of_nonneg_left happrox.le hM)
  have hε_eq : (M + C) * δ ≤ ε := by
    have : (M + C + 1) * δ = ε := by
      dsimp only [δ]
      field_simp [(by positivity : M + C + 1 ≠ 0)]
    nlinarith [hδ]
  nlinarith

/-- Universal quadratic bound `|G_{k, m + 1}(t)| ≤ t² + (1 - t²) / m` for `1 ≤ m`, `2 ≤ k`,
`|t| ≤ 1`. -/
theorem abs_sphericalGegenbauer_le_sq_add_inv {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {t : ℝ}
    (ht : |t| ≤ 1) :
    |sphericalGegenbauer (m + 1) k t| ≤ t ^ 2 + (1 - t ^ 2) / (m : ℝ) := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, sphericalGegenbauer_eq_integral_complex hm k ht]
  have hx2i : Integrable (fun x : Euc[m] => x ⟨0, hm⟩ ^ 2) (sphereMeasure m) :=
    Integrable.of_bound (by fun_prop) 1 ((ae_norm_eq_one_sphereMeasure hm).mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _)
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x ⟨0, hm⟩).trans_eq hx))
  have hmaj : Integrable (fun x : Euc[m] => t ^ 2 + (1 - t ^ 2) * x ⟨0, hm⟩ ^ 2)
      (sphereMeasure m) := (integrable_const _).add (hx2i.const_mul _)
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) hmaj ?_).trans_eq ?_
  · filter_upwards [ae_norm_eq_one_sphereMeasure hm] with x hx
    set z : ℂ := (t : ℂ) + Complex.I * (√(1 - t ^ 2) * x ⟨0, hm⟩ : ℝ)
    have hz2 : ‖z‖ ^ 2 = t ^ 2 + (1 - t ^ 2) * x ⟨0, hm⟩ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      simp [z, mul_pow, Real.sq_sqrt h1t]
    have hx2 : x ⟨0, hm⟩ ^ 2 ≤ 1 := sq_abs (x ⟨0, hm⟩) ▸ pow_le_one₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x ⟨0, hm⟩).trans_eq hx)
    have hz1 : ‖z‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith)
    rw [norm_pow, show k = 2 + (k - 2) by omega, pow_add, hz2]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz1)
  · rw [integral_add (integrable_const (t ^ 2)) (hx2i.const_mul (1 - t ^ 2)), integral_const,
      integral_const_mul, integral_sphereMeasure_coord_pow_even ⟨0, hm⟩ 1]
    simp [div_eq_mul_inv]

/-- Orthogonal Gegenbauer bound `|G_{k, m + 1}(0)| ≤ 1 / m` for `1 ≤ m` and `1 ≤ k`. -/
theorem abs_sphericalGegenbauer_zero_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    |sphericalGegenbauer (m + 1) k 0| ≤ 1 / (m : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [sphericalGegenbauer_one, abs_zero]
    positivity
  · simpa using abs_sphericalGegenbauer_le_sq_add_inv hm (by omega : 2 ≤ k) (t := 0) (by norm_num)

scoped grind_pattern abs_sphericalGegenbauer_zero_le => sphericalGegenbauer (m + 1) k 0

/-- **Orthogonal spectral bound** (intermediate `L²` contraction bound following
[RegevKlartag2011, Section 5] and [GuruswamiLi2026, Lemma 2.6, p. 8], unrefereed preprint):
`‖A_0 f - E[f]‖₂ ≤ (1 / (n - 1)) ‖f‖₂` for all `n ≥ 2` and `f ∈ L²(S^{n - 1})`. -/
theorem sphericalAvgOp_zero_L2_bound {n : ℕ} (hn : 2 ≤ n) {f : Euc[n] → ℝ}
    (hf : MemLp f 2 (sphereMeasure n)) :
    lpMean (sphereMeasure n) 2
        (fun u => sphericalAvgOp n 0 f u - ∫ x, f x ∂sphereMeasure n) ≤
      (1 / ((n : ℝ) - 1)) * lpMean (sphereMeasure n) 2 f := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by
    push_cast
    ring]
  let T (g : Euc[m + 1] → ℝ) (u : Euc[m + 1]) : ℝ :=
    sphericalAvgOp (m + 1) 0 g u - ∫ x, g x ∂sphereMeasure (m + 1)
  refine spectral_L2_bound_of_eigenvalue_bound (T := T)
    (μ := fun k => if k = 0 then 0 else sphericalGegenbauer (m + 1) k 0)
    (C := 1 / (m : ℝ)) (M := 2)
    (fun k => by
      split_ifs with hk
      · simp
      · exact abs_sphericalGegenbauer_zero_le hm (Nat.pos_of_ne_zero hk))
    (fun g hg => (memLp_two_sphericalAvgOp hm (by norm_num) hg).1.sub (memLp_const _))
    (fun a b ha hb => ?_) (fun N H hH => ?_) hf
  · have h1 : lpMean (sphereMeasure (m + 1)) 2
        (fun u => sphericalAvgOp (m + 1) 0 a u - sphericalAvgOp (m + 1) 0 b u) ≤
        lpMean (sphereMeasure (m + 1)) 2 (a - b) := by
      rw [lpMean_two, integral_congr_ae ((sphericalAvgOp_sub_ae hm (by norm_num) ha hb).symm.mono
        fun _ h => congrArg (· ^ 2) h), ← lpMean_two]
      exact (memLp_two_sphericalAvgOp hm (by norm_num) (ha.sub hb)).2
    have h2 : lpMean (sphereMeasure (m + 1)) 2
        (fun _ => -(∫ x, a x ∂sphereMeasure (m + 1) - ∫ x, b x ∂sphereMeasure (m + 1))) ≤
        lpMean (sphereMeasure (m + 1)) 2 (a - b) := by
      rw [lpMean_two, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, neg_sq,
        Real.sqrt_sq_eq_abs, ← integral_sub (ha.integrable one_le_two) (hb.integrable one_le_two)]
      simpa [lpMean_two] using abs_integral_mul_le_lpMean_two (memLp_const (1 : ℝ)) (ha.sub hb)
    have htri := lpMean_two_add_le
      (f := fun u => sphericalAvgOp (m + 1) 0 a u - sphericalAvgOp (m + 1) 0 b u)
      (g := fun _ => -(∫ x, a x ∂sphereMeasure (m + 1) - ∫ x, b x ∂sphereMeasure (m + 1)))
      ((memLp_two_sphericalAvgOp hm (by norm_num) ha).1.sub
        (memLp_two_sphericalAvgOp hm (by norm_num) hb).1) (memLp_const _)
    rw [show (fun u => T a u - T b u) = fun u => (sphericalAvgOp (m + 1) 0 a u -
        sphericalAvgOp (m + 1) 0 b u) + -(∫ x, a x ∂sphereMeasure (m + 1) -
          ∫ x, b x ∂sphereMeasure (m + 1)) from funext fun _ => by
        dsimp only [T]
        ring]
    change lpMean (sphereMeasure (m + 1)) 2 _ ≤ 2 * lpMean (sphereMeasure (m + 1)) 2 (a - b)
    linarith
  · filter_upwards [ae_norm_eq_one_sphereMeasure (by omega)] with u hu
    dsimp only [T]
    have hsum_int : ∫ x, (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval x.ofLp (H k))
        ∂sphereMeasure (m + 1) = MvPolynomial.eval u.ofLp (H 0) := by
      simpa using integral_weighted_harmonic_sum_sphereMeasure (by omega) hH (fun _ => 1) u
    rw [sphericalAvgOp_harmonic_sum hm (by norm_num) hH hu, hsum_int, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp

/-! ### Inline boundary checks -/

private example {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    lpMean (sphereMeasure n) 2 (fun u => sphericalAvgOp n 0 (fun _ => c) u -
      ∫ x, (fun _ => c) x ∂sphereMeasure n) ≤
      (1 / ((n : ℝ) - 1)) * lpMean (sphereMeasure n) 2 (fun _ => c) :=
  sphericalAvgOp_zero_L2_bound hn (memLp_const c)

private example {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1) :
    (sphericalPairMeasure m r).map Prod.swap = sphericalPairMeasure m r := by grind

private example {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    |sphericalGegenbauer (m + 1) k 0| ≤ 1 / (m : ℝ) := by grind

end Cslib.Probability.ReverseHypercontractivity
