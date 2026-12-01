/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/BoundedReal.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Feedback
public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The bounded-real lemma (soundness)

For an `LTISystem` `ẋ = A x + B u`, `y = C x + D u`, a real `n × n` matrix `P` and a real `γ²`,
the **bounded-real matrix** (`LTISystem.boundedRealMatrix`) is the block matrix

  `M = [[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]`

indexed by `n ⊕ m`. It is symmetric when `P = Pᵀ`, as in the bounded-real lemma; for a
nonsymmetric `P` the off-diagonal blocks need not be transposes of each other, and the definition
does not impose symmetry. Its quadratic form at `(x, u)` is
`ẋᵀ P x + xᵀ P ẋ + ‖y‖² - γ² ‖u‖²` with `ẋ = A x + B u` and `y = C x + D u`
(`LTISystem.dotProduct_boundedRealMatrix_mulVec`), so `M ⪯ 0` is the *dissipation inequality*
`d/dt (xᵀ P x) ≤ γ² ‖u‖² - ‖y‖²` for the storage function `xᵀ P x` and the supply rate
`γ² ‖u‖² - ‖y‖²` (`LTISystem.dissipation_le`). All norms here are Euclidean.

## Frequency domain

At `s = i ω` with `i ω I - A` invertible, let `x = (s I - A)⁻¹ B v` for a complex input phasor
`v`, so that `s x = A x + B v` and `H(s) v = C x + D v`. The real and imaginary parts `(a, c)` and
`(b, d)` of `(x, v)` satisfy `A a + B c = -ω b` and `A b + B d = ω a`; adding the dissipation
inequality at both, the storage terms cancel and `‖H(i ω) v‖² ≤ γ² ‖v‖²`
(`LTISystem.sq_norm_transferFunction_mulVec_le`). In the `ℓ²` operator (spectral) norm of the
scoped instance `Matrix.Norms.L2Operator` this is `‖H(i ω)‖ ≤ γ`
(`LTISystem.norm_transferFunction_le_of_isUnit`), and for a Hurwitz `A` it holds at every real
`ω` (`LTISystem.norm_transferFunction_le`). The frequency-domain bound uses neither `P ⪰ 0` nor
the symmetry of `P`.

**Scope: the imaginary axis.** These bounds are stated on the boundary `s = i ω`, `ω` real, of
the right half-plane: `sup_ω ‖H(i ω)‖ ≤ γ`. [BoydElGhaouiFeronBalakrishnan1994], §2.7.3, p. 27,
defines `‖H‖∞ = sup {‖H(s)‖ | Re s > 0}` and mentions the plot of `‖H(i ω)‖` against `ω`
separately, as a graphical check. For a Hurwitz `A` the two suprema agree by the maximum principle
on the half-plane, but that step is not formalized here; the open half-plane form of the bound
is not proved.

## Time domain

With `P ⪰ 0` and zero initial state, integrating the dissipation inequality along a solution on
`[0, T]` driven by a continuous input gives the truncated `L²` gain bound
`∫₀ᵀ ‖y‖² ≤ γ² ∫₀ᵀ ‖u‖²` (`LTISystem.integral_output_le`), with no stability hypothesis. On
`[0, ∞)`, a square-integrable input then has a square-integrable output with
`∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²`, i.e. `‖y‖₂ ≤ γ ‖u‖₂`
(`LTISystem.integrableOn_Ioi_and_integral_output_le`).

## The converse (not formalized)

The bounded-real lemma is an equivalence. In the form of
[BoydElGhaouiFeronBalakrishnan1994], §2.7.3, LMI (2.39), pp. 26–27 (normalized to `γ = 1`, with
`A` stable and `(A, B, C)` minimal, and the variable `P = Pᵀ`), `P > 0` with `M ≤ 0` is feasible
iff the system is nonexpansive, `∫₀ᵀ ‖y‖² ≤ ∫₀ᵀ ‖u‖²` from `x(0) = 0`, iff
`H(s)* H(s) ≤ I` for `Re s > 0`. Only the soundness direction is proved here, for the possibly
singular `P ⪰ 0`, without minimality, and on the imaginary axis (see above), so a failed search
for `P` refutes nothing; a refutation is a frequency and input phasor with `‖H(i ω) v‖ > γ ‖v‖`
(`Cslib.LinearAlgebra.GainWitness`). The converse (the Kalman–Yakubovich–Popov lemma: under the
gain bound, a real symmetric storage matrix `P` satisfying the LMI exists) is known but not
formalized.

## References

* [BoydElGhaouiFeronBalakrishnan1994], §2.7.3 "The bounded-real lemma", LMI (2.39),
  pp. 26–27; §6.3.2 "L2 and RMS gains", (6.51) and (6.52), p. 91: integrating the dissipation
  inequality `dV/dt + zᵀz - γ² wᵀw ≤ 0` from `x(0) = 0` and using `V(x(T)) ≥ 0` bounds the `L²`
  gain by `γ`, which is `LTISystem.integral_output_le` (there with `D = 0` and `P ≻ 0`).

## Main definitions

* `LTISystem.boundedRealMatrix`

## Main results

* `LTISystem.dotProduct_boundedRealMatrix_mulVec`, `LTISystem.dissipation_le`
* `LTISystem.sq_norm_transferFunction_mulVec_le`, `LTISystem.norm_transferFunction_le_of_isUnit`
* `LTISystem.norm_transferFunction_le`: the bounded-real lemma, soundness direction, on the
  imaginary axis.
* `LTISystem.integral_output_le`, `LTISystem.integrableOn_Ioi_and_integral_output_le`: the
  `L²` gain for zero initial state.
-/

public section

open Set Matrix Complex MeasureTheory Filter

namespace LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
  (S : LTISystem n m p)

/-- The **bounded-real matrix** `[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]` of
`S` for a storage matrix `P` and a squared gain `γsq = γ²`. -/
@[expose] def boundedRealMatrix (P : Matrix n n ℝ) (γsq : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (S.Aᵀ * P + P * S.A + S.Cᵀ * S.C) (P * S.B + S.Cᵀ * S.D)
    (S.Bᵀ * P + S.Dᵀ * S.C) (S.Dᵀ * S.D - γsq • 1)

omit [DecidableEq n] in
/-- **The quadratic form of the bounded-real matrix.** At `(x, u)`, with `ẋ = A x + B u` and
`y = C x + D u`, it is `ẋᵀ P x + xᵀ P ẋ + ‖y‖² - γ² ‖u‖²`. -/
theorem dotProduct_boundedRealMatrix_mulVec (P : Matrix n n ℝ) (γsq : ℝ) (x : n → ℝ)
    (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (S.boundedRealMatrix P γsq *ᵥ Sum.elim x u) =
      (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) +
        (S.C *ᵥ x + S.D *ᵥ u) ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u) - γsq * (u ⬝ᵥ u) := by
  rw [boundedRealMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, sub_mulVec, mulVec_add,
    ← mulVec_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, dotProduct_transpose_mulVec,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct_comm]
  ring

variable {S} {P : Matrix n n ℝ} {γsq : ℝ}

omit [DecidableEq n] in
/-- **The dissipation inequality.** If the bounded-real matrix is negative semidefinite, then for
all `x` and `u`, with `ẋ = A x + B u` and `y = C x + D u`,
`ẋᵀ P x + xᵀ P ẋ + ‖y‖² ≤ γ² ‖u‖²`: the storage `xᵀ P x` grows at most at the supply rate
`γ² ‖u‖² - ‖y‖²`. -/
theorem dissipation_le (hM : (-S.boundedRealMatrix P γsq).PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) +
      (S.C *ᵥ x + S.D *ᵥ u) ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u) ≤ γsq * (u ⬝ᵥ u) := by
  have h := hM.dotProduct_mulVec_nonneg (Sum.elim x u)
  rw [star_trivial, neg_mulVec, dotProduct_neg, S.dotProduct_boundedRealMatrix_mulVec] at h
  linarith

/-! ### Frequency domain -/

omit [DecidableEq n] in
private theorem re_map_mulVec {k l : Type*} [Fintype l] (M : Matrix k l ℝ) (z : l → ℂ) (i : k) :
    ((M.map (algebraMap ℝ ℂ) *ᵥ z) i).re = (M *ᵥ fun j => (z j).re) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

omit [DecidableEq n] in
private theorem im_map_mulVec {k l : Type*} [Fintype l] (M : Matrix k l ℝ) (z : l → ℂ) (i : k) :
    ((M.map (algebraMap ℝ ℂ) *ᵥ z) i).im = (M *ᵥ fun j => (z j).im) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

omit [DecidableEq n] in
/-- The squared Euclidean norm of a complex vector is that of its real part plus that of its
imaginary part. -/
private theorem sq_norm_toLp {k : Type*} [Fintype k] (z : k → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 =
      (fun j => (z j).re) ⬝ᵥ (fun j => (z j).re) + (fun j => (z j).im) ⬝ᵥ (fun j => (z j).im) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.sq_norm, normSq_apply, dotProduct,
    ← Finset.sum_add_distrib]

/-- **Frequency-domain gain from the dissipation inequality.** If the bounded-real matrix is
negative semidefinite and `i ω I - A` is invertible, then `‖H(i ω) v‖² ≤ γ² ‖v‖²` for every
complex input phasor `v`, in the Euclidean norm. Neither `P ⪰ 0` nor stability is needed. -/
theorem sq_norm_transferFunction_mulVec_le (hM : (-S.boundedRealMatrix P γsq).PosSemidef)
    {ω : ℝ} (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ)))
    (v : m → ℂ) :
    ‖WithLp.toLp 2 (S.transferFunction (ω * I) *ᵥ v)‖ ^ 2 ≤ γsq * ‖WithLp.toLp 2 v‖ ^ 2 := by
  set K := ((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ)
  set z := K⁻¹ *ᵥ (S.B.map (algebraMap ℝ ℂ) *ᵥ v)
  have hKz : K *ᵥ z = S.B.map (algebraMap ℝ ℂ) *ᵥ v := by
    rw [mulVec_mulVec, mul_nonsing_inv K ((isUnit_iff_isUnit_det K).1 hω), one_mulVec]
  have hH : S.transferFunction (ω * I) *ᵥ v =
      S.C.map (algebraMap ℝ ℂ) *ᵥ z + S.D.map (algebraMap ℝ ℂ) *ᵥ v := by
    rw [transferFunction, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  set a : n → ℝ := fun j => (z j).re
  set b : n → ℝ := fun j => (z j).im
  set c : m → ℝ := fun j => (v j).re
  set d : m → ℝ := fun j => (v j).im
  -- the state equation `i ω z = A z + B v`, split into real and imaginary parts
  have hz : ∀ i, (ω : ℂ) * I * z i =
      (S.A.map (algebraMap ℝ ℂ) *ᵥ z) i + (S.B.map (algebraMap ℝ ℂ) *ᵥ v) i := by
    intro i
    have := congrFun hKz i
    simp only [K, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [← this]
    ring
  have h₁ : S.A *ᵥ a + S.B *ᵥ c = -ω • b := by
    ext i
    have := congrArg Complex.re (hz i)
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, mul_im,
      zero_mul, add_zero, zero_sub, add_re, re_map_mulVec] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
    linarith
  have h₂ : S.A *ᵥ b + S.B *ᵥ d = ω • a := by
    ext i
    have := congrArg Complex.im (hz i)
    simp only [mul_im, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      zero_mul, add_zero, zero_add, add_im, im_map_mulVec] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a]
    linarith
  have hre : (fun j => ((S.transferFunction (ω * I) *ᵥ v) j).re) = S.C *ᵥ a + S.D *ᵥ c := by
    ext i; rw [hH]; simp only [Pi.add_apply, add_re, re_map_mulVec]; rfl
  have him : (fun j => ((S.transferFunction (ω * I) *ᵥ v) j).im) = S.C *ᵥ b + S.D *ᵥ d := by
    ext i; rw [hH]; simp only [Pi.add_apply, add_im, im_map_mulVec]; rfl
  have e₁ := dissipation_le hM a c
  have e₂ := dissipation_le hM b d
  rw [h₁] at e₁
  rw [h₂] at e₂
  simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at e₁ e₂
  rw [sq_norm_toLp, sq_norm_toLp, hre, him]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Operator-norm gain at one frequency.** If the bounded-real matrix for `γ²` is negative
semidefinite, `0 ≤ γ` and `i ω I - A` is invertible, then `‖H(i ω)‖ ≤ γ` in the `ℓ²` operator
norm. -/
theorem norm_transferFunction_le_of_isUnit {γ : ℝ}
    (hM : (-S.boundedRealMatrix P (γ ^ 2)).PosSemidef) (hγ : 0 ≤ γ) {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) :
    ‖S.transferFunction (ω * I)‖ ≤ γ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hγ fun x => ?_
  have h := sq_norm_transferFunction_mulVec_le hM hω x.ofLp
  rw [WithLp.toLp_ofLp, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _)) two_ne_zero).1
    (by simpa [toLpLin_apply] using h)

open scoped Matrix.Norms.L2Operator in
/-- **The bounded-real lemma, soundness direction, on the imaginary axis.** Let `A` be Hurwitz and
let the bounded-real matrix `[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]` be
negative semidefinite, with `0 ≤ γ`. Then `‖H(i ω)‖ ≤ γ` in the `ℓ²` operator norm for every real
`ω`, i.e. `sup_ω ‖H(i ω)‖ ≤ γ`. The bound is stated on the boundary `s = i ω` only; the supremum
over `Re s > 0` used to define `‖H‖∞` in [BoydElGhaouiFeronBalakrishnan1994], §2.7.3, is not
treated here. The usual hypothesis `P ⪰ 0` is not needed for this conclusion; it is needed for
the time-domain form `LTISystem.integral_output_le`. -/
theorem norm_transferFunction_le (hA : S.A.IsHurwitz) {γ : ℝ}
    (hM : (-S.boundedRealMatrix P (γ ^ 2)).PosSemidef) (hγ : 0 ≤ γ) (ω : ℝ) :
    ‖S.transferFunction (ω * I)‖ ≤ γ :=
  norm_transferFunction_le_of_isUnit hM hγ
    (isUnit_smul_one_sub_map_of_isHurwitz hA (by simp))

/-! ### Time domain -/

omit [DecidableEq n] in
private theorem continuousOn_dotProduct {k : Type*} [Fintype k] {f g : ℝ → k → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t => f t ⬝ᵥ g t) s :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hf.prodMk hg)

omit [DecidableEq n] in
private theorem continuousOn_mulVec {k l : Type*} [Fintype l] (M : Matrix k l ℝ)
    {f : ℝ → l → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun t => M *ᵥ f t) s :=
  ((continuous_const (y := M)).matrix_mulVec continuous_id).comp_continuousOn hf

omit [DecidableEq n] in
/-- **Truncated `L²` gain.** If `P ⪰ 0` and the bounded-real matrix is negative semidefinite,
then every solution on `[0, T]` from the zero initial state, driven by an input continuous on
`[0, T]`, satisfies `∫₀ᵀ ‖y‖² ≤ γ² ∫₀ᵀ ‖u‖²` for the output `y = C x + D u`, with Euclidean
norms written as dot products. No stability hypothesis is needed. -/
theorem integral_output_le (hP : P.PosSemidef) (hM : (-S.boundedRealMatrix P γsq).PosSemidef)
    {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : S.IsSolutionOn u x (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hx₀ : x 0 = 0) :
    ∫ t in 0..T, (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t) ≤
      γsq * ∫ t in 0..T, u t ⬝ᵥ u t := by
  set w : ℝ → n → ℝ := fun t => S.A *ᵥ x t + S.B *ᵥ u t
  set V' : ℝ → ℝ := fun t => w t ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ w t)
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hwc : ContinuousOn w (Icc 0 T) :=
    (continuousOn_mulVec _ hxc).add (continuousOn_mulVec _ hu)
  have hyc : ContinuousOn (fun t => S.C *ᵥ x t + S.D *ᵥ u t) (Icc 0 T) :=
    (continuousOn_mulVec _ hxc).add (continuousOn_mulVec _ hu)
  have hV'c : ContinuousOn V' (Icc 0 T) :=
    (continuousOn_dotProduct hwc (continuousOn_mulVec _ hxc)).add
      (continuousOn_dotProduct hxc (continuousOn_mulVec _ hwc))
  -- the storage `xᵀ P x` has derivative `V'`
  have hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => x τ ⬝ᵥ (P *ᵥ x τ)) (V' t) (Icc 0 T) t := by
    intro t ht
    have hxi : ∀ i, HasDerivWithinAt (fun τ => x τ i) (w t i) (Icc 0 T) t :=
      hasDerivWithinAt_pi.1 (hx t ht)
    have hyi : ∀ i, HasDerivWithinAt (fun τ => (P *ᵥ x τ) i) ((P *ᵥ w t) i) (Icc 0 T) t :=
      fun i => HasDerivWithinAt.fun_sum fun j _ => (hxi j).const_mul (P i j)
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hxi i).mul (hyi i)
    refine h.congr_deriv ?_
    simp only [V', dotProduct, ← Finset.sum_add_distrib]
  have hftc : ∫ t in 0..T, V' t = x T ⬝ᵥ (P *ᵥ x T) - x 0 ⬝ᵥ (P *ᵥ x 0) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (fun t ht => (hV t ht).continuousWithinAt)
      (fun t ht => ((hV t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
      (hV'c.intervalIntegrable_of_Icc (μ := volume) hT)
  have hyy := (continuousOn_dotProduct hyc hyc).intervalIntegrable_of_Icc (μ := volume) hT
  have huu := (continuousOn_dotProduct hu hu).intervalIntegrable_of_Icc (μ := volume) hT
  have hmono : ∫ t in 0..T, ((S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t) -
      γsq * (u t ⬝ᵥ u t)) ≤ ∫ t in 0..T, -V' t :=
    intervalIntegral.integral_mono_on hT (hyy.sub (huu.const_mul γsq))
      (hV'c.intervalIntegrable_of_Icc (μ := volume) hT).neg
      fun t _ => by linarith [dissipation_le hM (x t) (u t)]
  rw [intervalIntegral.integral_sub hyy (huu.const_mul γsq), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_neg, hftc, hx₀, mulVec_zero, dotProduct_zero] at hmono
  have hPT := hP.dotProduct_mulVec_nonneg (x T)
  rw [star_trivial] at hPT
  linarith

omit [DecidableEq n] in
/-- **`L²` gain on `[0, ∞)`.** If `P ⪰ 0`, the bounded-real matrix is negative semidefinite and
`0 ≤ γ²`, then for every solution on `[0, ∞)` from the zero initial state, driven by an input
continuous on `[0, ∞)` with `∫₀^∞ ‖u‖² < ∞`, the output `y = C x + D u` is square-integrable on
`(0, ∞)` and `∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²`, that is `‖y‖₂ ≤ γ ‖u‖₂`. -/
theorem integrableOn_Ioi_and_integral_output_le (hP : P.PosSemidef)
    (hM : (-S.boundedRealMatrix P γsq).PosSemidef) (hγ : 0 ≤ γsq) {u : ℝ → m → ℝ}
    {x : ℝ → n → ℝ} (hx : S.IsSolutionOn u x (Ici 0)) (hu : ContinuousOn u (Ici 0))
    (hx₀ : x 0 = 0) (hu₂ : IntegrableOn (fun t => u t ⬝ᵥ u t) (Ioi 0)) :
    IntegrableOn (fun t => (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t)) (Ioi 0) ∧
      ∫ t in Ioi 0, (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t) ≤
        γsq * ∫ t in Ioi 0, u t ⬝ᵥ u t := by
  set f : ℝ → ℝ := fun t => (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t)
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    simpa [f, star_trivial] using dotProduct_star_self_nonneg (S.C *ᵥ x t + S.D *ᵥ u t)
  have hu0 : ∀ t, 0 ≤ u t ⬝ᵥ u t := fun t => by
    simpa [star_trivial] using dotProduct_star_self_nonneg (u t)
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousWithinAt
  have hfc : ContinuousOn f (Ici 0) :=
    continuousOn_dotProduct ((continuousOn_mulVec _ hxc).add (continuousOn_mulVec _ hu))
      ((continuousOn_mulVec _ hxc).add (continuousOn_mulVec _ hu))
  -- the truncated bound, against the whole input energy
  have hT : ∀ T, 0 ≤ T → ∫ t in 0..T, f t ≤ γsq * ∫ t in Ioi 0, u t ⬝ᵥ u t := fun T hT0 => by
    refine (integral_output_le hP hM hT0 (hx.mono Icc_subset_Ici_self)
      (hu.mono Icc_subset_Ici_self) hx₀).trans (mul_le_mul_of_nonneg_left ?_ hγ)
    rw [intervalIntegral.integral_of_le hT0]
    exact setIntegral_mono_set hu₂ (Eventually.of_forall hu0)
      (Eventually.of_forall fun _ ht => Ioc_subset_Ioi_self ht)
  have hloc : ∀ T : ℝ, IntegrableOn f (Ioc 0 T) := fun T =>
    ((hfc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint : IntegrableOn f (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (γsq * ∫ t in Ioi 0, u t ⬝ᵥ u t) 0 hloc tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact hT T hT0
  refine ⟨hint, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
  exact hT T hT0

end LTISystem
