/-
Copyright (c) 2026 The Tau Ceti contributors, 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Matthew Doty
-/
module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Function/Jacobian.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Weighted area inequalities with multiplicity for holomorphic maps

A holomorphic map `f` of an open set `Ω ⊆ ℂ` that takes each value at most `d` times stretches
area by `‖f'‖ ^ 2` and covers each point of its image at most `d` times. So for every
nonnegative weight `g`,

  `∫⁻ z in Ω, ‖deriv f z‖ₑ ^ 2 * g (f z) ≤ d * ∫⁻ w, g w`

(`lintegral_enorm_deriv_sq_mul_comp_le`). If `p` and `q` have degree at most `d` and the quotient
is nonconstant off the zeros of `q`, every fibre there has at most `d` points. For nonzero `q`,
its zeros form a null set. A zero denominator polynomial gives the constant zero function, and
a quotient constant off the zeros has derivative zero there. Thus the inequality holds over all
of `ℂ` for each quotient (`lintegral_enorm_deriv_sq_mul_comp_div_le`).

For the condenser capacity application (#10482, milestone 6), choosing `g = ‖∇v‖ ^ 2` bounds
the weighted integral `∫⁻ z, ‖f' z‖ₑ ^ 2 * g (f z)` by `d` times the Dirichlet energy of `v`.
The condenser pull-back also needs a smooth extension at poles and admissibility at infinity,
where the extended test function must equal `1` outside a large disc.
In the language of extremal length, the same inequality with `g = ρ ^ 2` bounds the area of the
pulled-back metric `ρ (f z) * ‖f' z‖` by `d` times that of `ρ`.

## Main results

* `ContinuousLinearMap.det_restrictScalars_smulRight_one`: multiplication by `c : ℂ`, read as a
  real-linear map of the plane, has determinant `‖c‖ ^ 2`.
* `Complex.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`: change of variables for a holomorphic
  injection.
* `Complex.lintegral_enorm_deriv_sq_mul_comp_le`: the weighted area inequality for a
  holomorphic map with fibres of size at most `d`.
* `Polynomial.lintegral_enorm_deriv_sq_mul_comp_div_le`: the same over all of `ℂ` for the
  quotient of two polynomials of degree at most `d`.

## Implementation notes

The determinant formula and the change of variables for a holomorphic injection follow
`ContinuousLinearMap.det_restrictScalars_smulRight_one` in Tau Ceti's
[`Analysis/Complex/Determinant`](https://github.com/TauCetiProject/TauCeti/blob/32819c6c3c7255b1a891cb44bc195bdf59da7a46/TauCeti/Analysis/Complex/Determinant.lean)
and `TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul` with its helpers in
[`Analysis/Complex/Conformal/Area`](https://github.com/TauCetiProject/TauCeti/blob/32819c6c3c7255b1a891cb44bc195bdf59da7a46/TauCeti/Analysis/Complex/Conformal/Area.lean)
(Apache 2.0, by the Tau Ceti contributors). Tau Ceti proves the determinant formula from
`LinearMap.det_restrictScalars_eq_normSq`, which this library's Mathlib does not have; here it
comes from `LinearMap.det_restrictScalars` and `Algebra.norm_complex_apply`.

The multiplicity version does not remove the critical points as a finite set: the integrand
vanishes where `deriv f = 0`, so only the open set where `f` is locally injective matters. That
set is covered by countably many open sets on which `f` is injective (Lindelöf), which are then
made disjoint with `disjointed`. A point `w` lies in the image of at most `d` of the disjoint
pieces, because their preimages of `w` are distinct points of the fibre.

The fibre count uses `∀ w, p - C w * q ≠ 0`.
`Polynomial.forall_sub_C_mul_ne_zero_of_eval_div_ne` derives this condition from two distinct
quotient values at points where the denominator is nonzero.
-/

public section

open MeasureTheory Set Filter Topology Polynomial Function
open scoped ENNReal

namespace ContinuousLinearMap

/-- **The Jacobian of a complex dilation-rotation.** Multiplication by `c : ℂ`, read as an
`ℝ`-linear map of the plane, has determinant `‖c‖ ^ 2`. -/
theorem det_restrictScalars_smulRight_one (c : ℂ) :
    ((smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [det, coe_restrictScalars, LinearMap.det_restrictScalars, ← det,
    det_smulRight, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  simp

end ContinuousLinearMap

namespace Complex

variable {f : ℂ → ℂ} {s Ω : Set ℂ}

/-- At each point of `s` where `f` is complex differentiable, the real derivative of `f` within
`s` is multiplication by `deriv f z`. -/
private theorem hasFDerivWithinAt_smulRight_deriv (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∀ z ∈ s, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) s z :=
  fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- The real Jacobian of a holomorphic map, as an extended nonnegative real, is `‖f'‖ₑ ^ 2`. -/
private theorem ofReal_abs_det_smulRight_one (c : ℂ) :
    ENNReal.ofReal
        |((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det| = ‖c‖ₑ ^ 2 := by
  rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, abs_of_nonneg (by positivity),
    ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Change of variables for a holomorphic injection.** Integrating over the image `f '' s` is
integrating the pulled-back weight against the area distortion `‖deriv f z‖ ^ 2` over `s`. -/
theorem lintegral_image_eq_lintegral_enorm_deriv_sq_mul (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hs : MeasurableSet s) (hinj : InjOn f s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in f '' s, g w = ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 * g (f z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (hasFDerivWithinAt_smulRight_deriv hf) hinj g]
  exact lintegral_congr fun z => by rw [ofReal_abs_det_smulRight_one]

/-- A holomorphic map is injective on an open neighbourhood of each point where its derivative
does not vanish. -/
private theorem exists_isOpen_injOn_of_deriv_ne_zero (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {z : ℂ} (hz : z ∈ Ω) (hz' : deriv f z ≠ 0) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ InjOn f V := by
  have hs : HasStrictDerivAt f (deriv f z) z :=
    (hf.analyticAt (hΩ.mem_nhds hz)).hasStrictDerivAt
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hs.eventually_left_inverse hz') (hΩ.mem_nhds hz))
  have hleft : LeftInvOn (hs.localInverse f (deriv f z) z hz') f V :=
    fun x hx => (hV hx).1
  exact ⟨V, hVo, hzV, fun x hx => (hV hx).2, hleft.injOn⟩

/-- A holomorphic map of an open set is injective on each of countably many pairwise disjoint
measurable pieces whose union contains every point where the derivative does not vanish. -/
private theorem exists_disjoint_injOn_cover (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    ∃ t : ℕ → Set ℂ, (∀ n, MeasurableSet (t n)) ∧ Pairwise (Disjoint on t) ∧
      (∀ n, t n ⊆ Ω) ∧ (∀ n, InjOn f (t n)) ∧ {z ∈ Ω | deriv f z ≠ 0} ⊆ ⋃ n, t n := by
  set P : Set (Set ℂ) := {V | IsOpen V ∧ V ⊆ Ω ∧ InjOn f V}
  obtain ⟨T, hTc, hTP, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable P fun V hV => hV.1
  have hP0 : (∅ : Set ℂ) ∈ P := ⟨isOpen_empty, empty_subset _, injOn_empty _⟩
  obtain ⟨v, hv⟩ := (hTc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hvP (n : ℕ) : v n ∈ P := (insert_subset hP0 hTP) (hv ▸ mem_range_self n)
  refine ⟨disjointed v, fun n => MeasurableSet.disjointed (fun i => (hvP i).1.measurableSet) n,
    disjoint_disjointed v, fun n => (disjointed_subset v n).trans (hvP n).2.1,
    fun n => (hvP n).2.2.mono (disjointed_subset v n), ?_⟩
  rintro z ⟨hz, hz'⟩
  obtain ⟨V, hVo, hzV, hVΩ, hVinj⟩ := exists_isOpen_injOn_of_deriv_ne_zero hΩ hf hz hz'
  have hzP : z ∈ ⋃₀ P := ⟨V, ⟨hVo, hVΩ, hVinj⟩, hzV⟩
  rwa [iUnion_disjointed, ← sUnion_range, ← hv, sUnion_insert, empty_union, hTU]

/-- If the sets `t n` are pairwise disjoint and every fibre `{z ∈ Ω | f z = w}` has at most `d`
points, then `w` lies in at most `d` of the images `f '' t n`. -/
private theorem tsum_indicator_image_le {t : ℕ → Set ℂ} (ht : Pairwise (Disjoint on t))
    (htΩ : ∀ n, t n ⊆ Ω) {d : ℕ} (hfib : ∀ w, {z ∈ Ω | f z = w}.encard ≤ d)
    (g : ℂ → ℝ≥0∞) (w : ℂ) :
    ∑' n, (f '' t n).indicator g w ≤ d * g w := by
  classical
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  set I := (Finset.range N).filter fun n => w ∈ f '' t n
  have hsum : ∑ n ∈ Finset.range N, (f '' t n).indicator g w = I.card * g w := by
    simp [I, Set.indicator, Finset.sum_ite, nsmul_eq_mul]
  rw [hsum]
  gcongr
  -- choose a preimage of `w` in each piece that hits it
  let z : ℕ → ℂ := fun n => if h : w ∈ f '' t n then h.choose else 0
  have hz : ∀ n ∈ I, z n ∈ t n ∧ f (z n) = w := fun n hn => by
    have h := (Finset.mem_filter.mp hn).2
    simp only [z, h, ↓reduceDIte]
    exact h.choose_spec
  have hmaps : MapsTo z (I : Set ℕ) {x ∈ Ω | f x = w} := fun n hn =>
    ⟨htΩ n (hz n hn).1, (hz n hn).2⟩
  have hinj : InjOn z (I : Set ℕ) := fun m hm n hn hmn => by
    by_contra hne
    exact (ht hne).ne_of_mem (hz m hm).1 (hz n hn).1 hmn
  have := (encard_le_encard_of_injOn hmaps hinj).trans (hfib w)
  rw [encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

/-- **Weighted area inequality with multiplicity.** If `f` is holomorphic on an open set `Ω`
and takes each value at most `d` times on `Ω`, then for every nonnegative weight `g`,
`∫⁻ z in Ω, ‖deriv f z‖ₑ ^ 2 * g (f z) ≤ d * ∫⁻ w, g w`. -/
theorem lintegral_enorm_deriv_sq_mul_comp_le (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {d : ℕ} (hfib : ∀ w, {z ∈ Ω | f z = w}.encard ≤ d) {g : ℂ → ℝ≥0∞} :
    ∫⁻ z in Ω, ‖deriv f z‖ₑ ^ 2 * g (f z) ≤ d * ∫⁻ w, g w := by
  obtain ⟨t, htm, htd, htΩ, htinj, hcov⟩ := exists_disjoint_injOn_cover hΩ hf
  set U := ⋃ n, t n
  have hdiff : ∀ n, ∀ z ∈ t n, DifferentiableAt ℂ f z := fun n z hz =>
    hf.differentiableAt (hΩ.mem_nhds (htΩ n hz))
  have himage (n : ℕ) : MeasurableSet (f '' t n) :=
    (htm n).image_of_continuousOn_injOn (hf.continuousOn.mono (htΩ n)) (htinj n)
  -- outside the pieces the derivative vanishes, so the integrand lives on `U`
  have hind : ∀ z ∈ Ω, ‖deriv f z‖ₑ ^ 2 * g (f z) =
      U.indicator (fun z => ‖deriv f z‖ₑ ^ 2 * g (f z)) z := fun z hz => by
    by_cases h : z ∈ U
    · rw [indicator_of_mem h]
    · have : deriv f z = 0 := by
        by_contra h'
        exact h (hcov ⟨hz, h'⟩)
      rw [indicator_of_notMem h, this]
      simp
  calc ∫⁻ z in Ω, ‖deriv f z‖ₑ ^ 2 * g (f z)
      = ∫⁻ z in Ω, U.indicator (fun z => ‖deriv f z‖ₑ ^ 2 * g (f z)) z :=
        setLIntegral_congr_fun hΩ.measurableSet hind
    _ ≤ ∫⁻ z, U.indicator (fun z => ‖deriv f z‖ₑ ^ 2 * g (f z)) z := setLIntegral_le_lintegral _ _
    _ = ∑' n, ∫⁻ z in t n, ‖deriv f z‖ₑ ^ 2 * g (f z) := by
        rw [lintegral_indicator (MeasurableSet.iUnion htm)]
        exact lintegral_iUnion htm htd _
    _ = ∑' n, ∫⁻ w, (f '' t n).indicator g w := by
        congr 1; ext n
        rw [lintegral_indicator (himage n),
          lintegral_image_eq_lintegral_enorm_deriv_sq_mul (hdiff n) (htm n) (htinj n)]
    _ ≤ ∫⁻ w, ∑' n, (f '' t n).indicator g w := by
        classical
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s => le_trans ?_
          (lintegral_mono fun w => sum_le_tsum (f := fun n => (f '' t n).indicator g w) s)
        induction s using Finset.induction_on with
        | empty => simp
        | insert n s hn ih =>
          simp only [Finset.sum_insert hn]
          exact (add_le_add_right ih _).trans (le_lintegral_add _ _)
    _ ≤ ∫⁻ w, d * g w := lintegral_mono fun w => tsum_indicator_image_le htd htΩ hfib g w
    _ = d * ∫⁻ w, g w := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d)

end Complex

namespace Polynomial

variable {p q : ℂ[X]} {d : ℕ}

/-- If `p / q` takes two distinct values off the zeros of `q`, then no `p - C w * q` vanishes. -/
theorem forall_sub_C_mul_ne_zero_of_eval_div_ne {z₁ z₂ : ℂ} (h₁ : q.eval z₁ ≠ 0)
    (h₂ : q.eval z₂ ≠ 0) (hne : p.eval z₁ / q.eval z₁ ≠ p.eval z₂ / q.eval z₂) (w : ℂ) :
    p - C w * q ≠ 0 := by
  intro h
  have hp : p = C w * q := sub_eq_zero.mp h
  apply hne
  rw [hp, eval_mul, eval_C, eval_mul, eval_C, mul_div_cancel_right₀ _ h₁,
    mul_div_cancel_right₀ _ h₂]

/-- Off the zeros of `q`, the quotient `p / q` takes the value `w` at most `d` times if both
polynomials have degree at most `d` and `p - C w * q ≠ 0`.
The off-pole fibre is contained in the roots of `p - C w * q`.
When `q = 0` the fibre off its zeros is empty. -/
private theorem encard_fibre_div_le (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    {w : ℂ} (hw : p - C w * q ≠ 0) :
    {z ∈ {z | q.eval z ≠ 0} | p.eval z / q.eval z = w}.encard ≤ d := by
  have hsub : {z ∈ {z | q.eval z ≠ 0} | p.eval z / q.eval z = w} ⊆
      (p - C w * q).rootSet ℂ := by
    rintro z ⟨hz, hzw⟩
    rw [mem_rootSet_of_ne hw, coe_aeval_eq_eval, eval_sub,
      eval_mul, eval_C, (div_eq_iff hz).mp hzw, sub_self]
  have hdeg : (p - C w * q).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hp (natDegree_C_mul_le _ _ |>.trans hq))
  exact (encard_le_encard hsub).trans (encard_le_coe_iff_finite_ncard_le.mpr
    ⟨rootSet_finite _ _, (ncard_rootSet_le _ _).trans hdeg⟩)

/-- **Weighted area inequality for a polynomial quotient.** If `p` and `q` have degree at most
`d`, then for every nonnegative weight `g`,
`∫⁻ z, ‖(p / q)'‖ₑ ^ 2 * g (p / q) ≤ d * ∫⁻ w, g w`. Division is totalized by `x / 0 = 0`.
For nonzero `q`, its zeros form a finite null set. If `q = 0` or `p = C w * q` for some `w`,
the derivative is zero almost everywhere. With `g = ‖∇v‖ ^ 2` the inequality bounds the weighted
integral used to estimate the energy of the condenser pull-back of `v`. -/
theorem lintegral_enorm_deriv_sq_mul_comp_div_le (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) {g : ℂ → ℝ≥0∞} :
    ∫⁻ z, ‖deriv (fun z => p.eval z / q.eval z) z‖ₑ ^ 2 * g (p.eval z / q.eval z) ≤
      d * ∫⁻ w, g w := by
  by_cases hq0 : q = 0
  · simp [hq0]
  set Ω := {z : ℂ | q.eval z ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun q.continuous continuous_const
  have hf : DifferentiableOn ℂ (fun z => p.eval z / q.eval z) Ω := fun z hz =>
    (p.differentiable.differentiableAt.div q.differentiable.differentiableAt
      hz).differentiableWithinAt
  have hzeros : Ωᶜ = {z | q.IsRoot z} := by
    ext z
    simp [Ω, IsRoot.def]
  have hae : Ω =ᵐ[volume] (univ : Set ℂ) :=
    ae_eq_univ.mpr (hzeros ▸ (finite_setOfPred_isRoot hq0).measure_zero volume)
  rw [← setLIntegral_univ, ← setLIntegral_congr hae]
  by_cases hnc : ∀ w : ℂ, p - C w * q ≠ 0
  · exact Complex.lintegral_enorm_deriv_sq_mul_comp_le hΩ hf
      (fun w => encard_fibre_div_le hp hq (hnc w))
  · push Not at hnc
    obtain ⟨w, hw⟩ := hnc
    have hconst := sub_eq_zero.mp hw
    have hzero (z : ℂ) (hz : z ∈ Ω) :
        ‖deriv (fun x => p.eval x / q.eval x) z‖ₑ ^ 2 * g (p.eval z / q.eval z) = 0 := by
      have heq : (fun x => p.eval x / q.eval x) =ᶠ[𝓝 z] fun _ => w := by
        filter_upwards [hΩ.mem_nhds hz] with x hx
        change q.eval x ≠ 0 at hx
        rw [hconst, eval_mul, eval_C, mul_div_cancel_right₀ _ hx]
      simp [heq.deriv_eq]
    rw [setLIntegral_congr_fun hΩ.measurableSet hzero, lintegral_zero]
    exact zero_le

end Polynomial
