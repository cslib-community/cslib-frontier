/-
Copyright (c) 2026 The Tau Ceti contributors, 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Matthew Doty
-/
module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Function/Jacobian.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The area formula with multiplicity for holomorphic maps

A holomorphic map `f` of an open set `Ω ⊆ ℂ` that takes each value at most `d` times stretches
area by `‖f'‖ ^ 2` and covers each point of its image at most `d` times. So for every measurable
weight `g ≥ 0`,

  `∫⁻ z in Ω, ‖deriv f z‖ₑ ^ 2 * g (f z) ≤ d * ∫⁻ w, g w`

(`lintegral_enorm_deriv_sq_mul_comp_le`). A rational function `p / q` with `p, q` of degree at
most `d` takes every value at most `d` times off the zeros of `q`, unless it is constant, so it
satisfies the inequality on all of `ℂ` (`lintegral_enorm_deriv_sq_mul_comp_div_le`).

This is the area step of the pull-back lemma for condenser capacity (#10482, milestone 6): if a
test function `v` is admissible for a condenser `(E, F)` and `f = p / q` maps `E'` into `E` and
`F'` into `F`, then `v ∘ f` is admissible for `(E', F')`, and its Dirichlet energy
`∫ ‖∇v (f z)‖ ^ 2 * ‖f' z‖ ^ 2` is at most `d` times that of `v` (take `g = ‖∇v‖ ^ 2` above).
In the language of extremal length, the same inequality with `g = ρ ^ 2` says that the
pulled-back metric `ρ (f z) * ‖f' z‖` has area at most `d` times that of `ρ`.

## Main results

* `ContinuousLinearMap.det_restrictScalars_smulRight_one`: multiplication by `c : ℂ`, read as a
  real-linear map of the plane, has determinant `‖c‖ ^ 2`.
* `Complex.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`: change of variables for a holomorphic
  injection.
* `Complex.lintegral_enorm_deriv_sq_mul_comp_le`: the area inequality with multiplicity for a
  holomorphic map with fibres of size at most `d`.
* `Polynomial.lintegral_enorm_deriv_sq_mul_comp_div_le`: the same for a nonconstant rational
  function of degree at most `d`, over all of `ℂ`.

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

Nonconstancy of `p / q` is stated as `∀ w, p - C w * q ≠ 0`, which is what the fibre count
uses; `Polynomial.forall_sub_C_mul_ne_zero_of_eval_div_ne` derives it from two distinct values.
-/

@[expose] public section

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
theorem hasFDerivWithinAt_smulRight_deriv (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∀ z ∈ s, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) s z :=
  fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- The real Jacobian of a holomorphic map, as an extended nonnegative real, is `‖f'‖ₑ ^ 2`. -/
theorem ofReal_abs_det_smulRight_one (c : ℂ) :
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

/-- The image of a measurable set under a holomorphic injection is measurable. -/
theorem measurableSet_image_of_differentiableAt (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hs : MeasurableSet s) (hinj : InjOn f s) : MeasurableSet (f '' s) :=
  measurable_image_of_fderivWithin hs (hasFDerivWithinAt_smulRight_deriv hf) hinj

/-- A holomorphic map is injective on an open neighbourhood of each point where its derivative
does not vanish. -/
theorem exists_isOpen_injOn_of_deriv_ne_zero (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {z : ℂ} (hz : z ∈ Ω) (hz' : deriv f z ≠ 0) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ InjOn f V := by
  have hs : HasStrictDerivAt f (deriv f z) z :=
    (hf.analyticAt (hΩ.mem_nhds hz)).hasStrictDerivAt
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hs.eventually_left_inverse hz') (hΩ.mem_nhds hz))
  refine ⟨V, hVo, hzV, fun x hx => (hV hx).2, fun x hx y hy hxy => ?_⟩
  have hx' := (hV hx).1
  have hy' := (hV hy).1
  simp only [mem_ofPred_eq] at hx' hy'
  rw [← hx', ← hy', hxy]

/-- A holomorphic map of an open set is injective on each of countably many pairwise disjoint
measurable pieces whose union contains every point where the derivative does not vanish. -/
theorem exists_disjoint_injOn_cover (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    ∃ t : ℕ → Set ℂ, (∀ n, MeasurableSet (t n)) ∧ Pairwise (Disjoint on t) ∧
      (∀ n, t n ⊆ Ω) ∧ (∀ n, InjOn f (t n)) ∧ MeasurableSet (⋃ n, t n) ∧
      {z ∈ Ω | deriv f z ≠ 0} ⊆ ⋃ n, t n := by
  set P : Set (Set ℂ) := {V | IsOpen V ∧ V ⊆ Ω ∧ InjOn f V}
  obtain ⟨T, hTc, hTP, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable P fun V hV => hV.1
  have hP0 : (∅ : Set ℂ) ∈ P := ⟨isOpen_empty, empty_subset _, injOn_empty _⟩
  obtain ⟨v, hv⟩ := (hTc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hvP : ∀ n, v n ∈ P := fun n => by
    have : v n ∈ insert ∅ T := hv ▸ mem_range_self n
    rcases this with h | h
    · exact h ▸ hP0
    · exact hTP h
  refine ⟨disjointed v, fun n => MeasurableSet.disjointed (fun i => (hvP i).1.measurableSet) n,
    disjoint_disjointed v, fun n => (disjointed_subset v n).trans (hvP n).2.1,
    fun n => (hvP n).2.2.mono (disjointed_subset v n), ?_, ?_⟩
  · rw [iUnion_disjointed]
    exact (isOpen_iUnion fun n => (hvP n).1).measurableSet
  · rintro z ⟨hz, hz'⟩
    obtain ⟨V, hVo, hzV, hVΩ, hVinj⟩ := exists_isOpen_injOn_of_deriv_ne_zero hΩ hf hz hz'
    have hzP : z ∈ ⋃₀ P := ⟨V, ⟨hVo, hVΩ, hVinj⟩, hzV⟩
    rw [← hTU] at hzP
    obtain ⟨W, hWT, hzW⟩ := hzP
    obtain ⟨n, hn⟩ : W ∈ range v := hv ▸ mem_insert_of_mem _ hWT
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨n, hn ▸ hzW⟩

/-- If the sets `t n` are pairwise disjoint and every fibre `{z ∈ Ω | f z = w}` has at most `d`
points, then `w` lies in at most `d` of the images `f '' t n`. -/
theorem tsum_indicator_image_le {t : ℕ → Set ℂ} (ht : Pairwise (Disjoint on t)) (htΩ : ∀ n, t n ⊆ Ω)
    {d : ℕ} (hfib : ∀ w, {z ∈ Ω | f z = w}.encard ≤ d) (g : ℂ → ℝ≥0∞) (w : ℂ) :
    ∑' n, (f '' t n).indicator g w ≤ d * g w := by
  classical
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  set I := (Finset.range N).filter fun n => w ∈ f '' t n
  have hsum : ∑ n ∈ Finset.range N, (f '' t n).indicator g w = I.card * g w := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => w ∈ f '' t n)]
    rw [Finset.sum_congr rfl (fun n hn => indicator_of_mem (Finset.mem_filter.mp hn).2 g),
      Finset.sum_congr rfl (fun n hn => indicator_of_notMem (Finset.mem_filter.mp hn).2 g)]
    simp [I, Finset.sum_const, nsmul_eq_mul]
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

/-- **The area formula with multiplicity.** If `f` is holomorphic on an open set `Ω` and takes each
value at most `d` times on `Ω`, then for every measurable weight `g`,
`∫⁻ z in Ω, ‖deriv f z‖ₑ ^ 2 * g (f z) ≤ d * ∫⁻ w, g w`. -/
theorem lintegral_enorm_deriv_sq_mul_comp_le (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {d : ℕ} (hfib : ∀ w, {z ∈ Ω | f z = w}.encard ≤ d) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in Ω, ‖deriv f z‖ₑ ^ 2 * g (f z) ≤ d * ∫⁻ w, g w := by
  obtain ⟨t, htm, htd, htΩ, htinj, hUm, hcov⟩ := exists_disjoint_injOn_cover hΩ hf
  set U := ⋃ n, t n
  have hdiff : ∀ n, ∀ z ∈ t n, DifferentiableAt ℂ f z := fun n z hz =>
    hf.differentiableAt (hΩ.mem_nhds (htΩ n hz))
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
        rw [lintegral_indicator hUm]
        exact lintegral_iUnion htm htd _
    _ = ∑' n, ∫⁻ w, (f '' t n).indicator g w := by
        congr 1; ext n
        rw [lintegral_indicator (measurableSet_image_of_differentiableAt (hdiff n) (htm n)
          (htinj n)), lintegral_image_eq_lintegral_enorm_deriv_sq_mul (hdiff n) (htm n)
          (htinj n)]
    _ = ∫⁻ w, ∑' n, (f '' t n).indicator g w := by
        rw [lintegral_tsum fun n => (hg.indicator (measurableSet_image_of_differentiableAt
          (hdiff n) (htm n) (htinj n))).aemeasurable]
    _ ≤ ∫⁻ w, d * g w := lintegral_mono fun w => tsum_indicator_image_le htd htΩ hfib g w
    _ = d * ∫⁻ w, g w := lintegral_const_mul _ hg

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

/-- Off the zeros of `q`, the rational function `p / q` takes each value at most `d` times when
`p` and `q` have degree at most `d` and `p / q` is not constant. -/
theorem encard_fibre_div_le (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hnc : ∀ w : ℂ, p - C w * q ≠ 0) (w : ℂ) :
    {z ∈ {z | q.eval z ≠ 0} | p.eval z / q.eval z = w}.encard ≤ d := by
  classical
  have hsub : {z ∈ {z | q.eval z ≠ 0} | p.eval z / q.eval z = w} ⊆
      ((p - C w * q).roots.toFinset : Set ℂ) := by
    rintro z ⟨hz, hzw⟩
    simp only [mem_ofPred_eq] at hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hnc w), IsRoot.def, eval_sub,
      eval_mul, eval_C]
    rw [div_eq_iff hz] at hzw
    rw [hzw, sub_self]
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  have hdeg : (p - C w * q).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hp (natDegree_C_mul_le _ _ |>.trans hq))
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg)

/-- **The area formula with multiplicity for a rational function.** If `p` and `q ≠ 0` have
degree at most `d` and `p / q` is not constant, then for every measurable weight `g`,
`∫⁻ z, ‖(p / q)'‖ₑ ^ 2 * g (p / q) ≤ d * ∫⁻ w, g w`. The zeros of `q`, where Lean's `p / q` is
`0`, form a finite and hence null set. This is the area step of the pull-back lemma for condenser
capacity: with `g = ‖∇v‖ ^ 2` it bounds the Dirichlet energy of `v ∘ (p / q)`. -/
theorem lintegral_enorm_deriv_sq_mul_comp_div_le (hq0 : q ≠ 0) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hnc : ∀ w : ℂ, p - C w * q ≠ 0) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, ‖deriv (fun z => p.eval z / q.eval z) z‖ₑ ^ 2 * g (p.eval z / q.eval z) ≤
      d * ∫⁻ w, g w := by
  set Ω := {z : ℂ | q.eval z ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun q.continuous continuous_const
  have hf : DifferentiableOn ℂ (fun z => p.eval z / q.eval z) Ω := fun z hz =>
    (p.differentiable.differentiableAt.div q.differentiable.differentiableAt
      hz).differentiableWithinAt
  have hnull : volume Ωᶜ = 0 := by
    refine Set.Finite.measure_zero ?_ _
    refine q.roots.toFinset.finite_toSet.subset fun z hz => ?_
    simp only [Ω, mem_compl_iff, mem_ofPred_eq, not_not] at hz
    simp [mem_roots hq0, hz]
  have hae : Ω =ᵐ[volume] (univ : Set ℂ) := ae_eq_univ.mpr hnull
  rw [← setLIntegral_univ, ← setLIntegral_congr hae]
  exact Complex.lintegral_enorm_deriv_sq_mul_comp_le hΩ hf (encard_fibre_div_le hp hq hnc) hg

end Polynomial
