/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.AreaMultiplicity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-!
# Condenser capacity and the pull-back lemma

A *condenser* in the plane is a pair of plates `E` and `F`. Its capacity is the least Dirichlet
energy `∫ ‖∇v‖ ^ 2` of a test function `v` that is `0` on `E` and `1` on `F`. Here the test
functions are `C¹` functions `ℂ → ℝ` that are `≡ 0` on a neighbourhood of `E`, `≡ 1` on a
neighbourhood of `F` and `≡ 1` outside a large disc, so the point `∞` always belongs to the outer
plate (`Complex.condenserCap`).

The main result is the pull-back lemma (`Complex.condenserCap_le_mul_of_rational`): a nonconstant
rational function `f = p / q` of degree at most `d` that maps the plates `E'`, `F'` into `E`,
`F ∪ {∞}` (and `∞` into `F ∪ {∞}`) satisfies

  `condenserCap E' F' ≤ d * condenserCap E F`.

If `v` is admissible for `(E, F)`, then `v ∘ f`, extended by `1` at the poles of `f`, is
admissible for `(E', F')`; the chain rule gives `‖∇(v ∘ f)‖ ≤ ‖∇v ∘ f‖ * ‖f'‖`, and the area
formula with multiplicity bounds its energy by `d` times that of `v`.

This is the extremal-length core of #10482, milestone 6: a filter of degree `d` meeting a
magnitude specification gives a rational function mapping one two-slit ring into another, and
the pull-back lemma compares their capacities.

## Main definitions

* `Complex.CapAdmissible E F v`: `v` is a test function for the condenser `(E, F ∪ {∞})`.
* `Complex.condenserCap E F`: the capacity, the infimum of the Dirichlet energies of the test
  functions.

## Main results

* `Complex.condenserCap_mono`: the capacity grows with the plates.
* `Complex.condenserCap_le_mul_of_rational`: the pull-back lemma.

## Implementation notes

This is Dubinin's condenser capacity (V. N. Dubinin, *Condenser Capacities and Symmetrization
in Geometric Function Theory*, Birkhäuser 2014, §1.2, p. 6), with `C¹` test functions that are
constant on neighbourhoods of the plates; Dubinin notes (pp. 6–7 and Ex. 1.2(2), p. 12) that
these restrictions do not change the value. That equivalence is not used or proved here: every
result in this file is proved for this definition directly. Monotonicity in the plates is
Dubinin's Thm 1.8, p. 7. The capacity of a condenser is the modulus of the family of curves
joining its plates (L. V. Ahlfors, *Conformal Invariants*, AMS Chelsea 2010, Def. 4-1, p. 51);
that identification is not needed here either.

The pull-back lemma is proved here. It does not appear in this form in either text; compare the
degree-2 squaring map in Ahlfors §4-8, p. 63, and the full-preimage identity for rational maps
used in the proof of Dubinin's Thm 8.5, p. 284.

The behaviour of `f` at `∞` is a filter hypothesis,
`Tendsto f (cocompact ℂ) (𝓝ˢ F ⊔ cocompact ℂ)`: `f z` tends to `∞` or to the plate `F` as `z`
tends to `∞`. The common zeros of `p` and `q` are excluded by `∀ z, q.eval z = 0 → p.eval z ≠ 0`,
which over `ℂ` says that `p` and `q` are coprime.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal

namespace Complex

/-- A test function for the condenser with plates `E` and `F ∪ {∞}`: a `C¹` function that is
`≡ 0` on a neighbourhood of `E`, and `≡ 1` on a neighbourhood of `F` and outside a large disc. -/
structure CapAdmissible (E F : Set ℂ) (v : ℂ → ℝ) : Prop where
  /-- The test function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 v
  /-- The test function vanishes on a neighbourhood of the inner plate. -/
  zero_near : ∀ᶠ z in 𝓝ˢ E, v z = 0
  /-- The test function is `1` on a neighbourhood of the outer plate and near `∞`. -/
  one_near : ∀ᶠ z in 𝓝ˢ F ⊔ cocompact ℂ, v z = 1

/-- The **capacity of the condenser** with plates `E` and `F ∪ {∞}`: the infimum of the Dirichlet
energies `∫ ‖∇v‖ ^ 2` of its test functions (`CapAdmissible`). It is `∞` if there is no test
function, for instance if `E` meets `F`. -/
noncomputable def condenserCap (E F : Set ℂ) : ℝ≥0∞ :=
  ⨅ (v : ℂ → ℝ) (_ : CapAdmissible E F v), ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2

/-- The capacity is at most the energy of any test function. -/
theorem condenserCap_le_lintegral {E F : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E F v) :
    condenserCap E F ≤ ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 :=
  iInf₂_le v hv

/-- A test function for larger plates is a test function for smaller ones. -/
theorem CapAdmissible.mono {E F E₂ F₂ : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E₂ F₂ v)
    (hE : E ⊆ E₂) (hF : F ⊆ F₂) : CapAdmissible E F v :=
  ⟨hv.contDiff, hv.zero_near.filter_mono (nhdsSet_mono hE),
    hv.one_near.filter_mono (sup_le_sup_right (nhdsSet_mono hF) _)⟩

/-- **Monotonicity of the capacity.** Larger plates have larger capacity (Dubinin, Thm 1.8). -/
theorem condenserCap_mono {E F E₂ F₂ : Set ℂ} (hE : E ⊆ E₂) (hF : F ⊆ F₂) :
    condenserCap E F ≤ condenserCap E₂ F₂ :=
  le_iInf₂ fun _ hv => condenserCap_le_lintegral (hv.mono hE hF)

/-- A test function vanishes on the inner plate. -/
theorem CapAdmissible.eq_zero {E F : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E F v) {z : ℂ}
    (hz : z ∈ E) : v z = 0 :=
  hv.zero_near.self_of_nhdsSet z hz

/-- A test function is `1` on the outer plate. -/
theorem CapAdmissible.eq_one {E F : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E F v) {z : ℂ}
    (hz : z ∈ F) : v z = 1 :=
  (eventually_sup.mp hv.one_near).1.self_of_nhdsSet z hz

/-- A test function is `1` outside some closed disc. -/
theorem CapAdmissible.exists_eq_one_of_lt_norm {E F : Set ℂ} {v : ℂ → ℝ}
    (hv : CapAdmissible E F v) : ∃ R, ∀ z : ℂ, R < ‖z‖ → v z = 1 := by
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (eventually_sup.mp hv.one_near).2
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R, fun z hz => hKs fun hzK => ?_⟩
  have := hR hzK
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

section PullBack

variable {p q : ℂ[X]} {v : ℂ → ℝ}

/-- The pull-back of a test function `v` by the rational function `p / q`: `v (p z / q z)` off the
poles, and `1` at the poles. -/
noncomputable def pullBack (p q : ℂ[X]) (v : ℂ → ℝ) : ℂ → ℝ := fun z =>
  if q.eval z = 0 then 1 else v (p.eval z / q.eval z)

/-- Off the poles, the pull-back is locally `v ∘ (p / q)`. -/
theorem pullBack_eventuallyEq_of_ne_zero {z : ℂ} (hz : q.eval z ≠ 0) :
    pullBack p q v =ᶠ[𝓝 z] fun w => v (p.eval w / q.eval w) := by
  filter_upwards [q.continuous.continuousAt.eventually_ne hz] with w hw
  simp [pullBack, hw]

/-- Near a pole of `p / q` that is not a zero of `p`, the pull-back of a test function that is
`1` outside a disc is constant. -/
theorem pullBack_eventuallyEq_one {R : ℝ} (hv : ∀ w : ℂ, R < ‖w‖ → v w = 1) {z : ℂ}
    (hq : q.eval z = 0) (hp : p.eval z ≠ 0) : pullBack p q v =ᶠ[𝓝 z] fun _ => 1 := by
  set c := ‖p.eval z‖
  have hc : 0 < c := norm_pos_iff.mpr hp
  have hR' : 0 < |R| + 1 := by positivity
  have h1 : ∀ᶠ w in 𝓝 z, c / 2 < ‖p.eval w‖ :=
    continuousAt_const.eventually_lt (p.continuous.norm.continuousAt (x := z)) (by linarith)
  have h2 : ∀ᶠ w in 𝓝 z, ‖q.eval w‖ < c / 2 / (|R| + 1) := by
    refine (q.continuous.norm.continuousAt (x := z)).eventually_lt continuousAt_const ?_
    rw [hq, norm_zero]
    positivity
  filter_upwards [h1, h2] with w hw1 hw2
  unfold pullBack
  split_ifs with hw
  · rfl
  refine hv _ ?_
  have hqw : 0 < ‖q.eval w‖ := norm_pos_iff.mpr hw
  rw [norm_div, lt_div_iff₀ hqw]
  calc R * ‖q.eval w‖ ≤ |R| * ‖q.eval w‖ := by gcongr; exact le_abs_self R
    _ < (|R| + 1) * ‖q.eval w‖ := by gcongr; linarith
    _ < (|R| + 1) * (c / 2 / (|R| + 1)) := by gcongr
    _ = c / 2 := by field_simp
    _ < ‖p.eval w‖ := hw1

/-- The rational function `p / q` is smooth, as a map of the real plane, off the poles. -/
theorem contDiffAt_eval_div {z : ℂ} (hz : q.eval z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun w => p.eval w / q.eval w) z :=
  ((p.differentiable.contDiff.contDiffAt.div q.differentiable.contDiff.contDiffAt hz :
    ContDiffAt ℂ n (fun w => p.eval w / q.eval w) z).restrict_scalars ℝ)

/-- The rational function `p / q` is complex differentiable off the poles. -/
theorem hasDerivAt_eval_div {z : ℂ} (hz : q.eval z ≠ 0) :
    HasDerivAt (fun w => p.eval w / q.eval w) (deriv (fun w => p.eval w / q.eval w) z) z :=
  (p.differentiable.differentiableAt.div q.differentiable.differentiableAt hz).hasDerivAt

variable (hv : ContDiff ℝ 1 v) {R : ℝ} (hR : ∀ w : ℂ, R < ‖w‖ → v w = 1)
  (hpq : ∀ z, q.eval z = 0 → p.eval z ≠ 0)
include hv hR hpq

/-- The pull-back of a `C¹` test function that is `1` outside a disc is `C¹`, also across the
poles. -/
theorem contDiff_pullBack : ContDiff ℝ 1 (pullBack p q v) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : q.eval z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (pullBack_eventuallyEq_one hR hz (hpq z hz))
  · exact (hv.contDiffAt.comp z (contDiffAt_eval_div hz)).congr_of_eventuallyEq
      (pullBack_eventuallyEq_of_ne_zero hz)

/-- **The chain rule bound.** The gradient of the pulled-back test function is at most the
gradient of `v` at `f z` times `‖f' z‖`. -/
theorem norm_fderiv_pullBack_le (z : ℂ) :
    ‖fderiv ℝ (pullBack p q v) z‖ ≤
      ‖fderiv ℝ v (p.eval z / q.eval z)‖ * ‖deriv (fun w => p.eval w / q.eval w) z‖ := by
  by_cases hz : q.eval z = 0
  · rw [(pullBack_eventuallyEq_one hR hz (hpq z hz)).fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  rw [(pullBack_eventuallyEq_of_ne_zero hz).fderiv_eq]
  have hf := ((hasDerivAt_eval_div (p := p) hz).hasFDerivAt.restrictScalars ℝ)
  have hcomp : HasFDerivAt (fun w => v (p.eval w / q.eval w)) _ z :=
    ((hv.differentiable one_ne_zero) _).hasFDerivAt.comp z hf
  rw [hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]

end PullBack

/-- **The pull-back lemma for condenser capacity.** Let `f = p / q` be a nonconstant rational
function of degree at most `d`, with no common zero of `p` and `q`. If `f` maps `E'` into `E`
(with no poles on `E'`), maps `F'` into `F ∪ {∞}`, and `f z` tends to `F ∪ {∞}` as `z` tends to
`∞`, then `condenserCap E' F' ≤ d * condenserCap E F`.

Proved here; cf. Ahlfors, *Conformal Invariants*, §4-8, p. 63, for the squaring map, and the
proof of Dubinin, *Condenser Capacities…*, Thm 8.5, p. 284. -/
theorem condenserCap_le_mul_of_rational {E F E' F' : Set ℂ} {p q : ℂ[X]} {d : ℕ}
    (hq0 : q ≠ 0) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hnc : ∀ w : ℂ, p - C w * q ≠ 0) (hpq : ∀ z, q.eval z = 0 → p.eval z ≠ 0)
    (hE : ∀ z ∈ E', q.eval z ≠ 0 ∧ p.eval z / q.eval z ∈ E)
    (hF : ∀ z ∈ F', q.eval z = 0 ∨ p.eval z / q.eval z ∈ F)
    (hinf : Tendsto (fun z => p.eval z / q.eval z) (cocompact ℂ) (𝓝ˢ F ⊔ cocompact ℂ)) :
    condenserCap E' F' ≤ d * condenserCap E F := by
  set f := fun z => p.eval z / q.eval z
  have key : ∀ v, CapAdmissible E F v →
      condenserCap E' F' ≤ d * ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 := by
    intro v hv
    obtain ⟨R, hR⟩ := hv.exists_eq_one_of_lt_norm
    have hadm : CapAdmissible E' F' (pullBack p q v) := by
      refine ⟨contDiff_pullBack hv.contDiff hR hpq, ?_, ?_⟩
      · rw [eventually_nhdsSet_iff_forall]
        intro z hz
        obtain ⟨hqz, hfz⟩ := hE z hz
        have hcont : ContinuousAt f z := (contDiffAt_eval_div (n := 0) hqz).continuousAt
        filter_upwards [pullBack_eventuallyEq_of_ne_zero (v := v) hqz,
          hcont.eventually (hv.zero_near.filter_mono (nhds_le_nhdsSet hfz))] with w hw hw'
        rw [hw]
        exact hw'
      · rw [eventually_sup, eventually_nhdsSet_iff_forall]
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases hF z hz with hqz | hfz
          · exact (pullBack_eventuallyEq_one hR hqz (hpq z hqz)).mono fun w hw => hw
          · by_cases hqz : q.eval z = 0
            · exact (pullBack_eventuallyEq_one hR hqz (hpq z hqz)).mono fun w hw => hw
            have hcont : ContinuousAt f z := (contDiffAt_eval_div (n := 0) hqz).continuousAt
            filter_upwards [pullBack_eventuallyEq_of_ne_zero (v := v) hqz,
              hcont.eventually ((eventually_sup.mp hv.one_near).1.filter_mono
                (nhds_le_nhdsSet hfz))] with w hw hw'
            rw [hw]
            exact hw'
        · -- near `∞` the poles are left behind, and `f` lands where `v = 1`
          have hpoles : ∀ᶠ z in cocompact ℂ, q.eval z ≠ 0 := by
            refine mem_cocompact.mpr ⟨(q.roots.toFinset : Set ℂ),
              q.roots.toFinset.finite_toSet.isCompact, fun z hz => ?_⟩
            simp only [mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
              mem_roots hq0, IsRoot.def] at hz
            exact hz
          filter_upwards [hpoles, hinf.eventually hv.one_near] with z hz hz'
          simp only [pullBack, hz, ite_false]
          exact hz'
    refine (condenserCap_le_lintegral hadm).trans ?_
    refine le_trans ?_ (lintegral_enorm_deriv_sq_mul_comp_div_le hp hq)
    refine lintegral_mono fun z => ?_
    rw [← mul_pow]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      mul_comm]
    refine ENNReal.ofReal_le_ofReal ?_
    exact norm_fderiv_pullBack_le hv.contDiff hR hpq z
  by_cases hd : (d : ℝ≥0∞) = 0
  · -- a nonconstant rational function has positive degree
    exfalso
    have hd0 : d = 0 := by exact_mod_cast hd
    subst hd0
    obtain ⟨a, rfl⟩ : ∃ a, p = C a := ⟨_, eq_C_of_natDegree_le_zero hp⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = C b := ⟨_, eq_C_of_natDegree_le_zero hq⟩
    have hb : b ≠ 0 := by rintro rfl; exact hq0 C_0
    exact hnc (a / b) (by rw [← C_mul, div_mul_cancel₀ _ hb, sub_self])
  calc condenserCap E' F'
      ≤ ⨅ (v : ℂ → ℝ) (_ : CapAdmissible E F v), (d : ℝ≥0∞) * ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 :=
        le_iInf₂ key
    _ = d * condenserCap E F := by
        simp only [condenserCap, ENNReal.mul_iInf_of_ne hd (ENNReal.natCast_ne_top d)]

end Complex
