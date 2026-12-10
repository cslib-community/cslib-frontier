/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import CslibFrontier.Probability.Distinguishing.IndependentNoise
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Probability.Distinguishing.MeasuredFloor

/-!
# A measured noise floor for log-concave noise

`Cslib.Probability.abs_measureReal_floorAccept_prod_sub_le` gates the release of traces on a test
of the board's own noise, but it assumes that noise is Gaussian. A bound on the variance alone
bounds nothing: noise uniform on `{-c, c}` has variance `c²`, and a shift `0 < a < 2c` moves its
support off itself. This file replaces Gaussianity by a shape hypothesis, log-concavity, and
tests the quantity that the shape makes sufficient: the largest value `sup f` of the noise
density.

**Shifts of a unimodal density.** If `f ≤ M` is quasi-concave (unimodal), the laws of `s₀ + X`
and `s₁ + X`, with `X` of density `f`, differ by at most `M |s₀ - s₁|` on every event
(`Cslib.Probability.abs_measureReal_withDensity_comp_sub_le`). Total variation adds up over
independent coordinates (`Cslib.Probability.abs_measureReal_pi_sub_le`), so `N` traces whose
signals differ by at most `a` in `ℓ¹` per trace have advantage at most `N a M`: linear in `N`,
unlike the `√N` of the Gaussian bound. Noise uniform on an interval of length `1 / M` shows the
linear rate is the truth for this class: `N` traces shifted by `a` have total variation
`1 - (1 - a M)^N`.

**Log-concave tails.** A log-concave density `f` (`Cslib.Probability.IsLogConcave`) concentrates
around any point `x₀` at the rate `f x₀`: `P(|X - x₀| > n t) ≤ (1 + f x₀ t)^{-n}`
(`Cslib.Probability.measureReal_lt_abs_sub_le`; this tends to `e^{-f x₀ n t}`). The proof
integrates the two-point inequality `f x f (y + t) ≤ f (x + t) f y` for `x ≤ y`, `t ≥ 0`, over
`y > x₀`, which gives `f x₀ P(X > x₀ + u) ≤ f (x₀ + u) P(X > x₀)`, then over `u ∈ (s, s + t]`.

**The test.** Record `m` pairs `(x_i, x'_i)` of independent noise-only samples at the tap and
accept when at least `k` pairs are more than `w` apart (`Cslib.Probability.spreadAccept`). The
test needs no mean and no variance. If `f x₀ ≥ M` at some `x₀`, a pair is more than `w ≥ 2 n t`
apart only if one of its samples is more than `n t` from `x₀`, with probability at most
`p = 2 / (1 + M t)^n`, and the Chernoff bound over the pairs
(`Cslib.Probability.measureReal_le_card_le`) gives
`P(accept) ≤ β = (1 + (r - 1) p)^m / r^k` for every `r ≥ 1`
(`Cslib.Probability.measureReal_spreadAccept_le`).

**Composition** (`Cslib.Probability.abs_measureReal_spreadAccept_prod_sub_le`): if the test
samples are independent with a log-concave density `f`, the attack noise is independent across
all samples with quasi-concave densities whose largest values are at most `sup f`
(stationarity), and the test record is independent of the secret and of the attack traces, then
the released record has advantage at most `max (N a M) β`.

The model is one-dimensional per sample: the noise of the `d` samples of a trace is independent
across samples (white), not a correlated multivariate law as in the Gaussian file. A shift of a
multivariate log-concave density is not bounded by its largest value alone.

## Main definitions

* `Cslib.Probability.IsLogConcave`: log-concave densities.
* `Cslib.Probability.spreadAccept`: the spread test, with `Cslib.Probability.mem_spreadAccept`
  and `Cslib.Probability.measurableSet_spreadAccept`.

## Main results

* `Cslib.Probability.abs_measureReal_sub_le_of_measurableSet`: an advantage bound on measurable
  events holds for every event.
* `Cslib.Probability.abs_measureReal_withDensity_comp_sub_le`: shifting a unimodal density `f ≤ M`.
* `Cslib.Probability.abs_measureReal_pi_sub_le`: total variation is subadditive over products.
* `Cslib.Probability.IsLogConcave.quasiconcaveOn`: log-concave densities are unimodal.
* `Cslib.Probability.measureReal_lt_abs_sub_le`: log-concave tails at the rate `f x₀`.
* `Cslib.Probability.measureReal_le_card_le`: the Chernoff bound for a count of events.
* `Cslib.Probability.measureReal_spreadAccept_le`: peaked noise rarely passes the test.
* `Cslib.Probability.abs_measureReal_spreadAccept_prod_sub_le`: the advantage bound.
-/

public section

namespace Cslib.Probability

open MeasureTheory Set
open scoped ENNReal NNReal Finset

/-! ### Translating and reflecting set integrals on `ℝ` -/

private theorem setLIntegral_comp_add_right (g : ℝ → ℝ≥0∞) {S : Set ℝ} (hS : MeasurableSet S)
    (a : ℝ) : ∫⁻ x in S, g (x + a) = ∫⁻ z in (· - a) ⁻¹' S, g z := by
  rw [← lintegral_indicator hS, ← lintegral_indicator (hS.preimage (measurable_sub_const a)),
    ← lintegral_add_right_eq_self (μ := volume) (((· - a) ⁻¹' S).indicator g) a]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ S <;> simp [indicator, h]

private theorem setLIntegral_comp_neg (g : ℝ → ℝ≥0∞) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ x in S, g (-x) = ∫⁻ z in Neg.neg ⁻¹' S, g z := by
  rw [← lintegral_indicator hS, ← lintegral_indicator (hS.preimage measurable_neg),
    ← lintegral_neg_eq_self (μ := volume) ((Neg.neg ⁻¹' S).indicator g)]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ S <;> simp [indicator, h]

private theorem withDensity_sub_univ {f : ℝ → ℝ≥0} (h1 : ∫⁻ x, (f x : ℝ≥0∞) = 1) (s : ℝ) :
    IsProbabilityMeasure (volume.withDensity fun x => (f (x - s) : ℝ≥0∞)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_sub_right_eq_self (fun x => (f x : ℝ≥0∞)) s, h1]⟩

/-! ### Events need not be measurable -/

/-- **Advantage bounds extend to every event.** If every measurable event separates the finite
measures `μ` and `ν` by at most `c`, so does every event (the identity kernel in
`Cslib.Probability.abs_measureReal_comp_sub_le`). -/
theorem abs_measureReal_sub_le_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ c) (A : Set Ω) :
    |μ.real A - ν.real A| ≤ c := by
  simpa [Measure.id_comp] using abs_measureReal_comp_sub_le ProbabilityTheory.Kernel.id h A

/-! ### Shifts of a unimodal density -/

/-- One direction of the shift bound, for `a ≥ 0` and `f` unimodal in the form
`min (f x) (f z) ≤ f y` for `x ≤ y ≤ z`. Let `T` be the set of points below some `x` with
`f (x - a) < f x`; then `f (· - a) ≤ f` on `T`, `f ≤ f (· - a)` off `T`, and `T` is a lower set
whose points `y` with `y + a ∉ T` lie in an interval of length `a`. -/
private theorem withDensity_le_withDensity_sub_add {f : ℝ → ℝ≥0}
    (hq : ∀ x y z, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y) {M : ℝ≥0} (hM : ∀ x, f x ≤ M)
    (h1 : ∫⁻ x, (f x : ℝ≥0∞) = 1) {a : ℝ} (ha : 0 ≤ a) {A : Set ℝ} (hA : MeasurableSet A) :
    volume.withDensity (fun x => (f x : ℝ≥0∞)) A ≤
      volume.withDensity (fun x => (f (x - a) : ℝ≥0∞)) A + M * ENNReal.ofReal a := by
  set μ := volume.withDensity fun x => (f x : ℝ≥0∞)
  set ν := volume.withDensity fun x => (f (x - a) : ℝ≥0∞)
  have := withDensity_sub_univ h1 a
  set T := {y : ℝ | ∃ x, f (x - a) < f x ∧ y ≤ x}
  have hTl : IsLowerSet T := fun y y' hy ⟨x, hx, hyx⟩ => ⟨x, hx, hy.trans hyx⟩
  have hT : MeasurableSet T := hTl.ordConnected.measurableSet
  have hon : ∀ y ∈ T, f (y - a) ≤ f y := by
    rintro y ⟨x, hx, hyx⟩
    have h2 : f (y - a) ≤ f (x - a) := by
      rcases min_le_iff.1 (hq (y - a) (x - a) x (by linarith) (by linarith)) with h | h
      · exact h
      · exact absurd h (not_le.2 hx)
    simpa [min_eq_left (h2.trans hx.le)] using hq (y - a) y x (by linarith) hyx
  have hoff : ∀ y ∈ Tᶜ, f y ≤ f (y - a) := fun y hy => not_lt.1 fun h => hy ⟨y, h, le_rfl⟩
  -- `ν T = μ T'` with `T' = T - a ⊆ T`, and `T \ T'` has length at most `a`.
  set T' := (· - -a) ⁻¹' T
  have hT' : MeasurableSet T' := hT.preimage (measurable_sub_const _)
  have hνT : ν T = μ T' := by
    rw [withDensity_apply _ hT, withDensity_apply _ hT', ← setLIntegral_comp_add_right _ hT]
    simp [sub_eq_add_neg]
  have hdiam : volume (T \ T') ≤ ENNReal.ofReal a := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    have key : ∀ u ∈ T \ T', ∀ v ∈ T, v ≤ u + a := fun u hu v hv => by
      by_contra h
      exact hu.2 (by simpa [T'] using hTl (not_le.1 h).le hv)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2
      ⟨by linarith [key y hy x hx.1], by linarith [key x hx y hy.1]⟩)
  have hTT : μ T ≤ ν T + M * ENNReal.ofReal a := by
    calc μ T ≤ μ T' + μ (T \ T') := by
          refine (measure_mono fun y hy => ?_).trans (measure_union_le T' (T \ T'))
          by_cases h : y ∈ T' <;> simp [h, hy]
      _ ≤ ν T + M * ENNReal.ofReal a := by
          rw [hνT, withDensity_apply _ (hT.diff hT')]
          gcongr
          refine (setLIntegral_mono' (hT.diff hT') fun y _ => ENNReal.coe_le_coe.2 (hM y)).trans ?_
          rw [setLIntegral_const]; gcongr
  have hon' : ν (T \ A) ≤ μ (T \ A) := by
    rw [withDensity_apply _ (hT.diff hA), withDensity_apply _ (hT.diff hA)]
    exact setLIntegral_mono' (hT.diff hA) fun y hy => ENNReal.coe_le_coe.2 (hon y hy.1)
  have hoff' : μ (A \ T) ≤ ν (A \ T) := by
    rw [withDensity_apply _ (hA.diff hT), withDensity_apply _ (hA.diff hT)]
    exact setLIntegral_mono' (hA.diff hT) fun y hy => ENNReal.coe_le_coe.2 (hoff y hy.2)
  have hin : μ (A ∩ T) ≤ ν (A ∩ T) + M * ENNReal.ofReal a := by
    refine ENNReal.le_of_add_le_add_right (measure_ne_top ν (T \ A)) ?_
    calc μ (A ∩ T) + ν (T \ A) ≤ μ (T ∩ A) + μ (T \ A) := by rw [inter_comm]; gcongr
      _ = μ T := measure_inter_add_sdiff T hA
      _ ≤ ν T + M * ENNReal.ofReal a := hTT
      _ = ν (A ∩ T) + M * ENNReal.ofReal a + ν (T \ A) := by
          rw [← measure_inter_add_sdiff T hA, inter_comm]; ring
  calc μ A = μ (A ∩ T) + μ (A \ T) := (measure_inter_add_sdiff A hT).symm
    _ ≤ ν (A ∩ T) + M * ENNReal.ofReal a + ν (A \ T) := add_le_add hin hoff'
    _ = ν A + M * ENNReal.ofReal a := by rw [← measure_inter_add_sdiff A hT]; ring

/-- Shifting a unimodal density, for a measurable event. -/
private theorem abs_measureReal_withDensity_comp_sub_le_of_measurableSet {f : ℝ → ℝ≥0}
    (hf : QuasiconcaveOn ℝ univ f) {M : ℝ≥0} (hM : ∀ x, f x ≤ M) (h1 : ∫⁻ x, (f x : ℝ≥0∞) = 1)
    (s₀ s₁ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => (f (x - s₀) : ℝ≥0∞)).real A -
        (volume.withDensity fun x => (f (x - s₁) : ℝ≥0∞)).real A| ≤ M * |s₀ - s₁| := by
  wlog h : s₀ ≤ s₁ generalizing s₀ s₁
  · rw [abs_sub_comm, abs_sub_comm s₀]; exact this s₁ s₀ (le_of_not_ge h)
  have hq : ∀ x y z, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y := fun x y z hxy hyz =>
    ((hf (min (f x) (f z))).segment_subset ⟨mem_univ x, min_le_left _ _⟩
      ⟨mem_univ z, min_le_right _ _⟩ (Icc_subset_segment ⟨hxy, hyz⟩)).2
  set g : ℝ → ℝ≥0 := fun x => f (x - s₀)
  have hg1 : ∫⁻ x, (g x : ℝ≥0∞) = 1 := by
    simpa [g] using (lintegral_sub_right_eq_self (fun x => (f x : ℝ≥0∞)) s₀).trans h1
  have hgq : ∀ x y z, x ≤ y → y ≤ z → min (g x) (g z) ≤ g y := fun x y z hxy hyz =>
    hq _ _ _ (by linarith) (by linarith)
  have he : (fun x => (f (x - s₁) : ℝ≥0∞)) = fun x => (g (x - (s₁ - s₀)) : ℝ≥0∞) := by
    funext x; simp only [g]; ring_nf
  have := withDensity_sub_univ h1 s₀
  have := withDensity_sub_univ h1 s₁
  have key : ∀ B, MeasurableSet B → (volume.withDensity fun x => (f (x - s₀) : ℝ≥0∞)).real B ≤
      (volume.withDensity fun x => (f (x - s₁) : ℝ≥0∞)).real B + M * (s₁ - s₀) := fun B hB => by
    have := withDensity_le_withDensity_sub_add hgq (fun x => hM _) hg1 (sub_nonneg.2 h) hB
    rw [← he, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)] at this
    have hMs : 0 ≤ (M : ℝ) * (s₁ - s₀) := mul_nonneg M.coe_nonneg (sub_nonneg.2 h)
    ennreal_to_real using this
  rw [abs_sub_comm s₀, abs_of_nonneg (sub_nonneg.2 h), abs_sub_le_iff]
  have hc := key Aᶜ hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hc
  exact ⟨by linarith [key A hA], by linarith⟩

/-- **Shifting a unimodal density.** If the density `f ≤ M` is quasi-concave (unimodal), the
laws of `s₀ + X` and `s₁ + X`, with `X` of density `f`, differ by at most `M |s₀ - s₁|` on every
event. Noise uniform on an interval of length `1 / M` attains the bound. -/
theorem abs_measureReal_withDensity_comp_sub_le {f : ℝ → ℝ≥0} (hf : QuasiconcaveOn ℝ univ f)
    {M : ℝ≥0} (hM : ∀ x, f x ≤ M) (h1 : ∫⁻ x, (f x : ℝ≥0∞) = 1) (s₀ s₁ : ℝ) (A : Set ℝ) :
    |(volume.withDensity fun x => (f (x - s₀) : ℝ≥0∞)).real A -
        (volume.withDensity fun x => (f (x - s₁) : ℝ≥0∞)).real A| ≤ M * |s₀ - s₁| := by
  have := withDensity_sub_univ h1 s₀
  have := withDensity_sub_univ h1 s₁
  exact abs_measureReal_sub_le_of_measurableSet
    (fun _ hB => abs_measureReal_withDensity_comp_sub_le_of_measurableSet hf hM h1 s₀ s₁ hB) A

/-- Total variation is subadditive over independent coordinates, for a measurable event. -/
private theorem abs_measureReal_pi_sub_le_of_measurableSet : ∀ {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {ε : Fin n → ℝ},
    (∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε i) →
    ∀ {A : Set (∀ i, α i)}, MeasurableSet A →
      |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ ∑ i, ε i
  | 0, _, _, μ, ν, _, _, _, _, _, _ => by
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, α, _, μ, ν, _, _, ε, hε, A, hA => by
    set e := MeasurableEquiv.piFinSuccAbove α 0
    set P := Measure.pi fun j => μ (Fin.succAbove 0 j)
    set Q := Measure.pi fun j => ν (Fin.succAbove 0 j)
    have hB : MeasurableSet (e.symm ⁻¹' A) := hA.preimage e.symm.measurable
    have hμ := ((measurePreserving_piFinSuccAbove μ 0).symm e).measure_preimage hA.nullMeasurableSet
    have hν := ((measurePreserving_piFinSuccAbove ν 0).symm e).measure_preimage hA.nullMeasurableSet
    rw [measureReal_def, measureReal_def, ← hμ, ← hν]
    -- Change the first coordinate, then the others.
    have h₀ : |((μ 0).prod P).real (e.symm ⁻¹' A) - ((ν 0).prod P).real (e.symm ⁻¹' A)| ≤ ε 0 := by
      rw [← Measure.prod_swap (μ := P), ← Measure.prod_swap (μ := P), map_measureReal_apply
        measurable_swap hB, map_measureReal_apply measurable_swap hB]
      have := abs_measureReal_prod_inter_sub_le P (μ 0) (ν 0) univ
        (Prod.swap ⁻¹' (e.symm ⁻¹' A)) (hε 0)
      rw [univ_prod_univ, inter_univ, probReal_univ, one_mul] at this
      exact this.trans (min_le_left _ _)
    have h₁ : |((ν 0).prod P).real (e.symm ⁻¹' A) - ((ν 0).prod Q).real (e.symm ⁻¹' A)| ≤
        ∑ j : Fin n, ε j.succ := by
      have := abs_measureReal_prod_inter_sub_le (ν 0) P Q univ (e.symm ⁻¹' A)
        fun B hB' => abs_measureReal_pi_sub_le_of_measurableSet (fun j => μ (Fin.succAbove 0 j))
          (fun j => ν (Fin.succAbove 0 j)) (fun j => hε _) hB'
      rw [univ_prod_univ, inter_univ, probReal_univ, one_mul] at this
      simpa using this.trans (min_le_left _ _)
    rw [Fin.sum_univ_succ, ← measureReal_def, ← measureReal_def]
    exact (abs_sub_le _ _ _).trans (add_le_add h₀ h₁)

/-- **Total variation is subadditive over independent coordinates.** If the coordinate laws
`μ i` and `ν i` differ by at most `ε i` on every measurable event, the product laws differ by at
most `Σ ε i` on every event. -/
theorem abs_measureReal_pi_sub_le {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {ε : Fin n → ℝ}
    (hε : ∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε i) (A : Set (∀ i, α i)) :
    |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ ∑ i, ε i :=
  abs_measureReal_sub_le_of_measurableSet
    (fun _ hB => abs_measureReal_pi_sub_le_of_measurableSet μ ν hε hB) A

/-! ### Log-concave densities -/

/-- A function `f : ℝ → ℝ≥0` is **log-concave** when `f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) x + θ y)`
for all `x`, `y` and `θ ∈ [0, 1]`, that is, `log f` is concave where `f > 0` and the set
`{f > 0}` is an interval. Gaussian, Laplace, logistic, exponential and uniform densities are
log-concave. -/
@[expose] def IsLogConcave (f : ℝ → ℝ≥0) : Prop :=
  ∀ x y θ : ℝ, 0 ≤ θ → θ ≤ 1 → f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y)

/-- A log-concave function is unimodal: `min (f x) (f z) ≤ f y` for `x ≤ y ≤ z`. -/
theorem IsLogConcave.quasiconcaveOn {f : ℝ → ℝ≥0} (hf : IsLogConcave f) :
    QuasiconcaveOn ℝ univ f := by
  refine fun r => convex_iff_ordConnected.2 ⟨fun x hx z hz y ⟨hxy, hyz⟩ => ⟨mem_univ y, ?_⟩⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · exact hx.2
  set θ := (y - x) / (z - x)
  have hzx : 0 < z - x := by linarith
  have hθ : θ * (z - x) = y - x := div_mul_cancel₀ _ hzx.ne'
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hzx.le
  have hθ1 : θ ≤ 1 := (div_le_one hzx).2 (by linarith)
  have h := hf x z θ hθ0 hθ1
  rw [show (1 - θ) * x + θ * z = y by linear_combination hθ] at h
  have hm : min (f x) (f z) = min (f x) (f z) ^ (1 - θ) * min (f x) (f z) ^ θ := by
    rw [← NNReal.rpow_add' (by norm_num), sub_add_cancel, NNReal.rpow_one]
  calc r ≤ min (f x) (f z) := le_min hx.2 hz.2
    _ = min (f x) (f z) ^ (1 - θ) * min (f x) (f z) ^ θ := hm
    _ ≤ f x ^ (1 - θ) * f z ^ θ := mul_le_mul' (NNReal.rpow_le_rpow (min_le_left _ _)
        (by linarith)) (NNReal.rpow_le_rpow (min_le_right _ _) hθ0)
    _ ≤ f y := h

/-- The two-point inequality: `f x f (y + t) ≤ f (x + t) f y` for `x ≤ y` and `t ≥ 0`. -/
private theorem IsLogConcave.mul_le_mul {f : ℝ → ℝ≥0} (hf : IsLogConcave f) {x y t : ℝ}
    (hxy : x ≤ y) (ht : 0 ≤ t) : f x * f (y + t) ≤ f (x + t) * f y := by
  rcases (add_nonneg (sub_nonneg.2 hxy) ht).eq_or_lt with h | h
  · obtain rfl : y = x := by linarith
    obtain rfl : t = 0 := by linarith
    rw [mul_comm]
  set θ := t / (y - x + t)
  have hθ : θ * (y - x + t) = t := div_mul_cancel₀ _ h.ne'
  have hθ0 : 0 ≤ θ := div_nonneg ht h.le
  have hθ1 : θ ≤ 1 := (div_le_one h).2 (by linarith)
  have h1 := hf x (y + t) θ hθ0 hθ1
  have h2 := hf x (y + t) (1 - θ) (by linarith) (by linarith)
  rw [show (1 - θ) * x + θ * (y + t) = x + t by linear_combination hθ] at h1
  rw [show (1 - (1 - θ)) * x + (1 - θ) * (y + t) = y by linear_combination -hθ] at h2
  calc f x * f (y + t) = f x ^ ((1 - θ) + (1 - (1 - θ))) * f (y + t) ^ (θ + (1 - θ)) := by
        norm_num
    _ = (f x ^ (1 - θ) * f (y + t) ^ θ) * (f x ^ (1 - (1 - θ)) * f (y + t) ^ (1 - θ)) := by
        rw [NNReal.rpow_add' (by norm_num), NNReal.rpow_add' (by norm_num)]; ring
    _ ≤ f (x + t) * f y := mul_le_mul' h1 h2

/-- The right tail of a log-concave density with total mass at most `1` decays geometrically at
the rate `f x₀`: `(1 + f x₀ t)^n P(X > x₀ + n t) ≤ P(X > x₀)`. -/
private theorem pow_mul_withDensity_Ioi_le {f : ℝ → ℝ≥0} (hf : IsLogConcave f)
    (h1 : ∫⁻ x, (f x : ℝ≥0∞) ≤ 1) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (1 + f x₀ * ENNReal.ofReal t) ^ n *
        volume.withDensity (fun x => (f x : ℝ≥0∞)) (Ioi (x₀ + n * t)) ≤
      volume.withDensity (fun x => (f x : ℝ≥0∞)) (Ioi x₀) := by
  set ν := volume.withDensity fun x => (f x : ℝ≥0∞)
  have hν : ∀ S, MeasurableSet S → ν S ≤ 1 := fun S hS => by
    rw [withDensity_apply _ hS]; exact (setLIntegral_le_lintegral _ _).trans h1
  -- `f x₀ P(X > x₀ + u) ≤ f (x₀ + u) P(X > x₀)` for `u ≥ 0`.
  have hu : ∀ u, 0 ≤ u → (f x₀ : ℝ≥0∞) * ν (Ioi (x₀ + u)) ≤ f (x₀ + u) * ν (Ioi x₀) := by
    intro u hu
    have hpre : (· - u) ⁻¹' Ioi x₀ = Ioi (x₀ + u) := by ext; simp
    rw [withDensity_apply _ measurableSet_Ioi, withDensity_apply _ measurableSet_Ioi, ← hpre,
      ← setLIntegral_comp_add_right _ measurableSet_Ioi, ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact hf.mul_le_mul (le_of_lt hy) hu
  -- One step: `(1 + f x₀ t) P(X > x₀ + s + t) ≤ P(X > x₀ + s)`.
  have hstep : ∀ s, 0 ≤ s →
      (1 + f x₀ * ENNReal.ofReal t) * ν (Ioi (x₀ + s + t)) ≤ ν (Ioi (x₀ + s)) := by
    intro s hs
    have hint : f x₀ * ENNReal.ofReal t * ν (Ioi (x₀ + s + t)) ≤
        ν (Ioc (x₀ + s) (x₀ + s + t)) * ν (Ioi x₀) := by
      have hpre : (· - x₀) ⁻¹' Ioc s (s + t) = Ioc (x₀ + s) (x₀ + s + t) := by
        ext z; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;>
          linarith [h.1, h.2]
      calc f x₀ * ENNReal.ofReal t * ν (Ioi (x₀ + s + t))
          = ∫⁻ _ in Ioc s (s + t), (f x₀ : ℝ≥0∞) * ν (Ioi (x₀ + s + t)) := by
            rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]; ring
        _ ≤ ∫⁻ u in Ioc s (s + t), (f (u + x₀) : ℝ≥0∞) * ν (Ioi x₀) := by
            refine setLIntegral_mono' measurableSet_Ioc fun u hu' => ?_
            refine le_trans ?_ ((hu u (hs.trans hu'.1.le)).trans_eq (by rw [add_comm]))
            exact mul_le_mul_right (measure_mono (Ioi_subset_Ioi (by
              have := hu'.2; linarith))) _
        _ = ν (Ioc (x₀ + s) (x₀ + s + t)) * ν (Ioi x₀) := by
            rw [lintegral_mul_const' _ _
                (ne_top_of_le_ne_top ENNReal.one_ne_top (hν _ measurableSet_Ioi)),
              setLIntegral_comp_add_right (fun z => (f z : ℝ≥0∞)) measurableSet_Ioc, hpre,
              withDensity_apply _ measurableSet_Ioc]
    have hsplit : ν (Ioi (x₀ + s)) = ν (Ioc (x₀ + s) (x₀ + s + t)) + ν (Ioi (x₀ + s + t)) := by
      rw [← measure_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Ioc_union_Ioi_eq_Ioi (by linarith)]
    rw [hsplit, add_mul, one_mul, add_comm]
    gcongr
    exact hint.trans (mul_le_of_le_one_right' (hν _ measurableSet_Ioi))
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x₀ + ((n + 1 : ℕ) : ℝ) * t = x₀ + n * t + t := by push_cast; ring
    rw [e, pow_succ, mul_assoc]
    exact (mul_le_mul_right (hstep _ (by positivity)) _).trans ih

/-- **Log-concave tails.** A log-concave probability density `f` concentrates around every point
`x₀` at the rate `f x₀`: `P(|X - x₀| > n t) ≤ (1 + f x₀ t)^{-n}` for `t ≥ 0` (for large `n` and
fixed `n t` this tends to `e^{-f x₀ n t}`). -/
theorem measureReal_lt_abs_sub_le {f : ℝ → ℝ≥0} (hf : IsLogConcave f)
    (h1 : ∫⁻ x, (f x : ℝ≥0∞) = 1) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (volume.withDensity fun x => (f x : ℝ≥0∞)).real {x | n * t < |x - x₀|} ≤
      ((1 + f x₀ * t) ^ n)⁻¹ := by
  set ν := volume.withDensity fun x => (f x : ℝ≥0∞)
  -- The left tail is the right tail of the reflected density.
  have hg : IsLogConcave fun x => f (-x) := fun x y θ h0 h1 => by
    convert hf (-x) (-y) θ h0 h1 using 2; ring
  have hg1 : ∫⁻ x, (f (-x) : ℝ≥0∞) ≤ 1 :=
    (lintegral_neg_eq_self (μ := volume) (fun x => (f x : ℝ≥0∞))).trans_le h1.le
  have hL := pow_mul_withDensity_Ioi_le hg hg1 (-x₀) ht n
  have href : ∀ c, (volume.withDensity fun x => (f (-x) : ℝ≥0∞)) (Ioi (-c)) = ν (Iio c) := by
    intro c
    rw [withDensity_apply _ measurableSet_Ioi,
      setLIntegral_comp_neg (fun z => (f z : ℝ≥0∞)) measurableSet_Ioi,
      withDensity_apply _ measurableSet_Iio]
    simp
  rw [show -x₀ + n * t = -(x₀ - n * t) by ring, href, href, neg_neg] at hL
  have hR := pow_mul_withDensity_Ioi_le hf h1.le x₀ ht n
  have hsub : {x | n * t < |x - x₀|} ⊆ Ioi (x₀ + n * t) ∪ Iio (x₀ - n * t) := fun x hx => by
    rcases lt_abs.1 (show (n : ℝ) * t < |x - x₀| from hx) with h | h
    · left; change _ < x; linarith
    · right; change x < _; linarith
  have hK : (1 + (f x₀ : ℝ≥0∞) * ENNReal.ofReal t) ^ n = ENNReal.ofReal ((1 + f x₀ * t) ^ n) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have htot : ν (Ioi x₀) + ν (Iio x₀) ≤ 1 := by
    rw [← measure_union (disjoint_left.2 fun x h h' => lt_asymm h h') measurableSet_Iio]
    refine (measure_mono (subset_univ _)).trans_eq ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
  have hmain : ν {x | n * t < |x - x₀|} * ENNReal.ofReal ((1 + f x₀ * t) ^ n) ≤ 1 := by
    rw [← hK, mul_comm]
    calc _ ≤ (1 + (f x₀ : ℝ≥0∞) * ENNReal.ofReal t) ^ n *
          (ν (Ioi (x₀ + n * t)) + ν (Iio (x₀ - n * t))) := by
          gcongr; exact (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ν (Ioi x₀) + ν (Iio x₀) := by rw [mul_add]; exact add_le_add hR hL
      _ ≤ 1 := htot
  have hpos : 0 < (1 + f x₀ * t) ^ n := by positivity
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_inv_of_pos hpos]
  exact ENNReal.le_inv_iff_mul_le.2 hmain

/-! ### The spread test -/

/-- The Chernoff bound for a count of events, for a measurable event. -/
private theorem measureReal_le_card_le_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {E : Set Ω} [DecidablePred (· ∈ E)]
    (hE : MeasurableSet E) (m k : ℕ) {p r : ℝ} (hp : ρ.real E ≤ p) (hr : 1 ≤ r) :
    (Measure.pi fun _ : Fin m => ρ).real {x | k ≤ #{i | x i ∈ E}} ≤
      (1 + (r - 1) * p) ^ m / r ^ k := by
  set φ : Ω → ℝ := fun y => 1 + E.indicator (fun _ => r - 1) y
  have hφ : ∀ y, φ y = if y ∈ E then r else 1 := fun y => by
    by_cases h : y ∈ E <;> simp [φ, h]
  have hφi : Integrable φ ρ := (integrable_const 1).add ((integrable_const _).indicator hE)
  have hint : ∫ y, φ y ∂ρ = 1 + (r - 1) * ρ.real E := by
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hE), integral_const,
      integral_indicator_const _ hE]
    simp [smul_eq_mul, mul_comm]
  have hg : ∀ x : Fin m → Ω, ∏ i, φ (x i) = r ^ #{i | x i ∈ E} := fun x => by
    simp_rw [hφ]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : Fin m => ρ)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => by
      rw [hφ]; split_ifs <;> linarith) (Integrable.fintype_prod fun _ => hφi) (r ^ k)
  rw [integral_fintype_prod_eq_pow, hint, Fintype.card_fin] at hmk
  have hsub : {x : Fin m → Ω | k ≤ #{i | x i ∈ E}} ⊆ {x | r ^ k ≤ ∏ i, φ (x i)} :=
    fun x hx => by simp only [mem_ofPred_eq, hg]; exact pow_le_pow_right₀ hr hx
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc _ ≤ r ^ k * (Measure.pi fun _ : Fin m => ρ).real {x | r ^ k ≤ ∏ i, φ (x i)} := by
        exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
    _ ≤ (1 + (r - 1) * ρ.real E) ^ m := hmk
    _ ≤ (1 + (r - 1) * p) ^ m :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.2 hr) measureReal_nonneg))
          (add_le_add_right (mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hr)) 1) m

/-- **Chernoff bound for a count of events.** Among `m` independent samples of `ρ`, at least `k`
fall in an event of probability at most `p` with probability at most `(1 + (r - 1) p)^m / r^k`,
for every `r ≥ 1`. Markov's inequality for `r ^ (count)`, whose mean is `(1 + (r - 1) ρ(E))^m`. -/
theorem measureReal_le_card_le {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (E : Set Ω) [DecidablePred (· ∈ E)] (m k : ℕ) {p r : ℝ}
    (hp : ρ.real E ≤ p) (hr : 1 ≤ r) :
    (Measure.pi fun _ : Fin m => ρ).real {x | k ≤ #{i | x i ∈ E}} ≤
      (1 + (r - 1) * p) ^ m / r ^ k := by
  classical
  -- Pass to a measurable hull of `E`: it has the same probability and contains more samples.
  have hsub : {x : Fin m → Ω | k ≤ #{i | x i ∈ E}} ⊆
      {x | k ≤ #{i | x i ∈ toMeasurable ρ E}} := fun x hx =>
    (show k ≤ #{i | x i ∈ E} from hx).trans (Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ h => subset_toMeasurable ρ E h))
  refine (measureReal_mono hsub).trans
    (measureReal_le_card_le_of_measurableSet ρ (measurableSet_toMeasurable ρ E) m k ?_ hr)
  rwa [measureReal_def, measure_toMeasurable, ← measureReal_def]

/-- **The spread test.** Accept `m` pairs `(x_i, x'_i)` of noise-only samples when at least `k`
pairs are more than `w` apart. -/
def spreadAccept (m k : ℕ) (w : ℝ) : Set (Fin m → ℝ × ℝ) :=
  {x | k ≤ #{i | w < |(x i).1 - (x i).2|}}

/-- Membership in the spread test. -/
theorem mem_spreadAccept {m k : ℕ} {w : ℝ} {x : Fin m → ℝ × ℝ} :
    x ∈ spreadAccept m k w ↔ k ≤ #{i | w < |(x i).1 - (x i).2|} :=
  Iff.rfl

/-- The spread test is a measurable set of records. -/
theorem measurableSet_spreadAccept (m k : ℕ) (w : ℝ) : MeasurableSet (spreadAccept m k w) := by
  classical
  have hE : MeasurableSet {z : ℝ × ℝ | w < |z.1 - z.2|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hc : Measurable fun x : Fin m → ℝ × ℝ => #{i | w < |(x i).1 - (x i).2|} := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hE.preimage (measurable_pi_apply i)) measurable_const measurable_const
  exact hc measurableSet_Ici

/-- **Peaked log-concave noise rarely passes the spread test.** If the noise-only samples are
independent with a log-concave density `f` and `f x₀ ≥ M` somewhere, a pair is more than
`w ≥ 2 n t` apart with probability at most `2 / (1 + M t)^n`, and the test accepts with
probability at most `(1 + (r - 1) · 2 / (1 + M t)^n)^m / r^k` for every `r ≥ 1`. -/
theorem measureReal_spreadAccept_le {f : ℝ → ℝ≥0} (hf : IsLogConcave f)
    (h1 : ∫⁻ x, (f x : ℝ≥0∞) = 1) {x₀ M t w r : ℝ} (hM : M ≤ f x₀) (hM0 : 0 ≤ M) (ht : 0 ≤ t)
    {n : ℕ} (htw : 2 * n * t ≤ w) (hr : 1 ≤ r) (m k : ℕ) :
    (Measure.pi fun _ : Fin m => (volume.withDensity fun x => (f x : ℝ≥0∞)).prod
        (volume.withDensity fun x => (f x : ℝ≥0∞))).real (spreadAccept m k w) ≤
      (1 + (r - 1) * (2 / (1 + M * t) ^ n)) ^ m / r ^ k := by
  set ν := volume.withDensity fun x => (f x : ℝ≥0∞)
  have : IsProbabilityMeasure ν := by simpa using withDensity_sub_univ h1 0
  set D := {x : ℝ | n * t < |x - x₀|}
  have hνD : ν.real D ≤ ((1 + M * t) ^ n)⁻¹ :=
    (measureReal_lt_abs_sub_le hf h1 x₀ ht n).trans (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) n))
  refine measureReal_le_card_le _ {z : ℝ × ℝ | w < |z.1 - z.2|} m k ?_ hr
  calc (ν.prod ν).real {z : ℝ × ℝ | w < |z.1 - z.2|} ≤
        (ν.prod ν).real (D ×ˢ univ ∪ univ ×ˢ D) := by
        refine measureReal_mono fun z hz => ?_
        have hz' : w < |z.1 - z.2| := hz
        by_contra hc
        simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, D, mem_ofPred_eq,
          not_lt] at hc
        have : |z.1 - z.2| ≤ |z.1 - x₀| + |z.2 - x₀| := by
          calc |z.1 - z.2| = |(z.1 - x₀) - (z.2 - x₀)| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
    _ ≤ (ν.prod ν).real (D ×ˢ univ) + (ν.prod ν).real (univ ×ˢ D) := measureReal_union_le _ _
    _ = 2 * ν.real D := by rw [measureReal_prod_prod, measureReal_prod_prod]; simp; ring
    _ ≤ 2 / (1 + M * t) ^ n := by rw [div_eq_mul_inv]; gcongr

/-- **A measured floor for log-concave noise bounds the advantage.** Before the attack, `m`
pairs of noise-only samples are independent with a log-concave density `f`, independent of the
secret and of the attack traces, and the `N` attack traces are released only if the spread test
accepts. Sample `l` of trace `j` is `s_b j l` plus noise of density `f' j l`, independent across
all samples, quasi-concave, with `sup f' j l ≤ sup f` (stationarity), and the signals differ by
at most `a` in `ℓ¹` per trace. Then every event of the released record has advantage at most
`max (N a M) ((1 + (r - 1) · 2 / (1 + M t)^n)^m / r^k)`: if `f ≤ M`, the attack noise is at most
`M` and the shift bound holds; otherwise the test passes rarely. -/
theorem abs_measureReal_spreadAccept_prod_sub_le {m k N d n : ℕ} {f : ℝ → ℝ≥0}
    (hf : IsLogConcave f) (h1 : ∫⁻ x, (f x : ℝ≥0∞) = 1) {f' : Fin N → Fin d → ℝ → ℝ≥0}
    (hf' : ∀ j l, QuasiconcaveOn ℝ univ (f' j l)) (h1' : ∀ j l, ∫⁻ x, (f' j l x : ℝ≥0∞) = 1)
    (hstat : ∀ j l x, (f' j l x : ℝ≥0∞) ≤ ⨆ y, (f y : ℝ≥0∞))
    {M t w r a : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (htw : 2 * n * t ≤ w) (hr : 1 ≤ r)
    {s₀ s₁ : Fin N → Fin d → ℝ} (hs : ∀ j, ∑ l, |s₀ j l - s₁ j l| ≤ a)
    (B : Set ((Fin m → ℝ × ℝ) × (Fin N → Fin d → ℝ))) :
    |((Measure.pi fun _ : Fin m => (volume.withDensity fun x => (f x : ℝ≥0∞)).prod
            (volume.withDensity fun x => (f x : ℝ≥0∞))).prod
          (Measure.pi fun j => Measure.pi fun l =>
            volume.withDensity fun x => (f' j l (x - s₀ j l) : ℝ≥0∞))).real
          (B ∩ spreadAccept m k w ×ˢ univ) -
        ((Measure.pi fun _ : Fin m => (volume.withDensity fun x => (f x : ℝ≥0∞)).prod
            (volume.withDensity fun x => (f x : ℝ≥0∞))).prod
          (Measure.pi fun j => Measure.pi fun l =>
            volume.withDensity fun x => (f' j l (x - s₁ j l) : ℝ≥0∞))).real
          (B ∩ spreadAccept m k w ×ˢ univ)| ≤
      max (N * a * M) ((1 + (r - 1) * (2 / (1 + M * t) ^ n)) ^ m / r ^ k) := by
  set ν := volume.withDensity fun x => (f x : ℝ≥0∞)
  have : IsProbabilityMeasure ν := by simpa using withDensity_sub_univ h1 0
  have hP : ∀ (s : Fin N → Fin d → ℝ) j l,
      IsProbabilityMeasure (volume.withDensity fun x => (f' j l (x - s j l) : ℝ≥0∞)) :=
    fun s j l => withDensity_sub_univ (h1' j l) _
  set τ := Measure.pi fun _ : Fin m => ν.prod ν
  have hle1 : τ.real (spreadAccept m k w) ≤ 1 := measureReal_le_one
  by_cases hgood : ∀ x, (f x : ℝ) ≤ M
  · have hf'M : ∀ j l x, f' j l x ≤ M.toNNReal := fun j l x => by
      have : (f' j l x : ℝ≥0∞) ≤ ENNReal.ofReal M := (hstat j l x).trans (iSup_le fun y => by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hgood y))
      exact ENNReal.coe_le_coe.1 this
    have hNa : 0 ≤ (N : ℝ) * a := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hN]
      · exact mul_nonneg (Nat.cast_nonneg _)
          ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hs ⟨0, hN⟩))
    refine (abs_measureReal_prod_inter_sub_le τ _ _ _ B (ε := N * a * M) fun A _ => ?_).trans
      (le_max_of_le_left ((mul_le_of_le_one_left (le_min (mul_nonneg hNa hM) zero_le_one)
        hle1).trans (min_le_left _ _)))
    refine (abs_measureReal_pi_sub_le _ _ (ε := fun _ => a * M) (fun j A' _ => ?_) A).trans
      (by simp [mul_assoc])
    refine (abs_measureReal_pi_sub_le _ _ (ε := fun l => M * |s₀ j l - s₁ j l|)
      (fun l A'' _ => ?_) A').trans ?_
    · have := abs_measureReal_withDensity_comp_sub_le (hf' j l) (hf'M j l) (h1' j l) (s₀ j l)
        (s₁ j l) A''
      rwa [Real.coe_toNNReal _ hM] at this
    · rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (hs j) hM
  · push Not at hgood
    obtain ⟨x₀, hx₀⟩ := hgood
    -- Both released probabilities lie in `[0, τ(Acc)]`, and `τ(Acc) ≤ β`.
    have hle : ∀ (μ : Measure (Fin N → Fin d → ℝ)) [IsProbabilityMeasure μ],
        (τ.prod μ).real (B ∩ spreadAccept m k w ×ˢ univ) ≤ τ.real (spreadAccept m k w) :=
      fun μ _ => (measureReal_mono inter_subset_right).trans_eq
        (by rw [measureReal_prod_prod, probReal_univ, mul_one])
    exact le_max_of_le_right ((abs_sub_le_of_nonneg_of_le measureReal_nonneg (hle _)
      measureReal_nonneg (hle _)).trans
        (measureReal_spreadAccept_le hf h1 hx₀.le hM ht htw hr m k))

end Cslib.Probability
