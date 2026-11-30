/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.AbsSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Convex.Basic

/-!
# The diagonal rate of points in a ball

[OpenAI, Lemma 2.2][OpenAI2026HamiltonianPermanent] bounds the diagonal rate `δ(A)` of `n` sites
in a ball of radius `r` of a geodesic metric space `Y`, placed at coordinate zero of `Y × ℓ₂`, by
`O(r √(log n))`. This file proves the explicit form `δ(A) ≤ r (2 √(π log n) + 1)`
(`Cslib.DiagonalRate.Axioms.le_of_dist_le`) for any `δ` with three properties, collected in
`Cslib.DiagonalRate.Axioms`, on nonempty sets: monotonicity, submodularity on intersecting sets,
and the paper's *patch formula*, that `δ` is the mean width `√(2π) 𝔼 max_{v ∈ V} ⟨G, v⟩` on
every isometric copy of a convex Euclidean set. The paper proves the patch formula for spectral
prices from the flat law and submodularity of [OpenAI2026EuclideanSpectrum]; that derivation, and
the connection to spectral prices, are not formalized here: the three properties are hypotheses.

The proof follows the paper's. A base set `F` at the centre `o` (here the vertices of a cube
`{-c, c}^j` and the origin, in `j` Euclidean directions, in place of the paper's net of a ball)
gives `δ(A) ≤ δ(F) + ∑_{a ∈ A} (δ(F ∪ {a}) - δ(F))` (`Cslib.DiagonalRate.Axioms.le_add_sum`).
For each site `a`, the product of the geodesic `[o, a]` with the `j` directions is a convex
Euclidean patch containing `F` and `a` (`Cslib.DiagonalRate.Axioms.patch_eq`), on which the patch
formula computes `δ(F) = √(2π) c j 𝔼|G|` and the increment `√(2π) 𝔼 (d(o, a) G₀ - c ∑ |G_i|)₊`.
With `c = r t / (j 𝔼|G|)`, the cube term concentrates at `r t` with error `r t / (𝔼|G| √j)`
(`ProbabilityTheory.integral_abs_sum_abs_sub_le`), so
`δ(A) ≤ √(2π) r (t + n 𝔼 (G - t)₊) + O(1/√j)` (`Cslib.DiagonalRate.Axioms.le_of_dim`). Letting
`j → ∞` and taking `t = √(2 log n)` (`ProbabilityTheory.sqrt_two_log_add_mul_integral_posPart_le`)
gives the bound.

## Main definitions

* `Cslib.DiagonalRate.meanWidth`: the mean width of a finite subset of `ℝ^k`.
* `Cslib.DiagonalRate.Axioms`: monotonicity, submodularity and the patch formula.

## Main results

* `Cslib.DiagonalRate.Axioms.le_add_sum`: adding points one at a time.
* `Cslib.DiagonalRate.Axioms.patch_eq`: the base set and one site in a Euclidean patch.
* `Cslib.DiagonalRate.Axioms.le_of_dim`: the bound with `j` Euclidean directions.
* `Cslib.DiagonalRate.Axioms.le_of_dist_le`: `δ(A) ≤ r (2 √(π log n) + 1)`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 2.2][OpenAI2026HamiltonianPermanent]
* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum]
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset

namespace Cslib.DiagonalRate

/-- The *mean width* of a finite set `V` of a Euclidean space, `√(2π) 𝔼 max_{v ∈ V} ⟨G, v⟩` for a
standard Gaussian vector `G` (`0` for the empty set). -/
@[expose] noncomputable def meanWidth {k : ℕ} (V : Finset (EuclideanSpace ℝ (Fin k))) : ℝ :=
  if h : V.Nonempty then
    √(2 * π) * ∫ g, V.sup' h (fun v => ∑ i, g i * v i) ∂gaussianPi k
  else 0

/-- The properties of the *diagonal rate* `δ` of the finite sets of sites that the proof of
[OpenAI, Lemma 2.2][OpenAI2026HamiltonianPermanent] uses, on nonempty sets, where the paper
defines it: it is monotone; it is submodular on
intersecting sets [OpenAI2026EuclideanSpectrum, submodularity]; and on every isometric copy of a
convex subset of a Euclidean space it is the mean width (the paper's patch formula, from the flat
law of [OpenAI2026EuclideanSpectrum]). -/
structure Axioms {X : Type*} [PseudoMetricSpace X] [DecidableEq X] (δ : Finset X → ℝ) : Prop where
  mono : ∀ ⦃S T : Finset X⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T
  submod : ∀ ⦃S T : Finset X⦄, (S ∩ T).Nonempty → δ (S ∪ T) + δ (S ∩ T) ≤ δ S + δ T
  patch : ∀ (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin k))), Convex ℝ C →
    ∀ e : EuclideanSpace ℝ (Fin k) → X, (∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) →
      ∀ V : Finset (EuclideanSpace ℝ (Fin k)), V.Nonempty → ↑V ⊆ C →
        δ (V.image e) = meanWidth V

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {δ : Finset X → ℝ}

/-- **Adding points one at a time**: by submodularity, adding `A` to a nonempty `F` costs at most
the sum of the costs of adding each point of `A` to `F` alone. -/
theorem Axioms.le_add_sum (hδ : Axioms δ) {F : Finset X} (hF : F.Nonempty) (A : Finset X) :
    δ (F ∪ A) ≤ δ F + ∑ a ∈ A, (δ (insert a F) - δ F) := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.sum_empty, add_zero]
  | insert a A ha ih =>
    rw [Finset.sum_insert ha]
    have hS : F ⊆ (F ∪ A) ∩ insert a F :=
      Finset.subset_inter Finset.subset_union_left (Finset.subset_insert _ _)
    have h := hδ.submod (hF.mono hS)
    have hunion : (F ∪ A) ∪ insert a F = F ∪ insert a A := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hunion] at h
    have hmono := hδ.mono hF hS
    linarith

/-! ### The cube -/

/-- The origin and the vertices of the cube `{-c, c}^j`. -/
@[expose] noncomputable def cube (j : ℕ) (c : ℝ) : Finset (EuclideanSpace ℝ (Fin j)) :=
  insert 0 (univ.image fun b : Fin j → Bool => WithLp.toLp 2 fun i => if b i then c else -c)

theorem cube_nonempty (j : ℕ) (c : ℝ) : (cube j c).Nonempty := ⟨0, mem_insert_self _ _⟩

/-- **The largest inner product with the cube** is `c ∑ |g_i|`. -/
theorem sup'_cube {j : ℕ} {c : ℝ} (hc : 0 ≤ c) (g : Fin j → ℝ) :
    (cube j c).sup' (cube_nonempty j c) (fun v => ∑ i, g i * v i) = c * ∑ i, |g i| := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v hv => ?_
    rcases Finset.mem_insert.1 hv with rfl | hv
    · simp only [PiLp.zero_apply, mul_zero, sum_const_zero]
      exact mul_nonneg hc (sum_nonneg fun i _ => abs_nonneg _)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      dsimp only
      split_ifs
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hc
      · rw [mul_neg, ← neg_mul, mul_comm c]
        exact mul_le_mul_of_nonneg_right (neg_le_abs _) hc
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
      (fun b : Fin j → Bool => WithLp.toLp 2 fun i => if b i then c else -c)
      (Finset.mem_univ fun i => decide (0 ≤ g i)))))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    dsimp only
    by_cases h : 0 ≤ g i
    · simp [h, abs_of_nonneg h, mul_comm]
    · simp [h, abs_of_neg (not_le.1 h), mul_comm]

/-! ### Integrals -/

/-- A linear form of the coordinates is integrable. -/
theorem integrable_lin {k : ℕ} (v : Fin k → ℝ) :
    Integrable (fun g : Fin k → ℝ => ∑ i, g i * v i) (gaussianPi k) := by
  refine integrable_finsetSum _ fun i _ => ?_
  exact (integrable_comp_eval (μ := fun _ : Fin k => gaussianReal 0 1)
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)).mul_const _

/-- The largest of finitely many linear forms is integrable. -/
theorem integrable_sup' {k : ℕ} {V : Finset (EuclideanSpace ℝ (Fin k))} (hV : V.Nonempty) :
    Integrable (fun g : Fin k → ℝ => V.sup' hV fun v => ∑ i, g i * v i) (gaussianPi k) := by
  have h := Finset.sup'_induction hV (fun v g => ∑ i, g i * v i)
    (p := fun f : (Fin k → ℝ) → ℝ => Integrable f (gaussianPi k))
    (fun f hf f' hf' => hf.sup hf') fun v _ => integrable_lin v
  convert h using 1
  funext g
  rw [Finset.sup'_apply]

/-- Dropping the first coordinate preserves the Gaussian measure. -/
theorem measurePreserving_tail (j : ℕ) :
    MeasurePreserving (fun g : Fin (j + 1) → ℝ => fun i => g i.succ) (gaussianPi (j + 1))
      (gaussianPi j) := by
  have h := (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianPi j)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => gaussianReal 0 1) 0)
  convert h using 1
  funext g
  ext i
  rfl

/-! ### The patches -/

variable {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The `ℓ²` distance of two points of `Y × E`. -/
theorem dist_toLp (y y' : Y) (u u' : E) :
    dist (WithLp.toLp 2 (y, u)) (WithLp.toLp 2 (y', u')) = √(dist y y' ^ 2 + dist u u' ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, rpow_two, sqrt_eq_rpow, one_div]
  rfl

/-- The last coordinates of a point of `ℝ^{j+1}`. -/
@[expose] noncomputable def tail {j : ℕ} (x : EuclideanSpace ℝ (Fin (j + 1))) :
    EuclideanSpace ℝ (Fin j) :=
  WithLp.toLp 2 fun i => x i.succ

theorem dist_eq_tail {j : ℕ} (x y : EuclideanSpace ℝ (Fin (j + 1))) :
    dist x y = √(dist (x 0) (y 0) ^ 2 + dist (tail x) (tail y) ^ 2) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ,
    sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

/-- **The patch of a segment**: the segment `[o, a]` of a geodesic `γ` times the Euclidean
directions `L` of `E`, as an isometric copy of a convex subset of `ℝ^{j+1}`. -/
@[expose] noncomputable def patchMap {j : ℕ} (γ : ℝ → Y) (L : EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] E)
    (x : EuclideanSpace ℝ (Fin (j + 1))) : WithLp 2 (Y × E) :=
  WithLp.toLp 2 (γ (x 0), L (tail x))

theorem dist_patchMap {j : ℕ} {γ : ℝ → Y} {d : ℝ}
    (hγ : ∀ s ∈ Icc 0 d, ∀ s' ∈ Icc 0 d, dist (γ s) (γ s') = |s - s'|)
    (L : EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] E) (x : EuclideanSpace ℝ (Fin (j + 1)))
    (hx : x 0 ∈ Icc 0 d) (y : EuclideanSpace ℝ (Fin (j + 1))) (hy : y 0 ∈ Icc 0 d) :
    dist (patchMap γ L x) (patchMap γ L y) = dist x y := by
  rw [patchMap, patchMap, dist_toLp, hγ _ hx _ hy, L.dist_map, dist_eq_tail, Real.dist_eq,
    sq_abs]

theorem convex_patch {j : ℕ} (d : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin (j + 1)) | x 0 ∈ Icc 0 d} :=
  (convex_Icc 0 d).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (j + 1))).toLinearMap

/-! ### The two patches in coordinates -/

/-- A point of `ℝ^j`, placed in the hyperplane `x₀ = 0` of `ℝ^{j+1}`. -/
@[expose] noncomputable def lift {j : ℕ} (w : EuclideanSpace ℝ (Fin j)) :
    EuclideanSpace ℝ (Fin (j + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 w.ofLp)

/-- The point at height `d` on the first axis of `ℝ^{j+1}`. -/
@[expose] noncomputable def apex (j : ℕ) (d : ℝ) : EuclideanSpace ℝ (Fin (j + 1)) :=
  WithLp.toLp 2 (Fin.cons d 0)

theorem lift_apply_zero {j : ℕ} (w : EuclideanSpace ℝ (Fin j)) : lift w 0 = 0 := by
  simp [lift]

theorem tail_lift {j : ℕ} (w : EuclideanSpace ℝ (Fin j)) : tail (lift w) = w := by
  ext i
  simp [tail, lift]

theorem apex_apply_zero (j : ℕ) (d : ℝ) : apex j d 0 = d := by
  simp [apex]

theorem tail_apex (j : ℕ) (d : ℝ) : tail (apex j d) = 0 := by
  ext i
  simp [tail, apex]

theorem sum_mul_lift {j : ℕ} (g : Fin (j + 1) → ℝ) (w : EuclideanSpace ℝ (Fin j)) :
    ∑ i, g i * lift w i = ∑ i, g i.succ * w i := by
  simp [lift, Fin.sum_univ_succ]

theorem sum_mul_apex {j : ℕ} (g : Fin (j + 1) → ℝ) (d : ℝ) :
    ∑ i, g i * apex j d i = g 0 * d := by
  simp [apex, Fin.sum_univ_succ]

theorem sup'_image_lift_cube {j : ℕ} {c : ℝ} (hc : 0 ≤ c) (g : Fin (j + 1) → ℝ) :
    ((cube j c).image lift).sup' ((cube_nonempty j c).image _) (fun v => ∑ i, g i * v i) =
      c * ∑ i, |g (Fin.succ i)| := by
  rw [Finset.sup'_image]
  simp only [Function.comp_def, sum_mul_lift]
  exact sup'_cube hc fun i => g i.succ

/-- Integrating a function of the last coordinates. -/
theorem integral_tail {j : ℕ} {F : (Fin j → ℝ) → ℝ} (hF : AEStronglyMeasurable F (gaussianPi j)) :
    ∫ g, F (fun i => g i.succ) ∂gaussianPi (j + 1) = ∫ h, F h ∂gaussianPi j := by
  have hmp := measurePreserving_tail j
  rw [← hmp.map_eq] at hF
  rw [← integral_map hmp.aemeasurable hF, hmp.map_eq]

/-- **The width of the base patch**: the lifted cube has mean width `√(2π) c j 𝔼|G|`. -/
theorem meanWidth_image_lift_cube {j : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    meanWidth ((cube j c).image lift) =
      √(2 * π) * (c * (j * ∫ x, |x| ∂gaussianReal 0 1)) := by
  rw [meanWidth, dite_eq_left ((cube_nonempty j c).image _)]
  simp_rw [sup'_image_lift_cube hc]
  rw [integral_const_mul, integral_tail (F := fun h => ∑ i, |h i|)
    (by fun_prop : Continuous fun h : Fin j → ℝ => ∑ i, |h i|).aestronglyMeasurable,
    integral_sum_abs_pi]

/-- **The width added by the apex**: adding the point at height `d` adds
`√(2π) 𝔼 (d G₀ - c ∑ |G_i|)₊`. -/
theorem meanWidth_insert_apex_sub {j : ℕ} {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    meanWidth (insert (apex j d) ((cube j c).image lift)) - meanWidth ((cube j c).image lift) =
      √(2 * π) * ∫ g, max (g 0 * d - c * ∑ i, |g (Fin.succ i)|) 0 ∂gaussianPi (j + 1) := by
  have hne : ((cube j c).image lift).Nonempty := (cube_nonempty j c).image _
  rw [meanWidth, dite_eq_left (Finset.insert_nonempty _ _), meanWidth, dite_eq_left hne, ← mul_sub,
    ← integral_sub (integrable_sup' _) (integrable_sup' hne)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [Finset.sup'_insert (H := hne)]
  simp only [sum_mul_apex, sup'_image_lift_cube hc]
  rcases le_total (g 0 * d) (c * ∑ i, |g (Fin.succ i)|) with h | h
  · rw [sup_eq_right.2 h, max_eq_right (by linarith), sub_self]
  · rw [sup_eq_left.2 h, max_eq_left (by linarith)]

/-- The pointwise comparison behind the apex estimate. -/
theorem max_mul_sub_le {x d r t X : ℝ} (hd : 0 ≤ d) (hdr : d ≤ r) (hX : 0 ≤ X) :
    max (x * d - X) 0 ≤ r * max (x - t) 0 + |X - r * t| := by
  have h1 : 0 ≤ r * max (x - t) 0 := mul_nonneg (hd.trans hdr) (le_max_right _ _)
  refine max_le ?_ (add_nonneg h1 (abs_nonneg _))
  rcases le_total x 0 with hx | hx
  · nlinarith [mul_nonneg (neg_nonneg.2 hx) hd, abs_nonneg (X - r * t)]
  · have h2 : x * d ≤ x * r := mul_le_mul_of_nonneg_left hdr hx
    have h3 : r * (x - t) ≤ r * max (x - t) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hd.trans hdr)
    nlinarith [neg_abs_le (X - r * t)]

/-- **The apex estimate**: for `0 ≤ d ≤ r`, the added width is at most the Gaussian excess over
`t` at scale `r`, plus the deviation of `c ∑ |G_i|` from `r t`. -/
theorem integral_max_le {j : ℕ} {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hdr : d ≤ r) (t : ℝ) :
    ∫ g, max (g 0 * d - c * ∑ i, |g (Fin.succ i)|) 0 ∂gaussianPi (j + 1) ≤
      r * ∫ x, max (x - t) 0 ∂gaussianReal 0 1 + ∫ h, |c * ∑ i, |h i| - r * t| ∂gaussianPi j := by
  have hP : Integrable (fun x : ℝ => max (x - t) 0) (gaussianReal 0 1) :=
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).sub
      (integrable_const t)).pos_part
  have hS : Integrable (fun g : Fin (j + 1) → ℝ => ∑ i, |g (Fin.succ i)|) (gaussianPi (j + 1)) :=
    integrable_finsetSum _ fun i _ =>
      integrable_comp_eval (μ := fun _ : Fin (j + 1) => gaussianReal 0 1) (i := i.succ)
        integrable_abs_gaussianReal
  have h1 : Integrable (fun g : Fin (j + 1) → ℝ => r * max (g 0 - t) 0) (gaussianPi (j + 1)) :=
    (integrable_comp_eval (μ := fun _ : Fin (j + 1) => gaussianReal 0 1) (i := 0) hP).const_mul r
  have h2 : Integrable (fun g : Fin (j + 1) → ℝ => |c * ∑ i, |g (Fin.succ i)| - r * t|)
      (gaussianPi (j + 1)) :=
    ((hS.const_mul c).sub (integrable_const _)).abs
  calc ∫ g, max (g 0 * d - c * ∑ i, |g (Fin.succ i)|) 0 ∂gaussianPi (j + 1)
      ≤ ∫ g, (r * max (g 0 - t) 0 + |c * ∑ i, |g (Fin.succ i)| - r * t|) ∂gaussianPi (j + 1) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _) (h1.add h2)
          (ae_of_all _ fun g => max_mul_sub_le hd hdr
            (mul_nonneg hc (sum_nonneg fun _ _ => abs_nonneg _)))
    _ = r * ∫ x, max (x - t) 0 ∂gaussianReal 0 1 +
        ∫ h, |c * ∑ i, |h i| - r * t| ∂gaussianPi j := by
      rw [integral_add h1 h2, integral_const_mul,
        integral_comp_eval (μ := fun _ : Fin (j + 1) => gaussianReal 0 1) (i := 0)
          (f := fun x => max (x - t) 0) hP.aestronglyMeasurable,
        integral_tail (F := fun h => |c * ∑ i, |h i| - r * t|)
          (by fun_prop : Continuous fun h : Fin j → ℝ =>
            |c * ∑ i, |h i| - r * t|).aestronglyMeasurable]

/-- **Concentration of the cube term**: with `c = r t / (j 𝔼|G|)`, the mean deviation of
`c ∑ |G_i|` from `r t` is at most `r t / (𝔼|G| √j)`. -/
theorem integral_abs_sub_le {j : ℕ} (hj : 1 ≤ j) {r t : ℝ} (hrt : 0 ≤ r * t) :
    ∫ h, |r * t / (j * ∫ x, |x| ∂gaussianReal 0 1) * ∑ i, |h i| - r * t| ∂gaussianPi j ≤
      r * t / ((∫ x, |x| ∂gaussianReal 0 1) * √j) := by
  set m := ∫ x, |x| ∂gaussianReal 0 1
  have hm : 0 < m := integral_abs_gaussianReal_pos
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  set c := r * t / (j * m)
  have hc : 0 ≤ c := by positivity
  have hcm : r * t = c * (j * m) := by simp only [c]; field_simp
  have hfun : (fun h : Fin j → ℝ => |c * ∑ i, |h i| - r * t|) =
      fun h => c * |∑ i, |h i| - j * m| := by
    funext h
    rw [hcm, ← mul_sub, abs_mul, abs_of_nonneg hc]
  rw [hfun, integral_const_mul]
  calc c * ∫ h, |∑ i, |h i| - j * m| ∂gaussianPi j ≤ c * √j :=
        mul_le_mul_of_nonneg_left (integral_abs_sum_abs_sub_le j) hc
    _ = r * t / (m * √j) := by
      have hsj := mul_self_sqrt (Nat.cast_nonneg (α := ℝ) j)
      have : 0 < √(j : ℝ) := sqrt_pos.2 hj'
      simp only [c]
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (r * t * m) * hsj

/-! ### The patches in `Y × E` -/

/-- **The two patches of a point**: with a geodesic `γ` from `o` to `a` and Euclidean directions
`L`, the base set (the cube at `o`) and the base set with `(a, 0)` added are isometric copies of
the lifted cube and of the lifted cube with an apex at height `dist o a`. -/
theorem Axioms.patch_eq [DecidableEq (WithLp 2 (Y × E))] {δ : Finset (WithLp 2 (Y × E)) → ℝ}
    (hδ : Axioms δ) {j : ℕ} (L : EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] E) (c : ℝ) {o a : Y}
    {γ : ℝ → Y} (hγo : γ 0 = o) (hγa : γ (dist o a) = a)
    (hγ : ∀ s ∈ Icc 0 (dist o a), ∀ s' ∈ Icc 0 (dist o a), dist (γ s) (γ s') = |s - s'|) :
    δ ((cube j c).image fun w => WithLp.toLp 2 (o, L w)) = meanWidth ((cube j c).image lift) ∧
      δ (insert (WithLp.toLp 2 (a, 0)) ((cube j c).image fun w => WithLp.toLp 2 (o, L w))) =
        meanWidth (insert (apex j (dist o a)) ((cube j c).image lift)) := by
  set e := patchMap γ L
  have hiso : ∀ x ∈ {x : EuclideanSpace ℝ (Fin (j + 1)) | x 0 ∈ Icc 0 (dist o a)},
      ∀ y ∈ {x : EuclideanSpace ℝ (Fin (j + 1)) | x 0 ∈ Icc 0 (dist o a)},
        dist (e x) (e y) = dist x y :=
    fun x hx y hy => dist_patchMap hγ L x hx y hy
  have hF : ((cube j c).image lift).image e = (cube j c).image fun w => WithLp.toLp 2 (o, L w) := by
    rw [Finset.image_image]
    congr 1
    funext w
    simp only [Function.comp_apply, e, patchMap, lift_apply_zero, tail_lift, hγo]
  have hapex : e (apex j (dist o a)) = WithLp.toLp 2 (a, 0) := by
    simp only [e, patchMap, apex_apply_zero, tail_apex, hγa, map_zero]
  have hsub : (↑((cube j c).image lift) : Set _) ⊆
      {x : EuclideanSpace ℝ (Fin (j + 1)) | x 0 ∈ Icc 0 (dist o a)} := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
    change lift w 0 ∈ Icc 0 (dist o a)
    rw [lift_apply_zero]
    exact ⟨le_rfl, dist_nonneg⟩
  constructor
  · rw [← hF]
    exact hδ.patch _ _ (convex_patch _) e hiso _ ((cube_nonempty j c).image _) hsub
  · rw [← hF, ← hapex, ← Finset.image_insert]
    refine hδ.patch _ _ (convex_patch _) e hiso _ (Finset.insert_nonempty _ _) ?_
    rw [Finset.coe_insert]
    refine Set.insert_subset ?_ hsub
    change apex j (dist o a) 0 ∈ Icc 0 (dist o a)
    rw [apex_apply_zero]
    exact ⟨dist_nonneg, le_rfl⟩

/-- **[OpenAI, Lemma 2.2] at a fixed dimension**: `j` Euclidean directions give the bound up to an
error `n √(2π) r t / (𝔼|G| √j)`. -/
theorem Axioms.le_of_dim [DecidableEq (WithLp 2 (Y × E))] {δ : Finset (WithLp 2 (Y × E)) → ℝ}
    (hδ : Axioms δ) {j : ℕ} (hj : 1 ≤ j) (L : EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] E)
    (hY : ∀ a b : Y, ∃ γ : ℝ → Y, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ s' ∈ Icc 0 (dist a b), dist (γ s) (γ s') = |s - s'|)
    {o : Y} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {A : Finset Y} (hA0 : A.Nonempty)
    (hA : ∀ a ∈ A, dist o a ≤ r) :
    δ (A.image fun a => WithLp.toLp 2 (a, (0 : E))) ≤
      √(2 * π) * (r * t + #A * (r * ∫ x, max (x - t) 0 ∂gaussianReal 0 1)) +
        #A * √(2 * π) * r * t / (∫ x, |x| ∂gaussianReal 0 1) / √j := by
  set m := ∫ x, |x| ∂gaussianReal 0 1
  set P := ∫ x, max (x - t) 0 ∂gaussianReal 0 1
  have hm : 0 < m := integral_abs_gaussianReal_pos
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  set c := r * t / (j * m)
  have hc : 0 ≤ c := by positivity
  set F := (cube j c).image fun w => WithLp.toLp 2 (o, L w)
  have hF0 : δ F = √(2 * π) * (r * t) := by
    obtain ⟨γ, hγo, hγa, hγ⟩ := hY o o
    rw [(hδ.patch_eq L c hγo hγa hγ).1, meanWidth_image_lift_cube hc]
    congr 1
    simp only [c]
    field_simp
    rfl
  have hstep : ∀ a ∈ A, δ (insert (WithLp.toLp 2 (a, 0)) F) - δ F ≤
      √(2 * π) * (r * P + r * t / (m * √j)) := by
    intro a ha
    obtain ⟨γ, hγo, hγa, hγ⟩ := hY o a
    obtain ⟨h1, h2⟩ := hδ.patch_eq L c hγo hγa hγ
    rw [h1, h2, meanWidth_insert_apex_sub hc]
    gcongr
    exact (integral_max_le hc dist_nonneg (hA a ha) t).trans
      (add_le_add le_rfl (integral_abs_sub_le hj (mul_nonneg hr ht)))
  calc δ (A.image fun a => WithLp.toLp 2 (a, (0 : E)))
      ≤ δ (F ∪ A.image fun a => WithLp.toLp 2 (a, (0 : E))) :=
        hδ.mono (hA0.image _) Finset.subset_union_right
    _ ≤ δ F + ∑ a' ∈ A.image (fun a => WithLp.toLp 2 (a, (0 : E))), (δ (insert a' F) - δ F) :=
        hδ.le_add_sum ((cube_nonempty j c).image _) _
    _ ≤ δ F + ∑ a ∈ A, (δ (insert (WithLp.toLp 2 (a, 0)) F) - δ F) :=
        add_le_add le_rfl (Finset.sum_image_le_of_nonneg fun _ _ =>
          sub_nonneg.2 (hδ.mono ((cube_nonempty j c).image _) (Finset.subset_insert _ _)))
    _ ≤ δ F + ∑ _a ∈ A, √(2 * π) * (r * P + r * t / (m * √j)) :=
        add_le_add le_rfl (Finset.sum_le_sum hstep)
    _ = _ := by
      rw [hF0, Finset.sum_const, nsmul_eq_mul]
      ring

/-- **[OpenAI, Lemma 2.2]**, from the companion paper's properties of the diagonal rate: for a
geodesic metric space `Y`, a real normed space `E` containing Euclidean spaces of every dimension,
and `n ≥ 1` points of `Y` within distance `r` of `o`, the points `(a, 0)` of `Y × E` have diagonal
rate at most `r (2 √(π log n) + 1)`. -/
theorem Axioms.le_of_dist_le [DecidableEq (WithLp 2 (Y × E))] {δ : Finset (WithLp 2 (Y × E)) → ℝ}
    (hδ : Axioms δ) (hE : ∀ k, Nonempty (EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E))
    (hY : ∀ a b : Y, ∃ γ : ℝ → Y, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ s' ∈ Icc 0 (dist a b), dist (γ s) (γ s') = |s - s'|)
    {o : Y} {r : ℝ} {A : Finset Y} (hA : ∀ a ∈ A, dist o a ≤ r) (hn : 1 ≤ #A) :
    δ (A.image fun a => WithLp.toLp 2 (a, (0 : E))) ≤ r * (2 * √(π * log #A) + 1) := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 hn
  have hr : 0 ≤ r := dist_nonneg.trans (hA a₀ ha₀)
  set t := √(2 * log #A)
  set P := ∫ x, max (x - t) 0 ∂gaussianReal 0 1
  set m := ∫ x, |x| ∂gaussianReal 0 1
  set K := #A * √(2 * π) * r * t / m
  have hlim : Filter.Tendsto (fun j : ℕ => √(2 * π) * (r * t + #A * (r * P)) + K / √j)
      Filter.atTop (nhds (√(2 * π) * (r * t + #A * (r * P)) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hle := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun j hj =>
    hδ.le_of_dim hj (hE j).some hY hr (sqrt_nonneg _) ⟨a₀, ha₀⟩ hA⟩)
  have hL1 := sqrt_two_log_add_mul_integral_posPart_le hn
  have h2π : 0 < √(2 * π) := by positivity
  have hsq : √(2 * π) * t = 2 * √(π * log #A) := by
    rw [← sqrt_mul (by positivity), show 2 * π * (2 * log #A) = 2 ^ 2 * (π * log #A) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  calc δ (A.image fun a => WithLp.toLp 2 (a, (0 : E)))
      ≤ √(2 * π) * r * (t + #A * P) := by rw [add_zero] at hle; linarith
    _ ≤ √(2 * π) * r * (t + (√(2 * π))⁻¹) := by gcongr
    _ = r * (2 * √(π * log #A) + 1) := by
      rw [← hsq]
      linear_combination r * mul_inv_cancel₀ h2π.ne'

end Cslib.DiagonalRate
