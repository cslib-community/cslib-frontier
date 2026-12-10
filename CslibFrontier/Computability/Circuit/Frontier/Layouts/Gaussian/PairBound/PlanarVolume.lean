/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar quadrilateral and reflected-cone volume bounds

Lebesgue area upper bounds for the planar cross-straddling region
`planarRectSet b1 b2 rb vx vy ξ η` arising after orthogonal conditioning of a matched pair of
degree-`3` stars on their sum projections:

* `volume_planarRectSet_le_out`: global piecewise-trapezoid and reflected-cone upper bound valid
  for all `(ξ, η) ∈ ℝ × ℝ` whenever `detM = (1 - x1) * (1 - x2) - P > 0`.
* `volume_planarRectSet_le_in`: exact Cramer–shoelace quadrilateral identity on the interior cone
  `k2 * |ξ| ≤ |η| ∧ k1 * |η| ≤ |ξ|` (where the linear `O(|b1| + |b2|)` area terms cancel across
  quadrants to purely quadratic `O(|b1| * |b2|)` residuals), combined with
  `volume_planarRectSet_le_out` on the boundary cones `{|η| < k2 * |ξ|}` and `{|ξ| < k1 * |η|}`.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal Interval

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

/-- Planar cross-straddling fiber `{ (x, y) | |x| < |ξ - b1*rb*x + b1*vx*y| ∧
|y| < |η + b2*vy*x - b2*rb*y| }`. -/
@[expose] def planarRectSet (b1 b2 rb vx vy ξ η : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < |ξ - b1 * rb * p.1 + b1 * vx * p.2| ∧
       |p.2| < |η + b2 * vy * p.1 - b2 * rb * p.2|}

theorem measurableSet_planarRectSet_quad (b1 b2 rb vx vy : ℝ) :
    MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) |
      let (p, r) := q
      p ∈ planarRectSet b1 b2 rb vx vy r.1 r.2} := by
  dsimp [planarRectSet]
  have h1 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => |q.1.1| := by fun_prop
  have h2 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      |q.2.1 - b1 * rb * q.1.1 + b1 * vx * q.1.2| := by fun_prop
  have h3 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => |q.1.2| := by fun_prop
  have h4 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      |q.2.2 + b2 * vy * q.1.1 - b2 * rb * q.1.2| := by fun_prop
  exact (measurableSet_lt h1 h2).inter (measurableSet_lt h3 h4)

theorem measurableSet_planarRectSet (b1 b2 rb vx vy ξ η : ℝ) :
    MeasurableSet (planarRectSet b1 b2 rb vx vy ξ η) := by
  dsimp [planarRectSet]
  have h1 : Measurable fun p : ℝ × ℝ => |p.1| := by fun_prop
  have h2 : Measurable fun p : ℝ × ℝ => |ξ - b1 * rb * p.1 + b1 * vx * p.2| := by fun_prop
  have h3 : Measurable fun p : ℝ × ℝ => |p.2| := by fun_prop
  have h4 : Measurable fun p : ℝ × ℝ => |η + b2 * vy * p.1 - b2 * rb * p.2| := by fun_prop
  exact (measurableSet_lt h1 h2).inter (measurableSet_lt h3 h4)

private theorem volume_between_linear_le {U₀ U₁ α₀ β₀ α₁ β₁ : ℝ} (hU : U₀ ≤ U₁)
    (hlin : ∀ u, U₀ ≤ u → u < U₁ → α₀ + β₀ * u ≤ α₁ + β₁ * u) :
    volume {p : ℝ × ℝ | U₀ ≤ p.1 ∧ p.1 < U₁ ∧
        α₀ + β₀ * p.1 ≤ p.2 ∧ p.2 < α₁ + β₁ * p.1} ≤
      ENNReal.ofReal ((α₁ - α₀) * (U₁ - U₀) + (β₁ - β₀) / 2 * (U₁ ^ 2 - U₀ ^ 2)) := by
  let S : Set (ℝ × ℝ) := {p | U₀ ≤ p.1 ∧ p.1 < U₁ ∧
    α₀ + β₀ * p.1 ≤ p.2 ∧ p.2 < α₁ + β₁ * p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_le (by fun_prop) measurable_snd).inter
          (measurableSet_lt measurable_snd (by fun_prop))))
  rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
  let g : ℝ → ℝ := (Ico U₀ U₁).indicator fun u => (α₁ - α₀) + (β₁ - β₀) * u
  have hg_le (u : ℝ) : volume (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal (g u) := by
    dsimp only [g]
    by_cases hu : u ∈ Ico U₀ U₁
    · have hsub : Prod.mk u ⁻¹' S = Ico (α₀ + β₀ * u) (α₁ + β₁ * u) := by
        ext v; simp [S, hu.1, hu.2]
      rw [hsub, Real.volume_Ico, indicator_of_mem hu]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hemp : Prod.mk u ⁻¹' S = ∅ := by
        ext v; simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hu ⟨h.1, h.2.1⟩
      rw [hemp, measure_empty, indicator_of_notMem hu, ENNReal.ofReal_zero]
  have hg_nn : ∀ u, 0 ≤ g u := fun u => by
    dsimp only [g]
    by_cases hu : u ∈ Ico U₀ U₁
    · rw [indicator_of_mem hu]; linarith [hlin u hu.1 hu.2]
    · rw [indicator_of_notMem hu]
  have hcont : Continuous fun u : ℝ => (α₁ - α₀) + (β₁ - β₀) * u := by fun_prop
  have hg_int : Integrable g :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  refine (lintegral_mono hg_le).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp only [g]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hU]
  have hd : ∀ x ∈ uIcc U₀ U₁,
      HasDerivAt (fun y => (α₁ - α₀) * y + (β₁ - β₀) / 2 * y ^ 2)
        ((α₁ - α₀) + (β₁ - β₀) * x) x := fun x _ => by
    refine (((hasDerivAt_id x).const_mul (α₁ - α₀)).add
      ((hasDerivAt_pow 2 x).const_mul ((β₁ - β₀) / 2))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable U₀ U₁)]
  ring

private theorem volume_preimage_swap (S : Set (ℝ × ℝ)) :
    volume (Prod.swap ⁻¹' S) = volume S := by
  rw [Measure.volume_eq_prod, Measure.measurePreserving_swap.measure_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding, ← Measure.volume_eq_prod]

private theorem volume_between_linear_swap_le {V₀ V₁ α₀ β₀ α₁ β₁ : ℝ} (hV : V₀ ≤ V₁)
    (hlin : ∀ v, V₀ ≤ v → v < V₁ → α₀ + β₀ * v ≤ α₁ + β₁ * v) :
    volume {p : ℝ × ℝ | V₀ ≤ p.2 ∧ p.2 < V₁ ∧
        α₀ + β₀ * p.2 ≤ p.1 ∧ p.1 < α₁ + β₁ * p.2} ≤
      ENNReal.ofReal ((α₁ - α₀) * (V₁ - V₀) + (β₁ - β₀) / 2 * (V₁ ^ 2 - V₀ ^ 2)) := by
  have hpre : {p : ℝ × ℝ | V₀ ≤ p.2 ∧ p.2 < V₁ ∧
        α₀ + β₀ * p.2 ≤ p.1 ∧ p.1 < α₁ + β₁ * p.2} =
      Prod.swap ⁻¹' {q : ℝ × ℝ | V₀ ≤ q.1 ∧ q.1 < V₁ ∧
        α₀ + β₀ * q.1 ≤ q.2 ∧ q.2 < α₁ + β₁ * q.1} := rfl
  rw [hpre, volume_preimage_swap]
  exact volume_between_linear_le hV hlin

private theorem volume_origin_triangle_le {m00 m01 A u_star v_star : ℝ}
    (hm00 : 0 < m00) (hA_nn : 0 ≤ A) (hv_pos : 0 < v_star)
    (hA : m00 * u_star + m01 * v_star = A) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_star * p.2 ≤ v_star * p.1 ∧ m00 * p.1 + m01 * p.2 < A} ≤
      ENNReal.ofReal (A * v_star / (2 * m00)) := by
  rcases eq_or_lt_of_le hA_nn with rfl | hA_pos
  · have hemp : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_star * p.2 ≤ v_star * p.1 ∧ m00 * p.1 + m01 * p.2 < 0} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hp1, hp2, hdiag, hlt⟩
      have h1 : m00 * (u_star * p.2) ≤ m00 * (v_star * p.1) :=
        mul_le_mul_of_nonneg_left hdiag hm00.le
      have h2 : v_star * (m00 * p.1 + m01 * p.2) < 0 :=
        mul_neg_of_pos_of_neg hv_pos hlt
      nlinarith only [h1, h2, hA, hp2]
    rw [hemp, measure_empty]; simp
  · have hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_star * p.2 ≤ v_star * p.1 ∧ m00 * p.1 + m01 * p.2 < A} ⊆
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < v_star ∧
          0 + u_star / v_star * p.2 ≤ p.1 ∧ p.1 < A / m00 + (-m01 / m00) * p.2} := by
      rintro p ⟨_, hp2, hdiag, hlt⟩
      have hp2_lt : p.2 < v_star := by
        have h1 : m00 * (u_star * p.2) ≤ m00 * (v_star * p.1) :=
          mul_le_mul_of_nonneg_left hdiag hm00.le
        have h2 : v_star * (m00 * p.1 + m01 * p.2) < v_star * A :=
          mul_lt_mul_of_pos_left hlt hv_pos
        have h3 : A * p.2 < A * v_star := by nlinarith only [h1, h2, hA, hp2]
        exact lt_of_mul_lt_mul_left h3 hA_pos.le
      refine ⟨hp2, hp2_lt, ?_, ?_⟩
      · rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hv_pos]; linarith
      · rw [show A / m00 + -m01 / m00 * p.2 = (A - m01 * p.2) / m00 by ring, lt_div_iff₀ hm00]
        linarith
    refine (measure_mono hsub).trans ((volume_between_linear_swap_le hv_pos.le ?_).trans_eq ?_)
    · intro v _ hv1
      have hid : A / m00 + -m01 / m00 * v - (0 + u_star / v_star * v) =
          A * (v_star - v) / (m00 * v_star) := by
        rw [← hA]; field_simp [hm00.ne', hv_pos.ne']; ring
      have hpos : 0 ≤ A * (v_star - v) / (m00 * v_star) :=
        div_nonneg (mul_nonneg hA_pos.le (by linarith)) (by positivity)
      linarith
    · congr 1
      rw [← hA]; field_simp [hm00.ne', hv_pos.ne']; ring

private theorem volume_quad_shoelace_le {m00 m01 m10 m11 A B : ℝ}
    (hm00 : 0 < m00) (hm11 : 0 < m11) (hdM : 0 < m00 * m11 - m01 * m10)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu_nn : 0 ≤ (m11 * A - m01 * B) / (m00 * m11 - m01 * m10))
    (hv_nn : 0 ≤ (m00 * B - m10 * A) / (m00 * m11 - m01 * m10)) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B} ≤
      ENNReal.ofReal (A * B / (m00 * m11 - m01 * m10) -
        m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
        m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))) := by
  set dM := m00 * m11 - m01 * m10
  set u_s := (m11 * A - m01 * B) / dM
  set v_s := (m00 * B - m10 * A) / dM
  have hdM_ne : m00 * m11 - m01 * m10 ≠ 0 := hdM.ne'
  have hdM_ne2 : m11 * m00 - m10 * m01 ≠ 0 := by linarith
  have hcram1 : m00 * u_s + m01 * v_s = A := by
    dsimp [u_s, v_s, dM]; field_simp [hdM_ne]; ring
  have hcram2 : m11 * v_s + m10 * u_s = B := by
    dsimp [u_s, v_s, dM]; field_simp [hdM_ne2]; ring
  have hshoelace : A * v_s / (2 * m00) + B * u_s / (2 * m11) =
      A * B / dM - m10 * A ^ 2 / (2 * m00 * dM) - m01 * B ^ 2 / (2 * m11 * dM) := by
    dsimp [u_s, v_s]; field_simp [hm00.ne', hm11.ne', hdM.ne']; ring
  let M : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B}
  change volume M ≤ _
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hA0 : A = 0 := by rw [← hcram1, ← hu0, ← hv0]; ring
      have hB0 : B = 0 := by rw [← hcram2, ← hu0, ← hv0]; ring
      have hemp : M = ∅ := by
        ext p; simp only [M, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hp1, hp2, h1, h2⟩
        rw [hA0] at h1; rw [hB0] at h2
        rcases le_or_gt 0 m01 with hm01 | hm01
        · nlinarith only [hm00, hm01, hp1, hp2, h1]
        · have : (m00 * m11 - m01 * m10) * p.1 < 0 := by nlinarith only [hm11, hm01, h1, h2]
          nlinarith only [this, hdM, hp1]
      rw [hemp, measure_empty]; simp
    · have hsub : M ⊆ Prod.swap ⁻¹' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
          v_s * q.2 ≤ u_s * q.1 ∧ m11 * q.1 + m10 * q.2 < B} := by
        rintro p ⟨hp1, hp2, _, h2⟩
        refine ⟨hp2, hp1, ?_, by change m11 * p.2 + m10 * p.1 < B; linarith⟩
        change v_s * p.1 ≤ u_s * p.2
        rw [← hv0, zero_mul]; exact mul_nonneg hu_pos.le hp2
      refine (measure_mono hsub).trans ?_
      rw [volume_preimage_swap]
      refine (volume_origin_triangle_le hm11 hB hu_pos hcram2).trans_eq ?_
      rw [← hshoelace, ← hv0, mul_zero, zero_div, zero_add]
  · rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hsub : M ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
          u_s * p.2 ≤ v_s * p.1 ∧ m00 * p.1 + m01 * p.2 < A} := by
        rintro p ⟨hp1, hp2, h1, _⟩
        refine ⟨hp1, hp2, ?_, h1⟩
        rw [← hu0, zero_mul]; exact mul_nonneg hv_pos.le hp1
      refine (measure_mono hsub).trans
        ((volume_origin_triangle_le hm00 hA hv_pos hcram1).trans_eq ?_)
      rw [← hshoelace, ← hu0, mul_zero, zero_div, add_zero]
    · let T₁ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_s * p.2 ≤ v_s * p.1 ∧ m00 * p.1 + m01 * p.2 < A}
      let T₂ : Set (ℝ × ℝ) := Prod.swap ⁻¹' {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        v_s * q.2 ≤ u_s * q.1 ∧ m11 * q.1 + m10 * q.2 < B}
      have hsub : M ⊆ T₁ ∪ T₂ := fun p ⟨hp1, hp2, h1, h2⟩ => by
        rcases le_total (u_s * p.2) (v_s * p.1) with hle | hle
        · exact Or.inl ⟨hp1, hp2, hle, h1⟩
        · exact Or.inr ⟨hp2, hp1, hle, by change m11 * p.2 + m10 * p.1 < B; linarith⟩
      have hvT₁ := volume_origin_triangle_le hm00 hA hv_pos hcram1
      have hvT₂ : volume T₂ ≤ ENNReal.ofReal (B * u_s / (2 * m11)) := by
        dsimp only [T₂]; rw [volume_preimage_swap]
        exact volume_origin_triangle_le hm11 hB hu_pos hcram2
      refine (measure_mono hsub).trans ((measure_union_le T₁ T₂).trans ?_)
      refine (add_le_add hvT₁ hvT₂).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hshoelace]

private def quadrantRectSet (m00 m00p m01 m10 m11 m11p A B : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    (m00 * p.1 + m01 * p.2 < A ∨ m00p * p.1 - m01 * p.2 < -A) ∧
    (m10 * p.1 + m11 * p.2 < B ∨ -m10 * p.1 + m11p * p.2 < -B)}

private theorem measurableSet_quadrantRectSet (m00 m00p m01 m10 m11 m11p A B : ℝ) :
    MeasurableSet (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) := by
  dsimp [quadrantRectSet]
  have hf1 : Measurable fun p : ℝ × ℝ => m00 * p.1 + m01 * p.2 := by fun_prop
  have hf2 : Measurable fun p : ℝ × ℝ => m00p * p.1 - m01 * p.2 := by fun_prop
  have hf3 : Measurable fun p : ℝ × ℝ => m10 * p.1 + m11 * p.2 := by fun_prop
  have hf4 : Measurable fun p : ℝ × ℝ => -m10 * p.1 + m11p * p.2 := by fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (((measurableSet_lt hf1 measurable_const).union (measurableSet_lt hf2 measurable_const)).inter
        ((measurableSet_lt hf3 measurable_const).union (measurableSet_lt hf4 measurable_const))))

private noncomputable def quadOutTerm (m00 m00p m01 m10 m11 m11p A B : ℝ) : ℝ :=
  (if 0 ≤ m01 ∧ 0 ≤ m10 then A * B / (m00 * m11)
   else if 0 ≤ m01 ∧ m10 < 0 then
     A * B / (m00 * m11) + (-m10) * A ^ 2 / (2 * m11 * m00 ^ 2)
   else if m01 < 0 ∧ 0 ≤ m10 then
     A * B / (m00 * m11) + (-m01) * B ^ 2 / (2 * m00 * m11 ^ 2)
   else
     A * B / (m00 * m11 - m01 * m10) +
       (-m10) * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) +
       (-m01) * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))) +
  (if 0 < m10 then
     if 0 ≤ m01 then m10 * A ^ 2 / (2 * m11p * m00 ^ 2)
     else m10 * m11p * A ^ 2 / (2 * (m00 * m11p + m01 * m10) ^ 2)
   else 0) +
  (if 0 < m01 then
     if 0 ≤ m10 then m01 * B ^ 2 / (2 * m00p * m11 ^ 2)
     else m01 * m00p * B ^ 2 / (2 * (m00p * m11 + m01 * m10) ^ 2)
   else 0)

private def mixedRegion (a b c d A B : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a * p.1 + b * p.2 < A ∧ -c * p.1 + d * p.2 < -B}

private theorem volume_mixedRegion_le {a b c d A B : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d + b * c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (mixedRegion a b c d A B) ≤ ENNReal.ofReal (if 0 < c then
      if 0 ≤ b then c * A ^ 2 / (2 * d * a ^ 2)
      else c * d * A ^ 2 / (2 * (a * d + b * c) ^ 2) else 0) := by
  by_cases hc : 0 < c
  · simp only [hc, ↓reduceIte]
    have triangle {U : ℝ} (hU : 0 ≤ U) (hcut : ∀ p ∈ mixedRegion a b c d A B, p.1 < U) :
        volume (mixedRegion a b c d A B) ≤ ENNReal.ofReal (c / d * U ^ 2 / 2) := by
      have hsub : mixedRegion a b c d A B ⊆ {p | 0 ≤ p.1 ∧ p.1 < U ∧
          0 + 0 * p.1 ≤ p.2 ∧ p.2 < 0 + (c / d) * p.1} := by
        intro p hp
        have hpU := hcut p hp
        obtain ⟨hp1, hp2, _, h2⟩ := hp
        refine ⟨hp1, hpU, by linarith, ?_⟩
        rw [zero_add, div_mul_eq_mul_div, lt_div_iff₀ hd]
        linarith
      refine (measure_mono hsub).trans ((volume_between_linear_le hU ?_).trans_eq ?_)
      · intro u hu _
        simpa only [zero_mul, add_zero, zero_add] using mul_nonneg (div_nonneg hc.le hd.le) hu
      · congr 1; ring
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]
      refine (triangle (div_nonneg hA ha.le) ?_).trans_eq ?_
      · rintro p ⟨_, hp2, h1, _⟩
        exact (lt_div_iff₀ ha).mpr (by nlinarith only [hb, hp2, h1])
      · congr 1; field_simp [ha.ne', hd.ne']
    · simp only [hb, ↓reduceIte]
      refine (triangle (div_nonneg (mul_nonneg hd.le hA) hdet.le) ?_).trans_eq ?_
      · rintro p ⟨_, _, h1, h2⟩
        exact (lt_div_iff₀ hdet).mpr (by nlinarith only [hd, h1, h2, hB, not_le.mp hb])
      · congr 1; field_simp [hd.ne', hdet.ne']
  · simp only [hc, ↓reduceIte]
    have hemp : mixedRegion a b c d A B = ∅ := by
      ext p; simp only [mixedRegion, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hp1, hp2, _, h2⟩; nlinarith only [hd, hB, hp1, hp2, h2, not_lt.mp hc]
    rw [hemp, measure_empty, ENNReal.ofReal_zero]

private theorem volume_quad_half_triangle_le {a b c d A B : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hb : 0 ≤ b) (hc : c < 0) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a * p.1 + b * p.2 < A ∧ c * p.1 + d * p.2 < B} ≤
      ENNReal.ofReal (A * B / (a * d) + (-c) * A ^ 2 / (2 * d * a ^ 2)) := by
  have hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a * p.1 + b * p.2 < A ∧ c * p.1 + d * p.2 < B} ⊆
      {p | 0 ≤ p.1 ∧ p.1 < A / a ∧ 0 + 0 * p.1 ≤ p.2 ∧ p.2 < B / d + (-c / d) * p.1} := by
    rintro p ⟨hp1, hp2, h1, h2⟩
    refine ⟨hp1, (lt_div_iff₀ ha).mpr (by nlinarith only [hb, hp2, h1]), by linarith, ?_⟩
    rw [show B / d + -c / d * p.1 = (B - c * p.1) / d by ring, lt_div_iff₀ hd]
    linarith
  refine (measure_mono hsub).trans
    ((volume_between_linear_le (div_nonneg hA ha.le) fun u hu0 _ => ?_).trans_eq ?_)
  · rw [zero_mul, add_zero]
    exact add_nonneg (div_nonneg hB hd.le)
      (mul_nonneg (div_nonneg (by linarith) hd.le) hu0)
  · congr 1; field_simp [ha.ne', hd.ne']; ring

private theorem volume_quadrantRectSet_le_out {m00 m00p : ℝ} (m01 m10 : ℝ) {m11 m11p A B : ℝ}
    (hm00 : 0 < m00) (hm00p : 0 < m00p) (hm11 : 0 < m11) (hm11p : 0 < m11p)
    (hdM : 0 < m00 * m11 - m01 * m10)
    (hdN2 : 0 < m00 * m11p + m01 * m10) (hdN1 : 0 < m00p * m11 + m01 * m10)
    (hdNN : 0 < m00p * m11p - m01 * m10) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤
      ENNReal.ofReal (quadOutTerm m00 m00p m01 m10 m11 m11p A B) := by
  let MM : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B}
  let MN := mixedRegion m00 m01 m10 m11p A B
  let NM := Prod.swap ⁻¹' mixedRegion m11 m10 m01 m00p B A
  have hcover : quadrantRectSet m00 m00p m01 m10 m11 m11p A B ⊆ (MM ∪ MN) ∪ NM := by
    rintro p ⟨hp1, hp2, h1 | h1, h2 | h2⟩
    · exact Or.inl (Or.inl ⟨hp1, hp2, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨hp1, hp2, h1, h2⟩)
    · apply Or.inr
      change 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ m11 * p.2 + m10 * p.1 < B ∧ -m01 * p.2 + m00p * p.1 < -A
      exact ⟨hp2, hp1, by linarith, by linarith⟩
    · exfalso
      have hp10 : 0 < m01 := by
        by_contra hc
        have : m01 ≤ 0 := not_lt.mp hc
        nlinarith only [hm00p, hA, hp1, hp2, h1, this]
      have hneg : (m00p * m11p - m01 * m10) * p.1 + m11p * A + m01 * B < 0 := by
        nlinarith only [hm11p, hp10, h1, h2]
      nlinarith only [hneg, hdNN, hp1, hm11p, hA, hp10, hB]
  let vMM : ℝ :=
    if 0 ≤ m01 ∧ 0 ≤ m10 then A * B / (m00 * m11)
    else if 0 ≤ m01 ∧ m10 < 0 then
      A * B / (m00 * m11) + (-m10) * A ^ 2 / (2 * m11 * m00 ^ 2)
    else if m01 < 0 ∧ 0 ≤ m10 then
      A * B / (m00 * m11) + (-m01) * B ^ 2 / (2 * m00 * m11 ^ 2)
    else
      A * B / (m00 * m11 - m01 * m10) +
        (-m10) * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) +
        (-m01) * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))
  have ⟨hvMM, hnn1⟩ : volume MM ≤ ENNReal.ofReal vMM ∧ 0 ≤ vMM := by
    dsimp only [vMM]
    rcases le_or_gt 0 m01 with hm01 | hm01 <;> rcases le_or_gt 0 m10 with hm10 | hm10
    · simp only [hm01, hm10, and_self, ↓reduceIte]
      have hsub : MM ⊆ {p | 0 ≤ p.1 ∧ p.1 < A / m00 ∧ 0 + 0 * p.1 ≤ p.2 ∧
          p.2 < B / m11 + 0 * p.1} := fun p ⟨hp1, hp2, h1, h2⟩ =>
        ⟨hp1, (lt_div_iff₀ hm00).mpr (by nlinarith only [hm01, hp2, h1]), by linarith,
          by rw [zero_mul, add_zero, lt_div_iff₀ hm11]; nlinarith only [hm10, hp1, h2]⟩
      refine ⟨(measure_mono hsub).trans
        ((volume_between_linear_le (div_nonneg hA hm00.le) fun _ _ _ => ?_).trans_eq ?_),
        by positivity⟩
      · linarith [div_nonneg hB hm11.le]
      · congr 1; ring
    · simp only [hm01, not_le.mpr hm10, hm10, and_self, and_false, ↓reduceIte]
      have hnm10 : 0 ≤ -m10 := by linarith
      exact ⟨volume_quad_half_triangle_le hm00 hm11 hm01 hm10 hA hB, by positivity⟩
    · simp only [not_le.mpr hm01, hm01, hm10, and_self, false_and, ↓reduceIte]
      have hnm01 : 0 ≤ -m01 := by linarith
      have hswap : MM = Prod.swap ⁻¹' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
          m11 * q.1 + m10 * q.2 < B ∧ m01 * q.1 + m00 * q.2 < A} := by
        ext ⟨x, y⟩; simp only [MM, mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, by linarith, by linarith⟩⟩
      rw [hswap, volume_preimage_swap]
      exact ⟨(volume_quad_half_triangle_le hm11 hm00 hm10 hm01 hB hA).trans_eq (by congr 1; ring),
        by positivity⟩
    · simp only [not_le.mpr hm01, not_le.mpr hm10, false_and, and_false, ↓reduceIte]
      have hnm01 : 0 ≤ -m01 := by linarith
      have hnm10 : 0 ≤ -m10 := by linarith
      have hu_nn : 0 ≤ (m11 * A - m01 * B) / (m00 * m11 - m01 * m10) :=
        div_nonneg (by nlinarith only [hm11, hA, hm01, hB]) hdM.le
      have hv_nn : 0 ≤ (m00 * B - m10 * A) / (m00 * m11 - m01 * m10) :=
        div_nonneg (by nlinarith only [hm00, hB, hm10, hA]) hdM.le
      exact ⟨(volume_quad_shoelace_le hm00 hm11 hdM hA hB hu_nn hv_nn).trans_eq
        (by congr 1; ring), by positivity⟩
  have hvMN := volume_mixedRegion_le hm00 hm11p hdN2 hA hB
  have hvNM : volume NM ≤ ENNReal.ofReal (if 0 < m01 then
      if 0 ≤ m10 then m01 * B ^ 2 / (2 * m00p * m11 ^ 2)
      else m01 * m00p * B ^ 2 / (2 * (m00p * m11 + m01 * m10) ^ 2) else 0) := by
    dsimp only [NM]
    rw [volume_preimage_swap]
    simpa only [mul_comm m11 m00p, mul_comm m10 m01] using
      volume_mixedRegion_le hm11 hm00p (b := m10) (c := m01) (by linarith) hB hA
  have hnn2 : 0 ≤ (if 0 < m10 then
      if 0 ≤ m01 then m10 * A ^ 2 / (2 * m11p * m00 ^ 2)
      else m10 * m11p * A ^ 2 / (2 * (m00 * m11p + m01 * m10) ^ 2)
    else 0) := by split_ifs <;> positivity
  have hnn3 : 0 ≤ (if 0 < m01 then
      if 0 ≤ m10 then m01 * B ^ 2 / (2 * m00p * m11 ^ 2)
      else m01 * m00p * B ^ 2 / (2 * (m00p * m11 + m01 * m10) ^ 2)
    else 0) := by split_ifs <;> positivity
  have hunion : volume ((MM ∪ MN) ∪ NM) ≤ volume MM + volume MN + volume NM :=
    (measure_union_le (MM ∪ MN) NM).trans (add_le_add (measure_union_le MM MN) le_rfl)
  refine (measure_mono hcover).trans (hunion.trans ?_)
  refine (add_le_add (add_le_add hvMM hvMN) hvNM).trans_eq ?_
  unfold quadOutTerm
  rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]

/-! ### Four-quadrant rational assembly -/

/-- Constant rational term in the four-quadrant planar rectangle volume upper bound. -/
@[expose] noncomputable def pairCAB (x1 x2 P detM : ℝ) : ℝ :=
  4 / ((1 - x1 ^ 2) * (1 - x2 ^ 2)) + P / ((1 - x1) * (1 - x2) * detM)

/-- Positive-branch linear rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairCxp (u2 vy x1 x2 detM : ℝ) : ℝ :=
  u2 * vy / 2 * (1 / ((1 + x2) * (1 - x1) ^ 2) + 1 / ((1 + x1) ^ 2 * (1 - x2)) +
    (1 - x2) / detM ^ 2 + 1 / (1 + x1))

/-- Negative-branch linear rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairCxm (u2 vy x1 x2 detM : ℝ) : ℝ :=
  u2 * vy / 2 * (1 / ((1 - x2) * (1 + x1) ^ 2) + 1 / ((1 - x1) ^ 2 * (1 + x2)) +
    1 / (1 + x2) + 1 / ((1 - x1) * detM))

/-- Envelope `max pairCxp pairCxm` of the linear rational planar volume coefficients. -/
@[expose] noncomputable def pairCxMax (u2 vy x1 x2 detM : ℝ) : ℝ :=
  max (pairCxp u2 vy x1 x2 detM) (pairCxm u2 vy x1 x2 detM)

/-- Nonnegativity of `pairCxMax` for nonnegative `u, v` and `|y| < 1`. -/
theorem pairCxMax_nonneg {u v x y d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : |y| < 1) :
    0 ≤ pairCxMax u v x y d := by
  rcases abs_lt.mp hy with ⟨hy0, hy1⟩
  have h1my : 0 < 1 - y := by linarith only [hy1]
  have h1py : 0 < 1 + y := by linarith only [hy0]
  have huv : 0 ≤ u * v / 2 := div_nonneg (mul_nonneg hu hv) zero_le_two
  unfold pairCxMax
  by_cases hx : -1 ≤ x
  · refine le_trans ?_ (le_max_left _ _)
    exact mul_nonneg huv (add_nonneg (add_nonneg (add_nonneg
      (div_nonneg zero_le_one (mul_nonneg h1py.le (sq_nonneg _)))
      (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) h1my.le)))
      (div_nonneg h1my.le (sq_nonneg _)))
      (div_nonneg zero_le_one (by linarith only [hx])))
  · by_cases hd0 : 0 ≤ d
    · refine le_trans ?_ (le_max_right _ _)
      exact mul_nonneg huv (add_nonneg (add_nonneg (add_nonneg
        (div_nonneg zero_le_one (mul_nonneg h1my.le (sq_nonneg _)))
        (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) h1py.le)))
        (div_nonneg zero_le_one h1py.le))
        (div_nonneg zero_le_one (mul_nonneg (by linarith only [hx]) hd0)))
    · by_cases hd2 : d ≤ -2
      · refine le_trans ?_ (le_max_right _ _)
        have hpair : 0 ≤ 1 / (1 + y) + 1 / ((1 - x) * d) := by
          have hle := one_div_le_one_div_of_le h1py
            ((show 1 + y ≤ 1 - x by linarith only [hy1, hx]).trans
              (le_mul_of_one_le_right (by linarith only [hx]) (show 1 ≤ -d by linarith only [hd2])))
          rw [mul_neg, div_neg, neg_le_iff_add_nonneg] at hle
          exact hle
        unfold pairCxm
        rw [add_assoc]
        exact mul_nonneg huv (add_nonneg (add_nonneg
          (div_nonneg zero_le_one (mul_nonneg h1my.le (sq_nonneg _)))
          (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) h1py.le))) hpair)
      · refine le_trans ?_ (le_max_left _ _)
        have hnd : 0 < -d := by linarith only [hd0]
        have hsq : 0 ≤ (1 / (1 + x) + (1 - y) / (-d)) ^ 2 / (1 - y) :=
          div_nonneg (sq_nonneg _) h1my.le
        have hexp : (1 / (1 + x) + (1 - y) / (-d)) ^ 2 / (1 - y) =
            1 / ((1 + x) ^ 2 * (1 - y)) + (1 - y) / d ^ 2 + 2 / (-d) * (1 / (1 + x)) := by
          rw [add_sq, add_div, add_div, div_pow, one_pow, div_div,
            div_pow, neg_sq, sq (1 - y), div_right_comm, mul_div_cancel_right₀ _ h1my.ne',
            mul_div_assoc, mul_assoc, div_right_comm (1 - y) (-d) (1 - y), div_self h1my.ne']
          ring
        have hle_c : 2 / (-d) * (1 / (1 + x)) ≤ 1 / (1 + x) := by
          have h1le : 1 ≤ 2 / (-d) := (one_le_div hnd).mpr (by linarith only [hd2])
          have hnp : 1 / (1 + x) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith only [hx])
          simpa only [one_mul] using mul_le_mul_of_nonpos_right h1le hnp
        have h3 : 0 ≤ 1 / ((1 + x) ^ 2 * (1 - y)) + (1 - y) / d ^ 2 + 1 / (1 + x) :=
          (hsq.trans_eq hexp).trans (add_le_add le_rfl hle_c)
        have ht1 : 0 ≤ 1 / ((1 + y) * (1 - x) ^ 2) :=
          div_nonneg zero_le_one (mul_nonneg h1py.le (sq_nonneg _))
        unfold pairCxp
        rw [add_assoc (1 / ((1 + y) * (1 - x) ^ 2)), add_assoc (1 / ((1 + y) * (1 - x) ^ 2))]
        exact mul_nonneg huv (add_nonneg ht1 h3)

/-- Positive quadratic denominator `(1 + b1 * rb)^2 - b2^2 * (rb - b1 * D)^2`. -/
@[expose] noncomputable def pairQp (b1 b2 rb D : ℝ) : ℝ :=
  (1 + b1 * rb) ^ 2 - b2 ^ 2 * (rb - b1 * D) ^ 2

/-- Negative quadratic denominator `(1 - b1 * rb)^2 - b2^2 * (rb + b1 * D)^2`. -/
@[expose] noncomputable def pairQm (b1 b2 rb D : ℝ) : ℝ :=
  (1 - b1 * rb) ^ 2 - b2 ^ 2 * (rb + b1 * D) ^ 2

/-- Bilinear cross-term rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairCxe (b1 b2 rb D : ℝ) : ℝ :=
  2 * (1 + b1 * rb) / pairQp b1 b2 rb D + 2 * (1 - b1 * rb) / pairQm b1 b2 rb D

/-- Quadratic `ξ^2` rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairAbsCx2 (b1 b2 rb vy D : ℝ) : ℝ :=
  4 * |b1| * |b2| * rb * vy * (1 + b2 ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D)

/-- Quadratic `η^2` rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairAbsCe2 (b1 b2 rb vx D : ℝ) : ℝ :=
  4 * |b1| * |b2| * rb * vx * (1 + b1 ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D)

private theorem volume_preimage_neg_neg {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume ((Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹' S) = volume S := by
  have hmp : MeasurePreserving (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  exact hmp.measure_preimage hS.nullMeasurableSet

private theorem volume_planarRectSet_neg_b (b1 b2 rb vx vy ξ η : ℝ) :
    volume (planarRectSet b1 b2 rb vx vy ξ η) =
      volume (planarRectSet (-b1) (-b2) rb vx vy ξ η) := by
  have hpre : planarRectSet b1 b2 rb vx vy ξ η =
      (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹'
        planarRectSet (-b1) (-b2) rb vx vy ξ η := by
    ext ⟨x, y⟩
    simp only [planarRectSet, mem_ofPred_eq, mem_preimage, Prod.map_apply, abs_neg]
    ring_nf
  rw [hpre, volume_preimage_neg_neg (measurableSet_planarRectSet _ _ _ _ _ _ _)]

private theorem volume_planarRectSet_neg_xi (b1 b2 rb vx vy ξ η : ℝ) :
    volume (planarRectSet b1 b2 rb vx vy ξ η) =
      volume (planarRectSet b1 b2 rb vx vy (-ξ) (-η)) := by
  have hpre : planarRectSet b1 b2 rb vx vy ξ η =
      (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹'
        planarRectSet b1 b2 rb vx vy (-ξ) (-η) := by
    ext ⟨x, y⟩
    simp only [planarRectSet, mem_ofPred_eq, mem_preimage, Prod.map_apply, abs_neg]
    have h1 : |ξ - b1 * rb * x + b1 * vx * y| = |-ξ - b1 * rb * -x + b1 * vx * -y| := by
      rw [← abs_neg]; congr 1; ring
    have h2 : |η + b2 * vy * x - b2 * rb * y| = |-η + b2 * vy * -x - b2 * rb * -y| := by
      rw [← abs_neg]; congr 1; ring
    rw [h1, h2]
  rw [hpre, volume_preimage_neg_neg (measurableSet_planarRectSet _ _ _ _ _ _ _)]

private theorem planarRectSet_neg_eta (b1 b2 rb vx vy ξ η : ℝ) :
    planarRectSet b1 b2 rb vx vy ξ η = planarRectSet b1 (-b2) rb vx vy ξ (-η) := by
  ext ⟨x, y⟩
  simp only [planarRectSet, mem_ofPred_eq]
  have h2 : |η + b2 * vy * x - b2 * rb * y| = |-η + -b2 * vy * x - -b2 * rb * y| := by
    rw [← abs_neg]; congr 1; ring
  rw [h2]

private theorem volume_planarRectSet_abs_xi (b1 b2 rb vx vy ξ η : ℝ) :
    ∃ bb2 : ℝ, (bb2 = b2 ∨ bb2 = -b2) ∧
      bb2 * |ξ| * |η| = b2 * ξ * η ∧
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet b1 bb2 rb vx vy |ξ| |η|) := by
  rcases le_or_gt 0 ξ with hξ | hξ <;> rcases le_or_gt 0 η with hη | hη
  · exact ⟨b2, Or.inl rfl, by rw [abs_of_nonneg hξ, abs_of_nonneg hη],
      by rw [abs_of_nonneg hξ, abs_of_nonneg hη]⟩
  · exact ⟨-b2, Or.inr rfl, by rw [abs_of_nonneg hξ, abs_of_neg hη]; ring,
      by rw [abs_of_nonneg hξ, abs_of_neg hη, planarRectSet_neg_eta]⟩
  · refine ⟨-b2, Or.inr rfl, by rw [abs_of_neg hξ, abs_of_nonneg hη]; ring, ?_⟩
    rw [abs_of_neg hξ, abs_of_nonneg hη, volume_planarRectSet_neg_xi, planarRectSet_neg_eta,
      neg_neg]
  · exact ⟨b2, Or.inl rfl, by rw [abs_of_neg hξ, abs_of_neg hη]; ring,
      by rw [abs_of_neg hξ, abs_of_neg hη, volume_planarRectSet_neg_xi]⟩

private theorem volume_planarRectSet_eq_sign (b1 b2 rb vx vy ξ η : ℝ) :
    (0 ≤ b1 * b2 * ξ * η →
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| |b2| rb vx vy |ξ| |η|)) ∧
    (b1 * b2 * ξ * η ≤ 0 →
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| (-|b2|) rb vx vy |ξ| |η|)) := by
  have hb : ∃ c2, |c2| = |b2| ∧ |b1| * c2 = b1 * b2 ∧
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| c2 rb vx vy ξ η) := by
    rcases le_or_gt 0 b1 with hb1 | hb1
    · exact ⟨b2, rfl, by rw [abs_of_nonneg hb1], by rw [abs_of_nonneg hb1]⟩
    · exact ⟨-b2, abs_neg b2, by rw [abs_of_neg hb1]; ring,
        by rw [abs_of_neg hb1]; exact volume_planarRectSet_neg_b b1 b2 rb vx vy ξ η⟩
  obtain ⟨c2, hc2_abs, hprod_b, hv_b⟩ := hb
  obtain ⟨c2', hc2'_cases, hprod_z, hv_z⟩ := volume_planarRectSet_abs_xi |b1| c2 rb vx vy ξ η
  have hc2'_abs : |c2'| = |b2| := by
    rw [← hc2_abs]
    rcases hc2'_cases with rfl | rfl
    · rfl
    · exact abs_neg c2
  have hprod_all : |b1| * |ξ| * |η| * c2' = b1 * b2 * ξ * η := by
    calc |b1| * |ξ| * |η| * c2' = |b1| * (c2' * |ξ| * |η|) := by ring
      _ = |b1| * (c2 * ξ * η) := by rw [hprod_z]
      _ = (|b1| * c2) * ξ * η := by ring
      _ = b1 * b2 * ξ * η := by rw [hprod_b]
  have hflip_zero (h0 : |b1| * |ξ| * |η| = 0) :
      volume (planarRectSet |b1| c2' rb vx vy |ξ| |η|) =
        volume (planarRectSet |b1| (-c2') rb vx vy |ξ| |η|) := by
    rcases mul_eq_zero.mp h0 with h12 | hη0
    · rcases mul_eq_zero.mp h12 with hb0 | hξ0
      · rw [hb0]
        simpa using volume_planarRectSet_neg_b 0 c2' rb vx vy |ξ| |η|
      · rw [hξ0, volume_planarRectSet_neg_xi, planarRectSet_neg_eta, neg_zero, neg_neg]
    · rw [hη0, planarRectSet_neg_eta, neg_zero]
  have hnn : 0 ≤ |b1| * |ξ| * |η| := by positivity
  rw [hv_b, hv_z, ← hc2'_abs, ← hprod_all]
  refine ⟨fun hp => ?_, fun hm => ?_⟩
  · rcases le_or_gt 0 c2' with hc | hc
    · rw [abs_of_nonneg hc]
    · rw [abs_of_neg hc, hflip_zero (by nlinarith only [hnn, hp, hc])]
  · rcases le_or_gt c2' 0 with hc | hc
    · rw [abs_of_nonpos hc, neg_neg]
    · rw [abs_of_pos hc, hflip_zero (by nlinarith only [hnn, hm, hc])]

private theorem volume_planarRectSet_le_sum_quadrants (b1 bb2 rb vx vy A B : ℝ) :
    volume (planarRectSet b1 bb2 rb vx vy A B) ≤
      volume (quadrantRectSet (1 + b1 * rb) (1 - b1 * rb) (-b1 * vx) (-bb2 * vy)
        (1 + bb2 * rb) (1 - bb2 * rb) A B) +
      volume (quadrantRectSet (1 + b1 * rb) (1 - b1 * rb) (b1 * vx) (-bb2 * vy)
        (1 - bb2 * rb) (1 + bb2 * rb) A B) +
      volume (quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (-b1 * vx) (bb2 * vy)
        (1 + bb2 * rb) (1 - bb2 * rb) A B) +
      volume (quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (b1 * vx) (bb2 * vy)
        (1 - bb2 * rb) (1 + bb2 * rb) A B) := by
  let Qpp := quadrantRectSet (1 + b1 * rb) (1 - b1 * rb) (-b1 * vx) (-bb2 * vy)
    (1 + bb2 * rb) (1 - bb2 * rb) A B
  let Qpm := quadrantRectSet (1 + b1 * rb) (1 - b1 * rb) (b1 * vx) (-bb2 * vy)
    (1 - bb2 * rb) (1 + bb2 * rb) A B
  let Qmp := quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (-b1 * vx) (bb2 * vy)
    (1 + bb2 * rb) (1 - bb2 * rb) A B
  let Qmm := quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (b1 * vx) (bb2 * vy)
    (1 - bb2 * rb) (1 + bb2 * rb) A B
  let f_pm : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg
  let f_mp : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg id
  let f_mm : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg Neg.neg
  have hcover : planarRectSet b1 bb2 rb vx vy A B ⊆
      ((Qpp ∪ f_pm ⁻¹' Qpm) ∪ f_mp ⁻¹' Qmp) ∪ f_mm ⁻¹' Qmm := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hx0] at hx; rw [abs_of_nonneg hy0] at hy
      exact Or.inl (Or.inl (Or.inl ⟨hx0, hy0,
        (lt_abs.mp hx).imp (fun h => by linarith) (fun h => by linarith),
        (lt_abs.mp hy).imp (fun h => by linarith) (fun h => by linarith)⟩))
    · rw [abs_of_nonneg hx0] at hx; rw [abs_of_neg hy0] at hy
      exact Or.inl (Or.inl (Or.inr ⟨hx0, by change 0 ≤ -y; linarith,
        (lt_abs.mp hx).imp (fun h => by change (1 + b1 * rb) * x + b1 * vx * (-y) < A; linarith)
          (fun h => by change (1 - b1 * rb) * x - b1 * vx * (-y) < -A; linarith),
        (lt_abs.mp hy).imp (fun h => by change -bb2 * vy * x + (1 - bb2 * rb) * (-y) < B; linarith)
          (fun h => by change -(-bb2 * vy) * x + (1 + bb2 * rb) * (-y) < -B; linarith)⟩))
    · rw [abs_of_neg hx0] at hx; rw [abs_of_nonneg hy0] at hy
      exact Or.inl (Or.inr ⟨by change 0 ≤ -x; linarith, hy0,
        (lt_abs.mp hx).imp (fun h => by change (1 - b1 * rb) * (-x) + -b1 * vx * y < A; linarith)
          (fun h => by change (1 + b1 * rb) * (-x) - -b1 * vx * y < -A; linarith),
        (lt_abs.mp hy).imp (fun h => by change bb2 * vy * (-x) + (1 + bb2 * rb) * y < B; linarith)
          (fun h => by change -(bb2 * vy) * (-x) + (1 - bb2 * rb) * y < -B; linarith)⟩)
    · rw [abs_of_neg hx0] at hx; rw [abs_of_neg hy0] at hy
      exact Or.inr ⟨by change 0 ≤ -x; linarith, by change 0 ≤ -y; linarith,
        (lt_abs.mp hx).imp (fun h => by change (1 - b1 * rb) * (-x) + b1 * vx * (-y) < A; linarith)
          (fun h => by change (1 + b1 * rb) * (-x) - b1 * vx * (-y) < -A; linarith),
        (lt_abs.mp hy).imp (fun h => by change bb2 * vy * -x + (1 - bb2 * rb) * -y < B; linarith)
          (fun h => by change -(bb2 * vy) * (-x) + (1 + bb2 * rb) * (-y) < -B; linarith)⟩
  have hpre {f g : ℝ → ℝ} (hf : MeasurePreserving f volume volume)
      (hg : MeasurePreserving g volume volume) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
      volume (Prod.map f g ⁻¹' S) = volume S := by
    have hmp : MeasurePreserving (Prod.map f g) volume volume := by
      rw [Measure.volume_eq_prod]; exact hf.prod hg
    exact hmp.measure_preimage hS.nullMeasurableSet
  have hv_pm := hpre (MeasurePreserving.id volume) (Measure.measurePreserving_neg volume)
    (measurableSet_quadrantRectSet (1 + b1 * rb) (1 - b1 * rb) (b1 * vx) (-bb2 * vy)
      (1 - bb2 * rb) (1 + bb2 * rb) A B)
  have hv_mp := hpre (Measure.measurePreserving_neg volume) (MeasurePreserving.id volume)
    (measurableSet_quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (-b1 * vx) (bb2 * vy)
      (1 + bb2 * rb) (1 - bb2 * rb) A B)
  have hv_mm := hpre (Measure.measurePreserving_neg volume) (Measure.measurePreserving_neg volume)
    (measurableSet_quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (b1 * vx) (bb2 * vy)
      (1 - bb2 * rb) (1 + bb2 * rb) A B)
  refine (measure_mono hcover).trans ?_
  calc volume (((Qpp ∪ f_pm ⁻¹' Qpm) ∪ f_mp ⁻¹' Qmp) ∪ f_mm ⁻¹' Qmm)
      ≤ volume ((Qpp ∪ f_pm ⁻¹' Qpm) ∪ f_mp ⁻¹' Qmp) + volume (f_mm ⁻¹' Qmm) :=
        measure_union_le _ _
    _ ≤ volume (Qpp ∪ f_pm ⁻¹' Qpm) + volume (f_mp ⁻¹' Qmp) + volume (f_mm ⁻¹' Qmm) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ volume Qpp + volume (f_pm ⁻¹' Qpm) + volume (f_mp ⁻¹' Qmp) + volume (f_mm ⁻¹' Qmm) :=
        add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ = volume Qpp + volume Qpm + volume Qmp + volume Qmm := by
        rw [hv_pm, hv_mp, hv_mm]

private theorem quadOutTerm_swap (m00 m00p m01 m10 m11 m11p A B : ℝ) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B =
      quadOutTerm m11 m11p m10 m01 m00 m00p B A := by
  unfold quadOutTerm
  rcases le_or_gt 0 m01 with h01 | h01 <;> rcases le_or_gt 0 m10 with h10 | h10
  · simp only [h01, h10, and_self, ↓reduceIte]
    split_ifs <;> ring
  · simp only [h01, h10, not_le.mpr h10, not_lt.mpr h01,
      true_and, and_false, false_and, ↓reduceIte]
    split_ifs <;> ring
  · simp only [h01, h10, not_le.mpr h01, not_lt.mpr h10,
      true_and, and_false, false_and, ↓reduceIte]
    split_ifs <;> ring
  · simp only [not_le.mpr h01, not_le.mpr h10, not_lt.mpr h01.le, not_lt.mpr h10.le,
      false_and, and_false, ↓reduceIte]
    ring

private theorem if_pos_mul_div_le {c C1 C2 X : ℝ} (hc : 0 ≤ c) :
    (if 0 < c then c * X / (2 * C1 * C2) else 0) ≤ c / 2 * (1 / (C1 * C2)) * X := by
  split_ifs with h
  · exact le_of_eq (by ring)
  · have : c = 0 := le_antisymm (not_lt.mp h) hc
    rw [this]; ring_nf; exact le_rfl

private theorem quadOutTerm_le_of_nonneg_nonneg {m00 m00p m01 m10 m11 m11p A B : ℝ}
    (hm01 : 0 ≤ m01) (hm10 : 0 ≤ m10) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B ≤
      A * B / (m00 * m11) + m10 / 2 * (1 / (m11p * m00 ^ 2)) * A ^ 2 +
        m01 / 2 * (1 / (m00p * m11 ^ 2)) * B ^ 2 := by
  unfold quadOutTerm
  simp only [hm01, hm10, and_self, ↓reduceIte]
  linarith only [if_pos_mul_div_le (C1 := m11p) (C2 := m00 ^ 2) (X := A ^ 2) hm10,
    if_pos_mul_div_le (C1 := m00p) (C2 := m11 ^ 2) (X := B ^ 2) hm01]

private theorem quadOutTerm_le_of_nonneg_nonpos {m00 m00p m01 m10 m11 m11p A B D : ℝ}
    (hm00p : 0 < m00p) (hm01 : 0 ≤ m01) (hm10 : m10 ≤ 0)
    (hD : 0 < D) (hD1 : D ≤ m00p * m11 + m01 * m10) (hD2 : D ≤ m00p * m11) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B ≤
      A * B / (m00 * m11) + (-m10) / 2 * (1 / (m11 * m00 ^ 2)) * A ^ 2 +
        m01 / 2 * (m00p / D ^ 2) * B ^ 2 := by
  unfold quadOutTerm
  simp only [not_lt.mpr hm10, not_lt.mpr hm01, hm01, true_and, false_and, ↓reduceIte, add_zero]
  have hm10_nn : 0 ≤ -m10 := neg_nonneg.mpr hm10
  have h1 : (if 0 ≤ m10 then A * B / (m00 * m11)
      else if m10 < 0 then
        A * B / (m00 * m11) + (-m10) * A ^ 2 / (2 * m11 * m00 ^ 2)
      else
        A * B / (m00 * m11 - m01 * m10) +
          (-m10) * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) +
          (-m01) * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))) ≤
      A * B / (m00 * m11) + (-m10) / 2 * (1 / (m11 * m00 ^ 2)) * A ^ 2 := by
    split_ifs with hc1 hc2
    · have hm10_0 : m10 = 0 := le_antisymm hm10 hc1
      rw [hm10_0]; ring_nf; exact le_rfl
    · exact le_of_eq (by ring)
    · exfalso; exact hc2 (lt_of_not_ge hc1)
  have h2 : (if 0 < m01 then
      if 0 ≤ m10 then m01 * B ^ 2 / (2 * m00p * m11 ^ 2)
      else m01 * m00p * B ^ 2 / (2 * (m00p * m11 + m01 * m10) ^ 2)
    else 0) ≤ m01 / 2 * (m00p / D ^ 2) * B ^ 2 := by
    split_ifs with hc1 hc2
    · have hsq : D ^ 2 ≤ (m00p * m11) ^ 2 := pow_le_pow_left₀ hD.le hD2 2
      have heq : m01 * B ^ 2 / (2 * m00p * m11 ^ 2) =
          m01 * m00p * B ^ 2 / (2 * (m00p * m11) ^ 2) := by
        field_simp [hm00p.ne']
      rw [heq]
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2 * D ^ 2)
        (mul_le_mul_of_nonneg_left hsq zero_le_two)).trans_eq (by ring)
    · have hsq : D ^ 2 ≤ (m00p * m11 + m01 * m10) ^ 2 := pow_le_pow_left₀ hD.le hD1 2
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2 * D ^ 2)
        (mul_le_mul_of_nonneg_left hsq zero_le_two)).trans_eq (by ring)
    · positivity
  exact (add_le_add h1 h2).trans_eq (by ring)

private theorem quadOutTerm_le_of_nonpos_nonpos {m00 m00p m01 m10 m11 m11p A B D : ℝ}
    (hm00 : 0 < m00) (hm11 : 0 < m11) (hm01 : m01 ≤ 0) (hm10 : m10 ≤ 0)
    (hD : 0 < D) (hD_le : D ≤ m00 * m11 - m01 * m10) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B ≤
      A * B / (m00 * m11 - m01 * m10) +
        (-m10) / 2 * (1 / (m00 * D)) * A ^ 2 +
        (-m01) / 2 * (1 / (m11 * D)) * B ^ 2 := by
  unfold quadOutTerm
  simp only [not_lt.mpr hm01, not_lt.mpr hm10, ↓reduceIte, add_zero]
  have hm01_nn : 0 ≤ -m01 := neg_nonneg.mpr hm01
  have hm10_nn : 0 ≤ -m10 := neg_nonneg.mpr hm10
  have hd_le_prod : D ≤ m00 * m11 := by nlinarith only [hD_le, hm01, hm10]
  have hdiv (c a b X : ℝ) (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) (hle : D ≤ a * b) :
      c * X ^ 2 / (2 * b * a ^ 2) ≤ c / 2 * (1 / (a * D)) * X ^ 2 := by
    rw [show 2 * b * a ^ 2 = 2 * a * (a * b) by ring]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2 * a * D)
      (mul_le_mul_of_nonneg_left hle (by positivity))).trans_eq (by ring)
  split_ifs with hc1 hc2 hc3
  · have hm01_0 : m01 = 0 := le_antisymm hm01 hc1.1
    have hm10_0 : m10 = 0 := le_antisymm hm10 hc1.2
    rw [hm01_0, hm10_0]; ring_nf; exact le_rfl
  · have hm01_0 : m01 = 0 := le_antisymm hm01 hc2.1
    rw [hm01_0, zero_mul, sub_zero, neg_zero, zero_div, zero_mul, zero_mul, add_zero]
    linarith only [hdiv (-m10) m00 m11 A hm10_nn hm00 hm11 hd_le_prod]
  · have hm10_0 : m10 = 0 := le_antisymm hm10 hc3.2
    rw [hm10_0, mul_zero, sub_zero, neg_zero, zero_div, zero_mul, zero_mul, add_zero]
    linarith only [hdiv (-m01) m11 m00 B hm01_nn hm11 hm00 (by linarith only [hd_le_prod])]
  · have hleA : (-m10) * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) ≤
        (-m10) / 2 * (1 / (m00 * D)) * A ^ 2 := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2 * m00 * D)
        (mul_le_mul_of_nonneg_left hD_le (by positivity))).trans_eq (by ring)
    have hleB : (-m01) * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10)) ≤
        (-m01) / 2 * (1 / (m11 * D)) * B ^ 2 := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2 * m11 * D)
        (mul_le_mul_of_nonneg_left hD_le (by positivity))).trans_eq (by ring)
    linarith only [hleA, hleB]

private theorem quadOut_pos_bounds {u1 u2 rb vx vy x1 x2 P detM A B : ℝ}
    (hu1_nn : 0 ≤ u1) (hu2_nn : 0 ≤ u2) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (_hx1_nn : 0 ≤ x1) (_hx2_nn : 0 ≤ x2) (h1mx1 : 0 < 1 - x1) (_h1px1 : 0 < 1 + x1)
    (h1mx2 : 0 < 1 - x2) (_h1px2 : 0 < 1 + x2) (hdetM : 0 < detM)
    (hdpp_ge_one : 1 ≤ (1 + x1) * (1 + x2) - P)
    (hx1_def : u1 * rb = x1) (hx2_def : u2 * rb = x2)
    (hP_def : u1 * u2 * vx * vy = P) (hdet_def : (1 - x1) * (1 - x2) - P = detM)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B) :
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (-u1 * vx) (-u2 * vy)
        (1 + u2 * rb) (1 - u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 + x2) - P) +
        u2 * vy / 2 * (1 / (1 + x1)) * A ^ 2 +
        u1 * vx / 2 * (1 / (1 + x2)) * B ^ 2 ∧
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (u1 * vx) (-u2 * vy)
        (1 - u2 * rb) (1 + u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 - x2)) +
        u2 * vy / 2 * (1 / ((1 - x2) * (1 + x1) ^ 2)) * A ^ 2 +
        u1 * vx / 2 * ((1 - x1) / detM ^ 2) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (-u1 * vx) (u2 * vy)
        (1 + u2 * rb) (1 - u2 * rb) A B ≤
      A * B / ((1 - x1) * (1 + x2)) +
        u2 * vy / 2 * ((1 - x2) / detM ^ 2) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 - x1) * (1 + x2) ^ 2)) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (u1 * vx) (u2 * vy)
        (1 - u2 * rb) (1 + u2 * rb) A B ≤
      A * B / ((1 - x1) * (1 - x2)) +
        u2 * vy / 2 * (1 / ((1 + x2) * (1 - x1) ^ 2)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 + x1) * (1 - x2) ^ 2)) * B ^ 2 := by
  have hu1v_nn : 0 ≤ u1 * vx := mul_nonneg hu1_nn hvx
  have hu2v_nn : 0 ≤ u2 * vy := mul_nonneg hu2_nn hvy
  have hnu1v_np : -u1 * vx ≤ 0 := by linarith only [hu1v_nn]
  have hnu2v_np : -u2 * vy ≤ 0 := by linarith only [hu2v_nn]
  have hP_nn : 0 ≤ P := by rw [← hP_def]; positivity
  have hdet_le : detM ≤ (1 - x1) * (1 - x2) := by linarith only [hdet_def, hP_nn]
  have hdet_le_swap : detM ≤ (1 - x2) * (1 - x1) := by linarith only [hdet_le]
  have hdet_pm : detM = (1 - x1) * (1 - x2) + u1 * vx * (-u2 * vy) := by
    rw [← hdet_def, ← hP_def]; ring
  have hdet_mp : detM = (1 - x2) * (1 - x1) + u2 * vy * (-u1 * vx) := by
    rw [← hdet_def, ← hP_def]; ring
  have hP_mm : -u1 * vx * (-u2 * vy) = P := by rw [← hP_def]; ring
  rw [hx1_def, hx2_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (quadOutTerm_le_of_nonpos_nonpos _h1px1 _h1px2 hnu1v_np hnu2v_np one_pos ?_).trans_eq
      ?_
    · rw [hP_mm]; exact hdpp_ge_one
    · rw [hP_mm]; ring
  · exact (quadOutTerm_le_of_nonneg_nonpos h1mx1 hu1v_nn hnu2v_np hdetM
      hdet_pm.le hdet_le).trans_eq (by ring)
  · rw [quadOutTerm_swap]
    exact (quadOutTerm_le_of_nonneg_nonpos h1mx2 hu2v_nn hnu1v_np hdetM
      hdet_mp.le hdet_le_swap).trans_eq (by ring)
  · exact (quadOutTerm_le_of_nonneg_nonneg hu1v_nn hu2v_nn).trans_eq (by ring)

private theorem quadOut_neg_bounds {u1 u2 rb vx vy x1 x2 P detM A B : ℝ}
    (hu1_nn : 0 ≤ u1) (hu2_nn : 0 ≤ u2) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1_nn : 0 ≤ x1) (hx2_nn : 0 ≤ x2) (h1mx1 : 0 < 1 - x1) (h1px1 : 0 < 1 + x1)
    (h1mx2 : 0 < 1 - x2) (h1px2 : 0 < 1 + x2) (hdetM : 0 < detM)
    (hP_le_2x : P ≤ 2 * x1 * x2)
    (hx1_def : u1 * rb = x1) (hx2_def : u2 * rb = x2)
    (hP_def : u1 * u2 * vx * vy = P) (hdet_def : (1 - x1) * (1 - x2) - P = detM)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B) :
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (-u1 * vx) (-(-u2) * vy)
        (1 + -u2 * rb) (1 - -u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 - x2)) +
        u2 * vy / 2 * (1 / (1 + x2)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 + x1) * (1 - x2) ^ 2)) * B ^ 2 ∧
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (u1 * vx) (-(-u2) * vy)
        (1 - -u2 * rb) (1 + -u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 + x2)) +
        u2 * vy / 2 * (1 / ((1 - x2) * (1 + x1) ^ 2)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 - x1) * (1 + x2) ^ 2)) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (-u1 * vx) ((-u2) * vy)
        (1 + -u2 * rb) (1 - -u2 * rb) A B ≤
      A * B / detM +
        u2 * vy / 2 * (1 / ((1 - x1) * detM)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 - x2) * detM)) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (u1 * vx) ((-u2) * vy)
        (1 - -u2 * rb) (1 + -u2 * rb) A B ≤
      A * B / ((1 - x1) * (1 + x2)) +
        u2 * vy / 2 * (1 / ((1 - x1) ^ 2 * (1 + x2))) * A ^ 2 +
        u1 * vx / 2 * (1 / (1 + x1)) * B ^ 2 := by
  have hu1v_nn : 0 ≤ u1 * vx := mul_nonneg hu1_nn hvx
  have hu2v_nn : 0 ≤ u2 * vy := mul_nonneg hu2_nn hvy
  have hnu1v_np : -u1 * vx ≤ 0 := by linarith only [hu1v_nn]
  have hnu2v_np : (-u2) * vy ≤ 0 := by linarith only [hu2v_nn]
  have hnx2_add : 1 + -u2 * rb = 1 - x2 := by rw [← hx2_def]; ring
  have hnx2_sub : 1 - -u2 * rb = 1 + x2 := by rw [← hx2_def]; ring
  have hneg_nu2v : -(-u2) * vy = u2 * vy := by ring
  have hx1_lt : x1 < 1 := by linarith only [h1mx1]
  have hx2_lt : x2 < 1 := by linarith only [h1mx2]
  have hP_rw : u2 * vy * (-u1 * vx) = -P := by rw [← hP_def]; ring
  have hP_rw2 : u1 * vx * ((-u2) * vy) = -P := by rw [← hP_def]; ring
  have hdet_eq : (1 - x1) * (1 - x2) - -u1 * vx * ((-u2) * vy) = detM := by
    rw [← hdet_def, ← hP_def]; ring
  rw [hx1_def, hnx2_add, hnx2_sub, hneg_nu2v]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quadOutTerm_swap]
    have hD1 : 1 + x2 ≤ (1 + x2) * (1 + x1) + u2 * vy * (-u1 * vx) := by
      rw [hP_rw]; nlinarith only [hP_le_2x, hx1_nn, hx2_lt, h1mx2]
    have hD2 : 1 + x2 ≤ (1 + x2) * (1 + x1) := by nlinarith only [hx1_nn, h1px2]
    refine (quadOutTerm_le_of_nonneg_nonpos h1px2 hu2v_nn hnu1v_np h1px2 hD1 hD2).trans_eq ?_
    have heq : (1 + x2) / (1 + x2) ^ 2 = 1 / (1 + x2) := by field_simp [h1px2.ne']
    rw [heq]; ring
  · exact (quadOutTerm_le_of_nonneg_nonneg hu1v_nn hu2v_nn).trans_eq (by ring)
  · refine (quadOutTerm_le_of_nonpos_nonpos h1mx1 h1mx2 hnu1v_np hnu2v_np hdetM hdet_eq.ge).trans_eq
      ?_
    rw [hdet_eq]; ring
  · have hD1 : 1 + x1 ≤ (1 + x1) * (1 + x2) + u1 * vx * ((-u2) * vy) := by
      rw [hP_rw2]; nlinarith only [hP_le_2x, hx2_nn, hx1_lt, h1mx1]
    have hD2 : 1 + x1 ≤ (1 + x1) * (1 + x2) := by nlinarith only [hx2_nn, h1px1]
    refine (quadOutTerm_le_of_nonneg_nonpos h1px1 hu1v_nn hnu2v_np h1px1 hD1 hD2).trans_eq ?_
    have heq : (1 + x1) / (1 + x1) ^ 2 = 1 / (1 + x1) := by field_simp [h1px1.ne']
    rw [heq]; ring

private theorem pairCAB_bounds {x1 x2 P detM : ℝ}
    (hx1_nn : 0 ≤ x1) (hx2_nn : 0 ≤ x2) (h1mx1 : 0 < 1 - x1) (h1px1 : 0 < 1 + x1)
    (h1mx2 : 0 < 1 - x2) (h1px2 : 0 < 1 + x2) (hP_nn : 0 ≤ P) (hdetM : 0 < detM)
    (hdpp_pos : 0 < (1 + x1) * (1 + x2) - P) (hdet_def : (1 - x1) * (1 - x2) - P = detM) :
    1 / ((1 + x1) * (1 + x2)) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / detM = pairCAB x1 x2 P detM ∧
    1 / ((1 + x1) * (1 + x2) - P) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / ((1 - x1) * (1 - x2)) ≤ pairCAB x1 x2 P detM := by
  have h1mx1_sq : 0 < 1 - x1 ^ 2 := by nlinarith only [hx1_nn, h1mx1]
  have h1mx2_sq : 0 < 1 - x2 ^ 2 := by nlinarith only [hx2_nn, h1mx2]
  have hcAB_eq : 1 / ((1 + x1) * (1 + x2)) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / detM = pairCAB x1 x2 P detM := by
    unfold pairCAB
    field_simp [h1px1.ne', h1mx1.ne', h1px2.ne', h1mx2.ne', h1mx1_sq.ne', h1mx2_sq.ne', hdetM.ne']
    rw [← hdet_def]; ring
  refine ⟨hcAB_eq, ?_⟩
  rw [← hcAB_eq]
  have hdiff : 1 / ((1 + x1) * (1 + x2) - P) - 1 / ((1 + x1) * (1 + x2)) ≤
      1 / detM - 1 / ((1 - x1) * (1 - x2)) := by
    set a := (1 - x1) * (1 - x2)
    set b := (1 + x1) * (1 + x2)
    have ha : 0 < a := mul_pos h1mx1 h1mx2
    have hb : 0 < b := mul_pos h1px1 h1px2
    have hab : a ≤ b := by dsimp [a, b]; nlinarith only [hx1_nn, hx2_nn]
    have h1 : 1 / (b - P) - 1 / b = P / (b * (b - P)) := by
      field_simp [hb.ne', hdpp_pos.ne']; ring
    have ha_sub : a - P = detM := hdet_def
    have h2 : 1 / detM - 1 / a = P / (a * detM) := by
      field_simp [ha.ne', hdetM.ne']
      rw [← ha_sub]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_left hP_nn (mul_pos ha hdetM)
      (mul_le_mul hab (by linarith) hdetM.le hb.le)
  linarith

private theorem volume_planarRectSet_le_of_quad_bounds {b1 b2 rb vx vy A B q1 q2 q3 q4 : ℝ}
    (h1pb1 : 0 < 1 + b1 * rb) (h1mb1 : 0 < 1 - b1 * rb)
    (h1pb2 : 0 < 1 + b2 * rb) (h1mb2 : 0 < 1 - b2 * rb)
    (hd1 : 0 < (1 + b1 * rb) * (1 + b2 * rb) - b1 * b2 * vx * vy)
    (hd2 : 0 < (1 + b1 * rb) * (1 - b2 * rb) + b1 * b2 * vx * vy)
    (hd3 : 0 < (1 - b1 * rb) * (1 + b2 * rb) + b1 * b2 * vx * vy)
    (hd4 : 0 < (1 - b1 * rb) * (1 - b2 * rb) - b1 * b2 * vx * vy)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq1 : quadOutTerm (1 + b1 * rb) (1 - b1 * rb) (-b1 * vx) (-b2 * vy)
        (1 + b2 * rb) (1 - b2 * rb) A B ≤ q1)
    (hq2 : quadOutTerm (1 + b1 * rb) (1 - b1 * rb) (b1 * vx) (-b2 * vy)
        (1 - b2 * rb) (1 + b2 * rb) A B ≤ q2)
    (hq3 : quadOutTerm (1 - b1 * rb) (1 + b1 * rb) (-b1 * vx) (b2 * vy)
        (1 + b2 * rb) (1 - b2 * rb) A B ≤ q3)
    (hq4 : quadOutTerm (1 - b1 * rb) (1 + b1 * rb) (b1 * vx) (b2 * vy)
        (1 - b2 * rb) (1 + b2 * rb) A B ≤ q4)
    (hn1 : 0 ≤ q1) (hn2 : 0 ≤ q2) (hn3 : 0 ≤ q3) (hn4 : 0 ≤ q4) :
    volume (planarRectSet b1 b2 rb vx vy A B) ≤ ENNReal.ofReal (q1 + q2 + q3 + q4) := by
  have hp1 : -b1 * vx * (-b2 * vy) = b1 * b2 * vx * vy := by ring
  have hp2 : b1 * vx * (-b2 * vy) = -(b1 * b2 * vx * vy) := by ring
  have hp3 : -b1 * vx * (b2 * vy) = -(b1 * b2 * vx * vy) := by ring
  have hp4 : b1 * vx * (b2 * vy) = b1 * b2 * vx * vy := by ring
  refine (volume_planarRectSet_le_sum_quadrants b1 b2 rb vx vy A B).trans ?_
  have h1 := (volume_quadrantRectSet_le_out (-b1 * vx) (-b2 * vy) h1pb1 h1mb1 h1pb2 h1mb2
    (by linarith only [hd1, hp1]) (by linarith only [hd2, hp1])
    (by linarith only [hd3, hp1]) (by linarith only [hd4, hp1]) hA hB).trans
    (ENNReal.ofReal_le_ofReal hq1)
  have h2 := (volume_quadrantRectSet_le_out (b1 * vx) (-b2 * vy) h1pb1 h1mb1 h1mb2 h1pb2
    (by linarith only [hd2, hp2]) (by linarith only [hd1, hp2])
    (by linarith only [hd4, hp2]) (by linarith only [hd3, hp2]) hA hB).trans
    (ENNReal.ofReal_le_ofReal hq2)
  have h3 := (volume_quadrantRectSet_le_out (-b1 * vx) (b2 * vy) h1mb1 h1pb1 h1pb2 h1mb2
    (by linarith only [hd3, hp3]) (by linarith only [hd4, hp3])
    (by linarith only [hd1, hp3]) (by linarith only [hd2, hp3]) hA hB).trans
    (ENNReal.ofReal_le_ofReal hq3)
  have h4 := (volume_quadrantRectSet_le_out (b1 * vx) (b2 * vy) h1mb1 h1pb1 h1mb2 h1pb2
    (by linarith only [hd4, hp4]) (by linarith only [hd3, hp4])
    (by linarith only [hd2, hp4]) (by linarith only [hd1, hp4]) hA hB).trans
    (ENNReal.ofReal_le_ofReal hq4)
  refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq ?_
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) hn3) hn4]

private theorem volume_planarRectSet_le_out_signed {b1 b2 rb vx vy : ℝ}
    (hrb : 0 < rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hvxy : vx * vy ≤ 2 * rb ^ 2)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (ξ η : ℝ) :
    let u1 := |b1|
    let u2 := |b2|
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    (0 ≤ b1 * b2 * ξ * η →
      volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
        ENNReal.ofReal (pairCxp u2 vy x1 x2 detM * ξ ^ 2 +
          pairCxp u1 vx x2 x1 detM * η ^ 2 +
          pairCAB x1 x2 P detM * (|ξ| * |η|))) ∧
    (b1 * b2 * ξ * η ≤ 0 →
      volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
        ENNReal.ofReal (pairCxm u2 vy x1 x2 detM * ξ ^ 2 +
          pairCxm u1 vx x2 x1 detM * η ^ 2 +
          pairCAB x1 x2 P detM * (|ξ| * |η|))) := by
  intro u1 u2 x1 x2 P detM
  have hu1_nn : 0 ≤ u1 := abs_nonneg b1
  have hu2_nn : 0 ≤ u2 := abs_nonneg b2
  have hx1_nn : 0 ≤ x1 := mul_nonneg hu1_nn hrb.le
  have hx2_nn : 0 ≤ x2 := mul_nonneg hu2_nn hrb.le
  have hP_nn : 0 ≤ P := by positivity
  have h1mx1 : 0 < 1 - x1 := by linarith only [hx1]
  have h1px1 : 0 < 1 + x1 := by linarith only [hx1_nn]
  have h1mx2 : 0 < 1 - x2 := by linarith only [hx2]
  have h1px2 : 0 < 1 + x2 := by linarith only [hx2_nn]
  have hP_le_2x : P ≤ 2 * x1 * x2 := by
    have : P * rb ^ 2 = x1 * x2 * (vx * vy) := by dsimp only [P, x1, x2]; ring
    have hmul : x1 * x2 * (vx * vy) ≤ x1 * x2 * (2 * rb ^ 2) :=
      mul_le_mul_of_nonneg_left hvxy (mul_nonneg hx1_nn hx2_nn)
    nlinarith only [this, hmul, sq_pos_of_pos hrb]
  have hdpp_ge_one : 1 ≤ (1 + x1) * (1 + x2) - P := by
    have h2 : 2 * x1 * x2 ≤ x1 + x2 := by
      have : 2 * x1 * x2 ≤ x1 ^ 2 + x2 ^ 2 := by nlinarith only [sq_nonneg (x1 - x2)]
      nlinarith only [this, hx1, hx2, hx1_nn, hx2_nn]
    nlinarith only [h2, hP_le_2x, hx1_nn, hx2_nn]
  have hdpp_pos : 0 < (1 + x1) * (1 + x2) - P := by linarith only [hdpp_ge_one]
  have hdpm_pos : 0 < (1 + x1) * (1 - x2) + P := by positivity
  have hdmp_pos : 0 < (1 - x1) * (1 + x2) + P := by positivity
  obtain ⟨hcAB_eq, hcAB_p_le⟩ :=
    pairCAB_bounds hx1_nn hx2_nn h1mx1 h1px1 h1mx2 h1px2 hP_nn hdetM hdpp_pos rfl
  obtain ⟨hsign_p, hsign_m⟩ := volume_planarRectSet_eq_sign b1 b2 rb vx vy ξ η
  have hA : 0 ≤ |ξ| := abs_nonneg ξ
  have hB : 0 ≤ |η| := abs_nonneg η
  rw [← sq_abs ξ, ← sq_abs η]
  refine ⟨fun hp => ?_, fun hm => ?_⟩
  · rw [hsign_p hp]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := quadOut_pos_bounds hu1_nn hu2_nn hvx hvy hx1_nn hx2_nn
      h1mx1 h1px1 h1mx2 h1px2 hdetM hdpp_ge_one rfl rfl rfl rfl hA hB
    refine (volume_planarRectSet_le_of_quad_bounds h1px1 h1mx1 h1px2 h1mx2
      hdpp_pos hdpm_pos hdmp_pos hdetM hA hB hb1 hb2 hb3 hb4
      (by positivity) (by positivity) (by positivity) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc _ = pairCxp u2 vy x1 x2 detM * |ξ| ^ 2 + pairCxp u1 vx x2 x1 detM * |η| ^ 2 +
          (1 / ((1 + x1) * (1 + x2) - P) + 1 / ((1 + x1) * (1 - x2)) +
            1 / ((1 - x1) * (1 + x2)) + 1 / ((1 - x1) * (1 - x2))) * (|ξ| * |η|) := by
          unfold pairCxp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hcAB_p_le (mul_nonneg hA hB)]
  · rw [hsign_m hm]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := quadOut_neg_bounds hu1_nn hu2_nn hvx hvy hx1_nn hx2_nn
      h1mx1 h1px1 h1mx2 h1px2 hdetM hP_le_2x rfl rfl rfl rfl hA hB
    have hnx2 : -u2 * rb = -x2 := by dsimp only [x2]; ring
    have hnP : u1 * (-u2) * vx * vy = -P := by dsimp only [P]; ring
    refine (volume_planarRectSet_le_of_quad_bounds h1px1 h1mx1
      (by simpa only [hnx2, ← sub_eq_add_neg] using h1mx2)
      (by simpa only [hnx2, sub_neg_eq_add] using h1px2)
      (by simpa only [hnx2, hnP, ← sub_eq_add_neg, sub_neg_eq_add] using hdpm_pos)
      (by simpa only [hnx2, hnP, sub_neg_eq_add, ← sub_eq_add_neg] using hdpp_pos)
      (by simpa only [hnx2, hnP, ← sub_eq_add_neg] using hdetM)
      (by simpa only [hnx2, hnP, sub_neg_eq_add] using hdmp_pos)
      hA hB hb1 hb2 hb3 hb4
      (by positivity) (by positivity) (by positivity) (by positivity)).trans_eq
      (congrArg ENNReal.ofReal ?_)
    rw [← hcAB_eq]
    unfold pairCxm
    ring

theorem volume_planarRectSet_le_out {b1 b2 rb vx vy : ℝ}
    (hrb : 0 < rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hvxy : vx * vy ≤ 2 * rb ^ 2)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (ξ η : ℝ) :
    let u1 := |b1|
    let u2 := |b2|
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
      ENNReal.ofReal (pairCxMax u2 vy x1 x2 detM * ξ ^ 2 +
        pairCxMax u1 vx x2 x1 detM * η ^ 2 +
        pairCAB x1 x2 P detM * (|ξ| * |η|)) := by
  intro u1 u2 x1 x2 P detM
  obtain ⟨hp, hm⟩ := volume_planarRectSet_le_out_signed hrb hvx hvy hx1 hx2 hvxy hdetM ξ η
  rcases le_total 0 (b1 * b2 * ξ * η) with h | h
  · refine (hp h).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcx := mul_le_mul_of_nonneg_right
      (le_max_left (pairCxp u2 vy x1 x2 detM) (pairCxm u2 vy x1 x2 detM)) (sq_nonneg ξ)
    have hce := mul_le_mul_of_nonneg_right
      (le_max_left (pairCxp u1 vx x2 x1 detM) (pairCxm u1 vx x2 x1 detM)) (sq_nonneg η)
    unfold pairCxMax; linarith only [hcx, hce]
  · refine (hm h).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcx := mul_le_mul_of_nonneg_right
      (le_max_right (pairCxp u2 vy x1 x2 detM) (pairCxm u2 vy x1 x2 detM)) (sq_nonneg ξ)
    have hce := mul_le_mul_of_nonneg_right
      (le_max_right (pairCxp u1 vx x2 x1 detM) (pairCxm u1 vx x2 x1 detM)) (sq_nonneg η)
    unfold pairCxMax; linarith only [hcx, hce]

private theorem planarRectSet_tail_le (cxm cAB cxe : ℝ) {cem k A B : ℝ}
    (hcem : 0 ≤ cem) (hk : 0 ≤ k) (ht : |B| < k * |A|) :
    cxm * A ^ 2 + cem * B ^ 2 + cAB * (|A| * |B|) ≤
      cxe * (|A| * |B|) + (cxm + max 0 (cAB - cxe) * k + cem * k ^ 2) * A ^ 2 := by
  have hB_sq : cem * B ^ 2 ≤ cem * (k ^ 2 * A ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hcem
    rw [← sq_abs B, ← sq_abs A]
    have := mul_le_mul ht.le ht.le (abs_nonneg B) (mul_nonneg hk (abs_nonneg A))
    linarith [show k * |A| * (k * |A|) = k ^ 2 * |A| ^ 2 by ring]
  have hdiff : cAB * (|A| * |B|) - cxe * (|A| * |B|) ≤ max 0 (cAB - cxe) * k * A ^ 2 := by
    calc cAB * (|A| * |B|) - cxe * (|A| * |B|)
        = (cAB - cxe) * (|A| * |B|) := by ring
      _ ≤ max 0 (cAB - cxe) * (|A| * |B|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max 0 (cAB - cxe) * (|A| * (k * |A|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.le (abs_nonneg A))
            (le_max_left _ _)
      _ = max 0 (cAB - cxe) * k * A ^ 2 := by rw [← sq_abs A]; ring
  linarith only [hB_sq, hdiff]

private theorem hd_quad_pos {b1 b2 bb2 rb vx vy e1 e2 : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (h1mx1 : 0 < 1 - |b1| * rb) (h1mx2 : 0 < 1 - |b2| * rb)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (hbb2 : |bb2| = |b2|) :
    0 < (1 + e1 * b1 * rb) * (1 + e2 * bb2 * rb) - (-e2 * b1 * vx) * (-e1 * bb2 * vy) := by
  have he1a : |e1| = 1 := by rcases he1 with rfl | rfl <;> norm_num
  have he2a : |e2| = 1 := by rcases he2 with rfl | rfl <;> norm_num
  have h1 : 1 - |b1| * rb ≤ 1 + e1 * b1 * rb := by
    have ha : |e1 * b1 * rb| = |b1| * rb := by
      simp only [abs_mul, he1a, one_mul, abs_of_nonneg hrb]
    linarith [neg_abs_le (e1 * b1 * rb), ha]
  have h2 : 1 - |b2| * rb ≤ 1 + e2 * bb2 * rb := by
    have ha : |e2 * bb2 * rb| = |b2| * rb := by
      simp only [abs_mul, he2a, one_mul, hbb2, abs_of_nonneg hrb]
    linarith [neg_abs_le (e2 * bb2 * rb), ha]
  have h3 : (-e2 * b1 * vx) * (-e1 * bb2 * vy) ≤ |b1| * |b2| * vx * vy := by
    have ha : |(-e2 * b1 * vx) * (-e1 * bb2 * vy)| = |b1| * |b2| * vx * vy := by
      simp only [abs_mul, abs_neg, he1a, he2a, hbb2, abs_of_nonneg hvx, abs_of_nonneg hvy]
      ring
    exact (le_abs_self _).trans_eq ha
  have hmul := mul_le_mul h1 h2 h1mx2.le (by linarith only [h1, h1mx1])
  linarith

private theorem quadrantRectSet_reflected_false {detM detM2 u v x B A mp m p q : ℝ}
    (hdetM : 0 < detM) (hdetM2 : 0 < detM2) (hsum : detM2 + u * v = detM)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hp : 0 ≤ p) (h1mx : 0 ≤ 1 - x)
    (hmp : 1 - x ≤ mp) (hm : m ≤ u)
    (hub : detM * q ≤ (1 - x) * B + v * A)
    (hk : u * (1 - x) * B ≤ detM2 * A) :
    ¬(mp * p - m * q < -A) := by
  intro hn
  have hstep1 : u * (detM * q) ≤ u * ((1 - x) * B + v * A) := mul_le_mul_of_nonneg_left hub hu
  have hid : detM2 * (u * ((1 - x) * B + v * A)) ≤ detM2 * (detM * A) := by
    have hrew : detM2 * (u * ((1 - x) * B + v * A)) =
        detM2 * (u * (1 - x) * B) + detM2 * (u * v) * A := by ring
    have hm_k : detM2 * (u * (1 - x) * B) ≤ detM2 * (detM2 * A) :=
      mul_le_mul_of_nonneg_left hk hdetM2.le
    have hrhs : detM2 * (detM2 * A) + detM2 * (u * v) * A = detM2 * (detM * A) := by
      rw [← hsum]; ring
    linarith only [hrew, hm_k, hrhs]
  have huq_det : detM * (u * q) ≤ detM * A := by
    have hle' := le_of_mul_le_mul_left
      (le_trans (mul_le_mul_of_nonneg_left hstep1 hdetM2.le) hid) hdetM2
    linarith only [hle', show u * (detM * q) = detM * (u * q) by ring]
  have huq : u * q ≤ A := le_of_mul_le_mul_left huq_det hdetM
  linarith only [hn, huq, mul_nonneg (le_trans h1mx hmp) hp, mul_le_mul_of_nonneg_right hm hq]

private theorem quadrantRectSet_shoelace_le_and_nonneg
    {x1 x2 u1v u2v detM detM2 m00 m00p m01 m10 m11 m11p A B : ℝ}
    (h1mx1 : 0 < 1 - x1) (h1mx2 : 0 < 1 - x2) (hdetM : 0 < detM) (hdetM2 : 0 < detM2)
    (hdet_def : (1 - x1) * (1 - x2) - u1v * u2v = detM)
    (hdet_sum : detM2 + u1v * u2v = detM)
    (hu1v : 0 ≤ u1v) (hu2v : 0 ≤ u2v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm00 : 1 - x1 ≤ m00) (hm00p : 1 - x1 ≤ m00p)
    (hm11 : 1 - x2 ≤ m11) (hm11p : 1 - x2 ≤ m11p)
    (hm01 : |m01| ≤ u1v) (hm10 : |m10| ≤ u2v)
    (hdM : 0 < m00 * m11 - m01 * m10)
    (hk1 : u1v * (1 - x1) * B ≤ detM2 * A) (hk2 : u2v * (1 - x2) * A ≤ detM2 * B)
    (hu1B : u1v * B ≤ (1 - x2) * A) (hu2A : u2v * A ≤ (1 - x1) * B) :
    volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤
      ENNReal.ofReal (A * B / (m00 * m11 - m01 * m10) -
        m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
        m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))) ∧
    0 ≤ A * B / (m00 * m11 - m01 * m10) -
      m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
      m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10)) := by
  have hm01_le : m01 ≤ u1v := (le_abs_self m01).trans hm01
  have hnm01_le : -m01 ≤ u1v := (neg_le_abs m01).trans hm01
  have hm10_le : m10 ≤ u2v := (le_abs_self m10).trans hm10
  have hnm10_le : -m10 ≤ u2v := (neg_le_abs m10).trans hm10
  have hu_diff : 0 ≤ m11 * A - m01 * B := by
    linarith only [hu1B, mul_le_mul_of_nonneg_right hm11 hA, mul_le_mul_of_nonneg_right hm01_le hB]
  have hv_diff : 0 ≤ m00 * B - m10 * A := by
    linarith only [hu2A, mul_le_mul_of_nonneg_right hm00 hB, mul_le_mul_of_nonneg_right hm10_le hA]
  have hm00_pos : 0 < m00 := lt_of_lt_of_le h1mx1 hm00
  have hm11_pos : 0 < m11 := lt_of_lt_of_le h1mx2 hm11
  have hsub : quadrantRectSet m00 m00p m01 m10 m11 m11p A B ⊆
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B} := by
    rintro p ⟨hp1, hp2, h1, h2⟩
    have hb1_unif : (1 - x1) * p.1 - u1v * p.2 < A := by
      rcases h1 with h1 | h1
      · linarith only [h1, hA, mul_le_mul_of_nonneg_right hm00 hp1,
          mul_le_mul_of_nonneg_right hnm01_le hp2]
      · linarith only [h1, hA, mul_le_mul_of_nonneg_right hm00p hp1,
          mul_le_mul_of_nonneg_right hm01_le hp2]
    have hb2_unif : -u2v * p.1 + (1 - x2) * p.2 < B := by
      rcases h2 with h2 | h2
      · linarith only [h2, hB, mul_le_mul_of_nonneg_right hm11 hp2,
          mul_le_mul_of_nonneg_right hnm10_le hp1]
      · linarith only [h2, hB, mul_le_mul_of_nonneg_right hm11p hp2,
          mul_le_mul_of_nonneg_right hm10_le hp1]
    have hp2_ub : detM * p.2 < (1 - x1) * B + u2v * A := by
      have hc1 := mul_lt_mul_of_pos_left hb2_unif h1mx1
      have hc2 := mul_le_mul_of_nonneg_left hb1_unif.le hu2v
      have hid : (1 - x1) * (-u2v * p.1 + (1 - x2) * p.2) +
          u2v * ((1 - x1) * p.1 - u1v * p.2) = detM * p.2 := by rw [← hdet_def]; ring
      linarith only [hc1, hc2, hid]
    have hp1_ub : detM * p.1 < (1 - x2) * A + u1v * B := by
      have hc1 := mul_lt_mul_of_pos_left hb1_unif h1mx2
      have hc2 := mul_le_mul_of_nonneg_left hb2_unif.le hu1v
      have hid : (1 - x2) * ((1 - x1) * p.1 - u1v * p.2) +
          u1v * (-u2v * p.1 + (1 - x2) * p.2) = detM * p.1 := by rw [← hdet_def]; ring
      linarith only [hc1, hc2, hid]
    have hN1_false : ¬(m00p * p.1 - m01 * p.2 < -A) :=
      quadrantRectSet_reflected_false hdetM hdetM2 hdet_sum hu1v hp2 hp1 h1mx1.le hm00p hm01_le
        hp2_ub.le hk1
    have hN2_false : ¬(-m10 * p.1 + m11p * p.2 < -B) := by
      have h := quadrantRectSet_reflected_false hdetM hdetM2 (by linarith only [hdet_sum])
        hu2v hp1 hp2 h1mx2.le hm11p hm10_le hp1_ub.le hk2
      intro hlt; exact h (by linarith only [hlt])
    exact ⟨hp1, hp2, h1.resolve_right hN1_false, h2.resolve_right hN2_false⟩
  refine ⟨(measure_mono hsub).trans (volume_quad_shoelace_le hm00_pos hm11_pos hdM hA hB
    (div_nonneg hu_diff hdM.le) (div_nonneg hv_diff hdM.le)), ?_⟩
  set dM := m00 * m11 - m01 * m10
  have hid : A * B / dM - m10 * A ^ 2 / (2 * m00 * dM) - m01 * B ^ 2 / (2 * m11 * dM) =
      A * (m00 * B - m10 * A) / (2 * m00 * dM) + B * (m11 * A - m01 * B) / (2 * m11 * dM) := by
    field_simp [hm00_pos.ne', hm11_pos.ne', hdM.ne']; ring
  rw [hid]; positivity

private theorem one_add_sq_mul_D_nonneg {b rb vx vy : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hx : |b| * rb < 1) :
    0 ≤ 1 + b ^ 2 * (vx * vy - rb ^ 2) := by
  have h1x : 0 < 1 - (|b| * rb) ^ 2 := by
    have : 0 ≤ |b| * rb := mul_nonneg (abs_nonneg b) hrb
    nlinarith only [this, hx]
  have : 1 + b ^ 2 * (vx * vy - rb ^ 2) = (1 - (|b| * rb) ^ 2) + b ^ 2 * (vx * vy) := by
    rw [mul_pow, sq_abs]; ring
  rw [this]; positivity

/-- Positivity of `pairQp` and `pairQm` under the determinant condition. -/
theorem pairQp_pairQm_pos {b1 b2 rb vx vy : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy) :
    0 < pairQp b1 b2 rb (vx * vy - rb ^ 2) ∧ 0 < pairQm b1 b2 rb (vx * vy - rb ^ 2) := by
  have h1mx1 : 0 < 1 - |b1| * rb := by linarith only [hx1]
  have hP : 0 ≤ |b1| * |b2| * vx * vy := by positivity
  have h1mx2 : 0 < 1 - |b2| * rb :=
    pos_of_mul_pos_right (by linarith only [hdetM, hP]) h1mx1.le
  have hd (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :=
    hd_quad_pos hrb hvx hvy h1mx1 h1mx2 hdetM he1 he2 rfl
  have hQp_eq : pairQp b1 b2 rb (vx * vy - rb ^ 2) =
      ((1 + b1 * rb) * (1 + b2 * rb) - (-b1 * vx) * (-b2 * vy)) *
      ((1 + b1 * rb) * (1 - b2 * rb) - (b1 * vx) * (-b2 * vy)) := by
    unfold pairQp; ring
  have hQm_eq : pairQm b1 b2 rb (vx * vy - rb ^ 2) =
      ((1 - b1 * rb) * (1 + b2 * rb) - (-b1 * vx) * (b2 * vy)) *
      ((1 - b1 * rb) * (1 - b2 * rb) - (b1 * vx) * (b2 * vy)) := by
    unfold pairQm; ring
  refine ⟨?_, ?_⟩
  · rw [hQp_eq]
    exact mul_pos (by have h := hd 1 1 (Or.inl rfl) (Or.inl rfl); linarith)
      (by have h := hd 1 (-1) (Or.inl rfl) (Or.inr rfl); linarith)
  · rw [hQm_eq]
    exact mul_pos (by have h := hd (-1) 1 (Or.inr rfl) (Or.inl rfl); linarith)
      (by have h := hd (-1) (-1) (Or.inr rfl) (Or.inr rfl); linarith)

private theorem pair_quadrant_rational_sum_le {b1 b2 bb2 rb vx vy ξ η : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (hbb2_abs : |bb2| = |b2|) (hbb2_sq : bb2 ^ 2 = b2 ^ 2) :
    let D := vx * vy - rb ^ 2
    let A := |ξ|
    let B := |η|
    let d11 := (1 + b1 * rb) * (1 + bb2 * rb) - (-b1 * vx) * (-bb2 * vy)
    let d12 := (1 + b1 * rb) * (1 - bb2 * rb) - (b1 * vx) * (-bb2 * vy)
    let d21 := (1 - b1 * rb) * (1 + bb2 * rb) - (-b1 * vx) * (bb2 * vy)
    let d22 := (1 - b1 * rb) * (1 - bb2 * rb) - (b1 * vx) * (bb2 * vy)
    (A * B / d11 - (-bb2 * vy) * A ^ 2 / (2 * (1 + b1 * rb) * d11) -
        (-b1 * vx) * B ^ 2 / (2 * (1 + bb2 * rb) * d11)) +
      (A * B / d12 - (-bb2 * vy) * A ^ 2 / (2 * (1 + b1 * rb) * d12) -
        (b1 * vx) * B ^ 2 / (2 * (1 - bb2 * rb) * d12)) +
      (A * B / d21 - (bb2 * vy) * A ^ 2 / (2 * (1 - b1 * rb) * d21) -
        (-b1 * vx) * B ^ 2 / (2 * (1 + bb2 * rb) * d21)) +
      (A * B / d22 - (bb2 * vy) * A ^ 2 / (2 * (1 - b1 * rb) * d22) -
        (b1 * vx) * B ^ 2 / (2 * (1 - bb2 * rb) * d22)) ≤
      pairAbsCx2 b1 b2 rb vy D * ξ ^ 2 +
        pairAbsCe2 b1 b2 rb vx D * η ^ 2 + pairCxe b1 b2 rb D * (|ξ| * |η|) := by
  intro D A B d11 d12 d21 d22
  have h1mx1 : 0 < 1 - |b1| * rb := by linarith only [hx1]
  have h1mx2 : 0 < 1 - |b2| * rb := by linarith only [hx2]
  have hd (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :=
    hd_quad_pos hrb hvx hvy h1mx1 h1mx2 hdetM he1 he2 hbb2_abs
  have hd11 : 0 < d11 := by
    simpa only [d11, one_mul, neg_one_mul, neg_mul_neg] using hd 1 1 (Or.inl rfl) (Or.inl rfl)
  have hd12 : 0 < d12 := by
    have h := hd 1 (-1) (Or.inl rfl) (Or.inr rfl)
    dsimp only [d12]
    linarith only [h]
  have hd21 : 0 < d21 := by
    have h := hd (-1) 1 (Or.inr rfl) (Or.inl rfl)
    dsimp only [d21]
    linarith only [h]
  have hd22 : 0 < d22 := by
    have h := hd (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    dsimp only [d22]
    linarith only [h]
  have hpm {z : ℝ} (hz : |z| * rb < 1) : 0 < 1 + z * rb ∧ 0 < 1 - z * rb := by
    have : |z * rb| = |z| * rb := by rw [abs_mul, abs_of_nonneg hrb]
    exact ⟨by linarith [neg_abs_le (z * rb)], by linarith [le_abs_self (z * rb)]⟩
  obtain ⟨h1pb1, h1mb1⟩ := hpm hx1
  obtain ⟨h1pbb2, h1mbb2⟩ := hpm (hbb2_abs.symm ▸ hx2)
  have hQp_d : d11 * d12 = pairQp b1 b2 rb D := by
    unfold pairQp
    dsimp only [d11, d12, D]
    rw [← hbb2_sq]
    ring
  have hQm_d : d21 * d22 = pairQm b1 b2 rb D := by
    unfold pairQm
    dsimp only [d21, d22, D]
    rw [← hbb2_sq]
    ring
  have hQp_pos : 0 < pairQp b1 b2 rb D := hQp_d ▸ mul_pos hd11 hd12
  have hQm_pos : 0 < pairQm b1 b2 rb D := hQm_d ▸ mul_pos hd21 hd22
  have h_cxe_id : 1 / d11 + 1 / d12 + 1 / d21 + 1 / d22 = pairCxe b1 b2 rb D := by
    unfold pairCxe
    rw [← hQp_d, ← hQm_d]
    field_simp [hd11.ne', hd12.ne', hd21.ne', hd22.ne']
    dsimp only [d11, d12, d21, d22]
    ring
  have h_cx2_id : -(-bb2 * vy) / (2 * (1 + b1 * rb) * d11) -
      (-bb2 * vy) / (2 * (1 + b1 * rb) * d12) -
      (bb2 * vy) / (2 * (1 - b1 * rb) * d21) -
      (bb2 * vy) / (2 * (1 - b1 * rb) * d22) =
      -4 * b1 * bb2 * rb * vy * (1 + b2 ^ 2 * D) /
        (pairQp b1 b2 rb D * pairQm b1 b2 rb D) := by
    rw [← hQp_d, ← hQm_d, ← hbb2_sq]
    field_simp [h1pb1.ne', h1mb1.ne', hd11.ne', hd12.ne', hd21.ne', hd22.ne']
    dsimp only [d11, d12, d21, d22, D]
    ring
  have h_ce2_id : -(-b1 * vx) / (2 * (1 + bb2 * rb) * d11) -
      (b1 * vx) / (2 * (1 - bb2 * rb) * d12) -
      (-b1 * vx) / (2 * (1 + bb2 * rb) * d21) -
      (b1 * vx) / (2 * (1 - bb2 * rb) * d22) =
      -4 * b1 * bb2 * rb * vx * (1 + b1 ^ 2 * D) /
        (pairQp b1 b2 rb D * pairQm b1 b2 rb D) := by
    rw [← hQp_d, ← hQm_d]
    field_simp [h1pbb2.ne', h1mbb2.ne', hd11.ne', hd12.ne', hd21.ne', hd22.ne']
    dsimp only [d11, d12, d21, d22, D]
    ring
  have hb1bb2_le : -b1 * bb2 ≤ |b1| * |b2| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, hbb2_abs])
  have habs_le {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ 1 + s ^ 2 * D) :
      -4 * b1 * bb2 * rb * v * (1 + s ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D) ≤
      4 * |b1| * |b2| * rb * v * (1 + s ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D) :=
    div_le_div_of_nonneg_right
      (by nlinarith only [hb1bb2_le, mul_nonneg (mul_nonneg hrb hv) hs])
      (mul_pos hQp_pos hQm_pos).le
  have hcx2_le : _ ≤ pairAbsCx2 b1 b2 rb vy D :=
    habs_le hvy (one_add_sq_mul_D_nonneg hrb hvx hvy hx2)
  have hce2_le : _ ≤ pairAbsCe2 b1 b2 rb vx D :=
    habs_le hvx (one_add_sq_mul_D_nonneg hrb hvx hvy hx1)
  calc _ = (1 / d11 + 1 / d12 + 1 / d21 + 1 / d22) * (A * B) +
        (-(-bb2 * vy) / (2 * (1 + b1 * rb) * d11) - (-bb2 * vy) / (2 * (1 + b1 * rb) * d12) -
          (bb2 * vy) / (2 * (1 - b1 * rb) * d21) - (bb2 * vy) / (2 * (1 - b1 * rb) * d22)) *
            A ^ 2 +
        (-(-b1 * vx) / (2 * (1 + bb2 * rb) * d11) - (b1 * vx) / (2 * (1 - bb2 * rb) * d12) -
          (-b1 * vx) / (2 * (1 + bb2 * rb) * d21) - (b1 * vx) / (2 * (1 - bb2 * rb) * d22)) *
            B ^ 2 := by ring
    _ ≤ _ := by
      rw [h_cxe_id, h_cx2_id, h_ce2_id, sq_abs ξ, sq_abs η]
      have hAB_def : A * B = |ξ| * |η| := rfl
      rw [hAB_def]
      linarith only [mul_le_mul_of_nonneg_right hcx2_le (sq_nonneg ξ),
        mul_le_mul_of_nonneg_right hce2_le (sq_nonneg η)]

theorem volume_planarRectSet_le_in {b1 b2 rb vx vy : ℝ}
    (hrb : 0 < rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hvxy : vx * vy ≤ 2 * rb ^ 2)
    (hdetM2 : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - 2 * (|b1| * |b2| * vx * vy))
    (ξ η : ℝ) :
    let D := vx * vy - rb ^ 2
    let u1 := |b1|
    let u2 := |b2|
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    let detM2 := (1 - x1) * (1 - x2) - 2 * P
    let k2 := u2 * vy * (1 - x2) / detM2
    let k1 := u1 * vx * (1 - x1) / detM2
    let cxe := pairCxe b1 b2 rb D
    let cxm := pairCxMax u2 vy x1 x2 detM
    let cem := pairCxMax u1 vx x2 x1 detM
    let cAB := pairCAB x1 x2 P detM
    let tail_cx := cxm + max 0 (cAB - cxe) * k2 + cem * k2 ^ 2
    let tail_ce := cem + max 0 (cAB - cxe) * k1 + cxm * k1 ^ 2
    volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
      ENNReal.ofReal (pairAbsCx2 b1 b2 rb vy D * ξ ^ 2 +
        pairAbsCe2 b1 b2 rb vx D * η ^ 2 + cxe * (|ξ| * |η|) +
        (if |η| < k2 * |ξ| then tail_cx * ξ ^ 2 else 0) +
        (if |ξ| < k1 * |η| then tail_ce * η ^ 2 else 0)) := by
  intro D u1 u2 x1 x2 P detM detM2 k2 k1 cxe cxm cem cAB tail_cx tail_ce
  have hP_nn : 0 ≤ P := by positivity
  have hdetM2' : 0 < detM2 := hdetM2
  have hdetM_eq : detM2 + P = detM := by dsimp only [detM, detM2]; ring
  have hdetM : 0 < detM := by linarith only [hdetM2', hP_nn, hdetM_eq]
  have h1mx1 : 0 < 1 - x1 := by linarith only [hx1]
  have h1mx2 : 0 < 1 - x2 := by linarith only [hx2]
  have hk2_nn : 0 ≤ k2 := div_nonneg (by positivity) hdetM2'.le
  have hk1_nn : 0 ≤ k1 := div_nonneg (by positivity) hdetM2'.le
  have hx1_abs : |x1| < 1 := abs_of_nonneg (mul_nonneg (abs_nonneg b1) hrb.le) ▸ hx1
  have hx2_abs : |x2| < 1 := abs_of_nonneg (mul_nonneg (abs_nonneg b2) hrb.le) ▸ hx2
  have hcxm_nn : 0 ≤ cxm := pairCxMax_nonneg (abs_nonneg b2) hvy hx2_abs
  have hcem_nn : 0 ≤ cem := pairCxMax_nonneg (abs_nonneg b1) hvx hx1_abs
  obtain ⟨hQp_pos, hQm_pos⟩ := pairQp_pairQm_pos hrb.le hvx hvy hx1 hdetM
  have hD_ge : 0 ≤ 1 + b2 ^ 2 * D := one_add_sq_mul_D_nonneg hrb.le hvx hvy hx2
  have hD_ge1 : 0 ≤ 1 + b1 ^ 2 * D := one_add_sq_mul_D_nonneg hrb.le hvx hvy hx1
  have hcx2_nn : 0 ≤ pairAbsCx2 b1 b2 rb vy D := by unfold pairAbsCx2; positivity
  have hce2_nn : 0 ≤ pairAbsCe2 b1 b2 rb vx D := by unfold pairAbsCe2; positivity
  by_cases ht1 : |η| < k2 * |ξ|
  · refine (volume_planarRectSet_le_out hrb hvx hvy hx1 hx2 hvxy hdetM ξ η).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    change cxm * ξ ^ 2 + cem * η ^ 2 + cAB * (|ξ| * |η|) ≤ _
    simp only [ht1, ↓reduceIte]
    have htce_nn : 0 ≤ tail_ce := by dsimp [tail_ce]; positivity
    have ht2_nn : 0 ≤ (if |ξ| < k1 * |η| then tail_ce * η ^ 2 else 0) := by
      split_ifs <;> positivity
    have htail := planarRectSet_tail_le cxm cAB cxe hcem_nn hk2_nn ht1
    linarith only [htail, ht2_nn, mul_nonneg hcx2_nn (sq_nonneg ξ),
      mul_nonneg hce2_nn (sq_nonneg η)]
  · by_cases ht2 : |ξ| < k1 * |η|
    · refine (volume_planarRectSet_le_out hrb hvx hvy hx1 hx2 hvxy hdetM ξ η).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      change cxm * ξ ^ 2 + cem * η ^ 2 + cAB * (|ξ| * |η|) ≤ _
      simp only [ht1, ht2, ↓reduceIte, add_zero]
      have htail := planarRectSet_tail_le cem cAB cxe hcxm_nn hk1_nn ht2
      rw [mul_comm |η| |ξ|] at htail
      linarith only [htail, mul_nonneg hcx2_nn (sq_nonneg ξ), mul_nonneg hce2_nn (sq_nonneg η)]
    · simp only [ht1, ht2, ↓reduceIte, add_zero]
      have hBA : k2 * |ξ| ≤ |η| := not_lt.mp ht1
      have hAB : k1 * |η| ≤ |ξ| := not_lt.mp ht2
      obtain ⟨bb2, hbb2_cases, _, hvol_abs⟩ := volume_planarRectSet_abs_xi b1 b2 rb vx vy ξ η
      rw [hvol_abs]; clear hvol_abs
      set A := |ξ|
      set B := |η|
      have hA : 0 ≤ A := abs_nonneg ξ
      have hB : 0 ≤ B := abs_nonneg η
      have habs_bb2 : |bb2| = u2 := by rcases hbb2_cases with rfl | rfl <;> simp [u2]
      have hbb2_sq : bb2 ^ 2 = b2 ^ 2 := by rcases hbb2_cases with rfl | rfl <;> ring
      have hdet_def_uv : (1 - x1) * (1 - x2) - u1 * vx * (u2 * vy) = detM := by
        dsimp only [detM, P]; ring
      have hdet_sum_uv : detM2 + u1 * vx * (u2 * vy) = detM := by
        dsimp only [detM, detM2, P]; ring
      have hdet_le_prod : detM2 ≤ (1 - x1) * (1 - x2) := by
        dsimp only [detM2]; linarith only [hP_nn]
      have hcone_cross {u mx1 mx2 A' B' : ℝ} (hmx1 : 0 < mx1) (hA' : 0 ≤ A')
          (hdet_le : detM2 ≤ mx1 * mx2) (hle : u * mx1 / detM2 * B' ≤ A') :
          u * mx1 * B' ≤ detM2 * A' ∧ u * B' ≤ mx2 * A' := by
        have hk : u * mx1 * B' ≤ detM2 * A' := by
          have hrw : u * mx1 / detM2 * B' = u * mx1 * B' / detM2 := by ring
          exact mul_comm A' detM2 ▸ (div_le_iff₀ hdetM2').mp (hrw ▸ hle)
        have hmul : u * mx1 * B' ≤ mx1 * (mx2 * A') := by
          calc u * mx1 * B' ≤ detM2 * A' := hk
            _ ≤ (mx1 * mx2) * A' := mul_le_mul_of_nonneg_right hdet_le hA'
            _ = mx1 * (mx2 * A') := by ring
        exact ⟨hk, le_of_mul_le_mul_left (by linarith only [hmul,
          show mx1 * (u * B') = u * mx1 * B' by ring]) hmx1⟩
      obtain ⟨hk1_ineq, hu1B_le⟩ :=
        hcone_cross (mx2 := 1 - x2) h1mx1 hA hdet_le_prod (by simpa only [k1] using hAB)
      obtain ⟨hk2_ineq, hu2A_le⟩ :=
        hcone_cross (mx2 := 1 - x1) h1mx2 hB (by linarith only [hdet_le_prod])
          (by simpa only [k2] using hBA)
      have hq (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :
          let m00 := 1 + e1 * b1 * rb
          let m00p := 1 - e1 * b1 * rb
          let m01 := -e2 * b1 * vx
          let m10 := -e1 * bb2 * vy
          let m11 := 1 + e2 * bb2 * rb
          let m11p := 1 - e2 * bb2 * rb
          let dM := m00 * m11 - m01 * m10
          volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤
            ENNReal.ofReal (A * B / dM - m10 * A ^ 2 / (2 * m00 * dM) -
              m01 * B ^ 2 / (2 * m11 * dM)) ∧
          0 ≤ A * B / dM - m10 * A ^ 2 / (2 * m00 * dM) -
            m01 * B ^ 2 / (2 * m11 * dM) := by
        intro m00 m00p m01 m10 m11 m11p _
        have he1a : |e1| = 1 := by rcases he1 with rfl | rfl <;> norm_num
        have he2a : |e2| = 1 := by rcases he2 with rfl | rfl <;> norm_num
        have ha1 : |e1 * b1 * rb| = x1 := by
          simp only [abs_mul, he1a, one_mul, abs_of_pos hrb, x1, u1]
        have ha2 : |e2 * bb2 * rb| = x2 := by
          simp only [abs_mul, he2a, one_mul, habs_bb2, abs_of_pos hrb, x2]
        exact quadrantRectSet_shoelace_le_and_nonneg h1mx1 h1mx2 hdetM hdetM2' hdet_def_uv
          hdet_sum_uv (mul_nonneg (abs_nonneg b1) hvx) (mul_nonneg (abs_nonneg b2) hvy) hA hB
          (by dsimp [m00]; linarith [neg_abs_le (e1 * b1 * rb), ha1])
          (by dsimp [m00p]; linarith [le_abs_self (e1 * b1 * rb), ha1])
          (by dsimp [m11]; linarith [neg_abs_le (e2 * bb2 * rb), ha2])
          (by dsimp [m11p]; linarith [le_abs_self (e2 * bb2 * rb), ha2])
          (by dsimp [m01, u1]; simp only [abs_mul, abs_neg, he2a, one_mul, abs_of_nonneg hvx]; rfl)
          (by dsimp [m10]; simp only [abs_mul, abs_neg, he1a, one_mul, habs_bb2,
            abs_of_nonneg hvy]; rfl)
          (hd_quad_pos hrb.le hvx hvy h1mx1 h1mx2 hdetM he1 he2 habs_bb2)
          hk1_ineq hk2_ineq hu1B_le hu2A_le
      obtain ⟨h1, hn1⟩ := hq 1 1 (Or.inl rfl) (Or.inl rfl)
      obtain ⟨h2, hn2⟩ := hq 1 (-1) (Or.inl rfl) (Or.inr rfl)
      obtain ⟨h3, hn3⟩ := hq (-1) 1 (Or.inr rfl) (Or.inl rfl)
      obtain ⟨h4, hn4⟩ := hq (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      simp only [one_mul, neg_one_mul, neg_neg,
        show ∀ x y : ℝ, 1 + -x * y = 1 - x * y from fun _ _ => by ring,
        show ∀ x y : ℝ, 1 - -x * y = 1 + x * y from fun _ _ => by ring]
        at h1 h2 h3 h4 hn1 hn2 hn3 hn4
      refine (volume_planarRectSet_le_sum_quadrants b1 bb2 rb vx vy A B).trans ?_
      refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_
      rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) hn3) hn4]
      exact ENNReal.ofReal_le_ofReal
        (pair_quadrant_rational_sum_le hrb.le hvx hvy hx1 hx2 hdetM habs_bb2 hbb2_sq)

end Cslib.Circuits.Frontier.Gaussian.PairBound
