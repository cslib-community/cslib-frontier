/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import CslibFrontier.Foundations.Analysis.InnerProductSpace.SquaredDistance
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# A differentiable cutoff around a convex set

[Bentkus, Lemma 2.2, p. 402][Bentkus2004] gives a differentiable cutoff in
Euclidean space with derivative Lipschitz constant at most `8/ε²`. We use the piecewise
quadratic profile of [Raič, Lemma 2.1, pp. 8–9][Raic2019] for the outer cutoff. The argument
here applies in a real Hilbert space and gives the weaker constant `16/ε²`.

The profile decreases quadratically on either side of the half-width. Writing
it as a second difference of squared distances to nested closed neighborhoods
gives a Lipschitz derivative without differentiating at the join by hand.
-/

public section

open Metric Set

namespace Cslib

private noncomputable def profile (ε d : ℝ) : ℝ :=
  if d ≤ ε / 2 then 1 - 2 * d ^ 2 / ε ^ 2 else 2 * max (ε - d) 0 ^ 2 / ε ^ 2

variable {ε : ℝ}

private theorem profile_anti (hε : 0 < ε) :
    AntitoneOn (profile ε) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  have he : 2 * (ε / 2) ^ 2 / ε ^ 2 = 1 / 2 := by field_simp
  unfold profile
  split_ifs with h₁ h₂ h₃
  · exact sub_le_sub_left (by gcongr) _
  · exact (h₂ (hxy.trans h₁)).elim
  · have ha : max (ε - y) 0 ≤ ε / 2 := max_le (by linarith) (by positivity)
    have hb : 2 * x ^ 2 / ε ^ 2 ≤ 2 * (ε / 2) ^ 2 / ε ^ 2 := by gcongr
    have hc : 2 * max (ε - y) 0 ^ 2 / ε ^ 2 ≤ 2 * (ε / 2) ^ 2 / ε ^ 2 := by gcongr
    linarith
  · gcongr

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {x : X}

/-- A quadratic transition from one on the set to zero outside its open
`ε`-neighborhood. Empty sets and nonpositive widths give the zero function. -/
noncomputable def convexCutoff (ε : ℝ) (s : Set X) (x : X) : ℝ :=
  open Classical in
  if 0 < ε ∧ s.Nonempty then profile ε (infDist x s) else 0

theorem convexCutoff_eq (hε : 0 < ε) (hs : s.Nonempty) (x : X) :
    convexCutoff ε s x =
      if infDist x s ≤ ε / 2 then 1 - 2 * infDist x s ^ 2 / ε ^ 2
      else 2 * max (ε - infDist x s) 0 ^ 2 / ε ^ 2 := by
  rw [convexCutoff, ite_eq_left ⟨hε, hs⟩, profile]

theorem convexCutoff_eq_one (hε : 0 < ε) (hx : x ∈ s) : convexCutoff ε s x = 1 := by
  simp [convexCutoff_eq hε ⟨x, hx⟩, infDist_zero_of_mem hx, (half_pos hε).le]

private theorem profile_zero {d : ℝ} (hε : 0 < ε) (hd : ε ≤ d) : profile ε d = 0 := by
  rw [profile, ite_eq_right (by linarith : ¬d ≤ ε / 2), max_eq_right (sub_nonpos.mpr hd)]
  simp

theorem convexCutoff_eq_zero (hx : x ∉ thickening ε s) : convexCutoff ε s x = 0 := by
  unfold convexCutoff
  split
  · next h => exact profile_zero h.1 (not_lt.mp (mt (mem_thickening_iff_infDist_lt h.2).mpr hx))
  · rfl

theorem convexCutoff_mem_Icc (ε : ℝ) (s : Set X) (x : X) : convexCutoff ε s x ∈ Icc 0 1 := by
  unfold convexCutoff
  split
  · next h =>
      have hz : profile ε 0 = 1 := by simp [profile, (half_pos h.1).le]
      refine ⟨?_, (profile_anti h.1 (le_refl 0) infDist_nonneg infDist_nonneg).trans_eq hz⟩
      rcases le_total ε (infDist x s) with he | he
      · exact (profile_zero h.1 he).ge
      · exact (profile_zero h.1 le_rfl).ge.trans
          (profile_anti h.1 infDist_nonneg h.1.le he)
  · exact ⟨le_rfl, zero_le_one⟩

private theorem profile_step {x y : ℝ} (hε : 0 < ε) (hxy : x ≤ y) :
    profile ε x ≤ profile ε y + 2 / ε * (y - x) := by
  have low {u v : ℝ} (huv : u ≤ v) (hv : v ≤ ε / 2) :
      1 - 2 * u ^ 2 / ε ^ 2 ≤ 1 - 2 * v ^ 2 / ε ^ 2 + 2 / ε * (v - u) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ ε - (u + v) by linarith)]
  have high {u v : ℝ} (hu : ε / 2 ≤ u) (huv : u ≤ v) :
      2 * max (ε - u) 0 ^ 2 / ε ^ 2 ≤
        2 * max (ε - v) 0 ^ 2 / ε ^ 2 + 2 / ε * (v - u) := by
    let a := max (ε - u) 0
    let b := max (ε - v) 0
    have ha : a ≤ ε / 2 := max_le (by linarith) (by positivity)
    have hb : b ≤ a := max_le_max (by linarith) le_rfl
    have hc : a - b ≤ v - u := by
      have h₁ : ε - v ≤ b := le_max_left _ _
      have h₂ : 0 ≤ b := le_max_right _ _
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    have hq := mul_le_mul_of_nonneg_right hc hε.le
    change 2 * a ^ 2 / ε ^ 2 ≤ 2 * b ^ 2 / ε ^ 2 + 2 / ε * (v - u)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ ε - (a + b) by linarith)]
  unfold profile
  split_ifs with h₁ h₂ h₃
  · exact low hxy h₂
  · have he : 1 - 2 * (ε / 2) ^ 2 / ε ^ 2 = 2 * max (ε - ε / 2) 0 ^ 2 / ε ^ 2 := by
      rw [max_eq_left (by linarith : 0 ≤ ε - ε / 2)]
      field_simp
      ring
    linarith [low h₁ le_rfl, high le_rfl (not_le.mp h₂).le]
  · exact (h₁ (hxy.trans h₃)).elim
  · exact high (not_le.mp h₁).le hxy

/-- The transition has slope at most `2 / ε`, even for a nonconvex set. -/
theorem lipschitzWith_convexCutoff (ε : ℝ) (s : Set X) :
    LipschitzWith (Real.toNNReal (2 / ε)) (convexCutoff ε s) := by
  rw [LipschitzWith.iff_le_add_mul]
  intro x y
  by_cases h : 0 < ε ∧ s.Nonempty
  · simp only [convexCutoff, ite_eq_left h, Real.coe_toNNReal _ (div_nonneg zero_le_two h.1.le)]
    rcases le_total (infDist x s) (infDist y s) with hxy | hxy
    · have ht := (lipschitz_infDist_pt s).le_add_mul y x
      rw [NNReal.coe_one, one_mul, dist_comm] at ht
      exact (profile_step h.1 hxy).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith)
          (div_nonneg zero_le_two h.1.le)) _)
    · exact (profile_anti h.1 infDist_nonneg infDist_nonneg hxy).trans
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_two h.1.le) dist_nonneg))
  · simp only [convexCutoff, ite_eq_right h, zero_add]
    positivity

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- All upper level sets of the cutoff of a convex set are convex. -/
theorem convex_superlevel_convexCutoff (hK : Convex ℝ K) (ε a : ℝ) :
    Convex ℝ {x | a ≤ convexCutoff ε K x} := by
  by_cases h : 0 < ε ∧ K.Nonempty
  · intro x hx y hy b c hb hc hbc
    simp only [mem_ofPred_eq, convexCutoff, ite_eq_left h] at hx hy ⊢
    let t := max (infDist x K) (infDist y K)
    have ht : a ≤ profile ε t := by
      rcases max_choice (infDist x K) (infDist y K) with hxy | hxy
      · exact (show t = _ from hxy).symm ▸ hx
      · exact (show t = _ from hxy).symm ▸ hy
    apply ht.trans
    apply profile_anti h.1 infDist_nonneg (le_max_of_le_left infDist_nonneg)
    by_contra! hlt
    obtain ⟨u, hu, hu'⟩ := exists_between hlt
    have hx' := (mem_thickening_iff_infDist_lt h.2).mpr ((le_max_left _ _).trans_lt hu)
    have hy' := (mem_thickening_iff_infDist_lt h.2).mpr ((le_max_right _ _).trans_lt hu)
    exact hu'.not_ge ((mem_thickening_iff_infDist_lt h.2).mp
      (hK.thickening u hx' hy' hb hc hbc)).le
  · simp only [convexCutoff, ite_eq_right h]
    exact fun _ hx _ _ _ _ _ _ _ => hx

theorem infDist_cthickening_eq_max (x : E) (K : Set E) (hε : 0 ≤ ε) :
    infDist x (cthickening ε K) = max (infDist x K - ε) 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [max_eq_right (neg_nonpos.mpr hε)]
  have hn := hK.mono (self_subset_cthickening (δ := ε) K)
  apply eq_of_forall_gt_iff
  intro t
  rcases le_or_gt t 0 with ht | ht
  · exact iff_of_false (not_lt.mpr (ht.trans infDist_nonneg))
      (not_lt.mpr (ht.trans (le_max_right _ _)))
  rw [← mem_thickening_iff_infDist_lt hn, thickening_cthickening ht hε,
    mem_thickening_iff_infDist_lt hK, max_lt_iff, and_iff_left ht, sub_lt_iff_lt_add]

private theorem profile_eq_diff {d : ℝ} (hε : 0 < ε) :
    profile ε d = 1 - (2 / ε ^ 2) * (d ^ 2 -
      (max (d - ε / 2) 0 ^ 2 + max (d - ε / 2) 0 ^ 2) + max (d - ε) 0 ^ 2) := by
  unfold profile
  split
  · next h =>
      rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (by linarith : d - ε ≤ 0)]
      ring
  · next h =>
      rw [max_eq_left (by linarith : 0 ≤ d - ε / 2)]
      rcases le_total d ε with he | he
      · rw [max_eq_right (sub_nonpos.mpr he), max_eq_left (sub_nonneg.mpr he)]
        field_simp
        ring
      · rw [max_eq_left (sub_nonneg.mpr he), max_eq_right (sub_nonpos.mpr he)]
        field_simp
        ring

end Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E}

private theorem cutoff_deriv (hK : Convex ℝ K) (ε : ℝ) :
    Differentiable ℝ (convexCutoff ε K) ∧
      LipschitzWith (Real.toNNReal (16 / ε ^ 2)) (fderiv ℝ (convexCutoff ε K)) := by
  by_cases h : 0 < ε ∧ K.Nonempty
  · let q (s : Set E) := fun y => infDist y s ^ 2
    let A := cthickening (ε / 2) K
    let B := cthickening ε K
    have hA := hK.cthickening (ε / 2)
    have hB := hK.cthickening ε
    have hd (x : E) := (differentiable_infDist_sq hK x).hasFDerivAt
    have ha (x : E) := (differentiable_infDist_sq hA x).hasFDerivAt
    have hb (x : E) := (differentiable_infDist_sq hB x).hasFDerivAt
    let L (x : E) := fderiv ℝ (q K) x - (fderiv ℝ (q A) x + fderiv ℝ (q A) x) +
      fderiv ℝ (q B) x
    have he : convexCutoff ε K = fun x =>
        1 - (2 / ε ^ 2) • (q K x - (q A x + q A x) + q B x) := by
      ext x
      simp only [convexCutoff, ite_eq_left h, q, A, B, smul_eq_mul,
        infDist_cthickening_eq_max x K h.1.le,
        infDist_cthickening_eq_max x K (half_pos h.1).le, profile_eq_diff h.1]
    have hf (x : E) : HasFDerivAt (convexCutoff ε K) (-((2 / ε ^ 2) • L x)) x := by
      rw [he]
      exact ((((hd x).sub ((ha x).add (ha x))).add (hb x)).const_smul (2 / ε ^ 2)).const_sub 1
    refine ⟨fun x => (hf x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have la := lipschitzWith_fderiv_infDist_sq hA
    have hl := ((lipschitzWith_fderiv_infDist_sq hK).sub (la.add la)).add
      (lipschitzWith_fderiv_infDist_sq hB)
    have ht : dist (L x) (L y) ≤ 8 * dist x y := by
      simpa only [L, q, A, B, NNReal.coe_add, NNReal.coe_ofNat,
        show (2 : ℝ) + (2 + 2) + 2 = 8 by norm_num] using hl.dist_le_mul x y
    rw [(hf x).fderiv, (hf y).fderiv, dist_neg_neg, dist_eq_norm, ← smul_sub,
      norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 / ε ^ 2)).trans_eq (by ring)
  · have he : convexCutoff ε K = fun _ => 0 := by ext; simp [convexCutoff, h]
    rw [he]
    exact ⟨differentiable_const _, by simpa using
      (LipschitzWith.const (0 : E →L[ℝ] ℝ) (X := E)).weaken (by exact bot_le)⟩

/-- For a convex set the cutoff is Fréchet differentiable everywhere. -/
theorem differentiable_convexCutoff (hK : Convex ℝ K) (ε : ℝ) :
    Differentiable ℝ (convexCutoff ε K) :=
  (cutoff_deriv hK ε).1

/-- A dimension-independent Lipschitz bound on the derivative of the cutoff. -/
theorem lipschitzWith_fderiv_convexCutoff (hK : Convex ℝ K) (ε : ℝ) :
    LipschitzWith (Real.toNNReal (16 / ε ^ 2)) (fderiv ℝ (convexCutoff ε K)) :=
  (cutoff_deriv hK ε).2

end Cslib
