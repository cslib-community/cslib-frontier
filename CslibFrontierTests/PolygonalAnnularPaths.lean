/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Geometry.Polygonal.AnnularPaths
import CslibFrontier.Foundations.Geometry.Polygonal.AnnularSpokes
import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
import CslibFrontier.Foundations.Geometry.Polygonal.LineEnds
import CslibFrontier.Foundations.Geometry.Polygonal.SlopeDetour
import CslibFrontier.Foundations.Geometry.Polygonal.Trisection
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-! Continuous annular paths for exchanged antipodes and polygonal spokes for a cyclic shift. -/


namespace CslibFrontierTests.PolygonalAnnularPaths

open Cslib.Polygonal

private noncomputable def ports (r : ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then (r : ℂ) else ((-r : ℝ) : ℂ)

private theorem norm_ports {r : ℝ} (hr : 0 ≤ r) (i : Fin 2) :
    ‖ports r i‖ = r := by
  by_cases h : i = 0 <;> simp [ports, h, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem port_angles_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (fun i => ((ports r i).arg : Real.Angle)) := by
  have hpos := Complex.arg_ofReal_of_nonneg hr.le
  have hneg : (-(r : ℂ)).arg = Real.pi := by
    rw [← Complex.ofReal_neg]
    exact Complex.arg_ofReal_of_neg (neg_neg_of_pos hr)
  intro i j hij
  have heq := Complex.arg_coe_angle_eq_iff.mp hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (Real.pi_ne_zero (by simpa [ports, hpos, hneg] using heq.symm)).elim
  · simp [ports, hpos, hneg] at heq
  · rfl

private theorem two_port_order (dir : Fin 2 → Real.Angle) :
    ∀ i j, i ≠ Fin.last 1 → j ≠ Fin.last 1 → i ≠ j →
      (sbtw (dir (Fin.last 1)) (dir i) (dir j) ↔ j.val < i.val) := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j <;> contradiction

/-- The two exchanged antipodal pairs have disjoint continuous paths. -/
theorem antipodal_paths :
    ∃ γ : Fin 2 → ℝ → ℂ,
      (∀ i, Continuous (γ i)) ∧ γ 0 0 = 1 ∧ γ 1 0 = -1 ∧ γ 0 1 = -2 ∧ γ 1 1 = 2 ∧
      (∀ i t, t ∈ Set.Icc 0 1 → ‖γ i t‖ = AffineMap.lineMap (1 : ℝ) 2 t) ∧
      ∀ s t, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → γ 0 s ≠ γ 1 t := by
  let p := ports 1
  let q := ports 2 ∘ Fin.rev
  have hp (i : Fin 2) : ‖p i - 0‖ = 1 := by
    rw [sub_zero]
    exact norm_ports zero_le_one i
  have hq (i : Fin 2) : ‖q i - 0‖ = 2 := by
    rw [sub_zero]
    exact norm_ports (by norm_num) i.rev
  have hp' : Function.Injective (fun i => ((p i - 0).arg : Real.Angle)) := by
    simpa only [p, sub_zero] using (port_angles_injective (r := 1) zero_lt_one)
  have hq' : Function.Injective (fun i => ((q i - 0).arg : Real.Angle)) := by
    intro i j h
    apply Fin.rev_involutive.injective
    apply port_angles_injective (r := 2) (by norm_num)
    simpa only [q, Function.comp_apply, sub_zero] using h
  obtain ⟨γ, hcont, _, hstart, hfinish, hnorm, hinj⟩ := exists_annular_paths 1 0 (r := 1) (R := 2)
    zero_lt_one (by norm_num) p q hp hq hp' hq' (two_port_order _) (two_port_order _)
  refine ⟨γ, hcont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p, ports] using hstart 0
  · simpa [p, ports] using hstart 1
  · simpa [q, ports, Fin.rev] using hfinish 0
  · simpa [q, ports, Fin.rev] using hfinish 1
  · simpa only [sub_zero] using hnorm
  · intro s t hs ht heq
    have h : ((0 : Fin 2), s) = (1, t) := hinj hs ht heq
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)

private noncomputable def threeAngles (shift : Bool) (i : Fin 3) : ℝ :=
  if i = 0 then (if shift then 0 else Real.pi / 2)
  else if i = 1 then (if shift then -(Real.pi / 2) else 0)
  else if shift then Real.pi / 2 else -(Real.pi / 2)

private theorem threeAngles_mem (shift : Bool) (i : Fin 3) :
    threeAngles shift i ∈ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) := by
  cases shift <;> fin_cases i <;> constructor <;> norm_num [threeAngles] <;>
    linarith [Real.pi_pos]

private theorem threeAngles_injective (shift : Bool) :
    Function.Injective (fun i => (threeAngles shift i : Real.Angle)) := by
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro i j heq
  have he := AddCircle.injOn_coe_Ico (2 * Real.pi) (-Real.pi)
    (Set.Ioo_subset_Ico_self (threeAngles_mem shift i))
    (Set.Ioo_subset_Ico_self (threeAngles_mem shift j)) heq
  cases shift <;> fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | norm_num [threeAngles] at he
      done
    | norm_num [threeAngles] at he
      linarith [Real.pi_pos]

private theorem threeAngles_order (shift : Bool) :
    ∀ i j, i ≠ Fin.last 2 → j ≠ Fin.last 2 → i ≠ j →
      (sbtw (threeAngles shift (Fin.last 2) : Real.Angle) (threeAngles shift i : Real.Angle)
        (threeAngles shift j : Real.Angle) ↔ j.val < i.val) := by
  have hlo : -(Real.pi / 2) < 0 := neg_neg_of_pos (half_pos Real.pi_pos)
  have hhi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hbase : sbtw ((-(Real.pi / 2) : ℝ) : Real.Angle) (0 : ℝ) (Real.pi / 2 : ℝ) := by
    have hm := threeAngles_mem false
    have ha : -(Real.pi / 2) ∈ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa [threeAngles] using hm 2
    have hb : (0 : ℝ) ∈ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa [threeAngles] using hm 1
    have hc : Real.pi / 2 ∈ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa [threeAngles] using hm 0
    exact (sbtw_angle_iff_cyclic_lt ha hb hc hlo.ne hhi.ne (hlo.trans hhi).ne).mpr
      (Or.inl ⟨hlo, hhi⟩)
  have hclock : sbtw (threeAngles shift (Fin.last 2) : Real.Angle)
      (threeAngles shift 1 : Real.Angle) (threeAngles shift 0 : Real.Angle) := by
    cases shift
    · simpa [threeAngles, Fin.last] using hbase
    · simpa [threeAngles, Fin.last] using hbase.cyclic_right
  intro i j hi hj hij
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact iff_of_false hclock.cyclic_left.not_sbtw (by decide)
  · exact iff_of_true hclock (by decide)

private noncomputable def threePorts (r : ℝ) (shift : Bool) (i : Fin 3) : ℂ :=
  (r : ℂ) * ((threeAngles shift i : Real.Angle).toCircle : ℂ)

private theorem threePorts_norm {r : ℝ} (hr : 0 < r) (shift : Bool) (i : Fin 3) :
    ‖threePorts r shift i - 0‖ = r := by
  simp [threePorts, Complex.norm_real, Real.norm_of_nonneg hr.le]

private theorem threePorts_angle {r : ℝ} (hr : 0 < r) (shift : Bool) (i : Fin 3) :
    ((threePorts r shift i - 0).arg : Real.Angle) = threeAngles shift i := by
  rw [sub_zero, threePorts, Complex.arg_ofReal_mul hr _, Real.Angle.arg_toCircle]

-- The inner rays and the shifted outer ports form one embedded three-spoke fan.
example : ∃ T : Fin 3 → Route,
    (∀ i, (T i).start = 0 ∧ (T i).finish = threePorts 2 true i ∧
      (T i).germ false = threePorts 1 false i ∧ (T i).IsSimple ∧
      (T i).support \ Metric.ball 0 2 = {threePorts 2 true i}) ∧
    Pairwise (fun i j => (T i).support ∩ (T j).support = {0}) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  simpa only [sub_zero] using exists_annular_spokes 2 0
    zero_lt_one (by norm_num) (threePorts 1 false) (threePorts 2 true)
    (threePorts_norm zero_lt_one false) (threePorts_norm htwo true)
    (by simpa only [threePorts_angle zero_lt_one] using threeAngles_injective false)
    (by simpa only [threePorts_angle htwo] using threeAngles_injective true)
    (by simpa only [threePorts_angle zero_lt_one] using threeAngles_order false)
    (by simpa only [threePorts_angle htwo] using threeAngles_order true)

-- Reversing three annular ports forces two of the paths to meet.
example (p : ∀ i : Fin 3, Path (threePorts 1 false i.rev) (threePorts 2 false i))
    (hp : ∀ i (t : unitInterval), t ≠ 0 → t ≠ 1 → ‖p i t‖ ∈ Set.Ioo (1 : ℝ) 2) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ s t : unitInterval, p i s = p j t := by
  by_contra! hdisj
  have hangle {r : ℝ} (hr : 0 < r) (i : Fin 3) :
      ((threePorts r false i).arg : Real.Angle) = threeAngles false i := by
    simpa only [sub_zero] using threePorts_angle hr false i
  have hbase : sbtw (threeAngles false 2 : Real.Angle) (threeAngles false 1 : Real.Angle)
      (threeAngles false 0 : Real.Angle) :=
    (threeAngles_order false 1 0 (by decide) (by decide) (by decide)).mpr (by decide)
  have hstart : sbtw ((threePorts 1 false (0 : Fin 3).rev).arg : Real.Angle)
      ((threePorts 1 false (1 : Fin 3).rev).arg : Real.Angle)
      ((threePorts 1 false (2 : Fin 3).rev).arg : Real.Angle) := by
    change sbtw ((threePorts 1 false 2).arg : Real.Angle)
      ((threePorts 1 false 1).arg : Real.Angle) ((threePorts 1 false 0).arg : Real.Angle)
    simpa only [hangle zero_lt_one] using hbase
  have htwo : (0 : ℝ) < 2 := by norm_num
  have he := (sbtw_arg_ends_iff_of_disjoint_annular_paths p zero_lt_one (by norm_num)
    (fun i => by simpa only [sub_zero] using threePorts_norm zero_lt_one false i.rev)
    (fun i => by simpa only [sub_zero] using threePorts_norm htwo false i)
    hp hdisj).mp hstart
  exact hbase.not_sbtw (by simpa only [hangle htwo] using he)

private noncomputable def returningRadius (t : ℝ) : ℝ := t * ((t - 1 / 2) ^ 2 + 1 / 100)

private theorem returningRadius_pos {t : ℝ} (ht : 0 < t) : 0 < returningRadius t :=
  mul_pos ht (add_pos_of_nonneg_of_pos (sq_nonneg _) (by norm_num))

private noncomputable def returningPath (i : Fin 3) :
    Path 0 (threePorts (returningRadius 1) false i.rev) :=
  Path.ofLine (f := fun t => threePorts (returningRadius t) false i.rev)
    ((by unfold threePorts returningRadius; fun_prop :
      Continuous (fun t => threePorts (returningRadius t) false i.rev))).continuousOn
    (by simp [threePorts, returningRadius]) rfl

private theorem returningPath_norm (i : Fin 3) (t : unitInterval) :
    ‖returningPath i t‖ = returningRadius t := by
  change ‖threePorts (returningRadius t) false i.rev‖ = _
  have hρ : 0 ≤ returningRadius t :=
    mul_nonneg t.property.1 (by positivity)
  simp [threePorts, Complex.norm_real, Real.norm_of_nonneg hρ]

-- All three paths turn inward across the reference circle before their endpoints.
-- Their inner last contacts nevertheless exist and retain the cyclic order.
example :
    (∀ i, 1 / 100 < ‖returningPath i ⟨1 / 4, by constructor <;> norm_num⟩‖ ∧
      ‖returningPath i ⟨1 / 2, by constructor <;> norm_num⟩‖ < 1 / 100) ∧
    ∃ δ > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 δ, ∃ t : Fin 3 → unitInterval,
      (∀ i, ‖returningPath i (t i)‖ = ρ) ∧
      (∀ i (u : unitInterval), t i < u → ρ < ‖returningPath i u‖) ∧
      sbtw ((returningPath 0 (t 0)).arg : Real.Angle)
        ((returningPath 1 (t 1)).arg : Real.Angle) ((returningPath 2 (t 2)).arg : Real.Angle) := by
  constructor
  · intro i
    norm_num [returningPath_norm, returningRadius]
  have htpos {t : unitInterval} (ht : t ≠ 0) : 0 < (t : ℝ) :=
    t.property.1.lt_of_ne (fun he => ht (Subtype.ext he.symm))
  have hangle (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) :
      ((returningPath i t).arg : Real.Angle) = threeAngles false i.rev := by
    change ((threePorts (returningRadius t) false i.rev).arg : Real.Angle) = _
    simpa only [sub_zero] using
      threePorts_angle (returningRadius_pos (htpos ht)) false i.rev
  have hnz (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) : returningPath i t ≠ 0 :=
    norm_pos_iff.mp ((returningPath_norm i t).symm ▸ returningRadius_pos (htpos ht))
  have hdisj (i j : Fin 3) (hij : i ≠ j) (s t : unitInterval) (hs : s ≠ 0) (ht : t ≠ 0)
      (he : returningPath i s = returningPath j t) : False := by
    have heq := congrArg (fun z : ℂ => (z.arg : Real.Angle)) he
    rw [hangle i s hs, hangle j t ht] at heq
    exact hij (Fin.rev_involutive.injective (threeAngles_injective false heq))
  have hR : (0 : ℝ) < 1 / 100 := by norm_num
  have hfar (i : Fin 3) : 1 / 100 < ‖threePorts (returningRadius 1) false i.rev‖ := by
    rw [← (returningPath i).target, returningPath_norm]
    norm_num [returningRadius]
  obtain ⟨δ, v, hδ, houter, horder⟩ :=
    exists_stable_sbtw_last_contacts returningPath hR hfar hnz hdisj
  refine ⟨min δ (1 / 100), lt_min hδ hR, fun ρ hρ => ?_⟩
  have hlast (i : Fin 3) : ∃ u : unitInterval, ‖returningPath i u‖ = ρ ∧
      ∀ w : unitInterval, u < w → ρ < ‖returningPath i w‖ := by
    let f (t : ℝ) := ‖(returningPath i).extend t‖
    have hf : Continuous f := (returningPath i).continuous_extend.norm
    have h₀ : f 0 ≤ ρ := by simpa [f] using hρ.1.le
    have h₁ : ρ < f 1 := by
      rw [show f 1 = ‖threePorts (returningRadius 1) false i.rev‖ from by simp [f]]
      exact (hρ.2.trans_le (min_le_right _ _)).trans (hfar i)
    obtain ⟨u, hu, he, hpost⟩ := hf.exists_last_level_before zero_le_one h₀ h₁
    let w : unitInterval := ⟨u, hu.1, hu.2.le⟩
    change ‖(returningPath i).extend (w : ℝ)‖ = ρ at he
    rw [Path.extend_apply _ w.property] at he
    refine ⟨w, he, fun s hs => ?_⟩
    simpa only [f, Path.extend_apply _ s.property] using hpost (s : ℝ) ⟨hs, s.property.2⟩
  choose t hhit htail using hlast
  refine ⟨t, hhit, htail, (horder hρ.1 (hρ.2.trans_le (min_le_left _ _)) t hhit htail).mpr ?_⟩
  have hv₀ (i : Fin 3) : v i ≠ 0 := by
    intro he
    exact hR.ne (by simpa only [he, Path.source, norm_zero] using houter i)
  rw [hangle 0 _ (hv₀ 0), hangle 1 _ (hv₀ 1), hangle 2 _ (hv₀ 2)]
  exact (threeAngles_order false 1 0 (by decide) (by decide) (by decide)).mpr (by decide)

end CslibFrontierTests.PolygonalAnnularPaths

/-!
Ordinary clients evaluate a rational quadruple with protected slope zero. Two different
contacts have the same abscissa but distinct heights. The named `protected_quadruple` client
uses the constructive theorem to obtain an actual pair contact outside a third route.
Empty/singleton families and equal-slope rejection exercise its exact input contract.
-/


namespace Cslib.Tests.PolygonalSlopeDetour

open Cslib.Polygonal Cslib.Polygonal.Route

private noncomputable def quadruple (i : Fin 4) : Route :=
  if i = 0 then line ⟨-1, 0⟩ ⟨1, 0⟩
  else slopeDetour 1 (i.val : ℝ) (((i.val : ℝ) ^ 2 + 13 * i.val) / 1000)

-- The protected route is the original one-segment object, including its segment count.
example : quadruple 0 = line ⟨-1, 0⟩ ⟨1, 0⟩ ∧ (quadruple 0).segments = 1 := by
  exact ⟨rfl, rfl⟩

-- Pair03 crosses the protected line in actual open parameters of each first segment.
example :
    (quadruple 0).eval 0 (125 / 254) = (⟨-2 / 127, 0⟩ : ℂ) := by
  change (line (⟨-1, 0⟩ : ℂ) ⟨1, 0⟩).eval 0 (125 / 254) = _
  rw [eval_line]
  norm_num [AffineMap.lineMap_apply_module, Complex.ext_iff,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]

example : (quadruple 3).eval 0 (125 / 127) = (⟨-2 / 127, 0⟩ : ℂ) := by
  change (slopeDetour 1 3 (((3 : ℝ) ^ 2 + 13 * 3) / 1000)).eval 0 (125 / 127) = _
  rw [eval_slopeDetour]
  norm_num [AffineMap.lineMap_apply_module, Complex.ext_iff,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]

-- Pair12 has exactly the same abscissa, but a different height.
example :
    (quadruple 1).eval 0 (125 / 127) = (⟨-2 / 127, -1 / 508⟩ : ℂ) := by
  change (slopeDetour 1 ((1 : Fin 4).val : ℝ)
    ((((1 : Fin 4).val : ℝ) ^ 2 + 13 * ((1 : Fin 4).val : ℝ)) / 1000)).eval
      0 (125 / 127) = _
  rw [eval_slopeDetour]
  norm_num [AffineMap.lineMap_apply_module, Complex.ext_iff,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]

example : (quadruple 2).eval 0 (125 / 127) = (⟨-2 / 127, -1 / 508⟩ : ℂ) := by
  change (slopeDetour 1 2 (((2 : ℝ) ^ 2 + 13 * 2) / 1000)).eval 0 (125 / 127) = _
  rw [eval_slopeDetour]
  norm_num [AffineMap.lineMap_apply_module, Complex.ext_iff,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]

example :
    (⟨-2 / 127, 0⟩ : ℂ).re = (⟨-2 / 127, -1 / 508⟩ : ℂ).re ∧
    (⟨-2 / 127, 0⟩ : ℂ) ≠ ⟨-2 / 127, -1 / 508⟩ := by
  norm_num [Complex.ext_iff]

-- These affine parameters are interior; the contacts are not at the middle knots.
example : (125 / 254 : ℝ) ∈ Set.Ioo 0 1 ∧ (125 / 127 : ℝ) ∈ Set.Ioo 0 1 := by
  norm_num

-- The literal protected first vector is twice the width-one zero-height vector.
example : (quadruple 0).germ false = (⟨2, 0⟩ : ℂ) ∧
    (quadruple 3).germ false = (⟨1, 381 / 125⟩ : ℂ) := by
  norm_num [quadruple, slopeDetour, germ_append, germ_line, Complex.ext_iff]

open Classical in
/-- A protected quadruple supplied by the theorem has an actual pair03 contact outside
route1, witnessing the nonvacuous no-triple conclusion through ordinary imports. -/
theorem protected_quadruple :
    ∃ (d : Fin 4 → ℝ) (z : ℂ),
      let R : Fin 4 → Route := fun i =>
        if (some (0 : Fin 4)) = some i then
          line ⟨-1, -1 * (i.val : ℝ)⟩ ⟨1, 1 * (i.val : ℝ)⟩
        else slopeDetour 1 (i.val : ℝ) (d i)
      d 0 = 0 ∧ R 0 = line ⟨-1, 0⟩ ⟨1, 0⟩ ∧
        z ∈ (R 0).support ∧ z ∈ (R 3).support ∧ z ∉ (R 1).support ∧
        ∃ u v : ℝ, u ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
          (R 0).eval 0 u = z ∧ (R 3).eval 0 v = z := by
  classical
  have hinj : Function.Injective (fun i : Fin 4 => (i.val : ℝ)) := by
    intro i j h
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact Fin.ext (by exact_mod_cast h)
  obtain ⟨d, h⟩ := exists_slopeDetour_separation (fun i : Fin 4 => (i.val : ℝ)) hinj
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (some 0)
  dsimp only at h
  obtain ⟨z, hz, _⟩ := h.2.2.1 0 3 (by decide)
  have hf := h.2.1 0 rfl
  have hout := h.2.2.2.2.2 0 3 1 (by decide) (by decide) (by decide) z hz.1 hz.2
  obtain ⟨_, _, u, v, hu, hv, hue, hve⟩ := h.2.2.2.1 0 3 (by decide) z hz.1 hz.2
  let ev : Route → ℝ → ℂ := fun p t => p.eval 0 t
  refine ⟨d, z, hf.1, ?_, ?_, ?_, ?_, u, v, hu, hv, ?_, ?_⟩
  · simp
  · simpa using hz.1
  · simpa using hz.2
  · simpa using hout
  · change ev _ u = z at hue ⊢
    simpa only [ite_eq_left rfl] using hue
  · change ev _ v = z at hve ⊢
    simpa only [ite_eq_right (by decide : (some (0 : Fin 4)) ≠ some 3)] using hve

-- Empty input needs neither an index nor a protected member.
example : ∃ d : Fin 0 → ℝ, ∀ i, (slopeDetour 1 (i.val : ℝ) (d i)).IsSimple := by
  have hinj : Function.Injective (fun i : Fin 0 => (i.val : ℝ)) := by
    intro i
    exact Fin.elim0 i
  obtain ⟨d, _h⟩ := exists_slopeDetour_separation (fun i : Fin 0 => (i.val : ℝ)) hinj
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) none
  refine ⟨d, ?_⟩
  intro i
  exact Fin.elim0 i

-- The protected singleton has zero chosen height and retains a literal simple line.
example : ∃ d : Fin 1 → ℝ, d 0 = 0 ∧ (line (⟨-2, -10⟩ : ℂ) ⟨2, 10⟩).IsSimple := by
  have hinj : Function.Injective (fun _ : Fin 1 => (5 : ℝ)) := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨d, h⟩ := exists_slopeDetour_separation (fun _ : Fin 1 => (5 : ℝ)) hinj
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 100) (some 0)
  refine ⟨d, (h.2.1 0 rfl).1, ?_⟩
  convert (h.1 0).2.2.1 using 1; norm_num

-- Two equal slopes fail the actual injectivity premise, even when all other data are valid.
example : ¬Function.Injective (fun _ : Fin 2 => (0 : ℝ)) := by
  intro h
  have h01 : (0 : Fin 2) = 1 := h rfl
  exact (by decide : (0 : Fin 2) ≠ 1) h01

end Cslib.Tests.PolygonalSlopeDetour

/-! # Two cuts within one segment -/


namespace CslibFrontierTests.PolygonalTrisection

open Cslib.Polygonal

private def p : Route := Route.line 0 3

/-- Two cuts in the same original segment give distinct new ends. -/
theorem one_segment_cut_points :
    ((Route.line 0 3).trisect (1 / 3) (1 / 3) 1).start = 1 ∧
      ((Route.line 0 3).trisect (1 / 3) (1 / 3) 1).finish = 2 := by
  change (p.trisect (1 / 3) (1 / 3) 1).endpoint false = 1 ∧
    (p.trisect (1 / 3) (1 / 3) 1).endpoint true = 2
  rw [Route.endpoint_trisect, Route.endpoint_trisect]
  change (Route.line 0 3).eval 0 (1 / 3) = 1 ∧
    (Route.line 0 3).eval 0 (1 - 1 / 3) = 2
  rw [Route.eval_line, Route.eval_line]
  norm_num [AffineMap.lineMap_apply_module', Complex.real_smul]

example : (∀ k : Fin 3, (p.trisect (1 / 3) (1 / 3) k).IsSimple) ∧
    (⋃ k : Fin 3, (p.trisect (1 / 3) (1 / 3) k).support) = p.support := by
  have hp : p.IsSimple := Route.isSimple_line (by norm_num)
  exact ⟨hp.trisect (by norm_num) (by norm_num) (by norm_num),
    p.support_trisect (by norm_num) (by norm_num) (by norm_num)⟩

-- The local time of the first cut can exceed that of the last cut on a later segment.
-- The shared node at 8 represents one chain position under both segment labels.
example : ∃ q : Route, q.start = 7 ∧ q.finish = 9 ∧ (8 : ℂ) ∈ q.support ∧
    ∃ k l : Fin q.segments, k ≠ l ∧ q.eval k 1 = 8 ∧ q.eval l 0 = 8 ∧
      q.position k 1 = q.position l 0 := by
  let r : Route := ⟨2, ![0, 4, 8, 12]⟩
  have hne : (1 : Fin r.segments) ≠ 2 := by decide
  obtain ⟨q, e, hstart, hfinish, hseg, hpositions⟩ := r.exists_subroute_between 1 2 (by decide)
    (s := 3 / 4) (t := 1 / 4) (by norm_num [Set.mem_Ico]) (by norm_num [Set.mem_Ioc])
    (fun h => (hne h).elim)
  refine ⟨q, hstart.trans ?_, hfinish.trans ?_, ?_⟩
  · change AffineMap.lineMap (4 : ℂ) 8 (3 / 4) = 7
    norm_num [AffineMap.lineMap_apply_module', Complex.real_smul]
  · change AffineMap.lineMap (8 : ℂ) 12 (1 / 4) = 9
    norm_num [AffineMap.lineMap_apply_module', Complex.real_smul]
  · let i : Set.Icc (1 : Fin r.segments) 2 := ⟨1, ⟨by decide, by decide⟩⟩
    let j : Set.Icc (1 : Fin r.segments) 2 := ⟨2, ⟨by decide, by decide⟩⟩
    let k := e.symm i
    let l := e.symm j
    have hk : (e k).val = (1 : Fin r.segments) := congrArg Subtype.val (e.apply_symm_apply i)
    have hl : (e l).val = (2 : Fin r.segments) := congrArg Subtype.val (e.apply_symm_apply j)
    have hkl : k ≠ l := fun h => hne (hk.symm.trans (h.symm ▸ hl))
    obtain ⟨_, _, _, heval⟩ := hseg k
    have hend : q.eval k 1 = 8 := by
      have he := heval 1
      simp only [AffineMap.lineMap_apply_one, hk, ite_eq_right hne] at he
      refine he.trans ?_
      change AffineMap.lineMap (4 : ℂ) 8 (1 : ℝ) = 8
      exact AffineMap.lineMap_apply_one _ _
    obtain ⟨_, _, _, heval⟩ := hseg l
    have hbegin : q.eval l 0 = 8 := by
      have he := heval 0
      simp only [AffineMap.lineMap_apply_zero, hl, ite_eq_right hne.symm] at he
      refine he.trans ?_
      change AffineMap.lineMap (8 : ℂ) 12 (0 : ℝ) = 8
      exact AffineMap.lineMap_apply_zero _ _
    refine ⟨hend ▸ q.at_mem_support k (by simp), k, l, hkl, hend, hbegin, ?_⟩
    apply hpositions k l (by simp) (by simp)
    simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, hk, hl,
      ite_eq_right hne, ite_eq_right hne.symm]
    norm_num [Route.position, r]

-- The final chord's first point represents the second cut in the old parameter.
example : ∃ (j : Fin p.segments) (r : ℝ), r ∈ Set.Icc 0 1 ∧
    p.eval j r = (p.trisect (1 / 3) (1 / 3) 2).eval 0 0 ∧
    p.position j r = 2 / 3 := by
  obtain ⟨j, r, hr, he, _, hlo, _⟩ := p.exists_trisect_eval
    (s := 1 / 3) (t := 1 / 3) (by norm_num) (by norm_num) (by norm_num) 2 0 0 (by simp)
  refine ⟨j, r, hr, he, ?_⟩
  have h := hlo.mpr (by simp [Route.AtEnd, Route.position])
  have hi : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  rw [hi] at h
  change p.position j r = (p.segments : ℝ) - 1 / 3 at h
  have hc : p.segments = 1 := rfl
  rw [hc, Nat.cast_one] at h
  linarith

-- The disk centered at 2 with radius 1 cuts the segment from 0 to 4 at 1 and 3.
example : ∃ l u : ℝ, 0 < l ∧ l < u ∧ u < 1 ∧
    ((Route.line 0 4).trisect l (1 - u) 1).start = 1 ∧
    ((Route.line 0 4).trisect l (1 - u) 1).finish = 3 := by
  have heval (t : ℝ) : AffineMap.lineMap (0 : ℂ) 4 t = ((t * 4 : ℝ) : ℂ) := by
    rw [AffineMap.lineMap_apply_module', sub_zero, add_zero, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hdist (x : ℝ) : dist (x : ℂ) (2 : ℂ) = |x - 2| := by
    simpa only [Complex.ofReal_ofNat, Real.dist_eq] using Complex.isometry_ofReal.dist_eq x 2
  have hz : (2 : ℂ) ∈ openSegment ℝ 0 4 := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨1 / 2, by norm_num, by rw [heval]; norm_num⟩
  have ha : (0 : ℂ) ∉ Metric.closedBall (2 : ℂ) 1 := by
    change ¬dist ((0 : ℝ) : ℂ) (2 : ℂ) ≤ 1
    rw [hdist]
    norm_num
  have hb : (4 : ℂ) ∉ Metric.closedBall (2 : ℂ) 1 := by
    change ¬dist ((4 : ℝ) : ℂ) (2 : ℂ) ≤ 1
    rw [hdist]
    norm_num
  obtain ⟨l, u, hl, hlu, hu, _, hsphere, _⟩ :=
    exists_closedBall_lineMap_cuts (by norm_num) hz ha hb
  have hlow := (hsphere (1 / 4)).mp (by norm_num [Metric.mem_sphere, heval, hdist])
  have hhigh := (hsphere (3 / 4)).mp (by norm_num [Metric.mem_sphere, heval, hdist])
  have hcut : l = 1 / 4 ∧ u = 3 / 4 := by
    rcases hlow with h | h <;> rcases hhigh with h' | h' <;> constructor <;> linarith
  refine ⟨l, u, hl, hlu, hu, ?_⟩
  rw [hcut.1, hcut.2]
  change (Route.line 0 4 |>.trisect (1 / 4) (1 - 3 / 4) 1).endpoint false = 1 ∧
    (Route.line 0 4 |>.trisect (1 / 4) (1 - 3 / 4) 1).endpoint true = 3
  rw [Route.endpoint_trisect, Route.endpoint_trisect]
  change (Route.line 0 4).eval 0 (1 / 4) = 1 ∧
    (Route.line 0 4).eval 0 (1 - (1 - 3 / 4)) = 3
  rw [Route.eval_line, Route.eval_line, heval, heval]
  norm_num

-- Reconnect the horizontal and vertical diameters without a crossing.
example : Disjoint (segment ℝ (1 : ℂ) Complex.I) (segment ℝ (-1) (-Complex.I)) := by
  apply disjoint_segments_of_antipodal_pairs (z := 0) (ρ := 1)
  · simp
  · simp
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  · rw [midpoint_eq_smul_add, add_neg_cancel, smul_zero]
  · rw [midpoint_eq_smul_add, add_neg_cancel, smul_zero]

end CslibFrontierTests.PolygonalTrisection
