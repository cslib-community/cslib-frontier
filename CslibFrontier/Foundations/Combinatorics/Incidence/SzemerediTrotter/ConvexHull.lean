/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.LeftTriangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convex Hull Boundary Cycle and Fan Triangulation Coverage

Constructs the counter-clockwise convex hull boundary cycle `IsHullCycle` of a noncollinear
maximal crossing-free straight-line drawing, proves angular monotonicity of hull vertices around
`v 0`, shows that the fan triangles `(v 0, v (j + 1), v (j + 2))` cover all vertices, and proves
that no non-arc vertex can lie collinearly between the endpoints of a collinear hull arc.

## Main definitions

* `Cslib.Incidence.PlanarEuler.IsHullEdge`: `Prop`-valued structure for a directed edge `(u, v)`
  whose closed left half-plane contains every vertex.
* `Cslib.Incidence.PlanarEuler.IsHullCycle`: `Prop`-valued structure packaging a counter-clockwise
  boundary cycle `v : Fin (r + 3) → V` of hull edges in `H`.

## Main results

* `Cslib.Incidence.PlanarEuler.exists_hullCycle`: every noncollinear maximal crossing-free drawing
  on `n ≥ 3` vertices has an `IsHullCycle`.
* `Cslib.Incidence.PlanarEuler.hullCycle_mono`: directional angles of `v 1, …, v (r + 2)` from
  `v 0` are nondecreasing.
* `Cslib.Incidence.PlanarEuler.mem_hullFanTri_of_cycle`: every vertex lies in at least one fan
  triangle `(v 0, v (j + 1), v (j + 2))`.
* `Cslib.Incidence.PlanarEuler.hullArc_notMem`: no vertex off a collinear hull arc lies between
  its endpoints along the supporting line.

## Implementation notes

* Packaging hull edges (`IsHullEdge`) and boundary cycles (`IsHullCycle`) as `Prop`-valued
  structures keeps downstream signatures in `HullAngleSum` and `PlanarEuler` concise and free of
  positional projection chains.
-/

namespace Cslib.Incidence.PlanarEuler

/-- Directed edge `(u, v)` on the convex hull boundary: `u ≠ v` and every vertex lies in the closed
left half-plane of `(u, v)`. -/
public structure IsHullEdge {V : Type*} (p : V → ℂ) (u v : V) : Prop where
  /-- Endpoints of a hull edge are distinct. -/
  ne : u ≠ v
  /-- Every vertex lies on or to the left of the directed edge `(u, v)`. -/
  nonneg_zcross : ∀ z : V, 0 ≤ zcross (p v - p u) (p z - p u)

/-- Counter-clockwise convex-hull boundary cycle `v : Fin (r + 3) → V` of a drawing `D`. -/
public structure IsHullCycle {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {r : ℕ} (v : Fin (r + 3) → V) : Prop where
  /-- Hull cycle vertices are pairwise distinct. -/
  inj : Function.Injective v
  /-- Every consecutive pair `(v k, v (k + 1))` is a hull edge. -/
  hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1))
  /-- Every consecutive pair `(v k, v (k + 1))` is an edge of `H`. -/
  adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1))
  /-- Every vertex `z ≠ v 0` has directional angle `< π` from edge `(v 0, v 1)`. -/
  start_lt_pi : ∀ z : V, z ≠ v 0 →
    dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0)) (zpos D.pos z - zpos D.pos (v 0)) < Real.pi
  /-- Every consecutive turn angle along the hull cycle is strictly less than `π`. -/
  turn_lt_pi : ∀ k : Fin (r + 3),
    dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
      (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi

/-! ### Constructing the convex hull cycle -/

section HullConstruction

variable {V : Type*} {H : SimpleGraph V}

private theorem adj_of_hull_seg_empty (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D)
    {u w : V} (huw : u ≠ w)
    (hleft : ∀ z : V, 0 ≤ zcross (zpos D.pos w - zpos D.pos u) (zpos D.pos z - zpos D.pos u))
    (hnobet : ∀ z : V, zpos D.pos z ∉ openSegC (zpos D.pos u) (zpos D.pos w)) :
    H.Adj u w := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  by_contra hnadj
  rcases hmcf.maximal u w huw hnadj with ⟨z, _, _, hzseg⟩ | ⟨a, b, hab, hnd⟩
  · exact hnobet z ((zpos_mem_openSegC_iff D.pos u w z).mpr hzseg)
  · rcases exists_mem_openSegC_of_not_disjoint D hnd with ⟨q, hquw, hqab⟩
    have hq0 : zcross (p w - p u) (q - p u) = 0 := zcross_of_mem_openSegC hquw
    have ⟨ha_col, hb_col⟩ :
        zcross (p w - p u) (p a - p u) = 0 ∧ zcross (p w - p u) (p b - p u) = 0 := by
      rcases hqab with ⟨s, hs0, hs1, hqs⟩
      have hlin := zcross_sub_combo (p u) (p w - p u) (p a) (p b) s
      rw [← hqs, hq0] at hlin
      have ha0 : 0 ≤ (1 - s) * zcross (p w - p u) (p a - p u) :=
        mul_nonneg (sub_nonneg.mpr hs1.le) (hleft a)
      have hb0 : 0 ≤ s * zcross (p w - p u) (p b - p u) := mul_nonneg hs0.le (hleft b)
      have hza : (1 - s) * zcross (p w - p u) (p a - p u) = 0 := by linarith only [hlin, ha0, hb0]
      have hzb : s * zcross (p w - p u) (p b - p u) = 0 := by linarith only [hlin, ha0, hb0]
      exact ⟨(mul_eq_zero.mp hza).resolve_left (sub_ne_zero.mpr hs1.ne'),
        (mul_eq_zero.mp hzb).resolve_left hs0.ne'⟩
    have hne_pair : ¬ ((p u = p a ∧ p w = p b) ∨ (p u = p b ∧ p w = p a)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hnadj
      · rw [hp_inj h1, hp_inj h2]
        exact hab
      · rw [hp_inj h1, hp_inj h2]
        exact hab.symm
    rcases mem_openSegC_or_of_collinear_inter (fun h => huw (hp_inj h))
        (fun h => hab.ne (hp_inj h)) hne_pair ha_col hb_col ⟨q, hquw, hqab⟩ with h | h | h | h
    · exact hnobet a h
    · exact hnobet b h
    · exact D.no_vertex_on_edge a b u hab ((zpos_mem_openSegC_iff D.pos a b u).mp h)
    · exact D.no_vertex_on_edge a b w hab ((zpos_mem_openSegC_iff D.pos a b w).mp h)

private theorem exists_hullStep_from_ray [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) (v : V) (d₀ : ℂ) (hd₀ : d₀ ≠ 0)
    (hdir_le_pi : ∀ z : V, z ≠ v → dirAngle d₀ (zpos D.pos z - zpos D.pos v) ≤ Real.pi)
    (z₀ : V) (hz₀_v : z₀ ≠ v)
    (hz₀_lt_pi : dirAngle d₀ (zpos D.pos z₀ - zpos D.pos v) < Real.pi) :
    ∃ w : V, IsHullEdge (zpos D.pos) v w ∧ H.Adj v w ∧
      dirAngle d₀ (zpos D.pos w - zpos D.pos v) < Real.pi ∧
      ∀ z : V, z ≠ v →
        dirAngle d₀ (zpos D.pos w - zpos D.pos v) ≤ dirAngle d₀ (zpos D.pos z - zpos D.pos v) := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let S₀ : Finset V := Finset.univ.erase v
  have hS0_ne : S₀.Nonempty := ⟨z₀, Finset.mem_erase.mpr ⟨hz₀_v, Finset.mem_univ _⟩⟩
  rcases Finset.exists_min_image S₀ (fun x => dirAngle d₀ (p x - p v)) hS0_ne with
    ⟨m₁, hm1_S0, hm1_min⟩
  let S₁ : Finset V := S₀.filter fun x =>
    dirAngle d₀ (p x - p v) = dirAngle d₀ (p m₁ - p v)
  have hS1_ne : S₁.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨hm1_S0, rfl⟩⟩
  rcases Finset.exists_min_image S₁ (fun x => Complex.normSq (p x - p v)) hS1_ne with
    ⟨w, hw_S1, hw_min⟩
  obtain ⟨hw_S0, hw_ang_eq⟩ := Finset.mem_filter.mp hw_S1
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_S0).1
  have hw_dir : ∀ z : V, z ≠ v →
      dirAngle d₀ (p w - p v) ≤ dirAngle d₀ (p z - p v) := fun z hzv => by
    rw [hw_ang_eq]
    exact hm1_min z (Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩)
  have hw_lt_pi : dirAngle d₀ (p w - p v) < Real.pi :=
    lt_of_le_of_lt (hw_dir z₀ hz₀_v) hz₀_lt_pi
  have hleft : ∀ z : V, 0 ≤ zcross (p w - p v) (p z - p v) := fun z => by
    by_cases hzv : z = v
    · rw [hzv, sub_self, zcross_zero_right]
    · exact zcross_nonneg_of_dirAngle_le hd₀
        (sub_ne_zero.mpr fun h => hwv (hp_inj h))
        (sub_ne_zero.mpr fun h => hzv (hp_inj h))
        (hw_dir z hzv) (hdir_le_pi z hzv)
  have hnobet : ∀ z : V, p z ∉ openSegC (p v) (p w) := by
    intro z ⟨t, ht0, ht1, hz_eq⟩
    have hzv : z ≠ v := fun h => by
      subst h
      exact left_notMem_openSegC (fun heq => hwv (hp_inj heq.symm)) ⟨t, ht0, ht1, hz_eq⟩
    have hsub : p z - p v = (t : ℂ) * (p w - p v) := by
      rw [hz_eq]
      push_cast
      ring
    have hdz : dirAngle d₀ (p z - p v) = dirAngle d₀ (p w - p v) := by
      rw [hsub, dirAngle_real_mul ht0]
    have hzS1 : z ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, hdz.trans hw_ang_eq⟩
    have hns : Complex.normSq (p z - p v) = t ^ 2 * Complex.normSq (p w - p v) := by
      rw [hsub, Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    have hpos_ns : 0 < Complex.normSq (p w - p v) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h => hwv (hp_inj h))
    have ht2 : t ^ 2 < 1 := by nlinarith
    have hlt_ns : Complex.normSq (p z - p v) < Complex.normSq (p w - p v) := by
      rw [hns]
      nlinarith
    exact hlt_ns.not_ge (hw_min z hzS1)
  have hadj : H.Adj v w := adj_of_hull_seg_empty D hmcf hwv.symm hleft hnobet
  exact ⟨w, ⟨hwv.symm, hleft⟩, hadj, hw_lt_pi, hw_dir⟩

private theorem exists_hullStart [Fintype V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) (hn : 3 ≤ Fintype.card V) :
    ∃ v₀ v₁ : V, IsHullEdge (zpos D.pos) v₀ v₁ ∧ H.Adj v₀ v₁ ∧
      (∀ z : V, z ≠ v₀ → dirAngle (zpos D.pos v₁ - zpos D.pos v₀)
        (zpos D.pos z - zpos D.pos v₀) < Real.pi) := by
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  -- Choose the lexicographically lowest-then-leftmost vertex `v₀` so all rays lie in `[0, π)`.
  have hne_univ : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_univ]
    omega)
  rcases Finset.exists_min_image (Finset.univ : Finset V) (fun x => (p x).im) hne_univ with
    ⟨ymin_v, _, hymin⟩
  let bottom : Finset V := Finset.univ.filter fun x => (p x).im = (p ymin_v).im
  have hbot_ne : bottom.Nonempty := ⟨ymin_v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rcases Finset.exists_min_image bottom (fun x => (p x).re) hbot_ne with ⟨v₀, hv0_bot, hv0_re⟩
  have hv0_im_eq : (p v₀).im = (p ymin_v).im := (Finset.mem_filter.mp hv0_bot).2
  have hv0_min : ∀ z : V, (p v₀).im ≤ (p z).im ∧ ((p v₀).im = (p z).im → (p v₀).re ≤ (p z).re) :=
    fun z => ⟨hv0_im_eq ▸ hymin z (Finset.mem_univ _), fun him =>
      hv0_re z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_im_eq ▸ him.symm⟩)⟩
  let S₀ : Finset V := Finset.univ.erase v₀
  have hS0_ne : S₀.Nonempty := by
    have hcard : 0 < S₀.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    exact Finset.card_pos.mp hcard
  have hdir_Ico : ∀ z : V, z ≠ v₀ → dirAngle (1 : ℂ) (p z - p v₀) ∈ Set.Ico 0 Real.pi := by
    intro z hzv
    have hm := hv0_min z
    have him : 0 ≤ ((p z - p v₀) / (1 : ℂ)).im := by
      simp only [div_one, Complex.sub_im]
      linarith [hm.1]
    have hlt_pi : Complex.arg ((p z - p v₀) / (1 : ℂ)) < Real.pi := by
      rw [div_one, Complex.arg_lt_pi_iff]
      by_cases him0 : (p z - p v₀).im = 0
      · left
        have heq_im : (p v₀).im = (p z).im := by
          simp only [Complex.sub_im] at him0
          linarith
        simp only [Complex.sub_re]
        linarith [hm.2 heq_im]
      · exact Or.inr him0
    have hnn : 0 ≤ Complex.arg ((p z - p v₀) / (1 : ℂ)) := Complex.arg_nonneg_iff.mpr him
    dsimp only [dirAngle]
    rw [ite_eq_left hnn]
    exact ⟨hnn, hlt_pi⟩
  let z₀ := hS0_ne.choose
  have hz₀_v : z₀ ≠ v₀ := (Finset.mem_erase.mp hS0_ne.choose_spec).1
  rcases exists_hullStep_from_ray D hmcf v₀ 1 one_ne_zero
      (fun z hzv => (hdir_Ico z hzv).2.le) z₀ hz₀_v (hdir_Ico z₀ hz₀_v).2 with
    ⟨v₁, hv1_hull, hadj, _, hv1_dir⟩
  have hv1_ne : v₁ ≠ v₀ := hv1_hull.ne.symm
  have hleft := hv1_hull.nonneg_zcross
  -- Relative to the first hull edge `(v₀, v₁)`, every other vertex still has angle strictly `< π`.
  have hrel_lt : ∀ z : V, z ≠ v₀ → dirAngle (p v₁ - p v₀) (p z - p v₀) < Real.pi := by
    intro z hzv
    have hd1 : p v₁ - p v₀ ≠ 0 := sub_ne_zero.mpr fun h => hv1_ne (hp_inj h)
    have hdz : p z - p v₀ ≠ 0 := sub_ne_zero.mpr fun h => hzv (hp_inj h)
    rw [dirAngle_eq_angle_of_nonneg hd1 hdz (hleft z),
      angle_eq_arg_div hd1 hdz (hleft z), Complex.arg_lt_pi_iff]
    by_cases him0 : ((p z - p v₀) / (p v₁ - p v₀)).im = 0
    · left
      rw [zcross_div hd1] at him0
      have hzc0 : zcross (p v₁ - p v₀) (p z - p v₀) = 0 :=
        (div_eq_zero_iff.mp him0).resolve_right (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hd1)).ne'
      have hzc0' : 0 ≤ zcross (p z - p v₀) (p v₁ - p v₀) := by
        rw [zcross_antisymm, hzc0, neg_zero]
      have harg_z : dirAngle (1 : ℂ) (p z - p v₀) = dirAngle (1 : ℂ) (p v₁ - p v₀) :=
        le_antisymm (dirAngle_le_of_zcross_nonneg one_ne_zero hdz hd1 (hdir_Ico z hzv).2 hzc0')
          (hv1_dir z hzv)
      have hzcoe : ((Complex.arg ((p z - p v₀) / (1 : ℂ)) -
          Complex.arg ((p v₁ - p v₀) / (1 : ℂ)) : ℝ) : Real.Angle) = 0 := by
        rw [Real.Angle.coe_sub, ← dirAngle_coe_angle, ← dirAngle_coe_angle, harg_z, sub_self]
      have hargeq : Complex.arg (p z - p v₀) = Complex.arg (p v₁ - p v₀) := by
        have hx := real_eq_zero_of_coe_angle_eq_zero hzcoe
          (by linarith [Complex.neg_pi_lt_arg ((p z - p v₀) / 1),
            Complex.arg_le_pi ((p v₁ - p v₀) / 1)])
          (by linarith [Complex.arg_le_pi ((p z - p v₀) / 1),
            Complex.neg_pi_lt_arg ((p v₁ - p v₀) / 1)])
        simp only [div_one] at hx
        linarith
      have hvec := complex_eq_scale_of_arg_eq hd1 hargeq.symm
      have hdiv : (p z - p v₀) / (p v₁ - p v₀) = (‖p z - p v₀‖ / ‖p v₁ - p v₀‖ : ℝ) := by
        nth_rw 1 [hvec]
        exact mul_div_cancel_right₀ _ hd1
      rw [hdiv, Complex.ofReal_re]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact Or.inr him0
  exact ⟨v₀, v₁, hv1_hull, hadj, hrel_lt⟩

private theorem exists_hullNext [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u v : V} (hhull : IsHullEdge (zpos D.pos) u v) :
    ∃ w : V, IsHullEdge (zpos D.pos) v w ∧ H.Adj v w ∧
      dirAngle (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos v) < Real.pi := by
  have := Fintype.ofFinite V
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have huv_ne : u ≠ v := hhull.ne
  have hduv : p v - p u ≠ 0 := sub_ne_zero.mpr fun h => huv_ne (hp_inj h).symm
  have hleft_v : ∀ z : V, 0 ≤ zcross (p v - p u) (p z - p v) := fun z => by
    have hz : zcross (p v - p u) (p z - p v) = zcross (p v - p u) (p z - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]
      ring
    rw [hz]
    exact hhull.nonneg_zcross z
  have hdir_Icc : ∀ z : V, z ≠ v → dirAngle (p v - p u) (p z - p v) ∈ Set.Icc 0 Real.pi := by
    intro z hzv
    have hdz : p z - p v ≠ 0 := sub_ne_zero.mpr fun h => hzv (hp_inj h)
    rw [dirAngle_eq_angle_of_nonneg hduv hdz (hleft_v z)]
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  rcases zcross_noncollinear_left D hnoncol huv_ne hhull.nonneg_zcross with ⟨z₀, hz₀⟩
  have hz₀_v : z₀ ≠ v := fun h => by
    rw [h, zcross_self] at hz₀
    linarith only [hz₀]
  have hz₀_lt_pi : dirAngle (p v - p u) (p z₀ - p v) < Real.pi := by
    have hdz : p z₀ - p v ≠ 0 := sub_ne_zero.mpr fun h => hz₀_v (hp_inj h)
    rw [dirAngle_eq_angle_of_nonneg hduv hdz (hleft_v z₀),
      angle_eq_arg_div hduv hdz (hleft_v z₀), Complex.arg_lt_pi_iff]
    right
    rw [zcross_div hduv]
    have hzpos : 0 < zcross (p v - p u) (p z₀ - p v) := by
      have hshift : zcross (p v - p u) (p z₀ - p v) = zcross (p v - p u) (p z₀ - p u) := by
        simp only [zcross, Complex.sub_re, Complex.sub_im]
        ring
      linarith only [hz₀, hshift]
    exact (div_pos hzpos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hduv))).ne'
  rcases exists_hullStep_from_ray D hmcf v (p v - p u) hduv
      (fun z hzv => (hdir_Icc z hzv).2) z₀ hz₀_v hz₀_lt_pi with
    ⟨w, hw_hull, hadj, hw_lt_pi, _⟩
  exact ⟨w, hw_hull, hadj, hw_lt_pi⟩

private theorem exists_pos_scale_of_zcross_nonneg {a₁ a₂ z₀ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hz12 : 0 ≤ zcross a₁ a₂) (hz21 : 0 ≤ zcross a₂ a₁) (hz0_ne : zcross a₁ z₀ ≠ 0)
    (hz0_prod : 0 ≤ zcross a₁ z₀ * zcross a₂ z₀) :
    ∃ t : ℝ, 0 < t ∧ a₂ = (t : ℂ) * a₁ := by
  have hzc0 : zcross a₁ a₂ = 0 := by
    have hneg : zcross a₂ a₁ = -zcross a₁ a₂ := zcross_antisymm a₁ a₂
    linarith only [hz12, hz21, hneg]
  have him0 : (a₂ / a₁).im = 0 := by
    rw [zcross_div ha₁, hzc0, zero_div]
  let t := (a₂ / a₁).re
  have hdiv_eq : a₂ / a₁ = (t : ℂ) := by
    apply Complex.ext <;> simp [t, him0]
  have hvec : a₂ = (t : ℂ) * a₁ := by
    calc a₂ = (a₂ / a₁) * a₁ := by field_simp [ha₁]
      _ = (t : ℂ) * a₁ := by rw [hdiv_eq]
  have ht_ne : t ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero, zero_mul] at hvec
    exact ha₂ hvec
  rcases lt_or_gt_of_ne ht_ne with htneg | htpos
  · exfalso
    have heq : zcross a₂ z₀ = t * zcross a₁ z₀ := by
      rw [hvec, zcross_real_mul_left]
    have hsq : 0 < zcross a₁ z₀ ^ 2 := sq_pos_of_ne_zero hz0_ne
    rw [heq] at hz0_prod
    nlinarith
  · exact ⟨t, htpos, hvec⟩

private theorem isHullEdge_collinear_contra (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u v₁ v₂ : V} (hne1 : u ≠ v₁) (hne2 : u ≠ v₂) (hadj1 : H.Adj u v₁) (hadj2 : H.Adj u v₂)
    (hdir1 : ∀ z : V, 0 ≤ zcross (zpos D.pos v₁ - zpos D.pos u) (zpos D.pos z - zpos D.pos u))
    (hdir2 : ∀ z : V, 0 ≤ zcross (zpos D.pos v₂ - zpos D.pos u) (zpos D.pos z - zpos D.pos u)) :
    v₁ = v₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hd1 : p v₁ - p u ≠ 0 := sub_ne_zero.mpr fun h => hne1 (hp_inj h).symm
  have hd2 : p v₂ - p u ≠ 0 := sub_ne_zero.mpr fun h => hne2 (hp_inj h).symm
  rcases zcross_noncollinear_left D hnoncol hne1 hdir1 with ⟨z₀, hz₀⟩
  obtain ⟨t, htpos, hvec⟩ := exists_pos_scale_of_zcross_nonneg hd1 hd2 (hdir1 v₂) (hdir2 v₁)
    hz₀.ne' (mul_nonneg (hdir1 z₀) (hdir2 z₀))
  have hda : dirAngle (p v₁ - p u) (p v₁ - p u) = dirAngle (p v₁ - p u) (p v₂ - p u) := by
    rw [hvec, dirAngle_real_mul htpos]
  exact neighbor_dirAngle_inj D hd1 hadj1 hadj2 hda

/-- In a noncollinear drawing, at most one outgoing adjacent hull edge leaves any vertex `u`. -/
public theorem adj_eq_of_isHullEdge_eq_fst (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u w₁ w₂ : V} (hw₁ : IsHullEdge (zpos D.pos) u w₁) (hw₂ : IsHullEdge (zpos D.pos) u w₂)
    (hadj1 : H.Adj u w₁) (hadj2 : H.Adj u w₂) :
    w₁ = w₂ :=
  isHullEdge_collinear_contra D hnoncol hw₁.ne hw₂.ne hadj1 hadj2
    hw₁.nonneg_zcross hw₂.nonneg_zcross

private theorem adj_eq_of_isHullEdge_eq_snd (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u₁ u₂ v : V} (hu₁ : IsHullEdge (zpos D.pos) u₁ v) (hu₂ : IsHullEdge (zpos D.pos) u₂ v)
    (hadj1 : H.Adj u₁ v) (hadj2 : H.Adj u₂ v) :
    u₁ = u₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hd1 : p u₁ - p v ≠ 0 := sub_ne_zero.mpr fun h => hu₁.ne (hp_inj h)
  have hd2 : p u₂ - p v ≠ 0 := sub_ne_zero.mpr fun h => hu₂.ne (hp_inj h)
  have hrew : ∀ {a : V} (_ : IsHullEdge p a v) (z : V),
      zcross (p v - p a) (p z - p a) = zcross (p z - p v) (p a - p v) := fun _ _ => by
    simp only [zcross, Complex.sub_re, Complex.sub_im]
    ring
  have hz12 : 0 ≤ zcross (p u₁ - p v) (p u₂ - p v) := by
    have h := hu₂.nonneg_zcross u₁
    rwa [hrew hu₂ u₁] at h
  have hz21 : 0 ≤ zcross (p u₂ - p v) (p u₁ - p v) := by
    have h := hu₁.nonneg_zcross u₂
    rwa [hrew hu₁ u₂] at h
  rcases zcross_noncollinear_left D hnoncol hu₁.ne hu₁.nonneg_zcross with ⟨z₀, hz₀⟩
  have hflip : ∀ a : V, zcross (p a - p v) (p z₀ - p v) = -zcross (p z₀ - p v) (p a - p v) :=
    fun a => zcross_antisymm _ _
  rw [hrew hu₁ z₀] at hz₀
  have hz2 := hu₂.nonneg_zcross z₀
  rw [hrew hu₂ z₀] at hz2
  have hz1_neg : zcross (p u₁ - p v) (p z₀ - p v) < 0 := by linarith [hflip u₁]
  have hz2_np : zcross (p u₂ - p v) (p z₀ - p v) ≤ 0 := by linarith [hflip u₂]
  obtain ⟨t, htpos, hvec⟩ := exists_pos_scale_of_zcross_nonneg hd1 hd2 hz12 hz21 hz1_neg.ne
    (mul_nonneg_of_nonpos_of_nonpos hz1_neg.le hz2_np)
  have hda : dirAngle (p u₁ - p v) (p u₁ - p v) = dirAngle (p u₁ - p v) (p u₂ - p v) := by
    rw [hvec, dirAngle_real_mul htpos]
  exact neighbor_dirAngle_inj D hd1 hadj1.symm hadj2.symm hda

private theorem exists_period_of_orbit {α : Type*} [Finite α] (f : α → α) (step : ℕ → α)
    (hstep : ∀ k : ℕ, step (k + 1) = f (step k))
    (hinj : ∀ {i j : ℕ}, step (i + 1) = step (j + 1) → step i = step j) :
    ∃ h : ℕ, 0 < h ∧ step h = step 0 ∧ (∀ m : ℕ, step (m % h) = step m) ∧
      (∀ i j : ℕ, i < h → j < h → step i = step j → i = j) := by
  have := Fintype.ofFinite α
  classical
  have shift_eq_of_lt : ∀ {i j : ℕ}, i < j → step i = step j → step (j - i) = step 0 := by
    intro i j _ heq
    have hshift : ∀ m : ℕ, m ≤ i → step (i - m) = step (j - m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa using heq
      | succ m ih =>
        intro hm
        have heq_m := ih (by omega)
        have hi_eq : i - m = (i - (m + 1)) + 1 := by omega
        have hj_eq : j - m = (j - (m + 1)) + 1 := by omega
        rw [hi_eq, hj_eq] at heq_m
        exact hinj heq_m
    have h0 := hshift i le_rfl
    rw [Nat.sub_self] at h0
    exact h0.symm
  have hex_rep : ∃ d : ℕ, 0 < d ∧ step d = step 0 := by
    let N := Fintype.card α
    have hlt : Fintype.card α < Fintype.card (Fin (N + 1)) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_self _
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) => step i.val) hlt with
      ⟨a, b, hab, heq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt_ab | hlt_ba
    · exact ⟨b.val - a.val, by omega, shift_eq_of_lt hlt_ab heq⟩
    · exact ⟨a.val - b.val, by omega, shift_eq_of_lt hlt_ba heq.symm⟩
  let h := Nat.find hex_rep
  obtain ⟨hh_pos, hh_eq⟩ := Nat.find_spec hex_rep
  have hadd : ∀ t : ℕ, step (h + t) = step t := by
    intro t
    induction t with
    | zero => simpa using hh_eq
    | succ t iht =>
      rw [← add_assoc, hstep, hstep, iht]
  have hstep_mod : ∀ m : ℕ, step (m % h) = step m := by
    intro m
    have hmul : ∀ q : ℕ, step (q * h + m % h) = step (m % h) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, add_assoc, add_comm h _, ← add_assoc, add_comm (q * h + m % h) h,
          hadd, ih]
    have hm := hmul (m / h)
    rw [mul_comm _ h, Nat.div_add_mod] at hm
    exact hm.symm
  refine ⟨h, hh_pos, hh_eq, hstep_mod, fun i j hi hj heq => by_contra fun hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt_ij | hlt_ji
  · exact Nat.find_min hex_rep (by omega) ⟨by omega, shift_eq_of_lt hlt_ij heq⟩
  · exact Nat.find_min hex_rep (by omega) ⟨by omega, shift_eq_of_lt hlt_ji heq.symm⟩

/-- Modular increment on `Fin (r + 3)` without wraparound when `m + 1 < r + 3`. -/
public theorem fin_mk_add_one {r m : ℕ} (hm : m + 1 < r + 3) :
    (⟨m, by omega⟩ : Fin (r + 3)) + 1 = ⟨m + 1, hm⟩ :=
  Fin.ext (by
    change (m + (1 : Fin (r + 3)).val) % (r + 3) = m + 1
    rw [Fin.val_one]
    exact Nat.mod_eq_of_lt hm)

/-- Modular decrement on `Fin (r + 3)` without wraparound when `m + 1 < r + 3`. -/
public theorem fin_mk_sub_one {r m : ℕ} (hm : m + 1 < r + 3) :
    (⟨m + 1, hm⟩ : Fin (r + 3)) - 1 = ⟨m, by omega⟩ :=
  sub_eq_iff_eq_add.mpr (fin_mk_add_one hm).symm

/-- Wrapping around from the last index `r + 2` in `Fin (r + 3)` returns `0`. -/
public theorem hull_lastIdx_add_one (r : ℕ) : (⟨r + 2, by omega⟩ : Fin (r + 3)) + 1 = 0 :=
  Fin.ext (by
    change (r + 2 + 1) % (r + 3) = 0
    simp only [Nat.mod_self])

/-- Every noncollinear maximal crossing-free straight-line drawing admits a
counter-clockwise convex-hull boundary cycle `IsHullCycle D v`. -/
public theorem exists_hullCycle [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0) :
    ∃ (r : ℕ) (v : Fin (r + 3) → V), IsHullCycle D v := by
  have := Fintype.ofFinite V
  classical
  have hn : 3 ≤ Fintype.card V := by
    have ⟨a, b, c, hne⟩ :
        ∃ a b c : V, cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) ≠ 0 := by
      simpa using hnoncol
    have hab : a ≠ b := fun h => hne (h ▸ by simp [sub2, cross2])
    have hac : a ≠ c := fun h => hne (h ▸ by simp [sub2, cross2])
    have hbc : b ≠ c := fun h => hne (h ▸ by simp [sub2, cross2, mul_comm])
    have hsub : ({a, b, c} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    simpa [hab, hac, hbc] using hsub
  let p := zpos D.pos
  -- Start from the bottom-left hull edge `(v₀, v₁)` and iterate the unique next hull edge.
  rcases exists_hullStart D hmcf hn with ⟨v₀, v₁, hv01_hull, hv01_adj, hv0_lt⟩
  let nextEdge : V × V → V × V := fun e =>
    if h : IsHullEdge p e.1 e.2 then
      (e.2, Classical.choose (exists_hullNext D hmcf hnoncol h))
    else e
  have hnext_spec {e : V × V} (he : IsHullEdge p e.1 e.2) :
      (nextEdge e).1 = e.2 ∧ IsHullEdge p e.2 (nextEdge e).2 ∧ H.Adj e.2 (nextEdge e).2 ∧
        dirAngle (p e.2 - p e.1) (p (nextEdge e).2 - p e.2) < Real.pi := by
    obtain ⟨hch_hull, hch_adj, hch_turn⟩ :=
      Classical.choose_spec (exists_hullNext D hmcf hnoncol he)
    dsimp only [nextEdge]
    rw [dite_eq_left he]
    exact ⟨rfl, hch_hull, hch_adj, hch_turn⟩
  let step : ℕ → V × V := Nat.rec (v₀, v₁) (fun _ e => nextEdge e)
  have hstep_inv :
      ∀ k : ℕ, IsHullEdge p (step k).1 (step k).2 ∧ H.Adj (step k).1 (step k).2 := by
    intro k
    induction k with
    | zero => exact ⟨hv01_hull, hv01_adj⟩
    | succ k ih =>
      obtain ⟨hs1, hs_hull, hs_adj, _⟩ := hnext_spec ih.1
      change IsHullEdge p (nextEdge (step k)).1 (nextEdge (step k)).2 ∧
        H.Adj (nextEdge (step k)).1 (nextEdge (step k)).2
      rw [hs1]
      exact ⟨hs_hull, hs_adj⟩
  have hstep_turn (k : ℕ) : (step (k + 1)).1 = (step k).2 ∧
      dirAngle (p (step k).2 - p (step k).1) (p (step (k + 1)).2 - p (step k).2) < Real.pi := by
    obtain ⟨hs1, _, _, hs_turn⟩ := hnext_spec (hstep_inv k).1
    exact ⟨hs1, hs_turn⟩
  -- Uniqueness of the incoming hull edge makes the orbit backward-injective, hence periodic.
  have hnext_inj {i j : ℕ} (hij : step (i + 1) = step (j + 1)) : step i = step j := by
    have hi := hstep_inv i
    have hj := hstep_inv j
    have hfst : (step i).2 = (step j).2 := by
      rw [← (hstep_turn i).1, ← (hstep_turn j).1, hij]
    exact Prod.ext
      (adj_eq_of_isHullEdge_eq_snd D hnoncol (hfst ▸ hi.1) hj.1 (hfst ▸ hi.2) hj.2) hfst
  obtain ⟨h, hh_pos, hh_eq, hstep_mod, hstep_inj_h⟩ :=
    exists_period_of_orbit nextEdge step (fun _ => rfl) hnext_inj
  have hh_ge3 : 3 ≤ h := by
    by_contra hh_lt
    have ht0 : (step 1).1 = (step 0).2 := (hstep_turn 0).1
    rcases (by omega : h = 1 ∨ h = 2) with h1 | h2
    · have hfst : (step 1).1 = (step 0).1 := congrArg Prod.fst (h1 ▸ hh_eq)
      rw [ht0] at hfst
      exact hv01_hull.ne hfst.symm
    · have hs2 : step 2 = step 0 := h2 ▸ hh_eq
      have h12 : (step 1).2 = (step 0).1 := (hstep_turn 1).1.symm.trans (congrArg Prod.fst hs2)
      have hv10 : IsHullEdge p v₁ v₀ := by
        have hinv := (hstep_inv 1).1
        rwa [ht0, h12] at hinv
      rcases zcross_noncollinear_left D hnoncol hv01_hull.ne hv01_hull.nonneg_zcross with ⟨z₀, hz₀⟩
      have heq_neg :
          zcross (p v₀ - p v₁) (p z₀ - p v₁) = -zcross (p v₁ - p v₀) (p z₀ - p v₀) := by
        simp only [zcross, Complex.sub_re, Complex.sub_im]
        ring
      linarith only [hz₀, hv10.nonneg_zcross z₀, heq_neg]
  -- Index one full period by `Fin (r + 3)` and verify all `IsHullCycle` fields.
  let r := h - 3
  have hr_eq : r + 3 = h := by omega
  let v : Fin (r + 3) → V := fun k => (step k.val).1
  have hk_add (k : Fin (r + 3)) : (k + 1).val = (k.val + 1) % h := by
    rw [Fin.val_add, Fin.val_one]
    exact congrArg ((k.val + 1) % ·) hr_eq
  have hv_snd (k : Fin (r + 3)) : (step k.val).2 = v (k + 1) := by
    dsimp only [v]
    rw [← (hstep_turn k.val).1, hk_add k, hstep_mod]
  have hv_hull (k : Fin (r + 3)) : IsHullEdge p (v k) (v (k + 1)) := hv_snd k ▸ (hstep_inv k.val).1
  have hv_adj (k : Fin (r + 3)) : H.Adj (v k) (v (k + 1)) := hv_snd k ▸ (hstep_inv k.val).2
  have hv_inj : Function.Injective v := fun i j hij => by
    have hw_eq := adj_eq_of_isHullEdge_eq_fst D hnoncol (hv_hull i) (hij ▸ hv_hull j)
      (hv_adj i) (hij ▸ hv_adj j)
    exact Fin.ext (hstep_inj_h i.val j.val (by omega) (by omega)
      (Prod.ext hij (by rw [hv_snd i, hv_snd j, hw_eq])))
  have hv_turn (k : Fin (r + 3)) :
      dirAngle (p (v (k + 1)) - p (v k)) (p (v (k + 2)) - p (v (k + 1))) < Real.pi := by
    have ht := (hstep_turn k.val).2
    rw [hv_snd k] at ht
    have htwo : (1 : Fin (r + 3)) + 1 = 2 := Fin.ext (by
      rw [Fin.val_add, Fin.val_one]
      simp [Nat.mod_eq_of_lt (by omega : 2 < r + 3)])
    have hk2 : (step (k.val + 1)).2 = v (k + 2) := by
      have h2 := hv_snd (k + 1)
      rw [add_assoc, htwo] at h2
      rw [← hstep_mod (k.val + 1), ← hk_add k, h2]
    rwa [hk2] at ht
  refine ⟨r, v, ⟨hv_inj, hv_hull, hv_adj, fun z hz => ?_, hv_turn⟩⟩
  have hv1_eq : v 1 = v₁ := (zero_add (1 : Fin (r + 3)) ▸ hv_snd 0).symm
  rw [hv1_eq]
  exact hv0_lt z hz

end HullConstruction

/-! ### Hull cycle monotonicity, fan coverage, and collinear arc exclusion -/

section HullProperties

variable {V : Type*} {H : SimpleGraph V}

/-- Every hull vertex `v k` with `k ≠ 0` is distinct from `v 0` and has nonzero offset from
`v 0`. -/
public theorem hull_v_sub_v0_ne_zero (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v) (k : Fin (r + 3)) (hk : k.val ≠ 0) :
    v k ≠ v 0 ∧ zpos D.pos (v k) - zpos D.pos (v 0) ≠ 0 := by
  have hne : v k ≠ v 0 := fun h => hk (congrArg Fin.val (hv_inj h))
  exact ⟨hne, sub_ne_zero.mpr fun h => hne (zpos_inj D.inj h)⟩

/-- The initial hull edge vector `p (v 1) - p (v 0)` is nonzero. -/
public theorem hull_v_one_sub_v0_ne_zero (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hv_inj : Function.Injective v) :
    zpos D.pos (v 1) - zpos D.pos (v 0) ≠ 0 :=
  (hull_v_sub_v0_ne_zero D hv_inj 1 (by
    rw [Fin.val_one]
    exact Nat.one_ne_zero)).2

/-- Directional angles of `v 1, …, v (r + 2)` from `v 0` are nondecreasing along the hull cycle. -/
public theorem hullCycle_mono (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hc : IsHullCycle D v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r + 1) :
    dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨a + 1, by omega⟩) - zpos D.pos (v 0)) ≤
    dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨b + 1, by omega⟩) - zpos D.pos (v 0)) := by
  let p := zpos D.pos
  have hd0 : p (v 1) - p (v 0) ≠ 0 := hull_v_one_sub_v0_ne_zero D hc.inj
  have hstep : ∀ (m : ℕ), (hm : m + 1 ≤ r + 1) →
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m + 1, by omega⟩) - p (v 0)) ≤
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m + 2, by omega⟩) - p (v 0)) := by
    intro m hm
    let k : Fin (r + 3) := ⟨m + 1, by omega⟩
    let k1 : Fin (r + 3) := ⟨m + 2, by omega⟩
    have hk1 : k + 1 = k1 := Fin.ext (by
      change ((m + 1) + 1) % (r + 3) = m + 2
      exact Nat.mod_eq_of_lt (by omega))
    have ⟨hvk_ne, hvk_sub⟩ := hull_v_sub_v0_ne_zero D hc.inj k (Nat.succ_ne_zero m)
    have ⟨_, hvk1_sub⟩ := hull_v_sub_v0_ne_zero D hc.inj k1 (Nat.succ_ne_zero (m + 1))
    have hzc : 0 ≤ zcross (p (v k) - p (v 0)) (p (v k1) - p (v 0)) := by
      have hz := (hc.hull k).nonneg_zcross (v 0)
      rw [hk1, zcross_tri_rot (p (v 0)) (p (v k)) (p (v k1))] at hz
      exact hz
    exact dirAngle_le_of_zcross_nonneg hd0 hvk_sub hvk1_sub (hc.start_lt_pi (v k) hvk_ne) hzc
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega) hstep).trans (hstep b hb)

/-- Every vertex `x : V` lies in at least one fan triangle `(v 0, v (j + 1), v (j + 2))`. -/
public theorem mem_hullFanTri_of_cycle (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v) (x : V) :
    ∃ j : Fin (r + 1),
      zpos D.pos x ∈ closedTri (zpos D.pos (v 0))
        (zpos D.pos (v ⟨j.val + 1, by omega⟩))
        (zpos D.pos (v ⟨j.val + 2, by omega⟩)) := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hd0 : p (v 1) - p (v 0) ≠ 0 := hull_v_one_sub_v0_ne_zero D hc.inj
  by_cases hxv0 : x = v 0
  · subst hxv0
    refine ⟨0, left_mem_closedTri ?_⟩
    have hhv := (hc.hull 1).nonneg_zcross (v 0)
    have h2 : (1 : Fin (r + 3)) + 1 = ⟨2, by omega⟩ := h1_fin ▸ fin_mk_add_one (by omega)
    rw [h2, zcross_tri_rot (p (v 0)) (p (v 1)) (p (v ⟨2, by omega⟩))] at hhv
    simpa only [Fin.val_zero, zero_add, h1_fin] using hhv
  · classical
    let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
    have ⟨_, hlast_sub⟩ := hull_v_sub_v0_ne_zero D hc.inj lastIdx (Nat.succ_ne_zero (r + 1))
    have hx_sub : p x - p (v 0) ≠ 0 := sub_ne_zero.mpr fun h => hxv0 (hp_inj h)
    have hx_le_last : dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) ≤
        dirAngle (p (v 1) - p (v 0)) (p (v lastIdx) - p (v 0)) := by
      have hz := (hc.hull lastIdx).nonneg_zcross x
      rw [hull_lastIdx_add_one r, zcross_tri_rot (p x) (p (v lastIdx)) (p (v 0)),
        zcross_tri_rot (p (v 0)) (p x) (p (v lastIdx))] at hz
      exact dirAngle_le_of_zcross_nonneg hd0 hx_sub hlast_sub (hc.start_lt_pi x hxv0) hz
    let θv : Fin (r + 2) → ℝ := fun m =>
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m.val + 1, by omega⟩) - p (v 0))
    let S := Finset.univ.filter fun m : Fin (r + 2) =>
      θv m ≤ dirAngle (p (v 1) - p (v 0)) (p x - p (v 0))
    have h0S : (0 : Fin (r + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change dirAngle (p (v 1) - p (v 0)) (p (v ⟨1, by omega⟩) - p (v 0)) ≤ _
      rw [h1_fin, dirAngle_self hd0]
      exact (dirAngle_mem_Ico _ _).1⟩
    let k := S.max' ⟨0, h0S⟩
    have hkle : θv k ≤ dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) :=
      (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
    let j : Fin (r + 1) := if hk : k.val = r + 1 then Fin.last r else ⟨k.val, by omega⟩
    have hj_lo : dirAngle (p (v 1) - p (v 0)) (p (v ⟨j.val + 1, by omega⟩) - p (v 0)) ≤
        dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) := by
      by_cases hk : k.val = r + 1
      · have hjv : j.val = r := by
          dsimp only [j]
          rw [dite_eq_left hk]
          rfl
        have hmono := hullCycle_mono D hc r (r + 1) (by omega) (by omega)
        have hkeq : k = ⟨r + 1, by omega⟩ := Fin.ext hk
        rw [hkeq] at hkle
        simpa only [hjv] using hmono.trans hkle
      · have hjv : j.val = k.val := by
          dsimp only [j]
          rw [dite_eq_right hk]
        simpa only [hjv] using hkle
    have hj_hi : dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) ≤
        dirAngle (p (v 1) - p (v 0)) (p (v ⟨j.val + 2, by omega⟩) - p (v 0)) := by
      by_cases hk : k.val = r + 1
      · have hjv : j.val = r := by
          dsimp only [j]
          rw [dite_eq_left hk]
          rfl
        simpa only [hjv] using hx_le_last
      · have hjv : j.val = k.val := by
          dsimp only [j]
          rw [dite_eq_right hk]
        have hk1_not : (⟨k.val + 1, by omega⟩ : Fin (r + 2)) ∉ S := fun hmem =>
          (by omega : ¬ k.val + 1 ≤ k.val) (Finset.le_max' S ⟨k.val + 1, by omega⟩ hmem)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk1_not
        simpa only [hjv, Nat.add_assoc] using hk1_not.le
    have ⟨_, hxj1_sub⟩ :=
      hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 1, by omega⟩ (Nat.succ_ne_zero j.val)
    have ⟨hxj2_ne, hxj2_sub⟩ :=
      hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 2, by omega⟩ (Nat.succ_ne_zero (j.val + 1))
    have he1 := zcross_nonneg_of_dirAngle_le hd0 hxj1_sub hx_sub hj_lo (hc.start_lt_pi x hxv0).le
    have he3 : 0 ≤ zcross (p (v 0) - p (v ⟨j.val + 2, by omega⟩))
        (p x - p (v ⟨j.val + 2, by omega⟩)) := by
      rw [zcross_tri_rot (p x) (p (v ⟨j.val + 2, by omega⟩)) (p (v 0)),
        zcross_tri_rot (p (v 0)) (p x) (p (v ⟨j.val + 2, by omega⟩))]
      exact zcross_nonneg_of_dirAngle_le hd0 hx_sub hxj2_sub hj_hi
        (hc.start_lt_pi (v ⟨j.val + 2, by omega⟩) hxj2_ne).le
    have he2 : 0 ≤ zcross (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
        (p x - p (v ⟨j.val + 1, by omega⟩)) := by
      have hz := (hc.hull ⟨j.val + 1, by omega⟩).nonneg_zcross x
      rwa [fin_mk_add_one (by omega)] at hz
    exact ⟨j, he1, he2, he3⟩

private theorem hullArc_coord_monotone (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (s0 : Fin (r + 3)) {m : ℕ} (hm0 : 0 < m) (hm_le : m ≤ r + 2)
    {q₀ d : ℂ} (hd : d ≠ 0)
    (hcol : ∀ i : Fin (m + 1),
      zcross d (zpos D.pos (v (s0 + ⟨i.val, by omega⟩)) - q₀) = 0) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ i : Fin m,
        0 < sgn * (zdot d (zpos D.pos (v (s0 + ⟨i.succ.val, by omega⟩)) - q₀) / ‖d‖ ^ 2 -
          zdot d (zpos D.pos (v (s0 + ⟨i.castSucc.val, by omega⟩)) - q₀) / ‖d‖ ^ 2) := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let arc : Fin (m + 1) → Fin (r + 3) := fun i => s0 + ⟨i.val, by omega⟩
  let t : Fin (m + 1) → ℝ := fun i => zdot d (p (v (arc i)) - q₀) / ‖d‖ ^ 2
  have harc_succ (i : Fin m) : arc i.succ = arc i.castSucc + 1 := Fin.ext (by
    simp only [arc, Fin.val_add, Fin.val_one, Fin.val_succ, Fin.val_castSucc,
      Nat.mod_add_mod, Nat.add_assoc])
  have hstep_diff (i : Fin m) :
      p (v (arc i.succ)) - p (v (arc i.castSucc)) = ((t i.succ - t i.castSucc : ℝ) : ℂ) * d := by
    have h1 := complex_eq_proj_of_zcross_zero hd (hcol i.castSucc)
    have h2 := complex_eq_proj_of_zcross_zero hd (hcol i.succ)
    have hsub : p (v (arc i.succ)) - p (v (arc i.castSucc)) =
        (p (v (arc i.succ)) - q₀) - (p (v (arc i.castSucc)) - q₀) := by ring
    rw [hsub, h2, h1]
    dsimp only [t]
    push_cast
    ring
  have hstep_ne (i : Fin m) : t i.succ - t i.castSucc ≠ 0 := fun h0 => by
    have hvec := hstep_diff i
    rw [h0, Complex.ofReal_zero, zero_mul] at hvec
    have hadj : H.Adj (v (arc i.castSucc)) (v (arc i.succ)) := harc_succ i ▸ hc.adj (arc i.castSucc)
    exact hadj.ne (hp_inj (sub_eq_zero.mp hvec)).symm
  -- Because turn angles along the hull cycle are `< π`, consecutive collinear steps never reverse.
  have hsame_sign (i : ℕ) (hi : i + 1 < m) :
      0 < (t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩) *
        (t ⟨i + 2, by omega⟩ - t ⟨i + 1, by omega⟩) := by
    let i0 : Fin m := ⟨i, by omega⟩
    let i1 : Fin m := ⟨i + 1, by omega⟩
    have hne0 : t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩ ≠ 0 := hstep_ne i0
    by_contra hle
    have hneg : (t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩) *
        (t ⟨i + 2, by omega⟩ - t ⟨i + 1, by omega⟩) < 0 :=
      lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero hne0 (hstep_ne i1))
    have hratio : (t ⟨i + 2, by omega⟩ - t ⟨i + 1, by omega⟩) /
        (t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩) < 0 :=
      div_neg_iff.mpr ((lt_or_gt_of_ne hne0).imp
        (fun h0 => ⟨by nlinarith only [hneg, h0], h0⟩)
        (fun h0 => ⟨by nlinarith only [hneg, h0], h0⟩))
    have hdiv_eq : (p (v (arc i1.succ)) - p (v (arc i1.castSucc))) /
        (p (v (arc i0.succ)) - p (v (arc i0.castSucc))) =
        (((t ⟨i + 2, by omega⟩ - t ⟨i + 1, by omega⟩) /
          (t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩) : ℝ) : ℂ) := by
      rw [hstep_diff i0, hstep_diff i1]
      have hc0 : ((t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hne0
      change (((t ⟨i + 2, by omega⟩ - t ⟨i + 1, by omega⟩ : ℝ) : ℂ) * d) /
        (((t ⟨i + 1, by omega⟩ - t ⟨i, by omega⟩ : ℝ) : ℂ) * d) = _
      push_cast
      field_simp [hc0, hd]
    have harg_pi : dirAngle (p (v (arc i0.succ)) - p (v (arc i0.castSucc)))
        (p (v (arc i1.succ)) - p (v (arc i1.castSucc))) = Real.pi := by
      dsimp only [dirAngle]
      rw [hdiv_eq, Complex.arg_ofReal_of_neg hratio, ite_eq_left Real.pi_pos.le]
    have ht := hc.turn_lt_pi (arc i0.castSucc)
    have htwo : (2 : Fin (r + 3)) = 1 + 1 := Fin.ext (by
      rw [Fin.val_add, Fin.val_one]
      simp [Nat.mod_eq_of_lt (by omega : 2 < r + 3)])
    have hk2 : arc i0.castSucc + 2 = arc i1.succ := by
      rw [htwo, ← add_assoc, ← harc_succ i0]
      exact (harc_succ i1).symm
    rw [← harc_succ i0, hk2] at ht
    change dirAngle (p (v (arc i0.succ)) - p (v (arc i0.castSucc)))
      (p (v (arc i1.succ)) - p (v (arc i1.castSucc))) < Real.pi at ht
    linarith only [harg_pi, ht]
  have step_ind : ∀ k : ℕ, (hk : k < m) →
      0 < (t ⟨1, by omega⟩ - t ⟨0, by omega⟩) * (t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact mul_self_pos.mpr (hstep_ne ⟨0, hm0⟩)
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hsame_sign k hk
      rcases mul_pos_iff.mp h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · rcases mul_pos_iff.mp h2 with ⟨_, hc2⟩ | ⟨hb2, _⟩
        · exact mul_pos ha1 hc2
        · exact (hb1.not_gt hb2).elim
      · rcases mul_pos_iff.mp h2 with ⟨hb2, _⟩ | ⟨_, hc2⟩
        · exact (hb2.not_gt hb1).elim
        · exact mul_pos_of_neg_of_neg ha1 hc2
  rcases lt_or_gt_of_ne (hstep_ne ⟨0, hm0⟩) with hneg0 | hpos0
  · refine ⟨-1, Or.inr rfl, fun i => ?_⟩
    rcases mul_pos_iff.mp (step_ind i.val i.isLt) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (hneg0.not_ge h1.le).elim
    · change 0 < -1 * (t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩)
      linarith only [h2]
  · refine ⟨1, Or.inl rfl, fun i => ?_⟩
    rcases mul_pos_iff.mp (step_ind i.val i.isLt) with ⟨_, h2⟩ | ⟨h1, _⟩
    · change 0 < 1 * (t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩)
      linarith only [h2]
    · exact (hpos0.not_ge h1.le).elim

private theorem notMem_between_monotone_collinear_arc (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (s0 : Fin (r + 3)) {m : ℕ} (hm0 : 0 < m) (hm_le : m ≤ r + 2)
    {q₀ d : ℂ} (hd : d ≠ 0)
    (hcol : ∀ i : Fin (m + 1),
      zcross d (zpos D.pos (v (s0 + ⟨i.val, by omega⟩)) - q₀) = 0)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hinc : ∀ i : Fin m,
      0 < sgn * (zdot d (zpos D.pos (v (s0 + ⟨i.succ.val, by omega⟩)) - q₀) / ‖d‖ ^ 2 -
        zdot d (zpos D.pos (v (s0 + ⟨i.castSucc.val, by omega⟩)) - q₀) / ‖d‖ ^ 2))
    {b : V} (hb_col : zcross d (zpos D.pos b - q₀) = 0)
    (hb_not : ∀ i : Fin (m + 1), b ≠ v (s0 + ⟨i.val, by omega⟩))
    (hb_lo :
      min (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2) ≤
        zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2)
    (hb_hi :
      zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2 ≤
      max (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2)) :
    False := by
  classical
  let p := zpos D.pos
  let arc : Fin (m + 1) → Fin (r + 3) := fun i => s0 + ⟨i.val, by omega⟩
  let coord : ℂ → ℝ := fun q => zdot d (q - q₀) / ‖d‖ ^ 2
  let t : Fin (m + 1) → ℝ := fun i => coord (p (v (arc i)))
  let t' : Fin (m + 1) → ℝ := fun i => sgn * t i
  let tb := sgn * coord (p b)
  have ht'_step (i : Fin m) : t' i.castSucc < t' i.succ := by
    have hs := hinc i
    dsimp only [t', t, coord, arc, p]
    linarith only [hs]
  have ht'_strict : StrictMono t' := Fin.strictMono_iff_lt_succ.mpr ht'_step
  have h0m_lt : t' 0 < t' ⟨m, by omega⟩ := ht'_strict (Fin.mk_lt_mk.mpr hm0)
  have ht0' : t 0 = coord (p (v s0)) := by
    dsimp only [t, arc]
    have h0_eq : (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (r + 3)) = 0 := Fin.ext rfl
    rw [h0_eq, add_zero]
  change min (coord (p (v s0))) (t ⟨m, by omega⟩) ≤ coord (p b) at hb_lo
  change coord (p b) ≤ max (coord (p (v s0))) (t ⟨m, by omega⟩) at hb_hi
  rw [← ht0'] at hb_lo hb_hi
  have htb_bounds : t' 0 ≤ tb ∧ tb ≤ t' ⟨m, by omega⟩ := by
    rcases hsgn with rfl | rfl
    · have hle : t 0 ≤ t ⟨m, by omega⟩ := by
        dsimp only [t'] at h0m_lt
        linarith only [h0m_lt]
      rw [min_eq_left hle] at hb_lo
      rw [max_eq_right hle] at hb_hi
      dsimp only [t', tb]
      exact ⟨by linarith only [hb_lo], by linarith only [hb_hi]⟩
    · have hle : t ⟨m, by omega⟩ ≤ t 0 := by
        dsimp only [t'] at h0m_lt
        linarith only [h0m_lt]
      rw [min_eq_right hle] at hb_lo
      rw [max_eq_left hle] at hb_hi
      dsimp only [t', tb]
      exact ⟨by linarith only [hb_hi], by linarith only [hb_lo]⟩
  -- Bracket `tb` between two adjacent arc vertices `k'` and `k' + 1` to contradict
  -- `no_vertex_on_edge`.
  let S := Finset.univ.filter fun i : Fin (m + 1) => t' i ≤ tb
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb_bounds.1⟩
  let k := S.max' ⟨0, h0S⟩
  have hkle : t' k ≤ tb := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hproj {q : ℂ} (hq : zcross d (q - q₀) = 0) : q = q₀ + ((coord q : ℝ) : ℂ) * d := by
    have h : q - q₀ = ((coord q : ℝ) : ℂ) * d := complex_eq_proj_of_zcross_zero hd hq
    linear_combination h
  have ht'_ne_tb (i : Fin (m + 1)) : t' i ≠ tb := fun hteq => by
    have hceq : coord (p (v (arc i))) = coord (p b) := by
      dsimp only [t', tb, t] at hteq
      rcases hsgn with rfl | rfl <;> linarith only [hteq]
    have hpeq : p b = p (v (arc i)) := by
      rw [hproj (q := p b) hb_col, hproj (q := p (v (arc i))) (hcol i), hceq]
    exact hb_not i (zpos_inj D.inj hpeq)
  have hk_ne_last : k.val ≠ m := fun hkm => by
    have hkeq : k = ⟨m, by omega⟩ := Fin.ext hkm
    exact ht'_ne_tb ⟨m, by omega⟩ (le_antisymm (hkeq ▸ hkle) htb_bounds.2)
  let k' : Fin m := ⟨k.val, by omega⟩
  have hk_cast : k'.castSucc = k := Fin.ext rfl
  have hk_lt_tb : t' k'.castSucc < tb := by
    rw [hk_cast]
    exact lt_of_le_of_ne hkle (ht'_ne_tb k)
  have hk1_gt : tb < t' k'.succ := by
    have hnot : k'.succ ∉ S := fun hm =>
      (Fin.lt_def.mpr (Nat.lt_succ_self k.val)).not_ge (Finset.le_max' S k'.succ hm)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot
  let α := (tb - t' k'.castSucc) / (t' k'.succ - t' k'.castSucc)
  have hden : 0 < t' k'.succ - t' k'.castSucc := sub_pos.mpr (ht'_step k')
  have hα_eq : α = (coord (p b) - t k'.castSucc) / (t k'.succ - t k'.castSucc) := by
    dsimp only [α, tb, t']
    rcases hsgn with rfl | rfl
    · simp only [one_mul]
    · rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ (by norm_num)]
  have hb_seg : p b ∈ openSegC (p (v (arc k'.castSucc))) (p (v (arc k'.succ))) := by
    refine ⟨α, div_pos (sub_pos.mpr hk_lt_tb) hden,
      (div_lt_one hden).mpr (sub_lt_sub_right hk1_gt _), ?_⟩
    have hne : t k'.succ - t k'.castSucc ≠ 0 := fun h0 => hden.ne' (by
      dsimp only [t']
      rw [← mul_sub, h0, mul_zero])
    have hα_lin : (1 - α) * t k'.castSucc + α * t k'.succ = coord (p b) := by
      rw [hα_eq]
      field_simp [hne]
      ring
    have h1 := hproj (q := p b) hb_col
    have h2 : p (v (arc k'.castSucc)) = q₀ + ((t k'.castSucc : ℝ) : ℂ) * d :=
      hproj (q := p (v (arc k'.castSucc))) (hcol k'.castSucc)
    have h3 : p (v (arc k'.succ)) = q₀ + ((t k'.succ : ℝ) : ℂ) * d :=
      hproj (q := p (v (arc k'.succ))) (hcol k'.succ)
    rw [h1, h2, h3, ← hα_lin]
    push_cast
    ring
  have harc_succ : arc k'.succ = arc k'.castSucc + 1 := by
    dsimp only [arc]
    rw [add_assoc]
    congr 1
    exact (fin_mk_add_one (by omega)).symm
  exact D.no_vertex_on_edge (v (arc k'.castSucc)) (v (arc k'.succ)) b
    (harc_succ ▸ hc.adj (arc k'.castSucc)) ((zpos_mem_openSegC_iff D.pos _ _ _).mp hb_seg)

/-- No vertex `b` off a collinear hull arc can lie between its endpoints along the supporting
line. -/
public theorem hullArc_notMem (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hc : IsHullCycle D v) (s0 : Fin (r + 3)) {m : ℕ} (hm_le : m ≤ r + 2)
    {q₀ d : ℂ} (hd : d ≠ 0)
    (hcol : ∀ i : Fin (m + 1), zcross d (zpos D.pos (v (s0 + ⟨i.val, by omega⟩)) - q₀) = 0)
    {b : V} (hb_col : zcross d (zpos D.pos b - q₀) = 0)
    (hb_not : ∀ i : Fin (m + 1), b ≠ v (s0 + ⟨i.val, by omega⟩))
    (hb_lo :
      min (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2) ≤
        zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2)
    (hb_hi :
      zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2 ≤
      max (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2)) :
    False := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hz0 : (⟨0, by omega⟩ : Fin (r + 3)) = 0 := Fin.ext rfl
    rw [hz0, add_zero, min_self] at hb_lo
    rw [hz0, add_zero, max_self] at hb_hi
    have hcoord := le_antisymm hb_hi hb_lo
    have h0 := hcol 0
    have hnot0 := hb_not 0
    simp only [Fin.val_zero, hz0, add_zero] at h0 hnot0
    have hpb := complex_eq_proj_of_zcross_zero hd hb_col
    have hp0 := complex_eq_proj_of_zcross_zero hd h0
    have heq : zpos D.pos b = zpos D.pos (v s0) := by
      rw [hcoord] at hpb
      linear_combination hpb - hp0
    exact hnot0 (zpos_inj D.inj heq)
  · let ⟨_, hsgn, hinc⟩ := hullArc_coord_monotone D hc s0 hm0 hm_le hd hcol
    exact notMem_between_monotone_collinear_arc D hc s0 hm0 hm_le hd hcol hsgn hinc hb_col hb_not
      hb_lo hb_hi

end HullProperties

end Cslib.Incidence.PlanarEuler
