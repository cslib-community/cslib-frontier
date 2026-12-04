/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Subpath

/-!
# First contacts of paths with closed sets

A continuous path entering a closed set has a first contact time. Its prefix
in the complement reaches every neighborhood of that contact. A continuous real
function has a last crossing of a level between a lower starting value and a
higher ending value.

A path starting in a closed ball and ending outside it can stop at the
sphere while staying inside the closed ball.

A continuous real function on `[0, ∞)` that starts at or below a level, and is strictly below it
at every time `T` up to which it has stayed at or below it, stays strictly below it
(`ContinuousOn.lt_of_firstExit`, the first-exit-time argument).
-/

public section

/-- Interpolation between ordered endpoints is strictly increasing in the path parameter. -/
theorem Set.Icc.strictMono_convexComb {a b : ℝ} {x y : Set.Icc a b} (h : x < y) :
    StrictMono (Set.Icc.convexComb x y) := by
  intro s t hst
  change (Set.Icc.convexComb x y s : ℝ) < (Set.Icc.convexComb x y t : ℝ)
  rw [Set.Icc.coe_convexComb, Set.Icc.coe_convexComb]
  have hs := mul_pos (sub_pos.mpr (show (s : ℝ) < t from hst))
    (sub_pos.mpr (show (x : ℝ) < y from h))
  nlinarith only [hs]

/-- The first time on a compact interval that a continuous function reaches a closed
set, starting outside the set and ending in it. -/
theorem Continuous.exists_first_mem_closed {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) {K : Set X}
    (hK : IsClosed K) (ha : f a ∉ K) (hb : f b ∈ K) :
    ∃ s ∈ Set.Ioc a b, f s ∈ K ∧ ∀ t ∈ Set.Ico a s, f t ∉ K := by
  let T := Set.Icc a b ∩ f ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hK.preimage hf)
  obtain ⟨s, ⟨hs, hhit⟩, hmin⟩ := hT.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hs' : a < s := hs.1.lt_of_ne fun h => ha (h.symm ▸ hhit)
  exact ⟨s, ⟨hs', hs.2⟩, hhit, fun t ht h => ht.2.not_ge
    (hmin ⟨⟨ht.1, ht.2.le.trans hs.2⟩, h⟩)⟩

open Set in
/-- The last time on a compact interval at which a continuous real function
reaches a level, starting at or below it and ending strictly above it. -/
theorem Continuous.exists_last_level_before {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : f a ≤ r) (hb : r < f b) :
    ∃ t ∈ Ico a b, f t = r ∧ ∀ u ∈ Ioc t b, r < f u := by
  let sublevel := Icc a b ∩ f ⁻¹' Iic r
  have hc : IsCompact sublevel := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨t, ⟨⟨hta, htb⟩, ht⟩, greatest⟩ := hc.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hbefore : t < b := htb.lt_of_ne (fun he => hb.not_ge (he ▸ ht))
  have hafter (u : ℝ) (hu : u ∈ Ioc t b) : r < f u := by
    exact lt_of_not_ge (fun he => hu.1.not_ge (greatest ⟨⟨hta.trans hu.1.le, hu.2⟩, he⟩))
  refine ⟨t, ⟨hta, hbefore⟩, le_antisymm ht (le_of_not_gt fun hlt => ?_), hafter⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc htb hf.continuousOn ⟨hlt.le, hb.le⟩
  have hut : t < u := hu.1.lt_of_ne (fun h => hlt.ne (h.symm ▸ he))
  exact (hafter u ⟨hut, hu.2⟩).ne he.symm

open Set in
/-- The first time on a compact interval at which a continuous real function
reaches a level, starting strictly above it and ending at or below it. -/
theorem Continuous.exists_first_level_after {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : r < f a) (hb : f b ≤ r) :
    ∃ t ∈ Ioc a b, f t = r ∧ ∀ u ∈ Ico a t, r < f u := by
  obtain ⟨t, ht, he, hafter⟩ := (hf.comp continuous_neg).exists_last_level_before
    (neg_le_neg hab) (by simpa using hb) (by simpa using ha)
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using he, fun u hu => by
    simpa using hafter (-u) ⟨by linarith [hu.2], neg_le_neg hu.1⟩⟩

open Set in
/-- The first contact with a sphere of a path starting inside the ball and
ending on the sphere or outside it. -/
theorem Path.exists_first_sphere_contact {X : Type*} [PseudoMetricSpace X]
    {a b c : X} (p : Path a b) {r : ℝ} (ha : dist a c < r) (hb : r ≤ dist b c) :
    ∃ t : unitInterval, t ≠ 0 ∧ dist (p t) c = r ∧
      ∀ s : unitInterval, s < t → dist (p s) c < r := by
  have hf : Continuous (fun u : ℝ => -dist (p.extend u) c) :=
    (p.continuous_extend.dist continuous_const).neg
  obtain ⟨u, hu, he, hpre⟩ := hf.exists_first_level_after (r := -r) zero_le_one
    (by simpa only [Path.extend_zero] using neg_lt_neg ha)
    (by simpa only [Path.extend_one] using neg_le_neg hb)
  let t : unitInterval := ⟨u, hu.1.le, hu.2⟩
  refine ⟨t, fun h => hu.1.ne' (congrArg Subtype.val h), ?_, fun s hs => ?_⟩
  · rw [p.extend_apply t.property] at he
    exact neg_injective he
  · have hlt := hpre (s : ℝ) ⟨s.property.1, hs⟩
    rw [p.extend_apply s.property] at hlt
    exact neg_lt_neg_iff.mp hlt

open Set in
/-- The last contact with a sphere of a path starting in the closed ball
and ending outside it. -/
theorem Path.exists_last_sphere_contact {X : Type*} [PseudoMetricSpace X]
    {a b c : X} (p : Path a b) {r : ℝ} (ha : dist a c ≤ r) (hb : r < dist b c) :
    ∃ t : unitInterval, t < 1 ∧ dist (p t) c = r ∧
      ∀ s : unitInterval, t < s → r < dist (p s) c := by
  have hf : Continuous (fun u : ℝ => dist (p.extend u) c) :=
    p.continuous_extend.dist continuous_const
  obtain ⟨u, hu, he, hpost⟩ := hf.exists_last_level_before zero_le_one
    (by simpa only [Path.extend_zero] using ha)
    (by simpa only [Path.extend_one] using hb)
  let t : unitInterval := ⟨u, hu.1, hu.2.le⟩
  refine ⟨t, hu.2, ?_, fun s hs => ?_⟩
  · rw [p.extend_apply t.property] at he
    exact he
  · simpa only [p.extend_apply s.property] using hpost (s : ℝ) ⟨hs, s.property.2⟩

open Set in
/-- A path from inside a closed ball to a point outside can be stopped on the
sphere, with its entire initial portion staying in the closed ball. -/
theorem JoinedIn.exists_joinedIn_closedBall_sphere {X : Type*} [PseudoMetricSpace X]
    {U : Set X} {x y c : X} {r : ℝ} (h : JoinedIn U x y)
    (hx : dist x c ≤ r) (hy : r < dist y c) :
    ∃ w ∈ Metric.sphere c r, JoinedIn (U ∩ Metric.closedBall c r) x w := by
  rcases hx.eq_or_lt with he | hx
  · exact ⟨x, Metric.mem_sphere.mpr he,
      JoinedIn.refl ⟨h.source_mem, Metric.mem_closedBall.mpr he.le⟩⟩
  let p := h.somePath
  obtain ⟨s, _, hdist, hpre⟩ := p.exists_first_sphere_contact hx hy.le
  let q := (p.subpath 0 s).cast p.source.symm rfl
  refine ⟨p s, Metric.mem_sphere.mpr hdist, ⟨q, fun u => ?_⟩⟩
  have hm : q u ∈ range ((p.subpath 0 s).cast p.source.symm rfl) := mem_range_self u
  rw [Path.cast_coe, Path.range_subpath_of_le p 0 s s.property.1] at hm
  obtain ⟨w, hw, heq⟩ := hm
  change p w = q u at heq
  rw [← heq]
  refine ⟨h.somePath_mem w, Metric.mem_closedBall.mpr ?_⟩
  rcases hw.2.eq_or_lt with rfl | hlt
  · exact hdist.le
  · exact (hpre w hlt).le

/-- A continuous prefix avoiding a set can reach a point in any open neighborhood
of its terminal value while still avoiding the set. -/
theorem Continuous.exists_joinedIn_near_end {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a < b) {K U : Set X}
    (hprefix : ∀ t ∈ Set.Ico a b, f t ∉ K) (hU : IsOpen U) (hb : f b ∈ U) :
    ∃ w ∈ U, JoinedIn Kᶜ (f a) w := by
  have hcl : b ∈ closure (Set.Ico a b) := by
    rw [closure_Ico hab.ne]
    exact ⟨hab.le, le_rfl⟩
  obtain ⟨t, ht, htab⟩ := mem_closure_iff.mp hcl (f ⁻¹' U) (hU.preimage hf) hb
  have hp : IsPathConnected (f '' Set.Ico a b) :=
    ((convex_Ico a b).isPathConnected ⟨a, le_rfl, hab⟩).image hf
  have hj := hp.joinedIn (f a) ⟨a, ⟨le_rfl, hab⟩, rfl⟩ (f t) ⟨t, htab, rfl⟩
  exact ⟨f t, ht, hj.mono (by rintro _ ⟨u, hu, rfl⟩; exact hprefix u hu)⟩

open Set Filter Topology in
/-- **The first-exit-time argument.** Let `f` be continuous on `[0, ∞)` with `f 0 ≤ δ`. If, for
every `T ≥ 0`, `f ≤ δ` on `[0, T]` implies `f T < δ`, then `f t < δ` for every `t ≥ 0`.

Otherwise the first time `τ` with `δ ≤ f τ` has `f ≤ δ` on `[0, τ]` by continuity, and the
hypothesis gives `f τ < δ`. -/
theorem ContinuousOn.lt_of_firstExit {f : ℝ → ℝ} {δ : ℝ} (hf : ContinuousOn f (Ici 0))
    (h0 : f 0 ≤ δ) (hstep : ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, f s ≤ δ) → f T < δ) {t : ℝ}
    (ht : 0 ≤ t) : f t < δ := by
  by_contra! hft
  have hK : IsClosed (Icc 0 t ∩ f ⁻¹' Ici δ) :=
    (hf.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbdd : BddBelow (Icc 0 t ∩ f ⁻¹' Ici δ) := ⟨0, fun s hs => hs.1.1⟩
  have hτ := hK.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hft⟩ hbdd
  set τ := sInf (Icc 0 t ∩ f ⁻¹' Ici δ)
  have hbelow : ∀ s ∈ Icc 0 τ, s < τ → f s < δ := fun s hs hsτ => by
    by_contra! h
    exact (csInf_le hbdd ⟨⟨hs.1, hs.2.trans hτ.1.2⟩, h⟩).not_gt hsτ
  have hτδ : f τ ≤ δ := by
    rcases hτ.1.1.eq_or_lt with h | h
    · exact h ▸ h0
    · have hc : Tendsto f (𝓝[<] τ) (𝓝 (f τ)) :=
        ((hf τ hτ.1.1).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h))).tendsto
      refine le_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsLT h] with s hs using (hbelow s ⟨hs.1.le, hs.2.le⟩ hs.2).le
  refine (hstep τ hτ.1.1 fun s hs => ?_).not_ge hτ.2
  rcases hs.2.eq_or_lt with h | h
  · exact h ▸ hτδ
  · exact (hbelow s hs h).le
