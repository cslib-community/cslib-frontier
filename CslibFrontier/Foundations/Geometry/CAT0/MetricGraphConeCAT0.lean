/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Geodesic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Maps
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.NearVertex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berestovskii Euclidean Cone over Metric Graphs as a Complete CAT(0) Space

Given a finite simple graph `G` on `V` and a uniform positive edge length `ℓ > 0`, this module
constructs the Euclidean cone `Cslib.CAT0.MetricGraphCone G ℓ hℓ` over the continuous metric
realization of `G` ([Bridson and Haefliger, Definition I.5.6, Proposition I.5.9,
Theorem II.3.14][BridsonHaefliger1999]). Isolated vertices are included as singleton connected
components, and distinct connected components are placed at angular distance `π`, meeting at the
cone apex.

Whenever every simple cycle in `G` has combinatorial length `k` satisfying `2 * π ≤ k * ℓ`,
Berestovskii's cone theorem shows that `MetricGraphCone G ℓ hℓ` satisfies completeness and the
Bruhat–Tits CN midpoint inequality (`Cslib.CompleteCAT0Space`).

## Main definitions

* `Cslib.CAT0.MetricGraphCone`: the Euclidean cone over the uniform-edge-length-`ℓ` metric
  realization of a simple graph `G`.
* `Cslib.CAT0.instMetricSpaceMetricGraphCone`: metric space structure on `MetricGraphCone G ℓ hℓ`
  for `[Finite V]`.
* `Cslib.CAT0.MetricGraphCone.ofVertex`: canonical ray embedding `(v, r) ↦ [v, r]` of graph
  vertices into `MetricGraphCone G ℓ hℓ` (mapping `r ≤ 0` to the cone apex).

## Main results

* `Cslib.CAT0.MetricGraphCone.dist_ofVertex`: exact Euclidean-cone law of cosines between vertex
  ray points in `MetricGraphCone G ℓ hℓ`.
* `Cslib.CAT0.completeCAT0Space_metricGraphCone`: if every simple cycle `p` in `G` satisfies
  `2 * π ≤ p.length * ℓ`, then `MetricGraphCone G ℓ hℓ` is a `Cslib.CompleteCAT0Space`.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*][BridsonHaefliger1999]
-/

open scoped unitInterval

namespace Cslib.CAT0

universe u

/-! ### 1. Euclidean-cone law of cosines and triangle inequality -/

section ConeAlgebra

private noncomputable def coneFormula (r s θ : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)

private lemma radicand_ge_sq_sub {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    (r - s) ^ 2 ≤ r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
  nlinarith [Real.cos_le_one θ, mul_nonneg hr hs]

private lemma radicand_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ :=
  (sq_nonneg (r - s)).trans (radicand_ge_sq_sub hr hs θ)

private lemma coneFormula_sq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    coneFormula r s θ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ :=
  Real.sq_sqrt (radicand_nonneg hr hs θ)

private lemma abs_sub_le_coneFormula {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    |r - s| ≤ coneFormula r s θ := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (radicand_ge_sq_sub hr hs θ)

private lemma coneFormula_zero_left {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    coneFormula 0 s θ = s := by
  unfold coneFormula
  rw [show (0 : ℝ) ^ 2 + s ^ 2 - 2 * 0 * s * Real.cos θ = s ^ 2 by ring, Real.sqrt_sq hs]

private lemma coneFormula_zero_right {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    coneFormula r 0 θ = r := by
  unfold coneFormula
  rw [show r ^ 2 + (0 : ℝ) ^ 2 - 2 * r * 0 * Real.cos θ = r ^ 2 by ring, Real.sqrt_sq hr]

private lemma coneFormula_self (r : ℝ) : coneFormula r r 0 = 0 := by
  unfold coneFormula
  rw [Real.cos_zero, show r ^ 2 + r ^ 2 - 2 * r * r * 1 = 0 by ring, Real.sqrt_zero]

private lemma coneFormula_comm (r s θ : ℝ) : coneFormula r s θ = coneFormula s r θ := by
  unfold coneFormula
  ring_nf

private lemma cos_eq_one_iff_eq_zero_of_Icc {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    Real.cos θ = 1 ↔ θ = 0 := by
  refine ⟨fun hc => ?_, fun h => h ▸ Real.cos_zero⟩
  by_contra hne
  have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hne)
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, hπ⟩ hpos
  rw [Real.cos_zero] at hlt
  linarith

private lemma coneFormula_mono_angle {r s α β : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Real.pi) :
    coneFormula r s α ≤ coneFormula r s β :=
  Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_cos_of_nonneg_of_le_pi hα hβ hαβ, mul_nonneg hr hs])

private lemma euclid2_triangle (ax ay bx by_ : ℝ) :
    Real.sqrt ((ax + bx) ^ 2 + (ay + by_) ^ 2) ≤
      Real.sqrt (ax ^ 2 + ay ^ 2) + Real.sqrt (bx ^ 2 + by_ ^ 2) := by
  let A := Real.sqrt (ax ^ 2 + ay ^ 2)
  let B := Real.sqrt (bx ^ 2 + by_ ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ax ^ 2 + ay ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = bx ^ 2 + by_ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : ax * bx + ay * by_ ≤ A * B := by
    rcases le_or_gt (ax * bx + ay * by_) 0 with hle | _
    · exact hle.trans (mul_nonneg hA hB)
    · have hsq : (ax * bx + ay * by_) ^ 2 ≤ (A * B) ^ 2 := by
        rw [mul_pow, hA2, hB2]
        nlinarith [sq_nonneg (ax * by_ - ay * bx)]
      nlinarith [mul_nonneg hA hB]
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg hA hB, by nlinarith⟩

private lemma coneFormula_add_angle_le (r₁ r₂ r₃ α β : ℝ) :
    coneFormula r₁ r₃ (α + β) ≤ coneFormula r₁ r₂ α + coneFormula r₂ r₃ β := by
  have h1 : (r₁ * Real.cos α - r₂) ^ 2 + (-r₁ * Real.sin α) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos α := by
    nlinarith [Real.cos_sq_add_sin_sq α]
  have h2 : (r₂ - r₃ * Real.cos β) ^ 2 + (-r₃ * Real.sin β) ^ 2 =
      r₂ ^ 2 + r₃ ^ 2 - 2 * r₂ * r₃ * Real.cos β := by
    nlinarith [Real.cos_sq_add_sin_sq β]
  have h3 : ((r₁ * Real.cos α - r₂) + (r₂ - r₃ * Real.cos β)) ^ 2 +
      (-r₁ * Real.sin α + -r₃ * Real.sin β) ^ 2 =
      r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos (α + β) := by
    rw [Real.cos_add]
    nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]
  unfold coneFormula
  rw [← h1, ← h2, ← h3]
  exact euclid2_triangle _ _ _ _

private lemma coneFormula_triangle {r₁ r₂ r₃ θ₁₂ θ₂₃ θ₁₃ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    (h12_0 : 0 ≤ θ₁₂) (h12_π : θ₁₂ ≤ Real.pi)
    (_h23_0 : 0 ≤ θ₂₃) (h23_π : θ₂₃ ≤ Real.pi)
    (h13_0 : 0 ≤ θ₁₃) (h13_π : θ₁₃ ≤ Real.pi)
    (htri : θ₁₃ ≤ θ₁₂ + θ₂₃) :
    coneFormula r₁ r₃ θ₁₃ ≤ coneFormula r₁ r₂ θ₁₂ + coneFormula r₂ r₃ θ₂₃ := by
  let α := min θ₁₂ (Real.pi - θ₂₃)
  have hα0 : 0 ≤ α := le_min h12_0 (sub_nonneg.mpr h23_π)
  have hα12 : α ≤ θ₁₂ := min_le_left _ _
  have hsum_le : α + θ₂₃ ≤ Real.pi := by linarith [min_le_right θ₁₂ (Real.pi - θ₂₃)]
  have h13_le : θ₁₃ ≤ α + θ₂₃ := by
    rcases min_choice θ₁₂ (Real.pi - θ₂₃) with hα | hα <;> dsimp only [α] <;> rw [hα] <;> linarith
  calc coneFormula r₁ r₃ θ₁₃
      ≤ coneFormula r₁ r₃ (α + θ₂₃) := coneFormula_mono_angle hr₁ hr₃ h13_0 h13_le hsum_le
    _ ≤ coneFormula r₁ r₂ α + coneFormula r₂ r₃ θ₂₃ := coneFormula_add_angle_le r₁ r₂ r₃ α θ₂₃
    _ ≤ coneFormula r₁ r₂ θ₁₂ + coneFormula r₂ r₃ θ₂₃ := by
        linarith [coneFormula_mono_angle hr₁ hr₂ hα0 hα12 h12_π]

end ConeAlgebra

/-! ### 2. Connected components, induced metric graphs, and truncated base metric -/

section BaseSpace

private abbrev compVert {V : Type u} (G : SimpleGraph V) (c : G.ConnectedComponent) : Type u :=
  { v : V // G.connectedComponentMk v = c }

private instance instFiniteCompVert {V : Type u} [Finite V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) : Finite (compVert G c) :=
  Subtype.finite

private def compGraph {V : Type u} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    SimpleGraph (compVert G c) :=
  G.induce { v : V | G.connectedComponentMk v = c }

private lemma compGraph_connected {V : Type u} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (compGraph G c).Connected := by
  have hne : Nonempty (compVert G c) := by
    obtain ⟨v, rfl⟩ := Quot.exists_rep c
    exact ⟨⟨v, rfl⟩⟩
  refine ⟨fun u v => ?_⟩
  have hr : G.Reachable u.val v.val :=
    SimpleGraph.ConnectedComponent.exact (u.property.trans v.property.symm)
  obtain ⟨p⟩ := hr
  exact ⟨p.induce { w : V | G.connectedComponentMk w = c } fun w hw => by
    have hrw : G.Reachable u.val w := p.reachable_of_mem_support p.start_mem_support hw
    exact (SimpleGraph.ConnectedComponent.sound hrw).symm.trans u.property⟩

private noncomputable def compWeightedGraph {V : Type u} (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (c : G.ConnectedComponent) :
    SimpleGraph.WeightedGraph (compVert G c) where
  graph := compGraph G c
  weight _ := ℓ
  weight_pos _ _ _ := hℓ
  connected := compGraph_connected G c

private lemma walkLength_const {U : Type u} {H : SimpleGraph U} (ℓ : ℝ) {a b : U}
    (p : H.Walk a b) : SimpleGraph.walkLength (fun _ => ℓ) p = (p.length : ℝ) * ℓ := by
  induction p with
  | nil => simp only [SimpleGraph.walkLength_nil, SimpleGraph.Walk.length_nil, Nat.cast_zero,
      zero_mul]
  | cons _ _ ih =>
    rw [SimpleGraph.walkLength_cons, ih, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private def liftCompWalk {V : Type u} {G : SimpleGraph V} {c : G.ConnectedComponent} :
    ∀ {a b : V} (ha : G.connectedComponentMk a = c) (hb : G.connectedComponentMk b = c),
      G.Walk a b → (compGraph G c).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil => .nil
  | x, _, ha, hb, .cons (v := w) h q =>
    let hw : G.connectedComponentMk w = c :=
      (SimpleGraph.ConnectedComponent.sound h.reachable).symm.trans ha
    SimpleGraph.Walk.cons (h := (show (compGraph G c).Adj ⟨x, ha⟩ ⟨w, hw⟩ from h))
      (liftCompWalk hw hb q)

private lemma liftCompWalk_length {V : Type u} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {a b : V} (ha : G.connectedComponentMk a = c) (hb : G.connectedComponentMk b = c)
    (p : G.Walk a b) : (liftCompWalk ha hb p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [liftCompWalk]
    rw [SimpleGraph.Walk.length_cons, ih, SimpleGraph.Walk.length_cons]

private lemma compGraph_girth {V : Type u} {G : SimpleGraph V} {ℓ : ℝ}
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (c : G.ConnectedComponent) (u : compVert G c) (p : (compGraph G c).Walk u u)
    (hp : p.IsCycle) : 2 * Real.pi ≤ (p.length : ℝ) * ℓ := by
  let emb : compGraph G c ↪g G := SimpleGraph.Embedding.induce _
  have hcyc : (p.map emb.toHom).IsCycle := SimpleGraph.Walk.IsCycle.map emb.injective hp
  have hlen : (p.map emb.toHom).length = p.length := SimpleGraph.Walk.length_map _ _
  exact hlen ▸ hgirth u.val (p.map emb.toHom) hcyc

private lemma dist_compVertex {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (c : G.ConnectedComponent) (u v : compVert G c) :
    dist (SimpleGraph.MetricGraph.vertex u :
          SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c))
         (SimpleGraph.MetricGraph.vertex v) =
      ((G.edist u.val v.val).toNat : ℝ) * ℓ := by
  rw [SimpleGraph.MetricGraph.dist_vertex]
  change SimpleGraph.vertexDist (compGraph G c) (fun _ => ℓ) u v = _
  have hw0 : ∀ ⦃a b : compVert G c⦄, (compGraph G c).Adj a b → 0 ≤ (fun _ => ℓ) s(a, b) :=
    fun _ _ _ => hℓ.le
  have hrG : G.Reachable u.val v.val :=
    SimpleGraph.ConnectedComponent.exact (u.property.trans v.property.symm)
  have hne_top : G.edist u.val v.val ≠ ⊤ := by
    obtain ⟨p⟩ := hrG
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (SimpleGraph.edist_le p)
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hptoNat : p.length = (G.edist u.val v.val).toNat := by
    rw [← hp]
    rfl
  refine le_antisymm ?_ ?_
  · let p' := liftCompWalk u.property v.property p
    calc SimpleGraph.vertexDist (compGraph G c) (fun _ => ℓ) u v
        ≤ SimpleGraph.walkLength (fun _ => ℓ) p' := SimpleGraph.vertexDist_le hw0 p'
      _ = (p'.length : ℝ) * ℓ := walkLength_const ℓ p'
      _ = ((G.edist u.val v.val).toNat : ℝ) * ℓ := by rw [liftCompWalk_length, hptoNat]
  · obtain ⟨q, -, hq⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      (G := compGraph G c) (w := fun _ => ℓ) hw0 ((compGraph_connected G c) u v)
    rw [← hq, walkLength_const]
    let emb : compGraph G c ↪g G := SimpleGraph.Embedding.induce _
    have hed : G.edist u.val v.val ≤ ((q.map emb.toHom).length : ℕ∞) :=
      SimpleGraph.edist_le (q.map emb.toHom)
    rw [SimpleGraph.Walk.length_map] at hed
    have hnat : (G.edist u.val v.val).toNat ≤ q.length :=
      (ENat.toNat_le_toNat hed (ENat.natCast_ne_top q.length)).trans_eq rfl
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) hℓ.le

private structure ConeBase {V : Type u} (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : Type u where
  comp : G.ConnectedComponent
  pt : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ comp)

private noncomputable def baseDist {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (p q : ConeBase G ℓ hℓ) : ℝ :=
  @dite ℝ (p.comp = q.comp) (Classical.propDecidable _)
    (fun h => min Real.pi (dist (h ▸ p.pt) q.pt))
    (fun _ => Real.pi)

private lemma baseDist_same {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (c : G.ConnectedComponent)
    (x y : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)) :
    baseDist G ℓ hℓ ⟨c, x⟩ ⟨c, y⟩ = min Real.pi (dist x y) := by
  unfold baseDist
  exact dite_eq_left rfl

private lemma baseDist_of_ne {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) {p q : ConeBase G ℓ hℓ} (h : p.comp ≠ q.comp) :
    baseDist G ℓ hℓ p q = Real.pi := by
  unfold baseDist
  exact dite_eq_right h

private lemma baseDist_nonneg {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (p q : ConeBase G ℓ hℓ) : 0 ≤ baseDist G ℓ hℓ p q := by
  rcases p with ⟨c₁, x₁⟩
  rcases q with ⟨c₂, x₂⟩
  by_cases h : c₁ = c₂
  · subst h
    rw [baseDist_same]
    exact le_min Real.pi_pos.le dist_nonneg
  · rw [baseDist_of_ne G ℓ hℓ (p := ⟨c₁, x₁⟩) (q := ⟨c₂, x₂⟩) h]
    exact Real.pi_pos.le

private lemma baseDist_le_pi {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (p q : ConeBase G ℓ hℓ) : baseDist G ℓ hℓ p q ≤ Real.pi := by
  rcases p with ⟨c₁, x₁⟩
  rcases q with ⟨c₂, x₂⟩
  by_cases h : c₁ = c₂
  · subst h
    rw [baseDist_same]
    exact min_le_left _ _
  · rw [baseDist_of_ne G ℓ hℓ (p := ⟨c₁, x₁⟩) (q := ⟨c₂, x₂⟩) h]

private theorem baseDist_comm {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (p q : ConeBase G ℓ hℓ) : baseDist G ℓ hℓ p q = baseDist G ℓ hℓ q p := by
  rcases p with ⟨c₁, x₁⟩
  rcases q with ⟨c₂, x₂⟩
  by_cases h : c₁ = c₂
  · subst h
    rw [baseDist_same, baseDist_same, dist_comm]
  · rw [baseDist_of_ne G ℓ hℓ (p := ⟨c₁, x₁⟩) (q := ⟨c₂, x₂⟩) h,
      baseDist_of_ne G ℓ hℓ (p := ⟨c₂, x₂⟩) (q := ⟨c₁, x₁⟩) (Ne.symm h)]

private theorem baseDist_triangle {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (p q r : ConeBase G ℓ hℓ) :
    baseDist G ℓ hℓ p r ≤ baseDist G ℓ hℓ p q + baseDist G ℓ hℓ q r := by
  rcases p with ⟨c₁, x₁⟩
  rcases q with ⟨c₂, x₂⟩
  rcases r with ⟨c₃, x₃⟩
  by_cases h12 : c₁ = c₂
  · subst h12
    by_cases h23 : c₁ = c₃
    · subst h23
      rw [baseDist_same, baseDist_same, baseDist_same]
      rcases le_total Real.pi (dist x₁ x₂) with h1 | h1 <;>
        rcases le_total Real.pi (dist x₂ x₃) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
        linarith [min_le_left Real.pi (dist x₁ x₃), Real.pi_pos]
      · rw [min_eq_left h1, min_eq_right h2]
        linarith [min_le_left Real.pi (dist x₁ x₃), dist_nonneg (x := x₂) (y := x₃)]
      · rw [min_eq_right h1, min_eq_left h2]
        linarith [min_le_left Real.pi (dist x₁ x₃), dist_nonneg (x := x₁) (y := x₂)]
      · rw [min_eq_right h1, min_eq_right h2]
        exact (min_le_right Real.pi (dist x₁ x₃)).trans (dist_triangle x₁ x₂ x₃)
    · rw [baseDist_of_ne G ℓ hℓ (p := ⟨c₁, x₂⟩) (q := ⟨c₃, x₃⟩) h23]
      linarith [baseDist_le_pi G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₃, x₃⟩,
        baseDist_nonneg G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₁, x₂⟩]
  · rw [baseDist_of_ne G ℓ hℓ (p := ⟨c₁, x₁⟩) (q := ⟨c₂, x₂⟩) h12]
    linarith [baseDist_le_pi G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₃, x₃⟩,
      baseDist_nonneg G ℓ hℓ ⟨c₂, x₂⟩ ⟨c₃, x₃⟩]

private theorem eq_of_baseDist_eq_zero {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ)
    (hℓ : 0 < ℓ) {p q : ConeBase G ℓ hℓ} (h0 : baseDist G ℓ hℓ p q = 0) : p = q := by
  rcases p with ⟨c₁, x₁⟩
  rcases q with ⟨c₂, x₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [baseDist_same] at h0
    have hd0 : dist x₁ x₂ = 0 := by
      rcases min_choice Real.pi (dist x₁ x₂) with hm | hm
      · linarith [Real.pi_pos]
      · linarith
    rw [eq_of_dist_eq_zero hd0]
  · rw [baseDist_of_ne G ℓ hℓ (p := ⟨c₁, x₁⟩) (q := ⟨c₂, x₂⟩) hc] at h0
    linarith [Real.pi_pos]

private noncomputable instance instMetricSpaceConeBase {V : Type u} [Finite V]
    (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : MetricSpace (ConeBase G ℓ hℓ) where
  dist := baseDist G ℓ hℓ
  dist_self p := by
    rcases p with ⟨c, x⟩
    rw [baseDist_same, dist_self, min_eq_right Real.pi_pos.le]
  dist_comm := baseDist_comm G ℓ hℓ
  dist_triangle := baseDist_triangle G ℓ hℓ
  eq_of_dist_eq_zero := eq_of_baseDist_eq_zero G ℓ hℓ

private lemma dist_coneBase_same {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (c : G.ConnectedComponent)
    (x y : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)) :
    dist (ConeBase.mk c x) (ConeBase.mk c y) = min Real.pi (dist x y) :=
  baseDist_same G ℓ hℓ c x y

private lemma dist_coneBase_eq_of_lt_pi {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (c : G.ConnectedComponent)
    {x y : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)}
    (h : dist (ConeBase.mk c x) (ConeBase.mk c y) < Real.pi) :
    dist (ConeBase.mk c x) (ConeBase.mk c y) = dist x y := by
  have hm : min Real.pi (dist x y) < Real.pi := (dist_coneBase_same G ℓ hℓ c x y) ▸ h
  have hlt : dist x y < Real.pi := by
    by_contra hge
    rw [min_eq_left (not_lt.mp hge)] at hm
    exact lt_irrefl _ hm
  exact (dist_coneBase_same G ℓ hℓ c x y).trans (min_eq_right hlt.le)

private lemma dist_coneBase_of_ne {V : Type u} [Finite V] (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) {p q : ConeBase G ℓ hℓ} (h : p.comp ≠ q.comp) :
    dist p q = Real.pi :=
  baseDist_of_ne G ℓ hℓ h

private noncomputable instance instCompactSpaceConeBase {V : Type u} [Finite V]
    (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : CompactSpace (ConeBase G ℓ hℓ) := by
  have hfinC : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let inComp (c : G.ConnectedComponent) :
      SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c) → ConeBase G ℓ hℓ :=
    fun x => ⟨c, x⟩
  have hcont (c : G.ConnectedComponent) : Continuous (inComp c) := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_coneBase_same]
    exact (min_le_right Real.pi (dist y x)).trans_lt hy
  have huniv : (Set.univ : Set (ConeBase G ℓ hℓ)) =
      ⋃ c ∈ (Set.univ : Set G.ConnectedComponent), Set.range (inComp c) := by
    ext p
    exact ⟨fun _ => Set.mem_iUnion₂.mpr ⟨p.comp, Set.mem_univ _, p.pt, rfl⟩,
      fun _ => Set.mem_univ _⟩
  rw [← isCompact_univ_iff, huniv]
  exact Set.finite_univ.isCompact_biUnion fun c _ => isCompact_range (hcont c)

end BaseSpace

/-! ### 3. Metric space and completeness on the Euclidean cone -/

section ConeCarrierDef

private inductive ConeCarrier {V : Type u} (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : Type u
  | apex : ConeCarrier G ℓ hℓ
  | ray (base : ConeBase G ℓ hℓ) (rad : ℝ) (rad_pos : 0 < rad) : ConeCarrier G ℓ hℓ

private def coneRad {V : Type u} {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ} :
    ConeCarrier G ℓ hℓ → ℝ
  | .apex => 0
  | .ray _ r _ => r

private lemma coneRad_nonneg {V : Type u} {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (x : ConeCarrier G ℓ hℓ) : 0 ≤ coneRad x := by
  cases x with
  | apex => exact le_rfl
  | ray _ _ hr => exact hr.le

private noncomputable def coneAng {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ} :
    ConeCarrier G ℓ hℓ → ConeCarrier G ℓ hℓ → ℝ
  | .apex, .apex => 0
  | .ray p _ _, .ray q _ _ => dist p q
  | _, _ => Real.pi

private lemma coneAng_nonneg {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (x y : ConeCarrier G ℓ hℓ) : 0 ≤ coneAng x y := by
  cases x <;> cases y
  · exact le_rfl
  · exact Real.pi_pos.le
  · exact Real.pi_pos.le
  · exact dist_nonneg

private lemma coneAng_le_pi {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (x y : ConeCarrier G ℓ hℓ) : coneAng x y ≤ Real.pi := by
  cases x <;> cases y
  · exact Real.pi_pos.le
  · exact le_rfl
  · exact le_rfl
  · exact baseDist_le_pi G ℓ hℓ _ _

private lemma coneAng_comm {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (x y : ConeCarrier G ℓ hℓ) : coneAng x y = coneAng y x := by
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · exact dist_comm _ _

private lemma coneAng_triangle {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (x y z : ConeCarrier G ℓ hℓ) : coneAng x z ≤ coneAng x y + coneAng y z := by
  cases x with
  | apex =>
    cases y with
    | apex =>
      cases z <;> simp only [coneAng] <;> linarith
    | ray q _ _ =>
      cases z with
      | apex =>
        simp only [coneAng]
        linarith [Real.pi_pos]
      | ray r _ _ =>
        simp only [coneAng]
        linarith [dist_nonneg (x := q) (y := r)]
  | ray p _ _ =>
    cases y with
    | apex =>
      cases z with
      | apex =>
        simp only [coneAng]
        linarith [Real.pi_pos]
      | ray r _ _ =>
        simp only [coneAng]
        have hle : dist p r ≤ Real.pi := baseDist_le_pi G ℓ hℓ p r
        linarith [Real.pi_pos]
    | ray q _ _ =>
      cases z with
      | apex =>
        simp only [coneAng]
        linarith [dist_nonneg (x := p) (y := q)]
      | ray r _ _ =>
        simp only [coneAng]
        exact dist_triangle p q r

private noncomputable def coneDist {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (x y : ConeCarrier G ℓ hℓ) : ℝ :=
  coneFormula (coneRad x) (coneRad y) (coneAng x y)

private theorem coneDist_self {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (x : ConeCarrier G ℓ hℓ) : coneDist G ℓ hℓ x x = 0 := by
  cases x with
  | apex => exact coneFormula_self 0
  | ray p r _ =>
    change coneFormula r r (dist p p) = 0
    rw [dist_self]
    exact coneFormula_self r

private theorem eq_of_coneDist_eq_zero {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ)
    (hℓ : 0 < ℓ) {x y : ConeCarrier G ℓ hℓ} (h0 : coneDist G ℓ hℓ x y = 0) : x = y := by
  have hrad : coneRad x = coneRad y := by
    have habs := (abs_sub_le_coneFormula (coneRad_nonneg x) (coneRad_nonneg y)
      (coneAng x y)).trans_eq h0
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))
  cases x with
  | apex =>
    cases y with
    | apex => rfl
    | ray _ r₂ hr₂ =>
      simp only [coneRad] at hrad
      linarith
  | ray p r₁ hr₁ =>
    cases y with
    | apex =>
      simp only [coneRad] at hrad
      linarith
    | ray q r₂ hr₂ =>
      simp only [coneRad] at hrad
      subst hrad
      have hsq : coneFormula r₁ r₁ (dist p q) ^ 2 = 0 := by
        change coneDist G ℓ hℓ (.ray p r₁ hr₁) (.ray q r₁ hr₂) ^ 2 = 0
        rw [h0, sq, zero_mul]
      rw [coneFormula_sq hr₁.le hr₁.le] at hsq
      have hcos : Real.cos (dist p q) = 1 := by
        have hrpos : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁
        nlinarith
      have hd0 : dist p q = 0 :=
        (cos_eq_one_iff_eq_zero_of_Icc dist_nonneg (baseDist_le_pi G ℓ hℓ p q)).mp hcos
      cases eq_of_dist_eq_zero hd0
      rfl

private noncomputable instance instMetricSpaceConeCarrier {V : Type u} [Finite V]
    (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : MetricSpace (ConeCarrier G ℓ hℓ) where
  dist := coneDist G ℓ hℓ
  dist_self := coneDist_self G ℓ hℓ
  dist_comm x y := by unfold coneDist; rw [coneAng_comm, coneFormula_comm]
  dist_triangle x y z :=
    coneFormula_triangle (coneRad_nonneg x) (coneRad_nonneg y) (coneRad_nonneg z)
      (coneAng_nonneg x y) (coneAng_le_pi x y)
      (coneAng_nonneg y z) (coneAng_le_pi y z)
      (coneAng_nonneg x z) (coneAng_le_pi x z)
      (coneAng_triangle x y z)
  eq_of_dist_eq_zero := eq_of_coneDist_eq_zero G ℓ hℓ

private lemma tendsto_coneCarrier_apex {V : Type u} [Finite V]
    (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) {u : ℕ → ConeCarrier G ℓ hℓ}
    (hrLim : Filter.Tendsto (fun n => coneRad (u n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds (.apex : ConeCarrier G ℓ hℓ)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrLim) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hdist_apex : dist (u n) (.apex : ConeCarrier G ℓ hℓ) = coneRad (u n) :=
    coneFormula_zero_right (coneRad_nonneg (u n)) _
  rw [hdist_apex]
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (coneRad_nonneg (u n))] at h1
  exact h1

private lemma tendsto_coneCarrier_ray_subseq {V : Type u} [Finite V]
    (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ)
    {u : ℕ → ConeCarrier G ℓ hℓ} {p₀ pLim : ConeBase G ℓ hℓ} {rLim : ℝ} (hr_pos : 0 < rLim)
    {φ : ℕ → ℕ}
    (hrad_sub : Filter.Tendsto (fun k => coneRad (u (φ k))) Filter.atTop (nhds rLim))
    (hφ_lim : Filter.Tendsto
      (fun k => match u (φ k) with | .apex => p₀ | .ray p _ _ => p)
      Filter.atTop (nhds pLim)) :
    Filter.Tendsto (u ∘ φ) Filter.atTop (nhds (.ray pLim rLim hr_pos)) := by
  let proj : ConeCarrier G ℓ hℓ → ConeBase G ℓ hℓ := fun x =>
    match x with | .apex => p₀ | .ray p _ _ => p
  have hdist_sub : Filter.Tendsto (fun k => dist (proj (u (φ k))) pLim) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hcos_sub : Filter.Tendsto (fun k => Real.cos (dist (proj (u (φ k))) pLim))
      Filter.atTop (nhds 1) := by
    rw [← Real.cos_zero]
    exact Real.continuous_cos.continuousAt.tendsto.comp hdist_sub
  have hform_sub : Filter.Tendsto
      (fun k => coneFormula (coneRad (u (φ k))) rLim (dist (proj (u (φ k))) pLim))
      Filter.atTop (nhds 0) := by
    have hradicand : Filter.Tendsto
        (fun k => coneRad (u (φ k)) ^ 2 + rLim ^ 2 -
          2 * coneRad (u (φ k)) * rLim * Real.cos (dist (proj (u (φ k))) pLim))
        Filter.atTop (nhds 0) := by
      have htarget : rLim ^ 2 + rLim ^ 2 - 2 * rLim * rLim * 1 = (0 : ℝ) := by ring
      rw [← htarget]
      exact (((hrad_sub.pow 2).add tendsto_const_nhds).sub
        (((tendsto_const_nhds.mul hrad_sub).mul tendsto_const_nhds).mul hcos_sub))
    rw [← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hradicand
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hrad_sub) (rLim / 2) (half_pos hr_pos)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hform_sub) ε hε
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have hpos_k : 0 < coneRad (u (φ k)) := by
    have h := hK₁ k ((le_max_left _ _).trans hk)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have heq_dist : dist (u (φ k)) (.ray pLim rLim hr_pos) =
      coneFormula (coneRad (u (φ k))) rLim (dist (proj (u (φ k))) pLim) := by
    cases huk : u (φ k) with
    | apex =>
      rw [huk] at hpos_k
      exact absurd hpos_k (lt_irrefl 0)
    | ray p r hr => rfl
  have h2 := hK₂ k ((le_max_right _ _).trans hk)
  have hcf_nn : 0 ≤ coneFormula (coneRad (u (φ k))) rLim (dist (proj (u (φ k))) pLim) :=
    Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hcf_nn] at h2
  change dist (u (φ k)) (.ray pLim rLim hr_pos) < ε
  rwa [heq_dist]

private noncomputable instance instCompleteSpaceConeCarrier {V : Type u} [Finite V]
    (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : CompleteSpace (ConeCarrier G ℓ hℓ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hrad_lip : LipschitzWith 1 (coneRad : ConeCarrier G ℓ hℓ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_sub_le_coneFormula (coneRad_nonneg x) (coneRad_nonneg y) (coneAng x y)
  have hrad_cauchy : CauchySeq (fun n => coneRad (u n)) :=
    hrad_lip.uniformContinuous.comp_cauchySeq hu
  obtain ⟨rLim, hrLim⟩ := cauchySeq_tendsto_of_complete hrad_cauchy
  have hr_nonneg : 0 ≤ rLim := ge_of_tendsto' hrLim fun n => coneRad_nonneg (u n)
  rcases eq_or_lt_of_le hr_nonneg with rfl | hr_pos
  · exact ⟨.apex, tendsto_coneCarrier_apex G ℓ hℓ hrLim⟩
  · obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hrLim) (rLim / 2) (half_pos hr_pos)
    have hrad_pos_N₀ : 0 < coneRad (u N₀) := by
      have h := hN₀ N₀ le_rfl
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    obtain ⟨p₀⟩ : Nonempty (ConeBase G ℓ hℓ) := by
      cases hu0 : u N₀ with
      | apex =>
        rw [hu0] at hrad_pos_N₀
        exact absurd hrad_pos_N₀ (lt_irrefl 0)
      | ray p _ _ => exact ⟨p⟩
    let proj : ConeCarrier G ℓ hℓ → ConeBase G ℓ hℓ := fun x =>
      match x with | .apex => p₀ | .ray p _ _ => p
    obtain ⟨pLim, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq fun n => Set.mem_univ (proj (u n))
    exact ⟨.ray pLim rLim hr_pos, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop
      (tendsto_coneCarrier_ray_subseq G ℓ hℓ hr_pos (hrLim.comp hφ_mono.tendsto_atTop) hφ_lim)⟩

end ConeCarrierDef

/-! ### 4. Metric tripod inequality on uniform-weight high-girth metric graphs -/

section MetricTripod

private structure TorusPt (C : ℝ) where
  val : ℝ
  nonneg : 0 ≤ val
  le_top : val ≤ C

private noncomputable def torusDist (C : ℝ) (a b : TorusPt C) : ℝ :=
  min |a.val - b.val| (C - |a.val - b.val|)

private lemma abs_sum_three_le_two_mul {C a b c : ℝ}
    (ha0 : 0 ≤ a) (haC : a ≤ C) (hb0 : 0 ≤ b) (hbC : b ≤ C) (hc0 : 0 ≤ c) (hcC : c ≤ C) :
    |a - b| + |b - c| + |a - c| ≤ 2 * C := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonpos (sub_nonpos.mpr hac)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr hac)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hbc),
      abs_of_nonpos (sub_nonpos.mpr hac)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr hac)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonpos (sub_nonpos.mpr hac)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr hac)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hbc),
      abs_of_nonpos (sub_nonpos.mpr hac)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr hac)]
    linarith

@[instance_reducible]
private noncomputable def torusPseudoMetric {C : ℝ} (hC : 0 < C) :
    PseudoMetricSpace (TorusPt C) where
  dist := torusDist C
  dist_self a := by
    unfold torusDist
    rw [sub_self, abs_zero, sub_zero, min_eq_left hC.le]
  dist_comm a b := by
    unfold torusDist
    rw [abs_sub_comm]
  dist_triangle a b c := by
    unfold torusDist
    have h1 : |a.val - c.val| ≤ |a.val - b.val| + |b.val - c.val| := abs_sub_le a.val b.val c.val
    have h2 : |a.val - b.val| ≤ |a.val - c.val| + |b.val - c.val| := by
      rw [abs_sub_comm b.val c.val]
      exact abs_sub_le a.val c.val b.val
    have h3 : |b.val - c.val| ≤ |a.val - b.val| + |a.val - c.val| := by
      rw [abs_sub_comm a.val b.val]
      exact abs_sub_le b.val a.val c.val
    have h4 := abs_sum_three_le_two_mul a.nonneg a.le_top b.nonneg b.le_top c.nonneg c.le_top
    rcases min_choice |a.val - b.val| (C - |a.val - b.val|) with hx | hx <;>
      rcases min_choice |b.val - c.val| (C - |b.val - c.val|) with hy | hy <;> rw [hx, hy]
    · exact (min_le_left _ _).trans h1
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)

private lemma ell_le_uniform_vertexDist_of_ne {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hw : W.weight = fun _ => ℓ)
    {u v : U} (hne : u ≠ v) :
    ℓ ≤ SimpleGraph.vertexDist W.graph W.weight u v := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist W.weight_nonneg
    (W.connected u v)
  rw [← hp, hw, walkLength_const]
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q =>
    have hℓ0 : 0 ≤ ℓ := by simpa only [hw] using W.weight_nonneg hadj
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [hℓ0, Nat.cast_nonneg (α := ℝ) q.length]

private lemma uniform_vertexDist_adj {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hw : W.weight = fun _ => ℓ) {u v : U} (hadj : W.graph.Adj u v) :
    SimpleGraph.vertexDist W.graph W.weight u v = ℓ :=
  le_antisymm ((SimpleGraph.vertexDist_adj_le W.weight_nonneg hadj).trans_eq (by rw [hw]))
    (ell_le_uniform_vertexDist_of_ne hw hadj.ne)

private lemma uniform_dist_edgePoint_same {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hw : W.weight = fun _ => ℓ) (d : W.graph.Dart) (s t : unitInterval) :
    dist (SimpleGraph.MetricGraph.edgePoint d s : SimpleGraph.MetricGraph W)
         (SimpleGraph.MetricGraph.edgePoint d t) = ℓ * |(s : ℝ) - t| := by
  have hd : SimpleGraph.vertexDist W.graph W.weight d.fst d.snd = W.weight d.edge := by
    rw [uniform_vertexDist_adj hw d.adj, hw]
  rw [SimpleGraph.MetricGraph.dist_edgePoint_eq_direct_of_vertexDist_eq hd, hw]

private noncomputable def cutCap (ℓ : ℝ) : ℝ :=
  max (2 * Real.pi - ℓ) (2 * ℓ)

private noncomputable def cutVertDist {U : Type u} {W : SimpleGraph.WeightedGraph U}
    (ℓ : ℝ) (d : W.graph.Dart) (v : U) : ℝ :=
  @ite ℝ ((W.graph.deleteEdges {d.edge}).Reachable d.fst v) (Classical.propDecidable _)
    (min (cutCap ℓ)
      (SimpleGraph.vertexDist (W.graph.deleteEdges {d.edge}) (fun _ => ℓ) d.fst v))
    (cutCap ℓ)

private lemma cutVertDist_nonneg {U : Type u} {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) (v : U) : 0 ≤ cutVertDist ℓ d v := by
  have hM : 0 ≤ cutCap ℓ := (by positivity : 0 ≤ 2 * ℓ).trans (le_max_right _ _)
  unfold cutVertDist
  by_cases hr : (W.graph.deleteEdges {d.edge}).Reachable d.fst v
  · rw [ite_eq_left hr]
    exact le_min hM (SimpleGraph.vertexDist_nonneg (fun _ _ _ => hℓ.le) _ _)
  · rw [ite_eq_right hr]
    exact hM

private lemma cutVertDist_le_cap {U : Type u} {W : SimpleGraph.WeightedGraph U}
    (ℓ : ℝ) (d : W.graph.Dart) (v : U) : cutVertDist ℓ d v ≤ cutCap ℓ := by
  unfold cutVertDist
  by_cases hr : (W.graph.deleteEdges {d.edge}).Reachable d.fst v
  · rw [ite_eq_left hr]
    exact min_le_left _ _
  · rw [ite_eq_right hr]

private lemma cutVertDist_fst {U : Type u} {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) : cutVertDist ℓ d d.fst = 0 := by
  have hM : 0 ≤ cutCap ℓ := (by positivity : 0 ≤ 2 * ℓ).trans (le_max_right _ _)
  unfold cutVertDist
  rw [ite_eq_left .rfl, SimpleGraph.vertexDist_self (fun _ _ _ => hℓ.le), min_eq_right hM]

private lemma cutVertDist_snd {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) : cutVertDist ℓ d d.snd = cutCap ℓ := by
  unfold cutVertDist
  by_cases hr : (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd
  · rw [ite_eq_left hr]
    obtain ⟨q, hqp, hqlen⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      (G := W.graph.deleteEdges {d.edge}) (w := fun _ => ℓ) (fun _ _ _ => hℓ.le) hr
    rw [← hqlen, walkLength_const]
    let hle := W.graph.deleteEdges_le {d.edge}
    let q₀ : W.graph.Walk d.fst d.snd := q.mapLe hle
    have hcyc : (SimpleGraph.Walk.cons d.adj q₀.reverse).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨(hqp.mapLe hle).reverse, ?_⟩
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse,
        SimpleGraph.Walk.edges_mapLe_eq_edges]
      intro hm
      have hsub := q.edges_subset_edgeSet hm
      rw [SimpleGraph.edgeSet_deleteEdges] at hsub
      exact hsub.2 rfl
    have h3 : 3 ≤ (SimpleGraph.Walk.cons d.adj q₀.reverse).length := hcyc.three_le_length
    have h2pi := hgirth d.fst _ hcyc
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_map] at h3 h2pi
    have hge1 : 2 * Real.pi - ℓ ≤ (q.length : ℝ) * ℓ := by
      rw [Nat.cast_add, Nat.cast_one] at h2pi
      linarith
    have hge2 : 2 * ℓ ≤ (q.length : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ q.length by omega)) hℓ.le
    exact min_eq_left (max_le hge1 hge2)
  · exact ite_eq_right hr

private lemma ell_le_cutVertDist_of_ne {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) {v : U} (hv : v ≠ d.fst) :
    ℓ ≤ cutVertDist ℓ d v := by
  have hM : ℓ ≤ cutCap ℓ := (by linarith : ℓ ≤ 2 * ℓ).trans (le_max_right _ _)
  unfold cutVertDist
  by_cases hr : (W.graph.deleteEdges {d.edge}).Reachable d.fst v
  · rw [ite_eq_left hr]
    refine le_min hM ?_
    obtain ⟨q, -, hq⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      (G := W.graph.deleteEdges {d.edge}) (w := fun _ => ℓ) (fun _ _ _ => hℓ.le) hr
    rw [← hq, walkLength_const]
    cases q with
    | nil => exact absurd rfl hv
    | cons _ q' =>
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) q'.length]
  · rw [ite_eq_right hr]
    exact hM

private lemma cutVertDist_adj_fst {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) {v : U} (hadj : W.graph.Adj d.fst v)
    (hne : s(d.fst, v) ≠ d.edge) : cutVertDist ℓ d v = ℓ := by
  refine le_antisymm ?_ (ell_le_cutVertDist_of_ne hℓ d hadj.ne.symm)
  have hadj' : (W.graph.deleteEdges {d.edge}).Adj d.fst v :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj, Set.notMem_singleton_iff.mpr hne⟩
  unfold cutVertDist
  rw [ite_eq_left hadj'.reachable]
  exact (min_le_right (cutCap ℓ) _).trans
    (SimpleGraph.vertexDist_adj_le (w := fun _ => ℓ) (fun _ _ _ => hℓ.le) hadj')

private lemma abs_cutVertDist_sub_le {U : Type u} {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) {u v : U} (hadj : W.graph.Adj u v)
    (hne : s(u, v) ≠ d.edge) : |cutVertDist ℓ d u - cutVertDist ℓ d v| ≤ ℓ := by
  have hadj' : (W.graph.deleteEdges {d.edge}).Adj u v :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj, Set.notMem_singleton_iff.mpr hne⟩
  have hstep : ∀ {a b : U}, (W.graph.deleteEdges {d.edge}).Adj a b →
      cutVertDist ℓ d a ≤ cutVertDist ℓ d b + ℓ := by
    intro a b hab
    by_cases hrb : (W.graph.deleteEdges {d.edge}).Reachable d.fst b
    · have hra : (W.graph.deleteEdges {d.edge}).Reachable d.fst a := hrb.trans hab.symm.reachable
      unfold cutVertDist
      rw [ite_eq_left hra, ite_eq_left hrb]
      have htri := SimpleGraph.vertexDist_triangle (w := fun _ => ℓ) (fun _ _ _ => hℓ.le)
        hrb hab.symm.reachable
      have hba := SimpleGraph.vertexDist_adj_le (w := fun _ => ℓ) (fun _ _ _ => hℓ.le) hab.symm
      let vda := SimpleGraph.vertexDist (W.graph.deleteEdges {d.edge}) (fun _ => ℓ) d.fst a
      let vdb := SimpleGraph.vertexDist (W.graph.deleteEdges {d.edge}) (fun _ => ℓ) d.fst b
      rcases min_choice (cutCap ℓ) vdb with hm | hm <;> rw [hm]
      · exact (min_le_left (cutCap ℓ) vda).trans (by linarith)
      · exact (min_le_right (cutCap ℓ) vda).trans (by linarith)
    · have hb_eq : cutVertDist ℓ d b = cutCap ℓ := ite_eq_right hrb
      linarith [cutVertDist_le_cap ℓ d a]
  exact abs_sub_le_iff.mpr ⟨by linarith [hstep hadj'], by linarith [hstep hadj'.symm]⟩

private noncomputable def slitBranch (ℓ : ℝ) (t : unitInterval) (u : ℝ) : ℝ :=
  @ite ℝ (u ≤ t) (Classical.propDecidable _) (((t : ℝ) - u) * ℓ)
    ((cutCap ℓ + ℓ) - (u - t) * ℓ)

private noncomputable def slitCoordVert {U : Type u} {W : SimpleGraph.WeightedGraph U}
    (ℓ : ℝ) (d : W.graph.Dart) (t : unitInterval) (v : U) : ℝ :=
  (t : ℝ) * ℓ + cutVertDist ℓ d v

private noncomputable def slitCoordEdge {U : Type u} {W : SimpleGraph.WeightedGraph U}
    (ℓ : ℝ) (d : W.graph.Dart) (t : unitInterval) (d' : W.graph.Dart) (s : unitInterval) : ℝ :=
  @ite ℝ (d' = d) (Classical.propDecidable _) (slitBranch ℓ t s)
    (@ite ℝ (d' = d.symm) (Classical.propDecidable _) (slitBranch ℓ t (1 - (s : ℝ)))
      ((1 - (s : ℝ)) * slitCoordVert ℓ d t d'.fst + (s : ℝ) * slitCoordVert ℓ d t d'.snd))

private lemma slitCoordEdge_zero {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1) (d' : W.graph.Dart) :
    slitCoordEdge ℓ d t d' 0 = slitCoordVert ℓ d t d'.fst := by
  unfold slitCoordEdge slitCoordVert
  by_cases h1 : d' = d
  · subst h1
    rw [ite_eq_left rfl]
    unfold slitBranch
    rw [Set.Icc.coe_zero, ite_eq_left t.property.1, sub_zero, cutVertDist_fst hℓ, add_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : d' = d.symm
    · subst h2
      rw [ite_eq_left rfl, Set.Icc.coe_zero, sub_zero, SimpleGraph.Dart.fst_symm,
        cutVertDist_snd hℓ hgirth]
      unfold slitBranch
      rw [ite_eq_right (not_le.mpr ht1)]
      ring
    · rw [ite_eq_right h2, Set.Icc.coe_zero]
      ring

private lemma slitCoordEdge_one {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1) (d' : W.graph.Dart) :
    slitCoordEdge ℓ d t d' 1 = slitCoordVert ℓ d t d'.snd := by
  unfold slitCoordEdge slitCoordVert
  by_cases h1 : d' = d
  · subst h1
    rw [ite_eq_left rfl, Set.Icc.coe_one, cutVertDist_snd hℓ hgirth]
    unfold slitBranch
    rw [ite_eq_right (not_le.mpr ht1)]
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : d' = d.symm
    · subst h2
      rw [ite_eq_left rfl, Set.Icc.coe_one, sub_self, show d.symm.snd = d.fst from rfl,
        cutVertDist_fst hℓ, add_zero]
      unfold slitBranch
      rw [ite_eq_left t.property.1, sub_zero]
    · rw [ite_eq_right h2, Set.Icc.coe_one]
      ring

private lemma slitCoordEdge_symm {U : Type u} {W : SimpleGraph.WeightedGraph U}
    (ℓ : ℝ) (d : W.graph.Dart) (t : unitInterval) (d' : W.graph.Dart) (s : unitInterval) :
    slitCoordEdge ℓ d t d'.symm (unitInterval.symm s) = slitCoordEdge ℓ d t d' s := by
  unfold slitCoordEdge
  by_cases h1 : d' = d
  · rw [h1, ite_eq_right (SimpleGraph.Dart.symm_ne d), ite_eq_left rfl, ite_eq_left rfl,
      unitInterval.coe_symm_eq, show 1 - (1 - (s : ℝ)) = (s : ℝ) by ring]
  · by_cases h2 : d' = d.symm
    · rw [h2, SimpleGraph.Dart.symm_symm, ite_eq_left rfl,
        ite_eq_right (SimpleGraph.Dart.symm_ne d), ite_eq_left rfl, unitInterval.coe_symm_eq]
    · have h1s : d'.symm ≠ d := fun h => h2 (by
        have hs := congrArg SimpleGraph.Dart.symm h
        rwa [SimpleGraph.Dart.symm_symm] at hs)
      have h2s : d'.symm ≠ d.symm := fun h => h1 (by
        have hs := congrArg SimpleGraph.Dart.symm h
        rwa [SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm] at hs)
      rw [ite_eq_right h1s, ite_eq_right h2s, ite_eq_right h1, ite_eq_right h2,
        unitInterval.coe_symm_eq, SimpleGraph.Dart.fst_symm]
      have hsnd : d'.symm.snd = d'.fst := rfl
      rw [hsnd]
      ring

private noncomputable def slitCoord {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1) :
    SimpleGraph.MetricGraph W → ℝ :=
  SimpleGraph.MetricGraph.lift (slitCoordVert ℓ d t) (slitCoordEdge ℓ d t)
    (slitCoordEdge_zero hℓ hgirth d t ht1) (slitCoordEdge_one hℓ hgirth d t ht1)
    (slitCoordEdge_symm ℓ d t)

private lemma slitCoord_vertex {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1) (v : U) :
    slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.vertex v) =
      (t : ℝ) * ℓ + cutVertDist ℓ d v :=
  SimpleGraph.MetricGraph.lift_vertex _ _ _ _ _ v

private lemma slitCoord_edgePoint_self {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1) (s : unitInterval) :
    slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d s) = slitBranch ℓ t s := by
  unfold slitCoord
  rw [SimpleGraph.MetricGraph.lift_edgePoint]
  exact ite_eq_left rfl

private lemma slitCoord_edgePoint_of_edge_ne {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {d d' : W.graph.Dart} (hne : d'.edge ≠ d.edge) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    (s : unitInterval) :
    slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s) =
      (1 - (s : ℝ)) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.fst) +
        (s : ℝ) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.snd) := by
  have h1 : d' ≠ d := fun h => hne (h ▸ rfl)
  have h2 : d' ≠ d.symm := fun h => hne (by rw [h, SimpleGraph.Dart.edge_symm])
  unfold slitCoord
  rw [SimpleGraph.MetricGraph.lift_edgePoint]
  unfold slitCoordEdge slitCoordVert
  rw [ite_eq_right h1, ite_eq_right h2]

private lemma slitBranch_bounds_and_zero {U : Type u} {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    (u : unitInterval) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    0 ≤ slitBranch ℓ t u ∧ slitBranch ℓ t u < cutCap ℓ + ℓ ∧
      (slitBranch ℓ t u = 0 ↔
        SimpleGraph.MetricGraph.edgePoint d u =
          (SimpleGraph.MetricGraph.edgePoint d t : SimpleGraph.MetricGraph W)) := by
  have hM_pos : 0 < cutCap ℓ := (by positivity : 0 < 2 * ℓ).trans_le (le_max_right _ _)
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  unfold slitBranch
  by_cases hut : (u : ℝ) ≤ t
  · rw [ite_eq_left hut]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    constructor
    · intro h0
      have hut_eq : (u : ℝ) = t := by nlinarith
      rw [Subtype.ext hut_eq]
    · intro heq
      have hut_eq : u = t := SimpleGraph.MetricGraph.edgePoint_injective d heq
      rw [hut_eq, sub_self, zero_mul]
  · rw [ite_eq_right hut]
    have hgt : (t : ℝ) < u := lt_of_not_ge hut
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    constructor
    · intro h0
      exfalso
      nlinarith
    · intro heq
      have hut_eq : u = t := SimpleGraph.MetricGraph.edgePoint_injective d heq
      exact absurd (hut_eq ▸ le_rfl) hut

private lemma slitCoord_bounds_and_zero_vertex {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1) (v : U) :
    0 ≤ slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.vertex v) ∧
      slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.vertex v) < cutCap ℓ + ℓ ∧
      (slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.vertex v) = 0 ↔
        (SimpleGraph.MetricGraph.vertex v : SimpleGraph.MetricGraph W) =
          SimpleGraph.MetricGraph.edgePoint d t) := by
  rw [slitCoord_vertex]
  have hg0 := cutVertDist_nonneg hℓ d v
  have hgM := cutVertDist_le_cap ℓ d v
  have htl0 : 0 ≤ (t : ℝ) * ℓ := mul_nonneg t.property.1 hℓ.le
  refine ⟨by linarith, by nlinarith, ?_⟩
  constructor
  · intro hz0
    have ht_eq0 : (t : ℝ) = 0 := by nlinarith
    have hv_eq : v = d.fst := by
      by_contra hne
      linarith [ell_le_cutVertDist_of_ne hℓ d hne]
    have ht_sub : t = 0 := Subtype.ext ht_eq0
    rw [ht_sub, hv_eq, SimpleGraph.MetricGraph.edgePoint_zero]
  · intro hzv
    rcases (SimpleGraph.MetricGraph.edgePoint_eq_vertex_iff.mp hzv.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · rw [Set.Icc.coe_zero, zero_mul, cutVertDist_fst hℓ, add_zero]
    · exact absurd ht1 (lt_irrefl 1)

private lemma slitCoord_bounds_and_zero_edge_ne {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {d d' : W.graph.Dart} (he : d'.edge ≠ d.edge) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    (s : unitInterval) (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    0 ≤ slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s) ∧
      slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s) < cutCap ℓ + ℓ ∧
      (slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s) = 0 ↔
        (SimpleGraph.MetricGraph.edgePoint d' s : SimpleGraph.MetricGraph W) =
          SimpleGraph.MetricGraph.edgePoint d t) := by
  rw [slitCoord_edgePoint_of_edge_ne hℓ hgirth he t ht1 s]
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have hg1_0 := cutVertDist_nonneg hℓ d d'.fst
  have hg2_0 := cutVertDist_nonneg hℓ d d'.snd
  have hg1_M := cutVertDist_le_cap ℓ d d'.fst
  have hg2_M := cutVertDist_le_cap ℓ d d'.snd
  have hpos : 0 < (1 - (s : ℝ)) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.fst) +
      (s : ℝ) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.snd) := by
    by_cases hf : d'.fst = d.fst
    · have hsnd_ne : d'.snd ≠ d.fst := fun hsnd => d'.fst_ne_snd (hf.trans hsnd.symm)
      have hg2_ge := ell_le_cutVertDist_of_ne hℓ d hsnd_ne
      nlinarith [mul_pos hs0 hℓ]
    · have hg1_ge := ell_le_cutVertDist_of_ne hℓ d hf
      nlinarith [mul_pos (sub_pos.mpr hs1) hℓ]
  refine ⟨hpos.le, by nlinarith, ⟨fun h0 => absurd h0 hpos.ne', fun heq => ?_⟩⟩
  rcases SimpleGraph.MetricGraph.edgePoint_eq_edgePoint_iff.mp heq with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · exact absurd hs0 (lt_irrefl 0)
  · exact absurd hs1 (lt_irrefl 1)
  · exact absurd rfl he
  · exact absurd (SimpleGraph.Dart.edge_symm d) he

private lemma slitCoord_bounds_and_zero {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    (z : SimpleGraph.MetricGraph W) :
    0 ≤ slitCoord hℓ hgirth d t ht1 z ∧
      slitCoord hℓ hgirth d t ht1 z < cutCap ℓ + ℓ ∧
      (slitCoord hℓ hgirth d t ht1 z = 0 ↔ z = SimpleGraph.MetricGraph.edgePoint d t) := by
  induction z using SimpleGraph.MetricGraph.ind with
  | vertex v => exact slitCoord_bounds_and_zero_vertex hℓ hgirth d t ht1 v
  | edgePoint d' s hs0 hs1 =>
    by_cases he : d'.edge = d.edge
    · rcases (SimpleGraph.dart_edge_eq_iff d' d).mp he with rfl | rfl
      · rw [slitCoord_edgePoint_self]
        exact slitBranch_bounds_and_zero hℓ d' t ht1 s hs0 hs1
      · have hsym : (SimpleGraph.MetricGraph.edgePoint d.symm s : SimpleGraph.MetricGraph W) =
            SimpleGraph.MetricGraph.edgePoint d (unitInterval.symm s) :=
          (SimpleGraph.MetricGraph.edgePoint_symm' d s).symm
        rw [hsym, slitCoord_edgePoint_self]
        have hs0' : 0 < (unitInterval.symm s : ℝ) := by
          rw [unitInterval.coe_symm_eq]
          linarith
        have hs1' : (unitInterval.symm s : ℝ) < 1 := by
          rw [unitInterval.coe_symm_eq]
          linarith
        exact slitBranch_bounds_and_zero hℓ d t ht1 (unitInterval.symm s) hs0' hs1'
    · exact slitCoord_bounds_and_zero_edge_ne hℓ hgirth he t ht1 s hs0 hs1

private lemma slitBranch_torus_lip {ℓ : ℝ} (hℓ : 0 < ℓ) (t s₁ s₂ : unitInterval) :
    min |slitBranch ℓ t s₁ - slitBranch ℓ t s₂|
      ((cutCap ℓ + ℓ) - |slitBranch ℓ t s₁ - slitBranch ℓ t s₂|) ≤ |(s₁ : ℝ) - s₂| * ℓ := by
  wlog hle : (s₁ : ℝ) ≤ s₂ generalizing s₁ s₂
  · rw [abs_sub_comm (slitBranch ℓ t s₁), abs_sub_comm (s₁ : ℝ)]
    exact this s₂ s₁ (le_of_not_ge hle)
  have h2l : 2 * ℓ ≤ cutCap ℓ := le_max_right _ _
  rw [abs_sub_comm (s₁ : ℝ), abs_of_nonneg (sub_nonneg.mpr hle)]
  unfold slitBranch
  by_cases h1 : (s₁ : ℝ) ≤ t <;> by_cases h2 : (s₂ : ℝ) ≤ t
  · rw [ite_eq_left h1, ite_eq_left h2,
      show ((t : ℝ) - s₁) * ℓ - ((t : ℝ) - s₂) * ℓ = ((s₂ : ℝ) - s₁) * ℓ by ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) hℓ.le)]
    exact min_le_left _ _
  · rw [ite_eq_left h1, ite_eq_right h2]
    have hgt : (t : ℝ) < s₂ := lt_of_not_ge h2
    have hdiff_neg : ((t : ℝ) - s₁) * ℓ - ((cutCap ℓ + ℓ) - ((s₂ : ℝ) - t) * ℓ) ≤ 0 := by
      nlinarith [s₂.property.2, s₁.property.1]
    rw [abs_of_nonpos hdiff_neg]
    refine (min_le_right _ _).trans_eq ?_
    ring
  · exact absurd (hle.trans h2) h1
  · rw [ite_eq_right h1, ite_eq_right h2,
      show ((cutCap ℓ + ℓ) - ((s₁ : ℝ) - t) * ℓ) - ((cutCap ℓ + ℓ) - ((s₂ : ℝ) - t) * ℓ) =
        ((s₂ : ℝ) - s₁) * ℓ by ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) hℓ.le)]
    exact min_le_left _ _

private lemma slitCoord_torus_lip {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    (x y : SimpleGraph.MetricGraph W) :
    min |slitCoord hℓ hgirth d t ht1 x - slitCoord hℓ hgirth d t ht1 y|
        ((cutCap ℓ + ℓ) - |slitCoord hℓ hgirth d t ht1 x - slitCoord hℓ hgirth d t ht1 y|) ≤
      dist x y := by
  let C := cutCap ℓ + ℓ
  have h2l : 2 * ℓ ≤ cutCap ℓ := le_max_right _ _
  have hC : 0 < C := by
    dsimp only [C]
    linarith
  let _ : PseudoMetricSpace (TorusPt C) := torusPseudoMetric hC
  let f : SimpleGraph.MetricGraph W → TorusPt C := fun z =>
    ⟨slitCoord hℓ hgirth d t ht1 z,
      (slitCoord_bounds_and_zero hℓ hgirth d t ht1 z).1,
      (slitCoord_bounds_and_zero hℓ hgirth d t ht1 z).2.1.le⟩
  change dist (f x) (f y) ≤ dist x y
  refine SimpleGraph.MetricGraph.dist_map_le_of_edgePoint_dist_le f (fun d' s₁ s₂ => ?_) x y
  rw [hw]
  change min |slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s₁) -
        slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s₂)|
      (C - |slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s₁) -
        slitCoord hℓ hgirth d t ht1 (SimpleGraph.MetricGraph.edgePoint d' s₂)|) ≤
    |(s₁ : ℝ) - s₂| * ℓ
  by_cases he : d'.edge = d.edge
  · rcases (SimpleGraph.dart_edge_eq_iff d' d).mp he with rfl | rfl
    · rw [slitCoord_edgePoint_self, slitCoord_edgePoint_self]
      exact slitBranch_torus_lip hℓ t s₁ s₂
    · rw [← SimpleGraph.MetricGraph.edgePoint_symm' d s₁,
        ← SimpleGraph.MetricGraph.edgePoint_symm' d s₂,
        slitCoord_edgePoint_self, slitCoord_edgePoint_self]
      refine (slitBranch_torus_lip hℓ t (unitInterval.symm s₁) (unitInterval.symm s₂)).trans_eq ?_
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
        show (1 - (s₁ : ℝ)) - (1 - s₂) = -((s₁ : ℝ) - s₂) by ring, abs_neg]
  · rw [slitCoord_edgePoint_of_edge_ne hℓ hgirth he t ht1 s₁,
      slitCoord_edgePoint_of_edge_ne hℓ hgirth he t ht1 s₂]
    refine (min_le_left _ _).trans ?_
    have hlin : ((1 - (s₁ : ℝ)) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.fst) +
          (s₁ : ℝ) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.snd)) -
        ((1 - (s₂ : ℝ)) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.fst) +
          (s₂ : ℝ) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.snd)) =
        ((s₁ : ℝ) - s₂) * (cutVertDist ℓ d d'.snd - cutVertDist ℓ d d'.fst) := by ring
    rw [hlin, abs_mul, abs_sub_comm (cutVertDist ℓ d d'.snd)]
    exact mul_le_mul_of_nonneg_left (abs_cutVertDist_sub_le hℓ d d'.adj he) (abs_nonneg _)

private lemma abs_sub_le_of_torus_lip_local {C : ℝ} {F : ℝ → ℝ} {a b u v : ℝ}
    (hF_mem : ∀ w ∈ Set.Icc a b, 0 < F w ∧ F w < C)
    (htor : min |F u - F v| (C - |F u - F v|) ≤ |u - v|)
    (hv : v ∈ Set.Icc a b) (huv : |u - v| < min (F u) (C - F u)) :
    |F u - F v| ≤ |u - v| := by
  rcases min_choice |F u - F v| (C - |F u - F v|) with hm | hm
  · rwa [hm] at htor
  · exfalso
    rw [hm] at htor
    obtain ⟨hv0, hvC⟩ := hF_mem v hv
    have hm1 : min (F u) (C - F u) ≤ F u := min_le_left _ _
    have hm2 : min (F u) (C - F u) ≤ C - F u := min_le_right _ _
    rcases le_total (F u) (F v) with hf | hf
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf)] at htor
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hf)] at htor
      linarith

private lemma continuousOn_margin_of_local_lip {C : ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hmargin_pos : ∀ u ∈ Set.Icc a b, 0 < min (F u) (C - F u))
    (hlocal : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      |u - v| < min (F u) (C - F u) → |F u - F v| ≤ |u - v|) :
    ContinuousOn (fun u => min (F u) (C - F u)) (Set.Icc a b) := by
  let margin : ℝ → ℝ := fun u => min (F u) (C - F u)
  refine Metric.continuousOn_iff.mpr fun u hu ε hε => ?_
  refine ⟨min ε (margin u), lt_min hε (hmargin_pos u hu), fun v hv huv => ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at huv
  have hF_uv : |F u - F v| ≤ |u - v| := hlocal u hu v hv (huv.trans_le (min_le_right _ _))
  have hm_diff : |margin v - margin u| ≤ |F u - F v| := by
    dsimp only [margin]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := min_le_left (F u) (C - F u)
      have h2 := min_le_right (F u) (C - F u)
      rcases min_choice (F v) (C - F v) with hmv | hmv <;> rw [hmv] <;>
        linarith [le_abs_self (F u - F v), neg_le_abs (F u - F v)]
    · have h1 := min_le_left (F v) (C - F v)
      have h2 := min_le_right (F v) (C - F v)
      rcases min_choice (F u) (C - F u) with hmu | hmu <;> rw [hmu] <;>
        linarith [le_abs_self (F u - F v), neg_le_abs (F u - F v)]
  rw [Real.dist_eq]
  exact (hm_diff.trans hF_uv).trans_lt (huv.trans_le (min_le_left _ _))

private lemma abs_sub_le_of_uniform_local_lip {F : ℝ → ℝ} {a b ρ : ℝ}
    (hab : a ≤ b) (hρ : 0 < ρ)
    (hlocal : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |u - v| < ρ → |F u - F v| ≤ |u - v|) :
    |F b - F a| ≤ b - a := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / ρ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let step : ℝ := (b - a) / (N : ℝ)
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
  have hNstep : (N : ℝ) * step = b - a := mul_div_cancel₀ _ hN_pos.ne'
  have hstep_lt : step < ρ := by
    dsimp only [step]
    rw [div_lt_iff₀ hN_pos]
    have h1 : (b - a) / ρ < (N₀ : ℝ) + 1 := hN₀.trans (lt_add_one _)
    have h2 : b - a < ((N₀ : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp h1
    have hN_cast : (N : ℝ) = (N₀ : ℝ) + 1 := by
      dsimp only [N]
      push_cast
      ring
    rw [hN_cast]
    linarith
  have hmem_grid : ∀ k : ℕ, k ≤ N → a + (k : ℝ) * step ∈ Set.Icc a b := fun k hk =>
    ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hstep_nonneg],
     by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hstep_nonneg]⟩
  have hind : ∀ k : ℕ, k ≤ N → |F (a + (k : ℝ) * step) - F a| ≤ (k : ℝ) * step := by
    intro k hk
    induction k with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero, sub_self, abs_zero, le_rfl]
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      have hdiff_eq : |(a + (m : ℝ) * step) - (a + ((m + 1 : ℕ) : ℝ) * step)| = step := by
        rw [Nat.cast_add, Nat.cast_one,
          show (a + (m : ℝ) * step) - (a + ((m : ℝ) + 1) * step) = -step by ring,
          abs_neg, abs_of_nonneg hstep_nonneg]
      have hstep_m : |F (a + (m : ℝ) * step) - F (a + ((m + 1 : ℕ) : ℝ) * step)| ≤ step :=
        (hlocal _ (hmem_grid m hm_le) _ (hmem_grid (m + 1) hk) (hdiff_eq.symm ▸ hstep_lt)).trans_eq
          hdiff_eq
      calc |F (a + ((m + 1 : ℕ) : ℝ) * step) - F a|
          ≤ |F (a + ((m + 1 : ℕ) : ℝ) * step) - F (a + (m : ℝ) * step)| +
            |F (a + (m : ℝ) * step) - F a| := abs_sub_le _ _ _
        _ ≤ step + (m : ℝ) * step := by
            rw [abs_sub_comm]
            exact add_le_add hstep_m (ih hm_le)
        _ = ((m + 1 : ℕ) : ℝ) * step := by
            push_cast
            ring
  have hfin := hind N le_rfl
  rw [hNstep, show a + (b - a) = b by ring] at hfin
  exact hfin

private lemma abs_slitCoord_sub_le_of_avoid {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    {a b : ℝ} (hab : a ≤ b) {α : ℝ → SimpleGraph.MetricGraph W}
    (hlip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, dist (α u) (α v) ≤ |u - v|)
    (havoid : ∀ u ∈ Set.Icc a b, α u ≠ SimpleGraph.MetricGraph.edgePoint d t) :
    |slitCoord hℓ hgirth d t ht1 (α b) - slitCoord hℓ hgirth d t ht1 (α a)| ≤ b - a := by
  let C := cutCap ℓ + ℓ
  let F : ℝ → ℝ := fun u => slitCoord hℓ hgirth d t ht1 (α u)
  have hF_mem : ∀ u ∈ Set.Icc a b, 0 < F u ∧ F u < C := by
    intro u hu
    obtain ⟨h0, hC, hz⟩ := slitCoord_bounds_and_zero hℓ hgirth d t ht1 (α u)
    exact ⟨lt_of_le_of_ne h0 (Ne.symm (hz.not.mpr (havoid u hu))), hC⟩
  have hmargin_pos : ∀ u ∈ Set.Icc a b, 0 < min (F u) (C - F u) := fun u hu =>
    lt_min (hF_mem u hu).1 (sub_pos.mpr (hF_mem u hu).2)
  have hlocal : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      |u - v| < min (F u) (C - F u) → |F u - F v| ≤ |u - v| := fun u hu v hv huv =>
    abs_sub_le_of_torus_lip_local hF_mem
      ((slitCoord_torus_lip hℓ hw hgirth d t ht1 (α u) (α v)).trans (hlip u hu v hv)) hv huv
  have hmargin_cont := continuousOn_margin_of_local_lip hmargin_pos hlocal
  obtain ⟨u₀, hu₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hmargin_cont
  exact abs_sub_le_of_uniform_local_lip hab (hmargin_pos u₀ hu₀)
    fun u hu v hv huv => hlocal u hu v hv (huv.trans_le (hmin hu))

private noncomputable def unitIntervalSub {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε0 : 0 < ε)
    (t : unitInterval) (hε_lo : ε < (t : ℝ) * ℓ) : unitInterval :=
  ⟨(t : ℝ) - ε / ℓ,
    by
      have h1 : ε / ℓ < t := (div_lt_iff₀ hℓ).mpr hε_lo
      linarith,
    by
      have h2 : 0 < ε / ℓ := div_pos hε0 hℓ
      linarith [t.property.2]⟩

private noncomputable def unitIntervalAdd {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε0 : 0 < ε)
    (t : unitInterval) (hε_hi : ε < (1 - (t : ℝ)) * ℓ) : unitInterval :=
  ⟨(t : ℝ) + ε / ℓ,
    by
      have h1 : 0 < ε / ℓ := div_pos hε0 hℓ
      linarith [t.property.1],
    by
      have h2 : ε / ℓ < 1 - t := (div_lt_iff₀ hℓ).mpr hε_hi
      linarith⟩

private lemma eq_edgePoint_same_edge_of_dist_eq {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (d : W.graph.Dart) {t : unitInterval} {ε : ℝ} (hε0 : 0 < ε)
    (hε_lo : ε < (t : ℝ) * ℓ) (hε_hi : ε < (1 - (t : ℝ)) * ℓ) {u : unitInterval}
    (hdu : dist (SimpleGraph.MetricGraph.edgePoint d t : SimpleGraph.MetricGraph W)
      (SimpleGraph.MetricGraph.edgePoint d u) = ε) :
    (SimpleGraph.MetricGraph.edgePoint d u : SimpleGraph.MetricGraph W) =
        SimpleGraph.MetricGraph.edgePoint d (unitIntervalSub hℓ hε0 t hε_lo) ∨
      (SimpleGraph.MetricGraph.edgePoint d u : SimpleGraph.MetricGraph W) =
        SimpleGraph.MetricGraph.edgePoint d (unitIntervalAdd hℓ hε0 t hε_hi) := by
  rw [uniform_dist_edgePoint_same hw d t u] at hdu
  have habs : |(t : ℝ) - u| = ε / ℓ := by
    rw [eq_div_iff hℓ.ne']
    linarith
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
  · left
    congr 1
    exact Subtype.ext (by dsimp only [unitIntervalSub]; linarith)
  · right
    congr 1
    exact Subtype.ext (by dsimp only [unitIntervalAdd]; linarith)

private lemma eq_edgePoint_sub_or_add_of_dist_eq {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (d : W.graph.Dart) {t : unitInterval}
    {ε : ℝ} (hε0 : 0 < ε) (hε_lo : ε < (t : ℝ) * ℓ) (hε_hi : ε < (1 - (t : ℝ)) * ℓ)
    {q : SimpleGraph.MetricGraph W}
    (hdq : dist (SimpleGraph.MetricGraph.edgePoint d t) q = ε) :
    q = SimpleGraph.MetricGraph.edgePoint d (unitIntervalSub hℓ hε0 t hε_lo) ∨
      q = SimpleGraph.MetricGraph.edgePoint d (unitIntervalAdd hℓ hε0 t hε_hi) := by
  have hvert_gt : ∀ u : U, ε < dist (SimpleGraph.MetricGraph.edgePoint d t :
      SimpleGraph.MetricGraph W) (SimpleGraph.MetricGraph.vertex u) := by
    intro u
    rw [SimpleGraph.MetricGraph.dist_edgePoint_vertex, hw]
    have hvd1 := SimpleGraph.vertexDist_nonneg W.weight_nonneg d.fst u
    have hvd2 := SimpleGraph.vertexDist_nonneg W.weight_nonneg d.snd u
    rw [hw] at hvd1 hvd2
    exact lt_min (by linarith) (by linarith)
  induction q using SimpleGraph.MetricGraph.ind with
  | vertex u =>
    exfalso
    linarith [hvert_gt u]
  | edgePoint d' s hs0 hs1 =>
    by_cases he : d'.edge = d.edge
    · rcases (SimpleGraph.dart_edge_eq_iff d' d).mp he with rfl | rfl
      · exact eq_edgePoint_same_edge_of_dist_eq hℓ hw d' hε0 hε_lo hε_hi hdq
      · rw [← SimpleGraph.MetricGraph.edgePoint_symm' d s] at hdq ⊢
        exact eq_edgePoint_same_edge_of_dist_eq hℓ hw d hε0 hε_lo hε_hi hdq
    · exfalso
      rw [SimpleGraph.MetricGraph.dist_edgePoint_eq_min_of_edge_ne (Ne.symm he), hw] at hdq
      have h1 := hvert_gt d'.fst
      have h2 := hvert_gt d'.snd
      have hs_nn1 : 0 ≤ (s : ℝ) * ℓ := mul_nonneg hs0.le hℓ.le
      have hs_nn2 : 0 ≤ (1 - (s : ℝ)) * ℓ := mul_nonneg (sub_nonneg.mpr hs1.le) hℓ.le
      rcases min_choice
          (dist (SimpleGraph.MetricGraph.edgePoint d t : SimpleGraph.MetricGraph W)
              (SimpleGraph.MetricGraph.vertex d'.fst) + (s : ℝ) * ℓ)
          (dist (SimpleGraph.MetricGraph.edgePoint d t : SimpleGraph.MetricGraph W)
              (SimpleGraph.MetricGraph.vertex d'.snd) + (1 - (s : ℝ)) * ℓ) with hm | hm <;>
        linarith

private lemma geodesic_ne_start_of_pos {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {p y : SimpleGraph.MetricGraph W} {γ : ℝ → SimpleGraph.MetricGraph W}
    (hγ : SimpleGraph.MetricGraph.IsGeodesic p y γ) {u : ℝ} (hu0 : 0 < u) (huy : u ≤ dist p y) :
    γ u ≠ p := by
  intro heq
  have hdu : dist p (γ u) = u := by
    rw [← hγ.map_zero, hγ.dist_eq ⟨le_rfl, dist_nonneg⟩ ⟨hu0.le, huy⟩,
      zero_sub, abs_neg, abs_of_nonneg hu0.le]
  rw [heq, dist_self] at hdu
  linarith

private lemma contrad_of_slit_rays {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    {y₀ w : SimpleGraph.MetricGraph W}
    {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : SimpleGraph.MetricGraph.IsGeodesic (SimpleGraph.MetricGraph.edgePoint d t) y₀ γ₁)
    (hγ₂ : SimpleGraph.MetricGraph.IsGeodesic (SimpleGraph.MetricGraph.edgePoint d t) w γ₂)
    {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ dist (SimpleGraph.MetricGraph.edgePoint d t) y₀)
    (hε2 : ε ≤ dist (SimpleGraph.MetricGraph.edgePoint d t) w)
    (hval1 : slitCoord hℓ hgirth d t ht1 (γ₁ ε) = ε)
    (hval2 : slitCoord hℓ hgirth d t ht1 (γ₂ ε) = (cutCap ℓ + ℓ) - ε)
    (hnot_int : SimpleGraph.MetricGraph.edgePoint d t ∉ SimpleGraph.MetricGraph.interval y₀ w)
    (hperim : dist (SimpleGraph.MetricGraph.edgePoint d t) y₀ +
        dist (SimpleGraph.MetricGraph.edgePoint d t) w + dist y₀ w < 2 * Real.pi) :
    False := by
  let b₁ := dist (SimpleGraph.MetricGraph.edgePoint d t) y₀
  let b₂ := dist (SimpleGraph.MetricGraph.edgePoint d t) w
  let b₃ := dist y₀ w
  obtain ⟨η, hη⟩ := SimpleGraph.MetricGraph.exists_isGeodesic y₀ w
  have havoid1 : ∀ u ∈ Set.Icc ε b₁, γ₁ u ≠ SimpleGraph.MetricGraph.edgePoint d t :=
    fun _ hu => geodesic_ne_start_of_pos hγ₁ (hε0.trans_le hu.1) hu.2
  have havoid2 : ∀ u ∈ Set.Icc ε b₂, γ₂ u ≠ SimpleGraph.MetricGraph.edgePoint d t :=
    fun _ hu => geodesic_ne_start_of_pos hγ₂ (hε0.trans_le hu.1) hu.2
  have havoid3 : ∀ u ∈ Set.Icc 0 b₃, η u ≠ SimpleGraph.MetricGraph.edgePoint d t := by
    intro u hu heq
    have hmem := hη.mem_interval hu
    rw [heq] at hmem
    exact hnot_int hmem
  have hbnd1 := abs_slitCoord_sub_le_of_avoid hℓ hw hgirth d t ht1 hε1
    (fun u hu v hv => (hγ₁.dist_eq ⟨hε0.le.trans hu.1, hu.2⟩ ⟨hε0.le.trans hv.1, hv.2⟩).le)
    havoid1
  have hbnd2 := abs_slitCoord_sub_le_of_avoid hℓ hw hgirth d t ht1 hε2
    (fun u hu v hv => (hγ₂.dist_eq ⟨hε0.le.trans hu.1, hu.2⟩ ⟨hε0.le.trans hv.1, hv.2⟩).le)
    havoid2
  have hbnd3 := abs_slitCoord_sub_le_of_avoid hℓ hw hgirth d t ht1 (dist_nonneg (x := y₀) (y := w))
    (fun u hu v hv => (hη.dist_eq hu hv).le) havoid3
  rw [hγ₁.map_dist, hval1] at hbnd1
  rw [hγ₂.map_dist, hval2] at hbnd2
  rw [hη.map_zero, hη.map_dist, sub_zero] at hbnd3
  have hy_le : slitCoord hℓ hgirth d t ht1 y₀ ≤ b₁ := by linarith [(abs_le.mp hbnd1).2]
  have hw_ge : (cutCap ℓ + ℓ) - b₂ ≤ slitCoord hℓ hgirth d t ht1 w := by
    linarith [(abs_le.mp hbnd2).1]
  have hwy : slitCoord hℓ hgirth d t ht1 w - slitCoord hℓ hgirth d t ht1 y₀ ≤ b₃ :=
    (le_abs_self _).trans hbnd3
  have hC_ge : 2 * Real.pi ≤ cutCap ℓ + ℓ := by
    have : 2 * Real.pi - ℓ ≤ cutCap ℓ := le_max_left _ _
    linarith
  linarith

private lemma exists_dart_of_geodesic_vertex {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hw : W.weight = fun _ => ℓ)
    {v₀ : U} {y : SimpleGraph.MetricGraph W} {γ : ℝ → SimpleGraph.MetricGraph W}
    (hγ : SimpleGraph.MetricGraph.IsGeodesic (SimpleGraph.MetricGraph.vertex v₀) y γ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < ℓ)
    (hεy : ε ≤ dist (SimpleGraph.MetricGraph.vertex v₀) y) :
    ∃ (d : W.graph.Dart) (t : unitInterval),
      d.fst = v₀ ∧ 0 < (t : ℝ) ∧ γ ε = SimpleGraph.MetricGraph.edgePoint d t ∧
        (t : ℝ) * ℓ = ε := by
  have hdγ : dist (SimpleGraph.MetricGraph.vertex v₀) (γ ε) = ε := by
    rw [← hγ.map_zero, hγ.dist_eq ⟨le_rfl, dist_nonneg⟩ ⟨hε0.le, hεy⟩,
      zero_sub, abs_neg, abs_of_nonneg hε0.le]
  have hlt : ∀ u : U, u ≠ v₀ →
      dist (SimpleGraph.MetricGraph.vertex v₀ : SimpleGraph.MetricGraph W) (γ ε) <
        dist (SimpleGraph.MetricGraph.vertex v₀ : SimpleGraph.MetricGraph W)
          (SimpleGraph.MetricGraph.vertex u) := by
    intro u hu
    rw [hdγ, SimpleGraph.MetricGraph.dist_vertex]
    exact hε_lt.trans_le (ell_le_uniform_vertexDist_of_ne hw hu.symm)
  rcases SimpleGraph.MetricGraph.eq_vertex_or_edgePoint_of_dist_vertex_lt hlt with
    heq | ⟨d, t, hf, ht0, _, hγ_eq, hd⟩
  · exfalso
    rw [heq, dist_self] at hdγ
    linarith
  · rw [hdγ, hw] at hd
    exact ⟨d, t, hf, ht0, hγ_eq, hd.symm⟩

private lemma mem_interval_of_diverging_vertex {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {v₀ : U} {y₀ w : SimpleGraph.MetricGraph W}
    (hb1 : 0 < dist (SimpleGraph.MetricGraph.vertex v₀) y₀)
    (hb2 : 0 < dist (SimpleGraph.MetricGraph.vertex v₀) w)
    {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : SimpleGraph.MetricGraph.IsGeodesic (SimpleGraph.MetricGraph.vertex v₀) y₀ γ₁)
    (hγ₂ : SimpleGraph.MetricGraph.IsGeodesic (SimpleGraph.MetricGraph.vertex v₀) w γ₂)
    (hdiv : ∀ ε, 0 < ε → ε ≤ min (dist (SimpleGraph.MetricGraph.vertex v₀) y₀)
      (dist (SimpleGraph.MetricGraph.vertex v₀) w) → γ₁ ε ≠ γ₂ ε)
    (hnot_int : SimpleGraph.MetricGraph.vertex v₀ ∉ SimpleGraph.MetricGraph.interval y₀ w)
    (hperim : dist (SimpleGraph.MetricGraph.vertex v₀) y₀ +
      dist (SimpleGraph.MetricGraph.vertex v₀) w + dist y₀ w < 2 * Real.pi) : False := by
  let dy := dist (SimpleGraph.MetricGraph.vertex v₀) y₀
  let dw := dist (SimpleGraph.MetricGraph.vertex v₀) w
  let ε := min (min dy dw) ℓ / 2
  have hε0 : 0 < ε := by
    dsimp only [ε, dy, dw]
    positivity
  have hε_lt_ell : ε < ℓ := by
    have hmr : min (min dy dw) ℓ ≤ ℓ := min_le_right _ _
    dsimp only [ε]
    linarith
  have hε_min : ε ≤ min dy dw := by
    have hml : min (min dy dw) ℓ ≤ min dy dw := min_le_left _ _
    dsimp only [ε] at hε0 ⊢
    linarith
  have hε1 : ε ≤ dy := hε_min.trans (min_le_left _ _)
  have hε2 : ε ≤ dw := hε_min.trans (min_le_right _ _)
  obtain ⟨d₁, t₁, hf1, _, hγ1_eq, hd1⟩ :=
    exists_dart_of_geodesic_vertex hw hγ₁ hε0 hε_lt_ell hε1
  obtain ⟨d₂, t₂, hf2, ht2_0, hγ2_eq, hd2⟩ :=
    exists_dart_of_geodesic_vertex hw hγ₂ hε0 hε_lt_ell hε2
  have ht_eq : t₁ = t₂ :=
    Subtype.ext (((eq_div_iff hℓ.ne').mpr hd1).trans ((eq_div_iff hℓ.ne').mpr hd2).symm)
  have hne_edge : d₁.edge ≠ d₂.edge := by
    intro he
    rcases (SimpleGraph.dart_edge_eq_iff d₁ d₂).mp he with rfl | rfl
    · exact hdiv ε hε0 hε_min (hγ1_eq.trans (ht_eq ▸ hγ2_eq.symm))
    · exact d₂.snd_ne_fst (hf1.trans hf2.symm)
  have hp_eq : (SimpleGraph.MetricGraph.vertex v₀ : SimpleGraph.MetricGraph W) =
      SimpleGraph.MetricGraph.edgePoint d₂ 0 := by
    rw [SimpleGraph.MetricGraph.edgePoint_zero, hf2]
  have hval1 : slitCoord hℓ hgirth d₂ 0 zero_lt_one (γ₁ ε) = ε := by
    rw [hγ1_eq, slitCoord_edgePoint_of_edge_ne hℓ hgirth hne_edge 0 zero_lt_one t₁,
      Set.Icc.coe_zero, zero_mul, zero_add, hf1, ← hf2, cutVertDist_fst hℓ, mul_zero, zero_add]
    have hadj_fst : W.graph.Adj d₂.fst d₁.snd := hf2.trans hf1.symm ▸ d₁.adj
    have hne_sym : s(d₂.fst, d₁.snd) ≠ d₂.edge := by
      have : s(d₂.fst, d₁.snd) = d₁.edge := by
        change s(d₂.fst, d₁.snd) = s(d₁.fst, d₁.snd)
        rw [hf2, hf1]
      rwa [this]
    rw [cutVertDist_adj_fst hℓ d₂ hadj_fst hne_sym, zero_add]
    exact hd1
  have hval2 : slitCoord hℓ hgirth d₂ 0 zero_lt_one (γ₂ ε) = (cutCap ℓ + ℓ) - ε := by
    rw [hγ2_eq, slitCoord_edgePoint_self]
    unfold slitBranch
    rw [Set.Icc.coe_zero, ite_eq_right (not_le.mpr ht2_0), sub_zero, hd2]
  exact contrad_of_slit_rays hℓ hw hgirth d₂ 0 zero_lt_one (hp_eq ▸ hγ₁) (hp_eq ▸ hγ₂) hε0
    (hp_eq ▸ hε1) (hp_eq ▸ hε2) hval1 hval2 (hp_eq ▸ hnot_int) (hp_eq ▸ hperim)

private lemma mem_interval_of_diverging_edgePoint {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) (t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    {y₀ w : SimpleGraph.MetricGraph W}
    (hb1 : 0 < dist (SimpleGraph.MetricGraph.edgePoint d t) y₀)
    (hb2 : 0 < dist (SimpleGraph.MetricGraph.edgePoint d t) w)
    {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : SimpleGraph.MetricGraph.IsGeodesic (SimpleGraph.MetricGraph.edgePoint d t) y₀ γ₁)
    (hγ₂ : SimpleGraph.MetricGraph.IsGeodesic (SimpleGraph.MetricGraph.edgePoint d t) w γ₂)
    (hdiv : ∀ ε, 0 < ε → ε ≤ min (dist (SimpleGraph.MetricGraph.edgePoint d t) y₀)
      (dist (SimpleGraph.MetricGraph.edgePoint d t) w) → γ₁ ε ≠ γ₂ ε)
    (hnot_int : SimpleGraph.MetricGraph.edgePoint d t ∉ SimpleGraph.MetricGraph.interval y₀ w)
    (hperim : dist (SimpleGraph.MetricGraph.edgePoint d t) y₀ +
      dist (SimpleGraph.MetricGraph.edgePoint d t) w + dist y₀ w < 2 * Real.pi) : False := by
  let dy := dist (SimpleGraph.MetricGraph.edgePoint d t) y₀
  let dw := dist (SimpleGraph.MetricGraph.edgePoint d t) w
  let ε := min (min dy dw) (min ((t : ℝ) * ℓ) ((1 - (t : ℝ)) * ℓ)) / 2
  have htl_pos : 0 < (t : ℝ) * ℓ := mul_pos ht0 hℓ
  have h1tl_pos : 0 < (1 - (t : ℝ)) * ℓ := mul_pos (sub_pos.mpr ht1) hℓ
  have hε0 : 0 < ε := by
    dsimp only [ε, dy, dw]
    positivity
  have h2ε_R : 2 * ε ≤ min ((t : ℝ) * ℓ) ((1 - (t : ℝ)) * ℓ) := by
    have hmr := min_le_right (min dy dw) (min ((t : ℝ) * ℓ) ((1 - (t : ℝ)) * ℓ))
    dsimp only [ε]
    linarith
  have hε_min : ε ≤ min dy dw := by
    have hml := min_le_left (min dy dw) (min ((t : ℝ) * ℓ) ((1 - (t : ℝ)) * ℓ))
    dsimp only [ε] at hε0 ⊢
    linarith
  have hε1 : ε ≤ dy := hε_min.trans (min_le_left _ _)
  have hε2 : ε ≤ dw := hε_min.trans (min_le_right _ _)
  have hε_lo : ε < (t : ℝ) * ℓ := by linarith [h2ε_R.trans (min_le_left _ _)]
  have hε_hi : ε < (1 - (t : ℝ)) * ℓ := by linarith [h2ε_R.trans (min_le_right _ _)]
  have hdγ1 : dist (SimpleGraph.MetricGraph.edgePoint d t) (γ₁ ε) = ε := by
    rw [← hγ₁.map_zero, hγ₁.dist_eq ⟨le_rfl, dist_nonneg⟩ ⟨hε0.le, hε1⟩,
      zero_sub, abs_neg, abs_of_nonneg hε0.le]
  have hdγ2 : dist (SimpleGraph.MetricGraph.edgePoint d t) (γ₂ ε) = ε := by
    rw [← hγ₂.map_zero, hγ₂.dist_eq ⟨le_rfl, dist_nonneg⟩ ⟨hε0.le, hε2⟩,
      zero_sub, abs_neg, abs_of_nonneg hε0.le]
  have hslit_minus : slitCoord hℓ hgirth d t ht1
      (SimpleGraph.MetricGraph.edgePoint d (unitIntervalSub hℓ hε0 t hε_lo)) = ε := by
    rw [slitCoord_edgePoint_self]
    unfold slitBranch unitIntervalSub
    rw [ite_eq_left (by linarith [div_pos hε0 hℓ]), sub_sub_cancel, div_mul_cancel₀ _ hℓ.ne']
  have hslit_plus : slitCoord hℓ hgirth d t ht1
      (SimpleGraph.MetricGraph.edgePoint d (unitIntervalAdd hℓ hε0 t hε_hi)) =
        (cutCap ℓ + ℓ) - ε := by
    rw [slitCoord_edgePoint_self]
    unfold slitBranch unitIntervalAdd
    rw [ite_eq_right (by linarith [div_pos hε0 hℓ]), add_sub_cancel_left, div_mul_cancel₀ _ hℓ.ne']
  rcases eq_edgePoint_sub_or_add_of_dist_eq hℓ hw d hε0 hε_lo hε_hi hdγ1 with h1 | h1 <;>
    rcases eq_edgePoint_sub_or_add_of_dist_eq hℓ hw d hε0 hε_lo hε_hi hdγ2 with h2 | h2
  · exact hdiv ε hε0 hε_min (h1.trans h2.symm)
  · exact contrad_of_slit_rays hℓ hw hgirth d t ht1 hγ₁ hγ₂ hε0 hε1 hε2
      (h1.symm ▸ hslit_minus) (h2.symm ▸ hslit_plus) hnot_int hperim
  · exact contrad_of_slit_rays hℓ hw hgirth d t ht1 hγ₂ hγ₁ hε0 hε2 hε1
      (h2.symm ▸ hslit_minus) (h1.symm ▸ hslit_plus)
      (SimpleGraph.MetricGraph.interval_comm y₀ w ▸ hnot_int)
      (by rw [dist_comm w y₀]; linarith)
  · exact hdiv ε hε0 hε_min (h1.trans h2.symm)

private lemma mem_interval_of_diverging_geodesics {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {pStar y₀ w : SimpleGraph.MetricGraph W} (hpy : pStar ≠ y₀) (hpw : pStar ≠ w)
    {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : SimpleGraph.MetricGraph.IsGeodesic pStar y₀ γ₁)
    (hγ₂ : SimpleGraph.MetricGraph.IsGeodesic pStar w γ₂)
    (hdiv : ∀ ε, 0 < ε → ε ≤ min (dist pStar y₀) (dist pStar w) → γ₁ ε ≠ γ₂ ε)
    (hperim : dist pStar y₀ + dist pStar w + dist y₀ w < 2 * Real.pi) :
    pStar ∈ SimpleGraph.MetricGraph.interval y₀ w := by
  by_contra hnot_int
  have hb1 : 0 < dist pStar y₀ := dist_pos.mpr hpy
  have hb2 : 0 < dist pStar w := dist_pos.mpr hpw
  induction pStar using SimpleGraph.MetricGraph.ind with
  | vertex v₀ =>
    exact mem_interval_of_diverging_vertex hℓ hw hgirth hb1 hb2 hγ₁ hγ₂ hdiv hnot_int hperim
  | edgePoint d t ht0 ht1 =>
    exact mem_interval_of_diverging_edgePoint hℓ hw hgirth d t ht0 ht1 hb1 hb2 hγ₁ hγ₂ hdiv
      hnot_int hperim

private lemma isClosed_geodesic_tripodSet {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {x₀ y₀ w : SimpleGraph.MetricGraph W} {γ : ℝ → SimpleGraph.MetricGraph W}
    (hγ : SimpleGraph.MetricGraph.IsGeodesic x₀ y₀ γ) :
    IsClosed { s ∈ Set.Icc 0 (dist x₀ y₀) | s + dist (γ s) w = dist x₀ w } := by
  have hcont : ContinuousOn (fun s : ℝ => s + dist (γ s) w) (Set.Icc 0 (dist x₀ y₀)) := by
    refine Metric.continuousOn_iff.mpr fun s₁ hs₁ ε hε => ?_
    refine ⟨ε / 2, half_pos hε, fun s₂ hs₂ hs12 => ?_⟩
    rw [Real.dist_eq] at hs12 ⊢
    have hd_sub : |dist (γ s₂) w - dist (γ s₁) w| ≤ |s₂ - s₁| := by
      have htri1 := dist_triangle (γ s₂) (γ s₁) w
      have htri2 := dist_triangle (γ s₁) (γ s₂) w
      rw [dist_comm (γ s₁) (γ s₂)] at htri2
      rw [hγ.dist_eq hs₂ hs₁] at htri1 htri2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(s₂ + dist (γ s₂) w) - (s₁ + dist (γ s₁) w)|
        = |(s₂ - s₁) + (dist (γ s₂) w - dist (γ s₁) w)| := by ring_nf
      _ ≤ |s₂ - s₁| + |dist (γ s₂) w - dist (γ s₁) w| := abs_add_le _ _
      _ ≤ 2 * |s₂ - s₁| := by linarith
      _ < ε := by linarith
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

private lemma mem_interval_of_max_tripodSet {U : Type u} [Finite U]
    {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {x₀ y₀ w : SimpleGraph.MetricGraph W} {γ : ℝ → SimpleGraph.MetricGraph W}
    (hγ : SimpleGraph.MetricGraph.IsGeodesic x₀ y₀ γ)
    (hperim : dist x₀ y₀ + dist x₀ w + dist y₀ w < 2 * Real.pi)
    {sStar : ℝ} (hs_Icc : sStar ∈ Set.Icc 0 (dist x₀ y₀))
    (hs_eq : sStar + dist (γ sStar) w = dist x₀ w)
    (hs_max : IsMaxOn id { s ∈ Set.Icc 0 (dist x₀ y₀) | s + dist (γ s) w = dist x₀ w } sStar) :
    γ sStar ∈ SimpleGraph.MetricGraph.interval y₀ w := by
  let pStar := γ sStar
  by_cases hpy : pStar = y₀
  · exact hpy ▸ SimpleGraph.MetricGraph.left_mem_interval y₀ w
  by_cases hpw : pStar = w
  · exact hpw ▸ SimpleGraph.MetricGraph.right_mem_interval y₀ w
  have hγ_plus : SimpleGraph.MetricGraph.IsGeodesic pStar y₀ (fun u => γ (sStar + u)) := by
    have hsub := hγ.subsegment hs_Icc.1 hs_Icc.2 le_rfl
    rwa [hγ.map_dist] at hsub
  obtain ⟨γw, hγw⟩ := SimpleGraph.MetricGraph.exists_isGeodesic pStar w
  have hdp_y : dist pStar y₀ = dist x₀ y₀ - sStar := by
    dsimp only [pStar]
    conv_lhs => rw [← hγ.map_dist]
    rw [hγ.dist_eq hs_Icc ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hs_Icc.2)]
  refine mem_interval_of_diverging_geodesics hℓ hw hgirth hpy hpw hγ_plus hγw
    (fun ε hε0 hε_min heq => ?_) ?_
  · have hε_y : ε ≤ dist x₀ y₀ - sStar := (hε_min.trans (min_le_left _ _)).trans_eq hdp_y
    have hε_w : ε ≤ dist pStar w := hε_min.trans (min_le_right _ _)
    have hmem' : sStar + ε ∈ { s ∈ Set.Icc 0 (dist x₀ y₀) | s + dist (γ s) w = dist x₀ w } := by
      refine ⟨⟨by linarith [hs_Icc.1], by linarith⟩, ?_⟩
      have hγw_rem : dist (γw ε) w = dist pStar w - ε := by
        conv_lhs => rw [← hγw.map_dist]
        rw [hγw.dist_eq ⟨hε0.le, hε_w⟩ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hε_w)]
      change (sStar + ε) + dist (γ (sStar + ε)) w = dist x₀ w
      rw [heq, hγw_rem]
      linarith
    have hle_s : sStar + ε ≤ sStar := hs_max hmem'
    linarith
  · linarith [hs_Icc.1]

private lemma dist_geodesic_tripod_eq {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {x₀ y₀ w : SimpleGraph.MetricGraph W} {γ : ℝ → SimpleGraph.MetricGraph W}
    (hγ : SimpleGraph.MetricGraph.IsGeodesic x₀ y₀ γ)
    (hperim : dist x₀ y₀ + dist x₀ w + dist y₀ w < 2 * Real.pi) :
    let Lx := (dist x₀ y₀ + dist x₀ w - dist y₀ w) / 2
    let Lw := (dist x₀ w + dist y₀ w - dist x₀ y₀) / 2
    dist w (γ Lx) = Lw := by
  intro Lx Lw
  let S : Set ℝ := { s ∈ Set.Icc 0 (dist x₀ y₀) | s + dist (γ s) w = dist x₀ w }
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, dist_nonneg⟩, ?_⟩
    rw [hγ.map_zero, zero_add]
  have hS_comp : IsCompact S :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_geodesic_tripodSet hγ) fun _ hs => hs.1
  obtain ⟨sStar, ⟨hs_Icc, hs_eq⟩, hs_max⟩ :=
    hS_comp.exists_isMaxOn ⟨0, h0_mem⟩ continuousOn_id
  have hyz_eq : dist y₀ (γ sStar) + dist (γ sStar) w = dist y₀ w :=
    SimpleGraph.MetricGraph.mem_interval_iff.mp
      (mem_interval_of_max_tripodSet hℓ hw hgirth hγ hperim hs_Icc hs_eq hs_max)
  have hdp_y : dist y₀ (γ sStar) = dist x₀ y₀ - sStar := by
    rw [dist_comm]
    conv_lhs => rw [← hγ.map_dist]
    rw [hγ.dist_eq hs_Icc ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hs_Icc.2)]
  have hs_Lx : sStar = Lx := by
    dsimp only [Lx]
    linarith
  rw [← hs_Lx, dist_comm w (γ sStar)]
  dsimp only [Lw]
  linarith

end MetricTripod

/-! ### 5. Euclidean sector midpoints and the Bruhat–Tits CN inequality -/

section ConeCAT0

private lemma sector_midpoint_trig_identities {r₁ r₂ θ r_m α : ℝ}
    (hr₁ : 0 < r₁) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hrm_pos : 0 < r_m)
    (hα0_ge : 0 ≤ α) (hα_le_π : α ≤ Real.pi)
    (hrm_sq : r_m ^ 2 = ((r₁ + r₂ * Real.cos θ) / 2) ^ 2 + (r₂ * Real.sin θ / 2) ^ 2)
    (hrm_cos : r_m * Real.cos α = (r₁ + r₂ * Real.cos θ) / 2)
    (hrm_sin : r_m * Real.sin α = r₂ * Real.sin θ / 2)
    (hmy : 0 < r₂ * Real.sin θ / 2) :
    0 < α ∧ α < θ ∧
      r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m ∧
      r₁ * Real.sin α = r₂ * Real.sin (θ - α) := by
  let mx := (r₁ + r₂ * Real.cos θ) / 2
  let my := r₂ * Real.sin θ / 2
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hα0 : 0 < α := by
    by_contra hle
    have hα_eq0 : α = 0 := le_antisymm (not_lt.mp hle) hα0_ge
    rw [hα_eq0, Real.sin_zero, mul_zero] at hrm_sin
    linarith
  have hrm_sin_sub : r_m * Real.sin (θ - α) = r₁ * Real.sin θ / 2 := by
    calc r_m * Real.sin (θ - α)
        = Real.sin θ * (r_m * Real.cos α) - Real.cos θ * (r_m * Real.sin α) := by
            rw [Real.sin_sub]
            ring
      _ = Real.sin θ * mx - Real.cos θ * my := by rw [hrm_cos, hrm_sin]
      _ = r₁ * Real.sin θ / 2 := by
            dsimp only [mx, my]
            ring
  have hsin_sub_pos : 0 < Real.sin (θ - α) := by
    have hpos : 0 < r_m * Real.sin (θ - α) := by
      rw [hrm_sin_sub]
      positivity
    exact (mul_pos_iff_of_pos_left hrm_pos).mp hpos
  have hα_lt_θ : α < θ := by
    by_contra hge
    have h1 : 0 ≤ α - θ := sub_nonneg.mpr (not_lt.mp hge)
    have h2 : α - θ ≤ Real.pi := by linarith
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    have hneg : Real.sin (θ - α) = -Real.sin (α - θ) := by
      rw [← Real.sin_neg, neg_sub]
    linarith
  have hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m := by
    apply mul_left_cancel₀ hrm_pos.ne'
    calc r_m * (r₁ * Real.cos α + r₂ * Real.cos (θ - α))
        = (r₁ + r₂ * Real.cos θ) * (r_m * Real.cos α) +
            (r₂ * Real.sin θ) * (r_m * Real.sin α) := by
              rw [Real.cos_sub]
              ring
      _ = (r₁ + r₂ * Real.cos θ) * mx + (r₂ * Real.sin θ) * my := by rw [hrm_cos, hrm_sin]
      _ = 2 * (mx ^ 2 + my ^ 2) := by
            dsimp only [mx, my]
            ring
      _ = r_m * (2 * r_m) := by
            rw [← hrm_sq]
            ring
  have hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α) := by
    apply mul_left_cancel₀ hrm_pos.ne'
    calc r_m * (r₁ * Real.sin α)
        = r₁ * my := by
            rw [show r_m * (r₁ * Real.sin α) = r₁ * (r_m * Real.sin α) by ring, hrm_sin]
      _ = r₂ * Real.sin θ * mx - r₂ * Real.cos θ * my := by
            dsimp only [mx, my]
            ring
      _ = r₂ * Real.sin θ * (r_m * Real.cos α) - r₂ * Real.cos θ * (r_m * Real.sin α) := by
            rw [hrm_cos, hrm_sin]
      _ = r_m * (r₂ * Real.sin (θ - α)) := by
            rw [Real.sin_sub]
            ring
  exact ⟨hα0, hα_lt_θ, hid1, hid2⟩

private lemma sector_midpoint_params {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ r_m α : ℝ, 0 < r_m ∧ 0 < α ∧ α < θ ∧
      4 * r_m ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ ∧
      2 * r_m ≤ r₁ + r₂ ∧
      r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m ∧
      r₁ * Real.sin α = r₂ * Real.sin (θ - α) := by
  let mx := (r₁ + r₂ * Real.cos θ) / 2
  let my := r₂ * Real.sin θ / 2
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hmy : 0 < my := by
    dsimp only [my]
    positivity
  let r_m := Real.sqrt (mx ^ 2 + my ^ 2)
  have hrm_sq : r_m ^ 2 = mx ^ 2 + my ^ 2 := Real.sq_sqrt (by positivity)
  have hrm_pos : 0 < r_m := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg mx])
  have h4rm : 4 * r_m ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ := by
    rw [hrm_sq]
    dsimp only [mx, my]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have h2rm_le : 2 * r_m ≤ r₁ + r₂ := by
    have hsq : (2 * r_m) ^ 2 ≤ (r₁ + r₂) ^ 2 := by
      nlinarith [Real.cos_le_one θ, mul_pos hr₁ hr₂]
    nlinarith
  have hdiv_lt1 : mx / r_m < 1 := (div_lt_one hrm_pos).mpr (by nlinarith)
  have hdiv_gt_neg1 : -1 < mx / r_m := by
    rw [lt_div_iff₀ hrm_pos]
    nlinarith
  let α := Real.arccos (mx / r_m)
  have hcosα : Real.cos α = mx / r_m := Real.cos_arccos hdiv_gt_neg1.le hdiv_lt1.le
  have hrm_cos : r_m * Real.cos α = mx := by rw [hcosα, mul_div_cancel₀ _ hrm_pos.ne']
  have hsinα : Real.sin α = my / r_m := by
    dsimp only [α]
    have hsq_sub : 1 - (mx / r_m) ^ 2 = (my / r_m) ^ 2 := by
      field_simp [hrm_pos.ne']
      linarith [hrm_sq]
    rw [Real.sin_arccos, hsq_sub, Real.sqrt_sq (div_nonneg hmy.le hrm_pos.le)]
  have hrm_sin : r_m * Real.sin α = my := by rw [hsinα, mul_div_cancel₀ _ hrm_pos.ne']
  obtain ⟨hα0, hα_lt_θ, hid1, hid2⟩ :=
    sector_midpoint_trig_identities hr₁ hθ0 hθπ hrm_pos (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) hrm_sq hrm_cos hrm_sin hmy
  exact ⟨r_m, α, hrm_pos, hα0, hα_lt_θ, h4rm, h2rm_le, hid1, hid2⟩

private lemma two_rm_cos_plus {r₁ r₂ r_m θ α : ℝ}
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α)) (ψ : ℝ) :
    2 * r_m * Real.cos ψ = r₁ * Real.cos (ψ + α) + r₂ * Real.cos (ψ - (θ - α)) := by
  calc 2 * r_m * Real.cos ψ
      = (r₁ * Real.cos α + r₂ * Real.cos (θ - α)) * Real.cos ψ -
          (r₁ * Real.sin α - r₂ * Real.sin (θ - α)) * Real.sin ψ := by
            rw [hid1, hid2]
            ring
    _ = r₁ * Real.cos (ψ + α) + r₂ * Real.cos (ψ - (θ - α)) := by
          rw [Real.cos_add ψ α, Real.cos_sub ψ (θ - α)]
          ring

private lemma two_rm_cos_minus {r₁ r₂ r_m θ α : ℝ}
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α)) (ψ : ℝ) :
    2 * r_m * Real.cos ψ = r₁ * Real.cos (ψ - α) + r₂ * Real.cos (ψ + (θ - α)) := by
  calc 2 * r_m * Real.cos ψ
      = (r₁ * Real.cos α + r₂ * Real.cos (θ - α)) * Real.cos ψ +
          (r₁ * Real.sin α - r₂ * Real.sin (θ - α)) * Real.sin ψ := by
            rw [hid1, hid2]
            ring
    _ = r₁ * Real.cos (ψ - α) + r₂ * Real.cos (ψ + (θ - α)) := by
          rw [Real.cos_sub ψ α, Real.cos_add ψ (θ - α)]
          ring

private lemma cosine_cn_large_perim {r₁ r₂ r_m θ α α₁ α₂ φ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrm : 0 < r_m)
    (hα0 : 0 < α) (hαθ : α < θ) (hθπ : θ < Real.pi)
    (hα1_π : α₁ ≤ Real.pi) (hα2_π : α₂ ≤ Real.pi)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ α₁ + α) (hφ2 : φ ≤ α₂ + (θ - α))
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α))
    (hperim : 2 * Real.pi ≤ α₁ + α₂ + θ) :
    r₁ * Real.cos α₁ + r₂ * Real.cos α₂ ≤ 2 * r_m * Real.cos φ := by
  rcases le_or_gt (α₁ + α) Real.pi with h1 | h1
  · have hcos_φ : Real.cos (α₁ + α) ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφ0 h1 hφ1
    have hcos_2 : Real.cos α₂ ≤ Real.cos (α₁ + θ) := by
      rw [← Real.cos_two_pi_sub (α₁ + θ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hα2_π (by linarith)
    calc r₁ * Real.cos α₁ + r₂ * Real.cos α₂
        ≤ r₁ * Real.cos α₁ + r₂ * Real.cos (α₁ + θ) := by nlinarith
      _ = 2 * r_m * Real.cos (α₁ + α) := by
          rw [two_rm_cos_minus hid1 hid2 (α₁ + α),
            show α₁ + α - α = α₁ by ring,
            show α₁ + α + (θ - α) = α₁ + θ by ring]
      _ ≤ 2 * r_m * Real.cos φ := by nlinarith
  · rcases le_or_gt (α₂ + (θ - α)) Real.pi with h2 | h2
    · have hcos_φ : Real.cos (α₂ + (θ - α)) ≤ Real.cos φ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hφ0 h2 hφ2
      have hcos_1 : Real.cos α₁ ≤ Real.cos (α₂ + θ) := by
        rw [← Real.cos_two_pi_sub (α₂ + θ)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hα1_π (by linarith)
      calc r₁ * Real.cos α₁ + r₂ * Real.cos α₂
          ≤ r₁ * Real.cos (α₂ + θ) + r₂ * Real.cos α₂ := by nlinarith
        _ = 2 * r_m * Real.cos (α₂ + (θ - α)) := by
            rw [two_rm_cos_plus hid1 hid2 (α₂ + (θ - α)),
              show α₂ + (θ - α) + α = α₂ + θ by ring,
              show α₂ + (θ - α) - (θ - α) = α₂ by ring]
        _ ≤ 2 * r_m * Real.cos φ := by nlinarith
    · have hcos_1 : Real.cos α₁ ≤ -Real.cos α := by
        rw [← Real.cos_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hα1_π (by linarith)
      have hcos_2 : Real.cos α₂ ≤ -Real.cos (θ - α) := by
        rw [← Real.cos_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hα2_π (by linarith)
      have hcos_φ : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
      nlinarith

private lemma cos_add_le_cos_sub_of_Icc {a b : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi) (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) :
    Real.cos (b + a) ≤ Real.cos (a - b) := by
  rw [add_comm b a, Real.cos_add, Real.cos_sub]
  nlinarith [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha0 haπ)
    (Real.sin_nonneg_of_nonneg_of_le_pi hb0 hbπ)]

private lemma cosine_cn_tripod {r₁ r₂ r_m θ α Lx Ly h φ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrm : 0 < r_m)
    (hLx0 : 0 ≤ Lx) (hLy0 : 0 ≤ Ly) (hh0 : 0 ≤ h)
    (hθ_eq : Lx + Ly = θ)
    (h1_lt : Lx + h < Real.pi) (h2_lt : Ly + h < Real.pi)
    (hα0 : 0 < α) (hαθ : α < θ)
    (hφ0 : 0 ≤ φ) (hφ_le : φ ≤ h + |α - Lx|)
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α)) :
    r₁ * Real.cos (Lx + h) + r₂ * Real.cos (Ly + h) ≤ 2 * r_m * Real.cos φ := by
  let ψ := h + |α - Lx|
  rcases le_total Lx α with hle | hle
  · have hψ_eq : ψ = h + (α - Lx) := by
      dsimp only [ψ]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hψ_lt : ψ < Real.pi := by linarith
    have hcos_φ : Real.cos ψ ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφ0 hψ_lt.le hφ_le
    have hid_ψ : 2 * r_m * Real.cos ψ = r₁ * Real.cos (h - Lx) + r₂ * Real.cos (Ly + h) := by
      rw [two_rm_cos_minus hid1 hid2 ψ,
        show ψ - α = h - Lx by linarith,
        show ψ + (θ - α) = Ly + h by linarith]
    have hdiff := cos_add_le_cos_sub_of_Icc hh0 (by linarith) hLx0 (by linarith)
    nlinarith
  · have hψ_eq : ψ = h + (Lx - α) := by
      dsimp only [ψ]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hψ_lt : ψ < Real.pi := by linarith
    have hcos_φ : Real.cos ψ ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφ0 hψ_lt.le hφ_le
    have hid_ψ : 2 * r_m * Real.cos ψ = r₁ * Real.cos (Lx + h) + r₂ * Real.cos (h - Ly) := by
      rw [two_rm_cos_plus hid1 hid2 ψ,
        show ψ + α = Lx + h by linarith,
        show ψ - (θ - α) = h - Ly by linarith]
    have hdiff := cos_add_le_cos_sub_of_Icc hh0 (by linarith) hLy0 (by linarith)
    nlinarith

private lemma dist_sq_ray {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (p q : ConeBase G ℓ hℓ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dist (.ray p r₁ hr₁ : ConeCarrier G ℓ hℓ) (.ray q r₂ hr₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (dist p q) :=
  coneFormula_sq hr₁.le hr₂.le (dist p q)

private lemma dist_sq_apex_right {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (p : ConeBase G ℓ hℓ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    dist (.ray p r₁ hr₁ : ConeCarrier G ℓ hℓ) .apex ^ 2 = r₁ ^ 2 := by
  change coneFormula r₁ 0 Real.pi ^ 2 = r₁ ^ 2
  rw [coneFormula_zero_right hr₁.le]

private lemma dist_sq_apex_left {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (p : ConeBase G ℓ hℓ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    dist (.apex : ConeCarrier G ℓ hℓ) (.ray p r₁ hr₁) ^ 2 = r₁ ^ 2 := by
  rw [dist_comm, dist_sq_apex_right]

private lemma exists_mid_apex_left {V : Type u} [Finite V] {G : SimpleGraph V}
    {ℓ : ℝ} {hℓ : 0 < ℓ} (v : ConeCarrier G ℓ hℓ) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.apex : ConeCarrier G ℓ hℓ) v (1 / 2) m := by
  cases v with
  | apex =>
    refine ⟨.apex, fun z => ?_⟩
    rw [dist_self]
    linarith
  | ray q r₂ hr₂ =>
    refine ⟨.ray q (r₂ / 2) (half_pos hr₂), fun z => ?_⟩
    cases z with
    | apex =>
      rw [dist_sq_apex_left, dist_self, dist_sq_apex_left]
      linarith
    | ray w r hr =>
      rw [dist_sq_ray, dist_sq_apex_right, dist_sq_ray, dist_sq_apex_left]
      linarith

private lemma exists_mid_apex_right {V : Type u} [Finite V] {G : SimpleGraph V}
    {ℓ : ℝ} {hℓ : 0 < ℓ} (p : ConeBase G ℓ hℓ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.ray p r₁ hr₁ : ConeCarrier G ℓ hℓ) .apex (1 / 2) m := by
  refine ⟨.ray p (r₁ / 2) (half_pos hr₁), fun z => ?_⟩
  cases z with
  | apex =>
    rw [dist_sq_apex_left, dist_sq_apex_left, dist_self, dist_sq_apex_right]
    linarith
  | ray w r hr =>
    rw [dist_sq_ray, dist_sq_ray, dist_sq_apex_right, dist_sq_apex_right]
    linarith

private lemma exists_mid_same_ray {V : Type u} [Finite V] {G : SimpleGraph V}
    {ℓ : ℝ} {hℓ : 0 < ℓ} {p q : ConeBase G ℓ hℓ} (hpq : p = q)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.ray p r₁ hr₁) (.ray q r₂ hr₂) (1 / 2) m := by
  subst hpq
  refine ⟨.ray p ((r₁ + r₂) / 2) (by positivity), fun z => ?_⟩
  cases z with
  | apex =>
    rw [dist_sq_apex_left, dist_sq_apex_left, dist_sq_apex_left, dist_sq_ray, dist_self,
      Real.cos_zero]
    linarith
  | ray w r hr =>
    rw [dist_sq_ray, dist_sq_ray, dist_sq_ray, dist_sq_ray, dist_self, Real.cos_zero]
    linarith

private lemma isPointAt_collinear_ray {V : Type u} [Finite V] {G : SimpleGraph V}
    {ℓ : ℝ} {hℓ : 0 < ℓ} {p q : ConeBase G ℓ hℓ} (hdpq : dist p q = Real.pi)
    (hcos_sum : ∀ w : ConeBase G ℓ hℓ, Real.cos (dist w p) + Real.cos (dist w q) ≤ 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hlt : r₁ < r₂) :
    IsPointAt (.ray p r₁ hr₁ : ConeCarrier G ℓ hℓ) (.ray q r₂ hr₂) (1 / 2)
      (.ray q ((r₂ - r₁) / 2) (by linarith)) := by
  intro z
  cases z with
  | apex =>
    rw [dist_sq_apex_left, dist_sq_apex_left, dist_sq_apex_left, dist_sq_ray, hdpq, Real.cos_pi]
    linarith
  | ray w r hr =>
    rw [dist_sq_ray, dist_sq_ray, dist_sq_ray, dist_sq_ray, hdpq, Real.cos_pi]
    nlinarith [hcos_sum w, mul_pos hr hr₁]

private lemma exists_mid_collinear {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {p q : ConeBase G ℓ hℓ} (hdpq : dist p q = Real.pi)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.ray p r₁ hr₁) (.ray q r₂ hr₂) (1 / 2) m := by
  have hcos_sum : ∀ w : ConeBase G ℓ hℓ, Real.cos (dist w p) + Real.cos (dist w q) ≤ 0 := by
    intro w
    have htri : Real.pi ≤ dist w p + dist w q := by
      have h := dist_triangle p w q
      rw [dist_comm p w] at h
      linarith
    have h1 : Real.cos (dist w p) ≤ -Real.cos (dist w q) := by
      rw [← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (baseDist_le_pi G ℓ hℓ w q))
        (baseDist_le_pi G ℓ hℓ w p) (by linarith)
    linarith
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · exact ⟨_, isPointAt_collinear_ray hdpq hcos_sum hr₁ hr₂ hlt⟩
  · refine ⟨.apex, fun z => ?_⟩
    cases z with
    | apex =>
      rw [dist_self, dist_sq_apex_left, dist_sq_apex_left, dist_sq_ray, hdpq, Real.cos_pi, heq]
      linarith
    | ray w r hr =>
      rw [dist_sq_apex_right, dist_sq_ray, dist_sq_ray, dist_sq_ray, hdpq, Real.cos_pi]
      subst heq
      nlinarith [hcos_sum w, mul_pos hr hr₁]
  · have hsym := isPointAt_collinear_ray (dist_comm p q ▸ hdpq)
      (fun w => by linarith [hcos_sum w]) hr₂ hr₁ hgt
    refine ⟨.ray p ((r₁ - r₂) / 2) (by linarith), fun z => ?_⟩
    have hz := hsym z
    rw [dist_comm (ConeCarrier.ray q r₂ hr₂) (ConeCarrier.ray p r₁ hr₁)] at hz
    linarith

private lemma dist_lt_pi_of_perim_lt_two_pi {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {p q r : ConeBase G ℓ hℓ}
    (hperim : dist p q + dist p r + dist q r < 2 * Real.pi) :
    dist p q < Real.pi := by
  by_contra hge
  have heq : dist p q = Real.pi := le_antisymm (baseDist_le_pi G ℓ hℓ p q) (not_lt.mp hge)
  have htri := dist_triangle p r q
  rw [dist_comm r q] at htri
  linarith

private lemma cosine_cn_sector_small_perim {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (c : G.ConnectedComponent)
    {x₀ y₀ w₀ : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)}
    {γ : ℝ → SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)}
    (hγ : SimpleGraph.MetricGraph.IsGeodesic x₀ y₀ γ)
    {r₁ r₂ r_m α : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrm_pos : 0 < r_m)
    (hθ_ltπ : dist (ConeBase.mk c x₀) ⟨c, y₀⟩ < Real.pi)
    (hα0 : 0 < α) (hαθ : α < dist (ConeBase.mk c x₀) ⟨c, y₀⟩)
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (dist (ConeBase.mk c x₀) ⟨c, y₀⟩ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (dist (ConeBase.mk c x₀) ⟨c, y₀⟩ - α))
    (hsmall : dist (ConeBase.mk c w₀) ⟨c, x₀⟩ + dist (ConeBase.mk c w₀) ⟨c, y₀⟩ +
        dist (ConeBase.mk c x₀) ⟨c, y₀⟩ < 2 * Real.pi) :
    r₁ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, x₀⟩) +
        r₂ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, y₀⟩) ≤
      2 * r_m * Real.cos (dist (ConeBase.mk c w₀) ⟨c, γ α⟩) := by
  let θ := dist (ConeBase.mk c x₀) ⟨c, y₀⟩
  let α₁ := dist (ConeBase.mk c w₀) ⟨c, x₀⟩
  let α₂ := dist (ConeBase.mk c w₀) ⟨c, y₀⟩
  let φ := dist (ConeBase.mk c w₀) ⟨c, γ α⟩
  have hθ_val : θ = dist x₀ y₀ := dist_coneBase_eq_of_lt_pi G ℓ hℓ c hθ_ltπ
  have hα1_ltπ : α₁ < Real.pi :=
    dist_lt_pi_of_perim_lt_two_pi G hℓ (r := ⟨c, y₀⟩) hsmall
  have hα2_ltπ : α₂ < Real.pi := by
    refine dist_lt_pi_of_perim_lt_two_pi G hℓ (r := ⟨c, x₀⟩) ?_
    rw [dist_comm (ConeBase.mk c y₀) ⟨c, x₀⟩]
    linarith
  have hα1_eq : α₁ = dist w₀ x₀ := dist_coneBase_eq_of_lt_pi G ℓ hℓ c hα1_ltπ
  have hα2_eq : α₂ = dist w₀ y₀ := dist_coneBase_eq_of_lt_pi G ℓ hℓ c hα2_ltπ
  have hperim_W : dist x₀ y₀ + dist x₀ w₀ + dist y₀ w₀ < 2 * Real.pi := by
    rw [dist_comm x₀ w₀, dist_comm y₀ w₀]
    linarith
  let Lx := (dist x₀ y₀ + dist x₀ w₀ - dist y₀ w₀) / 2
  let Ly := (dist x₀ y₀ + dist y₀ w₀ - dist x₀ w₀) / 2
  let h := (dist x₀ w₀ + dist y₀ w₀ - dist x₀ y₀) / 2
  have htripod : dist w₀ (γ Lx) = h :=
    dist_geodesic_tripod_eq hℓ rfl (compGraph_girth hgirth c) hγ hperim_W
  have hLx0 : 0 ≤ Lx := by
    have htri := dist_triangle y₀ x₀ w₀
    rw [dist_comm y₀ x₀] at htri
    dsimp only [Lx]
    linarith
  have hLy0 : 0 ≤ Ly := by
    have htri := dist_triangle x₀ y₀ w₀
    dsimp only [Ly]
    linarith
  have hh0 : 0 ≤ h := by
    have htri := dist_triangle x₀ w₀ y₀
    rw [dist_comm w₀ y₀] at htri
    dsimp only [h]
    linarith
  have hLx_le : Lx ≤ dist x₀ y₀ := by
    dsimp only [Lx, Ly] at hLy0 ⊢
    linarith
  have hd_w_m0 : dist w₀ (γ α) ≤ h + |α - Lx| := by
    calc dist w₀ (γ α)
        ≤ dist w₀ (γ Lx) + dist (γ Lx) (γ α) := dist_triangle _ _ _
      _ = h + |α - Lx| := by
          rw [htripod, hγ.dist_eq ⟨hLx0, hLx_le⟩ ⟨hα0.le, (hαθ.trans_eq hθ_val).le⟩, abs_sub_comm]
  have hφ_le : φ ≤ h + |α - Lx| := by
    dsimp only [φ]
    rw [dist_coneBase_same]
    exact (min_le_right _ _).trans hd_w_m0
  have h1_sum : Lx + h = α₁ := by
    dsimp only [Lx, h]
    rw [hα1_eq, dist_comm w₀ x₀]
    ring
  have h2_sum : Ly + h = α₂ := by
    dsimp only [Ly, h]
    rw [hα2_eq, dist_comm w₀ y₀]
    ring
  change r₁ * Real.cos α₁ + r₂ * Real.cos α₂ ≤ 2 * r_m * Real.cos φ
  rw [← h1_sum, ← h2_sum]
  exact cosine_cn_tripod hr₁ hr₂ hrm_pos hLx0 hLy0 hh0
    (by dsimp only [Lx, Ly]; rw [← hθ_val]; ring)
    (h1_sum ▸ hα1_ltπ) (h2_sum ▸ hα2_ltπ) hα0 hαθ dist_nonneg hφ_le hid1 hid2

private lemma cosine_cn_sector_same_comp {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (c : G.ConnectedComponent)
    {x₀ y₀ w₀ : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)}
    {γ : ℝ → SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)}
    (hγ : SimpleGraph.MetricGraph.IsGeodesic x₀ y₀ γ)
    {r₁ r₂ r_m α : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrm_pos : 0 < r_m)
    (hθ_ltπ : dist (ConeBase.mk c x₀) ⟨c, y₀⟩ < Real.pi)
    (hα0 : 0 < α) (hαθ : α < dist (ConeBase.mk c x₀) ⟨c, y₀⟩)
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (dist (ConeBase.mk c x₀) ⟨c, y₀⟩ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (dist (ConeBase.mk c x₀) ⟨c, y₀⟩ - α)) :
    r₁ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, x₀⟩) +
        r₂ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, y₀⟩) ≤
      2 * r_m * Real.cos (dist (ConeBase.mk c w₀) ⟨c, γ α⟩) := by
  let θ := dist (ConeBase.mk c x₀) ⟨c, y₀⟩
  let m₀ := γ α
  have hθ_val : θ = dist x₀ y₀ := dist_coneBase_eq_of_lt_pi G ℓ hℓ c hθ_ltπ
  have hd_xm : dist x₀ m₀ = α := by
    dsimp only [m₀]
    rw [← hγ.map_zero, hγ.dist_eq ⟨le_rfl, dist_nonneg⟩ ⟨hα0.le, (hαθ.trans_eq hθ_val).le⟩,
      zero_sub, abs_neg, abs_of_nonneg hα0.le]
  have hd_my : dist m₀ y₀ = θ - α := by
    dsimp only [m₀]
    conv_lhs => rw [← hγ.map_dist]
    rw [hγ.dist_eq ⟨hα0.le, (hαθ.trans_eq hθ_val).le⟩ ⟨dist_nonneg, le_rfl⟩,
      ← hθ_val, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hαθ.le)]
  have hang_xm : dist (ConeBase.mk c x₀) ⟨c, m₀⟩ = α := by
    rw [dist_coneBase_same, hd_xm, min_eq_right (hαθ.trans hθ_ltπ).le]
  have hang_ym : dist (ConeBase.mk c y₀) ⟨c, m₀⟩ = θ - α := by
    rw [dist_coneBase_same, dist_comm, hd_my, min_eq_right (by linarith)]
  have hφ1 : dist (ConeBase.mk c w₀) ⟨c, m₀⟩ ≤ dist (ConeBase.mk c w₀) ⟨c, x₀⟩ + α :=
    (dist_triangle (ConeBase.mk c w₀) ⟨c, x₀⟩ ⟨c, m₀⟩).trans_eq (by rw [hang_xm])
  have hφ2 : dist (ConeBase.mk c w₀) ⟨c, m₀⟩ ≤ dist (ConeBase.mk c w₀) ⟨c, y₀⟩ + (θ - α) :=
    (dist_triangle (ConeBase.mk c w₀) ⟨c, y₀⟩ ⟨c, m₀⟩).trans_eq (by rw [hang_ym])
  rcases le_or_gt (2 * Real.pi)
      (dist (ConeBase.mk c w₀) ⟨c, x₀⟩ + dist (ConeBase.mk c w₀) ⟨c, y₀⟩ + θ) with
    hlarge | hsmall
  · exact cosine_cn_large_perim hr₁ hr₂ hrm_pos hα0 hαθ hθ_ltπ
      (baseDist_le_pi G ℓ hℓ _ _) (baseDist_le_pi G ℓ hℓ _ _)
      dist_nonneg hφ1 hφ2 hid1 hid2 hlarge
  · exact cosine_cn_sector_small_perim G hℓ hgirth c hγ hr₁ hr₂ hrm_pos hθ_ltπ hα0 hαθ hid1 hid2
      hsmall

private lemma exists_mid_sector {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {p q : ConeBase G ℓ hℓ} (hθ_pos : 0 < dist p q) (hθ_ltπ : dist p q < Real.pi)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.ray p r₁ hr₁) (.ray q r₂ hr₂) (1 / 2) m := by
  rcases p with ⟨c₁, x₀⟩
  rcases q with ⟨c₂, y₀⟩
  have hc_eq : c₁ = c₂ := by
    by_contra hne
    have hπ := dist_coneBase_of_ne G ℓ hℓ (p := ⟨c₁, x₀⟩) (q := ⟨c₂, y₀⟩) hne
    linarith
  subst hc_eq
  obtain ⟨r_m, α, hrm_pos, hα0, hαθ, h4rm, h2rm_le, hid1, hid2⟩ :=
    sector_midpoint_params hr₁ hr₂ hθ_pos hθ_ltπ
  obtain ⟨γ, hγ⟩ := SimpleGraph.MetricGraph.exists_isGeodesic x₀ y₀
  refine ⟨.ray ⟨c₁, γ α⟩ r_m hrm_pos, fun z => ?_⟩
  cases z with
  | apex =>
    rw [dist_sq_apex_left, dist_sq_apex_left, dist_sq_apex_left, dist_sq_ray]
    linarith
  | ray wz r hr_pos =>
    rcases wz with ⟨cw, w₀⟩
    by_cases hcw : cw = c₁
    · subst hcw
      rw [dist_sq_ray, dist_sq_ray, dist_sq_ray, dist_sq_ray]
      have hcos := cosine_cn_sector_same_comp G hℓ hgirth cw (w₀ := w₀) hγ hr₁ hr₂ hrm_pos hθ_ltπ
        hα0 hαθ hid1 hid2
      nlinarith [h4rm]
    · rw [dist_sq_ray, dist_sq_ray, dist_sq_ray, dist_sq_ray,
        dist_coneBase_of_ne G ℓ hℓ (p := ⟨cw, w₀⟩) (q := ⟨c₁, x₀⟩) hcw,
        dist_coneBase_of_ne G ℓ hℓ (p := ⟨cw, w₀⟩) (q := ⟨c₁, y₀⟩) hcw,
        dist_coneBase_of_ne G ℓ hℓ (p := ⟨cw, w₀⟩) (q := ⟨c₁, γ α⟩) hcw,
        Real.cos_pi]
      nlinarith

private lemma exists_mid_coneCarrier {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (x v : ConeCarrier G ℓ hℓ) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt x v (1 / 2) m := by
  cases x with
  | apex => exact exists_mid_apex_left v
  | ray p r₁ hr₁ =>
    cases v with
    | apex => exact exists_mid_apex_right p hr₁
    | ray q r₂ hr₂ =>
      rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hθ_eq0 | hθ_pos
      · exact exists_mid_same_ray (eq_of_dist_eq_zero hθ_eq0.symm) hr₁ hr₂
      rcases eq_or_lt_of_le (baseDist_le_pi G ℓ hℓ p q) with hθ_eqπ | hθ_ltπ
      · exact exists_mid_collinear G hℓ hθ_eqπ hr₁ hr₂
      · exact exists_mid_sector G hℓ hgirth hθ_pos hθ_ltπ hr₁ hr₂

private noncomputable def ofVertexCarrier {V : Type u} (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (v : V) (r : ℝ) : ConeCarrier G ℓ hℓ :=
  @dite (ConeCarrier G ℓ hℓ) (0 < r) (Classical.propDecidable _)
    (fun hpos => ConeCarrier.ray ⟨G.connectedComponentMk v,
      SimpleGraph.MetricGraph.vertex ⟨v, rfl⟩⟩ r hpos)
    (fun _ => ConeCarrier.apex)

private lemma baseDist_ofVertex {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u v : V) :
    baseDist G ℓ hℓ
      ⟨G.connectedComponentMk u, SimpleGraph.MetricGraph.vertex ⟨u, rfl⟩⟩
      ⟨G.connectedComponentMk v, SimpleGraph.MetricGraph.vertex ⟨v, rfl⟩⟩ =
      if G.edist u v = ⊤ then Real.pi else min Real.pi (((G.edist u v).toNat : ℝ) * ℓ) := by
  by_cases hreach : G.Reachable u v
  · have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hreach
    have hne_top : G.edist u v ≠ ⊤ := by
      obtain ⟨p⟩ := hreach
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (SimpleGraph.edist_le p)
    rw [ite_eq_right hne_top]
    unfold baseDist
    rw [dite_eq_left hc]
    have htr : ∀ (c₁ c₂ : G.ConnectedComponent) (h : c₁ = c₂)
        (h₁ : G.connectedComponentMk u = c₁),
        (h ▸ (SimpleGraph.MetricGraph.vertex ⟨u, h₁⟩ :
          SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c₁))) =
          SimpleGraph.MetricGraph.vertex ⟨u, h₁.trans h⟩ := by
      rintro c₁ _ rfl _
      rfl
    rw [htr _ _ hc rfl, dist_compVertex G hℓ (G.connectedComponentMk v) ⟨u, hc⟩ ⟨v, rfl⟩]
  · have hc_ne : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
      fun hc => hreach (SimpleGraph.ConnectedComponent.exact hc)
    rw [ite_eq_left (SimpleGraph.edist_eq_top_of_not_reachable hreach),
      baseDist_of_ne G ℓ hℓ
        (p := ⟨G.connectedComponentMk u, SimpleGraph.MetricGraph.vertex ⟨u, rfl⟩⟩)
        (q := ⟨G.connectedComponentMk v, SimpleGraph.MetricGraph.vertex ⟨v, rfl⟩⟩) hc_ne]

private lemma dist_ofVertexCarrier {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u v : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    coneDist G ℓ hℓ (ofVertexCarrier G hℓ u r) (ofVertexCarrier G hℓ v s) =
      Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s *
        Real.cos (if G.edist u v = ⊤ then Real.pi
          else min Real.pi (((G.edist u v).toNat : ℝ) * ℓ))) := by
  unfold ofVertexCarrier
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [dite_eq_right (lt_irrefl 0)]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [dite_eq_right (lt_irrefl 0)]
      change coneFormula 0 0 0 = _
      rw [coneFormula_self 0]
      ring_nf
      exact Real.sqrt_zero.symm
    · rw [dite_eq_left hs_pos]
      change coneFormula 0 s Real.pi = _
      rw [coneFormula_zero_left hs,
        show (0 : ℝ) ^ 2 + s ^ 2 - 2 * 0 * s * Real.cos _ = s ^ 2 by ring, Real.sqrt_sq hs]
  · rw [dite_eq_left hr_pos]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [dite_eq_right (lt_irrefl 0)]
      change coneFormula r 0 Real.pi = _
      rw [coneFormula_zero_right hr,
        show r ^ 2 + (0 : ℝ) ^ 2 - 2 * r * 0 * Real.cos _ = r ^ 2 by ring, Real.sqrt_sq hr]
    · rw [dite_eq_left hs_pos]
      change coneFormula r s
        (baseDist G ℓ hℓ ⟨G.connectedComponentMk u, SimpleGraph.MetricGraph.vertex ⟨u, rfl⟩⟩
          ⟨G.connectedComponentMk v, SimpleGraph.MetricGraph.vertex ⟨v, rfl⟩⟩) = _
      rw [baseDist_ofVertex G hℓ u v]
      rfl

end ConeCAT0

/-! ### 6. Public interface -/

public section

/-- Berestovskii Euclidean cone over the uniform-edge-length-`ℓ` metric realization of a simple
graph `G` ([Bridson and Haefliger, Definition I.5.6, Proposition I.5.9,
Theorem II.3.14][BridsonHaefliger1999]; includes isolated vertices and places distinct connected
components at angular distance `π`, meeting at the cone apex; abstract carrier with full interface
given by `instMetricSpaceMetricGraphCone`, `ofVertex`, `dist_ofVertex`, and
`completeCAT0Space_metricGraphCone`). -/
noncomputable def MetricGraphCone {V : Type u} (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : Type u :=
  ConeCarrier G ℓ hℓ

/-- Metric space structure on `MetricGraphCone G ℓ hℓ`. -/
@[no_expose] noncomputable instance instMetricSpaceMetricGraphCone
    {V : Type*} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    MetricSpace (MetricGraphCone G ℓ hℓ) :=
  instMetricSpaceConeCarrier G ℓ hℓ

/-- Canonical ray point `[vertex v, r]` inside `MetricGraphCone G ℓ hℓ` (all `v : V`, including
isolated vertices; maps `r ≤ 0` to the cone apex and `0 < r` to radius `r` along ray `v`). -/
noncomputable def MetricGraphCone.ofVertex {V : Type*}
    (G : SimpleGraph V) {ℓ : ℝ} (hℓ : 0 < ℓ) (v : V) (r : ℝ) :
    MetricGraphCone G ℓ hℓ :=
  ofVertexCarrier G hℓ v r

/-- Exact Euclidean-cone law of cosines between vertex ray points in `MetricGraphCone G ℓ hℓ`. -/
theorem MetricGraphCone.dist_ofVertex {V : Type*} [Finite V]
    (G : SimpleGraph V) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (u v : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (MetricGraphCone.ofVertex G hℓ u r) (MetricGraphCone.ofVertex G hℓ v s) =
      Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s *
        Real.cos (if G.edist u v = ⊤ then Real.pi
          else min Real.pi (((G.edist u v).toNat : ℝ) * ℓ))) :=
  dist_ofVertexCarrier G hℓ u v hr hs

/-- Berestovskii metric-graph cone theorem: if every simple cycle in `G` has combinatorial length
`k` obeying `2 * π ≤ k * ℓ`, then `MetricGraphCone G ℓ hℓ` is a `Cslib.CompleteCAT0Space`
([Bridson and Haefliger, Theorem II.3.14][BridsonHaefliger1999]). -/
theorem completeCAT0Space_metricGraphCone {V : Type*} [Finite V]
    (G : SimpleGraph V) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ) :
    Cslib.CompleteCAT0Space (MetricGraphCone G ℓ hℓ) := by
  have hc : @CompleteSpace (ConeCarrier G ℓ hℓ)
      (instMetricSpaceConeCarrier G ℓ hℓ).toUniformSpace :=
    instCompleteSpaceConeCarrier G ℓ hℓ
  have hm : ∀ x v : ConeCarrier G ℓ hℓ, ∃ m : ConeCarrier G ℓ hℓ, IsPointAt x v (1 / 2) m :=
    exists_mid_coneCarrier G hℓ hgirth
  exact { hc with exists_mid := hm }

end

end Cslib.CAT0
